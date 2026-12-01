module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import Iris.HeapLang.Lib.Par
public import CryptisExamples.AgreementLib
public import CryptisExamples.HMQV.Proofs

/-! The injective agreement game of HMQV.

Alice, the initiator, and Bob, the responder, run sessions in parallel until the attacker tells
each of them to stop. Each talks to whatever peer the attacker picks (Alice connects to the
identity that the attacker names, Bob answers the identity that the first message claims) and
only keeps track of the sessions with the other: Alice records the key of each session with Bob,
and Bob records the key of each session with Alice as soon as he has answered, noting whether
Alice confirmed it. Once all sessions are over, every key that Bob saw confirmed must be one of
Alice's keys, each of Alice's keys must be one that Bob recorded, and no list may repeat a key.
So each session that Bob completes with Alice matches one of hers, no two of his match the same
one, and the keys that Alice has but Bob did not see confirmed come from sessions that Bob did run
with her, but whose last message never reached him. `hmqv_agreement` shows that the game never
gets stuck, so these assertions hold. -/

@[expose] public section

namespace CryptisExamples.HMQV.Agreement

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation Term
  Iris.Std CryptisExamples.AgreementLib

/-- The namespace of the game. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.gameN]
def gameN : Namespace := nroot.@"game"

/-! ### Sessions -/

/-- What each party receives from its peer in the game: the peer's commitment to the key. Each
party only commits in the sessions that it runs with the other. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.agree_pred]
abbrev agreePred {GF : BundledGFunctors} [CommitG GF] (γaw γbw : GName) (Pa Pb : Term)
    (si : SessInfo) : Role → IProp GF
  | .resp => iprop(⌜si.resp = Pb⌝ → committed γaw si.key)
  | .init => iprop(⌜si.init = Pa⌝ → committed γbw si.key)

/-- Alice contacts whatever identity the attacker names, but only records the sessions with
Bob. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.alice_session]
noncomputable def aliceSession : Val := hl_val%
  λ c pa Pa Pb,
    let P := &HL.recv c;
    if &HL.eqTerm P Pb then &initiator c pa Pa Pb &(encode (ofNamespace gameN))
    else (&initiator c pa Pa P &(encode (ofNamespace gameN)); none())

/-- Bob answers any identity, but only records the sessions with Alice, along with whether she
confirmed them. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.bob_session]
noncomputable def bobSession : Val := hl_val%
  λ c pb Pb Pa,
    let m1 := &responderListen c;
    let X := fst(m1);
    let P := snd(m1);
    if &HL.eqTerm P Pa then
      (bind: σ := &responderAccept c pb Pb X Pa &(encode (ofNamespace gameN)) in
       let k := &sessionKey σ;
       let r := &responderFinish c σ &(encode (ofNamespace gameN));
       some((k, match r with | none() => #false | some(_x) => #true)))
    else (&responderConfirm c pb Pb X P &(encode (ofNamespace gameN)); none())

/-- Create the long-term keys, run Alice's and Bob's sessions, and check their records. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.game]
noncomputable def game : Val := hl_val%
  λ c,
    let ka := &mkLtKey #();
    let kb := &mkLtKey #();
    let pa := fst(ka);
    let Pa := snd(ka);
    let pb := fst(kb);
    let Pb := snd(kb);
    &HL.send c Pa;
    &HL.send c Pb;
    let res := (&sessions c (λ _, &aliceSession c pa Pa Pb) ‖
      &sessions c (λ _, &bobSession c pb Pb Pa));
    let ksa := fst(res);
    let ansb := &answered (snd(res));
    let confb := &confirmed (snd(res));
    assert(&allIn confb ksa && &allIn ksa ansb && &noDups ksa && &noDups ansb && &noDups confb)

section Proofs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- A key of a session of role `rl`, owned through the session's share. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.owned]
abbrev owned (rl : Role) (k : Term) : IProp GF :=
  iprop(∃ si : SessInfo, ⌜k = ↑si.key⌝ ∗ ⌜sessionOf rl si⌝ ∗ termToken (si.shareOf rl) ↑gameN)

@[rocq_alias cryptis.examples.hmqv.games.agreement.owned_excl]
theorem owned_excl (rl : Role) (k : Term) : owned (GF := GF) rl k -∗ owned rl k -∗ False := by
  iintro ⟨%si₁, %rfl, %h₁, Htok₁⟩ ⟨%si₂, %e, %h₂, Htok₂⟩
  have hsh := sessionOf_key_share h₁ h₂ (Key.toTerm_injective e)
  rw [hsh]
  icases termToken_disj $$ Htok₁ Htok₂ with %h
  ipureintro
  exact (nclose_non_empty gameN) (LawfulSet.ext fun x => ⟨fun hx => absurd ⟨hx, hx⟩ (h x),
    fun hx => absurd hx LawfulSet.mem_empty⟩)

@[rocq_alias cryptis.examples.hmqv.games.agreement.owned_NoDup]
theorem owned_nodup (rl : Role) (ks : List Term) :
    ([∗list] k ∈ ks, owned (GF := GF) rl k) -∗ ⌜ks.Nodup⌝ := by
  iapply excl_nodup (owned rl) ks
  iintro !> %k
  iapply owned_excl

variable [CommitG GF] [HmqvGS GF]

/-- The usage of the protocol in the game: each party receives its peer's commitment to the key,
and no session is released. -/
noncomputable abbrev gamePred (γaw γbw : GName) (pa pb : Nonce) : IProp GF :=
  hmqvPred gameN (agreePred γaw γbw (g.exp pa) (g.exp pb)) (fun _ => iprop(False))

@[rocq_alias cryptis.examples.hmqv.games.agreement.wp_alice_session]
theorem wp_aliceSession (c : Val) (γa γaw γbw : GName) (pa pb : Nonce) (q : Qp) :
    channel c -∗ cryptisCtx -∗ hmqvCtx -∗ gamePred γaw γbw pa pb -∗ hmqvKey pa -∗ hmqvKey pb -∗
      □ (isPublic (pa : Term) ↔ ▷ False) -∗ □ (isPublic (pb : Term) ↔ ▷ False) -∗
      ledger (gameN.@"alice") γa γaw -∗ commits γa q ∅ -∗
      WP hl(&aliceSession &c &(encode (pa : Term)) &(encode (g.exp pa)) &(encode (g.exp pb)))
        {{ sessionRes (fun ks => commits γa q (keySet ks))
            (fun k => iprop(owned .init k ∗ committed γbw k)) }} := by
  iintro #Hc #Hctx #Hhmqv #Hφ #Hpa #Hpb #Hspa #Hspb #Hled Hf
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %P #HP
  wp_eq_term e
  on_goal 2 =>
    wp_pures
    wp_apply wp_initiator c pa P gameN _ _ (fun _ => iprop(True)) iprop(True) $$ [] with %r -
    · iframe Hc Hctx Hhmqv Hφ Hpa HP
      isplit
      · itrivial
      · iintro %xa %Xb - !>
        isplit
        · iintro %h
          exact absurd h e
        · itrivial
    wp_pures
    imodintro
    iexists none
    isplit
    · ipureintro; rfl
    dsimp only
    rw [keySet_nil]
    iexact Hf
  subst e
  wp_pures
  iapply wp_fupd
  wp_apply wp_initiator c pa (g.exp pb) gameN _ _
      (fun si => iprop(commits γa q {(si.key : Term)} ∗ termToken si.initShare (⊤ \ ↑hmqvN)))
      (commits γa q ∅) $$ [Hf]
    with %r (⟨%rfl, Hf⟩ | ⟨%xa, %Xb, %rfl, #Hsess, ⟨Hf, Htok⟩, Hgift⟩)
  · iframe Hc Hctx Hhmqv Hφ Hpa HP
    isplit
    · iexact Hf
    · iintro %xa %Xb Htok
      imod commit _ γa γaw q ↑(initSI pa xa (g.exp pb) Xb).key $$ Hled Hf with ⟨Hf, #Hw⟩
      imodintro
      iframe Hf Htok
      iintro -
      iexact Hw
  · imodintro
    iexists none
    isplit
    · ipureintro; rfl
    dsimp only
    rw [keySet_nil]
    iexact Hf
  ihave #Hw : ◇ committed γbw (initSI pa xa (g.exp pb) Xb).key $$ [Hgift]
  · icases Hgift with (#Hcomp | Hw)
    · icases session_compromised $$ Hsess Hcomp with ⟨-, #Hl⟩
      imod Hl $$ %pb %rfl Hpb with #Hp
      ihave Hf := Hspb $$ Hp
      imod Hf with ⟨⟩
    · imodintro
      iapply Hw
      ipureintro; rfl
  imod Hw with #Hw
  imodintro
  iexists some ↑(initSI pa xa (g.exp pb) Xb).key
  isplit
  · ipureintro; rfl
  dsimp only
  rw [keySet_singleton]
  iframe Hf Hw
  iexists initSI pa xa (g.exp pb) Xb
  isplit
  · ipureintro; rfl
  isplit
  · ipureintro; exact initSession_initSI pa xa pb Xb
  iapply termToken_drop (by solve_ndisj) $$ Htok

@[rocq_alias cryptis.examples.hmqv.games.agreement.wp_bob_session]
theorem wp_bobSession (c : Val) (γb γaw γbw : GName) (pa pb : Nonce) (q : Qp) :
    channel c -∗ cryptisCtx -∗ hmqvCtx -∗ gamePred γaw γbw pa pb -∗ hmqvKey pa -∗ hmqvKey pb -∗
      □ (isPublic (pa : Term) ↔ ▷ False) -∗ □ (isPublic (pb : Term) ↔ ▷ False) -∗
      ledger (gameN.@"bob") γb γbw -∗ commits γb q ∅ -∗
      WP hl(&bobSession &c &(encode (pb : Term)) &(encode (g.exp pb)) &(encode (g.exp pa)))
        {{ sessionRes (fun rs : List (Term × Bool) => commits γb q (keySet (rs.map Prod.fst)))
            (fun r => iprop(owned .resp r.1 ∗ if r.2 then committed γaw r.1 else True)) }} := by
  iintro #Hc #Hctx #Hhmqv #Hφ #Hpa #Hpb #Hspa #Hspb #Hled Hf
  wp_rec
  wp_pures
  wp_apply wp_responderListen c $$ [] with %X %P ⟨#HX, #HP⟩
  · iframe Hc Hctx
  wp_pures
  wp_eq_term e
  on_goal 2 =>
    wp_pures
    wp_apply wp_responderConfirm c P X pb gameN _ _ (fun _ => iprop(True)) $$ [] with %r -
    · iframe Hc Hctx Hhmqv Hφ HP HX Hpb
      iintro %xb - !>
      isplit
      · iintro %h
        exact absurd h e
      · itrivial
    wp_pures
    imodintro
    iexists none
    isplit
    · ipureintro; rfl
    dsimp only
    rw [List.map_nil, keySet_nil]
    iexact Hf
  subst e
  wp_pures
  wp_apply wp_responderAccept c (g.exp pa) X pb gameN _ _
      (fun si => iprop(commits γb q {(si.key : Term)} ∗ termToken si.respShare (⊤ \ ↑hmqvN)))
      (commits γb q ∅) $$ [Hf]
    with %r (⟨%rfl, Hf⟩ | ⟨%xb, %rfl, Hstate, Hf, Htok⟩)
  · iframe Hc Hctx Hhmqv Hφ HP HX Hpb
    isplit
    · iexact Hf
    · iintro %xb Htok
      imod commit _ γb γbw q ↑(respSI (g.exp pa) X pb xb).key $$ Hled Hf with ⟨Hf, #Hw⟩
      imodintro
      iframe Hf Htok
      iintro -
      iexact Hw
  · wp_expr_simp
    wp_pures
    imodintro
    iexists none
    isplit
    · ipureintro; rfl
    dsimp only
    rw [List.map_nil, keySet_nil]
    iexact Hf
  wp_expr_simp
  ihave Hown : owned .resp ↑(respSI (g.exp pa) X pb xb).key $$ [Htok]
  · iexists respSI (g.exp pa) X pb xb
    isplit
    · ipureintro; rfl
    isplit
    · ipureintro; exact respSession_respSI pa X pb xb
    iapply termToken_drop (by solve_ndisj) $$ Htok
  wp_pures
  wp_apply wp_sessionKey
  wp_pures
  wp_apply wp_responderFinish c (g.exp pa) X pb xb gameN _ _ $$ [Hstate]
    with %r (%rfl | ⟨%rfl, #Hsess, Hgift⟩)
  · iframe Hc Hctx Hhmqv Hφ HP HX Hpb Hstate
  · wp_expr_simp
    wp_pures
    imodintro
    iexists some (↑(respSI (g.exp pa) X pb xb).key, false)
    isplit
    · ipureintro; rfl
    simp only [List.map_cons, List.map_nil, keySet_singleton, Bool.false_eq_true, ↓reduceIte]
    iframe Hf Hown
  ihave #Hw : ◇ committed γaw (respSI (g.exp pa) X pb xb).key $$ [Hgift]
  · icases Hgift with (#Hcomp | Hw)
    · icases session_compromised $$ Hsess Hcomp with ⟨-, #Hl⟩
      imod Hl $$ %pa %rfl Hpa with #Hp
      ihave Hf := Hspa $$ Hp
      imod Hf with ⟨⟩
    · imodintro
      iapply Hw
      ipureintro; rfl
  imod Hw with #Hw
  wp_expr_simp
  wp_pures
  imodintro
  iexists some (↑(respSI (g.exp pa) X pb xb).key, true)
  isplit
  · ipureintro; rfl
  simp only [List.map_cons, List.map_nil, keySet_singleton, ↓reduceIte]
  iframe Hf Hown Hw

@[rocq_alias cryptis.examples.hmqv.games.agreement.wp_game]
theorem wp_game [Spawn.SpawnG GF] (c : Val) :
    cryptisCtx -∗ channel c -∗ hmqvCtx -∗ hmqvToken ⊤ -∗ WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #Hhmqv Htok
  wp_rec
  wp_pures
  wp_apply wp_mkLtKey $$ Hctx with %pa ⟨#Hpa, Hspa, #HPa, -⟩
  wp_pures
  wp_apply wp_mkLtKey $$ Hctx with %pb ⟨#Hpb, Hspb, #HPb, -⟩
  imod freeze_secret _ $$ Hspa with #Hspa
  imod freeze_secret _ $$ Hspb with #Hspb
  imod ledger_alloc (GF := GF) (gameN.@"alice") with ⟨%γa, %γaw, #Hleda, Hfa⟩
  imod ledger_alloc (GF := GF) (gameN.@"bob") with ⟨%γb, %γbw, #Hledb, Hfb⟩
  imod hmqvPred_set gameN (agreePred γaw γbw (g.exp pa) (g.exp pb)) (fun _ => iprop(False))
    CoPset.subseteq_top $$ Htok with ⟨#Hφ, -⟩
  wp_pures
  wp_apply HL.wp_send $$ Hc HPa
  wp_pures
  wp_apply HL.wp_send $$ Hc HPb
  wp_pures
  wp_apply Par.wp_par
      (fun v => iprop(∃ ks : List Term, ⌜v = encode ks⌝ ∗ commits γa 1 (keySet ks) ∗
        [∗list] k ∈ ks, owned .init k ∗ committed γbw k))
      (fun v => iprop(∃ rs : List (Term × Bool), ⌜v = encode rs⌝ ∗
        commits γb 1 (keySet (rs.map Prod.fst)) ∗
        [∗list] r ∈ rs, owned .resp r.1 ∗ if r.2 then committed γaw r.1 else True))
    $$ [Hfa] [Hfb] with %v₁ %v₂ ⟨⟨%ksa, %rfl, Hfa, Hownsa⟩, ⟨%rs, %rfl, Hfb, Hownsb⟩⟩
  · wp_pures
    iapply wp_sessions c _ (fun q ks => commits γa q (keySet ks))
      (fun k => iprop(owned .init k ∗ committed γbw k)) 1 $$ Hc [] [] [] [Hfa]
    · iintro !> %q Hf
      rw [keySet_nil]
      iapply commits_split $$ Hf
    · iintro !> %q %ks₁ %ks₂ H₁ H₂
      rw [keySet_append]
      iapply commits_join
      iframe H₁ H₂
    · iintro !> %q Hf
      rw [keySet_nil]
      wp_pures
      iapply wp_aliceSession $$ Hc Hctx Hhmqv Hφ Hpa Hpb Hspa Hspb Hleda Hf
    · rw [keySet_nil]
      iexact Hfa
  · wp_pures
    iapply wp_sessions c _
      (fun q (rs : List (Term × Bool)) => commits γb q (keySet (rs.map Prod.fst)))
      (fun r => iprop(owned .resp r.1 ∗ if r.2 then committed γaw r.1 else True)) 1
      $$ Hc [] [] [] [Hfb]
    · iintro !> %q Hf
      rw [List.map_nil, keySet_nil]
      iapply commits_split $$ Hf
    · iintro !> %q %rs₁ %rs₂ H₁ H₂
      rw [List.map_append, keySet_append]
      iapply commits_join
      iframe H₁ H₂
    · iintro !> %q Hf
      rw [List.map_nil, keySet_nil]
      wp_pures
      iapply wp_bobSession $$ Hc Hctx Hhmqv Hφ Hpa Hpb Hspa Hspb Hledb Hf
    · rw [List.map_nil, keySet_nil]
      iexact Hfb
  inext
  icases BigSepL.bigSepL_sep_eqv.mp $$ Hownsa with ⟨Hownsa, #Hwa⟩
  icases BigSepL.bigSepL_sep_eqv.mp $$ Hownsb with ⟨Hownsb, #Hwb⟩
  ihave %nda := owned_nodup .init ksa $$ Hownsa
  ihave Hownsb := bigSepL_answered (owned .resp) rs $$ Hownsb
  ihave %ndb := owned_nodup .resp _ $$ Hownsb
  ihave #Hwb := bigSepL_confirmed (committed γaw) rs $$ Hwb
  imod commits_full _ γa γaw _ _ $$ Hleda Hfa Hwb with %suba
  imod commits_full _ γb γbw _ _ $$ Hledb Hfb Hwa with %subb
  wp_pures
  wp_apply wp_answered rs $$ [//] with -
  wp_pures
  wp_apply wp_confirmed rs $$ [//] with -
  wp_pures
  wp_apply Assert.wp_assert
  wp_apply wp_allIn _ _ (fun k hk => mem_keySet.mp (suba k hk)) $$ [//] with -
  wp_pures
  wp_apply wp_allIn _ _ (fun k hk => mem_keySet.mp (subb k hk)) $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ nda $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ ndb $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ (nodup_confirmed ndb) $$ [//] with -
  isplit
  · ipureintro; rfl
  · inext
    itrivial

end Proofs

#rocq_ignore cryptis.examples.hmqv.games.agreement.F
  "Subsumed by BundledGFunctors typeclass synthesis: the theorem holds for any suitable GF"

/-- The game never gets stuck: the sessions that Bob completes with Alice match hers
injectively. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.hmqv_agreement]
theorem hmqv_agreement {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [Spawn.SpawnG GF] [HmqvGpreS GF] [CommitG GF] {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, -, Htok⟩
  imod hmqvGS_alloc CoPset.subseteq_top $$ Htok with ⟨%_, #Hhmqv, Htok, -⟩
  iapply wp_game $$ Hctx Hc Hhmqv Htok

end CryptisExamples.HMQV.Agreement
