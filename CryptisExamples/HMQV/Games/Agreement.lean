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
records the key of each session along with its peer; Bob records his key as soon as he has
answered, noting whether the peer confirmed it. Once all sessions are over, every key that Bob saw
confirmed by Alice must be one of Alice's keys with Bob, each of Alice's keys with Bob must be one
that Bob recorded with Alice, and neither may repeat a key among its completed sessions with the
other. So each session that Bob completes with Alice matches one of hers, no two of his match the
same one, and the keys that Alice has but Bob did not see confirmed come from sessions that Bob did
run with her, but whose last message never reached him. Nothing is checked of the sessions with
other peers. `hmqv_agreement` shows that the game never gets stuck, so these assertions hold. -/

@[expose] public section

namespace CryptisExamples.HMQV.Agreement

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation Term
  Iris.Std CryptisExamples.AgreementLib

/-- The namespace of the game. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.gameN]
def gameN : Namespace := nroot.@"game"

/-! ### Selection and sessions -/

/-- The values of the records whose peer satisfies `f`. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.select]
def select : Val := hl_val%
  λ f rs, &mapList (λ r, snd(r)) (&filterList (λ r, f (fst(r))) rs)

@[rocq_alias cryptis.examples.hmqv.games.agreement.selected]
abbrev selected {B : Type} (f : Term → Bool) (rs : List (Term × B)) : List B :=
  (rs.filter fun r => f r.1).map Prod.snd

@[rocq_alias cryptis.examples.hmqv.games.agreement.selected_app]
theorem selected_append {B : Type} (f : Term → Bool) (rs₁ rs₂ : List (Term × B)) :
    selected f (rs₁ ++ rs₂) = selected f rs₁ ++ selected f rs₂ := by
  simp [selected, List.filter_append, List.map_append]

/-- What each party receives from its peer in the game: the peer's commitment to the key. Each
party only commits in the sessions that it runs with the other. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.agree_pred]
abbrev agreePred {GF : BundledGFunctors} [CommitG GF] (γaw γbw : GName) (Pa Pb : Term)
    (si : SessInfo) : Role → IProp GF
  | .resp => iprop(⌜si.resp = Pb⌝ → committed γaw si.key)
  | .init => iprop(⌜si.init = Pa⌝ → committed γbw si.key)

/-- Alice contacts whatever identity the attacker names, and records the peer and the key of each
session. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.alice_session]
def aliceSession : Val := hl_val%
  λ c pa Pa,
    let P := &HL.recv c;
    bind: k := &initiator c pa Pa P &(encode (ofNamespace gameN)) in
    some((P, k))

/-- Bob answers any identity, and records the peer and the key of each session, along with whether
the peer confirmed it. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.bob_session]
def bobSession : Val := hl_val%
  λ c pb Pb,
    let m1 := &responderListen c;
    let X := fst(m1);
    let P := snd(m1);
    let σ := &responderAccept c pb Pb X P &(encode (ofNamespace gameN));
    let k := &sessionKey σ;
    let r := &responderFinish c σ &(encode (ofNamespace gameN));
    some((P, (k, match r with | none() => #false | some(_x) => #true)))

/-- Create the long-term keys, run Alice's and Bob's sessions, and check their records. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.game]
def game : Val := hl_val%
  λ c,
    let ka := &mkLtKey #();
    let kb := &mkLtKey #();
    let pa := fst(ka);
    let Pa := snd(ka);
    let pb := fst(kb);
    let Pb := snd(kb);
    &HL.send c Pa;
    &HL.send c Pb;
    let res := (&sessions c (λ _, &aliceSession c pa Pa) ‖
      &sessions c (λ _, &bobSession c pb Pb));
    let ksa := &select (λ P, &HL.eqTerm P Pb) (fst(res));
    let rsb := &select (λ P, &HL.eqTerm P Pa) (snd(res));
    let ansb := &answered rsb;
    let confb := &confirmed rsb;
    assert(&allIn confb ksa && &allIn ksa ansb && &noDups ksa && &noDups confb)

section Proofs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.hmqv.games.agreement.wp_select]
theorem wp_select {B : Type} [Encode B] (f : Term → Bool) (fimpl : Val) (rs : List (Term × B))
    (hf : ∀ P : Term, {{ True }} hl(&fimpl &(encode P)) {{ RET hl_val(#(f P)); True }}) :
    {{ True }} hl(&select &fimpl &(encode rs)) {{ RET encode (selected f rs); True }} := by
  have hfilt (r : Term × B) :
      {{ True }} hl(v(λ r, &fimpl (fst(r))) &(encode r)) {{ RET hl_val(#(f r.1)); True }} := by
    iintro %Ψ - HΨ
    wp_pures
    rw [encode_prod]
    wp_pures
    wp_apply hf r.1 $$ [//] with -
    iapply HΨ $$ [//]
  have hmap (r : Term × B) (_ : r ∈ rs.filter fun r => f r.1) :
      [{ True }] hl(v(λ r, snd(r)) &(encode r)) [{ RET encode r.2; True }] := by
    iintro %Ψ - HΨ
    wp_pures
    rw [encode_prod]
    wp_pures
    iapply HΨ $$ [//]
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  wp_apply wp_filterList (fun r : Term × B => f r.1) _ rs hfilt $$ [//] with -
  wp_pures
  iapply twp.to_wp
  iapply twp_mapList Prod.snd _ _ hmap $$ [//]
  iexact HΦ

@[rocq_alias cryptis.examples.hmqv.games.agreement.big_sepL_selected]
theorem bigSepL_selected {B : Type} (φ : Term → Prop) [DecidablePred φ] (Ψ : B → IProp GF)
    (rs : List (Term × B)) :
    ([∗list] r ∈ rs, ⌜φ r.1⌝ → Ψ r.2) -∗
      [∗list] x ∈ selected (fun P => decide (φ P)) rs, Ψ x := by
  induction rs with
  | nil =>
    iintro -
    simp only [selected, List.filter_nil, List.map_nil]
    iapply BigSepL.bigSepL_nil.mpr
    itrivial
  | cons r rs ih =>
    obtain ⟨P, x⟩ := r
    iintro ⟨Hr, Hrs⟩
    by_cases h : φ P
    · simp only [selected, List.filter_cons, decide_eq_true h, ↓reduceIte, List.map_cons]
      isplitl [Hr]
      · iapply Hr
        ipureintro; exact h
      · iapply ih $$ Hrs
    · simp only [selected, List.filter_cons, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      iapply ih $$ Hrs

variable [CryptisGS GF]

/-- A key of a session of role `rl` with vetted keys, owned through the session's share. -/
@[rocq_alias cryptis.examples.hmqv.games.agreement.owned]
abbrev owned (rl : Role) (k : Term) : IProp GF :=
  iprop(∃ si : SessInfo, ⌜k = ↑si.key⌝ ∗ ⌜vettedSI si⌝ ∗ termToken (si.shareOf rl) ↑gameN)

@[rocq_alias cryptis.examples.hmqv.games.agreement.owned_excl]
theorem owned_excl (rl : Role) (k : Term) : owned (GF := GF) rl k -∗ owned rl k -∗ False := by
  iintro ⟨%si₁, %rfl, %hv₁, Htok₁⟩ ⟨%si₂, %e, %hv₂, Htok₂⟩
  have hss₁ : respSession si₁ := by
    obtain ⟨pa, xa, pb, xb, rfl⟩ := hv₁
    exact ⟨pa, g.exp xa, pb, xb, rfl⟩
  obtain rfl := respSession_key_inj hss₁ hv₂ (Key.toTerm_injective e)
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
      WP hl(&aliceSession &c &(encode (pa : Term)) &(encode (g.exp pa)))
        {{ sessionRes
            (fun ras : List (Term × Term) =>
              commits γa q (keySet (selected (fun P => decide (P = g.exp pb)) ras)))
            (fun r : Term × Term =>
              iprop(⌜r.1 = g.exp pb⌝ → committed γbw r.2 ∗ owned .init r.2)) }} := by
  iintro #Hc #Hctx #Hhmqv #Hφ #Hpa #Hpb #Hspa #Hspb #Hled Hf
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %P #HP
  wp_pures
  iapply wp_fupd
  wp_apply wp_initiator c pa P gameN _ _
      (fun si => iprop(commits γa q (if decide (P = g.exp pb) then {(si.key : Term)} else ∅) ∗
        termToken si.initShare (⊤ \ ↑hmqvN)))
      (commits γa q ∅) $$ [Hf]
    with %r (⟨%rfl, Hf⟩ | ⟨%xa, %Xb, %rfl, #Hsess, ⟨Hf, Htok⟩, Hgift⟩)
  · iframe Hc Hctx Hhmqv Hφ Hpa HP
    isplit
    · iexact Hf
    · iintro %xa %Xb Htok
      by_cases hP : P = g.exp pb
      · simp only [decide_eq_true hP, ↓reduceIte]
        imod commit _ γa γaw q ↑(initSI pa xa P Xb).key $$ Hled Hf with ⟨Hf, #Hw⟩
        imodintro
        iframe Hf Htok
        iintro -
        iexact Hw
      · simp only [decide_eq_false hP, Bool.false_eq_true, ↓reduceIte]
        imodintro
        iframe Hf Htok
        iintro %heq
        exact absurd heq hP
  · wp_expr_simp
    wp_pures
    imodintro
    iexists none
    isplit
    · ipureintro; rfl
    dsimp only
    simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
    iexact Hf
  wp_expr_simp
  ihave Hrec : ◇ (⌜P = g.exp pb⌝ →
      committed γbw (initSI pa xa P Xb).key ∗ owned .init ↑(initSI pa xa P Xb).key)
    $$ [Hgift Htok]
  · by_cases hP : P = g.exp pb
    · have hst : (initSI pa xa P Xb).staticOf Role.init.swap = g.exp pb := hP
      ihave Hnc : compromised .init (initSI pa xa P Xb) -∗ ◇ False $$ []
      · iintro #Hcomp
        icases session_compromised $$ Hsess Hcomp with ⟨-, #Hl⟩
        imod Hl $$ %pb %hst Hpb with #Hp
        ihave Hf := Hspb $$ Hp
        imod Hf with ⟨⟩
      icases session_vetted $$ Hsess with (#Hcomp | %hvs)
      · imod Hnc $$ Hcomp with ⟨⟩
      icases Hgift with (#Hcomp | Hw)
      · imod Hnc $$ Hcomp with ⟨⟩
      imodintro
      iintro -
      isplitr [Htok]
      · iapply Hw
        ipureintro; rfl
      · iexists initSI pa xa P Xb
        isplit; · ipureintro; rfl
        isplit; · ipureintro; exact hvs
        iapply termToken_drop (by solve_ndisj) $$ Htok
    · imodintro
      iintro %heq
      exact absurd heq hP
  imod Hrec with Hrec
  wp_pures
  imodintro
  iexists some (P, ↑(initSI pa xa P Xb).key)
  isplit
  · ipureintro; rfl
  dsimp only
  iframe Hrec
  simp only [selected, List.filter_cons, List.filter_nil]
  split_ifs <;> simp only [List.map_cons, List.map_nil, keySet_singleton, keySet_nil] <;> iexact Hf

@[rocq_alias cryptis.examples.hmqv.games.agreement.wp_bob_session]
theorem wp_bobSession (c : Val) (γb γaw γbw : GName) (pa pb : Nonce) (q : Qp) :
    channel c -∗ cryptisCtx -∗ hmqvCtx -∗ gamePred γaw γbw pa pb -∗ hmqvKey pa -∗ hmqvKey pb -∗
      □ (isPublic (pa : Term) ↔ ▷ False) -∗ □ (isPublic (pb : Term) ↔ ▷ False) -∗
      ledger (gameN.@"bob") γb γbw -∗ commits γb q ∅ -∗
      WP hl(&bobSession &c &(encode (pb : Term)) &(encode (g.exp pb)))
        {{ sessionRes
            (fun rbs : List (Term × (Term × Bool)) =>
              commits γb q (keySet ((selected (fun P => decide (P = g.exp pa)) rbs).map Prod.fst)))
            (fun r : Term × (Term × Bool) =>
              iprop(⌜r.1 = g.exp pa⌝ →
                if r.2.2 then committed γaw r.2.1 ∗ owned .resp r.2.1 else True)) }} := by
  iintro #Hc #Hctx #Hhmqv #Hφ #Hpa #Hpb #Hspa #Hspb #Hled Hf
  wp_rec
  wp_pures
  wp_apply wp_responderListen c $$ [] with %X %P ⟨#HX, #HP⟩
  · iframe Hc Hctx
  wp_pures
  wp_apply wp_responderAccept c P X pb gameN _ _
      (fun si => iprop(commits γb q (if decide (P = g.exp pa) then {(si.key : Term)} else ∅) ∗
        termToken si.respShare (⊤ \ ↑hmqvN))) $$ [Hf]
    with %xb ⟨Hstate, Hf, Htok⟩
  · iframe Hc Hctx Hhmqv Hφ HP HX Hpb
    iintro %xb Htok
    by_cases hP : P = g.exp pa
    · simp only [decide_eq_true hP, ↓reduceIte]
      imod commit _ γb γbw q ↑(respSI P X pb xb).key $$ Hled Hf with ⟨Hf, #Hw⟩
      imodintro
      iframe Hf Htok
      iintro -
      iexact Hw
    · simp only [decide_eq_false hP, Bool.false_eq_true, ↓reduceIte]
      imodintro
      iframe Hf Htok
      iintro %heq
      exact absurd heq hP
  wp_pures
  wp_apply wp_sessionKey
  wp_pures
  wp_apply wp_responderFinish c P X pb xb gameN _ _ $$ [Hstate]
    with %r (%rfl | ⟨%rfl, #Hsess, Hgift⟩)
  · iframe Hc Hctx Hhmqv Hφ HP HX Hpb Hstate
  · wp_expr_simp
    wp_pures
    imodintro
    iexists some (P, (↑(respSI P X pb xb).key, false))
    isplit
    · ipureintro; rfl
    dsimp only
    isplitl [Hf]
    · simp only [selected, List.filter_cons, List.filter_nil]
      split_ifs <;> simp only [List.map_cons, List.map_nil, keySet_singleton, keySet_nil] <;>
        iexact Hf
    · iintro -
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
  ihave Hrec : ◇ (⌜P = g.exp pa⌝ →
      committed γaw (respSI P X pb xb).key ∗ owned .resp ↑(respSI P X pb xb).key)
    $$ [Hgift Htok]
  · by_cases hP : P = g.exp pa
    · have hst : (respSI P X pb xb).staticOf Role.resp.swap = g.exp pa := hP
      ihave Hnc : compromised .resp (respSI P X pb xb) -∗ ◇ False $$ []
      · iintro #Hcomp
        icases session_compromised $$ Hsess Hcomp with ⟨-, #Hl⟩
        imod Hl $$ %pa %hst Hpa with #Hp
        ihave Hf := Hspa $$ Hp
        imod Hf with ⟨⟩
      icases session_vetted $$ Hsess with (#Hcomp | %hvs)
      · imod Hnc $$ Hcomp with ⟨⟩
      icases Hgift with (#Hcomp | Hw)
      · imod Hnc $$ Hcomp with ⟨⟩
      imodintro
      iintro -
      isplitr [Htok]
      · iapply Hw
        ipureintro; rfl
      · iexists respSI P X pb xb
        isplit; · ipureintro; rfl
        isplit; · ipureintro; exact hvs
        iapply termToken_drop (by solve_ndisj) $$ Htok
    · imodintro
      iintro %heq
      exact absurd heq hP
  imod Hrec with Hrec
  wp_expr_simp
  wp_pures
  imodintro
  iexists some (P, (↑(respSI P X pb xb).key, true))
  isplit
  · ipureintro; rfl
  dsimp only
  simp only [↓reduceIte]
  iframe Hrec
  simp only [selected, List.filter_cons, List.filter_nil]
  split_ifs <;> simp only [List.map_cons, List.map_nil, keySet_singleton, keySet_nil] <;> iexact Hf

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
      (fun v => iprop(∃ ras : List (Term × Term), ⌜v = encode ras⌝ ∗
        commits γa 1 (keySet (selected (fun P => decide (P = g.exp pb)) ras)) ∗
        [∗list] r ∈ ras, ⌜r.1 = g.exp pb⌝ → committed γbw r.2 ∗ owned .init r.2))
      (fun v => iprop(∃ rbs : List (Term × (Term × Bool)), ⌜v = encode rbs⌝ ∗
        commits γb 1 (keySet ((selected (fun P => decide (P = g.exp pa)) rbs).map Prod.fst)) ∗
        [∗list] r ∈ rbs, ⌜r.1 = g.exp pa⌝ →
          if r.2.2 then committed γaw r.2.1 ∗ owned .resp r.2.1 else True))
    $$ [Hfa] [Hfb] with %v₁ %v₂ ⟨⟨%ras, %rfl, Hfa, Hrecsa⟩, ⟨%rbs, %rfl, Hfb, Hrecsb⟩⟩
  · wp_pures
    iapply wp_sessions c _
      (fun q (ras : List (Term × Term)) =>
        commits γa q (keySet (selected (fun P => decide (P = g.exp pb)) ras)))
      (fun r : Term × Term =>
        iprop(⌜r.1 = g.exp pb⌝ → committed γbw r.2 ∗ owned .init r.2))
      1 $$ Hc [] [] [] [Hfa]
    · iintro !> %q Hf
      simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
      iapply commits_split $$ Hf
    · iintro !> %q %ras₁ %ras₂ H₁ H₂
      rw [selected_append, keySet_append]
      iapply commits_join
      iframe H₁ H₂
    · iintro !> %q Hf
      simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
      wp_pures
      iapply wp_aliceSession $$ Hc Hctx Hhmqv Hφ Hpa Hpb Hspa Hspb Hleda Hf
    · simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
      iexact Hfa
  · wp_pures
    iapply wp_sessions c _
      (fun q (rbs : List (Term × (Term × Bool))) =>
        commits γb q (keySet ((selected (fun P => decide (P = g.exp pa)) rbs).map Prod.fst)))
      (fun r : Term × (Term × Bool) =>
        iprop(⌜r.1 = g.exp pa⌝ →
          if r.2.2 then committed γaw r.2.1 ∗ owned .resp r.2.1 else True))
      1 $$ Hc [] [] [] [Hfb]
    · iintro !> %q Hf
      simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
      iapply commits_split $$ Hf
    · iintro !> %q %rbs₁ %rbs₂ H₁ H₂
      rw [selected_append, List.map_append, keySet_append]
      iapply commits_join
      iframe H₁ H₂
    · iintro !> %q Hf
      simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
      wp_pures
      iapply wp_bobSession $$ Hc Hctx Hhmqv Hφ Hpa Hpb Hspa Hspb Hledb Hf
    · simp only [selected, List.filter_nil, List.map_nil, keySet_nil]
      iexact Hfb
  inext
  ihave Hrecsa := bigSepL_selected (fun P => P = g.exp pb)
    (fun k => iprop(committed γbw k ∗ owned .init k)) ras $$ Hrecsa
  ihave Hrecsb := bigSepL_selected (fun P => P = g.exp pa)
    (fun x : Term × Bool => iprop(if x.2 then committed γaw x.1 ∗ owned .resp x.1 else True))
    rbs $$ Hrecsb
  ihave Hrecsb := bigSepL_confirmed (fun k => iprop(committed γaw k ∗ owned .resp k)) _ $$ Hrecsb
  icases BigSepL.bigSepL_sep_eqv.mp $$ Hrecsa with ⟨#Hwa, Hownsa⟩
  icases BigSepL.bigSepL_sep_eqv.mp $$ Hrecsb with ⟨#Hwb, Hownsb⟩
  ihave %nda := owned_nodup .init _ $$ Hownsa
  ihave %ndb := owned_nodup .resp _ $$ Hownsb
  imod commits_full _ γa γaw _ _ $$ Hleda Hfa Hwb with %suba
  imod commits_full _ γb γbw _ _ $$ Hledb Hfb Hwa with %subb
  wp_pures
  wp_apply wp_select (fun P => decide (P = g.exp pb)) _ ras ?_ $$ [//] with -
  · intro P; iintro %Ψ - HΨ; wp_pures; wp_apply HL.wp_eqTerm; iapply HΨ $$ [//]
  wp_pures
  wp_apply wp_select (fun P => decide (P = g.exp pa)) _ rbs ?_ $$ [//] with -
  · intro P; iintro %Ψ - HΨ; wp_pures; wp_apply HL.wp_eqTerm; iapply HΨ $$ [//]
  wp_pures
  wp_apply wp_answered _ $$ [//] with -
  wp_pures
  wp_apply wp_confirmed _ $$ [//] with -
  wp_pures
  wp_apply Assert.wp_assert
  wp_apply wp_allIn _ _ (fun k hk => mem_keySet.mp (suba k hk)) $$ [//] with -
  wp_pures
  wp_apply wp_allIn _ _ (fun k hk => mem_keySet.mp (subb k hk)) $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ nda $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ ndb $$ [//] with -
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
