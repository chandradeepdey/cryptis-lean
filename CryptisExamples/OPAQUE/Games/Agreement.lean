module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import Iris.HeapLang.Lib.Par
public import CryptisExamples.AgreementLib
public import CryptisExamples.OPAQUE.Games.Base

/-! Injective agreement for OPAQUE.

Alice, the client, and Bob, the server, run sessions in parallel until the attacker tells each of
them to stop. Bob serves two users: Alice, and one whose password the attacker knows. He answers
whichever user the first message claims, but only keeps track of the sessions with Alice: he records
the result of each as soon as he has answered, noting whether Alice confirmed it. Alice records the
result of each of her sessions. Once all sessions are over, every result that Bob saw confirmed must
be one of Alice's, each of Alice's results must be one that Bob recorded, and neither Alice's
results nor Bob's confirmed ones may repeat. -/

@[expose] public section

namespace CryptisExamples.OPAQUE.Agreement

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  BigSepM Term Iris.Std
open CryptisExamples CryptisExamples.AgreementLib CryptisExamples.OPAQUE
  CryptisExamples.OPAQUE.Games

/-- The namespace of the game. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.gameN]
def gameN : Namespace := nroot.@"game"

/-- Alice's user name is `Term.int 0`, and the attacker's is `Term.int 1`. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.pw_of]
def pwOf (pwA pwE uid : Term) : Term :=
  if uid = Term.int 0 then pwA else pwE

/-- Alice records all of her sessions. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.alice_session]
def aliceSession : Val := hl_val%
  λ c pw, &Client.session &(encode (Term.int 0)) c pw

/-- The user name of a session result. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.result_uid]
def resultUid : Val := hl_val%
  λ r,
    bind: l := &HL.listOfTerm r in
    list_match [uid, _sk] := l in
    some(uid)

/-- Bob answers any user, but only records the sessions with Alice, along with whether she
confirmed them. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.bob_session]
noncomputable def bobSession : Val := hl_val%
  λ c lk db,
    bind: st := &lockedAccept lk db c in
    let r := &Server.result st;
    bind: uid := &resultUid r in
    if &HL.eqTerm uid &(encode (Term.int 0)) then
      let fin := &Server.finish c st;
      some((r, match fin with | none() => #false | some(_x) => #true))
    else
      (&Server.finish c st;
       none())

/-- Set up Alice's and the attacker's accounts, run Alice's and Bob's sessions in parallel, and
check their records. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.game]
noncomputable def game : Val := hl_val%
  λ c,
    let pw_a := &mkPassword #();
    let pw_e := &mkPassword #();
    &HL.send c pw_e;
    let db := &AList.Impure.new #();
    &register db &(encode (Term.int 0)) pw_a;
    &register db &(encode (Term.int 1)) pw_e;
    let lk := &newServerLock #();
    let res := (&sessions c (λ _, &aliceSession c pw_a) ‖
      &sessions c (λ _, &bobSession c lk db));
    let ks_a := fst(res);
    let ans_b := &answered (snd(res));
    let conf_b := &confirmed (snd(res));
    assert(&allIn conf_b ks_a && &allIn ks_a ans_b && &noDups ks_a && &noDups conf_b)

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

/-- What a party receives from its peer: the peer's commitment to the result. Bob only commits in
the sessions that he runs with Alice. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.agree_pred]
abbrev agreePred [CommitG GF] (γaw γbw : GName) (si : SessInfo) : Role → IProp GF
  | .resp => committed γaw si.result
  | .init => iprop(⌜si.uid = Term.int 0⌝ → committed γbw si.result)

variable [CryptisGS GF]

/-- A result of a session of role `rl`, owned through the session's share. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.owned]
abbrev owned (rl : Role) (r : Term) : IProp GF :=
  iprop(∃ si : SessInfo, ⌜r = si.result⌝ ∗ ⌜sessionOf rl si⌝ ∗ termToken (shareOf rl si) ↑gameN)

@[rocq_alias cryptis.examples.opaque.games.agreement.owned_excl]
theorem owned_excl (rl : Role) (r : Term) : owned (GF := GF) rl r -∗ owned rl r -∗ False := by
  iintro ⟨%si₁, %rfl, %hs₁, Htok₁⟩ ⟨%si₂, %e, %hs₂, Htok₂⟩
  have ek : si₁.key = si₂.key := by
    have h := Spec.ofList_inj.mp e
    simp only [List.cons.injEq, and_true] at h
    exact h.2
  rw [shareOf_key_inj hs₁ hs₂ ek]
  icases termToken_disj $$ Htok₁ Htok₂ with %h
  ipureintro
  exact (nclose_non_empty gameN) (LawfulSet.ext fun x => ⟨fun hx => absurd ⟨hx, hx⟩ (h x),
    fun hx => absurd hx LawfulSet.mem_empty⟩)

@[rocq_alias cryptis.examples.opaque.games.agreement.owned_NoDup]
theorem owned_nodup (rl : Role) (ks : List Term) :
    ([∗list] r ∈ ks, owned (GF := GF) rl r) -∗ ⌜ks.Nodup⌝ := by
  iapply excl_nodup (owned rl) ks
  iintro !> %r
  iapply owned_excl

omit [CryptisGS GF] in
@[rocq_alias cryptis.examples.opaque.games.agreement.wp_result_uid]
theorem wp_resultUid (si : SessInfo) :
    {{ True }}
      hl(&resultUid &(encode si.result))
    {{ RET encode (some si.uid); True }} := by
  iintro %Φ - HΦ
  wp_rec
  wp_apply HL.wp_listOfTerm
  rw [Spec.toList_ofList]
  simp only [encode_some]; wp_expr_simp; wp_pures
  wp_list_match uid sk with hlistEq
  · simp only [List.cons.injEq, and_true] at hlistEq
    obtain ⟨rfl, rfl⟩ := hlistEq
    wp_pures
    iapply HΦ $$ [//]
  · simp at hlistEq

variable [OpaqueGS GF] [CommitG GF]

@[rocq_alias cryptis.examples.opaque.games.agreement.wp_alice_session]
theorem wp_aliceSession (c : Val) (γa γaw γbw : GName) (pwA : Term) (q : Qp) :
    channel c -∗ cryptisCtx -∗ opaqueCtx -∗
      opaquePred (agreePred γaw γbw) (fun _ => iprop(False)) -∗
      minted pwA -∗ □ (isPublic pwA ↔ ▷ False) -∗
      inv (gameN.@"file") (fileSecret pwA) -∗
      ledger (gameN.@"alice") γa γaw -∗ commits γa q ∅ -∗
      WP hl(&aliceSession &c &(encode pwA))
        {{ sessionRes
            (fun ks : List Term => commits γa q (keySet ks))
            (fun r : Term => iprop(owned .init r ∗ committed γbw r)) }} := by
  iintro #Hc #Hctx #Hoctx #Hpred #Hmpw #Hspa #HinvF #Hled Hf
  wp_rec; wp_pures
  ihave #Hpuid : isPublic (Term.int 0) $$ []
  · exact true_intro.trans (isPublic_int 0).mpr
  iapply wp_fupd
  wp_apply wp_client_session (Term.int 0) pwA c (agreePred γaw γbw) (fun _ => iprop(False))
      (fun si => iprop(commits γa q {si.result} ∗ termToken si.blind (⊤ \ ↑opN)))
      (commits γa q ∅) $$ [Hf]
    with %r (⟨%rfl, Hf⟩ | ⟨%si, %rfl, ⟨%heUid, -⟩, #Hsess, ⟨Hf, Htok⟩, Hgift⟩)
  · iframe Hctx Hoctx Hpred Hc Hpuid Hmpw
    isplit
    · iexact Hf
    · iintro %si Htok
      imod commit _ γa γaw q si.result $$ Hled Hf with ⟨Hf, #Hw⟩
      imodintro
      iframe Hf Htok Hw
  · imodintro
    iexists none
    isplit; · ipureintro; rfl
    dsimp only
    rw [keySet_nil]
    iexact Hf
  · ihave Hw : |={⊤}=> committed γbw si.result $$ [Hgift]
    · icases Hgift with (#Hcomp | Hw)
      · icases session_compromised $$ Hsess Hcomp with ⟨-, (#Hp | ⟨-, #Hst⟩)⟩
        · icases Hspa with ⟨#Hspa₁, -⟩
          ihave #Hf := Hspa₁ $$ Hp
          imod Hf with ⟨⟩
        · iinv HinvF with >Hsfile
          icases fileSecret_impersonable $$ Hsfile Hst with ⟨⟩
      · imodintro
        iapply Hw
        ipureintro; exact heUid
    imod Hw with #Hw
    imodintro
    iexists some si.result
    isplit; · ipureintro; rfl
    dsimp only
    rw [keySet_singleton]
    iframe Hf Hw
    iexists si
    isplit; · ipureintro; rfl
    isplit; · ipureintro; trivial
    iapply termToken_drop _ $$ Htok
    have hd : ↑gameN ## ↑opN := by solve_ndisj
    intro x hx
    exact LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top x hx, fun ho => hd x ⟨hx, ho⟩⟩

@[rocq_alias cryptis.examples.opaque.games.agreement.wp_bob_session]
theorem wp_bobSession [TicketLock.TicketLockG GF] (c : Val) (γb γaw γbw : GName)
    (lk db : Val) (alist : Cryptis.TermMap Val) (pwA pwE : Term) (q : Qp) :
    channel c -∗ cryptisCtx -∗ opaqueCtx -∗
      opaquePred (agreePred γaw γbw) (fun _ => iprop(False)) -∗
      serverLock lk db (pwOf pwA pwE) alist -∗ opaqueDB (pwOf pwA pwE) alist -∗
      □ (isPublic pwA ↔ ▷ False) -∗
      ledger (gameN.@"bob") γb γbw -∗ commits γb q ∅ -∗
      WP hl(&bobSession &c &lk &db)
        {{ sessionRes
            (fun rs : List (Term × Bool) => commits γb q (keySet (rs.map Prod.fst)))
            (fun x : Term × Bool =>
              iprop(if x.2 then committed γaw x.1 ∗ owned .resp x.1 else True)) }} := by
  iintro #Hc #Hctx #Hoctx #Hpred #Hlock #Hodb #Hspa #Hled Hf
  wp_rec; wp_pures
  wp_apply wp_lockedAccept lk db c (pwOf pwA pwE) alist (agreePred γaw γbw)
      (fun _ => iprop(False))
      (fun si => iprop((if si.uid = Term.int 0 then commits γb q {si.result} else commits γb q ∅) ∗
        termToken si.sshare (⊤ \ ↑opN)))
      (commits γb q ∅) $$ [Hf]
    with %v (⟨%rfl, Hf⟩ | ⟨%si, %rfl, %hss, -, Hst, ⟨Hf, Htok⟩⟩)
  · iframe Hctx Hoctx Hpred Hc Hlock Hodb
    isplit
    · iexact Hf
    · iintro %si Htok
      by_cases heUid : si.uid = Term.int 0
      · simp only [heUid, ↓reduceIte]
        imod commit _ γb γbw q si.result $$ Hled Hf with ⟨Hf, #Hw⟩
        imodintro
        iframe Hf Htok
        iintro -
        iexact Hw
      · simp only [heUid, ↓reduceIte]
        imodintro
        iframe Hf Htok
        iintro %heq
        exact absurd heq heUid
  · wp_pures
    imodintro
    iexists none
    isplit; · ipureintro; rfl
    dsimp only
    simp only [List.map_nil, keySet_nil]
    iexact Hf
  · wp_pures
    wp_apply wp_server_result si $$ [//] with -
    wp_pures
    wp_apply wp_resultUid si $$ [//] with -
    wp_pures
    wp_eq_term heUid
    · simp only [heUid, ↓reduceIte]
      wp_pures
      wp_apply wp_server_finish c (pwOf pwA pwE) si (agreePred γaw γbw) (fun _ => iprop(False))
        $$ [Hst] with %r (⟨%rfl⟩ | ⟨%rfl, #Hsess, Hgift⟩)
      · iframe Hctx Hoctx Hpred Hc Hst
      · simp only [encode_none]; wp_expr_simp; wp_pures
        imodintro
        iexists some (si.result, false)
        isplit; · ipureintro; rfl
        dsimp only
        simp only [List.map_cons, List.map_nil, keySet_singleton, Bool.false_eq_true, ↓reduceIte]
        isplitl [Hf]
        · iexact Hf
        · itrivial
      · have hpw : pwOf pwA pwE si.uid = pwA := by simp [pwOf, heUid]
        rw [hpw] at *
        ihave #Hnc : □ (compromised .resp si -∗ ◇ False) $$ []
        · iintro !> #Hcomp
          icases session_compromised $$ Hsess Hcomp with ⟨-, (#Hp | ⟨%h, -⟩)⟩
          · icases Hspa with ⟨#Hspa₁, -⟩
            ihave #Hf := Hspa₁ $$ Hp
            imod Hf with ⟨⟩
          · exact Role.noConfusion h
        ihave Hw : ◇ committed γaw si.result $$ [Hgift]
        · icases Hgift with (#Hcomp | Hw)
          · imod Hnc $$ Hcomp with ⟨⟩
          · imodintro; iexact Hw
        imod Hw with #Hw
        icases session_vetted $$ Hsess with (#Hcomp | %hvs)
        · imod Hnc $$ Hcomp with ⟨⟩
        ihave Hown : owned .resp si.result $$ [Htok]
        · iexists si
          isplit; · ipureintro; rfl
          isplit; · ipureintro; exact hvs
          iapply termToken_drop _ $$ Htok
          have hd : ↑gameN ## ↑opN := by solve_ndisj
          intro x hx
          exact LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top x hx, fun ho => hd x ⟨hx, ho⟩⟩
        simp only [encode_some]; wp_expr_simp; wp_pures
        imodintro
        iexists some (si.result, true)
        isplit; · ipureintro; rfl
        dsimp only
        simp only [List.map_cons, List.map_nil, keySet_singleton, ↓reduceIte]
        iframe Hf Hw Hown
    · simp only [heUid, ↓reduceIte]
      wp_pures
      wp_apply wp_server_finish c (pwOf pwA pwE) si (agreePred γaw γbw) (fun _ => iprop(False))
        $$ [Hst] with %r -
      · iframe Hctx Hoctx Hpred Hc Hst
      wp_pures
      imodintro
      iexists none
      isplit; · ipureintro; rfl
      dsimp only
      simp only [List.map_nil, keySet_nil]
      iexact Hf

@[rocq_alias cryptis.examples.opaque.games.agreement.wp_game]
theorem wp_game [Spawn.SpawnG GF] [TicketLock.TicketLockG GF] (c : Val) :
    cryptisCtx -∗ channel c -∗ opaqueCtx -∗ opaqueToken -∗ WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #Hoctx Htok
  wp_rec; wp_pures
  wp_apply wp_mkPassword $$ Hctx with %pwA ⟨#Hmpa, Hspa, Hsfa, HtokA⟩
  wp_pures
  wp_apply wp_mkPassword $$ Hctx with %pwE ⟨#Hmpe, Hspe, -, HtokE⟩
  wp_pures
  imod freeze_secret _ $$ Hspa with #Hspa
  imod inv_alloc (gameN.@"file") ⊤ (fileSecret (pwA : Term)) $$ [Hsfa] with #HinvF
  · inext; iexact Hsfa
  imod secret_isPublic _ $$ Hspe with #Hppe
  wp_apply HL.wp_send $$ Hc Hppe
  wp_pures
  imod ledger_alloc (GF := GF) (gameN.@"alice") with ⟨%γa, %γaw, #Hleda, Hfa⟩
  imod ledger_alloc (GF := GF) (gameN.@"bob") with ⟨%γb, %γbw, #Hledb, Hfb⟩
  imod opaquePred_set (agreePred γaw γbw) (fun _ => iprop(False)) $$ Htok with #Hpred
  let pw : Term → Term := pwOf (pwA : Term) (pwE : Term)
  wp_apply AList.Impure.wp_empty ⊤ $$ [//] with %db Hdb
  wp_pures
  ihave #Hp0 : isPublic (Term.int 0) $$ []
  · exact true_intro.trans (isPublic_int 0).mpr
  ihave #Hp1 : isPublic (Term.int 1) $$ []
  · exact true_intro.trans (isPublic_int 1).mpr
  wp_apply wp_register db (∅ : Cryptis.TermMap Val) pw (Term.int 0) (pwA : Term)
      (by simp) (by simp [pw, pwOf]) $$ [HtokA Hdb] with %fileA ⟨-, Hdb, Hlogs, #Hodb⟩
  · iframe Hctx Hoctx Hp0 Hmpa HtokA Hdb
    unfold opaqueLogs opaqueDB
    rw [(bigSepM_empty).to_eq, (bigSepM_empty).to_eq]
    isplit <;> itrivial
  wp_pures
  have hFresh1 : ((∅ : Cryptis.TermMap Val).insert (Term.int 0) (encode fileA))[Term.int 1]? =
      none := by
    simp
  have hPw1 : pw (Term.int 1) = (pwE : Term) := by simp [pw, pwOf]
  wp_apply wp_register db _ pw (Term.int 1) (pwE : Term) hFresh1 hPw1
      $$ [HtokE Hdb Hlogs] with %fileE ⟨-, Hdb, Hlogs, #Hodb'⟩
  · iframe Hctx Hoctx Hp1 Hmpe HtokE Hdb Hlogs Hodb
  wp_pures
  wp_apply wp_newServerLock db pw _ $$ [Hdb Hlogs] with %lk #Hlock
  · iframe Hdb Hlogs
  wp_pures
  wp_apply Par.wp_par
      (fun v => iprop(∃ ks : List Term, ⌜v = encode ks⌝ ∗ commits γa 1 (keySet ks) ∗
        [∗list] r ∈ ks, owned .init r ∗ committed γbw r))
      (fun v => iprop(∃ rs : List (Term × Bool), ⌜v = encode rs⌝ ∗
        commits γb 1 (keySet (rs.map Prod.fst)) ∗
        [∗list] x ∈ rs, if x.2 then committed γaw x.1 ∗ owned .resp x.1 else True))
    $$ [Hfa] [Hfb] with %v₁ %v₂ ⟨⟨%ksA, %rfl, Hfa, HownsA⟩, ⟨%rs, %rfl, Hfb, HownsB⟩⟩
  · wp_pures
    iapply wp_sessions c _
      (fun q (ks : List Term) => commits γa q (keySet ks))
      (fun r : Term => iprop(owned .init r ∗ committed γbw r))
      1 $$ Hc [] [] [] [Hfa]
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
      iapply wp_aliceSession $$ Hc Hctx Hoctx Hpred Hmpa Hspa HinvF Hleda Hf
    · rw [keySet_nil]
      iexact Hfa
  · wp_pures
    iapply wp_sessions c _
      (fun q (rs : List (Term × Bool)) => commits γb q (keySet (rs.map Prod.fst)))
      (fun x : Term × Bool =>
        iprop(if x.2 then committed γaw x.1 ∗ owned .resp x.1 else True))
      1 $$ Hc [] [] [] [Hfb]
    · iintro !> %q Hf
      simp only [List.map_nil, keySet_nil]
      iapply commits_split $$ Hf
    · iintro !> %q %rs₁ %rs₂ H₁ H₂
      rw [List.map_append, keySet_append]
      iapply commits_join
      iframe H₁ H₂
    · iintro !> %q Hf
      simp only [List.map_nil, keySet_nil]
      wp_pures
      iapply wp_bobSession $$ Hc Hctx Hoctx Hpred Hlock Hodb' Hspa Hledb Hf
    · simp only [List.map_nil, keySet_nil]
      iexact Hfb
  inext
  ihave HownsB := bigSepL_confirmed (fun k => iprop(committed γaw k ∗ owned .resp k)) rs $$ HownsB
  icases BigSepL.bigSepL_sep_eqv.mp $$ HownsA with ⟨HownsA, #HwsA⟩
  icases BigSepL.bigSepL_sep_eqv.mp $$ HownsB with ⟨#HwsB, HownsB⟩
  ihave %ndA := owned_nodup .init _ $$ HownsA
  ihave %ndB := owned_nodup .resp _ $$ HownsB
  imod commits_full _ γa γaw _ _ $$ Hleda Hfa HwsB with %subA
  imod commits_full _ γb γbw _ _ $$ Hledb Hfb HwsA with %subB
  wp_pures
  wp_apply wp_answered _ $$ [//] with -
  wp_pures
  wp_apply wp_confirmed _ $$ [//] with -
  wp_pures
  wp_apply Assert.wp_assert
  wp_apply wp_allIn _ _ (fun r hr => mem_keySet.mp (subA r hr)) $$ [//] with -
  wp_pures
  wp_apply wp_allIn _ _ (fun r hr => mem_keySet.mp (subB r hr)) $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ ndA $$ [//] with -
  wp_pures
  wp_apply wp_noDups _ ndB $$ [//] with -
  isplit
  · ipureintro; rfl
  · inext; itrivial

end

#rocq_ignore cryptis.examples.opaque.games.agreement.F
  "Subsumed by BundledGFunctors typeclass synthesis: opaque_agreement holds for any suitable GF"

/-- The agreement game never gets stuck: the sessions that Bob completes with Alice match hers
injectively. -/
@[rocq_alias cryptis.examples.opaque.games.agreement.opaque_agreement]
theorem opaque_agreement {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [Spawn.SpawnG GF] [TicketLock.TicketLockG GF] [OpaqueGpreS GF] [CommitG GF]
    {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, Hsenc, Hhash⟩
  imod opaqueGS_alloc CoPset.subseteq_top $$ Hhash Hsenc with ⟨%_, #Hoctx, Htok, -, -⟩
  iapply wp_game $$ Hctx Hc Hoctx Htok

end CryptisExamples.OPAQUE.Agreement
