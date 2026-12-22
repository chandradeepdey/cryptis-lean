module

public import Iris.HeapLang.Lib.Par
public import Cryptis.Adequacy
public import Cryptis.Role
public import Cryptis.Tactics

/-! Secrecy game for Needham–Schroeder–Lowe (NSL).

```
A --> B: {nA; pkA}@pkB
B --> A: {nA; nB; pkB}@pkA
A --> B: {nB}@pkB
```

An initiator and a responder run in parallel against the attacker. When both complete with the
honest peer, the attacker submits a guess for the session key, and `nsl_secure` shows that the
guess matches neither side's key. -/

@[expose] public section

namespace CryptisExamples.NSLSecr

open Cryptis Iris Iris.BI Iris.HeapLang Iris.HeapLang.Par Iris.HeapLang.Spawn Iris.ProofMode
  Iris.ProgramLogic Language.Notation

/-- Initiator role of NSL, returning the session key `[nI, nR]`. -/
@[rocq_alias cryptis.examples.nsl_secr.init]
def init (N : Namespace) : Val := hl_val%
  λ c skI pkR,
    let nI := &HL.mkNonce #();
    let pkI := &HL.pkey skI;
    let m1 := &HL.aenc pkR &(encode (Term.ofNamespace (N.@"m1")))
      (&HL.termOfList (nI :: pkI :: []));
    &HL.send c m1;
    bind: m2 := &HL.adec skI &(encode (Term.ofNamespace (N.@"m2"))) (&HL.recv c) in
    bind: m2 := &HL.listOfTerm m2 in
    list_match [nI', nR, pkR'] := m2 in
    guard: &HL.eqTerm nI' nI && &HL.eqTerm pkR' pkR in
    let m3 := &HL.aenc pkR &(encode (Term.ofNamespace (N.@"m3"))) nR;
    &HL.send c m3;
    let k := &HL.termOfList (nI :: nR :: []);
    some(k)

/-- Responder role of NSL, returning `(pkI, [nI, nR])`. -/
@[rocq_alias cryptis.examples.nsl_secr.resp]
def resp (N : Namespace) : Val := hl_val%
  λ c skR,
    let pkR := &HL.pkey skR;
    bind: m1 := &HL.adec skR &(encode (Term.ofNamespace (N.@"m1"))) (&HL.recv c) in
    bind: m1 := &HL.listOfTerm m1 in
    list_match [nI, pkI] := m1 in
    guard: &HL.isAEncKey pkI in
    let nR := &HL.mkNonce #();
    let m2 := &HL.aenc pkI &(encode (Term.ofNamespace (N.@"m2")))
      (&HL.termOfList (nI :: nR :: pkR :: []));
    &HL.send c m2;
    bind: m3 := &HL.adec skR &(encode (Term.ofNamespace (N.@"m3"))) (&HL.recv c) in
    guard: &HL.eqTerm m3 nR in
    let k := &HL.termOfList (nI :: nR :: []);
    some((pkI, k))

/-- Secrecy game: run initiator and responder in parallel; if both complete with the honest peer,
receive a guess from the attacker and check that it differs from both session keys. -/
@[rocq_alias cryptis.examples.nsl_secr.game]
def game (N : Namespace) : Val := hl_val%
  λ c,
    let skI := &HL.mkAEncKey #();
    let skR := &HL.mkAEncKey #();
    let pkI := &HL.pkey skI;
    let pkR := &HL.pkey skR;
    &HL.send c pkI;
    &HL.send c pkR;
    let pkR' := &HL.recv c;
    guard: &HL.isAEncKey pkR' in
    let res := &(init N) c skI pkR' ‖ &(resp N) c skR;
    bind: sesskI := fst(res) in
    bind: resR := snd(res) in
    let pkI' := fst(resR);
    let sesskR := snd(resR);
    if &HL.eqTerm pkR pkR' && &HL.eqTerm pkI pkI' then
      let m := &HL.recv c;
      some((~ &HL.eqTerm m sesskI) && (~ &HL.eqTerm m sesskR))
    else some(#true)

section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- One of the two participants is compromised. -/
@[rocq_alias cryptis.examples.nsl_secr.corrupt]
noncomputable abbrev corrupt (skI skR : Key .aenc) : IProp GF :=
  iprop(isPublic skI ∨ isPublic skR)

@[rocq_alias cryptis.examples.nsl_secr.corrupt_persistent]
instance corrupt_persistent (skI skR : Key .aenc) : Persistent (corrupt (GF := GF) skI skR) :=
  inferInstance

@[rocq_alias cryptis.examples.nsl_secr.corruptE]
theorem corrupt_elim (skI skR : Key .aenc) :
    corrupt (GF := GF) skI skR -∗
    □ (isPublic skI ↔ ▷ False) -∗
    □ (isPublic skR ↔ ▷ False) -∗
    ▷ False := by
  iintro (#H | #H) #HsI #HsR
  · iapply HsI $$ H
  · iapply HsR $$ H

/-- Predicate for message 1: `nI` is public iff one of the participants is compromised. -/
@[rocq_alias cryptis.examples.nsl_secr.msg1_pred]
noncomputable abbrev msg1Pred (skR : Key .aenc) (m1 : Term) : IProp GF :=
  iprop(∃ (nI : Term) (skI : Key .aenc),
    ⌜m1 = Spec.ofList [nI, Spec.pkey skI]⌝ ∧
    (isPublic nI ↔ ▷ corrupt skI skR))

/-- Predicate for message 2: `nR` is public iff one of the participants is compromised. -/
@[rocq_alias cryptis.examples.nsl_secr.msg2_pred]
noncomputable abbrev msg2Pred (skI : Key .aenc) (m2 : Term) : IProp GF :=
  iprop(∃ (nI nR : Term) (skR : Key .aenc),
    ⌜m2 = Spec.ofList [nI, nR, Spec.pkey skR]⌝ ∧
    (isPublic nR ↔ ▷ corrupt skI skR))

/-- Message 3 needs no invariant. -/
@[rocq_alias cryptis.examples.nsl_secr.msg3_pred]
abbrev msg3Pred (_skR : Key .aenc) (_nR : Term) : IProp GF :=
  iprop(True)

/-- The encryption predicates of the protocol. -/
@[rocq_alias cryptis.examples.nsl_secr.nsl_ctx]
noncomputable abbrev nslCtx (N : Namespace) : IProp GF :=
  iprop(keyPred .aenc (N.@"m1") msg1Pred ∧
    keyPred .aenc (N.@"m2") msg2Pred ∧
    keyPred .aenc (N.@"m3") msg3Pred)

@[rocq_alias cryptis.examples.nsl_secr.nsl_ctx_persistent]
instance nslCtx_persistent (N : Namespace) : Persistent (nslCtx (GF := GF) N) :=
  inferInstance

@[rocq_alias cryptis.examples.nsl_secr.nsl_alloc]
theorem nslCtx_alloc (N : Namespace) {E₁ E₂ : CoPset} (h : ↑N ⊆ E₁) :
    sealPredToken .aenc E₁ ={E₂}=∗ nslCtx N ∗ sealPredToken .aenc (E₁ \ ↑N) := by
  iintro Htok
  rw [(sealPredToken_difference h).to_eq]
  icases Htok with ⟨Htok, Htok'⟩
  imod keyPred_set .aenc (N.@"m1") msg1Pred (by solve_ndisj) $$ Htok with ⟨#H1, Htok⟩
  imod keyPred_set .aenc (N.@"m2") msg2Pred (by solve_ndisj) $$ Htok with ⟨#H2, Htok⟩
  imod keyPred_set .aenc (N.@"m3") msg3Pred (by solve_ndisj) $$ Htok with ⟨#H3, -⟩
  imodintro
  unfold nslCtx
  iframe Htok' H1 H2 H3

set_option hygiene false in
/-- Return `none` from a failed run. -/
local macro "protocol_failure" : tactic =>
  `(tactic| ((try wp_pures); iapply Hpost $$ %none [//]))

@[rocq_alias cryptis.examples.nsl_secr.wp_init]
theorem wp_init (N : Namespace) (c : Val) (skI skR : Key .aenc) :
    {{ channel c ∗ cryptisCtx ∗ nslCtx N ∗ minted skI ∗ □ (isPublic skI ↔ ▷ False) ∗ minted skR }}
      hl(&(init N) &c &(encode skI) &(encode (Spec.pkey skR)))
    {{ (okS : Option Term), RET encode okS;
      match okS with
      | some kS => minted kS ∗ □ (□ (isPublic skR ↔ ▷ False) → isPublic kS → ▷ ▷ False)
      | none => iprop(True) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨#H1, #H2, #H3⟩, #HmI, #HsI, #HmR⟩ Hpost
  ihave #HpI := (isPublic_pkey_aenc skI).mpr $$ HmI
  wp_rec
  wp_pures
  wp_apply HL.wp_mkNonce (fun _ => corrupt skI skR) (fun _ => iprop(False)) $$ Hctx
    with %nI #HmnI #HsnI - - -
  simp only [later_intuitionistically_eq]
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_list
  wp_term_of_list
  wp_apply HL.wp_aenc skR (N.@"m1") (Spec.ofList [↑nI, Spec.pkey skI]) msg1Pred
    $$ H1 HmR [] [] with %m1 #Hm1
  · simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
    iframe HmnI HmI
  · iright
    isplit
    · iintro !>
      iexists ↑nI, skI
      iframe HsnI
      ipureintro; rfl
    · iintro !> #HpskR
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iframe HpI
      iapply HsnI
      inext
      iright
      iexact HpskR
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm1
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m2 #Hm2
  wp_apply HL.wp_adec skI (N.@"m2") m2 msg2Pred $$ H2 Hm2
  isplit
  on_goal 2 => protocol_failure
  iintro %m2 #Hmm2 #Hinv2
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match nI' nR pkR'
  on_goal 2 => protocol_failure
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst nI'
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst pkR'
  icases (minted_ofList _).mp $$ Hmm2 with ⟨-, #HmnR, -⟩
  ihave #HsnR : □ (isPublic nR ↔ ▷ corrupt skI skR) $$ [#]
  · iintro !>
    icases Hinv2 with (#Hp | ⟨#Hinv2, -⟩)
    · icases (isPublic_ofList _).mp $$ Hp with ⟨#HpnI, #HpnR, -⟩
      isplit
      · iintro -; iapply HsnI $$ HpnI
      · iintro -; iexact HpnR
    · icases Hinv2 with ⟨%nI', %nR', %skR', %e, #HsnR⟩
      simp [Key.pkey_injective.eq_iff] at e
      obtain ⟨-, rfl, rfl⟩ := e
      iexact HsnR
  wp_pures
  wp_apply HL.wp_aenc skR (N.@"m3") nR msg3Pred $$ H3 HmR HmnR [] with %m3 #Hm3
  · iright
    isplit
    · iintro !>; itrivial
    · iintro !> #HpskR
      iapply HsnR
      inext
      iright
      iexact HpskR
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm3
  wp_pures
  wp_list
  wp_term_of_list
  wp_pures
  imodintro
  iapply Hpost $$ %(some (Spec.ofList [↑nI, nR]))
  simp only [minted_ofList_cons_cons, minted_ofList_singleton]
  iframe HmnI HmnR
  iintro !> #HsR #Hpk
  icases (isPublic_ofList _).mp $$ Hpk with ⟨#HpnI, -⟩
  ihave #Hcor := HsnI $$ HpnI
  inext
  iapply corrupt_elim skI skR $$ Hcor HsI HsR

@[rocq_alias cryptis.examples.nsl_secr.wp_resp]
theorem wp_resp (N : Namespace) (c : Val) (skR : Key .aenc) :
    {{ channel c ∗ cryptisCtx ∗ nslCtx N ∗ minted skR ∗ □ (isPublic skR ↔ ▷ False) }}
      hl(&(resp N) &c &(encode skR))
    {{ (or : Option (Term × Term)), RET encode or;
      match or with
      | some (pkI, kS) =>
        ∃ skI : Key .aenc,
          ⌜pkI = Spec.pkey skI⌝ ∗ minted skI ∗ minted kS ∗
          □ (□ (isPublic skI ↔ ▷ False) → isPublic kS → ▷ ▷ False)
      | none => iprop(True) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨#H1, #H2, #H3⟩, #HmR, #HsR⟩ Hpost
  ihave #HpR := (isPublic_pkey_aenc skR).mpr $$ HmR
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m1 #Hm1
  wp_apply HL.wp_adec skR (N.@"m1") m1 msg1Pred $$ H1 Hm1
  isplit
  on_goal 2 => protocol_failure
  iintro %m1 #Hmm1 #Hinv1
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match nI pkI
  on_goal 2 => protocol_failure
  icases (minted_ofList _).mp $$ Hmm1 with ⟨#HmnI, #HmpkI, -⟩
  wp_apply HL.wp_isAEncKey pkI $$ HmpkI
  isplit
  on_goal 2 => protocol_failure
  iintro %skI %rfl #HmI
  wp_pures
  ihave #HsnI : □ (▷ corrupt skI skR → isPublic nI) $$ [#]
  · iintro !>
    icases Hinv1 with (#Hp | ⟨#Hinv1, -⟩)
    · icases (isPublic_ofList _).mp $$ Hp with ⟨#HpnI, -⟩
      iintro -; iexact HpnI
    · icases Hinv1 with ⟨%nI', %skI', %e, #HsnI⟩
      simp [Key.pkey_injective.eq_iff] at e
      obtain ⟨rfl, rfl⟩ := e
      iintro #Hfail
      iapply HsnI $$ Hfail
  wp_apply HL.wp_mkNonce (fun _ => corrupt skI skR) (fun _ => iprop(False)) $$ Hctx
    with %nR #HmnR #HsnR - - -
  simp only [later_intuitionistically_eq]
  wp_pures
  wp_list
  wp_term_of_list
  wp_apply HL.wp_aenc skI (N.@"m2") (Spec.ofList [nI, ↑nR, Spec.pkey skR]) msg2Pred
    $$ H2 HmI [] [] with %m2 #Hm2
  · simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
    iframe HmnI HmnR HmR
  · iright
    isplit
    · iintro !>
      iexists nI, ↑nR, skR
      iframe HsnR
      ipureintro; rfl
    · iintro !> #HpskI
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iframe HpR
      isplit
      · iapply HsnI; inext; ileft; iexact HpskI
      · iapply HsnR; inext; ileft; iexact HpskI
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm2
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m3 #Hm3
  wp_apply HL.wp_adec skR (N.@"m3") m3 msg3Pred $$ H3 Hm3
  isplit
  on_goal 2 => protocol_failure
  iintro %m3 - -
  wp_pures
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst m3
  wp_pures
  wp_list
  wp_term_of_list
  wp_pures
  imodintro
  iapply Hpost $$ %(some (Spec.pkey skI, Spec.ofList [nI, ↑nR]))
  iexists skI
  isplitr
  · ipureintro; rfl
  simp only [minted_ofList_cons_cons, minted_ofList_singleton]
  iframe HmI HmnI HmnR
  iintro !> #HsI #Hpk
  icases (isPublic_ofList _).mp $$ Hpk with ⟨-, #HpnR, -⟩
  ihave #Hcor := HsnR $$ HpnR
  inext
  iapply corrupt_elim skI skR $$ Hcor HsI HsR

variable [SpawnG GF]

@[rocq_alias cryptis.examples.nsl_secr.wp_game]
theorem wp_game (N : Namespace) (c : Val) :
    cryptisCtx -∗
    channel c -∗
    sealPredToken .aenc ⊤ -∗
    WP hl(&(game N) &c) {{ v, ⌜v = hl_val(none()) ∨ v = hl_val(some(#true))⌝ }} := by
  iintro #Hctx #Hc Htok
  wp_rec
  wp_pures
  imod nslCtx_alloc N CoPset.subseteq_top $$ Htok with ⟨#Hnsl, -⟩
  wp_apply HL.wp_mkAEncKey $$ Hctx with %skI #HmI HsecI -
  wp_pures
  wp_apply HL.wp_mkAEncKey $$ Hctx with %skR #HmR HsecR -
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  imod freeze_secret _ $$ HsecI with #HsI
  imod freeze_secret _ $$ HsecR with #HsR
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_aenc skI).mpr $$ HmI
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_aenc skR).mpr $$ HmR
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %pkR' #HpkR'
  wp_pures
  wp_apply HL.wp_isAEncKey pkR' $$ []
  · iapply isPublic_minted $$ HpkR'
  isplit
  on_goal 2 =>
    wp_pures
    ipureintro
    left; rfl
  iintro %skR' %rfl #HmR'
  wp_pures
  wp_bind (&par _ _)
  wp_apply wp_par
    (fun v => iprop(∃ a : Option Term, ⌜v = encode a⌝ ∗
      match a with
      | some kS => minted kS ∗ □ (□ (isPublic skR' ↔ ▷ False) → isPublic kS → ▷ ▷ False)
      | none => iprop(True)))
    (fun v => iprop(∃ b : Option (Term × Term), ⌜v = encode b⌝ ∗
      match b with
      | some (pkI, kS) => ∃ skI' : Key .aenc,
          ⌜pkI = Spec.pkey skI'⌝ ∗ minted skI' ∗ minted kS ∗
          □ (□ (isPublic skI' ↔ ▷ False) → isPublic kS → ▷ ▷ False)
      | none => iprop(True)))
    $$ [] []
  · wp_apply wp_init N c skI skR' $$ [] with %a Ha
    · iframe Hc Hctx Hnsl HmI HsI HmR'
    iexists a
    iframe Ha
    ipureintro; rfl
  · wp_apply wp_resp N c skR $$ [] with %b Hb
    · iframe Hc Hctx Hnsl HmR HsR
    iexists b
    iframe Hb
    ipureintro; rfl
  iintro %v1 %v2 ⟨⟨%a, %rfl, H1⟩, ⟨%b, %rfl, H2⟩⟩
  inext
  wp_pures
  cases a with
  | none =>
    wp_expr_simp
    wp_pures
    ipureintro; left; rfl
  | some sI =>
    wp_expr_simp
    wp_pures
    cases b with
    | none =>
      wp_expr_simp
      wp_pures
      ipureintro; left; rfl
    | some p =>
      rcases p with ⟨pkI', sR⟩
      wp_expr_simp
      wp_pures
      icases H1 with ⟨#HmSI, #HsecI⟩
      icases H2 with ⟨%skI', %rfl, #HmI', #HmSR, #HsecR⟩
      wp_eq_term eR
      · obtain rfl := Key.pkey_injective eR
        wp_pures
        wp_eq_term eI
        · obtain rfl := Key.pkey_injective eI
          wp_pures
          wp_apply HL.wp_recv $$ Hc with %m #Hpm
          by_cases hmI : m = sI
          · subst hmI
            ihave Hcontra := HsecI $$ HsR Hpm
            wp_pures
            wp_bind (&HL.eqTerm _ _)
            wp_apply HL.wp_eqTerm
            wp_pures
            icases Hcontra with ⟨⟩
          · by_cases hmR : m = sR
            · subst hmR
              ihave Hcontra := HsecR $$ HsI Hpm
              wp_pures
              wp_bind (&HL.eqTerm _ _)
              wp_apply HL.wp_eqTerm
              simp only [hmI, decide_false]
              wp_pures
              icases Hcontra with ⟨⟩
            · wp_pures
              wp_bind (&HL.eqTerm _ _)
              wp_apply HL.wp_eqTerm
              simp only [hmI, decide_false]
              wp_pures
              wp_bind (&HL.eqTerm _ _)
              wp_apply HL.wp_eqTerm
              simp only [hmR, decide_false]
              wp_pures
              ipureintro; right; rfl
        · wp_pures
          ipureintro; right; rfl
      · wp_pures
        ipureintro; right; rfl

end

#rocq_ignore cryptis.examples.nsl_secr.F
  "Subsumed by BundledGFunctors typeclass synthesis: nsl_secure holds for any suitable GF"

/-- Whenever both roles complete with the honest peer, the attacker cannot guess either session
key. -/
@[rocq_alias cryptis.examples.nsl_secr.nsl_secure]
theorem nsl_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF] [SpawnG GF]
    {σ₁ σ₂ : State} {v : Val} {ts : List Exp}
    (h : ([hl(&HL.runNetwork &(game nroot))], σ₁) -·->ₜₚ* (Exp.val v :: ts, σ₂)) :
    v = hl_val(none()) ∨ v = hl_val(some(#true)) := by
  refine (cryptis_adequacy (GF := GF) (game nroot) σ₁
    (fun v => v = hl_val(none()) ∨ v = hl_val(some(#true))) fun c => ?_).adequate_result
    ts σ₂ v h
  iintro #Hctx #Hc ⟨Htok, -⟩
  iapply wp_game $$ Hctx Hc Htok

end CryptisExamples.NSLSecr
