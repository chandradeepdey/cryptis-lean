module

public import Cryptis.Role
public import Cryptis.Tactics

/-! A signed three-message challenge-response protocol.

```
A --> B: nA, pk(A)
B --> A: {nA, nB, pk(A)}_sk(B)
A --> B: {nA, nB, pk(B)}_sk(A)
```

Each participant exchanges a fresh nonce and signs the transcript of both nonces and the peer's
public key. An escrow keyed on the peer's nonce token lets each side transfer a proposition `P`
to the other once the signature is verified, provided the peer's signing key is not compromised. -/

@[expose] public section

namespace CryptisExamples.ChallengeResponse

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation

/-- Initiator role of the challenge-response protocol. -/
@[rocq_alias cryptis.examples.challenge_response.cr_init]
def crInit (N : Namespace) : Val := hl_val%
  λ c skA pkB,
    let pkA := &HL.pkey skA;
    let nA := &HL.mkNonce #();
    let m1 := &HL.termOfList (nA :: pkA :: []);
    &HL.send c m1;
    bind: m2 := &HL.verify pkB &(encode (Term.ofNamespace (N.@"m2"))) (&HL.recv c) in
    bind: m2 := &HL.listOfTerm m2 in
    list_match [nA', nB, pkA'] := m2 in
    if &HL.eqTerm nA' nA && &HL.eqTerm pkA' pkA then
      let m3 := &HL.termOfList (nA :: nB :: pkB :: []);
      let m3 := &HL.sign skA &(encode (Term.ofNamespace (N.@"m3"))) m3;
      &HL.send c m3;
      some((nA, nB))
    else none()

/-- Responder role of the challenge-response protocol. -/
@[rocq_alias cryptis.examples.challenge_response.cr_resp]
def crResp (N : Namespace) : Val := hl_val%
  λ c skB,
    let pkB := &HL.pkey skB;
    bind: m1 := &HL.listOfTerm (&HL.recv c) in
    list_match [nA, pkA] := m1 in
    guard: &HL.isVerifyKey pkA in
    let nB := &HL.mkNonce #();
    let m2 := &HL.sign skB &(encode (Term.ofNamespace (N.@"m2")))
      (&HL.termOfList (nA :: nB :: pkA :: []));
    &HL.send c m2;
    bind: m3 := &HL.verify pkA &(encode (Term.ofNamespace (N.@"m3"))) (&HL.recv c) in
    bind: m3 := &HL.listOfTerm m3 in
    list_match [nA', nB', pkB'] := m3 in
    guard: &HL.eqTerm nA' nA && &HL.eqTerm nB' nB && &HL.eqTerm pkB' pkB in
    some(((pkA, nA), nB))

section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

variable (N : Namespace) (P : Role → Term → Term → Key .sign → Key .sign → IProp GF)

/-- Escrow transferring `P rl nA nB skA skB` in exchange for the peer's nonce token. -/
@[rocq_alias cryptis.examples.challenge_response.cr_ready]
abbrev crReady (rl : Role) (nA nB : Term) (skA skB : Key .sign) : IProp GF :=
  escrow nroot (termToken (match rl with | .init => nB | .resp => nA) ↑(N.@"ready"))
    (P rl nA nB skA skB)

@[rocq_alias cryptis.examples.challenge_response.cr_ready_alloc]
theorem crReady_alloc (rl : Role) (nA nB : Term) (skA skB : Key .sign) :
    P rl nA nB skA skB ={⊤}=∗ crReady N P rl nA nB skA skB := by
  iintro HP
  iapply escrow_intro nroot ⊤ $$ [HP] %(termToken_switch
    (match rl with | .init => nB | .resp => nA) (N.@"ready") (P rl nA nB skA skB))
  inext
  iexact HP

/-- Predicate for the second message, signed by the responder `skB`. -/
@[rocq_alias cryptis.examples.challenge_response.msg2_pred]
abbrev msg2Pred (skB : Key .sign) (t : Term) : IProp GF :=
  iprop(∃ (nA nB : Term) (skA : Key .sign),
    ⌜t = Spec.ofList [nA, nB, Spec.pkey skA]⌝ ∧ crReady N P .resp nA nB skA skB)

/-- Predicate for the third message, signed by the initiator `skA`. -/
@[rocq_alias cryptis.examples.challenge_response.msg3_pred]
abbrev msg3Pred (skA : Key .sign) (m3 : Term) : IProp GF :=
  iprop(∃ (nA nB : Term) (skB : Key .sign),
    ⌜m3 = Spec.ofList [nA, nB, Spec.pkey skB]⌝ ∧ crReady N P .init nA nB skA skB)

/-- The signing predicates of the protocol. -/
@[rocq_alias cryptis.examples.challenge_response.cr_ctx]
abbrev crCtx : IProp GF :=
  iprop(keyPred .sign (N.@"m2") (msg2Pred N P) ∗ keyPred .sign (N.@"m3") (msg3Pred N P))

@[rocq_alias cryptis.examples.challenge_response.cr_alloc]
theorem crCtx_alloc {E₁ E₂ : CoPset} (h : ↑N ⊆ E₁) :
    sealPredToken .sign E₁ ={E₂}=∗ crCtx N P ∗ sealPredToken .sign (E₁ \ ↑N) := by
  iintro Htok
  rw [(sealPredToken_difference h).to_eq]
  icases Htok with ⟨Htok, Htok'⟩
  imod keyPred_set .sign (N.@"m2") (msg2Pred N P) (by solve_ndisj) $$ Htok with ⟨#H2, Htok⟩
  imod keyPred_set .sign (N.@"m3") (msg3Pred N P) (by solve_ndisj) $$ Htok with ⟨#H3, -⟩
  imodintro
  unfold crCtx
  iframe Htok' H2 H3

set_option hygiene false in
/-- Return `none` from a failed run. -/
local macro "protocol_failure" : tactic =>
  `(tactic| ((try wp_pures); iapply Hpost $$ %none [//]))

@[rocq_alias cryptis.examples.challenge_response.wp_cr_init]
theorem wp_crInit (c : Val) (skA skB : Key .sign) (Ψ : Val → IProp GF) :
    channel c -∗
    cryptisCtx -∗
    crCtx N P -∗
    (∀ nA nB, P .init nA nB skA skB) -∗
    minted skA -∗
    minted skB -∗
    (∀ onB : Option (Term × Term),
      (match onB with
       | some (nA, nB) =>
         iprop(isPublic nA ∧ isPublic nB ∧ (isPublic skB ∨ P .resp nA nB skA skB))
       | none => iprop(True)) -∗
      Ψ (encode onB)) -∗
    WP hl(&(crInit N) &c &(encode skA) &(encode (Spec.pkey skB))) {{ Ψ }} := by
  iintro #Hc #Hctx ⟨#H2, #H3⟩ Hinv #HmA #HmB Hpost
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    with %nA - #HpA - - Htok
  icases (termToken_difference (CoPset.subseteq_top : (↑(N.@"ready") : CoPset) ⊆ ⊤)).mp $$ Htok
    with ⟨Htok, -⟩
  ihave #HpnA : isPublic nA $$ [#]
  · iapply HpA; inext; iintro !>; itrivial
  wp_list
  wp_term_of_list
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iframe HpnA
    iapply (isPublic_pkey_sign skA).mpr $$ HmA
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m2 #Hm2
  wp_apply HL.wp_verify skB (N.@"m2") m2 (msg2Pred N P) $$ H2 Hm2
  isplit
  on_goal 2 => protocol_failure
  iintro %args #Hp2 #Hinv2
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_pures
  wp_list_match nA' nB pkA'
  on_goal 2 => protocol_failure
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst e
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst e
  icases (isPublic_ofList _).mp $$ Hp2 with ⟨-, #HpnB, -⟩
  ihave #HsessB : isPublic skB ∨ crReady N P .resp nA nB skA skB $$ [#]
  · icases Hinv2 with (#Hp | #Hinv2)
    · ileft; iexact Hp
    · icases Hinv2 with ⟨%nA', %nB', %skA', %e, #Hready⟩
      simp [Key.pkey_injective.eq_iff] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      iright; iexact Hready
  wp_list
  wp_term_of_list
  ispecialize Hinv $$ %↑nA %nB
  imod crReady_alloc N P .init nA nB skA skB $$ Hinv with #HsessA
  ihave Hres : |={⊤}=> ▷ (isPublic skB ∨ P .resp nA nB skA skB) $$ [Htok]
  · icases HsessB with (#Hp | #Hready)
    · imodintro; inext; ileft; iexact Hp
    · imod escrow_elim (E := ⊤) (by solve_ndisj) _ _ $$ Hready Htok with HP
      imodintro; inext; iright; iexact HP
  imod Hres with Hres
  wp_pures
  wp_apply HL.wp_sign skA (N.@"m3") (Spec.ofList [↑nA, nB, Spec.pkey skB]) (msg3Pred N P)
    $$ H3 HmA [] [] with %m3 #Hm3
  · simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iframe HpnA HpnB
    iapply (isPublic_pkey_sign skB).mpr $$ HmB
  · iright
    iintro !>
    iexists ↑nA, nB, skB
    iframe HsessA
    ipureintro; rfl
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm3
  wp_pures
  iapply Hpost $$ %(some (↑nA, nB)) [Hres]
  isplit
  · iexact HpnA
  isplit
  · iexact HpnB
  iexact Hres

@[rocq_alias cryptis.examples.challenge_response.wp_cr_resp]
theorem wp_crResp (c : Val) (skB : Key .sign) (Ψ : Val → IProp GF) :
    channel c -∗
    cryptisCtx -∗
    crCtx N P -∗
    minted skB -∗
    (∀ skA nA nB, P .resp nA nB skA skB) -∗
    (∀ ot : Option ((Term × Term) × Term),
      (match ot with
       | some ((pkA, nA), nB) =>
         iprop(∃ skA : Key .sign,
           ⌜pkA = Spec.pkey skA⌝ ∗
           isPublic pkA ∧ isPublic nA ∧ isPublic nB ∧
           (isPublic skA ∨ P .init nA nB skA skB))
       | none => iprop(True)) -∗
      Ψ (encode ot)) -∗
    WP hl(&(crResp N) &c &(encode skB)) {{ Ψ }} := by
  iintro #Hc #Hctx ⟨#H2, #H3⟩ #HmB Hinv Hpost
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m1 #Hm1
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match nA pkA
  on_goal 2 => protocol_failure
  icases (isPublic_ofList _).mp $$ Hm1 with ⟨#HpnA, #HppkA, -⟩
  wp_apply HL.wp_isVerifyKey pkA $$ []
  · iapply isPublic_minted $$ HppkA
  isplit
  on_goal 2 => protocol_failure
  iintro %skA %rfl #HmA
  wp_pures
  wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    with %nB - #HpB - - Htok
  icases (termToken_difference (CoPset.subseteq_top : (↑(N.@"ready") : CoPset) ⊆ ⊤)).mp $$ Htok
    with ⟨Htok, -⟩
  ihave #HpnB : isPublic nB $$ [#]
  · iapply HpB; inext; iintro !>; itrivial
  ispecialize Hinv $$ %skA %nA %↑nB
  imod crReady_alloc N P .resp nA nB skA skB $$ Hinv with #HsessB
  wp_pures
  wp_list
  wp_term_of_list
  wp_apply HL.wp_sign skB (N.@"m2") (Spec.ofList [nA, ↑nB, Spec.pkey skA]) (msg2Pred N P)
    $$ H2 HmB [] [] with %m2 #Hm2
  · simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iframe HpnA HpnB HppkA
  · iright
    iintro !>
    iexists nA, ↑nB, skA
    iframe HsessB
    ipureintro; rfl
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm2
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m3 #Hm3
  wp_apply HL.wp_verify skA (N.@"m3") m3 (msg3Pred N P) $$ H3 Hm3
  isplit
  on_goal 2 => protocol_failure
  iintro %m3 #Hp3 #Hinv3
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match nA' nB' pkB'
  on_goal 2 => protocol_failure
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst nA'
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst nB'
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst pkB'
  ihave Hres : |={⊤}=> ▷ (isPublic skA ∨ P .init nA nB skA skB) $$ [Htok]
  · icases Hinv3 with (#Hp | #Hinv3)
    · imodintro; inext; ileft; iexact Hp
    · icases Hinv3 with ⟨%nA', %nB', %skB', %e, #HsessA⟩
      simp [Key.pkey_injective.eq_iff] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      imod escrow_elim (E := ⊤) (by solve_ndisj) _ _ $$ HsessA Htok with HP
      imodintro; inext; iright; iexact HP
  imod Hres with Hres
  wp_pures
  iapply Hpost $$ %(some ((Spec.pkey skA, nA), ↑nB)) [Hres]
  iexists skA
  isplitr
  · ipureintro; rfl
  isplit
  · iexact HppkA
  isplit
  · iexact HpnA
  isplit
  · iexact HpnB
  iexact Hres

end

end CryptisExamples.ChallengeResponse
