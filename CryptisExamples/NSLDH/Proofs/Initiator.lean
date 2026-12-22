module

public import Cryptis.Tactics
public import CryptisExamples.NSLDH.Proofs.Base

/-! The specification of the NSL-DH initiator.

`wp_initiatorSendMsg1` generates a fresh DH share whose exponent leaks only if the session is
marked compromised, and sends the first message. `wp_initiatorRecvMsg2` receives the second
message, yielding either public shares (forged message) or the responder's voucher.
`wp_initiatorSendMsg3` sends the third message and derives the session key. `wp_initiator`
combines the three subroutines, deciding whether the session is compromised and exchanging the
escrowed resources. -/

@[expose] public section

namespace CryptisExamples.NSLDH

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [NslDHGS GF]
local bi (IProp GF)

set_option hygiene false in
/-- Return `none` from a failed run. -/
local macro "protocol_failure" : tactic =>
  `(tactic| ((try wp_pures); iapply Hpost $$ %none; ileft; ipureintro; rfl))

@[rocq_alias cryptis.examples.nsl_dh.wp_initiator_send_msg1]
theorem wp_initiatorSendMsg1 (c : Val) (skI skR : Key .aenc) :
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ minted skI ∗ minted skR }}
      hl(&initiatorSendMsg1 &c &(encode skI) &(encode (Spec.pkey skR)))
    {{ (a : Nonce), RET encode ((a : Term), (int 0).exp a);
      let ga := (int 0).exp a
      iprop(dhKey skI skR (termMeta ga (nslDHN.@"compromised") true) a ∗
        termToken ga ⊤) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨#Hm1, -⟩, #HmI, #HmR⟩ Hpost
  have gD : (int 0).isDh = false := rfl
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply wp_mkDHKeys ∅ skI skR (fun ga => termMeta ga (nslDHN.@"compromised") true)
    $$ Hctx [] with %a - #Hdha Htok
  · iintro %t %ht; simp at ht
  let ga := (int 0).exp a
  wp_pures
  wp_list
  wp_term_of_list
  wp_pures
  wp_apply HL.wp_aenc skR (nslDHN.@"m1") (Spec.ofList [ga, Spec.pkey skI]) msg1Pred
    $$ Hm1 HmR [] [] with %m1 #Hpm1
  · icases Hdha with ⟨#Hma, -⟩
    have hnz : toFrac (a : Term) ≠ 0 := by rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _
    simp only [ga, minted_ofList_cons_cons, minted_ofList_singleton, (minted_exp gD hnz).to_eq,
      (minted_int 0).to_eq, (minted_pkey _).to_eq]
    iframe Hma HmI
  · iright
    isplit
    · iintro !>
      iexists ga, skI
      isplit
      · ipureintro; rfl
      iintro #Hcorr
      iapply isPublic_dhShare skI skR _ a $$ Hdha
      inext; iexact Hcorr
    · iintro !> #HpR
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      isplit
      · iapply isPublic_dhShare skI skR _ a $$ Hdha
        inext; iright; iexact HpR
      · iapply (isPublic_pkey_aenc skI).mpr $$ HmI
  wp_pures
  wp_apply HL.wp_send $$ Hc Hpm1
  wp_pures
  iapply Hpost $$ %a
  dsimp only
  iframe Hdha Htok

@[rocq_alias cryptis.examples.nsl_dh.wp_initiator_recv_msg2]
theorem wp_initiatorRecvMsg2 (c : Val) (skI skR : Key .aenc) (a : Nonce) (N : Namespace) :
    let ga := (int 0).exp a
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx }}
      hl(&initiatorRecvMsg2 &c &(encode skI) &(encode (Spec.pkey skR))
        &(encode (ofNamespace N)) &(encode (a : Term)) &(encode ga))
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∨ ∃ gb : Term,
        ⌜r = some gb⌝ ∗ (isPublic ga ∧ isPublic gb ∨ msg2Pred' skI skR ga gb N) }} := by
  intro ga
  iintro %Ψ ⟨#Hc, #Hctx, ⟨-, #Hm2, -⟩⟩ Hpost
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m #Hpm
  wp_apply HL.wp_adec skI (nslDHN.@"m2") m msg2Pred $$ Hm2 Hpm
  isplit
  on_goal 2 => protocol_failure
  iintro %m2 #Hmm2 #Hinv
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match ga' gb pkR' N'
  on_goal 2 => protocol_failure
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst e
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst e
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst e
  wp_pures
  imodintro
  iapply Hpost $$ %(some gb)
  iright
  iexists gb
  isplit
  · ipureintro; rfl
  icases Hinv with (#Hpm2 | ⟨#Hinv, -⟩)
  · ileft
    icases (isPublic_ofList _).mp $$ Hpm2 with ⟨#Hpga, #Hpgb, -⟩
    isplit <;> iassumption
  · icases Hinv with ⟨%ga0, %gb0, %skR0, %N0, %e, #Hinv⟩
    simp only [Spec.ofList_inj, List.cons.injEq, Key.pkey_injective.eq_iff,
      ofNamespace_inj, _root_.and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    iright; iexact Hinv

@[rocq_alias cryptis.examples.nsl_dh.wp_initiator_send_msg3]
theorem wp_initiatorSendMsg3 (c : Val) (skI skR : Key .aenc) (a : Nonce) (gb : Term) :
    let ga := (int 0).exp a
    let si : SessInfo := ⟨skI, skR, ga, gb, gb.exp a⟩
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ minted skR ∗ minted gb ∗
        (isPublic gb ∨ □ msg3Pred skR gb ∧ □ (isPublic skR → isPublic gb)) }}
      hl(&initiatorSendMsg3 &c &(encode skI) &(encode (Spec.pkey skR))
        &(encode (a : Term)) &(encode ga) &(encode gb))
    {{ RET encode si.key; True }} := by
  intro ga si
  iintro %Ψ ⟨#Hc, #Hctx, ⟨-, -, #Hm3, -⟩, #HmR, #Hmgb, #Hinv⟩ Hpost
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_texp_exp
  wp_pures
  wp_list
  wp_term_of_list
  wp_pures
  wp_apply HL.wp_aenc skR (nslDHN.@"m3") gb msg3Pred $$ Hm3 HmR Hmgb Hinv with %m3 #Hpm3
  wp_pures
  wp_apply HL.wp_send $$ Hc Hpm3
  wp_pures
  iapply wp_sessionKey si
  iapply Hpost $$ [//]

/-- The hook runs only if the session succeeds, so a caller that lends it `R` gets `R` back
otherwise. -/
@[rocq_alias cryptis.examples.nsl_dh.wp_initiator]
theorem wp_initiator (c : Val) (skI skR : Key .aenc) (N : Namespace)
    (φ : SessInfo → Role → IProp GF) (ρ ψ : SessInfo → IProp GF) (R : IProp GF) :
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ nslDHPred N φ ρ ∗ minted skI ∗ minted skR ∗
        (R ∧ ∀ (a : Nonce) (gb : Term),
          let si : SessInfo := ⟨skI, skR, (int 0).exp a, gb, gb.exp a⟩
          iprop(termToken si.initShare (⊤ \ ↑nslDHN) ={⊤}=∗ φ si .resp ∗ ψ si)) }}
      hl(&initiator &c &(encode skI) &(encode (Spec.pkey skR)) &(encode (ofNamespace N)))
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∗ R ∨ ∃ (a : Nonce) (gb : Term),
        let si : SessInfo := ⟨skI, skR, (int 0).exp a, gb, gb.exp a⟩
        iprop(⌜r = some ↑si.key⌝ ∗ session ρ .init si ∗ ψ si ∗
          (compromised .init si ∨ φ si .init)) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, #Hnsl, #HNφ, #HmI, #HmR, Hhook⟩ Hpost
  have gD : (int 0).isDh = false := rfl
  wp_rec
  wp_pures
  wp_apply wp_initiatorSendMsg1 c skI skR $$ [] with %a ⟨#Hdha, Htok⟩
  · iframe Hc Hctx Hnsl HmI HmR
  let ga := (int 0).exp a
  have na : (a : Term).isMod = false := rfl
  wp_pures
  wp_apply wp_initiatorRecvMsg2 c skI skR a N $$ [] with %r Hr
  · iframe Hc Hctx Hnsl
  icases Hr with (%rfl | ⟨%gb, %rfl, Hinv⟩) <;> wp_expr_simp
  · wp_pures
    iapply Hpost $$ %none
    ileft
    icases Hhook with ⟨HR, -⟩
    iframe HR
    ipureintro; rfl
  let si : SessInfo := ⟨skI, skR, ga, gb, gb.exp a⟩
  icases Hhook with ⟨-, Hhook⟩
  icases (termToken_difference (E1 := ↑nslDHN) CoPset.subseteq_top).mp $$ Htok with ⟨HtokN, Htok⟩
  icases (termToken_difference (E1 := ↑(nslDHN.@"compromised")) (by solve_ndisj)).mp $$ HtokN
    with ⟨HcompTok, HtokN⟩
  icases (termToken_difference (E1 := ↑(nslDHN.@"ready")) (by solve_ndisj)).mp $$ HtokN
    with ⟨HreadyTok, -⟩
  imod Hhook $$ %a %gb Htok with ⟨Hgift, Hψ⟩
  icases Hdha with ⟨#Hma, #Hsa, #Hpreda⟩
  -- A forged `m2` reveals `ga`, which only a leaked long-term key explains; otherwise the
  -- responder vouches for its share and hands over the escrowed gift.
  icases Hinv with (⟨#Hpga, #Hpgb⟩ | Hinv)
  · ihave #Hlater : ▷ □ (termMeta ga (nslDHN.@"compromised") true ∨ (isPublic skI ∨ isPublic skR)) $$ []
    · icases isPublic_inv_same (log_exp_single gD na) (Multiset.mem_singleton_self _) $$ Hpga
        with (#Hpa | ⟨%μ, -, -, #Hp⟩)
      · ihave #Hc' := Hsa $$ Hpa
        inext; iintro !>; ileft; iexact Hc'
      · icases Hpreda $$ %(expMono (int 0) μ) with ⟨#Hpreda, -⟩
        ihave #Hks := Hpreda $$ Hp
        inext
        unfold nslDHKeyShare
        icases Hks with ⟨#Hcomp, -⟩
        iintro !>; iright; iexact Hcomp
    wp_pures
    icases Hlater with (#Hc' | #Hcomp)
    · iexfalso
      iapply termMeta_token Std.LawfulSet.subset_refl $$ HcompTok Hc'
    imod termMeta_set true Std.LawfulSet.subset_refl $$ HcompTok with #Hc'
    ihave #Hpa : isPublic (a : Term) $$ []
    · iapply Hsa
      inext; iintro !>; iexact Hc'
    ihave #Hpk : isPublic si.key $$ []
    · unfold SessInfo.key
      iapply (isPublic_coe_key _).mpr
      iapply (isPublic_hash _).mpr
      ileft
      iapply (isPublic_tag _ _).mpr
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iframe Hpga Hpgb
      isplit
      · iapply (isPublic_pkey_aenc skI).mpr $$ HmI
      isplit
      · iapply (isPublic_pkey_aenc skR).mpr $$ HmR
      · iapply isPublic_exp $$ Hpgb Hpa
    ihave #Hmk := isPublic_minted _ $$ Hpk
    ihave #Hmgb := isPublic_minted _ $$ Hpgb
    wp_apply wp_initiatorSendMsg3 c skI skR a gb $$ [] with -
    · iframe Hc Hctx Hnsl HmR Hmgb
      ileft; iexact Hpgb
    wp_pures
    imodintro
    iapply Hpost $$ %(some _)
    iright
    iexists a, gb
    dsimp only
    iframe Hψ
    isplit
    · ipureintro; rfl
    isplitr
    · unfold session compromised
      iframe Hmk
      isplitl
      · iintro !> -; iexact Hpk
      ileft
      iframe Hc' Hcomp Hpk
    · ileft; unfold compromised; iexact Hc'
  · icases Hinv with ⟨%b, %e_gb, %hb_ga, #Hdhb, #Hpeer, #Huse, Hready⟩
    subst e_gb
    have hsi : si = ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩ := by
      simp [si, ga, Term.exp_comm]
    imod termMeta_set false Std.LawfulSet.subset_refl $$ HcompTok with #Hnc
    ihave #Hnc' : □ (compromised .init si → False) $$ []
    · unfold compromised
      iintro !> #Hc'
      icases termMeta_agree $$ Hc' Hnc with %h
      cases h
    imod nslDHReady_alloc N si .resp $$ HNφ Hgift with #HreadyR
    ihave #Hmgb : minted ((int 0).exp b) $$ []
    · icases Hdhb with ⟨#Hmb, -⟩
      have hnz : toFrac (b : Term) ≠ 0 := by rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _
      rw [(minted_exp gD hnz).to_eq, (minted_int 0).to_eq]
      isplit; itrivial; iexact Hmb
    ihave #Hmk : minted si.key $$ []
    · iapply (minted_si_key si).mpr
      unfold SessInfo.seed
      simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
      iframe HmI HmR Hmgb
      isplit
      · iapply minted_exp_intro
        isplit
        · iapply (minted_int 0).mpr; itrivial
        · iexact Hma
      · iapply minted_exp_intro
        isplit
        · iexact Hmgb
        · iexact Hma
    ihave ⟨#Hrel, #Hok⟩ : □ (▷ □ ρ si → isPublic si.key) ∗ □ (isPublic si.key → ▷ ▷ □ ρ si) $$ []
    · rw [hsi]
      iapply honest_session skI skR N φ ρ a b $$ Hnsl HNφ [] Hdhb [] Huse []
      · rw [← hsi]; unfold dhKey compromised; isplit; · iexact Hma
        isplit; · iintro !>; iexact Hsa
        · iintro !>; iexact Hpreda
      · rw [← hsi]; iexact Hnc'
      · rw [← hsi]; iexact Hmk
    unfold nslDHReady
    imod Hready $$ %φ %ρ HNφ HreadyTok with Hφ
    wp_pures
    wp_apply wp_initiatorSendMsg3 c skI skR a ((int 0).exp b) $$ [] with -
    · iframe Hc Hctx Hnsl HmR Hmgb
      iright
      isplit
      · iintro !> %skI' %ga' %b' %e_gb' #Hpeer'
        unfold respPeer
        icases termMeta_agree $$ Hpeer Hpeer' with %he
        simp only [Prod.mk.injEq] at he
        obtain ⟨hskI, rfl⟩ := he
        cases skI; cases skI'; simp at hskI; subst hskI
        have hbb' : b = b' := by
          have h := congrArg (fun t => t.preVec (int 0).unfold) e_gb'
          simp only [Term.preVec_exp] at h
          change (b : Term).preFrac * (int 0).preVec (int 0).unfold =
            (b' : Term).preFrac * (int 0).preVec (int 0).unfold at h
          have h1 : (int 0).preVec (int 0).unfold = 1 := by
            change Finsupp.single (int 0).unfold (1 : Frac PreTerm) (int 0).unfold = 1
            exact Finsupp.single_eq_same
          rw [h1, _root_.mul_one, _root_.mul_one] at h
          have heq := Term.preFrac_injective h
          simpa using heq
        subst hbb'
        iexists a
        rw [← hsi]
        isplit
        · ipureintro; rfl
        isplit
        · unfold dhKey compromised
          isplit; · iexact Hma
          isplit; · iintro !>; iexact Hsa
          · iintro !>; iexact Hpreda
        isplit
        · iexact Hnc'
        iexists N
        isplit
        · iexact Huse
        · unfold nslDHReady; iexact HreadyR
      · iintro !> #HpR
        iapply isPublic_dhShare skI skR _ b $$ Hdhb
        inext; iright; iexact HpR
    wp_pures
    imodintro
    iapply Hpost $$ %(some _)
    iright
    iexists a, ((int 0).exp b)
    dsimp only
    iframe Hψ
    isplit
    · ipureintro; rfl
    isplitr [Hφ]
    · unfold session
      iframe Hmk Hrel
      iright
      iframe Hnc' Hok
    · iright
      rw [Term.exp_comm (int 0) b a]
      iexact Hφ

end CryptisExamples.NSLDH
