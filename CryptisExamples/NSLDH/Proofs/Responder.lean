module

public import Cryptis.Tactics
public import CryptisExamples.NSLDH.Proofs.Base

/-! The specification of the NSL-DH responder.

`wp_responderRecvMsg1` receives and checks the first message. `wp_responderSendMsg2` records the
usage `N` and peer on its fresh share, escrows its resources for the initiator, and sends the
second message. `wp_responderRecvMsg3` receives the third message, decides whether the session is
compromised, redeems the initiator's escrow if honest, and derives the session key.
`wp_responderConfirm` and `wp_responder` combine these subroutines. -/

@[expose] public section

namespace CryptisExamples.NSLDH

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [NslDHGS GF]
local bi (IProp GF)

set_option hygiene false in
/-- Return `none` from a failed run. -/
local macro "protocol_failure" : tactic =>
  `(tactic| ((try wp_pures); iapply Hpost $$ %none; ileft; ipureintro; rfl))

@[rocq_alias cryptis.examples.nsl_dh.wp_responder_recv_msg1]
theorem wp_responderRecvMsg1 (c : Val) (skR : Key .aenc) :
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ minted skR }}
      hl(&responderRecvMsg1 &c &(encode skR))
    {{ (r : Option (Term × Term)), RET encode r;
      ⌜r = none⌝ ∨ ∃ (ga : Term) (skI : Key .aenc),
        ⌜r = some (ga, Spec.pkey skI)⌝ ∗ minted ga ∗ minted skI ∗
        □ (isPublic skI ∨ isPublic skR → isPublic ga) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨#Hm1, -⟩, #HmR⟩ Hpost
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m #Hpm
  wp_apply HL.wp_adec skR (nslDHN.@"m1") m msg1Pred $$ Hm1 Hpm
  isplit
  on_goal 2 => protocol_failure
  iintro %m1 #Hmm1 #Hinv
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match ga pkI
  on_goal 2 => protocol_failure
  icases (minted_ofList _).mp $$ Hmm1 with ⟨#Hmga, #HmpkI, -⟩
  wp_apply HL.wp_isAEncKey pkI $$ HmpkI
  isplit
  on_goal 2 => protocol_failure
  iintro %skI %rfl #HmI
  wp_pures
  imodintro
  iapply Hpost $$ %(some (ga, Spec.pkey skI))
  iright
  iexists ga, skI
  iframe Hmga HmI
  isplit
  · ipureintro; rfl
  icases Hinv with (#Hpm1 | ⟨#Hinv, -⟩)
  · icases (isPublic_ofList _).mp $$ Hpm1 with ⟨#Hpga, -⟩
    iintro !> -; iexact Hpga
  · icases Hinv with ⟨%ga', %skI', %e, #Hsga⟩
    simp only [Spec.ofList_inj, List.cons.injEq, Key.pkey_injective.eq_iff, _root_.and_true] at e
    obtain ⟨rfl, rfl⟩ := e
    iexact Hsga

@[rocq_alias cryptis.examples.nsl_dh.wp_responder_send_msg2]
theorem wp_responderSendMsg2 (c : Val) (skI skR : Key .aenc) (ga : Term) (N : Namespace)
    (φ : SessInfo → Role → IProp GF) (ρ ψ : SessInfo → IProp GF) :
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ nslDHPred N φ ρ ∗ minted skI ∗ minted skR ∗
        minted ga ∗ □ (isPublic skI ∨ isPublic skR → isPublic ga) ∗
        (∀ b : Nonce,
          let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
          iprop(termToken si.respShare (⊤ \ ↑nslDHN) ={⊤}=∗ φ si .init ∗ ψ si)) }}
      hl(&responderSendMsg2 &c &(encode skR) &(encode (Spec.pkey skI))
        &(encode (ofNamespace N)) &(encode ga))
    {{ (b : Nonce), RET encode ((b : Term), (int 0).exp b);
      let gb := (int 0).exp b
      let si : SessInfo := ⟨skI, skR, ga, gb, ga.exp b⟩
      iprop(dhKey skI skR iprop(False) b ∗ respPeer gb skI ga ∗ usage gb N ∗
        termToken gb ↑(nslDHN.@"compromised") ∗ termToken gb ↑(nslDHN.@"ready") ∗ ψ si) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨-, #Hm2, -⟩, #HNφ, #HmI, #HmR, #Hmga, #Hsga, Hhook⟩ Hpost
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply wp_mkDHKeys {ga} skI skR (fun _ => iprop(False)) $$ Hctx [] with %b %hfresh #Hdhb Htok
  · iintro %t %ht
    simp only [Finset.mem_singleton] at ht
    subst ht; iexact Hmga
  have hb_ga : ¬ (b : Term).Subterm ga := hfresh ga (Finset.mem_singleton_self ga)
  let gb := (int 0).exp b
  let si : SessInfo := ⟨skI, skR, ga, gb, ga.exp b⟩
  wp_pures
  icases (termToken_difference (E1 := ↑nslDHN) CoPset.subseteq_top).mp $$ Htok with ⟨HtokN, Htok⟩
  icases (termToken_difference (E1 := ↑(nslDHN.@"compromised")) (by solve_ndisj)).mp $$ HtokN
    with ⟨HcompTok, HtokN⟩
  icases (termToken_difference (E1 := ↑(nslDHN.@"ready")) (by solve_ndisj)).mp $$ HtokN
    with ⟨HreadyTok, HtokN⟩
  icases (termToken_difference (E1 := ↑(nslDHN.@"usage")) (by solve_ndisj)).mp $$ HtokN
    with ⟨HuseTok, HtokN⟩
  icases (termToken_difference (E1 := ↑(nslDHN.@"peer")) (by solve_ndisj)).mp $$ HtokN
    with ⟨HpeerTok, -⟩
  imod termMeta_set N Std.LawfulSet.subset_refl $$ HuseTok with #Huse
  imod termMeta_set (skI.seed, ga) Std.LawfulSet.subset_refl $$ HpeerTok with #Hpeer
  imod Hhook $$ %b Htok with ⟨Hgift, Hψ⟩
  imod nslDHReady_alloc N si .init $$ HNφ Hgift with #Hready
  wp_list
  wp_term_of_list
  wp_pures
  ihave ⟨#Hmb, -⟩ := Hdhb
  wp_apply HL.wp_aenc skI (nslDHN.@"m2")
      (Spec.ofList [ga, gb, Spec.pkey skR, ofNamespace N]) msg2Pred
    $$ Hm2 HmI [] [] with %m2 #Hpm2
  · simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
    iframe Hmga HmR
    isplit
    · iapply minted_exp_intro
      isplit
      · iapply (minted_int 0).mpr; itrivial
      · iexact Hmb
    · iapply minted_ofNamespace N
  · iright
    isplit
    · iintro !>
      iexists ga, gb, skR, N
      isplit; · ipureintro; rfl
      iexists b
      unfold usage respPeer
      isplit; · ipureintro; rfl
      isplit; · ipureintro; exact hb_ga
      isplit; · iexact Hdhb
      isplit; · iexact Hpeer
      isplit; · iexact Huse
      · iexact Hready
    · iintro !> #HpI
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      isplit
      · iapply Hsga; ileft; iexact HpI
      isplit
      · iapply isPublic_dhShare skI skR iprop(False) b $$ Hdhb []
        inext; ileft; iexact HpI
      isplit
      · iapply (isPublic_pkey_aenc skR).mpr $$ HmR
      · iapply (isPublic_ofNamespace N).mpr; itrivial
  wp_pures
  wp_apply HL.wp_send $$ Hc Hpm2
  wp_pures
  iapply Hpost $$ %b
  dsimp only
  unfold usage respPeer
  iframe Hdhb Hpeer Huse HcompTok HreadyTok Hψ

/-- A forged `m3` reveals the responder's share, which only a leaked long-term key explains.
Otherwise the initiator vouches for the session. -/
@[rocq_alias cryptis.examples.nsl_dh.wp_responder_recv_msg3]
theorem wp_responderRecvMsg3 (c : Val) (skI skR : Key .aenc) (ga : Term) (b : Nonce)
    (N : Namespace) (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF) :
    let gb := (int 0).exp b
    let si : SessInfo := ⟨skI, skR, ga, gb, ga.exp b⟩
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ nslDHPred N φ ρ ∗ minted skI ∗ minted skR ∗
        minted ga ∗ dhKey skI skR iprop(False) b ∗ respPeer gb skI ga ∗ usage gb N ∗
        termToken gb ↑(nslDHN.@"compromised") ∗ termToken gb ↑(nslDHN.@"ready") }}
      hl(&responderRecvMsg3 &c &(encode skR) &(encode (Spec.pkey skI)) &(encode ga)
        &(encode (b : Term)) &(encode gb))
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∨
        ⌜r = some ↑si.key⌝ ∗ session ρ .resp si ∗ (compromised .resp si ∨ φ si .resp) }} := by
  intro gb si
  iintro %Ψ ⟨#Hc, #Hctx, #Hnsl, #HNφ, #HmI, #HmR, #Hmga, #Hdhb, #Hpeer, #Huse, HcompTok, HreadyTok⟩
    Hpost
  have gD : (int 0).isDh = false := rfl
  have nb : (b : Term).isMod = false := rfl
  icases Hnsl with ⟨#Hm1, #Hm2, #Hm3, #Hkey⟩
  icases Hdhb with ⟨#Hmb, #Hsb, #Hpredb⟩
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m #Hpm
  wp_apply HL.wp_adec skR (nslDHN.@"m3") m msg3Pred $$ Hm3 Hpm
  isplit
  on_goal 2 => protocol_failure
  iintro %m3 #Hmm3 #Hinv
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst e
  ihave #Hmk : minted si.key $$ []
  · iapply (minted_si_key si).mpr
    unfold SessInfo.seed
    simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
    iframe HmI HmR Hmga
    isplit
    · iapply minted_exp_intro
      isplit
      · iapply (minted_int 0).mpr; itrivial
      · iexact Hmb
    · iapply minted_exp_intro
      isplit <;> iassumption
  ihave #Hrel : □ (▷ □ ρ si → isPublic si.key) $$ []
  · iapply key_release N φ ρ si $$ [] HNφ Huse Hmk
    unfold nslDHCtx; iframe Hm1 Hm2 Hm3 Hkey
  icases Hinv with (#Hpgb | ⟨#Hinv, -⟩)
  · ihave #Hlater : ▷ □ (False ∨ (isPublic skI ∨ isPublic skR)) $$ []
    · icases isPublic_inv_same (log_exp_single gD nb) (Multiset.mem_singleton_self _) $$ Hpgb
        with (#Hpb | ⟨%μ, -, -, #Hp⟩)
      · ihave #Hf := Hsb $$ Hpb
        inext; iintro !>; ileft; iexact Hf
      · icases Hpredb $$ %(expMono (int 0) μ) with ⟨#Hpredb, -⟩
        ihave #Hks := Hpredb $$ Hp
        inext
        unfold nslDHKeyShare
        icases Hks with ⟨#Hcomp, -⟩
        iintro !>; iright; iexact Hcomp
    wp_pures
    icases Hlater with (#⟨⟩ | #Hcomp)
    imod termMeta_set true Std.LawfulSet.subset_refl $$ HcompTok with #Hc'
    wp_apply HL.wp_texp_exp
    wp_pures
    wp_list
    wp_term_of_list
    wp_pures
    wp_apply wp_sessionKey si
    wp_pures
    imodintro
    iapply Hpost $$ %(some _)
    iright
    isplit; · ipureintro; rfl
    isplitr
    · unfold session compromised
      iframe Hmk Hrel
      ileft
      iframe Hc' Hcomp
    · ileft; unfold compromised; iexact Hc'
  · icases Hinv $$ %skI %ga %b %rfl Hpeer with ⟨%a, %e_ga, #Hdha, #Hnc, %N', #Huse', Hready⟩
    ihave %rfl : ⌜N = N'⌝ $$ []
    · unfold usage; iapply termMeta_agree $$ Huse Huse'
    subst e_ga
    ihave ⟨-, #Hok⟩ : □ (▷ □ ρ si → isPublic si.key) ∗ □ (isPublic si.key → ▷ ▷ □ ρ si) $$ []
    · iapply honest_session skI skR N φ ρ a b $$ [] HNφ Hdha [] Hnc Huse Hmk
      · unfold nslDHCtx; iframe Hm1 Hm2 Hm3 Hkey
      · unfold dhKey; isplit; · iexact Hmb
        isplit; · iexact Hsb
        · iexact Hpredb
    imod termMeta_set false Std.LawfulSet.subset_refl $$ HcompTok with #HncR
    unfold nslDHReady
    imod Hready $$ %φ %ρ HNφ HreadyTok with Hφ
    wp_pures
    wp_apply HL.wp_texp_exp
    wp_pures
    wp_list
    wp_term_of_list
    wp_pures
    wp_apply wp_sessionKey si
    wp_pures
    imodintro
    iapply Hpost $$ %(some _)
    iright
    isplit; · ipureintro; rfl
    isplitr [Hφ]
    · unfold session compromised
      iframe Hmk Hrel
      iright
      iframe Hok
      iintro !> #Hc'
      icases termMeta_agree $$ Hc' HncR with %h
      cases h
    · iright; iexact Hφ

@[rocq_alias cryptis.examples.nsl_dh.wp_responder_confirm]
theorem wp_responderConfirm (c : Val) (skI skR : Key .aenc) (ga : Term) (N : Namespace)
    (φ : SessInfo → Role → IProp GF) (ρ ψ : SessInfo → IProp GF) :
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ nslDHPred N φ ρ ∗ minted skI ∗ minted skR ∗
        minted ga ∗ □ (isPublic skI ∨ isPublic skR → isPublic ga) ∗
        (∀ b : Nonce,
          let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
          iprop(termToken si.respShare (⊤ \ ↑nslDHN) ={⊤}=∗ φ si .init ∗ ψ si)) }}
      hl(&responderConfirm &c &(encode skR) &(encode (Spec.pkey skI))
        &(encode (ofNamespace N)) &(encode ga))
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∨ ∃ b : Nonce,
        let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
        iprop(⌜r = some ↑si.key⌝ ∗ session ρ .resp si ∗ ψ si ∗
          (compromised .resp si ∨ φ si .resp)) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, #Hnsl, #HNφ, #HmI, #HmR, #Hmga, #Hsga, Hhook⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_responderSendMsg2 c skI skR ga N φ ρ ψ $$ [Hhook]
    with %b ⟨#Hdhb, #Hpeer, #Huse, HcompTok, HreadyTok, Hψ⟩
  · iframe Hc Hctx Hnsl HNφ HmI HmR Hmga Hsga Hhook
  wp_pures
  wp_apply wp_responderRecvMsg3 c skI skR ga b N φ ρ $$ [HcompTok HreadyTok] with %r Hr
  · iframe Hc Hctx Hnsl HNφ HmI HmR Hmga Hdhb Hpeer Huse HcompTok HreadyTok
  icases Hr with (%rfl | ⟨%rfl, #Hsess, Hres⟩)
  · iapply Hpost $$ %none
    ileft; ipureintro; rfl
  · iapply Hpost $$ %(some _)
    iright
    iexists b
    dsimp only
    iframe Hsess Hψ Hres
    ipureintro; rfl

@[rocq_alias cryptis.examples.nsl_dh.wp_responder]
theorem wp_responder (c : Val) (skR : Key .aenc) (N : Namespace)
    (φ : SessInfo → Role → IProp GF) (ρ ψ : SessInfo → IProp GF) :
    {{ channel c ∗ cryptisCtx ∗ nslDHCtx ∗ nslDHPred N φ ρ ∗ minted skR ∗
        (∀ (skI : Key .aenc) (ga : Term) (b : Nonce),
          let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
          iprop(termToken si.respShare (⊤ \ ↑nslDHN) ={⊤}=∗ φ si .init ∗ ψ si)) }}
      hl(&responder &c &(encode skR) &(encode (ofNamespace N)))
    {{ (r : Option (Term × Term)), RET encode r;
      ⌜r = none⌝ ∨ ∃ (skI : Key .aenc) (ga : Term) (b : Nonce),
        let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
        iprop(⌜r = some (Spec.pkey skI, ↑si.key)⌝ ∗ session ρ .resp si ∗ ψ si ∗
          (compromised .resp si ∨ φ si .resp)) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, #Hnsl, #HNφ, #HmR, Hhook⟩ Hpost
  wp_rec
  unfold responderListen
  wp_pures
  wp_apply wp_responderRecvMsg1 c skR $$ [] with %r Hr
  · iframe Hc Hctx Hnsl HmR
  icases Hr with (%rfl | ⟨%ga, %skI, %rfl, #Hmga, #HmI, #Hsga⟩) <;> wp_expr_simp
  · wp_pures
    iapply Hpost $$ %none
    ileft; ipureintro; rfl
  wp_pures
  wp_apply wp_responderConfirm c skI skR ga N φ ρ ψ $$ [Hhook] with %r Hr
  · iframe Hc Hctx Hnsl HNφ HmI HmR Hmga Hsga
    iintro %b
    iapply Hhook
  icases Hr with (%rfl | ⟨%b, %rfl, #Hsess, Hψ, Hres⟩) <;> wp_expr_simp
  · wp_pures
    iapply Hpost $$ %none
    ileft; ipureintro; rfl
  wp_pures
  iapply Hpost $$ %(some (_, _))
  iright
  iexists skI, ga, b
  dsimp only
  iframe Hsess Hψ Hres
  ipureintro; rfl

end CryptisExamples.NSLDH
