module

public import CryptisExamples.OPAQUE.Proofs.Base

/-! Specification of the OPAQUE client session. -/

@[expose] public section

namespace CryptisExamples.OPAQUE

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode BigSepFinset Term Iris.Std
open CryptisExamples.HMQV
  (hmqvK hmqvK_inj_cross hmqvKey hmqvEphemeral minted_hmqvK isPublic_hmqvK
   isPublic_hmqvK_static wp_hmqvKE)

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [OpaqueGS GF]
local bi (IProp GF)

omit [OpaqueGS GF] in
private theorem wp_authDec (k : Key .senc) (m : Term) (Ψ : Val → IProp GF) :
    keyPred .senc (opN.@"AuthEnc") envelopePred -∗ isPublic m -∗
    ((∀ t, minted t -∗ (isPublic (k : Term) ∨ □ envelopePred k t) -∗
        □ (isPublic (k : Term) → isPublic t) -∗ Ψ hl_val(some(&(encode t)))) ∧
      Ψ hl_val(none())) -∗
    WP hl(&authDec &(encode k) &(encode m)) {{ Ψ }} := by
  iintro #Hp #Hm Hpost
  wp_rec; wp_pures
  iapply HL.wp_sdec k (opN.@"AuthEnc") m envelopePred Ψ $$ Hp Hm Hpost

private theorem exp_g_ne_gone (p : Nonce) : g.exp p ≠ Term.gone := fun h => by
  have h1 := congrArg (fun u => (log g u).toFrac) h
  have hg : (log g g).toFrac = 1 := by
    rw [Term.toFrac_log_of_not_isDh isDh_g, ite_eq_left rfl]
  rw [toFrac_log_exp, hg, _root_.one_mul] at h1
  have h0 : (log g Term.gone).toFrac = 0 := by
    rw [Term.toFrac_eq_zero_iff, preFrac_log, preVec_gone]; rfl
  rw [h0] at h1
  exact (by rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _ : toFrac (p : Term) ≠ 0) h1

/-- Specification of `Client.session`. The hook runs only if the session succeeds, so a caller
that lends `R` gets `R` back on failure. -/
@[rocq_alias cryptis.examples.opaque.wp_client_session]
theorem wp_client_session (uid pw : Term) (c : Val)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (ψ : SessInfo → IProp GF) (R : IProp GF) :
    {{ cryptisCtx ∗ opaqueCtx ∗ opaquePred φ ρ ∗ channel c ∗ isPublic uid ∗ minted pw ∗
       (R ∧ ∀ si, termToken si.blind (⊤ \ ↑opN) ={⊤}=∗ φ si .resp ∗ ψ si) }}
      hl(&Client.session &(encode uid) &c &(encode pw))
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∗ R ∨ ∃ si,
        ⌜r = some si.result⌝ ∗
        opaqueSessionFor uid si ∗
        session pw ρ .init si ∗ ψ si ∗
        (compromised .init si ∨ φ si .init) }} := by
  iintro %Φ ⟨#HCryptis, ⟨#HpredH, #HpredAs, #HpredAu, #SpredAuth⟩, #HNφ, #Hc, #Hpubuid,
    #Hmintedpw, Hhook⟩ HΦ
  ihave #Hminteduid := isPublic_minted $$ Hpubuid
  wp_rec
  wp_pures
  imod pending_alloc (GF := GF) with ⟨%γ, Hpend⟩
  wp_apply HL.wp_mkNonce_freshN ∅ (fun _ => shot γ 1) dhKeyShare (fun t => {g.exp t})
    $$ HCryptis [] [] with %x_u - #Hmintedx_u #Hprivatex_u #Hexpx_u - -
  · iintro %t %ht; simp at ht
  · iintro %t
    iapply (bigSepFinset_singleton _).mpr
    have hnz : toFrac (t : Term) ≠ 0 := by
      rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _
    rw [(minted_exp isDh_g hnz).to_eq]
    iintro !>
    isplit
    · iintro #Ht
      isplit
      · exact true_intro.trans (minted_int 0).mpr
      · iexact Ht
    · iintro ⟨-, #Ht⟩; iexact Ht
  ihave #Hsxu' : □ (isPublic (x_u : Term) ↔ ▷ shot γ 1) $$ []
  · simp only [later_intuitionistically_eq]
    iexact Hprivatex_u
  ihave Hsxu := secret_alloc _ γ $$ Hsxu' Hpend
  ihave #HkeyXu : hmqvKey x_u $$ []
  · unfold hmqvKey; iframe Hmintedx_u Hexpx_u
  wp_pures
  wp_apply HL.wp_mkNonce_freshN ∅ (fun _ => iprop(False)) (fun _ => iprop(True)) (clientFreshSet pw)
    $$ HCryptis [] [] with %r - #Hmintedr #Hprivater #Hexpr - Htokα
  · iintro %t %ht; simp at ht
  · iapply clientFreshSet_minted $$ Hmintedpw
  let α : Term := (hashResult "H" pw).exp r
  ihave Htokα : termToken α ⊤ $$ [Htokα]
  · unfold clientFreshSet
    iapply (bigSepFinset_singleton α).mp $$ Htokα
  ihave #Hmintedα : minted α $$ []
  · iapply minted_exp_intro
    isplit
    · iapply (minted_hashResult "H" pw).mpr $$ Hmintedpw
    · iexact Hmintedr
  wp_pures
  icases (termToken_difference (t := α) (E1 := ↑(opN.@"ready")) (E2 := ⊤)
      CoPset.subseteq_top).mp $$ Htokα with ⟨HtokReady, Htokα⟩
  have hCompSub : ↑(opN.@"compromised") ⊆ (⊤ : CoPset) \ ↑(opN.@"ready") := by
    have hd : ↑(opN.@"compromised") ## ↑(opN.@"ready") := by solve_ndisj
    intro x hx
    exact LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top x hx, fun hr => hd x ⟨hx, hr⟩⟩
  icases (termToken_difference hCompSub).mp $$ Htokα with ⟨HtokComp, Htokα⟩
  have hDropSub : (⊤ : CoPset) \ ↑opN ⊆ ((⊤ : CoPset) \ ↑(opN.@"ready")) \ ↑(opN.@"compromised") := by
    intro x hx
    have ⟨hxT, hxN⟩ := LawfulSet.mem_diff.mp hx
    refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_diff.mpr ⟨hxT, fun hr => hxN ?_⟩, fun hc => hxN ?_⟩
    · exact nclose_subseteq' "ready" CoPset.subseteq_refl x hr
    · exact nclose_subseteq' "compromised" CoPset.subseteq_refl x hc
  ihave Htokα := termToken_drop hDropSub $$ Htokα
  ihave #Hpubα : isPublic α $$ []
  · have hd : (hashResult "H" pw).isDh = false := rfl
    iapply (isPublic_exp_iff hd rfl).mpr
    isplit; · iapply (minted_hashResult "H" pw).mpr $$ Hmintedpw
    isplit; · iexact Hmintedr
    isplit
    · iright
      icases Hexpr $$ %α with ⟨-, #Hexpr₂⟩
      iapply Hexpr₂
      inext; iintro !>; ipureintro; trivial
    · iintro !> #Hp
      iapply isPublic_hash_intro $$ HpredH Hmintedpw []
      icases Hprivater with ⟨#Hpr₁, -⟩
      ihave #Hf := Hpr₁ $$ Hp
      inext
      icases Hf with #⟨⟩
  ihave #HpubXu : isPublic (g.exp x_u) $$ []
  · iapply hmqvKey_isPublic $$ HkeyXu
  ihave #HmintedXu := isPublic_minted $$ HpubXu
  wp_apply wp_H'
  wp_apply HL.wp_texp_exp
  wp_pures
  wp_apply HL.wp_texp_exp
  wp_list
  wp_term_of_list
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iframe Hpubuid Hpubα HpubXu
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m2 #Hpubm2
  ihave #Hminm2 := isPublic_minted $$ Hpubm2
  wp_list_of_term m2
  · wp_pures
    wp_list_match β X_s envelope A_s
    · wp_pures
      wp_apply HL.wp_tinv
      wp_apply HL.wp_texp_exp
      wp_list
      wp_apply wp_H
      wp_apply HL.wp_deriveSEncKey
      wp_pures
      irevert Hminm2 Hpubm2
      simp only [minted_ofList_cons_cons, minted_ofList_singleton,
        isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iintro ⟨-, #HminXs, #Hminenv, -⟩ ⟨-, #HpubXs, #Hpubenv, #HpubAs⟩
      wp_apply wp_authDec _ envelope $$ SpredAuth Hpubenv
      isplit
      · iintro %clear #Hminclear #Hdecr #Hkeyclear
        ihave #Henv : ▷ (isPublic pw ∨ impersonable pw) ∗ isPublic clear ∨
            ∃ p_u p_s : Nonce, ⌜clear = Spec.ofList [(p_u : Term), g.exp p_u, g.exp p_s]⌝ ∗
              opaqueKeys pw p_u p_s $$ []
        · icases Hdecr with (#Hpubkey | #Henvpred)
          · ileft
            isplit
            · irevert Hpubkey
              rw [(isPublic_coe_key _).to_eq]
              iintro #Hpubkey
              icases isPublic_hash_elim $$ HpredH Hpubkey with (#Hpl | ⟨-, #Hpred⟩)
              · irevert Hpl
                simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                iintro ⟨#Hppw, -⟩
                inext; ileft; iexact Hppw
              · inext; iright; iright
                iapply HPred_oracleUsed $$ Hpred
            · iapply Hkeyclear $$ Hpubkey
          · icases Henvpred with ⟨%pw', %β', %p_u, %p_s, %hek, %heclear, #Hkeys⟩
            have h1 := congrArg Key.seed hek
            have h2 := Spec.ofList_inj.mp (hashResult_inj h1).2
            simp only [List.cons.injEq, _root_.and_true] at h2
            obtain ⟨rfl, -⟩ := h2
            iright
            iexists p_u, p_s
            isplit; · ipureintro; exact heclear
            iexact Hkeys
        iclear Hdecr Hkeyclear
        wp_pures
        wp_list_of_term clear with hclear
        · wp_pures
          wp_list_match p_u' P_u' P_s'
          · have heclear : clear = Spec.ofList [p_u', P_u', P_s'] := hclear
            subst heclear
            irevert Hminclear
            simp only [minted_ofList_cons_cons, minted_ofList_singleton]
            iintro ⟨#Hminpu, #HminPu, #HminPs⟩
            ihave #Henv' : ▷ (isPublic pw ∨ impersonable pw) ∗
                isPublic p_u' ∗ isPublic P_u' ∗ isPublic P_s' ∨
                ∃ p_u p_s : Nonce, ⌜p_u' = (p_u : Term)⌝ ∗ ⌜P_u' = g.exp p_u⌝ ∗
                  ⌜P_s' = g.exp p_s⌝ ∗ opaqueKeys pw p_u p_s $$ []
            · icases Henv with (⟨#Hppw, #Hpclear⟩ | ⟨%p_u, %p_s, %he, #Hkeys⟩)
              · ileft
                irevert Hpclear
                simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                iintro ⟨#Hp1, #Hp2, #Hp3⟩
                iframe Hppw Hp1 Hp2 Hp3
              · have h1 := Spec.ofList_inj.mp he
                simp only [List.cons.injEq, _root_.and_true] at h1
                obtain ⟨rfl, rfl, rfl⟩ := h1
                iright
                iexists p_u, p_s
                isplit; · ipureintro; rfl
                isplit; · ipureintro; rfl
                isplit; · ipureintro; rfl
                iexact Hkeys
            iclear Henv
            wp_pures
            wp_apply wp_hmqvKE
            wp_list
            wp_apply wp_H
            wp_list
            wp_apply wp_H
            wp_list
            wp_apply wp_prf
            wp_list
            wp_apply wp_prf
            let hK : Term := hmqvK opN "d" "e" p_u' x_u P_u' (g.exp x_u) P_s' X_s
            let K : Term := hashResult "H" (Spec.ofList [hK])
            let ssid' : Term := hashResult "H" (Spec.ofList [uid, α])
            let SK : Term := hashResult "SK" (Spec.ofList [K, ssid'])
            ihave #HmintedK : minted K $$ []
            · iapply (minted_hashResult "H" _).mpr
              simp only [minted_ofList_singleton]
              iapply minted_hmqvK $$ Hminpu Hmintedx_u HminPu HmintedXu HminPs HminXs
            ihave #Hmintedssid : minted ssid' $$ []
            · iapply (minted_hashResult "H" _).mpr
              simp only [minted_ofList_cons_cons, minted_ofList_singleton]
              iframe Hminteduid Hmintedα
            ihave #Hpubssid : isPublic ssid' $$ []
            · iapply (isPublic_hash _).mpr
              ileft
              iapply (isPublic_tag _ _).mpr
              simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
              iframe Hpubuid Hpubα
            ihave #HmintedSK : minted SK $$ []
            · iapply (minted_hashResult "SK" _).mpr
              simp only [minted_ofList_cons_cons, minted_ofList_singleton]
              iframe HmintedK Hmintedssid
            wp_eq_term heqAs
            · subst heqAs
              ihave #Hauth : isPublic (Spec.ofList [K, ssid']) ∨
                  ▷ □ AsPred (Spec.ofList [K, ssid']) $$ []
              · icases isPublic_hash_elim $$ HpredAs HpubAs with (#Hp | ⟨-, #Hp⟩)
                · ileft; iexact Hp
                · iright; iexact Hp
              -- First pure step strips `▷` from `Hauth` and `Henv'`.
              wp_pure
              -- Extract the forged-`A_s` password leak under a single `▷` before `wp_pures`.
              ihave Hauth' :
                  ▷ ((isPublic (Spec.ofList [K, ssid']) ∗
                      (isPublic pw ∨ impersonable pw) ∗ isPublic P_u' ∗ isPublic P_s') ∨
                    □ AsPred (Spec.ofList [K, ssid'])) $$ []
              · icases Hauth with (#Hpt | #Hauth)
                · icases Henv' with (⟨#Hppw, -, #Hp1, #Hp2⟩ | ⟨%p_u, %p_s, %rfl, %rfl, %rfl, #Hkeys⟩)
                  · inext; ileft; iframe Hpt Hppw Hp1 Hp2
                  · icases Hkeys with ⟨#Hkeypu, #Hkeyps, #Hprivpu, #Hprivps⟩
                    ihave #HpPu := hmqvKey_isPublic $$ Hkeypu
                    ihave #HpPs := hmqvKey_isPublic $$ Hkeyps
                    ihave #HpK : isPublic K $$ []
                    · irevert Hpt
                      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                      iintro ⟨#HpK, -⟩; iexact HpK
                    ihave #Hpw : ▷ (isPublic pw ∨ impersonable pw) $$ []
                    · icases isPublic_hash_elim $$ HpredH HpK with (#Hpt' | ⟨-, #Hcontra⟩)
                      · irevert Hpt'
                        simp only [isPublic_ofList_singleton]
                        iintro #HpK'
                        icases isPublic_hmqvK_static opN g "d" "e" p_u x_u p_s
                            (g.exp p_u) (g.exp x_u) X_s isDh_g d_ne_e $$ Hkeypu Hkeyps HpK'
                          with (#Hp | #Hp)
                        · icases Hprivpu with ⟨#Hpr₁, -⟩
                          ihave #Hp' := Hpr₁ $$ Hp
                          inext; ileft; iexact Hp'
                        · icases Hprivps with ⟨#Hpr₁, -⟩
                          ihave #Hp' := Hpr₁ $$ Hp
                          inext; iright; ileft; iexact Hp'
                      · inext; icases HPred_single $$ Hcontra with ⟨⟩
                    inext; ileft; iframe Hpt Hpw HpPu HpPs
                · inext; iright; iexact Hauth
              -- Now `wp_pures` strips `▷` from `Hauth'`.
              wp_pures
              wp_list
              wp_apply wp_prf
              wp_pures
              ihave Hmod : |={⊤}=> ∃ si, ⌜si.key = SK⌝ ∗ ⌜uid = si.uid⌝ ∗ ⌜α = si.blind⌝ ∗
                isPublic si.ckey ∗ isPublic si.skey ∗
                session pw ρ .init si ∗ ψ si ∗
                (compromised .init si ∨ ▷ φ si .init) ∗
                (isPublic (Spec.ofList [K, ssid']) ∨
                  ▷ □ AuPred (Spec.ofList [K, ssid']))
                $$ [HtokReady HtokComp Htokα Hsxu Hhook Hauth']
              · icases Hhook with ⟨-, Hhook⟩
                icases Hauth' with (⟨#Hpt, #Hppw, #HpubPu', #HpubPs'⟩ | #Hauth)
                · -- Forged A_s.
                  ihave #HpSK : isPublic SK $$ []
                  · iapply (isPublic_hash _).mpr; ileft
                    iapply (isPublic_tag _ _).mpr; iexact Hpt
                  imod termMeta_set (N := opN.@"compromised") true CoPset.subseteq_refl
                    $$ HtokComp with #Hcomp
                  let si : SessInfo := clientSI uid P_u' P_s' α x_u X_s p_u'
                  imod Hhook $$ %si Htokα with ⟨-, Hψ⟩
                  imodintro
                  iexists si
                  isplit; · ipureintro; rfl
                  isplit; · ipureintro; rfl
                  isplit; · ipureintro; rfl
                  isplit; · iexact HpubPu'
                  isplit; · iexact HpubPs'
                  isplit
                  · unfold session
                    isplit; · iexact HmintedSK
                    isplit; · iintro !> -; iexact HpSK
                    ileft
                    isplit; · unfold compromised; iexact Hcomp
                    isplit; · iexact HpSK
                    icases Hppw with (#Hp | #Hp)
                    · ileft; iexact Hp
                    · iright
                      isplit
                      · ipureintro; rfl
                      · iexact Hp
                  isplitl [Hψ]; · iexact Hψ
                  isplitl []
                  · ileft; unfold compromised; iexact Hcomp
                  · ileft; iexact Hpt
                · -- Honest server.
                  icases Hauth with ⟨%uid_s, %α_s, %X_u_s, %p_u_s, %p_s_s, %x_s,
                    %hesi, #HephXs, #Hpubck, #Hpubsk, #Hready⟩
                  let si_s : SessInfo := serverSI uid_s α_s X_u_s (g.exp p_u_s) p_s_s x_s
                  have heSK : si_s.key = SK := congrArg (hashResult "SK") hesi.symm
                  have hlist := Spec.ofList_inj.mp hesi
                  simp only [List.cons.injEq, _root_.and_true] at hlist
                  have heKK : hK = si_s.secret := by
                    have h1 := Spec.ofList_inj.mp (hashResult_inj hlist.1).2
                    simp only [List.cons.injEq, _root_.and_true] at h1
                    exact h1
                  have hssid := Spec.ofList_inj.mp (hashResult_inj hlist.2).2
                  simp only [List.cons.injEq, _root_.and_true] at hssid
                  obtain ⟨heuid, heα⟩ := hssid
                  icases Henv' with (⟨#Hppw, #Hpubpu', #HpubPu', #HpubPs'⟩ |
                    ⟨%p_u, %p_s, %rfl, %rfl, %rfl, #Hkeys⟩)
                  · -- Forged envelope.
                    imod secret_isPublic $$ Hsxu with #Hpxu
                    ihave #HphK : isPublic hK $$ []
                    · iapply isPublic_hmqvK $$ Hpubpu' Hpxu HpubPu' HpubXu HpubPs' HpubXs
                    ihave #HpK : isPublic K $$ []
                    · iapply (isPublic_hash _).mpr; ileft
                      iapply (isPublic_tag _ _).mpr
                      simp only [isPublic_ofList_singleton]
                      iexact HphK
                    ihave #HpSK : isPublic SK $$ []
                    · iapply (isPublic_hash _).mpr; ileft
                      iapply (isPublic_tag _ _).mpr
                      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                      iframe HpK Hpubssid
                    imod termMeta_set (N := opN.@"compromised") true CoPset.subseteq_refl
                      $$ HtokComp with #Hcomp
                    have hαeq : α = si_s.blind := heα
                    rw [hαeq] at *
                    imod Hhook $$ %si_s Htokα with ⟨-, Hψ⟩
                    imodintro
                    iexists si_s
                    isplit; · ipureintro; exact heSK
                    isplit; · ipureintro; exact heuid
                    isplit; · ipureintro; rfl
                    isplit; · iexact Hpubck
                    isplit; · iexact Hpubsk
                    isplit
                    · unfold session
                      rw [heSK]
                      isplit; · iexact HmintedSK
                      isplit; · iintro !> -; iexact HpSK
                      ileft
                      isplit; · unfold compromised; iexact Hcomp
                      isplit; · iexact HpSK
                      icases Hppw with (#Hp | #Hp)
                      · ileft; iexact Hp
                      · iright
                        isplit
                        · ipureintro; rfl
                        · iexact Hp
                    isplitl [Hψ]; · iexact Hψ
                    isplitl []
                    · ileft; unfold compromised; iexact Hcomp
                    · ileft
                      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                      iframe HpK Hpubssid
                  · -- Honest envelope.
                    icases Hkeys with ⟨#Hkeypu, #Hkeyps, #Hprivpu, #Hprivps⟩
                    dsimp only [hK, si_s, serverSI] at heKK
                    obtain ⟨rfl, rfl, hpu, rfl⟩ :=
                      hmqvK_inj_cross isDh_g d_ne_e (exp_g_ne_gone p_u_s) heKK
                    obtain rfl := (exp_g_inj hpu).symm
                    subst heuid heα
                    imod freeze_secret $$ Hsxu with #HsxuFrozen
                    ihave #HephXu : hmqvEphemeral x_u $$ []
                    · unfold hmqvEphemeral; iframe HkeyXu HsxuFrozen
                    ihave #HmintedSi : minted (serverSI uid α (g.exp x_u) (g.exp p_u) p_s x_s).key $$ []
                    · rw [show serverSI uid α (g.exp x_u) (g.exp p_u) p_s x_s = si_s from rfl, heSK]
                      iexact HmintedSK
                    ihave #Hok := honest_session uid α p_u p_s x_u x_s φ ρ
                      $$ HNφ HpredH Hpubuid Hpubα Hkeypu Hkeyps HephXu HephXs HmintedSi
                    imod termMeta_set (N := opN.@"compromised") false CoPset.subseteq_refl
                      $$ HtokComp with #Hncomp
                    imod Hready $$ %φ %ρ HNφ HtokReady with Hres
                    imod Hhook $$ %si_s Htokα with ⟨Hgift, Hψ⟩
                    imod opaqueReady_alloc $$ HNφ Hgift with #HreadyU
                    imodintro
                    iexists si_s
                    isplit; · ipureintro; exact heSK
                    isplit; · ipureintro; rfl
                    isplit; · ipureintro; rfl
                    isplit; · iexact Hpubck
                    isplit; · iexact Hpubsk
                    isplit
                    · unfold session
                      icases Hok with ⟨#Hok₁, #Hok₂⟩
                      isplit; · iexact HmintedSi
                      isplit; · iintro !>; iexact Hok₂
                      iright
                      isplit
                      · iintro !> #Hc'
                        iunfold compromised at Hc'
                        icases termMeta_agree $$ Hc' Hncomp with %hcontra
                        exact Bool.noConfusion hcontra
                      isplit
                      · iintro !>; iexact Hok₁
                      · ipureintro; exact ⟨uid, α, x_u, p_u, p_s, x_s, rfl⟩
                    isplitl [Hψ]; · iexact Hψ
                    isplitl [Hres]
                    · iright; iexact Hres
                    · iright
                      inext; iintro !>
                      iexists si_s, x_u
                      isplit; · ipureintro; exact hesi
                      isplit; · ipureintro; exact ⟨uid, α, g.exp x_u, p_u, p_s, x_s, rfl⟩
                      isplit; · ipureintro; rfl
                      iframe HephXu HreadyU
              imod Hmod with ⟨%si, %heSK, %heuid, %heα, #Hpubck, #Hpubsk, #Hsess, Hψ, Hres, #Hauthu⟩
              wp_apply HL.wp_send $$ Hc []
              · icases Hauthu with (#Hpt | #Hauthu)
                · iapply (isPublic_hash _).mpr; ileft
                  iapply (isPublic_tag _ _).mpr; iexact Hpt
                · iapply isPublic_hash_intro $$ HpredAu [] Hauthu
                  simp only [minted_ofList_cons_cons, minted_ofList_singleton]
                  iframe HmintedK Hmintedssid
              -- `wp_pures` strips `▷` from `Hres` when it is `▷ φ si .init`.
              wp_pures
              wp_list
              wp_term_of_list
              wp_pures
              have hres : Spec.ofList [uid, SK] = si.result := by
                simp only [SessInfo.result, heSK, heuid]
              rw [hres]
              iapply HΦ $$ %(some si.result)
              imodintro
              iright
              iexists si
              isplit; · ipureintro; rfl
              isplit
              · unfold opaqueSessionFor
                rw [heSK, ← heuid]
                isplit; · ipureintro; rfl
                iframe Hpubuid HmintedSK Hpubck Hpubsk
              isplit; · iexact Hsess
              isplitl [Hψ]; · iexact Hψ
              iexact Hres
            · wp_pures
              iapply HΦ $$ %none
              imodintro
              ileft
              isplit; · ipureintro; rfl
              icases Hhook with ⟨HR, -⟩; iexact HR
          · iapply HΦ $$ %none
            ileft
            isplit; · ipureintro; rfl
            icases Hhook with ⟨HR, -⟩; iexact HR
        · wp_pures
          iapply HΦ $$ %none
          imodintro
          ileft
          isplit; · ipureintro; rfl
          icases Hhook with ⟨HR, -⟩; iexact HR
      · wp_pures
        iapply HΦ $$ %none
        imodintro
        ileft
        isplit; · ipureintro; rfl
        icases Hhook with ⟨HR, -⟩; iexact HR
    · iapply HΦ $$ %none
      ileft
      isplit; · ipureintro; rfl
      icases Hhook with ⟨HR, -⟩; iexact HR
  · wp_pures
    iapply HΦ $$ %none
    imodintro
    ileft
    isplit; · ipureintro; rfl
    icases Hhook with ⟨HR, -⟩; iexact HR

end

end CryptisExamples.OPAQUE
