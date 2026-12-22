module

public import CryptisExamples.AList.Proofs
public import CryptisExamples.OPAQUE.Proofs.Base

/-! Specifications of the OPAQUE server: `makeFile`, `accept`, `result`, `finish`, and `session`. -/

@[expose] public section

namespace CryptisExamples.OPAQUE

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode BigSepFinset BigSepS BigSepM Term Iris.Std
open CryptisExamples
open CryptisExamples.HMQV
  (hmqvK hmqvKey hmqvEphemeral minted_hmqvK isPublic_hmqvK_forged wp_hmqvKE)

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [OpaqueGS GF]
local bi (IProp GF)

/-! ### Helper lemmas for bases and server programs -/

private theorem isDh_of_mem_bases {t b : Term} (hb : b ∈ t.bases) : b.isDh = false := by
  simp only [bases, Finset.mem_image, Finsupp.mem_support_iff] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  have hwf := (PreTerm.wfDh_toVec t.wf_unfold).1 p hp
  simpa [Term.isDh, unfold_fold p, PreTerm.normalize_wf hwf.1] using hwf.2

private theorem bases_exp_expMono {k : Term} {μ : Multiset Term} {k_s : Nonce}
    (hk : k.isDh = false) (hμ : ∀ y ∈ μ, y.isMod = false) :
    ((expMono k μ).exp k_s).bases = {k} := by
  have hk_s : preFrac (k_s : Term) ≠ 0 := atom_preFrac_ne_zero rfl
  have hμ_ne : preFrac (ofFrac (Frac.ofPoly (Poly.mono μ))) ≠ 0 := by
    have h1 : Term.toFrac (ofFrac (Frac.ofPoly (Poly.mono μ))) ≠ 0 := by
      rw [toFrac_ofPoly_mono hμ]
      simpa [Frac.ofPoly] using Poly.mono_ne_zero μ
    exact Term.toFrac_eq_zero_iff.not.mp h1
  have hpv : preVec k = Finsupp.single k.unfold 1 := PreTerm.toVec_of_not_isDh hk
  ext b
  simp only [bases, Finset.mem_image, Finset.mem_singleton, expMono, preVec_exp,
    Finsupp.mem_support_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hpv] at hp
    change ((k_s : Term).preFrac • ((ofFrac (Frac.ofPoly (Poly.mono μ))).preFrac •
      Finsupp.single k.unfold (1 : Frac PreTerm))) p ≠ 0 at hp
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, _root_.mul_one] at hp
    have hpe : p = k.unfold := by
      by_contra hne
      exact hp (Finsupp.single_eq_of_ne hne)
    rw [hpe, fold_unfold]
  · intro hb
    rw [hb]
    refine ⟨k.unfold, ?_, fold_unfold k⟩
    rw [hpv]
    change ((k_s : Term).preFrac • ((ofFrac (Frac.ofPoly (Poly.mono μ))).preFrac •
      Finsupp.single k.unfold (1 : Frac PreTerm))) k.unfold ≠ 0
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, _root_.mul_one,
      Finsupp.single_eq_same]
    exact mul_ne_zero hk_s hμ_ne

omit [CryptisGS GF] [OpaqueGS GF] in
private theorem minted_oprfBases (t : Term) :
    minted (GF := GF) t -∗ [∗set] b ∈ oprfTermSetOfFinset t.bases, minted b := by
  iintro #Hm
  iapply bigSepS_forall.mpr
  iintro %b %hb
  have hb' : b ∈ t.bases := mem_oprfTermSetOfFinset.mp hb
  simp only [bases, Finset.mem_image, Finsupp.mem_support_iff] at hb'
  obtain ⟨p, hp, rfl⟩ := hb'
  have hwf := (PreTerm.wfDh_toVec t.wf_unfold).1 p hp
  have hne : Term.toFrac (Term.log (Term.fold p) t) ≠ 0 := by
    rw [ne_eq, Term.toFrac_eq_zero_iff, Term.preFrac_log, Term.unfold_fold p,
      PreTerm.normalize_wf hwf.1]
    exact hp
  iapply (Term.Subterm.of_log_ne_zero hne).minted $$ Hm

omit [CryptisGS GF] [OpaqueGS GF] in
private theorem wp_oprf (k x : Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hashResult "H" (Spec.ofList [x, (hashResult "H" x).exp k]))) ⊢
      WP hl(&oprf &(encode k) &(encode x)) {{ Ψ }} := by
  iintro H
  wp_rec; wp_pures
  wp_apply wp_H'
  wp_apply HL.wp_texp_exp
  wp_list
  wp_apply wp_H
  iexact H

omit [CryptisGS GF] [OpaqueGS GF] in
private theorem wp_authEnc (k : Key .senc) (v : Term) (Ψ : Val → IProp GF) :
    Ψ (encode (Term.sealed k (Spec.tag (ofNamespace (opN.@"AuthEnc")) v))) ⊢
      WP hl(&authEnc &(encode k) &(encode v)) {{ Ψ }} := by
  iintro H
  wp_rec; wp_pures
  rw [Key.encode_eq]
  wp_apply HL.wp_senc'
  unfold Spec.enc
  iexact H

/-! ### Password files and server database -/

/-- The server's password file for `pw`. -/
@[rocq_alias cryptis.examples.opaque.opaque_file]
abbrev opaqueFile (pw : Term) (file : Val) : IProp GF :=
  iprop(∃ (k_s p_s p_u : Nonce) (envelope : Term),
    ⌜file = encode (Spec.ofList [(k_s : Term), (p_s : Term), g.exp p_s, g.exp p_u, envelope])⌝ ∗
    minted (k_s : Term) ∗ oprfKey pw k_s ∗
    □ (isPublic (k_s : Term) ↔ ▷ □ stolen pw) ∗
    □ (∀ t', expPred (k_s : Term) t' ↔ ▷ □ oprfPred pw t') ∗
    isPublic envelope ∗ opaqueKeys pw p_u p_s)

/-- The database, with the password each file was registered with. -/
@[rocq_alias cryptis.examples.opaque.opaque_db]
abbrev opaqueDB (pwOf : Term → Term) (db : Cryptis.TermMap Val) : IProp GF :=
  iprop([∗map] k ↦ file ∈ db, isPublic k ∗ opaqueFile (pwOf k) file)

/-- The server's OPRF evaluation logs for all entries in `db`. -/
@[rocq_alias cryptis.examples.opaque.opaque_logs]
abbrev opaqueLogs (pwOf : Term → Term) (db : Cryptis.TermMap Val) : IProp GF :=
  iprop([∗map] k ↦ _file ∈ db, ∃ B, oprfLog (pwOf k) B)

@[rocq_alias cryptis.examples.opaque.public_opaque_file]
theorem isPublic_opaqueFile (pw : Term) (file : Val) :
    opaqueFile (GF := GF) pw file -∗ stolen pw -∗ ∃ t : Term, ⌜file = encode t⌝ ∗ isPublic t := by
  iintro ⟨%k_s, %p_s, %p_u, %envelope, %rfl, -, -, #Hsk, -, #Hpenv, #Hkeys⟩ #Hst
  icases Hkeys with ⟨#HkeyU, #HkeyS, -, #Hss⟩
  iexists Spec.ofList [(k_s : Term), (p_s : Term), g.exp p_s, g.exp p_u, envelope]
  isplit; · ipureintro; rfl
  simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
  isplit
  · icases Hsk with ⟨-, #Hsk₂⟩
    iapply Hsk₂; inext; iintro !>; iexact Hst
  isplit
  · icases Hss with ⟨-, #Hss₂⟩
    iapply Hss₂; inext; iintro !>; iexact Hst
  isplit
  · iapply hmqvKey_isPublic $$ HkeyS
  isplit
  · iapply hmqvKey_isPublic $$ HkeyU
  · iexact Hpenv

@[rocq_alias cryptis.examples.opaque.wp_make_file]
theorem wp_makeFile (pw : Term) :
    {{ cryptisCtx ∗ opaqueCtx ∗ minted pw ∗
       termToken pw (↑(opN.@"log") ∪ ↑(opN.@"key")) }}
      hl(&Server.makeFile &(encode pw))
    {{ (file : Term), RET encode file; opaqueFile pw (encode file) ∗ oprfLog pw ∅ }} := by
  iintro %Φ ⟨#HCryptis, ⟨#Hhashpred, -, -, #Hsencpred⟩, #Hmintedpw, Htok⟩ HΦ
  have hLogSub : (↑(opN.@"log") : CoPset) ⊆ ↑(opN.@"log") ∪ ↑(opN.@"key") :=
    fun _ h => LawfulSet.mem_union.mpr (.inl h)
  icases (termToken_difference hLogSub).mp $$ Htok with ⟨HtokLog, HtokKey⟩
  imod oprfLog_alloc $$ HtokLog with Hlog
  wp_rec
  wp_apply HL.wp_mkNonce_freshN ∅ (fun _ => stolen pw) (oprfPred pw) (fun t => {Term.inv t})
    $$ HCryptis [] [] with %k_s - #Hmintedks #Hprivateks #Hexpks - -
  · iintro %t %ht; simp at ht
  · iintro %t
    iapply (bigSepFinset_singleton _).mpr
    rw [(minted_inv _).to_eq]
    iintro !>; isplit <;> (iintro #H; iexact H)
  have hKeySub : (↑(opN.@"key") : CoPset) ⊆ (↑(opN.@"log") ∪ ↑(opN.@"key")) \ ↑(opN.@"log") := by
    have hd : ↑(opN.@"key") ## ↑(opN.@"log") := by solve_ndisj
    intro x hx
    exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (.inr hx), fun hl => hd x ⟨hx, hl⟩⟩
  imod termMeta_set (N := opN.@"key") (k_s : Term) hKeySub $$ HtokKey with #Hkey
  wp_pures
  wp_apply wp_oprf
  wp_apply HL.wp_deriveSEncKey
  wp_pures
  wp_apply HL.wp_mkNonce_freshN ∅ (fun _ => stolen pw) dhKeyShare (fun t => {Term.inv t})
    $$ HCryptis [] [] with %p_s - #Hmintedps #Hprivateps #Hexpps - -
  · iintro %t %ht; simp at ht
  · iintro %t
    iapply (bigSepFinset_singleton _).mpr
    rw [(minted_inv _).to_eq]
    iintro !>; isplit <;> (iintro #H; iexact H)
  wp_pures
  wp_apply HL.wp_mkNonce_freshN ∅ (fun _ => isPublic pw) dhKeyShare (fun t => {Term.inv t})
    $$ HCryptis [] [] with %p_u - #Hmintedpu #Hprivatepu #Hexppu - -
  · iintro %t %ht; simp at ht
  · iintro %t
    iapply (bigSepFinset_singleton _).mpr
    rw [(minted_inv _).to_eq]
    iintro !>; isplit <;> (iintro #H; iexact H)
  wp_pures
  wp_apply HL.wp_texp_exp
  wp_pures
  wp_apply HL.wp_texp_exp
  wp_list
  wp_term_of_list
  wp_apply wp_authEnc
  wp_list
  wp_term_of_list
  ihave #Hkeys : opaqueKeys pw p_u p_s $$ []
  · unfold opaqueKeys hmqvKey
    iframe Hmintedpu Hexppu Hmintedps Hexpps Hprivatepu Hprivateps
  ihave #HpubPs : isPublic (g.exp p_s) $$ []
  · iapply hmqvKey_isPublic; unfold hmqvKey; iframe Hmintedps Hexpps
  ihave #HpubPu : isPublic (g.exp p_u) $$ []
  · iapply hmqvKey_isPublic; unfold hmqvKey; iframe Hmintedpu Hexppu
  iapply HΦ
  isplitl []
  · unfold opaqueFile
    iexists k_s, p_s, p_u, _
    isplit; · ipureintro; rfl
    isplit; · iexact Hmintedks
    isplit; · unfold oprfKey; iexact Hkey
    isplit; · iexact Hprivateks
    isplit; · iexact Hexpks
    isplit
    · iapply isPublic_senc_intro _ (opN.@"AuthEnc") envelopePred _ $$ Hsencpred [] [] [] []
      · rw [(minted_coe_key _).to_eq, (minted_hashResult _ _).to_eq]
        simp only [minted_ofList_cons_cons, minted_ofList_singleton]
        isplit; · iexact Hmintedpw
        iapply minted_exp_intro
        isplit
        · iapply (minted_hashResult "H" pw).mpr $$ Hmintedpw
        · iexact Hmintedks
      · simp only [minted_ofList_cons_cons, minted_ofList_singleton]
        isplit; · iexact Hmintedpu
        isplit
        · iapply isPublic_minted $$ HpubPu
        · iapply isPublic_minted $$ HpubPs
      · iintro !>
        iexists pw, (hashResult "H" pw).exp k_s, p_u, p_s
        isplit; · ipureintro; rfl
        isplit; · ipureintro; rfl
        iexact Hkeys
      · iintro !> #Hcomp
        irevert Hcomp
        rw [(isPublic_coe_key _).to_eq]
        iintro #Hcomp
        ihave #Hpubpw : ▷ □ isPublic pw $$ []
        · icases isPublic_hash_elim $$ Hhashpred Hcomp with (#Hpub | ⟨-, #Hcontra⟩)
          · irevert Hpub
            simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
            iintro ⟨#Hppw, -⟩
            inext; iintro !>; iexact Hppw
          · inext
            iexfalso
            iapply HPred_oprfKey $$ [] Hcontra
            unfold oprfKey; iexact Hkey
        icases Hprivatepu with ⟨-, #Hpr₂⟩
        ihave #Hpubpu := Hpr₂ $$ Hpubpw
        simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
        iframe Hpubpu HpubPu HpubPs
    · iexact Hkeys
  · iexact Hlog

/-! ### Server session -/

/-- The value returned by `Server.accept` and passed to `Server.finish`. -/
@[rocq_alias cryptis.examples.opaque.server_state_val]
abbrev serverStateVal (si : SessInfo) : Val :=
  hl_val((&(encode si.result), (&(encode si.K), &(encode si.ssid))))

/-- The ghost state kept by the server between `accept` and `finish`. -/
@[rocq_alias cryptis.examples.opaque.server_state]
abbrev serverState (pwOf : Term → Term) (si : SessInfo) : IProp GF :=
  iprop(∃ (uid α X_u : Term) (p_u p_s x_s : Nonce),
    ⌜si = serverSI uid α X_u (g.exp p_u) p_s x_s⌝ ∗
    isPublic uid ∗ isPublic α ∗
    opaqueKeys (pwOf uid) p_u p_s ∗ hmqvEphemeral x_s ∗
    minted si.key ∗
    termToken (g.exp x_s) ↑(opN.@"ready") ∗
    termToken (g.exp x_s) ↑(opN.@"compromised"))

omit [CryptisGS GF] [OpaqueGS GF] in
@[rocq_alias cryptis.examples.opaque.wp_server_result]
theorem wp_server_result (si : SessInfo) :
    {{ True }} hl(&Server.result &(serverStateVal si)) {{ RET encode si.result; True }} := by
  iintro %Φ - HΦ
  wp_rec; wp_pures
  iapply HΦ $$ [//]

/-- Specification of `Server.accept`. -/
@[rocq_alias cryptis.examples.opaque.wp_server_accept]
theorem wp_server_accept (db c : Val) (pwOf : Term → Term) (alist : AList.TermMap)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (ψ : SessInfo → IProp GF) (R : IProp GF) :
    {{ cryptisCtx ∗ opaqueCtx ∗ opaquePred φ ρ ∗ channel c ∗
       AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist ∗ opaqueDB pwOf alist ∗
       (R ∧ ∀ si, termToken si.sshare (⊤ \ ↑opN) ={⊤}=∗ φ si .init ∗ ψ si) }}
      hl(&Server.accept &db &c)
    {{ (v : Val), RET v;
      AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist ∗
      (⌜v = hl_val(none())⌝ ∗ R ∨ ∃ si,
        ⌜v = hl_val(some(&(serverStateVal si)))⌝ ∗
        ⌜serverSession si⌝ ∗
        opaqueSessionFor si.uid si ∗
        (∃ (k_s p_s : Nonce) (envelope : Term),
          ⌜alist[si.uid]? = some (encode (Spec.ofList [(k_s : Term), (p_s : Term),
            si.skey, si.ckey, envelope]))⌝) ∗
        serverState pwOf si ∗ ψ si) }} := by
  iintro %Φ ⟨#HCryptis, ⟨#HpredH, #HpredAs, #HpredAu, -⟩, #HNφ, #Hc, Hdb, Hlogs, #Hmap, Hhook⟩ HΦ
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %m1 #Hpubm1
  wp_list_of_term m1
  · wp_pures
    wp_list_match uid α X_u
    · wp_pures
      wp_eq_term hXuOne
      · wp_pures
        iapply HΦ $$ %(hl_val(none()))
        imodintro
        isplitl [Hdb]; · iexact Hdb
        isplitl [Hlogs]; · iexact Hlogs
        ileft
        isplit; · ipureintro; rfl
        icases Hhook with ⟨HR, -⟩; iexact HR
      · wp_pures
        wp_apply AList.Impure.wp_find ⊤ db alist uid $$ Hdb with Hdb
        cases hdbUid : alist[uid]? with
        | none =>
          simp only [encode_none]
          wp_pures
          iapply HΦ $$ %(hl_val(none()))
          imodintro
          isplitl [Hdb]; · iexact Hdb
          isplitl [Hlogs]; · iexact Hlogs
          ileft
          isplit; · ipureintro; rfl
          icases Hhook with ⟨HR, -⟩; iexact HR
        | some file =>
          simp only [encode_some, encode_val]
          wp_expr_simp
          wp_pures
          ihave #Hentry := bigSepM_lookup hdbUid $$ Hmap
          icases Hentry with ⟨-, %k_s, %p_s, %p_u, %envelope, %rfl, #Hmks, -, #Hprivks, #Hexpks,
            #Hpenv, #Hkeypu, #Hkeyps, #Hprivpu, #Hprivps⟩
          ihave #HpubPs := hmqvKey_isPublic $$ Hkeyps
          ihave #HpubPu := hmqvKey_isPublic $$ Hkeypu
          ihave ⟨#Hminps, #Hexpps⟩ := Hkeyps
          ihave ⟨#Hminpu, #Hexppu⟩ := Hkeypu
          wp_apply HL.wp_listOfTerm
          rw [Spec.toList_ofList]
          wp_pures
          wp_list_match k_s' p_s' P_s' P_u' envelope' with hlistEq
          · simp only [List.cons.injEq, _root_.and_true] at hlistEq
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hlistEq
            wp_pures
            irevert Hpubm1
            simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
            iintro ⟨#Hpuid, #Hpα, #HpXu⟩
            ihave #Hminuid := isPublic_minted $$ Hpuid
            ihave #Hminα := isPublic_minted $$ Hpα
            ihave #HminXu := isPublic_minted $$ HpXu
            ihave #HminPs := isPublic_minted $$ HpubPs
            ihave #HminPu := isPublic_minted $$ HpubPu
            wp_apply HL.wp_mkNonce_freshN ∅ (fun _ => iprop(False)) dhKeyShare (fun t => {g.exp t})
              $$ HCryptis [] [] with %x_s - #Hmintedxs #Hprivatexs #Hexpxs - HtokXs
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
            ihave HtokXs : termToken (g.exp x_s) ⊤ $$ [HtokXs]
            · iapply (bigSepFinset_singleton (g.exp x_s)).mp $$ HtokXs
            ihave #HephXs : hmqvEphemeral x_s $$ []
            · unfold hmqvEphemeral hmqvKey
              isplit; · iframe Hmintedxs Hexpxs
              iintro !>
              isplit
              · iintro #Hp
                icases Hprivatexs with ⟨#Hpr₁, -⟩
                ihave #Hf := Hpr₁ $$ Hp
                inext; icases Hf with #⟨⟩
              · iintro #Hf
                icases Hprivatexs with ⟨-, #Hpr₂⟩
                iapply Hpr₂; inext; icases Hf with ⟨⟩
            ihave ⟨#HkeyXs, -⟩ := HephXs
            let si : SessInfo := serverSI uid α X_u (g.exp p_u) p_s x_s
            wp_pures
            wp_apply HL.wp_texp_exp
            wp_pures
            wp_apply HL.wp_texp_exp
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
            wp_list
            wp_term_of_list
            wp_pures
            ihave #HminXs : minted (g.exp x_s) $$ []
            · iapply minted_exp_intro
              isplit
              · exact true_intro.trans (minted_int 0).mpr
              · iexact Hmintedxs
            ihave #HmintedSK : minted si.key $$ []
            · iapply (minted_hashResult "SK" _).mpr
              simp only [minted_ofList_cons_cons, minted_ofList_singleton]
              isplit
              · iapply (minted_hashResult "H" _).mpr
                simp only [minted_ofList_singleton]
                iapply minted_hmqvK $$ Hminps Hmintedxs HminPs HminXs HminPu HminXu
              · iapply (minted_hashResult "H" _).mpr
                simp only [minted_ofList_cons_cons, minted_ofList_singleton]
                iframe Hminuid Hminα
            icases (termToken_difference (t := g.exp x_s) (E1 := ↑(opN.@"ready")) (E2 := ⊤)
                CoPset.subseteq_top).mp $$ HtokXs with ⟨HtokReady, HtokXs⟩
            have hCompSub : ↑(opN.@"compromised") ⊆ (⊤ : CoPset) \ ↑(opN.@"ready") := by
              have hd : ↑(opN.@"compromised") ## ↑(opN.@"ready") := by solve_ndisj
              intro x hx
              exact LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top x hx, fun hr => hd x ⟨hx, hr⟩⟩
            icases (termToken_difference hCompSub).mp $$ HtokXs with ⟨HtokComp, HtokXs⟩
            have hDropSub : (⊤ : CoPset) \ ↑opN ⊆
                ((⊤ : CoPset) \ ↑(opN.@"ready")) \ ↑(opN.@"compromised") := by
              intro x hx
              have ⟨hxT, hxN⟩ := LawfulSet.mem_diff.mp hx
              refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_diff.mpr ⟨hxT, fun hr => hxN ?_⟩,
                fun hc => hxN ?_⟩
              · exact nclose_subseteq' "ready" CoPset.subseteq_refl x hr
              · exact nclose_subseteq' "compromised" CoPset.subseteq_refl x hc
            ihave HtokXs := termToken_drop hDropSub $$ HtokXs
            icases Hhook with ⟨-, Hhook⟩
            imod Hhook $$ %si HtokXs with ⟨Hgift, Hψ⟩
            imod opaqueReady_alloc $$ HNφ Hgift with #Hready
            ihave #HmBases := minted_oprfBases α $$ Hminα
            icases bigSepM_lookup_acc hdbUid $$ Hlogs with ⟨⟨%B, Hlog⟩, HcloseLogs⟩
            imod oprfLog_query $$ HmBases Hlog with ⟨Hlog, #Hqueried⟩
            ihave Hlogs := HcloseLogs $$ [Hlog]
            · iexists _; iexact Hlog
            wp_apply HL.wp_send $$ Hc []
            · simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
              isplit
              · iapply isPublic_exp_consent rfl $$ Hmks [] Hpα
                iintro !> %k %μ %hkα %hμA -
                icases Hexpks $$ %((expMono k μ).exp k_s) with ⟨-, #Hexpks₂⟩
                iapply Hexpks₂
                inext; iintro !>
                iexists k
                isplit
                · iapply bigSepS_forall.mp $$ Hqueried %k %(mem_oprfTermSetOfFinset.mpr hkα)
                · ipureintro
                  exact bases_exp_expMono (isDh_of_mem_bases hkα) hμA
              isplit
              · iapply hmqvKey_isPublic $$ HkeyXs
              isplit
              · iexact Hpenv
              · iapply isPublic_hash_intro $$ HpredAs [] []
                · iapply (minted_hashResult "SK" _).mp $$ HmintedSK
                · inext; iintro !>
                  iexists uid, α, X_u, p_u, p_s, x_s
                  isplit; · ipureintro; rfl
                  iframe HephXs HpubPu HpubPs Hready
            wp_pures
            wp_list
            wp_term_of_list
            wp_pures
            iapply HΦ $$ %(hl_val(some(&(serverStateVal si))))
            imodintro
            isplitl [Hdb]; · iexact Hdb
            isplitl [Hlogs]; · iexact Hlogs
            iright
            iexists si
            isplit; · ipureintro; rfl
            isplit; · ipureintro; exact ⟨uid, α, X_u, p_u, p_s, x_s, rfl⟩
            isplit
            · unfold opaqueSessionFor
              isplit; · ipureintro; rfl
              iframe Hpuid HmintedSK HpubPu HpubPs
            isplit
            · iexists k_s, p_s, envelope
              ipureintro; exact hdbUid
            isplitl [HtokReady HtokComp]
            · unfold serverState opaqueKeys
              iexists uid, α, X_u, p_u, p_s, x_s
              isplit; · ipureintro; rfl
              iframe Hpuid Hpα Hkeypu Hkeyps Hprivpu Hprivps HephXs HmintedSK HtokReady HtokComp
            · iexact Hψ
          · simp at hlistEq
    · iapply HΦ $$ %(hl_val(none()))
      isplitl [Hdb]; · iexact Hdb
      isplitl [Hlogs]; · iexact Hlogs
      ileft
      isplit; · ipureintro; rfl
      icases Hhook with ⟨HR, -⟩; iexact HR
  · wp_pures
    iapply HΦ $$ %(hl_val(none()))
    imodintro
    isplitl [Hdb]; · iexact Hdb
    isplitl [Hlogs]; · iexact Hlogs
    ileft
    isplit; · ipureintro; rfl
    icases Hhook with ⟨HR, -⟩; iexact HR

/-- Specification of `Server.finish`. -/
@[rocq_alias cryptis.examples.opaque.wp_server_finish]
theorem wp_server_finish (c : Val) (pwOf : Term → Term) (si : SessInfo)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF) :
    {{ cryptisCtx ∗ opaqueCtx ∗ opaquePred φ ρ ∗ channel c ∗ serverState pwOf si }}
      hl(&Server.finish &c &(serverStateVal si))
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∨
      ⌜r = some si.result⌝ ∗
      session (pwOf si.uid) ρ .resp si ∗
      (compromised .resp si ∨ φ si .resp) }} := by
  iintro %Φ ⟨#HCryptis, ⟨#HpredH, #HpredAs, #HpredAu, -⟩, #HNφ, #Hc,
    ⟨%uid, %α, %X_u, %p_u, %p_s, %x_s, %rfl, #Hpuid, #Hpα, #Hkeys, #HephXs, #HmintedSK,
      HtokReady, HtokComp⟩⟩ HΦ
  icases Hkeys with ⟨#Hkeypu, #Hkeyps, #Hprivpu, -⟩
  ihave ⟨#HkeyXs, #HsXs⟩ := HephXs
  let si : SessInfo := serverSI uid α X_u (g.exp p_u) p_s x_s
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %m3 #Hm3pub
  wp_list
  wp_apply wp_prf
  wp_eq_term heq
  · subst heq
    ihave #Hauth : isPublic (Spec.ofList [si.K, si.ssid]) ∨
        ▷ □ AuPred (Spec.ofList [si.K, si.ssid]) $$ []
    · icases isPublic_hash_elim $$ HpredAu Hm3pub with (#Hp | ⟨-, #Hp⟩)
      · ileft; iexact Hp
      · iright; iexact Hp
    -- First pure step (`if #true then ...`) strips `▷` from `Hauth`.
    wp_pure
    icases Hauth with (#Hpt | #Hauth)
    · -- Forged A_u: the key is public and so is the password.
      ihave #HpSK : isPublic si.key $$ []
      · iapply (isPublic_hash _).mpr; ileft
        iapply (isPublic_tag _ _).mpr; iexact Hpt
      ihave #Hppw : ▷ □ isPublic (pwOf uid) $$ []
      · irevert Hpt
        simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
        iintro ⟨#HpK, -⟩
        icases isPublic_hash_elim $$ HpredH HpK with (#Hpt' | ⟨-, #Hcontra⟩)
        · irevert Hpt'
          simp only [isPublic_ofList_singleton]
          iintro #HpK'
          icases isPublic_hmqvK_forged opN g "e" "d" p_s x_s p_u (g.exp p_s) (g.exp x_s) X_u
              isDh_g d_ne_e.symm $$ Hkeyps HkeyXs Hkeypu HpK' with (#Hp | ⟨-, #Hp⟩)
          · icases Hprivpu with ⟨#Hpr₁, -⟩
            iapply Hpr₁ $$ Hp
          · icases HsXs with ⟨#Hs₁, -⟩
            ihave #Hf := Hs₁ $$ Hp
            inext; icases Hf with #⟨⟩
        · inext; icases HPred_single $$ Hcontra with ⟨⟩
      -- Pure steps of `Server.result` strip `▷` from `Hppw`.
      wp_apply wp_server_result si $$ [//] with -
      wp_pures
      imod termMeta_set (N := opN.@"compromised") true CoPset.subseteq_refl $$ HtokComp with #Hcomp
      iapply HΦ $$ %(some si.result)
      imodintro
      iright
      isplit; · ipureintro; rfl
      isplit
      · unfold session
        isplit; · iexact HmintedSK
        isplit; · iintro !> -; iexact HpSK
        ileft
        isplit; · unfold compromised; iexact Hcomp
        isplit; · iexact HpSK
        ileft; iexact Hppw
      · ileft; unfold compromised; iexact Hcomp
    · -- Honest client.
      icases Hauth with ⟨%si', %x_u, %he, %hss', %heX, #HephXu, #HreadyU⟩
      have hss : serverSession si := ⟨uid, α, X_u, p_u, p_s, x_s, rfl⟩
      have hvs' : vettedServer si' := by
        obtain ⟨uid', α', X', p_u', p_s', x_s', rfl⟩ := hss'
        have hX' : X' = g.exp x_u := heX
        subst hX'
        exact ⟨uid', α', x_u, p_u', p_s', x_s', rfl⟩
      have hek : si.key = si'.key := congrArg (hashResult "SK") he
      have hesi : si = si' := serverSession_key_inj hss hvs' hek
      have heXu : X_u = g.exp x_u := by rw [← heX, ← hesi]
      subst heXu hesi
      ihave #Hok := honest_session uid α p_u p_s x_u x_s φ ρ
        $$ HNφ HpredH Hpuid Hpα Hkeypu Hkeyps HephXu HephXs HmintedSK
      imod termMeta_set (N := opN.@"compromised") false CoPset.subseteq_refl $$ HtokComp with #Hncomp
      imod HreadyU $$ %φ %ρ HNφ HtokReady with Hres
      -- Pure steps of `Server.result` strip `▷` from `Hres`.
      wp_apply wp_server_result si $$ [//] with -
      wp_pures
      iapply HΦ $$ %(some si.result)
      imodintro
      iright
      isplit; · ipureintro; rfl
      isplit
      · unfold session
        icases Hok with ⟨#Hok₁, #Hok₂⟩
        isplit; · iexact HmintedSK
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
      · iright; iexact Hres
  · wp_pures
    iapply HΦ $$ %none
    imodintro
    ileft; ipureintro; rfl

/-- Specification of `Server.session` (`accept` followed by `finish`). -/
@[rocq_alias cryptis.examples.opaque.wp_server_session]
theorem wp_server_session (db c : Val) (pwOf : Term → Term) (alist : AList.TermMap)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (ψ : SessInfo → IProp GF) :
    {{ cryptisCtx ∗ opaqueCtx ∗ opaquePred φ ρ ∗ channel c ∗
       AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist ∗ opaqueDB pwOf alist ∗
       (∀ si, termToken si.sshare (⊤ \ ↑opN) ={⊤}=∗ φ si .init ∗ ψ si) }}
      hl(&Server.session &db &c)
    {{ (r : Option Term), RET encode r;
      AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist ∗
      (⌜r = none⌝ ∨ ∃ si,
        ⌜r = some si.result⌝ ∗
        ⌜serverSession si⌝ ∗
        opaqueSessionFor si.uid si ∗
        (∃ (k_s p_s : Nonce) (envelope : Term),
          ⌜alist[si.uid]? = some (encode (Spec.ofList [(k_s : Term), (p_s : Term),
            si.skey, si.ckey, envelope]))⌝) ∗
        session (pwOf si.uid) ρ .resp si ∗ ψ si ∗
        (compromised .resp si ∨ φ si .resp)) }} := by
  iintro %Φ ⟨#Hctx, #Hoctx, #HNφ, #Hchan, Hdb, Hlogs, #Hodb, Hhook⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_server_accept db c pwOf alist φ ρ ψ iprop(True)
    $$ [Hdb Hlogs Hhook] with %v ⟨Hdb, Hlogs, (⟨%rfl, -⟩ | ⟨%si, %rfl, %hss, #Hsf, #Hlk, Hst, Hψ⟩)⟩
  · iframe Hctx Hoctx HNφ Hchan Hdb Hlogs Hodb
    isplit
    · ipureintro; trivial
    · iexact Hhook
  · wp_pures
    iapply HΦ $$ %none
    imodintro
    iframe Hdb Hlogs
    ileft; ipureintro; rfl
  · wp_pures
    wp_apply wp_server_finish c pwOf si φ ρ $$ [Hst] with %r (⟨%rfl⟩ | ⟨%rfl, #Hsess, Hres⟩)
    · iframe Hctx Hoctx HNφ Hchan Hst
    · iapply HΦ $$ %none
      iframe Hdb Hlogs
      ileft; ipureintro; rfl
    · iapply HΦ $$ %(some si.result)
      iframe Hdb Hlogs
      iright
      iexists si
      isplit; · ipureintro; rfl
      isplit; · ipureintro; exact hss
      iframe Hsf Hlk Hsess Hψ Hres

end

end CryptisExamples.OPAQUE
