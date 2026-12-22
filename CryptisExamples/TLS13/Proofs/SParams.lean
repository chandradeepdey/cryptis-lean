module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl
public import CryptisExamples.TLS13.Proofs.Base
public import CryptisExamples.TLS13.Proofs.Meth
public import CryptisExamples.TLS13.Proofs.SShare
public import CryptisExamples.TLS13.Proofs.CParams

/-! TLS 1.3 handshake — `SParams` (server parameters / ServerHello) proofs.

WP specifications for `SParams.I.hello`, `SParams.I.check`, and `SParams.I.verify`,
the ServerHello seal/sign predicates and context (`sparamsCtx` / `sparamsCtx_alloc`),
the `sparamsWf` invariant, and `sparams_public_hello` / `sparams_public_checkE`. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode

section SParamsWPs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.wp_SParams_case]
theorem wp_sparams_case (sp : SParams) (f : Val) (E : CoPset) (Φ : Val → IProp GF) :
    WP hl(&f &(encode (SShare.termOf sp.share)) &(encode sp.verifKey) &(encode sp.other)) @ E {{ Φ }} -∗
    WP hl(&SParams.I.case &(encode (SParams.termOf sp)) &f) @ E {{ Φ }} := by
  iintro Hpost
  unfold SParams.I.case
  wp_pures
  wp_list_of_term l with hl
  · simp only [SParams.termOf, Spec.ofList_inj] at hl; subst hl
    wp_pures
    wp_list_match x1 x2 x3 with hm
    · rcases hm with ⟨rfl, rfl, rfl⟩
      wp_pures
      simp only [Key.encode_eq] at *
      iexact Hpost
    · exact absurd rfl hm
  · simp [SParams.termOf, Spec.toList] at hl

@[rocq_alias cryptis.examples.tls13.wp_SParams_hello_pub]
theorem wp_sparams_helloPub (N : Namespace) (sp : SParams) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (SParams.helloPub N sp)) -∗
    WP hl(&(SParams.I.helloPub N) &(encode (SParams.termOf sp))) @ E {{ Φ }} := by
  iintro Hpost
  unfold SParams.I.helloPub
  wp_pures
  iapply wp_sparams_case
  wp_pures; wp_list
  wp_apply wp_sshare_encode
  wp_list; wp_term_of_list
  irevert Hpost; simp only [SParams.helloPub]; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_SParams_hello]
theorem wp_sparams_hello (N : Namespace) (sp : SParams) (Φ : Val → IProp GF) :
    Φ (encode (SParams.hello N sp)) -∗
    WP hl(&(SParams.I.hello N) &(encode (SParams.termOf sp))) {{ Φ }} := by
  iintro Hpost
  unfold SParams.I.hello
  wp_pures
  iapply wp_sparams_case
  wp_pures
  wp_apply wp_sparams_helloPub
  wp_pures; wp_hash; wp_pures
  unfold HL.sign; wp_pures
  simp only [Key.encode_eq]
  wp_apply HL.wp_enc
  wp_list
  wp_apply HL.wp_pkey
  wp_list; wp_term_of_list; wp_pures
  wp_apply wp_sshare_sessionKeyOf
  wp_pures
  simp only [Key.encode_eq]
  wp_apply HL.wp_senc'
  wp_pures; wp_list; wp_term_of_list
  irevert Hpost; simp only [SParams.hello, SParams.helloPriv, Spec.enc]; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_SParams_verify]
theorem wp_sparams_verify (N k x sig : Term) (Φ : Val → IProp GF) :
    Φ (encode (SParams.verify k N x sig)) -∗
    WP hl(&SParams.I.verify &(encode k) &(encode N) &(encode x) &(encode sig)) {{ Φ }} := by
  iintro Hpost
  unfold SParams.I.verify HL.verify
  wp_pures
  wp_apply HL.wp_dec
  cases hdec : Spec.dec k N sig with
  | none =>
    irevert Hpost; simp only [SParams.verify, hdec, encode_none, encode_bool]; iintro Hpost
    wp_expr_simp; wp_pures; imodintro; iexact Hpost
  | some y =>
    irevert Hpost; simp only [SParams.verify, hdec, encode_some]; iintro Hpost
    wp_expr_simp; wp_pures; wp_hash
    wp_apply HL.wp_eqTerm
    irevert Hpost; simp only [encode_bool]; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_SParams_check]
theorem wp_sparams_check (N : Namespace) (cp : CParams) (sh : Term) (Φ : Val → IProp GF) :
    Φ (encode ((fun p : Term × SShare => (p.1, SShare.termOf p.2)) <$> SParams.check N cp sh)) -∗
    WP hl(&(SParams.I.check N) &(encode (CParams.termOf cp)) &(encode sh)) {{ Φ }} := by
  iintro Hpost
  unfold SParams.I.check
  wp_pures
  wp_list_of_term l with hl
  · simp only [CParams.termOf, Spec.ofList_inj] at hl; subst hl
    wp_pures
    wp_list_match x1 x2 with hm
    · rcases hm with ⟨rfl, rfl⟩
      wp_pures
      wp_list_of_term lsh with hlsh
      · subst hlsh; wp_pures
        wp_list_match pub sig with hmsh
        · subst hmsh; wp_pures
          wp_list_of_term lpub with hlpub
          · subst hlpub; wp_pures
            wp_list_match sKex sOther with hmpub
            · subst hmpub; wp_pures
              wp_apply wp_sshare_check
              cases hchk : SShare.check N cp.share sKex with
              | none =>
                irevert Hpost
                simp only [SParams.check, Spec.toList_ofList, hchk, Option.map_eq_map,
                  Option.map_none, encode_none]
                iintro Hpost; wp_expr_simp; wp_pures; imodintro; iexact Hpost
              | some res =>
                simp only [Option.map_eq_map, Option.map_some, encode_some]
                wp_expr_simp; wp_pures
                wp_apply wp_sshare_sessionKeyOf'
                wp_pures
                wp_sdec decSig with hdec
                · subst hdec; wp_pures
                  have hdec_eq : Spec.dec (SShare.sessionKeyOf' res : Term)
                      (Term.ofNamespace (N.@"server_hello"))
                      ((SShare.sessionKeyOf' res : Term).sealed
                        (Spec.tag (Term.ofNamespace (N.@"server_hello")) decSig)) = some decSig :=
                    Spec.dec_eq_some_iff.mpr ⟨_, Spec.openKey_senc _, rfl⟩
                  wp_list_of_term ldec with hldec
                  · subst hldec; wp_pures
                    wp_list_match verifKey sig' with hmdec
                    · subst hmdec; wp_pures
                      unfold HL.isVerifyKey; wp_pures
                      wp_apply HL.wp_hasKeyType
                      cases hkt : Spec.hasKeyType .verify verifKey with
                      | false =>
                        wp_pures; imodintro
                        irevert Hpost
                        simp only [SParams.check, Spec.toList_ofList, hchk, hdec_eq,
                          hkt, Bool.false_eq_true, ↓reduceIte, Option.map_none,
                          encode_none]
                        iintro Hpost; iexact Hpost
                      | true =>
                        wp_pures
                        wp_eq_term heq
                        · subst heq; wp_pures
                          wp_apply wp_sparams_verify
                          cases hver : SParams.verify verifKey (Term.ofNamespace (N.@"server_hello_sig"))
                              (Spec.ofList [sKex, cp.other]) sig' with
                          | false =>
                            simp only [encode_bool]; wp_expr_simp; wp_pures; imodintro
                            irevert Hpost
                            simp only [SParams.check, Spec.toList_ofList, hchk, hdec_eq,
                              hkt, ↓reduceIte, hver, Bool.false_eq_true,
                              Option.map_none, encode_none]
                            iintro Hpost; iexact Hpost
                          | true =>
                            simp only [encode_bool]; wp_expr_simp; wp_pures; imodintro
                            irevert Hpost
                            simp only [SParams.check, Spec.toList_ofList, hchk, hdec_eq,
                              hkt, ↓reduceIte, hver, Option.map_some, encode_some,
                              encode_pair]
                            iintro Hpost; iexact Hpost
                        · wp_pures; imodintro
                          irevert Hpost
                          simp only [SParams.check, Spec.toList_ofList, hchk, hdec_eq,
                            hkt, ↓reduceIte, heq, Option.map_none, encode_none]
                          iintro Hpost; iexact Hpost
                    · rcases ldec with _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩
                      all_goals first
                        | exact absurd rfl hmdec
                        | (irevert Hpost; simp only [SParams.check, Spec.toList_ofList, hchk,
                            hdec_eq, Option.map_none, encode_none]
                           iintro Hpost; iexact Hpost)
                  · wp_pures; imodintro
                    irevert Hpost
                    simp only [SParams.check, Spec.toList_ofList, hchk, hdec_eq, hldec,
                      Option.map_none, encode_none]
                    iintro Hpost; iexact Hpost
                · wp_pures; imodintro
                  irevert Hpost
                  simp only [SParams.check, Spec.toList_ofList, hchk, hdec,
                    Option.map_none, encode_none]
                  iintro Hpost; iexact Hpost
            · rcases lpub with _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩
              all_goals first
                | exact absurd rfl hmpub
                | (irevert Hpost; simp only [SParams.check, Spec.toList_ofList, Option.map_eq_map,
                    Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
          · wp_pures; imodintro
            irevert Hpost
            simp only [SParams.check, Spec.toList_ofList, hlpub, Option.map_eq_map,
              Option.map_none, encode_none]
            iintro Hpost; iexact Hpost
        · rcases lsh with _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩
          all_goals first
            | exact absurd rfl hmsh
            | (irevert Hpost; simp only [SParams.check, Spec.toList_ofList, Option.map_eq_map,
                Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
      · wp_pures; imodintro
        irevert Hpost
        simp only [SParams.check, hlsh, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost
    · exact absurd rfl hm
  · simp [CParams.termOf, Spec.toList] at hl

end SParamsWPs

section SParamsProofs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

variable (N : Namespace) (P : Role → Term → Term → (Meth × Key .senc × Term) → IProp GF)

@[rocq_alias cryptis.examples.tls13.SParams_hello_pred]
noncomputable abbrev sparamsHelloPred (_k : Key .senc) (t : Term) : IProp GF :=
  iprop(∃ sp : SParams,
          ⌜t = SParams.helloPriv N sp⌝ ∧
          sshareWf sp.share ∧
          tlsReady N P .resp (SShare.cnonce sp.share) (SShare.snonce sp.share)
            (SShare.methOf sp.share, SShare.sessionKeyOf sp.share, sp.other))

@[rocq_alias cryptis.examples.tls13.SParams_hello_sig_pred]
noncomputable abbrev sparamsHelloSigPred (_k : Key .sign) (t : Term) : IProp GF :=
  iprop(∃ kex : SShare, ∃ other : Term,
          ⌜t = (Spec.ofList [SShare.termOf (SShare.encode N kex), other]).hash⌝ ∧
          sshareWf kex ∧
          tlsReady N P .resp (SShare.cnonce kex) (SShare.snonce kex)
            (SShare.methOf kex, SShare.sessionKeyOf kex, other))

@[rocq_alias cryptis.examples.tls13.SParams_ctx]
noncomputable abbrev sparamsCtx : IProp GF :=
  iprop(Keys.ctx N ∧
        keyPred .senc (N.@"server_hello") (sparamsHelloPred N P) ∧
        keyPred .sign (N.@"server_hello_sig") (sparamsHelloSigPred N P))

@[rocq_alias cryptis.examples.tls13.SParams_ctx_alloc]
theorem sparamsCtx_alloc {E1 E2 E' : CoPset}
    (h1 : (↑(N.@"server_hello") : CoPset) ⊆ E1)
    (h2 : (↑(N.@"server_hello_sig") : CoPset) ⊆ E2) :
    Keys.ctx N -∗
    sealPredToken .senc E1 -∗
    sealPredToken .sign E2 ={E'}=∗
    sparamsCtx N P ∗
    sealPredToken .senc (E1 \ ↑(N.@"server_hello")) ∗
    sealPredToken .sign (E2 \ ↑(N.@"server_hello_sig")) := by
  iintro #Hkeys Htok1 Htok2
  imod keyPred_set .senc (N.@"server_hello") (sparamsHelloPred N P) h1 $$ Htok1 with ⟨#H1, Htok1⟩
  imod keyPred_set .sign (N.@"server_hello_sig") (sparamsHelloSigPred N P) h2 $$ Htok2 with ⟨#H2, Htok2⟩
  imodintro
  isplitr [Htok1 Htok2]
  · isplit; · iexact Hkeys
    isplit; · iexact H1
    iexact H2
  · isplitl [Htok1]; · iexact Htok1
    iexact Htok2

@[rocq_alias cryptis.examples.tls13.SParams_wf]
noncomputable abbrev sparamsWf (sp : SParams) : IProp GF :=
  iprop(sshareWf sp.share ∧ minted (sp.verifKey : Term) ∧ isPublic sp.other)

@[rocq_alias cryptis.examples.tls13.SParams_wf_persistent]
instance sparamsWf_persistent (sp : SParams) : Persistent (sparamsWf (GF := GF) sp) := by
  unfold sparamsWf; infer_instance

@[rocq_alias cryptis.examples.tls13.SParams_public_hello]
theorem sparams_public_hello {E : CoPset} (sp : SParams) :
    sparamsCtx N P -∗
    sparamsWf sp -∗
    P .resp (SShare.cnonce sp.share) (SShare.snonce sp.share)
      (SShare.methOf sp.share, SShare.sessionKeyOf sp.share, sp.other) ={E}=∗
    isPublic (SParams.hello N sp) ∗
    tlsReady N P .resp (SShare.cnonce sp.share) (SShare.snonce sp.share)
      (SShare.methOf sp.share, SShare.sessionKeyOf sp.share, sp.other) := by
  iintro ⟨#Hkeys, #HhelloCtx, #HsigCtx⟩ ⟨#HwfShare, #Hmpk, #Hpother⟩ HP
  imod tlsReady_alloc N P .resp (SShare.cnonce sp.share) (SShare.snonce sp.share)
    (SShare.methOf sp.share, SShare.sessionKeyOf sp.share, sp.other) E $$ HP with #Hsess
  imodintro
  isplitr []
  · simp only [SParams.hello, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · simp only [SParams.helloPub, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      isplit
      · iapply sshare_public_encode $$ Hkeys HwfShare
      · iexact Hpother
    · iapply isPublic_senc_intro (SShare.sessionKeyOf sp.share) (N.@"server_hello")
        (sparamsHelloPred N P) (SParams.helloPriv N sp) $$ HhelloCtx [] [] [] []
      · iapply sshare_minted_sessionKeyOf $$ HwfShare
      · simp only [SParams.helloPriv, SParams.helloPub, minted_ofList_cons_cons,
          minted_ofList_singleton]
        isplit
        · iapply (minted_pkey _).mpr $$ Hmpk
        · iapply (minted_sealed _ _).mpr
          isplit; · iexact Hmpk
          iapply (minted_tag _ _).mpr
          iapply (minted_hash _).mpr
          simp only [minted_ofList_cons_cons, minted_ofList_singleton]
          isplit
          · iapply isPublic_minted; iapply sshare_public_encode $$ Hkeys HwfShare
          · iapply isPublic_minted $$ Hpother
      · iintro !>
        iexists sp
        isplit; · ipureintro; rfl
        isplit; · iexact HwfShare
        iexact Hsess
      · iintro !> _
        simp only [SParams.helloPriv, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
        isplit
        · iapply (isPublic_pkey_sign sp.verifKey).mpr $$ Hmpk
        · iapply isPublic_sign_intro sp.verifKey (N.@"server_hello_sig")
            (sparamsHelloSigPred N P) _ $$ HsigCtx Hmpk [] []
          · iapply (isPublic_hash _).mpr; ileft
            simp only [SParams.helloPub, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
            isplit
            · iapply sshare_public_encode $$ Hkeys HwfShare
            · iexact Hpother
          · iintro !>
            iexists sp.share, sp.other
            isplit; · ipureintro; rfl
            isplit; · iexact HwfShare
            iexact Hsess
  · iexact Hsess

@[rocq_alias cryptis.examples.tls13.SParams_public_checkE]
theorem sparams_public_checkE {cp : CParams} {sh pkey : Term} {sKe : SShare}
    (h : SParams.check N cp sh = some (pkey, sKe)) :
    sparamsCtx N P -∗
    isPublic sh -∗
    ∃ k : Key .sign,
      ⌜pkey = Spec.pkey k⌝ ∧
      ⌜cp.share = SShare.cshareOf sKe⌝ ∧
      minted (k : Term) ∧
      isPublic (SShare.cnonce sKe) ∧
      isPublic (SShare.snonce sKe) ∧
      minted (SShare.sessionKeyOf' sKe : Term) ∧
      ⌜∀ sp : SParams, sh = SParams.hello N sp →
        SShare.cnonce sp.share = SShare.cnonce sKe ∧
        SShare.snonce sp.share = SShare.snonce sKe ∧
        SShare.sessionKeyOf sp.share = SShare.sessionKeyOf' sKe ∧
        sp.verifKey = k ∧
        SShare.encode' N sKe = SShare.encode N sp.share ∧
        SShare.methOf sKe = SShare.methOf sp.share ∧
        sp.other = cp.other⌝ ∧
      ▷ (isPublic (k : Term) ∧ isPublic (SShare.sessionKeyOf' sKe : Term) ∨
         ∃ sp : SParams, ⌜sh = SParams.hello N sp⌝ ∧
           sshareWf sp.share ∧
           tlsReady N P .resp (SShare.cnonce sKe) (SShare.snonce sKe)
             (SShare.methOf sKe, SShare.sessionKeyOf' sKe, cp.other)) := by
  unfold SParams.check at h
  cases h1 : Spec.toList sh with
  | none => simp [h1] at h
  | some lsh =>
    simp only [h1] at h
    have hsh := Spec.toList_eq_some_iff.mp h1
    rcases lsh with _ | ⟨pub, _ | ⟨sig, _ | _⟩⟩ <;> try (simp at h; done)
    cases h2 : Spec.toList pub with
    | none => simp [h2] at h
    | some lpub =>
      simp only [h2] at h
      have hpub := Spec.toList_eq_some_iff.mp h2
      rcases lpub with _ | ⟨kex, _ | ⟨other', _ | _⟩⟩ <;> try (simp at h; done)
      cases h3 : SShare.check N cp.share kex with
      | none => simp [h3] at h
      | some kex' =>
        simp only [h3] at h
        have ⟨hcp, hkex⟩ := sshare_public_checkE h3
        cases h4 : Spec.dec (SShare.sessionKeyOf' kex' : Term) (Term.ofNamespace (N.@"server_hello")) sig with
        | none => simp [h4] at h
        | some decSig =>
          simp only [h4] at h
          have hsig : sig = Term.sealed (SShare.sessionKeyOf' kex' : Term)
              (Spec.tag (Term.ofNamespace (N.@"server_hello")) decSig) := by
            have := Spec.eq_enc_of_dec_eq_some (Spec.openKey_senc (SShare.sessionKeyOf' kex')) h4
            simpa [Spec.enc] using this
          cases h5 : Spec.toList decSig with
          | none => simp [h5] at h
          | some ldec =>
            simp only [h5] at h
            have hdec := Spec.toList_eq_some_iff.mp h5
            rcases ldec with _ | ⟨pk, _ | ⟨sig', _ | _⟩⟩ <;> try (simp at h; done)
            cases hkt : Spec.hasKeyType .verify pk with
            | false => simp [hkt] at h
            | true =>
              simp only [hkt, ↓reduceIte] at h
              have ⟨sk, hpk⟩ : ∃ sk : Key .sign, pk = Spec.pkey sk := by
                cases pk with
                | key kt s =>
                  cases kt <;> simp [Spec.hasKeyType, Spec.isKey] at hkt
                  exact ⟨⟨s⟩, rfl⟩
                | _ => simp [Spec.hasKeyType, Spec.isKey] at hkt
              split at h
              · rename_i hoth
                cases hver : SParams.verify pk (Term.ofNamespace (N.@"server_hello_sig")) pub sig' with
                | false => simp [hver] at h
                | true =>
                  simp only [hver, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  subst hpk
                  unfold SParams.verify at hver
                  cases hdec_sig : Spec.dec (Spec.pkey (sk : Term))
                      (Term.ofNamespace (N.@"server_hello_sig")) sig' with
                  | none => simp [hdec_sig] at hver
                  | some y =>
                    simp only [hdec_sig, decide_eq_true_eq] at hver
                    have hsig' : sig' = Term.sealed (sk : Term)
                        (Spec.tag (Term.ofNamespace (N.@"server_hello_sig")) y) := by
                      have := Spec.eq_enc_of_dec_eq_some (Spec.openKey_sign sk) hdec_sig
                      simpa [Spec.enc] using this
                    subst hoth hver hsig' hdec hsig hkex hpub hsh
                    iintro ⟨-, #Hctx1, #Hctx2⟩ #Hpsh
                    irevert Hpsh
                    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                    iintro ⟨⟨#Hpkex, #Hpcp⟩, #Hpsig⟩
                    ihave #Hmsig := isPublic_minted $$ Hpsig
                    iexists sk
                    isplit; · ipureintro; rfl
                    isplit; · ipureintro; exact hcp
                    isplit
                    · icases (minted_sealed _ _).mp $$ Hmsig with ⟨-, #Hm1⟩
                      ihave #Hm2 := (minted_tag _ _).mp $$ Hm1
                      irevert Hm2; simp only [minted_ofList_cons_cons, minted_ofList_singleton]
                      iintro ⟨#Hmpk, -⟩
                      iapply (minted_pkey _).mp $$ Hmpk
                    isplit
                    · rw [← SShare.cnonce_encode' N]
                      iapply sshare_public_cnonce $$ Hpkex
                    isplit
                    · rw [← SShare.snonce_encode' N]
                      iapply sshare_public_snonce $$ Hpkex
                    isplit
                    · icases (minted_sealed _ _).mp $$ Hmsig with ⟨#Hmk, -⟩
                      iexact Hmk
                    isplit
                    · ipureintro
                      intro sp hsp
                      simp only [SParams.hello, SParams.helloPub, SParams.helloPriv,
                        Spec.ofList_inj, List.cons.injEq, _root_.and_true] at hsp
                      rcases hsp with ⟨⟨henc, hoth⟩, hseal⟩
                      have henc' := SShare.termOf_inj henc
                      have ⟨hcn, hsn, hsk, _, _, hmeth⟩ := SShare.encode_eq henc'
                      simp only [Term.sealed.injEq, Spec.tag_inj, Spec.ofList_inj,
                        List.cons.injEq, _root_.and_true] at hseal
                      have hvk := Key.pkey_injective hseal.2.2.1
                      exact ⟨hcn.symm, hsn.symm, hsk.symm, hvk.symm, henc', hmeth, hoth.symm⟩
                    · icases isPublic_senc_elim (SShare.sessionKeyOf' kex') (N.@"server_hello")
                        (sparamsHelloPred N P) _ $$ Hpsig Hctx1 with ⟨-, (#Hfail | #Hhello), #Hpub⟩
                      · ihave #Hpdec := Hpub $$ Hfail
                        irevert Hpdec
                        simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
                        iintro ⟨-, #Hpsig'⟩
                        icases isPublic_sign_elim sk (N.@"server_hello_sig")
                          (sparamsHelloSigPred N P) _ $$ Hpsig' Hctx2 with ⟨-, (#HskFail | #HsigHello)⟩
                        · inext; ileft
                          isplit; · iexact HskFail
                          iexact Hfail
                        · inext; iright
                          icases HsigHello with ⟨%kex'', %other'', %hehash, #Hwf'', #Hready''⟩
                          simp only [Term.hash.injEq, Spec.ofList_inj, List.cons.injEq,
                            _root_.and_true] at hehash
                          rcases hehash with ⟨henc, rfl⟩
                          have henc' := SShare.termOf_inj henc
                          have ⟨hcn, hsn, hsk, _, _, hmeth⟩ := SShare.encode_eq henc'
                          iexists ⟨kex'', sk, cp.other⟩
                          isplit
                          · ipureintro
                            simp only [SParams.hello, SParams.helloPub, SParams.helloPriv,
                              henc', hsk]
                          isplit; · iexact Hwf''
                          rw [hcn, hsn, hmeth, hsk]
                          iexact Hready''
                      · inext; iright
                        icases Hhello with ⟨%sp, %he, #Hwfsp, #Hreadysp⟩
                        simp only [SParams.helloPriv, SParams.helloPub, Spec.ofList_inj,
                          List.cons.injEq, _root_.and_true] at he
                        rcases he with ⟨hpk', hseal'⟩
                        have hvk := Key.pkey_injective hpk'
                        simp only [Term.sealed.injEq, Spec.tag_inj, Term.hash.injEq,
                          Spec.ofList_inj, List.cons.injEq, _root_.and_true] at hseal'
                        rcases hseal' with ⟨_, _, henc, hoth⟩
                        have henc' := SShare.termOf_inj henc
                        have ⟨hcn, hsn, hsk, _, _, hmeth⟩ := SShare.encode_eq henc'
                        iexists sp
                        isplit
                        · ipureintro
                          simp only [SParams.hello, SParams.helloPub, SParams.helloPriv,
                            henc', hsk, hvk, hoth]
                        isplit; · iexact Hwfsp
                        rw [hcn, hsn, hmeth, hsk, hoth]
                        iexact Hreadysp
              · simp at h

end SParamsProofs

end CryptisExamples.TLS13
