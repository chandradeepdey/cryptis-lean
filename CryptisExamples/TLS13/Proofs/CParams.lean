module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl
public import CryptisExamples.TLS13.Proofs.Base
public import CryptisExamples.TLS13.Proofs.Meth
public import CryptisExamples.TLS13.Proofs.CShare

/-! TLS 1.3 handshake — `CParams` (client parameters / ClientHello) proofs.

WP specifications for `CParams.I.hello` and `CParams.I.check`, the `cparamsWf`
invariant, the binder-hash context (`cparamsCtx` / `cparamsCtx_alloc`),
and `cparams_public_checkE`. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode

section CParamsWPs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.wp_CParams_hello]
theorem wp_cparams_hello (N : Namespace) (cp : CParams) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (CParams.hello N cp)) -∗
    WP hl(&(CParams.I.hello N) &(encode (CParams.termOf cp))) @ E {{ Φ }} := by
  iintro Hpost
  unfold CParams.I.hello
  wp_pures
  wp_list_of_term t with ht
  · simp only [CParams.termOf, Spec.ofList_inj] at ht; subst ht
    wp_pures
    wp_list_match x1 x2 with hm
    · rcases hm with ⟨rfl, rfl⟩
      wp_pures; wp_list
      wp_apply wp_cshare_encode
      wp_list; wp_term_of_list; wp_pures
      wp_apply wp_cshare_psk
      wp_pures; wp_list; wp_term_of_list; wp_tag; wp_hash; wp_pures; wp_list; wp_term_of_list
      irevert Hpost; simp only [CParams.hello, CParams.helloPub, CParams.helloMac, CParams.encode,
        CParams.termOf]; iintro Hpost; iexact Hpost
    · exact absurd rfl hm
  · simp [CParams.termOf, Spec.toList] at ht

@[rocq_alias cryptis.examples.tls13.wp_CParams_check]
theorem wp_cparams_check (N : Namespace) (psk g other ch : Term) (E : CoPset)
    (Φ : Val → IProp GF) :
    Φ (encode (CShare.termOf <$> CParams.check N psk g other ch)) -∗
    WP hl(&(CParams.I.check N) &(encode psk) &(encode g) &(encode other) &(encode ch)) @ E {{ Φ }} := by
  iintro Hpost
  unfold CParams.I.check
  wp_pures
  wp_list_of_term l with hl
  · subst hl; wp_pures
    wp_list_match ch' mac with hm1
    · subst hm1; wp_pures
      wp_list_of_term l' with hl'
      · subst hl'; wp_pures
        wp_list_match ke other' with hm2
        · subst hm2; wp_pures
          wp_apply wp_cshare_ofTerm
          cases hof : CShare.ofTerm ke with
          | none =>
            irevert Hpost
            simp only [CParams.check, Spec.toList_ofList, hof, Option.map_eq_map, Option.map_none,
              encode_none]
            iintro Hpost; wp_expr_simp; wp_pures; imodintro; iexact Hpost
          | some ke' =>
            simp only [Option.map_eq_map, Option.map_some, encode_some]
            wp_expr_simp; wp_pures
            wp_apply wp_cshare_check
            cases hchk : CShare.check N psk g ke' with
            | none =>
              irevert Hpost
              simp only [CParams.check, Spec.toList_ofList, hof, hchk, Option.map_eq_map,
                Option.map_none, encode_none]
              iintro Hpost; wp_expr_simp; wp_pures; imodintro; iexact Hpost
            | some cke =>
              simp only [Option.map_eq_map, Option.map_some, encode_some]
              wp_expr_simp; wp_pures
              wp_apply wp_cshare_psk
              wp_pures; wp_list; wp_term_of_list; wp_tag; wp_hash
              wp_eq_term heq1
              · subst heq1; wp_pures; wp_eq_term heq2
                · subst heq2; wp_pures; imodintro
                  irevert Hpost
                  simp only [CParams.check, Spec.toList_ofList, hof, hchk, _root_.and_self,
                    ↓reduceIte, Option.map_some, encode_some]
                  iintro Hpost; iexact Hpost
                · wp_pures; imodintro
                  irevert Hpost
                  simp only [CParams.check, Spec.toList_ofList, hof, hchk, heq2, _root_.and_false,
                    ↓reduceIte, Option.map_none, encode_none]
                  iintro Hpost; iexact Hpost
              · wp_pures; imodintro
                irevert Hpost
                simp only [CParams.check, Spec.toList_ofList, hof, hchk, heq1, _root_.false_and,
                  ↓reduceIte, Option.map_none, encode_none]
                iintro Hpost; iexact Hpost
        · rcases l' with _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩
          all_goals first
            | exact absurd rfl hm2
            | (irevert Hpost; simp only [CParams.check, Spec.toList_ofList, Option.map_eq_map,
                Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
      · wp_pures; imodintro
        irevert Hpost
        simp only [CParams.check, Spec.toList_ofList, hl', Option.map_eq_map, Option.map_none,
          encode_none]
        iintro Hpost; iexact Hpost
    · rcases l with _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩
      all_goals first
        | exact absurd rfl hm1
        | (irevert Hpost; simp only [CParams.check, Spec.toList_ofList, Option.map_eq_map,
            Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
  · wp_pures; imodintro
    irevert Hpost
    simp only [CParams.check, hl, Option.map_eq_map, Option.map_none, encode_none]
    iintro Hpost; iexact Hpost

end CParamsWPs

section CParamsProofs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.CParams_wf]
noncomputable abbrev cparamsWf (N : Namespace) (cp : CParams) : IProp GF :=
  iprop(cshareWf cp.share ∧
        termMeta (CShare.cnonce cp.share) (N.@"binder") cp.other ∧
        isPublic cp.other)

@[rocq_alias cryptis.examples.tls13.CParams_wf_persistent]
instance cparamsWf_persistent (N : Namespace) (cp : CParams) :
    Persistent (cparamsWf (GF := GF) N cp) := by
  unfold cparamsWf; infer_instance

@[rocq_alias cryptis.examples.tls13.CParams_wf_set]
theorem cparamsWf_set (N : Namespace) (cp : CParams) :
    cshareWf (GF := GF) cp.share -∗
    termToken (CShare.cnonce cp.share) (↑(N.@"binder")) -∗
    isPublic cp.other ==∗
    cparamsWf N cp := by
  iintro #Hwf Htok #Hp
  imod termMeta_set (N := N.@"binder") cp.other (by solve_ndisj) $$ Htok with #Hmeta
  imodintro
  isplit; · iexact Hwf
  isplit; · iexact Hmeta
  iexact Hp

@[rocq_alias cryptis.examples.tls13.CParams_binder_inv]
noncomputable abbrev cparamsBinderInv (N : Namespace) (m : Term) : IProp GF :=
  iprop(∃ cp : CParams,
          ⌜m = Spec.ofList [CShare.pskOf cp.share, CParams.helloPub N cp]⌝ ∧
          ⌜CShare.hasPsk cp.share = true⌝ ∧
          cparamsWf N cp)

@[rocq_alias cryptis.examples.tls13.CParams_ctx]
noncomputable abbrev cparamsCtx (N : Namespace) : IProp GF :=
  iprop(Keys.ctx N ∧ hashPred (N.@"binder") (cparamsBinderInv N))

@[rocq_alias cryptis.examples.tls13.CParams_ctx_persistent]
instance cparamsCtx_persistent (N : Namespace) : Persistent (cparamsCtx (GF := GF) N) := by
  unfold cparamsCtx; infer_instance

@[rocq_alias cryptis.examples.tls13.CParams_ctx_alloc]
theorem cparamsCtx_alloc (N : Namespace) {E E' : CoPset} (h : (↑(N.@"binder") : CoPset) ⊆ E) :
    Keys.ctx N -∗
    hashPredToken E ={E'}=∗
    cparamsCtx N ∗ hashPredToken (E \ ↑(N.@"binder")) := by
  iintro #Hkeys Htok
  imod hashPred_set (N.@"binder") (cparamsBinderInv N) h $$ Htok with ⟨#Hbinder, Htok⟩
  imodintro
  isplitr [Htok]
  · isplit; · iexact Hkeys
    iexact Hbinder
  · iexact Htok

@[rocq_alias cryptis.examples.tls13.CParams_public_hello]
theorem cparams_public_hello (N : Namespace) (cp : CParams) :
    cparamsCtx N -∗ cparamsWf N cp -∗ isPublic (CParams.hello N cp) := by
  iintro ⟨#Hkeys, #Hbinder⟩ ⟨#Hwf, #Hmeta, #Hother⟩
  ihave #Hpub : isPublic (CParams.helloPub N cp) $$ [Hkeys Hwf Hother]
  · simp only [CParams.helloPub, CParams.encode, CParams.termOf, isPublic_ofList_cons_cons,
      isPublic_ofList_singleton]
    isplit
    · iapply cshareWf_encode $$ Hkeys Hwf
    · iexact Hother
  simp only [CParams.hello, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
  isplit; · iexact Hpub
  cases hpsk : CShare.hasPsk cp.share with
  | false =>
    simp only [CParams.helloMac]
    iapply (isPublic_hash _).mpr
    ileft
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · cases hs : cp.share with
      | psk _ _ => simp [hs, CShare.hasPsk, CShare.methOf, Meth.hasPsk] at hpsk
      | dh _ _ _ =>
        simp only [CShare.pskOf, CShare.methOf, Meth.pskOf, Spec.zero]
        iapply (isPublic_int _).mpr; ipureintro; trivial
      | pskDh _ _ _ _ => simp [hs, CShare.hasPsk, CShare.methOf, Meth.hasPsk] at hpsk
    · iexact Hpub
  | true =>
    simp only [CParams.helloMac]
    iapply isPublic_hash_intro $$ Hbinder [] []
    · simp only [minted_ofList_cons_cons, minted_ofList_singleton]
      isplit
      · iapply cshareWf_psk $$ Hwf
      · iapply isPublic_minted $$ Hpub
    · inext; iintro !>
      iexists cp
      isplit; · ipureintro; rfl
      isplit; · ipureintro; exact hpsk
      isplit; · iexact Hwf
      isplit; · iexact Hmeta
      iexact Hother

@[rocq_alias cryptis.examples.tls13.CParams_public_checkE]
theorem cparams_public_checkE {N : Namespace} {psk g other ch : Term} {ke : CShare}
    (h : CParams.check N psk g other ch = some ke) :
    cparamsCtx N -∗
    isPublic ch -∗
    ⌜Meth.compatible psk g (CShare.methOf ke)⌝ ∧
    isPublic (CShare.termOf (CShare.encode' N ke)) ∧
    ▷ (isPublic (CShare.pskOf ke) ∨
       ⌜CShare.hasPsk ke = true⌝ ∧
       ∃ ke' : CShare, ⌜CShare.encode' N ke = CShare.encode N ke'⌝ ∧
         cshareWf ke' ∧
         termMeta (CShare.cnonce ke') (N.@"binder") other) := by
  unfold CParams.check at h
  cases h1 : Spec.toList ch with
  | none => simp [h1] at h
  | some l1 =>
    simp only [h1] at h
    have hch1 := Spec.toList_eq_some_iff.mp h1
    rcases l1 with _ | ⟨ch', _ | ⟨mac, _ | _⟩⟩ <;> try (simp at h; done)
    cases h2 : Spec.toList ch' with
    | none => simp [h2] at h
    | some l2 =>
      simp only [h2] at h
      have hch2 := Spec.toList_eq_some_iff.mp h2
      rcases l2 with _ | ⟨keRaw, _ | ⟨other', _ | _⟩⟩ <;> try (simp at h; done)
      cases h3 : CShare.ofTerm keRaw with
      | none => simp [h3] at h
      | some ke1 =>
        simp only [h3] at h
        have hkeRaw := CShare.ofTermK h3
        cases h4 : CShare.check N psk g ke1 with
        | none => simp [h4] at h
        | some ke2 =>
          simp only [h4] at h
          have ⟨hke1, hcompat⟩ := cshare_check_some h4
          split at h
          · rename_i hc
            simp only [Option.some.injEq] at h
            rcases hc with ⟨hother', hmac⟩
            subst hother' hmac h hke1 hkeRaw hch2 hch1
            iintro ⟨-, #Hbinder⟩ #Hpch
            isplit; · ipureintro; exact hcompat
            irevert Hpch
            simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
            iintro ⟨⟨#Hpke, -⟩, #Hpmac⟩
            isplit; · iexact Hpke
            icases isPublic_hash_elim $$ Hbinder Hpmac with (#Hfail | ⟨-, #Hsucc⟩)
            · irevert Hfail
              simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
              iintro ⟨#Hpsk, -⟩
              inext; ileft; iexact Hpsk
            · inext; iright
              icases Hsucc with ⟨%cp, %he, %hhas, #Hwf, #Hmeta, -⟩
              simp only [CParams.helloPub, CParams.encode, CParams.termOf, Spec.ofList_inj,
                List.cons.injEq, and_true] at he
              rcases he with ⟨_, henc, hoth⟩
              have henc' := CShare.termOf_inj henc
              subst hoth
              isplit
              · ipureintro
                cases ke2 <;> cases hcp : cp.share <;>
                  simp_all [CShare.encode', CShare.encode, CShare.hasPsk, CShare.methOf, Meth.hasPsk]
              · iexists cp.share
                isplit; · ipureintro; exact henc'
                isplit; · iexact Hwf
                iexact Hmeta
          · simp at h

end CParamsProofs

end CryptisExamples.TLS13
