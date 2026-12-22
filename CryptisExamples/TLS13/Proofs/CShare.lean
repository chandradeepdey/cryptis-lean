module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl
public import CryptisExamples.TLS13.Proofs.Base
public import CryptisExamples.TLS13.Proofs.Meth

/-! TLS 1.3 handshake — `CShare` (client share) proofs.

WP specifications for the `CShare.I` operations, the `cshareWf` well-formedness
invariant, its public-encoding lemma, `wp_cshare_new`, and `cshare_check_some`. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode

section CShareWPs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.wp_CShare_case]
theorem wp_cshare_case (ke : CShare) (fPsk fDh fPskDh : Val) (E : CoPset) (Φ : Val → IProp GF) :
    (match ke with
     | .psk k cn => WP hl(&fPsk &(encode k) &(encode cn)) @ E {{ Φ }}
     | .dh g cn x => WP hl(&fDh &(encode g) &(encode cn) &(encode x)) @ E {{ Φ }}
     | .pskDh k g cn x =>
         WP hl(&fPskDh &(encode k) &(encode g) &(encode cn) &(encode x)) @ E {{ Φ }}) -∗
    WP hl(&CShare.I.case &(encode (CShare.termOf ke)) &fPsk &fDh &fPskDh) @ E {{ Φ }} := by
  iintro Hpost
  unfold CShare.I.case
  wp_pures
  wp_untag args with hpsk
  · cases ke with
    | psk k cn =>
      simp only [CShare.termOf, Spec.tag_inj] at hpsk
      rcases hpsk with ⟨_, rfl⟩
      wp_pures
      wp_list_of_term l with hl
      · simp only [Spec.ofList_inj] at hl; subst hl
        wp_pures
        wp_list_match x1 x2 with hm
        · rcases hm with ⟨rfl, rfl⟩; wp_pures; iexact Hpost
        · exact absurd rfl hm
      · simp [Spec.toList] at hl
    | dh _ _ _ =>
      simp only [CShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpsk
      exact absurd hpsk.1.2 (by decide)
    | pskDh _ _ _ _ =>
      simp only [CShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpsk
      exact absurd hpsk.1.2 (by decide)
  · wp_pures
    wp_untag args with hdh
    · cases ke with
      | psk _ _ =>
        simp only [CShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hdh
        exact absurd hdh.1.2 (by decide)
      | dh g cn x =>
        simp only [CShare.termOf, Spec.tag_inj] at hdh
        rcases hdh with ⟨_, rfl⟩
        wp_pures
        wp_list_of_term l with hl
        · simp only [Spec.ofList_inj] at hl; subst hl
          wp_pures
          wp_list_match x1 x2 x3 with hm
          · rcases hm with ⟨rfl, rfl, rfl⟩; wp_pures; iexact Hpost
          · exact absurd rfl hm
        · simp [Spec.toList] at hl
      | pskDh _ _ _ _ =>
        simp only [CShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hdh
        exact absurd hdh.1.2 (by decide)
    · wp_pures
      wp_untag args with hpskdh
      · cases ke with
        | psk _ _ =>
          simp only [CShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpskdh
          exact absurd hpskdh.1.2 (by decide)
        | dh _ _ _ =>
          simp only [CShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpskdh
          exact absurd hpskdh.1.2 (by decide)
        | pskDh k g cn x =>
          simp only [CShare.termOf, Spec.tag_inj] at hpskdh
          rcases hpskdh with ⟨_, rfl⟩
          wp_pures
          wp_list_of_term l with hl
          · simp only [Spec.ofList_inj] at hl; subst hl
            wp_pures
            wp_list_match x1 x2 x3 x4 with hm
            · rcases hm with ⟨rfl, rfl, rfl, rfl⟩; wp_pures; iexact Hpost
            · exact absurd rfl hm
          · simp [Spec.toList] at hl
      · cases ke <;> simp [CShare.termOf] at hpsk hdh hpskdh

@[rocq_alias cryptis.examples.tls13.wp_CShare_encode]
theorem wp_cshare_encode (N : Namespace) (ke : CShare) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (CShare.termOf (CShare.encode N ke))) -∗
    WP hl(&(CShare.I.encode N) &(encode (CShare.termOf ke))) @ E {{ Φ }} := by
  iintro Hpost
  unfold CShare.I.encode
  wp_pures
  iapply wp_cshare_case
  cases ke with
  | psk k cn =>
    wp_pures; wp_list; wp_tag; wp_hash; wp_list; wp_term_of_list; wp_tag
    irevert Hpost; simp only [CShare.encode, CShare.termOf]; iintro Hpost; iexact Hpost
  | dh g cn x =>
    wp_pures
    wp_apply HL.wp_texp_exp
    wp_pures; wp_list; wp_term_of_list; wp_tag
    irevert Hpost; simp only [CShare.encode, CShare.termOf]; iintro Hpost; iexact Hpost
  | pskDh k g cn x =>
    wp_pures
    wp_apply HL.wp_texp_exp
    wp_pures; wp_list; wp_tag; wp_hash; wp_list; wp_term_of_list; wp_tag
    irevert Hpost; simp only [CShare.encode, CShare.termOf]; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_CShare_psk]
theorem wp_cshare_psk (ke : CShare) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (CShare.pskOf ke)) -∗
    WP hl(&CShare.I.psk &(encode (CShare.termOf ke))) @ E {{ Φ }} := by
  iintro Hpost
  unfold CShare.I.psk
  wp_pures
  iapply wp_cshare_case
  cases ke <;> (wp_pures; imodintro; irevert Hpost; simp only [CShare.pskOf, CShare.methOf, Meth.pskOf]; iintro Hpost; iexact Hpost)

@[rocq_alias cryptis.examples.tls13.wp_CShare_of_term]
theorem wp_cshare_ofTerm (ke : Term) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (CShare.termOf <$> CShare.ofTerm ke)) -∗
    WP hl(&CShare.I.ofTerm &(encode ke)) @ E {{ Φ }} := by
  iintro Hpost
  unfold CShare.I.ofTerm
  wp_pures
  wp_untag args with h1
  · subst h1
    wp_pures
    wp_list_of_term l with hl
    · subst hl
      wp_pures
      wp_list_match x1 x2 with hm
      · subst hm; wp_pures; imodintro
        irevert Hpost; simp only [CShare.ofTerm, Spec.untag_tag, Spec.toList_ofList, Option.map_eq_map, Option.map_some, encode_some, CShare.termOf]
        iintro Hpost; iexact Hpost
      · rcases l with _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩
        all_goals first | exact absurd rfl hm | (irevert Hpost; simp only [CShare.ofTerm, Spec.untag_tag, Spec.toList_ofList, Option.map_eq_map, Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
    · wp_pures; imodintro
      irevert Hpost; simp only [CShare.ofTerm, Spec.untag_tag, hl, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost
  · wp_pures
    wp_untag args with h2
    · subst h2
      wp_pures
      wp_list_of_term l with hl
      · subst hl
        wp_pures
        wp_list_match x1 x2 x3 with hm
        · subst hm; wp_pures; imodintro
          irevert Hpost; simp only [CShare.ofTerm, h1, Spec.untag_tag, Spec.toList_ofList, Option.map_eq_map, Option.map_some, encode_some, CShare.termOf]
          iintro Hpost; iexact Hpost
        · rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩
          all_goals first | exact absurd rfl hm | (irevert Hpost; simp only [CShare.ofTerm, h1, Spec.untag_tag, Spec.toList_ofList, Option.map_eq_map, Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
      · wp_pures; imodintro
        irevert Hpost; simp only [CShare.ofTerm, h1, Spec.untag_tag, hl, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost
    · wp_pures
      wp_untag args with h3
      · subst h3
        wp_pures
        wp_list_of_term l with hl
        · subst hl
          wp_pures
          wp_list_match x1 x2 x3 x4 with hm
          · subst hm; wp_pures; imodintro
            irevert Hpost; simp only [CShare.ofTerm, h1, h2, Spec.untag_tag, Spec.toList_ofList, Option.map_eq_map, Option.map_some, encode_some, CShare.termOf]
            iintro Hpost; iexact Hpost
          · rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩
            all_goals first | exact absurd rfl hm | (irevert Hpost; simp only [CShare.ofTerm, h1, h2, Spec.untag_tag, Spec.toList_ofList, Option.map_eq_map, Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
        · wp_pures; imodintro
          irevert Hpost; simp only [CShare.ofTerm, h1, h2, Spec.untag_tag, hl, Option.map_eq_map, Option.map_none, encode_none]
          iintro Hpost; iexact Hpost
      · wp_pures; imodintro
        irevert Hpost; simp only [CShare.ofTerm, h1, h2, h3, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_CShare_check]
theorem wp_cshare_check (N : Namespace) (psk g : Term) (ke : CShare) (E : CoPset)
    (Φ : Val → IProp GF) :
    Φ (encode (CShare.termOf <$> CShare.check N psk g ke)) -∗
    WP hl(&(CShare.I.check N) &(encode psk) &(encode g) &(encode (CShare.termOf ke))) @ E {{ Φ }} := by
  iintro Hpost
  unfold CShare.I.check
  wp_pures
  iapply wp_cshare_case
  cases ke with
  | psk psk' cn =>
    wp_pures; wp_tag; wp_hash; wp_eq_term heq
    · subst heq; wp_pures; wp_list; wp_term_of_list; wp_tag; wp_pures; imodintro
      irevert Hpost; simp only [CShare.check, ↓reduceIte, Option.map_eq_map, Option.map_some, encode_some, CShare.termOf]
      iintro Hpost; iexact Hpost
    · wp_pures; imodintro
      irevert Hpost; simp only [CShare.check, heq, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost
  | dh g' cn gx =>
    wp_pures; wp_eq_term heq
    · subst heq; wp_pures; wp_list; wp_term_of_list; wp_tag; wp_pures; imodintro
      irevert Hpost; simp only [CShare.check, ↓reduceIte, Option.map_eq_map, Option.map_some, encode_some, CShare.termOf]
      iintro Hpost; iexact Hpost
    · wp_pures; imodintro
      irevert Hpost; simp only [CShare.check, heq, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost
  | pskDh psk' g' cn gx =>
    wp_pures; wp_tag; wp_hash; wp_eq_term heq1
    · subst heq1; wp_pures; wp_eq_term heq2
      · subst heq2; wp_pures; wp_list; wp_term_of_list; wp_tag; wp_pures; imodintro
        irevert Hpost; simp only [CShare.check, _root_.and_self, ↓reduceIte, Option.map_eq_map, Option.map_some, encode_some, CShare.termOf]
        iintro Hpost; iexact Hpost
      · wp_pures; imodintro
        irevert Hpost; simp only [CShare.check, heq2, _root_.and_false, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost
    · wp_pures; imodintro
      irevert Hpost; simp only [CShare.check, heq1, _root_.false_and, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost

end CShareWPs

section CShareProofs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.CShare_wf]
noncomputable abbrev cshareWf (ke : CShare) : IProp GF :=
  match ke with
  | .psk k cn => iprop(minted k ∧ isPublic cn)
  | .dh g cn x => iprop(⌜g.isDh = false⌝ ∧ isPublic g ∧ isPublic cn ∧ dhSeed (fun _ => iprop(True)) x)
  | .pskDh k g cn x =>
      iprop(minted k ∧ ⌜g.isDh = false⌝ ∧ isPublic g ∧ isPublic cn ∧ dhSeed (fun _ => iprop(True)) x)

@[rocq_alias cryptis.examples.tls13.CShare_Persistent_wf]
instance cshareWf_persistent (ke : CShare) : Persistent (cshareWf (GF := GF) ke) := by
  cases ke <;> infer_instance

@[rocq_alias cryptis.examples.tls13.CShare_wf_psk]
theorem cshareWf_psk (ke : CShare) : cshareWf (GF := GF) ke -∗ minted (CShare.pskOf ke) := by
  cases ke with
  | psk k cn =>
    simp only [CShare.pskOf, CShare.methOf, Meth.pskOf]
    iintro ⟨Hk, -⟩; iexact Hk
  | dh g cn x =>
    simp only [CShare.pskOf, CShare.methOf, Meth.pskOf, Spec.zero]
    iintro _; iapply minted_int; ipureintro; trivial
  | pskDh k g cn x =>
    simp only [CShare.pskOf, CShare.methOf, Meth.pskOf]
    iintro ⟨Hk, -⟩; iexact Hk

@[rocq_alias cryptis.examples.tls13.CShare_wf_encode]
theorem cshareWf_encode (N : Namespace) (ke : CShare) :
    Keys.ctx N -∗ cshareWf ke -∗ isPublic (CShare.termOf (CShare.encode N ke)) := by
  iintro #Hhash #Hwf
  cases ke with
  | psk k cn =>
    icases Hwf with ⟨#Hk, #Hcn⟩
    simp only [CShare.encode, CShare.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · iapply isPublic_hash_intro $$ Hhash Hk
      inext; iintro !>; ipureintro; trivial
    · iexact Hcn
  | dh g cn x =>
    icases Hwf with ⟨%hgD, #Hg, #Hcn, #Hx⟩
    simp only [CShare.encode, CShare.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit; · iexact Hg
    isplit; · iexact Hcn
    iapply isPublic_dh_share_of_dhSeed hgD $$ [Hg] Hx []
    · iapply isPublic_minted $$ Hg
    · inext; iintro !>; ipureintro; trivial
  | pskDh k g cn x =>
    icases Hwf with ⟨#Hk, %hgD, #Hg, #Hcn, #Hx⟩
    simp only [CShare.encode, CShare.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · iapply isPublic_hash_intro $$ Hhash Hk
      inext; iintro !>; ipureintro; trivial
    isplit; · iexact Hg
    isplit; · iexact Hcn
    iapply isPublic_dh_share_of_dhSeed hgD $$ [Hg] Hx []
    · iapply isPublic_minted $$ Hg
    · inext; iintro !>; ipureintro; trivial

@[rocq_alias cryptis.examples.tls13.wp_CShare_new]
theorem wp_cshare_new (ke : Meth) (Φ : Val → IProp GF) :
    cryptisCtx -∗
    methWf ke -∗
    (∀ ke' : CShare, ⌜ke = CShare.methOf ke'⌝ -∗
      cshareWf ke' -∗
      termToken (CShare.cnonce ke') ⊤ -∗
      Φ (encode (CShare.termOf ke'))) -∗
    WP hl(&CShare.I.new &(encode (Meth.termOf ke))) {{ Φ }} := by
  iintro #Hctx #Hke Hpost
  unfold CShare.I.new
  wp_pures
  iapply wp_meth_case
  cases ke with
  | psk k =>
    wp_pures
    wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    iintro %cn _ #Hcn _ _ Htok
    wp_list; wp_term_of_list; wp_tag
    ispecialize Hpost $$ %(.psk k cn) %rfl
    irevert Hpost; simp only [CShare.cnonce, CShare.termOf]; iintro Hpost
    iapply Hpost $$ [] Htok
    isplit; · iexact Hke
    icases Hcn with ⟨-, #Hcn⟩
    iapply Hcn; inext; iintro !>; ipureintro; trivial
  | dh g =>
    icases Hke with ⟨%hgD, #Hg⟩
    wp_pures
    wp_apply HL.wp_mkDH (P := fun _ => iprop(True)) (g := g) ∅ hgD $$ Hctx [Hg] []
    · iapply isPublic_minted $$ Hg
    · iintro !> %t %ht; simp at ht
    iintro %a _ #Ha _ _ _
    wp_list
    wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    iintro %cn _ #Hcn _ _ Htok
    wp_list; wp_term_of_list; wp_tag
    ispecialize Hpost $$ %(.dh g cn a) %rfl
    irevert Hpost; simp only [CShare.cnonce, CShare.termOf]; iintro Hpost
    iapply Hpost $$ [] Htok
    isplit; · ipureintro; exact hgD
    isplit; · iexact Hg
    isplit
    · icases Hcn with ⟨-, #Hcn⟩
      iapply Hcn; inext; iintro !>; ipureintro; trivial
    · iexact Ha
  | pskDh k g =>
    icases Hke with ⟨#Hk, %hgD, #Hg⟩
    wp_pures
    wp_apply HL.wp_mkDH (P := fun _ => iprop(True)) (g := g) ∅ hgD $$ Hctx [Hg] []
    · iapply isPublic_minted $$ Hg
    · iintro !> %t %ht; simp at ht
    iintro %a _ #Ha _ _ _
    wp_list
    wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    iintro %cn _ #Hcn _ _ Htok
    wp_list; wp_term_of_list; wp_tag
    ispecialize Hpost $$ %(.pskDh k g cn a) %rfl
    irevert Hpost; simp only [CShare.cnonce, CShare.termOf]; iintro Hpost
    iapply Hpost $$ [] Htok
    isplit; · iexact Hk
    isplit; · ipureintro; exact hgD
    isplit; · iexact Hg
    isplit
    · icases Hcn with ⟨-, #Hcn⟩
      iapply Hcn; inext; iintro !>; ipureintro; trivial
    · iexact Ha

end CShareProofs

@[rocq_alias cryptis.examples.tls13.CShare_check_Some]
theorem cshare_check_some {N : Namespace} {psk g : Term} {ke ke' : CShare}
    (h : CShare.check N psk g ke = some ke') :
    ke = CShare.encode' N ke' ∧ Meth.compatible psk g (CShare.methOf ke') := by
  cases ke <;> simp only [CShare.check] at h <;>
    (split at h <;> simp at h; subst h; simp_all [CShare.encode', CShare.methOf, Meth.compatible])

end CryptisExamples.TLS13
