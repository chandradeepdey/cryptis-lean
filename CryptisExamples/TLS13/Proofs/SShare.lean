module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl
public import CryptisExamples.TLS13.Proofs.Base
public import CryptisExamples.TLS13.Proofs.Meth
public import CryptisExamples.TLS13.Proofs.CShare

/-! TLS 1.3 handshake — `SShare` (server share) proofs.

WP specifications for the `SShare.I` operations, the `sshareWf` invariant,
the session-key/cnonce/snonce/public lemmas, and `sshare_public_checkE`. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode

section SShareWPs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.wp_SShare_case]
theorem wp_sshare_case (ke : SShare) (fPsk fDh fPskDh : Val) (E : CoPset) (Φ : Val → IProp GF) :
    (match ke with
     | .psk k cn sn => WP hl(&fPsk &(encode k) &(encode cn) &(encode sn)) @ E {{ Φ }}
     | .dh g cn sn x y =>
         WP hl(&fDh &(encode g) &(encode cn) &(encode sn) &(encode x) &(encode y)) @ E {{ Φ }}
     | .pskDh k g cn sn x y =>
         WP hl(&fPskDh &(encode k) &(encode g) &(encode cn) &(encode sn) &(encode x) &(encode y)) @ E {{ Φ }}) -∗
    WP hl(&SShare.I.case &(encode (SShare.termOf ke)) &fPsk &fDh &fPskDh) @ E {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.case
  wp_pures
  wp_untag args with hpsk
  · cases ke with
    | psk k cn sn =>
      simp only [SShare.termOf, Spec.tag_inj] at hpsk
      rcases hpsk with ⟨_, rfl⟩
      wp_pures
      wp_list_of_term l with hl
      · simp only [Spec.ofList_inj] at hl; subst hl
        wp_pures
        wp_list_match x1 x2 x3 with hm
        · rcases hm with ⟨rfl, rfl, rfl⟩; wp_pures; iexact Hpost
        · exact absurd rfl hm
      · simp [Spec.toList] at hl
    | dh _ _ _ _ _ =>
      simp only [SShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpsk
      exact absurd hpsk.1.2 (by decide)
    | pskDh _ _ _ _ _ _ =>
      simp only [SShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpsk
      exact absurd hpsk.1.2 (by decide)
  · wp_pures
    wp_untag args with hdh
    · cases ke with
      | psk _ _ _ =>
        simp only [SShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hdh
        exact absurd hdh.1.2 (by decide)
      | dh g cn sn x y =>
        simp only [SShare.termOf, Spec.tag_inj] at hdh
        rcases hdh with ⟨_, rfl⟩
        wp_pures
        wp_list_of_term l with hl
        · simp only [Spec.ofList_inj] at hl; subst hl
          wp_pures
          wp_list_match x1 x2 x3 x4 x5 with hm
          · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩; wp_pures; iexact Hpost
          · exact absurd rfl hm
        · simp [Spec.toList] at hl
      | pskDh _ _ _ _ _ _ =>
        simp only [SShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hdh
        exact absurd hdh.1.2 (by decide)
    · wp_pures
      wp_untag args with hpskdh
      · cases ke with
        | psk _ _ _ =>
          simp only [SShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpskdh
          exact absurd hpskdh.1.2 (by decide)
        | dh _ _ _ _ _ =>
          simp only [SShare.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpskdh
          exact absurd hpskdh.1.2 (by decide)
        | pskDh k g cn sn x y =>
          simp only [SShare.termOf, Spec.tag_inj] at hpskdh
          rcases hpskdh with ⟨_, rfl⟩
          wp_pures
          wp_list_of_term l with hl
          · simp only [Spec.ofList_inj] at hl; subst hl
            wp_pures
            wp_list_match x1 x2 x3 x4 x5 x6 with hm
            · rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; wp_pures; iexact Hpost
            · exact absurd rfl hm
          · simp [Spec.toList] at hl
      · cases ke <;> simp [SShare.termOf] at hpsk hdh hpskdh

@[rocq_alias cryptis.examples.tls13.wp_SShare_cnonce]
theorem wp_sshare_cnonce (ke : SShare) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (SShare.cnonce ke)) -∗
    WP hl(&SShare.I.cnonce &(encode (SShare.termOf ke))) @ E {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.cnonce
  wp_pures
  iapply wp_sshare_case
  cases ke <;> (wp_pures; imodintro; irevert Hpost; simp only [SShare.cnonce]; iintro Hpost; iexact Hpost)

@[rocq_alias cryptis.examples.tls13.wp_SShare_snonce]
theorem wp_sshare_snonce (ke : SShare) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (SShare.snonce ke)) -∗
    WP hl(&SShare.I.snonce &(encode (SShare.termOf ke))) @ E {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.snonce
  wp_pures
  iapply wp_sshare_case
  cases ke <;> (wp_pures; imodintro; irevert Hpost; simp only [SShare.snonce]; iintro Hpost; iexact Hpost)

@[rocq_alias cryptis.examples.tls13.wp_SShare_encode]
theorem wp_sshare_encode (N : Namespace) (ke : SShare) (E : CoPset) (Φ : Val → IProp GF) :
    Φ (encode (SShare.termOf (SShare.encode N ke))) -∗
    WP hl(&(SShare.I.encode N) &(encode (SShare.termOf ke))) @ E {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.encode
  wp_pures
  iapply wp_sshare_case
  cases ke with
  | psk k cn sn =>
    wp_pures; wp_tag; wp_hash; wp_pures; wp_list; wp_term_of_list; wp_tag
    irevert Hpost; simp only [SShare.encode, SShare.termOf]; iintro Hpost; iexact Hpost
  | dh g cn sn gx y =>
    wp_pures; wp_apply HL.wp_texp_exp
    wp_pures; wp_list; wp_term_of_list; wp_tag
    irevert Hpost; simp only [SShare.encode, SShare.termOf]; iintro Hpost; iexact Hpost
  | pskDh k g cn sn gx y =>
    wp_pures; wp_tag; wp_hash; wp_pures; wp_apply HL.wp_texp_exp
    wp_pures; wp_list; wp_term_of_list; wp_tag
    irevert Hpost; simp only [SShare.encode, SShare.termOf]; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_SShare_session_key_of]
theorem wp_sshare_sessionKeyOf (ke : SShare) (Φ : Val → IProp GF) :
    Φ (encode (SShare.sessionKeyOf ke)) -∗
    WP hl(&SShare.I.sessionKeyOf &(encode (SShare.termOf ke))) {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.sessionKeyOf
  wp_pures
  iapply wp_sshare_case
  cases ke with
  | psk k cn sn =>
    wp_pures; wp_list; wp_term_of_list
    wp_apply HL.wp_deriveSEncKey
    irevert Hpost; simp only [SShare.sessionKeyOf]; iintro Hpost; iexact Hpost
  | dh g cn sn gx y =>
    wp_pures; wp_apply HL.wp_texp_exp
    wp_apply HL.wp_deriveSEncKey
    irevert Hpost; simp only [SShare.sessionKeyOf]; iintro Hpost; iexact Hpost
  | pskDh k g cn sn gx y =>
    wp_pures; wp_apply HL.wp_texp_exp
    wp_list; wp_term_of_list
    wp_apply HL.wp_deriveSEncKey
    irevert Hpost; simp only [SShare.sessionKeyOf]; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_SShare_session_key_of']
theorem wp_sshare_sessionKeyOf' (ke : SShare) (Φ : Val → IProp GF) :
    Φ (encode (SShare.sessionKeyOf' ke)) -∗
    WP hl(&SShare.I.sessionKeyOf' &(encode (SShare.termOf ke))) {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.sessionKeyOf'
  wp_pures
  iapply wp_sshare_case
  cases ke with
  | psk k cn sn =>
    wp_pures; wp_list; wp_term_of_list
    wp_apply HL.wp_deriveSEncKey
    irevert Hpost; simp only [SShare.sessionKeyOf']; iintro Hpost; iexact Hpost
  | dh g cn sn x gy =>
    wp_pures; wp_apply HL.wp_texp_exp
    wp_apply HL.wp_deriveSEncKey
    irevert Hpost; simp only [SShare.sessionKeyOf']; iintro Hpost; iexact Hpost
  | pskDh k g cn sn x gy =>
    wp_pures; wp_apply HL.wp_texp_exp
    wp_list; wp_term_of_list
    wp_apply HL.wp_deriveSEncKey
    irevert Hpost; simp only [SShare.sessionKeyOf']; iintro Hpost; iexact Hpost

@[rocq_alias cryptis.examples.tls13.wp_SShare_check]
theorem wp_sshare_check (N : Namespace) (cKex : CShare) (sKex : Term) (E : CoPset)
    (Φ : Val → IProp GF) :
    Φ (encode (SShare.termOf <$> SShare.check N cKex sKex)) -∗
    WP hl(&(SShare.I.check N) &(encode (CShare.termOf cKex)) &(encode sKex)) @ E {{ Φ }} := by
  iintro Hpost
  unfold SShare.I.check
  wp_pures
  iapply wp_cshare_case
  cases cKex with
  | psk k cn =>
    wp_pures
    wp_untag sKex' with h1
    · subst h1; wp_pures
      wp_list_of_term l with hl
      · subst hl; wp_pures
        wp_list_match psk' cn' sn with hm
        · subst hm; wp_pures; wp_tag; wp_hash; wp_eq_term heq1
          · subst heq1; wp_pures; wp_eq_term heq2
            · subst heq2; wp_pures; wp_list; wp_term_of_list; wp_tag; wp_pures; imodintro
              irevert Hpost
              simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, _root_.and_self,
                ↓reduceIte, Option.map_eq_map, Option.map_some, encode_some, SShare.termOf]
              iintro Hpost; iexact Hpost
            · wp_pures; imodintro
              irevert Hpost
              simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq2, _root_.and_false,
                ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
              iintro Hpost; iexact Hpost
          · wp_pures; imodintro
            irevert Hpost
            simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq1, _root_.false_and,
              ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
            iintro Hpost; iexact Hpost
        · rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩
          all_goals first
            | exact absurd rfl hm
            | (irevert Hpost; simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList,
                Option.map_eq_map, Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
      · wp_pures; imodintro
        irevert Hpost
        simp only [SShare.check, Spec.untag_tag, hl, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost
    · wp_pures; imodintro
      irevert Hpost
      simp only [SShare.check, h1, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost
  | dh g cn x =>
    wp_pures
    wp_untag sKex' with h1
    · subst h1; wp_pures
      wp_list_of_term l with hl
      · subst hl; wp_pures
        wp_list_match g' cn' sn gx gy with hm
        · subst hm; wp_pures; wp_eq_term heq1
          · subst heq1; wp_pures; wp_eq_term heq2
            · subst heq2; wp_pures; wp_apply HL.wp_texp_exp; wp_eq_term heq3
              · subst heq3; wp_pures; wp_list; wp_term_of_list; wp_tag; wp_pures; imodintro
                irevert Hpost
                simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, _root_.and_self,
                  ↓reduceIte, Option.map_eq_map, Option.map_some, encode_some, SShare.termOf]
                iintro Hpost; iexact Hpost
              · wp_pures; imodintro
                irevert Hpost
                simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq3, _root_.and_false,
                  ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
                iintro Hpost; iexact Hpost
            · wp_pures; imodintro
              irevert Hpost
              simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq2, _root_.false_and,
                _root_.and_false, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
              iintro Hpost; iexact Hpost
          · wp_pures; imodintro
            irevert Hpost
            simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq1, _root_.false_and,
              ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
            iintro Hpost; iexact Hpost
        · rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩
          all_goals first
            | exact absurd rfl hm
            | (irevert Hpost; simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList,
                Option.map_eq_map, Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
      · wp_pures; imodintro
        irevert Hpost
        simp only [SShare.check, Spec.untag_tag, hl, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost
    · wp_pures; imodintro
      irevert Hpost
      simp only [SShare.check, h1, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost
  | pskDh k g cn x =>
    wp_pures
    wp_untag sKex' with h1
    · subst h1; wp_pures
      wp_list_of_term l with hl
      · subst hl; wp_pures
        wp_list_match psk' g' cn' sn gx gy with hm
        · subst hm; wp_pures; wp_tag; wp_hash; wp_eq_term heq1
          · subst heq1; wp_pures; wp_eq_term heq2
            · subst heq2; wp_pures; wp_eq_term heq3
              · subst heq3; wp_pures; wp_apply HL.wp_texp_exp; wp_eq_term heq4
                · subst heq4; wp_pures; wp_list; wp_term_of_list; wp_tag; wp_pures; imodintro
                  irevert Hpost
                  simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, _root_.and_self,
                    ↓reduceIte, Option.map_eq_map, Option.map_some, encode_some, SShare.termOf]
                  iintro Hpost; iexact Hpost
                · wp_pures; imodintro
                  irevert Hpost
                  simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq4, _root_.and_false,
                    ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
                  iintro Hpost; iexact Hpost
              · wp_pures; imodintro
                irevert Hpost
                simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq3, _root_.false_and,
                  _root_.and_false, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
                iintro Hpost; iexact Hpost
            · wp_pures; imodintro
              irevert Hpost
              simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq2, _root_.false_and,
                _root_.and_false, ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
              iintro Hpost; iexact Hpost
          · wp_pures; imodintro
            irevert Hpost
            simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList, heq1, _root_.false_and,
              ↓reduceIte, Option.map_eq_map, Option.map_none, encode_none]
            iintro Hpost; iexact Hpost
        · rcases l with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | _⟩⟩⟩⟩⟩⟩
          all_goals first
            | exact absurd rfl hm
            | (irevert Hpost; simp only [SShare.check, Spec.untag_tag, Spec.toList_ofList,
                Option.map_eq_map, Option.map_none, encode_none]; iintro Hpost; iexact Hpost)
      · wp_pures; imodintro
        irevert Hpost
        simp only [SShare.check, Spec.untag_tag, hl, Option.map_eq_map, Option.map_none, encode_none]
        iintro Hpost; iexact Hpost
    · wp_pures; imodintro
      irevert Hpost
      simp only [SShare.check, h1, Option.map_eq_map, Option.map_none, encode_none]
      iintro Hpost; iexact Hpost

end SShareWPs

@[rocq_alias cryptis.examples.tls13.SShare_public_checkE]
theorem sshare_public_checkE {N : Namespace} {cKex : CShare} {ke : Term} {ke' : SShare}
    (h : SShare.check N cKex ke = some ke') :
    cKex = SShare.cshareOf ke' ∧ ke = SShare.termOf (SShare.encode' N ke') := by
  cases cKex with
  | psk k cn =>
    simp only [SShare.check] at h
    cases h1 : Spec.untag (Term.ofNamespace (nroot.@"psk")) ke with
    | none => simp [h1] at h
    | some sKex =>
      simp only [h1] at h
      have hke := Spec.untag_eq_some_iff.mp h1
      cases h2 : Spec.toList sKex with
      | none => simp [h2] at h
      | some l =>
        simp only [h2] at h
        have hs := Spec.toList_eq_some_iff.mp h2
        rcases l with _ | ⟨psk', _ | ⟨cn', _ | ⟨sn, _ | _⟩⟩⟩ <;> simp at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, by simp [hke, hs, SShare.termOf, SShare.encode']⟩
  | dh g cn x =>
    simp only [SShare.check] at h
    cases h1 : Spec.untag (Term.ofNamespace (nroot.@"dh")) ke with
    | none => simp [h1] at h
    | some sKex =>
      simp only [h1] at h
      have hke := Spec.untag_eq_some_iff.mp h1
      cases h2 : Spec.toList sKex with
      | none => simp [h2] at h
      | some l =>
        simp only [h2] at h
        have hs := Spec.toList_eq_some_iff.mp h2
        rcases l with _ | ⟨g', _ | ⟨cn', _ | ⟨sn, _ | ⟨gx, _ | ⟨gy, _ | _⟩⟩⟩⟩⟩ <;> simp at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl⟩
        exact ⟨rfl, by simp [hke, hs, SShare.termOf, SShare.encode']⟩
  | pskDh k g cn x =>
    simp only [SShare.check] at h
    cases h1 : Spec.untag (Term.ofNamespace (nroot.@"pskdh")) ke with
    | none => simp [h1] at h
    | some sKex =>
      simp only [h1] at h
      have hke := Spec.untag_eq_some_iff.mp h1
      cases h2 : Spec.toList sKex with
      | none => simp [h2] at h
      | some l =>
        simp only [h2] at h
        have hs := Spec.toList_eq_some_iff.mp h2
        rcases l with _ | ⟨psk', _ | ⟨g', _ | ⟨cn', _ | ⟨sn, _ | ⟨gx, _ | ⟨gy, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
        rcases h with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
        exact ⟨rfl, by simp [hke, hs, SShare.termOf, SShare.encode']⟩

section SShareProofs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.SShare_wf]
noncomputable abbrev sshareWf (ke : SShare) : IProp GF :=
  match ke with
  | .psk k cn sn => iprop(minted k ∧ isPublic cn ∧ isPublic sn)
  | .dh g cn sn gx y =>
      iprop(⌜g.isDh = false⌝ ∧ isPublic g ∧ isPublic cn ∧ isPublic sn ∧ isPublic gx ∧
            ⌜∀ x : Term, x.Subterm gx → y ≠ Term.inv x⌝ ∧
            dhSeed (fun _ => iprop(True)) y)
  | .pskDh k g cn sn gx y =>
      iprop(minted k ∧ ⌜g.isDh = false⌝ ∧ isPublic g ∧ isPublic cn ∧ isPublic sn ∧ isPublic gx ∧
            ⌜∀ x : Term, x.Subterm gx → y ≠ Term.inv x⌝ ∧
            dhSeed (fun _ => iprop(True)) y)

@[rocq_alias cryptis.examples.tls13.SShare_Persistent_wf]
instance sshareWf_persistent (ke : SShare) : Persistent (sshareWf (GF := GF) ke) := by
  cases ke <;> infer_instance

@[rocq_alias cryptis.examples.tls13.wp_SShare_new]
theorem wp_sshare_new (N : Namespace) (psk g : Term) (ke : CShare) (Φ : Val → IProp GF)
    (hgD : g.isDh = false) (hcompat : Meth.compatible psk g (CShare.methOf ke)) :
    cryptisCtx -∗
    minted psk -∗
    isPublic g -∗
    isPublic (CShare.termOf (CShare.encode' N ke)) -∗
    (∀ ke' : SShare,
      ⌜ke = SShare.cshareOf ke'⌝ -∗
      sshareWf ke' -∗
      termToken (SShare.snonce ke') ⊤ -∗
      Φ (encode (SShare.termOf ke'))) -∗
    WP hl(&SShare.I.new &(encode (CShare.termOf ke))) {{ Φ }} := by
  iintro #Hctx #Hpsk #Hg #Hke Hpost
  unfold SShare.I.new
  wp_pures
  iapply wp_cshare_case
  cases ke with
  | psk psk' cn =>
    simp only [CShare.methOf, Meth.compatible] at hcompat
    subst hcompat
    wp_pures
    wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    iintro %sn _ #Hsn _ _ Htok
    wp_list; wp_term_of_list; wp_tag
    ispecialize Hpost $$ %(.psk psk' cn sn) %rfl
    irevert Hpost; simp only [SShare.snonce, SShare.termOf]; iintro Hpost
    iapply Hpost $$ [] Htok
    irevert Hke; simp only [CShare.encode', CShare.termOf]; iintro #Hke
    ihave #Hke' := (isPublic_tag _ _).mp $$ Hke
    irevert Hke'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]; iintro ⟨-, #Hcn⟩
    isplit; · iexact Hpsk
    isplit; · iexact Hcn
    icases Hsn with ⟨-, #Hsn⟩
    iapply Hsn; inext; iintro !>; ipureintro; trivial
  | dh g' cn gx =>
    simp only [CShare.methOf, Meth.compatible] at hcompat
    subst hcompat
    irevert Hke; simp only [CShare.encode', CShare.termOf]; iintro #Hke
    ihave #Hke' := (isPublic_tag _ _).mp $$ Hke
    irevert Hke'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]; iintro ⟨-, #Hcn, #Hgx⟩
    wp_pures
    wp_apply HL.wp_mkDH (P := fun _ => iprop(True)) (g := g') {gx} hgD $$ Hctx [Hg] []
    · iapply isPublic_minted $$ Hg
    · iintro !> %t %ht; simp only [Finset.mem_singleton] at ht; subst ht
      iapply isPublic_minted $$ Hgx
    iintro %a _ #Ha _ _ %hfresh
    wp_list
    wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    iintro %sn _ #Hsn _ _ Htok
    wp_list; wp_term_of_list; wp_tag
    ispecialize Hpost $$ %(.dh g' cn sn gx a) %rfl
    irevert Hpost; simp only [SShare.snonce, SShare.termOf]; iintro Hpost
    iapply Hpost $$ [] Htok
    isplit; · ipureintro; exact hgD
    isplit; · iexact Hg
    isplit; · iexact Hcn
    isplit
    · icases Hsn with ⟨-, #Hsn⟩
      iapply Hsn; inext; iintro !>; ipureintro; trivial
    isplit; · iexact Hgx
    isplit; · ipureintro; intro x hx; exact hfresh gx (Finset.mem_singleton_self gx) x hx
    iexact Ha
  | pskDh psk' g' cn gx =>
    simp only [CShare.methOf, Meth.compatible] at hcompat
    rcases hcompat with ⟨rfl, rfl⟩
    irevert Hke; simp only [CShare.encode', CShare.termOf]; iintro #Hke
    ihave #Hke' := (isPublic_tag _ _).mp $$ Hke
    irevert Hke'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]; iintro ⟨-, -, #Hcn, #Hgx⟩
    wp_pures
    wp_apply HL.wp_mkDH (P := fun _ => iprop(True)) (g := g') {gx} hgD $$ Hctx [Hg] []
    · iapply isPublic_minted $$ Hg
    · iintro !> %t %ht; simp only [Finset.mem_singleton] at ht; subst ht
      iapply isPublic_minted $$ Hgx
    iintro %a _ #Ha _ _ %hfresh
    wp_list
    wp_apply HL.wp_mkNonce (fun _ => iprop(True)) (fun _ => iprop(True)) $$ Hctx
    iintro %sn _ #Hsn _ _ Htok
    wp_list; wp_term_of_list; wp_tag
    ispecialize Hpost $$ %(.pskDh psk' g' cn sn gx a) %rfl
    irevert Hpost; simp only [SShare.snonce, SShare.termOf]; iintro Hpost
    iapply Hpost $$ [] Htok
    isplit; · iexact Hpsk
    isplit; · ipureintro; exact hgD
    isplit; · iexact Hg
    isplit; · iexact Hcn
    isplit
    · icases Hsn with ⟨-, #Hsn⟩
      iapply Hsn; inext; iintro !>; ipureintro; trivial
    isplit; · iexact Hgx
    isplit; · ipureintro; intro x hx; exact hfresh gx (Finset.mem_singleton_self gx) x hx
    iexact Ha

@[rocq_alias cryptis.examples.tls13.SShare_public_cnonce]
theorem sshare_public_cnonce (ke : SShare) :
    isPublic (GF := GF) (SShare.termOf ke) -∗ isPublic (SShare.cnonce ke) := by
  cases ke with
  | psk k cn sn =>
    simp only [SShare.termOf, SShare.cnonce]
    iintro #Hp
    ihave #Hp' := (isPublic_tag _ _).mp $$ Hp
    irevert Hp'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨-, Hcn, -⟩; iexact Hcn
  | dh g cn sn x y =>
    simp only [SShare.termOf, SShare.cnonce]
    iintro #Hp
    ihave #Hp' := (isPublic_tag _ _).mp $$ Hp
    irevert Hp'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨-, Hcn, -⟩; iexact Hcn
  | pskDh k g cn sn x y =>
    simp only [SShare.termOf, SShare.cnonce]
    iintro #Hp
    ihave #Hp' := (isPublic_tag _ _).mp $$ Hp
    irevert Hp'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨-, -, Hcn, -⟩; iexact Hcn

@[rocq_alias cryptis.examples.tls13.SShare_public_snonce]
theorem sshare_public_snonce (ke : SShare) :
    isPublic (GF := GF) (SShare.termOf ke) -∗ isPublic (SShare.snonce ke) := by
  cases ke with
  | psk k cn sn =>
    simp only [SShare.termOf, SShare.snonce]
    iintro #Hp
    ihave #Hp' := (isPublic_tag _ _).mp $$ Hp
    irevert Hp'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨-, -, Hsn⟩; iexact Hsn
  | dh g cn sn x y =>
    simp only [SShare.termOf, SShare.snonce]
    iintro #Hp
    ihave #Hp' := (isPublic_tag _ _).mp $$ Hp
    irevert Hp'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨-, -, Hsn, -⟩; iexact Hsn
  | pskDh k g cn sn x y =>
    simp only [SShare.termOf, SShare.snonce]
    iintro #Hp
    ihave #Hp' := (isPublic_tag _ _).mp $$ Hp
    irevert Hp'; simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨-, -, -, Hsn, -⟩; iexact Hsn

@[rocq_alias cryptis.examples.tls13.SShare_public_encode]
theorem sshare_public_encode (N : Namespace) (ke : SShare) :
    Keys.ctx N -∗ sshareWf ke -∗ isPublic (SShare.termOf (SShare.encode N ke)) := by
  iintro #Hhash #Hwf
  cases ke with
  | psk k cn sn =>
    icases Hwf with ⟨#Hk, #Hcn, #Hsn⟩
    simp only [SShare.encode, SShare.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · iapply isPublic_hash_intro $$ Hhash Hk
      inext; iintro !>; ipureintro; trivial
    isplit; · iexact Hcn
    iexact Hsn
  | dh g cn sn gx y =>
    icases Hwf with ⟨%hgD, #Hg, #Hcn, #Hsn, #Hgx, -, #Hy⟩
    simp only [SShare.encode, SShare.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit; · iexact Hg
    isplit; · iexact Hcn
    isplit; · iexact Hsn
    isplit; · iexact Hgx
    iapply isPublic_dh_share_of_dhSeed hgD $$ [Hg] Hy []
    · iapply isPublic_minted $$ Hg
    · inext; iintro !>; ipureintro; trivial
  | pskDh k g cn sn gx y =>
    icases Hwf with ⟨#Hk, %hgD, #Hg, #Hcn, #Hsn, #Hgx, -, #Hy⟩
    simp only [SShare.encode, SShare.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · iapply isPublic_hash_intro $$ Hhash Hk
      inext; iintro !>; ipureintro; trivial
    isplit; · iexact Hg
    isplit; · iexact Hcn
    isplit; · iexact Hsn
    isplit; · iexact Hgx
    iapply isPublic_dh_share_of_dhSeed hgD $$ [Hg] Hy []
    · iapply isPublic_minted $$ Hg
    · inext; iintro !>; ipureintro; trivial

@[rocq_alias cryptis.examples.tls13.SShare_minted_session_key_of]
theorem sshare_minted_sessionKeyOf (ke : SShare) :
    sshareWf (GF := GF) ke -∗ minted (SShare.sessionKeyOf ke : Term) := by
  cases ke with
  | psk k cn sn =>
    iintro ⟨#Hk, #Hcn, #Hsn⟩
    iapply (minted_coe_key _).mpr
    simp only [SShare.sessionKeyOf, minted_ofList_cons_cons, minted_ofList_singleton]
    isplit; · iexact Hk
    isplit; · iapply isPublic_minted $$ Hcn
    iapply isPublic_minted $$ Hsn
  | dh g cn sn gx y =>
    iintro ⟨-, -, -, -, #Hgx, -, #Hy⟩
    iapply (minted_coe_key _).mpr
    simp only [SShare.sessionKeyOf]
    iapply minted_exp_intro
    isplit; · iapply isPublic_minted $$ Hgx
    unfold dhSeed; icases Hy with ⟨#Hmy, -⟩; iexact Hmy
  | pskDh k g cn sn gx y =>
    iintro ⟨#Hk, -, -, -, -, #Hgx, -, #Hy⟩
    iapply (minted_coe_key _).mpr
    simp only [SShare.sessionKeyOf, minted_ofList_cons_cons, minted_ofList_singleton]
    isplit; · iexact Hk
    iapply minted_exp_intro
    isplit; · iapply isPublic_minted $$ Hgx
    unfold dhSeed; icases Hy with ⟨#Hmy, -⟩; iexact Hmy

@[rocq_alias cryptis.examples.tls13.SShare_public_session_key_of']
theorem sshare_public_sessionKeyOf' (ke : SShare) :
    isPublic (GF := GF) (SShare.sessionKeyOf' ke : Term) -∗ ◇ isPublic (SShare.pskOf ke) := by
  cases ke with
  | psk k cn sn =>
    iintro #Hp
    ihave #Hp' := (isPublic_coe_key _).mp $$ Hp
    irevert Hp'
    simp only [SShare.sessionKeyOf', SShare.pskOf, SShare.cshareOf, CShare.pskOf, CShare.methOf,
      Meth.pskOf, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨#Hk, -⟩; imodintro; iexact Hk
  | dh g cn sn x gy =>
    iintro _
    simp only [SShare.pskOf, SShare.cshareOf, CShare.pskOf, CShare.methOf, Meth.pskOf, Spec.zero]
    imodintro; iapply (isPublic_int _).mpr; ipureintro; trivial
  | pskDh k g cn sn x gy =>
    iintro #Hp
    ihave #Hp' := (isPublic_coe_key _).mp $$ Hp
    irevert Hp'
    simp only [SShare.sessionKeyOf', SShare.pskOf, SShare.cshareOf, CShare.pskOf, CShare.methOf,
      Meth.pskOf, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨#Hk, -⟩; imodintro; iexact Hk

@[rocq_alias cryptis.examples.tls13.SShare_public_session_key_ofW]
theorem sshare_public_sessionKeyOfW (kex : SShare) :
    sshareWf (GF := GF) kex -∗
    isPublic (SShare.sessionKeyOf kex : Term) -∗
    ◇ isPublic (SShare.pskOf kex) := by
  cases kex with
  | psk k cn sn =>
    iintro _ #Hp
    ihave #Hp' := (isPublic_coe_key _).mp $$ Hp
    irevert Hp'
    simp only [SShare.sessionKeyOf, SShare.pskOf, SShare.cshareOf, CShare.pskOf, CShare.methOf,
      Meth.pskOf, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨#Hk, -⟩; imodintro; iexact Hk
  | dh g cn sn gx y =>
    iintro _ _
    simp only [SShare.pskOf, SShare.cshareOf, CShare.pskOf, CShare.methOf, Meth.pskOf, Spec.zero]
    imodintro; iapply (isPublic_int _).mpr; ipureintro; trivial
  | pskDh k g cn sn gx y =>
    iintro _ #Hp
    ihave #Hp' := (isPublic_coe_key _).mp $$ Hp
    irevert Hp'
    simp only [SShare.sessionKeyOf, SShare.pskOf, SShare.cshareOf, CShare.pskOf, CShare.methOf,
      Meth.pskOf, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨#Hk, -⟩; imodintro; iexact Hk

@[rocq_alias cryptis.examples.tls13.SShare_public_session_key_of]
theorem sshare_public_sessionKeyOf {N : Namespace} {cKex sKex : SShare}
    (heq : SShare.encode' N cKex = SShare.encode N sKex) :
    cshareWf (GF := GF) (SShare.cshareOf cKex) -∗
    sshareWf sKex -∗
    isPublic (SShare.sessionKeyOf sKex : Term) -∗
    ◇ (if SShare.hasDh cKex then iprop(False) else isPublic (SShare.pskOf cKex)) := by
  iintro #Hwf1 #Hwf2 #Hpk
  ihave #Hpk' := (isPublic_coe_key _).mp $$ Hpk
  cases cKex <;> cases sKex <;> simp only [SShare.encode', SShare.encode] at heq <;> cases heq
  · irevert Hpk'
    simp only [SShare.sessionKeyOf, SShare.hasDh, SShare.pskOf, SShare.cshareOf, CShare.hasDh,
      CShare.pskOf, CShare.methOf, Meth.hasDh, Meth.pskOf, Bool.false_eq_true, ↓reduceIte,
      isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iintro ⟨#Hk, -⟩; imodintro; iexact Hk
  · irevert Hwf1; simp only [SShare.cshareOf]; iintro #Hwf1
    icases Hwf1 with ⟨%hgD, -, -, #Hdhx⟩
    icases Hwf2 with ⟨-, -, -, -, -, -, #Hdhy⟩
    simp only [SShare.hasDh, SShare.cshareOf, CShare.hasDh, CShare.methOf, Meth.hasDh, ↓reduceIte]
    unfold BIBase.except0; ileft
    irevert Hpk'
    simp only [SShare.sessionKeyOf, Term.exp_exp]
    iintro #Hpk'
    iapply dhSeed_isPublic_dh_secret hgD $$ Hdhx Hdhy Hpk'
  · irevert Hwf1; simp only [SShare.cshareOf]; iintro #Hwf1
    icases Hwf1 with ⟨-, %hgD, -, -, #Hdhx⟩
    icases Hwf2 with ⟨-, -, -, -, -, -, -, #Hdhy⟩
    simp only [SShare.hasDh, SShare.cshareOf, CShare.hasDh, CShare.methOf, Meth.hasDh, ↓reduceIte]
    unfold BIBase.except0; ileft
    irevert Hpk'
    simp only [SShare.sessionKeyOf, isPublic_ofList_cons_cons, isPublic_ofList_singleton, Term.exp_exp]
    iintro ⟨-, #Hpk'⟩
    iapply dhSeed_isPublic_dh_secret hgD $$ Hdhx Hdhy Hpk'

end SShareProofs

end CryptisExamples.TLS13
