module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl
public import CryptisExamples.TLS13.Proofs.Base

/-! TLS 1.3 handshake — `Meth` (key-exchange method) proofs.

WP specifications for the `Meth.I` constructors, the `methWf` well-formedness invariant,
and its public-encoding lemma. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode

section MethWPs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.wp_Meth_Psk]
theorem wp_meth_psk (t : Term) (E : CoPset) :
    {{ True }} hl(&Meth.I.psk &(encode t)) @ E
    {{ (v : Val), RET v; ⌜v = encode (Meth.termOf (.psk t))⌝ }} := by
  iintro %Φ _ Hpost
  unfold Meth.I.psk
  wp_pures
  wp_tag
  iapply Hpost $$ %_; ipureintro; rfl

@[rocq_alias cryptis.examples.tls13.wp_Meth_Dh]
theorem wp_meth_dh (t : Term) (E : CoPset) :
    {{ True }} hl(&Meth.I.dh &(encode t)) @ E
    {{ (v : Val), RET v; ⌜v = encode (Meth.termOf (.dh t))⌝ }} := by
  iintro %Φ _ Hpost
  unfold Meth.I.dh
  wp_pures
  wp_tag
  iapply Hpost $$ %_; ipureintro; rfl

@[rocq_alias cryptis.examples.tls13.wp_Meth_PskDh]
theorem wp_meth_pskDh (t1 t2 : Term) (E : CoPset) :
    {{ True }} hl(&Meth.I.pskDh &(encode t1) &(encode t2)) @ E
    {{ (v : Val), RET v; ⌜v = encode (Meth.termOf (.pskDh t1 t2))⌝ }} := by
  iintro %Φ _ Hpost
  unfold Meth.I.pskDh
  wp_pures
  wp_list
  wp_term_of_list
  wp_tag
  iapply Hpost $$ %_; ipureintro; rfl

@[rocq_alias cryptis.examples.tls13.wp_Meth_case]
theorem wp_meth_case (ke : Meth) (fPsk fDh fPskDh : Val) (E : CoPset) (Φ : Val → IProp GF) :
    (match ke with
     | .psk k => WP hl(&fPsk &(encode k)) @ E {{ Φ }}
     | .dh g => WP hl(&fDh &(encode g)) @ E {{ Φ }}
     | .pskDh k g => WP hl(&fPskDh &(encode k) &(encode g)) @ E {{ Φ }}) -∗
    WP hl(&Meth.I.case &(encode (Meth.termOf ke)) &fPsk &fDh &fPskDh) @ E {{ Φ }} := by
  iintro Hpost
  unfold Meth.I.case
  wp_pures
  wp_untag psk with hpsk
  · cases ke with
    | psk k =>
      simp only [Meth.termOf, Spec.tag_inj] at hpsk
      rcases hpsk with ⟨_, rfl⟩
      wp_pures; iexact Hpost
    | dh g =>
      simp only [Meth.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpsk
      exact absurd hpsk.1.2 (by decide)
    | pskDh k g =>
      simp only [Meth.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpsk
      exact absurd hpsk.1.2 (by decide)
  · wp_pures
    wp_untag args with hdh
    · cases ke with
      | psk k =>
        simp only [Meth.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hdh
        exact absurd hdh.1.2 (by decide)
      | dh g =>
        simp only [Meth.termOf, Spec.tag_inj] at hdh
        rcases hdh with ⟨_, rfl⟩
        wp_pures; iexact Hpost
      | pskDh k g =>
        simp only [Meth.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hdh
        exact absurd hdh.1.2 (by decide)
    · wp_pures
      wp_untag args with hpskdh
      · cases ke with
        | psk k =>
          simp only [Meth.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpskdh
          exact absurd hpskdh.1.2 (by decide)
        | dh g =>
          simp only [Meth.termOf, Spec.tag_inj, Term.ofNamespace_inj, ndot_inj] at hpskdh
          exact absurd hpskdh.1.2 (by decide)
        | pskDh k g =>
          simp only [Meth.termOf, Spec.tag_inj] at hpskdh
          rcases hpskdh with ⟨_, rfl⟩
          wp_pures
          wp_list_of_term l with hl
          · simp only [Spec.ofList_inj] at hl; subst hl
            wp_pures
            wp_list_match x1 x2 with hmatch
            · rcases hmatch with ⟨rfl, rfl⟩
              wp_pures; iexact Hpost
            · exact absurd (by rfl) hmatch
          · simp [Spec.toList] at hl
      · cases ke <;> simp [Meth.termOf] at hpsk hdh hpskdh

end MethWPs

section MethProofs
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.Meth_wf]
noncomputable abbrev methWf (ke : Meth) : IProp GF :=
  match ke with
  | .psk k => minted k
  | .dh g => iprop(⌜g.isDh = false⌝ ∧ isPublic g)
  | .pskDh k g => iprop(minted k ∧ ⌜g.isDh = false⌝ ∧ isPublic g)

@[rocq_alias cryptis.examples.tls13.Meth_Persistent_wf]
instance methWf_persistent (ke : Meth) : Persistent (methWf (GF := GF) ke) := by
  cases ke <;> infer_instance

@[rocq_alias cryptis.examples.tls13.Meth_public_encode]
theorem meth_public_encode (N : Namespace) (ke : Meth) :
    Keys.ctx N -∗ methWf ke -∗ isPublic (Meth.termOf (Meth.encode N ke)) := by
  iintro #Hhash #Hke
  cases ke with
  | psk k =>
    simp only [Meth.encode, Meth.termOf]
    iapply (isPublic_tag _ _).mpr
    iapply isPublic_hash_intro $$ Hhash Hke
    inext; iintro !>; ipureintro; trivial
  | dh g =>
    icases Hke with ⟨-, #Hg⟩
    simp only [Meth.encode, Meth.termOf]
    iapply (isPublic_tag _ _).mpr
    iexact Hg
  | pskDh k g =>
    icases Hke with ⟨#Hk, -, #Hg⟩
    simp only [Meth.encode, Meth.termOf]
    iapply (isPublic_tag _ _).mpr
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    isplit
    · iapply isPublic_hash_intro $$ Hhash Hk
      inext; iintro !>; ipureintro; trivial
    · iexact Hg

end MethProofs

end CryptisExamples.TLS13
