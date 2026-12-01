module

public import Cryptis.Core.Term
public import Cryptis.Primitives.PreTerm

/-! HeapLang programs that compute exponentials, exponent-field operations, and Diffie–Hellman
group operations on terms, with specs saying that they compute the field operations of `Term.E`,
the group operations of `Term.G`, and the action `a • g`. They are wrappers around the pre-term
programs of `Cryptis.Primitives.PreTerm`, since a term is encoded as its pre-term. -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic Term

namespace HL

/-! ## Programs -/

/-- The scalar product of two terms. -/
@[rocq_alias cryptis.tmul]
def tmul : Val := hl_val% λ t1 t2, &hlMul t1 t2

/-- The scalar inverse of a term. -/
@[rocq_alias cryptis.tinv]
def tinv : Val := hl_val% λ t, &hlInv t

/-- The unit of scalar products. -/
@[rocq_alias cryptis.tone]
def tone : Val := hl_val% λ _, &hlOne

/-- The scalar sum of two terms. -/
@[rocq_alias cryptis.tadd]
def tadd : Val := hl_val% λ t1 t2, &hlSum t1 t2

/-- The scalar negation of a term. -/
@[rocq_alias cryptis.topp]
def topp : Val := hl_val% λ t, &hlOpp t

/-- The zero of scalar sums. -/
@[rocq_alias cryptis.tzero]
def tzero : Val := hl_val% λ _, &hlZero

/-- The group product of two terms. -/
@[rocq_alias cryptis.tgmul]
def tgmul : Val := hl_val% λ t1 t2, &hlGmul t1 t2

/-- The group inverse of a term. -/
@[rocq_alias cryptis.tginv]
def tginv : Val := hl_val% λ t, &hlGinv t

/-- The unit of group products. -/
@[rocq_alias cryptis.tgone]
def tgone : Val := hl_val% λ _, &hlGone

/-! ## Specifications -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset}
local bi (IProp GF)

/-- Structural equality decides equality of terms. -/
@[rocq_alias cryptis.twp_eq_term]
theorem twp_eqTerm (t₁ t₂ : Term) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (t₁ = t₂))) ⊢ WP hl(&eqTerm &(encode t₁) &(encode t₂)) @ s; E [{ Ψ }] := by
  simpa only [Term.encode_unfold, Term.unfold_inj] using
    twp_eqPreTerm (s := s) (E := E) t₁.unfold t₂.unfold Ψ

@[rocq_alias cryptis.wp_eq_term]
theorem wp_eqTerm (t₁ t₂ : Term) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (t₁ = t₂))) ⊢ WP hl(&eqTerm &(encode t₁) &(encode t₂)) @ s; E {{ Ψ }} :=
  (twp_eqTerm t₁ t₂ Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_texp]
theorem twp_texp (a : Term.E) (g : Term.G) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(a • g) : Term)) ⊢
      WP hl(&texp &(encode (g : Term)) &(encode (a : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  twp_pures
  rw [← Term.encode_unfold ↑g, ← Term.encode_unfold ↑a]
  twp_apply twp_hlExp
  rw [← PreTerm.exp, ← Term.unfold_exp, Term.encode_unfold, ← G.coe_smul]
  iexact H

@[rocq_alias cryptis.wp_texp]
theorem wp_texp (a : Term.E) (g : Term.G) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(a • g) : Term)) ⊢
      WP hl(&texp &(encode (g : Term)) &(encode (a : Term))) @ s; E {{ Ψ }} :=
  (twp_texp a g Ψ).trans (wand_entails twp.to_wp)

/-- `wp_texp` for terms rather than group elements. -/
theorem wp_texp_exp (g a : Term) (Ψ : Val → IProp GF) :
    Ψ (encode (g.exp a)) ⊢ WP hl(&texp &(encode g) &(encode a)) @ s; E {{ Ψ }} :=
  wp_texp (Term.E.ofTerm a) (G.ofTerm g) Ψ

@[rocq_alias cryptis.twp_tmul]
theorem twp_tmul (a b : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(a * b) : Term)) ⊢
      WP hl(&tmul &(encode (a : Term)) &(encode (b : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  twp_pures
  rw [← Term.encode_unfold ↑a, ← Term.encode_unfold ↑b]
  twp_apply twp_hlMul
  rw [← PreTerm.mul, ← Term.unfold_mul, Term.encode_unfold, ← Term.E.coe_mul]
  iexact H

@[rocq_alias cryptis.wp_tmul]
theorem wp_tmul (a b : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(a * b) : Term)) ⊢
      WP hl(&tmul &(encode (a : Term)) &(encode (b : Term))) @ s; E {{ Ψ }} :=
  (twp_tmul a b Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tinv]
theorem twp_tinv (a : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑a⁻¹ : Term)) ⊢ WP hl(&tinv &(encode (a : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  rw [← Term.encode_unfold ↑a]
  twp_apply twp_hlInv
  rw [← PreTerm.inv, ← Term.unfold_inv, Term.encode_unfold, ← Term.E.coe_inv]
  iexact H

@[rocq_alias cryptis.wp_tinv]
theorem wp_tinv (a : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑a⁻¹ : Term)) ⊢ WP hl(&tinv &(encode (a : Term))) @ s; E {{ Ψ }} :=
  (twp_tinv a Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tone]
theorem twp_tone (Ψ : Val → IProp GF) :
    Ψ (encode (↑(1 : Term.E) : Term)) ⊢ WP hl(&tone #()) @ s; E [{ Ψ }] := by
  have he : hlOne = encode (↑(1 : Term.E) : Term) := by
    rw [← Term.encode_unfold, Term.E.coe_one, Term.unfold_one, PreTerm.ofFrac_one, hlOne_eq]
  iintro H; twp_rec; rw [he]; iexact H

@[rocq_alias cryptis.wp_tone]
theorem wp_tone (Ψ : Val → IProp GF) :
    Ψ (encode (↑(1 : Term.E) : Term)) ⊢ WP hl(&tone #()) @ s; E {{ Ψ }} :=
  (twp_tone Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tadd]
theorem twp_tadd (a b : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(a + b) : Term)) ⊢
      WP hl(&tadd &(encode (a : Term)) &(encode (b : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  twp_pures
  rw [← Term.encode_unfold ↑a, ← Term.encode_unfold ↑b]
  twp_apply twp_hlSum
  rw [← PreTerm.add, ← Term.unfold_add, Term.encode_unfold, ← Term.E.coe_add]
  iexact H

@[rocq_alias cryptis.wp_tadd]
theorem wp_tadd (a b : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(a + b) : Term)) ⊢
      WP hl(&tadd &(encode (a : Term)) &(encode (b : Term))) @ s; E {{ Ψ }} :=
  (twp_tadd a b Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_topp]
theorem twp_topp (a : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(-a) : Term)) ⊢ WP hl(&topp &(encode (a : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  rw [← Term.encode_unfold ↑a]
  twp_apply twp_hlOpp
  rw [← PreTerm.opp, ← Term.unfold_opp, Term.encode_unfold, ← Term.E.coe_neg]
  iexact H

@[rocq_alias cryptis.wp_topp]
theorem wp_topp (a : Term.E) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(-a) : Term)) ⊢ WP hl(&topp &(encode (a : Term))) @ s; E {{ Ψ }} :=
  (twp_topp a Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tzero]
theorem twp_tzero (Ψ : Val → IProp GF) :
    Ψ (encode (↑(0 : Term.E) : Term)) ⊢ WP hl(&tzero #()) @ s; E [{ Ψ }] := by
  have he : hlZero = encode (↑(0 : Term.E) : Term) := by
    rw [← Term.encode_unfold, Term.E.coe_zero, Term.unfold_zero, PreTerm.ofFrac_zero, hlZero_eq]
  iintro H; twp_rec; rw [he]; iexact H

@[rocq_alias cryptis.wp_tzero]
theorem wp_tzero (Ψ : Val → IProp GF) :
    Ψ (encode (↑(0 : Term.E) : Term)) ⊢ WP hl(&tzero #()) @ s; E {{ Ψ }} :=
  (twp_tzero Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tgmul]
theorem twp_tgmul (x y : Term.G) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(x * y) : Term)) ⊢
      WP hl(&tgmul &(encode (x : Term)) &(encode (y : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  twp_pures
  rw [← Term.encode_unfold ↑x, ← Term.encode_unfold ↑y]
  twp_apply twp_hlGmul
  rw [← PreTerm.gmul, ← Term.unfold_gmul, Term.encode_unfold, ← G.coe_mul]
  iexact H

@[rocq_alias cryptis.wp_tgmul]
theorem wp_tgmul (x y : Term.G) (Ψ : Val → IProp GF) :
    Ψ (encode (↑(x * y) : Term)) ⊢
      WP hl(&tgmul &(encode (x : Term)) &(encode (y : Term))) @ s; E {{ Ψ }} :=
  (twp_tgmul x y Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tginv]
theorem twp_tginv (x : Term.G) (Ψ : Val → IProp GF) :
    Ψ (encode (↑x⁻¹ : Term)) ⊢ WP hl(&tginv &(encode (x : Term))) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec
  rw [← Term.encode_unfold ↑x]
  twp_apply twp_hlGinv
  rw [← PreTerm.ginv, ← Term.unfold_ginv, Term.encode_unfold, ← G.coe_inv]
  iexact H

@[rocq_alias cryptis.wp_tginv]
theorem wp_tginv (x : Term.G) (Ψ : Val → IProp GF) :
    Ψ (encode (↑x⁻¹ : Term)) ⊢ WP hl(&tginv &(encode (x : Term))) @ s; E {{ Ψ }} :=
  (twp_tginv x Ψ).trans (wand_entails twp.to_wp)

@[rocq_alias cryptis.twp_tgone]
theorem twp_tgone (Ψ : Val → IProp GF) :
    Ψ (encode (↑(1 : Term.G) : Term)) ⊢ WP hl(&tgone #()) @ s; E [{ Ψ }] := by
  have he : hlGone = encode (↑(1 : Term.G) : Term) := by
    rw [← Term.encode_unfold, G.coe_one, Term.unfold_gone, PreTerm.ofVec_zero, hlGone_eq]
  iintro H; twp_rec; rw [he]; iexact H

@[rocq_alias cryptis.wp_tgone]
theorem wp_tgone (Ψ : Val → IProp GF) :
    Ψ (encode (↑(1 : Term.G) : Term)) ⊢ WP hl(&tgone #()) @ s; E {{ Ψ }} :=
  (twp_tgone Ψ).trans (wand_entails twp.to_wp)

end HL

end Cryptis
