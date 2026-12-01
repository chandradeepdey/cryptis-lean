module

public import Cryptis.Lib.Frac
public import Cryptis.Primitives.Poly

/-! HeapLang implementations of rational-function operations on canonical fractions, parameterized
by closures for variable equality (`eq`) and ordering (`le`).

A fraction is encoded as the pair of its canonical numerator and denominator (`Frac.encode_eq`),
reduced by `HL.polyCancel` in `HL.fracMake`. -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic

namespace HL

/-! ## Programs -/

@[rocq_alias cryptis.frac_zero]
def fracZero : Val := hl_val((&polyZero, &polyOne))

@[rocq_alias cryptis.frac_one]
def fracOne : Val := hl_val((&polyOne, &polyOne))

@[rocq_alias cryptis.frac_var]
def fracVar : Val := hl_val% λ x, (&polyVar x, &polyOne)

@[rocq_alias cryptis.frac_make]
def fracMake : Val := hl_val%
  λ eq le p q,
    if &polyEq eq q &polyZero then &fracZero
    else &polyCancel eq le p q

@[rocq_alias cryptis.frac_opp]
def fracOpp : Val := hl_val% λ f, (&polyOpp (fst(f)), snd(f))

@[rocq_alias cryptis.frac_add]
def fracAdd : Val := hl_val%
  λ eq le f g,
    &fracMake eq le
      (&polyAdd eq le (&polyMul eq le (fst(f)) (snd(g))) (&polyMul eq le (fst(g)) (snd(f))))
      (&polyMul eq le (snd(f)) (snd(g)))

@[rocq_alias cryptis.frac_mul]
def fracMul : Val := hl_val%
  λ eq le f g,
    &fracMake eq le (&polyMul eq le (fst(f)) (fst(g))) (&polyMul eq le (snd(f)) (snd(g)))

@[rocq_alias cryptis.frac_inv]
def fracInv : Val := hl_val%
  λ eq le f, &fracMake eq le (snd(f)) (fst(f))

@[rocq_alias cryptis.frac_eq]
def fracEq : Val := hl_val%
  λ eq f g, &polyEq eq (fst(f)) (fst(g)) && &polyEq eq (snd(f)) (snd(g))

/-! ## Specifications -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset}
local bi (IProp GF)

section Proofs

variable {T : Type _} [Encode T] [LinearOrder T]
variable (eqv lev : Val)
  (heqv : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlev : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lev &(encode x) &(encode y)) @ s; E [{ Ψ }])

@[rocq_alias cryptis.repr_frac_zero]
theorem encode_frac_zero : encode (0 : Frac T) = fracZero := by
  rw [Frac.encode_eq, Frac.num_zero, Frac.den_zero, encode_pair, encode_poly_zero, encode_poly_one]
  rfl

@[rocq_alias cryptis.repr_frac_one]
theorem encode_frac_one : encode (1 : Frac T) = fracOne := by
  rw [Frac.encode_eq, Frac.num_one, Frac.den_one, encode_pair, encode_poly_one]
  rfl

@[rocq_alias cryptis.twp_frac_zero]
theorem twp_fracZero (Ψ : Val → IProp GF) :
    Ψ (encode (0 : Frac T)) ⊢ WP hl(v(&fracZero)) @ s; E [{ Ψ }] := by
  rw [encode_frac_zero]; iintro H; twp_pures; iexact H

@[rocq_alias cryptis.twp_frac_one]
theorem twp_fracOne (Ψ : Val → IProp GF) :
    Ψ (encode (1 : Frac T)) ⊢ WP hl(v(&fracOne)) @ s; E [{ Ψ }] := by
  rw [encode_frac_one]; iintro H; twp_pures; iexact H

@[rocq_alias cryptis.twp_frac_var]
theorem twp_fracVar (x : T) (Ψ : Val → IProp GF) :
    Ψ (encode (Frac.var x)) ⊢ WP hl(&fracVar &(encode x)) @ s; E [{ Ψ }] := by
  rw [Frac.encode_eq, Frac.var, Frac.num_ofPoly, Frac.den_ofPoly, encode_pair, encode_poly_one]
  iintro H; twp_rec
  twp_apply twp_polyVar; twp_pures; iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_frac_make]
theorem twp_fracMake (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (Frac.ofPoly p / Frac.ofPoly q)) ⊢
      WP hl(&fracMake &eqv &lev &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  by_cases hq : q = 0
  · subst hq
    rw [Frac.ofPoly_zero, div_zero, encode_frac_zero]
    iintro H; twp_rec; twp_pures
    rw [← encode_poly_zero (T := T)]
    twp_apply twp_polyEq eqv heqv
    simp only [_root_.decide_true]; twp_pures; iexact H
  · rw [Frac.encode_eq]
    iintro H; twp_rec; twp_pures
    rw [← encode_poly_zero (T := T)]
    twp_apply twp_polyEq eqv heqv
    simp only [hq, _root_.decide_false]; twp_pures
    twp_apply twp_polyCancel eqv lev heqv hlev p q hq
    iexact H

@[rocq_alias cryptis.twp_frac_opp]
theorem twp_fracOpp (f : Frac T) (Ψ : Val → IProp GF) :
    Ψ (encode (-f)) ⊢ WP hl(&fracOpp &(encode f)) @ s; E [{ Ψ }] := by
  rw [Frac.encode_eq (-f), Frac.num_neg, Frac.den_neg, encode_pair, Frac.encode_eq f, encode_pair]
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyOpp; twp_pures; iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_frac_add]
theorem twp_fracAdd (f g : Frac T) (Ψ : Val → IProp GF) :
    Ψ (encode (f + g)) ⊢ WP hl(&fracAdd &eqv &lev &(encode f) &(encode g)) @ s; E [{ Ψ }] := by
  have hadd : f + g = Frac.ofPoly (Frac.num f * Frac.den g + Frac.num g * Frac.den f) /
      Frac.ofPoly (Frac.den f * Frac.den g) := by
    have hdf : Frac.ofPoly (Frac.den f) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr (Frac.den_ne_zero f)
    have hdg : Frac.ofPoly (Frac.den g) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr (Frac.den_ne_zero g)
    conv_lhs => rw [Frac.eq_num_div_den f, Frac.eq_num_div_den g]
    rw [div_add_div _ _ hdf hdg, Frac.ofPoly_add, Frac.ofPoly_mul, Frac.ofPoly_mul, Frac.ofPoly_mul]
    ring
  rw [hadd, Frac.encode_eq f, Frac.encode_eq g, encode_pair, encode_pair]
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyMul eqv lev heqv hlev; twp_pures
  twp_apply twp_polyMul eqv lev heqv hlev; twp_pures
  twp_apply twp_polyMul eqv lev heqv hlev
  twp_apply twp_polyAdd eqv lev heqv hlev
  twp_apply twp_fracMake eqv lev heqv hlev
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_frac_mul]
theorem twp_fracMul (f g : Frac T) (Ψ : Val → IProp GF) :
    Ψ (encode (f * g)) ⊢ WP hl(&fracMul &eqv &lev &(encode f) &(encode g)) @ s; E [{ Ψ }] := by
  have hmul : f * g = Frac.ofPoly (Frac.num f * Frac.num g) /
      Frac.ofPoly (Frac.den f * Frac.den g) := by
    conv_lhs => rw [Frac.eq_num_div_den f, Frac.eq_num_div_den g]
    rw [div_mul_div_comm, Frac.ofPoly_mul, Frac.ofPoly_mul]
  rw [hmul, Frac.encode_eq f, Frac.encode_eq g, encode_pair, encode_pair]
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyMul eqv lev heqv hlev; twp_pures
  twp_apply twp_polyMul eqv lev heqv hlev
  twp_apply twp_fracMake eqv lev heqv hlev
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_frac_inv]
theorem twp_fracInv (f : Frac T) (Ψ : Val → IProp GF) :
    Ψ (encode f⁻¹) ⊢ WP hl(&fracInv &eqv &lev &(encode f)) @ s; E [{ Ψ }] := by
  have hinv : f⁻¹ = Frac.ofPoly (Frac.den f) / Frac.ofPoly (Frac.num f) := by
    conv_lhs => rw [Frac.eq_num_div_den f]
    rw [inv_div]
  rw [hinv, Frac.encode_eq f, encode_pair]
  iintro H; twp_rec; twp_pures
  twp_apply twp_fracMake eqv lev heqv hlev
  iexact H

include heqv in
@[rocq_alias cryptis.twp_frac_eq]
theorem twp_fracEq (f g : Frac T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (f = g))) ⊢ WP hl(&fracEq &eqv &(encode f) &(encode g)) @ s; E [{ Ψ }] := by
  have heq : decide (f = g) = (decide (Frac.num f = Frac.num g) && decide (Frac.den f = Frac.den g)) := by
    by_cases h : f = g
    · subst h; simp
    · simp only [h, decide_false]
      by_cases hn : Frac.num f = Frac.num g
      · by_cases hd : Frac.den f = Frac.den g
        · exfalso; exact h (by rw [Frac.eq_num_div_den f, Frac.eq_num_div_den g, hn, hd])
        · simp [hn, hd]
      · simp [hn]
  rw [heq, Frac.encode_eq f, Frac.encode_eq g, encode_pair, encode_pair]
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyEq eqv heqv
  by_cases hn : Frac.num f = Frac.num g
  · simp only [hn, decide_true, Bool.true_and]; twp_pures
    twp_apply twp_polyEq eqv heqv
    iexact H
  · simp only [hn, decide_false, Bool.false_and]; twp_pures; iexact H

end Proofs

end HL

end Cryptis
