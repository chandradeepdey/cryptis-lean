module

public import Cryptis.Core.PreTerm
public import Cryptis.Primitives.MSet
public import Cryptis.Primitives.SMS
public import Cryptis.Primitives.FFun
public import Cryptis.Primitives.Poly
public import Cryptis.Primitives.Frac

/-! HeapLang implementations of the pre-term operations behind `Cryptis.Primitives.Comp`, with
specs saying that each program computes the corresponding function of `Cryptis.Core.PreTerm`.

- Three-way comparison (`HL.cmpTerm`), equality (`HL.eqTerm`), and ordering (`HL.leqTerm`).
- Reading pre-terms as fractions (`HL.toFrac`) and Diffie–Hellman vectors (`HL.toVec`), computing
  with `Cryptis.Primitives.Frac` and `Cryptis.Primitives.FFun`, and writing canonical normal forms
  back as pre-terms (`HL.ofFrac`, `HL.ofVec`).
- Normalized algebraic operations: `HL.mul`, `HL.inv`, `HL.sum`, `HL.opp`, `HL.gmul`, `HL.ginv`,
  and `HL.exp` / `HL.texp`. -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic PreTerm

namespace HL

/-! ## Comparison -/

/-- Encode an `Ordering` as `-1`, `0`, or `1`. -/
@[rocq_alias cryptis.cmp_Z]
def cmpInt : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

/-- Three-way comparison of two integers or two locations. -/
@[rocq_alias cryptis.cmp_lit]
def cmpLit : Val := hl_val%
  λ x y, if x = y then #0 else if x < y then #(-1 : Int) else #1

@[rocq_alias cryptis.cmp_op0]
def cmpOp0 : Val := hl_val%
  λ x y, if fst(x) = fst(y) then &cmpLit (snd(x)) (snd(y)) else &cmpLit (fst(x)) (fst(y))

@[rocq_alias cryptis.cmp_op1]
def cmpOp1 : Val := hl_val%
  λ x y,
    if fst(x) = fst(y) then
      if fst(x) = #Tag.key then &cmpLit (snd(x)) (snd(y)) else #0
    else &cmpLit (fst(x)) (fst(y))

@[rocq_alias cryptis.cmp_op2]
def cmpOp2 : Val := hl_val% λ x y, &cmpLit x y

@[rocq_alias cryptis.cmp_term]
def cmpTerm : Val := hl_val%
  rec cmp x y :=
    let tx := fst(x);
    let ty := fst(y);
    if tx = ty then
      let a := snd(x);
      let b := snd(y);
      if tx = #Tag.op0 then &cmpOp0 a b
      else if tx = #Tag.op1 then
        let r := &cmpOp1 (fst(a)) (fst(b));
        if r = #0 then cmp (snd(a)) (snd(b)) else r
      else
        let r := &cmpOp2 (fst(fst(a))) (fst(fst(b)));
        if r = #0 then
          let r := cmp (snd(fst(a))) (snd(fst(b)));
          if r = #0 then cmp (snd(a)) (snd(b)) else r
        else r
    else &cmpLit tx ty

@[rocq_alias cryptis.eq_term]
def eqTerm : Val := hl_val% λ x y, &cmpTerm x y = #0

@[rocq_alias cryptis.leq_term]
def leqTerm : Val := hl_val% λ x y, ~(&cmpTerm x y = #1)

/-! ## Exponents and group elements -/

@[rocq_alias cryptis.eq_frac]
def eqFrac : Val := hl_val% λ f g, &fracEq &eqTerm f g

@[rocq_alias cryptis.add_frac]
def addFrac : Val := hl_val% λ f g, &fracAdd &eqTerm &leqTerm f g

@[rocq_alias cryptis.mul_frac]
def mulFrac : Val := hl_val% λ f g, &fracMul &eqTerm &leqTerm f g

@[rocq_alias cryptis.inv_frac]
def invFrac : Val := hl_val% λ f, &fracInv &eqTerm &leqTerm f

@[rocq_alias cryptis.is_one_frac]
def isOneFrac : Val := hl_val% λ f, &fracEq &eqTerm f &fracOne

@[rocq_alias cryptis.hl_mk1]
def hlMk1 (o : TermOp1) : Val := hl_val% λ t, (#Tag.op1, (&(encode o), t))

@[rocq_alias cryptis.hl_mk2]
def hlMk2 (o : TermOp2) : Val := hl_val% λ t1 t2, (#Tag.op2, ((&(encode o), t1), t2))

@[rocq_alias cryptis.hl_to_frac]
def hlToFrac : Val := hl_val%
  rec go pt :=
    let a := snd(pt);
    if fst(pt) = #Tag.op0 then
      if fst(a) = #Tag.zero then &fracZero
      else if fst(a) = #Tag.one then &fracOne
      else &fracVar pt
    else if fst(pt) = #Tag.op1 then
      if fst(fst(a)) = #Tag.opp then &fracOpp (go (snd(a)))
      else if fst(fst(a)) = #Tag.inv then &invFrac (go (snd(a)))
      else &fracVar pt
    else
      if fst(fst(a)) = #Tag.add then &addFrac (go (snd(fst(a)))) (go (snd(a)))
      else if fst(fst(a)) = #Tag.mul then &mulFrac (go (snd(fst(a)))) (go (snd(a)))
      else &fracVar pt

@[rocq_alias cryptis.hl_dh_add]
def hlDhAdd : Val := hl_val%
  λ m1 m2, &ffunMerge &eqTerm &leqTerm &eqFrac &addFrac &fracZero &fracZero m1 m2

@[rocq_alias cryptis.hl_dh_opp]
def hlDhOpp : Val := hl_val% λ m, &ffunMap &eqFrac &fracOpp &fracZero m

@[rocq_alias cryptis.hl_dh_scale]
def hlDhScale : Val := hl_val%
  λ r m, &ffunMap &eqFrac (λ f, &mulFrac f r) &fracZero m

@[rocq_alias cryptis.hl_to_vec]
def hlToVec : Val := hl_val%
  rec go pt :=
    let a := snd(pt);
    if (if fst(pt) = #Tag.op0 then fst(a) = #Tag.gone else #false) then
      &ffunEmpty
    else if (if fst(pt) = #Tag.op1 then fst(fst(a)) = #Tag.ginv else #false) then
      &hlDhOpp (go (snd(a)))
    else if (if fst(pt) = #Tag.op2 then fst(fst(a)) = #Tag.gmul else #false) then
      &hlDhAdd (go (snd(fst(a)))) (go (snd(a)))
    else if (if fst(pt) = #Tag.op2 then fst(fst(a)) = #Tag.exp else #false) then
      &hlDhScale (&hlToFrac (snd(a))) (go (snd(fst(a))))
    else &ffunSingleton &eqFrac &fracZero pt &fracOne

@[rocq_alias cryptis.hl_fold_tree_ne]
def hlFoldTreeNe : Val := hl_val%
  rec go op t l :=
    match l with
    | none() => t
    | some(p) => op t (go op (fst(p)) (snd(p)))

@[rocq_alias cryptis.hl_fold_tree]
def hlFoldTree : Val := hl_val%
  λ op unit l,
    match l with
    | none() => unit
    | some(p) => &hlFoldTreeNe op (fst(p)) (snd(p))

@[rocq_alias cryptis.hl_one]
def hlOne : Val := hl_val((#Tag.op0, (#Tag.one, #())))

@[rocq_alias cryptis.hl_zero]
def hlZero : Val := hl_val((#Tag.op0, (#Tag.zero, #())))

@[rocq_alias cryptis.hl_gone]
def hlGone : Val := hl_val((#Tag.op0, (#Tag.gone, #())))

@[rocq_alias cryptis.hl_encode_mono]
def hlEncodeMono : Val := hl_val% λ M, &hlFoldTree &(hlMk2 .mul) &hlOne M

@[rocq_alias cryptis.hl_encode_sum]
def hlEncodeSum : Val := hl_val%
  λ Ms, &hlFoldTree &(hlMk2 .add) &hlZero (&mapList &hlEncodeMono Ms)

@[rocq_alias cryptis.hl_is_nil]
def hlIsNil : Val := hl_val%
  λ l, match l with | none() => #true | some(_) => #false

@[rocq_alias cryptis.hl_encode_poly]
def hlEncodePoly : Val := hl_val%
  λ p,
    if &hlIsNil (snd(p)) then &hlEncodeSum (fst(p))
    else if &hlIsNil (fst(p)) then &(hlMk1 .opp) (&hlEncodeSum (snd(p)))
    else &(hlMk2 .add) (&hlEncodeSum (fst(p))) (&(hlMk1 .opp) (&hlEncodeSum (snd(p))))

@[rocq_alias cryptis.hl_of_frac]
def hlOfFrac : Val := hl_val%
  λ r,
    if &polyEq &eqTerm (snd(r)) &polyOne then &hlEncodePoly (fst(r))
    else &(hlMk2 .mul) (&hlEncodePoly (fst(r))) (&(hlMk1 .inv) (&hlEncodePoly (snd(r))))

@[rocq_alias cryptis.hl_mk_exp]
def hlMkExp : Val := hl_val%
  λ b r, if &isOneFrac r then b else &(hlMk2 .exp) b (&hlOfFrac r)

@[rocq_alias cryptis.hl_of_vec]
def hlOfVec : Val := hl_val%
  λ m, &hlFoldTree &(hlMk2 .gmul) &hlGone (&mapList (λ e, &hlMkExp (fst(e)) (snd(e))) m)

@[rocq_alias cryptis.hl_mul]
def hlMul : Val := hl_val% λ t1 t2, &hlOfFrac (&mulFrac (&hlToFrac t1) (&hlToFrac t2))

@[rocq_alias cryptis.hl_inv]
def hlInv : Val := hl_val% λ t, &hlOfFrac (&invFrac (&hlToFrac t))

@[rocq_alias cryptis.hl_sum]
def hlSum : Val := hl_val% λ t1 t2, &hlOfFrac (&addFrac (&hlToFrac t1) (&hlToFrac t2))

@[rocq_alias cryptis.hl_opp]
def hlOpp : Val := hl_val% λ t, &hlOfFrac (&fracOpp (&hlToFrac t))

@[rocq_alias cryptis.hl_gmul]
def hlGmul : Val := hl_val% λ t1 t2, &hlOfVec (&hlDhAdd (&hlToVec t1) (&hlToVec t2))

@[rocq_alias cryptis.hl_ginv]
def hlGinv : Val := hl_val% λ t, &hlOfVec (&hlDhOpp (&hlToVec t))

@[rocq_alias cryptis.hl_exp]
def hlExp : Val := hl_val% λ b e, &hlOfVec (&hlDhScale (&hlToFrac e) (&hlToVec b))

@[rocq_alias cryptis.texp]
def texp : Val := hl_val% λ base exp, &hlExp base exp

/-! ## Specifications -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset}
local bi (IProp GF)

private theorem val_int_beq (a b : Int) :
    (Val.lit (.int a) == Val.lit (.int b)) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

local macro "tag_pures" : tactic =>
  `(tactic| (
    twp_pures
    repeat (
      simp only [val_int_beq, beq_self_eq_true]
      norm_num
      twp_pures)))

section ComparisonProofs

private theorem twp_cmpLit_int (n₁ n₂ : Int) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt (compare n₁ n₂))) ⊢ WP hl(&cmpLit #n₁ #n₂) @ s; E [{ Ψ }] := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hcmp : compare n₁ n₂ = .lt := compare_lt_iff_lt.mpr hlt
    have hne : (Val.lit (.int n₁) == Val.lit (.int n₂)) = false := by simp; omega
    rw [hcmp]; simp only [cmpInt]
    iintro H; twp_rec; twp_pures
    simp only [hne]; twp_pures
    simp only [decide_eq_true hlt]; twp_pures; iexact H
  · have hcmp : compare n₁ n₁ = .eq := Std.ReflCmp.compare_self
    rw [hcmp]; simp only [cmpInt]
    iintro H; twp_rec; twp_pures
    simp only [beq_self_eq_true]; twp_pures; iexact H
  · have hcmp : compare n₁ n₂ = .gt := compare_gt_iff_gt.mpr hgt
    have hne : (Val.lit (.int n₁) == Val.lit (.int n₂)) = false := by simp; omega
    have hnot : ¬ (n₁ < n₂) := by omega
    rw [hcmp]; simp only [cmpInt]
    iintro H; twp_rec; twp_pures
    simp only [hne]; twp_pures
    simp only [decide_eq_false hnot]; twp_pures; iexact H

private theorem twp_cmpLit_loc (l₁ l₂ : Loc) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt (compare l₁ l₂))) ⊢ WP hl(&cmpLit #l₁ #l₂) @ s; E [{ Ψ }] := by
  obtain ⟨z₁⟩ := l₁
  obtain ⟨z₂⟩ := l₂
  rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
  · have hcmp : compare (Loc.mk z₁) (Loc.mk z₂) = .lt := compare_lt_iff_lt.mpr hlt
    have hne : (Val.lit (.loc ⟨z₁⟩) == Val.lit (.loc ⟨z₂⟩)) = false := by
      simp [beq_eq_false_iff_ne]; omega
    rw [hcmp]; simp only [cmpInt]
    iintro H; twp_rec; twp_pures
    simp only [hne]; twp_pures
    rw [show decide (Loc.mk z₁ < Loc.mk z₂) = true from decide_eq_true hlt]
    twp_pures; iexact H
  · have hcmp : compare (Loc.mk z₁) (Loc.mk z₁) = .eq := Std.ReflCmp.compare_self
    rw [hcmp]; simp only [cmpInt]
    iintro H; twp_rec; twp_pures
    simp only [beq_self_eq_true]; twp_pures; iexact H
  · have hcmp : compare (Loc.mk z₁) (Loc.mk z₂) = .gt := compare_gt_iff_gt.mpr hgt
    have hne : (Val.lit (.loc ⟨z₁⟩) == Val.lit (.loc ⟨z₂⟩)) = false := by
      simp [beq_eq_false_iff_ne]; omega
    have hnot : ¬ (Loc.mk z₁ < Loc.mk z₂) := by
      show ¬ (z₁ < z₂); omega
    rw [hcmp]; simp only [cmpInt]
    iintro H; twp_rec; twp_pures
    simp only [hne]; twp_pures
    rw [show decide (Loc.mk z₁ < Loc.mk z₂) = false from decide_eq_false hnot]
    twp_pures; iexact H

private theorem twp_cmpLit_unit (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt .eq)) ⊢ WP hl(&cmpLit #() #()) @ s; E [{ Ψ }] := by
  simp only [cmpInt]
  iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures; iexact H

private theorem twp_cmpOp0 (o₁ o₂ : TermOp0) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt (compare o₁ o₂))) ⊢
      WP hl(&cmpOp0 &(encode o₁) &(encode o₂)) @ s; E [{ Ψ }] := by
  have hcmp : compare o₁ o₂ =
      match o₁, o₂ with
      | .int n₁, .int n₂ => compare n₁ n₂
      | .nonce a₁, .nonce a₂ => compare a₁.loc a₂.loc
      | .zero, .zero | .one, .one | .gone, .gone => .eq
      | _, _ =>
        compare (match o₁ with | .int _ => (0 : Int) | .nonce _ => 1 | .zero => 2 | .one => 3 | .gone => 4)
                (match o₂ with | .int _ => (0 : Int) | .nonce _ => 1 | .zero => 2 | .one => 3 | .gone => 4) := by
    match o₁, o₂ with
    | .int n₁, .int n₂ =>
      rcases lt_trichotomy n₁ n₂ with h | rfl | h
      · simp [compare, instOrdTermOp0.ord, compareOfLessAndEq, h]
      · simp [compare, instOrdTermOp0.ord, compareOfLessAndEq]
      · simp [compare, instOrdTermOp0.ord, compareOfLessAndEq, not_lt_of_gt h, ne_of_gt h]
    | .nonce ⟨⟨z₁⟩⟩, .nonce ⟨⟨z₂⟩⟩ =>
      rcases lt_trichotomy z₁ z₂ with h | rfl | h
      · simp [compare, instOrdTermOp0.ord, compareOfLessAndEq, h]
      · simp [compare, instOrdTermOp0.ord, compareOfLessAndEq]
      · simp [compare, instOrdTermOp0.ord, compareOfLessAndEq, not_lt_of_gt h, ne_of_gt h]
    | .zero, .zero | .one, .one | .gone, .gone => rfl
    | .int _, .nonce _ | .int _, .zero | .int _, .one | .int _, .gone
    | .nonce _, .int _ | .nonce _, .zero | .nonce _, .one | .nonce _, .gone
    | .zero, .int _ | .zero, .nonce _ | .zero, .one | .zero, .gone
    | .one, .int _ | .one, .nonce _ | .one, .zero | .one, .gone
    | .gone, .int _ | .gone, .nonce _ | .gone, .zero | .gone, .one => rfl
  rw [hcmp]
  cases o₁ <;> cases o₂ <;>
    (dsimp only [encode];
     iintro H; twp_rec; tag_pures;
     first
     | (twp_apply twp_cmpLit_int; iexact H)
     | (twp_apply twp_cmpLit_loc; iexact H)
     | (twp_apply twp_cmpLit_unit; iexact H))

private theorem twp_cmpOp1 (o₁ o₂ : TermOp1) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt (compare o₁ o₂))) ⊢
      WP hl(&cmpOp1 &(encode o₁) &(encode o₂)) @ s; E [{ Ψ }] := by
  have hcmp : compare o₁ o₂ =
      match o₁, o₂ with
      | .key k₁, .key k₂ => compare k₁.toInt k₂.toInt
      | _, _ =>
        compare (match o₁ with | .key _ => (0 : Int) | .hash => 1 | .opp => 2 | .inv => 3 | .ginv => 4)
                (match o₂ with | .key _ => (0 : Int) | .hash => 1 | .opp => 2 | .inv => 3 | .ginv => 4) := by
    cases o₁ <;> cases o₂ <;> first | rfl | (rename_i k₁ k₂; cases k₁ <;> cases k₂ <;> rfl)
  rw [hcmp]
  cases o₁ <;> cases o₂ <;>
    (dsimp only [encode];
     iintro H; twp_rec; tag_pures;
     first
     | (twp_apply twp_cmpLit_int; iexact H)
     | (simp only [cmpInt]; iexact H))

private theorem twp_cmpOp2 (o₁ o₂ : TermOp2) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt (compare o₁ o₂))) ⊢
      WP hl(&cmpOp2 &(encode o₁) &(encode o₂)) @ s; E [{ Ψ }] := by
  have hcmp : compare o₁ o₂ = compare o₁.toInt o₂.toInt := by
    cases o₁ <;> cases o₂ <;> rfl
  rw [hcmp]
  dsimp only [encode]
  iintro H; twp_rec; tag_pures
  twp_apply twp_cmpLit_int; iexact H

@[rocq_alias cryptis.twp_cmp_term]
theorem twp_cmpTerm (x y : PreTerm) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(cmpInt (compare x y))) ⊢
      WP hl(&cmpTerm &(encode x) &(encode y)) @ s; E [{ Ψ }] := by
  induction x generalizing y Ψ with
  | op0 o₁ =>
    cases y with
    | op0 o₂ =>
      rw [show compare (PreTerm.op0 o₁) (PreTerm.op0 o₂) = compare o₁ o₂ from rfl, encode_op0, encode_op0]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpOp0; iexact H
    | op1 o₂ t₂ =>
      rw [encode_op0, encode_op1, show compare (PreTerm.op0 o₁) (PreTerm.op1 o₂ t₂) = compare (0 : Int) 1 from rfl]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpLit_int; iexact H
    | op2 o₂ a₂ b₂ =>
      rw [encode_op0, encode_op2, show compare (PreTerm.op0 o₁) (PreTerm.op2 o₂ a₂ b₂) = compare (0 : Int) 2 from rfl]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpLit_int; iexact H
  | op1 o₁ t₁ ih =>
    cases y with
    | op0 o₂ =>
      rw [encode_op1, encode_op0, show compare (PreTerm.op1 o₁ t₁) (PreTerm.op0 o₂) = compare (1 : Int) 0 from rfl]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpLit_int; iexact H
    | op1 o₂ t₂ =>
      have hcmp : compare (PreTerm.op1 o₁ t₁) (PreTerm.op1 o₂ t₂) =
          (compare o₁ o₂).then (compare t₁ t₂) := rfl
      rw [hcmp, encode_op1, encode_op1]
      cases hc : compare o₁ o₂ with
      | lt =>
        simp only [Ordering.then, cmpInt]
        iintro H; twp_rec; tag_pures
        twp_apply twp_cmpOp1; rw [hc]; simp only [cmpInt]; tag_pures; iexact H
      | eq =>
        simp only [Ordering.then]
        iintro H; twp_rec; tag_pures
        twp_apply twp_cmpOp1; rw [hc]; simp only [cmpInt]; tag_pures
        twp_apply ih; dsimp only [cmpInt]; iexact H
      | gt =>
        simp only [Ordering.then, cmpInt]
        iintro H; twp_rec; tag_pures
        twp_apply twp_cmpOp1; rw [hc]; simp only [cmpInt]; tag_pures; iexact H
    | op2 o₂ a₂ b₂ =>
      rw [encode_op1, encode_op2, show compare (PreTerm.op1 o₁ t₁) (PreTerm.op2 o₂ a₂ b₂) = compare (1 : Int) 2 from rfl]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpLit_int; iexact H
  | op2 o₁ a₁ b₁ iha ihb =>
    cases y with
    | op0 o₂ =>
      rw [encode_op2, encode_op0, show compare (PreTerm.op2 o₁ a₁ b₁) (PreTerm.op0 o₂) = compare (2 : Int) 0 from rfl]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpLit_int; iexact H
    | op1 o₂ t₂ =>
      rw [encode_op2, encode_op1, show compare (PreTerm.op2 o₁ a₁ b₁) (PreTerm.op1 o₂ t₂) = compare (2 : Int) 1 from rfl]
      iintro H; twp_rec; tag_pures
      twp_apply twp_cmpLit_int; iexact H
    | op2 o₂ a₂ b₂ =>
      have hcmp : compare (PreTerm.op2 o₁ a₁ b₁) (PreTerm.op2 o₂ a₂ b₂) =
          (compare o₁ o₂).then ((compare a₁ a₂).then (compare b₁ b₂)) := rfl
      rw [hcmp, encode_op2, encode_op2]
      cases hc : compare o₁ o₂ with
      | lt =>
        simp only [Ordering.then, cmpInt]
        iintro H; twp_rec; tag_pures
        twp_apply twp_cmpOp2; rw [hc]; simp only [cmpInt]; tag_pures; iexact H
      | eq =>
        simp only [Ordering.then]
        cases hca : compare a₁ a₂ with
        | lt =>
          simp only [cmpInt]
          iintro H; twp_rec; tag_pures
          twp_apply twp_cmpOp2; rw [hc]; simp only [cmpInt]; tag_pures
          twp_apply iha; rw [hca]; simp only [cmpInt]; tag_pures; iexact H
        | eq =>
          iintro H; twp_rec; tag_pures
          twp_apply twp_cmpOp2; rw [hc]; simp only [cmpInt]; tag_pures
          twp_apply iha; rw [hca]; simp only [cmpInt]; tag_pures
          twp_apply ihb; dsimp only [cmpInt]; iexact H
        | gt =>
          simp only [cmpInt]
          iintro H; twp_rec; tag_pures
          twp_apply twp_cmpOp2; rw [hc]; simp only [cmpInt]; tag_pures
          twp_apply iha; rw [hca]; simp only [cmpInt]; tag_pures; iexact H
      | gt =>
        simp only [Ordering.then, cmpInt]
        iintro H; twp_rec; tag_pures
        twp_apply twp_cmpOp2; rw [hc]; simp only [cmpInt]; tag_pures; iexact H

@[rocq_alias cryptis.twp_eq_pre_term]
theorem twp_eqPreTerm (x y : PreTerm) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqTerm &(encode x) &(encode y)) @ s; E [{ Ψ }] := by
  have heq : (Val.lit (.int (cmpInt (compare x y))) == Val.lit (.int 0)) = decide (x = y) := by
    cases hc : compare x y with
    | lt =>
      have hne : x ≠ y := fun h => by subst h; simp [Std.ReflCmp.compare_self] at hc
      simp [cmpInt, hne]
    | eq =>
      have hxy : x = y := Std.LawfulEqCmp.eq_of_compare hc
      simp [cmpInt, hxy]
    | gt =>
      have hne : x ≠ y := fun h => by subst h; simp [Std.ReflCmp.compare_self] at hc
      simp [cmpInt, hne]
  iintro H; twp_rec; twp_pures
  twp_apply twp_cmpTerm; twp_pures
  rw [heq]; iexact H

@[rocq_alias cryptis.twp_leq_pre_term]
theorem twp_leqPreTerm (x y : PreTerm) (Ψ : Val → IProp GF) :
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&leqTerm &(encode x) &(encode y)) @ s; E [{ Ψ }] := by
  have hle : (Val.lit (.int (cmpInt (compare x y))) == Val.lit (.int 1)) = !(compare x y).isLE := by
    cases compare x y <;> rfl
  iintro H; twp_rec; twp_pures
  twp_apply twp_cmpTerm; twp_pures
  rw [hle]; simp only [Bool.not_not]; iexact H

end ComparisonProofs

section AlgebraProofs

private theorem twp_eqFrac (f g : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (f = g))) ⊢ WP hl(&eqFrac &(encode f) &(encode g)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_fracEq eqTerm twp_eqPreTerm
  iexact H

private theorem twp_addFrac (f g : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (f + g)) ⊢ WP hl(&addFrac &(encode f) &(encode g)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_fracAdd eqTerm leqTerm twp_eqPreTerm twp_leqPreTerm
  iexact H

private theorem twp_mulFrac (f g : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (f * g)) ⊢ WP hl(&mulFrac &(encode f) &(encode g)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_fracMul eqTerm leqTerm twp_eqPreTerm twp_leqPreTerm
  iexact H

private theorem twp_invFrac (f : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode f⁻¹) ⊢ WP hl(&invFrac &(encode f)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec
  twp_apply twp_fracInv eqTerm leqTerm twp_eqPreTerm twp_leqPreTerm
  iexact H

private theorem twp_isOneFrac (f : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (f = 1))) ⊢ WP hl(&isOneFrac &(encode f)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec
  rw [← encode_frac_one (T := PreTerm)]
  twp_apply twp_fracEq eqTerm twp_eqPreTerm
  iexact H

private theorem twp_hlMk1 (o : TermOp1) (t : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.op1 o t)) ⊢ WP hl(&(hlMk1 o) &(encode t)) @ s; E [{ Ψ }] := by
  rw [encode_op1]; iintro H; twp_rec; twp_pures; iexact H

private theorem twp_hlMk2 (o : TermOp2) (t₁ t₂ : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.op2 o t₁ t₂)) ⊢
      WP hl(&(hlMk2 o) &(encode t₁) &(encode t₂)) @ s; E [{ Ψ }] := by
  rw [encode_op2]; iintro H; twp_rec; twp_pures; iexact H

@[rocq_alias cryptis.twp_hl_to_frac]
theorem twp_hlToFrac (pt : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.toFrac pt)) ⊢ WP hl(&hlToFrac &(encode pt)) @ s; E [{ Ψ }] := by
  induction pt generalizing Ψ with
  | op0 o =>
    cases o with
    | zero =>
      simp only [PreTerm.toFrac]; rw [encode_op0, show encode TermOp0.zero = hl_val((#Tag.zero, #())) from rfl]
      iintro H; twp_rec; tag_pures; rw [← encode_frac_zero (T := PreTerm)]; iexact H
    | one =>
      simp only [PreTerm.toFrac]; rw [encode_op0, show encode TermOp0.one = hl_val((#Tag.one, #())) from rfl]
      iintro H; twp_rec; tag_pures; rw [← encode_frac_one (T := PreTerm)]; iexact H
    | int n =>
      simp only [PreTerm.toFrac]; rw [encode_op0, show encode (TermOp0.int n) = hl_val((#Tag.int, #n)) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op0, (#Tag.int, #n))) = encode (PreTerm.op0 (.int n)) from rfl]
      twp_apply twp_fracVar; iexact H
    | nonce a =>
      simp only [PreTerm.toFrac]; rw [encode_op0, show encode (TermOp0.nonce a) = hl_val((#Tag.nonce, #a.loc)) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op0, (#Tag.nonce, #a.loc))) = encode (PreTerm.op0 (.nonce a)) from rfl]
      twp_apply twp_fracVar; iexact H
    | gone =>
      simp only [PreTerm.toFrac]; rw [encode_op0, show encode TermOp0.gone = hl_val((#Tag.gone, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op0, (#Tag.gone, #()))) = encode (PreTerm.op0 .gone) from rfl]
      twp_apply twp_fracVar; iexact H
  | op1 o t ih =>
    cases o with
    | opp =>
      simp only [PreTerm.toFrac]; rw [encode_op1, show encode TermOp1.opp = hl_val((#Tag.opp, #())) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih; twp_apply twp_fracOpp; iexact H
    | inv =>
      simp only [PreTerm.toFrac]; rw [encode_op1, show encode TermOp1.inv = hl_val((#Tag.inv, #())) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih; twp_apply twp_invFrac; iexact H
    | key kt =>
      simp only [PreTerm.toFrac]; rw [encode_op1, show encode (TermOp1.key kt) = hl_val((#Tag.key, &(encode kt))) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op1, ((#Tag.key, &(encode kt)), &(encode t)))) = encode (PreTerm.op1 (.key kt) t) from rfl]
      twp_apply twp_fracVar; iexact H
    | hash =>
      simp only [PreTerm.toFrac]; rw [encode_op1, show encode TermOp1.hash = hl_val((#Tag.hash, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op1, ((#Tag.hash, #()), &(encode t)))) = encode (PreTerm.op1 .hash t) from rfl]
      twp_apply twp_fracVar; iexact H
    | ginv =>
      simp only [PreTerm.toFrac]; rw [encode_op1, show encode TermOp1.ginv = hl_val((#Tag.ginv, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op1, ((#Tag.ginv, #()), &(encode t)))) = encode (PreTerm.op1 .ginv t) from rfl]
      twp_apply twp_fracVar; iexact H
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o with
    | add =>
      simp only [PreTerm.toFrac]; rw [encode_op2, show encode TermOp2.add = hl_val(#Tag.add) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih₂; twp_pures; twp_apply ih₁; twp_apply twp_addFrac; iexact H
    | mul =>
      simp only [PreTerm.toFrac]; rw [encode_op2, show encode TermOp2.mul = hl_val(#Tag.mul) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih₂; twp_pures; twp_apply ih₁; twp_apply twp_mulFrac; iexact H
    | pair =>
      simp only [PreTerm.toFrac]; rw [encode_op2, show encode TermOp2.pair = hl_val(#Tag.pair) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op2, ((#Tag.pair, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .pair t₁ t₂) from rfl]
      twp_apply twp_fracVar; iexact H
    | sealed =>
      simp only [PreTerm.toFrac]; rw [encode_op2, show encode TermOp2.sealed = hl_val(#Tag.sealed) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op2, ((#Tag.sealed, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .sealed t₁ t₂) from rfl]
      twp_apply twp_fracVar; iexact H
    | gmul =>
      simp only [PreTerm.toFrac]; rw [encode_op2, show encode TermOp2.gmul = hl_val(#Tag.gmul) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op2, ((#Tag.gmul, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .gmul t₁ t₂) from rfl]
      twp_apply twp_fracVar; iexact H
    | exp =>
      simp only [PreTerm.toFrac]; rw [encode_op2, show encode TermOp2.exp = hl_val(#Tag.exp) from rfl]
      iintro H; twp_rec; tag_pures
      rw [show hl_val((#Tag.op2, ((#Tag.exp, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .exp t₁ t₂) from rfl]
      twp_apply twp_fracVar; iexact H

private theorem twp_hlDhAdd (m₁ m₂ : Vec PreTerm PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (m₁ + m₂)) ⊢ WP hl(&hlDhAdd &(encode m₁) &(encode m₂)) @ s; E [{ Ψ }] := by
  have hadd : m₁ + m₂ = Finsupp.zipWith (· + ·) (add_zero 0) m₁ m₂ := by
    ext k; simp [Finsupp.zipWith_apply]
  rw [hadd]
  iintro H; twp_rec; twp_pures
  rw [← encode_frac_zero (T := PreTerm)]
  twp_apply twp_ffunMerge eqTerm leqTerm twp_eqPreTerm twp_leqPreTerm eqFrac twp_eqFrac
    (· + ·) (add_zero 0) addFrac twp_addFrac
  iexact H

private theorem twp_hlDhOpp (m : Vec PreTerm PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (-m)) ⊢ WP hl(&hlDhOpp &(encode m)) @ s; E [{ Ψ }] := by
  have hneg : -m = m.mapRange (- ·) neg_zero := by
    ext k; simp [Finsupp.mapRange_apply]
  rw [hneg]
  iintro H; twp_rec
  rw [← encode_frac_zero (T := PreTerm)]
  twp_apply twp_ffunMap eqFrac twp_eqFrac (- ·) neg_zero fracOpp twp_fracOpp
  iexact H

private theorem twp_hlDhScale (r : Frac PreTerm) (m : Vec PreTerm PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (SMul.smul r m)) ⊢
      WP hl(&hlDhScale &(encode r) &(encode m)) @ s; E [{ Ψ }] := by
  have hsmul : SMul.smul r m = m.mapRange (· * r) (zero_mul r) := by
    ext k
    change (r • m) k = (m.mapRange (· * r) (zero_mul r)) k
    simp [Finsupp.smul_apply, Finsupp.mapRange_apply, mul_comm]
  rw [hsmul]
  iintro H; twp_rec; twp_pures
  rw [← encode_frac_zero (T := PreTerm)]
  twp_apply twp_ffunMap eqFrac twp_eqFrac (· * r) (zero_mul r) _ (fun f Φ => by
    iintro HΦ; twp_pures; twp_apply twp_mulFrac; iexact HΦ)
  iexact H

@[rocq_alias cryptis.twp_hl_to_vec]
theorem twp_hlToVec (pt : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.toVec pt)) ⊢ WP hl(&hlToVec &(encode pt)) @ s; E [{ Ψ }] := by
  induction pt generalizing Ψ with
  | op0 o =>
    cases o with
    | gone =>
      simp only [PreTerm.toVec]; rw [encode_op0, show encode TermOp0.gone = hl_val((#Tag.gone, #())) from rfl]
      iintro H; twp_rec; tag_pures; rw [← ffunEmpty_eq (T := PreTerm) (S := Frac PreTerm)]; iexact H
    | int n =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op0, show encode (TermOp0.int n) = hl_val((#Tag.int, #n)) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op0, (#Tag.int, #n))) = encode (PreTerm.op0 (.int n)) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | nonce a =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op0, show encode (TermOp0.nonce a) = hl_val((#Tag.nonce, #a.loc)) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op0, (#Tag.nonce, #a.loc))) = encode (PreTerm.op0 (.nonce a)) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | zero =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op0, show encode TermOp0.zero = hl_val((#Tag.zero, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op0, (#Tag.zero, #()))) = encode (PreTerm.op0 .zero) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | one =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op0, show encode TermOp0.one = hl_val((#Tag.one, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op0, (#Tag.one, #()))) = encode (PreTerm.op0 .one) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
  | op1 o t ih =>
    cases o with
    | ginv =>
      simp only [PreTerm.toVec]; rw [encode_op1, show encode TermOp1.ginv = hl_val((#Tag.ginv, #())) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih; twp_apply twp_hlDhOpp; iexact H
    | key kt =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op1, show encode (TermOp1.key kt) = hl_val((#Tag.key, &(encode kt))) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op1, ((#Tag.key, &(encode kt)), &(encode t)))) = encode (PreTerm.op1 (.key kt) t) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | hash =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op1, show encode TermOp1.hash = hl_val((#Tag.hash, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op1, ((#Tag.hash, #()), &(encode t)))) = encode (PreTerm.op1 .hash t) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | opp =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op1, show encode TermOp1.opp = hl_val((#Tag.opp, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op1, ((#Tag.opp, #()), &(encode t)))) = encode (PreTerm.op1 .opp t) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | inv =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op1, show encode TermOp1.inv = hl_val((#Tag.inv, #())) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op1, ((#Tag.inv, #()), &(encode t)))) = encode (PreTerm.op1 .inv t) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o with
    | gmul =>
      simp only [PreTerm.toVec]; rw [encode_op2, show encode TermOp2.gmul = hl_val(#Tag.gmul) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih₂; twp_pures; twp_apply ih₁; twp_apply twp_hlDhAdd; iexact H
    | exp =>
      simp only [PreTerm.toVec]; rw [encode_op2, show encode TermOp2.exp = hl_val(#Tag.exp) from rfl]
      iintro H; twp_rec; tag_pures; twp_apply ih₁; twp_pures; twp_apply twp_hlToFrac; twp_apply twp_hlDhScale; iexact H
    | pair =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op2, show encode TermOp2.pair = hl_val(#Tag.pair) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op2, ((#Tag.pair, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .pair t₁ t₂) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | sealed =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op2, show encode TermOp2.sealed = hl_val(#Tag.sealed) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op2, ((#Tag.sealed, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .sealed t₁ t₂) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | add =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op2, show encode TermOp2.add = hl_val(#Tag.add) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op2, ((#Tag.add, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .add t₁ t₂) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H
    | mul =>
      simp only [PreTerm.toVec, Vec.basis]; rw [encode_op2, show encode TermOp2.mul = hl_val(#Tag.mul) from rfl]
      iintro H; twp_rec; tag_pures
      rw [← encode_frac_zero (T := PreTerm), ← encode_frac_one (T := PreTerm),
          show hl_val((#Tag.op2, ((#Tag.mul, &(encode t₁)), &(encode t₂)))) = encode (PreTerm.op2 .mul t₁ t₂) from rfl]
      twp_apply twp_ffunSingleton eqFrac twp_eqFrac; iexact H

private theorem twp_hlFoldTreeNe {A : Type _} [Encode A] (op : A → A → A) (opv : Val)
    (hopv : ∀ (a b : A) (Ψ : Val → IProp GF),
      Ψ (encode (op a b)) ⊢ WP hl(&opv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (t : A) (l : List A) (Ψ : Val → IProp GF) :
    Ψ (encode (foldTreeNe op t l)) ⊢
      WP hl(&hlFoldTreeNe &opv &(encode t) &(encode l)) @ s; E [{ Ψ }] := by
  induction l generalizing t Ψ with
  | nil =>
    simp only [foldTreeNe, encode_nil]
    iintro H; twp_rec; twp_pures; iexact H
  | cons x l ih =>
    simp only [foldTreeNe, encode_cons]
    iintro H; twp_rec; twp_pures
    twp_apply ih
    twp_apply hopv
    iexact H

private theorem twp_hlFoldTree {A : Type _} [Encode A] (op : A → A → A) (opv : Val)
    (hopv : ∀ (a b : A) (Ψ : Val → IProp GF),
      Ψ (encode (op a b)) ⊢ WP hl(&opv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (unit : A) (l : List A) (Ψ : Val → IProp GF) :
    Ψ (encode (foldTree op unit l)) ⊢
      WP hl(&hlFoldTree &opv &(encode unit) &(encode l)) @ s; E [{ Ψ }] := by
  cases l with
  | nil =>
    simp only [foldTree, encode_nil]
    iintro H; twp_rec; twp_pures; iexact H
  | cons x l =>
    simp only [foldTree, encode_cons]
    iintro H; twp_rec; twp_pures
    twp_apply twp_hlFoldTreeNe op opv hopv
    iexact H

@[rocq_alias cryptis.hl_oneE]
theorem hlOne_eq : hlOne = encode (PreTerm.op0 .one) := rfl

@[rocq_alias cryptis.hl_zeroE]
theorem hlZero_eq : hlZero = encode (PreTerm.op0 .zero) := rfl

@[rocq_alias cryptis.hl_goneE]
theorem hlGone_eq : hlGone = encode (PreTerm.op0 .gone) := rfl

private theorem twp_hlEncodeMono (m : Multiset PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (MSet.eval (.op2 .mul) (.op0 .one) id m)) ⊢
      WP hl(&hlEncodeMono &(encode m)) @ s; E [{ Ψ }] := by
  rw [MSet.eval, List.map_id, MSet.encode_eq]
  iintro H; twp_rec; rw [hlOne_eq]
  twp_apply twp_hlFoldTree (.op2 .mul) (hlMk2 .mul) (twp_hlMk2 .mul) (.op0 .one)
  iexact H

private theorem twp_hlEncodeSum (ms : Multiset (Multiset PreTerm)) (Ψ : Val → IProp GF) :
    Ψ (encode (MSet.eval (.op2 .add) (.op0 .zero)
        (MSet.eval (.op2 .mul) (.op0 .one) id) ms)) ⊢
      WP hl(&hlEncodeSum &(encode ms)) @ s; E [{ Ψ }] := by
  rw [MSet.eval, MSet.encode_eq]
  iintro H; twp_rec; rw [hlZero_eq]
  twp_apply twp_mapList (MSet.eval (.op2 .mul) (.op0 .one) id) hlEncodeMono _
    (fun m _ => triple_of_twp (twp_hlEncodeMono m)) $$ [//] with -
  twp_apply twp_hlFoldTree (.op2 .add) (hlMk2 .add) (twp_hlMk2 .add) (.op0 .zero)
  iexact H

private theorem twp_hlIsNil {A : Type _} [Encode A] (l : List A) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (l = []))) ⊢ WP hl(&hlIsNil &(encode l)) @ s; E [{ Ψ }] := by
  cases l with
  | nil => simp only [encode_nil, _root_.decide_true]; iintro H; twp_rec; twp_pures; iexact H
  | cons x l => simp only [encode_cons, List.cons_ne_nil, _root_.decide_false]; iintro H; twp_rec; twp_pures; iexact H

@[rocq_alias cryptis.twp_hl_encode_poly]
theorem twp_hlEncodePoly (p : Poly PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.encodePoly p)) ⊢ WP hl(&hlEncodePoly &(encode p)) @ s; E [{ Ψ }] := by
  rw [PreTerm.encodePoly, Poly.eval, SMS.eval, Poly.encode_eq p, Poly.encode_sms_eq, encode_pair]
  cases hneg : MSet.toSortedList (Poly.toSMS p).negPart with
  | nil =>
    dsimp only
    iintro H; twp_rec; twp_pures
    rw [MSet.encode_eq (Poly.toSMS p).negPart, hneg]
    twp_apply twp_hlIsNil
    simp only [_root_.decide_true]; twp_pures
    twp_apply twp_hlEncodeSum; iexact H
  | cons x xs =>
    cases hpos : MSet.toSortedList (Poly.toSMS p).posPart with
    | nil =>
      dsimp only
      iintro H; twp_rec; twp_pures
      rw [MSet.encode_eq (Poly.toSMS p).negPart, hneg]
      twp_apply twp_hlIsNil
      simp only [List.cons_ne_nil, _root_.decide_false]; twp_pures
      rw [MSet.encode_eq (Poly.toSMS p).posPart, hpos]
      twp_apply twp_hlIsNil
      simp only [_root_.decide_true]; twp_pures
      rw [← hneg, ← MSet.encode_eq]
      twp_apply twp_hlEncodeSum
      twp_apply twp_hlMk1 .opp; iexact H
    | cons y ys =>
      dsimp only
      iintro H; twp_rec; twp_pures
      rw [MSet.encode_eq (Poly.toSMS p).negPart, hneg]
      twp_apply twp_hlIsNil
      simp only [List.cons_ne_nil, _root_.decide_false]; twp_pures
      rw [MSet.encode_eq (Poly.toSMS p).posPart, hpos]
      twp_apply twp_hlIsNil
      simp only [List.cons_ne_nil, _root_.decide_false]; twp_pures
      rw [← hneg, ← hpos, ← MSet.encode_eq, ← MSet.encode_eq]
      twp_apply twp_hlEncodeSum
      twp_apply twp_hlMk1 .opp; twp_pures
      twp_apply twp_hlEncodeSum
      twp_apply twp_hlMk2 .add; iexact H

@[rocq_alias cryptis.twp_hl_of_frac]
theorem twp_hlOfFrac (r : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofFrac r)) ⊢ WP hl(&hlOfFrac &(encode r)) @ s; E [{ Ψ }] := by
  rw [PreTerm.ofFrac, Frac.eval, Frac.encode_eq r, encode_pair]
  by_cases hden : Frac.den r = 1
  · simp only [hden, ite_true]
    rw [← PreTerm.encodePoly]
    iintro H; twp_rec; twp_pures
    rw [← encode_poly_one (T := PreTerm)]
    twp_apply twp_polyEq eqTerm twp_eqPreTerm
    simp only [_root_.decide_true]; twp_pures
    twp_apply twp_hlEncodePoly; iexact H
  · simp only [hden, ite_false]
    rw [← PreTerm.encodePoly, ← PreTerm.encodePoly]
    iintro H; twp_rec; twp_pures
    rw [← encode_poly_one (T := PreTerm)]
    twp_apply twp_polyEq eqTerm twp_eqPreTerm
    simp only [hden, _root_.decide_false]; twp_pures
    twp_apply twp_hlEncodePoly
    twp_apply twp_hlMk1 .inv; twp_pures
    twp_apply twp_hlEncodePoly
    twp_apply twp_hlMk2 .mul; iexact H

private theorem twp_hlMkExp (b : PreTerm) (r : Frac PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (if r = 1 then b else PreTerm.op2 .exp b (PreTerm.ofFrac r))) ⊢
      WP hl(&hlMkExp &(encode b) &(encode r)) @ s; E [{ Ψ }] := by
  by_cases h : r = 1
  · simp only [h, ite_true]
    iintro H; twp_rec; twp_pures
    twp_apply twp_isOneFrac
    simp only [_root_.decide_true]; twp_pures; iexact H
  · simp only [h, ite_false]
    iintro H; twp_rec; twp_pures
    twp_apply twp_isOneFrac
    simp only [h, _root_.decide_false]; twp_pures
    twp_apply twp_hlOfFrac
    twp_apply twp_hlMk2 .exp; iexact H

@[rocq_alias cryptis.twp_hl_of_vec]
theorem twp_hlOfVec (m : Vec PreTerm PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofVec m)) ⊢ WP hl(&hlOfVec &(encode m)) @ s; E [{ Ψ }] := by
  have hmap :
      PreTerm.ofVec m =
      foldTree (.op2 .gmul) (.op0 .gone)
        (List.map (fun kv : PreTerm × Frac PreTerm =>
          if kv.2 = 1 then kv.1 else PreTerm.op2 .exp kv.1 (PreTerm.ofFrac kv.2))
          (FFun.toSortedList m)) := by
    rw [PreTerm.ofVec, Vec.eval, FFun.eval]
    refine congrArg (foldTree (PreTerm.op2 .gmul) (PreTerm.op0 .gone)) ?_
    refine List.map_congr_left fun ⟨b, r⟩ _ => ?_
    by_cases h : r = 1 <;> simp [h]
  rw [hmap, FFun.encode_eq]
  let f : Val := hl_val% λ e, &hlMkExp (fst(e)) (snd(e))
  have hf : ∀ (kv : PreTerm × Frac PreTerm) (Φ : Val → IProp GF),
      Φ (encode (if kv.2 = 1 then kv.1 else PreTerm.op2 .exp kv.1 (PreTerm.ofFrac kv.2))) ⊢
        WP hl(&f &(encode kv)) @ s; E [{ Φ }] := by
    rintro ⟨b, r⟩ Φ
    iintro HΦ; rw [encode_pair]; twp_rec; twp_pures
    twp_apply twp_hlMkExp; iexact HΦ
  iintro H; twp_rec; twp_pures; rw [hlGone_eq]
  twp_apply twp_mapList
    (fun (kv : PreTerm × Frac PreTerm) => if kv.2 = 1 then kv.1 else PreTerm.op2 .exp kv.1 (PreTerm.ofFrac kv.2))
    f (FFun.toSortedList m) (fun kv _ => triple_of_twp (hf kv)) $$ [//] with -
  twp_apply twp_hlFoldTree (.op2 .gmul) (hlMk2 .gmul) (twp_hlMk2 .gmul) (.op0 .gone)
  iexact H

@[rocq_alias cryptis.twp_hl_mul]
theorem twp_hlMul (t₁ t₂ : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofFrac (PreTerm.toFrac t₁ * PreTerm.toFrac t₂))) ⊢
      WP hl(&hlMul &(encode t₁) &(encode t₂)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_hlToFrac; twp_apply twp_hlToFrac
  twp_apply twp_mulFrac; twp_apply twp_hlOfFrac; iexact H

@[rocq_alias cryptis.twp_hl_inv]
theorem twp_hlInv (t : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofFrac (PreTerm.toFrac t)⁻¹)) ⊢
      WP hl(&hlInv &(encode t)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec
  twp_apply twp_hlToFrac; twp_apply twp_invFrac; twp_apply twp_hlOfFrac; iexact H

@[rocq_alias cryptis.twp_hl_sum]
theorem twp_hlSum (t₁ t₂ : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofFrac (PreTerm.toFrac t₁ + PreTerm.toFrac t₂))) ⊢
      WP hl(&hlSum &(encode t₁) &(encode t₂)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_hlToFrac; twp_apply twp_hlToFrac
  twp_apply twp_addFrac; twp_apply twp_hlOfFrac; iexact H

@[rocq_alias cryptis.twp_hl_opp]
theorem twp_hlOpp (t : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofFrac (-PreTerm.toFrac t))) ⊢
      WP hl(&hlOpp &(encode t)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec
  twp_apply twp_hlToFrac; twp_apply twp_fracOpp; twp_apply twp_hlOfFrac; iexact H

@[rocq_alias cryptis.twp_hl_gmul]
theorem twp_hlGmul (t₁ t₂ : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofVec (PreTerm.toVec t₁ + PreTerm.toVec t₂))) ⊢
      WP hl(&hlGmul &(encode t₁) &(encode t₂)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_hlToVec; twp_apply twp_hlToVec
  twp_apply twp_hlDhAdd; twp_apply twp_hlOfVec; iexact H

@[rocq_alias cryptis.twp_hl_ginv]
theorem twp_hlGinv (t : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofVec (-PreTerm.toVec t))) ⊢
      WP hl(&hlGinv &(encode t)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec
  twp_apply twp_hlToVec; twp_apply twp_hlDhOpp; twp_apply twp_hlOfVec; iexact H

@[rocq_alias cryptis.twp_hl_exp]
theorem twp_hlExp (b e : PreTerm) (Ψ : Val → IProp GF) :
    Ψ (encode (PreTerm.ofVec (SMul.smul (PreTerm.toFrac e) (PreTerm.toVec b)))) ⊢
      WP hl(&hlExp &(encode b) &(encode e)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  twp_apply twp_hlToVec; twp_apply twp_hlToFrac
  twp_apply twp_hlDhScale; twp_apply twp_hlOfVec; iexact H

end AlgebraProofs

end HL

end Cryptis
