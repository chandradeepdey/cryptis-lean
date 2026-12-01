module

public import Cryptis.Lib.List
public import Cryptis.Lib.MSet

/-! HeapLang implementations of multiset operations on sorted lists, parameterized by closures for
the element operations: an equality test `eq` and an order `le`.

A multiset is encoded as its sorted list (`MSet.toSortedList`). `HL.msetEq` and `HL.msetLe` compare
multisets themselves so that multisets can serve as elements of other structures, such as the
monomials of `Cryptis.Primitives.Poly`. -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic

namespace HL

/-! ## Programs -/

@[rocq_alias cryptis.mset_of_list]
def msetOfList : Val := hl_val% λ le l, &insertionSort le l

@[rocq_alias cryptis.mset_disj_union]
def msetDisjUnion : Val := hl_val% λ le X Y, &insertionSort le (&appendLists X Y)

@[rocq_alias cryptis.mset_difference]
def msetDifference : Val := hl_val%
  λ eq X Y, &foldrList (λ y acc, &remList eq y acc) X Y

@[rocq_alias cryptis.mset_elem_of]
def msetElemOf : Val := hl_val% λ eq x X, &memList eq x X

@[rocq_alias cryptis.mset_count]
def msetCount : Val := hl_val%
  λ eq x X, &foldrList (λ y n, if eq x y then n + #1 else n) #0 X

@[rocq_alias cryptis.mset_eq]
def msetEq : Val := hl_val% λ eq X Y, &eqList eq X Y

@[rocq_alias cryptis.mset_le]
def msetLe : Val := hl_val% λ eq le X Y, &leqList eq le X Y

@[rocq_alias cryptis.mset_size]
def msetSize : Val := hl_val% λ X, &foldrList (λ _ n, n + #1) #0 X

@[rocq_alias cryptis.mset_grlex_lt]
def msetGrlexLt : Val := hl_val%
  λ eq le X Y,
    let sX := &msetSize X;
    let sY := &msetSize Y;
    if sX < sY then #true
    else if sX = sY then
      if &msetEq eq X Y then #false else &msetLe eq le X Y
    else #false

@[rocq_alias cryptis.mset_grlex_min]
def msetGrlexMin : Val := hl_val%
  λ eq le Xs,
    &foldrList
      (λ X acc,
        (match acc with
         | none() => some(X)
         | some(Y) => if &msetGrlexLt eq le Y X then some(Y) else some(X)))
      (none()) Xs

/-! ## Specifications -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset} {T : Type _} [Encode T]
local bi (IProp GF)

section OrdProofs

variable [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] [DecidableEq T]
variable (eqv lev : Val)
  (heqv : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlev : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lev &(encode x) &(encode y)) @ s; E [{ Ψ }])

omit [Encode T] [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] in
private theorem pairwise_erase {r : T → T → Prop} {l : List T} (h : l.Pairwise r) (x : T) :
    (l.erase x).Pairwise r :=
  h.sublist List.erase_sublist

omit [Encode T] in
private theorem toSortedList_sub (X Y : Multiset T) :
    MSet.toSortedList (X - Y) = (MSet.toSortedList Y).foldr (fun y acc => acc.erase y) (MSet.toSortedList X) := by
  have hsub : ∀ (l₁ l₂ : List T),
      ((l₂.foldr (fun y acc => acc.erase y) l₁ : List T) : Multiset T) =
      (l₁ : Multiset T) - (l₂ : Multiset T) := by
    intro l₁ l₂
    induction l₂ generalizing l₁ with
    | nil => simp
    | cons y l₂ ih =>
      simp only [List.foldr_cons]
      rw [← Multiset.coe_erase, ih]
      exact Multiset.ext.mpr fun z => by
        by_cases h : z = y
        · subst h
          simp only [Multiset.count_erase_self, Multiset.count_sub, Multiset.coe_count,
            List.count_cons_self]
          omega
        · simp only [Multiset.count_erase_of_ne h, Multiset.count_sub, Multiset.coe_count,
            List.count_cons_of_ne (Ne.symm h)]
  have hsort : ∀ (l₁ l₂ : List T), l₁.Pairwise MSet.ordLE →
      (l₂.foldr (fun y acc => acc.erase y) l₁).Pairwise MSet.ordLE := by
    intro l₁ l₂ h₁
    induction l₂ with
    | nil => exact h₁
    | cons y l₂ ih => exact pairwise_erase ih y
  have h1 := hsub (MSet.toSortedList X) (MSet.toSortedList Y)
  rw [MSet.coe_toSortedList, MSet.coe_toSortedList] at h1
  rw [← h1]
  exact MSet.toSortedList_of_pairwise (hsort _ _ (MSet.pairwise_toSortedList X))

omit [Encode T] [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] in
private theorem foldr_count (x : T) (l : List T) :
    l.foldr (fun y (n : Int) => if x = y then n + 1 else n) 0 = (l.count x : Int) := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldr_cons, ih, List.count_cons, beq_iff_eq]
    by_cases h : x = y <;> simp [h, eq_comm]

omit [DecidableEq T] in
include hlev in
@[rocq_alias cryptis.twp_mset_of_list]
theorem twp_msetOfList (l : List T) (Ψ : Val → IProp GF) :
    Ψ (encode (l : Multiset T)) ⊢ WP hl(&msetOfList &lev &(encode l)) @ s; E [{ Ψ }] := by
  rw [MSet.encode_eq, MSet.toSortedList_eq_mergeSort]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_insertionSort List.leOrd List.leOrd_trans List.leOrd_total List.leOrd_antisymm
    lev l (fun x y => triple_of_twp (hlev x y)) $$ [//] with -
  iexact H

omit [DecidableEq T] in
include hlev in
@[rocq_alias cryptis.twp_mset_disj_union]
theorem twp_msetDisjUnion (X Y : Multiset T) (Ψ : Val → IProp GF) :
    Ψ (encode (X + Y)) ⊢ WP hl(&msetDisjUnion &lev &(encode X) &(encode Y)) @ s; E [{ Ψ }] := by
  have heq : X + Y = ((MSet.toSortedList X ++ MSet.toSortedList Y : List T) : Multiset T) := by
    rw [← Multiset.coe_add, MSet.coe_toSortedList, MSet.coe_toSortedList]
  rw [heq, MSet.encode_eq (s := _), MSet.toSortedList_eq_mergeSort]
  rw [MSet.encode_eq X, MSet.encode_eq Y]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_appendLists
  twp_apply twp_insertionSort List.leOrd List.leOrd_trans List.leOrd_total List.leOrd_antisymm
    lev _ (fun x y => triple_of_twp (hlev x y)) $$ [//] with -
  iexact H

include heqv in
@[rocq_alias cryptis.twp_mset_difference]
theorem twp_msetDifference (X Y : Multiset T) (Ψ : Val → IProp GF) :
    Ψ (encode (X - Y)) ⊢ WP hl(&msetDifference &eqv &(encode X) &(encode Y)) @ s; E [{ Ψ }] := by
  have hf (y : T) (l : List T) :
      [{ True }] hl(v(λ y acc, &remList &eqv y acc) &(encode y) &(encode l)) @ s; E
        [{ RET encode (l.erase y); True }] := by
    iintro %Φ - HΦ
    twp_pures
    twp_apply twp_remList eqv y l (fun a b => triple_of_twp (heqv a b)) $$ [//] with -
    iapply HΦ $$ [//]
  rw [MSet.encode_eq (X - Y), toSortedList_sub, MSet.encode_eq X, MSet.encode_eq Y]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_foldrList (fun (y : T) (acc : List T) => acc.erase y) _
    (MSet.toSortedList Y) (MSet.toSortedList X) hf $$ [//] with -
  iexact H

include heqv in
@[rocq_alias cryptis.twp_mset_elem_of]
theorem twp_msetElemOf (x : T) (X : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (x ∈ X))) ⊢ WP hl(&msetElemOf &eqv &(encode x) &(encode X)) @ s; E [{ Ψ }] := by
  have hmem : decide (x ∈ X) = decide (x ∈ MSet.toSortedList X) := by
    simp [MSet.mem_toSortedList]
  rw [hmem, MSet.encode_eq X]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_memList eqv x (MSet.toSortedList X) (fun a b => triple_of_twp (heqv a b)) $$ [//] with -
  iexact H

include heqv in
@[rocq_alias cryptis.twp_mset_count]
theorem twp_msetCount (x : T) (X : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(X.count x : Int)) ⊢ WP hl(&msetCount &eqv &(encode x) &(encode X)) @ s; E [{ Ψ }] := by
  have hf (y : T) (n : Int) :
      [{ True }] hl(v(λ y n, if &eqv &(encode x) y then n + #1 else n) &(encode y) &(encode n)) @ s; E
        [{ RET encode (if x = y then n + 1 else n); True }] := by
    iintro %Φ - HΦ
    twp_pures
    twp_apply heqv
    by_cases h : x = y <;> simp only [h, decide_true, decide_false, ite_true, ite_false] <;>
      twp_pures <;> iapply HΦ $$ [//]
  rw [MSet.encode_eq X, ← MSet.count_toSortedList, ← foldr_count]
  iintro H
  twp_rec; twp_pures
  rw [show hl_val(#(0 : Int)) = encode (0 : Int) from rfl]
  twp_apply twp_foldrList (fun (y : T) (n : Int) => if x = y then n + 1 else n) _
    (MSet.toSortedList X) (0 : Int) hf $$ [//] with -
  iexact H

include heqv in
@[rocq_alias cryptis.twp_mset_eq]
theorem twp_msetEq (X Y : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (X = Y))) ⊢ WP hl(&msetEq &eqv &(encode X) &(encode Y)) @ s; E [{ Ψ }] := by
  have heq : decide (X = Y) = decide (MSet.toSortedList X = MSet.toSortedList Y) :=
    decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => MSet.toSortedList_injective h⟩
  rw [heq, MSet.encode_eq X, MSet.encode_eq Y]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_eqList eqv (MSet.toSortedList X) (MSet.toSortedList Y) _ (fun a _ b => heqv a b)
  iexact H

omit [DecidableEq T] in
@[rocq_alias cryptis.twp_mset_size]
theorem twp_msetSize (X : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(X.card : Int)) ⊢ WP hl(&msetSize &(encode X)) @ s; E [{ Ψ }] := by
  have hfold (l : List T) : l.foldr (fun (_ : T) (n : Int) => n + 1) 0 = (l.length : Int) := by
    induction l with
    | nil => simp
    | cons _ l ih => simp [ih]
  have hf (y : T) (n : Int) :
      [{ True }] hl(v(λ _ n, n + #1) &(encode y) &(encode n)) @ s; E
        [{ RET encode (n + 1); True }] := by
    iintro %Φ - HΦ; twp_pures; iapply HΦ $$ [//]
  rw [MSet.encode_eq X, ← MSet.length_toSortedList, ← hfold]
  iintro H
  twp_rec; twp_pures
  rw [show hl_val(#(0 : Int)) = encode (0 : Int) from rfl]
  twp_apply twp_foldrList (fun (_ : T) (n : Int) => n + 1) _ (MSet.toSortedList X) (0 : Int) hf
    $$ [//] with -
  iexact H

end OrdProofs

section LinearOrderProofs

variable [LinearOrder T]
variable (eqv lev : Val)
  (heqv : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlev : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lev &(encode x) &(encode y)) @ s; E [{ Ψ }])
include heqv hlev

@[rocq_alias cryptis.twp_mset_le]
theorem twp_msetLe (X Y : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#((compare X Y).isLE)) ⊢ WP hl(&msetLe &eqv &lev &(encode X) &(encode Y)) @ s; E [{ Ψ }] := by
  rw [MSet.encode_eq X, MSet.encode_eq Y]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_leqList eqv lev (MSet.toSortedList X) (MSet.toSortedList Y)
    (fun a b => triple_of_twp (heqv a b)) (fun a _ b => triple_of_twp (hlev a b)) $$ [//] with -
  rw [show (compare (MSet.toSortedList X) (MSet.toSortedList Y)).isLE = (compare X Y).isLE from rfl]
  iexact H

@[rocq_alias cryptis.twp_mset_grlex_lt]
theorem twp_msetGrlexLt (X Y : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (MSet.grlexLt X Y))) ⊢
      WP hl(&msetGrlexLt &eqv &lev &(encode X) &(encode Y)) @ s; E [{ Ψ }] := by
  iintro H
  twp_rec; twp_pures
  twp_apply twp_msetSize; twp_pures
  twp_apply twp_msetSize; twp_pures
  by_cases hlt : X.card < Y.card
  · have hltZ : ((X.card : Int) < (Y.card : Int)) := Int.ofNat_lt.mpr hlt
    have hgr : MSet.grlexLt X Y := .inl hlt
    simp only [hltZ, decide_true, hgr]
    twp_pures; iexact H
  · have hltZ : ¬ ((X.card : Int) < (Y.card : Int)) := fun h => hlt (Int.ofNat_lt.mp h)
    simp only [hltZ, decide_false]
    twp_pures
    by_cases heqCard : X.card = Y.card
    · have heqZ : ((X.card : Int) = (Y.card : Int)) := congrArg Int.ofNat heqCard
      simp only [heqZ, beq_self_eq_true]
      twp_pures
      twp_apply twp_msetEq eqv heqv
      by_cases hXY : X = Y
      · subst hXY
        have hgr : ¬ MSet.grlexLt X X := MSet.grlexLt_irrefl X
        simp only [decide_true, hgr, decide_false]
        twp_pures; iexact H
      · simp only [hXY, decide_false]
        twp_pures
        twp_apply twp_msetLe eqv lev heqv hlev
        have hcmp : (compare X Y).isLE = decide (MSet.grlexLt X Y) := by
          cases hc : compare X Y with
          | lt =>
            have : MSet.grlexLt X Y := .inr ⟨heqCard, hc⟩
            simp [this]
          | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare hc) hXY
          | gt =>
            have : ¬ MSet.grlexLt X Y := by
              rintro (h | ⟨_, h⟩)
              · exact hlt h
              · simp [MSet.lexLt, hc] at h
            simp [this]
        rw [hcmp]; iexact H
    · have hneZ : (Val.lit (.int (X.card : Int)) == Val.lit (.int (Y.card : Int))) = false := by
        simp; omega
      simp only [hneZ]
      have hgr : ¬ MSet.grlexLt X Y := by
        rintro (h | ⟨h, _⟩) <;> contradiction
      simp only [hgr, decide_false]
      twp_pures; iexact H

private def grlexMinStep (X : Multiset T) (acc : Option (Multiset T)) : Option (Multiset T) :=
  match acc with
  | none => some X
  | some Y => if MSet.grlexLt Y X then some Y else some X

@[rocq_alias cryptis.twp_mset_grlex_min]
theorem twp_msetGrlexMin (Xs : List (Multiset T)) (Ψ : Val → IProp GF) :
    Ψ (encode (MSet.grlexMin Xs)) ⊢
      WP hl(&msetGrlexMin &eqv &lev &(encode Xs)) @ s; E [{ Ψ }] := by
  have hfold : Xs.foldr grlexMinStep none = MSet.grlexMin Xs := by
    induction Xs with
    | nil => rfl
    | cons X Xs ih =>
      simp only [List.foldr_cons, ih, MSet.grlexMin, grlexMinStep]
      cases MSet.grlexMin Xs with
      | none => rfl
      | some Y => dsimp; split_ifs <;> rfl
  have hf (X : Multiset T) (acc : Option (Multiset T)) :
      [{ True }] hl(v(λ X acc,
        (match acc with
         | none() => some(X)
         | some(Y) => if &msetGrlexLt &eqv &lev Y X then some(Y) else some(X)))
        &(encode X) &(encode acc)) @ s; E
        [{ RET encode (grlexMinStep X acc); True }] := by
    cases acc with
    | none =>
      iintro %Φ - HΦ
      simp only [grlexMinStep, encode_none, encode_some]
      twp_pures; iapply HΦ $$ [//]
    | some Y =>
      iintro %Φ - HΦ
      simp only [grlexMinStep, encode_some]
      twp_pures
      twp_apply twp_msetGrlexLt eqv lev heqv hlev
      by_cases h : MSet.grlexLt Y X <;>
        simp only [h, decide_true, decide_false, ite_true, ite_false, encode_some] <;>
        twp_pures <;> iapply HΦ $$ [//]
  rw [← hfold]
  iintro H
  twp_rec; twp_pures
  rw [show hl_val(none()) = encode (none : Option (Multiset T)) from rfl]
  twp_apply twp_foldrList grlexMinStep _ Xs none hf $$ [//] with -
  iexact H

end LinearOrderProofs

end HL

end Cryptis
