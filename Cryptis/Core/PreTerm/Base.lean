module

public import Iris.HeapLang.Syntax
public import Cryptis.Lib.Ord

/-! Pre-terms: the raw syntax of Cryptis messages.

A pre-term is a tree of operators with one constructor per arity (`op0`, `op1`, `op2`): every
operation, free or algebraic, is a tag of `TermOp0`, `TermOp1`, or `TermOp2`. Normal forms are
computed outside the type (`Cryptis.Core.PreTerm.Normalize`).

Every type here is ordered lexicographically: first by constructor, then by fields from left to
right. Normal forms use this order to sort variables, monomials, and Diffie–Hellman bases. -/

@[expose] public section
namespace Cryptis

open Iris.HeapLang

/-- A nonce: a fresh value, represented by the heap location allocated for it. -/
@[ext, rocq_alias cryptis.nonce]
structure Nonce where
  loc : Loc
deriving DecidableEq, Inhabited, Repr

instance : Ord Nonce := ⟨fun a b => compare a.loc b.loc⟩

instance : Std.TransOrd Nonce where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := (compare : Loc → Loc → Ordering))
  isLE_trans := Std.TransCmp.isLE_trans (cmp := (compare : Loc → Loc → Ordering))

instance : Std.LawfulEqOrd Nonce where
  eq_of_compare h :=
    Nonce.ext (Std.LawfulEqCmp.eq_of_compare (cmp := (compare : Loc → Loc → Ordering)) h)

/-- Nullary operators: integers, nonces, and the algebraic constants `0`, `1`, `1_G`. -/
@[rocq_alias cryptis.term_op0]
inductive TermOp0 where
  | int (n : Int)
  | nonce (a : Nonce)
  | zero
  | one
  | gone
deriving DecidableEq, Inhabited, Repr, Ord

instance : Std.TransOrd TermOp0 where
  eq_swap {a b} := by
    show instOrdTermOp0.ord a b = (instOrdTermOp0.ord b a).swap
    cases a <;> cases b <;> simp only [instOrdTermOp0.ord, Ordering.then_eq] <;>
      first | rfl | exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    show (instOrdTermOp0.ord a b).isLE → (instOrdTermOp0.ord b c).isLE →
      (instOrdTermOp0.ord a c).isLE
    cases a <;> cases b <;> cases c <;> simp only [instOrdTermOp0.ord, Ordering.then_eq] <;>
      first | exact Std.TransCmp.isLE_trans | simp

instance : Std.LawfulEqOrd TermOp0 where
  eq_of_compare {a b} := by
    show instOrdTermOp0.ord a b = .eq → a = b
    cases a <;> cases b <;> simp only [instOrdTermOp0.ord, Ordering.then_eq] <;>
      first | exact congrArg _ ∘ Std.LawfulEqCmp.eq_of_compare | simp

/-- Key types: encryption and decryption keys, signing and verification keys, and symmetric
keys. -/
@[rocq_alias cryptis.key_type]
inductive KeyType where
  | aenc | adec | sign | verify | senc
deriving DecidableEq, Inhabited, Repr, Ord

instance : Std.TransOrd KeyType where
  eq_swap {a b} := by cases a <;> cases b <;> decide
  isLE_trans {a b c} := by cases a <;> cases b <;> cases c <;> decide

instance : Std.LawfulEqOrd KeyType where
  eq_of_compare {a b} := by cases a <;> cases b <;> decide

/-- Unary operators: keys, hashing, additive/multiplicative inverses on exponents, and group
inverse. -/
@[rocq_alias cryptis.term_op1]
inductive TermOp1 where
  | key (kt : KeyType)
  | hash
  | opp
  | inv
  | ginv
deriving DecidableEq, Inhabited, Repr, Ord

instance : Std.TransOrd TermOp1 where
  eq_swap {a b} := by
    show instOrdTermOp1.ord a b = (instOrdTermOp1.ord b a).swap
    cases a <;> cases b <;> simp only [instOrdTermOp1.ord, Ordering.then_eq] <;>
      first | rfl | exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    show (instOrdTermOp1.ord a b).isLE → (instOrdTermOp1.ord b c).isLE →
      (instOrdTermOp1.ord a c).isLE
    cases a <;> cases b <;> cases c <;> simp only [instOrdTermOp1.ord, Ordering.then_eq] <;>
      first | exact Std.TransCmp.isLE_trans | simp

instance : Std.LawfulEqOrd TermOp1 where
  eq_of_compare {a b} := by
    show instOrdTermOp1.ord a b = .eq → a = b
    cases a <;> cases b <;> simp only [instOrdTermOp1.ord, Ordering.then_eq] <;>
      first | exact congrArg _ ∘ Std.LawfulEqCmp.eq_of_compare | simp

/-- Binary operators: pairs, seals, exponent addition/multiplication, group product, and
exponentiation. -/
@[rocq_alias cryptis.term_op2]
inductive TermOp2 where
  | pair | sealed | add | mul | gmul | exp
deriving DecidableEq, Inhabited, Repr, Ord

instance : Std.TransOrd TermOp2 where
  eq_swap {a b} := by cases a <;> cases b <;> decide
  isLE_trans {a b c} := by cases a <;> cases b <;> cases c <;> decide

instance : Std.LawfulEqOrd TermOp2 where
  eq_of_compare {a b} := by cases a <;> cases b <;> decide

/-- Raw Cryptis pre-terms. -/
@[rocq_alias cryptis.PreTerm.pre_term]
inductive PreTerm where
  | op0 (o : TermOp0)
  | op1 (o : TermOp1) (t : PreTerm)
  | op2 (o : TermOp2) (t₁ t₂ : PreTerm)
deriving DecidableEq, Inhabited, Repr

namespace PreTerm

/-- Constructor index, matching the HeapLang tags. -/
@[rocq_alias cryptis.PreTerm.cons_num]
def consNum : PreTerm → Int
  | op0 _ => 0
  | op1 _ _ => 1
  | op2 _ _ _ => 2

/-- Lexicographic comparison on pre-terms: constructor first, then fields left to right. -/
def cmp : PreTerm → PreTerm → Ordering
  | op0 o₁, op0 o₂ => compare o₁ o₂
  | op1 o₁ t₁, op1 o₂ t₂ => (compare o₁ o₂).then (cmp t₁ t₂)
  | op2 o₁ a₁ b₁, op2 o₂ a₂ b₂ => (compare o₁ o₂).then ((cmp a₁ a₂).then (cmp b₁ b₂))
  | a, b => compare a.consNum b.consNum

instance : Ord PreTerm := ⟨cmp⟩

theorem cmp_swap : ∀ a b : PreTerm, cmp a b = (cmp b a).swap
  | op0 o₁, op0 o₂ => Std.OrientedCmp.eq_swap (cmp := compare)
  | op1 o₁ t₁, op1 o₂ t₂ => by
    simp only [cmp, Ordering.swap_then]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := o₁) (b := o₂), cmp_swap t₁ t₂]
  | op2 o₁ a₁ b₁, op2 o₂ a₂ b₂ => by
    simp only [cmp, Ordering.swap_then]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := o₁) (b := o₂), cmp_swap a₁ a₂, cmp_swap b₁ b₂]
  | op0 _, op1 _ _ | op0 _, op2 _ _ _ | op1 _ _, op0 _ | op1 _ _, op2 _ _ _
  | op2 _ _ _, op0 _ | op2 _ _ _, op1 _ _ => rfl

theorem eq_of_cmp_eq : ∀ {a b : PreTerm}, cmp a b = .eq → a = b
  | op0 o₁, op0 o₂, h => congrArg op0 (Std.LawfulEqCmp.eq_of_compare h)
  | op1 o₁ t₁, op1 o₂ t₂, h => by
    simp only [cmp, Ordering.then_eq_eq] at h
    rw [Std.LawfulEqCmp.eq_of_compare h.1, eq_of_cmp_eq h.2]
  | op2 o₁ a₁ b₁, op2 o₂ a₂ b₂, h => by
    simp only [cmp, Ordering.then_eq_eq] at h
    rw [Std.LawfulEqCmp.eq_of_compare h.1, eq_of_cmp_eq h.2.1, eq_of_cmp_eq h.2.2]
  | op0 _, op1 _ _, h | op0 _, op2 _ _ _, h | op1 _ _, op0 _, h | op1 _ _, op2 _ _ _, h
  | op2 _ _ _, op0 _, h | op2 _ _ _, op1 _ _, h => by cases h

theorem cmp_isLE_trans : ∀ {a b c : PreTerm}, (cmp a b).isLE → (cmp b c).isLE → (cmp a c).isLE
  | op0 _, op0 _, op0 _, h₁, h₂ => Std.TransCmp.isLE_trans (cmp := compare) h₁ h₂
  | op1 _ _, op1 _ _, op1 _ _, h₁, h₂ =>
    Ordering.compare_then_isLE_trans cmp_isLE_trans h₁ h₂
  | op2 _ _ _, op2 _ _ _, op2 _ _ _, h₁, h₂ =>
    Ordering.compare_then_isLE_trans
      (Ordering.then_isLE_trans (cmp := cmp) (cmp_swap _ _) eq_of_cmp_eq cmp_isLE_trans cmp_isLE_trans)
      h₁ h₂
  | op0 _, op0 _, op1 _ _, _, _ | op0 _, op0 _, op2 _ _ _, _, _
  | op0 _, op1 _ _, op1 _ _, _, _ | op0 _, op1 _ _, op2 _ _ _, _, _
  | op0 _, op2 _ _ _, op2 _ _ _, _, _ | op1 _ _, op1 _ _, op2 _ _ _, _, _
  | op1 _ _, op2 _ _ _, op2 _ _ _, _, _ => rfl
  | op0 _, op1 _ _, op0 _, h₁, h₂ | op0 _, op2 _ _ _, op0 _, h₁, h₂
  | op0 _, op2 _ _ _, op1 _ _, h₁, h₂ | op1 _ _, op0 _, op0 _, h₁, h₂
  | op1 _ _, op0 _, op1 _ _, h₁, h₂ | op1 _ _, op0 _, op2 _ _ _, h₁, h₂
  | op1 _ _, op2 _ _ _, op0 _, h₁, h₂ | op1 _ _, op2 _ _ _, op1 _ _, h₁, h₂
  | op2 _ _ _, op0 _, op0 _, h₁, h₂ | op2 _ _ _, op0 _, op1 _ _, h₁, h₂
  | op2 _ _ _, op0 _, op2 _ _ _, h₁, h₂ | op2 _ _ _, op1 _ _, op0 _, h₁, h₂
  | op2 _ _ _, op1 _ _, op1 _ _, h₁, h₂ | op2 _ _ _, op1 _ _, op2 _ _ _, h₁, h₂ => by
    simp only [cmp, consNum] at h₁ h₂
    first | exact absurd h₁ (by decide) | exact absurd h₂ (by decide)

instance : Std.TransOrd PreTerm where
  eq_swap := cmp_swap _ _
  isLE_trans := cmp_isLE_trans

instance : Std.LawfulEqOrd PreTerm where
  eq_of_compare := eq_of_cmp_eq

end PreTerm

end Cryptis
