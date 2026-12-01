module

public import Mathlib.Data.List.Perm.Basic
public import Iris.Init

/-! Folding lists without inserting a unit.

`foldTree op u l` combines the elements of `l` with `op`, nested to the right, and returns `u`
only for the empty list, so a one-element list folds to its element on the nose. It is the fold
behind the evaluation functions of the free structures (`Multiset`, `SMS`, `Poly`, `Frac`,
`Finsupp`, `Vec`), which send a generator to its image on the nose.

Up to an equivalence relation `R` for which `op` is a commutative monoid operation with unit `u`,
`foldTree` agrees with `List.foldr`, turns list append into `op`, and is invariant under
permutations. -/

@[expose] public section

namespace Cryptis

section FoldTree

variable {α : Type _}

/-- Right-nested fold of a non-empty list `x :: l`. -/
@[rocq_alias cryptis.fold_tree_ne]
def foldTreeNe (op : α → α → α) : α → List α → α
  | x, [] => x
  | x, y :: l => op x (foldTreeNe op y l)

/-- Right-nested fold of a list, returning `u` only on `[]`. -/
@[rocq_alias cryptis.fold_tree]
def foldTree (op : α → α → α) (u : α) : List α → α
  | [] => u
  | x :: l => foldTreeNe op x l

@[simp, rocq_alias cryptis.fold_tree_nil]
theorem foldTree_nil (op : α → α → α) (u : α) : foldTree op u [] = u := rfl

@[simp, rocq_alias cryptis.fold_tree_singleton]
theorem foldTree_singleton (op : α → α → α) (u x : α) : foldTree op u [x] = x := rfl

@[simp, rocq_alias cryptis.fold_tree_cons_cons]
theorem foldTree_cons_cons (op : α → α → α) (u x y : α) (l : List α) :
    foldTree op u (x :: y :: l) = op x (foldTree op u (y :: l)) := rfl

@[rocq_alias cryptis.fold_tree_ind]
theorem foldTree_ind {P : α → Prop} {op : α → α → α} {u : α} {l : List α}
    (hu : P u) (hl : ∀ x ∈ l, P x) (hop : ∀ a b, P a → P b → P (op a b)) :
    P (foldTree op u l) := by
  cases l with
  | nil => exact hu
  | cons x l =>
    induction l generalizing x with
    | nil => exact hl x (by simp)
    | cons y l ih =>
      exact hop _ _ (hl x (by simp)) (ih y fun z hz => hl z (by simp [hz]))

end FoldTree

@[rocq_alias cryptis.fold_tree_hom]
theorem foldTree_hom {α β : Type _} (h : α → β) (op : α → α → α) (op' : β → β → β)
    (u : α) (l : List α) (hop : ∀ a b, h (op a b) = op' (h a) (h b)) :
    h (foldTree op u l) = foldTree op' (h u) (l.map h) := by
  cases l with
  | nil => rfl
  | cons x l =>
    induction l generalizing x with
    | nil => rfl
    | cons y l ih =>
      simp only [foldTree, foldTreeNe, List.map_cons, hop]
      exact congrArg (op' (h x)) (ih y)

/-! ### Commutative monoids up to an equivalence -/

section Monoid

variable {α : Type _} {R : α → α → Prop} {op : α → α → α} {u : α}

theorem foldTreeNe_foldr (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (x : α) (l : List α) :
    R (foldTreeNe op x l) (op x (l.foldr op u)) := by
  induction l generalizing x with
  | nil => exact hR.symm (hR.trans (hcomm x u) (hleft x))
  | cons y l ih => exact hproper (hR.refl x) (ih y)

@[rocq_alias cryptis.fold_tree_foldr]
theorem foldTree_foldr (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (l : List α) :
    R (foldTree op u l) (l.foldr op u) := by
  cases l with
  | nil => exact hR.refl u
  | cons x l => exact foldTreeNe_foldr hR hproper hcomm hleft x l

@[rocq_alias cryptis.fold_tree_cons]
theorem foldTree_cons (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (x : α) (l : List α) :
    R (foldTree op u (x :: l)) (op x (foldTree op u l)) :=
  hR.trans (foldTree_foldr hR hproper hcomm hleft (x :: l))
    (hproper (hR.refl x) (hR.symm (foldTree_foldr hR hproper hcomm hleft l)))

@[rocq_alias cryptis.fold_tree_app]
theorem foldTree_append (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (l₁ l₂ : List α) :
    R (foldTree op u (l₁ ++ l₂)) (op (foldTree op u l₁) (foldTree op u l₂)) := by
  refine hR.trans (foldTree_foldr hR hproper hcomm hleft (l₁ ++ l₂)) ?_
  refine hR.trans ?_ (hproper (hR.symm (foldTree_foldr hR hproper hcomm hleft l₁))
    (hR.symm (foldTree_foldr hR hproper hcomm hleft l₂)))
  induction l₁ with
  | nil => exact hR.symm (hleft _)
  | cons x l₁ ih =>
    exact hR.trans (hproper (hR.refl x) ih) (hR.symm (hassoc x _ _))

@[rocq_alias cryptis.fold_tree_perm]
theorem foldTree_perm (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    R (foldTree op u l₁) (foldTree op u l₂) := by
  refine hR.trans (foldTree_foldr hR hproper hcomm hleft l₁) ?_
  refine hR.trans ?_ (hR.symm (foldTree_foldr hR hproper hcomm hleft l₂))
  induction hp with
  | nil => exact hR.refl u
  | cons x _ ih => exact hproper (hR.refl x) ih
  | swap x y l =>
    exact hR.trans (hR.symm (hassoc y x _))
      (hR.trans (hproper (hcomm y x) (hR.refl _)) (hassoc x y _))
  | trans _ _ ih₁ ih₂ => exact hR.trans ih₁ ih₂

@[rocq_alias cryptis.op_interchange]
theorem op_interchange (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (a b c d : α) :
    R (op (op a b) (op c d)) (op (op a c) (op b d)) := by
  refine hR.trans (hassoc a b (op c d)) ?_
  refine hR.trans (hproper (hR.refl a) (hR.symm (hassoc b c d))) ?_
  refine hR.trans (hproper (hR.refl a) (hproper (hcomm b c) (hR.refl d))) ?_
  refine hR.trans (hproper (hR.refl a) (hassoc c b d)) ?_
  exact hR.symm (hassoc a c (op b d))

@[rocq_alias cryptis.fold_tree_ext]
theorem foldTree_ext {β : Type _} (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    {f g : β → α} {l : List β} (h : ∀ x ∈ l, R (f x) (g x)) :
    R (foldTree op u (l.map f)) (foldTree op u (l.map g)) := by
  refine hR.trans (foldTree_foldr hR hproper hcomm hleft _) ?_
  refine hR.trans ?_ (hR.symm (foldTree_foldr hR hproper hcomm hleft _))
  induction l with
  | nil => exact hR.refl u
  | cons x l ih =>
    exact hproper (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

@[rocq_alias cryptis.fold_tree_unit]
theorem foldTree_unit (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    {l : List α} (h : ∀ x ∈ l, R x u) :
    R (foldTree op u l) u := by
  refine hR.trans (foldTree_foldr hR hproper hcomm hleft l) ?_
  induction l with
  | nil => exact hR.refl u
  | cons x l ih =>
    exact hR.trans (hproper (h x (by simp)) (ih fun y hy => h y (by simp [hy]))) (hleft u)

@[rocq_alias cryptis.fold_tree_op]
theorem foldTree_op {β : Type _} (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (f g : β → α) (l : List β) :
    R (foldTree op u (l.map fun x => op (f x) (g x)))
      (op (foldTree op u (l.map f)) (foldTree op u (l.map g))) := by
  refine hR.trans (foldTree_foldr hR hproper hcomm hleft _) ?_
  refine hR.trans ?_ (hproper (hR.symm (foldTree_foldr hR hproper hcomm hleft _))
    (hR.symm (foldTree_foldr hR hproper hcomm hleft _)))
  induction l with
  | nil => exact hR.symm (hleft u)
  | cons x l ih =>
    exact hR.trans (hproper (hR.refl _) ih) (op_interchange hR hproper hassoc hcomm _ _ _ _)

end Monoid

@[rocq_alias cryptis.fold_tree_hom_equiv]
theorem foldTree_hom_equiv {α β : Type _} {R' : β → β → Prop} (hR' : Equivalence R')
    (h : α → β) (op : α → α → α) (op' : β → β → β) (u : α) (u' : β)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R' a₁ a₂ → R' b₁ b₂ → R' (op' a₁ b₁) (op' a₂ b₂))
    (l : List α)
    (hop : ∀ a b, R' (h (op a b)) (op' (h a) (h b))) (hu : R' (h u) u') :
    R' (h (foldTree op u l)) (foldTree op' u' (l.map h)) := by
  cases l with
  | nil => exact hu
  | cons x l =>
    induction l generalizing x with
    | nil => exact hR'.refl (h x)
    | cons y l ih =>
      exact hR'.trans (hop _ _) (hproper (hR'.refl (h x)) (ih y))

/-! ### Abelian groups up to an equivalence -/

section Group

variable {α : Type _} {R : α → α → Prop} {op : α → α → α} {u : α} {inv : α → α}

@[rocq_alias cryptis.inv_unique]
theorem inv_unique_rel (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (hrinv : ∀ a, R (op a (inv a)) u)
    {x y : α} (h : R (op x y) u) :
    R y (inv x) := by
  have hright (a : α) : R (op a u) a := hR.trans (hcomm a u) (hleft a)
  refine hR.trans (hR.symm (hR.trans (hproper (hR.refl y) (hrinv x)) (hright y))) ?_
  refine hR.trans (hR.symm (hassoc y x (inv x))) ?_
  refine hR.trans (hproper (hR.trans (hcomm y x) h) (hR.refl (inv x))) ?_
  exact hleft (inv x)

@[rocq_alias cryptis.inv_unit]
theorem inv_unit_rel (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (hrinv : ∀ a, R (op a (inv a)) u) :
    R (inv u) u :=
  hR.symm (inv_unique_rel hR hproper hassoc hcomm hleft hrinv (hleft u))

@[rocq_alias cryptis.inv_inv]
theorem inv_inv_rel (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (hrinv : ∀ a, R (op a (inv a)) u)
    (x : α) :
    R (inv (inv x)) x :=
  hR.symm (inv_unique_rel hR hproper hassoc hcomm hleft hrinv (hR.trans (hcomm _ _) (hrinv x)))

@[rocq_alias cryptis.inv_op]
theorem inv_op_rel (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (hrinv : ∀ a, R (op a (inv a)) u)
    (x y : α) :
    R (inv (op x y)) (op (inv x) (inv y)) :=
  hR.symm <| inv_unique_rel hR hproper hassoc hcomm hleft hrinv <|
    hR.trans (op_interchange hR hproper hassoc hcomm _ _ _ _)
      (hR.trans (hproper (hrinv x) (hrinv y)) (hleft u))

@[rocq_alias cryptis.op_cancel]
theorem op_cancel_rel (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (hrinv : ∀ a, R (op a (inv a)) u)
    (x y z : α) :
    R (op (op x z) (inv (op y z))) (op x (inv y)) := by
  have hright (a : α) : R (op a u) a := hR.trans (hcomm a u) (hleft a)
  refine hR.trans (hproper (hR.refl _) (inv_op_rel hR hproper hassoc hcomm hleft hrinv y z)) ?_
  refine hR.trans (op_interchange hR hproper hassoc hcomm x z (inv y) (inv z)) ?_
  exact hR.trans (hproper (hR.refl _) (hrinv z)) (hright _)

end Group

end Cryptis
