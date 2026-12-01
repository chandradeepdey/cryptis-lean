module

public import Mathlib.Data.Multiset.Sort
public import Cryptis.Lib.Encode
public import Cryptis.Lib.Fold
public import Cryptis.Lib.ListSort
public import Cryptis.Lib.Ord

/-! Sorted-list representation, lexicographic and graded-lexicographic orders, and evaluation on
Mathlib's `Multiset`.

In Cryptis, HeapLang represents a multiset by its sorted list of elements (`toSortedList`).
Lexicographic comparison on sorted lists gives an `Ord (Multiset α)` without clashing with
Mathlib's submultiset `PartialOrder`, and graded lexicographic order (`grlexLt`) is compatible
with multiset addition, so polynomials use it to pick a canonical leading monomial. -/

@[expose] public section

namespace Cryptis

namespace MSet

section Sorted

variable {α : Type _} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]

/-- The order relation induced by `Ord`. -/
def ordLE (a b : α) : Prop := (compare a b).isLE = true

instance : DecidableRel (ordLE (α := α)) := fun a b =>
  inferInstanceAs (Decidable ((compare a b).isLE = true))

instance : IsTrans α ordLE := ⟨fun _ _ _ => Std.TransCmp.isLE_trans⟩

instance : Std.Antisymm (ordLE (α := α)) := ⟨fun a b hab hba => by
  have h1 : compare a b = .lt ∨ compare a b = .eq := by
    cases h : compare a b <;> simp_all [ordLE]
  rcases h1 with hlt | heq
  · rw [ordLE, Std.OrientedCmp.eq_swap (cmp := compare) (a := b) (b := a), hlt] at hba
    simp at hba
  · exact Std.LawfulEqCmp.eq_of_compare heq⟩

instance : Std.Total (ordLE (α := α)) := ⟨fun a b => by
  cases h : compare a b
  · exact .inl (by simp [ordLE, h])
  · exact .inl (by simp [ordLE, h])
  · exact .inr (by rw [ordLE, Std.OrientedCmp.eq_swap (cmp := compare) (a := b) (b := a), h]; rfl)⟩

/-- The sorted list of elements of a multiset. -/
@[rocq_alias cryptis.MSet.elements_instance]
def toSortedList (s : Multiset α) : List α :=
  s.sort ordLE

@[simp]
theorem coe_toSortedList (s : Multiset α) : (toSortedList s : Multiset α) = s :=
  Multiset.sort_eq s ordLE

theorem pairwise_toSortedList (s : Multiset α) : (toSortedList s).Pairwise ordLE :=
  Multiset.pairwise_sort s ordLE

theorem pairwise_le_toSortedList {β : Type _} [LinearOrder β] (s : Multiset β) :
    (toSortedList s).Pairwise (· ≤ ·) :=
  (pairwise_toSortedList s).imp fun {a b} h => by
    cases hc : compare a b <;> simp_all [ordLE, compare_lt_iff_lt]
    exact le_of_lt hc

@[simp]
theorem mem_toSortedList {x : α} {s : Multiset α} : x ∈ toSortedList s ↔ x ∈ s :=
  Multiset.mem_sort ordLE

@[simp, rocq_alias cryptis.MSet.elements_empty]
theorem toSortedList_zero : toSortedList (0 : Multiset α) = [] :=
  Multiset.sort_zero ordLE

@[simp, rocq_alias cryptis.MSet.elements_singleton]
theorem toSortedList_singleton (x : α) : toSortedList ({x} : Multiset α) = [x] :=
  Multiset.sort_singleton (r := ordLE) x

@[simp]
theorem length_toSortedList (s : Multiset α) : (toSortedList s).length = s.card := by
  rw [← Multiset.coe_card, coe_toSortedList]

theorem toSortedList_injective : Function.Injective (toSortedList (α := α)) := fun s t h => by
  rw [← coe_toSortedList s, ← coe_toSortedList t, h]

theorem toSortedList_eq_mergeSort (l : List α) :
    toSortedList (l : Multiset α) = l.mergeSort (fun a b => (compare a b).isLE) :=
  (Multiset.coe_sort l ordLE).trans <|
    congrArg (fun f => l.mergeSort f) (by funext a b; exact Bool.decide_eq_true)

theorem toSortedList_add_perm (s t : Multiset α) :
    (toSortedList (s + t)).Perm (toSortedList s ++ toSortedList t) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, coe_toSortedList, coe_toSortedList,
    coe_toSortedList]

theorem toSortedList_map_perm {β : Type _} [Ord β] [Std.TransOrd β] [Std.LawfulEqOrd β]
    (f : α → β) (s : Multiset α) :
    (toSortedList (s.map f)).Perm ((toSortedList s).map f) := by
  rw [← Multiset.coe_eq_coe, coe_toSortedList, ← Multiset.map_coe, coe_toSortedList]

theorem toSortedList_of_pairwise {l : List α} (h : l.Pairwise ordLE) :
    toSortedList (l : Multiset α) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Std.Antisymm.antisymm _ _)
    (pairwise_toSortedList _) h (Multiset.coe_eq_coe.mp (coe_toSortedList _))

@[simp]
theorem count_toSortedList [DecidableEq α] (x : α) (s : Multiset α) :
    (toSortedList s).count x = s.count x := by
  rw [← Multiset.coe_count, coe_toSortedList]

end Sorted

/-! ### Encoding -/

@[rocq_alias cryptis.repr_mset]
instance instEncode {α : Type _} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [Encode α] :
    Encode (Multiset α) :=
  ⟨fun s => encode (toSortedList s)⟩

@[rocq_alias cryptis.repr_msetE]
theorem encode_eq {α : Type _} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [Encode α]
    (s : Multiset α) :
    encode s = encode (toSortedList s) := rfl

/-! ### Lexicographic order on sorted lists -/

section Lexico

variable {α : Type _} [LinearOrder α]

/-- Lexicographic comparison on multisets via their sorted lists. -/
def cmp (s t : Multiset α) : Ordering :=
  compare (toSortedList s) (toSortedList t)

instance : Ord (Multiset α) := ⟨cmp⟩

instance : Std.OrientedOrd (Multiset α) where
  eq_swap {s t} := Std.OrientedCmp.eq_swap (a := toSortedList s) (b := toSortedList t)

instance : Std.TransOrd (Multiset α) where
  isLE_trans {s t u} :=
    Std.TransCmp.isLE_trans (a := toSortedList s) (b := toSortedList t) (c := toSortedList u)

instance : Std.LawfulEqOrd (Multiset α) where
  eq_of_compare h := toSortedList_injective (Std.LawfulEqCmp.eq_of_compare h)

/-- Strict lexicographic order on multisets. -/
@[rocq_alias cryptis.MSet.lexico_instance]
def lexLt (s t : Multiset α) : Prop := compare s t = .lt

instance : DecidableRel (lexLt (α := α)) := fun s t => inferInstanceAs (Decidable (compare s t = .lt))

theorem lexLt_irrefl (s : Multiset α) : ¬ lexLt s s := by
  simp [lexLt, Std.ReflCmp.compare_self]

theorem lexLt_trans {s t u : Multiset α} (h₁ : lexLt s t) (h₂ : lexLt t u) : lexLt s u :=
  Std.TransCmp.lt_trans h₁ h₂

theorem lexLt_trichotomy (s t : Multiset α) : lexLt s t ∨ s = t ∨ lexLt t s := by
  cases h : compare s t with
  | lt => exact .inl h
  | eq => exact .inr (.inl (Std.LawfulEqCmp.eq_of_compare h))
  | gt => exact .inr (.inr (by rw [lexLt, Std.OrientedCmp.eq_swap (cmp := compare) (a := t) (b := s), h]; rfl))

private theorem list_count_eq_zero_of_lt {x : α} {l : List α} (h : ∀ y ∈ l, x < y) :
    l.count x = 0 :=
  List.count_eq_zero.mpr fun hx => lt_irrefl x (h x hx)

private theorem lexLt_list_iff_exists_count {l₁ l₂ : List α}
    (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·)) (hlen : l₁.length = l₂.length) :
    compare l₁ l₂ = .lt ↔
      ∃ x, (∀ y < x, l₁.count y = l₂.count y) ∧ l₂.count x < l₁.count x := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [Std.ReflCmp.compare_self]
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.pairwise_cons] at hs₁ hs₂
      rw [List.compare_eq_compareLex, List.compareLex_cons_cons, ← List.compare_eq_compareLex]
      rcases lt_trichotomy a b with hab | rfl | hba
      · have hcmp : compare a b = .lt := compare_lt_iff_lt.mpr hab
        simp only [hcmp, Ordering.then, true_iff]
        refine ⟨a, fun y hy => ?_, ?_⟩
        · have h₁ : ∀ z ∈ a :: l₁, y < z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hy
            · exact lt_of_lt_of_le hy (hs₁.1 z hz)
          have h₂ : ∀ z ∈ b :: l₂, y < z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact lt_trans hy hab
            · exact lt_of_lt_of_le (lt_trans hy hab) (hs₂.1 z hz)
          rw [list_count_eq_zero_of_lt h₁, list_count_eq_zero_of_lt h₂]
        · have h₂ : ∀ z ∈ b :: l₂, a < z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hab
            · exact lt_of_lt_of_le hab (hs₂.1 z hz)
          rw [list_count_eq_zero_of_lt h₂, List.count_cons_self]
          exact Nat.succ_pos _
      · simp only [Std.ReflCmp.compare_self, Ordering.then]
        rw [ih hs₁.2 hs₂.2 hlen]
        constructor <;> rintro ⟨x, hlt, hgt⟩ <;> refine ⟨x, fun y hy => ?_, ?_⟩
        · simp only [List.count_cons, hlt y hy]
        · simp only [List.count_cons]; omega
        · have := hlt y hy; simp only [List.count_cons] at this; omega
        · simp only [List.count_cons] at hgt; omega
      · have hcmp : compare a b = .gt := compare_gt_iff_gt.mpr hba
        simp only [hcmp, Ordering.then, reduceCtorEq, false_iff, not_exists, not_and, not_lt]
        intro x hlt
        rcases lt_trichotomy x b with hxb | rfl | hbx
        · have h₁ : ∀ z ∈ a :: l₁, x < z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact lt_trans hxb hba
            · exact lt_of_lt_of_le (lt_trans hxb hba) (hs₁.1 z hz)
          rw [list_count_eq_zero_of_lt h₁]; exact Nat.zero_le _
        · have h₁ : ∀ z ∈ a :: l₁, x < z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hba
            · exact lt_of_lt_of_le hba (hs₁.1 z hz)
          rw [list_count_eq_zero_of_lt h₁]; exact Nat.zero_le _
        · have h₁ : ∀ z ∈ a :: l₁, b < z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hba
            · exact lt_of_lt_of_le hba (hs₁.1 z hz)
          have := hlt b hbx
          rw [list_count_eq_zero_of_lt h₁, List.count_cons_self] at this
          omega

theorem lexLt_iff_exists_count {s t : Multiset α} (hcard : s.card = t.card) :
    lexLt s t ↔ ∃ x, (∀ y < x, s.count y = t.count y) ∧ t.count x < s.count x := by
  have hlen : (toSortedList s).length = (toSortedList t).length := by simpa using hcard
  simpa only [lexLt, compare, cmp, count_toSortedList] using
    lexLt_list_iff_exists_count (pairwise_le_toSortedList s) (pairwise_le_toSortedList t) hlen

/-! ### Graded lexicographic order -/

/-- Graded lexicographic order on multisets: smaller cardinality first, then lexicographic. -/
@[rocq_alias cryptis.MSet.grlex_lt]
def grlexLt (s t : Multiset α) : Prop :=
  s.card < t.card ∨ s.card = t.card ∧ lexLt s t

instance : DecidableRel (grlexLt (α := α)) := fun s t =>
  inferInstanceAs (Decidable (s.card < t.card ∨ s.card = t.card ∧ lexLt s t))

@[rocq_alias cryptis.MSet.grlex_lt_irrefl]
theorem grlexLt_irrefl (s : Multiset α) : ¬ grlexLt s s := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lexLt_irrefl s h

@[rocq_alias cryptis.MSet.grlex_lt_trans]
theorem grlexLt_trans {s t u : Multiset α} (h₁ : grlexLt s t) (h₂ : grlexLt t u) :
    grlexLt s u := by
  rcases h₁ with h₁ | ⟨e₁, l₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, l₂⟩
  · exact .inl (lt_trans h₁ h₂)
  · exact .inl (e₂ ▸ h₁)
  · exact .inl (e₁ ▸ h₂)
  · exact .inr ⟨e₁.trans e₂, lexLt_trans l₁ l₂⟩

@[rocq_alias cryptis.MSet.grlex_lt_total]
theorem grlexLt_trichotomy (s t : Multiset α) : grlexLt s t ∨ s = t ∨ grlexLt t s := by
  rcases lt_trichotomy s.card t.card with h | h | h
  · exact .inl (.inl h)
  · rcases lexLt_trichotomy s t with l | rfl | l
    · exact .inl (.inr ⟨h, l⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr ⟨h.symm, l⟩))
  · exact .inr (.inr (.inl h))

@[rocq_alias cryptis.MSet.grlex_lt_disj_union_l]
theorem grlexLt_add_left (u : Multiset α) {s t : Multiset α} (h : grlexLt s t) :
    grlexLt (u + s) (u + t) := by
  rcases h with h | ⟨hc, hl⟩
  · exact .inl (by simpa [Multiset.card_add] using Nat.add_lt_add_left h u.card)
  · refine .inr ⟨by simp [Multiset.card_add, hc], ?_⟩
    rw [lexLt_iff_exists_count (by simp [Multiset.card_add, hc])]
    obtain ⟨x, hlt, hgt⟩ := (lexLt_iff_exists_count hc).mp hl
    exact ⟨x, fun y hy => by simp [Multiset.count_add, hlt y hy],
      by simp [Multiset.count_add]; omega⟩

@[rocq_alias cryptis.MSet.grlex_lt_disj_union_r]
theorem grlexLt_add_right (u : Multiset α) {s t : Multiset α} (h : grlexLt s t) :
    grlexLt (s + u) (t + u) := by
  simpa only [Multiset.add_comm _ u] using grlexLt_add_left u h

/-- The least multiset of a list under `grlexLt`. -/
@[rocq_alias cryptis.MSet.grlex_min]
def grlexMin : List (Multiset α) → Option (Multiset α)
  | [] => none
  | s :: ms =>
    some <| match grlexMin ms with
      | some t => if grlexLt t s then t else s
      | none => s

@[rocq_alias cryptis.MSet.grlex_min_spec]
theorem grlexMin_spec {ms : List (Multiset α)} {s : Multiset α} (h : grlexMin ms = some s) :
    s ∈ ms ∧ ∀ t ∈ ms, t = s ∨ grlexLt s t := by
  induction ms generalizing s with
  | nil => simp [grlexMin] at h
  | cons u ms ih =>
    simp only [grlexMin] at h
    cases hm : grlexMin ms with
    | none =>
      have hms : ms = [] := by cases ms <;> simp [grlexMin] at hm ⊢
      subst hms
      simp only [hm, Option.some.injEq] at h
      subst h
      exact ⟨by simp, fun t ht => .inl (by simpa using ht)⟩
    | some v =>
      obtain ⟨hv_mem, hv_min⟩ := ih hm
      simp only [hm, Option.some.injEq] at h
      split_ifs at h with hvu
      · subst h
        refine ⟨List.mem_cons_of_mem _ hv_mem, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .inr hvu
        · exact hv_min t ht
      · subst h
        refine ⟨List.mem_cons_self, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .inl rfl
        · rcases grlexLt_trichotomy u v with huv | rfl | hvu'
          · rcases hv_min t ht with rfl | hvt
            · exact .inr huv
            · exact .inr (grlexLt_trans huv hvt)
          · exact hv_min t ht
          · exact absurd hvu' hvu

theorem grlexMin_eq_none_iff {ms : List (Multiset α)} : grlexMin ms = none ↔ ms = [] := by
  cases ms <;> simp [grlexMin]

end Lexico

/-! ### Evaluation -/

section Eval

variable {α β : Type _} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α]

/-- Evaluate a multiset with `op` and unit `u`, sending `{x}` to `f x` on the nose. -/
@[rocq_alias cryptis.MSet.eval]
def eval (op : β → β → β) (u : β) (f : α → β) (s : Multiset α) : β :=
  foldTree op u ((toSortedList s).map f)

@[simp, rocq_alias cryptis.MSet.eval_empty]
theorem eval_zero (op : β → β → β) (u : β) (f : α → β) : eval op u f 0 = u := by
  simp [eval]

@[simp, rocq_alias cryptis.MSet.eval_singleton]
theorem eval_singleton (op : β → β → β) (u : β) (f : α → β) (x : α) : eval op u f {x} = f x := by
  simp [eval]

@[rocq_alias cryptis.MSet.eval_disj_union]
theorem eval_add {R : β → β → Prop} {op : β → β → β} {u : β} (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (f : α → β) (s t : Multiset α) :
    R (eval op u f (s + t)) (op (eval op u f s) (eval op u f t)) := by
  unfold eval
  refine hR.trans (foldTree_perm hR hproper hassoc hcomm hleft
    ((toSortedList_add_perm s t).map f)) ?_
  rw [List.map_append]
  exact foldTree_append hR hproper hassoc hcomm hleft _ _

@[rocq_alias cryptis.MSet.eval_ext]
theorem eval_ext {R : β → β → Prop} {op : β → β → β} {u : β} (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    {f g : α → β} {s : Multiset α} (h : ∀ x ∈ s, R (f x) (g x)) :
    R (eval op u f s) (eval op u g s) :=
  foldTree_ext hR hproper hcomm hleft fun x hx => h x (mem_toSortedList.mp hx)

@[rocq_alias cryptis.MSet.eval_hom]
theorem eval_hom {γ : Type _} (h : β → γ) (op : β → β → β) (op' : γ → γ → γ)
    (u : β) (f : α → β) (g : α → γ) (s : Multiset α)
    (hop : ∀ a b, h (op a b) = op' (h a) (h b)) (hf : ∀ x ∈ s, h (f x) = g x) :
    h (eval op u f s) = eval op' (h u) g s := by
  unfold eval
  rw [foldTree_hom h op op' u _ hop, List.map_map]
  congr 1
  exact List.map_congr_left fun x hx => hf x (mem_toSortedList.mp hx)

end Eval

end MSet

end Cryptis
