module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Order
public import Cryptis.Lib.Encode
public import Cryptis.Lib.Fold
public import Cryptis.Lib.Ord

/-! Sorted association-list representation, encoding, and evaluation on Mathlib's `Finsupp`
(`α →₀ β`).

In Cryptis, finite maps with a default value `0` (used for Diffie–Hellman vectors `Vec`) are
represented in HeapLang by their sorted list of non-default `(key, value)` bindings
(`toSortedList`). Using Mathlib's `Finsupp` directly gives `AddCommGroup`, `Module`, `single`,
`zipWith`, `mapRange`, and `support` without duplicating finite-function theory. -/

@[expose] public section

namespace Cryptis

namespace FFun

section Sorted

variable {α β : Type _} [LinearOrder α] [Zero β]

/-- The sorted list of non-zero `(key, value)` bindings of a finitely supported function. -/
@[rocq_alias cryptis.FFun.to_list]
def toSortedList (f : α →₀ β) : List (α × β) :=
  (f.support.sort (· ≤ ·)).map fun k => (k, f k)

theorem mem_toSortedList {f : α →₀ β} {k : α} {v : β} :
    (k, v) ∈ toSortedList f ↔ f k = v ∧ v ≠ 0 := by
  simp only [toSortedList, List.mem_map, Finset.mem_sort, Finsupp.mem_support_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', rfl, rfl⟩
    exact ⟨rfl, hk'⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨k, hv, rfl, rfl⟩

@[simp, rocq_alias cryptis.FFun.to_list_empty]
theorem toSortedList_zero : toSortedList (0 : α →₀ β) = [] := by
  simp [toSortedList]

theorem toSortedList_single [DecidableEq α] [DecidableEq β] (k : α) (v : β) :
    toSortedList (Finsupp.single k v) = if v = 0 then [] else [(k, v)] := by
  split_ifs with hv
  · subst hv; simp [toSortedList]
  · simp [toSortedList, Finsupp.support_single k hv]

theorem toSortedList_single_of_ne_zero [DecidableEq α] (k : α) {v : β} (hv : v ≠ 0) :
    toSortedList (Finsupp.single k v) = [(k, v)] := by
  simp [toSortedList, Finsupp.support_single k hv]

theorem map_fst_toSortedList (f : α →₀ β) :
    (toSortedList f).map Prod.fst = f.support.sort (· ≤ ·) := by
  simp [toSortedList, List.map_map, Function.comp_def]

theorem pairwise_keys_toSortedList (f : α →₀ β) :
    ((toSortedList f).map Prod.fst).Pairwise (· < ·) := by
  rw [map_fst_toSortedList]
  exact ((Finset.pairwise_sort f.support (· ≤ ·)).and (f.support.sort_nodup (· ≤ ·))).imp
    fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne

theorem toSortedList_injective : Function.Injective (toSortedList (α := α) (β := β)) := by
  intro f g h
  ext k
  by_cases hf : f k = 0
  · by_cases hg : g k = 0
    · exact hf.trans hg.symm
    · have hk : (k, g k) ∈ toSortedList f := h ▸ mem_toSortedList.mpr ⟨rfl, hg⟩
      exact absurd (hf ▸ (mem_toSortedList.mp hk).1) (Ne.symm hg)
  · have hk : (k, f k) ∈ toSortedList g := h ▸ mem_toSortedList.mpr ⟨rfl, hf⟩
    exact (mem_toSortedList.mp hk).1.symm

end Sorted

/-! ### Encoding -/

@[rocq_alias cryptis.repr_ffun]
instance instEncode {α β : Type _} [LinearOrder α] [Zero β] [Encode α] [Encode β] :
    Encode (α →₀ β) :=
  ⟨fun f => encode (toSortedList f)⟩

@[rocq_alias cryptis.repr_ffunE]
theorem encode_eq {α β : Type _} [LinearOrder α] [Zero β] [Encode α] [Encode β] (f : α →₀ β) :
    encode f = encode (toSortedList f) := rfl

/-! ### Evaluation -/

section Eval

variable {α β γ : Type _} [LinearOrder α] [Zero β]

/-- Evaluate a finitely supported function over its sorted bindings. -/
@[rocq_alias cryptis.FFun.eval]
def eval (op : γ → γ → γ) (u : γ) (g : α → β → γ) (f : α →₀ β) : γ :=
  foldTree op u ((toSortedList f).map fun kv => g kv.1 kv.2)

@[simp, rocq_alias cryptis.FFun.eval_empty]
theorem eval_zero (op : γ → γ → γ) (u : γ) (g : α → β → γ) : eval op u g (0 : α →₀ β) = u := by
  simp [eval]

@[rocq_alias cryptis.FFun.eval_singleton]
theorem eval_single [DecidableEq α] (op : γ → γ → γ) (u : γ) (g : α → β → γ) (k : α) {v : β}
    (hv : v ≠ 0) :
    eval op u g (Finsupp.single k v) = g k v := by
  simp [eval, toSortedList_single_of_ne_zero k hv]

theorem eval_keys {R : γ → γ → Prop} {op : γ → γ → γ} {u : γ} (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hassoc : ∀ a b c, R (op (op a b) c) (op a (op b c)))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    (g : α → β → γ) (f : α →₀ β) (K : List α) (hnd : K.Nodup)
    (hsub : ∀ k, f k ≠ 0 → k ∈ K) (hd : ∀ k ∈ K, R (g k 0) u) :
    R (eval op u g f) (foldTree op u (K.map fun k => g k (f k))) := by
  classical
  have hpart : K.Perm ((K.filter fun k => decide (f k ≠ 0)) ++ (K.filter fun k => decide (f k = 0))) := by
    clear hnd hsub hd
    induction K with
    | nil => exact .nil
    | cons k ks ih =>
      by_cases hk : f k = 0
      · simp only [List.filter_cons, hk, ne_eq, not_true_eq_false, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte]
        exact (ih.cons k).trans List.perm_middle.symm
      · simp only [List.filter_cons, hk, ne_eq, not_false_eq_true, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.cons_append]
        exact ih.cons k
  have hfilt : (K.filter fun k => decide (f k ≠ 0)).Perm (f.support.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) (f.support.sort_nodup (· ≤ ·))).mpr fun k => ?_
    simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_sort, Finsupp.mem_support_iff]
    exact ⟨fun ⟨_, hk⟩ => hk, fun hk => ⟨hsub k hk, hk⟩⟩
  have heval : eval op u g f = foldTree op u ((f.support.sort (· ≤ ·)).map fun k => g k (f k)) := by
    simp [eval, toSortedList, List.map_map, Function.comp_def]
  rw [heval]
  refine hR.trans (foldTree_perm hR hproper hassoc hcomm hleft (hfilt.symm.map _)) ?_
  have hright (a : γ) : R (op a u) a := hR.trans (hcomm a u) (hleft a)
  have hzero : R (foldTree op u ((K.filter fun k => decide (f k = 0)).map fun k => g k (f k))) u := by
    refine foldTree_unit hR hproper hcomm hleft fun y hy => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hy
    obtain ⟨k, ⟨hkK, hk0⟩, rfl⟩ := hy
    rw [hk0]
    exact hd k hkK
  refine hR.trans (hR.symm (hright _)) ?_
  refine hR.trans (hproper (hR.refl _) (hR.symm hzero)) ?_
  refine hR.trans (hR.symm (foldTree_append hR hproper hassoc hcomm hleft _ _)) ?_
  rw [← List.map_append]
  exact foldTree_perm hR hproper hassoc hcomm hleft (hpart.symm.map _)

@[rocq_alias cryptis.FFun.eval_ext]
theorem eval_ext {R : γ → γ → Prop} {op : γ → γ → γ} {u : γ} (hR : Equivalence R)
    (hproper : ∀ {a₁ a₂ b₁ b₂}, R a₁ a₂ → R b₁ b₂ → R (op a₁ b₁) (op a₂ b₂))
    (hcomm : ∀ a b, R (op a b) (op b a))
    (hleft : ∀ a, R (op u a) a)
    {g₁ g₂ : α → β → γ} {f : α →₀ β} (h : ∀ k v, f k = v → v ≠ 0 → R (g₁ k v) (g₂ k v)) :
    R (eval op u g₁ f) (eval op u g₂ f) :=
  foldTree_ext hR hproper hcomm hleft fun kv hkv => by
    obtain ⟨hfk, hv⟩ := mem_toSortedList.mp hkv
    exact h kv.1 kv.2 hfk hv

end Eval

end FFun

end Cryptis
