module

public import Mathlib.Data.Finsupp.SMul
public import Cryptis.Lib.FFun
public import Cryptis.Lib.Frac

/-! Free vector spaces over rational functions, built on Mathlib's `Finsupp` (`α →₀ Frac β`).

`Vec α β` is `α →₀ Frac β`, which is already a Mathlib `AddCommGroup` and `Module (Frac β)`.
This module adds the Cryptis-specific evaluation function (`Vec.eval`), sending a basis vector
`Finsupp.single k 1` to `f k` on the nose, together with its linearity up to an equivalence
relation (used by `PreTerm.ofVec` and `Presentation`). -/

@[expose] public section

namespace Cryptis

/-- Vectors over rational functions `Frac β` with basis `α`. -/
@[rocq_alias cryptis.Vec.vec]
abbrev Vec (α β : Type _) := α →₀ Frac β

namespace Vec

variable {α β γ : Type _}

/-- The basis vector at `k`. -/
@[rocq_alias cryptis.Vec.basis]
noncomputable abbrev basis (k : α) : Vec α β :=
  Finsupp.single k 1

/-- Evaluate a vector in a module-like structure, sending `basis k` to `f k` on the nose. -/
@[rocq_alias cryptis.Vec.eval]
noncomputable def eval [LinearOrder α] (op : γ → γ → γ) (u : γ) (act : Frac β → γ → γ)
    (f : α → γ) (v : Vec α β) : γ :=
  open Classical in
  FFun.eval op u (fun k r => if r = 1 then f k else act r (f k)) v

@[simp, rocq_alias cryptis.Vec.eval_empty]
theorem eval_zero [LinearOrder α] (op : γ → γ → γ) (u : γ) (act : Frac β → γ → γ) (f : α → γ) :
    eval op u act f (0 : Vec α β) = u := by
  simp [eval]

@[simp, rocq_alias cryptis.Vec.eval_basis]
theorem eval_basis [LinearOrder α] (op : γ → γ → γ) (u : γ) (act : Frac β → γ → γ)
    (f : α → γ) (k : α) :
    eval op u act f (basis k : Vec α β) = f k := by
  classical
  simp [eval, basis, FFun.eval_single op u _ k one_ne_zero]

@[rocq_alias cryptis.Vec.eval_ind]
theorem eval_ind [LinearOrder α] {P : γ → Prop} {op : γ → γ → γ} {u : γ}
    {act : Frac β → γ → γ} {f : α → γ} {v : Vec α β}
    (hu : P u)
    (hf : ∀ k r, (k, r) ∈ FFun.toSortedList v → P (f k))
    (hact : ∀ k r, (k, r) ∈ FFun.toSortedList v → P (act r (f k)))
    (hop : ∀ a b, P a → P b → P (op a b)) :
    P (eval op u act f v) := by
  classical
  unfold eval FFun.eval
  refine foldTree_ind hu ?_ hop
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨⟨k, r⟩, hkr, rfl⟩ := hy
  split_ifs
  · exact hf k r hkr
  · exact hact k r hkr

theorem eval_hom [LinearOrder α] {δ : Type _} (h : γ → δ)
    (op : γ → γ → γ) (u : γ) (act : Frac β → γ → γ)
    (op' : δ → δ → δ) (act' : Frac β → δ → δ)
    (f : α → γ) (g : α → δ) (v : Vec α β)
    (hop : ∀ a b, h (op a b) = op' (h a) (h b))
    (hf : ∀ k r, (k, r) ∈ FFun.toSortedList v → h (f k) = g k)
    (hact : ∀ k r, (k, r) ∈ FFun.toSortedList v → h (act r (f k)) = act' r (g k)) :
    h (eval op u act f v) = eval op' (h u) act' g v := by
  classical
  unfold eval FFun.eval
  rw [foldTree_hom h op op' u _ hop, List.map_map]
  congr 1
  refine List.map_congr_left fun kv hkv => ?_
  simp only [Function.comp_apply]
  split_ifs
  · exact hf kv.1 kv.2 hkv
  · exact hact kv.1 kv.2 hkv

theorem eval_basis_id [LinearOrder α] (v : Vec α β) :
    eval HAdd.hAdd (0 : Vec α β) SMul.smul basis v = v := by
  classical
  have heq : Equivalence (Eq (α := Vec α β)) := eq_equivalence
  unfold eval
  have hk := FFun.eval_keys heq (fun h₁ h₂ => by rw [h₁, h₂]) add_assoc add_comm zero_add
    (fun k (r : Frac β) => if r = 1 then basis k else SMul.smul r (basis k)) v (v.support.sort (· ≤ ·))
    (v.support.sort_nodup (· ≤ ·)) (fun k hk => by simp [Finsupp.mem_support_iff.mpr hk])
    (fun k _ => by simp only [zero_ne_one, ↓reduceIte]; exact zero_smul (Frac β) (basis k))
  rw [hk]
  have hfold : ∀ (l : List α),
      foldTree HAdd.hAdd (0 : Vec α β)
        (l.map fun k => if v k = 1 then basis k else SMul.smul (v k) (basis k)) =
        (l.map fun k => Finsupp.single k (v k)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons k ks ih =>
      have hc := foldTree_cons heq (fun h₁ h₂ => by rw [h₁, h₂]) add_comm zero_add
        (if v k = 1 then basis k else SMul.smul (v k) (basis k))
        (ks.map fun k => if v k = 1 then basis k else SMul.smul (v k) (basis k))
      rw [List.map_cons, hc, ih, List.map_cons, List.sum_cons]
      congr 1
      split_ifs with h1
      · simp [basis, h1]
      · exact (Finsupp.smul_single (v k) k (1 : Frac β)).trans (by simp)
  rw [hfold]
  ext k
  have hsum : ∀ (l : List α), ((l.map fun j => Finsupp.single j (v j)).sum : Vec α β) k =
      if k ∈ l then (l.count k : ℕ) • v k else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply,
        List.mem_cons, List.count_cons]
      by_cases hka : a = k
      · subst hka
        by_cases hkl : a ∈ l
        · simp [hkl, add_smul, add_comm]
        · simp [hkl, List.count_eq_zero.mpr hkl]
      · have hka' : k ≠ a := Ne.symm hka
        by_cases hkl : k ∈ l <;> simp [hka, hka', hkl]
  rw [hsum]
  by_cases hk_mem : k ∈ v.support
  · have hmem : k ∈ v.support.sort (· ≤ ·) := (Finset.mem_sort _).mpr hk_mem
    have hcnt : (v.support.sort (· ≤ ·)).count k = 1 :=
      List.count_eq_one_of_mem (v.support.sort_nodup (· ≤ ·)) hmem
    simp only [hmem, ↓reduceIte, hcnt, one_smul]
  · have hmem : k ∉ v.support.sort (· ≤ ·) := by simp [hk_mem]
    simp [hmem, Finsupp.notMem_support_iff.mp hk_mem]

end Vec

end Cryptis
