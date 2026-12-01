module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Cryptis.Lib.Frac

/-! Pure multivariate polynomial GCD, exact division, and fraction cancellation via primitive
pseudo-remainder sequences (PRS), proved correct against Mathlib's `UniqueFactorizationMonoid`
structure on `Poly α = MvPolynomial α ℤ` and `Frac.IsCanonical`. -/

@[expose] public section

namespace Cryptis

namespace PolyGcd

section CoeffX

variable {α : Type _} [DecidableEq α]

/-- The degree of `p` in variable `x`. -/
noncomputable abbrev deg (x : α) (p : Poly α) : ℕ :=
  MvPolynomial.degreeOf x p

/-- The coefficient of `X x ^ k` in `p`, as a polynomial free of `x`. -/
noncomputable def coeffx (x : α) (k : ℕ) (p : Poly α) : Poly α :=
  ∑ d ∈ p.support, if d x = k then MvPolynomial.monomial (d.erase x) (p.coeff d) else 0

/-- The leading coefficient of `p` in variable `x`. -/
noncomputable def lcx (x : α) (p : Poly α) : Poly α :=
  coeffx x (deg x p) p

theorem coeff_coeffx (x : α) (k : ℕ) (m : α →₀ ℕ) (p : Poly α) :
    (coeffx x k p).coeff m = if m x = 0 then p.coeff (m + Finsupp.single x k) else 0 := by
  classical
  unfold coeffx
  rw [MvPolynomial.coeff_sum]
  split_ifs with hm
  · rw [Finset.sum_eq_single (m + Finsupp.single x k)]
    · have hx : (m + Finsupp.single x k) x = k := by simp [hm]
      have herase : (m + Finsupp.single x k).erase x = m := by
        ext y
        by_cases hy : y = x
        · subst hy; simp [hm]
        · simp [Finsupp.erase_ne hy]
      simp [hx, herase]
    · intro d _ hne
      split_ifs with hd
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with heq
        · exfalso
          apply hne
          ext y
          by_cases hy : y = x
          · subst hy; simp [hd, hm]
          · have := congrArg (fun f : α →₀ ℕ => f y) heq
            simpa [Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy] using this
        · rfl
      · rfl
    · intro hnot
      have h0 : p.coeff (m + Finsupp.single x k) = 0 :=
        MvPolynomial.notMem_support_iff.mp hnot
      rw [h0]
      split_ifs with h1 <;> simp
  · apply Finset.sum_eq_zero
    intro d _
    split_ifs with hd
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have := congrArg (fun f : α →₀ ℕ => f x) heq
        simp at this
        exact hm this.symm
      · rfl
    · rfl

@[simp]
theorem coeffx_zero (x : α) (k : ℕ) : coeffx x k (0 : Poly α) = 0 := by
  ext m; simp [coeff_coeffx]

theorem coeffx_add (x : α) (k : ℕ) (p q : Poly α) :
    coeffx x k (p + q) = coeffx x k p + coeffx x k q := by
  ext m; simp [coeff_coeffx]; split_ifs <;> simp

theorem coeffx_neg (x : α) (k : ℕ) (p : Poly α) :
    coeffx x k (-p) = -coeffx x k p := by
  ext m; simp [coeff_coeffx]; split_ifs <;> simp

theorem coeffx_sub (x : α) (k : ℕ) (p q : Poly α) :
    coeffx x k (p - q) = coeffx x k p - coeffx x k q := by
  rw [sub_eq_add_neg, coeffx_add, coeffx_neg, ← sub_eq_add_neg]

theorem coeffx_mono (x : α) (k : ℕ) (m : Multiset α) :
    coeffx x k (Poly.mono m) =
      if m.count x = k then Poly.mono (m - Multiset.replicate k x) else 0 := by
  ext d
  rw [coeff_coeffx]
  by_cases hmx : m.count x = k
  · simp only [hmx, ite_true]
    by_cases hdx : d x = 0
    · simp only [hdx, ite_true, Poly.mono, MvPolynomial.coeff_monomial]
      congr 1
      apply propext
      constructor
      · intro h
        ext y
        by_cases hy : y = x
        · subst hy; simp [hdx, hmx]
        · have := congrArg (fun f : α →₀ ℕ => f y) h
          simpa [Finsupp.single_eq_of_ne hy, Multiset.count_sub,
            Multiset.count_replicate, Ne.symm hy] using this
      · intro h
        ext y
        by_cases hy : y = x
        · subst hy; simp [hdx, hmx]
        · have := congrArg (fun f : α →₀ ℕ => f y) h
          simpa [Finsupp.single_eq_of_ne hy, Multiset.count_sub,
            Multiset.count_replicate, Ne.symm hy] using this
    · simp only [hdx, ite_false, Poly.mono, MvPolynomial.coeff_monomial]
      rw [ite_eq_right]
      intro h
      have := congrArg (fun f : α →₀ ℕ => f x) h
      simp [Multiset.count_sub, hmx] at this
      exact absurd this.symm hdx
  · simp only [hmx, ite_false]
    split_ifs with hdx
    · simp only [Poly.mono, MvPolynomial.coeff_monomial]
      have hne : m.toFinsupp ≠ d + Finsupp.single x k := by
        intro h
        have := congrArg (fun f : α →₀ ℕ => f x) h
        simp [hdx] at this
        exact hmx this
      simp [hne]
    · simp

omit [DecidableEq α] in
theorem deg_eq_zero_iff (x : α) (p : Poly α) :
    deg x p = 0 ↔ ∀ d ∈ p.support, d x = 0 := by
  rw [deg, MvPolynomial.degreeOf_eq_sup, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]

omit [DecidableEq α] in
theorem le_deg_of_coeff_ne_zero {x : α} {d : α →₀ ℕ} {p : Poly α} (h : p.coeff d ≠ 0) :
    d x ≤ deg x p := by
  rw [deg, MvPolynomial.degreeOf_eq_sup]
  exact Finset.le_sup (f := fun s : α →₀ ℕ => s x) (MvPolynomial.mem_support_iff.mpr h)

omit [DecidableEq α] in
theorem deg_le_iff (x : α) (p : Poly α) (n : ℕ) :
    deg x p ≤ n ↔ ∀ d ∈ p.support, d x ≤ n := by
  simp only [deg, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]

theorem deg_coeffx (x : α) (k : ℕ) (p : Poly α) : deg x (coeffx x k p) = 0 := by
  rw [deg_eq_zero_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_coeffx] at hd
  by_contra h
  simp [h] at hd

theorem deg_lcx (x : α) (p : Poly α) : deg x (lcx x p) = 0 :=
  deg_coeffx x (deg x p) p

theorem coeffx_above {x : α} {k : ℕ} {p : Poly α} (hk : deg x p < k) :
    coeffx x k p = 0 := by
  ext m
  rw [coeff_coeffx, AddMonoidAlgebra.coeff_zero]
  split_ifs with hm
  · by_contra hne
    have hle := le_deg_of_coeff_ne_zero (x := x) hne
    simp [hm] at hle
    omega
  · rfl

theorem lcx_ne_zero {x : α} {p : Poly α} (hp : p ≠ 0) : lcx x p ≠ 0 := by
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image p.support (fun s : α →₀ ℕ => s x) hsupp
  have hdx : d x = deg x p := by
    apply le_antisymm (le_deg_of_coeff_ne_zero (MvPolynomial.mem_support_iff.mp hd))
    rw [deg_le_iff]
    exact fun s hs => hmax s hs
  intro hzero
  have h0 := congrArg (fun q : Poly α => q.coeff (d.erase x)) hzero
  rw [lcx, coeff_coeffx, ite_eq_left (Finsupp.erase_same)] at h0
  simp only [AddMonoidAlgebra.coeff_zero] at h0
  have heq : d.erase x + Finsupp.single x (deg x p) = d := by
    ext y
    by_cases hy : y = x
    · subst hy; simp [hdx]
    · simp [Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy]
  rw [heq] at h0
  exact MvPolynomial.mem_support_iff.mp hd h0

theorem coeffx_zero_of_deg_eq_zero {x : α} {s : Poly α} (hs : deg x s = 0) :
    coeffx x 0 s = s := by
  ext m
  rw [coeff_coeffx]
  by_cases hm : m x = 0
  · simp [hm]
  · simp only [hm, ite_false]
    by_contra hne
    have := (deg_eq_zero_iff x s).mp hs m (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
    exact hm this

theorem coeffx_mul_of_deg_eq_zero {x : α} {k : ℕ} {s : Poly α} (hs : deg x s = 0) (p : Poly α) :
    coeffx x k (s * p) = s * coeffx x k p := by
  classical
  ext m
  rw [coeff_coeffx]
  by_cases hm : m x = 0
  · simp only [hm, ite_true, MvPolynomial.coeff_mul]
    have h1 : ∀ a ∈ (Finset.antidiagonal (m + Finsupp.single x k)),
        s.coeff a.1 * p.coeff a.2 =
        if a.1 x = 0 then s.coeff a.1 * p.coeff a.2 else 0 := by
      intro a _
      split_ifs with ha
      · rfl
      · have h0 : s.coeff a.1 = 0 := by
          by_contra hne
          exact ha ((deg_eq_zero_iff x s).mp hs a.1 (MvPolynomial.mem_support_iff.mpr hne))
        simp [h0]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun a _ => (a.1, a.2 + Finsupp.single x k)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      rw [Finset.mem_antidiagonal] at ha
      refine ⟨by rw [← add_assoc, ha], ?_⟩
      have := congrArg (fun f : α →₀ ℕ => f x) ha
      simp [hm] at this
      exact this.1
    · intro a₁ _ a₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (add_right_cancel h.2)
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hb
      obtain ⟨hsum, hb1⟩ := hb
      have hb2x : b.2 x = k := by
        have := congrArg (fun f : α →₀ ℕ => f x) hsum
        simp [hm, hb1] at this
        exact this
      refine ⟨(b.1, b.2.erase x), Finset.mem_antidiagonal.mpr ?_, ?_⟩
      · ext y
        by_cases hy : y = x
        · subst hy; simp [hb1, hm]
        · have := congrArg (fun f : α →₀ ℕ => f y) hsum
          simpa [Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy] using this
      · refine Prod.ext rfl ?_
        ext y
        by_cases hy : y = x
        · subst hy; simp [hb2x]
        · simp [Finsupp.erase_ne hy, Finsupp.single_eq_of_ne hy]
    · intro a ha
      rw [Finset.mem_antidiagonal] at ha
      have ha2 : a.2 x = 0 := by
        have := congrArg (fun f : α →₀ ℕ => f x) ha
        simp [hm] at this
        exact this.2
      rw [coeff_coeffx, ite_eq_left ha2]
  · simp only [hm, ite_false, MvPolynomial.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [Finset.mem_antidiagonal] at ha
    by_cases ha1 : a.1 x = 0
    · have ha2 : a.2 x ≠ 0 := by
        have := congrArg (fun f : α →₀ ℕ => f x) ha
        simp [ha1] at this
        rw [this]; exact hm
      simp [coeff_coeffx, ha2]
    · have h0 : s.coeff a.1 = 0 := by
        by_contra hne
        exact ha1 ((deg_eq_zero_iff x s).mp hs a.1 (MvPolynomial.mem_support_iff.mpr hne))
      simp [h0]

theorem coeffx_mul_X_pow (x : α) (k e : ℕ) (p : Poly α) :
    coeffx x k (p * MvPolynomial.X x ^ e) = if e ≤ k then coeffx x (k - e) p else 0 := by
  ext m
  rw [coeff_coeffx]
  have hpow : (MvPolynomial.X x : Poly α) ^ e = MvPolynomial.monomial (Finsupp.single x e) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  by_cases hm : m x = 0
  · rw [ite_eq_left hm]
    by_cases hle : e ≤ k
    · rw [ite_eq_left hle, coeff_coeffx, ite_eq_left hm, hpow, MvPolynomial.coeff_mul_monomial']
      have hle' : Finsupp.single x e ≤ m + Finsupp.single x k := by
        intro y
        by_cases hy : y = x
        · subst hy; simp [hm, hle]
        · simp [Finsupp.single_eq_of_ne hy]
      rw [ite_eq_left hle', mul_one]
      congr 1
      ext y
      by_cases hy : y = x
      · subst hy; simp [hm]
      · simp [Finsupp.single_eq_of_ne hy]
    · rw [ite_eq_right hle, hpow, MvPolynomial.coeff_mul_monomial']
      have hnot : ¬ (Finsupp.single x e ≤ m + Finsupp.single x k) := by
        intro hle'
        have := hle' x
        simp [hm] at this
        exact hle this
      simp [hnot]
  · rw [ite_eq_right hm]
    by_cases hle : e ≤ k
    · rw [ite_eq_left hle, coeff_coeffx, ite_eq_right hm]
    · rw [ite_eq_right hle]; simp

theorem sum_coeffx_mul_X_pow (x : α) (p : Poly α) :
    p = ∑ k ∈ Finset.range (deg x p + 1), coeffx x k p * MvPolynomial.X x ^ k := by
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m x ≤ deg x p
  · rw [Finset.sum_eq_single (m x)]
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      have hle : Finsupp.single x (m x) ≤ m := by
        intro y
        by_cases hy : y = x
        · subst hy; simp
        · simp [Finsupp.single_eq_of_ne hy]
      rw [ite_eq_left hle, mul_one, coeff_coeffx, ite_eq_left (by simp)]
      congr 1
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [Finsupp.single_eq_of_ne hy]
    · intro k _ hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      split_ifs with hle
      · rw [coeff_coeffx, ite_eq_right]
        · simp
        · have := hle x; simp at this; simp; omega
      · rfl
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · have hp0 : p.coeff m = 0 := by
      by_contra hne
      exact hm (le_deg_of_coeff_ne_zero (x := x) hne)
    rw [hp0]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    split_ifs with hle
    · rw [coeff_coeffx, ite_eq_right]
      · simp
      · simp; omega
    · rfl

theorem coeffx_mul (x : α) (k : ℕ) (p q : Poly α) :
    coeffx x k (p * q) =
      ∑ ab ∈ Finset.antidiagonal k, coeffx x ab.1 p * coeffx x ab.2 q := by
  have hp := sum_coeffx_mul_X_pow x p
  have hq := sum_coeffx_mul_X_pow x q
  conv_lhs => rw [hp, hq]
  rw [Finset.sum_mul]
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Poly α),
      coeffx x k (∑ i ∈ s, f i) = ∑ i ∈ s, coeffx x k (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, coeffx_add, ih]
  rw [hcoeff_sum]
  have hinner : ∀ a ∈ Finset.range (deg x p + 1),
      coeffx x k (coeffx x a p * MvPolynomial.X x ^ a *
        ∑ b ∈ Finset.range (deg x q + 1), coeffx x b q * MvPolynomial.X x ^ b) =
      ∑ b ∈ Finset.range (deg x q + 1),
        if a + b = k then coeffx x a p * coeffx x b q else 0 := by
    intro a _
    rw [Finset.mul_sum, hcoeff_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hrearr : coeffx x a p * MvPolynomial.X x ^ a * (coeffx x b q * MvPolynomial.X x ^ b) =
        (coeffx x a p * coeffx x b q) * MvPolynomial.X x ^ (a + b) := by
      rw [pow_add]; ring
    rw [hrearr, coeffx_mul_X_pow]
    have hd0 : deg x (coeffx x a p * coeffx x b q) = 0 := by
      rw [deg_eq_zero_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
      by_contra hne
      apply hd
      apply Finset.sum_eq_zero
      intro uv huv
      rw [Finset.mem_antidiagonal] at huv
      have : uv.1 x + uv.2 x = d x := by
        simpa using congrArg (fun f : α →₀ ℕ => f x) huv
      by_cases h1 : uv.1 x = 0
      · have h2 : uv.2 x ≠ 0 := by omega
        have h0 : (coeffx x b q).coeff uv.2 = 0 := by
          by_contra hc
          exact h2 ((deg_eq_zero_iff x _).mp (deg_coeffx x b q) uv.2 (MvPolynomial.mem_support_iff.mpr hc))
        simp [h0]
      · have h0 : (coeffx x a p).coeff uv.1 = 0 := by
          by_contra hc
          exact h1 ((deg_eq_zero_iff x _).mp (deg_coeffx x a p) uv.1 (MvPolynomial.mem_support_iff.mpr hc))
        simp [h0]
    by_cases hab : a + b = k
    · subst hab
      simp [coeffx_zero_of_deg_eq_zero hd0]
    · simp only [hab, ite_false]
      split_ifs with hle
      · exact coeffx_above (by omega)
      · rfl
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_product']
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k)
    (fun ab => ab.1 < deg x p + 1 ∧ ab.2 < deg x q + 1)]
  have hzero : ∑ ab ∈ (Finset.antidiagonal k).filter
      (fun ab => ¬(ab.1 < deg x p + 1 ∧ ab.2 < deg x q + 1)),
      coeffx x ab.1 p * coeffx x ab.2 q = 0 := by
    apply Finset.sum_eq_zero
    intro ab hab
    rw [Finset.mem_filter] at hab
    rcases not_and_or.mp hab.2 with h1 | h2
    · rw [coeffx_above (p := p) (by omega), zero_mul]
    · rw [coeffx_above (p := q) (by omega), mul_zero]
  rw [hzero, add_zero]
  rw [← Finset.sum_filter (p := fun ab : ℕ × ℕ => ab.1 + ab.2 = k)]
  congr 1
  ext ⟨a, b⟩
  simp [Finset.mem_antidiagonal, Finset.mem_range, and_comm]

theorem deg_mul {x : α} {p q : Poly α} (hp : p ≠ 0) (hq : q ≠ 0) :
    deg x (p * q) = deg x p + deg x q := by
  apply le_antisymm
  · rw [deg_le_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
    by_contra hlt
    apply hd
    apply Finset.sum_eq_zero
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    have hsum : ab.1 x + ab.2 x = d x := by
      simpa using congrArg (fun f : α →₀ ℕ => f x) hab
    by_cases h1 : ab.1 x ≤ deg x p
    · have h2 : ¬ ab.2 x ≤ deg x q := by omega
      have h0 : q.coeff ab.2 = 0 := by
        by_contra hc; exact h2 (le_deg_of_coeff_ne_zero (x := x) hc)
      simp [h0]
    · have h0 : p.coeff ab.1 = 0 := by
        by_contra hc; exact h1 (le_deg_of_coeff_ne_zero (x := x) hc)
      simp [h0]
  · have htop : coeffx x (deg x p + deg x q) (p * q) = lcx x p * lcx x q := by
      rw [coeffx_mul]
      rw [Finset.sum_eq_single (deg x p, deg x q)]
      · rfl
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        have : ab.1 > deg x p ∨ ab.2 > deg x q := by
          by_contra h
          push Not at h
          apply hne
          exact Prod.ext (by omega) (by omega)
        rcases this with h1 | h2
        · rw [coeffx_above h1, zero_mul]
        · rw [coeffx_above h2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : deg x p + deg x q = deg x p + deg x q)) hnot
    have hne : coeffx x (deg x p + deg x q) (p * q) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero (lcx_ne_zero hp) (lcx_ne_zero hq)
    by_contra hlt
    exact hne (coeffx_above (by omega))

theorem lcx_mul (x : α) (p q : Poly α) :
    lcx x (p * q) = lcx x p * lcx x q := by
  by_cases hp : p = 0
  · subst hp; simp [lcx]
  by_cases hq : q = 0
  · subst hq; simp [lcx]
  rw [lcx, deg_mul hp hq, coeffx_mul]
  rw [Finset.sum_eq_single (deg x p, deg x q)]
  · rfl
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    have : ab.1 > deg x p ∨ ab.2 > deg x q := by
      by_contra h
      push Not at h
      exact hne (Prod.ext (by omega) (by omega))
    rcases this with h1 | h2
    · rw [coeffx_above h1, zero_mul]
    · rw [coeffx_above h2, mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : deg x p + deg x q = deg x p + deg x q)) hnot

theorem deg_le_of_dvd {x : α} {p q : Poly α} (hq : q ≠ 0) (hdvd : p ∣ q) :
    deg x p ≤ deg x q := by
  obtain ⟨r, rfl⟩ := hdvd
  have hp : p ≠ 0 := left_ne_zero_of_mul hq
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  rw [deg_mul hp hr]; omega

theorem dvd_coeffx {x : α} {k : ℕ} {s p : Poly α} (hs : deg x s = 0) (hdvd : s ∣ p) :
    s ∣ coeffx x k p := by
  obtain ⟨r, rfl⟩ := hdvd
  rw [coeffx_mul_of_deg_eq_zero hs]
  exact dvd_mul_right s _

theorem dvd_of_dvd_coeffx {x : α} {s p : Poly α} (h : ∀ k, s ∣ coeffx x k p) : s ∣ p := by
  rw [sum_coeffx_mul_X_pow x p]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (h k) _

end CoeffX

/-! ### Variable sets (`Over`) -/

section Over

variable {α : Type _} [DecidableEq α]

/-- All variables of `p` belong to `vs`. -/
def Over (vs : List α) (p : Poly α) : Prop :=
  ∀ y, y ∉ vs → deg y p = 0

omit [DecidableEq α] in
theorem over_zero (vs : List α) : Over vs 0 := fun _ _ => by simp [deg]

theorem over_const (vs : List α) (c : ℤ) : Over vs (MvPolynomial.C c) := fun y _ => by
  rw [deg_eq_zero_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hd
  by_cases h : d = 0
  · subst h; simp
  · simp [Ne.symm h] at hd

theorem over_add {vs : List α} {p q : Poly α} (hp : Over vs p) (hq : Over vs q) :
    Over vs (p + q) := fun y hy => by
  rw [deg_eq_zero_iff]
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact (deg_eq_zero_iff y p).mp (hp y hy) d h
  · exact (deg_eq_zero_iff y q).mp (hq y hy) d h

omit [DecidableEq α] in
theorem over_neg {vs : List α} {p : Poly α} (hp : Over vs p) : Over vs (-p) := fun y hy => by
  rw [deg_eq_zero_iff]
  intro d hd
  rw [MvPolynomial.support_neg] at hd
  exact (deg_eq_zero_iff y p).mp (hp y hy) d hd

theorem over_sub {vs : List α} {p q : Poly α} (hp : Over vs p) (hq : Over vs q) :
    Over vs (p - q) := by
  rw [sub_eq_add_neg]; exact over_add hp (over_neg hq)

theorem over_mul {vs : List α} {p q : Poly α} (hp : Over vs p) (hq : Over vs q) :
    Over vs (p * q) := fun y hy => by
  by_cases hp0 : p = 0
  · subst hp0; simp [deg]
  by_cases hq0 : q = 0
  · subst hq0; simp [deg]
  rw [deg_mul hp0 hq0, hp y hy, hq y hy]

omit [DecidableEq α] in
theorem over_X_pow {vs : List α} {x : α} (hx : x ∈ vs) (e : ℕ) :
    Over vs (MvPolynomial.X x ^ e) := fun y hy => by
  rw [MvPolynomial.X_pow_eq_monomial, deg_eq_zero_iff]
  intro d hd
  have := MvPolynomial.support_monomial_subset hd
  simp only [Finset.mem_singleton] at this
  subst this
  exact Finsupp.single_eq_of_ne (fun h => hy (h ▸ hx))

theorem over_coeffx {x : α} {vs : List α} {p : Poly α} (hp : Over (x :: vs) p) (k : ℕ) :
    Over vs (coeffx x k p) := fun y hy => by
  by_cases hyx : y = x
  · subst hyx; exact deg_coeffx y k p
  · rw [deg_eq_zero_iff]
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_coeffx] at hd
    split_ifs at hd with hdx
    · have := (deg_eq_zero_iff y p).mp (hp y (by simp [hyx, hy])) _ (MvPolynomial.mem_support_iff.mpr hd)
      simpa [Finsupp.single_eq_of_ne hyx] using this
    · exact absurd rfl hd

theorem over_lcx {x : α} {vs : List α} {p : Poly α} (hp : Over (x :: vs) p) :
    Over vs (lcx x p) :=
  over_coeffx hp (deg x p)

omit [DecidableEq α] in
theorem over_cons {x : α} {vs : List α} {p : Poly α} (hp : Over vs p) :
    Over (x :: vs) p := fun y hy => hp y (fun h => hy (List.mem_cons_of_mem _ h))

theorem over_free {x : α} {vs : List α} {s : Poly α} (hs : Over (x :: vs) s) (hx : deg x s = 0) :
    Over vs s := fun y hy => by
  by_cases hyx : y = x
  · subst hyx; exact hx
  · exact hs y (by simp [hyx, hy])

theorem over_nil {p : Poly α} (hp : Over [] p) : p = MvPolynomial.C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; rw [MvPolynomial.coeff_C, ite_eq_left rfl]
  · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, m y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hm (Finsupp.ext fun y => hall y)
    exact hy ((deg_eq_zero_iff y p).mp (hp y List.not_mem_nil) m (MvPolynomial.mem_support_iff.mpr hne))

theorem over_dvd {vs : List α} {p q : Poly α} (hq : Over vs q) (hq0 : q ≠ 0) (hdvd : p ∣ q) :
    Over vs p := fun y hy =>
  Nat.eq_zero_of_le_zero ((deg_le_of_dvd hq0 hdvd).trans_eq (hq y hy))

theorem over_of_vars {vs : List α} {p : Poly α} (h : ∀ y ∈ p.vars, y ∈ vs) : Over vs p := by
  intro y hy
  rw [deg_eq_zero_iff]
  intro d hd
  by_contra hdy
  have : y ∈ p.vars := by
    rw [Poly.mem_vars_iff]
    exact ⟨d.toMultiset, Poly.mem_monos.mpr (by simpa using MvPolynomial.mem_support_iff.mp hd),
      by simpa [Finsupp.mem_toMultiset] using hdy⟩
  exact hy (h y this)

end Over

/-! ### Primitivity and Gauss's lemma via Mathlib's UFD -/

section Gauss

variable {α : Type _} [DecidableEq α]

/-- `f` is primitive in variable `x`: nonzero and no non-unit free of `x` divides it. -/
def Prim (x : α) (f : Poly α) : Prop :=
  f ≠ 0 ∧ ∀ u : Poly α, deg x u = 0 → u ∣ f → IsUnit u

theorem gauss_prime {x : α} {p f g : Poly α} (hp : Prime p) (hpx : deg x p = 0)
    (hf : Prim x f) (hdvd : p ∣ f * g) : p ∣ g := by
  by_contra hndvd
  have hf_not : ¬ (p ∣ f) := fun h => hp.not_isUnit (hf.2 p hpx h)
  have hex_f : ∃ i, ¬ (p ∣ coeffx x i f) := by
    by_contra hall
    push Not at hall
    exact hf_not (dvd_of_dvd_coeffx hall)
  have hex_g : ∃ j, ¬ (p ∣ coeffx x j g) := by
    by_contra hall
    push Not at hall
    exact hndvd (dvd_of_dvd_coeffx hall)
  classical
  let i := Nat.find hex_f
  let j := Nat.find hex_g
  have hi : ¬ (p ∣ coeffx x i f) := Nat.find_spec hex_f
  have hj : ¬ (p ∣ coeffx x j g) := Nat.find_spec hex_g
  have hi_min : ∀ a < i, p ∣ coeffx x a f := fun a ha => by
    have := Nat.find_min hex_f ha; push Not at this; exact this
  have hj_min : ∀ b < j, p ∣ coeffx x b g := fun b hb => by
    have := Nat.find_min hex_g hb; push Not at this; exact this
  have hsum : p ∣ coeffx x (i + j) (f * g) := dvd_coeffx hpx hdvd
  rw [coeffx_mul] at hsum
  have hrest : p ∣ ∑ ab ∈ (Finset.antidiagonal (i + j)).erase (i, j),
      coeffx x ab.1 f * coeffx x ab.2 g := by
    apply Finset.dvd_sum
    intro ab hab
    rw [Finset.mem_erase, Finset.mem_antidiagonal] at hab
    have : ab.1 < i ∨ ab.2 < j := by
      by_contra h; push Not at h
      exact hab.1 (Prod.ext (by omega) (by omega))
    rcases this with h1 | h2
    · exact dvd_mul_of_dvd_left (hi_min ab.1 h1) _
    · exact dvd_mul_of_dvd_right (hj_min ab.2 h2) _
  have hmem : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
  rw [← Finset.add_sum_erase _ _ hmem] at hsum
  have hterm : p ∣ coeffx x i f * coeffx x j g := (dvd_add_left hrest).mp hsum
  rcases hp.dvd_or_dvd hterm with h | h
  · exact hi h
  · exact hj h

theorem gauss_gen {x : α} {d f g : Poly α} (hdx : deg x d = 0) (hf : Prim x f)
    (hdvd : d ∣ f * g) : d ∣ g := by
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨r, hr⟩ := hdvd
    rw [zero_mul] at hr
    rcases mul_eq_zero.mp hr with h1 | h2
    · exact absurd h1 hf.1
    · rw [h2]
  · induction d using UniqueFactorizationMonoid.induction_on_prime generalizing g with
    | h₁ => exact absurd rfl hd0
    | h₂ u hu => exact hu.dvd
    | h₃ a p ha0 hp ih =>
      have hne : p * a ≠ 0 := mul_ne_zero hp.ne_zero ha0
      have hpx : deg x p = 0 :=
        Nat.eq_zero_of_le_zero ((deg_le_of_dvd hne (dvd_mul_right p a)).trans_eq hdx)
      have hax : deg x a = 0 :=
        Nat.eq_zero_of_le_zero ((deg_le_of_dvd hne (dvd_mul_left a p)).trans_eq hdx)
      have hp_dvd : p ∣ g := gauss_prime hp hpx hf (dvd_trans (dvd_mul_right p a) hdvd)
      obtain ⟨g', rfl⟩ := hp_dvd
      have ha_dvd : a ∣ f * g' := by
        obtain ⟨r, hr⟩ := hdvd
        refine ⟨r, ?_⟩
        apply mul_left_cancel₀ hp.ne_zero
        calc p * (f * g') = f * (p * g') := by ring
          _ = p * a * r := hr
          _ = p * (a * r) := by ring
      exact mul_dvd_mul_left p (ih hax ha_dvd ha0)

theorem prim_dvd_mul {x : α} {h c a : Poly α} (hh : Prim x h) (hcx : deg x c = 0)
    (hc0 : c ≠ 0) (hdvd : h ∣ c * a) : h ∣ a := by
  obtain ⟨r, hr⟩ := hdvd
  have hc_dvd : c ∣ r := gauss_gen hcx hh ⟨a, by rw [← hr, mul_comm]⟩
  obtain ⟨q, rfl⟩ := hc_dvd
  refine ⟨q, ?_⟩
  apply mul_left_cancel₀ hc0
  calc c * a = h * (c * q) := hr
    _ = c * (h * q) := by ring

end Gauss

/-! ### Pure PRS and GCD algorithms -/

section PureAlgs

variable {α : Type _} [LinearOrder α]

/-- Pseudo-remainder loop matching `HL.polyPremLoop`. -/
noncomputable def premLoop (x : α) (b : Poly α) (d : ℕ) (l : Poly α) :
    ℕ → Poly α → Poly α
  | 0, r => r
  | fuel + 1, r =>
    if r = 0 ∨ deg x r < d then r
    else
      let k := deg x r - d
      let t := lcx x r * MvPolynomial.X x ^ k
      premLoop x b d l fuel (l * r - t * b)

/-- Pseudo-remainder of `a` by `b` in variable `x`. -/
noncomputable def prem (x : α) (a b : Poly α) : Poly α :=
  premLoop x b (deg x b) (lcx x b) (deg x a + 1) a

/-- Exact division loop at level `x`, given division `dv` one level below. -/
noncomputable def divLoop (dv : Poly α → Poly α → Poly α) (x : α) (g : Poly α)
    (d : ℕ) (l : Poly α) : ℕ → Poly α → Poly α → Poly α
  | 0, _, q => q
  | fuel + 1, r, q =>
    if r = 0 then q
    else
      let k := deg x r - d
      let c := dv (lcx x r) l * MvPolynomial.X x ^ k
      divLoop dv x g d l fuel (r - c * g) (q + c)

/-- Exact division at level `x`. -/
noncomputable def divLvl (dv : Poly α → Poly α → Poly α) (x : α) (p g : Poly α) : Poly α :=
  divLoop dv x g (deg x g) (lcx x g) (deg x p + 1) p 0

/-- Content loop at level `x`, given GCD `gc` one level below. -/
noncomputable def contLoop (gc : Poly α → Poly α → Poly α) (x : α) (p : Poly α) :
    ℕ → ℕ → Poly α
  | _, 0 => 0
  | i, n + 1 => gc (coeffx x i p) (contLoop gc x p (i + 1) n)

/-- Content of `p` in variable `x`. -/
noncomputable def cont (gc : Poly α → Poly α → Poly α) (x : α) (p : Poly α) : Poly α :=
  contLoop gc x p 0 (deg x p + 1)

/-- Primitive part of `p` in variable `x`. -/
noncomputable def pp (gc dv : Poly α → Poly α → Poly α) (x : α) (p : Poly α) : Poly α :=
  divLvl dv x p (cont gc x p)

/-- Primitive PRS loop at level `x`. -/
noncomputable def prs (gc dv : Poly α → Poly α → Poly α) (x : α) :
    ℕ → Poly α → Poly α → Poly α
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if b = 0 then a
    else
      let r := prem x a b
      prs gc dv x fuel b (divLvl dv x r (cont gc x r))

/-- GCD at level `x`. -/
noncomputable def gcdLvl (gc dv : Poly α → Poly α → Poly α) (x : α) (p q : Poly α) : Poly α :=
  if p = 0 then q
  else if q = 0 then p
  else
    let cp := cont gc x p
    let cq := cont gc x q
    let a := divLvl dv x p cp
    let b := divLvl dv x q cq
    let da := deg x a
    let db := deg x b
    let g := if da < db then prs gc dv x (da + 2) b a else prs gc dv x (db + 2) a b
    gc cp cq * g

/-- Euclidean GCD on integers using `tmod` (matching HeapLang `intGcd`). -/
def intGcd (a b : ℤ) : ℤ :=
  if b = 0 then if a < 0 then -a else a
  else intGcd b (a.tmod b)
termination_by b.natAbs
decreasing_by
  rw [Int.natAbs_tmod]
  exact Nat.mod_lt _ (Int.natAbs_pos.mpr ‹b ≠ 0›)

/-- Multivariate exact division recurring on a list of variables `vs`. -/
noncomputable def divVs : List α → Poly α → Poly α → Poly α
  | [], p, q => MvPolynomial.C ((p.coeff 0).tdiv (q.coeff 0))
  | x :: vs, p, q => divLvl (divVs vs) x p q

/-- Multivariate GCD recurring on a list of variables `vs`. -/
noncomputable def gcdVs : List α → Poly α → Poly α → Poly α
  | [], p, q => MvPolynomial.C (intGcd (p.coeff 0) (q.coeff 0))
  | x :: vs, p, q => gcdLvl (gcdVs vs) (divVs vs) x p q

/-- Checked cancellation of a common factor `g` and canonical sign normalization. -/
noncomputable def cancelWith (g p q p' q' : Poly α) : Poly α × Poly α :=
  if g * p' = p ∧ g * q' = q then
    if Poly.firstNeg q' then (-p', -q') else (p', q')
  else (p, q)

/-- Full cancellation of `(p, q)` using variable list `vs`. -/
noncomputable def cancelVs (vs : List α) (p q : Poly α) : Poly α × Poly α :=
  let g := gcdVs vs p q
  cancelWith g p q (divVs vs p g) (divVs vs q g)

/-! ### Correctness of pure PRS and GCD -/

/-- Specification of GCD and exact division over variable list `vs`. -/
def GcdSpec (vs : List α) (gc dv : Poly α → Poly α → Poly α) : Prop :=
  (∀ p q, Over vs p → Over vs q →
    Over vs (gc p q) ∧ gc p q ∣ p ∧ gc p q ∣ q ∧
    ∀ u, u ∣ p → u ∣ q → u ∣ gc p q) ∧
  (∀ p g, Over vs p → Over vs g → g ≠ 0 → g ∣ p → g * dv p g = p)

private theorem intGcd_eq_natGcd (a b : ℤ) : intGcd a b = (Int.gcd a b : ℤ) := by
  induction hn : b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    rw [intGcd]
    by_cases hb : b = 0
    · subst hb
      simp only [ite_true, Int.gcd_zero_right]
      cases a with
      | ofNat k => simp
      | negSucc k =>
        have hlt : Int.negSucc k < 0 := Int.negSucc_lt_zero k
        simp only [hlt, ite_true]
        omega
    · simp only [hb, ite_false]
      have hlt : (a.tmod b).natAbs < n := by
        rw [← hn, Int.natAbs_tmod]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb)
      rw [ih _ hlt b (a.tmod b) rfl]
      congr 1
      have hdvd : ∀ d : ℕ, (d : ℤ) ∣ a ∧ (d : ℤ) ∣ b ↔ (d : ℤ) ∣ b ∧ (d : ℤ) ∣ a.tmod b := by
        intro d
        have hdiv := Int.mul_tdiv_add_tmod a b
        constructor
        · rintro ⟨ha, hb'⟩
          refine ⟨hb', ?_⟩
          have : a.tmod b = a - b * a.tdiv b := by omega
          rw [this]; exact dvd_sub ha (dvd_mul_of_dvd_left hb' _)
        · rintro ⟨hb', hr⟩
          refine ⟨?_, hb'⟩
          rw [← hdiv]; exact dvd_add (dvd_mul_of_dvd_left hb' _) hr
      apply Nat.dvd_antisymm
      · rw [← Int.natCast_dvd_natCast]
        exact Int.dvd_coe_gcd ((hdvd _).mpr ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩).1
          ((hdvd _).mpr ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩).2
      · rw [← Int.natCast_dvd_natCast]
        exact Int.dvd_coe_gcd ((hdvd _).mp ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩).1
          ((hdvd _).mp ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩).2

private theorem coeff_zero_C (c : ℤ) : (MvPolynomial.C c : Poly α).coeff 0 = c := by
  rw [MvPolynomial.coeff_C, ite_eq_left rfl]

private theorem dvd_C_iff {a b : ℤ} :
    (MvPolynomial.C a : Poly α) ∣ MvPolynomial.C b ↔ a ∣ b := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.coeff 0, ?_⟩
    have := congrArg (fun p : Poly α => p.coeff 0) hr
    rw [coeff_zero_C, MvPolynomial.coeff_C_mul] at this
    exact this
  · rintro ⟨k, rfl⟩
    exact ⟨MvPolynomial.C k, by simp⟩

private theorem gcdSpec_nil : GcdSpec ([] : List α) (gcdVs []) (divVs []) := by
  constructor
  · intro p q hp hq
    rw [over_nil hp, over_nil hq]
    simp only [gcdVs, coeff_zero_C, intGcd_eq_natGcd]
    refine ⟨over_const [] _, dvd_C_iff.mpr (Int.gcd_dvd_left _ _),
      dvd_C_iff.mpr (Int.gcd_dvd_right _ _), ?_⟩
    intro u hup huq
    by_cases h0 : p.coeff 0 = 0 ∧ q.coeff 0 = 0
    · simp [h0.1, h0.2]
    · have hu_over : Over [] u := by
        by_cases hp0 : p.coeff 0 = 0
        · have hq0 : (MvPolynomial.C (q.coeff 0) : Poly α) ≠ 0 := by
            intro h
            have := congrArg (fun r : Poly α => r.coeff 0) h
            rw [coeff_zero_C] at this
            simp only [AddMonoidAlgebra.coeff_zero] at this
            exact h0 ⟨hp0, this⟩
          exact over_dvd (over_const [] _) hq0 huq
        · have hp0' : (MvPolynomial.C (p.coeff 0) : Poly α) ≠ 0 := by
            intro h
            have := congrArg (fun r : Poly α => r.coeff 0) h
            rw [coeff_zero_C] at this
            simp only [AddMonoidAlgebra.coeff_zero] at this
            exact hp0 this
          exact over_dvd (over_const [] _) hp0' hup
      rw [over_nil hu_over] at hup huq ⊢
      exact dvd_C_iff.mpr (Int.dvd_coe_gcd (dvd_C_iff.mp hup) (dvd_C_iff.mp huq))
  · intro p g hp hg hg0 hdvd
    rw [over_nil hg] at hg0 hdvd ⊢
    rw [over_nil hp] at hdvd ⊢
    simp only [divVs, coeff_zero_C]
    rw [← map_mul]
    congr 1
    obtain ⟨k, hk⟩ := dvd_C_iff.mp hdvd
    have hgc : g.coeff 0 ≠ 0 := fun h => hg0 (by simp [h])
    rw [hk, Int.mul_tdiv_cancel_left _ hgc]

section LevelStep

variable {x : α} {vs : List α} {gc dv : Poly α → Poly α → Poly α}
variable (hspec : GcdSpec vs gc dv)
include hspec

private theorem contLoop_spec {p : Poly α} (hp : Over (x :: vs) p) (i n : ℕ) :
    Over vs (contLoop gc x p i n) ∧
    (∀ k, i ≤ k → k < i + n → contLoop gc x p i n ∣ coeffx x k p) ∧
    (∀ u, (∀ k, i ≤ k → k < i + n → u ∣ coeffx x k p) → u ∣ contLoop gc x p i n) := by
  induction n generalizing i with
  | zero =>
    refine ⟨over_zero vs, fun k h1 h2 => by omega, fun u _ => dvd_zero u⟩
  | succ n ih =>
    obtain ⟨hov, hdvd, huni⟩ := ih (i + 1)
    obtain ⟨hg_ov, hg_l, hg_r, hg_uni⟩ := hspec.1 (coeffx x i p) (contLoop gc x p (i + 1) n)
      (over_coeffx hp i) hov
    refine ⟨hg_ov, ?_, ?_⟩
    · intro k h1 h2
      by_cases hki : k = i
      · subst hki; exact hg_l
      · exact dvd_trans hg_r (hdvd k (by omega) (by omega))
    · intro u hu
      exact hg_uni u (hu i le_rfl (by omega)) (huni u fun k h1 h2 => hu k (by omega) (by omega))

private theorem cont_spec {p : Poly α} (hp : Over (x :: vs) p) :
    Over vs (cont gc x p) ∧
    (∀ k, cont gc x p ∣ coeffx x k p) ∧
    cont gc x p ∣ p ∧
    (∀ u, deg x u = 0 → u ∣ p → u ∣ cont gc x p) := by
  obtain ⟨hov, hdvd, huni⟩ := contLoop_spec hspec hp 0 (deg x p + 1)
  have hall : ∀ k, cont gc x p ∣ coeffx x k p := fun k => by
    by_cases hk : k < deg x p + 1
    · exact hdvd k (Nat.zero_le _) (by simpa using hk)
    · rw [coeffx_above (by omega)]; exact dvd_zero _
  refine ⟨hov, hall, dvd_of_dvd_coeffx hall, fun u hux hup => ?_⟩
  exact huni u fun k _ _ => dvd_coeffx hux hup

private theorem divLoop_spec {g : Poly α} (hg : Over (x :: vs) g) (hg0 : g ≠ 0) :
    ∀ fuel r q, Over (x :: vs) r → g ∣ r → (r ≠ 0 → deg x r < fuel) →
      g * divLoop dv x g (deg x g) (lcx x g) fuel r q = g * q + r := by
  intro fuel
  induction fuel with
  | zero =>
    intro r q _ _ hdeg
    have hr0 : r = 0 := by by_contra h; exact Nat.not_lt_zero _ (hdeg h)
    subst hr0; simp [divLoop]
  | succ fuel ih =>
    intro r q hr hdvd hdeg
    simp only [divLoop]
    split_ifs with hr0
    · subst hr0; simp
    · have hle : deg x g ≤ deg x r := deg_le_of_dvd hr0 hdvd
      have hlc_dvd : lcx x g ∣ lcx x r := by
        obtain ⟨s, rfl⟩ := hdvd
        rw [lcx_mul]; exact dvd_mul_right _ _
      have hlc_mul : lcx x g * dv (lcx x r) (lcx x g) = lcx x r :=
        hspec.2 (lcx x r) (lcx x g) (over_lcx hr) (over_lcx hg) (lcx_ne_zero hg0) hlc_dvd
      let k := deg x r - deg x g
      let c := dv (lcx x r) (lcx x g) * MvPolynomial.X x ^ k
      have hdv_ov : Over vs (dv (lcx x r) (lcx x g)) := by
        have hlc_r_ne : lcx x r ≠ 0 := lcx_ne_zero hr0
        have : lcx x g * dv (lcx x r) (lcx x g) = lcx x r := hlc_mul
        exact over_dvd (over_lcx hr) hlc_r_ne ⟨lcx x g, by rw [mul_comm, this]⟩
      have hdv_deg : deg x (dv (lcx x r) (lcx x g)) = 0 := by
        have hlc_r_ne : lcx x r ≠ 0 := lcx_ne_zero hr0
        exact Nat.eq_zero_of_le_zero
          ((deg_le_of_dvd hlc_r_ne ⟨lcx x g, by rw [mul_comm, hlc_mul]⟩).trans_eq (deg_lcx x r))
      have hc_ov : Over (x :: vs) c :=
        over_mul (over_cons hdv_ov) (over_X_pow List.mem_cons_self k)
      have hr'_ov : Over (x :: vs) (r - c * g) := over_sub hr (over_mul hc_ov hg)
      have hr'_dvd : g ∣ r - c * g := dvd_sub hdvd (dvd_mul_left g c)
      have hr'_deg : r - c * g ≠ 0 → deg x (r - c * g) < fuel := by
        intro hne
        have hlt : deg x (r - c * g) < deg x r := by
          have hle_deg : deg x (r - c * g) ≤ deg x r := by
            have hcg_deg : deg x (c * g) ≤ deg x r := by
              by_cases hcg0 : c * g = 0
              · rw [hcg0]; simp [deg]
              · have hc0 : c ≠ 0 := left_ne_zero_of_mul hcg0
                have hdv0 : dv (lcx x r) (lcx x g) ≠ 0 := left_ne_zero_of_mul hc0
                have hX0 : (MvPolynomial.X x : Poly α) ^ k ≠ 0 := pow_ne_zero k (MvPolynomial.X_ne_zero x)
                have hXdeg : deg x ((MvPolynomial.X x : Poly α) ^ k) = k := by
                  rw [MvPolynomial.X_pow_eq_monomial, deg, MvPolynomial.degreeOf_eq_sup]
                  simp [MvPolynomial.support_monomial]
                rw [deg_mul hc0 hg0, deg_mul hdv0 hX0, hdv_deg, hXdeg]; omega
            rw [deg_le_iff]
            intro d hd
            rw [sub_eq_add_neg] at hd
            rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
            · exact (deg_le_iff x r (deg x r)).mp le_rfl d h1
            · rw [MvPolynomial.support_neg] at h2
              exact (deg_le_iff x (c * g) (deg x r)).mp hcg_deg d h2
          have htop0 : coeffx x (deg x r) (r - c * g) = 0 := by
            rw [coeffx_sub]
            have hcg_top : coeffx x (deg x r) (c * g) = lcx x r := by
              have hrearr : c * g = (dv (lcx x r) (lcx x g) * g) * MvPolynomial.X x ^ k := by
                dsimp [c]; ring
              rw [hrearr, coeffx_mul_X_pow, ite_eq_left (by omega),
                  coeffx_mul_of_deg_eq_zero hdv_deg]
              have : deg x r - k = deg x g := by omega
              rw [this]
              change dv (lcx x r) (lcx x g) * lcx x g = lcx x r
              rw [mul_comm, hlc_mul]
            rw [hcg_top]; exact sub_self _
          by_contra hge
          have heq : deg x (r - c * g) = deg x r := by omega
          exact lcx_ne_zero hne (by rw [lcx, heq, htop0])
        have := hdeg hr0
        omega
      have := ih (r - c * g) (q + c) hr'_ov hr'_dvd hr'_deg
      calc g * divLoop dv x g (deg x g) (lcx x g) fuel (r - c * g) (q + c)
          = g * (q + c) + (r - c * g) := this
        _ = g * q + r := by ring

private theorem divLvl_spec {p g : Poly α} (hp : Over (x :: vs) p) (hg : Over (x :: vs) g)
    (hg0 : g ≠ 0) (hdvd : g ∣ p) :
    g * divLvl dv x p g = p := by
  have := divLoop_spec hspec hg hg0 (deg x p + 1) p 0 hp hdvd (fun _ => Nat.lt_succ_self _)
  simpa [divLvl] using this

private theorem pp_spec {p : Poly α} (hp : Over (x :: vs) p) :
    p = cont gc x p * pp gc dv x p := by
  by_cases hp0 : p = 0
  · subst hp0
    have hcont0 : cont gc x 0 = 0 := by
      have ⟨_, hall, _, _⟩ := cont_spec hspec (over_zero (x :: vs))
      have h0 : (0 : Poly α) ∣ cont gc x 0 :=
        (cont_spec hspec (over_zero (x :: vs))).2.2.2 0 (by simp [deg]) (dvd_zero 0)
      exact zero_dvd_iff.mp h0
    rw [hcont0, zero_mul]
  · obtain ⟨hcov, _, hcdvd, _⟩ := cont_spec hspec hp
    have hc0 : cont gc x p ≠ 0 := fun h => hp0 (zero_dvd_iff.mp (h ▸ hcdvd))
    exact (divLvl_spec hspec hp (over_cons hcov) hc0 hcdvd).symm

private theorem pp_prim {p : Poly α} (hp : Over (x :: vs) p) (hp0 : p ≠ 0) :
    Prim x (pp gc dv x p) := by
  have hpp := pp_spec hspec hp
  have hc0 : cont gc x p ≠ 0 := fun h => hp0 (by rw [hpp, h, zero_mul])
  have hpp0 : pp gc dv x p ≠ 0 := fun h => hp0 (by rw [hpp, h, mul_zero])
  refine ⟨hpp0, fun u hux hup => ?_⟩
  obtain ⟨r, hr⟩ := hup
  have hcu_dvd : cont gc x p * u ∣ p :=
    ⟨r, by calc p = cont gc x p * pp gc dv x p := hpp
              _ = cont gc x p * (u * r) := by rw [hr]
              _ = cont gc x p * u * r := by ring⟩
  have hcx : deg x (cont gc x p) = 0 := by
    obtain ⟨hcov, _, _, _⟩ := cont_spec hspec hp
    by_cases hxv : x ∈ vs
    · have : ∀ k, cont gc x p ∣ coeffx x k p := (cont_spec hspec hp).2.1
      have hlc : lcx x p ≠ 0 := lcx_ne_zero hp0
      exact Nat.eq_zero_of_le_zero ((deg_le_of_dvd hlc (this (deg x p))).trans_eq (deg_lcx x p))
    · exact hcov x hxv
  have hcu_deg : deg x (cont gc x p * u) = 0 := by
    by_cases hu0 : u = 0
    · subst hu0; simp [deg]
    · rw [deg_mul hc0 hu0, hcx, hux]
  have hcu_dvd_c : cont gc x p * u ∣ cont gc x p :=
    (cont_spec hspec hp).2.2.2 _ hcu_deg hcu_dvd
  obtain ⟨w, hw⟩ := hcu_dvd_c
  have huw : u * w = 1 := by
    apply mul_left_cancel₀ hc0
    calc cont gc x p * (u * w) = cont gc x p * u * w := by ring
      _ = cont gc x p := hw.symm
      _ = cont gc x p * 1 := (mul_one _).symm
  exact isUnit_iff_exists_inv.mpr ⟨w, huw⟩

omit hspec in
private theorem premLoop_spec {b : Poly α} (hb : Over (x :: vs) b) (hb0 : b ≠ 0) :
    ∀ fuel r, Over (x :: vs) r → (r ≠ 0 → deg x r < deg x b + fuel) →
      let res := premLoop x b (deg x b) (lcx x b) fuel r
      Over (x :: vs) res ∧ (res = 0 ∨ deg x res < deg x b) ∧
      ∃ e q, Over (x :: vs) q ∧ lcx x b ^ e * r = q * b + res := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hr hdeg
    simp only [premLoop]
    refine ⟨hr, ?_, 0, 0, over_zero _, by simp⟩
    by_cases hr0 : r = 0
    · exact .inl hr0
    · exact .inr (by have := hdeg hr0; omega)
  | succ fuel ih =>
    intro r hr hdeg
    simp only [premLoop]
    split_ifs with hstop
    · refine ⟨hr, hstop, 0, 0, over_zero _, by simp⟩
    · push Not at hstop
      obtain ⟨hr0, hge⟩ := hstop
      let k := deg x r - deg x b
      let t := lcx x r * MvPolynomial.X x ^ k
      let r' := lcx x b * r - t * b
      have ht_ov : Over (x :: vs) t :=
        over_mul (over_cons (over_lcx hr)) (over_X_pow List.mem_cons_self k)
      have hr'_ov : Over (x :: vs) r' :=
        over_sub (over_mul (over_cons (over_lcx hb)) hr) (over_mul ht_ov hb)
      have hr'_deg : r' ≠ 0 → deg x r' < deg x b + fuel := by
        intro hne
        have hlt : deg x r' < deg x r := by
          have hle_deg : deg x r' ≤ deg x r := by
            have h1 : deg x (lcx x b * r) ≤ deg x r := by
              rw [deg_mul (lcx_ne_zero hb0) hr0, deg_lcx, zero_add]
            have h2 : deg x (t * b) ≤ deg x r := by
              by_cases htb : t * b = 0
              · rw [htb]; simp [deg]
              · have ht0 : t ≠ 0 := left_ne_zero_of_mul htb
                have hX0 : (MvPolynomial.X x : Poly α) ^ k ≠ 0 := pow_ne_zero k (MvPolynomial.X_ne_zero x)
                have hXdeg : deg x ((MvPolynomial.X x : Poly α) ^ k) = k := by
                  rw [MvPolynomial.X_pow_eq_monomial, deg, MvPolynomial.degreeOf_eq_sup]
                  simp [MvPolynomial.support_monomial]
                rw [deg_mul ht0 hb0, deg_mul (lcx_ne_zero hr0) hX0, deg_lcx, hXdeg]; omega
            rw [deg_le_iff]
            intro d hd
            dsimp only [r'] at hd
            rw [sub_eq_add_neg] at hd
            rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with ha | hneg
            · exact (deg_le_iff x _ _).mp h1 d ha
            · rw [MvPolynomial.support_neg] at hneg
              exact (deg_le_iff x _ _).mp h2 d hneg
          have htop0 : coeffx x (deg x r) r' = 0 := by
            dsimp [r']
            rw [coeffx_sub, coeffx_mul_of_deg_eq_zero (deg_lcx x b)]
            have htb_top : coeffx x (deg x r) (t * b) = lcx x b * lcx x r := by
              have hrearr : t * b = (lcx x r * b) * MvPolynomial.X x ^ k := by dsimp [t]; ring
              rw [hrearr, coeffx_mul_X_pow, ite_eq_left (by omega),
                  coeffx_mul_of_deg_eq_zero (deg_lcx x r)]
              have : deg x r - k = deg x b := by omega
              rw [this]; change lcx x r * lcx x b = lcx x b * lcx x r; ring
            rw [htb_top]; exact sub_self _
          by_contra hge'
          have heq : deg x r' = deg x r := by omega
          exact lcx_ne_zero hne (by rw [lcx, heq, htop0])
        have := hdeg hr0
        omega
      obtain ⟨hov, hlt, e, q, hq_ov, heq⟩ := ih r' hr'_ov hr'_deg
      have hpow_ov : Over (x :: vs) (lcx x b ^ e) := by
        clear heq
        induction e with
        | zero => simpa using over_const (x :: vs) 1
        | succ e ihe => rw [pow_succ]; exact over_mul ihe (over_cons (over_lcx hb))
      refine ⟨hov, hlt, e + 1, lcx x b ^ e * t + q,
        over_add (over_mul hpow_ov ht_ov) hq_ov, ?_⟩
      calc lcx x b ^ (e + 1) * r
          = lcx x b ^ e * (lcx x b * r) := by ring
        _ = lcx x b ^ e * (r' + t * b) := by dsimp [r']; ring
        _ = lcx x b ^ e * r' + lcx x b ^ e * t * b := by ring
        _ = (q * b + premLoop x b (deg x b) (lcx x b) fuel r') + lcx x b ^ e * t * b := by rw [heq]
        _ = (lcx x b ^ e * t + q) * b + premLoop x b (deg x b) (lcx x b) fuel r' := by ring

omit hspec in
private theorem prem_spec {a b : Poly α} (ha : Over (x :: vs) a) (hb : Over (x :: vs) b) (hb0 : b ≠ 0) :
    Over (x :: vs) (prem x a b) ∧ (prem x a b = 0 ∨ deg x (prem x a b) < deg x b) ∧
    ∃ e q, Over (x :: vs) q ∧ lcx x b ^ e * a = q * b + prem x a b :=
  premLoop_spec hb hb0 (deg x a + 1) a ha (fun _ => by omega)

/-- `h` is a primitive GCD of `a` and `b` at level `x`. -/
private def PGcd (h a b : Poly α) : Prop :=
  Over (x :: vs) h ∧ Prim x h ∧ h ∣ a ∧ h ∣ b ∧ ∀ u, u ∣ a → u ∣ b → u ∣ h

private theorem prs_spec :
    ∀ fuel a b, Over (x :: vs) a → Over (x :: vs) b → Prim x a →
      (b ≠ 0 → Prim x b ∧ deg x b + 1 < fuel) →
      PGcd (x := x) (vs := vs) (prs gc dv x fuel a b) a b := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b ha _ hpa hb
    have hb0 : b = 0 := by by_contra h; exact Nat.not_lt_zero _ (hb h).2
    subst hb0
    simp only [prs]
    exact ⟨ha, hpa, dvd_refl a, dvd_zero a, fun u hua _ => hua⟩
  | succ fuel ih =>
    intro a b ha hb hpa hbh
    simp only [prs]
    split_ifs with hb0
    · subst hb0
      exact ⟨ha, hpa, dvd_refl a, dvd_zero a, fun u hua _ => hua⟩
    · obtain ⟨hpb, hdegb⟩ := hbh hb0
      let r := prem x a b
      obtain ⟨hr_ov, hr_lt, e, q, _, heq⟩ := prem_spec ha hb hb0
      change Over (x :: vs) r at hr_ov
      change r = 0 ∨ deg x r < deg x b at hr_lt
      change lcx x b ^ e * a = q * b + r at heq
      let r' := pp gc dv x r
      have hr'_ov : Over (x :: vs) r' := by
        by_cases hr0 : r = 0
        · have hpp0 : r' = 0 := by
            dsimp only [r', pp]; rw [hr0, divLvl]
            have hloop : ∀ f q', divLoop dv x (cont gc x 0) (deg x (cont gc x 0)) (lcx x (cont gc x 0)) f 0 q' = q' := by
              intro f; cases f <;> simp [divLoop]
            exact hloop _ 0
          rw [hpp0]; exact over_zero _
        · exact over_dvd hr_ov hr0 ⟨cont gc x r, by rw [mul_comm, ← pp_spec hspec hr_ov]⟩
      have hr'_h : r' ≠ 0 → Prim x r' ∧ deg x r' + 1 < fuel := by
        intro hr'0
        have hr0 : r ≠ 0 := by
          intro h0
          apply hr'0
          dsimp only [r', pp]; rw [h0, divLvl]
          have hloop : ∀ f q', divLoop dv x (cont gc x 0) (deg x (cont gc x 0)) (lcx x (cont gc x 0)) f 0 q' = q' := by
            intro f; cases f <;> simp [divLoop]
          exact hloop _ 0
        refine ⟨pp_prim hspec hr_ov hr0, ?_⟩
        have hle : deg x r' ≤ deg x r :=
          deg_le_of_dvd hr0 ⟨cont gc x r, by rw [mul_comm, ← pp_spec hspec hr_ov]⟩
        rcases hr_lt with h0 | hlt
        · exact absurd h0 hr0
        · omega
      obtain ⟨hg_ov, hg_prim, hg_b, hg_r', hg_uni⟩ := ih b r' hb hr'_ov hpb hr'_h
      have hlc_pow_deg : deg x (lcx x b ^ e) = 0 := by
        clear heq
        induction e with
        | zero => simp [deg]
        | succ e ihe =>
          rw [pow_succ, deg_mul (pow_ne_zero _ (lcx_ne_zero hb0)) (lcx_ne_zero hb0), ihe, deg_lcx]
      have hlc_pow_ne : lcx x b ^ e ≠ 0 := pow_ne_zero e (lcx_ne_zero hb0)
      have hg_r : prs gc dv x fuel b r' ∣ r := by
        rw [pp_spec hspec hr_ov]
        exact dvd_mul_of_dvd_right hg_r' _
      have hg_a : prs gc dv x fuel b r' ∣ a := by
        have h1 : prs gc dv x fuel b r' ∣ lcx x b ^ e * a := by
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hg_b q) hg_r
        exact prim_dvd_mul hg_prim hlc_pow_deg hlc_pow_ne h1
      refine ⟨hg_ov, hg_prim, hg_a, hg_b, fun u hua hub => ?_⟩
      apply hg_uni u hub
      have hu_r : u ∣ r := by
        have : r = lcx x b ^ e * a - q * b := by rw [heq]; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right hua _) (dvd_mul_of_dvd_right hub _)
      by_cases hr0 : r = 0
      · have hr'0 : r' = 0 := by
          dsimp [r', pp]; rw [hr0, divLvl]
          cases deg x (0 : Poly α) + 1 <;> simp [divLoop]
        rw [hr'0]; exact dvd_zero u
      · have hua_ne : a ≠ 0 := hpa.1
        have hu_ov : Over (x :: vs) u := over_dvd ha hua_ne hua
        have hu0 : u ≠ 0 := fun h => hua_ne (zero_dvd_iff.mp (h ▸ hua))
        have hu_cont_unit : IsUnit (cont gc x u) := by
          have hcu_dvd : cont gc x u ∣ a := dvd_trans (cont_spec hspec hu_ov).2.2.1 hua
          have hcu_deg : deg x (cont gc x u) = 0 := by
            have hlc : lcx x u ≠ 0 := lcx_ne_zero hu0
            exact Nat.eq_zero_of_le_zero
              ((deg_le_of_dvd hlc ((cont_spec hspec hu_ov).2.1 (deg x u))).trans_eq (deg_lcx x u))
          exact hpa.2 _ hcu_deg hcu_dvd
        have hu_prim : Prim x u := by
          refine ⟨hu0, fun w hwx hwu => hpa.2 w hwx (dvd_trans hwu hua)⟩
        have hcr_deg : deg x (cont gc x r) = 0 := by
          have hlc : lcx x r ≠ 0 := lcx_ne_zero hr0
          exact Nat.eq_zero_of_le_zero
            ((deg_le_of_dvd hlc ((cont_spec hspec hr_ov).2.1 (deg x r))).trans_eq (deg_lcx x r))
        have hcr0 : cont gc x r ≠ 0 := fun h => hr0 (by rw [pp_spec hspec hr_ov, h, zero_mul])
        rw [pp_spec hspec hr_ov] at hu_r
        exact prim_dvd_mul hu_prim hcr_deg hcr0 hu_r

private theorem gcdLvl_spec {p q : Poly α} (hp : Over (x :: vs) p) (hq : Over (x :: vs) q) :
    Over (x :: vs) (gcdLvl gc dv x p q) ∧
    gcdLvl gc dv x p q ∣ p ∧ gcdLvl gc dv x p q ∣ q ∧
    ∀ u, u ∣ p → u ∣ q → u ∣ gcdLvl gc dv x p q := by
  by_cases hp0 : p = 0
  · subst hp0; simp only [gcdLvl, ite_true]; exact ⟨hq, dvd_zero _, dvd_refl _, fun _ _ huq => huq⟩
  by_cases hq0 : q = 0
  · subst hq0; simp only [gcdLvl, hp0, ite_false, ite_true]; exact ⟨hp, dvd_refl _, dvd_zero _, fun _ hup _ => hup⟩
  · simp only [gcdLvl, hp0, hq0, ite_false]
    let cp := cont gc x p
    let cq := cont gc x q
    let a := pp gc dv x p
    let b := pp gc dv x q
    have hcp_ov := (cont_spec hspec hp).1
    have hcq_ov := (cont_spec hspec hq).1
    have hp_eq : p = cp * a := pp_spec hspec hp
    have hq_eq : q = cq * b := pp_spec hspec hq
    have ha_ov : Over (x :: vs) a := over_dvd hp hp0 ⟨cp, by rw [mul_comm, ← hp_eq]⟩
    have hb_ov : Over (x :: vs) b := over_dvd hq hq0 ⟨cq, by rw [mul_comm, ← hq_eq]⟩
    have hpa : Prim x a := pp_prim hspec hp hp0
    have hpb : Prim x b := pp_prim hspec hq hq0
    have hg_pgcd : PGcd (x := x) (vs := vs)
        (if deg x a < deg x b then prs gc dv x (deg x a + 2) b a
         else prs gc dv x (deg x b + 2) a b) a b := by
      split_ifs with hlt
      · obtain ⟨h1, h2, h3, h4, h5⟩ :=
          prs_spec hspec (deg x a + 2) b a hb_ov ha_ov hpb (fun _ => ⟨hpa, by omega⟩)
        exact ⟨h1, h2, h4, h3, fun u hua hub => h5 u hub hua⟩
      · exact prs_spec hspec (deg x b + 2) a b ha_ov hb_ov hpa (fun _ => ⟨hpb, by omega⟩)
    obtain ⟨hg_ov, _, hg_a, hg_b, hg_uni⟩ := hg_pgcd
    obtain ⟨hc_ov, hc_p, hc_q, hc_uni⟩ := hspec.1 cp cq hcp_ov hcq_ov
    have hdp : gc cp cq *
        (if deg x a < deg x b then prs gc dv x (deg x a + 2) b a
         else prs gc dv x (deg x b + 2) a b) ∣ p :=
      hp_eq.symm ▸ mul_dvd_mul hc_p hg_a
    have hdq : gc cp cq *
        (if deg x a < deg x b then prs gc dv x (deg x a + 2) b a
         else prs gc dv x (deg x b + 2) a b) ∣ q :=
      hq_eq.symm ▸ mul_dvd_mul hc_q hg_b
    refine ⟨over_mul (over_cons hc_ov) hg_ov, hdp, hdq, ?_⟩
    intro u hup huq
    have hu_ov : Over (x :: vs) u := over_dvd hp hp0 hup
    have hu0 : u ≠ 0 := fun h => hp0 (zero_dvd_iff.mp (h ▸ hup))
    let cu := cont gc x u
    let pu := pp gc dv x u
    have hu_eq : u = cu * pu := pp_spec hspec hu_ov
    have hcu_deg : deg x cu = 0 := by
      have hlc : lcx x u ≠ 0 := lcx_ne_zero hu0
      exact Nat.eq_zero_of_le_zero
        ((deg_le_of_dvd hlc ((cont_spec hspec hu_ov).2.1 (deg x u))).trans_eq (deg_lcx x u))
    have hcu_cp : cu ∣ cp :=
      (cont_spec hspec hp).2.2.2 cu hcu_deg (dvd_trans (cont_spec hspec hu_ov).2.2.1 hup)
    have hcu_cq : cu ∣ cq :=
      (cont_spec hspec hq).2.2.2 cu hcu_deg (dvd_trans (cont_spec hspec hu_ov).2.2.1 huq)
    have hcu_c : cu ∣ gc cp cq := hc_uni cu hcu_cp hcu_cq
    have hpu_prim : Prim x pu := pp_prim hspec hu_ov hu0
    have hcp_deg : deg x cp = 0 :=
      Nat.eq_zero_of_le_zero ((deg_le_of_dvd (lcx_ne_zero hp0)
        ((cont_spec hspec hp).2.1 (deg x p))).trans_eq (deg_lcx x p))
    have hcq_deg : deg x cq = 0 :=
      Nat.eq_zero_of_le_zero ((deg_le_of_dvd (lcx_ne_zero hq0)
        ((cont_spec hspec hq).2.1 (deg x q))).trans_eq (deg_lcx x q))
    have hcp0 : cp ≠ 0 := fun h => hp0 (by rw [hp_eq, h, zero_mul])
    have hcq0 : cq ≠ 0 := fun h => hq0 (by rw [hq_eq, h, zero_mul])
    have hpu_a : pu ∣ a :=
      prim_dvd_mul hpu_prim hcp_deg hcp0 (by rw [← hp_eq]; exact dvd_trans ⟨cu, by rw [hu_eq, mul_comm]⟩ hup)
    have hpu_b : pu ∣ b :=
      prim_dvd_mul hpu_prim hcq_deg hcq0 (by rw [← hq_eq]; exact dvd_trans ⟨cu, by rw [hu_eq, mul_comm]⟩ huq)
    have hpu_g := hg_uni pu hpu_a hpu_b
    rw [hu_eq]
    exact mul_dvd_mul hcu_c hpu_g

end LevelStep

theorem gcdSpec_vs (vs : List α) : GcdSpec vs (gcdVs vs) (divVs vs) := by
  induction vs with
  | nil => exact gcdSpec_nil
  | cons x vs ih =>
    exact ⟨fun p q hp hq => gcdLvl_spec ih hp hq,
           fun p g hp hg hg0 hdvd => divLvl_spec ih hp hg hg0 hdvd⟩

/-- When `vs` covers all variables of `p` and `q` and `q ≠ 0`, `cancelVs vs p q` produces the
unique canonical numerator and denominator of `ofPoly p / ofPoly q`. -/
theorem cancelVs_eq {vs : List α} {p q : Poly α}
    (hp : Over vs p) (hq : Over vs q) (hq0 : q ≠ 0) :
    cancelVs vs p q =
      (Frac.num (Frac.ofPoly p / Frac.ofPoly q), Frac.den (Frac.ofPoly p / Frac.ofPoly q)) := by
  have hspec := gcdSpec_vs vs
  obtain ⟨hg_ov, hg_p, hg_q, hg_uni⟩ := hspec.1 p q hp hq
  let g := gcdVs vs p q
  have hg0 : g ≠ 0 := fun h => hq0 (zero_dvd_iff.mp (h ▸ hg_q))
  let p' := divVs vs p g
  let q' := divVs vs q g
  have hgp : g * p' = p := hspec.2 p g hp hg_ov hg0 hg_p
  have hgq : g * q' = q := hspec.2 q g hq hg_ov hg0 hg_q
  have hq'0 : q' ≠ 0 := fun h => hq0 (by rw [← hgq, h, mul_zero])
  have hrel : IsRelPrime p' q' := by
    intro u hup' huq'
    have hgu_dvd : g * u ∣ g :=
      hg_uni (g * u) (by rw [← hgp]; exact mul_dvd_mul_left g hup')
                     (by rw [← hgq]; exact mul_dvd_mul_left g huq')
    obtain ⟨w, hw⟩ := hgu_dvd
    exact isUnit_iff_exists_inv.mpr ⟨w, mul_left_cancel₀ hg0 (by
      calc g * (u * w) = g * u * w := by ring
        _ = g := hw.symm
        _ = g * 1 := (mul_one g).symm)⟩
  have hfrac : Frac.ofPoly p / Frac.ofPoly q = Frac.ofPoly p' / Frac.ofPoly q' := by
    rw [← hgp, ← hgq, Frac.ofPoly_mul, Frac.ofPoly_mul]
    exact mul_div_mul_left _ _ (Frac.ofPoly_eq_zero_iff.not.mpr hg0)
  dsimp only [cancelVs, cancelWith]
  rw [ite_eq_left ⟨hgp, hgq⟩]
  split_ifs with hfn
  · have hcan : Frac.IsCanonical (Frac.ofPoly p / Frac.ofPoly q) (-p') (-q') := by
      refine ⟨neg_ne_zero.mpr hq'0, ?_, hrel.neg_left.neg_right, ?_⟩
      · rw [hfrac, Frac.ofPoly_neg, Frac.ofPoly_neg, neg_div_neg_eq]
      · rw [Poly.firstNeg_neg hq'0, hfn]; rfl
    exact Prod.ext (Frac.num_den_eq_of_isCanonical hcan).1.symm
      (Frac.num_den_eq_of_isCanonical hcan).2.symm
  · have hcan : Frac.IsCanonical (Frac.ofPoly p / Frac.ofPoly q) p' q' :=
      ⟨hq'0, hfrac, hrel, Bool.eq_false_iff.mpr hfn⟩
    exact Prod.ext (Frac.num_den_eq_of_isCanonical hcan).1.symm
      (Frac.num_den_eq_of_isCanonical hcan).2.symm

end PureAlgs

end PolyGcd

end Cryptis
