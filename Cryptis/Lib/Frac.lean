module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.RingTheory.Multiplicity
public import Cryptis.Lib.Poly

/-! Rational functions with integer coefficients, built on Mathlib's `FractionRing (Poly α)`.

`Frac α` is `FractionRing (MvPolynomial α ℤ)`, which is already a Mathlib `Field` (with total
inversion `0⁻¹ = 0`). Using Mathlib's `UniqueFactorizationMonoid (MvPolynomial α ℤ)` and
`Poly.firstNeg`, every rational function has a unique canonical numerator and denominator
(`num f`, `den f`) with `den f ≠ 0`, `IsRelPrime (num f) (den f)`, and `Poly.firstNeg (den f) = false`.

This module also defines the `x`-adic valuation (`valuation`), variables (`vars`, `AllVars`),
monomial/Laurent predicates (`MonoNum`, `MonoDen`, `Laurent`), variable renaming (`map`), and
syntax-preserving evaluation (`eval`). -/

@[expose] public section

namespace Cryptis

/-- Rational functions with integer coefficients over `α`. -/
@[rocq_alias cryptis.Frac.frac]
abbrev Frac (α : Type _) := FractionRing (Poly α)

namespace Frac

section Basic

variable {α : Type _}

/-- Embed a polynomial into `Frac α`. -/
@[rocq_alias cryptis.Frac.of_poly]
noncomputable abbrev ofPoly (p : Poly α) : Frac α :=
  algebraMap (Poly α) (Frac α) p

/-- A variable as a rational function. -/
@[rocq_alias cryptis.Frac.var]
noncomputable abbrev var (x : α) : Frac α :=
  ofPoly (MvPolynomial.X x)

@[rocq_alias cryptis.Frac.of_poly_inj]
theorem ofPoly_injective : Function.Injective (ofPoly (α := α)) :=
  IsFractionRing.injective (Poly α) (Frac α)

@[simp]
theorem ofPoly_zero : ofPoly (0 : Poly α) = 0 := map_zero _

@[simp]
theorem ofPoly_one : ofPoly (1 : Poly α) = 1 := map_one _

@[simp]
theorem ofPoly_neg (p : Poly α) : ofPoly (-p) = -ofPoly p := map_neg _ p

@[simp]
theorem ofPoly_add (p q : Poly α) : ofPoly (p + q) = ofPoly p + ofPoly q := map_add _ p q

@[simp]
theorem ofPoly_mul (p q : Poly α) : ofPoly (p * q) = ofPoly p * ofPoly q := map_mul _ p q

@[simp]
theorem ofPoly_eq_zero_iff {p : Poly α} : ofPoly p = 0 ↔ p = 0 :=
  ofPoly_injective.eq_iff' (map_zero _)

theorem var_ne_zero (x : α) : var x ≠ 0 := by
  simp [MvPolynomial.X_ne_zero]

end Basic

/-! ### Canonical numerator and denominator -/

section Canonical

variable {α : Type _} [LinearOrder α]

/-- `(p, q)` is the canonical reduced fraction for `f`. -/
def IsCanonical (f : Frac α) (p q : Poly α) : Prop :=
  q ≠ 0 ∧ f = ofPoly p / ofPoly q ∧ IsRelPrime p q ∧ Poly.firstNeg q = false

theorem isCanonical_unique {f : Frac α} {p₁ q₁ p₂ q₂ : Poly α}
    (h₁ : IsCanonical f p₁ q₁) (h₂ : IsCanonical f p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨hq₁, hf₁, hrel₁, hfn₁⟩ := h₁
  obtain ⟨hq₂, hf₂, hrel₂, hfn₂⟩ := h₂
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    apply ofPoly_injective
    have hq₁' : ofPoly q₁ ≠ 0 := ofPoly_eq_zero_iff.not.mpr hq₁
    have hq₂' : ofPoly q₂ ≠ 0 := ofPoly_eq_zero_iff.not.mpr hq₂
    have heq : ofPoly p₁ / ofPoly q₁ = ofPoly p₂ / ofPoly q₂ := hf₁.symm.trans hf₂
    rw [div_eq_div_iff hq₁' hq₂'] at heq
    simpa [map_mul] using heq
  have hdvd₁ : q₁ ∣ q₂ := by
    have : q₁ ∣ p₁ * q₂ := ⟨p₂, by rw [hcross, mul_comm]⟩
    exact hrel₁.symm.dvd_of_dvd_mul_left this
  have hdvd₂ : q₂ ∣ q₁ := by
    have : q₂ ∣ p₂ * q₁ := ⟨p₁, by rw [← hcross, mul_comm]⟩
    exact hrel₂.symm.dvd_of_dvd_mul_left this
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd₁ hdvd₂
  rcases Poly.isUnit_iff.mp u.isUnit with hu1 | hu1
  · have hq : q₁ = q₂ := by simpa [hu1] using hu
    subst hq
    exact ⟨mul_right_cancel₀ hq₁ hcross, rfl⟩
  · exfalso
    have hq : q₂ = -q₁ := by simpa [hu1] using hu.symm
    rw [hq, Poly.firstNeg_neg hq₁, hfn₁] at hfn₂
    simp at hfn₂

theorem existsUnique_canonical (f : Frac α) : ∃! pq : Poly α × Poly α, IsCanonical f pq.1 pq.2 := by
  classical
  let _ : GCDMonoid (Poly α) := UniqueFactorizationMonoid.toGCDMonoid (Poly α)
  obtain ⟨⟨p, ⟨q, hq_mem⟩⟩, hf⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Poly α)) f
  dsimp only at hf
  have hq : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
  have hf_div : f = ofPoly p / ofPoly q := by
    rw [← hf, IsFractionRing.mk'_eq_div]
  let g := gcd p q
  have hg : g ≠ 0 := fun h => hq (by
    have hd := gcd_dvd_right p q
    rw [show gcd p q = 0 from h, zero_dvd_iff] at hd
    exact hd)
  obtain ⟨p', hp'⟩ := gcd_dvd_left p q
  obtain ⟨q', hq'⟩ := gcd_dvd_right p q
  have hq'0 : q' ≠ 0 := fun h => hq (by rw [hq', h, mul_zero])
  have hrel : IsRelPrime p' q' := by
    intro d hdp hdq
    have hgd : g * d ∣ g := dvd_gcd (hp' ▸ mul_dvd_mul_left g hdp) (hq' ▸ mul_dvd_mul_left g hdq)
    obtain ⟨k, hk⟩ := hgd
    have hdk : d * k = 1 := mul_left_cancel₀ hg (by linear_combination -hk)
    exact ⟨⟨d, k, hdk, mul_comm d k ▸ hdk⟩, rfl⟩
  have hf_div' : f = ofPoly p' / ofPoly q' := by
    have hg' : ofPoly g ≠ 0 := ofPoly_eq_zero_iff.not.mpr hg
    rw [hf_div, show ofPoly p = ofPoly g * ofPoly p' from by rw [← ofPoly_mul, ← hp'],
      show ofPoly q = ofPoly g * ofPoly q' from by rw [← ofPoly_mul, ← hq']]
    exact mul_div_mul_left _ _ hg'
  refine ⟨if Poly.firstNeg q' then (-p', -q') else (p', q'), ?_, ?_⟩
  · split_ifs with hfn
    · refine ⟨neg_ne_zero.mpr hq'0, ?_, hrel.neg_left.neg_right, ?_⟩
      · dsimp only; rw [hf_div', ofPoly_neg, ofPoly_neg, neg_div_neg_eq]
      · dsimp only; rw [Poly.firstNeg_neg hq'0, hfn]; rfl
    · exact ⟨hq'0, hf_div', hrel, by simpa using hfn⟩
  · rintro ⟨a, b⟩ hab
    split_ifs with hfn
    · have hcanon : IsCanonical f (-p') (-q') :=
        ⟨neg_ne_zero.mpr hq'0, by rw [hf_div', ofPoly_neg, ofPoly_neg, neg_div_neg_eq],
          hrel.neg_left.neg_right, by rw [Poly.firstNeg_neg hq'0, hfn]; rfl⟩
      obtain ⟨rfl, rfl⟩ := isCanonical_unique hab hcanon
      rfl
    · have hcanon : IsCanonical f p' q' := ⟨hq'0, hf_div', hrel, by simpa using hfn⟩
      obtain ⟨rfl, rfl⟩ := isCanonical_unique hab hcanon
      rfl

/-- Canonical numerator of `f`. -/
@[rocq_alias cryptis.Frac.num]
noncomputable def num (f : Frac α) : Poly α :=
  (existsUnique_canonical f).choose.1

/-- Canonical denominator of `f`. -/
@[rocq_alias cryptis.Frac.den]
noncomputable def den (f : Frac α) : Poly α :=
  (existsUnique_canonical f).choose.2

theorem isCanonical_num_den (f : Frac α) : IsCanonical f (num f) (den f) :=
  (existsUnique_canonical f).choose_spec.1

@[rocq_alias cryptis.Frac.den_neq0]
theorem den_ne_zero (f : Frac α) : den f ≠ 0 := (isCanonical_num_den f).1

theorem eq_num_div_den (f : Frac α) : f = ofPoly (num f) / ofPoly (den f) :=
  (isCanonical_num_den f).2.1

@[rocq_alias cryptis.Frac.num_den_coprime]
theorem isRelPrime_num_den (f : Frac α) : IsRelPrime (num f) (den f) :=
  (isCanonical_num_den f).2.2.1

@[rocq_alias cryptis.Frac.den_first_neg]
theorem firstNeg_den (f : Frac α) : Poly.firstNeg (den f) = false :=
  (isCanonical_num_den f).2.2.2

theorem num_den_eq_of_isCanonical {f : Frac α} {p q : Poly α} (h : IsCanonical f p q) :
    num f = p ∧ den f = q :=
  isCanonical_unique (isCanonical_num_den f) h

@[rocq_alias cryptis.Frac.num_den_inj]
theorem eq_of_num_den_eq {f g : Frac α} (hn : num f = num g) (hd : den f = den g) : f = g := by
  rw [eq_num_div_den f, eq_num_div_den g, hn, hd]

@[simp, rocq_alias cryptis.Frac.num_of_poly]
theorem num_ofPoly (p : Poly α) : num (ofPoly p) = p :=
  (num_den_eq_of_isCanonical ⟨one_ne_zero, by simp, isRelPrime_one_right (x := p), Poly.firstNeg_one⟩).1

@[simp, rocq_alias cryptis.Frac.den_of_poly]
theorem den_ofPoly (p : Poly α) : den (ofPoly p) = 1 :=
  (num_den_eq_of_isCanonical ⟨one_ne_zero, by simp, isRelPrime_one_right (x := p), Poly.firstNeg_one⟩).2

@[simp, rocq_alias cryptis.Frac.num_zero]
theorem num_zero : num (0 : Frac α) = 0 := by rw [← ofPoly_zero, num_ofPoly]

@[simp, rocq_alias cryptis.Frac.den_zero]
theorem den_zero : den (0 : Frac α) = 1 := by rw [← ofPoly_zero, den_ofPoly]

@[simp, rocq_alias cryptis.Frac.num_one]
theorem num_one : num (1 : Frac α) = 1 := by rw [← ofPoly_one, num_ofPoly]

@[simp, rocq_alias cryptis.Frac.den_one]
theorem den_one : den (1 : Frac α) = 1 := by rw [← ofPoly_one, den_ofPoly]

@[simp, rocq_alias cryptis.Frac.num_var]
theorem num_var (x : α) : num (var x) = MvPolynomial.X x := num_ofPoly _

@[simp, rocq_alias cryptis.Frac.den_var]
theorem den_var (x : α) : den (var x) = 1 := den_ofPoly _

@[simp]
theorem num_eq_zero_iff {f : Frac α} : num f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [eq_num_div_den f, h, ofPoly_zero, zero_div]
  · rintro rfl; exact num_zero

@[simp, rocq_alias cryptis.Frac.num_opp]
theorem num_neg (f : Frac α) : num (-f) = -num f := by
  refine (num_den_eq_of_isCanonical ⟨den_ne_zero f, ?_, (isRelPrime_num_den f).neg_left,
    firstNeg_den f⟩).1
  conv_lhs => rw [eq_num_div_den f]
  rw [ofPoly_neg, neg_div]

@[simp, rocq_alias cryptis.Frac.den_opp]
theorem den_neg (f : Frac α) : den (-f) = den f := by
  refine (num_den_eq_of_isCanonical ⟨den_ne_zero f, ?_, (isRelPrime_num_den f).neg_left,
    firstNeg_den f⟩).2
  conv_lhs => rw [eq_num_div_den f]
  rw [ofPoly_neg, neg_div]

theorem num_den_inv {f : Frac α} (hf : f ≠ 0) :
    (num f⁻¹ = if Poly.firstNeg (num f) then -den f else den f) ∧
      (den f⁻¹ = if Poly.firstNeg (num f) then -num f else num f) := by
  have hn : num f ≠ 0 := num_eq_zero_iff.not.mpr hf
  have hinv : f⁻¹ = ofPoly (den f) / ofPoly (num f) := by
    conv_lhs => rw [eq_num_div_den f]
    exact inv_div _ _
  split_ifs with hfn
  · exact num_den_eq_of_isCanonical
      ⟨neg_ne_zero.mpr hn, by rw [hinv, ofPoly_neg, ofPoly_neg, neg_div_neg_eq],
        (isRelPrime_num_den f).symm.neg_left.neg_right, by rw [Poly.firstNeg_neg hn, hfn]; rfl⟩
  · exact num_den_eq_of_isCanonical
      ⟨hn, hinv, (isRelPrime_num_den f).symm, by simpa using hfn⟩

/-- Encoding of a rational function as its canonical `(num, den)` pair. -/
@[rocq_alias cryptis.repr_frac]
noncomputable instance instEncode [Encode α] : Encode (Frac α) :=
  ⟨fun f => encode (num f, den f)⟩

@[rocq_alias cryptis.repr_fracE]
theorem encode_eq [Encode α] (f : Frac α) : encode f = encode (num f, den f) := rfl

end Canonical

/-! ### Variables and monomial/Laurent predicates -/

section Vars

variable {α : Type _} [LinearOrder α]

/-- The finite set of variables appearing in the canonical numerator or denominator of `f`. -/
@[rocq_alias cryptis.Frac.vars]
noncomputable def vars (f : Frac α) : Finset α :=
  (num f).vars ∪ (den f).vars

/-- Every variable appearing in `f` satisfies `P`. -/
@[rocq_alias cryptis.Frac.all_vars]
def AllVars (P : α → Prop) (f : Frac α) : Prop :=
  ∀ x ∈ vars f, P x

@[simp]
theorem vars_zero : vars (0 : Frac α) = ∅ := by simp [vars]

@[simp]
theorem vars_one : vars (1 : Frac α) = ∅ := by simp [vars]

@[simp]
theorem vars_ofPoly (p : Poly α) : vars (ofPoly p) = p.vars := by simp [vars]

@[simp]
theorem vars_var (x : α) : vars (var x) = {x} := by simp [vars]

@[simp]
theorem vars_neg (f : Frac α) : vars (-f) = vars f := by simp [vars]

theorem vars_inv (f : Frac α) : vars f⁻¹ = vars f := by
  by_cases hf : f = 0
  · subst hf; simp
  · obtain ⟨hn, hd⟩ := num_den_inv hf
    simp only [vars, hn, hd]
    split_ifs <;> simp [Finset.union_comm]

theorem allVars_zero (P : α → Prop) : AllVars P 0 := by simp [AllVars]

theorem allVars_one (P : α → Prop) : AllVars P 1 := by simp [AllVars]

theorem allVars_var {P : α → Prop} {x : α} : AllVars P (var x) ↔ P x := by
  simp [AllVars]

theorem vars_den_of_div {p q : Poly α} (hq : q ≠ 0) :
    (den (ofPoly p / ofPoly q)).vars ⊆ q.vars := by
  set f := ofPoly p / ofPoly q
  have hcross : num f * q = p * den f := by
    apply ofPoly_injective
    have hq' : ofPoly q ≠ 0 := ofPoly_eq_zero_iff.not.mpr hq
    have hd' : ofPoly (den f) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f)
    have heq : ofPoly (num f) / ofPoly (den f) = ofPoly p / ofPoly q := (eq_num_div_den f).symm
    rw [div_eq_div_iff hd' hq'] at heq
    simpa [ofPoly_mul] using heq
  have hdvd_q : den f ∣ q :=
    (isRelPrime_num_den f).symm.dvd_of_dvd_mul_left ⟨p, by linear_combination hcross⟩
  obtain ⟨c, hc⟩ := hdvd_q
  have hd0 : den f ≠ 0 := den_ne_zero f
  have hc0 : c ≠ 0 := fun h0 => hq (by rw [hc, h0, mul_zero])
  intro x hx
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hx ⊢
  rw [hc, MvPolynomial.degreeOf_mul_eq hd0 hc0]
  omega

theorem vars_den_add (f g : Frac α) :
    (den (f + g)).vars ⊆ (den f).vars ∪ (den g).vars := by
  have h : f + g = ofPoly (num f * den g + num g * den f) / ofPoly (den f * den g) := by
    have hdf : ofPoly (den f) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f)
    have hdg : ofPoly (den g) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero g)
    conv_lhs => rw [eq_num_div_den f, eq_num_div_den g]
    rw [div_add_div _ _ hdf hdg, ofPoly_add, ofPoly_mul, ofPoly_mul, ofPoly_mul]; ring
  rw [h]
  exact (vars_den_of_div (mul_ne_zero (den_ne_zero f) (den_ne_zero g))).trans
    (MvPolynomial.vars_mul _ _)

theorem vars_den_mul (f g : Frac α) :
    (den (f * g)).vars ⊆ (den f).vars ∪ (den g).vars := by
  have h : f * g = ofPoly (num f * num g) / ofPoly (den f * den g) := by
    conv_lhs => rw [eq_num_div_den f, eq_num_div_den g]
    rw [div_mul_div_comm, ofPoly_mul, ofPoly_mul]
  rw [h]
  exact (vars_den_of_div (mul_ne_zero (den_ne_zero f) (den_ne_zero g))).trans
    (MvPolynomial.vars_mul _ _)

theorem ne_zero_of_mem_num_monos {f : Frac α} {m : Multiset α} (h : m ∈ Poly.monos (num f)) :
    f ≠ 0 := by
  intro h0; subst h0; simp at h

theorem ne_zero_of_mem_den_vars {f : Frac α} {x : α} (h : x ∈ (den f).vars) :
    f ≠ 0 := by
  intro h0; subst h0; simp at h

theorem allVars_of_div {P : α → Prop} {p q : Poly α} (hq : q ≠ 0)
    (hp : ∀ x ∈ p.vars, P x) (hqv : ∀ x ∈ q.vars, P x) :
    AllVars P (ofPoly p / ofPoly q) := by
  -- Every variable of the reduced numerator/denominator divides `p` or `q`, hence appears in `p` or `q`.
  set f := ofPoly p / ofPoly q
  have hcross : num f * q = p * den f := by
    apply ofPoly_injective
    have hq' : ofPoly q ≠ 0 := ofPoly_eq_zero_iff.not.mpr hq
    have hd' : ofPoly (den f) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f)
    have heq : ofPoly (num f) / ofPoly (den f) = ofPoly p / ofPoly q := (eq_num_div_den f).symm
    rw [div_eq_div_iff hd' hq'] at heq
    simpa [ofPoly_mul] using heq
  have hdvd_p : num f ∣ p :=
    (isRelPrime_num_den f).dvd_of_dvd_mul_right ⟨q, hcross.symm⟩
  have hdvd_q : den f ∣ q :=
    (isRelPrime_num_den f).symm.dvd_of_dvd_mul_left ⟨p, by linear_combination hcross⟩
  have hvars_dvd : ∀ {a b : Poly α}, b ≠ 0 → a ∣ b → ∀ x ∈ a.vars, x ∈ b.vars := by
    intro a b hb ⟨c, hc⟩ x hx
    have ha0 : a ≠ 0 := fun h => hb (by rw [hc, h, zero_mul])
    have hc0 : c ≠ 0 := fun h => hb (by rw [hc, h, mul_zero])
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hx ⊢
    rw [hc, MvPolynomial.degreeOf_mul_eq ha0 hc0]
    omega
  intro x hx
  simp only [vars, Finset.mem_union] at hx
  rcases hx with hxn | hxd
  · by_cases hp0 : p = 0
    · have hf0 : f = 0 := by simp [f, hp0]
      simp [f, hf0] at hxn
    · exact hp x (hvars_dvd hp0 hdvd_p x hxn)
  · exact hqv x (hvars_dvd hq hdvd_q x hxd)

theorem allVars_neg {P : α → Prop} {f : Frac α} (h : AllVars P f) : AllVars P (-f) := by
  simpa [AllVars] using h

theorem allVars_inv {P : α → Prop} {f : Frac α} (h : AllVars P f) : AllVars P f⁻¹ := by
  simpa [AllVars, vars_inv] using h

theorem allVars_add {P : α → Prop} {f g : Frac α} (hf : AllVars P f) (hg : AllVars P g) :
    AllVars P (f + g) := by
  have h : f + g = ofPoly (num f * den g + num g * den f) / ofPoly (den f * den g) := by
    have hdf : ofPoly (den f) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f)
    have hdg : ofPoly (den g) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero g)
    conv_lhs => rw [eq_num_div_den f, eq_num_div_den g]
    rw [div_add_div _ _ hdf hdg, ofPoly_add, ofPoly_mul, ofPoly_mul, ofPoly_mul]
    ring
  rw [h]
  refine allVars_of_div (mul_ne_zero (den_ne_zero f) (den_ne_zero g)) ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hx) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1 | h1
      · exact hf x (Finset.mem_union_left _ h1)
      · exact hg x (Finset.mem_union_right _ h1)
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2 | h2
      · exact hg x (Finset.mem_union_left _ h2)
      · exact hf x (Finset.mem_union_right _ h2)
  · intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
    · exact hf x (Finset.mem_union_right _ h1)
    · exact hg x (Finset.mem_union_right _ h2)

theorem allVars_mul {P : α → Prop} {f g : Frac α} (hf : AllVars P f) (hg : AllVars P g) :
    AllVars P (f * g) := by
  have h : f * g = ofPoly (num f * num g) / ofPoly (den f * den g) := by
    conv_lhs => rw [eq_num_div_den f, eq_num_div_den g]
    rw [div_mul_div_comm, ofPoly_mul, ofPoly_mul]
  rw [h]
  refine allVars_of_div (mul_ne_zero (den_ne_zero f) (den_ne_zero g)) ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
    · exact hf x (Finset.mem_union_left _ h1)
    · exact hg x (Finset.mem_union_left _ h2)
  · intro x hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h1 | h2
    · exact hf x (Finset.mem_union_right _ h1)
    · exact hg x (Finset.mem_union_right _ h2)

/-- The numerator of `f` is a monic monomial. -/
@[rocq_alias cryptis.Frac.mono_num]
def MonoNum (f : Frac α) : Prop := Poly.IsMono (num f)

/-- The denominator of `f` is a monic monomial. -/
@[rocq_alias cryptis.Frac.mono_den]
def MonoDen (f : Frac α) : Prop := Poly.IsMono (den f)

/-- `f` is a Laurent monomial (both numerator and denominator are monic monomials). -/
@[rocq_alias cryptis.Frac.laurent]
def Laurent (f : Frac α) : Prop := MonoNum f ∧ MonoDen f

theorem laurent_one : Laurent (1 : Frac α) := by
  simp [Laurent, MonoNum, MonoDen, Poly.isMono_one]

theorem laurent_var (x : α) : Laurent (var x) := by
  simp [Laurent, MonoNum, MonoDen, Poly.isMono_X, Poly.isMono_one]

end Vars

/-! ### Variable renaming (`map`) -/

section Map

variable {α β : Type _} [LinearOrder α]

/-- Rename variables in a rational function. -/
@[rocq_alias cryptis.Frac.map]
noncomputable def map (g : α → β) (f : Frac α) : Frac β :=
  ofPoly (MvPolynomial.rename g (num f)) / ofPoly (MvPolynomial.rename g (den f))

@[simp]
theorem map_zero (g : α → β) : map g 0 = 0 := by simp [map]

@[simp]
theorem map_one (g : α → β) : map g 1 = 1 := by simp [map]

@[simp]
theorem map_ofPoly (g : α → β) (p : Poly α) : map g (ofPoly p) = ofPoly (MvPolynomial.rename g p) := by
  simp [map]

@[simp]
theorem map_var (g : α → β) (x : α) : map g (var x) = var (g x) := by
  simp [map]

theorem map_div_ofPoly {g : α → β} (hg : Function.Injective g) {p q : Poly α} (hq : q ≠ 0) :
    map g (ofPoly p / ofPoly q) = ofPoly (MvPolynomial.rename g p) / ofPoly (MvPolynomial.rename g q) := by
  set f := ofPoly p / ofPoly q
  have hcross : num f * q = p * den f := by
    apply ofPoly_injective
    have hq' : ofPoly q ≠ 0 := ofPoly_eq_zero_iff.not.mpr hq
    have hd' : ofPoly (den f) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f)
    have heq : ofPoly (num f) / ofPoly (den f) = ofPoly p / ofPoly q := (eq_num_div_den f).symm
    rw [div_eq_div_iff hd' hq'] at heq
    simpa [ofPoly_mul] using heq
  have hren := congrArg (MvPolynomial.rename g) hcross
  simp only [map_mul] at hren
  have hq' : ofPoly (MvPolynomial.rename g q) ≠ 0 :=
    ofPoly_eq_zero_iff.not.mpr fun h0 => hq (MvPolynomial.rename_injective g hg (by simpa using h0))
  have hd' : ofPoly (MvPolynomial.rename g (den f)) ≠ 0 :=
    ofPoly_eq_zero_iff.not.mpr fun h0 => den_ne_zero f (MvPolynomial.rename_injective g hg (by simpa using h0))
  unfold map
  rw [div_eq_div_iff hd' hq']
  simpa [ofPoly_mul] using congrArg ofPoly hren

theorem map_add {g : α → β} (hg : Function.Injective g) (f₁ f₂ : Frac α) :
    map g (f₁ + f₂) = map g f₁ + map g f₂ := by
  have h : f₁ + f₂ = ofPoly (num f₁ * den f₂ + num f₂ * den f₁) / ofPoly (den f₁ * den f₂) := by
    have hd₁ : ofPoly (den f₁) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f₁)
    have hd₂ : ofPoly (den f₂) ≠ 0 := ofPoly_eq_zero_iff.not.mpr (den_ne_zero f₂)
    conv_lhs => rw [eq_num_div_den f₁, eq_num_div_den f₂]
    rw [div_add_div _ _ hd₁ hd₂, ofPoly_add, ofPoly_mul, ofPoly_mul, ofPoly_mul]; ring
  rw [h, map_div_ofPoly hg (mul_ne_zero (den_ne_zero f₁) (den_ne_zero f₂))]
  have hd₁ : ofPoly (MvPolynomial.rename g (den f₁)) ≠ 0 :=
    ofPoly_eq_zero_iff.not.mpr fun h0 => den_ne_zero f₁ (MvPolynomial.rename_injective g hg (by simpa using h0))
  have hd₂ : ofPoly (MvPolynomial.rename g (den f₂)) ≠ 0 :=
    ofPoly_eq_zero_iff.not.mpr fun h0 => den_ne_zero f₂ (MvPolynomial.rename_injective g hg (by simpa using h0))
  unfold map
  rw [div_add_div _ _ hd₁ hd₂, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_mul,
    ofPoly_add, ofPoly_mul, ofPoly_mul, ofPoly_mul]
  ring

theorem map_mul {g : α → β} (hg : Function.Injective g) (f₁ f₂ : Frac α) :
    map g (f₁ * f₂) = map g f₁ * map g f₂ := by
  have h : f₁ * f₂ = ofPoly (num f₁ * num f₂) / ofPoly (den f₁ * den f₂) := by
    conv_lhs => rw [eq_num_div_den f₁, eq_num_div_den f₂]
    rw [div_mul_div_comm, ofPoly_mul, ofPoly_mul]
  rw [h, map_div_ofPoly hg (mul_ne_zero (den_ne_zero f₁) (den_ne_zero f₂))]
  unfold map
  rw [div_mul_div_comm, _root_.map_mul, _root_.map_mul, ofPoly_mul, ofPoly_mul]

theorem map_neg {g : α → β} (hg : Function.Injective g) (f : Frac α) :
    map g (-f) = -map g f := by
  have h := map_add hg f (-f)
  rw [add_neg_cancel, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem map_inv {g : α → β} (hg : Function.Injective g) (f : Frac α) :
    map g f⁻¹ = (map g f)⁻¹ := by
  by_cases hf : f = 0
  · subst hf; simp
  · have h := map_mul hg f f⁻¹
    rw [mul_inv_cancel₀ hf, map_one] at h
    have hf' : map g f ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact one_ne_zero h
    exact eq_inv_of_mul_eq_one_right h.symm

theorem map_injective {g : α → β} (hg : Function.Injective g) :
    Function.Injective (map g) := by
  intro f₁ f₂ heq
  have hsub : map g (f₁ + (-f₂)) = 0 := by rw [map_add hg, map_neg hg, heq, add_neg_cancel]
  unfold map at hsub
  have hd : ofPoly (MvPolynomial.rename g (den (f₁ + -f₂))) ≠ 0 :=
    ofPoly_eq_zero_iff.not.mpr fun h0 =>
      den_ne_zero _ (MvPolynomial.rename_injective g hg (by simpa using h0))
  rw [div_eq_zero_iff] at hsub
  have hn : num (f₁ + -f₂) = 0 :=
    MvPolynomial.rename_injective g hg (by simpa using ofPoly_eq_zero_iff.mp (hsub.resolve_right hd))
  have h0 : f₁ + -f₂ = 0 := by rw [eq_num_div_den (f₁ + -f₂), hn, ofPoly_zero, zero_div]
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

theorem map_eq_zero_iff {g : α → β} (hg : Function.Injective g) {f : Frac α} :
    map g f = 0 ↔ f = 0 := by
  rw [← map_zero g]
  exact (map_injective hg).eq_iff

omit [LinearOrder α] in
private theorem rename_isRelPrime {g : α → β} {h : β → α} (hleft : Function.LeftInverse h g)
    {p q : Poly α} (hq : q ≠ 0) (hcop : IsRelPrime p q) :
    IsRelPrime (MvPolynomial.rename g p) (MvPolynomial.rename g q) := by
  classical
  intro d hdp hdq
  have hd_vars : ∀ x ∈ d.vars, ∃ a, g a = x := by
    have hq' : MvPolynomial.rename g q ≠ 0 :=
      fun h0 => hq (MvPolynomial.rename_injective g hleft.injective (by simpa using h0))
    obtain ⟨c, hc⟩ := hdq
    have hd0 : d ≠ 0 := fun h0 => hq' (by rw [hc, h0, zero_mul])
    have hc0 : c ≠ 0 := fun h0 => hq' (by rw [hc, h0, mul_zero])
    intro x hx
    have hx' : x ∈ (MvPolynomial.rename g q).vars := by
      rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hx ⊢
      rw [hc, MvPolynomial.degreeOf_mul_eq hd0 hc0]
      omega
    exact Finset.mem_image.mp (MvPolynomial.vars_rename g q hx') |>.imp fun a ha => ha.2
  have hgh : MvPolynomial.rename g (MvPolynomial.rename h d) = d := by
    rw [MvPolynomial.rename_rename]
    conv_lhs => rw [d.as_sum]
    conv_rhs => rw [d.as_sum]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.rename_monomial]
    congr 2
    have he_vars : ∀ x ∈ e.support, g (h x) = x := by
      intro x hx
      obtain ⟨a, rfl⟩ := hd_vars x (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨e, he, hx⟩)
      rw [hleft a]
    calc Finsupp.mapDomain (g ∘ h) e
        = e.sum fun x k => Finsupp.single (g (h x)) k := rfl
      _ = e.sum fun x k => Finsupp.single x k := Finsupp.sum_congr fun x hx => by rw [he_vars x hx]
      _ = e := Finsupp.sum_single e
  have hd_h_p : MvPolynomial.rename h d ∣ p := by
    obtain ⟨c, hc⟩ := hdp
    refine ⟨MvPolynomial.rename h c, ?_⟩
    have := congrArg (MvPolynomial.rename h) hc
    rw [MvPolynomial.rename_rename, show h ∘ g = id from funext hleft, MvPolynomial.rename_id,
      _root_.map_mul] at this
    exact this
  have hd_h_q : MvPolynomial.rename h d ∣ q := by
    obtain ⟨c, hc⟩ := hdq
    refine ⟨MvPolynomial.rename h c, ?_⟩
    have := congrArg (MvPolynomial.rename h) hc
    rw [MvPolynomial.rename_rename, show h ∘ g = id from funext hleft, MvPolynomial.rename_id,
      _root_.map_mul] at this
    exact this
  have hu : IsUnit (MvPolynomial.rename h d) := hcop hd_h_p hd_h_q
  rw [← hgh]
  exact hu.map (MvPolynomial.rename g)

private theorem firstNeg_rename [LinearOrder β] {g : α → β} (hg : StrictMono g) (p : Poly α) :
    Poly.firstNeg (MvPolynomial.rename g p) = Poly.firstNeg p := by
  classical
  have hgrlex : ∀ m₁ m₂ : Multiset α,
      MSet.grlexLt (m₁.map g) (m₂.map g) ↔ MSet.grlexLt m₁ m₂ := by
    intro m₁ m₂
    unfold MSet.grlexLt
    simp only [Multiset.card_map]
    have hsort (m : Multiset α) :
        MSet.toSortedList (m.map g) = (MSet.toSortedList m).map g := by
      have h1 : ((MSet.toSortedList m).map g).Pairwise MSet.ordLE :=
        (MSet.pairwise_toSortedList m).map g (fun a b hab => by
          simp only [MSet.ordLE] at hab ⊢
          rcases lt_trichotomy a b with h | rfl | h
          · simp [compare_lt_iff_lt.mpr (hg h)]
          · simp
          · simp [compare_gt_iff_gt.mpr h] at hab)
      have h2 : (((MSet.toSortedList m).map g : List β) : Multiset β) = m.map g := by
        rw [← Multiset.map_coe, MSet.coe_toSortedList]
      rw [← h2]
      exact MSet.toSortedList_of_pairwise h1
    suffices hlex : MSet.lexLt (m₁.map g) (m₂.map g) ↔ MSet.lexLt m₁ m₂ by
      simp [hlex]
    simp only [MSet.lexLt, compare, MSet.cmp, hsort]
    suffices ∀ l₁ l₂ : List α,
        List.compareLex compare (l₁.map g) (l₂.map g) = List.compareLex compare l₁ l₂ by
      rw [this]
    intro l₁
    induction l₁ with
    | nil => intro l₂; cases l₂ <;> rfl
    | cons a l₁ ih =>
      intro l₂
      cases l₂ with
      | nil => rfl
      | cons b l₂ =>
        simp only [List.map_cons, List.compareLex]
        have hcmp : compare (g a) (g b) = compare a b := by
          rcases lt_trichotomy a b with h | rfl | h
          · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (hg h)]
          · simp
          · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (hg h)]
        rw [hcmp]
        cases compare a b <;> simp [ih]
  have hmap_toFinsupp (m : Multiset α) :
      (m.map g).toFinsupp = Finsupp.mapDomain g m.toFinsupp := by
    ext b
    simp only [Multiset.toFinsupp_apply]
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hcons : (a ::ₘ s).toFinsupp = Finsupp.single a 1 + s.toFinsupp := by
        rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
      rw [hcons, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
        Finsupp.single_apply, Multiset.map_cons, Multiset.count_cons, ih]
      by_cases hb : b = g a
      · subst hb; simp [add_comm]
      · simp [hb, Ne.symm hb]
  have hcoeff (m : Multiset α) :
      (MvPolynomial.rename g p).coeff (m.map g).toFinsupp = p.coeff m.toFinsupp := by
    rw [hmap_toFinsupp, MvPolynomial.coeff_rename_mapDomain g hg.injective]
  have hmonos (n : Multiset β) :
      n ∈ Poly.monos (MvPolynomial.rename g p) ↔ ∃ m ∈ Poly.monos p, m.map g = n := by
    simp only [Poly.mem_monos]
    constructor
    · intro hne
      have hmem : n.toFinsupp ∈ (MvPolynomial.rename g p).support :=
        MvPolynomial.mem_support_iff.mpr hne
      rw [MvPolynomial.support_rename_of_injective hg.injective] at hmem
      obtain ⟨d, hd, hdn⟩ := Finset.mem_image.mp hmem
      refine ⟨d.toMultiset, ?_, ?_⟩
      · simpa using MvPolynomial.mem_support_iff.mp hd
      · have := congrArg Finsupp.toMultiset hdn
        rw [Multiset.toFinsupp_toMultiset] at this
        rw [← this]
        apply Multiset.toFinsupp.injective
        rw [hmap_toFinsupp, Finsupp.toMultiset_toFinsupp, Finsupp.toMultiset_toFinsupp]
    · rintro ⟨m, hm, rfl⟩
      rwa [hcoeff]
  cases hmin : Poly.minMono p with
  | none =>
    have hp0 : p = 0 := Poly.minMono_eq_none_iff.mp hmin
    subst hp0; simp [Poly.firstNeg, Poly.minMono_eq_none_iff.mpr rfl]
  | some m =>
    obtain ⟨hm, hle⟩ := Poly.minMono_spec hmin
    have hmin' : Poly.minMono (MvPolynomial.rename g p) = some (m.map g) := by
      rw [Poly.minMono_eq_some_iff]
      refine ⟨(hmonos _).mpr ⟨m, hm, rfl⟩, fun n hn => ?_⟩
      obtain ⟨m', hm', rfl⟩ := (hmonos n).mp hn
      rcases hle m' hm' with rfl | hlt
      · exact .inl rfl
      · exact .inr ((hgrlex m m').mpr hlt)
    simp only [Poly.firstNeg, hmin, hmin', hcoeff]

theorem num_map [LinearOrder β] {g : α → β} {h : β → α}
    (hleft : Function.LeftInverse h g) (hg : StrictMono g) (f : Frac α) :
    num (map g f) = MvPolynomial.rename g (num f) := by
  have hq : MvPolynomial.rename g (den f) ≠ 0 :=
    fun h0 => den_ne_zero f (MvPolynomial.rename_injective g hleft.injective (by simpa using h0))
  have hcop := rename_isRelPrime hleft (den_ne_zero f) (isRelPrime_num_den f)
  have hfn : Poly.firstNeg (MvPolynomial.rename g (den f)) = false := by
    rw [firstNeg_rename hg, firstNeg_den]
  exact (num_den_eq_of_isCanonical ⟨hq, rfl, hcop, hfn⟩).1

theorem den_map [LinearOrder β] {g : α → β} {h : β → α}
    (hleft : Function.LeftInverse h g) (hg : StrictMono g) (f : Frac α) :
    den (map g f) = MvPolynomial.rename g (den f) := by
  have hq : MvPolynomial.rename g (den f) ≠ 0 :=
    fun h0 => den_ne_zero f (MvPolynomial.rename_injective g hleft.injective (by simpa using h0))
  have hcop := rename_isRelPrime hleft (den_ne_zero f) (isRelPrime_num_den f)
  have hfn : Poly.firstNeg (MvPolynomial.rename g (den f)) = false := by
    rw [firstNeg_rename hg, firstNeg_den]
  exact (num_den_eq_of_isCanonical ⟨hq, rfl, hcop, hfn⟩).2

theorem vars_map [LinearOrder β] {g : α → β} {h : β → α}
    (hleft : Function.LeftInverse h g) (hg : StrictMono g) (f : Frac α) :
    vars (map g f) = (vars f).image g := by
  classical
  have hren (p : Poly α) : (MvPolynomial.rename g p).vars = p.vars.image g := by
    ext b
    simp only [Finset.mem_image, MvPolynomial.mem_vars_iff_mem_support]
    constructor
    · rintro ⟨d, hd, hb⟩
      rw [MvPolynomial.support_rename_of_injective hg.injective] at hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      have hb' : b ∈ (Finsupp.mapDomain g e).support := hb
      have hsub := Finsupp.mapDomain_support (f := g) (s := e) hb'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hsub
      exact ⟨a, ⟨e, he, ha⟩, rfl⟩
    · rintro ⟨a, ⟨e, he, ha⟩, rfl⟩
      refine ⟨Finsupp.mapDomain g e, ?_, ?_⟩
      · rw [MvPolynomial.support_rename_of_injective hg.injective]
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      · rw [Finsupp.mapDomain_support_of_injective hg.injective]
        exact Finset.mem_image_of_mem g ha
  simp only [vars, num_map hleft hg, den_map hleft hg, hren, Finset.image_union]

theorem map_comp {γ : Type _} [LinearOrder β] {g₁ : β → γ} {g₂ : α → β} {h : β → α}
    (hleft : Function.LeftInverse h g₂) (hg₂ : StrictMono g₂) (f : Frac α) :
    map g₁ (map g₂ f) = map (g₁ ∘ g₂) f := by
  rw [map, num_map hleft hg₂, den_map hleft hg₂, MvPolynomial.rename_rename,
    MvPolynomial.rename_rename]
  rfl

@[simp]
theorem map_id (f : Frac α) : map id f = f := by
  simp only [map, MvPolynomial.rename_id]
  exact (eq_num_div_den f).symm

end Map

/-! ### Evaluation -/

section Eval

variable {α β : Type _} [LinearOrder α]

/-- Evaluate a rational function in a field-like structure, sending `var x` to `f x` on the nose. -/
@[rocq_alias cryptis.Frac.eval]
noncomputable def eval (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (rinv : β → β) (f : α → β) (r : Frac α) : β :=
  letI := Classical.decEq (Poly α)
  if den r = 1 then
    Poly.eval radd rO ropp rmul rI f (num r)
  else
    rmul (Poly.eval radd rO ropp rmul rI f (num r))
      (rinv (Poly.eval radd rO ropp rmul rI f (den r)))

@[simp, rocq_alias cryptis.Frac.eval_of_poly]
theorem eval_ofPoly (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (rinv : β → β) (f : α → β) (p : Poly α) :
    eval radd rO ropp rmul rI rinv f (ofPoly p) = Poly.eval radd rO ropp rmul rI f p := by
  simp [eval]

@[simp, rocq_alias cryptis.Frac.eval_var]
theorem eval_var (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (rinv : β → β) (f : α → β) (x : α) :
    eval radd rO ropp rmul rI rinv f (var x) = f x := by
  simp [eval]

@[simp, rocq_alias cryptis.Frac.eval_zero]
theorem eval_zero (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (rinv : β → β) (f : α → β) :
    eval radd rO ropp rmul rI rinv f 0 = rO := by
  simp [eval]

@[simp, rocq_alias cryptis.Frac.eval_one]
theorem eval_one (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (rinv : β → β) (f : α → β) :
    eval radd rO ropp rmul rI rinv f 1 = rI := by
  simp [eval]

theorem eval_hom {γ : Type _} (h : β → γ)
    (radd : β → β → β) (rO : β) (ropp : β → β) (rmul : β → β → β) (rI : β) (rinv : β → β)
    (radd' : γ → γ → γ) (ropp' : γ → γ) (rmul' : γ → γ → γ) (rinv' : γ → γ)
    (f : α → β) (g : α → γ) (r : Frac α)
    (hadd : ∀ a b, h (radd a b) = radd' (h a) (h b))
    (hopp : ∀ a, h (ropp a) = ropp' (h a))
    (hmul : ∀ a b, h (rmul a b) = rmul' (h a) (h b))
    (hinv : ∀ a, h (rinv a) = rinv' (h a))
    (hf : ∀ x ∈ vars r, h (f x) = g x) :
    h (eval radd rO ropp rmul rI rinv f r) =
      eval radd' (h rO) ropp' rmul' (h rI) rinv' g r := by
  classical
  unfold eval
  split_ifs with hd
  · exact Poly.eval_hom h radd rO ropp rmul rI radd' ropp' rmul' f g (num r) hadd hopp hmul
      fun x hx => hf x (Finset.mem_union_left _ hx)
  · rw [hmul, hinv]
    congr 1
    · exact Poly.eval_hom h radd rO ropp rmul rI radd' ropp' rmul' f g (num r) hadd hopp hmul
        fun x hx => hf x (Finset.mem_union_left _ hx)
    · exact congrArg rinv' <| Poly.eval_hom h radd rO ropp rmul rI radd' ropp' rmul' f g (den r)
        hadd hopp hmul fun x hx => hf x (Finset.mem_union_right _ hx)

theorem eval_var_id (r : Frac α) :
    eval (· + ·) 0 (- ·) (· * ·) 1 (·⁻¹) var r = r := by
  classical
  have hpoly (p : Poly α) :
      Poly.eval (· + ·) 0 (- ·) (· * ·) 1 (var (α := α)) p = ofPoly p := by
    have := Poly.eval_hom (ofPoly (α := α)) (· + ·) 0 (- ·) (· * ·) 1 (· + ·) (- ·) (· * ·)
      MvPolynomial.X var p ofPoly_add ofPoly_neg ofPoly_mul (fun _ _ => rfl)
    rw [Poly.eval_X_id, ofPoly_zero, ofPoly_one] at this
    exact this.symm
  unfold eval
  split_ifs with hd
  · rw [hpoly]
    conv_rhs => rw [eq_num_div_den r]
    rw [hd, ofPoly_one, div_one]
  · dsimp only
    rw [hpoly, hpoly, ← div_eq_mul_inv, ← eq_num_div_den r]

theorem eval_ind {P : β → Prop} {radd : β → β → β} {rO : β} {ropp : β → β}
    {rmul : β → β → β} {rI : β} {rinv : β → β} {f : α → β} {r : Frac α}
    (hO : P rO) (hI : P rI) (hf : ∀ x ∈ vars r, P (f x))
    (hadd : ∀ a b, P a → P b → P (radd a b))
    (hopp : ∀ a, P a → P (ropp a))
    (hmul : ∀ a b, P a → P b → P (rmul a b))
    (hinv : ∀ a, P a → P (rinv a)) :
    P (eval radd rO ropp rmul rI rinv f r) := by
  classical
  unfold eval
  split_ifs with hd
  · exact Poly.eval_ind hO hI (fun x hx => hf x (Finset.mem_union_left _ hx)) hadd hopp hmul
  · exact hmul _ _
      (Poly.eval_ind hO hI (fun x hx => hf x (Finset.mem_union_left _ hx)) hadd hopp hmul)
      (hinv _ (Poly.eval_ind hO hI (fun x hx => hf x (Finset.mem_union_right _ hx)) hadd hopp hmul))

end Eval

end Frac

end Cryptis
