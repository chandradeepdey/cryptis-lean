module

public import Cryptis.Lib.Frac

/-! Restricting a polynomial to a secret monomial.

Given a predicate `pub : α → Bool` identifying public atoms, every monomial splits into its
secret part and its public part (`secretPart_add_publicPart`). `restrict pub σ p` keeps only the
monomials of `p` whose secret part is `σ`. Multiplying by a polynomial over public atoms commutes
with restriction (`restrict_mul_pub`), so secret parts are preserved under multiplication and
cancellation by public polynomials. -/

@[expose] public section

namespace Cryptis

namespace PolyRestrict

variable {α : Type _}

/-- The secret variables of a monomial. -/
@[rocq_alias cryptis.PolyRestrict.secret_part]
def secretPart (pub : α → Bool) (m : Multiset α) : Multiset α :=
  m.filter fun x => !pub x

/-- The public variables of a monomial. -/
@[rocq_alias cryptis.PolyRestrict.public_part]
def publicPart (pub : α → Bool) (m : Multiset α) : Multiset α :=
  m.filter fun x => pub x

/-- Every variable in `p` is public. -/
@[rocq_alias cryptis.PolyRestrict.over_pub]
def OverPub (pub : α → Bool) (p : Poly α) : Prop :=
  ∀ x ∈ p.vars, pub x = true

@[rocq_alias cryptis.PolyRestrict.secret_part_public_part]
theorem secretPart_add_publicPart (pub : α → Bool) (m : Multiset α) :
    secretPart pub m + publicPart pub m = m := by
  simpa [secretPart, publicPart, add_comm] using Multiset.filter_add_not (fun x => pub x = true) m

@[simp, rocq_alias cryptis.PolyRestrict.secret_part_disj_union]
theorem secretPart_add (pub : α → Bool) (m n : Multiset α) :
    secretPart pub (m + n) = secretPart pub m + secretPart pub n :=
  Multiset.filter_add _ m n

@[simp]
theorem publicPart_add (pub : α → Bool) (m n : Multiset α) :
    publicPart pub (m + n) = publicPart pub m + publicPart pub n :=
  Multiset.filter_add _ m n

@[rocq_alias cryptis.PolyRestrict.secret_part_pub]
theorem secretPart_eq_zero_of_pub {pub : α → Bool} {m : Multiset α}
    (h : ∀ x ∈ m, pub x = true) :
    secretPart pub m = 0 := by
  simp only [secretPart, Multiset.filter_eq_nil]
  intro x hx
  simp [h x hx]

variable [DecidableEq α]

/-- Restrict `p` to the monomials whose secret part equals `σ`. -/
@[rocq_alias cryptis.PolyRestrict.restrict]
noncomputable def restrict (pub : α → Bool) (σ : Multiset α) (p : Poly α) : Poly α :=
  p.support.sum fun d =>
    if secretPart pub d.toMultiset = σ then MvPolynomial.monomial d (p.coeff d) else 0

@[rocq_alias cryptis.PolyRestrict.coeff_restrict]
theorem coeff_restrict (pub : α → Bool) (σ : Multiset α) (d : α →₀ ℕ) (p : Poly α) :
    (restrict pub σ p).coeff d = if secretPart pub d.toMultiset = σ then p.coeff d else 0 := by
  rw [restrict, MvPolynomial.coeff_sum]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single d]
    · split_ifs <;> simp
    · intro e _ hne
      split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hd]; split_ifs <;> rfl
    · intro e he
      have hne : e ≠ d := fun h => hd (h ▸ he)
      split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]

@[simp]
theorem restrict_zero (pub : α → Bool) (σ : Multiset α) : restrict pub σ 0 = 0 := by
  ext d; simp [coeff_restrict]

@[simp]
theorem restrict_add (pub : α → Bool) (σ : Multiset α) (p q : Poly α) :
    restrict pub σ (p + q) = restrict pub σ p + restrict pub σ q := by
  ext d; simp only [coeff_restrict, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

@[simp]
theorem restrict_neg (pub : α → Bool) (σ : Multiset α) (p : Poly α) :
    restrict pub σ (-p) = -restrict pub σ p := by
  ext d; simp only [coeff_restrict, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
  split_ifs <;> simp

@[rocq_alias cryptis.PolyRestrict.restrict_mul_pub]
theorem restrict_mul_pub {pub : α → Bool} {q : Poly α} (hq : OverPub pub q) (σ : Multiset α)
    (p : Poly α) :
    restrict pub σ (p * q) = restrict pub σ p * q := by
  ext d
  rw [coeff_restrict, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hσ
  · refine Finset.sum_congr rfl fun ab hab => ?_
    rw [coeff_restrict]
    by_cases hqb : q.coeff ab.2 = 0
    · simp [hqb]
    · have hb_pub : secretPart pub ab.2.toMultiset = 0 :=
        secretPart_eq_zero_of_pub fun x hx =>
          hq x (Poly.mem_vars_iff.mpr ⟨ab.2.toMultiset, Poly.mem_monos.mpr (by simpa using hqb), hx⟩)
      have ha_eq : secretPart pub ab.1.toMultiset = σ := by
        have hsum : ab.1.toMultiset + ab.2.toMultiset = d.toMultiset := by
          have := congrArg Finsupp.toMultiset (Finset.mem_antidiagonal.mp hab)
          simpa using this
        have := congrArg (secretPart pub) hsum
        rw [secretPart_add, hb_pub, add_zero, hσ] at this
        exact this
      simp [ha_eq]
  · symm
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [coeff_restrict]
    by_cases hqb : q.coeff ab.2 = 0
    · simp [hqb]
    · have hb_pub : secretPart pub ab.2.toMultiset = 0 :=
        secretPart_eq_zero_of_pub fun x hx =>
          hq x (Poly.mem_vars_iff.mpr ⟨ab.2.toMultiset, Poly.mem_monos.mpr (by simpa using hqb), hx⟩)
      have ha_ne : secretPart pub ab.1.toMultiset ≠ σ := by
        intro ha_eq
        apply hσ
        have hsum : ab.1.toMultiset + ab.2.toMultiset = d.toMultiset := by
          have := congrArg Finsupp.toMultiset (Finset.mem_antidiagonal.mp hab)
          simpa using this
        have := congrArg (secretPart pub) hsum
        rw [secretPart_add, hb_pub, add_zero, ha_eq] at this
        exact this.symm
      simp [ha_ne]

theorem restrict_ne_zero_iff {pub : α → Bool} {σ : Multiset α} {p : Poly α} :
    restrict pub σ p ≠ 0 ↔ ∃ ν ∈ Poly.monos p, secretPart pub ν = σ := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext d
    rw [coeff_restrict]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hσ
    · by_contra hc
      exact h d.toMultiset (Poly.mem_monos.mpr (by simpa using hc)) hσ
    · rfl
  · rintro ⟨ν, hν, hσ⟩ h0
    have hc := congrArg (fun q : Poly α => q.coeff ν.toFinsupp) h0
    rw [coeff_restrict, Multiset.toFinsupp_toMultiset] at hc
    simp only [hσ, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact Poly.mem_monos.mp hν hc

theorem overPub_mul {pub : α → Bool} {p q : Poly α} (hp : OverPub pub p) (hq : OverPub pub q) :
    OverPub pub (p * q) := fun x hx =>
  (Finset.mem_union.mp (MvPolynomial.vars_mul p q hx)).elim (hp x) (hq x)

theorem restrict_mul_mono {pub : α → Bool} {σ m : Multiset α} {p : Poly α}
    (h : restrict pub σ (Poly.mono m * p) ≠ 0) :
    ∃ μ ∈ Poly.monos p, secretPart pub (m + μ) = σ := by
  obtain ⟨ν, hν, hσ⟩ := restrict_ne_zero_iff.mp h
  rw [Poly.mem_monos, Poly.mono, MvPolynomial.coeff_monomial_mul'] at hν
  split_ifs at hν with hle
  · refine ⟨(ν.toFinsupp - m.toFinsupp).toMultiset, Poly.mem_monos.mpr (by simpa using hν), ?_⟩
    have hadd : m + (ν.toFinsupp - m.toFinsupp).toMultiset = ν := by
      apply Multiset.toFinsupp.injective
      rw [Multiset.toFinsupp_add, Finsupp.toMultiset_toFinsupp, add_tsub_cancel_of_le hle]
    rwa [hadd]
  · exact absurd rfl hν

end PolyRestrict

namespace PolyRestrict

section Frac

variable {α : Type _} [LinearOrder α]

theorem restrict_add_frac {pub : α → Bool} {σ : Multiset α} {r₁ r₂ : Frac α}
    (o₁ : OverPub pub (Frac.den r₁)) (o₂ : OverPub pub (Frac.den r₂))
    (h : restrict pub σ (Frac.num (r₁ + r₂)) ≠ 0) :
    restrict pub σ (Frac.num r₁) ≠ 0 ∨ restrict pub σ (Frac.num r₂) ≠ 0 := by
  have hd₁ : Frac.den r₁ ≠ 0 := Frac.den_ne_zero r₁
  have hd₂ : Frac.den r₂ ≠ 0 := Frac.den_ne_zero r₂
  have hd₁₂ : Frac.den (r₁ + r₂) ≠ 0 := Frac.den_ne_zero (r₁ + r₂)
  have o₁₂ : OverPub pub (Frac.den (r₁ + r₂)) := fun x hx =>
    (Finset.mem_union.mp (Frac.vars_den_add r₁ r₂ hx)).elim (o₁ x) (o₂ x)
  have hcross : Frac.num (r₁ + r₂) * (Frac.den r₁ * Frac.den r₂) =
      (Frac.num r₁ * Frac.den r₂ + Frac.num r₂ * Frac.den r₁) * Frac.den (r₁ + r₂) := by
    apply Frac.ofPoly_injective
    have h1' : Frac.ofPoly (Frac.den r₁) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₁
    have h2' : Frac.ofPoly (Frac.den r₂) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₂
    have h12' : Frac.ofPoly (Frac.den (r₁ + r₂)) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₁₂
    have heq : Frac.ofPoly (Frac.num (r₁ + r₂)) / Frac.ofPoly (Frac.den (r₁ + r₂)) =
        Frac.ofPoly (Frac.num r₁) / Frac.ofPoly (Frac.den r₁) +
        Frac.ofPoly (Frac.num r₂) / Frac.ofPoly (Frac.den r₂) := by
      rw [← Frac.eq_num_div_den, ← Frac.eq_num_div_den, ← Frac.eq_num_div_den]
    rw [div_add_div _ _ h1' h2', div_eq_div_iff h12' (mul_ne_zero h1' h2')] at heq
    simp only [Frac.ofPoly_add, Frac.ofPoly_mul]
    linear_combination heq
  have hr := congrArg (restrict pub σ) hcross
  rw [restrict_mul_pub (overPub_mul o₁ o₂), restrict_mul_pub o₁₂, restrict_add,
    restrict_mul_pub o₂, restrict_mul_pub o₁] at hr
  by_contra hboth
  push Not at hboth
  rw [hboth.1, hboth.2] at hr
  simp only [zero_mul, add_zero] at hr
  exact (mul_eq_zero.mp hr).elim h (mul_ne_zero hd₁ hd₂)

theorem restrict_mul_frac_num {pub : α → Bool} {σ : Multiset α} {r₁ r₂ : Frac α}
    (o₁ : OverPub pub (Frac.den r₁)) (o₂ : OverPub pub (Frac.den r₂))
    (h : restrict pub σ (Frac.num (r₁ * r₂)) ≠ 0) :
    restrict pub σ (Frac.num r₁ * Frac.num r₂) ≠ 0 := by
  have hd₁ : Frac.den r₁ ≠ 0 := Frac.den_ne_zero r₁
  have hd₂ : Frac.den r₂ ≠ 0 := Frac.den_ne_zero r₂
  have hd₁₂ : Frac.den (r₁ * r₂) ≠ 0 := Frac.den_ne_zero (r₁ * r₂)
  have o₁₂ : OverPub pub (Frac.den (r₁ * r₂)) := fun x hx =>
    (Finset.mem_union.mp (Frac.vars_den_mul r₁ r₂ hx)).elim (o₁ x) (o₂ x)
  have hcross : Frac.num (r₁ * r₂) * (Frac.den r₁ * Frac.den r₂) =
      (Frac.num r₁ * Frac.num r₂) * Frac.den (r₁ * r₂) := by
    apply Frac.ofPoly_injective
    have h1' : Frac.ofPoly (Frac.den r₁) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₁
    have h2' : Frac.ofPoly (Frac.den r₂) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₂
    have h12' : Frac.ofPoly (Frac.den (r₁ * r₂)) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₁₂
    have heq : Frac.ofPoly (Frac.num (r₁ * r₂)) / Frac.ofPoly (Frac.den (r₁ * r₂)) =
        (Frac.ofPoly (Frac.num r₁) / Frac.ofPoly (Frac.den r₁)) *
        (Frac.ofPoly (Frac.num r₂) / Frac.ofPoly (Frac.den r₂)) := by
      rw [← Frac.eq_num_div_den, ← Frac.eq_num_div_den, ← Frac.eq_num_div_den]
    rw [div_mul_div_comm, div_eq_div_iff h12' (mul_ne_zero h1' h2')] at heq
    simpa [Frac.ofPoly_mul] using heq
  have hr := congrArg (restrict pub σ) hcross
  rw [restrict_mul_pub (overPub_mul o₁ o₂), restrict_mul_pub o₁₂] at hr
  intro h0
  rw [h0, zero_mul] at hr
  exact (mul_eq_zero.mp hr).elim h (mul_ne_zero hd₁ hd₂)

theorem restrict_mul_frac {pub : α → Bool} {σ : Multiset α} {r₁ r₂ : Frac α}
    (o₁ : OverPub pub (Frac.den r₁)) (on₂ : OverPub pub (Frac.num r₂))
    (od₂ : OverPub pub (Frac.den r₂))
    (h : restrict pub σ (Frac.num (r₁ * r₂)) ≠ 0) :
    restrict pub σ (Frac.num r₁) ≠ 0 := by
  have h1 := restrict_mul_frac_num o₁ od₂ h
  rw [restrict_mul_pub on₂] at h1
  intro h0; rw [h0, zero_mul] at h1; exact h1 rfl

end Frac

end PolyRestrict

end Cryptis
