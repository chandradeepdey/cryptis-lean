module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Cryptis.Lib.MSet
public import Cryptis.Lib.SMS

/-! Multivariate integer polynomials, built on Mathlib's `MvPolynomial α ℤ`.

`Poly α` is `MvPolynomial α ℤ`, which directly provides `CommRing`, `IsDomain`, and
`UniqueFactorizationMonoid` from Mathlib. This module adds the Cryptis-specific bridge:

- Monomials indexed by `Multiset α` via `Finsupp.equivMultiset` (`mono`, `monos`).
- The additive equivalence `toSMS : Poly α → SMS (Multiset α)` used to encode polynomials for
  HeapLang (`Encode (Poly α)`) and to evaluate them without inserting redundant units (`eval`).
- Canonical sign normalization (`firstNeg`), testing whether the `grlex`-least monomial has a
  negative coefficient, together with the classification of units (`isUnit_iff`). -/

@[expose] public section

namespace Cryptis

/-- Multivariate integer polynomials over `α`. -/
@[rocq_alias cryptis.Poly.poly]
abbrev Poly (α : Type _) := MvPolynomial α ℤ

namespace Poly

section Basic

variable {α : Type _} [DecidableEq α]

/-- The monic monomial corresponding to a multiset of variables. -/
@[rocq_alias cryptis.Poly.mono]
noncomputable def mono (m : Multiset α) : Poly α :=
  MvPolynomial.monomial m.toFinsupp 1

@[simp]
theorem mono_zero : mono (0 : Multiset α) = 1 := by
  simp [mono, MvPolynomial.monomial_zero']

@[simp]
theorem mono_singleton (x : α) : mono ({x} : Multiset α) = MvPolynomial.X x := by
  simp [mono, MvPolynomial.X]

@[simp, rocq_alias cryptis.Poly.mul_mono]
theorem mono_add (m n : Multiset α) : mono (m + n) = mono m * mono n := by
  simp [mono, MvPolynomial.monomial_mul_monomial]

theorem mono_ne_zero (m : Multiset α) : mono m ≠ 0 := by
  intro h
  have := congrArg (fun p : Poly α => p.coeff m.toFinsupp) h
  simp [mono] at this

theorem mono_injective : Function.Injective (mono (α := α)) := fun m n h => by
  have hc := congrArg (fun p : Poly α => p.coeff m.toFinsupp) h
  simp only [mono, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
  by_contra hne
  have : n.toFinsupp ≠ m.toFinsupp := fun e => hne (Multiset.toFinsupp.injective e).symm
  simp [this] at hc

/-- The finite set of monomials (as multisets) appearing with nonzero coefficient in `p`. -/
@[rocq_alias cryptis.Poly.monos]
noncomputable def monos (p : Poly α) : Finset (Multiset α) :=
  p.support.image Finsupp.toMultiset

theorem mem_monos {p : Poly α} {m : Multiset α} :
    m ∈ monos p ↔ p.coeff m.toFinsupp ≠ 0 := by
  simp only [monos, Finset.mem_image, MvPolynomial.mem_support_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa using hd
  · intro hm
    exact ⟨m.toFinsupp, hm, Multiset.toFinsupp_toMultiset m⟩

@[simp]
theorem monos_zero : monos (0 : Poly α) = ∅ := by
  simp [monos]

@[simp]
theorem monos_mono (m : Multiset α) : monos (mono m) = {m} := by
  ext n
  simp only [mem_monos, mono, MvPolynomial.coeff_monomial, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hne
    have : m.toFinsupp ≠ n.toFinsupp := fun e => hne (Multiset.toFinsupp.injective e).symm
    simp [this] at h
  · rintro rfl; simp

theorem monos_eq_empty_iff {p : Poly α} : monos p = ∅ ↔ p = 0 := by
  simp [monos]

/-- Whether `p` is a monic monomial. -/
@[rocq_alias cryptis.Poly.is_mono]
def IsMono (p : Poly α) : Prop := ∃ m, p = mono m

theorem isMono_mono (m : Multiset α) : IsMono (mono m) := ⟨m, rfl⟩

theorem isMono_one : IsMono (1 : Poly α) := ⟨0, mono_zero.symm⟩

theorem isMono_X (x : α) : IsMono (MvPolynomial.X x) := ⟨{x}, (mono_singleton x).symm⟩

theorem isMono_mul {p q : Poly α} (hp : IsMono p) (hq : IsMono q) : IsMono (p * q) := by
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨n, rfl⟩ := hq
  exact ⟨m + n, (mono_add m n).symm⟩

/-- The signed multiset of monomials of `p`. -/
@[rocq_alias cryptis.Poly.car]
noncomputable def toSMS (p : Poly α) : SMS (Multiset α) :=
  p.support.sum fun d => (p.coeff d) • ({d.toMultiset} : SMS (Multiset α))

theorem count_toSMS (m : Multiset α) (p : Poly α) :
    (toSMS p).count m = p.coeff m.toFinsupp := by
  have hcount : ∀ (s : Finset (α →₀ ℕ)) (f : (α →₀ ℕ) → ℤ),
      (s.sum fun d => f d • ({d.toMultiset} : SMS (Multiset α))).count m =
        s.sum fun d => if d.toMultiset = m then f d else 0 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SMS.count_add, ih]
      congr 1
      have hz := map_zsmul (AddMonoidHom.mk' (SMS.count m) (SMS.count_add m)) (f a) {a.toMultiset}
      simp only [AddMonoidHom.mk'_apply, SMS.count_singleton] at hz
      rw [hz]
      by_cases h : a.toMultiset = m
      · simp [h]
      · simp [h, Ne.symm h]
  rw [toSMS, hcount]
  by_cases hm : m.toFinsupp ∈ p.support
  · rw [Finset.sum_eq_single m.toFinsupp]
    · simp
    · intro d _ hne
      have : d.toMultiset ≠ m := fun e => hne (by rw [← e, Finsupp.toMultiset_toFinsupp])
      simp [this]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hm).symm
    · intro d hd
      have : d.toMultiset ≠ m := fun e => hm (by rw [← e, Finsupp.toMultiset_toFinsupp]; exact hd)
      simp [this]

theorem toSMS_injective : Function.Injective (toSMS (α := α)) := fun p q h => by
  ext d
  have hc := congrArg (SMS.count d.toMultiset) h
  simpa only [count_toSMS, Finsupp.toMultiset_toFinsupp] using hc

@[simp, rocq_alias cryptis.Poly.car_zero]
theorem toSMS_zero : toSMS (0 : Poly α) = 0 := by
  simp [toSMS]

@[simp, rocq_alias cryptis.Poly.car_mono]
theorem toSMS_mono (m : Multiset α) : toSMS (mono m) = {m} := by
  apply SMS.ext
  intro n
  rw [count_toSMS, mono, MvPolynomial.coeff_monomial, SMS.count_singleton]
  by_cases h : m = n
  · subst h; simp
  · have h' : m.toFinsupp ≠ n.toFinsupp := fun e => h (Multiset.toFinsupp.injective e)
    simp [h', Ne.symm h]

@[simp, rocq_alias cryptis.Poly.car_one]
theorem toSMS_one : toSMS (1 : Poly α) = {0} := by
  rw [← mono_zero, toSMS_mono]

@[simp, rocq_alias cryptis.Poly.car_add]
theorem toSMS_add (p q : Poly α) : toSMS (p + q) = toSMS p + toSMS q := by
  apply SMS.ext
  intro m
  simp [SMS.count_add, count_toSMS]

@[simp, rocq_alias cryptis.Poly.car_opp]
theorem toSMS_neg (p : Poly α) : toSMS (-p) = -toSMS p := by
  apply SMS.ext
  intro m
  simp [SMS.count_neg, count_toSMS]

theorem mem_toSMS_iff {p : Poly α} {m : Multiset α} :
    m ∈ toSMS p ↔ m ∈ monos p := by
  rw [SMS.mem_iff_count_ne_zero, count_toSMS, mem_monos]

theorem toSMS_monomial (d : α →₀ ℕ) (a : ℤ) :
    toSMS (MvPolynomial.monomial d a) = a • ({d.toMultiset} : SMS (Multiset α)) := by
  apply SMS.ext
  intro m
  rw [count_toSMS, MvPolynomial.coeff_monomial]
  have hz := map_zsmul (AddMonoidHom.mk' (SMS.count m) (SMS.count_add m)) a {d.toMultiset}
  simp only [AddMonoidHom.mk'_apply, SMS.count_singleton] at hz
  rw [hz]
  by_cases h : d.toMultiset = m
  · have h' : d = m.toFinsupp := by rw [← h, Finsupp.toMultiset_toFinsupp]
    rw [h']; simp
  · have h' : d ≠ m.toFinsupp := fun e => h (by rw [e, Multiset.toFinsupp_toMultiset])
    simp [h', Ne.symm h]

theorem toSMS_mul (p q : Poly α) :
    toSMS (p * q) = (toSMS p).bind fun m => (toSMS q).map fun n => m + n := by
  have hbind_add_fn (s : SMS (Multiset α)) (f g : Multiset α → SMS (Multiset α)) :
      s.bind (fun m => f m + g m) = s.bind f + s.bind g := by
    induction s using SMS.induction with
    | zero => simp
    | add x s ih => simp [SMS.bind_add, ih]; abel
    | sub x s ih => simp [SMS.bind_add, SMS.bind_neg, ih]; abel
  have hmap_zsmul (k : ℤ) (s : SMS (Multiset α)) (f : Multiset α → Multiset α) :
      (k • s).map f = k • s.map f := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, SMS.map_add, ih]
    | pred n ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul, SMS.map_add, SMS.map_neg, ih]
  have hbind_zsmul (k : ℤ) (s : SMS (Multiset α)) (f : Multiset α → SMS (Multiset α)) :
      (k • s).bind f = k • s.bind f := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, SMS.bind_add, ih]
    | pred n ih =>
      rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul, SMS.bind_add, SMS.bind_neg, ih]
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    induction q using MvPolynomial.induction_on' with
    | monomial e b =>
      rw [MvPolynomial.monomial_mul_monomial, toSMS_monomial, toSMS_monomial, toSMS_monomial]
      rw [hbind_zsmul, SMS.bind_singleton, hmap_zsmul, SMS.map_singleton, ← mul_zsmul,
        Finsupp.toMultiset_add]
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, toSMS_add, ih₁, ih₂, toSMS_add]
      simpa only [SMS.map_add] using (hbind_add_fn _ _ _).symm
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, toSMS_add, ih₁, ih₂, toSMS_add, SMS.bind_add]

theorem mem_vars_iff {p : Poly α} {x : α} :
    x ∈ p.vars ↔ ∃ m ∈ monos p, x ∈ m := by
  rw [MvPolynomial.mem_vars_iff_mem_support]
  constructor
  · rintro ⟨d, hd, hx⟩
    exact ⟨d.toMultiset, mem_monos.mpr (by simpa using MvPolynomial.mem_support_iff.mp hd),
      by simpa [Finsupp.mem_support_iff] using hx⟩
  · rintro ⟨m, hm, hx⟩
    exact ⟨m.toFinsupp, MvPolynomial.mem_support_iff.mpr (mem_monos.mp hm),
      Finsupp.mem_support_iff.mpr (by simpa using hx)⟩

end Basic

/-! ### Encoding -/

section Encode

variable {α : Type _} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] [Encode α]

/-- Encode an `SMS` as the pair of its sorted positive and negative parts. -/
instance instEncodeSMS : Encode (SMS α) :=
  ⟨fun s => encode (s.posPart, s.negPart)⟩

theorem encode_sms_eq (s : SMS α) : encode s = encode (s.posPart, s.negPart) := rfl

end Encode

section EncodePoly

variable {α : Type _} [LinearOrder α] [Encode α]

@[rocq_alias cryptis.repr_poly]
noncomputable instance instEncode : Encode (Poly α) :=
  ⟨fun p => encode (toSMS p)⟩

@[rocq_alias cryptis.repr_polyE]
theorem encode_eq (p : Poly α) : encode p = encode (toSMS p) := rfl

end EncodePoly

/-! ### Canonical sign (`firstNeg`) and units -/

section Sign

variable {α : Type _} [LinearOrder α]

/-- The `grlex`-least monomial of a nonzero polynomial. -/
noncomputable def minMono (p : Poly α) : Option (Multiset α) :=
  MSet.grlexMin (MSet.toSortedList (toSMS p).elements)

theorem minMono_eq_none_iff {p : Poly α} : minMono p = none ↔ p = 0 := by
  rw [minMono, MSet.grlexMin_eq_none_iff]
  constructor
  · intro h
    have he : (toSMS p).elements = 0 := by rw [← MSet.coe_toSortedList (toSMS p).elements, h]; rfl
    have h0 : toSMS p = 0 := by
      cases hs : toSMS p with
      | mk pos neg disj =>
        simp [SMS.elements, hs] at he
        exact SMS.ext fun x => by simp [SMS.count, he.1, he.2]
    exact toSMS_injective (h0.trans toSMS_zero.symm)
  · rintro rfl; simp

theorem minMono_spec {p : Poly α} {m : Multiset α} (h : minMono p = some m) :
    m ∈ monos p ∧ ∀ n ∈ monos p, n = m ∨ MSet.grlexLt m n := by
  obtain ⟨hm, hmin⟩ := MSet.grlexMin_spec h
  rw [MSet.mem_toSortedList, SMS.mem_elements, mem_toSMS_iff] at hm
  refine ⟨hm, fun n hn => hmin n ?_⟩
  rwa [MSet.mem_toSortedList, SMS.mem_elements, mem_toSMS_iff]

theorem minMono_eq_some_iff {p : Poly α} {m : Multiset α} :
    minMono p = some m ↔ m ∈ monos p ∧ ∀ n ∈ monos p, n = m ∨ MSet.grlexLt m n := by
  constructor
  · exact minMono_spec
  · rintro ⟨hm, hmin⟩
    cases h : minMono p with
    | none =>
      have hp0 := minMono_eq_none_iff.mp h
      subst hp0; simp at hm
    | some m' =>
      obtain ⟨hm', hmin'⟩ := minMono_spec h
      rcases hmin m' hm' with rfl | hlt
      · rfl
      · rcases hmin' m hm with rfl | hlt'
        · rfl
        · exact absurd (MSet.grlexLt_trans hlt hlt') (MSet.grlexLt_irrefl m)

@[simp]
theorem minMono_neg (p : Poly α) : minMono (-p) = minMono p := by
  simp [minMono, toSMS_neg]

@[simp]
theorem minMono_mono (m : Multiset α) : minMono (mono m) = some m :=
  minMono_eq_some_iff.mpr ⟨by simp, fun n hn => .inl (by simpa using hn)⟩

theorem minMono_mul {p q : Poly α} {m n : Multiset α}
    (hp : minMono p = some m) (hq : minMono q = some n) :
    minMono (p * q) = some (m + n) ∧
      (p * q).coeff (m + n).toFinsupp = p.coeff m.toFinsupp * q.coeff n.toFinsupp := by
  obtain ⟨hm, hmin_p⟩ := minMono_spec hp
  obtain ⟨hn, hmin_q⟩ := minMono_spec hq
  have hcoeff : (p * q).coeff (m + n).toFinsupp = p.coeff m.toFinsupp * q.coeff n.toFinsupp := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (m.toFinsupp, n.toFinsupp)]
    · rintro ⟨a, b⟩ hab hne
      by_cases ha : p.coeff a = 0
      · simp [ha]
      · by_cases hb : q.coeff b = 0
        · simp [hb]
        · exfalso
          have ha' : a.toMultiset ∈ monos p := mem_monos.mpr (by simpa using ha)
          have hb' : b.toMultiset ∈ monos q := mem_monos.mpr (by simpa using hb)
          have hsum : a.toMultiset + b.toMultiset = m + n := by
            have := congrArg Finsupp.toMultiset (Finset.mem_antidiagonal.mp hab)
            simpa using this
          rcases hmin_p a.toMultiset ha' with hea | hlta
          · rcases hmin_q b.toMultiset hb' with heb | hltb
            · apply hne; ext <;> simp [← hea, ← heb]
            · have hlt := MSet.grlexLt_add_left m hltb
              rw [hea] at hsum
              rw [hsum] at hlt
              exact MSet.grlexLt_irrefl _ hlt
          · rcases hmin_q b.toMultiset hb' with heb | hltb
            · have hlt := MSet.grlexLt_add_right n hlta
              rw [heb] at hsum
              rw [hsum] at hlt
              exact MSet.grlexLt_irrefl _ hlt
            · have hlt := MSet.grlexLt_trans (MSet.grlexLt_add_right n hlta)
                (MSet.grlexLt_add_left a.toMultiset hltb)
              rw [hsum] at hlt
              exact MSet.grlexLt_irrefl _ hlt
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (Multiset.toFinsupp_add m n).symm) h
  refine ⟨minMono_eq_some_iff.mpr ⟨mem_monos.mpr ?_, fun k hk => ?_⟩, hcoeff⟩
  · rw [hcoeff]
    exact mul_ne_zero (mem_monos.mp hm) (mem_monos.mp hn)
  · rw [mem_monos, MvPolynomial.coeff_mul] at hk
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have ha : a.toMultiset ∈ monos p := mem_monos.mpr (by simpa using left_ne_zero_of_mul hne)
    have hb : b.toMultiset ∈ monos q := mem_monos.mpr (by simpa using right_ne_zero_of_mul hne)
    have hk_eq : k = a.toMultiset + b.toMultiset := by
      have := congrArg Finsupp.toMultiset (Finset.mem_antidiagonal.mp hab)
      simpa using this.symm
    rw [hk_eq]
    rcases hmin_p a.toMultiset ha with hea | hlta
    · rcases hmin_q b.toMultiset hb with heb | hltb
      · exact .inl (by rw [hea, heb])
      · exact .inr (hea ▸ MSet.grlexLt_add_left m hltb)
    · rcases hmin_q b.toMultiset hb with heb | hltb
      · exact .inr (heb ▸ MSet.grlexLt_add_right n hlta)
      · exact .inr (MSet.grlexLt_trans (MSet.grlexLt_add_right n hlta)
          (MSet.grlexLt_add_left a.toMultiset hltb))

/-- Whether the `grlex`-least monomial of `p` has a negative coefficient. -/
@[rocq_alias cryptis.Poly.first_neg]
noncomputable def firstNeg (p : Poly α) : Bool :=
  match minMono p with
  | some m => decide (p.coeff m.toFinsupp < 0)
  | none => false

@[simp, rocq_alias cryptis.Poly.first_neg_zero]
theorem firstNeg_zero : firstNeg (0 : Poly α) = false := by
  simp [firstNeg, minMono_eq_none_iff.mpr rfl]

@[simp, rocq_alias cryptis.Poly.first_neg_mono]
theorem firstNeg_mono (m : Multiset α) : firstNeg (mono m) = false := by
  rw [firstNeg, minMono_mono]
  simp [mono]

@[simp, rocq_alias cryptis.Poly.first_neg_one]
theorem firstNeg_one : firstNeg (1 : Poly α) = false := by
  rw [← mono_zero, firstNeg_mono]

@[rocq_alias cryptis.Poly.first_neg_opp]
theorem firstNeg_neg {p : Poly α} (hp : p ≠ 0) : firstNeg (-p) = !firstNeg p := by
  cases hm : minMono p with
  | none => exact absurd (minMono_eq_none_iff.mp hm) hp
  | some m =>
    have hne : p.coeff m.toFinsupp ≠ 0 := mem_monos.mp (minMono_spec hm).1
    simp only [firstNeg, minMono_neg, hm, MvPolynomial.coeff_neg]
    by_cases h : p.coeff m.toFinsupp < 0 <;> simp [h] <;> omega

theorem firstNeg_mul {p q : Poly α} (hp : p ≠ 0) (hq : q ≠ 0) :
    firstNeg (p * q) = xor (firstNeg p) (firstNeg q) := by
  cases hmp : minMono p with
  | none => exact absurd (minMono_eq_none_iff.mp hmp) hp
  | some m =>
    cases hmq : minMono q with
    | none => exact absurd (minMono_eq_none_iff.mp hmq) hq
    | some n =>
      obtain ⟨hmn, hc⟩ := minMono_mul hmp hmq
      have hcp : p.coeff m.toFinsupp ≠ 0 := mem_monos.mp (minMono_spec hmp).1
      have hcq : q.coeff n.toFinsupp ≠ 0 := mem_monos.mp (minMono_spec hmq).1
      simp only [firstNeg, hmp, hmq, hmn, hc]
      rcases lt_or_gt_of_ne hcp with h1 | h1 <;> rcases lt_or_gt_of_ne hcq with h2 | h2
      · simp [h1, h2, not_lt_of_gt (mul_pos_of_neg_of_neg h1 h2)]
      · simp [h1, not_lt_of_gt h2, mul_neg_of_neg_of_pos h1 h2]
      · simp [not_lt_of_gt h1, h2, mul_neg_of_pos_of_neg h1 h2]
      · simp [not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt (mul_pos h1 h2)]

omit [LinearOrder α] in
/-- The only units of `MvPolynomial α ℤ` are `1` and `-1`. -/
@[rocq_alias cryptis.PolyGcd.unit_pm1]
theorem isUnit_iff {p : Poly α} : IsUnit p ↔ p = 1 ∨ p = -1 := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases Int.isUnit_iff.mp ha with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, isUnit_one, by simp⟩
    · exact ⟨-1, isUnit_one.neg, by simp⟩

end Sign

/-! ### Evaluation -/

section Eval

variable {α β : Type _} [LinearOrder α]

/-- Evaluate a polynomial in a ring-like structure, sending `X x` to `f x` on the nose. -/
@[rocq_alias cryptis.Poly.eval]
noncomputable def eval (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (f : α → β) (p : Poly α) : β :=
  SMS.eval radd rO ropp (MSet.eval rmul rI f) (toSMS p)

@[simp, rocq_alias cryptis.Poly.eval_zero]
theorem eval_zero (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (f : α → β) :
    eval radd rO ropp rmul rI f 0 = rO := by
  simp [eval]

@[simp, rocq_alias cryptis.Poly.eval_mono]
theorem eval_mono (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (f : α → β) (m : Multiset α) :
    eval radd rO ropp rmul rI f (mono m) = MSet.eval rmul rI f m := by
  simp [eval]

@[simp, rocq_alias cryptis.Poly.eval_one]
theorem eval_one (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (f : α → β) :
    eval radd rO ropp rmul rI f 1 = rI := by
  rw [← mono_zero, eval_mono, MSet.eval_zero]

@[simp, rocq_alias cryptis.Poly.eval_var]
theorem eval_X (radd : β → β → β) (rO : β) (ropp : β → β)
    (rmul : β → β → β) (rI : β) (f : α → β) (x : α) :
    eval radd rO ropp rmul rI f (MvPolynomial.X x) = f x := by
  rw [← mono_singleton, eval_mono, MSet.eval_singleton]

theorem eval_hom {γ : Type _} (h : β → γ)
    (radd : β → β → β) (rO : β) (ropp : β → β) (rmul : β → β → β) (rI : β)
    (radd' : γ → γ → γ) (ropp' : γ → γ) (rmul' : γ → γ → γ)
    (f : α → β) (g : α → γ) (p : Poly α)
    (hadd : ∀ a b, h (radd a b) = radd' (h a) (h b))
    (hopp : ∀ a, h (ropp a) = ropp' (h a))
    (hmul : ∀ a b, h (rmul a b) = rmul' (h a) (h b))
    (hf : ∀ x ∈ p.vars, h (f x) = g x) :
    h (eval radd rO ropp rmul rI f p) = eval radd' (h rO) ropp' rmul' (h rI) g p := by
  have hm_hom (m : Multiset α) (hm : m ∈ toSMS p) :
      h (MSet.eval rmul rI f m) = MSet.eval rmul' (h rI) g m :=
    MSet.eval_hom h rmul rmul' rI f g m hmul fun x hx =>
      hf x (mem_vars_iff.mpr ⟨m, mem_toSMS_iff.mp hm, hx⟩)
  unfold eval SMS.eval
  cases hn : MSet.toSortedList (toSMS p).negPart with
  | nil =>
    exact MSet.eval_hom h radd radd' rO _ _ _ hadd fun m hm =>
      hm_hom m (SMS.mem_of_mem_posPart hm)
  | cons y ys =>
    cases hp : MSet.toSortedList (toSMS p).posPart with
    | nil =>
      rw [hopp]
      exact congrArg ropp' <| MSet.eval_hom h radd radd' rO _ _ _ hadd fun m hm =>
        hm_hom m (SMS.mem_of_mem_negPart hm)
    | cons x xs =>
      rw [hadd, hopp]
      congr 1
      · exact MSet.eval_hom h radd radd' rO _ _ _ hadd fun m hm =>
          hm_hom m (SMS.mem_of_mem_posPart hm)
      · exact congrArg ropp' <| MSet.eval_hom h radd radd' rO _ _ _ hadd fun m hm =>
          hm_hom m (SMS.mem_of_mem_negPart hm)

theorem eval_X_id (p : Poly α) :
    eval (· + ·) 0 (- ·) (· * ·) 1 MvPolynomial.X p = p := by
  have heq : Equivalence (Eq (α := Poly α)) := eq_equivalence
  have hm_eval (m : Multiset α) : MSet.eval (· * ·) (1 : Poly α) MvPolynomial.X m = mono m := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons x m ih =>
      have h1 := MSet.eval_add heq (fun h₁ h₂ => by rw [h₁, h₂]) mul_assoc mul_comm one_mul
        MvPolynomial.X {x} m
      simpa only [Multiset.singleton_add, MSet.eval_singleton, ih, ← mono_singleton,
        ← mono_add] using h1
  have hs_eval (s : SMS (Multiset α)) :
      SMS.eval (· + ·) (0 : Poly α) (- ·) (MSet.eval (· * ·) 1 MvPolynomial.X) s =
        s.sum mono := by
    induction s using SMS.induction with
    | zero => simp
    | add m s ih =>
      have h1 := SMS.eval_add heq (fun h₁ h₂ => by rw [h₁, h₂]) (fun h => by rw [h])
        add_assoc add_comm zero_add add_neg_cancel (MSet.eval (· * ·) 1 MvPolynomial.X) {m} s
      simpa only [SMS.eval_singleton, hm_eval, ih, SMS.sum_add, SMS.sum_singleton] using h1
    | sub m s ih =>
      have h1 := SMS.eval_add heq (fun h₁ h₂ => by rw [h₁, h₂]) (fun h => by rw [h])
        add_assoc add_comm zero_add add_neg_cancel (MSet.eval (· * ·) 1 MvPolynomial.X) (-{m}) s
      have h2 := SMS.eval_neg heq (fun h₁ h₂ => by rw [h₁, h₂]) (fun h => by rw [h])
        add_assoc add_comm zero_add add_neg_cancel (MSet.eval (· * ·) 1 MvPolynomial.X) {m}
      simpa only [h2, SMS.eval_singleton, hm_eval, ih, SMS.sum_add, SMS.sum_neg,
        SMS.sum_singleton] using h1
  unfold eval
  rw [hs_eval]
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [toSMS_monomial]
    have hz (k : ℤ) (m : Multiset α) : (k • ({m} : SMS (Multiset α))).sum mono = k • mono m := by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [add_zsmul, add_zsmul, one_zsmul, one_zsmul, SMS.sum_add, SMS.sum_singleton, ih]
      | pred n ih =>
        rw [sub_zsmul, sub_zsmul, one_zsmul, one_zsmul, SMS.sum_add, SMS.sum_neg,
          SMS.sum_singleton, ih]
    rw [hz, mono, Finsupp.toMultiset_toFinsupp, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [toSMS_add, SMS.sum_add, ih₁, ih₂]

theorem eval_ind {P : β → Prop} {radd : β → β → β} {rO : β} {ropp : β → β}
    {rmul : β → β → β} {rI : β} {f : α → β} {p : Poly α}
    (hO : P rO) (hI : P rI) (hf : ∀ x ∈ p.vars, P (f x))
    (hadd : ∀ a b, P a → P b → P (radd a b))
    (hopp : ∀ a, P a → P (ropp a))
    (hmul : ∀ a b, P a → P b → P (rmul a b)) :
    P (eval radd rO ropp rmul rI f p) := by
  have hm (m : Multiset α) (hm : m ∈ toSMS p) : P (MSet.eval rmul rI f m) := by
    refine foldTree_ind hI ?_ hmul
    intro y hy
    simp only [List.mem_map, MSet.mem_toSortedList] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hf x (mem_vars_iff.mpr ⟨m, mem_toSMS_iff.mp hm, hx⟩)
  unfold eval SMS.eval
  cases hn : MSet.toSortedList (toSMS p).negPart with
  | nil =>
    refine foldTree_ind hO ?_ hadd
    intro y hy
    simp only [List.mem_map, MSet.mem_toSortedList] at hy
    obtain ⟨m, hmp, rfl⟩ := hy
    exact hm m (SMS.mem_of_mem_posPart hmp)
  | cons y ys =>
    cases hp : MSet.toSortedList (toSMS p).posPart with
    | nil =>
      refine hopp _ (foldTree_ind hO ?_ hadd)
      intro z hz
      simp only [List.mem_map, MSet.mem_toSortedList] at hz
      obtain ⟨m, hmn, rfl⟩ := hz
      exact hm m (SMS.mem_of_mem_negPart hmn)
    | cons x xs =>
      refine hadd _ _ (foldTree_ind hO ?_ hadd) (hopp _ (foldTree_ind hO ?_ hadd))
      · intro z hz
        simp only [List.mem_map, MSet.mem_toSortedList] at hz
        obtain ⟨m, hmp, rfl⟩ := hz
        exact hm m (SMS.mem_of_mem_posPart hmp)
      · intro z hz
        simp only [List.mem_map, MSet.mem_toSortedList] at hz
        obtain ⟨m, hmn, rfl⟩ := hz
        exact hm m (SMS.mem_of_mem_negPart hmn)

end Eval

end Poly

end Cryptis
