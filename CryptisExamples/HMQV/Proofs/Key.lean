module

public import Cryptis.Lib.DH
public import Cryptis.Lib.PolyRestrict
public import Cryptis.Primitives.PolyGcd
public import CryptisExamples.HMQV.Impl

/-! HMQV key exchange.

Each party holds a long-term key pair `(p_i, P_i = g^p_i)` and an ephemeral key pair
`(x_i, X_i = g^x_i)`. The shared secret is

    K = (X_j · P_j^m_j)^(x_i + m_i · p_i)
      = (X_i · P_i^m_i)^(x_j + m_j · p_j)

where `m_i = H(t_i, X_i, P_j)` and `m_j = H(t_j, X_j, P_i)` use distinct tags `t_i ≠ t_j`.

Exponents form the field `Term.E` (embedded in `Frac Term`), and logarithms at any base are
rational functions in `Frac Term`. The injectivity results (`hmqvK_inj_cross`, `hmqvK_apart_ne_one`,
`hmqvK_inj`) combine multiplier-size comparison (`frac_lin`) with primality of linear exponents, and
the secrecy results (`isPublic_hmqvK_eph`, `isPublic_hmqvK_static`, `isPublic_hmqvK_mixed`,
`isPublic_hmqvK_forged`, `isPublic_hmqvK_honest`) follow from `DH.isPublic_dh_secret_inv_of_le`
applied to surviving monomials in the numerator of `toFrac (log g K)`. -/

@[expose] public section
namespace CryptisExamples.HMQV

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term

/-! ### Prime linear polynomials -/

section LinPrime

variable {α : Type _} [DecidableEq α]

private theorem deg_X_ne {y x : α} (hne : y ≠ x) :
    PolyGcd.deg y (MvPolynomial.X x : Poly α) = 0 := by
  rw [PolyGcd.deg_eq_zero_iff]
  intro d hd
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h; exact Finsupp.single_eq_of_ne hne
  · exact absurd rfl hd

omit [DecidableEq α] in
private theorem deg_X_self (x : α) :
    PolyGcd.deg x (MvPolynomial.X x : Poly α) = 1 := by
  simp [PolyGcd.deg]

private theorem deg_add_le (x : α) (p q : Poly α) :
    PolyGcd.deg x (p + q) ≤ max (PolyGcd.deg x p) (PolyGcd.deg x q) := by
  rw [PolyGcd.deg_le_iff]
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact le_trans (PolyGcd.le_deg_of_coeff_ne_zero (MvPolynomial.mem_support_iff.mp h)) (le_max_left _ _)
  · exact le_trans (PolyGcd.le_deg_of_coeff_ne_zero (MvPolynomial.mem_support_iff.mp h)) (le_max_right _ _)

private theorem deg_mul_zero {x : α} {p q : Poly α}
    (hp : PolyGcd.deg x p = 0) (hq : PolyGcd.deg x q = 0) :
    PolyGcd.deg x (p * q) = 0 := by
  by_cases hp0 : p = 0
  · subst hp0; simp [PolyGcd.deg]
  by_cases hq0 : q = 0
  · subst hq0; simp [PolyGcd.deg]
  rw [PolyGcd.deg_mul hp0 hq0, hp, hq]

private theorem lin_dvd_mul {x : α} {s a b : Poly α}
    (ds : PolyGcd.deg x s ≤ 1) (cs : PolyGcd.coeffx x 1 s = 1)
    (sab : s ∣ a * b) (nsb : ¬ (s ∣ b)) : s ∣ a := by
  have ns : s ≠ 0 := by
    intro h; subst h; rw [PolyGcd.coeffx_zero] at cs; exact zero_ne_one cs
  have hunit : ∀ w : Poly α, PolyGcd.deg x w = 0 → w ∣ s → IsUnit w := by
    intro w dw ws
    have h1 := PolyGcd.dvd_coeffx (k := 1) dw ws
    rw [cs] at h1
    exact isUnit_of_dvd_one h1
  have hirr : Irreducible s := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hdeg := PolyGcd.deg_le_of_dvd (x := x) one_ne_zero hu.dvd
      have h1 : PolyGcd.deg x (1 : Poly α) = 0 := by simp [PolyGcd.deg]
      rw [h1] at hdeg
      have h0 : PolyGcd.deg x s = 0 := Nat.eq_zero_of_le_zero hdeg
      have := PolyGcd.coeffx_above (x := x) (k := 1) (p := s) (by omega)
      rw [cs] at this; exact one_ne_zero this
    · intro u v heq
      have nu : u ≠ 0 := fun h => ns (by rw [heq, h, zero_mul])
      have nv : v ≠ 0 := fun h => ns (by rw [heq, h, mul_zero])
      have hsum : PolyGcd.deg x u + PolyGcd.deg x v ≤ 1 := by
        rw [← PolyGcd.deg_mul nu nv, ← heq]; exact ds
      by_cases du : PolyGcd.deg x u = 0
      · exact .inl (hunit u du ⟨v, heq⟩)
      · have dv : PolyGcd.deg x v = 0 := by omega
        exact .inr (hunit v dv ⟨u, by rw [heq, _root_.mul_comm]⟩)
  exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr |>.dvd_or_dvd sab).resolve_right nsb

private theorem ndvd_deg {y : α} {s q : Poly α}
    (ds : PolyGcd.deg y s ≠ 0) (dq : PolyGcd.deg y q = 0) (nq : q ≠ 0) : ¬ (s ∣ q) := by
  intro h; have := PolyGcd.deg_le_of_dvd (x := y) nq h; omega

private theorem coeffx_lin0 {m : α} {A C : Poly α} (dA : PolyGcd.deg m A = 0) :
    PolyGcd.coeffx m 0 (A + C * MvPolynomial.X m) = A := by
  rw [PolyGcd.coeffx_add, PolyGcd.coeffx_zero_of_deg_eq_zero dA]
  have h0 : PolyGcd.coeffx m 0 (C * MvPolynomial.X m) = 0 := by
    have := PolyGcd.coeffx_mul_X_pow m 0 1 C
    simpa using this
  rw [h0, _root_.add_zero]

private theorem coeffx_lin1 {m : α} {A C : Poly α}
    (dA : PolyGcd.deg m A = 0) (dC : PolyGcd.deg m C = 0) :
    PolyGcd.coeffx m 1 (A + C * MvPolynomial.X m) = C := by
  rw [PolyGcd.coeffx_add, PolyGcd.coeffx_above (by omega : PolyGcd.deg m A < 1), _root_.zero_add]
  have h1 := PolyGcd.coeffx_mul_X_pow m 1 1 C
  simpa [PolyGcd.coeffx_zero_of_deg_eq_zero dC] using h1

private theorem lin_free {y a b c : α} (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) :
    PolyGcd.deg y (MvPolynomial.X a + MvPolynomial.X b * MvPolynomial.X c : Poly α) = 0 := by
  have h := deg_add_le y (MvPolynomial.X a : Poly α) (MvPolynomial.X b * MvPolynomial.X c)
  rw [deg_X_ne ya, deg_mul_zero (deg_X_ne yb) (deg_X_ne yc)] at h
  omega

private theorem lin_head {x b c : α} (xb : x ≠ b) (xc : x ≠ c) :
    PolyGcd.deg x (MvPolynomial.X x + MvPolynomial.X b * MvPolynomial.X c : Poly α) ≤ 1 ∧
    PolyGcd.coeffx x 1 (MvPolynomial.X x + MvPolynomial.X b * MvPolynomial.X c : Poly α) = 1 := by
  have d0 : PolyGcd.deg x (MvPolynomial.X b * MvPolynomial.X c : Poly α) = 0 :=
    deg_mul_zero (deg_X_ne xb) (deg_X_ne xc)
  constructor
  · have h := deg_add_le x (MvPolynomial.X x : Poly α) (MvPolynomial.X b * MvPolynomial.X c)
    rw [deg_X_self, d0] at h; omega
  · rw [PolyGcd.coeffx_add, PolyGcd.coeffx_above (x := x) (p := MvPolynomial.X b * MvPolynomial.X c) (by omega), _root_.add_zero]
    have h1 := PolyGcd.coeffx_mul_X_pow x 1 1 (1 : Poly α)
    have hd1 : PolyGcd.deg x (1 : Poly α) = 0 := by simp [PolyGcd.deg]
    simpa [PolyGcd.coeffx_zero_of_deg_eq_zero hd1] using h1

private theorem lin_mid_ne_zero {x a c : α} (xa : x ≠ a) (xc : x ≠ c) :
    PolyGcd.deg x (MvPolynomial.X a + MvPolynomial.X x * MvPolynomial.X c : Poly α) ≠ 0 ∧
    (MvPolynomial.X a + MvPolynomial.X x * MvPolynomial.X c : Poly α) ≠ 0 := by
  have hX : (MvPolynomial.X c : Poly α) ≠ 0 := MvPolynomial.X_ne_zero c
  have e : PolyGcd.coeffx x 1 (MvPolynomial.X a + MvPolynomial.X x * MvPolynomial.X c : Poly α) =
      MvPolynomial.X c := by
    rw [mul_comm (MvPolynomial.X x), coeffx_lin1 (deg_X_ne xa) (deg_X_ne xc)]
  constructor
  · intro hd; apply hX; rw [← e]; exact PolyGcd.coeffx_above (by omega)
  · intro hz; apply hX; rw [← e, hz, PolyGcd.coeffx_zero]

private theorem lin_core {A B Nn D s1 s2 vb : Poly α} {x w m : α}
    (dx : PolyGcd.deg x s2 ≤ 1) (cx : PolyGcd.coeffx x 1 s2 = 1)
    (dw : PolyGcd.deg w s2 ≠ 0) (dm : PolyGcd.deg m s2 = 0)
    (dD : PolyGcd.deg x D = 0) (nD : D ≠ 0)
    (ns1 : s1 ≠ 0) (ds1 : PolyGcd.deg w s1 = 0)
    (nvb : vb ≠ 0) (dvb : PolyGcd.deg w vb = 0) (dmvb : PolyGcd.deg m vb = 0)
    (dA : PolyGcd.deg m A = 0) (dB : PolyGcd.deg m B = 0)
    (cop : ∀ u, u ∣ A → u ∣ B → IsUnit u)
    (E : (A + vb * B * MvPolynomial.X m) * s1 * D = Nn * s2 * B) : False := by
  have ndx : PolyGcd.deg x s2 ≠ 0 := by
    intro h; have := PolyGcd.coeffx_above (x := x) (k := 1) (p := s2) (by omega)
    rw [cx] at this; exact one_ne_zero this
  have s2F : s2 ∣ A + vb * B * MvPolynomial.X m := by
    have h : s2 ∣ (A + vb * B * MvPolynomial.X m) * s1 * D := ⟨Nn * B, by rw [E]; ring⟩
    have h1 := lin_dvd_mul dx cx h (ndvd_deg ndx dD nD)
    exact lin_dvd_mul dx cx h1 (ndvd_deg dw ds1 ns1)
  have dmC : PolyGcd.deg m (vb * B) = 0 := deg_mul_zero dmvb dB
  have sA : s2 ∣ A := by
    have := PolyGcd.dvd_coeffx (k := 0) dm s2F
    rwa [coeffx_lin0 dA] at this
  have sB : s2 ∣ B := by
    have := PolyGcd.dvd_coeffx (k := 1) dm s2F
    rw [coeffx_lin1 dA dmC, mul_comm vb B] at this
    exact lin_dvd_mul dx cx this (ndvd_deg dw dvb nvb)
  have h1 : PolyGcd.deg w (1 : Poly α) = 0 := by simp [PolyGcd.deg]
  exact ndvd_deg dw h1 one_ne_zero (cop s2 sA sB).dvd

end LinPrime

/-! ### Pure algebra of HMQV -/

section HMQV

variable {N : Namespace} {g : Term}

/-- The hash multiplier `H(N.@t, [X, P])`. -/
@[rocq_alias cryptis.hmqv_m]
def hmqvM (N : Namespace) (t : String) (X P : Term) : Term :=
  Term.hash (Spec.tag (Term.ofNamespace (N.@t)) (Spec.ofList [X, P]))

private theorem hmqvM_isMod (N : Namespace) (t : String) (X P : Term) :
    (hmqvM N t X P).isMod = false := rfl

private theorem hmqvM_ne_nonce (N : Namespace) (t : String) (X P : Term) (n : Nonce) :
    hmqvM N t X P ≠ (n : Term) := by
  intro h; cases h

private theorem hmqvM_inj {t₁ t₂ : String} {X₁ P₁ X₂ P₂ : Term}
    (h : hmqvM N t₁ X₁ P₁ = hmqvM N t₂ X₂ P₂) :
    t₁ = t₂ ∧ X₁ = X₂ ∧ P₁ = P₂ := by
  unfold hmqvM at h
  have h1 := Term.hash.inj h
  have ⟨h2, h3⟩ := Spec.tag_inj.mp h1
  have h4 := Term.ofNamespace_inj.mp h2
  have h5 := Spec.ofList_inj.mp h3
  simp only [List.cons.injEq, and_true] at h5
  have htag : t₁ = t₂ := by
    have h := congrArg (Pos.Countable.decode (A := String)) (List.cons.inj h4).1
    simpa [Pos.Countable.decode_encode] using h
  exact ⟨htag, h5.1, h5.2⟩

private theorem tsize_hmqvM_lt (N : Namespace) (t : String) (X P : Term) :
    X.tsize < (hmqvM N t X P).tsize := by
  unfold hmqvM Spec.tag Spec.ofList
  simp only [List.foldr, Term.tsize_hash, Term.tsize_pair]
  omega

private theorem tsize_hmqvM_lt2 (N : Namespace) (t : String) (X P : Term) :
    P.tsize < (hmqvM N t X P).tsize := by
  unfold hmqvM Spec.tag Spec.ofList
  simp only [List.foldr, Term.tsize_hash, Term.tsize_pair]
  omega

/-- The peer's combined group element `X_b · P_b^m_b`. -/
@[rocq_alias cryptis.hmqv_Y]
noncomputable def hmqvY (N : Namespace) (t_b : String) (P_a P_b X_b : Term) : Term :=
  X_b.gmul (P_b.exp (hmqvM N t_b X_b P_a))

/-- The scalar exponent `x + m · p`. -/
@[rocq_alias cryptis.hmqv_s]
noncomputable def hmqvS (m p x : Term) : Term :=
  x.add (m.mul p)

/-- The HMQV shared secret `(X_b · P_b^m_b)^(x_a + m_a · p_a)`. -/
@[rocq_alias cryptis.hmqv_K]
noncomputable def hmqvK (N : Namespace) (t_a t_b : String)
    (p_a x_a P_a X_a P_b X_b : Term) : Term :=
  (hmqvY N t_b P_a P_b X_b).exp (hmqvS (hmqvM N t_a X_a P_b) p_a x_a)

/-! #### Fraction helpers and `frac_lin` -/

private theorem not_mem_atoms_zero (h : Term) : h ∉ Term.zero.atoms := by
  rw [mem_atoms_iff, toFrac_zero, Frac.vars_zero]; exact Finset.notMem_empty h

private theorem not_mem_atoms_atom {h t : Term} (hm : t.isMod = false) (hne : h ≠ t) :
    h ∉ t.atoms := by
  rw [atoms_of_not_isMod hm, Finset.mem_singleton]; exact hne

private theorem not_mem_atoms_nonce (N : Namespace) (t : String) (X P : Term) (n : Nonce) :
    hmqvM N t X P ∉ (n : Term).atoms :=
  not_mem_atoms_atom rfl (hmqvM_ne_nonce N t X P n)

private theorem not_mem_atoms_add {h a b : Term} (ha : h ∉ a.atoms) (hb : h ∉ b.atoms) :
    h ∉ (a.add b).atoms := by
  rw [mem_atoms_iff, toFrac_add]
  intro hm
  have hsub : Frac.AllVars (· ≠ h) (a.toFrac + b.toFrac) :=
    Frac.allVars_add (fun x hx => fun he => ha (mem_atoms_iff.mpr (he ▸ hx)))
                     (fun x hx => fun he => hb (mem_atoms_iff.mpr (he ▸ hx)))
  exact hsub h hm rfl

private theorem not_mem_atoms_mul {h a b : Term} (ha : h ∉ a.atoms) (hb : h ∉ b.atoms) :
    h ∉ (a.mul b).atoms := by
  rw [mem_atoms_iff, toFrac_mul]
  intro hm
  have hsub : Frac.AllVars (· ≠ h) (a.toFrac * b.toFrac) :=
    Frac.allVars_mul (fun x hx => fun he => ha (mem_atoms_iff.mpr (he ▸ hx)))
                     (fun x hx => fun he => hb (mem_atoms_iff.mpr (he ▸ hx)))
  exact hsub h hm rfl

private theorem free_hmqvS {t : String} {X P m : Term} {p x : Nonce}
    (hne : hmqvM N t X P ≠ m) (hm : m.isMod = false) :
    hmqvM N t X P ∉ (hmqvS m p x).atoms :=
  not_mem_atoms_add (not_mem_atoms_nonce N t X P x)
    (not_mem_atoms_mul (not_mem_atoms_atom hm hne) (not_mem_atoms_nonce N t X P p))

/-- Linear independence of `1` and `h` over fractions free of `h`. -/
private theorem frac_lin {h a₁ b₁ a₂ b₂ : Term} (hm : h.isMod = false)
    (ha₁ : h ∉ a₁.atoms) (hb₁ : h ∉ b₁.atoms)
    (ha₂ : h ∉ a₂.atoms) (hb₂ : h ∉ b₂.atoms)
    (heq : a₁.toFrac + h.toFrac * b₁.toFrac = a₂.toFrac + h.toFrac * b₂.toFrac) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁.toFrac = b₂.toFrac := by
    by_contra hne
    have hdiff : b₂.toFrac - b₁.toFrac ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hh : h.toFrac = (a₁.toFrac - a₂.toFrac) * (b₂.toFrac - b₁.toFrac)⁻¹ := by
      have h1 : a₁.toFrac - a₂.toFrac = h.toFrac * (b₂.toFrac - b₁.toFrac) := by
        linear_combination heq
      rw [h1, _root_.mul_assoc, mul_inv_cancel₀ hdiff, _root_.mul_one]
    have hall : Frac.AllVars (· ≠ h) ((a₁.toFrac - a₂.toFrac) * (b₂.toFrac - b₁.toFrac)⁻¹) := by
      have fv (u : Term) (hu : h ∉ u.atoms) : Frac.AllVars (· ≠ h) u.toFrac :=
        fun x hx he => hu (mem_atoms_iff.mpr (he ▸ hx))
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact Frac.allVars_mul (Frac.allVars_add (fv a₁ ha₁) (Frac.allVars_neg (fv a₂ ha₂)))
        (Frac.allVars_inv (Frac.allVars_add (fv b₂ hb₂) (Frac.allVars_neg (fv b₁ hb₁))))
    rw [← hh, toFrac_of_not_isMod hm] at hall
    exact hall h (by rw [Frac.vars_var]; exact Finset.mem_singleton_self h) rfl
  have ha : a₁.toFrac = a₂.toFrac := by
    rw [hb] at heq; linear_combination heq
  exact ⟨Term.toFrac_injective ha, Term.toFrac_injective hb⟩

private theorem log_small {h b t : Term} (hlt : t.tsize < h.tsize) : h ∉ (log b t).atoms := by
  intro hx
  by_cases hnz : toFrac (log b t) = 0
  · have : log b t = Term.zero := Term.toFrac_injective (by rw [hnz, toFrac_zero])
    rw [this] at hx
    exact not_mem_atoms_zero h hx
  · have h2 := (Term.tsize_log_le b t hnz).2 h hx
    omega

private theorem toFrac_hmqvS (m p x : Term) :
    (hmqvS m p x).toFrac = x.toFrac + m.toFrac * p.toFrac := by
  rw [hmqvS, toFrac_add, toFrac_mul]

private theorem hmqvS_ne_zero (N : Namespace) (t : String) (X P : Term) (p x : Nonce) :
    (hmqvS (hmqvM N t X P) p x).toFrac ≠ 0 := by
  intro h0
  rw [toFrac_hmqvS] at h0
  have ⟨hx, _⟩ := frac_lin (hmqvM_isMod N t X P)
    (not_mem_atoms_nonce N t X P x) (not_mem_atoms_nonce N t X P p)
    (not_mem_atoms_zero _) (not_mem_atoms_zero _) (by rw [h0, toFrac_zero]; ring)
  have := congrArg Term.toFrac hx
  rw [toFrac_of_not_isMod rfl, toFrac_zero] at this
  exact Frac.var_ne_zero _ this

private theorem log_eq_zero_iff {u : Term} : u = Term.gone ↔ ∀ b, log b u = Term.zero := by
  constructor
  · intro h b; subst h; exact Term.toFrac_injective (by rw [toFrac_log_gone, toFrac_zero])
  · intro h
    apply Term.preVec_injective
    ext k
    have hk := h (Term.fold k)
    have hpre : (log (Term.fold k) u).preFrac = 0 := by rw [hk, preFrac_zero]
    rw [preFrac_log] at hpre
    by_cases hwf : k.wf
    · rw [Term.unfold_fold, PreTerm.normalize_wf hwf] at hpre
      simpa using hpre
    · by_contra hne
      rw [preVec_gone] at hne
      exact hwf ((PreTerm.wfDh_toVec u.wf_unfold).1 k hne).1

private theorem log_inj {u v : Term} (h : ∀ b, log b u = log b v) : u = v := by
  apply Term.preVec_injective
  ext k
  by_cases hwf : k.wf
  · have hk := congrArg Term.preFrac (h (Term.fold k))
    rw [preFrac_log, preFrac_log, Term.unfold_fold, PreTerm.normalize_wf hwf] at hk
    exact hk
  · have h0 (w : Term) : w.preVec k = 0 := by
      by_contra hne; exact hwf ((PreTerm.wfDh_toVec w.wf_unfold).1 k hne).1
    rw [h0 u, h0 v]

private theorem log_exp_atom {g : Term} (gD : g.isDh = false) (b e : Term) :
    log b (g.exp e) = if b = g then e else Term.zero := by
  apply Term.toFrac_injective
  rw [toFrac_log_exp, toFrac_log_of_not_isDh gD]
  split_ifs <;> simp

private theorem log_exp_g {g : Term} (gD : g.isDh = false) (e : Term) :
    log g (g.exp e) = e := by
  rw [log_exp_atom gD]; simp

private theorem log_hmqvY (b : Term) (t_b : String) (P_a P_b X_b : Term) :
    log b (hmqvY N t_b P_a P_b X_b) =
      (log b X_b).add ((log b P_b).mul (hmqvM N t_b X_b P_a)) := by
  apply Term.toFrac_injective
  rw [hmqvY, toFrac_log_gmul, toFrac_log_exp, toFrac_add, toFrac_mul]

private theorem log_hmqvK (b : Term) (t_a t_b : String) (p_a x_a P_a X_a P_b X_b : Term) :
    log b (hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b) =
      (log b (hmqvY N t_b P_a P_b X_b)).mul (hmqvS (hmqvM N t_a X_a P_b) p_a x_a) := by
  apply Term.toFrac_injective
  rw [hmqvK, toFrac_log_exp, toFrac_mul]

private theorem free_log_hmqvY {t : String} {X P b : Term} {t_b : String} {P_a P_b X_b : Term}
    (hX : hmqvM N t X P ∉ (log b X_b).atoms)
    (hP : hmqvM N t X P ∉ (log b P_b).atoms)
    (hm : hmqvM N t X P ≠ hmqvM N t_b X_b P_a) :
    hmqvM N t X P ∉ (log b (hmqvY N t_b P_a P_b X_b)).atoms := by
  rw [log_hmqvY]
  exact not_mem_atoms_add hX (not_mem_atoms_mul hP (not_mem_atoms_atom (hmqvM_isMod _ _ _ _) hm))

private theorem free_log_hmqvK {t : String} {X P b : Term} {t_a t_b : String}
    {p_a x_a : Nonce} {P_a X_a P_b X_b : Term}
    (hX : hmqvM N t X P ∉ (log b X_b).atoms)
    (hP : hmqvM N t X P ∉ (log b P_b).atoms)
    (hB : hmqvM N t X P ≠ hmqvM N t_b X_b P_a)
    (hA : hmqvM N t X P ≠ hmqvM N t_a X_a P_b) :
    hmqvM N t X P ∉ (log b (hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b)).atoms := by
  rw [log_hmqvK]
  exact not_mem_atoms_mul (free_log_hmqvY hX hP hB) (free_hmqvS hA (hmqvM_isMod _ _ _ _))

private theorem hmqvY_honest (t_b : String) (P_a p_b x_b : Term) :
    hmqvY N t_b P_a (g.exp p_b) (g.exp x_b) =
      g.exp (hmqvS (hmqvM N t_b (g.exp x_b) P_a) p_b x_b) := by
  apply log_inj; intro b
  apply Term.toFrac_injective
  rw [log_hmqvY, toFrac_add, toFrac_mul, toFrac_log_exp, toFrac_log_exp, toFrac_log_exp,
    toFrac_hmqvS]
  ring

@[rocq_alias cryptis.hmqv_K_sym]
theorem hmqvK_sym (t_a t_b : String) (p_a x_a p_b x_b : Term) :
    hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) (g.exp p_b) (g.exp x_b) =
      hmqvK N t_b t_a p_b x_b (g.exp p_b) (g.exp x_b) (g.exp p_a) (g.exp x_a) := by
  apply log_inj; intro b
  apply Term.toFrac_injective
  rw [hmqvK, hmqvK, hmqvY_honest, hmqvY_honest, toFrac_log_exp, toFrac_log_exp,
    toFrac_log_exp, toFrac_log_exp]
  ring

@[rocq_alias cryptis.hmqv_K_unit]
theorem hmqvK_unit {t_a t_b : String} {p_a x_a : Nonce} {P_a X_a P_b X_b : Term}
    (eK : hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b = Term.gone) :
    hmqvY N t_b P_a P_b X_b = Term.gone := by
  rw [log_eq_zero_iff]; intro b
  apply Term.toFrac_injective
  have h := congrArg (fun u => (log b u).toFrac) eK
  rw [toFrac_log_gone, log_hmqvK, toFrac_mul] at h
  rw [toFrac_zero]
  exact (mul_eq_zero.mp h).resolve_right (hmqvS_ne_zero N t_a X_a P_b p_a x_a)

private theorem hmqvK_ne_unit {t_a t_b : String} {p_a x_a p_b : Nonce} {P_a X_a X_b : Term}
    (gD : g.isDh = false) :
    hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b ≠ Term.gone := by
  intro eK
  have eY := congrArg (log g) (hmqvK_unit eK)
  have h0 : log g Term.gone = Term.zero := Term.toFrac_injective (by rw [toFrac_log_gone, toFrac_zero])
  rw [h0, log_hmqvY, log_exp_g gD] at eY
  have ⟨_, ep⟩ := frac_lin (a₁ := log g X_b) (b₁ := (p_b : Term)) (hmqvM_isMod N t_b X_b P_a)
    (log_small (tsize_hmqvM_lt N t_b X_b P_a)) (not_mem_atoms_nonce N t_b X_b P_a p_b)
    (not_mem_atoms_zero _) (not_mem_atoms_zero _)
    (by have := congrArg Term.toFrac eY; rw [toFrac_add, toFrac_mul, toFrac_zero] at this
        rw [toFrac_zero]; linear_combination this)
  have := congrArg Term.toFrac ep
  rw [toFrac_of_not_isMod rfl, toFrac_zero] at this
  exact Frac.var_ne_zero _ this

/-! #### Comparing coefficients of a multiplier -/

private theorem hmqvK_own {t_a t_b : String} {p_a x_a : Nonce} {P_a X_a P_b X_b K' : Term}
    (hY : ∀ b, hmqvM N t_a X_a P_b ∉ (log b (hmqvY N t_b P_a P_b X_b)).atoms)
    (hK' : ∀ b, hmqvM N t_a X_a P_b ∉ (log b K').atoms)
    (eK : hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b = K') :
    hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b = Term.gone := by
  suffices h : hmqvY N t_b P_a P_b X_b = Term.gone by
    rw [hmqvK, h]; apply log_inj; intro b; apply Term.toFrac_injective
    rw [toFrac_log_exp, toFrac_log_gone, zero_mul]
  rw [log_eq_zero_iff]; intro b
  have ⟨_, e⟩ := frac_lin (hmqvM_isMod N t_a X_a P_b)
    (not_mem_atoms_mul (hY b) (not_mem_atoms_nonce N t_a X_a P_b x_a))
    (not_mem_atoms_mul (hY b) (not_mem_atoms_nonce N t_a X_a P_b p_a))
    (hK' b) (not_mem_atoms_zero _)
    (by
      have h := congrArg (fun u => (log b u).toFrac) eK
      rw [log_hmqvK, toFrac_mul, toFrac_hmqvS] at h
      rw [toFrac_mul, toFrac_mul, toFrac_zero]
      linear_combination h)
  apply Term.toFrac_injective
  have he := congrArg Term.toFrac e
  rw [toFrac_mul, toFrac_zero] at he
  rw [toFrac_zero]
  exact (mul_eq_zero.mp he).resolve_right (by rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _)

private theorem hmqvK_peer {t_a t_b : String} {p_a x_a : Nonce} {P_a X_a P_b X_b K' : Term}
    (tab : t_a ≠ t_b)
    (hP : ∀ b, hmqvM N t_b X_b P_a ∉ (log b P_b).atoms)
    (hK' : ∀ b, hmqvM N t_b X_b P_a ∉ (log b K').atoms)
    (eK : hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b = K') :
    P_b = Term.gone := by
  rw [log_eq_zero_iff]; intro b
  set m := hmqvM N t_b X_b P_a
  set s := hmqvS (hmqvM N t_a X_a P_b) p_a x_a
  have hs : m ∉ s.atoms := free_hmqvS (fun h => tab (hmqvM_inj h).1.symm) (hmqvM_isMod _ _ _ _)
  have hX : m ∉ (log b X_b).atoms := log_small (tsize_hmqvM_lt N t_b X_b P_a)
  have ⟨_, e⟩ := frac_lin (hmqvM_isMod N t_b X_b P_a)
    (not_mem_atoms_mul hX hs) (not_mem_atoms_mul (hP b) hs)
    (hK' b) (not_mem_atoms_zero _)
    (by
      have h := congrArg (fun u => (log b u).toFrac) eK
      rw [log_hmqvK, log_hmqvY, toFrac_mul, toFrac_add, toFrac_mul] at h
      rw [toFrac_mul, toFrac_mul, toFrac_zero]
      linear_combination h)
  apply Term.toFrac_injective
  have he := congrArg Term.toFrac e
  rw [toFrac_mul, toFrac_zero] at he
  rw [toFrac_zero]
  exact (mul_eq_zero.mp he).resolve_right (hmqvS_ne_zero N t_a X_a P_b p_a x_a)

/-! #### Cross-role injectivity (`hmqvK_inj'`) -/

private theorem hmqvK_cross_max {t_a t_b : String} {p_a x_a p_b x_b : Nonce}
    {P_b X_b Q_a Y_a h : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b) (nP : P_b ≠ Term.gone)
    (nK : hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) P_b X_b ≠ Term.gone)
    (eK : hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) P_b X_b =
          hmqvK N t_b t_a p_b x_b (g.exp p_b) (g.exp x_b) Q_a Y_a)
    (hA : hmqvM N t_a (g.exp x_a) P_b = hmqvM N t_a Y_a (g.exp p_b) ∨
          (hmqvM N t_a (g.exp x_a) P_b).tsize ≤ h.tsize ∧
          (hmqvM N t_a Y_a (g.exp p_b)).tsize ≤ h.tsize)
    (hB : hmqvM N t_b X_b (g.exp p_a) = hmqvM N t_b (g.exp x_b) Q_a ∨
          (hmqvM N t_b X_b (g.exp p_a)).tsize ≤ h.tsize ∧
          (hmqvM N t_b (g.exp x_b) Q_a).tsize ≤ h.tsize)
    (hh : (h = hmqvM N t_a (g.exp x_a) P_b ∧ hmqvM N t_a (g.exp x_a) P_b ≠ hmqvM N t_a Y_a (g.exp p_b)) ∨
          (h = hmqvM N t_b X_b (g.exp p_a) ∧ hmqvM N t_b X_b (g.exp p_a) ≠ hmqvM N t_b (g.exp x_b) Q_a)) :
    False := by
  have tags (X X' Q Q' : Term) : hmqvM N t_a X Q ≠ hmqvM N t_b X' Q' := fun e => tab (hmqvM_inj e).1
  have hN (n : Nonce) : h ≠ (n : Term) := by
    rcases hh with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hmqvM_ne_nonce _ _ _ _ n
  have honest (b : Term) (n : Nonce) : h ∉ (log b (g.exp n)).atoms := by
    rw [log_exp_atom gD]; split_ifs
    · exact not_mem_atoms_atom rfl (hN n)
    · exact not_mem_atoms_zero h
  have fX (b : Term) : h ∉ (log b X_b).atoms := by
    rcases hB with he | ⟨lB, _⟩
    · rw [(hmqvM_inj he).2.1]; exact honest b x_b
    · exact log_small (lt_of_lt_of_le (tsize_hmqvM_lt N t_b X_b (g.exp p_a)) lB)
  have fP (b : Term) : h ∉ (log b P_b).atoms := by
    rcases hA with he | ⟨lA, _⟩
    · rw [(hmqvM_inj he).2.2]; exact honest b p_b
    · exact log_small (lt_of_lt_of_le (tsize_hmqvM_lt2 N t_a (g.exp x_a) P_b) lA)
  have fY (b : Term) : h ∉ (log b Y_a).atoms := by
    rcases hA with he | ⟨_, lA'⟩
    · rw [← (hmqvM_inj he).2.1]; exact honest b x_a
    · exact log_small (lt_of_lt_of_le (tsize_hmqvM_lt N t_a Y_a (g.exp p_b)) lA')
  have fQ (b : Term) : h ∉ (log b Q_a).atoms := by
    rcases hB with he | ⟨_, lB'⟩
    · rw [← (hmqvM_inj he).2.2]; exact honest b p_a
    · exact log_small (lt_of_lt_of_le (tsize_hmqvM_lt2 N t_b (g.exp x_b) Q_a) lB')
  rcases hh with ⟨rfl, nA⟩ | ⟨rfl, nB⟩
  · exact nK (hmqvK_own
      (fun b => free_log_hmqvY (fX b) (fP b) (tags _ _ _ _))
      (fun b => free_log_hmqvK (fY b) (fQ b) nA (tags _ _ _ _))
      eK)
  · exact nP (hmqvK_peer tab fP
      (fun b => free_log_hmqvK (fY b) (fQ b) (Ne.symm (tags _ _ _ _)) nB)
      eK)

private theorem exp_g_inj {p p' : Nonce} (gD : g.isDh = false) (h : g.exp p = g.exp p') : p = p' := by
  have h1 := congrArg (log g) h
  rw [log_exp_g gD, log_exp_g gD] at h1
  exact Term.nonce.inj h1

@[rocq_alias cryptis.examples.hmqv.hmqv_K_inj_cross]
theorem hmqvK_inj_cross {t_a t_b : String} {p_a x_a p_b p_b' x_b' : Nonce} {X_b Q_a Y_a : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b) (nQ : Q_a ≠ Term.gone)
    (eK : hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) (g.exp p_b) X_b =
          hmqvK N t_b t_a p_b' x_b' (g.exp p_b') (g.exp x_b') Q_a Y_a) :
    p_b = p_b' ∧ X_b = g.exp x_b' ∧ Q_a = g.exp p_a ∧ Y_a = g.exp x_a := by
  have nP : g.exp p_b ≠ Term.gone := by
    intro h
    have := congrArg (fun u => (log g u).toFrac) h
    rw [toFrac_log_gone, log_exp_g gD, toFrac_of_not_isMod rfl] at this
    exact Frac.var_ne_zero _ this
  have nK : hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) (g.exp p_b) X_b ≠ Term.gone :=
    hmqvK_ne_unit gD
  have nK' : hmqvK N t_b t_a p_b' x_b' (g.exp p_b') (g.exp x_b') Q_a Y_a ≠ Term.gone := by
    rwa [← eK]
  suffices h : hmqvM N t_a (g.exp x_a) (g.exp p_b) = hmqvM N t_a Y_a (g.exp p_b') ∧
               hmqvM N t_b X_b (g.exp p_a) = hmqvM N t_b (g.exp x_b') Q_a by
    have ⟨_, h1, h2⟩ := hmqvM_inj h.1
    have ⟨_, h3, h4⟩ := hmqvM_inj h.2
    exact ⟨exp_g_inj gD h2, h3, h4.symm, h1.symm⟩
  set m_a := hmqvM N t_a (g.exp x_a) (g.exp p_b)
  set m_b := hmqvM N t_b X_b (g.exp p_a)
  set m_a' := hmqvM N t_a Y_a (g.exp p_b')
  set m_b' := hmqvM N t_b (g.exp x_b') Q_a
  by_cases eA : m_a = m_a' <;> by_cases eB : m_b = m_b'
  · exact ⟨eA, eB⟩
  · exfalso
    rcases le_total m_b'.tsize m_b.tsize with hle | hle
    · exact hmqvK_cross_max gD tab nP nK eK (.inl eA) (.inr ⟨le_rfl, hle⟩) (.inr ⟨rfl, eB⟩)
    · exact hmqvK_cross_max gD (Ne.symm tab) nQ nK' eK.symm (.inr ⟨le_rfl, hle⟩) (.inl eA.symm)
        (.inl ⟨rfl, Ne.symm eB⟩)
  · exfalso
    rcases le_total m_a'.tsize m_a.tsize with hle | hle
    · exact hmqvK_cross_max gD tab nP nK eK (.inr ⟨le_rfl, hle⟩) (.inl eB) (.inl ⟨rfl, eA⟩)
    · exact hmqvK_cross_max gD (Ne.symm tab) nQ nK' eK.symm (.inl eB.symm) (.inr ⟨le_rfl, hle⟩)
        (.inr ⟨rfl, Ne.symm eA⟩)
  · exfalso
    have hmax :
        (m_b.tsize ≤ m_a.tsize ∧ m_a'.tsize ≤ m_a.tsize ∧ m_b'.tsize ≤ m_a.tsize) ∨
        (m_a.tsize ≤ m_b.tsize ∧ m_a'.tsize ≤ m_b.tsize ∧ m_b'.tsize ≤ m_b.tsize) ∨
        (m_a.tsize ≤ m_a'.tsize ∧ m_b.tsize ≤ m_a'.tsize ∧ m_b'.tsize ≤ m_a'.tsize) ∨
        (m_a.tsize ≤ m_b'.tsize ∧ m_b.tsize ≤ m_b'.tsize ∧ m_a'.tsize ≤ m_b'.tsize) := by omega
    rcases hmax with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hmqvK_cross_max gD tab nP nK eK (.inr ⟨le_rfl, h2⟩) (.inr ⟨h1, h3⟩) (.inl ⟨rfl, eA⟩)
    · exact hmqvK_cross_max gD tab nP nK eK (.inr ⟨h1, h2⟩) (.inr ⟨le_rfl, h3⟩) (.inr ⟨rfl, eB⟩)
    · exact hmqvK_cross_max gD (Ne.symm tab) nQ nK' eK.symm (.inr ⟨h3, h2⟩) (.inr ⟨le_rfl, h1⟩)
        (.inr ⟨rfl, Ne.symm eA⟩)
    · exact hmqvK_cross_max gD (Ne.symm tab) nQ nK' eK.symm (.inr ⟨le_rfl, h2⟩) (.inr ⟨h3, h1⟩)
        (.inl ⟨rfl, Ne.symm eB⟩)

/-- The ephemeral private key `x` of a party with long-term private key `p` that received the
share `X` is apart when it is not `p` and does not occur in a denominator of `log g X`. -/
@[rocq_alias cryptis.examples.hmqv.apart]
def apart (g : Term) (p x : Nonce) (X : Term) : Prop :=
  x ≠ p ∧ (x : Term) ∉ (Frac.den (toFrac (log g X))).vars

@[rocq_alias cryptis.examples.hmqv.hmqv_K_apart_neq_1]
theorem hmqvK_apart_ne_one {t_a t_b : String} {p_a x_a p_b p_b' x_b' : Nonce} {X_b Q_a Y_a : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b) (hap : apart g p_b' x_b' Y_a)
    (eK : hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) (g.exp p_b) X_b =
          hmqvK N t_b t_a p_b' x_b' (g.exp p_b') (g.exp x_b') Q_a Y_a) :
    Q_a ≠ Term.gone := by
  obtain ⟨nxp, hY⟩ := hap
  intro eQ; subst eQ
  have E0 := congrArg (fun u => (log g u).toFrac) eK
  rw [log_hmqvK, log_hmqvK, toFrac_mul, toFrac_mul, log_hmqvY, log_hmqvY,
    toFrac_add, toFrac_add, toFrac_mul, toFrac_mul, toFrac_log_gone,
    log_exp_g gD, toFrac_hmqvS, toFrac_hmqvS] at E0
  set lX := (log g X_b).toFrac
  set lY := (log g Y_a).toFrac
  set M := hmqvM N t_b X_b (g.exp p_a)
  set M1 := hmqvM N t_a (g.exp x_a) (g.exp p_b)
  set M2 := hmqvM N t_b (g.exp x_b') Term.gone
  have hM : M.toFrac = Frac.var M := toFrac_of_not_isMod (hmqvM_isMod _ _ _ _)
  have hM1 : M1.toFrac = Frac.var M1 := toFrac_of_not_isMod (hmqvM_isMod _ _ _ _)
  have hM2 : M2.toFrac = Frac.var M2 := toFrac_of_not_isMod (hmqvM_isMod _ _ _ _)
  have hN (n : Nonce) : (n : Term).toFrac = Frac.var (n : Term) := toFrac_of_not_isMod rfl
  rw [hM, hM1, hM2, hN p_a, hN x_a, hN p_b, hN p_b', hN x_b', zero_mul, _root_.add_zero] at E0
  set A := Frac.num lX
  set B := Frac.den lX
  set Nn := Frac.num lY
  set D := Frac.den lY
  have eX : lX = Frac.ofPoly A / Frac.ofPoly B := (Frac.isCanonical_num_den lX).2.1
  have eY : lY = Frac.ofPoly Nn / Frac.ofPoly D := (Frac.isCanonical_num_den lY).2.1
  have nB : Frac.ofPoly B ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr (Frac.den_ne_zero lX)
  have nD : Frac.ofPoly D ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr (Frac.den_ne_zero lY)
  have E : (A + MvPolynomial.X (p_b : Term) * B * MvPolynomial.X M) *
      (MvPolynomial.X (x_a : Term) + MvPolynomial.X M1 * MvPolynomial.X (p_a : Term)) * D =
      Nn * (MvPolynomial.X (x_b' : Term) + MvPolynomial.X M2 * MvPolynomial.X (p_b' : Term)) * B := by
    apply Frac.ofPoly_injective
    simp only [Frac.ofPoly_mul, Frac.ofPoly_add]
    change (Frac.ofPoly A + Frac.var (p_b : Term) * Frac.ofPoly B * Frac.var M) *
      (Frac.var (x_a : Term) + Frac.var M1 * Frac.var (p_a : Term)) * Frac.ofPoly D =
      Frac.ofPoly Nn * (Frac.var (x_b' : Term) + Frac.var M2 * Frac.var (p_b' : Term)) * Frac.ofPoly B
    rw [eX, eY] at E0
    have E1 := congrArg (fun f => f * Frac.ofPoly B * Frac.ofPoly D) E0
    field_simp [nB, nD] at E1 ⊢
    linear_combination E1
  have hNH (n : Nonce) (t : String) (X P : Term) : (n : Term) ≠ hmqvM N t X P :=
    fun h => hmqvM_ne_nonce N t X P n h.symm
  have hHN (n : Nonce) (t : String) (X P : Term) : hmqvM N t X P ≠ (n : Term) :=
    hmqvM_ne_nonce N t X P n
  have hMM2 : M ≠ M2 := by
    intro h
    have e := (hmqvM_inj h).2.2
    have := congrArg (fun u => (log g u).toFrac) e
    rw [toFrac_log_gone, log_exp_g gD, toFrac_of_not_isMod rfl] at this
    exact Frac.var_ne_zero _ this
  have hM2M1 : M2 ≠ M1 := fun h => tab (hmqvM_inj h).1.symm
  have hxp : (x_b' : Term) ≠ (p_b' : Term) := fun h => nxp (Term.nonce.inj h)
  have ⟨dx, cx⟩ := lin_head (hNH x_b' t_b (g.exp x_b') Term.gone) hxp
  have ⟨dw, _⟩ := lin_mid_ne_zero (hHN x_b' t_b (g.exp x_b') Term.gone)
    (hHN p_b' t_b (g.exp x_b') Term.gone)
  have dm := lin_free (hHN x_b' t_b X_b (g.exp p_a)) hMM2 (hHN p_b' t_b X_b (g.exp p_a))
  have deg_of_not_mem_vars {y : Term} {p : Poly Term} (hy : y ∉ p.vars) : PolyGcd.deg y p = 0 := by
    rw [PolyGcd.deg, MvPolynomial.degreeOf_def, Multiset.count_eq_zero]
    simpa [MvPolynomial.vars_def] using hy
  have dD : PolyGcd.deg (x_b' : Term) D = 0 := deg_of_not_mem_vars hY
  have ⟨_, ns1⟩ := lin_mid_ne_zero (hHN x_a t_a (g.exp x_a) (g.exp p_b))
    (hHN p_a t_a (g.exp x_a) (g.exp p_b))
  have ds1 := lin_free (hHN x_a t_b (g.exp x_b') Term.gone) hM2M1
    (hHN p_a t_b (g.exp x_b') Term.gone)
  have dvb := deg_X_ne (hHN p_b t_b (g.exp x_b') Term.gone)
  have dmvb := deg_X_ne (hHN p_b t_b X_b (g.exp p_a))
  have hMX : M ∉ (log g X_b).atoms := log_small (tsize_hmqvM_lt N t_b X_b (g.exp p_a))
  have dA : PolyGcd.deg M A = 0 := deg_of_not_mem_vars (fun h =>
    hMX (Term.mem_atoms_iff.mpr (Finset.mem_union_left _ h)))
  have dB : PolyGcd.deg M B = 0 := deg_of_not_mem_vars (fun h =>
    hMX (Term.mem_atoms_iff.mpr (Finset.mem_union_right _ h)))
  exact lin_core dx cx dw dm dD (Frac.den_ne_zero lY) ns1 ds1
    (MvPolynomial.X_ne_zero (p_b : Term)) dvb dmvb dA dB
    (fun u h1 h2 => Frac.isRelPrime_num_den lX h1 h2) E

@[rocq_alias cryptis.examples.hmqv.hmqv_K_inj]
theorem hmqvK_inj {t_a t_b : String} {p_a x_a p_a' x_a' p_b p_b' x_b' : Nonce} {X_b : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b)
    (eK : hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) (g.exp p_b) X_b =
          hmqvK N t_a t_b p_a' x_a' (g.exp p_a') (g.exp x_a') (g.exp p_b') (g.exp x_b')) :
    p_a = p_a' ∧ x_a = x_a' ∧ p_b = p_b' ∧ X_b = g.exp x_b' := by
  rw [hmqvK_sym] at eK
  have nP : g.exp p_a' ≠ Term.gone := by
    intro h
    have := congrArg (fun u => (log g u).toFrac) h
    rw [toFrac_log_gone, log_exp_g gD, toFrac_of_not_isMod rfl] at this
    exact Frac.var_ne_zero _ this
  have ⟨rfl, rfl, eP, eX⟩ := hmqvK_inj_cross gD tab nP eK
  exact ⟨exp_g_inj gD eP.symm, exp_g_inj gD eX.symm, rfl, rfl⟩

/-! #### Monomials of the key's logarithm -/

private theorem lin_parts {r A : Frac Term} {Q S : Poly Term} {y : Term}
    (hA : Frac.AllVars (· ≠ y) A)
    (hQ : y ∉ Q.vars) (hS : y ∉ S.vars)
    (er : r = (A + Frac.ofPoly Q * Frac.var y) * Frac.ofPoly S) :
    ∀ ρ ∈ Poly.monos (Q * (S * Frac.den r)), (y ::ₘ ρ) ∈ Poly.monos (Frac.num r) := by
  set D := Frac.den r
  set Nn := Frac.num r
  have nD : D ≠ 0 := Frac.den_ne_zero r
  have hyD : y ∉ D.vars := by
    intro hy
    have h1 := Frac.vars_den_mul (A + Frac.ofPoly Q * Frac.var y) (Frac.ofPoly S)
    rw [← er] at h1
    have hmem := h1 hy
    rw [Frac.den_ofPoly, MvPolynomial.vars_one, Finset.union_empty] at hmem
    have h2 := Frac.vars_den_add A (Frac.ofPoly Q * Frac.var y) hmem
    rw [Frac.var, ← Frac.ofPoly_mul, Frac.den_ofPoly, MvPolynomial.vars_one, Finset.union_empty] at h2
    exact hA y (Finset.mem_union_right _ h2) rfl
  have eN : Frac.ofPoly Nn = r * Frac.ofPoly D := by
    have h := Frac.eq_num_div_den r
    have hD0 : Frac.ofPoly D ≠ 0 := (Frac.ofPoly_eq_zero_iff).not.mpr nD
    rw [h, div_mul_cancel₀ _ hD0]
  set P₁ : Poly Term := Q * (S * D)
  set P₀ : Poly Term := Nn - MvPolynomial.X y * P₁
  have eNP : Nn = P₀ + MvPolynomial.X y * P₁ := by simp [P₀]
  have eP₀ : Frac.ofPoly P₀ = A * Frac.ofPoly (S * D) := by
    simp only [P₀, P₁, sub_eq_add_neg, Frac.ofPoly_add, Frac.ofPoly_neg, Frac.ofPoly_mul]
    rw [eN, er, Frac.var]; ring
  have hyP₀ : y ∉ P₀.vars := by
    have hall : Frac.AllVars (· ≠ y) (Frac.ofPoly P₀) := by
      rw [eP₀]
      refine Frac.allVars_mul hA ?_
      intro z hz he; subst he
      rw [Frac.vars_ofPoly] at hz
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul S D hz) with h | h
      · exact hS h
      · exact hyD h
    intro hy
    exact hall y (by rw [Frac.vars_ofPoly]; exact hy) rfl
  intro ρ hρ
  rw [Poly.mem_monos] at hρ ⊢
  rw [eNP, AddMonoidAlgebra.coeff_add, add_apply]
  have hc0 : P₀.coeff (Multiset.toFinsupp (y ::ₘ ρ)) = 0 := by
    by_contra hne
    have hmem : y ∈ P₀.vars :=
      Poly.mem_vars_iff.mpr ⟨y ::ₘ ρ, Poly.mem_monos.mpr hne, Multiset.mem_cons_self y ρ⟩
    exact hyP₀ hmem
  have hcmul : (MvPolynomial.X y * P₁).coeff (Multiset.toFinsupp (y ::ₘ ρ)) =
      P₁.coeff (Multiset.toFinsupp ρ) := by
    have h1 : Multiset.toFinsupp (y ::ₘ ρ) = Finsupp.single y 1 + Multiset.toFinsupp ρ := by
      ext z; simp [Multiset.toFinsupp_apply, Finsupp.single_apply, Multiset.count_cons, eq_comm,
        _root_.add_comm]
    rw [h1, MvPolynomial.coeff_X_mul]
  rw [hc0, _root_.zero_add, hcmul]
  exact hρ

private theorem coeff_scalar {x m p : Term} (hxm : x ≠ m) :
    (MvPolynomial.X x + MvPolynomial.X m * MvPolynomial.X p : Poly Term).coeff
      (Finsupp.single x 1) = 1 ∧
    (MvPolynomial.X x + MvPolynomial.X m * MvPolynomial.X p : Poly Term).coeff
      (Finsupp.single m 1 + Finsupp.single p 1) = 1 := by
  have hne : Finsupp.single x (1 : ℕ) ≠ Finsupp.single m 1 + Finsupp.single p 1 := by
    intro h
    have := congrArg (fun f : Term →₀ ℕ => f m) h
    simp [Finsupp.single_apply, Ne.symm hxm] at this
    omega
  have hmp : MvPolynomial.X m * MvPolynomial.X p =
      (MvPolynomial.monomial (Finsupp.single m 1 + Finsupp.single p 1) (1 : ℤ) : Poly Term) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, _root_.mul_one]
  constructor
  · rw [AddMonoidAlgebra.coeff_add, add_apply, hmp, MvPolynomial.X,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [hne]
  · rw [AddMonoidAlgebra.coeff_add, add_apply, hmp, MvPolynomial.X,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [hne.symm]

private theorem hmqvK_log_peer {t_a t_b : String} {p_a x_a p_b a : Nonce} {P_a X_a X_b : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b) (ha : a = x_a ∨ a = p_a) :
    ∃ ν ∈ Poly.monos (Frac.num (toFrac (log g
      (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b)))),
      ({(a : Term), (p_b : Term)} : Multiset Term) ≤ ν := by
  set mA := hmqvM N t_a X_a (g.exp p_b)
  set mB := hmqvM N t_b X_b P_a
  set sp : Poly Term := MvPolynomial.X (x_a : Term) + MvPolynomial.X mA * MvPolynomial.X (p_a : Term)
  set r := toFrac (log g (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b))
  have yum : mB ≠ mA := fun h => tab (hmqvM_inj h).1.symm
  have er : r = (toFrac (log g X_b) + Frac.ofPoly (MvPolynomial.X (p_b : Term)) * Frac.var mB) *
                Frac.ofPoly sp := by
    simp only [r, sp, log_hmqvK, log_hmqvY, log_exp_g gD, toFrac_mul, toFrac_add, toFrac_hmqvS,
      toFrac_of_not_isMod (rfl : (p_b : Term).isMod = false),
      toFrac_of_not_isMod (rfl : (x_a : Term).isMod = false),
      toFrac_of_not_isMod (rfl : (p_a : Term).isMod = false),
      toFrac_of_not_isMod (hmqvM_isMod N t_a X_a (g.exp p_b)),
      toFrac_of_not_isMod (hmqvM_isMod N t_b X_b P_a),
      Frac.var, Frac.ofPoly_add, Frac.ofPoly_mul]
    rfl
  have hA : Frac.AllVars (· ≠ mB) (toFrac (log g X_b)) := by
    intro z hz he; subst he
    exact log_small (tsize_hmqvM_lt N t_b X_b P_a) (mem_atoms_iff.mpr hz)
  have hQ : mB ∉ (MvPolynomial.X (p_b : Term) : Poly Term).vars := by
    rw [MvPolynomial.vars_X, Finset.mem_singleton]
    exact hmqvM_ne_nonce N t_b X_b P_a p_b
  have hS : mB ∉ sp.vars := by
    intro hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h1 | h2
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h1
      exact hmqvM_ne_nonce N t_b X_b P_a x_a h1
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h3 | h4
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h3; exact yum h3
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at h4
        exact hmqvM_ne_nonce N t_b X_b P_a p_a h4
  have hlin := lin_parts hA hQ hS er
  set D := Frac.den r
  have nD : D ≠ 0 := Frac.den_ne_zero r
  have hxm : (x_a : Term) ≠ mA := Ne.symm (hmqvM_ne_nonce N t_a X_a (g.exp p_b) x_a)
  have hcs := coeff_scalar (p := (p_a : Term)) hxm
  have nsp : sp ≠ 0 := fun h0 => by
    have := congrArg (fun f : Poly Term => f.coeff (Finsupp.single (x_a : Term) 1)) h0
    rw [hcs.1] at this; simp at this
  have hdeg_sp : 1 ≤ sp.degreeOf (a : Term) := by
    rcases ha with rfl | rfl
    · have hmem : Finsupp.single (a : Term) 1 ∈ sp.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcs.1]; exact one_ne_zero)
      have := MvPolynomial.le_degreeOf_of_mem_support (a : Term) hmem
      simpa using this
    · have hmem : Finsupp.single mA 1 + Finsupp.single (a : Term) 1 ∈ sp.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcs.2]; exact one_ne_zero)
      have := MvPolynomial.le_degreeOf_of_mem_support (a : Term) hmem
      have h1 : (Finsupp.single mA 1 + Finsupp.single (a : Term) 1 : Term →₀ ℕ) (a : Term) ≥ 1 := by
        simp
      omega
  have hdeg_mul : 1 ≤ (sp * D).degreeOf (a : Term) := by
    rw [MvPolynomial.degreeOf_mul_eq nsp nD]; omega
  have hsupp_ne : (sp * D).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr (mul_ne_zero nsp nD)
  obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_max_image (sp * D).support (fun e => e (a : Term)) hsupp_ne
  have hd_ge : 1 ≤ d (a : Term) := by
    have hdeg_eq : (sp * D).degreeOf (a : Term) ≤ d (a : Term) := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.sup_le fun e he => hd_max e he
    omega
  set ρ : Multiset Term := (p_b : Term) ::ₘ d.toMultiset
  have hρ : ρ ∈ Poly.monos (MvPolynomial.X (p_b : Term) * (sp * D)) := by
    rw [Poly.mem_monos]
    have h1 : Multiset.toFinsupp ρ = Finsupp.single (p_b : Term) 1 + d := by
      ext z; simp [ρ, Multiset.toFinsupp_apply, Finsupp.single_apply, Multiset.count_cons,
        _root_.add_comm]
    rw [h1, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hd_mem
  refine ⟨mB ::ₘ ρ, hlin ρ hρ, ?_⟩
  rw [Multiset.insert_eq_cons, Multiset.le_iff_count]
  intro z
  simp only [ρ, Multiset.count_cons, Multiset.count_singleton, Finsupp.count_toMultiset]
  grind

@[rocq_alias cryptis.hmqv_K_log_mixed]
theorem hmqvK_log_mixed {t_a t_b : String} {p_a x_a p_b : Nonce} {P_a X_a X_b : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b) :
    ∃ ν ∈ Poly.monos (Frac.num (toFrac (log g
      (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b)))),
      ({(x_a : Term), (p_b : Term)} : Multiset Term) ≤ ν :=
  hmqvK_log_peer gD tab (.inl rfl)

@[rocq_alias cryptis.hmqv_K_log_static]
theorem hmqvK_log_static {t_a t_b : String} {p_a x_a p_b : Nonce} {P_a X_a X_b : Term}
    (gD : g.isDh = false) (tab : t_a ≠ t_b) :
    ∃ ν ∈ Poly.monos (Frac.num (toFrac (log g
      (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b)))),
      ({(p_a : Term), (p_b : Term)} : Multiset Term) ≤ ν :=
  hmqvK_log_peer gD tab (.inr rfl)

@[rocq_alias cryptis.hmqv_K_log_eph]
theorem hmqvK_log_eph {t_a t_b : String} {p_a x_a p_b x_b : Nonce} {P_a X_a : Term}
    (gD : g.isDh = false) :
    ∃ ν ∈ Poly.monos (Frac.num (toFrac (log g
      (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) (g.exp x_b))))),
      ({(x_a : Term), (x_b : Term)} : Multiset Term) ≤ ν := by
  set mA := hmqvM N t_a X_a (g.exp p_b)
  set mB := hmqvM N t_b (g.exp x_b) P_a
  set sp : Poly Term := MvPolynomial.X (x_a : Term) + MvPolynomial.X mA * MvPolynomial.X (p_a : Term)
  set sq : Poly Term := MvPolynomial.X (x_b : Term) + MvPolynomial.X (p_b : Term) * MvPolynomial.X mB
  have er : toFrac (log g (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) (g.exp x_b))) =
      Frac.ofPoly (sq * sp) := by
    simp only [sp, sq, log_hmqvK, log_hmqvY, log_exp_g gD, toFrac_mul, toFrac_add, toFrac_hmqvS,
      toFrac_of_not_isMod (rfl : (x_b : Term).isMod = false),
      toFrac_of_not_isMod (rfl : (p_b : Term).isMod = false),
      toFrac_of_not_isMod (rfl : (x_a : Term).isMod = false),
      toFrac_of_not_isMod (rfl : (p_a : Term).isMod = false),
      toFrac_of_not_isMod (hmqvM_isMod N t_a X_a (g.exp p_b)),
      toFrac_of_not_isMod (hmqvM_isMod N t_b (g.exp x_b) P_a),
      Frac.var, Frac.ofPoly_add, Frac.ofPoly_mul]
    rfl
  refine ⟨{(x_a : Term), (x_b : Term)}, ?_, le_rfl⟩
  rw [er, Frac.num_ofPoly, Poly.mem_monos]
  have hd : Multiset.toFinsupp ({(x_a : Term), (x_b : Term)} : Multiset Term) =
      Finsupp.single (x_b : Term) 1 + Finsupp.single (x_a : Term) 1 := by
    ext z; simp [Multiset.insert_eq_cons, Multiset.toFinsupp_apply, Finsupp.single_apply,
      Multiset.count_cons, Multiset.count_singleton]
  rw [hd]
  have h1 : sq * sp = MvPolynomial.X (x_b : Term) * sp +
      MvPolynomial.X mB * (MvPolynomial.X (p_b : Term) * sp) := by simp [sq]; ring
  rw [h1, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_X_mul]
  have hxm : (x_a : Term) ≠ mA := Ne.symm (hmqvM_ne_nonce N t_a X_a (g.exp p_b) x_a)
  have hc1 := (coeff_scalar (p := (p_a : Term)) hxm).1
  have hc2 : (MvPolynomial.X mB * (MvPolynomial.X (p_b : Term) * sp)).coeff
      (Finsupp.single (x_b : Term) 1 + Finsupp.single (x_a : Term) 1) = 0 := by
    rw [MvPolynomial.coeff_X_mul']
    split_ifs with hle
    · exfalso
      rw [Finsupp.mem_support_iff] at hle
      simp [Finsupp.single_apply] at hle
      exact hmqvM_ne_nonce N t_b (g.exp x_b) P_a x_a
        (hle (hmqvM_ne_nonce N t_b (g.exp x_b) P_a x_b))
    · rfl
  rw [hc1, hc2, _root_.add_zero]
  exact one_ne_zero

end HMQV

/-! ### Iris logic and HeapLang program for HMQV -/

section HMQVIris

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

omit [CryptisGS GF] in
private theorem minted_hmqvM (N : Namespace) (t : String) (X P : Term) :
    minted (GF := GF) X -∗ minted P -∗ minted (hmqvM N t X P) := by
  iintro #HX #HP
  unfold hmqvM
  iapply (minted_hash _).mpr
  iapply minted_tag
  simp only [minted_ofList_cons_cons, minted_ofList_singleton]
  iframe HX HP

private theorem isPublic_hmqvM (N : Namespace) (t : String) (X P : Term) :
    isPublic (GF := GF) X -∗ isPublic P -∗ isPublic (hmqvM N t X P) := by
  iintro #HX #HP
  unfold hmqvM
  iapply (isPublic_hash _).mpr; ileft
  iapply (isPublic_tag _ _).mpr
  simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
  iframe HX HP

omit [CryptisGS GF] in
@[rocq_alias cryptis.minted_hmqv_K]
theorem minted_hmqvK (N : Namespace) (t_a t_b : String) (p_a x_a P_a X_a P_b X_b : Term) :
    minted (GF := GF) p_a -∗ minted x_a -∗ minted P_a -∗ minted X_a -∗
    minted P_b -∗ minted X_b -∗
    minted (hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b) := by
  iintro #Hpa #Hxa #HPa #HXa #HPb #HXb
  unfold hmqvK hmqvY hmqvS
  iapply minted_exp_intro
  isplit
  · iapply minted_gmul_intro
    isplit
    · iexact HXb
    · iapply minted_exp_intro
      isplit
      · iexact HPb
      · iapply minted_hmqvM $$ HXb HPa
  · iapply minted_add_intro
    isplit
    · iexact Hxa
    · iapply minted_mul_intro
      isplit
      · iapply minted_hmqvM $$ HXa HPb
      · iexact Hpa

@[rocq_alias cryptis.public_hmqv_K]
theorem isPublic_hmqvK (N : Namespace) (t_a t_b : String) (p_a x_a P_a X_a P_b X_b : Term) :
    isPublic (GF := GF) p_a -∗ isPublic x_a -∗ isPublic P_a -∗ isPublic X_a -∗
    isPublic P_b -∗ isPublic X_b -∗
    isPublic (hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b) := by
  iintro #Hpa #Hxa #HPa #HXa #HPb #HXb
  unfold hmqvK hmqvY hmqvS
  iapply isPublic_exp
  · iapply isPublic_gmul
    · iexact HXb
    · iapply isPublic_exp $$ HPb
      iapply isPublic_hmqvM $$ HXb HPa
  · iapply isPublic_add $$ Hxa
    iapply isPublic_mul $$ [] Hpa
    iapply isPublic_hmqvM $$ HXa HPb

/-- A key pair whose seed `x` is minted and consents only to Diffie–Hellman shares. -/
@[rocq_alias cryptis.hmqv_key]
abbrev hmqvKey (x : Nonce) : IProp GF :=
  iprop(minted (x : Term) ∗ □ (∀ t, expPred x t ↔ ▷ □ dhKeyShare t))

@[rocq_alias cryptis.hmqv_key_persistent]
instance hmqvKey_persistent (x : Nonce) : Persistent (hmqvKey (GF := GF) x) := inferInstance

/-- An ephemeral key: an `hmqvKey` that is never public. -/
@[rocq_alias cryptis.ephemeral]
noncomputable abbrev hmqvEphemeral (x : Nonce) : IProp GF :=
  iprop(hmqvKey x ∗ □ (isPublic (x : Term) ↔ ▷ False))

@[rocq_alias cryptis.ephemeral_persistent]
instance hmqvEphemeral_persistent (x : Nonce) : Persistent (hmqvEphemeral (GF := GF) x) :=
  inferInstance

@[rocq_alias cryptis.examples.hmqv.public_den_ephemeral]
theorem isPublic_den_ephemeral (x : Nonce) (b Y : Term) :
    hmqvEphemeral (GF := GF) x -∗ isPublic Y -∗
    ◇ ⌜(x : Term) ∉ (Frac.den (toFrac (log b Y))).vars⌝ := by
  iintro ⟨-, #Hsx⟩ #HpY
  by_cases hx : (x : Term) ∈ (Frac.den (toFrac (log b Y))).vars
  · have hdh := isPublic_publicDh (GF := GF) Y
    unfold publicDh at hdh
    ihave ⟨-, #Hdh⟩ := hdh $$ HpY
    icases Hdh $$ %b with ⟨#Hden, -⟩
    ihave #Hpx := BigSepFinset.bigSepFinset_mem hx $$ Hden
    ihave Hf := Hsx $$ Hpx
    imod Hf with ⟨⟩
  · imodintro
    ipureintro
    exact hx

@[rocq_alias cryptis.public_hmqv_K_eph]
theorem isPublic_hmqvK_eph (N : Namespace) (g : Term) (t_a t_b : String)
    (p_a x_a p_b x_b : Nonce) (P_a X_a : Term) (gD : g.isDh = false) :
    hmqvKey (GF := GF) x_a -∗ hmqvKey x_b -∗
    isPublic (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) (g.exp x_b)) -∗
    isPublic (x_a : Term) ∨ isPublic (x_b : Term) := by
  unfold hmqvKey
  iintro ⟨-, #Hea⟩ ⟨-, #Heb⟩ #HpK
  obtain ⟨ν, hν, hsub⟩ := hmqvK_log_eph (N := N) (t_a := t_a) (t_b := t_b)
    (p_a := p_a) (x_a := x_a) (p_b := p_b) (x_b := x_b) (P_a := P_a) (X_a := X_a) gD
  iapply isPublic_dh_secret_inv_of_le hν hsub $$ Hea Heb HpK

@[rocq_alias cryptis.public_hmqv_K_static]
theorem isPublic_hmqvK_static (N : Namespace) (g : Term) (t_a t_b : String)
    (p_a x_a p_b : Nonce) (P_a X_a X_b : Term) (gD : g.isDh = false) (tab : t_a ≠ t_b) :
    hmqvKey (GF := GF) p_a -∗ hmqvKey p_b -∗
    isPublic (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b) -∗
    isPublic (p_a : Term) ∨ isPublic (p_b : Term) := by
  unfold hmqvKey
  iintro ⟨-, #Hea⟩ ⟨-, #Heb⟩ #HpK
  obtain ⟨ν, hν, hsub⟩ := hmqvK_log_static (N := N) (t_a := t_a) (t_b := t_b)
    (p_a := p_a) (x_a := x_a) (p_b := p_b) (P_a := P_a) (X_a := X_a) (X_b := X_b) gD tab
  iapply isPublic_dh_secret_inv_of_le hν hsub $$ Hea Heb HpK

@[rocq_alias cryptis.public_hmqv_K_mixed]
theorem isPublic_hmqvK_mixed (N : Namespace) (g : Term) (t_a t_b : String)
    (p_a x_a p_b : Nonce) (P_a X_a X_b : Term) (gD : g.isDh = false) (tab : t_a ≠ t_b) :
    hmqvKey (GF := GF) x_a -∗ hmqvKey p_b -∗
    isPublic (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b) -∗
    isPublic (x_a : Term) ∨ isPublic (p_b : Term) := by
  unfold hmqvKey
  iintro ⟨-, #Hex⟩ ⟨-, #Hep⟩ #HpK
  obtain ⟨ν, hν, hsub⟩ := hmqvK_log_mixed (N := N) (t_a := t_a) (t_b := t_b)
    (p_a := p_a) (x_a := x_a) (p_b := p_b) (P_a := P_a) (X_a := X_a) (X_b := X_b) gD tab
  iapply isPublic_dh_secret_inv_of_le hν hsub $$ Hex Hep HpK

@[rocq_alias cryptis.public_hmqv_K_forged]
theorem isPublic_hmqvK_forged (N : Namespace) (g : Term) (t_a t_b : String)
    (p_a x_a p_b : Nonce) (P_a X_a X_b : Term) (gD : g.isDh = false) (tab : t_a ≠ t_b) :
    hmqvKey (GF := GF) p_a -∗ hmqvKey x_a -∗ hmqvKey p_b -∗
    isPublic (hmqvK N t_a t_b p_a x_a P_a X_a (g.exp p_b) X_b) -∗
    isPublic (p_b : Term) ∨ isPublic (p_a : Term) ∗ isPublic (x_a : Term) := by
  iintro #Hpa #Hxa #Hpb #HpK
  icases isPublic_hmqvK_static N g t_a t_b p_a x_a p_b P_a X_a X_b gD tab $$ Hpa Hpb HpK with
    (#H1 | #H2)
  · icases isPublic_hmqvK_mixed N g t_a t_b p_a x_a p_b P_a X_a X_b gD tab $$ Hxa Hpb HpK with
      (#H3 | #H4)
    · iright; iframe H1 H3
    · ileft; iexact H4
  · ileft; iexact H2

@[rocq_alias cryptis.public_hmqv_K_honest]
theorem isPublic_hmqvK_honest (N : Namespace) (g : Term) (t_a t_b : String)
    (p_a x_a p_b x_b : Nonce) (gD : g.isDh = false) (tab : t_a ≠ t_b) :
    hmqvKey (GF := GF) p_a -∗ hmqvKey x_a -∗ hmqvKey p_b -∗ hmqvKey x_b -∗
    isPublic (hmqvK N t_a t_b p_a x_a (g.exp p_a) (g.exp x_a) (g.exp p_b) (g.exp x_b)) -∗
    isPublic (p_a : Term) ∗ isPublic (x_a : Term) ∨
      isPublic (p_b : Term) ∗ isPublic (x_b : Term) := by
  iintro #Hpa #Hxa #Hpb #Hxb #HpK
  ihave #HS := isPublic_hmqvK_static N g t_a t_b p_a x_a p_b (g.exp p_a) (g.exp x_a) (g.exp x_b)
    gD tab $$ Hpa Hpb HpK
  ihave #HE := isPublic_hmqvK_eph N g t_a t_b p_a x_a p_b x_b (g.exp p_a) (g.exp x_a)
    gD $$ Hxa Hxb HpK
  ihave #HM1 := isPublic_hmqvK_mixed N g t_a t_b p_a x_a p_b (g.exp p_a) (g.exp x_a) (g.exp x_b)
    gD tab $$ Hxa Hpb HpK
  ihave #HM2 : isPublic (x_b : Term) ∨ isPublic (p_a : Term) $$ [Hxb Hpa HpK]
  · rw [hmqvK_sym]
    iapply isPublic_hmqvK_mixed N g t_b t_a p_b x_b p_a (g.exp p_b) (g.exp x_b) (g.exp x_a)
      gD (Ne.symm tab) $$ Hxb Hpa HpK
  icases HS with (#H1 | #H2)
  · icases HM1 with (#H3 | #H4)
    · ileft; iframe H1 H3
    · icases HE with (#H5 | #H6)
      · ileft; iframe H1 H5
      · iright; iframe H4 H6
  · icases HM2 with (#H3 | #H4)
    · iright; iframe H2 H3
    · icases HE with (#H5 | #H6)
      · ileft; iframe H4 H5
      · iright; iframe H2 H6

omit [CryptisGS GF] in
@[rocq_alias cryptis.examples.hmqv.wp_hmqv_ke]
theorem wp_hmqvKE (N : Namespace) (t_a t_b : String)
    (p_a x_a P_a X_a P_b X_b : Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hmqvK N t_a t_b p_a x_a P_a X_a P_b X_b)) ⊢
      WP hl(&(hmqvKE N t_a t_b) &(encode p_a) &(encode x_a) &(encode P_a) &(encode X_a)
        &(encode P_b) &(encode X_b)) {{ Ψ }} := by
  unfold hmqvK hmqvY hmqvS hmqvM
  iintro H
  wp_rec; wp_pures
  wp_list; wp_term_of_list; wp_tag; wp_hash; wp_pures
  wp_list; wp_term_of_list; wp_tag; wp_hash; wp_pures
  wp_apply HL.wp_texp ⟨_⟩ ⟨P_b⟩
  wp_apply HL.wp_tgmul ⟨X_b⟩ ⟨_⟩
  wp_pures
  wp_apply HL.wp_tmul ⟨_⟩ ⟨p_a⟩
  wp_apply HL.wp_tadd ⟨x_a⟩ ⟨_⟩
  wp_apply HL.wp_texp ⟨_⟩ ⟨_⟩
  simp only [G.coe_smul, G.coe_mul, Term.E.coe_add, Term.E.coe_mul]
  iexact H

end HMQVIris

end CryptisExamples.HMQV
