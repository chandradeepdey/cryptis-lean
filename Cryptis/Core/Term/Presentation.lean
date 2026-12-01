module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Tactic.Ring
public import Cryptis.Core.Term.Algebra

/-! An equational presentation of terms.

`PreTerm` is a free syntax for terms, and `TermEquiv` (`x ∼ y`) is the least congruence satisfying
the field laws for exponents, the abelian group laws for the Diffie–Hellman product, and the module
action laws for exponentiation. The main theorem `termEquiv_iff` shows `TermEquiv x y ↔
Term.fold x = Term.fold y`, so `Term` is the quotient of `PreTerm` by `TermEquiv`. -/

@[expose] public section
namespace Cryptis
namespace PreTerm

abbrev pZero : PreTerm := .op0 .zero
abbrev pOne : PreTerm := .op0 .one
abbrev pGOne : PreTerm := .op0 .gone
abbrev pAdd : PreTerm → PreTerm → PreTerm := .op2 .add
abbrev pOpp : PreTerm → PreTerm := .op1 .opp
abbrev pMul : PreTerm → PreTerm → PreTerm := .op2 .mul
abbrev pInv : PreTerm → PreTerm := .op1 .inv
abbrev pGMul : PreTerm → PreTerm → PreTerm := .op2 .gmul
abbrev pGInv : PreTerm → PreTerm := .op1 .ginv
abbrev pExp : PreTerm → PreTerm → PreTerm := .op2 .exp

/-- Equational equivalence on pre-terms. -/
@[rocq_alias cryptis.term_equiv]
inductive TermEquiv : PreTerm → PreTerm → Prop where
  | refl (x) : TermEquiv x x
  | symm {x y} : TermEquiv x y → TermEquiv y x
  | trans {x y z} : TermEquiv x y → TermEquiv y z → TermEquiv x z
  | op1 (o) {x₁ x₂} : TermEquiv x₁ x₂ → TermEquiv (.op1 o x₁) (.op1 o x₂)
  | op2 (o) {x₁ x₂ y₁ y₂} : TermEquiv x₁ x₂ → TermEquiv y₁ y₂ →
      TermEquiv (.op2 o x₁ y₁) (.op2 o x₂ y₂)
  | add_comm (x y) : TermEquiv (pAdd x y) (pAdd y x)
  | add_assoc (x y z) : TermEquiv (pAdd (pAdd x y) z) (pAdd x (pAdd y z))
  | zero_add (x) : TermEquiv (pAdd pZero x) x
  | add_opp (x) : TermEquiv (pAdd x (pOpp x)) pZero
  | mul_comm (x y) : TermEquiv (pMul x y) (pMul y x)
  | mul_assoc (x y z) : TermEquiv (pMul (pMul x y) z) (pMul x (pMul y z))
  | one_mul (x) : TermEquiv (pMul pOne x) x
  | add_mul (x y z) : TermEquiv (pMul (pAdd x y) z) (pAdd (pMul x z) (pMul y z))
  | mul_inv (x) : normalize x ≠ normalize pZero → TermEquiv (pMul x (pInv x)) pOne
  | inv_zero : TermEquiv (pInv pZero) pZero
  | gmul_comm (u v) : TermEquiv (pGMul u v) (pGMul v u)
  | gmul_assoc (u v w) : TermEquiv (pGMul (pGMul u v) w) (pGMul u (pGMul v w))
  | gone_gmul (u) : TermEquiv (pGMul pGOne u) u
  | gmul_ginv (u) : TermEquiv (pGMul u (pGInv u)) pGOne
  | exp_exp (g a b) : TermEquiv (pExp (pExp g a) b) (pExp g (pMul a b))
  | gmul_exp (g a b) : TermEquiv (pGMul (pExp g a) (pExp g b)) (pExp g (pAdd a b))
  | exp_one (g) : TermEquiv (pExp g pOne) g
  | exp_gmul (u v x) : TermEquiv (pExp (pGMul u v) x) (pGMul (pExp u x) (pExp v x))

/-! ### Soundness -/

private theorem fval_eq_of_eq {x y : PreTerm} (h : (normalize x).toFrac = (normalize y).toFrac) :
    normalize x = normalize y := by
  rw [← ofFrac_toFrac (wf_normalize x), ← ofFrac_toFrac (wf_normalize y), h]

private theorem gval_eq_of_eq {x y : PreTerm} (h : (normalize x).toVec = (normalize y).toVec) :
    normalize x = normalize y := by
  rw [← ofVec_toVec (wf_normalize x), ← ofVec_toVec (wf_normalize y), h]

@[rocq_alias cryptis.normalize_sound]
theorem normalize_eq_of_termEquiv {x y : PreTerm} (h : TermEquiv x y) :
    normalize x = normalize y := by
  have hf_zero : (normalize pZero).toFrac = 0 := by simp [normalize, toFrac]
  have hf_one : (normalize pOne).toFrac = 1 := by simp [normalize, toFrac]
  have hf_opp (t : PreTerm) : (normalize (pOpp t)).toFrac = -(normalize t).toFrac := by
    simp [normalize, opp, toFrac_ofFrac (Frac.allVars_neg (wfFrac_toFrac (wf_normalize t)))]
  have hf_inv (t : PreTerm) : (normalize (pInv t)).toFrac = (normalize t).toFrac⁻¹ := by
    simp [normalize, inv, toFrac_ofFrac (Frac.allVars_inv (wfFrac_toFrac (wf_normalize t)))]
  have hf_add (t₁ t₂ : PreTerm) :
      (normalize (pAdd t₁ t₂)).toFrac = (normalize t₁).toFrac + (normalize t₂).toFrac := by
    simp [normalize, add,
      toFrac_ofFrac (Frac.allVars_add (wfFrac_toFrac (wf_normalize t₁)) (wfFrac_toFrac (wf_normalize t₂)))]
  have hf_mul (t₁ t₂ : PreTerm) :
      (normalize (pMul t₁ t₂)).toFrac = (normalize t₁).toFrac * (normalize t₂).toFrac := by
    simp [normalize, mul,
      toFrac_ofFrac (Frac.allVars_mul (wfFrac_toFrac (wf_normalize t₁)) (wfFrac_toFrac (wf_normalize t₂)))]
  have hg_gone : (normalize pGOne).toVec = 0 := by simp [normalize, toVec]
  have hg_ginv (t : PreTerm) : (normalize (pGInv t)).toVec = -(normalize t).toVec := by
    simp [normalize, ginv, toVec_ofVec (wfDh_neg (wfDh_toVec (wf_normalize t)))]
  have hg_gmul (t₁ t₂ : PreTerm) :
      (normalize (pGMul t₁ t₂)).toVec = (normalize t₁).toVec + (normalize t₂).toVec := by
    simp [normalize, gmul,
      toVec_ofVec (wfDh_add (wfDh_toVec (wf_normalize t₁)) (wfDh_toVec (wf_normalize t₂)))]
  have hg_exp (t₁ t₂ : PreTerm) :
      (normalize (pExp t₁ t₂)).toVec = SMul.smul (normalize t₂).toFrac (normalize t₁).toVec := by
    simp [normalize, exp,
      toVec_ofVec (wfDh_smul (wfFrac_toFrac (wf_normalize t₂)) (wfDh_toVec (wf_normalize t₁)))]
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | op1 o _ ih => cases o <;> simp [normalize, ih]
  | op2 o _ _ ih₁ ih₂ => cases o <;> simp [normalize, ih₁, ih₂]
  | add_comm x y => exact fval_eq_of_eq (by rw [hf_add, hf_add, add_comm])
  | add_assoc x y z => exact fval_eq_of_eq (by rw [hf_add, hf_add, hf_add, hf_add, add_assoc])
  | zero_add x => exact fval_eq_of_eq (by rw [hf_add, hf_zero, zero_add])
  | add_opp x => exact fval_eq_of_eq (by rw [hf_add, hf_opp, hf_zero, add_neg_cancel])
  | mul_comm x y => exact fval_eq_of_eq (by rw [hf_mul, hf_mul, mul_comm])
  | mul_assoc x y z => exact fval_eq_of_eq (by rw [hf_mul, hf_mul, hf_mul, hf_mul, mul_assoc])
  | one_mul x => exact fval_eq_of_eq (by rw [hf_mul, hf_one, one_mul])
  | add_mul x y z => exact fval_eq_of_eq (by rw [hf_mul, hf_add, hf_add, hf_mul, hf_mul, add_mul])
  | mul_inv x hne =>
    apply fval_eq_of_eq
    rw [hf_mul, hf_inv, hf_one]
    have hnz : (normalize x).toFrac ≠ 0 := fun h0 => hne (fval_eq_of_eq (by rw [h0, hf_zero]))
    exact mul_inv_cancel₀ hnz
  | inv_zero => exact fval_eq_of_eq (by rw [hf_inv, hf_zero, inv_zero])
  | gmul_comm u v => exact gval_eq_of_eq (by rw [hg_gmul, hg_gmul, add_comm])
  | gmul_assoc u v w => exact gval_eq_of_eq (by rw [hg_gmul, hg_gmul, hg_gmul, hg_gmul, add_assoc])
  | gone_gmul u => exact gval_eq_of_eq (by rw [hg_gmul, hg_gone, zero_add])
  | gmul_ginv u => exact gval_eq_of_eq (by rw [hg_gmul, hg_ginv, hg_gone, add_neg_cancel])
  | exp_exp g a b =>
    apply gval_eq_of_eq
    ext k
    simp only [hg_exp, hf_mul]
    change (normalize b).toFrac * ((normalize a).toFrac * (normalize g).toVec k) =
      ((normalize a).toFrac * (normalize b).toFrac) * (normalize g).toVec k
    ring
  | gmul_exp g a b =>
    apply gval_eq_of_eq
    ext k
    simp only [hg_gmul, hg_exp, hf_add, Finsupp.add_apply]
    change (normalize a).toFrac * (normalize g).toVec k +
        (normalize b).toFrac * (normalize g).toVec k =
      ((normalize a).toFrac + (normalize b).toFrac) * (normalize g).toVec k
    ring
  | exp_one g =>
    apply gval_eq_of_eq
    ext k
    simp only [hg_exp, hf_one]
    change 1 * (normalize g).toVec k = (normalize g).toVec k
    ring
  | exp_gmul u v x =>
    apply gval_eq_of_eq
    ext k
    simp only [hg_exp, hg_gmul, Finsupp.add_apply]
    change (normalize x).toFrac * ((normalize u).toVec k + (normalize v).toVec k) =
      (normalize x).toFrac * (normalize u).toVec k + (normalize x).toFrac * (normalize v).toVec k
    ring

/-! ### Completeness via the quotient `PreTerm / TermEquiv` -/

private def termEquivSetoid : Setoid PreTerm where
  r := TermEquiv
  iseqv := ⟨TermEquiv.refl, TermEquiv.symm, TermEquiv.trans⟩

private abbrev Q := Quotient termEquivSetoid

private def mkQ (t : PreTerm) : Q := Quotient.mk termEquivSetoid t

private theorem mkQ_eq {x y : PreTerm} : mkQ x = mkQ y ↔ TermEquiv x y :=
  Quotient.eq (r := termEquivSetoid)

private instance : Zero Q := ⟨mkQ pZero⟩
private instance : One Q := ⟨mkQ pOne⟩
private instance : Add Q := ⟨Quotient.lift₂ (fun x y => mkQ (pAdd x y))
  fun _ _ _ _ h₁ h₂ => mkQ_eq.mpr (.op2 .add h₁ h₂)⟩
private instance : Neg Q := ⟨Quotient.lift (fun x => mkQ (pOpp x))
  fun _ _ h => mkQ_eq.mpr (.op1 .opp h)⟩
private instance : Mul Q := ⟨Quotient.lift₂ (fun x y => mkQ (pMul x y))
  fun _ _ _ _ h₁ h₂ => mkQ_eq.mpr (.op2 .mul h₁ h₂)⟩
private def qInv : Q → Q :=
  Quotient.lift (fun x => mkQ (pInv x)) fun _ _ h => mkQ_eq.mpr (.op1 .inv h)

private instance : CommRing Q where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => mkQ_eq.mpr (.add_assoc x y z)
  zero_add a := Quotient.inductionOn a fun x => mkQ_eq.mpr (.zero_add x)
  add_zero a := Quotient.inductionOn a fun x => mkQ_eq.mpr ((TermEquiv.add_comm x pZero).trans (.zero_add x))
  add_comm a b := Quotient.inductionOn₂ a b fun x y => mkQ_eq.mpr (.add_comm x y)
  neg_add_cancel a := Quotient.inductionOn a fun x => mkQ_eq.mpr ((TermEquiv.add_comm _ _).trans (.add_opp x))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => mkQ_eq.mpr (.mul_assoc x y z)
  one_mul a := Quotient.inductionOn a fun x => mkQ_eq.mpr (.one_mul x)
  mul_one a := Quotient.inductionOn a fun x => mkQ_eq.mpr ((TermEquiv.mul_comm x pOne).trans (.one_mul x))
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => mkQ_eq.mpr (.mul_comm x y)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    mkQ_eq.mpr ((TermEquiv.mul_comm x (pAdd y z)).trans ((TermEquiv.add_mul y z x).trans
      (.op2 .add (.mul_comm y x) (.mul_comm z x))))
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => mkQ_eq.mpr (.add_mul x y z)
  zero_mul a := Quotient.inductionOn a fun x => by
    have h : (0 : Q) * mkQ x + (0 : Q) * mkQ x = (0 : Q) * mkQ x :=
      mkQ_eq.mpr ((TermEquiv.add_mul pZero pZero x).symm.trans (.op2 .mul (.zero_add pZero) (.refl x)))
    have h' : (0 : Q) * mkQ x + -((0 : Q) * mkQ x) = 0 :=
      mkQ_eq.mpr (.add_opp (pMul pZero x))
    have hassoc (u v w : Q) : u + v + w = u + (v + w) :=
      Quotient.inductionOn₃ u v w fun a b c => mkQ_eq.mpr (.add_assoc a b c)
    have hzero (u : Q) : u + 0 = u :=
      Quotient.inductionOn u fun a => mkQ_eq.mpr ((TermEquiv.add_comm a pZero).trans (.zero_add a))
    calc (0 : Q) * mkQ x
        = (0 : Q) * mkQ x + 0 := (hzero _).symm
      _ = (0 : Q) * mkQ x + ((0 : Q) * mkQ x + -((0 : Q) * mkQ x)) := by rw [h']
      _ = ((0 : Q) * mkQ x + (0 : Q) * mkQ x) + -((0 : Q) * mkQ x) := (hassoc _ _ _).symm
      _ = (0 : Q) * mkQ x + -((0 : Q) * mkQ x) := by rw [h]
      _ = 0 := h'
  mul_zero a := Quotient.inductionOn a fun x => by
    change mkQ x * (0 : Q) = 0
    have hcomm : mkQ x * (0 : Q) = (0 : Q) * mkQ x := mkQ_eq.mpr (.mul_comm x pZero)
    rw [hcomm]
    have h : (0 : Q) * mkQ x + (0 : Q) * mkQ x = (0 : Q) * mkQ x :=
      mkQ_eq.mpr ((TermEquiv.add_mul pZero pZero x).symm.trans (.op2 .mul (.zero_add pZero) (.refl x)))
    have h' : (0 : Q) * mkQ x + -((0 : Q) * mkQ x) = 0 :=
      mkQ_eq.mpr (.add_opp (pMul pZero x))
    have hassoc (u v w : Q) : u + v + w = u + (v + w) :=
      Quotient.inductionOn₃ u v w fun a b c => mkQ_eq.mpr (.add_assoc a b c)
    have hzero (u : Q) : u + 0 = u :=
      Quotient.inductionOn u fun a => mkQ_eq.mpr ((TermEquiv.add_comm a pZero).trans (.zero_add a))
    calc (0 : Q) * mkQ x
        = (0 : Q) * mkQ x + 0 := (hzero _).symm
      _ = (0 : Q) * mkQ x + ((0 : Q) * mkQ x + -((0 : Q) * mkQ x)) := by rw [h']
      _ = ((0 : Q) * mkQ x + (0 : Q) * mkQ x) + -((0 : Q) * mkQ x) := (hassoc _ _ _).symm
      _ = (0 : Q) * mkQ x + -((0 : Q) * mkQ x) := by rw [h]
      _ = 0 := h'
  nsmul := nsmulRec
  zsmul := zsmulRec

private theorem qMul_qInv {x : PreTerm} (hne : normalize x ≠ normalize pZero) :
    mkQ x * qInv (mkQ x) = 1 :=
  mkQ_eq.mpr (.mul_inv x hne)

private theorem qInv_zero : qInv 0 = 0 :=
  mkQ_eq.mpr .inv_zero

private theorem mkQ_ofPoly (p : Poly PreTerm) :
    mkQ (encodePoly p) = MvPolynomial.eval₂Hom (Int.castRingHom Q) mkQ p := by
  have h1 : mkQ (encodePoly p) = Poly.eval (· + ·) (0 : Q) (- ·) (· * ·) 1 mkQ p :=
    Poly.eval_hom mkQ pAdd pZero pOpp pMul pOne (· + ·) (- ·) (· * ·) id mkQ p
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h1]
  have h2 := Poly.eval_hom (MvPolynomial.eval₂Hom (Int.castRingHom Q) mkQ)
    (· + ·) (0 : Poly PreTerm) (- ·) (· * ·) 1 (· + ·) (- ·) (· * ·) MvPolynomial.X mkQ p
    (fun _ _ => map_add _ _ _) (fun _ => map_neg _ _) (fun _ _ => map_mul _ _ _)
    (fun _ _ => by simp)
  rw [Poly.eval_X_id, map_zero, map_one] at h2
  exact h2.symm

private theorem toFrac_normalize_pZero : (normalize pZero).toFrac = 0 := by
  simp [pZero, normalize, toFrac]

private theorem mkQ_ofFrac_mul_den {r : Frac PreTerm} (hr : wfFrac r) :
    mkQ (ofFrac r) * mkQ (encodePoly (Frac.den r)) = mkQ (encodePoly (Frac.num r)) := by
  classical
  have hden_ne : normalize (encodePoly (Frac.den r)) ≠ normalize pZero := by
    intro heq
    have htf := congrArg toFrac heq
    have hwf_den : wfFrac (Frac.ofPoly (Frac.den r)) := fun x hx =>
      hr x (Finset.mem_union_right _ (by simpa using hx))
    have hnorm : normalize (encodePoly (Frac.den r)) = encodePoly (Frac.den r) := by
      have : encodePoly (Frac.den r) = ofFrac (Frac.ofPoly (Frac.den r)) := by
        simp [ofFrac, encodePoly]
      rw [this, normalize_wf (wf_ofFrac hwf_den)]
    rw [hnorm, show encodePoly (Frac.den r) = ofFrac (Frac.ofPoly (Frac.den r)) by simp [ofFrac, encodePoly],
      toFrac_ofFrac hwf_den, toFrac_normalize_pZero, Frac.ofPoly_eq_zero_iff] at htf
    exact Frac.den_ne_zero r htf
  unfold ofFrac Frac.eval
  split_ifs with hd
  · rw [hd]
    have h1 : mkQ (encodePoly (1 : Poly PreTerm)) = 1 := by rw [mkQ_ofPoly, map_one]
    rw [h1, mul_one]; rfl
  · change mkQ (encodePoly (Frac.num r)) * qInv (mkQ (encodePoly (Frac.den r))) *
        mkQ (encodePoly (Frac.den r)) = _
    rw [mul_assoc, mul_comm (qInv _) _, qMul_qInv hden_ne, mul_one]

private theorem mkQ_ofFrac_eq_of_div {r : Frac PreTerm} (hr : wfFrac r) {p q : Poly PreTerm}
    (hq : q ≠ 0) (heq : r = Frac.ofPoly p / Frac.ofPoly q)
    (hq_ne : normalize (encodePoly q) ≠ normalize pZero) :
    mkQ (ofFrac r) = mkQ (encodePoly p) * qInv (mkQ (encodePoly q)) := by
  have hcross : Frac.num r * q = p * Frac.den r := by
    apply Frac.ofPoly_injective
    have hq' : Frac.ofPoly q ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hq
    have hd' : Frac.ofPoly (Frac.den r) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr (Frac.den_ne_zero r)
    have h' : Frac.ofPoly (Frac.num r) / Frac.ofPoly (Frac.den r) = Frac.ofPoly p / Frac.ofPoly q := by
      rw [← Frac.eq_num_div_den r, heq]
    rw [div_eq_div_iff hd' hq'] at h'
    simpa [Frac.ofPoly_mul] using h'
  have hcrossQ : mkQ (encodePoly (Frac.num r)) * mkQ (encodePoly q) =
      mkQ (encodePoly p) * mkQ (encodePoly (Frac.den r)) := by
    simp only [mkQ_ofPoly, ← map_mul, hcross]
  have hden_ne : normalize (encodePoly (Frac.den r)) ≠ normalize pZero := by
    intro h0
    have htf := congrArg toFrac h0
    have hwf_den : wfFrac (Frac.ofPoly (Frac.den r)) := fun x hx =>
      hr x (Finset.mem_union_right _ (by simpa using hx))
    have hnorm : normalize (encodePoly (Frac.den r)) = encodePoly (Frac.den r) := by
      have : encodePoly (Frac.den r) = ofFrac (Frac.ofPoly (Frac.den r)) := by
        simp [ofFrac, encodePoly]
      rw [this, normalize_wf (wf_ofFrac hwf_den)]
    rw [hnorm, show encodePoly (Frac.den r) = ofFrac (Frac.ofPoly (Frac.den r)) by simp [ofFrac, encodePoly],
      toFrac_ofFrac hwf_den, toFrac_normalize_pZero, Frac.ofPoly_eq_zero_iff] at htf
    exact Frac.den_ne_zero r htf
  calc mkQ (ofFrac r)
      = mkQ (ofFrac r) * (mkQ (encodePoly (Frac.den r)) * qInv (mkQ (encodePoly (Frac.den r)))) *
          (mkQ (encodePoly q) * qInv (mkQ (encodePoly q))) := by
        rw [qMul_qInv hden_ne, qMul_qInv hq_ne, mul_one, mul_one]
    _ = (mkQ (ofFrac r) * mkQ (encodePoly (Frac.den r))) * mkQ (encodePoly q) *
          qInv (mkQ (encodePoly (Frac.den r))) * qInv (mkQ (encodePoly q)) := by ring
    _ = (mkQ (encodePoly (Frac.num r)) * mkQ (encodePoly q)) *
          qInv (mkQ (encodePoly (Frac.den r))) * qInv (mkQ (encodePoly q)) := by
        rw [mkQ_ofFrac_mul_den hr]
    _ = mkQ (encodePoly p) * (mkQ (encodePoly (Frac.den r)) * qInv (mkQ (encodePoly (Frac.den r)))) *
          qInv (mkQ (encodePoly q)) := by rw [hcrossQ]; ring
    _ = mkQ (encodePoly p) * qInv (mkQ (encodePoly q)) := by rw [qMul_qInv hden_ne, mul_one]

private theorem mkQ_ofFrac_add {r₁ r₂ : Frac PreTerm} (h₁ : wfFrac r₁) (h₂ : wfFrac r₂) :
    mkQ (ofFrac (r₁ + r₂)) = mkQ (ofFrac r₁) + mkQ (ofFrac r₂) := by
  have hd₁ : Frac.den r₁ ≠ 0 := Frac.den_ne_zero r₁
  have hd₂ : Frac.den r₂ ≠ 0 := Frac.den_ne_zero r₂
  have hwf_prod : wfFrac (Frac.ofPoly (Frac.den r₁ * Frac.den r₂)) := by
    intro x hx
    rw [Frac.vars_ofPoly] at hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h | h
    · exact h₁ x (Finset.mem_union_right _ h)
    · exact h₂ x (Finset.mem_union_right _ h)
  have hprod_ne : normalize (encodePoly (Frac.den r₁ * Frac.den r₂)) ≠ normalize pZero := by
    intro h0
    have htf := congrArg toFrac h0
    have hnorm : normalize (encodePoly (Frac.den r₁ * Frac.den r₂)) =
        ofFrac (Frac.ofPoly (Frac.den r₁ * Frac.den r₂)) := by
      have : encodePoly (Frac.den r₁ * Frac.den r₂) = ofFrac (Frac.ofPoly (Frac.den r₁ * Frac.den r₂)) := by
        simp only [ofFrac, encodePoly, Frac.eval_ofPoly]
      rw [this, normalize_wf (wf_ofFrac hwf_prod)]
    rw [hnorm, toFrac_ofFrac hwf_prod] at htf
    have hz : (normalize pZero).toFrac = 0 := toFrac_normalize_pZero
    rw [hz, Frac.ofPoly_eq_zero_iff] at htf
    exact mul_ne_zero hd₁ hd₂ htf
  have hsum_eq : r₁ + r₂ =
      Frac.ofPoly (Frac.num r₁ * Frac.den r₂ + Frac.num r₂ * Frac.den r₁) /
        Frac.ofPoly (Frac.den r₁ * Frac.den r₂) := by
    have h1' : Frac.ofPoly (Frac.den r₁) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₁
    have h2' : Frac.ofPoly (Frac.den r₂) ≠ 0 := Frac.ofPoly_eq_zero_iff.not.mpr hd₂
    conv_lhs => rw [Frac.eq_num_div_den r₁, Frac.eq_num_div_den r₂]
    rw [div_add_div _ _ h1' h2', Frac.ofPoly_add, Frac.ofPoly_mul, Frac.ofPoly_mul, Frac.ofPoly_mul]
    ring
  rw [mkQ_ofFrac_eq_of_div (Frac.allVars_add h₁ h₂) (mul_ne_zero hd₁ hd₂) hsum_eq hprod_ne]
  have hpoly : mkQ (encodePoly (Frac.num r₁ * Frac.den r₂ + Frac.num r₂ * Frac.den r₁)) =
      mkQ (encodePoly (Frac.num r₁)) * mkQ (encodePoly (Frac.den r₂)) +
      mkQ (encodePoly (Frac.num r₂)) * mkQ (encodePoly (Frac.den r₁)) := by
    simp only [mkQ_ofPoly, map_add, map_mul]
  have hden_prod : mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)) =
      mkQ (encodePoly (Frac.den r₁)) * mkQ (encodePoly (Frac.den r₂)) := by
    simp only [mkQ_ofPoly, map_mul]
  calc mkQ (encodePoly (Frac.num r₁ * Frac.den r₂ + Frac.num r₂ * Frac.den r₁)) *
        qInv (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)))
      = (mkQ (ofFrac r₁) * mkQ (encodePoly (Frac.den r₁)) * mkQ (encodePoly (Frac.den r₂)) +
         mkQ (ofFrac r₂) * mkQ (encodePoly (Frac.den r₂)) * mkQ (encodePoly (Frac.den r₁))) *
        qInv (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂))) := by
        rw [hpoly, ← mkQ_ofFrac_mul_den h₁, ← mkQ_ofFrac_mul_den h₂]
    _ = (mkQ (ofFrac r₁) + mkQ (ofFrac r₂)) *
        (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)) *
          qInv (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)))) := by
        rw [hden_prod]; ring
    _ = mkQ (ofFrac r₁) + mkQ (ofFrac r₂) := by rw [qMul_qInv hprod_ne, mul_one]

private theorem mkQ_ofFrac_neg {r : Frac PreTerm} (hr : wfFrac r) :
    mkQ (ofFrac (-r)) = -mkQ (ofFrac r) := by
  have h := mkQ_ofFrac_add hr (Frac.allVars_neg hr)
  rw [add_neg_cancel, show ofFrac (0 : Frac PreTerm) = pZero by simp [ofFrac, encodePoly]] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem mkQ_ofFrac_mul {r₁ r₂ : Frac PreTerm} (h₁ : wfFrac r₁) (h₂ : wfFrac r₂) :
    mkQ (ofFrac (r₁ * r₂)) = mkQ (ofFrac r₁) * mkQ (ofFrac r₂) := by
  have hd₁ : Frac.den r₁ ≠ 0 := Frac.den_ne_zero r₁
  have hd₂ : Frac.den r₂ ≠ 0 := Frac.den_ne_zero r₂
  have hwf_prod : wfFrac (Frac.ofPoly (Frac.den r₁ * Frac.den r₂)) := by
    intro x hx
    rw [Frac.vars_ofPoly] at hx
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hx) with h | h
    · exact h₁ x (Finset.mem_union_right _ h)
    · exact h₂ x (Finset.mem_union_right _ h)
  have hprod_ne : normalize (encodePoly (Frac.den r₁ * Frac.den r₂)) ≠ normalize pZero := by
    intro h0
    have htf := congrArg toFrac h0
    have hnorm : normalize (encodePoly (Frac.den r₁ * Frac.den r₂)) =
        ofFrac (Frac.ofPoly (Frac.den r₁ * Frac.den r₂)) := by
      have : encodePoly (Frac.den r₁ * Frac.den r₂) = ofFrac (Frac.ofPoly (Frac.den r₁ * Frac.den r₂)) := by
        simp only [ofFrac, encodePoly, Frac.eval_ofPoly]
      rw [this, normalize_wf (wf_ofFrac hwf_prod)]
    rw [hnorm, toFrac_ofFrac hwf_prod] at htf
    have hz : (normalize pZero).toFrac = 0 := toFrac_normalize_pZero
    rw [hz, Frac.ofPoly_eq_zero_iff] at htf
    exact mul_ne_zero hd₁ hd₂ htf
  have hmul_eq : r₁ * r₂ =
      Frac.ofPoly (Frac.num r₁ * Frac.num r₂) / Frac.ofPoly (Frac.den r₁ * Frac.den r₂) := by
    conv_lhs => rw [Frac.eq_num_div_den r₁, Frac.eq_num_div_den r₂]
    rw [div_mul_div_comm, Frac.ofPoly_mul, Frac.ofPoly_mul]
  rw [mkQ_ofFrac_eq_of_div (Frac.allVars_mul h₁ h₂) (mul_ne_zero hd₁ hd₂) hmul_eq hprod_ne]
  have hnum_prod : mkQ (encodePoly (Frac.num r₁ * Frac.num r₂)) =
      mkQ (encodePoly (Frac.num r₁)) * mkQ (encodePoly (Frac.num r₂)) := by
    simp only [mkQ_ofPoly, map_mul]
  have hden_prod : mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)) =
      mkQ (encodePoly (Frac.den r₁)) * mkQ (encodePoly (Frac.den r₂)) := by
    simp only [mkQ_ofPoly, map_mul]
  calc mkQ (encodePoly (Frac.num r₁ * Frac.num r₂)) *
        qInv (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)))
      = (mkQ (ofFrac r₁) * mkQ (ofFrac r₂)) *
        (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)) *
          qInv (mkQ (encodePoly (Frac.den r₁ * Frac.den r₂)))) := by
        rw [hnum_prod, ← mkQ_ofFrac_mul_den h₁, ← mkQ_ofFrac_mul_den h₂, hden_prod]; ring
    _ = mkQ (ofFrac r₁) * mkQ (ofFrac r₂) := by rw [qMul_qInv hprod_ne, mul_one]

private theorem mkQ_ofFrac_inv {r : Frac PreTerm} (hr : wfFrac r) :
    mkQ (ofFrac r⁻¹) = qInv (mkQ (ofFrac r)) := by
  by_cases h0 : r = 0
  · subst h0
    simp only [inv_zero, show ofFrac (0 : Frac PreTerm) = pZero by simp [ofFrac, encodePoly]]
    exact qInv_zero.symm
  · have hne : normalize (ofFrac r) ≠ normalize pZero := by
      intro heq
      have htf := congrArg toFrac heq
      rw [normalize_wf (wf_ofFrac hr), toFrac_ofFrac hr] at htf
      have hz : (normalize pZero).toFrac = 0 := toFrac_normalize_pZero
      exact h0 (htf.trans hz)
    have hmul := mkQ_ofFrac_mul hr (Frac.allVars_inv hr)
    rw [mul_inv_cancel₀ h0, show ofFrac (1 : Frac PreTerm) = pOne by simp [ofFrac, encodePoly]] at hmul
    calc mkQ (ofFrac r⁻¹)
        = (mkQ (ofFrac r) * qInv (mkQ (ofFrac r))) * mkQ (ofFrac r⁻¹) := by
          rw [qMul_qInv hne, one_mul]
      _ = (mkQ (ofFrac r) * mkQ (ofFrac r⁻¹)) * qInv (mkQ (ofFrac r)) := by ring
      _ = qInv (mkQ (ofFrac r)) := by rw [← hmul]; exact one_mul _

/-! ### Module structure on `GQ` for `ofVec` -/

private structure GQ where
  val : Q

private def mkGQ (t : PreTerm) : GQ := ⟨mkQ t⟩

private theorem mkGQ_eq {x y : PreTerm} : mkGQ x = mkGQ y ↔ TermEquiv x y := by
  constructor
  · intro h; exact mkQ_eq.mp (congrArg GQ.val h)
  · intro h; exact congrArg GQ.mk (mkQ_eq.mpr h)

private instance : Zero GQ := ⟨mkGQ pGOne⟩
private instance : Add GQ := ⟨fun ⟨a⟩ ⟨b⟩ =>
  ⟨Quotient.lift₂ (fun x y => mkQ (pGMul x y)) (fun _ _ _ _ h₁ h₂ => mkQ_eq.mpr (.op2 .gmul h₁ h₂)) a b⟩⟩
private instance : Neg GQ := ⟨fun ⟨a⟩ =>
  ⟨Quotient.lift (fun x => mkQ (pGInv x)) (fun _ _ h => mkQ_eq.mpr (.op1 .ginv h)) a⟩⟩
private instance : SMul Q GQ := ⟨fun a ⟨g⟩ =>
  ⟨Quotient.lift₂ (fun x y => mkQ (pExp y x)) (fun _ _ _ _ h₁ h₂ => mkQ_eq.mpr (.op2 .exp h₂ h₁)) a g⟩⟩

private instance : AddCommGroup GQ where
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => Quotient.inductionOn₃ a b c fun x y z => mkGQ_eq.mpr (.gmul_assoc x y z)
  zero_add := fun ⟨a⟩ => Quotient.inductionOn a fun x => mkGQ_eq.mpr (.gone_gmul x)
  add_zero := fun ⟨a⟩ => Quotient.inductionOn a fun x => mkGQ_eq.mpr ((TermEquiv.gmul_comm x pGOne).trans (.gone_gmul x))
  add_comm := fun ⟨a⟩ ⟨b⟩ => Quotient.inductionOn₂ a b fun x y => mkGQ_eq.mpr (.gmul_comm x y)
  neg_add_cancel := fun ⟨a⟩ => Quotient.inductionOn a fun x => mkGQ_eq.mpr ((TermEquiv.gmul_comm _ _).trans (.gmul_ginv x))
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance : Module Q GQ where
  one_smul := fun ⟨g⟩ => Quotient.inductionOn g fun x => mkGQ_eq.mpr (.exp_one x)
  mul_smul := fun a b ⟨g⟩ => Quotient.inductionOn₃ a b g fun x y z =>
    mkGQ_eq.mpr (((TermEquiv.exp_exp z y x).trans (.op2 .exp (.refl z) (.mul_comm y x))).symm)
  smul_zero := fun a => Quotient.inductionOn a fun x => by
    have h : (mkQ x • (0 : GQ)) + (mkQ x • (0 : GQ)) = mkQ x • (0 : GQ) :=
      mkGQ_eq.mpr ((TermEquiv.exp_gmul pGOne pGOne x).symm.trans (.op2 .exp (.gone_gmul pGOne) (.refl x)))
    exact add_left_cancel (h.trans (add_zero _).symm)
  smul_add := fun a ⟨u⟩ ⟨v⟩ => Quotient.inductionOn₃ a u v fun x y z => mkGQ_eq.mpr (.exp_gmul y z x)
  add_smul := fun a b ⟨g⟩ => Quotient.inductionOn₃ a b g fun x y z => mkGQ_eq.mpr (TermEquiv.gmul_exp z x y).symm
  zero_smul := fun ⟨g⟩ => Quotient.inductionOn g fun x => by
    have h : ((0 : Q) • mkGQ x) + ((0 : Q) • mkGQ x) = (0 : Q) • mkGQ x :=
      mkGQ_eq.mpr ((TermEquiv.gmul_exp x pZero pZero).trans (.op2 .exp (.refl x) (.zero_add pZero)))
    exact add_left_cancel (h.trans (add_zero _).symm)

private theorem mkGQ_ofVec (m : Vec PreTerm PreTerm) :
    mkGQ (ofVec m) = m.sum fun k r => mkQ (ofFrac r) • mkGQ k := by
  open Classical in
  have h1 : mkGQ (ofVec m) =
      Vec.eval HAdd.hAdd (0 : GQ) (fun r g => mkQ (ofFrac r) • g) mkGQ m :=
    Vec.eval_hom mkGQ pGMul pGOne (fun r g => pExp g (ofFrac r))
      HAdd.hAdd (fun r g => mkQ (ofFrac r) • g) id mkGQ m
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [h1]
  have heq : Equivalence (Eq (α := GQ)) := eq_equivalence
  unfold Vec.eval
  dsimp only
  have hk := FFun.eval_keys heq (fun h₁ h₂ => by rw [h₁, h₂]) add_assoc add_comm zero_add
    (fun k r => if r = 1 then mkGQ k else mkQ (ofFrac r) • mkGQ k) m (m.support.sort (· ≤ ·))
    (m.support.sort_nodup (· ≤ ·)) (fun k hk => by simp [Finsupp.mem_support_iff.mpr hk])
    (fun k _ => by
      simp only [zero_ne_one, ↓reduceIte, show ofFrac (0 : Frac PreTerm) = pZero by simp [ofFrac]]
      exact zero_smul Q (mkGQ k))
  have heq_f : FFun.eval HAdd.hAdd (0 : GQ)
      (fun k r => @ite _ (r = 1) (Classical.decEq _ r 1) (mkGQ k) (mkQ (ofFrac r) • mkGQ k)) m =
      FFun.eval HAdd.hAdd (0 : GQ)
      (fun k r => if r = 1 then mkGQ k else mkQ (ofFrac r) • mkGQ k) m := by
    congr 1; funext k r; split_ifs <;> rfl
  rw [show FFun.eval HAdd.hAdd (0 : GQ)
      (fun k r => if r = 1 then mkGQ k else mkQ (ofFrac r) • mkGQ k) m = _ from hk] at heq_f
  refine (Eq.trans ?_ heq_f).trans ?_
  · congr 1; funext k r; split_ifs <;> rfl
  have hfold : ∀ (l : List PreTerm),
      foldTree HAdd.hAdd (0 : GQ)
        (l.map fun k => if m k = 1 then mkGQ k else mkQ (ofFrac (m k)) • mkGQ k) =
        (l.map fun k => mkQ (ofFrac (m k)) • mkGQ k).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have hc := foldTree_cons heq (fun h₁ h₂ => by rw [h₁, h₂]) add_comm zero_add
        (if m a = 1 then mkGQ a else mkQ (ofFrac (m a)) • mkGQ a)
        (l.map fun k => if m k = 1 then mkGQ k else mkQ (ofFrac (m k)) • mkGQ k)
      rw [List.map_cons, hc, ih, List.map_cons, List.sum_cons]
      congr 1
      split_ifs with h1'
      · rw [h1', show ofFrac (1 : Frac PreTerm) = pOne by simp [ofFrac],
          show mkQ pOne = (1 : Q) from rfl, one_smul]
      · rfl
  rw [hfold, Finsupp.sum]
  have hperm := Finset.sort_perm_toList m.support (· ≤ ·)
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_eq_coe.mpr hperm, Finset.coe_toList]
  rfl

@[rocq_alias cryptis.term_equiv_normalize]
theorem termEquiv_normalize (t : PreTerm) : TermEquiv t (normalize t) := by
  induction t with
  | op0 o => cases o <;> simp [normalize, ofFrac, ofVec, encodePoly, Vec.eval, FFun.eval,
      FFun.toSortedList_zero, foldTree, TermEquiv.refl]
  | op1 o t ih =>
    cases o with
    | key kt => exact .op1 (.key kt) ih
    | hash => exact .op1 .hash ih
    | opp =>
      apply mkQ_eq.mp
      change -mkQ t = mkQ (opp (normalize t))
      rw [mkQ_eq.mpr ih, opp, mkQ_ofFrac_neg (wfFrac_toFrac (wf_normalize t)),
        ofFrac_toFrac (wf_normalize t)]
    | inv =>
      apply mkQ_eq.mp
      change qInv (mkQ t) = mkQ (inv (normalize t))
      rw [mkQ_eq.mpr ih, inv, mkQ_ofFrac_inv (wfFrac_toFrac (wf_normalize t)),
        ofFrac_toFrac (wf_normalize t)]
    | ginv =>
      apply mkGQ_eq.mp
      change -mkGQ t = mkGQ (ginv (normalize t))
      rw [mkGQ_eq.mpr ih, ginv, mkGQ_ofVec]
      conv_lhs => rw [← ofVec_toVec (wf_normalize t), mkGQ_ofVec]
      have hsupp : (-((normalize t).toVec)).support = (normalize t).toVec.support :=
        Finsupp.support_neg _
      simp only [Finsupp.sum, hsupp]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finsupp.neg_apply, mkQ_ofFrac_neg ((wfDh_toVec (wf_normalize t)).2 k), neg_smul]
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o with
    | pair => exact .op2 .pair ih₁ ih₂
    | sealed => exact .op2 .sealed ih₁ ih₂
    | add =>
      apply mkQ_eq.mp
      change mkQ t₁ + mkQ t₂ = mkQ (add (normalize t₁) (normalize t₂))
      rw [mkQ_eq.mpr ih₁, mkQ_eq.mpr ih₂, add,
        mkQ_ofFrac_add (wfFrac_toFrac (wf_normalize t₁)) (wfFrac_toFrac (wf_normalize t₂)),
        ofFrac_toFrac (wf_normalize t₁), ofFrac_toFrac (wf_normalize t₂)]
    | mul =>
      apply mkQ_eq.mp
      change mkQ t₁ * mkQ t₂ = mkQ (mul (normalize t₁) (normalize t₂))
      rw [mkQ_eq.mpr ih₁, mkQ_eq.mpr ih₂, mul,
        mkQ_ofFrac_mul (wfFrac_toFrac (wf_normalize t₁)) (wfFrac_toFrac (wf_normalize t₂)),
        ofFrac_toFrac (wf_normalize t₁), ofFrac_toFrac (wf_normalize t₂)]
    | gmul =>
      classical
      apply mkGQ_eq.mp
      change mkGQ t₁ + mkGQ t₂ = mkGQ (gmul (normalize t₁) (normalize t₂))
      rw [mkGQ_eq.mpr ih₁, mkGQ_eq.mpr ih₂, gmul, mkGQ_ofVec]
      conv_lhs =>
        rw [← ofVec_toVec (wf_normalize t₁), ← ofVec_toVec (wf_normalize t₂),
          mkGQ_ofVec, mkGQ_ofVec]
      have hsum_eq (v : Vec PreTerm PreTerm) (S : Finset PreTerm) (hS : v.support ⊆ S) :
          v.sum (fun k r => mkQ (ofFrac r) • mkGQ k) =
            S.sum fun k => mkQ (ofFrac (v k)) • mkGQ k :=
        Finset.sum_subset hS fun k _ hk => by
          rw [Finsupp.notMem_support_iff.mp hk]
          dsimp only
          rw [show ofFrac (0 : Frac PreTerm) = pZero by simp [ofFrac]]
          exact zero_smul Q _
      set S := (normalize t₁).toVec.support ∪ (normalize t₂).toVec.support
      rw [hsum_eq _ S Finset.subset_union_left, hsum_eq _ S Finset.subset_union_right,
        hsum_eq _ S Finsupp.support_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finsupp.add_apply,
        mkQ_ofFrac_add ((wfDh_toVec (wf_normalize t₁)).2 k) ((wfDh_toVec (wf_normalize t₂)).2 k),
        add_smul]
    | exp =>
      classical
      apply mkGQ_eq.mp
      change mkQ t₂ • mkGQ t₁ = mkGQ (exp (normalize t₁) (normalize t₂))
      rw [mkQ_eq.mpr ih₂, mkGQ_eq.mpr ih₁, exp, mkGQ_ofVec]
      conv_lhs =>
        rw [← ofFrac_toFrac (wf_normalize t₂), ← ofVec_toVec (wf_normalize t₁), mkGQ_ofVec]
      rw [Finsupp.sum, Finset.smul_sum]
      have hsub : (SMul.smul (normalize t₂).toFrac (normalize t₁).toVec).support ⊆
          (normalize t₁).toVec.support := fun k hk => by
        rw [Finsupp.mem_support_iff] at hk ⊢
        intro h0; exact hk (by change (normalize t₂).toFrac * (normalize t₁).toVec k = 0; rw [h0, mul_zero])
      rw [Finsupp.sum, Finset.sum_subset hsub fun k _ hk => by
        rw [Finsupp.notMem_support_iff.mp hk,
          show ofFrac (0 : Frac PreTerm) = pZero by simp [ofFrac, encodePoly]]
        exact zero_smul Q _]
      refine Finset.sum_congr rfl fun k _ => ?_
      change mkQ (ofFrac (normalize t₂).toFrac) • (mkQ (ofFrac ((normalize t₁).toVec k)) • mkGQ k) =
        mkQ (ofFrac ((normalize t₂).toFrac * (normalize t₁).toVec k)) • mkGQ k
      rw [mkQ_ofFrac_mul (wfFrac_toFrac (wf_normalize t₂)) ((wfDh_toVec (wf_normalize t₁)).2 k),
        mul_smul]

@[rocq_alias cryptis.term_equiv_iff]
theorem termEquiv_iff (x y : PreTerm) : TermEquiv x y ↔ Term.fold x = Term.fold y := by
  constructor
  · intro h
    apply Term.unfold_injective
    rw [Term.unfold_fold, Term.unfold_fold]
    exact normalize_eq_of_termEquiv h
  · intro h
    have hnorm : normalize x = normalize y := by
      have := congrArg Term.unfold h
      rwa [Term.unfold_fold, Term.unfold_fold] at this
    exact (termEquiv_normalize x).trans (hnorm ▸ (termEquiv_normalize y).symm)

end PreTerm
end Cryptis
