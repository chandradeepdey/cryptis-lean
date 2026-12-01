module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Cryptis.Core.Term.Base

/-! The algebra of terms.

Exponents (`Term.E`) form a Mathlib `Field`, pulled back from `Frac PreTerm` along the injective
reading `preFrac`. Diffie–Hellman values (`Term.G`) form a Mathlib `CommGroup`, pulled back from
`Vec PreTerm PreTerm` along `preVec`, with `Additive Term.G` a Mathlib `Module Term.E` (a vector
space over the field of exponents). Exponentiation is the scalar action `a • g`, and `Term.log k`
is a linear map `Additive Term.G →ₗ[Term.E] Term.E`. -/

@[expose] public section
namespace Cryptis
namespace Term

/-! ### The field of exponents `Term.E` -/

/-- A term viewed as an element of the field of exponents. -/
@[ext]
structure E where
  val : Term
deriving DecidableEq, Inhabited

namespace E

/-- View a term as an exponent. -/
def ofTerm (t : Term) : E := ⟨t⟩

instance : Coe E Term := ⟨E.val⟩

@[simp] theorem val_ofTerm (t : Term) : (ofTerm t : Term) = t := rfl
@[simp] theorem ofTerm_val (a : E) : ofTerm a.val = a := rfl

theorem val_injective : Function.Injective E.val := fun _ _ h => E.ext h

noncomputable instance : Zero E := ⟨ofTerm Term.zero⟩
noncomputable instance : One E := ⟨ofTerm Term.one⟩
noncomputable instance : Add E := ⟨fun a b => ofTerm (Term.add a.val b.val)⟩
noncomputable instance : Neg E := ⟨fun a => ofTerm (Term.opp a.val)⟩
noncomputable instance : Sub E := ⟨fun a b => a + -b⟩
noncomputable instance : Mul E := ⟨fun a b => ofTerm (Term.mul a.val b.val)⟩
noncomputable instance : Inv E := ⟨fun a => ofTerm (Term.inv a.val)⟩
noncomputable instance : Div E := ⟨fun a b => a * b⁻¹⟩

/-- The injective embedding of `Term.E` into `Frac PreTerm`. -/
noncomputable def toPreFrac (a : E) : Frac PreTerm := a.val.preFrac

theorem toPreFrac_injective : Function.Injective toPreFrac :=
  preFrac_injective.comp val_injective

@[simp] theorem toPreFrac_zero : toPreFrac 0 = 0 := preFrac_zero
@[simp] theorem toPreFrac_one : toPreFrac 1 = 1 := preFrac_one
@[simp] theorem toPreFrac_add (a b : E) : toPreFrac (a + b) = toPreFrac a + toPreFrac b :=
  preFrac_add _ _
@[simp] theorem toPreFrac_neg (a : E) : toPreFrac (-a) = -toPreFrac a := preFrac_opp _
@[simp] theorem toPreFrac_sub (a b : E) : toPreFrac (a - b) = toPreFrac a - toPreFrac b := by
  change toPreFrac (a + -b) = _; simp [sub_eq_add_neg]
@[simp] theorem toPreFrac_mul (a b : E) : toPreFrac (a * b) = toPreFrac a * toPreFrac b :=
  preFrac_mul _ _
@[simp] theorem toPreFrac_inv (a : E) : toPreFrac a⁻¹ = (toPreFrac a)⁻¹ := preFrac_inv _
@[simp] theorem toPreFrac_div (a b : E) : toPreFrac (a / b) = toPreFrac a / toPreFrac b := by
  change toPreFrac (a * b⁻¹) = _; simp [div_eq_mul_inv]

noncomputable instance : CommRing E where
  add_assoc a b c := toPreFrac_injective (by simp [add_assoc])
  zero_add a := toPreFrac_injective (by simp)
  add_zero a := toPreFrac_injective (by simp)
  add_comm a b := toPreFrac_injective (by simp [add_comm])
  neg_add_cancel a := toPreFrac_injective (by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := toPreFrac_injective (by simp [mul_assoc])
  one_mul a := toPreFrac_injective (by simp)
  mul_one a := toPreFrac_injective (by simp)
  mul_comm a b := toPreFrac_injective (by simp [mul_comm])
  left_distrib a b c := toPreFrac_injective (by simp [left_distrib])
  right_distrib a b c := toPreFrac_injective (by simp [right_distrib])
  zero_mul a := toPreFrac_injective (by simp)
  mul_zero a := toPreFrac_injective (by simp)
  sub_eq_add_neg _ _ := rfl

noncomputable instance : Field E where
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg toPreFrac h; simp at this⟩
  mul_inv_cancel a ha := toPreFrac_injective (by
    have ha' : toPreFrac a ≠ 0 := fun h => ha (toPreFrac_injective (h.trans toPreFrac_zero.symm))
    simp [mul_inv_cancel₀ ha'])
  inv_zero := toPreFrac_injective (by simp)
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

@[simp] theorem coe_zero : ((0 : E) : Term) = Term.zero := rfl
@[simp] theorem coe_one : ((1 : E) : Term) = Term.one := rfl
@[simp] theorem coe_add (a b : E) : ((a + b : E) : Term) = Term.add a b := rfl
@[simp] theorem coe_neg (a : E) : ((-a : E) : Term) = Term.opp a := rfl
@[simp] theorem coe_mul (a b : E) : ((a * b : E) : Term) = Term.mul a b := rfl
@[simp] theorem coe_inv (a : E) : ((a⁻¹ : E) : Term) = Term.inv a := rfl

end E

/-! ### The Diffie–Hellman group `Term.G` -/

/-- A term viewed as an element of the Diffie–Hellman group. -/
@[ext]
structure G where
  val : Term
deriving DecidableEq, Inhabited

namespace G

/-- View a term as a Diffie–Hellman group element. -/
def ofTerm (t : Term) : G := ⟨t⟩

instance : Coe G Term := ⟨G.val⟩

@[simp] theorem val_ofTerm (t : Term) : (ofTerm t : Term) = t := rfl
@[simp] theorem ofTerm_val (g : G) : ofTerm g.val = g := rfl

theorem val_injective : Function.Injective G.val := fun _ _ h => G.ext h

noncomputable instance : One G := ⟨ofTerm Term.gone⟩
noncomputable instance : Mul G := ⟨fun g₁ g₂ => ofTerm (Term.gmul g₁.val g₂.val)⟩
noncomputable instance : Inv G := ⟨fun g => ofTerm (Term.ginv g.val)⟩
noncomputable instance : Div G := ⟨fun g₁ g₂ => g₁ * g₂⁻¹⟩

/-- The injective embedding of `Term.G` into `Vec PreTerm PreTerm`. -/
noncomputable def toPreVec (g : G) : Vec PreTerm PreTerm := g.val.preVec

theorem toPreVec_injective : Function.Injective toPreVec :=
  preVec_injective.comp val_injective

@[simp] theorem toPreVec_one : toPreVec 1 = 0 := preVec_gone
@[simp] theorem toPreVec_mul (g₁ g₂ : G) : toPreVec (g₁ * g₂) = toPreVec g₁ + toPreVec g₂ :=
  preVec_gmul _ _
@[simp] theorem toPreVec_inv (g : G) : toPreVec g⁻¹ = -toPreVec g := preVec_ginv _

noncomputable instance : CommGroup G where
  mul_assoc a b c := toPreVec_injective (by simp [add_assoc])
  one_mul a := toPreVec_injective (by simp)
  mul_one a := toPreVec_injective (by simp)
  mul_comm a b := toPreVec_injective (by simp [add_comm])
  inv_mul_cancel a := toPreVec_injective (by simp)
  div_eq_mul_inv _ _ := rfl

@[simp] theorem coe_one : ((1 : G) : Term) = Term.gone := rfl
@[simp] theorem coe_mul (g₁ g₂ : G) : ((g₁ * g₂ : G) : Term) = Term.gmul g₁ g₂ := rfl
@[simp] theorem coe_inv (g : G) : ((g⁻¹ : G) : Term) = Term.ginv g := rfl

/-- Exponentiation as a scalar action of `Term.E` on `Term.G`. -/
noncomputable instance : SMul E G := ⟨fun a g => ofTerm (Term.exp g.val a.val)⟩

@[simp] theorem coe_smul (a : E) (g : G) : ((a • g : G) : Term) = Term.exp g a := rfl

@[simp] theorem toPreVec_smul (a : E) (g : G) :
    toPreVec (a • g) = E.toPreFrac a • toPreVec g :=
  preVec_exp g.val a.val

noncomputable instance : SMul E (Additive G) := ⟨fun a g => Additive.ofMul (a • Additive.toMul g)⟩

@[simp] theorem toMul_smul (a : E) (g : Additive G) :
    Additive.toMul (a • g) = a • Additive.toMul g := rfl

/-- Exponentiation makes `Additive Term.G` a vector space over `Term.E`. -/
noncomputable instance : Module E (Additive G) where
  one_smul g := by
    apply Additive.toMul.injective
    apply toPreVec_injective
    simp
  mul_smul a b g := by
    apply Additive.toMul.injective
    apply toPreVec_injective
    simp [mul_smul]
  smul_zero a := by
    apply Additive.toMul.injective
    apply toPreVec_injective
    simp
  smul_add a g₁ g₂ := by
    apply Additive.toMul.injective
    apply toPreVec_injective
    simp [smul_add]
  add_smul a b g := by
    apply Additive.toMul.injective
    apply toPreVec_injective
    simp [add_smul]
  zero_smul g := by
    apply Additive.toMul.injective
    apply toPreVec_injective
    simp

/-- The discrete logarithm at base `k` as a linear map `Additive Term.G →ₗ[Term.E] Term.E`. -/
noncomputable def logLinearMap (k : Term) : Additive G →ₗ[E] E where
  toFun g := E.ofTerm (Term.log k (Additive.toMul g).val)
  map_add' g₁ g₂ := E.toPreFrac_injective (by
    rw [E.toPreFrac_add]
    simp only [E.toPreFrac, E.val_ofTerm, toMul_add, G.coe_mul, preFrac_log, preVec_gmul,
      Finsupp.add_apply])
  map_smul' a g := E.toPreFrac_injective (by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [E.toPreFrac_mul]
    simp only [E.toPreFrac, E.val_ofTerm, toMul_smul, G.coe_smul, preFrac_log, preVec_exp]
    rfl)

end G

/-! ### Term-level algebraic laws (Rocq aliases) -/

@[rocq_alias cryptis.TMulC]
theorem mul_comm (t₁ t₂ : Term) : mul t₁ t₂ = mul t₂ t₁ :=
  congrArg E.val (_root_.mul_comm (E.ofTerm t₁) (E.ofTerm t₂))

@[rocq_alias cryptis.TMulA]
theorem mul_assoc (t₁ t₂ t₃ : Term) : mul t₁ (mul t₂ t₃) = mul (mul t₁ t₂) t₃ :=
  congrArg E.val (_root_.mul_assoc (E.ofTerm t₁) (E.ofTerm t₂) (E.ofTerm t₃)).symm

@[rocq_alias cryptis.TSumC]
theorem add_comm (t₁ t₂ : Term) : add t₁ t₂ = add t₂ t₁ :=
  congrArg E.val (_root_.add_comm (E.ofTerm t₁) (E.ofTerm t₂))

@[rocq_alias cryptis.TSumA]
theorem add_assoc (t₁ t₂ t₃ : Term) : add t₁ (add t₂ t₃) = add (add t₁ t₂) t₃ :=
  congrArg E.val (_root_.add_assoc (E.ofTerm t₁) (E.ofTerm t₂) (E.ofTerm t₃)).symm

@[simp, rocq_alias cryptis.TMul_unit_l]
theorem one_mul (t : Term) : mul one t = t :=
  congrArg E.val (_root_.one_mul (E.ofTerm t))

@[simp, rocq_alias cryptis.TMul_unit_r]
theorem mul_one (t : Term) : mul t one = t :=
  congrArg E.val (_root_.mul_one (E.ofTerm t))

@[simp, rocq_alias cryptis.TSum_zero_l]
theorem zero_add (t : Term) : add zero t = t :=
  congrArg E.val (_root_.zero_add (E.ofTerm t))

@[simp, rocq_alias cryptis.TSum_zero_r]
theorem add_zero (t : Term) : add t zero = t :=
  congrArg E.val (_root_.add_zero (E.ofTerm t))

@[simp, rocq_alias cryptis.TSum_opp_r]
theorem opp_add (t : Term) : add (opp t) t = zero :=
  congrArg E.val (neg_add_cancel (E.ofTerm t))

@[simp, rocq_alias cryptis.TInvK]
theorem inv_inv (t : Term) : inv (inv t) = t :=
  congrArg E.val (_root_.inv_inv (E.ofTerm t))

@[rocq_alias cryptis.TInv_TMul]
theorem inv_mul (t₁ t₂ : Term) : inv (mul t₁ t₂) = mul (inv t₁) (inv t₂) :=
  congrArg E.val (mul_inv (E.ofTerm t₁) (E.ofTerm t₂))

@[rocq_alias cryptis.TGMulC]
theorem gmul_comm (t₁ t₂ : Term) : gmul t₁ t₂ = gmul t₂ t₁ :=
  congrArg G.val (_root_.mul_comm (G.ofTerm t₁) (G.ofTerm t₂))

@[rocq_alias cryptis.TGMulA]
theorem gmul_assoc (t₁ t₂ t₃ : Term) : gmul t₁ (gmul t₂ t₃) = gmul (gmul t₁ t₂) t₃ :=
  congrArg G.val (_root_.mul_assoc (G.ofTerm t₁) (G.ofTerm t₂) (G.ofTerm t₃)).symm

@[simp, rocq_alias cryptis.TGMul_unit_l]
theorem gone_gmul (t : Term) : gmul gone t = t :=
  congrArg G.val (_root_.one_mul (G.ofTerm t))

@[simp, rocq_alias cryptis.TGMul_unit_r]
theorem gmul_gone (t : Term) : gmul t gone = t :=
  congrArg G.val (_root_.mul_one (G.ofTerm t))

@[simp, rocq_alias cryptis.TGInvK]
theorem ginv_ginv (t : Term) : ginv (ginv t) = t :=
  congrArg G.val (_root_.inv_inv (G.ofTerm t))

@[simp, rocq_alias cryptis.TExp_one]
theorem exp_one (g : Term) : exp g one = g :=
  congrArg (fun x : Additive G => (Additive.toMul x).val)
    (_root_.one_smul E (Additive.ofMul (G.ofTerm g)))

@[simp, rocq_alias cryptis.TExp_zero]
theorem exp_zero (g : Term) : exp g zero = gone :=
  congrArg (fun x : Additive G => (Additive.toMul x).val)
    (_root_.zero_smul E (Additive.ofMul (G.ofTerm g)))

@[simp, rocq_alias cryptis.TExp_gone]
theorem exp_gone (e : Term) : exp gone e = gone :=
  congrArg (fun x : Additive G => (Additive.toMul x).val)
    (_root_.smul_zero (E.ofTerm e) : E.ofTerm e • (0 : Additive G) = 0)

@[rocq_alias cryptis.TExp_TExp]
theorem exp_exp (g a b : Term) : exp (exp g a) b = exp g (mul a b) := by
  apply preVec_injective
  ext k
  simp only [preVec_exp, preFrac_mul]
  change b.preFrac * (a.preFrac * g.preVec k) = (a.preFrac * b.preFrac) * g.preVec k
  ring

@[rocq_alias cryptis.TExp_TGMul]
theorem exp_gmul (u v x : Term) : exp (gmul u v) x = gmul (exp u x) (exp v x) := by
  apply preVec_injective
  simp only [preVec_exp, preVec_gmul]
  exact _root_.smul_add x.preFrac u.preVec v.preVec

@[rocq_alias cryptis.TGMul_TExp]
theorem gmul_exp (g a b : Term) : gmul (exp g a) (exp g b) = exp g (add a b) := by
  apply preVec_injective
  simp only [preVec_exp, preVec_gmul, preFrac_add]
  exact (_root_.add_smul a.preFrac b.preFrac g.preVec).symm

@[rocq_alias cryptis.TExpC]
theorem exp_comm (g a b : Term) : exp (exp g a) b = exp (exp g b) a := by
  rw [exp_exp, exp_exp, mul_comm]

theorem atom_preFrac_ne_zero {t : Term} (hm : isMod t = false) : t.preFrac ≠ 0 := by
  rw [preFrac, PreTerm.toFrac_of_not_isMod hm]
  exact Frac.var_ne_zero _

theorem unfold_strictMono : StrictMono Term.unfold := by
  intro a b hab
  exact hab

theorem map_unfold_toFrac (t : Term) : Frac.map unfold t.toFrac = t.preFrac := by
  have hwf := PreTerm.wfFrac_toFrac t.wf_unfold
  have hren (p : Poly PreTerm) (hp : ∀ x ∈ p.vars, x.wf) :
      MvPolynomial.rename unfold (MvPolynomial.rename fold p) = p := by
    rw [MvPolynomial.rename_rename]
    conv_lhs => rw [p.as_sum]
    conv_rhs => rw [p.as_sum]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.rename_monomial]
    congr 2
    have he_vars : ∀ x ∈ e.support, (fold x).unfold = x := by
      intro x hx
      rw [unfold_fold, PreTerm.normalize_wf (hp x (by rw [MvPolynomial.mem_vars_iff_mem_support]; exact ⟨e, he, hx⟩))]
    calc Finsupp.mapDomain (unfold ∘ fold) e
        = e.sum fun x k => Finsupp.single (fold x).unfold k := rfl
      _ = e.sum fun x k => Finsupp.single x k := Finsupp.sum_congr fun x hx => by rw [he_vars x hx]
      _ = e := Finsupp.sum_single e
  have hden : MvPolynomial.rename fold (Frac.den t.preFrac) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.rename unfold) h0
    rw [hren _ fun x hx => (hwf x (Finset.mem_union_right _ hx)).1, _root_.map_zero] at this
    exact Frac.den_ne_zero _ this
  rw [toFrac]
  change Frac.map unfold (Frac.ofPoly (MvPolynomial.rename fold (Frac.num t.preFrac)) /
      Frac.ofPoly (MvPolynomial.rename fold (Frac.den t.preFrac))) = t.preFrac
  rw [Frac.map_div_ofPoly unfold_injective hden,
    hren _ fun x hx => (hwf x (Finset.mem_union_left _ hx)).1,
    hren _ fun x hx => (hwf x (Finset.mem_union_right _ hx)).1]
  exact (Frac.eq_num_div_den _).symm

theorem toFrac_injective : Function.Injective toFrac := fun t₁ t₂ h =>
  preFrac_injective (by rw [← map_unfold_toFrac, ← map_unfold_toFrac, h])

@[simp]
theorem toFrac_zero : toFrac zero = 0 := by
  change Frac.map fold zero.preFrac = 0
  rw [preFrac_zero, Frac.map_zero]

@[simp]
theorem toFrac_one : toFrac one = 1 := by
  change Frac.map fold one.preFrac = 1
  rw [preFrac_one, Frac.map_one]

theorem toFrac_eq_zero_iff {t : Term} : toFrac t = 0 ↔ t.preFrac = 0 := by
  rw [← map_unfold_toFrac t]
  exact (Frac.map_eq_zero_iff unfold_injective).symm

theorem mem_atoms_iff {x t : Term} : x ∈ t.atoms ↔ x ∈ Frac.vars t.toFrac := by
  have h := Frac.vars_map fold_unfold unfold_strictMono t.toFrac
  rw [map_unfold_toFrac] at h
  simp only [atoms, h, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [fold_unfold]
  · intro hx
    exact ⟨x.unfold, ⟨x, hx, rfl⟩, fold_unfold x⟩

theorem atoms_of_not_isMod {t : Term} (hm : isMod t = false) : t.atoms = {t} := by
  simp only [atoms, preFrac, PreTerm.toFrac_of_not_isMod hm, Frac.vars_var, Finset.image_singleton,
    fold_unfold]

theorem not_isMod_of_mem_atoms {x t : Term} (hx : x ∈ t.atoms) : isMod x = false := by
  simp only [atoms, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have ⟨hw, hnm⟩ := PreTerm.wfFrac_toFrac t.wf_unfold y hy
  rw [isMod, unfold_fold, PreTerm.normalize_wf hw]
  exact hnm

theorem not_isDh_of_log_ne_zero {k t : Term} (h : toFrac (log k t) ≠ 0) : isDh k = false := by
  have hpre : t.preVec k.unfold ≠ 0 := by
    rw [← preFrac_log]
    exact toFrac_eq_zero_iff.not.mp h
  exact ((PreTerm.wfDh_toVec t.wf_unfold).1 k.unfold hpre).2

theorem toFrac_log_of_not_isDh {k t : Term} (hd : isDh t = false) :
    toFrac (log k t) = if k = t then 1 else 0 := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_log, preVec, PreTerm.toVec_of_not_isDh hd]
  simp only [Vec.basis, Finsupp.single_apply]
  by_cases hkt : k = t
  · subst hkt; simp
  · simp [hkt, unfold_inj, Ne.symm hkt]

theorem ofFrac_toFrac (t : Term) : ofFrac t.toFrac = t := by
  apply unfold_injective
  rw [ofFrac, map_unfold_toFrac, unfold_fold, PreTerm.ofFrac_toFrac t.wf_unfold,
    PreTerm.normalize_wf t.wf_unfold]

theorem toFrac_ofFrac {r : Frac Term} (h : Frac.AllVars (fun x => isMod x = false) r) :
    toFrac (ofFrac r) = r := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac, ofFrac, unfold_fold]
  have hwf : PreTerm.wfFrac (Frac.map unfold r) := by
    intro y hy
    rw [Frac.vars_map fold_unfold unfold_strictMono] at hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x.wf_unfold, h x hx⟩
  rw [PreTerm.normalize_wf (PreTerm.wf_ofFrac hwf), PreTerm.toFrac_ofFrac hwf]

end Term
end Cryptis
