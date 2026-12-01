module

public import Cryptis.Core.PreTerm.WithStdpp
public import Cryptis.Lib.Vec

/-! Pre-term normalization.

A pre-term is read as an exponent (`toFrac : PreTerm → Frac PreTerm`, a rational function over
atoms) or as a Diffie–Hellman group element (`toVec : PreTerm → Vec PreTerm PreTerm`, a finitely
supported map from bases to logarithms). `ofFrac` and `ofVec` write canonical values back as
pre-terms via `Frac.eval` and `Vec.eval`, and `normalize` evaluates each algebraic operation on
the readings of its normalized arguments and writes the result back.

Normal forms are the pre-terms fixed by `normalize` (`wf t := normalize t = t`). We establish the
round-trip properties `toFrac_ofFrac`, `toVec_ofVec`, `ofFrac_toFrac`, `ofVec_toVec`, and
idempotence `normalize_idem : normalize (normalize t) = normalize t`. -/

@[expose] public section

namespace Cryptis
namespace PreTerm

/-- Whether the head of `t` is an exponent (field) operation. -/
@[rocq_alias cryptis.PreTerm.is_mod]
def isMod : PreTerm → Bool
  | .op0 .zero | .op0 .one | .op1 .opp _ | .op1 .inv _
  | .op2 .add _ _ | .op2 .mul _ _ => true
  | _ => false

/-- Whether the head of `t` is a Diffie–Hellman (group/exponentiation) operation. -/
@[rocq_alias cryptis.PreTerm.is_dh]
def isDh : PreTerm → Bool
  | .op0 .gone | .op1 .ginv _ | .op2 .gmul _ _ | .op2 .exp _ _ => true
  | _ => false

/-- Whether the head of `t` is a non-free (algebraic) operation. -/
@[rocq_alias cryptis.PreTerm.is_non_free]
def isNonFree (t : PreTerm) : Bool :=
  isMod t || isDh t

theorem isDh_eq_false_of_isMod {t : PreTerm} (h : isMod t = true) : isDh t = false := by
  cases t with
  | op0 o => cases o <;> simp_all [isMod, isDh]
  | op1 o _ => cases o <;> simp_all [isMod, isDh]
  | op2 o _ _ => cases o <;> simp_all [isMod, isDh]

theorem isMod_eq_false_of_isDh {t : PreTerm} (h : isDh t = true) : isMod t = false := by
  cases t with
  | op0 o => cases o <;> simp_all [isMod, isDh]
  | op1 o _ => cases o <;> simp_all [isMod, isDh]
  | op2 o _ _ => cases o <;> simp_all [isMod, isDh]

/-! ### Readings -/

/-- Read a pre-term as a rational function over atoms. -/
@[rocq_alias cryptis.PreTerm.to_frac]
noncomputable def toFrac : PreTerm → Frac PreTerm
  | .op0 .zero => 0
  | .op0 .one => 1
  | .op1 .opp t => -toFrac t
  | .op1 .inv t => (toFrac t)⁻¹
  | .op2 .add t₁ t₂ => toFrac t₁ + toFrac t₂
  | .op2 .mul t₁ t₂ => toFrac t₁ * toFrac t₂
  | t => Frac.var t

/-- Read a pre-term as a Diffie–Hellman vector over bases. -/
@[rocq_alias cryptis.PreTerm.to_vec]
noncomputable def toVec : PreTerm → Vec PreTerm PreTerm
  | .op0 .gone => 0
  | .op1 .ginv t => -toVec t
  | .op2 .gmul t₁ t₂ => toVec t₁ + toVec t₂
  | .op2 .exp t₁ t₂ => SMul.smul (toFrac t₂) (toVec t₁)
  | t => Vec.basis t

theorem toFrac_of_not_isMod {t : PreTerm} (h : isMod t = false) : toFrac t = Frac.var t := by
  cases t with
  | op0 o => cases o <;> simp_all [isMod, toFrac]
  | op1 o _ => cases o <;> simp_all [isMod, toFrac]
  | op2 o _ _ => cases o <;> simp_all [isMod, toFrac]

theorem toVec_of_not_isDh {t : PreTerm} (h : isDh t = false) : toVec t = Vec.basis t := by
  cases t with
  | op0 o => cases o <;> simp_all [isDh, toVec]
  | op1 o _ => cases o <;> simp_all [isDh, toVec]
  | op2 o _ _ => cases o <;> simp_all [isDh, toVec]

/-! ### Writing values back -/

/-- Write a polynomial back as a pre-term. -/
@[rocq_alias cryptis.PreTerm.encode_poly]
noncomputable def encodePoly (p : Poly PreTerm) : PreTerm :=
  Poly.eval (.op2 .add) (.op0 .zero) (.op1 .opp) (.op2 .mul) (.op0 .one) id p

/-- Write a rational function back as a pre-term. -/
@[rocq_alias cryptis.PreTerm.of_frac]
noncomputable def ofFrac (r : Frac PreTerm) : PreTerm :=
  Frac.eval (.op2 .add) (.op0 .zero) (.op1 .opp) (.op2 .mul) (.op0 .one) (.op1 .inv) id r

/-- Write a Diffie–Hellman vector back as a pre-term. -/
@[rocq_alias cryptis.PreTerm.of_vec]
noncomputable def ofVec (m : Vec PreTerm PreTerm) : PreTerm :=
  Vec.eval (.op2 .gmul) (.op0 .gone) (fun r b => .op2 .exp b (ofFrac r)) id m

@[simp, rocq_alias cryptis.PreTerm.of_frac_var]
theorem ofFrac_var (a : PreTerm) : ofFrac (Frac.var a) = a :=
  Frac.eval_var _ _ _ _ _ _ id a

@[simp]
theorem ofFrac_zero : ofFrac 0 = .op0 .zero := Frac.eval_zero _ _ _ _ _ _ id

@[simp]
theorem ofFrac_one : ofFrac 1 = .op0 .one := Frac.eval_one _ _ _ _ _ _ id

@[simp, rocq_alias cryptis.PreTerm.of_vec_single]
theorem ofVec_basis (k : PreTerm) : ofVec (Vec.basis k) = k :=
  Vec.eval_basis _ _ _ id k

@[simp]
theorem ofVec_zero : ofVec 0 = .op0 .gone := Vec.eval_zero _ _ _ id

/-! ### Smart constructors and normalization -/

@[rocq_alias cryptis.PreTerm.opp] noncomputable def opp (t : PreTerm) : PreTerm := ofFrac (-toFrac t)
@[rocq_alias cryptis.PreTerm.inv] noncomputable def inv (t : PreTerm) : PreTerm := ofFrac (toFrac t)⁻¹
@[rocq_alias cryptis.PreTerm.add] noncomputable def add (t₁ t₂ : PreTerm) : PreTerm :=
  ofFrac (toFrac t₁ + toFrac t₂)
@[rocq_alias cryptis.PreTerm.mul] noncomputable def mul (t₁ t₂ : PreTerm) : PreTerm :=
  ofFrac (toFrac t₁ * toFrac t₂)
@[rocq_alias cryptis.PreTerm.ginv] noncomputable def ginv (t : PreTerm) : PreTerm := ofVec (-toVec t)
@[rocq_alias cryptis.PreTerm.gmul] noncomputable def gmul (t₁ t₂ : PreTerm) : PreTerm :=
  ofVec (toVec t₁ + toVec t₂)
@[rocq_alias cryptis.PreTerm.exp] noncomputable def exp (t₁ t₂ : PreTerm) : PreTerm :=
  ofVec (SMul.smul (toFrac t₂) (toVec t₁))
@[rocq_alias cryptis.PreTerm.log] noncomputable def log (k t : PreTerm) : PreTerm :=
  ofFrac (toVec t k)

/-- Normalize a pre-term by evaluating algebraic operations in `Frac` and `Vec`. -/
@[rocq_alias cryptis.PreTerm.normalize]
noncomputable def normalize : PreTerm → PreTerm
  | .op0 .zero => ofFrac 0
  | .op0 .one => ofFrac 1
  | .op0 .gone => ofVec 0
  | .op0 o => .op0 o
  | .op1 .opp t => opp (normalize t)
  | .op1 .inv t => inv (normalize t)
  | .op1 .ginv t => ginv (normalize t)
  | .op1 o t => .op1 o (normalize t)
  | .op2 .add t₁ t₂ => add (normalize t₁) (normalize t₂)
  | .op2 .mul t₁ t₂ => mul (normalize t₁) (normalize t₂)
  | .op2 .gmul t₁ t₂ => gmul (normalize t₁) (normalize t₂)
  | .op2 .exp t₁ t₂ => exp (normalize t₁) (normalize t₂)
  | .op2 o t₁ t₂ => .op2 o (normalize t₁) (normalize t₂)

/-! ### Round trips -/

theorem toFrac_ofFrac_atoms {r : Frac PreTerm} (h : ∀ x ∈ Frac.vars r, isMod x = false) :
    toFrac (ofFrac r) = r := by
  unfold ofFrac
  rw [Frac.eval_hom toFrac _ _ _ _ _ _ HAdd.hAdd Neg.neg HMul.hMul Inv.inv id Frac.var r
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun x hx => toFrac_of_not_isMod (h x hx))]
  exact Frac.eval_var_id r

theorem toVec_ofVec_atoms {m : Vec PreTerm PreTerm}
    (hk : ∀ k, m k ≠ 0 → isDh k = false)
    (hv : ∀ k, ∀ x ∈ Frac.vars (m k), isMod x = false) :
    toVec (ofVec m) = m := by
  unfold ofVec
  rw [Vec.eval_hom toVec _ _ _ HAdd.hAdd SMul.smul id Vec.basis m
    (fun _ _ => rfl)
    (fun k r hkr => by
      obtain ⟨rfl, hr⟩ := FFun.mem_toSortedList.mp hkr
      exact toVec_of_not_isDh (hk k hr))
    (fun k r hkr => by
      obtain ⟨rfl, hr⟩ := FFun.mem_toSortedList.mp hkr
      show SMul.smul (toFrac (ofFrac (m k))) (toVec k) = SMul.smul (m k) (Vec.basis k)
      rw [toFrac_ofFrac_atoms (hv k), toVec_of_not_isDh (hk k hr)])]
  exact Vec.eval_basis_id m

/-! ### Well-formed (normal) pre-terms -/

/-- A pre-term is well-formed when `normalize` fixes it. -/
@[rocq_alias cryptis.PreTerm.wf]
def wf (t : PreTerm) : Prop := normalize t = t

/-- A well-formed atom (not headed by an exponent operation). -/
@[rocq_alias cryptis.PreTerm.wf_atom]
def wfAtom (t : PreTerm) : Prop := wf t ∧ isMod t = false

/-- A well-formed base (not headed by a Diffie–Hellman operation). -/
@[rocq_alias cryptis.PreTerm.wf_base]
def wfBase (t : PreTerm) : Prop := wf t ∧ isDh t = false

/-- A fraction whose variables are all well-formed atoms. -/
@[rocq_alias cryptis.PreTerm.wf_frac]
abbrev wfFrac (r : Frac PreTerm) : Prop := Frac.AllVars wfAtom r

/-- A Diffie–Hellman vector whose bases are well-formed bases and coordinates are well-formed
fractions. -/
@[rocq_alias cryptis.PreTerm.wf_dh]
def wfDh (m : Vec PreTerm PreTerm) : Prop :=
  (∀ k, m k ≠ 0 → wfBase k) ∧ (∀ k, wfFrac (m k))

@[rocq_alias cryptis.PreTerm.normalize_wf]
theorem normalize_wf {t : PreTerm} (h : wf t) : normalize t = t := h

theorem toFrac_ofFrac {r : Frac PreTerm} (h : wfFrac r) : toFrac (ofFrac r) = r :=
  toFrac_ofFrac_atoms fun x hx => (h x hx).2

theorem toVec_ofVec {m : Vec PreTerm PreTerm} (h : wfDh m) : toVec (ofVec m) = m :=
  toVec_ofVec_atoms (fun k hk => (h.1 k hk).2) (fun k x hx => (h.2 k x hx).2)

theorem wf_ofFrac {r : Frac PreTerm} (h : wfFrac r) : wf (ofFrac r) := by
  have hmain : normalize (ofFrac r) = ofFrac (toFrac (ofFrac r)) ∧
      wfFrac (toFrac (ofFrac r)) := by
    refine Frac.eval_ind (P := fun s => normalize s = ofFrac (toFrac s) ∧ wfFrac (toFrac s))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨rfl, Frac.allVars_zero _⟩
    · exact ⟨rfl, Frac.allVars_one _⟩
    · intro x hx
      obtain ⟨hnx, hmx⟩ := h x hx
      rw [id_eq, toFrac_of_not_isMod hmx, ofFrac_var]
      exact ⟨hnx, Frac.allVars_var.mpr ⟨hnx, hmx⟩⟩
    · intro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
      refine ⟨?_, Frac.allVars_add hfa hfb⟩
      simp only [normalize, add, ha, hb, toFrac_ofFrac hfa, toFrac_ofFrac hfb]
      rfl
    · intro a ⟨ha, hfa⟩
      refine ⟨?_, Frac.allVars_neg hfa⟩
      simp only [normalize, opp, ha, toFrac_ofFrac hfa]
      rfl
    · intro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
      refine ⟨?_, Frac.allVars_mul hfa hfb⟩
      simp only [normalize, mul, ha, hb, toFrac_ofFrac hfa, toFrac_ofFrac hfb]
      rfl
    · intro a ⟨ha, hfa⟩
      refine ⟨?_, Frac.allVars_inv hfa⟩
      simp only [normalize, inv, ha, toFrac_ofFrac hfa]
      rfl
  rw [wf, hmain.1, toFrac_ofFrac h]

theorem wfDh_zero : wfDh (0 : Vec PreTerm PreTerm) :=
  ⟨fun _ hk => absurd rfl hk, fun _ => Frac.allVars_zero _⟩

theorem wfDh_basis {k : PreTerm} (hk : wfBase k) : wfDh (Vec.basis k) := by
  classical
  refine ⟨fun j hj => ?_, fun j => ?_⟩
  · simp only [Vec.basis, Finsupp.single_apply] at hj
    split_ifs at hj with hkj
    · subst hkj; exact hk
    · exact absurd rfl hj
  · simp only [Vec.basis, Finsupp.single_apply]
    split_ifs
    · exact Frac.allVars_one _
    · exact Frac.allVars_zero _

theorem wfDh_neg {m : Vec PreTerm PreTerm} (hm : wfDh m) : wfDh (-m) :=
  ⟨fun k hk => hm.1 k (by simpa using hk), fun k => by simpa using Frac.allVars_neg (hm.2 k)⟩

theorem wfDh_add {m₁ m₂ : Vec PreTerm PreTerm} (h₁ : wfDh m₁) (h₂ : wfDh m₂) : wfDh (m₁ + m₂) := by
  refine ⟨fun k hk => ?_, fun k => Frac.allVars_add (h₁.2 k) (h₂.2 k)⟩
  by_cases h1 : m₁ k = 0
  · exact h₂.1 k (by simpa [h1] using hk)
  · exact h₁.1 k h1

theorem wfDh_smul {r : Frac PreTerm} {m : Vec PreTerm PreTerm} (hr : wfFrac r) (hm : wfDh m) :
    wfDh (SMul.smul r m) := by
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · exact hm.1 k fun h0 => hk (by
      show (r • m) k = 0
      rw [Finsupp.smul_apply, smul_eq_mul, h0, mul_zero])
  · show wfFrac ((r • m) k)
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact Frac.allVars_mul hr (hm.2 k)

theorem wf_ofVec {m : Vec PreTerm PreTerm} (h : wfDh m) : wf (ofVec m) := by
  have hmain : normalize (ofVec m) = ofVec (toVec (ofVec m)) ∧
      wfDh (toVec (ofVec m)) := by
    refine Vec.eval_ind (P := fun s => normalize s = ofVec (toVec s) ∧ wfDh (toVec s))
      ?_ ?_ ?_ ?_
    · exact ⟨rfl, wfDh_zero⟩
    · intro k r hkr
      obtain ⟨rfl, hr⟩ := FFun.mem_toSortedList.mp hkr
      have hk := h.1 k hr
      rw [id_eq, toVec_of_not_isDh hk.2, ofVec_basis]
      exact ⟨hk.1, wfDh_basis hk⟩
    · intro k r hkr
      obtain ⟨rfl, hr⟩ := FFun.mem_toSortedList.mp hkr
      have hk := h.1 k hr
      have hfk := h.2 k
      have hnorm : normalize (.op2 .exp k (ofFrac (m k))) =
          ofVec (SMul.smul (toFrac (ofFrac (m k))) (toVec k)) := by
        simp only [normalize, exp, normalize_wf hk.1, normalize_wf (wf_ofFrac hfk)]
      refine ⟨hnorm, ?_⟩
      show wfDh (SMul.smul (toFrac (ofFrac (m k))) (toVec k))
      rw [toFrac_ofFrac hfk, toVec_of_not_isDh hk.2]
      exact wfDh_smul hfk (wfDh_basis hk)
    · intro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
      refine ⟨?_, wfDh_add hda hdb⟩
      simp only [normalize, gmul, ha, hb, toVec_ofVec hda, toVec_ofVec hdb]
      rfl
  rw [wf, hmain.1, toVec_ofVec h]

theorem ofFrac_isDh {r : Frac PreTerm} (hd : isDh (ofFrac r) = true) :
    ∃ x ∈ Frac.vars r, ofFrac r = x := by
  have h : isDh (ofFrac r) = true → ∃ x ∈ Frac.vars r, ofFrac r = x := by
    refine Frac.eval_ind (P := fun s => isDh s = true → ∃ x ∈ Frac.vars r, s = x)
      (fun h => by simp [isDh] at h)
      (fun h => by simp [isDh] at h)
      (fun x hx _ => ⟨x, hx, rfl⟩)
      (fun _ _ _ _ h => by simp [isDh] at h)
      (fun _ _ h => by simp [isDh] at h)
      (fun _ _ _ _ h => by simp [isDh] at h)
      (fun _ _ h => by simp [isDh] at h)
  exact h hd

theorem ofVec_isMod {m : Vec PreTerm PreTerm} (hm : isMod (ofVec m) = true) :
    ∃ k, m k ≠ 0 ∧ ofVec m = k := by
  have h : isMod (ofVec m) = true → ∃ k, m k ≠ 0 ∧ ofVec m = k := by
    refine Vec.eval_ind (P := fun s => isMod s = true → ∃ k, m k ≠ 0 ∧ s = k)
      (fun h => by simp [isMod] at h)
      (fun k r hkr _ => ⟨k, (FFun.mem_toSortedList.mp hkr).1 ▸ (FFun.mem_toSortedList.mp hkr).2, rfl⟩)
      (fun _ _ _ h => by simp [isMod] at h)
      (fun _ _ _ _ h => by simp [isMod] at h)
  exact h hm

/-- Inductive characterization of normal forms: free nodes over normal forms, and canonical
write-backs of fractions and vectors over normal atoms/bases. -/
private inductive Canon : PreTerm → Prop where
  | free0 (o : TermOp0) : isMod (.op0 o) = false → isDh (.op0 o) = false → Canon (.op0 o)
  | free1 (o : TermOp1) (t : PreTerm) :
      isMod (.op1 o t) = false → isDh (.op1 o t) = false → Canon t → Canon (.op1 o t)
  | free2 (o : TermOp2) (t₁ t₂ : PreTerm) :
      isMod (.op2 o t₁ t₂) = false → isDh (.op2 o t₁ t₂) = false →
      Canon t₁ → Canon t₂ → Canon (.op2 o t₁ t₂)
  | frac (r : Frac PreTerm) :
      (∀ x ∈ Frac.vars r, Canon x) →
      (∀ x ∈ Frac.vars r, isMod x = false) →
      Canon (ofFrac r)
  | dh (m : Vec PreTerm PreTerm) :
      (∀ k, m k ≠ 0 → Canon k) →
      (∀ k, m k ≠ 0 → isDh k = false) →
      (∀ k, ∀ x ∈ Frac.vars (m k), Canon x) →
      (∀ k, ∀ x ∈ Frac.vars (m k), isMod x = false) →
      Canon (ofVec m)

private theorem wf_of_canon {t : PreTerm} (h : Canon t) : wf t := by
  induction h with
  | free0 o hm hd =>
    cases o <;> simp_all [wf, normalize, isMod, isDh]
  | free1 o t hm hd _ ih =>
    cases o <;> simp_all [wf, normalize, isMod, isDh]
  | free2 o t₁ t₂ hm hd _ _ ih₁ ih₂ =>
    cases o <;> simp_all [wf, normalize, isMod, isDh]
  | frac r _ hm ih =>
    exact wf_ofFrac fun x hx => ⟨ih x hx, hm x hx⟩
  | dh m _ hkd _ hvm ihk ihv =>
    exact wf_ofVec ⟨fun k hne => ⟨ihk k hne, hkd k hne⟩,
      fun k x hx => ⟨ihv k x hx, hvm k x hx⟩⟩

private theorem canon_readings {t : PreTerm} (h : Canon t) :
    Frac.AllVars (fun x => Canon x ∧ isMod x = false) (toFrac t) ∧
    (∀ k, toVec t k ≠ 0 → Canon k ∧ isDh k = false) ∧
    (∀ k, Frac.AllVars (fun x => Canon x ∧ isMod x = false) (toVec t k)) := by
  induction h with
  | free0 o hm hd =>
    have hc : Canon (.op0 o) := .free0 o hm hd
    rw [toFrac_of_not_isMod hm, toVec_of_not_isDh hd]
    refine ⟨Frac.allVars_var.mpr ⟨hc, hm⟩, fun k hk => ?_, fun k => ?_⟩
    · simp only [Vec.basis, Finsupp.single_apply] at hk
      split_ifs at hk with h0
      · subst h0; exact ⟨hc, hd⟩
      · exact absurd rfl hk
    · simp only [Vec.basis, Finsupp.single_apply]
      split_ifs
      · exact Frac.allVars_one _
      · exact Frac.allVars_zero _
  | free1 o t hm hd ht _ =>
    have hc : Canon (.op1 o t) := .free1 o t hm hd ht
    rw [toFrac_of_not_isMod hm, toVec_of_not_isDh hd]
    refine ⟨Frac.allVars_var.mpr ⟨hc, hm⟩, fun k hk => ?_, fun k => ?_⟩
    · simp only [Vec.basis, Finsupp.single_apply] at hk
      split_ifs at hk with h0
      · subst h0; exact ⟨hc, hd⟩
      · exact absurd rfl hk
    · simp only [Vec.basis, Finsupp.single_apply]
      split_ifs
      · exact Frac.allVars_one _
      · exact Frac.allVars_zero _
  | free2 o t₁ t₂ hm hd ht₁ ht₂ _ _ =>
    have hc : Canon (.op2 o t₁ t₂) := .free2 o t₁ t₂ hm hd ht₁ ht₂
    rw [toFrac_of_not_isMod hm, toVec_of_not_isDh hd]
    refine ⟨Frac.allVars_var.mpr ⟨hc, hm⟩, fun k hk => ?_, fun k => ?_⟩
    · simp only [Vec.basis, Finsupp.single_apply] at hk
      split_ifs at hk with h0
      · subst h0; exact ⟨hc, hd⟩
      · exact absurd rfl hk
    · simp only [Vec.basis, Finsupp.single_apply]
      split_ifs
      · exact Frac.allVars_one _
      · exact Frac.allVars_zero _
  | frac r hc hm ih =>
    have htf : toFrac (ofFrac r) = r := toFrac_ofFrac_atoms hm
    refine ⟨by rw [htf]; exact fun x hx => ⟨hc x hx, hm x hx⟩, ?_⟩
    by_cases hd : isDh (ofFrac r) = true
    · obtain ⟨a, ha, heq⟩ := ofFrac_isDh hd
      rw [heq]
      exact (ih a ha).2
    · have hnd : isDh (ofFrac r) = false := by simpa using hd
      rw [toVec_of_not_isDh hnd]
      refine ⟨fun k hk => ?_, fun k => ?_⟩
      · simp only [Vec.basis, Finsupp.single_apply] at hk
        split_ifs at hk with h0
        · subst h0; exact ⟨.frac r hc hm, hnd⟩
        · exact absurd rfl hk
      · simp only [Vec.basis, Finsupp.single_apply]
        split_ifs
        · exact Frac.allVars_one _
        · exact Frac.allVars_zero _
  | dh m hkc hkd hvc hvm ihk _ =>
    have htv : toVec (ofVec m) = m := toVec_ofVec_atoms hkd hvm
    refine ⟨?_, by rw [htv]; exact fun k hne => ⟨hkc k hne, hkd k hne⟩,
      by rw [htv]; exact fun k x hx => ⟨hvc k x hx, hvm k x hx⟩⟩
    by_cases hm : isMod (ofVec m) = true
    · obtain ⟨k, hne, heq⟩ := ofVec_isMod hm
      rw [heq]
      exact (ihk k hne).1
    · have hnm : isMod (ofVec m) = false := by simpa using hm
      rw [toFrac_of_not_isMod hnm]
      exact Frac.allVars_var.mpr ⟨.dh m hkc hkd hvc hvm, hnm⟩

private theorem canon_normalize (t : PreTerm) : Canon (normalize t) := by
  induction t with
  | op0 o =>
    cases o
    · exact .free0 (.int _) rfl rfl
    · exact .free0 (.nonce _) rfl rfl
    · exact .frac 0 (fun _ h => by simp at h) (fun _ h => by simp at h)
    · exact .frac 1 (fun _ h => by simp at h) (fun _ h => by simp at h)
    · exact .dh 0 (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
        (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)
  | op1 o t ih =>
    have ⟨hf, hdk, hdv⟩ := canon_readings ih
    cases o
    · exact .free1 (.key _) _ rfl rfl ih
    · exact .free1 .hash _ rfl rfl ih
    · exact .frac _ (fun x hx => (Frac.allVars_neg hf x hx).1)
        (fun x hx => (Frac.allVars_neg hf x hx).2)
    · exact .frac _ (fun x hx => (Frac.allVars_inv hf x hx).1)
        (fun x hx => (Frac.allVars_inv hf x hx).2)
    · exact .dh _ (fun k hk => (hdk k (by simpa using hk)).1)
        (fun k hk => (hdk k (by simpa using hk)).2)
        (fun k x hx => (Frac.allVars_neg (hdv k) x (by simpa using hx)).1)
        (fun k x hx => (Frac.allVars_neg (hdv k) x (by simpa using hx)).2)
  | op2 o t₁ t₂ ih₁ ih₂ =>
    have ⟨hf₁, hdk₁, hdv₁⟩ := canon_readings ih₁
    have ⟨hf₂, hdk₂, hdv₂⟩ := canon_readings ih₂
    cases o
    · exact .free2 .pair _ _ rfl rfl ih₁ ih₂
    · exact .free2 .sealed _ _ rfl rfl ih₁ ih₂
    · exact .frac _ (fun x hx => (Frac.allVars_add hf₁ hf₂ x hx).1)
        (fun x hx => (Frac.allVars_add hf₁ hf₂ x hx).2)
    · exact .frac _ (fun x hx => (Frac.allVars_mul hf₁ hf₂ x hx).1)
        (fun x hx => (Frac.allVars_mul hf₁ hf₂ x hx).2)
    · refine .dh _ (fun k hk => ?_) (fun k hk => ?_)
        (fun k x hx => (Frac.allVars_add (hdv₁ k) (hdv₂ k) x hx).1)
        (fun k x hx => (Frac.allVars_add (hdv₁ k) (hdv₂ k) x hx).2)
      · by_cases h1 : toVec (normalize t₁) k = 0
        · exact (hdk₂ k (by simpa [h1] using hk)).1
        · exact (hdk₁ k h1).1
      · by_cases h1 : toVec (normalize t₁) k = 0
        · exact (hdk₂ k (by simpa [h1] using hk)).2
        · exact (hdk₁ k h1).2
    · refine .dh _
        (fun k hk => (hdk₁ k fun h0 => hk <| by
          rw [show (SMul.smul (toFrac (normalize t₂)) (toVec (normalize t₁))) k =
            toFrac (normalize t₂) * toVec (normalize t₁) k from Finsupp.smul_apply _ _ k,
            h0, mul_zero]).1)
        (fun k hk => (hdk₁ k fun h0 => hk <| by
          rw [show (SMul.smul (toFrac (normalize t₂)) (toVec (normalize t₁))) k =
            toFrac (normalize t₂) * toVec (normalize t₁) k from Finsupp.smul_apply _ _ k,
            h0, mul_zero]).2)
        (fun k x hx => by
          have hx' : x ∈ Frac.vars (toFrac (normalize t₂) * toVec (normalize t₁) k) := by
            rwa [show (SMul.smul (toFrac (normalize t₂)) (toVec (normalize t₁))) k =
              toFrac (normalize t₂) * toVec (normalize t₁) k from Finsupp.smul_apply _ _ k] at hx
          exact (Frac.allVars_mul hf₂ (hdv₁ k) x hx').1)
        (fun k x hx => by
          have hx' : x ∈ Frac.vars (toFrac (normalize t₂) * toVec (normalize t₁) k) := by
            rwa [show (SMul.smul (toFrac (normalize t₂)) (toVec (normalize t₁))) k =
              toFrac (normalize t₂) * toVec (normalize t₁) k from Finsupp.smul_apply _ _ k] at hx
          exact (Frac.allVars_mul hf₂ (hdv₁ k) x hx').2)

/-- Every normalized pre-term is well-formed (fixed by `normalize`). -/
@[rocq_alias cryptis.PreTerm.wf_normalize]
theorem wf_normalize (t : PreTerm) : wf (normalize t) :=
  wf_of_canon (canon_normalize t)

@[simp, rocq_alias cryptis.PreTerm.normalize_idem]
theorem normalize_idem (t : PreTerm) : normalize (normalize t) = normalize t :=
  wf_normalize t

private theorem wf_iff_canon {t : PreTerm} : wf t ↔ Canon t :=
  ⟨fun h => h ▸ canon_normalize t, wf_of_canon⟩

theorem wfFrac_toFrac {t : PreTerm} (h : wf t) : wfFrac (toFrac t) := by
  have ⟨hf, _, _⟩ := canon_readings (wf_iff_canon.mp h)
  exact fun x hx => ⟨wf_of_canon (hf x hx).1, (hf x hx).2⟩

theorem wfDh_toVec {t : PreTerm} (h : wf t) : wfDh (toVec t) := by
  have ⟨_, hdk, hdv⟩ := canon_readings (wf_iff_canon.mp h)
  exact ⟨fun k hk => ⟨wf_of_canon (hdk k hk).1, (hdk k hk).2⟩,
    fun k x hx => ⟨wf_of_canon (hdv k x hx).1, (hdv k x hx).2⟩⟩

@[rocq_alias cryptis.PreTerm.of_frac_to_frac]
theorem ofFrac_toFrac {t : PreTerm} (h : wf t) : ofFrac (toFrac t) = t := by
  have hc := wf_iff_canon.mp h
  induction hc with
  | free0 o hm _ | free1 o _ hm _ _ | free2 o _ _ hm _ _ _ =>
    rw [toFrac_of_not_isMod hm, ofFrac_var]
  | frac r _ hm _ =>
    rw [toFrac_ofFrac_atoms hm]
  | dh m hkc _ _ _ ihk _ =>
    by_cases hm : isMod (ofVec m) = true
    · obtain ⟨k, hne, heq⟩ := ofVec_isMod hm
      rw [heq]; exact ihk k hne (wf_of_canon (hkc k hne))
    · rw [toFrac_of_not_isMod (by simpa using hm), ofFrac_var]

@[rocq_alias cryptis.PreTerm.of_vec_to_vec]
theorem ofVec_toVec {t : PreTerm} (h : wf t) : ofVec (toVec t) = t := by
  have hc := wf_iff_canon.mp h
  induction hc with
  | free0 o _ hd | free1 o _ _ hd _ | free2 o _ _ _ hd _ _ =>
    rw [toVec_of_not_isDh hd, ofVec_basis]
  | dh m _ hkd _ hvm _ _ =>
    rw [toVec_ofVec_atoms hkd hvm]
  | frac r hc _ ih =>
    by_cases hd : isDh (ofFrac r) = true
    · obtain ⟨a, ha, heq⟩ := ofFrac_isDh hd
      rw [heq]; exact ih a ha (wf_of_canon (hc a ha))
    · rw [toVec_of_not_isDh (by simpa using hd), ofVec_basis]

@[rocq_alias cryptis.PreTerm.wf_free0]
theorem wf_free0 {o : TermOp0} (hm : isMod (.op0 o) = false) (hd : isDh (.op0 o) = false) :
    wf (.op0 o) :=
  wf_of_canon (.free0 o hm hd)

@[rocq_alias cryptis.PreTerm.wf_free1]
theorem wf_free1 {o : TermOp1} {t : PreTerm} (hm : isMod (.op1 o t) = false)
    (hd : isDh (.op1 o t) = false) (ht : wf t) : wf (.op1 o t) :=
  wf_of_canon (.free1 o t hm hd (wf_iff_canon.mp ht))

@[rocq_alias cryptis.PreTerm.wf_free2]
theorem wf_free2 {o : TermOp2} {t₁ t₂ : PreTerm} (hm : isMod (.op2 o t₁ t₂) = false)
    (hd : isDh (.op2 o t₁ t₂) = false) (h₁ : wf t₁) (h₂ : wf t₂) : wf (.op2 o t₁ t₂) :=
  wf_of_canon (.free2 o t₁ t₂ hm hd (wf_iff_canon.mp h₁) (wf_iff_canon.mp h₂))

@[rocq_alias cryptis.PreTerm.wf_opp]
theorem wf_opp {t : PreTerm} (h : wf t) : wf (opp t) :=
  wf_ofFrac (Frac.allVars_neg (wfFrac_toFrac h))

@[rocq_alias cryptis.PreTerm.wf_inv]
theorem wf_inv {t : PreTerm} (h : wf t) : wf (inv t) :=
  wf_ofFrac (Frac.allVars_inv (wfFrac_toFrac h))

@[rocq_alias cryptis.PreTerm.wf_add]
theorem wf_add {t₁ t₂ : PreTerm} (h₁ : wf t₁) (h₂ : wf t₂) : wf (add t₁ t₂) :=
  wf_ofFrac (Frac.allVars_add (wfFrac_toFrac h₁) (wfFrac_toFrac h₂))

@[rocq_alias cryptis.PreTerm.wf_mul]
theorem wf_mul {t₁ t₂ : PreTerm} (h₁ : wf t₁) (h₂ : wf t₂) : wf (mul t₁ t₂) :=
  wf_ofFrac (Frac.allVars_mul (wfFrac_toFrac h₁) (wfFrac_toFrac h₂))

@[rocq_alias cryptis.PreTerm.wf_ginv]
theorem wf_ginv {t : PreTerm} (h : wf t) : wf (ginv t) :=
  wf_ofVec (wfDh_neg (wfDh_toVec h))

@[rocq_alias cryptis.PreTerm.wf_gmul]
theorem wf_gmul {t₁ t₂ : PreTerm} (h₁ : wf t₁) (h₂ : wf t₂) : wf (gmul t₁ t₂) :=
  wf_ofVec (wfDh_add (wfDh_toVec h₁) (wfDh_toVec h₂))

@[rocq_alias cryptis.PreTerm.wf_exp]
theorem wf_exp {t₁ t₂ : PreTerm} (h₁ : wf t₁) (h₂ : wf t₂) : wf (exp t₁ t₂) :=
  wf_ofVec (wfDh_smul (wfFrac_toFrac h₂) (wfDh_toVec h₁))

@[rocq_alias cryptis.PreTerm.wf_log]
theorem wf_log (k : PreTerm) {t : PreTerm} (h : wf t) : wf (log k t) :=
  wf_ofFrac ((wfDh_toVec h).2 k)

end PreTerm
end Cryptis
