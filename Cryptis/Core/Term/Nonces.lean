module

public import Mathlib.Data.Finset.Union
public import Cryptis.Core.Term.TSize

/-! The nonces of terms.

The nonces of a term are those of its canonical pre-term. They equal the union of the nonces of its
atoms (`nonces_eq_biUnion_atoms`), and also the union of the nonces of its Diffie–Hellman bases and
of the atoms of their logarithms (`mem_nonces_iff_log`). -/

@[expose] public section
namespace Cryptis

namespace PreTerm

private theorem nonces_toFrac (pt : PreTerm) :
    Frac.AllVars (fun y => y.nonces ⊆ pt.nonces) pt.toFrac := by
  induction pt with
  | op0 o =>
    cases o <;> simp only [toFrac]
    · exact Frac.allVars_var.mpr subset_rfl
    · exact Frac.allVars_var.mpr subset_rfl
    · exact Frac.allVars_zero _
    · exact Frac.allVars_one _
    · exact Frac.allVars_var.mpr subset_rfl
  | op1 o t ih =>
    cases o <;> simp only [toFrac]
    · exact Frac.allVars_var.mpr subset_rfl
    · exact Frac.allVars_var.mpr subset_rfl
    · exact fun y hy => (Frac.allVars_neg ih y hy).trans (by simp [nonces])
    · exact fun y hy => (Frac.allVars_inv ih y hy).trans (by simp [nonces])
    · exact Frac.allVars_var.mpr subset_rfl
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o <;> simp only [toFrac]
    · exact Frac.allVars_var.mpr subset_rfl
    · exact Frac.allVars_var.mpr subset_rfl
    · exact Frac.allVars_add
        (fun y hy => (ih₁ y hy).trans (by simp [nonces]))
        (fun y hy => (ih₂ y hy).trans (by simp [nonces]))
    · exact Frac.allVars_mul
        (fun y hy => (ih₁ y hy).trans (by simp [nonces]))
        (fun y hy => (ih₂ y hy).trans (by simp [nonces]))
    · exact Frac.allVars_var.mpr subset_rfl
    · exact Frac.allVars_var.mpr subset_rfl

private theorem nonces_ofFrac_subset (r : Frac PreTerm) :
    (ofFrac r).nonces ⊆ (Frac.vars r).biUnion nonces := by
  classical
  unfold ofFrac
  exact Frac.eval_ind (P := fun pt : PreTerm => pt.nonces ⊆ (Frac.vars r).biUnion nonces)
    (by simp [nonces])
    (by simp [nonces])
    (fun x hx => Finset.subset_biUnion_of_mem nonces hx)
    (fun _ _ h₁ h₂ => by simp only [nonces]; exact Finset.union_subset h₁ h₂)
    (fun _ h => by simpa [nonces] using h)
    (fun _ _ h₁ h₂ => by simp only [nonces]; exact Finset.union_subset h₁ h₂)
    (fun _ h => by simpa [nonces] using h)

private theorem nonces_eq_biUnion_toFrac {pt : PreTerm} (hw : pt.wf) :
    pt.nonces = (Frac.vars pt.toFrac).biUnion nonces := by
  classical
  refine Finset.Subset.antisymm ?_ ?_
  · conv_lhs => rw [← ofFrac_toFrac hw]
    exact nonces_ofFrac_subset pt.toFrac
  · exact Finset.biUnion_subset.mpr fun y hy => nonces_toFrac pt y hy

private theorem nonces_toVec (pt : PreTerm) :
    (∀ k, pt.toVec k ≠ 0 → k.nonces ⊆ pt.nonces) ∧
    (∀ k, Frac.AllVars (fun y => y.nonces ⊆ pt.nonces) (pt.toVec k)) := by
  have hbasis (u : PreTerm) :
      (∀ k, (Vec.basis u : Vec PreTerm PreTerm) k ≠ 0 → k.nonces ⊆ u.nonces) ∧
      (∀ k, Frac.AllVars (fun y => y.nonces ⊆ u.nonces)
        ((Vec.basis u : Vec PreTerm PreTerm) k)) := by
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · by_cases h : u = k
      · subst h; exact subset_rfl
      · simp [Vec.basis, h] at hk
    · simp only [Vec.basis, Finsupp.single_apply]
      split_ifs <;> [exact Frac.allVars_one _; exact Frac.allVars_zero _]
  induction pt with
  | op0 o =>
    cases o <;> simp only [toVec]
    · exact hbasis _
    · exact hbasis _
    · exact hbasis _
    · exact hbasis _
    · exact ⟨fun _ h => absurd rfl h, fun _ => Frac.allVars_zero _⟩
  | op1 o t ih =>
    cases o <;> simp only [toVec]
    · exact hbasis _
    · exact hbasis _
    · exact hbasis _
    · exact hbasis _
    · exact ⟨fun k hk => (ih.1 k (by simpa using hk)).trans (by simp [nonces]),
        fun k y hy => (Frac.allVars_neg (ih.2 k) y (by simpa using hy)).trans (by simp [nonces])⟩
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o <;> simp only [toVec]
    · exact hbasis _
    · exact hbasis _
    · exact hbasis _
    · exact hbasis _
    · refine ⟨fun k hk => ?_, fun k => Frac.allVars_add
        (fun y hy => (ih₁.2 k y hy).trans (by simp [nonces]))
        (fun y hy => (ih₂.2 k y hy).trans (by simp [nonces]))⟩
      by_cases h1 : t₁.toVec k = 0
      · exact (ih₂.1 k (by simpa [h1] using hk)).trans (by simp [nonces])
      · exact (ih₁.1 k h1).trans (by simp [nonces])
    · refine ⟨fun k hk => (ih₁.1 k fun h0 => hk <| by
          change t₂.toFrac * t₁.toVec k = 0; rw [h0, mul_zero]).trans (by simp [nonces]),
        fun k y hy => ?_⟩
      have hy' : y ∈ Frac.vars (t₂.toFrac * t₁.toVec k) := hy
      exact Frac.allVars_mul
        (fun z hz => (nonces_toFrac t₂ z hz).trans (by simp [nonces]))
        (fun z hz => (ih₁.2 k z hz).trans (by simp [nonces]))
        y hy'

private theorem nonces_ofVec_subset (m : Vec PreTerm PreTerm) {a : Nonce}
    (ha : a ∈ (ofVec m).nonces) :
    ∃ k, m k ≠ 0 ∧ (a ∈ k.nonces ∨ ∃ y ∈ Frac.vars (m k), a ∈ y.nonces) := by
  classical
  let P (pt : PreTerm) : Prop :=
    ∀ a ∈ pt.nonces, ∃ k, m k ≠ 0 ∧ (a ∈ k.nonces ∨ ∃ y ∈ Frac.vars (m k), a ∈ y.nonces)
  suffices P (ofVec m) from this a ha
  unfold ofVec
  refine Vec.eval_ind (P := P)
    (by intro _ h; simp [nonces] at h)
    (fun k r hkr b hb => by
      obtain ⟨hmk, hne⟩ := FFun.mem_toSortedList.mp hkr
      exact ⟨k, hmk ▸ hne, .inl hb⟩)
    (fun k r hkr b hb => by
      obtain ⟨hmk, hne⟩ := FFun.mem_toSortedList.mp hkr
      simp only [nonces, Finset.mem_union] at hb
      rcases hb with hb | hb
      · exact ⟨k, hmk ▸ hne, .inl hb⟩
      · have hb' := nonces_ofFrac_subset r hb
        rw [Finset.mem_biUnion] at hb'
        obtain ⟨y, hy, hby⟩ := hb'
        exact ⟨k, hmk ▸ hne, .inr ⟨y, hmk ▸ hy, hby⟩⟩)
    (fun _ _ h₁ h₂ b hb => by
      simp only [nonces, Finset.mem_union] at hb
      rcases hb with h | h
      · exact h₁ b h
      · exact h₂ b h)

end PreTerm

namespace Term

/-- The nonces that occur in a term. -/
@[rocq_alias cryptis.nonces_of_term]
def nonces (t : Term) : Finset Nonce := t.unfold.nonces

@[simp] theorem nonces_int (n : Int) : (int n).nonces = ∅ := by
  simp [nonces, unfold, PreTerm.nonces]

@[simp] theorem nonces_nonce (a : Nonce) : (nonce a).nonces = {a} := by
  simp [nonces, unfold, PreTerm.nonces]

@[simp] theorem nonces_pair (t₁ t₂ : Term) : (pair t₁ t₂).nonces = t₁.nonces ∪ t₂.nonces := by
  simp [nonces, unfold, PreTerm.nonces]

@[simp] theorem nonces_key (kt : KeyType) (t : Term) : (key kt t).nonces = t.nonces := by
  simp [nonces, unfold, PreTerm.nonces]

@[simp] theorem nonces_sealed (k t : Term) : (sealed k t).nonces = k.nonces ∪ t.nonces := by
  simp [nonces, unfold, PreTerm.nonces]

@[simp] theorem nonces_hash (t : Term) : (hash t).nonces = t.nonces := by
  simp [nonces, unfold, PreTerm.nonces]

@[simp, rocq_alias cryptis.nonces_of_term_fold]
theorem nonces_fold {pt : PreTerm} (hw : pt.wf) : (fold pt).nonces = pt.nonces := by
  rw [nonces, unfold_fold, PreTerm.normalize_wf hw]

@[rocq_alias cryptis.nonces_of_term_atoms]
theorem nonces_eq_biUnion_atoms (t : Term) : t.nonces = t.atoms.biUnion nonces := by
  classical
  rw [nonces, PreTerm.nonces_eq_biUnion_toFrac t.wf_unfold]
  ext a
  simp only [Finset.mem_biUnion, atoms, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hay⟩
    exact ⟨fold y, ⟨y, hy, rfl⟩, by rwa [nonces_fold (PreTerm.wfFrac_toFrac t.wf_unfold y hy).1]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, hay⟩
    rw [nonces_fold (PreTerm.wfFrac_toFrac t.wf_unfold y hy).1] at hay
    exact ⟨y, hy, hay⟩

@[rocq_alias cryptis.elem_of_nonces_of_term_log]
theorem mem_nonces_iff_log (a : Nonce) (t : Term) :
    a ∈ t.nonces ↔
      ∃ k : Term, toFrac (log k t) ≠ 0 ∧ (a ∈ k.nonces ∨ ∃ y ∈ (log k t).atoms, a ∈ y.nonces) := by
  classical
  constructor
  · intro ha
    have ha' : a ∈ (PreTerm.ofVec t.preVec).nonces := by
      rwa [PreTerm.ofVec_toVec t.wf_unfold]
    obtain ⟨k, hkne, hcase⟩ := PreTerm.nonces_ofVec_subset t.preVec ha'
    have hkwf : k.wf := ((PreTerm.wfDh_toVec t.wf_unfold).1 k hkne).1
    refine ⟨fold k, ?_, ?_⟩
    · rw [ne_eq, toFrac_eq_zero_iff, preFrac_log, unfold_fold, PreTerm.normalize_wf hkwf]
      exact hkne
    · rcases hcase with hak | ⟨y, hy, hay⟩
      · exact .inl (by rwa [nonces_fold hkwf])
      · refine .inr ⟨fold y, ?_, ?_⟩
        · simp only [atoms, preFrac_log, unfold_fold, PreTerm.normalize_wf hkwf, Finset.mem_image]
          exact ⟨y, hy, rfl⟩
        · have hywf : y.wf := ((PreTerm.wfDh_toVec t.wf_unfold).2 k y hy).1
          rwa [nonces_fold hywf]
  · rintro ⟨k, hkne, hcase⟩
    have hpre : t.preVec k.unfold ≠ 0 := by
      rw [← preFrac_log]
      exact toFrac_eq_zero_iff.not.mp hkne
    rcases hcase with hak | ⟨y, hy, hay⟩
    · exact (PreTerm.nonces_toVec t.unfold).1 k.unfold hpre hak
    · simp only [atoms, preFrac_log, Finset.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hzwf : z.wf := ((PreTerm.wfDh_toVec t.wf_unfold).2 k.unfold z hz).1
      rw [nonces_fold hzwf] at hay
      exact (PreTerm.nonces_toVec t.unfold).2 k.unfold z hz hay

@[rocq_alias cryptis.nonces_of_term_TExp_subseteq]
theorem nonces_exp_subset (t e : Term) : (t.exp e).nonces ⊆ t.nonces ∪ e.nonces := by
  intro a ha
  obtain ⟨k, hkne, hcase⟩ := (mem_nonces_iff_log a (t.exp e)).mp ha
  have hpre : e.preFrac * t.preVec k.unfold ≠ 0 := by
    have := toFrac_eq_zero_iff.not.mp hkne
    rwa [preFrac_log, preVec_exp] at this
  have htk : t.preVec k.unfold ≠ 0 := fun h0 => hpre (by rw [h0, mul_zero])
  rcases hcase with hak | ⟨y, hy, hay⟩
  · exact Finset.mem_union_left _ ((PreTerm.nonces_toVec t.unfold).1 k.unfold htk hak)
  · simp only [atoms, preFrac_log, preVec_exp, Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzwf : z.wf := ((PreTerm.wfDh_toVec (t.exp e).wf_unfold).2 k.unfold z (by
      change z ∈ Frac.vars ((t.exp e).preVec k.unfold); rwa [preVec_exp])).1
    rw [nonces_fold hzwf] at hay
    have hz' : z ∈ Frac.vars (e.preFrac * t.preVec k.unfold) := hz
    have hall : Frac.AllVars (fun w => w.nonces ⊆ t.nonces ∪ e.nonces) (e.preFrac * t.preVec k.unfold) :=
      Frac.allVars_mul
        (fun w hw => (PreTerm.nonces_toFrac e.unfold w hw).trans Finset.subset_union_right)
        (fun w hw => ((PreTerm.nonces_toVec t.unfold).2 k.unfold w hw).trans Finset.subset_union_left)
    exact hall z hz' hay

@[simp, rocq_alias cryptis.nonces_of_term_TZero]
theorem nonces_zero : zero.nonces = ∅ := by
  simp [nonces_eq_biUnion_atoms, atoms]

@[simp, rocq_alias cryptis.nonces_of_term_TOne]
theorem nonces_one : one.nonces = ∅ := by
  simp [nonces_eq_biUnion_atoms, atoms]

@[simp, rocq_alias cryptis.nonces_of_term_TGOne]
theorem nonces_gone : gone.nonces = ∅ := by
  ext a
  rw [mem_nonces_iff_log]
  simp [toFrac_eq_zero_iff]

@[simp, rocq_alias cryptis.nonces_of_term_TOpp]
theorem nonces_opp (t : Term) : (opp t).nonces = t.nonces := by
  simp [nonces_eq_biUnion_atoms, atoms]

@[simp, rocq_alias cryptis.nonces_of_term_TInv]
theorem nonces_inv (t : Term) : (inv t).nonces = t.nonces := by
  simp [nonces_eq_biUnion_atoms, atoms, Frac.vars_inv]

@[simp, rocq_alias cryptis.nonces_of_term_TGInv]
theorem nonces_ginv (t : Term) : (ginv t).nonces = t.nonces := by
  ext a
  rw [mem_nonces_iff_log, mem_nonces_iff_log]
  simp only [ne_eq, toFrac_eq_zero_iff, preFrac_log, preVec_ginv, Finsupp.neg_apply,
    neg_eq_zero, atoms, Frac.vars_neg]

@[rocq_alias cryptis.nonces_of_term_TSum_subseteq]
theorem nonces_add_subset (t₁ t₂ : Term) : (add t₁ t₂).nonces ⊆ t₁.nonces ∪ t₂.nonces := by
  intro a ha
  rw [nonces_eq_biUnion_atoms] at ha
  obtain ⟨y, hy, hay⟩ := Finset.mem_biUnion.mp ha
  simp only [atoms, preFrac_add, Finset.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hzwf : z.wf := (PreTerm.wfFrac_toFrac (add t₁ t₂).wf_unfold z (by
    change z ∈ Frac.vars (add t₁ t₂).preFrac; rwa [preFrac_add])).1
  rw [nonces_fold hzwf] at hay
  exact Frac.allVars_add
    (fun w hw => (PreTerm.nonces_toFrac t₁.unfold w hw).trans Finset.subset_union_left)
    (fun w hw => (PreTerm.nonces_toFrac t₂.unfold w hw).trans Finset.subset_union_right)
    z hz hay

@[rocq_alias cryptis.nonces_of_term_TMul_subseteq]
theorem nonces_mul_subset (t₁ t₂ : Term) : (mul t₁ t₂).nonces ⊆ t₁.nonces ∪ t₂.nonces := by
  intro a ha
  rw [nonces_eq_biUnion_atoms] at ha
  obtain ⟨y, hy, hay⟩ := Finset.mem_biUnion.mp ha
  simp only [atoms, preFrac_mul, Finset.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hzwf : z.wf := (PreTerm.wfFrac_toFrac (mul t₁ t₂).wf_unfold z (by
    change z ∈ Frac.vars (mul t₁ t₂).preFrac; rwa [preFrac_mul])).1
  rw [nonces_fold hzwf] at hay
  exact Frac.allVars_mul
    (fun w hw => (PreTerm.nonces_toFrac t₁.unfold w hw).trans Finset.subset_union_left)
    (fun w hw => (PreTerm.nonces_toFrac t₂.unfold w hw).trans Finset.subset_union_right)
    z hz hay

@[rocq_alias cryptis.nonces_of_term_TGMul_subseteq]
theorem nonces_gmul_subset (t₁ t₂ : Term) : (gmul t₁ t₂).nonces ⊆ t₁.nonces ∪ t₂.nonces := by
  intro a ha
  obtain ⟨k, hkne, hcase⟩ := (mem_nonces_iff_log a (gmul t₁ t₂)).mp ha
  have hpre : t₁.preVec k.unfold + t₂.preVec k.unfold ≠ 0 := by
    have := toFrac_eq_zero_iff.not.mp hkne
    rwa [preFrac_log, preVec_gmul, Finsupp.add_apply] at this
  rcases hcase with hak | ⟨y, hy, hay⟩
  · by_cases h1 : t₁.preVec k.unfold = 0
    · have h2 : t₂.preVec k.unfold ≠ 0 := by simpa [h1] using hpre
      exact Finset.mem_union_right _ ((PreTerm.nonces_toVec t₂.unfold).1 k.unfold h2 hak)
    · exact Finset.mem_union_left _ ((PreTerm.nonces_toVec t₁.unfold).1 k.unfold h1 hak)
  · simp only [atoms, preFrac_log, preVec_gmul, Finsupp.add_apply, Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzwf : z.wf := ((PreTerm.wfDh_toVec (gmul t₁ t₂).wf_unfold).2 k.unfold z (by
      change z ∈ Frac.vars ((gmul t₁ t₂).preVec k.unfold); rwa [preVec_gmul, Finsupp.add_apply])).1
    rw [nonces_fold hzwf] at hay
    exact Frac.allVars_add
      (fun w hw => ((PreTerm.nonces_toVec t₁.unfold).2 k.unfold w hw).trans Finset.subset_union_left)
      (fun w hw => ((PreTerm.nonces_toVec t₂.unfold).2 k.unfold w hw).trans Finset.subset_union_right)
      z hz hay

@[rocq_alias cryptis.nonces_of_term_TExp]
theorem nonces_exp {t₁ t₂ : Term} (hd : t₁.isDh = false) (hz : toFrac t₂ ≠ 0) :
    (t₁.exp t₂).nonces = t₁.nonces ∪ t₂.nonces := by
  refine Finset.Subset.antisymm (nonces_exp_subset t₁ t₂) ?_
  have hlog : log t₁ (t₁.exp t₂) = t₂ := by
    apply preFrac_injective
    rw [preFrac_log, preVec_exp, preVec, PreTerm.toVec_of_not_isDh hd]
    change t₂.preFrac * (Vec.basis t₁.unfold t₁.unfold) = t₂.preFrac
    simp [Vec.basis]
  intro a ha
  rw [mem_nonces_iff_log]
  refine ⟨t₁, by rwa [hlog], ?_⟩
  rcases Finset.mem_union.mp ha with h1 | h2
  · exact .inl h1
  · rw [nonces_eq_biUnion_atoms] at h2
    obtain ⟨y, hy, hay⟩ := Finset.mem_biUnion.mp h2
    exact .inr ⟨y, hlog.symm ▸ hy, hay⟩

end Term
end Cryptis
