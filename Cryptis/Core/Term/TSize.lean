module

public import Cryptis.Core.Term.Algebra

/-! The size of terms, and well-founded recursion on it.

`tsize` is `PreTerm.tsize` pulled back along `unfold`. The atoms of a field term, the bases and
logarithm atoms of a Diffie–Hellman term, and the single-step numerator reductions of a
Diffie–Hellman term all have strictly smaller `tsize`, supporting well-founded recursion on terms
(`tsizeRec`). -/

@[expose] public section
namespace Cryptis
namespace Term

/-- The size of a term, defined as the size of its canonical pre-term. -/
@[rocq_alias cryptis.tsize]
noncomputable def tsize (t : Term) : Nat := t.unfold.tsize

@[rocq_alias cryptis.tsize_gt0]
theorem tsize_pos (t : Term) : 0 < t.tsize :=
  PreTerm.tsize_pos t.unfold

@[simp] theorem tsize_int (n : Int) : (int n).tsize = 1 :=
  PreTerm.tsize_free (pt := .op0 (.int n)) rfl

@[simp] theorem tsize_nonce (a : Nonce) : (nonce a).tsize = 1 :=
  PreTerm.tsize_free (pt := .op0 (.nonce a)) rfl

@[simp] theorem tsize_pair (t₁ t₂ : Term) : (pair t₁ t₂).tsize = t₁.tsize + t₂.tsize + 1 :=
  PreTerm.tsize_free (pt := .op2 .pair t₁.unfold t₂.unfold) rfl

@[simp] theorem tsize_key (kt : KeyType) (t : Term) : (key kt t).tsize = t.tsize + 1 :=
  PreTerm.tsize_free (pt := .op1 (.key kt) t.unfold) rfl

@[simp] theorem tsize_sealed (k t : Term) : (sealed k t).tsize = k.tsize + t.tsize + 1 :=
  PreTerm.tsize_free (pt := .op2 .sealed k.unfold t.unfold) rfl

@[simp] theorem tsize_hash (t : Term) : (hash t).tsize = t.tsize + 1 :=
  PreTerm.tsize_free (pt := .op1 .hash t.unfold) rfl

#rocq_ignore cryptis.tsize_eq "Split into the simp lemmas Term.tsize_int, …, Term.tsize_hash"

/-- Well-founded recursion on `tsize`. -/
@[rocq_alias cryptis.term_lt_rect, rocq_alias cryptis.term_lt_ind]
noncomputable def tsizeRec {motive : Term → Sort _}
    (step : ∀ t, (∀ t', t'.tsize < t.tsize → motive t') → motive t) (t : Term) : motive t :=
  (measure tsize).wf.fix step t

theorem tsizeRec_eq {motive : Term → Sort _}
    (step : ∀ t, (∀ t', t'.tsize < t.tsize → motive t') → motive t) (t : Term) :
    tsizeRec step t = step t fun t' _ => tsizeRec step t' :=
  WellFounded.fix_eq _ step t

@[rocq_alias cryptis.tsize_atoms_lt]
theorem tsize_atoms_lt {x t : Term} (hm : t.isMod = true) (hx : x ∈ t.atoms) :
    x.tsize < t.tsize := by
  have hmem : x.unfold ∈ Frac.vars t.preFrac := by
    rw [← map_unfold_toFrac, Frac.vars_map fold_unfold unfold_strictMono]
    exact Finset.mem_image_of_mem unfold (mem_atoms_iff.mp hx)
  exact PreTerm.tsize_lt_of_mem_vars hm hmem

/-! ### Logarithms of Diffie–Hellman terms -/

private theorem tsize_dh_entry {pt k : PreTerm} (hd : pt.isDh = true) (hne : pt.toVec k ≠ 0) :
    k.tsize < pt.tsize ∧
    PreTerm.polySize (Frac.den (pt.toVec k)) < pt.tsize ∧
    ∀ ν ∈ Poly.monos (Frac.num (pt.toVec k)),
      k.tsize + PreTerm.monoSize ν + 3 ≤ pt.tsize := by
  rw [PreTerm.tsize_dh hd]
  set r := pt.toVec k
  have hk_mem : k ∈ pt.toVec.support := Finsupp.mem_support_iff.mpr hne
  have hle_dh : PreTerm.entrySizeWith PreTerm.tsize k r ≤ PreTerm.dhSize pt.toVec :=
    Finset.single_le_sum (f := fun b => PreTerm.entrySizeWith PreTerm.tsize b (pt.toVec b))
      (fun _ _ => Nat.zero_le _) hk_mem
  have hfactor (ν : Multiset PreTerm) (hν : ν ∈ Poly.monos (Frac.num r)) :
      PreTerm.factorSize k ν (Frac.den r) ≤ PreTerm.entrySizeWith PreTerm.tsize k r := by
    have hmem : ν ∈ Poly.toSMS (Frac.num r) := Poly.mem_toSMS_iff.mpr hν
    unfold PreTerm.entrySizeWith PreTerm.factorSize
    rcases Multiset.mem_add.mp hmem with hp | hn
    · have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem
        (fun n => PreTerm.factorSizeWith PreTerm.tsize k n (Frac.den r)) hp)
      omega
    · have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem
        (fun n => PreTerm.factorSizeWith PreTerm.tsize k n (Frac.den r)) hn)
      omega
  have hnum_ne : Frac.num r ≠ 0 := Frac.num_eq_zero_iff.not.mpr hne
  obtain ⟨d, hd_supp⟩ := MvPolynomial.support_nonempty.mpr hnum_ne
  have hν0 : d.toMultiset ∈ Poly.monos (Frac.num r) :=
    Poly.mem_monos.mpr (by simpa using MvPolynomial.mem_support_iff.mp hd_supp)
  have hf0 := hfactor d.toMultiset hν0
  unfold PreTerm.factorSize PreTerm.factorSizeWith at hf0
  refine ⟨by omega, by unfold PreTerm.polySize; omega, fun ν hν => ?_⟩
  have hf := hfactor ν hν
  unfold PreTerm.factorSize PreTerm.factorSizeWith at hf
  unfold PreTerm.monoSize
  omega

private theorem tsize_exp_mono {k : Term} {ν : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) :
    (exp k (ofFrac (Frac.ofPoly (Poly.mono ν)))).tsize ≤
      k.tsize + PreTerm.monoSize (ν.map unfold) + 3 := by
  have hall : Frac.AllVars (fun x => x.isMod = false) (Frac.ofPoly (Poly.mono ν)) := by
    intro x hx
    rw [Frac.vars_ofPoly, Poly.mem_vars_iff] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    rw [Poly.monos_mono, Finset.mem_singleton] at hm
    subst hm
    exact hν x hxm
  have hvec : (exp k (ofFrac (Frac.ofPoly (Poly.mono ν)))).preVec =
      Finsupp.single k.unfold (Frac.ofPoly (Poly.mono (ν.map unfold))) := by
    rw [preVec_exp, ← map_unfold_toFrac, toFrac_ofFrac hall, preVec, PreTerm.toVec_of_not_isDh hk,
      Frac.map_ofPoly]
    have hren (m : Multiset Term) : MvPolynomial.rename unfold (Poly.mono m) = Poly.mono (m.map unfold) := by
      induction m using Multiset.induction_on with
      | empty => simp [Poly.mono]
      | cons a s ih =>
        rw [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton,
          Poly.mono_add, Poly.mono_add, Poly.mono_singleton, Poly.mono_singleton,
          _root_.map_mul, MvPolynomial.rename_X, ih]
    rw [hren ν]
    ext b
    change Frac.ofPoly (Poly.mono (ν.map unfold)) * Vec.basis k.unfold b = _
    simp only [Vec.basis, Finsupp.single_apply]
    split_ifs <;> simp
  set t := exp k (ofFrac (Frac.ofPoly (Poly.mono ν)))
  by_cases hd : t.isDh = true
  · rw [tsize, PreTerm.tsize_dh hd]
    change PreTerm.dhSize t.preVec + 1 ≤ _
    rw [hvec]
    have hne : Frac.ofPoly (Poly.mono (ν.map unfold)) ≠ 0 :=
      Frac.ofPoly_eq_zero_iff.not.mpr (Poly.mono_ne_zero _)
    unfold PreTerm.dhSize PreTerm.dhSizeWith
    classical
    rw [show (Finsupp.single k.unfold (Frac.ofPoly (Poly.mono (ν.map unfold)))).support = {k.unfold} by
      ext x; simp [hne]]
    rw [Finset.sum_singleton, Finsupp.single_eq_same]
    unfold PreTerm.entrySizeWith
    rw [Frac.num_ofPoly, Frac.den_ofPoly, Poly.toSMS_mono]
    simp only [SMS.posPart_singleton, SMS.negPart_singleton, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero]
    unfold PreTerm.factorSizeWith
    have hp1 : PreTerm.polySizeWith PreTerm.tsize 1 = 0 := PreTerm.polySize_one
    rw [hp1]
    change (k.tsize + (PreTerm.monoSize (ν.map unfold) + 0 + 1)) + 1 + 0 + 1 ≤ _
    omega
  · have hnd : t.unfold.isDh = false := Bool.eq_false_iff.mpr hd
    have htv := PreTerm.toVec_of_not_isDh hnd
    have heq : Vec.basis t.unfold = Finsupp.single k.unfold (Frac.ofPoly (Poly.mono (ν.map unfold))) := by
      rw [← htv]; exact hvec
    have htk : t.unfold = k.unfold := by
      by_contra hne_tk
      have h0 := congrArg (fun v : Vec PreTerm PreTerm => v t.unfold) heq
      simp [Vec.basis, Ne.symm hne_tk] at h0
    rw [tsize, htk]
    change k.tsize ≤ k.tsize + PreTerm.monoSize (ν.map unfold) + 3
    omega

@[rocq_alias cryptis.tsize_public_dh]
theorem tsize_public_dh (t k : Term) (hd : t.isDh = true) (nz : toFrac (log k t) ≠ 0) :
    k.tsize < t.tsize ∧
    (∀ y ∈ (Frac.den (toFrac (log k t))).vars, y.tsize < t.tsize) ∧
    ∀ ν ∈ Poly.monos (Frac.num (toFrac (log k t))),
      (∀ x ∈ ν, x.tsize < t.tsize) ∧
      (∀ x ∈ ν, (exp k (ofFrac (Frac.ofPoly (Poly.mono (ν.erase x))))).tsize < t.tsize) := by
  classical
  have hkD : k.isDh = false := not_isDh_of_log_ne_zero nz
  have hE : t.preVec k.unfold = Frac.map unfold (toFrac (log k t)) := by
    rw [map_unfold_toFrac, preFrac_log]
  set r := toFrac (log k t)
  have hnr : t.preVec k.unfold ≠ 0 := by
    rw [hE]
    exact (Frac.map_eq_zero_iff unfold_injective).not.mpr nz
  obtain ⟨hLk, hLd, hLn⟩ := tsize_dh_entry hd hnr
  rw [hE] at hLd hLn
  have hnE := Frac.num_map fold_unfold unfold_strictMono r
  have hdE := Frac.den_map fold_unfold unfold_strictMono r
  have hren_mono (p : Poly Term) (m : Multiset Term) (hm : m ∈ Poly.monos p) :
      m.map unfold ∈ Poly.monos (MvPolynomial.rename unfold p) := by
    rw [Poly.mem_monos] at hm ⊢
    have hmap_toFinsupp (m : Multiset Term) :
        (m.map unfold).toFinsupp = Finsupp.mapDomain unfold m.toFinsupp := by
      ext b
      simp only [Multiset.toFinsupp_apply]
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have hcons : (a ::ₘ s).toFinsupp = Finsupp.single a 1 + s.toFinsupp := by
          rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]
        rw [hcons, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply,
          Finsupp.single_apply, Multiset.map_cons, Multiset.count_cons, ih]
        by_cases hb : b = a.unfold
        · subst hb; simp; omega
        · simp [hb, Ne.symm hb]
    rwa [hmap_toFinsupp m, MvPolynomial.coeff_rename_mapDomain unfold unfold_injective]
  have hml (ν : Multiset Term) (x : Term) (hx : x ∈ ν) :
      x.tsize ≤ PreTerm.monoSize (ν.map unfold) :=
    PreTerm.tsize_le_monoSize (Multiset.mem_map_of_mem unfold hx)
  change k.tsize < t.tsize at hLk
  change PreTerm.polySize (Frac.map unfold r).den < t.tsize at hLd
  change ∀ ν ∈ Poly.monos (Frac.num (Frac.map unfold r)),
    k.tsize + PreTerm.monoSize ν + 3 ≤ t.tsize at hLn
  refine ⟨hLk, ?_, ?_⟩
  · intro y hy
    obtain ⟨m, hm, hym⟩ := Poly.mem_vars_iff.mp hy
    have hm' : m.map unfold ∈ Poly.monos (Frac.den (Frac.map unfold r)) := by
      rw [hdE]; exact hren_mono _ m hm
    have h1 := PreTerm.monoSize_le_polySize hm'
    have h2 := hml m y hym
    omega
  · intro ν hν
    have hν' : ν.map unfold ∈ Poly.monos (Frac.num (Frac.map unfold r)) := by
      rw [hnE]; exact hren_mono _ ν hν
    have hSν := hLn _ hν'
    have hνA (x : Term) (hx : x ∈ ν) : x.isMod = false := by
      apply not_isMod_of_mem_atoms (t := log k t)
      rw [mem_atoms_iff]
      exact Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hν, hx⟩)
    refine ⟨fun x hx => by have := hml ν x hx; omega, fun x hx => ?_⟩
    have hEν : ν = x ::ₘ ν.erase x := (Multiset.cons_erase hx).symm
    have hμ : ∀ y ∈ ν.erase x, y.isMod = false := fun y hy =>
      hνA y (Multiset.mem_of_mem_erase hy)
    have hMs : PreTerm.monoSize (ν.map unfold) =
        x.tsize + PreTerm.monoSize ((ν.erase x).map unfold) := by
      conv_lhs => rw [hEν, Multiset.map_cons, ← Multiset.singleton_add, PreTerm.monoSize_add,
        PreTerm.monoSize_singleton]
      rfl
    have hle := tsize_exp_mono hkD hμ
    have hpos := tsize_pos x
    omega

@[rocq_alias cryptis.tsize_log_lt]
theorem tsize_log_lt (k t : Term) (hd : t.isDh = true) (nz : toFrac (log k t) ≠ 0) :
    k.tsize < t.tsize ∧ ∀ x ∈ (log k t).atoms, x.tsize < t.tsize := by
  obtain ⟨hLk, hLd, hLn⟩ := tsize_public_dh t k hd nz
  refine ⟨hLk, fun x hx => ?_⟩
  rw [mem_atoms_iff] at hx
  rcases Finset.mem_union.mp hx with hxn | hxd
  · obtain ⟨m, hm, hxm⟩ := Poly.mem_vars_iff.mp hxn
    exact (hLn m hm).1 x hxm
  · exact hLd x hxd

@[rocq_alias cryptis.tsize_log_le]
theorem tsize_log_le (k t : Term) (nz : toFrac (log k t) ≠ 0) :
    k.tsize ≤ t.tsize ∧ ∀ x ∈ (log k t).atoms, x.tsize ≤ t.tsize := by
  cases hd : t.isDh
  · rw [toFrac_log_of_not_isDh hd] at nz
    by_cases hkt : k = t
    · subst hkt
      refine ⟨le_rfl, fun x hx => ?_⟩
      rw [mem_atoms_iff, toFrac_log_of_not_isDh hd] at hx
      simp at hx
    · simp [hkt] at nz
  · obtain ⟨hLk, hLa⟩ := tsize_log_lt k t hd nz
    exact ⟨le_of_lt hLk, fun x hx => le_of_lt (hLa x hx)⟩

end Term
end Cryptis
