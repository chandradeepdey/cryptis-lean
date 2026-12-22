module

public import Cryptis.Core.PreTerm.Normalize

/-! Sizes of pre-terms.

`tsize` is the measure for well-founded recursion and induction on terms (such as `isPublic`):
every subterm, atom, and Diffie–Hellman base of a pre-term has strictly smaller `tsize`.
Field and Diffie–Hellman pre-terms are measured through their readings (`toFrac`, `toVec`), whose
leaves have strictly smaller syntactic `height`, so `tsize` is defined by recursion on `height`. -/

@[expose] public section

namespace Cryptis
namespace PreTerm

/-- Syntactic height of a pre-term. -/
@[rocq_alias cryptis.PreTerm.height]
def height : PreTerm → ℕ
  | .op0 _ => 1
  | .op1 _ t => t.height + 1
  | .op2 _ t₁ t₂ => max t₁.height t₂.height + 1

@[rocq_alias cryptis.PreTerm.height_gt0]
theorem height_pos (t : PreTerm) : 0 < t.height := by
  cases t <;> simp [height]

section Sizes

variable (size : PreTerm → ℕ)

/-- Size of a monomial as the sum of its variable sizes. -/
@[rocq_alias cryptis.PreTerm.mono_size_with]
def monoSizeWith (m : Multiset PreTerm) : ℕ :=
  (m.map size).sum

/-- Size of a polynomial: sum of its monomial sizes plus one per addition between them. -/
@[rocq_alias cryptis.PreTerm.poly_size_with]
noncomputable def polySizeWith (p : Poly PreTerm) : ℕ :=
  ((Poly.toSMS p).posPart.map (monoSizeWith size)).sum +
  ((Poly.toSMS p).negPart.map (monoSizeWith size)).sum +
  ((Poly.toSMS p).posPart.card + (Poly.toSMS p).negPart.card - 1)

/-- Size of a single term `b ^ (n / q)` in a Diffie–Hellman vector. -/
@[rocq_alias cryptis.PreTerm.factor_size_with]
noncomputable def factorSizeWith (b : PreTerm) (n : Multiset PreTerm) (q : Poly PreTerm) : ℕ :=
  (size b + (monoSizeWith size n + polySizeWith size q + 1)) + 1

/-- Size of a single base entry `(b, r)` in a Diffie–Hellman vector. -/
@[rocq_alias cryptis.PreTerm.entry_size_with]
noncomputable def entrySizeWith (b : PreTerm) (r : Frac PreTerm) : ℕ :=
  ((Poly.toSMS (Frac.num r)).posPart.map (fun n => factorSizeWith size b n (Frac.den r))).sum +
  ((Poly.toSMS (Frac.num r)).negPart.map (fun n => factorSizeWith size b n (Frac.den r))).sum

/-- Size of a Diffie–Hellman vector. -/
@[rocq_alias cryptis.PreTerm.dh_size_with]
noncomputable def dhSizeWith (m : Vec PreTerm PreTerm) : ℕ :=
  m.support.sum fun b => entrySizeWith size b (m b)

/-- One step of the `tsize` recursion. -/
@[rocq_alias cryptis.PreTerm.tsize_body]
noncomputable def tsizeBody (pt : PreTerm) : ℕ :=
  if isMod pt then
    polySizeWith size (Frac.num (toFrac pt)) + polySizeWith size (Frac.den (toFrac pt)) + 1
  else if isDh pt then
    dhSizeWith size (toVec pt) + 1
  else
    match pt with
    | .op0 _ => 1
    | .op1 _ t => size t + 1
    | .op2 _ t₁ t₂ => size t₁ + size t₂ + 1

end Sizes

/-- Fuelled recursion for `tsize`. -/
@[rocq_alias cryptis.PreTerm.tsize_rec]
noncomputable def tsizeRec : ℕ → PreTerm → ℕ
  | 0, _ => 0
  | n + 1, pt => tsizeBody (tsizeRec n) pt

/-- Size of a pre-term. -/
@[rocq_alias cryptis.PreTerm.tsize]
noncomputable def tsize (pt : PreTerm) : ℕ :=
  tsizeRec pt.height pt

noncomputable abbrev monoSize := monoSizeWith tsize
noncomputable abbrev polySize := polySizeWith tsize
noncomputable abbrev factorSize := factorSizeWith tsize
noncomputable abbrev dhSize := dhSizeWith tsize

/-! ### Height bounds on readings -/

private theorem toFrac_height_le (t : PreTerm) :
    Frac.AllVars (fun x => x.height ≤ t.height) (toFrac t) := by
  induction t with
  | op0 o =>
    cases o <;> simp only [toFrac]
    · exact Frac.allVars_var.mpr le_rfl
    · exact Frac.allVars_var.mpr le_rfl
    · exact Frac.allVars_zero _
    · exact Frac.allVars_one _
    · exact Frac.allVars_var.mpr le_rfl
  | op1 o t ih =>
    cases o <;> simp only [toFrac]
    · exact Frac.allVars_var.mpr le_rfl
    · exact Frac.allVars_var.mpr le_rfl
    · exact fun x hx => by have := Frac.allVars_neg ih x hx; simp [height]; omega
    · exact fun x hx => by have := Frac.allVars_inv ih x hx; simp [height]; omega
    · exact Frac.allVars_var.mpr le_rfl
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o <;> simp only [toFrac]
    · exact Frac.allVars_var.mpr le_rfl
    · exact Frac.allVars_var.mpr le_rfl
    · exact Frac.allVars_add (fun x hx => by have := ih₁ x hx; simp [height]; omega)
        (fun x hx => by have := ih₂ x hx; simp [height]; omega)
    · exact Frac.allVars_mul (fun x hx => by have := ih₁ x hx; simp [height]; omega)
        (fun x hx => by have := ih₂ x hx; simp [height]; omega)
    · exact Frac.allVars_var.mpr le_rfl
    · exact Frac.allVars_var.mpr le_rfl

private theorem toFrac_height_lt {t : PreTerm} (hm : isMod t = true) :
    Frac.AllVars (fun x => x.height < t.height) (toFrac t) := by
  cases t with
  | op0 o =>
    cases o <;> simp_all [isMod, toFrac, Frac.allVars_zero, Frac.allVars_one]
  | op1 o t =>
    cases o <;> simp_all [isMod, toFrac]
    · exact fun x hx => by have := Frac.allVars_neg (toFrac_height_le t) x hx; simp [height]; omega
    · exact fun x hx => by have := Frac.allVars_inv (toFrac_height_le t) x hx; simp [height]; omega
  | op2 o t₁ t₂ =>
    cases o <;> simp_all [isMod, toFrac]
    · exact Frac.allVars_add
        (fun x hx => by have := toFrac_height_le t₁ x hx; simp [height]; omega)
        (fun x hx => by have := toFrac_height_le t₂ x hx; simp [height]; omega)
    · exact Frac.allVars_mul
        (fun x hx => by have := toFrac_height_le t₁ x hx; simp [height]; omega)
        (fun x hx => by have := toFrac_height_le t₂ x hx; simp [height]; omega)

private theorem toVec_height_le (t : PreTerm) :
    (∀ k, toVec t k ≠ 0 → k.height ≤ t.height) ∧
    (∀ k, Frac.AllVars (fun x => x.height ≤ t.height) (toVec t k)) := by
  have hbasis (u : PreTerm) :
      (∀ k, (Vec.basis u : Vec PreTerm PreTerm) k ≠ 0 → k.height ≤ u.height) ∧
      (∀ k, Frac.AllVars (fun x : PreTerm => x.height ≤ u.height)
        ((Vec.basis u : Vec PreTerm PreTerm) k)) := by
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · by_contra h
      simp [Vec.basis, show u ≠ k from fun e => h (e ▸ le_rfl)] at hk
    · simp only [Vec.basis, Finsupp.single_apply]
      split_ifs <;> [exact Frac.allVars_one _; exact Frac.allVars_zero _]
  induction t with
  | op0 o =>
    cases o <;> simp only [toVec] <;> try exact hbasis _
    exact ⟨fun _ h => absurd rfl h, fun _ => Frac.allVars_zero _⟩
  | op1 o t ih =>
    cases o <;> simp only [toVec] <;> try exact hbasis _
    exact ⟨fun k hk => by have := ih.1 k (by simpa using hk); simp [height]; omega,
      fun k x hx => by have := Frac.allVars_neg (ih.2 k) x (by simpa using hx); simp [height]; omega⟩
  | op2 o t₁ t₂ ih₁ ih₂ =>
    cases o <;> simp only [toVec] <;> try exact hbasis _
    · refine ⟨fun k hk => ?_, fun k => Frac.allVars_add
        (fun x hx => by have := ih₁.2 k x hx; simp [height]; omega)
        (fun x hx => by have := ih₂.2 k x hx; simp [height]; omega)⟩
      by_cases h1 : toVec t₁ k = 0
      · have := ih₂.1 k (by simpa [h1] using hk); simp [height]; omega
      · have := ih₁.1 k h1; simp [height]; omega
    · refine ⟨fun k hk => by
          have := ih₁.1 k fun h0 => hk <| by
            rw [show (SMul.smul (toFrac t₂) (toVec t₁)) k = toFrac t₂ * toVec t₁ k from
              smul_apply _ _ k, h0, mul_zero]
          simp [height]; omega,
        fun k x hx => ?_⟩
      have hx' : x ∈ Frac.vars (toFrac t₂ * toVec t₁ k) := by
        rwa [show (SMul.smul (toFrac t₂) (toVec t₁)) k = toFrac t₂ * toVec t₁ k from
          smul_apply _ _ k] at hx
      exact Frac.allVars_mul
        (fun y hy => by have := toFrac_height_le t₂ y hy; simp [height]; omega)
        (fun y hy => by have := ih₁.2 k y hy; simp [height]; omega) x hx'

private theorem toVec_height_lt {t : PreTerm} (hd : isDh t = true) :
    (∀ k, toVec t k ≠ 0 → k.height < t.height) ∧
    (∀ k, Frac.AllVars (fun x => x.height < t.height) (toVec t k)) := by
  cases t with
  | op0 o =>
    cases o <;> simp_all [isDh, toVec]
    exact Frac.allVars_zero _
  | op1 o t =>
    cases o <;> simp_all [isDh, toVec]
    exact ⟨fun k hk => by have := (toVec_height_le t).1 k (by simpa using hk); simp [height]; omega,
      fun k x hx => by have := Frac.allVars_neg ((toVec_height_le t).2 k) x (by simpa using hx); simp [height]; omega⟩
  | op2 o t₁ t₂ =>
    cases o <;> simp_all [isDh, toVec]
    · refine ⟨fun k hk => ?_, fun k => Frac.allVars_add
        (fun x hx => by have := (toVec_height_le t₁).2 k x hx; simp [height]; omega)
        (fun x hx => by have := (toVec_height_le t₂).2 k x hx; simp [height]; omega)⟩
      by_cases h1 : toVec t₁ k = 0
      · have := (toVec_height_le t₂).1 k (by simpa [h1] using hk); simp [height]; omega
      · have := (toVec_height_le t₁).1 k h1; simp [height]; omega
    · refine ⟨fun k hk => by
          have := (toVec_height_le t₁).1 k fun h0 => hk <| by
            rw [show (SMul.smul (toFrac t₂) (toVec t₁)) k = toFrac t₂ * toVec t₁ k from
              smul_apply _ _ k, h0, mul_zero]
          simp [height]; omega,
        fun k x hx => ?_⟩
      have hx' : x ∈ Frac.vars (toFrac t₂ * toVec t₁ k) := by
        rwa [show (SMul.smul (toFrac t₂) (toVec t₁)) k = toFrac t₂ * toVec t₁ k from
          smul_apply _ _ k] at hx
      exact Frac.allVars_mul
        (fun y hy => by have := toFrac_height_le t₂ y hy; simp [height]; omega)
        (fun y hy => by have := (toVec_height_le t₁).2 k y hy; simp [height]; omega)
        x hx'

/-! ### Extensionality and unfolding -/

theorem monoSizeWith_congr {f g : PreTerm → ℕ} {m : Multiset PreTerm}
    (h : ∀ x ∈ m, f x = g x) : monoSizeWith f m = monoSizeWith g m := by
  unfold monoSizeWith
  rw [Multiset.map_congr rfl h]

theorem polySizeWith_congr {f g : PreTerm → ℕ} {p : Poly PreTerm}
    (h : ∀ x ∈ p.vars, f x = g x) : polySizeWith f p = polySizeWith g p := by
  unfold polySizeWith
  congr 2
  · congr 1
    refine Multiset.map_congr rfl fun m hm => monoSizeWith_congr fun x hx =>
      h x (Poly.mem_vars_iff.mpr ⟨m, Poly.mem_toSMS_iff.mp (SMS.mem_of_mem_posPart hm), hx⟩)
  · congr 1
    refine Multiset.map_congr rfl fun m hm => monoSizeWith_congr fun x hx =>
      h x (Poly.mem_vars_iff.mpr ⟨m, Poly.mem_toSMS_iff.mp (SMS.mem_of_mem_negPart hm), hx⟩)

theorem factorSizeWith_congr {f g : PreTerm → ℕ} {b : PreTerm} {n : Multiset PreTerm}
    {q : Poly PreTerm} (hb : f b = g b) (hn : ∀ x ∈ n, f x = g x)
    (hq : ∀ x ∈ q.vars, f x = g x) :
    factorSizeWith f b n q = factorSizeWith g b n q := by
  unfold factorSizeWith
  rw [hb, monoSizeWith_congr hn, polySizeWith_congr hq]

theorem entrySizeWith_congr {f g : PreTerm → ℕ} {b : PreTerm} {r : Frac PreTerm}
    (hb : f b = g b) (hr : ∀ x ∈ Frac.vars r, f x = g x) :
    entrySizeWith f b r = entrySizeWith g b r := by
  unfold entrySizeWith
  congr 1
  · congr 1
    refine Multiset.map_congr rfl fun m hm => factorSizeWith_congr hb
      (fun x hx => hr x (Finset.mem_union_left _
        (Poly.mem_vars_iff.mpr ⟨m, Poly.mem_toSMS_iff.mp (SMS.mem_of_mem_posPart hm), hx⟩)))
      (fun x hx => hr x (Finset.mem_union_right _ hx))
  · congr 1
    refine Multiset.map_congr rfl fun m hm => factorSizeWith_congr hb
      (fun x hx => hr x (Finset.mem_union_left _
        (Poly.mem_vars_iff.mpr ⟨m, Poly.mem_toSMS_iff.mp (SMS.mem_of_mem_negPart hm), hx⟩)))
      (fun x hx => hr x (Finset.mem_union_right _ hx))

theorem tsizeBody_congr {f g : PreTerm → ℕ} {pt : PreTerm}
    (h : ∀ x, x.height < pt.height → f x = g x) :
    tsizeBody f pt = tsizeBody g pt := by
  unfold tsizeBody
  split_ifs with hm hd
  · have hlt := toFrac_height_lt hm
    rw [polySizeWith_congr fun x hx => h x (hlt x (Finset.mem_union_left _ hx)),
      polySizeWith_congr fun x hx => h x (hlt x (Finset.mem_union_right _ hx))]
  · have ⟨hk, hv⟩ := toVec_height_lt hd
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb0 : toVec pt b ≠ 0 := Finsupp.mem_support_iff.mp hb
    exact entrySizeWith_congr (h b (hk b hb0)) (fun x hx => h x (hv b x hx))
  · cases pt with
    | op0 _ => rfl
    | op1 _ t => dsimp only; rw [h t (Nat.lt_succ_self _)]
    | op2 _ t₁ t₂ =>
      dsimp only
      rw [h t₁ (Nat.lt_succ_of_le (le_max_left _ _)),
        h t₂ (Nat.lt_succ_of_le (le_max_right _ _))]

theorem tsizeRec_eq {n₁ n₂ : ℕ} {pt : PreTerm} (h₁ : pt.height ≤ n₁) (h₂ : pt.height ≤ n₂) :
    tsizeRec n₁ pt = tsizeRec n₂ pt := by
  induction n₁ generalizing n₂ pt with
  | zero => have := height_pos pt; omega
  | succ n₁ ih =>
    cases n₂ with
    | zero => have := height_pos pt; omega
    | succ n₂ => exact tsizeBody_congr fun x hx => ih (by omega) (by omega)

@[rocq_alias cryptis.PreTerm.tsize_unfold]
theorem tsize_unfold (pt : PreTerm) : tsize pt = tsizeBody tsize pt := by
  have hpos : 0 < pt.height := height_pos pt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pt.height ≠ 0)
  rw [tsize, hk, tsizeRec]
  exact tsizeBody_congr fun x hx => tsizeRec_eq (by omega) le_rfl

@[rocq_alias cryptis.PreTerm.tsize_pos]
theorem tsize_pos (pt : PreTerm) : 0 < tsize pt := by
  rw [tsize_unfold]
  unfold tsizeBody
  split_ifs
  · omega
  · omega
  · cases pt <;> dsimp only <;> omega

@[rocq_alias cryptis.PreTerm.tsize_free]
theorem tsize_free {pt : PreTerm} (h : isNonFree pt = false) :
    tsize pt = match pt with
      | .op0 _ => 1
      | .op1 _ t => tsize t + 1
      | .op2 _ t₁ t₂ => tsize t₁ + tsize t₂ + 1 := by
  have hm : isMod pt = false := by simp [isNonFree] at h; exact h.1
  have hd : isDh pt = false := by simp [isNonFree] at h; exact h.2
  rw [tsize_unfold]
  unfold tsizeBody
  rw [hm, hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases pt <;> rfl

@[rocq_alias cryptis.PreTerm.tsize_mod]
theorem tsize_mod {pt : PreTerm} (h : isMod pt = true) :
    tsize pt = polySize (Frac.num (toFrac pt)) + polySize (Frac.den (toFrac pt)) + 1 := by
  rw [tsize_unfold]
  unfold tsizeBody
  rw [h]
  rfl

@[rocq_alias cryptis.PreTerm.tsize_dh]
theorem tsize_dh {pt : PreTerm} (h : isDh pt = true) :
    tsize pt = dhSize (toVec pt) + 1 := by
  rw [tsize_unfold]
  unfold tsizeBody
  rw [isMod_eq_false_of_isDh h, h]
  rfl

@[simp, rocq_alias cryptis.PreTerm.mono_size_singleton]
theorem monoSize_singleton (x : PreTerm) : monoSize {x} = tsize x := by
  simp [monoSize, monoSizeWith]

@[simp, rocq_alias cryptis.PreTerm.mono_size_disj_union]
theorem monoSize_add (m n : Multiset PreTerm) : monoSize (m + n) = monoSize m + monoSize n := by
  simp [monoSize, monoSizeWith]

@[simp, rocq_alias cryptis.PreTerm.poly_size_monoE]
theorem polySize_mono (m : Multiset PreTerm) : polySize (Poly.mono m) = monoSize m := by
  simp [polySize, polySizeWith]

@[simp, rocq_alias cryptis.PreTerm.poly_size_one]
theorem polySize_one : polySize 1 = 0 := by
  rw [← Poly.mono_zero, polySize_mono]
  simp [monoSize, monoSizeWith]

theorem monoSize_le_polySize {p : Poly PreTerm} {m : Multiset PreTerm} (hm : m ∈ Poly.monos p) :
    monoSize m ≤ polySize p := by
  have hmem : m ∈ Poly.toSMS p := Poly.mem_toSMS_iff.mpr hm
  unfold monoSize polySize polySizeWith
  rcases Multiset.mem_add.mp hmem with hp | hn
  · have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (monoSizeWith tsize) hp)
    omega
  · have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (monoSizeWith tsize) hn)
    omega

theorem tsize_le_monoSize {m : Multiset PreTerm} {x : PreTerm} (hx : x ∈ m) :
    tsize x ≤ monoSize m :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem tsize hx)

@[rocq_alias cryptis.PreTerm.tsize_vars_lt]
theorem tsize_lt_of_mem_vars {pt x : PreTerm} (hm : isMod pt = true)
    (hx : x ∈ Frac.vars (toFrac pt)) :
    tsize x < tsize pt := by
  rw [tsize_mod hm]
  rcases Finset.mem_union.mp hx with hxn | hxd
  · obtain ⟨m, hm', hxm⟩ := Poly.mem_vars_iff.mp hxn
    have h1 := tsize_le_monoSize hxm
    have h2 := monoSize_le_polySize hm'
    omega
  · obtain ⟨m, hm', hxm⟩ := Poly.mem_vars_iff.mp hxd
    have h1 := tsize_le_monoSize hxm
    have h2 := monoSize_le_polySize hm'
    omega

end PreTerm
end Cryptis
