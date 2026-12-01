module

public import Cryptis.Tactics

/-! Diffie–Hellman key shares.

A Diffie–Hellman share `g.exp a` has a single atom exponent, which is what `dhKeyShare` says, and a
shared secret `g.exp (a.mul b)` has two. If the owner of a seed `a` consents to publishing only
exponentials that are shares (`expPred a t ↔ ▷ □ dhKeyShare t`), then the share of `a` is public,
and the secret is public only if `a` or `b` is.

- `dhSeed P a` says that `a` is such a seed, that it stays secret forever, and that its published
  shares satisfy the invariant `P`.
- Seeds with conditional secrecy: the same facts for a seed whose owner decides when it is public.
- `HL.mkDH` generates a seed. -/

@[expose] public section
namespace Cryptis

open Iris Iris.BI Iris.HeapLang Iris.ProofMode Term BigSepFinset

/-! ### Pure facts about shares -/

private theorem single_atoms {x : Term} (nx : x.isMod = false) :
    ∀ y ∈ ({x} : Multiset Term), y.isMod = false := by
  intro y hy; rw [Multiset.mem_singleton.mp hy]; exact nx

private theorem exp_single (k : Term) {x : Term} (nx : x.isMod = false) :
    k.exp x = expMono k {x} := by
  rw [expMono]
  congr 1
  apply Term.toFrac_injective
  rw [toFrac_ofPoly_mono (single_atoms nx), toFrac_of_not_isMod nx, Frac.var, Poly.mono_singleton]

private theorem mono_mem_monos (ν : Multiset Term) :
    ν ∈ Poly.monos (Frac.num (Frac.ofPoly (Poly.mono ν))) := by
  rw [Frac.num_ofPoly, Poly.monos_mono]; exact Finset.mem_singleton_self ν

private theorem ofPoly_mono_injective {μ ν : Multiset Term}
    (h : Frac.ofPoly (Poly.mono μ) = Frac.ofPoly (Poly.mono ν)) : μ = ν := by
  have hp := Frac.ofPoly_injective h
  have h1 : μ ∈ Poly.monos (Poly.mono μ) := by rw [Poly.monos_mono]; exact Finset.mem_singleton_self μ
  rw [hp, Poly.monos_mono, Finset.mem_singleton] at h1
  exact h1

private theorem ofPoly_mono_ne_zero (ν : Multiset Term) :
    Frac.ofPoly (Poly.mono ν) ≠ 0 := by
  intro h
  have := congrArg Frac.num h
  rw [Frac.num_ofPoly, Frac.num_zero] at this
  exact Poly.mono_ne_zero ν this

@[rocq_alias cryptis.log_TExp_single]
theorem log_exp_single {g x : Term} (gD : g.isDh = false) (nx : x.isMod = false) :
    {x} ∈ Poly.monos (Frac.num (toFrac (log g (g.exp x)))) := by
  rw [exp_single g nx, toFrac_log_expMono gD (single_atoms nx)]
  simp only [↓reduceIte]
  exact mono_mem_monos {x}

@[rocq_alias cryptis.log_TExp_pair]
theorem log_exp_pair {g a b : Term}
    (gD : g.isDh = false) (na : a.isMod = false) (nb : b.isMod = false) :
    {a, b} ∈ Poly.monos (Frac.num (toFrac (log g (g.exp (a.mul b))))) := by
  have hab : ∀ y ∈ ({a, b} : Multiset Term), y.isMod = false := by
    intro y hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hmul : a.mul b = Term.ofFrac (Frac.ofPoly (Poly.mono {a, b})) := by
    apply Term.toFrac_injective
    rw [toFrac_mul, toFrac_ofPoly_mono hab, toFrac_of_not_isMod na, toFrac_of_not_isMod nb,
      Frac.var, Frac.var, ← Frac.ofPoly_mul, ← Poly.mono_singleton a, ← Poly.mono_singleton b,
      ← Poly.mono_add]
    simp [Multiset.insert_eq_cons]
  rw [hmul]
  change {a, b} ∈ Poly.monos (Frac.num (toFrac (log g (expMono g {a, b}))))
  rw [toFrac_log_expMono gD hab]
  simp only [↓reduceIte]
  exact mono_mem_monos {a, b}

private theorem nonce_ne_exp {g : Term} (a : Nonce) (gD : g.isDh = false) :
    (a : Term) ≠ g.exp a := by
  intro h
  have h1 := toFrac_log_expMono (k := g) (k' := g) (ν := {(a : Term)}) gD (single_atoms rfl)
  rw [← exp_single g (rfl : (a : Term).isMod = false), ← h, toFrac_log_of_not_isDh rfl] at h1
  simp only [↓reduceIte] at h1
  split_ifs at h1 with hga
  · have h0 : Frac.ofPoly (Poly.mono (0 : Multiset Term)) = Frac.ofPoly (Poly.mono {(a : Term)}) := by
      simpa [Poly.mono_zero, Frac.ofPoly_one] using h1
    have := ofPoly_mono_injective h0
    exact Multiset.singleton_ne_zero (a : Term) this.symm
  · exact ofPoly_mono_ne_zero {(a : Term)} h1.symm

private theorem share_mono {k : Term} {μ : Multiset Term}
    (kD : k.isDh = false) (μA : ∀ x ∈ μ, x.isMod = false)
    (h : ∃ k' x : Term, k'.isDh = false ∧ x.isMod = false ∧ expMono k μ = k'.exp x) :
    ∃ x, μ = {x} := by
  obtain ⟨k', x, k'D, nx, he⟩ := h
  refine ⟨x, ?_⟩
  have h1 := toFrac_log_expMono (k := k) (k' := k) kD μA
  rw [he, exp_single k' nx, toFrac_log_expMono k'D (single_atoms nx)] at h1
  simp only [↓reduceIte] at h1
  split_ifs at h1 with hkk'
  · exact (ofPoly_mono_injective h1).symm
  · exact absurd h1.symm (ofPoly_mono_ne_zero μ)

private theorem share_pair {k a b : Term} {μ : Multiset Term}
    (kD : k.isDh = false) (μA : ∀ x ∈ μ, x.isMod = false) (hab : ({a, b} : Multiset Term) ≤ μ) :
    ¬ ∃ k' x : Term, k'.isDh = false ∧ x.isMod = false ∧ expMono k μ = k'.exp x := by
  intro h
  obtain ⟨x, rfl⟩ := share_mono kD μA h
  have := Multiset.card_le_card hab
  simp at this

/-! ### Diffie–Hellman seeds and shares -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
variable {g a b t : Term}
local bi (IProp GF)

/-- `t` is a Diffie–Hellman share: a non-DH base raised to a single non-modular exponent. -/
@[rocq_alias cryptis.dh_key_share]
def dhKeyShare (t : Term) : IProp GF :=
  iprop(⌜∃ k x : Term, k.isDh = false ∧ x.isMod = false ∧ t = k.exp x⌝)

instance dhKeyShare_persistent (t : Term) : Persistent (dhKeyShare (GF := GF) t) := by
  unfold dhKeyShare; infer_instance

/-- `t` is a share that satisfies `P`. -/
@[rocq_alias cryptis.dh_publ]
def dhPubl (P : Term → IProp GF) (t : Term) : IProp GF := iprop(dhKeyShare t ∧ P t)

/-- `a` is a secret Diffie–Hellman seed whose published exponentials are shares that satisfy
`P`. -/
@[rocq_alias cryptis.dh_seed]
noncomputable def dhSeed (P : Term → IProp GF) (a : Term) : IProp GF :=
  iprop(minted a ∧ ⌜a.isMod = false⌝ ∧ □ (isPublic a ↔ ▷ False) ∧
    □ (∀ t, expPred a t ↔ ▷ □ dhPubl P t) ∧ □ (∀ t, expPred (Term.inv a) t ↔ ▷ False))

instance dhSeed_persistent (P : Term → IProp GF) (a : Term) : Persistent (dhSeed P a) := by
  unfold dhSeed; infer_instance

variable {P : Term → IProp GF}

@[rocq_alias cryptis.dh_seed_elim0]
theorem dhSeed_not_isPublic : dhSeed P a -∗ isPublic a -∗ ▷ False := by
  unfold dhSeed
  iintro ⟨-, -, ⟨#Ha, -⟩, -⟩ #Hp
  iapply Ha $$ Hp

@[rocq_alias cryptis.dh_seed_elim1]
theorem dhSeed_isPublic_dh_share (gD : g.isDh = false) :
    dhSeed P a -∗ isPublic (g.exp a) -∗ ▷ P (g.exp a) := by
  iintro #Ha #Hp
  ihave %na : ⌜a.isMod = false⌝ $$ [Ha]
  · unfold dhSeed; icases Ha with ⟨-, %na, -⟩; ipureintro; exact na
  have hlog := log_exp_single gD na
  have haa : a ∈ ({a} : Multiset Term) := Multiset.mem_singleton_self a
  icases isPublic_inv_same hlog haa $$ Hp with (#Hc | ⟨%μ, %haμ, %hμa, #He⟩)
  · ihave H := dhSeed_not_isPublic $$ Ha Hc
    inext; iexfalso; iexact H
  · have hμ : μ = {a} := by
      ext z
      have hle := Multiset.le_iff_count.mp hμa z
      by_cases hz : z = a
      · subst hz
        have hpos : 0 < Multiset.count z μ := Multiset.count_pos.mpr haμ
        simp only [Multiset.count_singleton_self] at hle ⊢
        omega
      · simp only [Multiset.count_singleton, ite_eq_right_iff.mpr (fun h => absurd h hz)] at hle ⊢
        omega
    rw [hμ, ← exp_single g na]
    unfold dhSeed dhPubl
    icases Ha with ⟨-, -, -, #Hdh, -⟩
    icases Hdh $$ %(g.exp a) with ⟨#Hdh, -⟩
    ihave #H := Hdh $$ He
    inext
    icases H with ⟨-, #HP⟩
    iexact HP

@[rocq_alias cryptis.dh_seed_elim2]
theorem dhSeed_isPublic_dh_secret (gD : g.isDh = false) :
    dhSeed P a -∗ dhSeed P b -∗ isPublic (g.exp (a.mul b)) -∗ ▷ False := by
  iintro #Ha #Hb #Hp
  ihave %na : ⌜a.isMod = false⌝ $$ [Ha]
  · unfold dhSeed; icases Ha with ⟨-, %na, -⟩; ipureintro; exact na
  ihave %nb : ⌜b.isMod = false⌝ $$ [Hb]
  · unfold dhSeed; icases Hb with ⟨-, %nb, -⟩; ipureintro; exact nb
  have hlog := log_exp_pair gD na nb
  have hne : ({a, b} : Multiset Term) ≠ 0 := by rw [Multiset.insert_eq_cons]; exact fun h => Multiset.cons_ne_zero h
  icases isPublic_inv_dh hlog le_rfl hne $$ Hp with ⟨%c, %hc, (#Hpc | ⟨%μ, %habμ, %hμab, #He⟩)⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · iapply dhSeed_not_isPublic $$ Ha Hpc
    · iapply dhSeed_not_isPublic $$ Hb Hpc
  · ihave #Hks : ▷ □ dhPubl P (expMono g μ) $$ [Ha Hb He]
    · unfold dhSeed
      icases Ha with ⟨-, -, -, #Hda, -⟩
      icases Hb with ⟨-, -, -, #Hdb, -⟩
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · icases Hda $$ %(expMono g μ) with ⟨#H, -⟩; iapply H $$ He
      · icases Hdb $$ %(expMono g μ) with ⟨#H, -⟩; iapply H $$ He
    unfold dhPubl dhKeyShare
    inext
    icases Hks with ⟨%hks, -⟩
    have μA : ∀ y ∈ μ, y.isMod = false := by
      intro y hy
      have := Multiset.mem_of_le hμab hy
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    exact absurd hks (share_pair gD μA habμ)

@[rocq_alias cryptis.dh_public_TExp]
theorem isPublic_dh_share_of_dhSeed (gD : g.isDh = false) :
    minted g -∗ dhSeed P a -∗ ▷ □ P (g.exp a) -∗ isPublic (g.exp a) := by
  iintro #Hg #Ha #HP
  unfold dhSeed dhPubl dhKeyShare
  icases Ha with ⟨#Hm, %na, ⟨#Hs, -⟩, #He, -⟩
  iapply (isPublic_exp_iff gD na).mpr
  isplit
  · iexact Hg
  isplit
  · iexact Hm
  isplit
  · iright
    icases He $$ %(g.exp a) with ⟨-, #He⟩
    iapply He
    inext; imodintro; isplit
    · ipureintro; exact ⟨g, a, gD, na, rfl⟩
    · iexact HP
  · imodintro; iintro #Hp
    iapply isPublic_of_later_false $$ Hg
    iapply Hs $$ Hp

/-! ### Seeds with conditional secrecy -/

omit [CryptisGS GF] in
@[rocq_alias cryptis.dh_key_share_pair]
theorem dhKeyShare_pair {k a b : Term} {μ : Multiset Term}
    (kD : k.isDh = false) (μA : ∀ x ∈ μ, x.isMod = false) (hab : ({a, b} : Multiset Term) ≤ μ) :
    dhKeyShare (GF := GF) (expMono k μ) ⊢ False := by
  unfold dhKeyShare
  iintro %hks
  ipureintro
  exact share_pair kD μA hab hks

@[rocq_alias cryptis.public_dh_share]
theorem isPublic_dh_share (gD : g.isDh = false) (na : a.isMod = false) :
    isPublic g -∗ minted a -∗ □ (∀ t, expPred a t ↔ ▷ □ dhKeyShare t) -∗
      isPublic (g.exp a) := by
  iintro #Hg #Hm #He
  iapply (isPublic_exp_iff gD na).mpr
  isplit
  · iapply isPublic_minted $$ Hg
  isplit
  · iexact Hm
  isplit
  · iright
    icases He $$ %(g.exp a) with ⟨-, #He⟩
    iapply He
    unfold dhKeyShare
    inext; imodintro; ipureintro
    exact ⟨g, a, gD, na, rfl⟩
  · iintro !> -; iexact Hg

@[rocq_alias cryptis.public_dh_secret1]
theorem isPublic_dh_secret (gD : g.isDh = false) (na : a.isMod = false) (nb : b.isMod = false) :
    isPublic g -∗ minted a -∗ minted b -∗ □ (∀ t, expPred a t ↔ ▷ □ dhKeyShare t) -∗
      □ (∀ t, expPred b t ↔ ▷ □ dhKeyShare t) -∗ isPublic a ∨ isPublic b -∗
      isPublic (g.exp (a.mul b)) := by
  iintro #Hg #Hma #Hmb #Hea #Heb (#H | #H)
  · have hmul : g.exp (a.mul b) = (g.exp b).exp a := by
      apply Term.preVec_injective; simp only [Term.preVec_exp, Term.preFrac_mul]
      exact mul_smul a.preFrac b.preFrac g.preVec
    rw [hmul]
    iapply isPublic_exp $$ [] H
    iapply isPublic_dh_share gD nb $$ Hg Hmb Heb
  · have hmul : g.exp (a.mul b) = (g.exp a).exp b := by
      apply Term.preVec_injective; simp only [Term.preVec_exp, Term.preFrac_mul]
      rw [_root_.mul_comm]; exact mul_smul b.preFrac a.preFrac g.preVec
    rw [hmul]
    iapply isPublic_exp $$ [] H
    iapply isPublic_dh_share gD na $$ Hg Hma Hea

@[rocq_alias cryptis.public_dh_secret_gen2]
theorem isPublic_dh_secret_inv_of_le {k : Term} {ν : Multiset Term}
    (hν : ν ∈ Poly.monos (Frac.num (toFrac (log k t)))) (hab : ({a, b} : Multiset Term) ≤ ν) :
    □ (∀ u, expPred a u ↔ ▷ □ dhKeyShare u) -∗ □ (∀ u, expPred b u ↔ ▷ □ dhKeyShare u) -∗
      isPublic t -∗ isPublic a ∨ isPublic b := by
  have nr : toFrac (log k t) ≠ 0 := by
    intro h0; rw [h0, Frac.num_zero, Poly.monos_zero] at hν; exact Finset.notMem_empty _ hν
  have kD : k.isDh = false := not_isDh_of_log_ne_zero nr
  have νA : ∀ y ∈ ν, y.isMod = false := by
    intro y hy
    have hmem : y ∈ (log k t).atoms := by
      rw [mem_atoms_iff]
      exact Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hν, hy⟩)
    exact not_isMod_of_mem_atoms hmem
  have hmem_var (c : Term) (hc : c ∈ ({a, b} : Multiset Term)) : c ∈ (log k t).toFrac.vars :=
    Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hν, Multiset.mem_of_le hab hc⟩)
  iintro #Ha #Hb #Hp
  ihave #Hm := isPublic_minted $$ Hp
  ihave ⟨-, #Hmv⟩ := minted_dh nr $$ Hm
  ihave #Hma := Hmv $$ %a %(hmem_var a (by simp))
  ihave #Hmb := Hmv $$ %b %(hmem_var b (by simp))
  ihave Hdisj : ◇ (isPublic a ∨ isPublic b) $$ [Ha Hb Hp]
  · have hne : ({a, b} : Multiset Term) ≠ 0 := by rw [Multiset.insert_eq_cons]; exact fun h => Multiset.cons_ne_zero h
    icases isPublic_inv_dh hν hab hne $$ Hp with ⟨%c, %hc, (#Hpc | ⟨%μ, %habμ, %hμν, #He⟩)⟩
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · imodintro; ileft; iexact Hpc
      · imodintro; iright; iexact Hpc
    · have μA : ∀ y ∈ μ, y.isMod = false := fun y hy => νA y (Multiset.mem_of_le hμν hy)
      ihave #Hks : ▷ □ dhKeyShare (expMono k μ) $$ [Ha Hb He]
      · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · icases Ha $$ %(expMono k μ) with ⟨#H, -⟩; iapply H $$ He
        · icases Hb $$ %(expMono k μ) with ⟨#H, -⟩; iapply H $$ He
      unfold dhKeyShare
      icases Hks with >%hks
      iexfalso; ipureintro; exact share_pair kD μA habμ hks
  icases Hdisj with (#H | #H)
  · ileft; iapply isPublic_except0 $$ Hma H
  · iright; iapply isPublic_except0 $$ Hmb H

@[rocq_alias cryptis.public_dh_secret_gen]
theorem isPublic_dh_secret_elim_of_le {k : Term} {ν : Multiset Term}
    (hν : ν ∈ Poly.monos (Frac.num (toFrac (log k t)))) (hab : ({a, b} : Multiset Term) ≤ ν)
    (Q : IProp GF) :
    □ (isPublic a ↔ Q) -∗ □ (∀ u, expPred a u ↔ ▷ □ dhKeyShare u) -∗ □ (isPublic b ↔ Q) -∗
      □ (∀ u, expPred b u ↔ ▷ □ dhKeyShare u) -∗ (isPublic t → Q) := by
  iintro #Hsa #Ha #Hsb #Hb #Hp
  icases isPublic_dh_secret_inv_of_le hν hab $$ Ha Hb Hp with (#H | #H)
  · icases Hsa with ⟨#Hsa, -⟩; iapply Hsa $$ H
  · icases Hsb with ⟨#Hsb, -⟩; iapply Hsb $$ H

@[rocq_alias cryptis.public_dh_secret2]
theorem isPublic_dh_secret_inv (gD : g.isDh = false) (na : a.isMod = false) (nb : b.isMod = false) :
    □ (∀ t, expPred a t ↔ ▷ □ dhKeyShare t) -∗ □ (∀ t, expPred b t ↔ ▷ □ dhKeyShare t) -∗
      isPublic (g.exp (a.mul b)) -∗ isPublic a ∨ isPublic b :=
  isPublic_dh_secret_inv_of_le (log_exp_pair gD na nb) le_rfl

@[rocq_alias cryptis.public_dh_secret']
theorem isPublic_dh_secret_elim (gD : g.isDh = false) (na : a.isMod = false) (nb : b.isMod = false)
    (Q : IProp GF) :
    □ (isPublic a ↔ Q) -∗ □ (∀ t, expPred a t ↔ ▷ □ dhKeyShare t) -∗ □ (isPublic b ↔ Q) -∗
      □ (∀ t, expPred b t ↔ ▷ □ dhKeyShare t) -∗
      (isPublic (g.exp (a.mul b)) → Q) :=
  isPublic_dh_secret_elim_of_le (log_exp_pair gD na nb) le_rfl Q

namespace HL

/-- Generate a Diffie–Hellman seed. -/
@[rocq_alias cryptis.mk_dh]
def mkDH : Val := mkNonce

@[rocq_alias cryptis.wp_mk_dh]
theorem wp_mkDH (T : Finset Term) (gD : g.isDh = false) (Ψ : Val → IProp GF) :
    cryptisCtx -∗ minted g -∗ □ (∀ t, ⌜t ∈ T⌝ -∗ minted t) -∗
    (∀ a : Nonce, minted (a : Term) -∗ dhSeed P a -∗ termToken (a : Term) ⊤ -∗
      termToken (g.exp a) ⊤ -∗
      ⌜∀ t ∈ T, ∀ t' : Term, t'.Subterm t → (a : Term) ≠ Term.inv t'⌝ -∗
      Ψ (encode (a : Term))) -∗
    WP hl(&mkDH #()) {{ Ψ }} := by
  iintro #Hctx #Hg #HT Hpost
  unfold mkDH
  iapply wp_mkNonce_freshN T (fun _ => iprop(False)) (dhPubl P) (fun a => {(a : Term), g.exp a})
    $$ Hctx [] [] [Hpost]
  · iintro %t %ht; iapply HT $$ %t %ht
  · iintro %a
    iapply bigSepFinset_forall.mpr
    iintro %t %ht !>
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · isplit <;> iintro #H <;> iexact H
    · have hnz : toFrac (a : Term) ≠ 0 := by
        rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _
      rw [(minted_exp gD hnz).to_eq]
      isplit
      · iintro #H; isplit; iexact Hg; iexact H
      · iintro ⟨-, #H⟩; iexact H
  · simp only [intuitionistically_false.to_eq]
    iintro %a %hfresh #Hm #Hp #He #Hinv Htok
    have hne : (a : Term) ∉ ({g.exp a} : Finset Term) := by
      simp [nonce_ne_exp a gD]
    icases (bigSepFinset_insert hne).mp $$ Htok with ⟨Ta, Tg⟩
    iapply Hpost $$ %a Hm [] Ta [Tg]
    · unfold dhSeed
      rw [show (a : Term).inv = ((Term.E.ofTerm (a : Term))⁻¹ : Term.E).val from rfl]
      iframe Hm Hp He Hinv
      ipureintro; rfl
    · iapply (bigSepFinset_singleton _).mp $$ Tg
    ipureintro
    rintro t ht t' hsub h
    have hinv_a : Term.inv (a : Term) = t' := by
      have := congrArg Term.inv h
      have hk : Term.inv (Term.inv t') = t' := by
        apply Term.toFrac_injective; simp
      rwa [hk] at this
    have ha_mem : (a : Term) ∈ (Term.inv (a : Term)).atoms := by
      rw [mem_atoms_iff, toFrac_inv, Frac.vars_inv, ← mem_atoms_iff, atoms_of_not_isMod rfl]
      exact Finset.mem_singleton_self _
    rw [hinv_a] at ha_mem
    exact hfresh t ht (Subterm.of_mem_atoms ha_mem .refl |>.trans hsub)

end HL

end Cryptis
