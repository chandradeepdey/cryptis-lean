module

public import Cryptis.Core.Term
public import Cryptis.Lib.BaseLogic
public import Cryptis.Upstream.Iris.BigSepMultiset
public import Iris.HeapLang.PrimitiveLaws

/-! Minted terms.

A term is minted when all of its nonces have been created by the program. A nonce is minted once
its heap location carries the meta data `nroot.@"minted"`, which the spec of nonce creation sets.
Public terms are minted, and mintedness is persistent: a minted term stays minted. Mintedness
only depends on the nonces of a term, and the lemmas below reduce it to the parts of each kind of
term. -/

@[expose] public section
namespace Cryptis

open Iris Iris.BI Iris.HeapLang Term BigSepMultiset BigSepFinset

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

/-- All the nonces of `t` have been minted. -/
@[rocq_alias cryptis.minted]
def minted (t : Term) : IProp GF :=
  iprop([∗finset] a ∈ t.nonces, metaInfo a.loc (nroot.@"minted") ())

@[rocq_alias cryptis.Persistent_minted]
instance minted_persistent (t : Term) : Persistent (minted (GF := GF) t) := by
  unfold minted; infer_instance

@[rocq_alias cryptis.Timeless_minted]
instance minted_timeless (t : Term) : Timeless (minted (GF := GF) t) := by
  unfold minted; infer_instance

variable {t t₁ t₂ k : Term}

theorem minted_eq_forall (t : Term) :
    minted (GF := GF) t ⊣⊢ ∀ a, ⌜a ∈ t.nonces⌝ → metaInfo a.loc (nroot.@"minted") () :=
  bigSepFinset_forall

/-- `minted t` only depends on the nonces of `t`. -/
theorem minted_mono (h : t₁.nonces ⊆ t₂.nonces) : minted (GF := GF) t₂ ⊢ minted t₁ := by
  rw [(minted_eq_forall t₂).to_eq, (minted_eq_forall t₁).to_eq]
  iintro #H %a %ha
  iapply H $$ %a %(h ha)

/-- A term is minted when the terms that cover its nonces are. -/
theorem minted_iff_forall {p : Term → Prop} (h : ∀ a, a ∈ t.nonces ↔ ∃ u, p u ∧ a ∈ u.nonces) :
    minted (GF := GF) t ⊣⊢ ∀ u, ⌜p u⌝ → minted u := by
  simp only [(minted_eq_forall _).to_eq]
  constructor
  · iintro #H %u %hu %a %ha
    iapply H $$ %a %((h a).mpr ⟨u, hu, ha⟩)
  · iintro #H %a %ha
    obtain ⟨u, hu, hau⟩ := (h a).mp ha
    iapply H $$ %u %hu %a %hau

@[rocq_alias cryptis.subterm_minted]
theorem Term.Subterm.minted (h : t₁.Subterm t₂) :
    Cryptis.minted (GF := GF) t₂ -∗ Cryptis.minted t₁ :=
  entails_wand (minted_mono (nonces_subset_of_subterm h))

@[rocq_alias cryptis.minted_TInt]
theorem minted_int (n : Int) : minted (GF := GF) (int n) ⊣⊢ True := by
  rw [minted, nonces_int]
  exact bigSepFinset_empty.trans true_emp.symm

theorem minted_iff_and (h : t.nonces = t₁.nonces ∪ t₂.nonces) :
    minted (GF := GF) t ⊣⊢ minted t₁ ∧ minted t₂ :=
  (minted_iff_forall (p := fun u => u = t₁ ∨ u = t₂) fun a => by simp [h]).trans <|
    (forall_pure_or_imp _ _ _).trans (and_congr (forall_pure_eq_imp _ _) (forall_pure_eq_imp _ _))

@[rocq_alias cryptis.minted_TPair]
theorem minted_pair (t₁ t₂ : Term) : minted (GF := GF) (pair t₁ t₂) ⊣⊢ minted t₁ ∧ minted t₂ :=
  minted_iff_and (nonces_pair t₁ t₂)

@[rocq_alias cryptis.minted_TNonce]
theorem minted_nonce (a : Nonce) :
    minted (GF := GF) (nonce a) ⊣⊢ metaInfo a.loc (nroot.@"minted") () := by
  rw [minted, nonces_nonce]
  exact bigSepFinset_singleton a

@[rocq_alias cryptis.minted_TKey]
theorem minted_key (kt : KeyType) (t : Term) : minted (GF := GF) (key kt t) ⊣⊢ minted t := by
  simp [minted]

@[rocq_alias cryptis.minted_TSeal]
theorem minted_sealed (k t : Term) : minted (GF := GF) (sealed k t) ⊣⊢ minted k ∧ minted t :=
  minted_iff_and (nonces_sealed k t)

@[rocq_alias cryptis.minted_THash]
theorem minted_hash (t : Term) : minted (GF := GF) (hash t) ⊣⊢ minted t := by
  simp [minted]

@[rocq_alias cryptis.minted_TZero]
theorem minted_zero : minted (GF := GF) zero ⊣⊢ True := by
  rw [minted, nonces_zero]
  exact bigSepFinset_empty.trans true_emp.symm

@[rocq_alias cryptis.minted_TOne]
theorem minted_one : minted (GF := GF) one ⊣⊢ True := by
  rw [minted, nonces_one]
  exact bigSepFinset_empty.trans true_emp.symm

@[rocq_alias cryptis.minted_TGOne]
theorem minted_gone : minted (GF := GF) gone ⊣⊢ True := by
  rw [minted, nonces_gone]
  exact bigSepFinset_empty.trans true_emp.symm

@[rocq_alias cryptis.minted_TOpp]
theorem minted_opp (t : Term) : minted (GF := GF) (opp t) ⊣⊢ minted t := by
  simp [minted]

@[rocq_alias cryptis.minted_TInv]
theorem minted_inv (t : Term) : minted (GF := GF) (inv t) ⊣⊢ minted t := by
  simp [minted]

@[rocq_alias cryptis.minted_TGInv]
theorem minted_ginv (t : Term) : minted (GF := GF) (ginv t) ⊣⊢ minted t := by
  simp [minted]

private theorem minted_of_subset_union (h : t.nonces ⊆ t₁.nonces ∪ t₂.nonces) :
    minted t₁ ∧ minted t₂ ⊢ minted (GF := GF) t := by
  simp only [(minted_eq_forall _).to_eq]
  iintro #H %a %ha
  rcases Finset.mem_union.mp (h ha) with h₁ | h₂
  · icases H with ⟨H, -⟩; iapply H $$ %a %h₁
  · icases H with ⟨-, H⟩; iapply H $$ %a %h₂

@[rocq_alias cryptis.all_minted_TSum]
theorem minted_add_intro (t₁ t₂ : Term) : minted t₁ ∧ minted t₂ ⊢ minted (GF := GF) (add t₁ t₂) :=
  minted_of_subset_union (nonces_add_subset t₁ t₂)

@[rocq_alias cryptis.all_minted_TMul]
theorem minted_mul_intro (t₁ t₂ : Term) : minted t₁ ∧ minted t₂ ⊢ minted (GF := GF) (mul t₁ t₂) :=
  minted_of_subset_union (nonces_mul_subset t₁ t₂)

@[rocq_alias cryptis.all_minted_TGMul]
theorem minted_gmul_intro (t₁ t₂ : Term) : minted t₁ ∧ minted t₂ ⊢ minted (GF := GF) (gmul t₁ t₂) :=
  minted_of_subset_union (nonces_gmul_subset t₁ t₂)

@[rocq_alias cryptis.all_minted_TExp]
theorem minted_exp_intro (t₁ t₂ : Term) : minted t₁ ∧ minted t₂ ⊢ minted (GF := GF) (t₁.exp t₂) :=
  minted_of_subset_union (nonces_exp_subset t₁ t₂)

@[rocq_alias cryptis.minted_atoms]
theorem minted_atoms (t : Term) :
    minted (GF := GF) t ⊣⊢ [∗finset] u ∈ t.atoms, minted u :=
  (minted_iff_forall fun a => by simp [nonces_eq_biUnion_atoms t]).trans bigSepFinset_forall.symm

@[rocq_alias cryptis.minted_TExp]
theorem minted_exp (hd : t₁.isDh = false) (hz : toFrac t₂ ≠ 0) :
    minted (GF := GF) (t₁.exp t₂) ⊣⊢ minted t₁ ∧ minted t₂ :=
  minted_iff_and (nonces_exp hd hz)

@[rocq_alias cryptis.minted_dh]
theorem minted_dh {k t : Term} (hne : toFrac (log k t) ≠ 0) :
    minted (GF := GF) t ⊢ minted k ∧ ∀ x, ⌜x ∈ Frac.vars (toFrac (log k t))⌝ → minted x := by
  iintro #H
  isplit
  · iapply (Subterm.of_log_ne_zero hne).minted $$ H
  · iintro %x %hx
    iapply (Subterm.of_mem_atoms_log (mem_atoms_iff.mpr hx)).minted $$ H

@[rocq_alias cryptis.minted_nonces_of_term]
theorem minted_iff_nonces (t : Term) :
    minted (GF := GF) t ⊣⊢ [∗finset] a ∈ t.nonces, minted (nonce a) :=
  bigSepFinset_congr fun a _ => (minted_nonce a).symm

@[rocq_alias cryptis.minted_of_list]
theorem minted_ofList (ts : List Term) :
    minted (GF := GF) (Spec.ofList ts) ⊣⊢ [∗list] u ∈ ts, minted u := by
  induction ts with
  | nil => exact (minted_int 0).trans true_emp
  | cons t ts ih => exact (minted_pair _ _).trans <| (and_congr .rfl ih).trans persistent_and_sep

theorem minted_ofList_nil : minted (GF := GF) (Spec.ofList []) = iprop(True) :=
  (minted_int 0).to_eq

theorem minted_ofList_singleton (t : Term) : minted (GF := GF) (Spec.ofList [t]) = minted t :=
  ((minted_pair _ _).trans <| (and_congr .rfl (minted_int 0)).trans and_true).to_eq

theorem minted_ofList_cons_cons (t₁ t₂ : Term) (ts : List Term) :
    minted (GF := GF) (Spec.ofList (t₁ :: t₂ :: ts)) =
      iprop(minted t₁ ∧ minted (Spec.ofList (t₂ :: ts))) :=
  (minted_pair _ _).to_eq

@[rocq_alias cryptis.minted_to_list]
theorem minted_of_toList_eq_some {ts : List Term} (h : Spec.toList t = some ts) :
    minted (GF := GF) t -∗ [∗list] u ∈ ts, minted u := by
  rw [Spec.toList_eq_some_iff.mp h]
  exact entails_wand (minted_ofList ts).1

@[rocq_alias cryptis.minted_Tag]
theorem minted_ofNamespace (N : Namespace) : ⊢ minted (GF := GF) (ofNamespace N) :=
  true_emp.2.trans (minted_int _).2

@[rocq_alias cryptis.minted_tag]
theorem minted_tag (N : Namespace) (t : Term) :
    minted (GF := GF) (Spec.tag (ofNamespace N) t) ⊣⊢ minted t := by
  simp [minted, Spec.tag, ofNamespace]

@[rocq_alias cryptis.minted_pkey]
theorem minted_pkey (t : Term) : minted (GF := GF) (Spec.pkey t) ⊣⊢ minted t := by
  cases t with
  | key kt _ => cases kt <;> simp [Spec.pkey, minted]
  | _ => simp [Spec.pkey]

@[rocq_alias cryptis.minted_aenc, rocq_alias cryptis.minted_senc,
  rocq_alias cryptis.minted_sign]
theorem minted_coe_key {F : Functionality} (k : Key F) : minted (GF := GF) k ⊣⊢ minted k.seed :=
  minted_key _ _

@[rocq_alias cryptis.minted_skey]
theorem minted_skey (t : Term) : minted (GF := GF) (Spec.skey t) ⊣⊢ minted t := by
  cases t with
  | key kt _ => cases kt <;> simp [Spec.skey, minted]
  | _ => simp [Spec.skey]

@[rocq_alias cryptis.minted_open_key]
theorem minted_openKey {k₁ k₂ : Term} (h : Spec.openKey k₁ = some k₂) :
    minted (GF := GF) k₁ ⊣⊢ minted k₂ := by
  cases k₁ with
  | key kt t => cases kt <;> simp [Spec.openKey] at h <;> subst h <;> simp [minted]
  | _ => simp [Spec.openKey] at h

end Cryptis
