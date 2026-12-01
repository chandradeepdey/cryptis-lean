module

public import Cryptis.Core.Term.TSize
public import Cryptis.Core.Term.Nonces

/-! Subterms.

The immediate subterms of a field term are its atoms, and those of a Diffie–Hellman term are its
bases and the atoms of their logarithms. `subterm_nonce_iff` links the relation to `Term.nonces`,
and `log_small` / `log_fresh` bound the atoms that can occur in a logarithm. -/

@[expose] public section
namespace Cryptis

/-- `Subterm t₁ t₂`: `t₁` occurs in `t₂`. -/
@[rocq_alias cryptis.subterm]
inductive Term.Subterm (t : Term) : Term → Prop where
  | refl : Subterm t t
  | pairLeft {t₁ t₂ : Term} : Subterm t t₁ → Subterm t (.pair t₁ t₂)
  | pairRight {t₁ t₂ : Term} : Subterm t t₂ → Subterm t (.pair t₁ t₂)
  | key {kt : KeyType} {t' : Term} : Subterm t t' → Subterm t (.key kt t')
  | sealedLeft {k t' : Term} : Subterm t k → Subterm t (.sealed k t')
  | sealedRight {k t' : Term} : Subterm t t' → Subterm t (.sealed k t')
  | hash {t' : Term} : Subterm t t' → Subterm t (.hash t')
  | atom {t' t'' : Term} : t'' ∈ t'.atoms → Subterm t t'' → Subterm t t'
  | logBase {t' k : Term} : Term.toFrac (Term.log k t') ≠ 0 → Subterm t k → Subterm t t'
  | logAtom {t' k t'' : Term} : t'' ∈ (Term.log k t').atoms → Subterm t t'' → Subterm t t'

attribute [rocq_alias cryptis.STRefl] Term.Subterm.refl
attribute [rocq_alias cryptis.STPair1] Term.Subterm.pairLeft
attribute [rocq_alias cryptis.STPair2] Term.Subterm.pairRight
attribute [rocq_alias cryptis.STKey] Term.Subterm.key
attribute [rocq_alias cryptis.STSeal1] Term.Subterm.sealedLeft
attribute [rocq_alias cryptis.STSeal2] Term.Subterm.sealedRight
attribute [rocq_alias cryptis.STHash] Term.Subterm.hash
attribute [rocq_alias cryptis.STAtom] Term.Subterm.atom
attribute [rocq_alias cryptis.STLogBase] Term.Subterm.logBase
attribute [rocq_alias cryptis.STLogAtom] Term.Subterm.logAtom

namespace Term

namespace Subterm

attribute [refl] refl

@[trans]
theorem trans {t₁ t₂ t₃ : Term} (h₁ : Subterm t₁ t₂) (h₂ : Subterm t₂ t₃) : Subterm t₁ t₃ := by
  induction h₂ with
  | refl => exact h₁
  | pairLeft _ ih => exact pairLeft ih
  | pairRight _ ih => exact pairRight ih
  | key _ ih => exact key ih
  | sealedLeft _ ih => exact sealedLeft ih
  | sealedRight _ ih => exact sealedRight ih
  | hash _ ih => exact hash ih
  | atom hu _ ih => exact atom hu ih
  | logBase hne _ ih => exact logBase hne ih
  | logAtom hu _ ih => exact logAtom hu ih

@[rocq_alias cryptis.subterm_refl, rocq_alias cryptis.subterm_trans]
instance : IsPreorder Term Subterm where
  refl _ := refl
  trans _ _ _ := trans

@[rocq_alias cryptis.subterm_atoms]
theorem of_mem_atoms {t b u : Term} (hu : u ∈ b.atoms) (h : Subterm t u) : Subterm t b :=
  atom hu h

@[rocq_alias cryptis.subterm_log]
theorem of_mem_atoms_log {x k t : Term} (hx : x ∈ (log k t).atoms) : Subterm x t :=
  logAtom hx refl

@[rocq_alias cryptis.subterm_log_base]
theorem of_log_ne_zero {k t : Term} (hne : toFrac (log k t) ≠ 0) : Subterm k t :=
  logBase hne refl

end Subterm

private theorem log_ne_zero_of_mem_atoms {x k t : Term} (hx : x ∈ (log k t).atoms) :
    toFrac (log k t) ≠ 0 := by
  intro h0
  rw [mem_atoms_iff, h0, Frac.vars_zero] at hx
  exact Finset.notMem_empty _ hx

@[rocq_alias cryptis.subterm_nonces_of_term]
theorem nonces_subset_of_subterm {t₁ t₂ : Term} (h : Subterm t₁ t₂) : t₁.nonces ⊆ t₂.nonces := by
  induction h with
  | refl => exact subset_rfl
  | pairLeft _ ih => exact ih.trans (by simp)
  | pairRight _ ih => exact ih.trans (by simp)
  | key _ ih => exact ih.trans (by simp)
  | sealedLeft _ ih => exact ih.trans (by simp)
  | sealedRight _ ih => exact ih.trans (by simp)
  | hash _ ih => exact ih.trans (by simp)
  | @atom t' t'' hu _ ih =>
    intro a ha
    rw [nonces_eq_biUnion_atoms t']
    exact Finset.mem_biUnion.mpr ⟨t'', hu, ih ha⟩
  | @logBase t' k hne _ ih =>
    intro a ha
    exact (mem_nonces_iff_log a t').mpr ⟨k, hne, .inl (ih ha)⟩
  | @logAtom t' k t'' hu _ ih =>
    intro a ha
    exact (mem_nonces_iff_log a t').mpr
      ⟨k, log_ne_zero_of_mem_atoms hu, .inr ⟨t'', hu, ih ha⟩⟩

@[rocq_alias cryptis.nonces_of_termP]
theorem subterm_nonce_iff (a : Nonce) (t : Term) : Subterm (.nonce a) t ↔ a ∈ t.nonces := by
  constructor
  · intro h
    exact nonces_subset_of_subterm h (by simp)
  · refine tsizeRec (motive := fun t => a ∈ t.nonces → Subterm (.nonce a) t) (fun t ih ha => ?_) t
    cases hm : t.isMod
    · cases hd : t.isDh
      · cases t with
        | int _ => simp at ha
        | pair t₁ t₂ =>
          simp only [nonces_pair, Finset.mem_union] at ha
          rcases ha with h | h
          · exact .pairLeft (ih t₁ (by simp) h)
          · exact .pairRight (ih t₂ (by simp) h)
        | nonce a' =>
          simp only [nonces_nonce, Finset.mem_singleton] at ha
          subst ha; exact .refl
        | key kt t' =>
          simp only [nonces_key] at ha
          exact .key (ih t' (by simp) ha)
        | sealed k t' =>
          simp only [nonces_sealed, Finset.mem_union] at ha
          rcases ha with h | h
          · exact .sealedLeft (ih k (by simp) h)
          · exact .sealedRight (ih t' (by simp) h)
        | hash t' =>
          simp only [nonces_hash] at ha
          exact .hash (ih t' (by simp) ha)
        | nonFree pt _ hnf =>
          simp only [isMod, isDh, unfold] at hm hd
          simp [PreTerm.isNonFree, hm, hd] at hnf
      · obtain ⟨k, hne, hcase⟩ := (mem_nonces_iff_log a t).mp ha
        obtain ⟨hLk, hLa⟩ := tsize_log_lt k t hd hne
        rcases hcase with hak | ⟨y, hy, hay⟩
        · exact .logBase hne (ih k hLk hak)
        · exact .logAtom hy (ih y (hLa y hy) hay)
    · rw [nonces_eq_biUnion_atoms] at ha
      obtain ⟨y, hy, hay⟩ := Finset.mem_biUnion.mp ha
      exact .atom hy (ih y (tsize_atoms_lt hm hy) hay)

@[rocq_alias cryptis.subterm_tsize]
theorem tsize_le_of_subterm {t₁ t₂ : Term} (h : Subterm t₁ t₂) : t₁.tsize ≤ t₂.tsize := by
  induction h with
  | refl => exact le_rfl
  | pairLeft _ ih => simp; omega
  | pairRight _ ih => simp; omega
  | key _ ih => simp; omega
  | sealedLeft _ ih => simp; omega
  | sealedRight _ ih => simp; omega
  | hash _ ih => simp; omega
  | @atom t' t'' hu _ ih =>
    cases hm : t'.isMod
    · rw [atoms_of_not_isMod hm, Finset.mem_singleton] at hu
      subst hu; exact ih
    · have := tsize_atoms_lt hm hu; omega
  | @logBase t' k hne _ ih =>
    have := (tsize_log_le k t' hne).1; omega
  | @logAtom t' k t'' hu _ ih =>
    have := (tsize_log_le k t' (log_ne_zero_of_mem_atoms hu)).2 t'' hu; omega

@[rocq_alias cryptis.log_small]
theorem not_mem_atoms_log_of_tsize_lt {h k t : Term} (hlt : t.tsize < h.tsize) :
    h ∉ (log k t).atoms := fun hm =>
  Nat.not_lt.mpr (tsize_le_of_subterm (.of_mem_atoms_log hm)) hlt

@[rocq_alias cryptis.log_fresh]
theorem not_mem_atoms_log_of_not_subterm {n h k t : Term} (hnh : Subterm n h) (hnt : ¬ Subterm n t) :
    h ∉ (log k t).atoms := fun hm =>
  hnt (hnh.trans (.of_mem_atoms_log hm))

end Term
end Cryptis
