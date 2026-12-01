module

public import Cryptis.Core.PreTerm

/-! Terms: the messages of Cryptis.

A term is a message that protocols exchange: an integer, a nonce, a pair, a key derived from a
seed, a sealed message, a hash, or an algebraic term (`nonFree`) held as a normal pre-term.
Exponents form a field of rational functions over atoms (`toFrac`), and Diffie–Hellman values form
a free vector space over them (`toVec`).

- Keys: the three functionalities of keys (`aenc`, `sign`, `senc`) and secret keys `Key F`.
- Terms as normal pre-terms: `unfold` and `fold` translate between terms and normal pre-terms,
  and `LinearOrder Term` and `Pos.Countable Term` are pulled back along `unfold`.
- Algebraic operations: `zero`, `one`, `opp`, `inv`, `add`, `mul`, `gone`, `ginv`, `gmul`, `exp`,
  and `log`.
- Readings: `toFrac`, `ofFrac`, `toVec`, `atoms`, and `bases`. -/

@[expose] public section
namespace Cryptis

/-- Terms. Algebraic operations are held by `nonFree` as normal pre-terms. -/
@[rocq_alias cryptis.term]
inductive Term where
  | int (n : Int)
  | pair (t₁ t₂ : Term)
  | nonce (a : Nonce)
  | key (kt : KeyType) (t : Term)
  | sealed (k t : Term)
  | hash (t : Term)
  | nonFree (pt : PreTerm) (wf : pt.wf) (nf : pt.isNonFree = true)
deriving DecidableEq, Inhabited

attribute [rocq_alias cryptis.TInt] Term.int
attribute [rocq_alias cryptis.TPair] Term.pair
attribute [rocq_alias cryptis.TNonce] Term.nonce
attribute [rocq_alias cryptis.TKey] Term.key
attribute [rocq_alias cryptis.TSeal] Term.sealed
attribute [rocq_alias cryptis.THash] Term.hash
attribute [rocq_alias cryptis.TNonFree] Term.nonFree
attribute [rocq_alias cryptis.term_ind'] Term.rec
attribute [rocq_alias cryptis.term_eq_dec] instDecidableEqTerm
attribute [rocq_alias cryptis.term_inhabited] instInhabitedTerm
attribute [coe] Term.nonce

instance : Coe Nonce Term := ⟨Term.nonce⟩

#rocq_ignore cryptis.is_non_free "PreTerm.isNonFree"
#rocq_ignore cryptis.TNonFree_irr "Proof irrelevance is definitional in Lean"
#rocq_ignore cryptis.termO "Leibniz OFEs are built on demand with OFE.ofDiscrete"

/-! ### Keys -/

/-- The functionality of a key: public-key encryption, signatures or symmetric encryption. -/
@[rocq_alias cryptis.functionality]
inductive Functionality where
  | aenc | sign | senc
deriving DecidableEq, Inhabited, Repr

/-- The functionality a key type belongs to. -/
@[rocq_alias cryptis.func_of_key_type]
def KeyType.functionality : KeyType → Functionality
  | .aenc | .adec => .aenc
  | .sign | .verify => .sign
  | .senc => .senc

/-- The functionality of a key, if the term is one. -/
@[rocq_alias cryptis.func_of_term]
def Term.functionality : Term → Option Functionality
  | .key kt _ => some kt.functionality
  | _ => none

/-- The key type of the secret keys of a functionality: decryption, signing and symmetric keys. -/
def Functionality.keyType : Functionality → KeyType
  | .aenc => .adec
  | .sign => .sign
  | .senc => .senc

attribute [simp] Functionality.keyType.eq_1 Functionality.keyType.eq_2 Functionality.keyType.eq_3

@[simp]
theorem Functionality.functionality_keyType (F : Functionality) : F.keyType.functionality = F := by
  cases F <;> rfl

/-- A secret key of functionality `F`, given by its seed. -/
@[ext, rocq_alias cryptis.aenc_key, rocq_alias cryptis.sign_key, rocq_alias cryptis.senc_key]
structure Key (F : Functionality) where
  seed : Term
deriving DecidableEq, Inhabited

attribute [rocq_alias cryptis.AEncKey, rocq_alias cryptis.SignKey, rocq_alias cryptis.SEncKey]
  Key.mk
attribute [rocq_alias cryptis.seed_of_aenc_key, rocq_alias cryptis.seed_of_sign_key,
  rocq_alias cryptis.seed_of_senc_key] Key.seed
attribute [rocq_alias cryptis.aenc_key_eq_dec, rocq_alias cryptis.sign_key_eq_dec,
  rocq_alias cryptis.senc_key_eq_dec] instDecidableEqKey
attribute [rocq_alias cryptis.aenc_key_inhabited, rocq_alias cryptis.sign_key_inhabited,
  rocq_alias cryptis.senc_key_inhabited] instInhabitedKey

namespace Key

variable {F : Functionality}

/-- A secret key, as a term. -/
@[coe, rocq_alias cryptis.term_of_aenc_key, rocq_alias cryptis.term_of_sign_key,
  rocq_alias cryptis.term_of_senc_key]
def toTerm (sk : Key F) : Term := .key F.keyType sk.seed

instance {F : Functionality} : CoeOut (Key F) Term := ⟨toTerm⟩

@[rocq_alias cryptis.term_of_aenc_key_inj, rocq_alias cryptis.term_of_sign_key_inj,
  rocq_alias cryptis.term_of_senc_key_inj]
theorem toTerm_injective : Function.Injective (toTerm (F := F)) := fun a b h => by
  cases a; cases b; cases h; rfl

@[simp]
theorem toTerm_inj {k₁ k₂ : Key F} : (k₁ : Term) = (k₂ : Term) ↔ k₁ = k₂ :=
  toTerm_injective.eq_iff

end Key

/-! ### Unfolding and folding -/

namespace Term

/-- Unfold a term into its normal pre-term. -/
@[rocq_alias cryptis.unfold_term]
def unfold : Term → PreTerm
  | .int n => .op0 (.int n)
  | .pair t₁ t₂ => .op2 .pair t₁.unfold t₂.unfold
  | .nonce a => .op0 (.nonce a)
  | .key kt t => .op1 (.key kt) t.unfold
  | .sealed k t => .op2 .sealed k.unfold t.unfold
  | .hash t => .op1 .hash t.unfold
  | .nonFree pt _ _ => pt

@[rocq_alias cryptis.wf_unfold_term]
theorem wf_unfold (t : Term) : t.unfold.wf := by
  induction t with
  | int n => exact PreTerm.wf_free0 rfl rfl
  | pair _ _ ih₁ ih₂ => exact PreTerm.wf_free2 rfl rfl ih₁ ih₂
  | nonce a => exact PreTerm.wf_free0 rfl rfl
  | key kt _ ih => exact PreTerm.wf_free1 rfl rfl ih
  | sealed _ _ ih₁ ih₂ => exact PreTerm.wf_free2 rfl rfl ih₁ ih₂
  | hash _ ih => exact PreTerm.wf_free1 rfl rfl ih
  | nonFree _ hwf _ => exact hwf

noncomputable def foldNonFree (pt : PreTerm) : Term :=
  open Classical in
  if h : pt.wf ∧ pt.isNonFree = true then .nonFree pt h.1 h.2 else .int 0

noncomputable def foldPredef : PreTerm → Term
  | .op0 (.int n) => .int n
  | .op2 .pair pt₁ pt₂ => .pair (foldPredef pt₁) (foldPredef pt₂)
  | .op0 (.nonce a) => .nonce a
  | .op1 (.key kt) pt => .key kt (foldPredef pt)
  | .op2 .sealed k pt => .sealed (foldPredef k) (foldPredef pt)
  | .op1 .hash pt => .hash (foldPredef pt)
  | pt => foldNonFree pt

/-- Fold a pre-term into a term by normalizing it first. -/
@[rocq_alias cryptis.fold_term]
noncomputable def fold (pt : PreTerm) : Term :=
  foldPredef pt.normalize

private theorem foldPredef_nonFree {pt : PreTerm} (hw : pt.wf) (hnf : pt.isNonFree = true) :
    foldPredef pt = .nonFree pt hw hnf := by
  have heq : foldPredef pt = foldNonFree pt := by
    cases pt with
    | op0 o => cases o <;> first | rfl | simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
    | op1 o _ => cases o <;> first | rfl | simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
    | op2 o _ _ => cases o <;> first | rfl | simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
  rw [heq, foldNonFree]
  simp [hw, hnf]

@[simp, rocq_alias cryptis.unfold_termK]
theorem fold_unfold (t : Term) : fold t.unfold = t := by
  rw [fold, PreTerm.normalize_wf t.wf_unfold]
  induction t with
  | int _ => rfl
  | pair _ _ ih₁ ih₂ => simp [unfold, foldPredef, ih₁, ih₂]
  | nonce _ => rfl
  | key _ _ ih => simp [unfold, foldPredef, ih]
  | sealed _ _ ih₁ ih₂ => simp [unfold, foldPredef, ih₁, ih₂]
  | hash _ ih => simp [unfold, foldPredef, ih]
  | nonFree pt hw hnf => exact foldPredef_nonFree hw hnf

@[rocq_alias cryptis.unfold_term_inj]
theorem unfold_injective : Function.Injective unfold :=
  Function.LeftInverse.injective fold_unfold

@[simp]
theorem unfold_inj {t₁ t₂ : Term} : t₁.unfold = t₂.unfold ↔ t₁ = t₂ :=
  unfold_injective.eq_iff

private theorem unfold_foldPredef {pt : PreTerm} (hw : pt.wf) : (foldPredef pt).unfold = pt := by
  by_cases hnf : pt.isNonFree = true
  · rw [foldPredef_nonFree hw hnf]; rfl
  · cases pt with
    | op0 o =>
      cases o <;> first | rfl | simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
    | op1 o t =>
      cases o
      · have hwt : t.wf := by
          have := hw
          simp only [PreTerm.wf, PreTerm.normalize, PreTerm.op1.injEq, true_and] at this
          exact this
        simp [foldPredef, unfold, unfold_foldPredef hwt]
      · have hwt : t.wf := by
          have := hw
          simp only [PreTerm.wf, PreTerm.normalize, PreTerm.op1.injEq, true_and] at this
          exact this
        simp [foldPredef, unfold, unfold_foldPredef hwt]
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
    | op2 o t₁ t₂ =>
      cases o
      · have ⟨hw₁, hw₂⟩ : t₁.wf ∧ t₂.wf := by
          have := hw
          simp only [PreTerm.wf, PreTerm.normalize, PreTerm.op2.injEq, true_and] at this
          exact this
        simp [foldPredef, unfold, unfold_foldPredef hw₁, unfold_foldPredef hw₂]
      · have ⟨hw₁, hw₂⟩ : t₁.wf ∧ t₂.wf := by
          have := hw
          simp only [PreTerm.wf, PreTerm.normalize, PreTerm.op2.injEq, true_and] at this
          exact this
        simp [foldPredef, unfold, unfold_foldPredef hw₁, unfold_foldPredef hw₂]
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf
      · simp [PreTerm.isNonFree, PreTerm.isMod, PreTerm.isDh] at hnf

@[simp, rocq_alias cryptis.fold_termK]
theorem unfold_fold (pt : PreTerm) : (fold pt).unfold = pt.normalize :=
  unfold_foldPredef (PreTerm.wf_normalize pt)

@[simp]
theorem fold_normalize (pt : PreTerm) : fold pt.normalize = fold pt := by
  apply unfold_injective
  simp

theorem fold_surjective : Function.Surjective fold := fun t => ⟨t.unfold, fold_unfold t⟩

/-! ### Order and countability -/

instance : Ord Term := ⟨fun a b => compare a.unfold b.unfold⟩

instance : Std.TransOrd Term where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := (compare : PreTerm → PreTerm → Ordering))
  isLE_trans := Std.TransCmp.isLE_trans (cmp := (compare : PreTerm → PreTerm → Ordering))

instance : Std.LawfulEqOrd Term where
  eq_of_compare h :=
    unfold_injective (Std.LawfulEqCmp.eq_of_compare (cmp := (compare : PreTerm → PreTerm → Ordering)) h)

instance : LinearOrder Term := LinearOrder.ofStd Term

@[rocq_alias cryptis.term_countable]
noncomputable instance : Pos.Countable Term :=
  Pos.Countable.ofLeftInverse unfold fold fold_unfold

/-! ### Recognisers and algebraic operations -/

@[rocq_alias cryptis.is_nonce]
def isNonce : Term → Bool
  | .nonce _ => true
  | _ => false

@[rocq_alias cryptis.is_mod]
def isMod (t : Term) : Bool := t.unfold.isMod

@[rocq_alias cryptis.is_dh]
def isDh (t : Term) : Bool := t.unfold.isDh

def isNonFree (t : Term) : Bool := t.unfold.isNonFree

@[simp] theorem isMod_int (n : Int) : isMod (.int n) = false := rfl
@[simp] theorem isMod_pair (t₁ t₂ : Term) : isMod (.pair t₁ t₂) = false := rfl
@[simp] theorem isMod_nonce (a : Nonce) : isMod (.nonce a) = false := rfl
@[simp] theorem isMod_key (kt : KeyType) (t : Term) : isMod (.key kt t) = false := rfl
@[simp] theorem isMod_sealed (k t : Term) : isMod (.sealed k t) = false := rfl
@[simp] theorem isMod_hash (t : Term) : isMod (.hash t) = false := rfl

@[simp] theorem isDh_int (n : Int) : isDh (.int n) = false := rfl
@[simp] theorem isDh_pair (t₁ t₂ : Term) : isDh (.pair t₁ t₂) = false := rfl
@[simp] theorem isDh_nonce (a : Nonce) : isDh (.nonce a) = false := rfl
@[simp] theorem isDh_key (kt : KeyType) (t : Term) : isDh (.key kt t) = false := rfl
@[simp] theorem isDh_sealed (k t : Term) : isDh (.sealed k t) = false := rfl
@[simp] theorem isDh_hash (t : Term) : isDh (.hash t) = false := rfl

@[rocq_alias cryptis.TZero] noncomputable def zero : Term := fold (.op0 .zero)
@[rocq_alias cryptis.TOne] noncomputable def one : Term := fold (.op0 .one)
@[rocq_alias cryptis.TGOne] noncomputable def gone : Term := fold (.op0 .gone)
@[rocq_alias cryptis.TOpp] noncomputable def opp (t : Term) : Term := fold (.op1 .opp t.unfold)
@[rocq_alias cryptis.TInv] noncomputable def inv (t : Term) : Term := fold (.op1 .inv t.unfold)
@[rocq_alias cryptis.TGInv] noncomputable def ginv (t : Term) : Term := fold (.op1 .ginv t.unfold)
@[rocq_alias cryptis.TSum] noncomputable def add (t₁ t₂ : Term) : Term :=
  fold (.op2 .add t₁.unfold t₂.unfold)
@[rocq_alias cryptis.TMul] noncomputable def mul (t₁ t₂ : Term) : Term :=
  fold (.op2 .mul t₁.unfold t₂.unfold)
@[rocq_alias cryptis.TGMul] noncomputable def gmul (t₁ t₂ : Term) : Term :=
  fold (.op2 .gmul t₁.unfold t₂.unfold)
@[rocq_alias cryptis.TExp] noncomputable def exp (t₁ t₂ : Term) : Term :=
  fold (.op2 .exp t₁.unfold t₂.unfold)
@[rocq_alias cryptis.log] noncomputable def log (k t : Term) : Term :=
  fold (PreTerm.log k.unfold t.unfold)

@[simp] theorem unfold_zero : zero.unfold = PreTerm.ofFrac 0 := by simp [zero, PreTerm.normalize]
@[simp] theorem unfold_one : one.unfold = PreTerm.ofFrac 1 := by simp [one, PreTerm.normalize]
@[simp] theorem unfold_gone : gone.unfold = PreTerm.ofVec 0 := by simp [gone, PreTerm.normalize]
@[simp] theorem unfold_opp (t : Term) : (opp t).unfold = PreTerm.opp t.unfold := by
  simp [opp, PreTerm.normalize, PreTerm.normalize_wf t.wf_unfold]
@[simp] theorem unfold_inv (t : Term) : (inv t).unfold = PreTerm.inv t.unfold := by
  simp [inv, PreTerm.normalize, PreTerm.normalize_wf t.wf_unfold]
@[simp] theorem unfold_ginv (t : Term) : (ginv t).unfold = PreTerm.ginv t.unfold := by
  simp [ginv, PreTerm.normalize, PreTerm.normalize_wf t.wf_unfold]
@[simp] theorem unfold_add (t₁ t₂ : Term) : (add t₁ t₂).unfold = PreTerm.add t₁.unfold t₂.unfold := by
  simp [add, PreTerm.normalize, PreTerm.normalize_wf t₁.wf_unfold, PreTerm.normalize_wf t₂.wf_unfold]
@[simp] theorem unfold_mul (t₁ t₂ : Term) : (mul t₁ t₂).unfold = PreTerm.mul t₁.unfold t₂.unfold := by
  simp [mul, PreTerm.normalize, PreTerm.normalize_wf t₁.wf_unfold, PreTerm.normalize_wf t₂.wf_unfold]
@[simp] theorem unfold_gmul (t₁ t₂ : Term) :
    (gmul t₁ t₂).unfold = PreTerm.gmul t₁.unfold t₂.unfold := by
  simp [gmul, PreTerm.normalize, PreTerm.normalize_wf t₁.wf_unfold, PreTerm.normalize_wf t₂.wf_unfold]
@[simp] theorem unfold_exp (t₁ t₂ : Term) : (exp t₁ t₂).unfold = PreTerm.exp t₁.unfold t₂.unfold := by
  simp [exp, PreTerm.normalize, PreTerm.normalize_wf t₁.wf_unfold, PreTerm.normalize_wf t₂.wf_unfold]
@[simp] theorem unfold_log (k t : Term) : (log k t).unfold = PreTerm.log k.unfold t.unfold := by
  simp [log, PreTerm.normalize_wf (PreTerm.wf_log k.unfold t.wf_unfold)]

/-! ### Readings on terms (`toFrac`, `ofFrac`, `toVec`, `atoms`, `bases`) -/

/-- Read a term as a rational function over atomic terms. -/
@[rocq_alias cryptis.to_frac]
noncomputable def toFrac (t : Term) : Frac Term :=
  Frac.map fold t.unfold.toFrac

/-- Write a rational function over terms back as a term. -/
@[rocq_alias cryptis.TFrac]
noncomputable def ofFrac (r : Frac Term) : Term :=
  fold (PreTerm.ofFrac (Frac.map unfold r))

/-- The rational function reading of a term's underlying pre-term. -/
noncomputable abbrev preFrac (t : Term) : Frac PreTerm := t.unfold.toFrac

/-- The Diffie–Hellman vector reading of a term's underlying pre-term. -/
noncomputable abbrev preVec (t : Term) : Vec PreTerm PreTerm := t.unfold.toVec

theorem preFrac_injective : Function.Injective preFrac := fun t₁ t₂ h => by
  apply unfold_injective
  rw [← PreTerm.ofFrac_toFrac t₁.wf_unfold, ← PreTerm.ofFrac_toFrac t₂.wf_unfold]
  exact congrArg PreTerm.ofFrac h

theorem preVec_injective : Function.Injective preVec := fun t₁ t₂ h => by
  apply unfold_injective
  rw [← PreTerm.ofVec_toVec t₁.wf_unfold, ← PreTerm.ofVec_toVec t₂.wf_unfold]
  exact congrArg PreTerm.ofVec h

@[simp] theorem preFrac_zero : preFrac zero = 0 := by
  rw [preFrac, unfold_zero, PreTerm.toFrac_ofFrac (Frac.allVars_zero _)]

@[simp] theorem preFrac_one : preFrac one = 1 := by
  rw [preFrac, unfold_one, PreTerm.toFrac_ofFrac (Frac.allVars_one _)]

@[simp] theorem preFrac_opp (t : Term) : preFrac (opp t) = -preFrac t := by
  rw [preFrac, unfold_opp, PreTerm.opp, PreTerm.toFrac_ofFrac (Frac.allVars_neg (PreTerm.wfFrac_toFrac t.wf_unfold))]

@[simp] theorem preFrac_inv (t : Term) : preFrac (inv t) = (preFrac t)⁻¹ := by
  rw [preFrac, unfold_inv, PreTerm.inv, PreTerm.toFrac_ofFrac (Frac.allVars_inv (PreTerm.wfFrac_toFrac t.wf_unfold))]

@[simp] theorem preFrac_add (t₁ t₂ : Term) : preFrac (add t₁ t₂) = preFrac t₁ + preFrac t₂ := by
  rw [preFrac, unfold_add, PreTerm.add, PreTerm.toFrac_ofFrac
    (Frac.allVars_add (PreTerm.wfFrac_toFrac t₁.wf_unfold) (PreTerm.wfFrac_toFrac t₂.wf_unfold))]

@[simp] theorem preFrac_mul (t₁ t₂ : Term) : preFrac (mul t₁ t₂) = preFrac t₁ * preFrac t₂ := by
  rw [preFrac, unfold_mul, PreTerm.mul, PreTerm.toFrac_ofFrac
    (Frac.allVars_mul (PreTerm.wfFrac_toFrac t₁.wf_unfold) (PreTerm.wfFrac_toFrac t₂.wf_unfold))]

@[simp] theorem preVec_gone : preVec gone = 0 := by
  rw [preVec, unfold_gone, PreTerm.toVec_ofVec PreTerm.wfDh_zero]

@[simp] theorem preVec_ginv (t : Term) : preVec (ginv t) = -preVec t := by
  rw [preVec, unfold_ginv, PreTerm.ginv, PreTerm.toVec_ofVec (PreTerm.wfDh_neg (PreTerm.wfDh_toVec t.wf_unfold))]

@[simp] theorem preVec_gmul (t₁ t₂ : Term) : preVec (gmul t₁ t₂) = preVec t₁ + preVec t₂ := by
  rw [preVec, unfold_gmul, PreTerm.gmul, PreTerm.toVec_ofVec
    (PreTerm.wfDh_add (PreTerm.wfDh_toVec t₁.wf_unfold) (PreTerm.wfDh_toVec t₂.wf_unfold))]

@[simp] theorem preVec_exp (t₁ t₂ : Term) : preVec (exp t₁ t₂) = SMul.smul (preFrac t₂) (preVec t₁) := by
  rw [preVec, unfold_exp, PreTerm.exp, PreTerm.toVec_ofVec
    (PreTerm.wfDh_smul (PreTerm.wfFrac_toFrac t₂.wf_unfold) (PreTerm.wfDh_toVec t₁.wf_unfold))]

@[simp] theorem preFrac_log (k t : Term) : preFrac (log k t) = preVec t k.unfold := by
  rw [preFrac, unfold_log, PreTerm.log, PreTerm.toFrac_ofFrac ((PreTerm.wfDh_toVec t.wf_unfold).2 k.unfold)]

/-- The finite set of atomic terms appearing in `t`'s fraction reading. -/
@[rocq_alias cryptis.atoms]
noncomputable def atoms (t : Term) : Finset Term :=
  (Frac.vars t.preFrac).image fold

/-- The finite set of base terms appearing in `t`'s Diffie–Hellman vector reading. -/
@[rocq_alias cryptis.bases]
noncomputable def bases (t : Term) : Finset Term :=
  t.preVec.support.image fold

end Term
end Cryptis
