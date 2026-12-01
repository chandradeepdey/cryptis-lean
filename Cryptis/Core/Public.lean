module

public import Cryptis.Core.TermMeta
public import Cryptis.Lib.PolyRestrict

/-! Public terms.

A term is public when the attacker may know it. `isPublic t` holds when `t` is minted and either
the attacker can build `t` from public parts, or an honest party published it under conditions
that the protocol proof chose and recorded as ghost state:

- a nonce is public when the predicate registered at its creation holds;
- a key is public when it is the public half of a key pair: an encryption or verification key;
- a sealed message is public when its payload satisfies the predicate registered for its tag and
  its kind of key, and whoever can open it already knows the payload;
- a hash is public when its payload satisfies the hash predicate registered for its tag.

Exponentials follow Diffie–Hellman reasoning. The attacker can raise a public term to a public
exponent, and strip a public exponent from a public term. An exponential is also public when the
owner of one of its exponents agrees to publish it and the exponential without that exponent is
public, or when the owners of all its exponents agree (`expPred`). A negative exponent has no
owner.

- Nonces, sealed messages and hashes: the ghost state behind these conditions, and the tokens
  that register them.
- The definition, and what it says about each kind of term, exponentials and products included.
- Further rules: a minted term is public under `▷ False`, a negative exponent of a public
  exponential is public, and an owner may consent to raising public terms to its exponent.
- Lists, tags, sealed messages, nonces, keys and secrets: the rules that protocol proofs use. A
  secret is a term that is not public yet, and can later be made public or kept secret forever.
- Sealing with key records: encryption and signatures with a registered predicate. -/

@[expose] public section
namespace Cryptis

open Iris Iris.BI Iris.Std Iris.HeapLang Iris.ProofMode COFE Term BigSepMultiset BigSepFinset

/-- The ghost state of public terms, without its ghost names. -/
@[rocq_alias cryptis.publicGpreS]
class PublicGpreS (GF : BundledGFunctors) where
  savedPredNonce : SavedPredG GF Nonce
  savedPredTerm : SavedPredG GF Term
  savedPredSeal : SavedPredG GF (Term × Term)
  metaGS : MetaGS GF

/-- The ghost state of public terms. -/
@[rocq_alias cryptis.publicGS]
class PublicGS (GF : BundledGFunctors) extends PublicGpreS GF where
  hashName : GName
  aencName : GName
  signName : GName
  sencName : GName

attribute [rocq_alias cryptis.PublicGPreS] PublicGpreS.mk
attribute [rocq_alias cryptis.publicGpreS_nonce] PublicGpreS.savedPredNonce
attribute [rocq_alias cryptis.publicGpreS_term] PublicGpreS.savedPredTerm
attribute [rocq_alias cryptis.publicGpreS_seal] PublicGpreS.savedPredSeal
attribute [rocq_alias cryptis.publicGpreS_meta] PublicGpreS.metaGS
attribute [rocq_alias cryptis.PublicGS] PublicGS.mk
attribute [rocq_alias cryptis.public_inG] PublicGS.toPublicGpreS
attribute [rocq_alias cryptis.public_hash_name] PublicGS.hashName
attribute [rocq_alias cryptis.public_aenc_name] PublicGS.aencName
attribute [rocq_alias cryptis.public_sign_name] PublicGS.signName
attribute [rocq_alias cryptis.public_senc_name] PublicGS.sencName

#rocq_ignore cryptis.«publicΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.subG_publicGpreS "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance] PublicGpreS.savedPredNonce
  PublicGpreS.savedPredTerm PublicGpreS.savedPredSeal PublicGpreS.metaGS

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [PublicGS GF]
local bi (IProp GF)

/-! ### Nonces -/

/-- The predicate registered for the nonce `a` when it was created holds of `a`. -/
@[rocq_alias cryptis.pnonce]
def pnonce (a : Nonce) : IProp GF :=
  iprop(∃ γ, ∃ P : Nonce → IProp GF,
    metaInfo a.loc (nroot.@"nonce") γ ∧ iOwn γ (savedPred .discard P) ∧ ▷ □ P a)

@[rocq_alias cryptis.Persistent_pnonce]
instance pnonce_persistent (a : Nonce) : Persistent (pnonce (GF := GF) a) := by
  unfold pnonce; infer_instance

/-- `t'` may be published as an exponential of `t`, according to the owner of the nonce `t`. -/
@[rocq_alias cryptis.exp_pred]
def expPred : Term → Term → IProp GF
  | nonce a, t' => iprop(∃ γ, ∃ φ : Term → IProp GF,
      metaInfo a.loc (nroot.@"dh") γ ∧ iOwn γ (savedPred .discard φ) ∧ ▷ □ φ t')
  | _, _ => iprop(▷ False)

@[rocq_alias cryptis.exp_pred_persistent]
instance expPred_persistent (t t' : Term) : Persistent (expPred (GF := GF) t t') := by
  cases t <;> (unfold expPred; infer_instance)

@[rocq_alias cryptis.exp_pred_TInv]
theorem expPred_inv {t : Term} (h : t.isMod = false) (t' : Term) :
    expPred (GF := GF) (inv t) t' ⊣⊢ ▷ False := by
  have hm : (inv t).isMod = true := by
    rw [isMod, unfold_inv, PreTerm.inv]
    by_contra hnm
    have hnm' : (PreTerm.ofFrac t.preFrac⁻¹).isMod = false := Bool.eq_false_iff.mpr hnm
    have h1 := PreTerm.toFrac_of_not_isMod hnm'
    have h2 : (PreTerm.ofFrac t.preFrac⁻¹).toFrac = t.preFrac⁻¹ :=
      PreTerm.toFrac_ofFrac (Frac.allVars_inv (PreTerm.wfFrac_toFrac t.wf_unfold))
    have hvar : t.preFrac⁻¹ = Frac.var (PreTerm.ofFrac t.preFrac⁻¹) := h2.symm.trans h1
    have hvars := congrArg Frac.vars hvar
    rw [Frac.vars_inv, Frac.vars_var] at hvars
    have htf : t.preFrac = Frac.var t.unfold := PreTerm.toFrac_of_not_isMod h
    have hvars' : ({t.unfold} : Finset PreTerm) = {PreTerm.ofFrac t.preFrac⁻¹} := by
      rw [← Frac.vars_var t.unfold, ← htf]; exact hvars
    have heq : t.unfold = PreTerm.ofFrac t.preFrac⁻¹ := Finset.singleton_injective hvars'
    have hsq : Frac.var t.unfold * Frac.var t.unfold = 1 := by
      conv_rhs => rw [← mul_inv_cancel₀ (Frac.var_ne_zero t.unfold)]
      rw [← htf, hvar, ← heq, htf]
    have hpoly : (MvPolynomial.X t.unfold : Poly PreTerm) * MvPolynomial.X t.unfold = 1 :=
      Frac.ofPoly_injective (by simpa [Frac.ofPoly_mul, Frac.ofPoly_one] using hsq)
    have hdeg := congrArg MvPolynomial.totalDegree hpoly
    simp [MvPolynomial.totalDegree_mul_of_isDomain] at hdeg
  cases ht : inv t with
  | nonce a => rw [ht] at hm; simp at hm
  | _ => exact .rfl

/-! ### Predicates of sealed messages -/

/-- The ghost name of the predicates of a key functionality. -/
@[rocq_alias cryptis.name_of_functionality]
def Functionality.name : Functionality → GName
  | .aenc => PublicGS.aencName GF
  | .sign => PublicGS.signName GF
  | .senc => PublicGS.sencName GF

/-- `Φ k t` must hold of the messages `t` tagged with `N` and sealed with `k` and the
functionality `F`. -/
@[rocq_alias cryptis.seal_pred]
def sealPred (F : Functionality) (N : Namespace) (Φ : Term → Term → IProp GF) : IProp GF :=
  nown (F.name (GF := GF)) N (savedPred .discard fun p : Term × Term => Φ p.1 p.2)

/-- `sealPred` for the keys of `F`: `Φ k t` must hold of the messages `t` tagged with `N` and
sealed with the key `k`. -/
@[rocq_alias cryptis.aenc_pred, rocq_alias cryptis.sign_pred, rocq_alias cryptis.senc_pred]
def keyPred (F : Functionality) (N : Namespace) (Φ : Key F → Term → IProp GF) : IProp GF :=
  sealPred F N fun k t => iprop(∃ k' : Key F, ⌜k = k'⌝ ∗ Φ k' t)

/-- The right to register the predicates of the namespaces in `E` for the functionality `F`. -/
@[rocq_alias cryptis.seal_pred_token]
def sealPredToken (F : Functionality) (E : CoPset) : IProp GF := gmetaToken (F.name (GF := GF)) E

variable {F : Functionality} {N : Namespace} {E E1 E2 : CoPset}

@[rocq_alias cryptis.seal_pred_token_difference]
theorem sealPredToken_difference (h : E1 ⊆ E2) :
    sealPredToken F E2 ⊣⊢ sealPredToken F E1 ∗ sealPredToken F (E2 \ E1) :=
  gmetaToken_difference h

@[rocq_alias cryptis.seal_pred_token_drop]
theorem sealPredToken_drop (h : E1 ⊆ E2) : sealPredToken F E2 -∗ sealPredToken F E1 :=
  gmetaToken_drop h

@[rocq_alias cryptis.seal_pred_persistent]
instance sealPred_persistent (F : Functionality) (N : Namespace) (Φ : Term → Term → IProp GF) :
    Persistent (sealPred F N Φ) := by
  unfold sealPred; infer_instance

@[rocq_alias cryptis.seal_pred_agree]
theorem sealPred_agree (k t : Term) {Φ1 Φ2 : Term → Term → IProp GF} :
    sealPred F N Φ1 -∗ sealPred F N Φ2 -∗ ▷ (Φ1 k t ≡ Φ2 k t) := by
  unfold sealPred
  iintro #H1 #H2
  ihave #Hv := nown_valid_2 $$ H1 H2
  icases savedPred_op_validI.mp $$ Hv with ⟨-, #Heq⟩
  iapply Heq $$ %(k, t)

@[rocq_alias cryptis.seal_pred_set]
theorem sealPred_set (F : Functionality) (N : Namespace) (Φ : Term → Term → IProp GF)
    (h : ↑N ⊆ E) : sealPredToken F E ==∗ sealPred F N Φ ∗ sealPredToken F (E \ ↑N) :=
  nown_alloc _ h (savedPred_valid.mpr DFrac.valid_discard)

instance keyPred_persistent (F : Functionality) (N : Namespace) (Φ : Key F → Term → IProp GF) :
    Persistent (keyPred F N Φ) := by
  unfold keyPred; infer_instance

@[rocq_alias cryptis.aenc_pred_set, rocq_alias cryptis.sign_pred_set,
  rocq_alias cryptis.senc_pred_set]
theorem keyPred_set (F : Functionality) (N : Namespace) (Φ : Key F → Term → IProp GF)
    (h : ↑N ⊆ E) : sealPredToken F E ==∗ keyPred F N Φ ∗ sealPredToken F (E \ ↑N) :=
  sealPred_set _ _ _ h

/-- `t` is tagged with a namespace whose predicate for `F` holds of `k` and the payload. -/
@[rocq_alias cryptis.wf_seal]
def wfSeal (F : Functionality) (k t : Term) : IProp GF :=
  iprop(∃ N t', ∃ Φ : Term → Term → IProp GF,
    ⌜t = Spec.tag (ofNamespace N) t'⌝ ∧ sealPred F N Φ ∧ □ ▷ Φ k t')

@[rocq_alias cryptis.wf_seal_persistent]
instance wfSeal_persistent (F : Functionality) (k t : Term) :
    Persistent (wfSeal (GF := GF) F k t) := by
  unfold wfSeal; infer_instance

@[rocq_alias cryptis.wf_seal_elim]
theorem wfSeal_elim {k t : Term} {Φ : Term → Term → IProp GF} :
    wfSeal F k (Spec.tag (ofNamespace N) t) -∗ sealPred F N Φ -∗ □ ▷ Φ k t := by
  unfold wfSeal
  iintro ⟨%N', %t', %Φ', %ht, #HΦ', #H⟩ #HΦ
  obtain ⟨rfl, rfl⟩ := by simpa using ht
  ihave #Heq := sealPred_agree k t $$ HΦ HΦ'
  iintro !>
  inext
  irewrite [Heq]
  · exact OFE.id_ne
  iexact H

/-! ### Predicates of hashes -/

/-- `P t` must hold of the messages `t` tagged with `N` and hashed. -/
@[rocq_alias cryptis.hash_pred]
def hashPred (N : Namespace) (P : Term → IProp GF) : IProp GF :=
  nown (PublicGS.hashName GF) N (savedPred .discard P)

/-- The right to register the hash predicates of the namespaces in `E`. -/
@[rocq_alias cryptis.hash_pred_token]
def hashPredToken (E : CoPset) : IProp GF := gmetaToken (PublicGS.hashName GF) E

@[rocq_alias cryptis.hash_pred_token_difference]
theorem hashPredToken_difference (h : E1 ⊆ E2) :
    hashPredToken E2 ⊣⊢ hashPredToken E1 ∗ hashPredToken (E2 \ E1) :=
  gmetaToken_difference h

@[rocq_alias cryptis.hash_pred_token_drop]
theorem hashPredToken_drop (h : E1 ⊆ E2) : hashPredToken E2 -∗ hashPredToken E1 :=
  gmetaToken_drop h

@[rocq_alias cryptis.hash_pred_persistent]
instance hashPred_persistent (N : Namespace) (P : Term → IProp GF) :
    Persistent (hashPred N P) := by
  unfold hashPred; infer_instance

@[rocq_alias cryptis.hash_pred_agree]
theorem hashPred_agree (t : Term) {P1 P2 : Term → IProp GF} :
    hashPred N P1 -∗ hashPred N P2 -∗ ▷ (P1 t ≡ P2 t) := by
  unfold hashPred
  iintro #H1 #H2
  ihave #Hv := nown_valid_2 $$ H1 H2
  icases savedPred_op_validI.mp $$ Hv with ⟨-, #Heq⟩
  iapply Heq $$ %t

@[rocq_alias cryptis.hash_pred_set]
theorem hashPred_set (N : Namespace) (P : Term → IProp GF) (h : ↑N ⊆ E) :
    hashPredToken E ==∗ hashPred N P ∗ hashPredToken (E \ ↑N) :=
  nown_alloc _ h (savedPred_valid.mpr DFrac.valid_discard)

/-- `t` is tagged with a namespace whose hash predicate holds of the payload. -/
@[rocq_alias cryptis.wf_hash]
def wfHash (t : Term) : IProp GF :=
  iprop(∃ N t', ∃ P : Term → IProp GF,
    ⌜t = Spec.tag (ofNamespace N) t'⌝ ∧ hashPred N P ∧ □ ▷ P t')

@[rocq_alias cryptis.wf_hash_persistent]
instance wfHash_persistent (t : Term) : Persistent (wfHash (GF := GF) t) := by
  unfold wfHash; infer_instance

@[rocq_alias cryptis.wf_hash_elim]
theorem wfHash_elim {t : Term} {P : Term → IProp GF} :
    wfHash (Spec.tag (ofNamespace N) t) -∗ hashPred N P -∗ □ ▷ P t := by
  unfold wfHash
  iintro ⟨%N', %t', %P', %ht, #HP', #H⟩ #HP
  obtain ⟨rfl, rfl⟩ := by simpa using ht
  ihave #Heq := hashPred_agree t $$ HP HP'
  iintro !>
  inext
  irewrite [Heq]
  · exact OFE.id_ne
  iexact H

/-! ### The definition of public terms -/

/-- The attacker can build `t` from the terms `ts` with a free constructor. -/
@[rocq_alias cryptis.decompose]
inductive Decompose : List Term → Term → Prop
  | int (n : Int) : Decompose [] (.int n)
  | pair (t₁ t₂ : Term) : Decompose [t₁, t₂] (.pair t₁ t₂)
  | key (kt : KeyType) (t : Term) : Decompose [t] (.key kt t)
  | sealed (k t : Term) : Decompose [k, t] (.sealed k t)
  | hash (t : Term) : Decompose [t] (.hash t)

attribute [rocq_alias cryptis.DInt] Decompose.int
attribute [rocq_alias cryptis.DPair] Decompose.pair
attribute [rocq_alias cryptis.DKey] Decompose.key
attribute [rocq_alias cryptis.DSeal] Decompose.sealed
attribute [rocq_alias cryptis.DHash] Decompose.hash

namespace Decompose

variable {ts : List Term} {t : Term}

@[rocq_alias cryptis.decompose_tsize]
theorem tsize_lt (h : Decompose ts t) {t' : Term} (ht : t' ∈ ts) : t'.tsize < t.tsize := by
  cases h <;> simp at ht <;> rcases ht with rfl | rfl <;> simp

@[rocq_alias cryptis.decompose_Nmod]
theorem isMod_eq_false (h : Decompose ts t) : t.isMod = false := by cases h <;> rfl

@[rocq_alias cryptis.decompose_Ndh]
theorem isDh_eq_false (h : Decompose ts t) : t.isDh = false := by cases h <;> rfl

end Decompose

/-- If `k` seals, `P` of the key that opens it implies `P t`. -/
def openCond (P : Term → IProp GF) (k t : Term) : IProp GF :=
  match Spec.openKey k with
  | some k' => iprop(□ (P k' → P t))
  | none => iprop(True)

/-- The condition under which an honest party publishes `sealed k t`: the key seals, the message
satisfies the predicate of its tag, and opening it reveals `t` only to those who know `t`. -/
def sealCond (P : Term → IProp GF) (k t : Term) : IProp GF :=
  match k.functionality with
  | some F => iprop(⌜Spec.isSealKey k⌝ ∧ wfSeal F (Spec.skey k) t ∧ openCond P k t)
  | none => iprop(True)

instance openCond_persistent (P : Term → IProp GF) (k t : Term) :
    Persistent (openCond P k t) := by
  unfold openCond; split <;> infer_instance

instance sealCond_persistent (P : Term → IProp GF) (k t : Term) :
    Persistent (sealCond P k t) := by
  unfold sealCond; split <;> infer_instance

/-- The ways an honest party makes an atom public. -/
def publicAtom (P : Term → IProp GF) : Term → IProp GF
  | .nonce a => iprop(◇ pnonce a)
  | .key kt _ => iprop(⌜Spec.publicKeyType kt⌝)
  | .hash t => wfHash t
  | .sealed k t => sealCond P k t
  | _ => iprop(False)

instance publicAtom_persistent (P : Term → IProp GF) (t : Term) :
    Persistent (publicAtom P t) := by
  cases t <;> (unfold publicAtom; infer_instance)

/-- Helper abbreviation for raising `k` to the monomial `ν`. -/
noncomputable abbrev expMono (k : Term) (ν : Multiset Term) : Term :=
  exp k (ofFrac (Frac.ofPoly (Poly.mono ν)))

/-- The Diffie–Hellman allowance condition on base `k` and numerator monomial `ν`. -/
@[rocq_alias cryptis.allows]
noncomputable def allows (P : Term → IProp GF) (k : Term) (ν : Multiset Term) : IProp GF :=
  iprop(([∗multiset] x ∈ ν, □ (P x → P (expMono k (ν.erase x)))) ∧
    ((⌜ν = 0⌝ ∧ P k) ∨
     (∃ x, ⌜x ∈ ν⌝ ∧ (P x ∨ expPred x (expMono k ν)) ∧ P (expMono k (ν.erase x))) ∨
     (⌜ν ≠ 0⌝ ∧ [∗multiset] x ∈ ν, expPred x (expMono k ν))))

/-- The Diffie–Hellman clause for `t`: at every base `k`, the denominator variables are public and
every numerator monomial is allowed. -/
@[rocq_alias cryptis.public_dh]
noncomputable def publicDh (P : Term → IProp GF) (t : Term) : IProp GF :=
  iprop(∀ k, ([∗finset] y ∈ (Frac.den (toFrac (log k t))).vars, P y) ∧
    ∀ ν, ⌜ν ∈ Poly.monos (Frac.num (toFrac (log k t)))⌝ → allows P k ν)

/-- The attacker may know `t`. The recursion is on `t.tsize`. -/
@[rocq_alias cryptis.public, rocq_alias cryptis.public_def]
noncomputable def isPublic (t : Term) : IProp GF :=
  iprop(minted t ∧
    ((∃ ts, ∃ _ : Decompose ts t, [∗list] u ∈ ts.attach, isPublic u.1) ∨
     (∃ _ : t.isMod = true, [∗multiset] x ∈ (Frac.vars t.toFrac).val.attach, isPublic x.1) ∨
     (∃ _ : t.isDh = true, □ (∀ k,
       ([∗multiset] y ∈ (Frac.den (toFrac (log k t))).vars.val.attach, isPublic y.1) ∧
       ∀ ν, ∀ _ : ν ∈ Poly.monos (Frac.num (toFrac (log k t))),
         ([∗multiset] x ∈ ν.attach, □ (isPublic x.1 → isPublic (expMono k (ν.erase x.1)))) ∧
         ((⌜ν = 0⌝ ∧ isPublic k) ∨
          (∃ x, ∃ _ : x ∈ ν, (isPublic x ∨ expPred x (expMono k ν)) ∧
            isPublic (expMono k (ν.erase x))) ∨
          (⌜ν ≠ 0⌝ ∧ [∗multiset] x ∈ ν, expPred x (expMono k ν))))) ∨
     match t with
     | .nonce a => iprop(◇ pnonce a)
     | .key kt _ => iprop(⌜Spec.publicKeyType kt⌝)
     | .hash t => wfHash t
     | .sealed k m =>
       match k.functionality with
       | some F => iprop(⌜Spec.isSealKey k⌝ ∧ wfSeal F (Spec.skey k) m ∧
           match _ : Spec.openKey k with
           | some k' => iprop(□ (isPublic k' → isPublic m))
           | none => iprop(True))
       | none => iprop(True)
     | _ => iprop(False)))
termination_by t.tsize
decreasing_by
  all_goals first
    | exact Decompose.tsize_lt ‹_› u.2
    | exact tsize_atoms_lt ‹_› (mem_atoms_iff.mpr x.2)
    | exact (tsize_public_dh t k ‹_› (Frac.ne_zero_of_mem_den_vars y.2)).2.1 y.1 y.2
    | exact (tsize_public_dh t k ‹_› (Frac.ne_zero_of_mem_num_monos ‹_›)).1
    | exact ((tsize_public_dh t k ‹_› (Frac.ne_zero_of_mem_num_monos ‹_›)).2.2 ν ‹_›).1 x.1 x.2
    | exact ((tsize_public_dh t k ‹_› (Frac.ne_zero_of_mem_num_monos ‹_›)).2.2 ν ‹_›).2 x.1 x.2
    | exact ((tsize_public_dh t k ‹_› (Frac.ne_zero_of_mem_num_monos ‹_›)).2.2 ν ‹_›).1 _ ‹_›
    | exact ((tsize_public_dh t k ‹_› (Frac.ne_zero_of_mem_num_monos ‹_›)).2.2 ν ‹_›).2 _ ‹_›
    | simp [Spec.tsize_eq_of_openKey_eq_some ‹_›]

omit [PublicGS GF] in
private theorem forall_prop_eq_imp {P : Prop} {Q : IProp GF} :
    iprop(∀ _ : P, Q) = iprop(⌜P⌝ → Q) := by
  apply BiEntails.to_eq
  constructor
  · iintro H %hp; iapply H $$ %hp
  · iintro H %hp; iapply H $$ %hp

omit [PublicGS GF] in
private theorem bigSepMultiset_attach_eq {α : Type _} [DecidableEq α] (Φ : α → IProp GF)
    (s : Multiset α) :
    iprop([∗multiset] x ∈ s.attach, Φ x.1) = iprop([∗multiset] x ∈ s, Φ x) :=
  (bigSepMultiset_attach (Φ := Φ) s).to_eq

@[rocq_alias cryptis.public_eq]
theorem isPublic_eq (t : Term) :
    isPublic (GF := GF) t =
      iprop(minted t ∧
        ((∃ ts, ⌜Decompose ts t⌝ ∧ [∗list] u ∈ ts, isPublic u) ∨
         (⌜t.isMod = true⌝ ∧ [∗finset] x ∈ Frac.vars t.toFrac, isPublic x) ∨
         (⌜t.isDh = true⌝ ∧ □ publicDh isPublic t) ∨
         publicAtom isPublic t)) := by
  have h_att (k : Term) (ν : Multiset Term) :
      iprop([∗multiset] x ∈ ν.attach, □ (isPublic (GF := GF) x.1 → isPublic (expMono k (ν.erase x.1)))) =
      iprop([∗multiset] x ∈ ν, □ (isPublic (GF := GF) x → isPublic (expMono k (ν.erase x)))) :=
    bigSepMultiset_attach_eq
      (fun x => iprop(□ (isPublic (GF := GF) x → isPublic (expMono k (ν.erase x))))) ν
  rw [isPublic.eq_def]
  simp only [BigSepL.bigSepL_attach, bigSepMultiset_attach_eq, h_att, exists_prop.to_eq,
    forall_prop_eq_imp]
  unfold publicDh allows
  congr 4
  cases t with
  | sealed k m =>
    simp only [publicAtom, sealCond, openCond]
    split
    · split <;> simp [*]
    · rfl
  | _ => rfl

@[rocq_alias cryptis.Persistent_public]
instance isPublic_persistent (t : Term) : Persistent (isPublic (GF := GF) t) where
  persistent := by
    induction t using tsizeRec with | step t ih
    rw [isPublic_eq]
    iintro ⟨#Hm, H⟩
    icases H with (⟨%ts, %hd, H⟩ | ⟨%hm, H⟩ | ⟨%hd, #H⟩ | #H)
    · ihave #H : [∗list] u ∈ ts, <pers> isPublic u $$ [H]
      · iapply BigSepL.bigSepL_impl $$ H
        iintro !> %k %u %hu Hu
        iapply ih u (hd.tsize_lt (List.mem_of_getElem? hu)) $$ Hu
      imodintro
      isplit; · iexact Hm
      ileft; iexists ts; isplit; · ipureintro; exact hd
      iapply BigSepL.bigSepL_impl $$ H
      iintro !> %k %u - #Hu; iexact Hu
    · ihave #H : [∗multiset] x ∈ (Frac.vars t.toFrac).val, <pers> isPublic x $$ [H]
      · iapply BigSepMS.bigSepMS_impl $$ H
        iintro !> %x %hx Hx
        iapply ih x (tsize_atoms_lt hm (mem_atoms_iff.mpr (Multiset.mem_toIris.mp hx))) $$ Hx
      imodintro
      isplit; · iexact Hm
      iright; ileft; isplit; · ipureintro; exact hm
      iapply BigSepMS.bigSepMS_impl $$ H
      iintro !> %x - #Hx; iexact Hx
    · imodintro
      isplit; · iexact Hm
      iright; iright; ileft; isplit; · ipureintro; exact hd
      iexact H
    · imodintro
      isplit; · iexact Hm
      iright; iright; iright; iexact H

instance allows_persistent (k : Term) (ν : Multiset Term) :
    Persistent (allows (GF := GF) isPublic k ν) := by
  unfold allows; infer_instance

instance publicDh_persistent (t : Term) : Persistent (publicDh (GF := GF) isPublic t) := by
  unfold publicDh; infer_instance

@[rocq_alias cryptis.public_minted]
theorem isPublic_minted (t : Term) : isPublic (GF := GF) t ⊢ minted t := by
  rw [isPublic_eq]; exact and_elim_l

/-! ### Free constructors and field operations -/

@[rocq_alias cryptis.public_TInt]
theorem isPublic_int (n : Int) : isPublic (GF := GF) (int n) ⊣⊢ True := by
  rw [isPublic_eq]
  constructor
  · exact true_intro
  · iintro -
    isplit
    · iapply (minted_int n).mpr; ipureintro; trivial
    ileft; iexists []; isplit; · ipureintro; exact .int n
    iempintro

@[rocq_alias cryptis.public_TPair]
theorem isPublic_pair (t₁ t₂ : Term) :
    isPublic (GF := GF) (pair t₁ t₂) ⊣⊢ isPublic t₁ ∧ isPublic t₂ := by
  rw [isPublic_eq]
  dsimp only [publicAtom]
  constructor
  · iintro ⟨-, H⟩
    icases H with (⟨%ts, %hd, H⟩ | ⟨%hm, -⟩ | ⟨%hd, -⟩ | H)
    · cases hd
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨#H1, H⟩
      icases BigSepL.bigSepL_singleton.mp $$ H with #H2
      isplit <;> iassumption
    · simp at hm
    · simp at hd
    · iexfalso; iexact H
  · iintro ⟨#H1, #H2⟩
    isplit
    · iapply (minted_pair t₁ t₂).mpr
      isplit
      · iapply isPublic_minted $$ H1
      · iapply isPublic_minted $$ H2
    ileft; iexists [t₁, t₂]; isplit; · ipureintro; exact .pair t₁ t₂
    iapply BigSepL.bigSepL_cons.mpr; isplitl []
    · iexact H1
    · iapply BigSepL.bigSepL_singleton.mpr; iexact H2

@[rocq_alias cryptis.public_TNonce]
theorem isPublic_nonce (a : Nonce) :
    isPublic (GF := GF) (nonce a) ⊣⊢ ◇ pnonce a ∧ metaInfo a.loc (nroot.@"minted") () := by
  rw [isPublic_eq, publicAtom]
  constructor
  · iintro ⟨#Hm, H⟩
    icases H with (⟨%ts, %hd, -⟩ | ⟨%hm, -⟩ | ⟨%hd, -⟩ | #H)
    · cases hd
    · simp at hm
    · simp at hd
    · isplit; · iexact H
      · iapply (minted_nonce a).mp $$ Hm
  · iintro ⟨#Hp, #Hm⟩
    isplit; · iapply (minted_nonce a).mpr $$ Hm
    iright; iright; iright; iexact Hp

@[rocq_alias cryptis.public_mod_atoms]
theorem isPublic_mod_atoms {t : Term} (hm : t.isMod = true) :
    isPublic (GF := GF) t ⊣⊢ [∗finset] x ∈ t.atoms, isPublic x := by
  have hvars : t.atoms = Frac.vars t.toFrac := by ext x; exact mem_atoms_iff
  rw [hvars, isPublic_eq]
  constructor
  · iintro ⟨-, H⟩
    icases H with (⟨%ts, %hd, -⟩ | ⟨-, #H⟩ | ⟨%hd, -⟩ | H)
    · exact absurd (hd.isMod_eq_false.symm.trans hm) (by decide)
    · iexact H
    · exact absurd (PreTerm.isMod_eq_false_of_isDh hd |>.symm.trans hm) (by decide)
    · cases t with
      | nonFree _ _ _ =>
        iexfalso
        iapply (by rfl : publicAtom (GF := GF) isPublic _ ⊢ False) $$ H
      | _ => simp [isMod, unfold, PreTerm.isMod] at hm
  · iintro #H
    isplit
    · iapply (minted_atoms t).mpr
      rw [hvars]
      iapply bigSepFinset_forall.mpr
      iintro %x %hx
      iapply isPublic_minted
      iapply bigSepFinset_forall.mp $$ H %x %hx
    iright; ileft; isplit; · ipureintro; exact hm
    iexact H

@[rocq_alias cryptis.public_atoms_iff]
theorem isPublic_atoms_iff (t : Term) :
    isPublic (GF := GF) t ⊣⊢ [∗finset] x ∈ t.atoms, isPublic x := by
  cases hm : t.isMod
  · rw [atoms_of_not_isMod hm, (bigSepFinset_singleton t).to_eq]; exact .rfl
  · exact isPublic_mod_atoms hm

@[rocq_alias cryptis.public_atoms]
theorem isPublic_atoms (t : Term) :
    ([∗finset] x ∈ t.atoms, isPublic (GF := GF) x) ⊢ isPublic t :=
  (isPublic_atoms_iff t).2

theorem toFrac_of_not_isMod {t : Term} (hm : t.isMod = false) : t.toFrac = Frac.var t := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac, PreTerm.toFrac_of_not_isMod hm, Frac.map_var]

theorem toFrac_opp (t : Term) : (opp t).toFrac = -t.toFrac := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_opp, Frac.map_neg unfold_injective, map_unfold_toFrac]

theorem toFrac_inv (t : Term) : (inv t).toFrac = t.toFrac⁻¹ := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_inv, Frac.map_inv unfold_injective, map_unfold_toFrac]

theorem toFrac_add (t₁ t₂ : Term) : (add t₁ t₂).toFrac = t₁.toFrac + t₂.toFrac := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_add, Frac.map_add unfold_injective, map_unfold_toFrac, map_unfold_toFrac]

theorem toFrac_mul (t₁ t₂ : Term) : (mul t₁ t₂).toFrac = t₁.toFrac * t₂.toFrac := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_mul, Frac.map_mul unfold_injective, map_unfold_toFrac, map_unfold_toFrac]

@[rocq_alias cryptis.public_TInv]
theorem isPublic_inv (t : Term) : isPublic (GF := GF) (inv t) ⊣⊢ isPublic t := by
  rw [(isPublic_atoms_iff (inv t)).to_eq, (isPublic_atoms_iff t).to_eq]
  have h : (inv t).atoms = t.atoms := by
    ext x; simp only [mem_atoms_iff, toFrac_inv, Frac.vars_inv]
  rw [h]; exact .rfl

@[rocq_alias cryptis.public_TOne]
theorem isPublic_one : ⊢ isPublic (GF := GF) one := by
  rw [(isPublic_atoms_iff one).to_eq]
  have h : one.atoms = ∅ := by ext x; simp [mem_atoms_iff]
  rw [h]; exact bigSepFinset_empty.2

@[rocq_alias cryptis.public_TZero]
theorem isPublic_zero : ⊢ isPublic (GF := GF) zero := by
  rw [(isPublic_atoms_iff zero).to_eq]
  have h : zero.atoms = ∅ := by ext x; simp [mem_atoms_iff]
  rw [h]; exact bigSepFinset_empty.2

@[rocq_alias cryptis.public_TOpp]
theorem isPublic_opp (t : Term) : isPublic (GF := GF) (opp t) ⊣⊢ isPublic t := by
  rw [(isPublic_atoms_iff (opp t)).to_eq, (isPublic_atoms_iff t).to_eq]
  have h : (opp t).atoms = t.atoms := by
    ext x; simp only [mem_atoms_iff, toFrac_opp, Frac.vars_neg]
  rw [h]; exact .rfl

@[rocq_alias cryptis.public_TMul]
theorem isPublic_mul (t₁ t₂ : Term) :
    isPublic (GF := GF) t₁ -∗ isPublic t₂ -∗ isPublic (mul t₁ t₂) := by
  rw [(isPublic_atoms_iff t₁).to_eq, (isPublic_atoms_iff t₂).to_eq, (isPublic_atoms_iff (mul t₁ t₂)).to_eq]
  simp only [bigSepFinset_forall.to_eq]
  iintro #H1 #H2 %x %hx
  have hx' : x ∈ Frac.vars (t₁.toFrac * t₂.toFrac) := by rwa [← toFrac_mul, ← mem_atoms_iff]
  have hall : Frac.AllVars (fun y => y ∈ t₁.atoms ∨ y ∈ t₂.atoms) (t₁.toFrac * t₂.toFrac) :=
    Frac.allVars_mul (fun y hy => .inl (mem_atoms_iff.mpr hy)) (fun y hy => .inr (mem_atoms_iff.mpr hy))
  rcases hall x hx' with h | h
  · iapply H1 $$ %x %h
  · iapply H2 $$ %x %h

@[rocq_alias cryptis.public_TSum]
theorem isPublic_add (t₁ t₂ : Term) :
    isPublic (GF := GF) t₁ -∗ isPublic t₂ -∗ isPublic (add t₁ t₂) := by
  rw [(isPublic_atoms_iff t₁).to_eq, (isPublic_atoms_iff t₂).to_eq, (isPublic_atoms_iff (add t₁ t₂)).to_eq]
  simp only [bigSepFinset_forall.to_eq]
  iintro #H1 #H2 %x %hx
  have hx' : x ∈ Frac.vars (t₁.toFrac + t₂.toFrac) := by rwa [← toFrac_add, ← mem_atoms_iff]
  have hall : Frac.AllVars (fun y => y ∈ t₁.atoms ∨ y ∈ t₂.atoms) (t₁.toFrac + t₂.toFrac) :=
    Frac.allVars_add (fun y hy => .inl (mem_atoms_iff.mpr hy)) (fun y hy => .inr (mem_atoms_iff.mpr hy))
  rcases hall x hx' with h | h
  · iapply H1 $$ %x %h
  · iapply H2 $$ %x %h

@[rocq_alias cryptis.public_TKey]
theorem isPublic_key (kt : KeyType) (t : Term) :
    isPublic (GF := GF) (key kt t) ⊣⊢ isPublic t ∨ minted t ∧ ⌜Spec.publicKeyType kt⌝ := by
  rw [isPublic_eq, publicAtom]
  constructor
  · iintro ⟨#Hm, H⟩
    icases H with (⟨%ts, %hd, H⟩ | ⟨%hm, -⟩ | ⟨%hd, -⟩ | #H)
    · cases hd
      ileft
      iapply BigSepL.bigSepL_singleton.mp $$ H
    · simp at hm
    · simp at hd
    · iright; isplit
      · iapply (minted_key kt t).mp $$ Hm
      · iexact H
  · iintro (#Hp | ⟨#Hm, %hkt⟩)
    · isplit
      · iapply (minted_key kt t).mpr; iapply isPublic_minted $$ Hp
      ileft; iexists [t]; isplit; · ipureintro; exact .key kt t
      iapply BigSepL.bigSepL_singleton.mpr; iexact Hp
    · isplit
      · iapply (minted_key kt t).mpr $$ Hm
      iright; iright; iright; ipureintro; exact hkt

@[rocq_alias cryptis.public_TSeal]
theorem isPublic_sealed (k t : Term) :
    isPublic (GF := GF) (sealed k t) ⊣⊢
      isPublic k ∧ isPublic t ∨ minted (sealed k t) ∧ sealCond isPublic k t := by
  rw [isPublic_eq, publicAtom]
  constructor
  · iintro ⟨#Hm, H⟩
    icases H with (⟨%ts, %hd, H⟩ | ⟨%hm, -⟩ | ⟨%hd, -⟩ | #H)
    · cases hd
      ileft
      icases BigSepL.bigSepL_cons.mp $$ H with ⟨#H1, H⟩
      icases BigSepL.bigSepL_singleton.mp $$ H with #H2
      isplit <;> iassumption
    · simp at hm
    · simp at hd
    · iright; isplit
      · iexact Hm
      · iexact H
  · iintro (⟨#Hk, #Ht⟩ | ⟨#Hm, #Hs⟩)
    · isplit
      · iapply (minted_sealed k t).mpr
        isplit; · iapply isPublic_minted $$ Hk
        · iapply isPublic_minted $$ Ht
      ileft; iexists [k, t]; isplit; · ipureintro; exact .sealed k t
      iapply BigSepL.bigSepL_cons.mpr; isplitl []
      · iexact Hk
      · iapply BigSepL.bigSepL_singleton.mpr; iexact Ht
    · isplit; · iexact Hm
      iright; iright; iright; iexact Hs

@[rocq_alias cryptis.public_open]
theorem isPublic_open {k k' t : Term} (h : Spec.openKey k = some k') :
    isPublic (GF := GF) (sealed k t) -∗ isPublic k' -∗ isPublic t := by
  iintro #Hs #Hk'
  icases (isPublic_sealed k t).mp $$ Hs with (⟨-, #Ht⟩ | ⟨-, #Hc⟩)
  · iexact Ht
  · cases hf : k.functionality with
    | none =>
      cases k with
      | key kt _ => cases kt <;> simp [Spec.openKey] at h <;> simp [Term.functionality] at hf
      | _ => simp [Spec.openKey] at h
    | some F =>
      have hsc : sealCond (GF := GF) isPublic k t ⊢
          ⌜Spec.isSealKey k⌝ ∧ wfSeal F (Spec.skey k) t ∧ openCond isPublic k t := by
        unfold sealCond; rw [hf]
      have hoc : openCond (GF := GF) isPublic k t ⊢ □ (isPublic k' → isPublic t) := by
        unfold openCond; rw [h]
      icases hsc $$ Hc with ⟨-, -, #Ho⟩
      ihave #Ho' := hoc $$ Ho
      iapply Ho' $$ Hk'

@[rocq_alias cryptis.public_THash]
theorem isPublic_hash (t : Term) :
    isPublic (GF := GF) (hash t) ⊣⊢ isPublic t ∨ minted t ∧ wfHash t := by
  rw [isPublic_eq, publicAtom]
  constructor
  · iintro ⟨#Hm, H⟩
    icases H with (⟨%ts, %hd, H⟩ | ⟨%hm, -⟩ | ⟨%hd, -⟩ | #H)
    · cases hd
      ileft; iapply BigSepL.bigSepL_singleton.mp $$ H
    · simp at hm
    · simp at hd
    · iright; isplit; · iapply (minted_hash t).mp $$ Hm
      · iexact H
  · iintro (#Hp | ⟨#Hm, #Hw⟩)
    · isplit
      · iapply (minted_hash t).mpr; iapply isPublic_minted $$ Hp
      ileft; iexists [t]; isplit; · ipureintro; exact .hash t
      iapply BigSepL.bigSepL_singleton.mpr; iexact Hp
    · isplit
      · iapply (minted_hash t).mpr $$ Hm
      iright; iright; iright; iexact Hw

@[rocq_alias cryptis.public_THashIS]
theorem isPublic_hash_intro {N : Namespace} {φ : Term → IProp GF} {t : Term} :
    hashPred N φ -∗ minted t -∗ ▷ □ φ t -∗ isPublic (hash (Spec.tag (ofNamespace N) t)) := by
  iintro #Hφ #Hm #H
  iapply (isPublic_hash _).mpr
  iright; isplit
  · iapply (minted_tag N t).mpr $$ Hm
  · unfold wfHash
    iexists N, t, φ
    isplit; · ipureintro; rfl
    isplit; · iexact Hφ
    · iintro !>; inext; iexact H

/-! ### Group elements -/

theorem toFrac_log_gone (k : Term) : toFrac (log k gone) = 0 := by
  apply Frac.map_injective unfold_injective
  simp [map_unfold_toFrac]

theorem toFrac_log_ginv (k t : Term) : toFrac (log k (ginv t)) = -toFrac (log k t) := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_log, preVec_ginv, Finsupp.neg_apply,
    Frac.map_neg unfold_injective, map_unfold_toFrac, preFrac_log]

theorem toFrac_log_gmul (k t₁ t₂ : Term) :
    toFrac (log k (gmul t₁ t₂)) = toFrac (log k t₁) + toFrac (log k t₂) := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_log, preVec_gmul, Finsupp.add_apply,
    Frac.map_add unfold_injective, map_unfold_toFrac, map_unfold_toFrac, preFrac_log, preFrac_log]

theorem toFrac_log_exp (k t₁ t₂ : Term) :
    toFrac (log k (exp t₁ t₂)) = toFrac (log k t₁) * toFrac t₂ := by
  apply Frac.map_injective unfold_injective
  rw [map_unfold_toFrac, preFrac_log, preVec_exp, Frac.map_mul unfold_injective,
    map_unfold_toFrac, map_unfold_toFrac, preFrac_log]
  change t₂.preFrac * t₁.preVec k.unfold = t₁.preVec k.unfold * t₂.preFrac
  ring

theorem toFrac_ofPoly_mono {ν : Multiset Term} (hν : ∀ x ∈ ν, x.isMod = false) :
    toFrac (ofFrac (Frac.ofPoly (Poly.mono ν))) = Frac.ofPoly (Poly.mono ν) := by
  apply toFrac_ofFrac
  intro x hx
  rw [Frac.vars_ofPoly, Poly.mem_vars_iff] at hx
  obtain ⟨m, hm, hxm⟩ := hx
  rw [Poly.monos_mono, Finset.mem_singleton] at hm
  exact hν x (hm ▸ hxm)

theorem toFrac_log_expMono {k k' : Term} {ν : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) :
    toFrac (log k' (expMono k ν)) = if k' = k then Frac.ofPoly (Poly.mono ν) else 0 := by
  rw [expMono, toFrac_log_exp, toFrac_log_of_not_isDh hk, toFrac_ofPoly_mono hν]
  split_ifs <;> simp

private theorem expMono_zero (k : Term) : expMono k 0 = k := by
  rw [expMono, Poly.mono_zero, Frac.ofPoly_one]
  have h1 : ofFrac (1 : Frac Term) = one := toFrac_injective (by
    rw [toFrac_one, toFrac_ofFrac (Frac.allVars_one _)])
  rw [h1, exp_one]

private theorem expMono_exp {k y : Term} {ν : Multiset Term}
    (hν : ∀ x ∈ ν, x.isMod = false) (hy : y.isMod = false) :
    exp (expMono k ν) y = expMono k (y ::ₘ ν) := by
  rw [expMono, expMono, exp_exp]
  congr 1
  apply toFrac_injective
  have hyν : ∀ x ∈ y ::ₘ ν, x.isMod = false := fun x hx =>
    (Multiset.mem_cons.mp hx).elim (fun h => h ▸ hy) (hν x)
  rw [toFrac_mul, toFrac_ofPoly_mono hν, toFrac_ofPoly_mono hyν]
  have hty : toFrac y = Frac.var y := by
    apply Frac.map_injective unfold_injective
    rw [map_unfold_toFrac, preFrac, PreTerm.toFrac_of_not_isMod hy, Frac.map_var]
  rw [hty, ← Multiset.singleton_add, Poly.mono_add, Poly.mono_singleton, Frac.ofPoly_mul, _root_.mul_comm]

private theorem publicDh_intro {P : Term → IProp GF} {t : Term} :
    (∀ k, ([∗finset] y ∈ (Frac.den (toFrac (log k t))).vars, P y) ∧
      ∀ ν, ⌜ν ∈ Poly.monos (Frac.num (toFrac (log k t)))⌝ → allows P k ν) ⊢
      publicDh P t :=
  .rfl

private theorem allows_intro {P : Term → IProp GF} {k : Term} {ν : Multiset Term} :
    ([∗multiset] x ∈ ν, □ (P x → P (expMono k (ν.erase x)))) ∧
      ((⌜ν = 0⌝ ∧ P k) ∨
       (∃ x, ⌜x ∈ ν⌝ ∧ (P x ∨ expPred x (expMono k ν)) ∧ P (expMono k (ν.erase x))) ∨
       (⌜ν ≠ 0⌝ ∧ [∗multiset] x ∈ ν, expPred x (expMono k ν))) ⊢
      allows P k ν :=
  .rfl

private theorem publicDh_elim {P : Term → IProp GF} {t : Term} (k : Term) :
    publicDh P t ⊢ ([∗finset] y ∈ (Frac.den (toFrac (log k t))).vars, P y) ∧
      ∀ ν, ⌜ν ∈ Poly.monos (Frac.num (toFrac (log k t)))⌝ → allows P k ν := by
  unfold publicDh
  exact forall_elim k

private theorem allows_elim {P : Term → IProp GF} {k : Term} {ν : Multiset Term} :
    allows P k ν ⊢
      ([∗multiset] x ∈ ν, □ (P x → P (expMono k (ν.erase x)))) ∧
      ((⌜ν = 0⌝ ∧ P k) ∨
       (∃ x, ⌜x ∈ ν⌝ ∧ (P x ∨ expPred x (expMono k ν)) ∧ P (expMono k (ν.erase x))) ∨
       (⌜ν ≠ 0⌝ ∧ [∗multiset] x ∈ ν, expPred x (expMono k ν))) :=
  .rfl

private theorem erase_cons_tail_ne {x y : Term} (ν : Multiset Term) (hxy : x ≠ y) :
    (y ::ₘ ν).erase x = y ::ₘ (ν.erase x) := by
  ext z
  by_cases hzx : z = x
  · subst hzx
    rw [Multiset.count_erase_self, Multiset.count_cons_of_ne hxy, Multiset.count_cons_of_ne hxy,
      Multiset.count_erase_self]
  · rw [Multiset.count_erase_of_ne hzx]
    by_cases hzy : z = y
    · subst hzy; rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_erase_of_ne hzx]
    · rw [Multiset.count_cons_of_ne hzy, Multiset.count_cons_of_ne hzy, Multiset.count_erase_of_ne hzx]

omit [PublicGS GF] in
private theorem minted_expMono_intro {k : Term} {ν : Multiset Term}
    (hν : ∀ x ∈ ν, x.isMod = false) :
    minted (GF := GF) k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗ minted (expMono k ν) := by
  iintro #Hmk #Hmν
  iapply minted_exp_intro
  isplit; · iexact Hmk
  iapply (minted_atoms _).mpr
  iapply bigSepFinset_forall.mpr
  iintro %x %hx
  rw [mem_atoms_iff, toFrac_ofPoly_mono hν, Frac.vars_ofPoly, Poly.mem_vars_iff] at hx
  obtain ⟨m, hm, hxm⟩ := hx
  rw [Poly.monos_mono, Finset.mem_singleton] at hm
  iapply Hmν $$ %x %(hm ▸ hxm)

private theorem num_atoms_log {k t : Term} {ν : Multiset Term}
    (hν : ν ∈ Poly.monos (Frac.num (toFrac (log k t)))) :
    ∀ x ∈ ν, x.isMod = false := fun _ hx =>
  not_isMod_of_mem_atoms (mem_atoms_iff.mpr (Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hν, hx⟩)))

@[rocq_alias cryptis.public_public_dh]
theorem isPublic_publicDh (t : Term) :
    isPublic (GF := GF) t ⊣⊢ minted t ∧ □ publicDh isPublic t := by
  cases hd : t.isDh
  · constructor
    · iintro #Hp
      isplit; · iapply isPublic_minted $$ Hp
      iintro !>; iapply publicDh_intro; iintro %k
      rw [toFrac_log_of_not_isDh hd]
      by_cases hkt : k = t
      · subst hkt
        simp only [↓reduceIte, Frac.den_one, Frac.num_one]
        isplit
        · rw [MvPolynomial.vars_one]; iapply bigSepFinset_empty.mpr; iempintro
        · iintro %ν %hν
          rw [← Poly.mono_zero, Poly.monos_mono, Finset.mem_singleton] at hν
          subst hν
          unfold allows
          isplit; · iapply bigSepMultiset_zero.mpr; iempintro
          · ileft; isplit; · ipureintro; rfl
            · iexact Hp
      · simp only [hkt, ↓reduceIte, Frac.den_zero, Frac.num_zero]
        isplit
        · rw [MvPolynomial.vars_one]; iapply bigSepFinset_empty.mpr; iempintro
        · iintro %ν %hν
          simp at hν
    · iintro ⟨-, #Hg⟩
      icases publicDh_elim t $$ Hg with ⟨-, #H⟩
      have h0 : (0 : Multiset Term) ∈ Poly.monos (Frac.num (toFrac (log t t))) := by
        rw [toFrac_log_of_not_isDh hd]
        simp only [↓reduceIte, Frac.num_one]
        rw [← Poly.mono_zero, Poly.monos_mono]; exact Finset.mem_singleton_self 0
      ihave #Ha := H $$ %(0 : Multiset Term) %h0
      icases allows_elim $$ Ha with ⟨-, (⟨-, #Hp⟩ | ⟨%x, %hx, -⟩ | ⟨%hne, -⟩)⟩
      · iexact Hp
      · simp at hx
      · exact absurd rfl hne
  · rw [isPublic_eq]
    constructor
    · iintro ⟨#Hm, H⟩
      isplit; · iexact Hm
      icases H with (⟨%ts, %hdec, -⟩ | ⟨%hm, -⟩ | ⟨-, #Hg⟩ | H)
      · exact absurd (hdec.isDh_eq_false.symm.trans hd) (by decide)
      · exact absurd (PreTerm.isMod_eq_false_of_isDh hd |>.symm.trans hm) (by decide)
      · iexact Hg
      · cases t with
        | nonFree _ _ _ =>
          iexfalso
          iapply (by rfl : publicAtom (GF := GF) isPublic _ ⊢ False) $$ H
        | _ => simp [isDh, unfold, PreTerm.isDh] at hd
    · iintro ⟨#Hm, #Hg⟩
      isplit; · iexact Hm
      iright; iright; ileft; isplit; · ipureintro; exact hd
      iexact Hg

private theorem isPublic_expMono {k : Term} {ν : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) :
    isPublic (GF := GF) (expMono k ν) ⊣⊢ minted (expMono k ν) ∧ allows isPublic k ν := by
  rw [(isPublic_publicDh (expMono k ν)).to_eq]
  constructor
  · iintro ⟨#Hm, #Hg⟩
    isplit; · iexact Hm
    icases publicDh_elim k $$ Hg with ⟨-, #H⟩
    have hmem : ν ∈ Poly.monos (Frac.num (toFrac (log k (expMono k ν)))) := by
      rw [toFrac_log_expMono hk hν]
      simp only [↓reduceIte, Frac.num_ofPoly, Poly.monos_mono, Finset.mem_singleton]
    iapply H $$ %ν %hmem
  · iintro ⟨#Hm, #Hj⟩
    isplit; · iexact Hm
    iintro !>; iapply publicDh_intro; iintro %k'
    rw [toFrac_log_expMono hk hν]
    by_cases hkk' : k' = k
    · subst hkk'
      simp only [↓reduceIte, Frac.den_ofPoly, Frac.num_ofPoly]
      isplit
      · rw [MvPolynomial.vars_one]; iapply bigSepFinset_empty.mpr; iempintro
      · iintro %ν' %hν'
        rw [Poly.monos_mono, Finset.mem_singleton] at hν'
        subst hν'; iexact Hj
    · simp only [hkk', ↓reduceIte, Frac.den_zero, Frac.num_zero]
      isplit
      · rw [MvPolynomial.vars_one]; iapply bigSepFinset_empty.mpr; iempintro
      · iintro %ν' %hν'; simp at hν'

private theorem allows_strip {k x : Term} {ν : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ y ∈ ν, y.isMod = false) (hx : x ∈ ν) :
    isPublic (GF := GF) x -∗ allows isPublic k ν -∗ allows isPublic k (ν.erase x) := by
  iintro #Hpx #Ha
  icases allows_elim $$ Ha with ⟨#Hs, -⟩
  have hν' : ∀ y ∈ ν.erase x, y.isMod = false := fun y hy => hν y (Multiset.mem_of_mem_erase hy)
  ihave Hsx := bigSepMultiset_mem hx $$ Hs
  ihave Hp := Hsx $$ Hpx
  icases (isPublic_expMono hk hν').mp $$ Hp with ⟨-, #Ha'⟩
  iexact Ha'

private theorem allows_add {k y : Term} {ν : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) (hy : y.isMod = false) :
    minted (GF := GF) k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗ isPublic y -∗
      allows isPublic k ν -∗ allows isPublic k (y ::ₘ ν) := by
  induction hn : ν.card using Nat.strong_induction_on generalizing ν with
  | ind n ih =>
    iintro #Hmk #Hmν #Hpy #Hjν
    have hEy : (y ::ₘ ν).erase y = ν := Multiset.erase_cons_head y ν
    ihave #Hpν : isPublic (expMono k ν) $$ []
    · iapply (isPublic_expMono hk hν).mpr
      isplit
      · iapply minted_expMono_intro hν $$ Hmk Hmν
      · iexact Hjν
    iapply allows_intro
    isplit
    · iapply bigSepMultiset_forall.mpr
      iintro %x %hx !> #Hpx
      by_cases hxy : x = y
      · subst hxy; rw [hEy]; iexact Hpν
      · have hxν : x ∈ ν := (Multiset.mem_cons.mp hx).resolve_left hxy
        have hE2 : (y ::ₘ ν).erase x = y ::ₘ (ν.erase x) := erase_cons_tail_ne ν hxy
        rw [hE2]
        have hx' : ∀ z ∈ ν.erase x, z.isMod = false := fun z hz => hν z (Multiset.mem_of_mem_erase hz)
        have hyx : ∀ z ∈ y ::ₘ ν.erase x, z.isMod = false := fun z hz =>
          (Multiset.mem_cons.mp hz).elim (fun h => h ▸ hy) (hx' z)
        ihave #Hjx : allows isPublic k (ν.erase x) $$ []
        · iapply allows_strip hk hν hxν $$ Hpx Hjν
        have hlt : (ν.erase x).card < n := by
          rw [← hn, Multiset.card_erase_of_mem hxν]
          exact Nat.pred_lt (Nat.ne_of_gt (Multiset.card_pos.mpr fun h0 => by simp [h0] at hxν))
        ihave #Hmx : □ (∀ z, ⌜z ∈ ν.erase x⌝ → minted z) $$ []
        · iintro !> %z %hz; iapply Hmν $$ %z %(Multiset.mem_of_mem_erase hz)
        ihave #Hj' := ih _ hlt hx' rfl $$ Hmk Hmx Hpy Hjx
        iapply (isPublic_expMono hk hyx).mpr
        isplit
        · iapply minted_expMono_intro hyx $$ Hmk []
          iintro !> %z %hz
          rcases Multiset.mem_cons.mp hz with rfl | hz
          · iapply isPublic_minted $$ Hpy
          · iapply Hmx $$ %z %hz
        · iexact Hj'
    · iright; ileft
      iexists y
      isplit; · ipureintro; exact Multiset.mem_cons_self y ν
      rw [hEy]
      isplit; · ileft; iexact Hpy
      · iexact Hpν

private theorem allows_strips {k : Term} {ν δ : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) (hsub : δ ≤ ν) :
    □ (∀ x, ⌜x ∈ δ⌝ → isPublic (GF := GF) x) -∗
      allows isPublic k ν -∗ allows isPublic k (ν - δ) := by
  induction δ using Multiset.induction_on with
  | empty =>
    iintro - #Hj
    rw [Multiset.sub_zero]; iexact Hj
  | cons x δ ih =>
    iintro #Hpδ #Hj
    have hsub' : δ ≤ ν := (Multiset.le_cons_self δ x).trans hsub
    ihave #Hj' := ih hsub' $$ [] Hj
    · iintro !> %z %hz; iapply Hpδ $$ %z %(Multiset.mem_cons_of_mem hz)
    have hδ : ∀ z ∈ ν - δ, z.isMod = false := fun z hz => hν z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)
    have hxνδ : x ∈ ν - δ := by
      rw [← Multiset.count_pos, Multiset.count_sub]
      have hc := Multiset.le_iff_count.mp hsub x
      rw [Multiset.count_cons_self] at hc
      omega
    have hsub_eq : ν - (x ::ₘ δ) = (ν - δ).erase x := by
      ext z
      by_cases hzx : z = x
      · subst hzx
        rw [Multiset.count_sub, Multiset.count_cons_self, Multiset.count_erase_self, Multiset.count_sub]
        omega
      · rw [Multiset.count_sub, Multiset.count_cons_of_ne hzx, Multiset.count_erase_of_ne hzx,
          Multiset.count_sub]
    rw [hsub_eq]
    iapply allows_strip hk hδ hxνδ $$ [] Hj'
    iapply Hpδ $$ %x %(Multiset.mem_cons_self x δ)

private theorem allows_adds {k : Term} {ν β : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) (hβ : ∀ x ∈ β, x.isMod = false) :
    minted (GF := GF) k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗
      □ (∀ x, ⌜x ∈ β⌝ → isPublic x) -∗
      allows isPublic k ν -∗ allows isPublic k (β + ν) := by
  induction β using Multiset.induction_on with
  | empty =>
    iintro - - - #Hj
    rw [_root_.zero_add]; iexact Hj
  | cons y β ih =>
    iintro #Hmk #Hmν #Hpβ #Hj
    have hβ' : ∀ x ∈ β, x.isMod = false := fun x hx => hβ x (Multiset.mem_cons_of_mem hx)
    have hy : y.isMod = false := hβ y (Multiset.mem_cons_self y β)
    have hβν : ∀ x ∈ β + ν, x.isMod = false := fun x hx =>
      (Multiset.mem_add.mp hx).elim (hβ' x) (hν x)
    ihave #Hj' := ih hβ' $$ Hmk Hmν [] Hj
    · iintro !> %x %hx; iapply Hpβ $$ %x %(Multiset.mem_cons_of_mem hx)
    rw [Multiset.cons_add]
    iapply allows_add hk hβν hy $$ Hmk [] [] Hj'
    · iintro !> %x %hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · iapply isPublic_minted; iapply Hpβ $$ %x %(Multiset.mem_cons_of_mem hx)
      · iapply Hmν $$ %x %hx
    · iapply Hpβ $$ %y %(Multiset.mem_cons_self y β)

private theorem allows_shift {k : Term} {μ ν : Multiset Term} {A : Finset Term}
    (hk : k.isDh = false) (hμ : ∀ x ∈ μ, x.isMod = false) (hν : ∀ x ∈ ν, x.isMod = false)
    (hes : PolyRestrict.secretPart (fun y => decide (y ∈ A)) μ =
           PolyRestrict.secretPart (fun y => decide (y ∈ A)) ν) :
    □ (∀ y, ⌜y ∈ A⌝ → isPublic (GF := GF) y) -∗
      minted k -∗ □ (∀ x, ⌜x ∈ ν⌝ → minted x) -∗
      allows isPublic k μ -∗ allows isPublic k ν := by
  iintro #HpA #Hmk #Hmν #Hj
  have hinA : ∀ z, μ.count z ≠ ν.count z → z ∈ A := by
    intro z hne
    by_contra hzA
    apply hne
    have := congrArg (Multiset.count z) hes
    simp only [PolyRestrict.secretPart, Multiset.count_filter, hzA, decide_false, Bool.not_false,
      ↓reduceIte] at this
    exact this
  have hsub : μ - ν ≤ μ := Multiset.sub_le_self μ ν
  ihave #Hj1 := allows_strips hk hμ hsub $$ [] Hj
  · iintro !> %x %hx
    iapply HpA $$ %x %(hinA x (by
      rw [← Multiset.count_pos, Multiset.count_sub] at hx; omega))
  have hEν : ν = (ν - μ) + (μ - (μ - ν)) := by
    ext z; simp only [Multiset.count_add, Multiset.count_sub]; omega
  have hμδ : ∀ x ∈ μ - (μ - ν), x.isMod = false := fun x hx =>
    hμ x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  have hβ : ∀ x ∈ ν - μ, x.isMod = false := fun x hx =>
    hν x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  ihave #Hres : allows isPublic k ((ν - μ) + (μ - (μ - ν))) $$ []
  · iapply allows_adds hk hμδ hβ $$ Hmk [] [] Hj1
    · iintro !> %x %hx
      iapply Hmν $$ %x %(by
        rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_sub] at hx
        rw [← Multiset.count_pos]; omega)
    · iintro !> %x %hx
      iapply HpA $$ %x %(hinA x (by
        rw [← Multiset.count_pos, Multiset.count_sub] at hx; omega))
  iapply (by rw [← hEν] : allows (GF := GF) isPublic k ((ν - μ) + (μ - (μ - ν))) ⊢ allows isPublic k ν) $$ Hres

@[rocq_alias cryptis.public_TGInv]
theorem isPublic_ginv (t : Term) : isPublic (GF := GF) (ginv t) ⊣⊢ isPublic t := by
  rw [(isPublic_publicDh (ginv t)).to_eq, (isPublic_publicDh t).to_eq, (minted_ginv t).to_eq]
  refine and_congr .rfl (intuitionistically_congr ?_)
  unfold publicDh
  refine forall_congr fun k => ?_
  rw [toFrac_log_ginv, Frac.den_neg, Frac.num_neg]
  refine and_congr .rfl (forall_congr fun ν => ?_)
  have hm : ν ∈ Poly.monos (-Frac.num (toFrac (log k t))) ↔
      ν ∈ Poly.monos (Frac.num (toFrac (log k t))) := by
    simp [Poly.mem_monos]
  simp only [hm]
  exact .rfl

@[rocq_alias cryptis.public_TGMul]
theorem isPublic_gmul (t₁ t₂ : Term) :
    isPublic (GF := GF) t₁ -∗ isPublic t₂ -∗ isPublic (gmul t₁ t₂) := by
  iintro #Hp1 #Hp2
  ihave #Hm : minted (gmul t₁ t₂) $$ []
  · iapply minted_gmul_intro; isplit
    · iapply isPublic_minted $$ Hp1
    · iapply isPublic_minted $$ Hp2
  iapply (isPublic_publicDh (gmul t₁ t₂)).mpr
  isplit; · iexact Hm
  icases (isPublic_publicDh t₁).mp $$ Hp1 with ⟨-, #Hg1⟩
  icases (isPublic_publicDh t₂).mp $$ Hp2 with ⟨-, #Hg2⟩
  iintro !>; iapply publicDh_intro; iintro %k
  set r₁ := toFrac (log k t₁)
  set r₂ := toFrac (log k t₂)
  have hEr : toFrac (log k (gmul t₁ t₂)) = r₁ + r₂ := toFrac_log_gmul k t₁ t₂
  icases publicDh_elim k $$ Hg1 with ⟨#Hd1, #Hn1⟩
  icases publicDh_elim k $$ Hg2 with ⟨#Hd2, #Hn2⟩
  set A := (Frac.den r₁).vars ∪ (Frac.den r₂).vars
  ihave #HpA : □ (∀ y, ⌜y ∈ A⌝ → isPublic y) $$ []
  · iintro !> %y %hy
    rcases Finset.mem_union.mp hy with h | h
    · iapply bigSepFinset_forall.mp $$ Hd1 %y %h
    · iapply bigSepFinset_forall.mp $$ Hd2 %y %h
  isplit
  · iapply bigSepFinset_forall.mpr
    iintro %y %hy
    iapply HpA $$ %y %(by rw [hEr] at hy; exact Frac.vars_den_add r₁ r₂ hy)
  · iintro %ν %hνr
    have hnr : toFrac (log k (gmul t₁ t₂)) ≠ 0 := Frac.ne_zero_of_mem_num_monos hνr
    have hkD : k.isDh = false := not_isDh_of_log_ne_zero hnr
    icases minted_dh hnr $$ Hm with ⟨#Hmk, #Hmv⟩
    let pub : Term → Bool := fun y => decide (y ∈ A)
    have hres : PolyRestrict.restrict pub (PolyRestrict.secretPart pub ν) (Frac.num (r₁ + r₂)) ≠ 0 :=
      PolyRestrict.restrict_ne_zero_iff.mpr ⟨ν, hEr ▸ hνr, rfl⟩
    have ho₁ : PolyRestrict.OverPub pub (Frac.den r₁) := fun y hy =>
      decide_eq_true (Finset.mem_union_left _ hy)
    have ho₂ : PolyRestrict.OverPub pub (Frac.den r₂) := fun y hy =>
      decide_eq_true (Finset.mem_union_right _ hy)
    have hνA : ∀ x ∈ ν, x.isMod = false := num_atoms_log hνr
    ihave #Hmν : □ (∀ x, ⌜x ∈ ν⌝ → minted x) $$ []
    · iintro !> %x %hx
      iapply Hmv $$ %x %(Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hνr, hx⟩))
    rcases PolyRestrict.restrict_add_frac ho₁ ho₂ hres with h1 | h2
    · obtain ⟨μ, hμN, heμ⟩ := PolyRestrict.restrict_ne_zero_iff.mp h1
      iapply allows_shift hkD (num_atoms_log hμN) hνA heμ $$ HpA Hmk Hmν []
      iapply Hn1 $$ %μ %hμN
    · obtain ⟨μ, hμN, heμ⟩ := PolyRestrict.restrict_ne_zero_iff.mp h2
      iapply allows_shift hkD (num_atoms_log hμN) hνA heμ $$ HpA Hmk Hmν []
      iapply Hn2 $$ %μ %hμN

@[rocq_alias cryptis.public_TExp]
theorem isPublic_exp (t₁ t₂ : Term) :
    isPublic (GF := GF) t₁ -∗ isPublic t₂ -∗ isPublic (exp t₁ t₂) := by
  iintro #Hp1 #Hp2
  ihave #Hm : minted (exp t₁ t₂) $$ []
  · iapply minted_exp_intro; isplit
    · iapply isPublic_minted $$ Hp1
    · iapply isPublic_minted $$ Hp2
  ihave #Ha2 := (isPublic_atoms_iff t₂).mp $$ Hp2
  iapply (isPublic_publicDh (exp t₁ t₂)).mpr
  isplit; · iexact Hm
  icases (isPublic_publicDh t₁).mp $$ Hp1 with ⟨-, #Hg1⟩
  iintro !>; iapply publicDh_intro; iintro %k
  set r₁ := toFrac (log k t₁)
  set ε := toFrac t₂
  have hEr : toFrac (log k (exp t₁ t₂)) = r₁ * ε := toFrac_log_exp k t₁ t₂
  icases publicDh_elim k $$ Hg1 with ⟨#Hd1, #Hn1⟩
  set A := (Frac.den r₁).vars ∪ Frac.vars ε
  ihave #HpA : □ (∀ y, ⌜y ∈ A⌝ → isPublic y) $$ []
  · iintro !> %y %hy
    rcases Finset.mem_union.mp hy with h | h
    · iapply bigSepFinset_forall.mp $$ Hd1 %y %h
    · iapply bigSepFinset_forall.mp $$ Ha2 %y %(mem_atoms_iff.mpr h)
  isplit
  · iapply bigSepFinset_forall.mpr
    iintro %y %hy
    iapply HpA $$ %y %(by
      rw [hEr] at hy
      rcases Finset.mem_union.mp (Frac.vars_den_mul r₁ ε hy) with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h))
  · iintro %ν %hνr
    have hnr : toFrac (log k (exp t₁ t₂)) ≠ 0 := Frac.ne_zero_of_mem_num_monos hνr
    have hkD : k.isDh = false := not_isDh_of_log_ne_zero hnr
    icases minted_dh hnr $$ Hm with ⟨#Hmk, #Hmv⟩
    let pub : Term → Bool := fun y => decide (y ∈ A)
    have hres : PolyRestrict.restrict pub (PolyRestrict.secretPart pub ν) (Frac.num (r₁ * ε)) ≠ 0 :=
      PolyRestrict.restrict_ne_zero_iff.mpr ⟨ν, hEr ▸ hνr, rfl⟩
    have ho₁ : PolyRestrict.OverPub pub (Frac.den r₁) := fun y hy =>
      decide_eq_true (Finset.mem_union_left _ hy)
    have hon : PolyRestrict.OverPub pub (Frac.num ε) := fun y hy =>
      decide_eq_true (Finset.mem_union_right _ (Finset.mem_union_left _ hy))
    have hod : PolyRestrict.OverPub pub (Frac.den ε) := fun y hy =>
      decide_eq_true (Finset.mem_union_right _ (Finset.mem_union_right _ hy))
    have hνA : ∀ x ∈ ν, x.isMod = false := num_atoms_log hνr
    ihave #Hmν : □ (∀ x, ⌜x ∈ ν⌝ → minted x) $$ []
    · iintro !> %x %hx
      iapply Hmv $$ %x %(Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hνr, hx⟩))
    obtain ⟨μ, hμN, heμ⟩ :=
      PolyRestrict.restrict_ne_zero_iff.mp (PolyRestrict.restrict_mul_frac ho₁ hon hod hres)
    iapply allows_shift hkD (num_atoms_log hμN) hνA heμ $$ HpA Hmk Hmν []
    iapply Hn1 $$ %μ %hμN

@[rocq_alias cryptis.public_TGOne]
theorem isPublic_gone : ⊢ isPublic (GF := GF) gone := by
  iapply (isPublic_publicDh gone).mpr
  isplit; · iapply minted_gone.mpr; ipureintro; trivial
  iintro !>; iapply publicDh_intro; iintro %k
  rw [toFrac_log_gone, Frac.den_zero, Frac.num_zero]
  isplit
  · rw [MvPolynomial.vars_one]; iapply bigSepFinset_empty.mpr; iempintro
  · iintro %ν %hν; simp at hν

@[rocq_alias cryptis.False_public]
theorem isPublic_of_later_false (t : Term) : minted (GF := GF) t -∗ ▷ False -∗ isPublic t := by
  induction t using tsizeRec with | step t ih
  iintro #Hm #Hc
  cases hd : t.isDh
  · cases hm : t.isMod
    · rw [isPublic_eq]
      isplit; · iexact Hm
      cases t with
      | int n =>
        ileft; iexists []; isplit; · ipureintro; exact .int n
        iempintro
      | pair t₁ t₂ =>
        icases (minted_pair t₁ t₂).mp $$ Hm with ⟨#Hm1, #Hm2⟩
        ileft; iexists [t₁, t₂]; isplit; · ipureintro; exact .pair t₁ t₂
        iapply BigSepL.bigSepL_cons.mpr; isplitl []
        · iapply ih t₁ (by simp) $$ Hm1 Hc
        · iapply BigSepL.bigSepL_singleton.mpr; iapply ih t₂ (by simp) $$ Hm2 Hc
      | nonce a =>
        iright; iright; iright; unfold publicAtom BIBase.except0; ileft; iexact Hc
      | key kt t' =>
        ihave #Hm' := (minted_key kt t').mp $$ Hm
        ileft; iexists [t']; isplit; · ipureintro; exact .key kt t'
        iapply BigSepL.bigSepL_singleton.mpr; iapply ih t' (by simp) $$ Hm' Hc
      | sealed k t' =>
        icases (minted_sealed k t').mp $$ Hm with ⟨#Hm1, #Hm2⟩
        ileft; iexists [k, t']; isplit; · ipureintro; exact .sealed k t'
        iapply BigSepL.bigSepL_cons.mpr; isplitl []
        · iapply ih k (by simp) $$ Hm1 Hc
        · iapply BigSepL.bigSepL_singleton.mpr; iapply ih t' (by simp) $$ Hm2 Hc
      | hash t' =>
        ihave #Hm' := (minted_hash t').mp $$ Hm
        ileft; iexists [t']; isplit; · ipureintro; exact .hash t'
        iapply BigSepL.bigSepL_singleton.mpr; iapply ih t' (by simp) $$ Hm' Hc
      | nonFree pt _ hnf =>
        simp only [isMod, isDh, unfold] at hm hd
        simp [PreTerm.isNonFree, hm, hd] at hnf
    · rw [isPublic_eq]
      isplit; · iexact Hm
      iright; ileft; isplit; · ipureintro; exact hm
      iapply bigSepFinset_forall.mpr
      iintro %x %hx
      have hxa : x ∈ t.atoms := mem_atoms_iff.mpr hx
      iapply ih x (tsize_atoms_lt hm hxa) $$ [] Hc
      ihave #Hma := (minted_atoms t).mp $$ Hm
      iapply bigSepFinset_forall.mp $$ Hma %x %hxa
  · iapply (isPublic_publicDh t).mpr
    isplit; · iexact Hm
    iintro !>; iapply publicDh_intro; iintro %k
    isplit
    · iapply bigSepFinset_forall.mpr
      iintro %y %hy
      have hnr := Frac.ne_zero_of_mem_den_vars hy
      have hL := (tsize_public_dh t k hd hnr).2.1 y hy
      icases minted_dh hnr $$ Hm with ⟨-, #Hmv⟩
      iapply ih y hL $$ [] Hc
      iapply Hmv $$ %y %(Finset.mem_union_right _ hy)
    · iintro %ν %hνr
      have hnr := Frac.ne_zero_of_mem_num_monos hνr
      obtain ⟨hLk, _, hLn⟩ := tsize_public_dh t k hd hnr
      obtain ⟨hLx, hLs⟩ := hLn ν hνr
      have hνA := num_atoms_log hνr
      icases minted_dh hnr $$ Hm with ⟨#Hmk, #Hmv⟩
      ihave #Hmν : □ (∀ x, ⌜x ∈ ν⌝ → minted x) $$ []
      · iintro !> %x %hx
        iapply Hmv $$ %x %(Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hνr, hx⟩))
      ihave #Hps : □ (∀ x, ⌜x ∈ ν⌝ → isPublic (expMono k (ν.erase x))) $$ []
      · iintro !> %x %hx
        iapply ih _ (hLs x hx) $$ [] Hc
        have hx' : ∀ z ∈ ν.erase x, z.isMod = false := fun z hz => hνA z (Multiset.mem_of_mem_erase hz)
        iapply minted_expMono_intro hx' $$ Hmk []
        iintro !> %z %hz; iapply Hmν $$ %z %(Multiset.mem_of_mem_erase hz)
      unfold allows
      isplit
      · iapply bigSepMultiset_forall.mpr
        iintro %x %hx !> -
        iapply Hps $$ %x %hx
      · by_cases hν0 : ν = 0
        · subst hν0
          ileft; isplit; · ipureintro; rfl
          iapply ih k hLk $$ Hmk Hc
        · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hν0
          iright; ileft; iexists x
          isplit; · ipureintro; exact hx
          isplit
          · ileft; iapply ih x (hLx x hx) $$ [] Hc; iapply Hmν $$ %x %hx
          · iapply Hps $$ %x %hx

@[rocq_alias cryptis.except_0_public]
theorem isPublic_except0 (t : Term) : minted (GF := GF) t -∗ ◇ isPublic t -∗ isPublic t := by
  unfold BIBase.except0
  iintro #Hm (#Hc | #Hp)
  · iapply isPublic_of_later_false t $$ Hm Hc
  · iexact Hp

@[rocq_alias cryptis.public_TExp_iff]
theorem isPublic_exp_iff {t₁ t₂ : Term} (hd : t₁.isDh = false) (hm : t₂.isMod = false) :
    isPublic (GF := GF) (exp t₁ t₂) ⊣⊢
      minted t₁ ∧ minted t₂ ∧ (isPublic t₂ ∨ expPred t₂ (exp t₁ t₂)) ∧
      □ (isPublic t₂ → isPublic t₁) := by
  have hX : ∀ y ∈ ({t₂} : Multiset Term), y.isMod = false := fun y hy =>
    (Multiset.mem_singleton.mp hy) ▸ hm
  have hE : exp t₁ t₂ = expMono t₁ {t₂} := by
    rw [expMono]; congr 1; apply toFrac_injective
    rw [toFrac_ofPoly_mono hX, Poly.mono_singleton]
    apply Frac.map_injective unfold_injective
    rw [map_unfold_toFrac, preFrac, PreTerm.toFrac_of_not_isMod hm, Frac.map_ofPoly,
      MvPolynomial.rename_X]
  have hEx : ({t₂} : Multiset Term).erase t₂ = 0 := Multiset.erase_singleton t₂
  have hne : ({t₂} : Multiset Term) ≠ 0 := Multiset.singleton_ne_zero t₂
  have hnz : toFrac t₂ ≠ 0 := by
    rw [ne_eq, toFrac_eq_zero_iff]; exact atom_preFrac_ne_zero hm
  rw [hE, (isPublic_expMono hd hX).to_eq, ← hE, (minted_exp hd hnz).to_eq]
  unfold allows
  rw [(bigSepMultiset_singleton t₂).to_eq, (bigSepMultiset_singleton t₂).to_eq, hEx, expMono_zero, ← hE]
  constructor
  · iintro ⟨⟨#Hm1, #Hm2⟩, #Hs, (⟨%he, -⟩ | ⟨%y, %hy, #Hj, #Hp⟩ | ⟨-, #Hc⟩)⟩
    · exact absurd he hne
    · have hy' : y = t₂ := Multiset.mem_singleton.mp hy
      subst hy'
      isplit; · iexact Hm1
      isplit; · iexact Hm2
      isplit; · iexact Hj
      · iexact Hs
    · isplit; · iexact Hm1
      isplit; · iexact Hm2
      isplit; · iright; iexact Hc
      · iexact Hs
  · iintro ⟨#Hm1, #Hm2, #Hj, #Hs⟩
    isplit; · isplit <;> iassumption
    isplit; · iexact Hs
    icases Hj with (#Hj | #Hj)
    · iright; ileft; iexists t₂
      isplit; · ipureintro; exact Multiset.mem_singleton_self t₂
      rw [hEx, expMono_zero]
      isplit; · ileft; iexact Hj
      · iapply Hs $$ Hj
    · iright; iright
      isplit; · ipureintro; exact hne
      · iexact Hj

private theorem allows_inv {k : Term} {ν X : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ x ∈ ν, x.isMod = false) (hsub : X ≤ ν) (hne : X ≠ 0) :
    allows (GF := GF) isPublic k ν -∗
      ∃ x, ⌜x ∈ X⌝ ∧
        (isPublic x ∨ ∃ μ, ⌜X ≤ μ⌝ ∧ ⌜μ ≤ ν⌝ ∧ expPred x (expMono k μ)) := by
  induction hn : ν.card using Nat.strong_induction_on generalizing ν with
  | ind n ih =>
    unfold allows
    iintro ⟨-, (⟨%h0, -⟩ | ⟨%y, %hy, #Hj, #Hp⟩ | ⟨-, #Hall⟩)⟩
    · subst h0
      exact absurd (Multiset.le_zero.mp hsub) hne
    · by_cases hyX : y ∈ X
      · iexists y
        isplit; · ipureintro; exact hyX
        icases Hj with (#Hj | #Hj)
        · ileft; iexact Hj
        · iright; iexists ν
          isplit; · ipureintro; exact hsub
          isplit; · ipureintro; exact le_rfl
          · iexact Hj
      · have hy' : ∀ z ∈ ν.erase y, z.isMod = false := fun z hz => hν z (Multiset.mem_of_mem_erase hz)
        have hsub' : X ≤ ν.erase y := by
          rw [Multiset.le_iff_count]
          intro z
          by_cases hzy : z = y
          · subst hzy; rw [Multiset.count_eq_zero.mpr hyX]; exact Nat.zero_le _
          · rw [Multiset.count_erase_of_ne hzy]; exact Multiset.le_iff_count.mp hsub z
        icases (isPublic_expMono hk hy').mp $$ Hp with ⟨-, #Hpa⟩
        have hlt : (ν.erase y).card < n := by
          rw [← hn, Multiset.card_erase_of_mem hy]
          exact Nat.pred_lt (Nat.ne_of_gt (Multiset.card_pos.mpr fun h0 => by simp [h0] at hy))
        icases ih _ hlt hy' hsub' rfl $$ Hpa with ⟨%x, %hxX, (#Hpx | ⟨%μ, %hXμ, %hμν, #Hc⟩)⟩
        · iexists x; isplit; · ipureintro; exact hxX
          ileft; iexact Hpx
        · iexists x; isplit; · ipureintro; exact hxX
          iright; iexists μ
          isplit; · ipureintro; exact hXμ
          isplit; · ipureintro; exact hμν.trans (Multiset.erase_le y ν)
          · iexact Hc
    · obtain ⟨x, hxX⟩ := Multiset.exists_mem_of_ne_zero hne
      iexists x
      isplit; · ipureintro; exact hxX
      iright; iexists ν
      isplit; · ipureintro; exact hsub
      isplit; · ipureintro; exact le_rfl
      iapply bigSepMultiset_mem (Multiset.mem_of_le hsub hxX) $$ Hall

@[rocq_alias cryptis.public_inv]
theorem isPublic_inv_dh {t k : Term} {ν X : Multiset Term}
    (hνr : ν ∈ Poly.monos (Frac.num (toFrac (log k t)))) (hsub : X ≤ ν) (hne : X ≠ 0) :
    isPublic (GF := GF) t -∗
      ∃ x, ⌜x ∈ X⌝ ∧
        (isPublic x ∨ ∃ μ, ⌜X ≤ μ⌝ ∧ ⌜μ ≤ ν⌝ ∧ expPred x (expMono k μ)) := by
  iintro #Hp
  have hnr := Frac.ne_zero_of_mem_num_monos hνr
  have hkD := not_isDh_of_log_ne_zero hnr
  icases (isPublic_publicDh t).mp $$ Hp with ⟨-, #Hg⟩
  icases publicDh_elim k $$ Hg with ⟨-, #Hn⟩
  iapply allows_inv hkD (num_atoms_log hνr) hsub hne
  iapply Hn $$ %ν %hνr

@[rocq_alias cryptis.public_inv_same]
theorem isPublic_inv_same {t k x : Term} {ν : Multiset Term}
    (hνr : ν ∈ Poly.monos (Frac.num (toFrac (log k t)))) (hx : x ∈ ν) :
    isPublic (GF := GF) t -∗
      isPublic x ∨ ∃ μ, ⌜x ∈ μ⌝ ∧ ⌜μ ≤ ν⌝ ∧ expPred x (expMono k μ) := by
  iintro #Hp
  have hsub : ({x} : Multiset Term) ≤ ν := Multiset.singleton_le.mpr hx
  have hne : ({x} : Multiset Term) ≠ 0 := Multiset.singleton_ne_zero x
  icases isPublic_inv_dh hνr hsub hne $$ Hp with ⟨%y, %hy, (#Hpy | ⟨%μ, %hxμ, %hμν, #Hc⟩)⟩
  · have hy' : y = x := Multiset.mem_singleton.mp hy
    subst hy'
    ileft; iexact Hpy
  · have hy' : y = x := Multiset.mem_singleton.mp hy
    subst hy'
    iright; iexists μ
    isplit; · ipureintro; exact Multiset.singleton_le.mp hxμ
    isplit; · ipureintro; exact hμν
    · iexact Hc

@[rocq_alias cryptis.public_monomial]
theorem isPublic_monomial {t k : Term} {ν : Multiset Term}
    (hνr : ν ∈ Poly.monos (Frac.num (toFrac (log k t)))) :
    isPublic (GF := GF) t ⊢ isPublic (expMono k ν) := by
  iintro #Hp
  have hnr := Frac.ne_zero_of_mem_num_monos hνr
  have hkD := not_isDh_of_log_ne_zero hnr
  have hνA := num_atoms_log hνr
  ihave #Hm := isPublic_minted t $$ Hp
  icases minted_dh hnr $$ Hm with ⟨#Hmk, #Hmv⟩
  iapply (isPublic_expMono hkD hνA).mpr
  isplit
  · iapply minted_expMono_intro hνA $$ Hmk []
    iintro !> %x %hx
    iapply Hmv $$ %x %(Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hνr, hx⟩))
  · icases (isPublic_publicDh t).mp $$ Hp with ⟨-, #Hg⟩
    icases publicDh_elim k $$ Hg with ⟨-, #Hn⟩
    iapply Hn $$ %ν %hνr

private theorem allows_consent {k x : Term} {ν : Multiset Term}
    (hk : k.isDh = false) (hν : ∀ y ∈ ν, y.isMod = false) (hx : x.isMod = false) :
    minted (GF := GF) k -∗ □ (∀ y, ⌜y ∈ ν⌝ → minted y) -∗ minted x -∗
      □ (∀ μ, ⌜∀ y ∈ μ, y.isMod = false⌝ →
        isPublic (expMono k μ) -∗ expPred x (expMono k (x ::ₘ μ))) -∗
      allows isPublic k ν -∗ allows isPublic k (x ::ₘ ν) := by
  induction hn : ν.card using Nat.strong_induction_on generalizing ν with
  | ind n ih =>
    iintro #Hmk #Hmν #Hmx #Hc #Hjν
    have hEx : (x ::ₘ ν).erase x = ν := Multiset.erase_cons_head x ν
    ihave #Hpν : isPublic (expMono k ν) $$ []
    · iapply (isPublic_expMono hk hν).mpr
      isplit
      · iapply minted_expMono_intro hν $$ Hmk Hmν
      · iexact Hjν
    iapply allows_intro
    isplit
    · iapply bigSepMultiset_forall.mpr
      iintro %z %hz !> #Hpz
      by_cases hzx : z = x
      · subst hzx; rw [hEx]; iexact Hpν
      · have hzν : z ∈ ν := (Multiset.mem_cons.mp hz).resolve_left hzx
        have hE2 : (x ::ₘ ν).erase z = x ::ₘ (ν.erase z) := erase_cons_tail_ne ν hzx
        rw [hE2]
        have hz' : ∀ w ∈ ν.erase z, w.isMod = false := fun w hw => hν w (Multiset.mem_of_mem_erase hw)
        have hxz : ∀ w ∈ x ::ₘ ν.erase z, w.isMod = false := fun w hw =>
          (Multiset.mem_cons.mp hw).elim (fun h => h ▸ hx) (hz' w)
        ihave #Hjz : allows isPublic k (ν.erase z) $$ []
        · iapply allows_strip hk hν hzν $$ Hpz Hjν
        have hlt : (ν.erase z).card < n := by
          rw [← hn, Multiset.card_erase_of_mem hzν]
          exact Nat.pred_lt (Nat.ne_of_gt (Multiset.card_pos.mpr fun h0 => by simp [h0] at hzν))
        ihave #Hmz : □ (∀ w, ⌜w ∈ ν.erase z⌝ → minted w) $$ []
        · iintro !> %w %hw; iapply Hmν $$ %w %(Multiset.mem_of_mem_erase hw)
        ihave #Hj' := ih _ hlt hz' rfl $$ Hmk Hmz Hmx Hc Hjz
        iapply (isPublic_expMono hk hxz).mpr
        isplit
        · iapply minted_expMono_intro hxz $$ Hmk []
          iintro !> %w %hw
          rcases Multiset.mem_cons.mp hw with rfl | hw
          · iexact Hmx
          · iapply Hmz $$ %w %hw
        · iexact Hj'
    · iright; ileft
      iexists x
      isplit; · ipureintro; exact Multiset.mem_cons_self x ν
      rw [hEx]
      isplit
      · iright; iapply Hc $$ %ν %hν Hpν
      · iexact Hpν

@[rocq_alias cryptis.public_TExp_consent]
theorem isPublic_exp_consent {t₁ t₂ : Term} (hm : t₂.isMod = false) :
    minted (GF := GF) t₂ -∗
      □ (∀ k μ, ⌜k ∈ t₁.bases⌝ → ⌜∀ y ∈ μ, y.isMod = false⌝ →
        isPublic (expMono k μ) -∗ expPred t₂ (exp (expMono k μ) t₂)) -∗
      isPublic t₁ -∗ isPublic (exp t₁ t₂) := by
  iintro #Hm2 #Hc #Hp1
  have hex : toFrac t₂ = Frac.var t₂ := by
    apply Frac.map_injective unfold_injective
    rw [map_unfold_toFrac, preFrac, PreTerm.toFrac_of_not_isMod hm, Frac.map_var]
  ihave #Hm : minted (exp t₁ t₂) $$ []
  · iapply minted_exp_intro; isplit
    · iapply isPublic_minted $$ Hp1
    · iexact Hm2
  ihave #Hm1 := isPublic_minted t₁ $$ Hp1
  iapply (isPublic_publicDh (exp t₁ t₂)).mpr
  isplit; · iexact Hm
  icases (isPublic_publicDh t₁).mp $$ Hp1 with ⟨-, #Hg1⟩
  iintro !>; iapply publicDh_intro; iintro %k
  set r₁ := toFrac (log k t₁)
  have hEr : toFrac (log k (exp t₁ t₂)) = r₁ * Frac.var t₂ := by
    rw [toFrac_log_exp, hex]
  icases publicDh_elim k $$ Hg1 with ⟨#Hd1, #Hn1⟩
  by_cases hxD : t₂ ∈ (Frac.den r₁).vars
  · ihave #Hp2 := bigSepFinset_forall.mp $$ Hd1 %t₂ %hxD
    ihave #Hpt := isPublic_exp t₁ t₂ $$ Hp1 Hp2
    icases (isPublic_publicDh (exp t₁ t₂)).mp $$ Hpt with ⟨-, #Hgt⟩
    iapply publicDh_elim k $$ Hgt
  · set A := (Frac.den r₁).vars
    ihave #HpA : □ (∀ y, ⌜y ∈ A⌝ → isPublic y) $$ []
    · iintro !> %y %hy; iapply bigSepFinset_forall.mp $$ Hd1 %y %hy
    isplit
    · iapply bigSepFinset_forall.mpr
      iintro %y %hy
      iapply HpA $$ %y %(by
        rw [hEr] at hy
        rcases Finset.mem_union.mp (Frac.vars_den_mul r₁ (Frac.var t₂) hy) with h | h
        · exact h
        · rw [Frac.den_var, MvPolynomial.vars_one] at h; exact absurd h (Finset.notMem_empty _))
    · iintro %ν %hνr
      have hnr := Frac.ne_zero_of_mem_num_monos hνr
      have hkD := not_isDh_of_log_ne_zero hnr
      icases minted_dh hnr $$ Hm with ⟨#Hmk, #Hmv⟩
      have hνA := num_atoms_log hνr
      ihave #Hmν : □ (∀ y, ⌜y ∈ ν⌝ → minted y) $$ []
      · iintro !> %y %hy
        iapply Hmv $$ %y %(Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨ν, hνr, hy⟩))
      let pub : Term → Bool := fun y => decide (y ∈ A)
      have hres : PolyRestrict.restrict pub (PolyRestrict.secretPart pub ν)
          (Frac.num (r₁ * Frac.var t₂)) ≠ 0 :=
        PolyRestrict.restrict_ne_zero_iff.mpr ⟨ν, hEr ▸ hνr, rfl⟩
      have ho₁ : PolyRestrict.OverPub pub (Frac.den r₁) := fun y hy => decide_eq_true hy
      have hod : PolyRestrict.OverPub pub (Frac.den (Frac.var t₂)) := fun y hy => by
        rw [Frac.den_var, MvPolynomial.vars_one] at hy; exact absurd hy (Finset.notMem_empty _)
      have hrm := PolyRestrict.restrict_mul_frac_num ho₁ hod hres
      rw [Frac.num_var, _root_.mul_comm, ← Poly.mono_singleton] at hrm
      obtain ⟨μ, hμN, heμ⟩ := PolyRestrict.restrict_mul_mono hrm
      have hnr1 := Frac.ne_zero_of_mem_num_monos hμN
      have hμA := num_atoms_log hμN
      icases minted_dh hnr1 $$ Hm1 with ⟨#Hmk1, #Hmv1⟩
      ihave #Hmμ : □ (∀ y, ⌜y ∈ μ⌝ → minted y) $$ []
      · iintro !> %y %hy
        iapply Hmv1 $$ %y %(Finset.mem_union_left _ (Poly.mem_vars_iff.mpr ⟨μ, hμN, hy⟩))
      have hk_base : k ∈ t₁.bases := by
        simp only [bases, Finset.mem_image]
        refine ⟨k.unfold, Finsupp.mem_support_iff.mpr ?_, fold_unfold k⟩
        rw [← preFrac_log]
        exact toFrac_eq_zero_iff.not.mp hnr1
      ihave #Hjx := allows_consent hkD hμA hm $$ Hmk Hmμ Hm2 [] []
      · iintro !> %μ' %hμ' #Hpμ'
        rw [← expMono_exp hμ' hm]
        iapply Hc $$ %k %μ' %hk_base %hμ' Hpμ'
      · iapply Hn1 $$ %μ %hμN
      have hxμ : ∀ y ∈ t₂ ::ₘ μ, y.isMod = false := fun y hy =>
        (Multiset.mem_cons.mp hy).elim (fun h => h ▸ hm) (hμA y)
      have hes : PolyRestrict.secretPart pub (t₂ ::ₘ μ) = PolyRestrict.secretPart pub ν := by
        simpa [Multiset.singleton_add] using heμ
      iapply allows_shift hkD hxμ hνA hes $$ HpA Hmk Hmν Hjx

/-! ### Lists and tags -/

@[rocq_alias cryptis.public_of_list]
theorem isPublic_ofList (ts : List Term) :
    isPublic (GF := GF) (Spec.ofList ts) ⊣⊢ [∗list] t ∈ ts, isPublic t := by
  induction ts with
  | nil => exact (isPublic_int 0).trans true_emp
  | cons t ts ih =>
    exact (isPublic_pair _ _).trans <| (and_congr .rfl ih).trans persistent_and_sep

/-! The next three equations rewrite the publicity of a list literal into a conjunction, with
`simp only` or `rw`. -/

theorem isPublic_ofList_nil : isPublic (GF := GF) (Spec.ofList []) = iprop(True) :=
  (isPublic_int 0).to_eq

theorem isPublic_ofList_singleton (t : Term) :
    isPublic (GF := GF) (Spec.ofList [t]) = isPublic t :=
  ((isPublic_pair _ _).trans <| (and_congr .rfl (isPublic_int 0)).trans and_true).to_eq

theorem isPublic_ofList_cons_cons (t t' : Term) (ts : List Term) :
    isPublic (GF := GF) (Spec.ofList (t :: t' :: ts)) =
      iprop(isPublic t ∧ isPublic (Spec.ofList (t' :: ts))) :=
  (isPublic_pair _ _).to_eq

@[rocq_alias cryptis.public_to_list]
theorem isPublic_of_toList_eq_some {ts : List Term} (h : Spec.toList t = some ts) :
    isPublic (GF := GF) t -∗ [∗list] u ∈ ts, isPublic u := by
  rw [Spec.toList_eq_some_iff.mp h]
  exact entails_wand (isPublic_ofList ts).1

@[rocq_alias cryptis.public_Tag]
theorem isPublic_ofNamespace (N : Namespace) :
    isPublic (GF := GF) (ofNamespace N) ⊣⊢ True :=
  isPublic_int _

@[rocq_alias cryptis.public_tag]
theorem isPublic_tag (N : Namespace) (t : Term) :
    isPublic (GF := GF) (Spec.tag (ofNamespace N) t) ⊣⊢ isPublic t :=
  (isPublic_pair _ _).trans <| (and_congr (isPublic_ofNamespace N) .rfl).trans true_and

@[rocq_alias cryptis.public_THashE]
theorem isPublic_hash_elim {N : Namespace} {φ : Term → IProp GF} :
    hashPred N φ -∗ isPublic (hash (Spec.tag (ofNamespace N) t)) -∗
      isPublic t ∨ minted t ∗ ▷ □ φ t := by
  iintro #Hφ #Hp
  icases (isPublic_hash _).mp $$ Hp with (#H | ⟨#Hm, #Hw⟩)
  · ileft
    iapply (isPublic_tag N t).mp $$ H
  · iright
    isplitl []
    · iapply (minted_tag N t).mp $$ Hm
    · ihave #H := wfHash_elim $$ Hw Hφ
      inext
      iintro !>
      iexact H

/-! ### Sealed messages -/

theorem openCond_tag (N : Namespace) (k t : Term) :
    openCond (GF := GF) isPublic k (Spec.tag (ofNamespace N) t) ⊣⊢ openCond isPublic k t := by
  unfold openCond
  split
  · exact intuitionistically_congr (imp_congr .rfl (isPublic_tag N t))
  · exact .rfl

@[rocq_alias cryptis.public_TSeal_tag]
theorem isPublic_sealed_tag (k : Term) (N : Namespace) (t : Term) :
    isPublic (GF := GF) (sealed k (Spec.tag (ofNamespace N) t)) ⊣⊢
      isPublic k ∧ isPublic t ∨ minted k ∧ minted t ∧
        match k.functionality with
        | some F => ∃ Φ : Term → Term → IProp GF, ⌜Spec.isSealKey k⌝ ∧ sealPred F N Φ ∧
            □ ▷ Φ (Spec.skey k) t ∧ openCond isPublic k t
        | none => True := by
  refine (isPublic_sealed _ _).trans <| or_congr (and_congr .rfl (isPublic_tag N t)) ?_
  refine (and_congr ((minted_sealed _ _).trans (and_congr .rfl (minted_tag N t))) .rfl).trans
    and_assoc |>.trans (and_congr .rfl (and_congr .rfl ?_))
  unfold sealCond
  split
  · rw [(openCond_tag N k t).to_eq]
    constructor
    · iintro ⟨%hk, #Hw, #Ho⟩
      unfold wfSeal
      icases Hw with ⟨%N', %t', %Φ, %ht, #HΦ, #H⟩
      obtain ⟨hN, rfl⟩ := Spec.tag_inj.mp ht
      rw [ofNamespace_inj.mp hN]
      iexists Φ
      isplit
      · ipureintro; exact hk
      isplit
      · iexact HΦ
      isplit
      · iexact H
      · iexact Ho
    · iintro ⟨%Φ, %hk, #HΦ, #H, #Ho⟩
      isplit
      · ipureintro; exact hk
      isplit
      · unfold wfSeal
        iexists N, t, Φ
        isplit
        · ipureintro; rfl
        isplit
        · iexact HΦ
        · iexact H
      · iexact Ho
  · exact .rfl

@[rocq_alias cryptis.public_TSealE]
theorem isPublic_sealed_elim {F : Functionality} {N : Namespace} {Φ : Term → Term → IProp GF}
    (hk : k.functionality = some F ∧ Spec.isSealKey k) :
    isPublic (GF := GF) (sealed k (Spec.tag (ofNamespace N) t)) -∗ sealPred F N Φ -∗
      isPublic k ∧ isPublic t ∨ □ ▷ Φ (Spec.skey k) t ∧ openCond isPublic k t := by
  iintro #Hp #HΦ
  icases (isPublic_sealed _ _).mp $$ Hp with (⟨#Hk, #Ht⟩ | ⟨-, #H⟩)
  · ileft
    isplit
    · iexact Hk
    · iapply (isPublic_tag N t).mp $$ Ht
  · iright
    unfold sealCond
    rw [hk.1]
    icases H with ⟨-, #Hw, #Ho⟩
    isplit
    · iapply wfSeal_elim $$ Hw HΦ
    · iapply (openCond_tag N k t).mp $$ Ho

@[rocq_alias cryptis.public_TSealIS]
theorem isPublic_sealed_intro {F : Functionality} {N : Namespace} {Φ : Term → Term → IProp GF}
    (hk : k.functionality = some F ∧ Spec.isSealKey k) :
    sealPred F N Φ -∗ □ Φ (Spec.skey k) t -∗ minted k -∗ minted t -∗
      openCond isPublic k t -∗ isPublic (sealed k (Spec.tag (ofNamespace N) t)) := by
  iintro #HΦ #H #Hmk #Hmt #Ho
  iapply (isPublic_sealed _ _).mpr
  iright
  isplit
  · iapply (minted_sealed _ _).mpr
    isplit
    · iexact Hmk
    · iapply (minted_tag N t).mpr $$ Hmt
  unfold sealCond
  rw [hk.1]
  isplit
  · ipureintro; exact hk.2
  isplit
  · unfold wfSeal
    iexists N, t, Φ
    isplit
    · ipureintro; rfl
    isplit
    · iexact HΦ
    · iintro !>; inext; iexact H
  · iapply (openCond_tag N k t).mpr $$ Ho

@[rocq_alias cryptis.public_TSealIP]
theorem isPublic_sealed_of_isPublic (k t : Term) :
    isPublic (GF := GF) k -∗ isPublic t -∗ isPublic (sealed k t) := by
  iintro #Hk #Ht
  iapply (isPublic_sealed k t).mpr
  ileft
  isplit
  · iexact Hk
  · iexact Ht

/-! ### Nonces -/

@[rocq_alias cryptis.nonce_alloc]
theorem nonce_alloc (P : Nonce → IProp GF) (Q : Term → IProp GF) (a : Nonce) :
    metaToken a.loc ⊤ -∗
      (minted (GF := GF) (nonce a) -∗ False) ∧
      |==> (minted (nonce a) ∗ □ (isPublic (nonce a) ↔ ▷ □ P a) ∗
        □ (∀ t, expPred (nonce a) t ↔ ▷ □ Q t)) := by
  have hdh : (↑(nroot.@"dh") : CoPset) ⊆ ⊤ \ ↑(nroot.@"nonce") :=
    nclose_subset_diff CoPset.subseteq_top (ndot_ne_disjoint nroot (by decide))
  have hmt : (↑(nroot.@"minted") : CoPset) ⊆ (⊤ \ ↑(nroot.@"nonce")) \ ↑(nroot.@"dh") :=
    nclose_subset_diff (nclose_subset_diff CoPset.subseteq_top
      (ndot_ne_disjoint nroot (by decide))) (ndot_ne_disjoint nroot (by decide))
  iintro Htok
  isplit
  · iintro #Hm
    ihave #Hm := (minted_nonce a).mp $$ Hm
    iapply meta_metaToken_valid' CoPset.subseteq_top $$ Hm Htok
  imod iOwn_alloc (F := DFracAgree.DFracAgreeRF (DiscreteFunOF fun _ : Nonce => LaterOF IdOF))
    (savedPred .discard P) (savedPred_valid.mpr DFrac.valid_discard) with ⟨%γP, #HP⟩
  imod iOwn_alloc (F := DFracAgree.DFracAgreeRF (DiscreteFunOF fun _ : Term => LaterOF IdOF))
    (savedPred .discard Q) (savedPred_valid.mpr DFrac.valid_discard) with ⟨%γQ, #HQ⟩
  icases (metaToken_difference CoPset.subseteq_top).mp $$ Htok with ⟨Hn, Htok⟩
  imod meta_set γP LawfulSet.subset_refl $$ Hn with #Hn
  icases (metaToken_difference hdh).mp $$ Htok with ⟨Hd, Htok⟩
  imod meta_set γQ LawfulSet.subset_refl $$ Hd with #Hd
  icases (metaToken_difference hmt).mp $$ Htok with ⟨Hmt, -⟩
  imod meta_set () LawfulSet.subset_refl $$ Hmt with #Hmt
  imodintro
  isplitl []
  · iapply (minted_nonce a).mpr $$ Hmt
  isplitl []
  · iintro !>
    isplit
    · iintro #Hp
      icases (isPublic_nonce a).mp $$ Hp with ⟨#Hpn, -⟩
      unfold BIBase.except0 pnonce
      icases Hpn with (#Hf | ⟨%γ', %P', #Hn', #HP', #H⟩)
      · inext; iexfalso; iexact Hf
      icases meta_agree $$ Hn Hn' with %rfl
      ihave Hv := iOwn_cmraValid_op $$ [HP HP']
      · isplitl []
        · iexact HP
        · iexact HP'
      icases (savedPred_op_validI (φ := P) (ψ := P')).mp $$ Hv with ⟨-, #Heq⟩
      ispecialize Heq $$ %a
      inext
      iintro !>
      irewrite [Heq]
      · exact OFE.id_ne
      iexact H
    · iintro #H
      iapply (isPublic_nonce a).mpr
      isplitl []
      · unfold BIBase.except0 pnonce
        iright
        iexists γP, P
        isplit
        · iexact Hn
        isplit
        · iexact HP
        · iexact H
      · iexact Hmt
  · iintro !> %t
    unfold expPred
    isplit
    · iintro ⟨%γ', %Q', #Hd', #HQ', #H⟩
      icases meta_agree $$ Hd Hd' with %rfl
      ihave Hv := iOwn_cmraValid_op $$ [HQ HQ']
      · isplitl []
        · iexact HQ
        · iexact HQ'
      icases (savedPred_op_validI (φ := Q) (ψ := Q')).mp $$ Hv with ⟨-, #Heq⟩
      ispecialize Heq $$ %t
      inext
      iintro !>
      irewrite [Heq]
      · exact OFE.id_ne
      iexact H
    · iintro #H
      iexists γQ, Q
      isplit
      · iexact Hd
      isplit
      · iexact HQ
      · iexact H

/-! ### Keys -/

@[rocq_alias cryptis.public_pkey]
theorem isPublic_pkey (k : Term) : isPublic (GF := GF) k ⊢ isPublic (Spec.pkey k) := by
  rcases k with _ | _ | _ | ⟨_ | _ | _ | _ | _, k⟩ <;> simp only [Spec.pkey] <;> try exact .rfl
  all_goals
    iintro #Hp
    iapply (isPublic_key _ k).mpr
    iright
    isplit
    · iapply (minted_key _ k).mp
      iapply isPublic_minted $$ Hp
    · ipureintro; rfl

@[rocq_alias cryptis.public_adec_key, rocq_alias cryptis.public_adec_key',
  rocq_alias cryptis.public_sign_key, rocq_alias cryptis.public_sign_key',
  rocq_alias cryptis.public_senc_key, rocq_alias cryptis.public_senc_key']
theorem isPublic_coe_key {F : Functionality} (k : Key F) :
    isPublic (GF := GF) k ⊣⊢ isPublic k.seed := by
  refine (isPublic_key _ _).trans ⟨?_, or_intro_l⟩
  iintro (#H | ⟨-, %h⟩)
  · iexact H
  · cases F <;> simp [Spec.publicKeyType] at h

@[rocq_alias cryptis.public_aenc_key]
theorem isPublic_pkey_aenc (sk : Key .aenc) :
    isPublic (GF := GF) (Spec.pkey sk) ⊣⊢ minted sk := by
  refine (isPublic_key _ _).trans <| .trans ?_ (minted_coe_key sk).symm
  constructor
  · iintro (#H | ⟨#Hm, -⟩)
    · iapply isPublic_minted $$ H
    · iexact Hm
  · iintro #Hm
    iright
    isplit
    · iexact Hm
    · ipureintro; rfl

@[rocq_alias cryptis.public_verify_key]
theorem isPublic_pkey_sign (sk : Key .sign) :
    isPublic (GF := GF) (Spec.pkey sk) ⊣⊢ minted sk := by
  refine (isPublic_key _ _).trans <| .trans ?_ (minted_coe_key sk).symm
  constructor
  · iintro (#H | ⟨#Hm, -⟩)
    · iapply isPublic_minted $$ H
    · iexact Hm
  · iintro #Hm
    iright
    isplit
    · iexact Hm
    · ipureintro; rfl

/-! ### Secrets -/

/-- A one-shot ghost name that has not been set yet. -/
@[rocq_alias cryptis.pending]
def pending (γ : GName) : IProp GF := gmetaToken γ ⊤

/-- The one-shot ghost name `γ` has been set to `x`. -/
@[rocq_alias cryptis.shot]
def shot (γ : GName) (x : Pos) : IProp GF := gmeta γ nroot x

@[rocq_alias cryptis.persistent_shot]
instance shot_persistent (γ : GName) (x : Pos) : Persistent (shot (GF := GF) γ x) := by
  unfold shot; infer_instance

@[rocq_alias cryptis.timeless_shot]
instance shot_timeless (γ : GName) (x : Pos) : Timeless (shot (GF := GF) γ x) := by
  unfold shot; infer_instance

@[rocq_alias cryptis.pending_alloc]
theorem pending_alloc : ⊢ |==> ∃ γ, pending (GF := GF) γ := gmetaToken_alloc

@[rocq_alias cryptis.shot_alloc]
theorem shot_alloc (γ : GName) (x : Pos) : pending (GF := GF) γ ==∗ shot γ x :=
  gmeta_set x CoPset.subseteq_top

@[rocq_alias cryptis.pending_shot]
theorem pending_shot (γ : GName) (x : Pos) : pending (GF := GF) γ -∗ shot γ x -∗ False :=
  gmetaToken_gmeta CoPset.subseteq_top

@[rocq_alias cryptis.shot_agree]
theorem shot_agree (γ : GName) (x y : Pos) : shot (GF := GF) γ x -∗ shot γ y -∗ ⌜x = y⌝ :=
  gmeta_agree

/-- `t` is not public yet, and can be made public or secret forever. -/
@[rocq_alias cryptis.secret]
noncomputable def secret (t : Term) : IProp GF :=
  iprop((|==> isPublic t) ∧ (|==> □ (isPublic t ↔ ▷ False)) ∧ (isPublic t -∗ ▷ False))

@[rocq_alias cryptis.secret_alloc]
theorem secret_alloc (t : Term) (γ : GName) :
    □ (isPublic (GF := GF) t ↔ ▷ shot γ 1) -∗ pending γ -∗ secret t := by
  unfold secret
  iintro #Hs Hp
  isplit
  · imod shot_alloc γ 1 $$ Hp with #Hsh
    imodintro
    icases Hs with ⟨-, #H⟩
    iapply H
    inext
    iexact Hsh
  isplit
  · imod shot_alloc γ 2 $$ Hp with #Hsh
    imodintro
    iintro !>
    isplit
    · iintro #Hpt
      icases Hs with ⟨#H, -⟩
      ihave #Hsh' := H $$ Hpt
      inext
      icases shot_agree γ 2 1 $$ Hsh Hsh' with %h
      exact absurd h (by decide)
    · iintro #Hf
      icases Hs with ⟨-, #H⟩
      iapply H
      inext
      iexfalso
      iexact Hf
  · iintro #Hpt
    icases Hs with ⟨#H, -⟩
    ihave #Hsh := H $$ Hpt
    inext
    iapply pending_shot γ 1 $$ Hp Hsh

@[rocq_alias cryptis.secret_not_public]
theorem secret_not_isPublic (t : Term) : secret (GF := GF) t -∗ isPublic t -∗ ▷ False :=
  entails_wand (and_elim_r.trans and_elim_r)

@[rocq_alias cryptis.secret_public]
theorem secret_isPublic (t : Term) : secret (GF := GF) t ==∗ isPublic t :=
  entails_wand and_elim_l

@[rocq_alias cryptis.freeze_secret]
theorem freeze_secret (t : Term) : secret (GF := GF) t ==∗ □ (isPublic t ↔ ▷ False) :=
  entails_wand (and_elim_r.trans and_elim_l)

/-! ### Sealing with key records -/

@[rocq_alias cryptis.public_aencIS]
theorem isPublic_aenc_intro (sk : Key .aenc) (N : Namespace) (Φ : Key .aenc → Term → IProp GF)
    (t : Term) :
    keyPred .aenc N Φ -∗ minted sk -∗ minted t -∗ □ Φ sk t -∗ □ (isPublic sk → isPublic t) -∗
      isPublic (sealed (Spec.pkey sk) (Spec.tag (ofNamespace N) t)) := by
  iintro #HΦ #Hmk #Hmt #H #Ho
  iunfold keyPred at HΦ
  iapply isPublic_sealed_intro (F := .aenc) ⟨rfl, rfl⟩ $$ HΦ [] [] Hmt
  · iintro !>
    iexists sk
    isplitl []
    · ipureintro; rfl
    · iexact H
  · iapply (minted_pkey _).mpr $$ Hmk
  · unfold openCond
    rw [Spec.openKey_pkey_aenc]
    iexact Ho

@[rocq_alias cryptis.public_sencIS]
theorem isPublic_senc_intro (k : Key .senc) (N : Namespace) (Φ : Key .senc → Term → IProp GF)
    (t : Term) :
    keyPred .senc N Φ -∗ minted k -∗ minted t -∗ □ Φ k t -∗ □ (isPublic k → isPublic t) -∗
      isPublic (sealed k (Spec.tag (ofNamespace N) t)) := by
  iintro #HΦ #Hmk #Hmt #H #Ho
  iunfold keyPred at HΦ
  iapply isPublic_sealed_intro (F := .senc) ⟨rfl, rfl⟩ $$ HΦ [] Hmk Hmt
  · iintro !>
    iexists k
    isplitl []
    · ipureintro; rfl
    · iexact H
  · unfold openCond
    rw [Spec.openKey_senc]
    iexact Ho

@[rocq_alias cryptis.public_signIS]
theorem isPublic_sign_intro (sk : Key .sign) (N : Namespace) (Φ : Key .sign → Term → IProp GF)
    (t : Term) :
    keyPred .sign N Φ -∗ minted sk -∗ isPublic t -∗ □ Φ sk t -∗
      isPublic (sealed sk (Spec.tag (ofNamespace N) t)) := by
  iintro #HΦ #Hmk #Hpt #H
  iunfold keyPred at HΦ
  iapply isPublic_sealed_intro (F := .sign) ⟨rfl, rfl⟩ $$ HΦ [] Hmk []
  · iintro !>
    iexists sk
    isplitl []
    · ipureintro; rfl
    · iexact H
  · iapply isPublic_minted $$ Hpt
  · unfold openCond
    rw [Spec.openKey_sign]
    iintro !> -
    iexact Hpt

@[rocq_alias cryptis.public_aencE]
theorem isPublic_aenc_elim (sk : Key .aenc) (N : Namespace) (Φ : Key .aenc → Term → IProp GF)
    (t : Term) :
    isPublic (sealed (Spec.pkey sk) (Spec.tag (ofNamespace N) t)) -∗ keyPred .aenc N Φ -∗
      minted t ∧ (isPublic t ∨ □ ▷ Φ sk t ∧ □ (isPublic sk → isPublic t)) := by
  iintro #Hp #HΦ
  isplit
  · icases (minted_sealed _ _).mp $$ [Hp] with ⟨-, #Hm⟩
    · iapply isPublic_minted $$ Hp
    iapply (minted_tag N t).mp $$ Hm
  iunfold keyPred at HΦ
  icases isPublic_sealed_elim (F := .aenc) ⟨rfl, rfl⟩ $$ Hp HΦ with (⟨-, #H⟩ | ⟨#H, #Ho⟩)
  · ileft; iexact H
  iright
  isplit
  · iintro !>
    inext
    icases H with ⟨%k', %e, #H⟩
    rw [Key.toTerm_injective (F := .aenc) e]
    iexact H
  · unfold openCond
    rw [Spec.openKey_pkey_aenc]
    iexact Ho

@[rocq_alias cryptis.public_signE]
theorem isPublic_sign_elim (sk : Key .sign) (N : Namespace) (Φ : Key .sign → Term → IProp GF)
    (t : Term) :
    isPublic (sealed sk (Spec.tag (ofNamespace N) t)) -∗ keyPred .sign N Φ -∗
      isPublic t ∧ (isPublic sk ∨ □ ▷ Φ sk t) := by
  iintro #Hp #HΦ
  ihave #Hmk : minted sk $$ [Hp]
  · icases (minted_sealed _ _).mp $$ [Hp] with ⟨#Hm, -⟩
    · iapply isPublic_minted $$ Hp
    iexact Hm
  iunfold keyPred at HΦ
  icases isPublic_sealed_elim (F := .sign) ⟨rfl, rfl⟩ $$ Hp HΦ with
    (⟨#Hk, #Ht⟩ | ⟨#H, #Ho⟩)
  · isplit
    · iexact Ht
    · ileft; iexact Hk
  unfold openCond
  rw [Spec.openKey_sign]
  isplit
  · iapply Ho
    iapply (isPublic_pkey_sign sk).mpr $$ Hmk
  · iright
    iintro !>
    inext
    icases H with ⟨%k', %e, #H⟩
    rw [Key.toTerm_injective e]
    iexact H

@[rocq_alias cryptis.public_sencE]
theorem isPublic_senc_elim (k : Key .senc) (N : Namespace) (Φ : Key .senc → Term → IProp GF)
    (t : Term) :
    isPublic (sealed k (Spec.tag (ofNamespace N) t)) -∗ keyPred .senc N Φ -∗
      minted t ∧ (isPublic k ∨ □ ▷ Φ k t) ∧ □ (isPublic k → isPublic t) := by
  iintro #Hp #HΦ
  isplit
  · icases (minted_sealed _ _).mp $$ [Hp] with ⟨-, #Hm⟩
    · iapply isPublic_minted $$ Hp
    iapply (minted_tag N t).mp $$ Hm
  iunfold keyPred at HΦ
  icases isPublic_sealed_elim (F := .senc) ⟨rfl, rfl⟩ $$ Hp HΦ with
    (⟨#Hk, #Ht⟩ | ⟨#H, #Ho⟩)
  · isplit
    · ileft; iexact Hk
    · iintro !> -
      iexact Ht
  unfold openCond
  rw [Spec.openKey_senc]
  isplit
  · iright
    iintro !>
    inext
    icases H with ⟨%k', %e, #H⟩
    rw [Key.toTerm_injective e]
    iexact H
  · iexact Ho

omit [PublicGS GF] in
@[rocq_alias cryptis.publicGS_alloc]
theorem publicGS_alloc [PublicGpreS GF] (E : CoPset) :
    ⊢ |={E}=> ∃ _ : PublicGS GF, sealPredToken .aenc ⊤ ∗ sealPredToken .sign ⊤ ∗
      sealPredToken .senc ⊤ ∗ hashPredToken ⊤ := by
  imod gmetaToken_alloc with ⟨%γa, Ha⟩
  imod gmetaToken_alloc with ⟨%γs, Hs⟩
  imod gmetaToken_alloc with ⟨%γe, He⟩
  imod gmetaToken_alloc with ⟨%γh, Hh⟩
  let G : PublicGS GF := ⟨γh, γa, γs, γe⟩
  imodintro
  iexists G
  unfold sealPredToken hashPredToken Functionality.name
  iframe

end Cryptis
