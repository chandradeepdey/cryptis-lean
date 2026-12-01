module

public import Mathlib.Order.Std
public import Mathlib.Data.Finset.Basic
public import Cryptis.Core.PreTerm.Base
public import Cryptis.Lib.Encode
public import Cryptis.Upstream.Iris.Countable

/-! Pre-terms as ordinary data: their encoding as HeapLang values, which tags each constructor
and operator with an integer, the `Countable` instances, the nonces of a pre-term, and the linear
order on pre-terms. -/

@[expose] public section
namespace Cryptis

open Iris Iris.HeapLang

/-! ### Tags of the HeapLang encoding -/

namespace Tag

@[rocq_alias cryptis.TInt_tag] abbrev int : Int := 0
@[rocq_alias cryptis.TNonce_tag] abbrev nonce : Int := 1
@[rocq_alias cryptis.TZero_tag] abbrev zero : Int := 2
@[rocq_alias cryptis.TOne_tag] abbrev one : Int := 3
@[rocq_alias cryptis.TGOne_tag] abbrev gone : Int := 4

@[rocq_alias cryptis.TKey_tag] abbrev key : Int := 0
@[rocq_alias cryptis.THash_tag] abbrev hash : Int := 1
@[rocq_alias cryptis.TOpp_tag] abbrev opp : Int := 2
@[rocq_alias cryptis.TInv_tag] abbrev inv : Int := 3
@[rocq_alias cryptis.TGInv_tag] abbrev ginv : Int := 4

@[rocq_alias cryptis.TPair_tag] abbrev pair : Int := 0
@[rocq_alias cryptis.TSeal_tag] abbrev sealed : Int := 1
@[rocq_alias cryptis.TAdd_tag] abbrev add : Int := 2
@[rocq_alias cryptis.TMul_tag] abbrev mul : Int := 3
@[rocq_alias cryptis.TGMul_tag] abbrev gmul : Int := 4
@[rocq_alias cryptis.TExp_tag] abbrev exp : Int := 5

@[rocq_alias cryptis.TOp0_tag] abbrev op0 : Int := 0
@[rocq_alias cryptis.TOp1_tag] abbrev op1 : Int := 1
@[rocq_alias cryptis.TOp2_tag] abbrev op2 : Int := 2

end Tag

/-! ### Key types as integers -/

namespace KeyType

/-- The integer that encodes a key type. -/
@[rocq_alias cryptis.int_of_key_type]
def toInt : KeyType → Int
  | aenc => 0
  | adec => 1
  | sign => 2
  | verify => 3
  | senc => 4

/-- The key type encoded by an integer; out-of-range integers encode `senc`. -/
@[rocq_alias cryptis.key_type_of_int]
def ofInt : Int → KeyType
  | 0 => aenc
  | 1 => adec
  | 2 => sign
  | 3 => verify
  | _ => senc

@[simp, rocq_alias cryptis.int_of_key_typeK]
theorem ofInt_toInt (kt : KeyType) : ofInt kt.toInt = kt := by
  cases kt <;> rfl

@[rocq_alias cryptis.int_of_key_type_inj]
theorem toInt_injective : Function.Injective toInt :=
  Function.LeftInverse.injective ofInt_toInt

@[simp]
theorem toInt_inj {kt₁ kt₂ : KeyType} : kt₁.toInt = kt₂.toInt ↔ kt₁ = kt₂ :=
  toInt_injective.eq_iff

end KeyType

/-! ### Decidable equality and inhabitants -/

attribute [rocq_alias cryptis.term_op0_eq_dec] instDecidableEqTermOp0
attribute [rocq_alias cryptis.key_type_eq_dec] instDecidableEqKeyType
attribute [rocq_alias cryptis.term_op1_eq_dec] instDecidableEqTermOp1
attribute [rocq_alias cryptis.term_op2_eq_dec] instDecidableEqTermOp2
attribute [rocq_alias cryptis.nonce_eq_dec] instDecidableEqNonce
attribute [rocq_alias cryptis.nonce_inhabited] instInhabitedNonce
attribute [rocq_alias cryptis.pre_term_eq_dec] instDecidableEqPreTerm
attribute [rocq_alias cryptis.pre_term_inhabited] instInhabitedPreTerm

/-! ### The HeapLang encoding -/

@[rocq_alias cryptis.repr_term_op0]
instance : Encode TermOp0 where
  encode
    | .int n => hl_val((#Tag.int, #n))
    | .nonce a => hl_val((#Tag.nonce, #a.loc))
    | .zero => hl_val((#Tag.zero, #()))
    | .one => hl_val((#Tag.one, #()))
    | .gone => hl_val((#Tag.gone, #()))

@[rocq_alias cryptis.repr_key_type]
instance : Encode KeyType := ⟨fun kt => hl_val(#kt.toInt)⟩

@[rocq_alias cryptis.repr_term_op1]
instance : Encode TermOp1 where
  encode
    | .key kt => hl_val((#Tag.key, &(encode kt)))
    | .hash => hl_val((#Tag.hash, #()))
    | .opp => hl_val((#Tag.opp, #()))
    | .inv => hl_val((#Tag.inv, #()))
    | .ginv => hl_val((#Tag.ginv, #()))

/-- The integer that encodes a binary operator. -/
@[rocq_alias cryptis.int_of_term_op2]
def TermOp2.toInt : TermOp2 → Int
  | .pair => Tag.pair
  | .sealed => Tag.sealed
  | .add => Tag.add
  | .mul => Tag.mul
  | .gmul => Tag.gmul
  | .exp => Tag.exp

@[rocq_alias cryptis.repr_term_op2]
instance : Encode TermOp2 := ⟨fun o => hl_val(#o.toInt)⟩

/-- The encoding of pre-terms as HeapLang values. -/
def PreTerm.encodeVal : PreTerm → Val
  | .op0 o => hl_val((#Tag.op0, &(encode o)))
  | .op1 o t => hl_val((#Tag.op1, (&(encode o), &(t.encodeVal))))
  | .op2 o t₁ t₂ => hl_val((#Tag.op2, ((&(encode o), &(t₁.encodeVal)), &(t₂.encodeVal))))

@[rocq_alias cryptis.val_of_pre_term]
instance : Encode PreTerm := ⟨PreTerm.encodeVal⟩

theorem encode_op0 (o : TermOp0) : encode (PreTerm.op0 o) = hl_val((#Tag.op0, &(encode o))) := rfl
theorem encode_op1 (o : TermOp1) (t : PreTerm) :
    encode (PreTerm.op1 o t) = hl_val((#Tag.op1, (&(encode o), &(encode t)))) := rfl
theorem encode_op2 (o : TermOp2) (t₁ t₂ : PreTerm) :
    encode (PreTerm.op2 o t₁ t₂) =
      hl_val((#Tag.op2, ((&(encode o), &(encode t₁)), &(encode t₂)))) := rfl

theorem encode_termOp0_injective : Function.Injective (encode (α := TermOp0)) := by
  intro a b h
  cases a <;> cases b <;> simp [encode, Tag.int, Tag.nonce, Tag.zero, Tag.one, Tag.gone] at h <;>
    first | rfl | exact congrArg TermOp0.int h | exact congrArg TermOp0.nonce (Nonce.ext h)

theorem encode_termOp1_injective : Function.Injective (encode (α := TermOp1)) := by
  intro a b h
  cases a <;> cases b <;> simp [encode, Tag.key, Tag.hash, Tag.opp, Tag.inv, Tag.ginv] at h <;>
    first | rfl | exact congrArg TermOp1.key h

theorem encode_termOp2_injective : Function.Injective (encode (α := TermOp2)) := by
  intro a b h
  cases a <;> cases b <;>
    simp [encode, TermOp2.toInt, Tag.pair, Tag.sealed, Tag.add, Tag.mul, Tag.gmul, Tag.exp] at h <;>
    rfl

@[rocq_alias cryptis.val_of_pre_term_inj]
theorem PreTerm.encode_injective : Function.Injective (encode (α := PreTerm)) := by
  intro a b h
  induction a generalizing b with
  | op0 o₁ =>
    cases b with
    | op0 o₂ =>
      simp only [encode_op0, Val.pair.injEq, true_and] at h
      exact congrArg PreTerm.op0 (encode_termOp0_injective h)
    | op1 _ _ | op2 _ _ _ => cases h
  | op1 o₁ t₁ ih =>
    cases b with
    | op1 o₂ t₂ =>
      simp only [encode_op1, Val.pair.injEq, true_and] at h
      rw [encode_termOp1_injective h.1, ih h.2]
    | op0 _ | op2 _ _ _ => cases h
  | op2 o₁ a₁ b₁ iha ihb =>
    cases b with
    | op2 o₂ a₂ b₂ =>
      simp only [encode_op2, Val.pair.injEq, true_and] at h
      rw [encode_termOp2_injective h.1.1, iha h.1.2, ihb h.2]
    | op0 _ | op1 _ _ => cases h

/-! ### Linear order on pre-terms -/

instance : LinearOrder Nonce := LinearOrder.ofStd Nonce
instance : LinearOrder PreTerm := LinearOrder.ofStd PreTerm

/-! ### Countability (for Iris location metadata and namespaces) -/

@[rocq_alias cryptis.nonce_countable]
instance : Pos.Countable Nonce :=
  Pos.Countable.ofLeftInverse Nonce.loc Nonce.mk fun _ => rfl

@[rocq_alias cryptis.int_of_key_type_countable]
instance : Pos.Countable KeyType :=
  Pos.Countable.ofLeftInverse KeyType.toInt KeyType.ofInt KeyType.ofInt_toInt

/-- Symbols for the postfix encoding of pre-terms. -/
inductive PreTermSym where
  | op0 (o : TermOp0)
  | op1 (o : TermOp1)
  | op2 (o : TermOp2)

def termOp0ToSum : TermOp0 → Int ⊕ Nonce ⊕ Fin 3
  | .int n => .inl n
  | .nonce a => .inr (.inl a)
  | .zero => .inr (.inr 0)
  | .one => .inr (.inr 1)
  | .gone => .inr (.inr 2)

def termOp0OfSum : Int ⊕ Nonce ⊕ Fin 3 → TermOp0
  | .inl n => .int n
  | .inr (.inl a) => .nonce a
  | .inr (.inr ⟨0, _⟩) => .zero
  | .inr (.inr ⟨1, _⟩) => .one
  | .inr (.inr ⟨_, _⟩) => .gone

def termOp1ToSum : TermOp1 → KeyType ⊕ Fin 4
  | .key kt => .inl kt
  | .hash => .inr 0
  | .opp => .inr 1
  | .inv => .inr 2
  | .ginv => .inr 3

def termOp1OfSum : KeyType ⊕ Fin 4 → TermOp1
  | .inl kt => .key kt
  | .inr ⟨0, _⟩ => .hash
  | .inr ⟨1, _⟩ => .opp
  | .inr ⟨2, _⟩ => .inv
  | .inr ⟨_, _⟩ => .ginv

def termOp2ToFin : TermOp2 → Fin 6
  | .pair => 0
  | .sealed => 1
  | .add => 2
  | .mul => 3
  | .gmul => 4
  | .exp => 5

def termOp2OfFin : Fin 6 → TermOp2
  | ⟨0, _⟩ => .pair
  | ⟨1, _⟩ => .sealed
  | ⟨2, _⟩ => .add
  | ⟨3, _⟩ => .mul
  | ⟨4, _⟩ => .gmul
  | ⟨_, _⟩ => .exp

instance {n : Nat} : Pos.Countable (Fin (n + 1)) :=
  Pos.Countable.ofLeftInverse (fun i => i.val)
    (fun k => if h : k < n + 1 then ⟨k, h⟩ else ⟨0, Nat.zero_lt_succ n⟩)
    (fun i => by simp [i.isLt])

instance : Pos.Countable TermOp0 :=
  Pos.Countable.ofLeftInverse termOp0ToSum termOp0OfSum fun o => by cases o <;> rfl

instance : Pos.Countable TermOp1 :=
  Pos.Countable.ofLeftInverse termOp1ToSum termOp1OfSum fun o => by cases o <;> rfl

instance : Pos.Countable TermOp2 :=
  Pos.Countable.ofLeftInverse termOp2ToFin termOp2OfFin fun o => by cases o <;> rfl

def symToSum : PreTermSym → TermOp0 ⊕ TermOp1 ⊕ TermOp2
  | .op0 o => .inl o
  | .op1 o => .inr (.inl o)
  | .op2 o => .inr (.inr o)

def symOfSum : TermOp0 ⊕ TermOp1 ⊕ TermOp2 → PreTermSym
  | .inl o => .op0 o
  | .inr (.inl o) => .op1 o
  | .inr (.inr o) => .op2 o

instance : Pos.Countable PreTermSym :=
  Pos.Countable.ofLeftInverse symToSum symOfSum fun s => by cases s <;> rfl

def PreTerm.toSymbols : PreTerm → List PreTermSym
  | .op0 o => [.op0 o]
  | .op1 o t => t.toSymbols ++ [.op1 o]
  | .op2 o t₁ t₂ => t₁.toSymbols ++ t₂.toSymbols ++ [.op2 o]

def PreTerm.ofSymbolsAux : List PreTermSym → List PreTerm → Option (List PreTerm)
  | [], st => some st
  | .op0 o :: syms, st => ofSymbolsAux syms (.op0 o :: st)
  | .op1 o :: syms, t :: st => ofSymbolsAux syms (.op1 o t :: st)
  | .op2 o :: syms, t₂ :: t₁ :: st => ofSymbolsAux syms (.op2 o t₁ t₂ :: st)
  | _, _ => none

theorem PreTerm.ofSymbolsAux_append (s₁ s₂ : List PreTermSym) (st : List PreTerm) :
    ofSymbolsAux (s₁ ++ s₂) st = (ofSymbolsAux s₁ st).bind (ofSymbolsAux s₂) := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons sym s₁ ih =>
    cases sym with
    | op0 o => exact ih (.op0 o :: st)
    | op1 o => cases st <;> [rfl; exact ih _]
    | op2 o => cases st with
      | nil => rfl
      | cons t₂ st => cases st <;> [rfl; exact ih _]

theorem PreTerm.ofSymbolsAux_toSymbols (t : PreTerm) (st : List PreTerm) :
    ofSymbolsAux t.toSymbols st = some (t :: st) := by
  induction t generalizing st with
  | op0 o => rfl
  | op1 o t ih => simp [toSymbols, ofSymbolsAux_append, ih, ofSymbolsAux]
  | op2 o t₁ t₂ ih₁ ih₂ => simp [toSymbols, ofSymbolsAux_append, ih₁, ih₂, ofSymbolsAux]

def PreTerm.ofSymbols (syms : List PreTermSym) : Option PreTerm :=
  match ofSymbolsAux syms [] with
  | some [t] => some t
  | _ => none

instance : Pos.Countable PreTerm :=
  Pos.Countable.ofLeftInverse PreTerm.toSymbols
    (fun syms => (PreTerm.ofSymbols syms).getD default) fun t => by
    simp [PreTerm.ofSymbols, PreTerm.ofSymbolsAux_toSymbols]

/-! ### Nonces of a pre-term -/

/-- The finite set of nonces occurring in a pre-term. -/
@[rocq_alias cryptis.nonces_of_pre_term]
def PreTerm.nonces : PreTerm → Finset Nonce
  | .op0 (.nonce a) => {a}
  | .op0 _ => ∅
  | .op1 _ t => t.nonces
  | .op2 _ t₁ t₂ => t₁.nonces ∪ t₂.nonces

end Cryptis
