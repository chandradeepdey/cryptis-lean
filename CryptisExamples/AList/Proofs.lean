module

public import CryptisExamples.AList.Impl

/-! Specifications for pure and mutable association lists keyed by terms. -/

@[expose] public section

namespace CryptisExamples.AList

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  Iris.Std

/-- Finite map from terms to HeapLang values. -/
abbrev TermMap : Type := Std.ExtTreeMap Term Val compare

namespace Pure

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

/-- `v` encodes an association list representing the finite map `db`. -/
@[rocq_alias cryptis.examples.alist.Pure.is_alist]
def isAList (v : Val) (db : TermMap) : Prop :=
  ∃ kvs : List (Term × Val), v = encode kvs ∧
    ∀ k, db[k]? = (kvs.find? fun p => decide (p.1 = k)).map Prod.snd

@[rocq_alias cryptis.examples.alist.Pure.wp_empty]
theorem wp_empty (E : CoPset) :
    {{ True }} hl(&empty #()) @ E {{ (v : Val), RET v; ⌜isAList v (∅ : TermMap)⌝ }} := by
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  iapply HΦ
  ipureintro
  exact ⟨[], rfl, fun k => by simp⟩

@[rocq_alias cryptis.examples.alist.Pure.wp_find]
theorem wp_find (E : CoPset) (v : Val) (db : TermMap) (t : Term) (h : isAList v db) :
    {{ True }} hl(&find &v &(encode t)) @ E {{ RET encode db[t]?; True }} := by
  obtain ⟨kvs, rfl, hkvs⟩ := h
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  have hf (p : Term × Val) :
      {{ True }} hl(v(λ kv, &HL.eqTerm (fst(kv)) &(encode t)) &(encode p)) @ E
      {{ RET hl_val(#(decide (p.1 = t))); True }} := by
    iintro %Ψ - HΨ
    wp_pures
    rw [encode_prod]
    wp_pures
    wp_apply HL.wp_eqTerm
    iapply HΨ $$ [//]
  wp_apply wp_findList (fun p : Term × Val => decide (p.1 = t)) _ kvs hf $$ [//] with -
  rw [hkvs t]
  cases hfind : kvs.find? (fun p => decide (p.1 = t)) with
  | none =>
    simp only [Option.map_none, encode_none]
    wp_pures
    iapply HΦ $$ [//]
  | some p =>
    simp only [Option.map_some, encode_some, encode_prod]
    wp_pures
    iapply HΦ $$ [//]

@[rocq_alias cryptis.examples.alist.Pure.wp_insert]
theorem wp_insert (E : CoPset) (v : Val) (db : TermMap) (k : Term) (v' : Val) (h : isAList v db) :
    {{ True }} hl(&insert &v &(encode k) &v') @ E {{ (r : Val), RET r; ⌜isAList r (db.insert k v')⌝ }} := by
  obtain ⟨kvs, rfl, hkvs⟩ := h
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  iapply HΦ
  ipureintro
  refine ⟨(k, v') :: kvs, by simp [encode_cons, encode_prod, encode_val], fun k' => ?_⟩
  simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, List.find?_cons, hkvs]
  grind

@[rocq_alias cryptis.examples.alist.Pure.wp_delete]
theorem wp_delete (E : CoPset) (v : Val) (db : TermMap) (k : Term) (h : isAList v db) :
    {{ True }} hl(&delete &v &(encode k)) @ E {{ (r : Val), RET r; ⌜isAList r (db.erase k)⌝ }} := by
  obtain ⟨kvs, rfl, hkvs⟩ := h
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  have hf (p : Term × Val) :
      {{ True }} hl(v(λ p, ~ (&HL.eqTerm &(encode k) (fst(p)))) &(encode p)) @ E
      {{ RET hl_val(#(!(decide (k = p.1)))); True }} := by
    iintro %Ψ - HΨ
    wp_pures
    rw [encode_prod]
    wp_pures
    wp_apply HL.wp_eqTerm
    wp_pures
    iapply HΨ $$ [//]
  wp_apply wp_filterList (fun p : Term × Val => !(decide (k = p.1))) _ kvs hf $$ [//] with -
  iapply HΦ
  ipureintro
  refine ⟨kvs.filter (fun p => !(decide (k = p.1))), rfl, fun k' => ?_⟩
  by_cases hkk : k = k'
  · subst hkk
    simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqOrd.compare_eq_iff_eq, ↓reduceIte]
    symm
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro p hp
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hp
    simp [Ne.symm hp.2]
  · simp only [Std.ExtTreeMap.getElem?_erase, Std.LawfulEqOrd.compare_eq_iff_eq, hkk, ↓reduceIte,
      hkvs k']
    congr 1
    rw [List.find?_filter]
    congr 1
    funext p
    by_cases hp : p.1 = k'
    · subst hp
      simp [hkk]
    · simp [hp]

end Verif

end Pure

namespace Impure

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

/-- Mutable association list at reference `v` representing `db`. -/
@[rocq_alias cryptis.examples.alist.Impure.is_alist]
def isAList (v : Val) (db : TermMap) : IProp GF :=
  iprop(∃ (l : Loc) (kvs : Val), ⌜v = hl_val(#l)⌝ ∗ l ↦ kvs ∗ ⌜Pure.isAList kvs db⌝)

@[rocq_alias cryptis.examples.alist.Impure.wp_empty]
theorem wp_empty (E : CoPset) :
    {{ True }} hl(&new #()) @ E {{ (v : Val), RET v; isAList v (∅ : TermMap) }} := by
  iintro %Φ - HΦ
  wp_rec
  wp_apply Pure.wp_empty E $$ [//] with %kvs %hkvs
  wp_alloc l with Hl
  imodintro
  iapply HΦ
  unfold isAList
  iexists l, kvs
  iframe Hl
  ipureintro
  exact ⟨rfl, hkvs⟩

@[rocq_alias cryptis.examples.alist.Impure.wp_find]
theorem wp_find (E : CoPset) (v : Val) (db : TermMap) (t : Term) :
    {{ isAList v db }} hl(&find &v &(encode t)) @ E {{ RET encode db[t]?; isAList v db }} := by
  unfold isAList
  iintro %Φ ⟨%l, %kvs, %rfl, Hl, %hkvs⟩ HΦ
  wp_rec
  wp_pures
  wp_load
  wp_apply Pure.wp_find E kvs db t hkvs $$ [//] with -
  iapply HΦ
  iexists l, kvs
  iframe Hl
  ipureintro
  exact ⟨rfl, hkvs⟩

@[rocq_alias cryptis.examples.alist.Impure.wp_insert]
theorem wp_insert (E : CoPset) (v : Val) (db : TermMap) (k : Term) (v' : Val) :
    {{ isAList v db }} hl(&insert &v &(encode k) &v') @ E
    {{ RET hl_val(#()); isAList v (db.insert k v') }} := by
  unfold isAList
  iintro %Φ ⟨%l, %kvs, %rfl, Hl, %hkvs⟩ HΦ
  wp_rec
  wp_pures
  wp_load
  wp_apply Pure.wp_insert E kvs db k v' hkvs $$ [//] with %r %hr
  wp_store
  iapply HΦ
  iexists l, r
  iframe Hl
  ipureintro
  exact ⟨rfl, hr⟩

@[rocq_alias cryptis.examples.alist.Impure.wp_delete]
theorem wp_delete (E : CoPset) (v : Val) (db : TermMap) (k : Term) :
    {{ isAList v db }} hl(&delete &v &(encode k)) @ E
    {{ RET hl_val(#()); isAList v (db.erase k) }} := by
  unfold isAList
  iintro %Φ ⟨%l, %kvs, %rfl, Hl, %hkvs⟩ HΦ
  wp_rec
  wp_pures
  wp_load
  wp_apply Pure.wp_delete E kvs db k hkvs $$ [//] with %r %hr
  wp_store
  iapply HΦ
  iexists l, r
  iframe Hl
  ipureintro
  exact ⟨rfl, hr⟩

end Verif

end Impure

end CryptisExamples.AList
