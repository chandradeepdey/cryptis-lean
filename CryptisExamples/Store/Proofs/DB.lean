module

public import Iris.Algebra.Auth
public import Iris.Algebra.Excl
public import Iris.Algebra.Functions
public import Cryptis.Logic

/-! Ghost-state database (`DB`) supporting points-to ownership `mapsto` and unallocated-key
ownership `freeAt` over `Term → Option Term`. -/

@[expose] public section

local stepindex Nat

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Auth

/-- Finite map representing a client's key-value database. -/
abbrev DBMap : Type := Std.ExtTreeMap Term Term compare

/-- Per-key authoritative exclusive option camera. -/
abbrev DBEntryR : Type := Auth (Option (Excl (DiscreteO (Option Term))))

/-- Discrete-function camera over all term keys. -/
@[rocq_alias cryptis.examples.store.db_stateUR]
abbrev DBStateR : Type := Term → DBEntryR

/-- Functor for `DBStateR`. -/
abbrev DBStateRF : COFE.OFunctorPre := constOF DBStateR

/-- Ghost state for the database. -/
@[rocq_alias cryptis.examples.store.dbGS]
class DBGS (GF : BundledGFunctors) where
  stateG : ElemG GF DBStateRF

attribute [rocq_alias cryptis.examples.store.DbGS] DBGS.mk
attribute [rocq_alias cryptis.examples.store.dbGS_state] DBGS.stateG

#rocq_ignore cryptis.examples.store.«dbΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.store.subG_dbGS
  "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance] DBGS.stateG

namespace DB

section DB

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [DBGS GF]
local bi (IProp GF)

open Classical in
/-- Authoritative view of the database `db`. -/
@[rocq_alias cryptis.examples.store.DB.to_db_state]
noncomputable def toDBState (db : DBMap) : DBStateR :=
  fun t => ● (some (Excl.excl (DiscreteO.mk db[t]?)))

/-- Exclusive fragment asserting key `t1` maps to `t2`. -/
@[rocq_alias cryptis.examples.store.DB.db_singleton]
def dbSingleton (t1 t2 : Term) : DBStateR :=
  discreteFunSingleton t1 (◯ (some (Excl.excl (DiscreteO.mk (some t2)))))

open Classical in
/-- Fragment asserting all keys in `T` are currently unallocated (`none`). -/
@[rocq_alias cryptis.examples.store.DB.db_free]
noncomputable def dbFree (T : Set Term) : DBStateR :=
  fun t => if t ∈ T then ◯ (some (Excl.excl (DiscreteO.mk none))) else ◯ none

@[rocq_alias cryptis.examples.store.DB.db_free_diff]
theorem dbFree_diff {T1 T2 : Set Term} (h : T1 ⊆ T2) :
    dbFree T2 = dbFree T1 • dbFree (T2 \ T1) := by
  funext x
  change dbFree T2 x = dbFree T1 x • dbFree (T2 \ T1) x
  unfold dbFree
  split_ifs <;> first | (rw [← frag_op]; rfl) | grind

@[rocq_alias cryptis.examples.store.DB.db_update]
theorem db_update (db : DBMap) (t1 t2 t2' : Term) :
    toDBState db • dbSingleton t1 t2 ~~>
    toDBState (db.insert t1 t2') • dbSingleton t1 t2' := by
  refine Update.discrete_total.mpr fun db' hv t => ?_
  have hvt := hv t
  change ✓ ((toDBState (db.insert t1 t2') t • dbSingleton t1 t2' t) • db' t)
  change ✓ ((toDBState db t • dbSingleton t1 t2 t) • db' t) at hvt
  unfold toDBState dbSingleton at hvt ⊢
  by_cases ht : t = t1
  · subst ht
    simp only [Std.ExtTreeMap.getElem?_insert_self, discreteFunSingleton_self] at hvt ⊢
    have hlu : (some (Excl.excl (DiscreteO.mk db[t]?)),
        some (Excl.excl (DiscreteO.mk (some t2)))) ~l~>
        (some (Excl.excl (DiscreteO.mk (some t2'))),
        some (Excl.excl (DiscreteO.mk (some t2')))) :=
      LocalUpdate.option (LocalUpdate.exclusive trivial)
    exact Update.discrete_total.mp (auth_update hlu) (db' t) hvt
  · simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq,
      Ne.symm ht, ↓reduceIte] at hvt ⊢
    rw [discreteFunSingleton_of_ne _ (Ne.symm ht)] at hvt ⊢
    exact hvt

@[rocq_alias cryptis.examples.store.DB.db_alloc]
theorem db_alloc (db : DBMap) (t1 t2 : Term) :
    toDBState db • dbFree {t1} ~~>
    toDBState (db.insert t1 t2) • dbSingleton t1 t2 := by
  refine Update.discrete_total.mpr fun db' hv t => ?_
  have hvt := hv t
  change ✓ ((toDBState (db.insert t1 t2) t • dbSingleton t1 t2 t) • db' t)
  change ✓ ((toDBState db t • dbFree {t1} t) • db' t) at hvt
  unfold toDBState dbSingleton at ⊢
  unfold toDBState dbFree at hvt
  by_cases ht : t = t1
  · subst ht
    simp only [Set.mem_singleton_iff, ↓reduceIte, Std.ExtTreeMap.getElem?_insert_self,
      discreteFunSingleton_self] at hvt ⊢
    have hlu : (some (Excl.excl (DiscreteO.mk db[t]?)),
        some (Excl.excl (DiscreteO.mk none))) ~l~>
        (some (Excl.excl (DiscreteO.mk (some t2))),
        some (Excl.excl (DiscreteO.mk (some t2)))) :=
      LocalUpdate.option (LocalUpdate.exclusive trivial)
    exact Update.discrete_total.mp (auth_update hlu) (db' t) hvt
  · simp only [Set.mem_singleton_iff, ht, ↓reduceIte, Std.ExtTreeMap.getElem?_insert,
      Std.LawfulEqOrd.compare_eq_iff_eq, Ne.symm ht] at hvt ⊢
    rw [discreteFunSingleton_of_ne _ (Ne.symm ht)]
    exact hvt

/-- Ownership of the authoritative database `db`. -/
@[rocq_alias cryptis.examples.store.DB.db_state]
noncomputable def dbState (kI kR : Term) (N : Namespace) (db : DBMap) : IProp GF :=
  termOwn (F := DBStateRF) kI (((N.@"client").@kR).@"state") (toDBState db)

/-- Exclusive ownership of the entry `t1 ↦ t2`. -/
@[rocq_alias cryptis.examples.store.DB.mapsto]
noncomputable def mapsto (kI kR : Term) (N : Namespace) (t1 t2 : Term) : IProp GF :=
  termOwn (F := DBStateRF) kI (((N.@"client").@kR).@"state") (dbSingleton t1 t2)

@[rocq_alias cryptis.examples.store.DB.mapsto_excl]
theorem mapsto_excl (kI kR : Term) (N : Namespace) (t t1 t2 : Term) :
    mapsto (GF := GF) kI kR N t t1 -∗ mapsto kI kR N t t2 -∗ False := by
  unfold mapsto
  iintro H1 H2
  ihave #Hv := termOwn_valid_2 (F := DBStateRF) $$ H1 H2
  icases Hv with %hv
  have hvt := hv t
  change ✓ (dbSingleton t t1 t • dbSingleton t t2 t) at hvt
  unfold dbSingleton at hvt
  simp only [discreteFunSingleton_self] at hvt
  rw [← frag_op] at hvt
  have hfv := frag_valid.mp hvt
  ipureintro
  exact hfv

/-- Ownership of the unallocated keys in `T`. -/
@[rocq_alias cryptis.examples.store.DB.free_at]
noncomputable def freeAt (kI kR : Term) (N : Namespace) (T : Set Term) : IProp GF :=
  termOwn (F := DBStateRF) kI (((N.@"client").@kR).@"state") (dbFree T)

@[rocq_alias cryptis.examples.store.DB.free_at_diff]
theorem freeAt_diff (kI kR : Term) (N : Namespace) {T1 T2 : Set Term} (h : T1 ⊆ T2) :
    freeAt (GF := GF) kI kR N T2 ⊣⊢ freeAt kI kR N T1 ∗ freeAt kI kR N (T2 \ T1) := by
  unfold freeAt
  rw [dbFree_diff h]
  exact termOwn_op (F := DBStateRF)

@[rocq_alias cryptis.examples.store.DB.db_state_mapsto]
theorem dbState_mapsto (kI kR : Term) (N : Namespace) (db : DBMap) (t1 t2 : Term) :
    dbState (GF := GF) kI kR N db -∗ mapsto kI kR N t1 t2 -∗ ⌜db[t1]? = some t2⌝ := by
  unfold dbState mapsto
  iintro Hauth Hfrag
  ihave #Hv := termOwn_valid_2 (F := DBStateRF) $$ Hauth Hfrag
  icases Hv with %hv
  ipureintro
  have hvt := hv t1
  change ✓ (toDBState db t1 • dbSingleton t1 t2 t1) at hvt
  unfold toDBState dbSingleton at hvt
  simp only [discreteFunSingleton_self] at hvt
  have hinc := (auth_both_valid_discrete.mp hvt).1
  have heq := Option.some_inc_some_iff.mp hinc
  rcases heq with heq | ⟨z, hz⟩
  · exact DiscreteO.mk.inj (Excl.excl.inj heq).symm
  · exact absurd hz (by simp)

@[rocq_alias cryptis.examples.store.DB.db_state_update]
theorem dbState_update (t2' : Term) (kI kR : Term) (N : Namespace) (db : DBMap) (t1 t2 : Term) :
    dbState (GF := GF) kI kR N db -∗
    mapsto kI kR N t1 t2 ==∗
    dbState kI kR N (db.insert t1 t2') ∗ mapsto kI kR N t1 t2' := by
  unfold dbState mapsto
  iintro Hauth Hfrag
  imod termOwn_update_2 (F := DBStateRF) (db_update db t1 t2 t2') $$ Hauth Hfrag with H
  icases (termOwn_op (F := DBStateRF)).mp $$ H with ⟨Hauth, Hfrag⟩
  imodintro
  iframe Hauth Hfrag

@[rocq_alias cryptis.examples.store.DB.db_state_create]
theorem dbState_create (t1 t2 : Term) (kI kR : Term) (N : Namespace) (db : DBMap) :
    dbState (GF := GF) kI kR N db -∗
    freeAt kI kR N {t1} ==∗
    ⌜db[t1]? = none⌝ ∗ dbState kI kR N (db.insert t1 t2) ∗ mapsto kI kR N t1 t2 := by
  unfold dbState freeAt mapsto
  iintro Hauth Hfree
  ihave #Hv := termOwn_valid_2 (F := DBStateRF) $$ Hauth Hfree
  icases Hv with %hv
  have hnone : db[t1]? = none := by
    have hvt := hv t1
    change ✓ (toDBState db t1 • dbFree {t1} t1) at hvt
    unfold toDBState dbFree at hvt
    simp only [Set.mem_singleton_iff, ↓reduceIte] at hvt
    have hinc := (auth_both_valid_discrete.mp hvt).1
    rcases Option.some_inc_some_iff.mp hinc with heq | ⟨z, hz⟩
    · exact DiscreteO.mk.inj (Excl.excl.inj heq).symm
    · exact absurd hz (by simp)
  imod termOwn_update_2 (F := DBStateRF) (db_alloc db t1 t2) $$ Hauth Hfree with H
  icases (termOwn_op (F := DBStateRF)).mp $$ H with ⟨Hauth, Hfrag⟩
  imodintro
  iframe Hauth Hfrag
  ipureintro; exact hnone

@[rocq_alias cryptis.examples.store.DB.db_state_alloc]
theorem dbState_alloc (kI kR : Term) (N : Namespace) {E : CoPset}
    (h : ↑(((N.@"client").@kR).@"state") ⊆ E) :
    termToken (GF := GF) kI E ==∗
    dbState kI kR N (∅ : DBMap) ∗ freeAt kI kR N Set.univ ∗
    termToken kI (E \ ↑(((N.@"client").@kR).@"state")) := by
  iintro Htok
  have hv : ✓ (toDBState (∅ : DBMap) • dbFree Set.univ) := by
    intro t
    change ✓ (toDBState (∅ : DBMap) t • dbFree Set.univ t)
    unfold toDBState dbFree
    simp only [Set.mem_univ, ↓reduceIte, Std.ExtTreeMap.getElem?_empty]
    exact auth_both_valid_2 trivial (ORA.inc_refl _)
  imod termOwn_alloc (F := DBStateRF) (toDBState (∅ : DBMap) • dbFree Set.univ) h hv $$ Htok
    with ⟨Hown, Htok⟩
  icases (termOwn_op (F := DBStateRF)).mp $$ Hown with ⟨Hstate, Hfree⟩
  imodintro
  unfold dbState freeAt
  iframe Hstate Hfree Htok

end DB

end DB

end CryptisExamples.Store
