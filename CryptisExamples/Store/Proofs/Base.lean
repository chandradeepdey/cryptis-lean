module

public import Iris.BI.BigOp.BigSepMap
public import Iris.HeapLang.Lib.TicketLock
public import CryptisExamples.AList.Proofs
public import CryptisExamples.RPC.Proofs
public import CryptisExamples.Store.Impl
public import CryptisExamples.Store.Proofs.DB
public import CryptisExamples.Store.Proofs.Replica

/-! Ghost state, protocol invariants, and logical transitions for the `Store` case study.

Clients and the server synchronize a per-client key-value map (`DBMap`) via a replicated ghost
variable (`Replica`) and an authoritative per-key database (`DB`). The RPC endpoints `store`,
`load`, and `create` transfer replica updates from client to server and return synchronized
confirmations. -/

@[expose] public section
noncomputable section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.BI.BigSepM Iris.HeapLang Iris.ProofMode Term
  CryptisExamples.IsoDH CryptisExamples.RPC

/-- Server state holding the server's signing key and the mutable client-accounts table. -/
@[rocq_alias cryptis.examples.store.server_state]
structure ServerState where
  key : Key .sign
  clients : Val

attribute [rocq_alias cryptis.examples.store.Build_server_state] ServerState.mk
attribute [rocq_alias cryptis.examples.store.ss_key] ServerState.key
attribute [rocq_alias cryptis.examples.store.ss_clients] ServerState.clients

@[rocq_alias cryptis.examples.store.ss_repr]
instance : Encode ServerState where
  encode s := encode (s.key, s.clients)

/-- Per-client server account holding the mutable database reference, lock ghost name, and lock. -/
@[rocq_alias cryptis.examples.store.server_client_state]
structure ServerClientState where
  db : Val
  name : GName
  lock : Val

attribute [rocq_alias cryptis.examples.store.Build_server_client_state] ServerClientState.mk
attribute [rocq_alias cryptis.examples.store.scs_db] ServerClientState.db
attribute [rocq_alias cryptis.examples.store.scs_name] ServerClientState.name
attribute [rocq_alias cryptis.examples.store.scs_lock] ServerClientState.lock

@[rocq_alias cryptis.examples.store.scs_repr]
instance : Encode ServerClientState where
  encode s := encode (s.db, s.lock)

/-- Ghost state for the `Store` case study. -/
@[rocq_alias cryptis.examples.store.storeGS]
class StoreGS (GF : BundledGFunctors) where
  dbGS : DBGS GF
  replicaG : GhostVarG GF DBMap

attribute [rocq_alias cryptis.examples.store.StoreGS] StoreGS.mk
attribute [rocq_alias cryptis.examples.store.storeGS_db] StoreGS.dbGS
attribute [rocq_alias cryptis.examples.store.storeGS_replica] StoreGS.replicaG

#rocq_ignore cryptis.examples.store.«storeΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.store.subG_storeGS
  "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance] StoreGS.dbGS StoreGS.replicaG

/-- Map values of an `ExtTreeMap` through `encode`. -/
def encodeMap {α : Type} [Encode α] (m : Std.ExtTreeMap Term α compare) : AList.TermMap :=
  m.map fun _ v => encode v

theorem encodeMap_empty {α : Type} [Encode α] :
    encodeMap (∅ : Std.ExtTreeMap Term α compare) = (∅ : AList.TermMap) := by
  ext k
  simp [encodeMap]

theorem encodeMap_getElem? {α : Type} [Encode α] (m : Std.ExtTreeMap Term α compare) (k : Term) :
    (encodeMap m)[k]? = m[k]?.map encode := by
  simp [encodeMap]

theorem encodeMap_insert {α : Type} [Encode α] (m : Std.ExtTreeMap Term α compare)
    (k : Term) (v : α) :
    encodeMap (m.insert k v) = (encodeMap m).insert k (encode v) := by
  ext k'
  by_cases h : k = k'
  · subst h; simp [encodeMap]
  · simp [encodeMap, Std.ExtTreeMap.getElem?_insert, h]

section Defs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPCGS GF] [StoreGS GF] [TicketLock.TicketLockG GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.db_main]
abbrev dbMain (skI skR : Key .sign) (db : DBMap) : IProp GF :=
  repMain skI skR dbN db

@[rocq_alias cryptis.examples.store.db_sync]
abbrev dbSync (skI skR : Key .sign) (db : DBMap) : IProp GF :=
  repSync skI skR dbN (∅ : DBMap) db

@[rocq_alias cryptis.examples.store.db_copy]
abbrev dbCopy (skI skR : Key .sign) (db : DBMap) : IProp GF :=
  repCopy skI skR dbN (∅ : DBMap) db

@[rocq_alias cryptis.examples.store.db_update]
abbrev dbUpdate (skI skR : Key .sign) (db db' : DBMap) : IProp GF :=
  repUpdate skI skR dbN (∅ : DBMap) db db'

@[rocq_alias cryptis.examples.store.db_client_ready]
abbrev dbClientReady (skI skR : Key .sign) (db : DBMap) : IProp GF :=
  iprop(dbMain skI skR db ∗ dbSync skI skR db)

@[rocq_alias cryptis.examples.store.db_disconnected]
abbrev dbDisconnected (skI skR : Key .sign) : IProp GF :=
  iprop(∃ db : DBMap,
    (GenConn.failure skI skR ∨ dbClientReady skI skR db) ∗
    DB.dbState skI skR dbN db)

@[rocq_alias cryptis.examples.store.db_connected']
abbrev dbConnected' (skI skR : Key .sign) (cs : GenConn.State) : IProp GF :=
  iprop(∃ db : DBMap,
    (GenConn.compromised cs.si ∨ dbClientReady skI skR db) ∗
    DB.dbState skI skR dbN db)

@[rocq_alias cryptis.examples.store.db_connected]
abbrev dbConnected (skI skR : Key .sign) (cs : GenConn.State) : IProp GF :=
  iprop(RPC.clientConnected skI skR cs ∗ dbConnected' skI skR cs)

omit [IsoDHGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.db_connected_ok]
theorem dbConnected_ok (skI skR : Key .sign) (cs : GenConn.State) :
    dbConnected (GF := GF) skI skR cs -∗
    secret skI -∗
    secret skR -∗
    ◇ GenConn.sessionOk cs.si := by
  iintro ⟨Hconn, -⟩
  iapply RPC.clientConnected_ok skI skR cs $$ Hconn

omit [IsoDHGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.db_connected_ok_compromised]
theorem dbConnected_ok_compromised (skI skR : Key .sign) (cs : GenConn.State) :
    dbConnected (GF := GF) skI skR cs -∗
    GenConn.sessionOk cs.si -∗
    GenConn.compromised cs.si -∗
    ▷ False := by
  iintro ⟨Hconn, -⟩
  iapply RPC.clientConnected_ok_compromise skI skR cs $$ Hconn

@[rocq_alias cryptis.examples.store.db_mapsto]
abbrev dbMapsto (skI skR : Key .sign) (t1 t2 : Term) : IProp GF :=
  DB.mapsto skI skR dbN t1 t2

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.db_mapsto_excl]
theorem dbMapsto_excl (skI skR : Key .sign) (t t1 t2 : Term) :
    dbMapsto (GF := GF) skI skR t t1 -∗
    dbMapsto skI skR t t2 -∗
    False :=
  DB.mapsto_excl skI skR dbN t t1 t2

@[rocq_alias cryptis.examples.store.db_free_at]
abbrev dbFreeAt (skI skR : Key .sign) (T : Set Term) : IProp GF :=
  DB.freeAt skI skR dbN T

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.db_free_at_diff]
theorem dbFreeAt_diff (skI skR : Key .sign) {T1 T2 : Set Term} (h : T1 ⊆ T2) :
    dbFreeAt (GF := GF) skI skR T2 ⊣⊢ dbFreeAt skI skR T1 ∗ dbFreeAt skI skR (T2 \ T1) :=
  DB.freeAt_diff skI skR dbN h

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.client_alloc]
theorem client_alloc (skI skR : Key .sign) {E : CoPset}
    (h : ↑((dbN.@"client").@(skR : Term)) ⊆ E) :
    termToken (GF := GF) skI E ==∗
    dbDisconnected skI skR ∗
    dbFreeAt skI skR Set.univ ∗
    termToken skI (E \ ↑((dbN.@"client").@(skR : Term))) := by
  iintro Htok
  icases (termToken_difference h).mp $$ Htok with ⟨Htok, Hrest⟩
  imod repMain_alloc (GF := GF) (kI := skI) (kR := skR) (N := dbN) (∅ : DBMap)
    (by solve_ndisj) $$ Htok with ⟨Hmain, Hcur, Htok⟩
  imod DB.dbState_alloc skI skR dbN (by solve_ndisj) $$ Htok with ⟨Hstate, Hfree, -⟩
  imodintro
  iframe Hfree Hrest
  iexists (∅ : DBMap)
  iframe Hstate
  iright
  unfold dbClientReady dbMain dbSync
  iframe Hmain Hcur

@[rocq_alias cryptis.examples.store.public_db]
abbrev publicDB (db : Cryptis.TermMap Term) : IProp GF :=
  iprop([∗map] t1 ↦ t2 ∈ db, isPublic t1 ∗ isPublic t2)

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [StoreGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.public_db_insert]
theorem publicDB_insert (db : DBMap) (t1 t2 : Term) :
    isPublic (GF := GF) t1 -∗
    isPublic t2 -∗
    publicDB db -∗
    publicDB (db.insert t1 t2) := by
  iintro #Hp1 #Hp2 #Hpdb
  iapply bigSepM_forall.mpr
  iintro %t1' %t2' %hlook
  change (db.insert t1 t2)[t1']? = some t2' at hlook
  by_cases h : t1 = t1'
  · subst h
    simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hlook
    subst hlook
    iframe Hp1 Hp2
  · simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, h,
      ↓reduceIte] at hlook
    iapply bigSepM_forall.mp $$ Hpdb %t1' %t2' %hlook

@[rocq_alias cryptis.examples.store.server_db_connected']
abbrev serverDBConnected' (skI skR : Key .sign) (cs : GenConn.State) (vdb : Val) : IProp GF :=
  iprop(∃ db : DBMap,
    publicDB db ∗
    AList.Impure.isAList vdb (encodeMap db) ∗
    (GenConn.compromised cs.si ∨ dbCopy skI skR db))

@[rocq_alias cryptis.examples.store.server_db_connected]
abbrev serverDBConnected (skI skR : Key .sign) (cs : GenConn.State) (vdb : Val) : IProp GF :=
  iprop(RPC.serverConnected skI skR cs ∗ serverDBConnected' skI skR cs vdb)

@[rocq_alias cryptis.examples.store.server_handler]
abbrev serverHandler (skI skR : Key .sign) (cs : GenConn.State) (vdb : Val) (h : RPC.Handler) :
    IProp GF :=
  RPC.wfHandler (serverDBConnected' skI skR cs vdb) skI skR cs h

@[rocq_alias cryptis.examples.store.server_db_disconnected]
abbrev serverDBDisconnected (skI skR : Key .sign) (vdb : Val) : IProp GF :=
  iprop(∃ db : DBMap,
    publicDB db ∗
    AList.Impure.isAList vdb (encodeMap db) ∗
    (GenConn.failure skI skR ∨ dbCopy skI skR db))

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.server_db_alloc]
theorem serverDB_alloc (skI skR : Key .sign) (vdb : Val) {E : CoPset}
    (h : ↑((dbN.@"server").@(skI : Term)) ⊆ E) :
    termToken (GF := GF) skR E -∗
    AList.Impure.isAList vdb (∅ : AList.TermMap) ==∗
    termToken skR (E \ ↑((dbN.@"server").@(skI : Term))) ∗
    serverDBDisconnected skI skR vdb := by
  iintro Htok Hvdb
  imod repCopy_alloc (GF := GF) (kI := skI) (kR := skR) (N := dbN) (∅ : DBMap) h
    $$ Htok with ⟨Hcopy, Hrest⟩
  imodintro
  iframe Hrest
  iexists (∅ : DBMap)
  rw [encodeMap_empty]
  iframe Hvdb
  isplitr
  · iapply bigSepM_empty.mpr; iempintro
  · iright; iexact Hcopy

@[rocq_alias cryptis.examples.store.server]
abbrev server (ss : ServerState) : IProp GF :=
  iprop(∃ (accounts : Cryptis.TermMap ServerClientState) (E : CoPset),
    minted ss.key ∗
    AList.Impure.isAList ss.clients (encodeMap accounts) ∗
    termToken ss.key E ∗
    ⌜∀ skI : Key .sign, accounts[Spec.pkey skI]? = none →
      ↑((dbN.@"server").@(skI : Term)) ⊆ E⌝ ∗
    [∗map] pkI ↦ scs ∈ accounts,
      ∃ skI : Key .sign, ⌜pkI = Spec.pkey skI⌝ ∗
        TicketLock.isLock scs.name scs.lock (serverDBDisconnected skI ss.key scs.db))

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] in
@[rocq_alias cryptis.examples.store.serverI]
theorem serverI (skR : Key .sign) (vclients : Val) :
    termToken (GF := GF) skR ↑(dbN.@"server") -∗
    minted skR -∗
    AList.Impure.isAList vclients (∅ : AList.TermMap) -∗
    server ⟨skR, vclients⟩ := by
  iintro Htok #HmR Hclients
  iexists (∅ : Cryptis.TermMap ServerClientState), ↑(dbN.@"server")
  rw [encodeMap_empty]
  iframe HmR Hclients Htok
  isplit
  · ipureintro; intro skI _; solve_ndisj
  · iapply bigSepM_empty.mpr; iempintro

@[rocq_alias cryptis.examples.store.store_call_pred]
abbrev storeCallPred (skI skR : Key .sign) (_si : SessInfo) (t : Term) : IProp GF :=
  iprop(∃ (t1 t2 : Term) (db : DBMap),
    ⌜t = Spec.ofList [t1, t2]⌝ ∗
    repUpdate skI skR dbN (∅ : DBMap) db (db.insert t1 t2))

@[rocq_alias cryptis.examples.store.store_resp_pred]
abbrev storeRespPred (skI skR : Key .sign) (_si : SessInfo) (_t _t' : Term) : IProp GF :=
  iprop(∃ db : DBMap, repSync skI skR dbN (∅ : DBMap) db)

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_call]
theorem store_call (t2' : Term) (skI skR : Key .sign) (cs : GenConn.State) (t1 t2 : Term) :
    let P : IProp GF := GenConn.compromised cs.si
    dbConnected' skI skR cs -∗
    dbMapsto skI skR t1 t2 ==∗
    (P ∨ storeCallPred skI skR cs.si (Spec.ofList [t1, t2'])) ∗
    dbMapsto skI skR t1 t2' ∗
    ∀ t' : Term, P ∨ storeRespPred skI skR cs.si (Spec.ofList [t1, t2']) t' -∗
      dbConnected' skI skR cs := by
  intro P
  iintro ⟨%db, Hready, Hstate⟩ Hfrag
  imod DB.dbState_update t2' skI skR dbN db t1 t2 $$ Hstate Hfrag with ⟨Hstate, Hmapsto⟩
  icases Hready with (#Hfail | ⟨Hmain, Hcur⟩)
  · imodintro
    iframe Hmapsto
    isplitr
    · ileft; iexact Hfail
    · iintro %t' -
      iexists (db.insert t1 t2')
      iframe Hstate
      ileft; iexact Hfail
  · imod repMain_update (db.insert t1 t2') $$ Hmain Hcur with ⟨Hmain, Hupd⟩
    imodintro
    iframe Hmapsto
    isplitl [Hupd]
    · iright
      iexists t1, t2', db
      iframe Hupd
      ipureintro; rfl
    · iintro %ts (#Hfail | ⟨%db', Hcur⟩)
      · iexists (db.insert t1 t2')
        iframe Hstate
        ileft; iexact Hfail
      · icases repMain_sync $$ Hmain Hcur with %rfl
        iexists (db.insert t1 t2')
        iframe Hstate
        iright
        unfold dbClientReady dbMain dbSync
        iframe Hmain Hcur

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_resp]
theorem store_resp (skI skR : Key .sign) (cs : GenConn.State) (db : DBMap) (t1 t2 : Term) :
    let P : IProp GF := GenConn.compromised cs.si
    (P ∨ dbCopy skI skR db) -∗
    (P ∨ storeCallPred skI skR cs.si (Spec.ofList [t1, t2])) ==∗
    (P ∨ dbCopy skI skR (db.insert t1 t2)) ∗
    (P ∨ storeRespPred skI skR cs.si (Spec.ofList [t1, t2]) (int 0)) := by
  intro P
  iintro (#Hfail | Hready) (#Hfail' | Hcall)
  · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
  · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
  · imodintro; isplitr; ileft; iexact Hfail'; ileft; iexact Hfail'
  · icases Hcall with ⟨%t1', %t2', %db', %he, Hupd⟩
    have hlist := Spec.ofList_injective he
    simp only [List.cons.injEq, _root_.and_true] at hlist
    obtain ⟨rfl, rfl⟩ := hlist
    imod repCopy_update $$ Hready Hupd with ⟨%rfl, Hready, Hcur⟩
    imodintro
    isplitl [Hready]
    · iright; iexact Hready
    · iright; iexists (db.insert t1 t2); iexact Hcur

@[rocq_alias cryptis.examples.store.create_call_pred]
abbrev createCallPred (skI skR : Key .sign) (_si : SessInfo) (t : Term) : IProp GF :=
  iprop(∃ (t1 t2 : Term) (db : DBMap),
    ⌜t = Spec.ofList [t1, t2]⌝ ∗
    ⌜db[t1]? = none⌝ ∗
    repUpdate skI skR dbN (∅ : DBMap) db (db.insert t1 t2))

@[rocq_alias cryptis.examples.store.create_resp_pred]
abbrev createRespPred (skI skR : Key .sign) (_si : SessInfo) (_t _t' : Term) : IProp GF :=
  iprop(∃ db : DBMap, repSync skI skR dbN (∅ : DBMap) db)

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.create_call]
theorem create_call (t1 t2 : Term) (skI skR : Key .sign) (cs : GenConn.State) :
    let P : IProp GF := GenConn.compromised cs.si
    dbConnected' skI skR cs -∗
    dbFreeAt skI skR {t1} ==∗
    (P ∨ createCallPred skI skR cs.si (Spec.ofList [t1, t2])) ∗
    dbMapsto skI skR t1 t2 ∗
    ∀ t : Term, P ∨ createRespPred skI skR cs.si (Spec.ofList [t1, t2]) t -∗
      dbConnected' skI skR cs := by
  intro P
  iintro ⟨%db, Hready, Hstate⟩ Hfree
  imod DB.dbState_create t1 t2 skI skR dbN db $$ Hstate Hfree with ⟨%hnone, Hstate, Hmapsto⟩
  icases Hready with (#Hfail | ⟨Hmain, Hcur⟩)
  · imodintro
    iframe Hmapsto
    isplitr
    · ileft; iexact Hfail
    · iintro %t -
      iexists (db.insert t1 t2)
      iframe Hstate
      ileft; iexact Hfail
  · imod repMain_update (db.insert t1 t2) $$ Hmain Hcur with ⟨Hmain, Hupd⟩
    imodintro
    iframe Hmapsto
    isplitl [Hupd]
    · iright
      iexists t1, t2, db
      iframe Hupd
      ipureintro; exact ⟨rfl, hnone⟩
    · iintro %t (#Hfail | ⟨%db', Hcur⟩)
      · iexists (db.insert t1 t2)
        iframe Hstate
        ileft; iexact Hfail
      · icases repMain_sync $$ Hmain Hcur with %rfl
        iexists (db.insert t1 t2)
        iframe Hstate
        iright
        unfold dbClientReady dbMain dbSync
        iframe Hmain Hcur

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.create_resp]
theorem create_resp (skI skR : Key .sign) (cs : GenConn.State) (db : DBMap) (t1 t2 : Term) :
    let P : IProp GF := GenConn.compromised cs.si
    (P ∨ dbCopy skI skR db) -∗
    (P ∨ createCallPred skI skR cs.si (Spec.ofList [t1, t2])) ==∗
    (P ∨ dbCopy skI skR (db.insert t1 t2)) ∗
    (P ∨ createRespPred skI skR cs.si (Spec.ofList [t1, t2]) (int 0)) := by
  intro P
  iintro (#Hfail | Hready) (#Hfail' | Hcall)
  · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
  · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
  · imodintro; isplitr; ileft; iexact Hfail'; ileft; iexact Hfail'
  · icases Hcall with ⟨%t1', %t2', %db', %he, %hnone, Hupd⟩
    have hlist := Spec.ofList_injective he
    simp only [List.cons.injEq, _root_.and_true] at hlist
    obtain ⟨rfl, rfl⟩ := hlist
    imod repCopy_update $$ Hready Hupd with ⟨%rfl, Hready, Hcur⟩
    imodintro
    isplitl [Hready]
    · iright; iexact Hready
    · iright; iexists (db.insert t1 t2); iexact Hcur

@[rocq_alias cryptis.examples.store.load_call_pred]
abbrev loadCallPred (skI skR : Key .sign) (_si : SessInfo) (t1 : Term) : IProp GF :=
  iprop(∃ (t2 : Term) (db : DBMap),
    ⌜db[t1]? = some t2⌝ ∗
    repUpdate skI skR dbN (∅ : DBMap) db db)

@[rocq_alias cryptis.examples.store.load_resp_pred]
abbrev loadRespPred (skI skR : Key .sign) (_si : SessInfo) (t1 t2 : Term) : IProp GF :=
  iprop(∃ db : DBMap, ⌜db[t1]? = some t2⌝ ∗ repSync skI skR dbN (∅ : DBMap) db)

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.load_call]
theorem load_call (t1 t2 : Term) (skI skR : Key .sign) (cs : GenConn.State) :
    let P : IProp GF := GenConn.compromised cs.si
    dbConnected' skI skR cs -∗
    dbMapsto skI skR t1 t2 ==∗
    (P ∨ loadCallPred skI skR cs.si t1) ∗
    dbMapsto skI skR t1 t2 ∗
    ∀ t2' : Term, P ∨ loadRespPred skI skR cs.si t1 t2' -∗
      (P ∨ ⌜t2' = t2⌝) ∗
      dbConnected' skI skR cs := by
  intro P
  iintro ⟨%db, Hready, Hstate⟩ Hmapsto
  icases DB.dbState_mapsto skI skR dbN db t1 t2 $$ Hstate Hmapsto with %hdb
  icases Hready with (#Hfail | ⟨Hmain, Hcur⟩)
  · imodintro
    iframe Hmapsto
    isplitr
    · ileft; iexact Hfail
    · iintro %t2' -
      isplitr
      · ileft; iexact Hfail
      · iexists db
        iframe Hstate
        ileft; iexact Hfail
  · imod repMain_update db $$ Hmain Hcur with ⟨Hmain, Hupd⟩
    imodintro
    iframe Hmapsto
    isplitl [Hupd]
    · iright
      iexists t2, db
      iframe Hupd
      ipureintro; exact hdb
    · iintro %t2' (#Hfail | ⟨%db', %hdb', Hcur⟩)
      · isplitr
        · ileft; iexact Hfail
        · iexists db
          iframe Hstate
          ileft; iexact Hfail
      · icases repMain_sync $$ Hmain Hcur with %rfl
        rw [hdb'] at hdb
        injection hdb with heq
        isplitr
        · iright; ipureintro; exact heq
        · iexists db
          iframe Hstate
          iright
          unfold dbClientReady dbMain dbSync
          iframe Hmain Hcur

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.load_resp]
theorem load_resp (skI skR : Key .sign) (cs : GenConn.State) (db : DBMap) (t1 : Term) :
    let P : IProp GF := GenConn.compromised cs.si
    let t2 : Term := db[t1]?.getD (int 0)
    (P ∨ dbCopy skI skR db) -∗
    (P ∨ loadCallPred skI skR cs.si t1) ==∗
    (P ∨ dbCopy skI skR db) ∗
    (P ∨ loadRespPred skI skR cs.si t1 t2) := by
  intro P t2
  iintro (#Hfail | Hready) (#Hfail' | Hcall)
  · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
  · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
  · imodintro; isplitr; ileft; iexact Hfail'; ileft; iexact Hfail'
  · icases Hcall with ⟨%t2', %db', %hdb, Hupd⟩
    imod repCopy_update $$ Hready Hupd with ⟨%rfl, Hready, Hcur⟩
    imodintro
    isplitl [Hready]
    · iright; iexact Hready
    · iright
      iexists db
      iframe Hcur
      ipureintro
      simp only [t2, hdb, Option.getD_some]

@[rocq_alias cryptis.examples.store.store_ctx]
abbrev storeCtx : IProp GF :=
  iprop(RPC.rpcPred (dbN.@"store") storeCallPred storeRespPred ∗
    RPC.rpcPred (dbN.@"load") loadCallPred loadRespPred ∗
    RPC.rpcPred (dbN.@"create") createCallPred createRespPred ∗
    RPC.ctx)

omit [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_ctx_alloc]
theorem storeCtx_alloc {E : CoPset} (h : ↑dbN ⊆ E) :
    RPC.rpcToken (GF := GF) E -∗
    RPC.ctx ==∗
    storeCtx ∗ RPC.rpcToken (E \ ↑dbN) := by
  iintro Htok #Hrpc
  icases (RPC.rpcToken_difference h).mp $$ Htok with ⟨Htok, Hrest⟩
  imod RPC.rpcPred_set (dbN.@"store") storeCallPred storeRespPred (by solve_ndisj)
    $$ Htok with ⟨#Hstore, Htok⟩
  imod RPC.rpcPred_set (dbN.@"load") loadCallPred loadRespPred (by solve_ndisj)
    $$ Htok with ⟨#Hload, Htok⟩
  imod RPC.rpcPred_set (dbN.@"create") createCallPred createRespPred (by solve_ndisj)
    $$ Htok with ⟨#Hcreate, -⟩
  imodintro
  unfold storeCtx
  iframe Hstore Hload Hcreate Hrpc Hrest

omit [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_ctx_store]
theorem storeCtx_store :
    storeCtx (GF := GF) -∗ RPC.rpcPred (dbN.@"store") storeCallPred storeRespPred := by
  iintro ⟨H, -⟩; iexact H

omit [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_ctx_load]
theorem storeCtx_load :
    storeCtx (GF := GF) -∗ RPC.rpcPred (dbN.@"load") loadCallPred loadRespPred := by
  iintro ⟨-, H, -⟩; iexact H

omit [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_ctx_create]
theorem storeCtx_create :
    storeCtx (GF := GF) -∗ RPC.rpcPred (dbN.@"create") createCallPred createRespPred := by
  iintro ⟨-, -, H, -⟩; iexact H

omit [TicketLock.TicketLockG GF] in
@[rocq_alias cryptis.examples.store.store_ctx_rpc_ctx]
theorem storeCtx_rpcCtx :
    storeCtx (GF := GF) -∗ RPC.ctx := by
  iintro ⟨-, -, -, H⟩; iexact H

end Defs

end CryptisExamples.Store
