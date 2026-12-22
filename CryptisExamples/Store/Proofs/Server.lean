module

public import CryptisExamples.Store.Proofs.Base
public import CryptisExamples.Store.Proofs.Server.Load
public import CryptisExamples.Store.Proofs.Server.Store
public import CryptisExamples.Store.Proofs.Server.Create

/-! Specifications for `Store.Server` (`start`, `connHandler`, `findClient`, and `listen`). -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.BI.BigSepM Iris.Std Iris.HeapLang Iris.ProofMode Term
  CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF] [TicketLock.TicketLockG GF]
local bi (IProp GF)

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPC.RPCGS GF] in
@[rocq_alias cryptis.examples.store.wp_server_start]
theorem wp_server_start (c : Val) (skR : Key .sign) {E : CoPset}
    (h : ↑(dbN.@"server") ⊆ E) :
    {{ Cryptis.channel c ∗ minted skR ∗ termToken skR E }}
      hl(&Server.start &(encode skR))
    {{ (ss : ServerState), RET encode ss; server ss }} := by
  iintro %Φ ⟨#Hc, #HmR, Htok⟩ Hpost
  wp_rec
  wp_pures
  wp_apply AList.Impure.wp_empty ⊤ $$ [//] with %accounts Haccounts
  wp_pures
  imodintro
  rw [← show encode (⟨skR, accounts⟩ : ServerState) = hl_val((&(encode skR), &accounts)) from rfl]
  iapply Hpost $$ %⟨skR, accounts⟩
  iexists (∅ : Cryptis.TermMap ServerClientState), E
  rw [encodeMap_empty]
  iframe HmR Haccounts Htok
  isplit
  · ipureintro; intro skI _; exact nclose_subseteq' _ h
  · iapply bigSepM_empty.mpr; iempintro

@[rocq_alias cryptis.examples.store.wp_server_conn_handler]
theorem wp_server_connHandler (skI skR : Key .sign) (cs : GenConn.State)
    (vdb vlock : Val) (γlock : GName) :
    {{ TicketLock.isLock γlock vlock (serverDBDisconnected skI skR vdb) ∗
        cryptisCtx ∗ storeCtx ∗
        serverDBConnected skI skR cs vdb ∗
        TicketLock.locked γlock }}
      hl(&Server.connHandler &(encode cs) &vdb &vlock)
    {{ RET hl_val(#()); True }} := by
  iintro %Φ ⟨#Hlock, #Hctx, #HstoreCtx, ⟨Hconn, Hdb⟩, Hlocked⟩ Hpost
  icases RPC.serverConnected_keyE skI skR cs $$ Hconn with ⟨%heI, %heR⟩
  ihave #HrpcCtx := storeCtx_rpcCtx $$ HstoreCtx
  wp_rec
  wp_pures
  wp_apply wp_server_handleCreate skI skR cs vdb $$ [$Hctx $HstoreCtx] with %h1 #Hh1
  wp_list
  wp_apply wp_server_handleLoad skI skR cs vdb $$ [$Hctx $HstoreCtx] with %h2 #Hh2
  wp_list
  wp_apply wp_server_handleStore skI skR cs vdb $$ [$Hctx $HstoreCtx] with %h3 #Hh3
  wp_list
  wp_apply RPC.wp_server (serverDBConnected' skI skR cs vdb) skI skR cs [h3, h2, h1]
    $$ [Hconn Hdb] with ⟨#Hdis, ⟨%db, #Hpdb, Hvdb, Hready⟩⟩
  · iframe HrpcCtx Hconn Hdb
    simp only [BigSepL.bigSepL_cons.to_eq, BigSepL.bigSepL_nil.to_eq]
    iframe Hh3 Hh2 Hh1
  wp_pures
  wp_apply TicketLock.release_spec γlock vlock (serverDBDisconnected skI skR vdb)
    $$ [Hlocked Hvdb Hready] with -
  · iframe Hlock Hlocked
    iexists db
    iframe Hpdb Hvdb
    icases Hready with (⟨#Hfail, -⟩ | Hcopy)
    · ileft; rw [heI, heR]; iexact Hfail
    · iright; iexact Hcopy
  iapply Hpost $$ [//]

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPC.RPCGS GF] in
@[rocq_alias cryptis.examples.store.wp_server_find_client]
theorem wp_server_findClient (ss : ServerState) (skI : Key .sign) :
    {{ cryptisCtx ∗ server ss }}
      hl(&Server.findClient &(encode ss) &(encode (Spec.pkey skI)))
    {{ (vdb : Val) (γlock : GName) (vlock : Val), RET hl_val((&vdb, &vlock));
      server ss ∗
      TicketLock.isLock γlock vlock (serverDBDisconnected skI ss.key vdb) }} := by
  iintro %Φ ⟨#Hctx, ⟨%accounts, %E, #HmR, Haccounts, Htok, %hEP, #Hlocks⟩⟩ Hpost
  wp_rec
  rw [show encode ss = hl_val((&(encode ss.key), &ss.clients)) from rfl]
  wp_pures
  wp_apply AList.Impure.wp_find ⊤ ss.clients (encodeMap accounts) (Spec.pkey skI)
    $$ Haccounts with Haccounts
  rw [encodeMap_getElem?]
  cases hacc : accounts[Spec.pkey skI]? with
  | some scs =>
    simp only [Option.map_some, encode_some, encode_val]
    wp_expr_simp; wp_pures
    icases bigSepM_forall.mp $$ Hlocks %(Spec.pkey skI) %scs %hacc with ⟨%skI', %he, #Hlock⟩
    have hsk : skI = skI' := Key.pkey_injective he
    subst hsk
    imodintro
    rw [show encode scs = hl_val((&scs.db, &scs.lock)) from rfl]
    iapply Hpost $$ %scs.db %scs.name %scs.lock
    iframe Hlock
    iexists accounts, E
    iframe HmR Haccounts Htok Hlocks
    ipureintro; exact hEP
  | none =>
    simp only [Option.map_none, encode_none]
    wp_expr_simp; wp_pures
    have hsub : ↑((dbN.@"server").@(skI : Term)) ⊆ E := hEP skI hacc
    icases (termToken_difference hsub).mp $$ Htok with ⟨HtokI, HtokRest⟩
    wp_apply AList.Impure.wp_empty ⊤ $$ [//] with %vdb Hvdb
    wp_pures
    imod serverDB_alloc skI ss.key vdb LawfulSet.subset_refl $$ HtokI Hvdb with ⟨-, Hdis⟩
    wp_apply TicketLock.newlock_spec $$ [//] with %vlock %γlock HmkLock
    imod HmkLock $$ %(serverDBDisconnected skI ss.key vdb) %⊤ Hdis with #Hlock
    wp_pures
    let scs : ServerClientState := ⟨vdb, γlock, vlock⟩
    rw [← show encode scs = hl_val((&vdb, &vlock)) from rfl]
    wp_apply AList.Impure.wp_insert ⊤ ss.clients (encodeMap accounts) (Spec.pkey skI) (encode scs)
      $$ Haccounts with Haccounts
    rw [← encodeMap_insert]
    wp_pures
    imodintro
    iapply Hpost $$ %vdb %γlock %vlock
    iframe Hlock
    iexists (accounts.insert (Spec.pkey skI) scs), (E \ ↑((dbN.@"server").@(skI : Term)))
    iframe HmR Haccounts HtokRest
    isplit
    · ipureintro
      intro skI' hnone'
      have hne : skI' ≠ skI := by
        intro heq
        subst heq
        simp only [Std.ExtTreeMap.getElem?_insert_self] at hnone'
        cases hnone'
      have hnone : accounts[Spec.pkey skI']? = none := by
        have hnepk : Spec.pkey skI ≠ Spec.pkey skI' := fun hp =>
          hne (Key.pkey_injective hp).symm
        simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, hnepk,
          ↓reduceIte] at hnone'
        exact hnone'
      have hsub' := hEP skI' hnone
      have hdisj : (dbN.@"server").@(skI' : Term) ## (dbN.@"server").@(skI : Term) := by
        apply ndot_ne_disjoint
        intro heq
        exact hne (Key.pkey_injective (congrArg Spec.pkey heq))
      exact nclose_subset_diff hsub' hdisj
    · iapply bigSepM_forall.mpr
      iintro %pkI' %scs' %hlook
      change (accounts.insert (Spec.pkey skI) scs)[pkI']? = some scs' at hlook
      by_cases hpk : Spec.pkey skI = pkI'
      · subst hpk
        simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hlook
        subst hlook
        iexists skI
        iframe Hlock
        ipureintro; rfl
      · simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, hpk,
          ↓reduceIte] at hlook
        iapply bigSepM_forall.mp $$ Hlocks %pkI' %scs' %hlook

@[rocq_alias cryptis.examples.store.wp_server_listen]
theorem wp_server_listen (c : Val) (ss : ServerState) :
    {{ cryptisCtx ∗ Cryptis.channel c ∗ storeCtx ∗ server ss }}
      hl(&Server.listen &c &(encode ss))
    {{ RET hl_val(#()); server ss }} := by
  iintro %Φ ⟨#Hctx, #Hc, #HstoreCtx, Hserver⟩ Hpost
  wp_rec
  rw [show encode ss = hl_val((&(encode ss.key), &ss.clients)) from rfl]
  wp_pures
  ihave #HrpcCtx := storeCtx_rpcCtx $$ HstoreCtx
  wp_apply RPC.wp_listen c $$ [$Hc $Hctx] with %ga %skA ⟨#Hpga, #HmA⟩
  wp_pures
  rw [← show encode ss = hl_val((&(encode ss.key), &ss.clients)) from rfl]
  wp_apply wp_server_findClient ss skA $$ [$Hctx $Hserver] with %vdb %γlock %vlock ⟨Hserver, #Hlock⟩
  wp_pures
  wp_apply TicketLock.acquire_spec γlock vlock (serverDBDisconnected skA ss.key vdb)
    $$ Hlock with ⟨Hlocked, ⟨%db, #Hpdb, Hvdb, Hready⟩⟩
  ihave ⟨Hserver, #HmR⟩ : iprop(server ss ∗ minted ss.key) $$ [Hserver]
  · icases Hserver with ⟨%accounts, %E, #HmR, Haccounts, Htok, %hEP, #Hlocks⟩
    iframe HmR
    iexists accounts, E
    iframe HmR Haccounts Htok Hlocks
    ipureintro; exact hEP
  wp_pures
  wp_apply RPC.wp_confirm (dbCopy skA ss.key db) c skA ss.key ga
    $$ [$Hc $Hctx $HrpcCtx $Hpga $HmA $HmR $Hready] with %cs ⟨Hconn, Hready⟩
  wp_pures
  wp_apply wp_fork $$ [Hpost Hserver]
  · iapply Hpost $$ Hserver
  · wp_apply wp_server_connHandler skA ss.key cs vdb vlock γlock $$ [Hconn Hvdb Hlocked Hready]
      with -
    · unfold serverDBConnected
      iframe Hlock Hctx HstoreCtx Hconn Hlocked
      iexists db
      iframe Hpdb Hvdb Hready
    itrivial

end Verif

end CryptisExamples.Store
