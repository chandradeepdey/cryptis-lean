module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Client.store`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_client_store]
theorem wp_client_store (skI skR : Key .sign) (cs : GenConn.State) (t1 t2 t2' : Term) :
    {{ cryptisCtx ∗ storeCtx ∗ isPublic t1 ∗ isPublic t2' ∗
        dbConnected skI skR cs ∗ dbMapsto skI skR t1 t2 }}
      hl(&Client.store &(encode cs) &(encode t1) &(encode t2'))
    {{ RET hl_val(#()); dbConnected skI skR cs ∗ dbMapsto skI skR t1 t2' }} := by
  iintro %Φ ⟨#Hctx, #HstoreCtx, #Hp1, #Hp2', ⟨Hconn, Hdb⟩, Hmapsto⟩ Hpost
  imod store_call t2' skI skR cs t1 t2 $$ Hdb Hmapsto with ⟨HstoreCall, Hmapsto, Hwait⟩
  wp_rec
  wp_pures
  wp_list
  wp_term_of_list
  ihave #Hstore := storeCtx_store $$ HstoreCtx
  ihave #HrpcCtx := storeCtx_rpcCtx $$ HstoreCtx
  wp_apply RPC.wp_call (dbN.@"store") storeCallPred storeRespPred skI skR cs
    (Spec.ofList [t1, t2']) $$ [Hconn HstoreCall] with %ts' ⟨Hconn, Hstored, -⟩
  · iframe Hctx HrpcCtx Hstore Hconn HstoreCall
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iframe Hp1 Hp2'
  wp_pures
  imodintro
  iapply Hpost
  unfold dbConnected
  iframe Hconn Hmapsto
  iapply Hwait $$ %ts' Hstored

end Verif

end CryptisExamples.Store
