module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Server.handleLoad`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.BI.BigSepM Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_server_handle_load]
theorem wp_server_handleLoad (skI skR : Key .sign) (cs : GenConn.State) (vdb : Val) :
    {{ cryptisCtx ∗ storeCtx }}
      hl(&RPC.handle &(encode (ofNamespace (dbN.@"load"))) (&Server.handleLoad &vdb))
    {{ (h : RPC.Handler), RET encode h; serverHandler skI skR cs vdb h }} := by
  iintro %Φ ⟨#Hctx, #HstoreCtx⟩ Hpost
  ihave #Hload := storeCtx_load $$ HstoreCtx
  ihave #HrpcCtx := storeCtx_rpcCtx $$ HstoreCtx
  wp_bind (&Server.handleLoad &vdb)
  wp_rec
  wp_pures
  wp_apply RPC.wp_handle (serverDBConnected' skI skR cs vdb) (dbN.@"load")
    loadCallPred loadRespPred skI skR cs _ $$ [] with %h #Hh
  · iframe Hload HrpcCtx
    iintro !> %t1 %Ψ !> ⟨#Hpt1, Hinvt1, ⟨%db, #Hpdb, Hdb, Hready⟩⟩ Hpost'
    wp_pures
    wp_apply AList.Impure.wp_find ⊤ vdb (encodeMap db) t1 $$ Hdb with Hdb
    rw [encodeMap_getElem?]
    cases hdb : db[t1]? with
    | none =>
      simp only [Option.map_none, encode_none]
      wp_expr_simp; wp_pures
      imodintro
      iapply Hpost' $$ %none
      isplit; · itrivial
      iexists db; iframe Hpdb Hdb Hready
    | some t2' =>
      simp only [Option.map_some, encode_some, encode_val]
      wp_expr_simp; wp_pures
      imod load_resp skI skR cs db t1 $$ Hready Hinvt1 with ⟨Hready, Hinvt1⟩
      imodintro
      iapply Hpost' $$ %(some t2')
      isplitl [Hinvt1]
      · isplit
        · icases bigSepM_forall.mp $$ Hpdb %t1 %t2' %hdb with ⟨-, #Hp2'⟩
          iexact Hp2'
        · rw [← show db[t1]?.getD (int 0) = t2' by simp [hdb]]
          iexact Hinvt1
      · iexists db; iframe Hpdb Hdb Hready
  iapply Hpost $$ %h Hh

end Verif

end CryptisExamples.Store
