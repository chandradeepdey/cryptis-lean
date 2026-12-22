module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Server.handleCreate`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_server_handle_create]
theorem wp_server_handleCreate (skI skR : Key .sign) (cs : GenConn.State) (vdb : Val) :
    {{ cryptisCtx ∗ storeCtx }}
      hl(&RPC.handle &(encode (ofNamespace (dbN.@"create"))) (&Server.handleCreate &vdb))
    {{ (h : RPC.Handler), RET encode h; serverHandler skI skR cs vdb h }} := by
  iintro %Φ ⟨#Hctx, #HstoreCtx⟩ Hpost
  ihave #Hcreate := storeCtx_create $$ HstoreCtx
  ihave #HrpcCtx := storeCtx_rpcCtx $$ HstoreCtx
  wp_bind (&Server.handleCreate &vdb)
  wp_rec
  wp_pures
  wp_apply RPC.wp_handle (serverDBConnected' skI skR cs vdb) (dbN.@"create")
    createCallPred createRespPred skI skR cs _ $$ [] with %h #Hh
  · iframe Hcreate HrpcCtx
    iintro !> %t %Ψ !> ⟨#Hpt, Hinvt, ⟨%db, #Hpdb, Hdb, Hready⟩⟩ Hpost'
    wp_pures
    wp_list_of_term t
    on_goal 2 =>
      wp_pures
      imodintro
      iapply Hpost' $$ %none
      isplit; · itrivial
      iexists db; iframe Hpdb Hdb Hready
    wp_pures
    wp_list_match t1 t2
    on_goal 2 =>
      iapply Hpost' $$ %none
      isplit; · itrivial
      iexists db; iframe Hpdb Hdb Hready
    wp_pures
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton] at *
    icases Hpt with ⟨#Hp1, #Hp2⟩
    wp_apply AList.Impure.wp_find ⊤ vdb (encodeMap db) t1 $$ Hdb with Hdb
    rw [encodeMap_getElem?]
    cases hdb : db[t1]? with
    | some t2' =>
      simp only [Option.map_some, encode_some]
      wp_expr_simp; wp_pures
      imodintro
      iapply Hpost' $$ %none
      isplit; · itrivial
      iexists db; iframe Hpdb Hdb Hready
    | none =>
      simp only [Option.map_none, encode_none]
      wp_expr_simp; wp_pures
      imod create_resp skI skR cs db t1 t2 $$ Hready Hinvt with ⟨Hready, Hinvt⟩
      wp_apply AList.Impure.wp_insert ⊤ vdb (encodeMap db) t1 (encode t2) $$ Hdb with Hdb
      rw [← encodeMap_insert]
      wp_pures
      wp_apply HL.wp_tint
      wp_pures
      imodintro
      iapply Hpost' $$ %(some (int 0))
      isplitl [Hinvt]
      · isplit
        · iapply (isPublic_int 0).mpr; itrivial
        · iexact Hinvt
      · iexists (db.insert t1 t2)
        iframe Hdb Hready
        iapply publicDB_insert db t1 t2 $$ Hp1 Hp2 Hpdb
  iapply Hpost $$ %h Hh

end Verif

end CryptisExamples.Store
