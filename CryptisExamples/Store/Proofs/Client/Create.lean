module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Client.create`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_client_create]
theorem wp_client_create (skI skR : Key .sign) (cs : GenConn.State) (t1 t2 : Term) :
    {{ cryptisCtx ∗ storeCtx ∗ isPublic t1 ∗ isPublic t2 ∗
        dbConnected skI skR cs ∗ dbFreeAt skI skR {t1} }}
      hl(&Client.create &(encode cs) &(encode t1) &(encode t2))
    {{ RET hl_val(#()); dbConnected skI skR cs ∗ dbMapsto skI skR t1 t2 }} := by
  iintro %Φ ⟨#Hctx, ⟨-, -, #Hcreate, #HrpcCtx⟩, #Hp1, #Hp2, ⟨Hconn, Hdb⟩, Hfree⟩ Hpost
  imod create_call t1 t2 skI skR cs $$ Hdb Hfree with ⟨Hcall, Hmapsto, Hwait⟩
  wp_rec
  wp_pures
  wp_list
  wp_term_of_list
  wp_apply RPC.wp_call (dbN.@"create") createCallPred createRespPred skI skR cs
    (Spec.ofList [t1, t2]) $$ [Hconn Hcall] with %ts ⟨Hconn, Hcreated, -⟩
  · iframe Hctx HrpcCtx Hcreate Hconn Hcall
    simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
    iframe Hp1 Hp2
  wp_pures
  imodintro
  iapply Hpost
  unfold dbConnected
  iframe Hconn Hmapsto
  iapply Hwait $$ %ts Hcreated

end Verif

end CryptisExamples.Store
