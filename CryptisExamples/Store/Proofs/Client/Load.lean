module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Client.load`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_client_load]
theorem wp_client_load (skI skR : Key .sign) (cs : GenConn.State) (t1 t2 : Term) :
    {{ cryptisCtx ∗ storeCtx ∗ isPublic t1 ∗
        dbConnected skI skR cs ∗ dbMapsto skI skR t1 t2 }}
      hl(&Client.load &(encode cs) &(encode t1))
    {{ (t2' : Term), RET encode t2';
      dbConnected skI skR cs ∗
      dbMapsto skI skR t1 t2 ∗
      isPublic t2' ∗
      (GenConn.compromised cs.si ∨ ⌜t2' = t2⌝) }} := by
  iintro %Φ ⟨#Hctx, ⟨-, #Hload, -, #HrpcCtx⟩, #Hp1, ⟨Hconn, Hdb⟩, Hmapsto⟩ Hpost
  imod load_call t1 t2 skI skR cs $$ Hdb Hmapsto with ⟨HloadCall, Hmapsto, Hwait⟩
  wp_rec
  wp_pures
  wp_apply RPC.wp_call (dbN.@"load") loadCallPred loadRespPred skI skR cs t1
    $$ [$Hctx $HrpcCtx $Hp1 $Hload $Hconn $HloadCall] with %t2' ⟨Hconn, Hinvt, #Hpt'⟩
  icases Hwait $$ %t2' Hinvt with ⟨Hres, Hdb⟩
  iapply Hpost $$ %t2'
  unfold dbConnected
  iframe Hconn Hdb Hmapsto Hpt' Hres

end Verif

end CryptisExamples.Store
