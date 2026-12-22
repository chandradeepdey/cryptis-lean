module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Client.connect`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_client_connect]
theorem wp_client_connect (c : Val) (skI skR : Key .sign) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ storeCtx ∗ minted skI ∗ minted skR ∗
        dbDisconnected skI skR }}
      hl(&Client.connect &c &(encode skI) &(encode (Spec.pkey skR)))
    {{ (cs : GenConn.State), RET encode cs; dbConnected skI skR cs }} := by
  iintro %Φ ⟨#Hc, #Hctx, #HstoreCtx, #HmI, #HmR, ⟨%db, Hready, Hstate⟩⟩ Hpost
  ihave #HrpcCtx := storeCtx_rpcCtx $$ HstoreCtx
  wp_rec
  wp_pures
  wp_apply RPC.wp_connect (dbClientReady skI skR db) c skI skR
    $$ [$Hc $Hctx $HrpcCtx $HmI $HmR $Hready] with %cs ⟨Hconn, Hready⟩
  iapply Hpost $$ %cs
  unfold dbConnected
  iframe Hconn
  iexists db
  iframe Hready Hstate

end Verif

end CryptisExamples.Store
