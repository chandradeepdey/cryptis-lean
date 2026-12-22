module

public import CryptisExamples.Store.Proofs.Base

/-! Specification for `Store.Client.close`. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Verif

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.wp_client_close]
theorem wp_client_close (skI skR : Key .sign) (cs : GenConn.State) :
    {{ cryptisCtx ∗ storeCtx ∗ dbConnected skI skR cs }}
      hl(&Client.close &(encode cs))
    {{ RET hl_val(#()); dbDisconnected skI skR ∗ isPublic cs.si.key }} := by
  iintro %Φ ⟨#Hctx, ⟨-, -, -, #HrpcCtx⟩, ⟨Hconn, ⟨%db, Hready, Hstate⟩⟩⟩ Hpost
  ihave ⟨Hconn, >Hready⟩ : iprop(RPC.clientConnected skI skR cs ∗
      ◇ (GenConn.failure skI skR ∨ dbClientReady skI skR db)) $$ [Hconn Hready]
  · icases Hready with (#Hcomp | Hready)
    · ihave #Hpk := GenConn.compromised_isPublic $$ Hcomp
      ihave #Hfail := RPC.clientConnected_failure skI skR cs $$ Hconn Hpk
      iframe Hconn
      imod Hfail with #Hfail
      imodintro
      ileft; iexact Hfail
    · iframe Hconn
      imodintro
      iright; iexact Hready
  wp_rec
  wp_pures
  wp_apply RPC.wp_close skI skR cs $$ [$Hctx $HrpcCtx $Hconn] with #Hpk
  iapply Hpost
  iframe Hpk
  iexists db
  iframe Hready Hstate

end Verif

end CryptisExamples.Store
