module

public import Iris.Algebra.Lib.DFracAgree
public import CryptisExamples.Conn.Proofs
public import CryptisExamples.RPC.Impl

/-! Ghost state and invariants for the RPC layer (`RPC`).

Each RPC endpoint `N` registers a request predicate `φ` and a response predicate `ψ` via
`rpcPred N φ ψ`. A per-connection `DFracAgree` ghost token `respPredToken` ties each response
back to the namespace and argument of the outstanding call. -/

@[expose] public section

local stepindex Nat

namespace CryptisExamples.RPC

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH DFracAgree

/-- `DFracAgree` functor storing the `(Namespace, Term)` of the in-flight RPC call. -/
abbrev LastCallRF : COFE.OFunctorPre := constOF (DFracAgreeR (DiscreteO (Namespace × Term)))

/-- Pre-ghost state for `RPC`. -/
@[rocq_alias cryptis.examples.rpc.rpcGpreS]
class RPCGpreS (GF : BundledGFunctors) where
  metaGS : MetaGS GF
  callPred : SavedPredG GF (Key .sign × Key .sign × SessInfo × Term)
  respPred : SavedPredG GF (Key .sign × Key .sign × SessInfo × Term × Term)
  lastCall : ElemG GF LastCallRF

/-- Ghost state for `RPC`, with ghost names for the call and response predicate maps. -/
@[rocq_alias cryptis.examples.rpc.rpcGS]
class RPCGS (GF : BundledGFunctors) extends RPCGpreS GF where
  callName : GName
  respName : GName

attribute [rocq_alias cryptis.examples.rpc.RpcGPreS] RPCGpreS.mk
attribute [rocq_alias cryptis.examples.rpc.rpcGpreS_meta] RPCGpreS.metaGS
attribute [rocq_alias cryptis.examples.rpc.rpcGpreS_call_pred] RPCGpreS.callPred
attribute [rocq_alias cryptis.examples.rpc.rpcGpreS_resp_pred] RPCGpreS.respPred
attribute [rocq_alias cryptis.examples.rpc.rpcGpreS_last_call] RPCGpreS.lastCall
attribute [rocq_alias cryptis.examples.rpc.RpcGS] RPCGS.mk
attribute [rocq_alias cryptis.examples.rpc.rpc_inG] RPCGS.toRPCGpreS
attribute [rocq_alias cryptis.examples.rpc.rpc_call_name] RPCGS.callName
attribute [rocq_alias cryptis.examples.rpc.rpc_resp_name] RPCGS.respName

#rocq_ignore cryptis.examples.rpc.«rpcΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.rpc.subG_rpcGpreS
  "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance]
  RPCGpreS.metaGS RPCGpreS.callPred RPCGpreS.respPred RPCGpreS.lastCall

section Defs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPCGS GF]
local bi (IProp GF)

/-- Half-owned `DFracAgree` token recording the active RPC call `(N, t)` on session `si`. -/
@[rocq_alias cryptis.examples.rpc.resp_pred_token]
noncomputable def respPredToken (si : SessInfo) (N : Namespace) (t : Term) : IProp GF :=
  termOwn (F := LastCallRF) si.initShare (rpcN.@"resp_saved_pred")
    (DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (N, t)))

omit [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.resp_pred_token_alloc]
theorem respPredToken_alloc (si : SessInfo) {E : CoPset} (h : ↑(rpcN.@"resp_saved_pred") ⊆ E) :
    termToken (GF := GF) si.initShare E ==∗
    respPredToken si rpcN (int 0) ∗
    respPredToken si rpcN (int 0) ∗
    termToken si.initShare (E \ ↑(rpcN.@"resp_saved_pred")) := by
  iintro Htok
  imod termOwn_alloc (F := LastCallRF)
    (DFracAgree.mk (DFrac.own 1) (DiscreteO.mk (rpcN, int 0))) h
    (DFracAgree.mk_valid.mpr DFrac.valid_own_one) $$ Htok with ⟨Hown, Htok⟩
  have hsplit : DFracAgree.mk (DFrac.own 1) (DiscreteO.mk (rpcN, int 0)) =
      DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (rpcN, int 0)) •
      DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (rpcN, int 0)) := by
    rw [← DFracAgree.mk_op]
    congr 1
    change DFrac.own 1 = DFrac.own (Qp.half 1 + Qp.half 1)
    rw [Qp.half_add_half]
  rw [hsplit]
  icases (termOwn_op (F := LastCallRF)).mp $$ Hown with ⟨H1, H2⟩
  imodintro
  unfold respPredToken
  iframe H1 H2 Htok

omit [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.resp_pred_token_agree]
theorem respPredToken_agree (si : SessInfo) (N₁ N₂ : Namespace) (t₁ t₂ : Term) :
    respPredToken (GF := GF) si N₁ t₁ -∗
    respPredToken si N₂ t₂ -∗
    ⌜N₁ = N₂ ∧ t₁ = t₂⌝ := by
  unfold respPredToken
  iintro H1 H2
  ihave #Hv := termOwn_valid_2 (F := LastCallRF) $$ H1 H2
  icases Hv with %hv
  ipureintro
  have heq := (DFracAgree.op_valid.mp hv).2
  have hp := DiscreteO.mk.inj heq
  exact Prod.mk.inj hp

omit [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.resp_pred_token_update]
theorem respPredToken_update (si : SessInfo) (N : Namespace) (t : Term)
    (N₁ N₂ : Namespace) (t₁ t₂ : Term) :
    respPredToken (GF := GF) si N₁ t₁ -∗
    respPredToken si N₂ t₂ ==∗
    respPredToken si N t ∗ respPredToken si N t := by
  unfold respPredToken
  iintro H1 H2
  have hupd : DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (N₁, t₁)) •
      DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (N₂, t₂)) ~~>
      DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (N, t)) •
      DFracAgree.mk (DFrac.own (Qp.half 1)) (DiscreteO.mk (N, t)) := by
    refine DFracAgree.update₂ ?_ (a' := DiscreteO.mk (N, t))
    change DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1
    rw [Qp.half_add_half]
  imod termOwn_update_2 (F := LastCallRF) hupd $$ H1 H2 with H
  icases (termOwn_op (F := LastCallRF)).mp $$ H with ⟨H1, H2⟩
  imodintro
  iframe H1 H2

/-- Token granting the right to register RPC predicates on namespaces in `E`. -/
@[rocq_alias cryptis.examples.rpc.rpc_token]
def rpcToken (E : CoPset) : IProp GF :=
  iprop(gmetaToken (RPCGS.callName GF) E ∗ gmetaToken (RPCGS.respName GF) E)

/-- Registration of RPC endpoint `N` with request predicate `φ` and response predicate `ψ`. -/
@[rocq_alias cryptis.examples.rpc.rpc_pred]
def rpcPred (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF) : IProp GF :=
  iprop(nown (RPCGS.callName GF) N
      (savedPred .discard fun p : Key .sign × Key .sign × SessInfo × Term =>
        φ p.1 p.2.1 p.2.2.1 p.2.2.2) ∗
    nown (RPCGS.respName GF) N
      (savedPred .discard fun p : Key .sign × Key .sign × SessInfo × Term × Term =>
        ψ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))

instance rpcPred_persistent (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF) :
    Persistent (rpcPred (GF := GF) N φ ψ) := by
  unfold rpcPred; infer_instance

omit [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.rpc_pred_set]
theorem rpcPred_set (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF)
    {E : CoPset} (h : ↑N ⊆ E) :
    rpcToken (GF := GF) E ==∗ rpcPred N φ ψ ∗ rpcToken (E \ ↑N) := by
  unfold rpcToken rpcPred
  iintro ⟨Hcall, Hresp⟩
  imod nown_alloc (savedPred .discard fun p : Key .sign × Key .sign × SessInfo × Term =>
      φ p.1 p.2.1 p.2.2.1 p.2.2.2) h (savedPred_valid.mpr DFrac.valid_discard) $$ Hcall
    with ⟨Hφ, Hcall⟩
  imod nown_alloc (savedPred .discard fun p : Key .sign × Key .sign × SessInfo × Term × Term =>
      ψ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) h (savedPred_valid.mpr DFrac.valid_discard) $$ Hresp
    with ⟨Hψ, Hresp⟩
  imodintro
  iframe Hφ Hψ Hcall Hresp

omit [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.rpc_token_difference]
theorem rpcToken_difference {E1 E2 : CoPset} (h : E1 ⊆ E2) :
    rpcToken (GF := GF) E2 ⊣⊢ rpcToken E1 ∗ rpcToken (E2 \ E1) := by
  unfold rpcToken
  rw [(gmetaToken_difference (γ := RPCGS.callName GF) h).to_eq,
      (gmetaToken_difference (γ := RPCGS.respName GF) h).to_eq]
  constructor
  · iintro ⟨⟨H1, H2⟩, ⟨H3, H4⟩⟩; iframe H1 H2 H3 H4
  · iintro ⟨⟨H1, H3⟩, ⟨H2, H4⟩⟩; iframe H1 H2 H3 H4

omit [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.rpc_token_drop]
theorem rpcToken_drop {E1 E2 : CoPset} (h : E1 ⊆ E2) :
    rpcToken (GF := GF) E2 -∗ rpcToken E1 := by
  unfold rpcToken
  iintro ⟨H1, H2⟩
  isplitl [H1]
  · iapply gmetaToken_drop h $$ H1
  · iapply gmetaToken_drop h $$ H2

omit [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF] [GenConn.ConnGS GF] in
@[rocq_alias cryptis.examples.rpc.rpc_pred_agree]
theorem rpcPred_agree (N : Namespace)
    (φ₁ φ₂ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ₁ ψ₂ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF) :
    rpcPred (GF := GF) N φ₁ ψ₁ -∗
    rpcPred N φ₂ ψ₂ -∗
    ▷ ((∀ skI skR si t, φ₁ skI skR si t ≡ φ₂ skI skR si t) ∗
       (∀ skI skR si t t', ψ₁ skI skR si t t' ≡ ψ₂ skI skR si t t')) := by
  unfold rpcPred
  iintro ⟨#Hφ1, #Hψ1⟩ ⟨#Hφ2, #Hψ2⟩
  ihave #Hvφ := nown_valid_2 $$ Hφ1 Hφ2
  ihave #Hvψ := nown_valid_2 $$ Hψ1 Hψ2
  icases savedPred_op_validI.mp $$ Hvφ with ⟨-, #Hvφ⟩
  icases savedPred_op_validI.mp $$ Hvψ with ⟨-, #Hvψ⟩
  inext
  isplit
  · iintro %skI %skR %si %t
    iapply Hvφ $$ %(skI, skR, si, t)
  · iintro %skI %skR %si %t %t'
    iapply Hvψ $$ %(skI, skR, si, t, t')

/-- Per-message invariant passed to `Conn` for RPC requests (`Init`) and responses (`Resp`). -/
@[rocq_alias cryptis.examples.rpc.rpc_msg_pred]
noncomputable abbrev rpcMsgPred (skI skR : Key .sign) (si : SessInfo) (rl : Role) (t : Term) :
    IProp GF :=
  match rl with
  | .init =>
    iprop(∃ (N : Namespace) (t' : Term)
        (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
        (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF),
      ⌜t = Spec.tag (ofNamespace N) t'⌝ ∗
      rpcPred N φ ψ ∗ φ skI skR si t' ∗
      respPredToken si N t')
  | .resp =>
    iprop(∃ (N : Namespace) (t₀ : Term)
        (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
        (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF),
      rpcPred N φ ψ ∗ ψ skI skR si t₀ t ∗
      respPredToken si N t₀)

/-- `Conn.Params` for the RPC layer. -/
noncomputable abbrev connParams : Conn.Params GF := ⟨rpcMsgPred⟩

/-- Underlying `Conn` connection for an RPC session. -/
@[rocq_alias cryptis.examples.rpc.connected]
noncomputable abbrev connected (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) : IProp GF :=
  Conn.connected connParams skI skR rl cs

/-- Client's pair of `respPredToken`s (idle at `(rpcN, 0)`), or compromised session key. -/
@[rocq_alias cryptis.examples.rpc.client_tokens]
noncomputable abbrev clientTokens (cs : GenConn.State) : IProp GF :=
  iprop(isPublic cs.si.key ∨
    respPredToken cs.si rpcN (int 0) ∗ respPredToken cs.si rpcN (int 0))

/-- Client-side RPC connection handle. -/
@[rocq_alias cryptis.examples.rpc.client_connected]
noncomputable abbrev clientConnected (skI skR : Key .sign) (cs : GenConn.State) : IProp GF :=
  iprop(connected skI skR .init cs ∗
    GenConn.releaseToken cs.si.initShare ∗
    clientTokens cs)

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.client_connected_keyE]
theorem clientConnected_keyE (skI skR : Key .sign) (cs : GenConn.State) :
    clientConnected (GF := GF) skI skR cs -∗ ⌜skI = cs.si.init⌝ ∗ ⌜skR = cs.si.resp⌝ := by
  iintro ⟨Hconn, -⟩
  icases Conn.connected_keyE connParams skI skR .init cs $$ Hconn with ⟨%h1, %h2, -⟩
  ipureintro; exact ⟨h1, h2⟩

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.client_public_key_or]
theorem client_isPublic_key_or (skI skR : Key .sign) (cs : GenConn.State) (P : IProp GF) :
    clientConnected (GF := GF) skI skR cs -∗
    (isPublic cs.si.key ∨ P) -∗
    clientConnected skI skR cs ∗ ◇ (GenConn.compromised cs.si ∨ P) := by
  iintro ⟨Hconn, Hrel, Htok⟩ HP
  icases Conn.connected_isPublic_key_or connParams skI skR .init cs P $$ Hconn Hrel HP
    with ⟨Hconn, Hrel, HP⟩
  unfold clientConnected
  iframe Hconn Hrel Htok HP

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.client_connected_ok]
theorem clientConnected_ok (skI skR : Key .sign) (cs : GenConn.State) :
    clientConnected (GF := GF) skI skR cs -∗
    secret skI -∗
    secret skR -∗
    ◇ GenConn.sessionOk cs.si := by
  iintro ⟨Hconn, -⟩ HsI HsR
  iapply Conn.connected_ok connParams skI skR .init cs $$ Hconn HsI HsR

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.client_connected_failure]
theorem clientConnected_failure (skI skR : Key .sign) (cs : GenConn.State) :
    clientConnected (GF := GF) skI skR cs -∗
    isPublic cs.si.key -∗
    ◇ GenConn.failure skI skR := by
  iintro ⟨Hconn, Hrel, -⟩ #Hfail
  iapply Conn.connected_failure connParams skI skR .init cs $$ Hconn Hrel Hfail

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.client_connected_ok_compromise]
theorem clientConnected_ok_compromise (skI skR : Key .sign) (cs : GenConn.State) :
    clientConnected (GF := GF) skI skR cs -∗
    GenConn.sessionOk cs.si -∗
    GenConn.compromised cs.si -∗
    ▷ False := by
  iintro ⟨-, Hrel, -⟩ #Hok #Hcomp
  iapply GenConn.sessionOk_compromised .init cs.si $$ Hok Hcomp Hrel

/-- Server-side RPC connection handle. -/
@[rocq_alias cryptis.examples.rpc.server_connected]
noncomputable abbrev serverConnected (skI skR : Key .sign) (cs : GenConn.State) : IProp GF :=
  iprop(connected skI skR .resp cs ∗ GenConn.releaseToken cs.si.respShare)

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.server_connected_keyE]
theorem serverConnected_keyE (skI skR : Key .sign) (cs : GenConn.State) :
    serverConnected (GF := GF) skI skR cs -∗ ⌜skI = cs.si.init⌝ ∗ ⌜skR = cs.si.resp⌝ := by
  iintro ⟨Hconn, -⟩
  icases Conn.connected_keyE connParams skI skR .resp cs $$ Hconn with ⟨%h1, %h2, -⟩
  ipureintro; exact ⟨h1, h2⟩

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.server_public_compromised]
theorem server_isPublic_compromised (skI skR : Key .sign) (cs : GenConn.State) (P : IProp GF) :
    serverConnected (GF := GF) skI skR cs -∗
    (isPublic cs.si.key ∨ P) -∗
    serverConnected skI skR cs ∗ ◇ (GenConn.compromised cs.si ∨ P) := by
  iintro ⟨Hconn, Hrel⟩ HP
  icases Conn.connected_isPublic_key_or connParams skI skR .resp cs P $$ Hconn Hrel HP
    with ⟨Hconn, Hrel, HP⟩
  unfold serverConnected
  iframe Hconn Hrel HP

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.server_connected_ok]
theorem serverConnected_ok (skI skR : Key .sign) (cs : GenConn.State) :
    serverConnected (GF := GF) skI skR cs -∗
    secret skI -∗
    secret skR -∗
    ◇ GenConn.sessionOk cs.si := by
  iintro ⟨Hconn, -⟩ HsI HsR
  iapply Conn.connected_ok connParams skI skR .resp cs $$ Hconn HsI HsR

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.rpc.server_connected_ok_compromise]
theorem serverConnected_ok_compromise (skI skR : Key .sign) (cs : GenConn.State) :
    serverConnected (GF := GF) skI skR cs -∗
    GenConn.sessionOk cs.si -∗
    GenConn.compromised cs.si -∗
    ▷ False := by
  iintro ⟨-, Hrel⟩ #Hok #Hcomp
  iapply GenConn.sessionOk_compromised .resp cs.si $$ Hok Hcomp Hrel

/-- Protocol context for RPC: registers the `close` endpoint and the `Conn` context on `rpcN`. -/
@[rocq_alias cryptis.examples.rpc.ctx]
noncomputable abbrev ctx : IProp GF :=
  iprop(rpcPred (rpcN.@"close")
      (fun _ _ si _ => GenConn.released si.initShare)
      (fun _ _ _ _ _ => iprop(False)) ∗
    Conn.ctx rpcN connParams)

end Defs

section Alloc

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPCGpreS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.rpc.ctx_alloc]
theorem ctx_alloc {E : CoPset} (h : ↑rpcN ⊆ E) :
    Conn.baseCtx -∗
    isoDHCtx -∗
    isoDHToken E ==∗
    ∃ _ : RPCGS GF, ctx ∗ isoDHToken (E \ ↑rpcN) ∗ rpcToken (⊤ \ ↑rpcN) := by
  iintro #Hbase #Hdh Htok
  imod gmetaToken_alloc (GF := GF) with ⟨%γcall, Hcall⟩
  imod gmetaToken_alloc (GF := GF) with ⟨%γresp, Hresp⟩
  let _ : RPCGS GF := ⟨γcall, γresp⟩
  imod Conn.ctx_alloc rpcN connParams h $$ Hbase Hdh Htok with ⟨#HconnCtx, Htok⟩
  ihave HrpcTok : rpcToken (GF := GF) ⊤ $$ [Hcall Hresp]
  · unfold rpcToken; iframe Hcall Hresp
  icases (rpcToken_difference (E1 := ↑rpcN) CoPset.subseteq_top).mp $$ HrpcTok
    with ⟨HrpcTokN, HrpcTokRest⟩
  imod rpcPred_set (rpcN.@"close")
      (fun _ _ si _ => GenConn.released si.initShare)
      (fun _ _ _ _ _ => iprop(False))
      (by solve_ndisj) $$ HrpcTokN with ⟨#Hclose, -⟩
  imodintro
  iexists ‹RPCGS GF›
  unfold ctx
  iframe Hclose HconnCtx Htok HrpcTokRest

end Alloc

end CryptisExamples.RPC
