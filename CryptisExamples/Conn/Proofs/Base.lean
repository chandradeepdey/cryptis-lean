module

public import CryptisExamples.GenConn.Proofs

/-! Message-level connection abstraction (`Conn`) built on `GenConn`.

`Conn` instantiates `GenConn`'s channel invariant with a pointwise separating conjunction of
`msgInv` over each direction's in-flight message list, and a trivial `initPred`. -/

@[expose] public section

namespace CryptisExamples.Conn

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

/-- Parameters for a `Conn` instance: a per-message invariant indexed by both identities,
session info, sender role, and payload term. -/
@[rocq_alias cryptis.examples.conn.params]
structure Params (GF : BundledGFunctors) where
  msgInv : Key .sign → Key .sign → SessInfo → Role → Term → IProp GF

attribute [rocq_alias cryptis.examples.conn.Params] Params.mk
attribute [rocq_alias cryptis.examples.conn.msg_inv] Params.msgInv

section Defs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [GenConn.ConnGS GF]
local bi (IProp GF)

/-- Pointwise channel invariant: every in-flight message satisfies `ps.msgInv`. -/
@[rocq_alias cryptis.examples.conn.chan_inv]
abbrev chanInv (ps : Params GF) (skI skR : Key .sign) (si : SessInfo)
    (tsI tsR : List Term) : IProp GF :=
  iprop(([∗list] t ∈ tsI, ps.msgInv skI skR si .init t) ∗
    ([∗list] t ∈ tsR, ps.msgInv skI skR si .resp t))

/-- Lift `Conn.Params` to `GenConn.Params`. -/
@[rocq_alias cryptis.examples.conn.gen_conn_params]
def genConnParams (ps : Params GF) : GenConn.Params GF where
  initPred _ _ _ _ := iprop(True)
  chanInv := chanInv ps

instance : Coe (Params GF) (GenConn.Params GF) := ⟨genConnParams⟩

/-- Ownership of a `Conn` connection. -/
@[rocq_alias cryptis.examples.conn.connected]
noncomputable abbrev connected (ps : Params GF) (skI skR : Key .sign) (rl : Role)
    (cs : GenConn.State) : IProp GF :=
  GenConn.connected (chanInv ps) skI skR rl cs

@[rocq_alias cryptis.examples.conn.connected_public_key]
theorem connected_isPublic_key (ps : Params GF) (skI skR : Key .sign) (rl : Role)
    (cs : GenConn.State) :
    connected ps skI skR rl cs -∗
    GenConn.releaseToken (cs.si.shareOf rl) -∗
    isPublic cs.si.key -∗
    ◇ GenConn.compromised cs.si :=
  GenConn.connected_isPublic_key (chanInv ps) skI skR rl cs

@[rocq_alias cryptis.examples.conn.connected_public_key_or]
theorem connected_isPublic_key_or (ps : Params GF) (skI skR : Key .sign) (rl : Role)
    (cs : GenConn.State) (P : IProp GF) :
    connected ps skI skR rl cs -∗
    GenConn.releaseToken (cs.si.shareOf rl) -∗
    (isPublic cs.si.key ∨ P) -∗
    connected ps skI skR rl cs ∗
    GenConn.releaseToken (cs.si.shareOf rl) ∗
    ◇ (GenConn.compromised cs.si ∨ P) :=
  GenConn.connected_isPublic_key_or (chanInv ps) skI skR rl cs P

@[rocq_alias cryptis.examples.conn.connected_released_session]
theorem connected_releasedSession (ps : Params GF) (skI skR : Key .sign) (rl : Role)
    (cs : GenConn.State) :
    connected ps skI skR rl cs -∗
    □ (▷ GenConn.releasedSession cs.si → isPublic cs.si.key) :=
  GenConn.connected_releasedSession (chanInv ps) skI skR rl cs

@[rocq_alias cryptis.examples.conn.connected_keyE]
theorem connected_keyE (ps : Params GF) (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) :
    connected ps skI skR rl cs -∗
    ⌜skI = cs.si.init⌝ ∗ ⌜skR = cs.si.resp⌝ ∗ ⌜rl = cs.role⌝ :=
  GenConn.connected_keyE (chanInv ps) skI skR rl cs

@[rocq_alias cryptis.examples.conn.connected_ok]
theorem connected_ok (ps : Params GF) (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) :
    connected ps skI skR rl cs -∗
    secret skI -∗
    secret skR -∗
    ◇ GenConn.sessionOk cs.si :=
  GenConn.connected_ok (chanInv ps) skI skR rl cs

@[rocq_alias cryptis.examples.conn.connected_failure]
theorem connected_failure (ps : Params GF) (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) :
    connected ps skI skR rl cs -∗
    GenConn.releaseToken (cs.si.shareOf rl) -∗
    isPublic cs.si.key -∗
    ◇ GenConn.failure skI skR :=
  GenConn.connected_failure (chanInv ps) skI skR rl cs

@[rocq_alias cryptis.examples.conn.base_ctx]
noncomputable abbrev baseCtx : IProp GF := GenConn.baseCtx

@[rocq_alias cryptis.examples.conn.base_ctx_alloc]
theorem baseCtx_alloc {E : CoPset} (h : ↑GenConn.connN ⊆ E) :
    sealPredToken (GF := GF) .senc E ==∗ baseCtx ∗ sealPredToken .senc (E \ ↑GenConn.connN) :=
  GenConn.baseCtx_alloc h

@[rocq_alias cryptis.examples.conn.ctx]
noncomputable abbrev ctx [IsoDHGS GF] (N : Namespace) (ps : Params GF) : IProp GF :=
  GenConn.ctx N (genConnParams ps)

@[rocq_alias cryptis.examples.conn.ctx_alloc]
theorem ctx_alloc [IsoDHGS GF] (N : Namespace) (ps : Params GF) {E : CoPset} (h : ↑N ⊆ E) :
    baseCtx -∗
    isoDHCtx -∗
    isoDHToken E ==∗
    ctx N ps ∗ isoDHToken (E \ ↑N) :=
  GenConn.ctx_alloc N (genConnParams ps) h

end Defs

end CryptisExamples.Conn
