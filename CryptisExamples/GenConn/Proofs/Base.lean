module

public import Iris.Algebra.Auth
public import Iris.Algebra.MaxPrefixList
public import Iris.Algebra.Numbers
public import CryptisExamples.IsoDH.Proofs
public import CryptisExamples.GenConn.Impl

/-! Invariants and ghost state for the generic connection layer (`GenConn`).

A connection wraps an ISO-DH session with two sequence-number counters (sent and received) and a
channel invariant `chanInv` over the lists of in-flight messages in each direction.

- `releaseToken`, `released`, `releasedSession`, and `status` manage session key release and
  compromise propagation on top of ISO-DH's release condition `connRel`.
- `recvCount`, `sentList`, `sentCount`, `sentAt`, `chan`, and `counters` track the monotone
  message streams using authoritative `MaxNat` and `MaxPrefixList` ghost state on the responder's
  key share.
- `connected` bundles the session state, physical counters, and channel invariant ownership.
- `baseCtx` and `ctx` register the symmetric encryption predicate on `connN` and the ISO-DH usage
  predicate. -/

@[expose] public section

local stepindex Nat

namespace CryptisExamples.GenConn

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH
open Iris.MaxPrefixList Auth

/-- Connection runtime state: ISO-DH session info, counter array pointer, network channel, and
role. -/
@[rocq_alias cryptis.examples.gen_conn.state]
structure State where
  si : SessInfo
  ts : Loc
  chan : Val
  role : Role

attribute [rocq_alias cryptis.examples.gen_conn.State] State.mk
attribute [rocq_alias cryptis.examples.gen_conn.cs_si] State.si
attribute [rocq_alias cryptis.examples.gen_conn.cs_ts] State.ts
attribute [rocq_alias cryptis.examples.gen_conn.cs_chan] State.chan
attribute [rocq_alias cryptis.examples.gen_conn.cs_role] State.role

instance : Coe State SessInfo := ⟨State.si⟩

/-- The DH share contributed by the local owner of connection `cs`. -/
@[rocq_alias cryptis.examples.gen_conn.cs_share]
abbrev State.share (cs : State) : Term := cs.si.shareOf cs.role

@[rocq_alias cryptis.examples.gen_conn.cs_repr]
instance : Encode State where
  encode s := Val.pair (Val.pair (Val.pair (Val.lit (.loc s.ts)) (encode s.si.key)) s.chan) (encode s.role)

/-- Authoritative `MaxNat` camera for received-message counters. -/
@[rocq_alias cryptis.examples.gen_conn.countR]
abbrev CountRF : COFE.OFunctorPre := constOF (Auth MaxNat)

/-- Authoritative `MaxPrefixList` camera for sent-message streams. -/
@[rocq_alias cryptis.examples.gen_conn.channelR]
abbrev ChannelRF : COFE.OFunctorPre := constOF (Auth (MaxPrefixList (DiscreteO Term)))

/-- Ghost state required by `GenConn`. -/
@[rocq_alias cryptis.examples.gen_conn.connGS]
class ConnGS (GF : BundledGFunctors) where
  countG : ElemG GF CountRF
  channelG : ElemG GF ChannelRF
  predG : SavedPredG GF (List Term × List Term)

attribute [rocq_alias cryptis.examples.gen_conn.ConnGS] ConnGS.mk
attribute [rocq_alias cryptis.examples.gen_conn.connGS_count] ConnGS.countG
attribute [rocq_alias cryptis.examples.gen_conn.connGS_channel] ConnGS.channelG
attribute [rocq_alias cryptis.examples.gen_conn.connGS_pred] ConnGS.predG

#rocq_ignore cryptis.examples.gen_conn.«connΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.gen_conn.subG_connGS
  "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance] ConnGS.countG ConnGS.channelG ConnGS.predG

/-- Parameters configuring a `GenConn` instance: an initialization predicate for each role and a
channel invariant over in-flight message lists `(tsInit, tsResp)`. -/
@[rocq_alias cryptis.examples.gen_conn.params]
structure Params (GF : BundledGFunctors) where
  initPred : Key .sign → Key .sign → SessInfo → Role → IProp GF
  chanInv : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF

attribute [rocq_alias cryptis.examples.gen_conn.Params] Params.mk
attribute [rocq_alias cryptis.examples.gen_conn.init_pred] Params.initPred
attribute [rocq_alias cryptis.examples.gen_conn.chan_inv] Params.chanInv

section SessionDefs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- Either long-term signing key has leaked. -/
@[rocq_alias cryptis.examples.gen_conn.failure]
noncomputable abbrev failure (skI skR : Key .sign) : IProp GF :=
  iprop(isPublic skI ∨ isPublic skR)

/-- Token allowing a party to release (or permanently forbid releasing) its share. -/
@[rocq_alias cryptis.examples.gen_conn.release_token]
def releaseToken (share : Term) : IProp GF :=
  termToken share ↑(connN.@"released")

/-- Witness that `share` has been released. -/
@[rocq_alias cryptis.examples.gen_conn.released]
def released (share : Term) : IProp GF :=
  termMeta share (connN.@"released") true

instance released_persistent (share : Term) : Persistent (released (GF := GF) share) := by
  unfold released; infer_instance

@[rocq_alias cryptis.examples.gen_conn.release]
theorem release (share : Term) : releaseToken (GF := GF) share ==∗ released share :=
  termMeta_set true Std.LawfulSet.subset_refl

/-- Both parties have released their shares of session `si`. -/
@[rocq_alias cryptis.examples.gen_conn.released_session]
abbrev releasedSession (si : SessInfo) : IProp GF :=
  iprop(released si.initShare ∧ released si.respShare)

@[rocq_alias cryptis.examples.gen_conn.unrelease]
theorem unrelease (rl : Role) (si : SessInfo) :
    releaseToken (GF := GF) (si.shareOf rl) ==∗ □ (releasedSession si → False) := by
  unfold releaseToken
  iintro Htok
  imod termMeta_set (N := connN.@"released") false Std.LawfulSet.subset_refl $$ Htok with #Hun
  imodintro
  iintro !> ⟨#Hinit, #Hresp⟩
  ihave #Hr : released (si.shareOf rl) $$ []
  · cases rl
    · iexact Hinit
    · iexact Hresp
  unfold released
  ihave %heq := termMeta_agree $$ Hr Hun
  cases heq

@[rocq_alias cryptis.examples.gen_conn.release_token_released_session]
theorem releaseToken_releasedSession (si : SessInfo) (rl : Role) :
    releaseToken (GF := GF) (si.shareOf rl) -∗ releasedSession si -∗ False := by
  unfold releaseToken
  iintro Htok ⟨#Hinit, #Hresp⟩
  ihave #Hr : released (si.shareOf rl) $$ []
  · cases rl
    · iexact Hinit
    · iexact Hresp
  unfold released
  iapply termMeta_token (L := Bool) Std.LawfulSet.subset_refl $$ Htok Hr

/-- A party records on its share whether it gave up on the session due to long-term key leak. -/
@[rocq_alias cryptis.examples.gen_conn.status]
noncomputable abbrev status (X : Term) (si : SessInfo) : IProp GF :=
  iprop(∃ b : Bool, termMeta X (connN.@"failed") b ∗
    (if b then failure si.init si.resp else True))

@[rocq_alias cryptis.examples.gen_conn.status_persistent]
instance status_persistent (X : Term) (si : SessInfo) : Persistent (status (GF := GF) X si) := by
  unfold status
  have : ∀ b : Bool, Persistent (iprop(termMeta (GF := GF) X (connN.@"failed") b ∗
      (if b then failure si.init si.resp else True))) := by
    intro b; cases b <;> infer_instance
  infer_instance

/-- Release condition passed to ISO-DH: both parties released, or either gave up. -/
@[rocq_alias cryptis.examples.gen_conn.conn_rel]
abbrev connRel (si : SessInfo) : IProp GF :=
  iprop(releasedSession si ∨
    termMeta si.initShare (connN.@"failed") true ∨
    termMeta si.respShare (connN.@"failed") true)

@[rocq_alias cryptis.examples.gen_conn.conn_rel_released]
theorem connRel_released (si : SessInfo) :
    status (GF := GF) si.initShare si -∗
    status si.respShare si -∗
    failure si.init si.resp ∨ □ (connRel si → releasedSession si) := by
  iintro ⟨%b1, #Hm1, #Hf1⟩ ⟨%b2, #Hm2, #Hf2⟩
  cases b1
  · cases b2
    · iright
      iintro !> (#Hr | #Hm | #Hm)
      · iexact Hr
      · ihave %heq := termMeta_agree $$ Hm1 Hm
        cases heq
      · ihave %heq := termMeta_agree $$ Hm2 Hm
        cases heq
    · ileft; simp only [↓reduceIte]; iexact Hf2
  · ileft; simp only [↓reduceIte]; iexact Hf1

/-- What a party knows of its session: the ISO-DH session, its own status, and (unless the key
exchange was compromised) its peer's status. -/
@[rocq_alias cryptis.examples.gen_conn.conn_session]
noncomputable abbrev connSession (rl : Role) (si : SessInfo) : IProp GF :=
  iprop(session connRel rl si ∗
    status (si.shareOf rl) si ∗
    (IsoDH.compromised rl si ∨ status (si.shareOf rl.swap) si))

@[rocq_alias cryptis.examples.gen_conn.conn_session_persistent]
instance connSession_persistent (rl : Role) (si : SessInfo) :
    Persistent (connSession (GF := GF) rl si) := by
  unfold connSession; infer_instance

private theorem connSession_cases (rl : Role) (si : SessInfo) :
    connSession (GF := GF) rl si -∗
    failure si.init si.resp ∨ □ (isPublic si.key → ▷ releasedSession si) := by
  iintro ⟨⟨-, -, (⟨-, #Hl, -⟩ | ⟨#Hnc, #Hok⟩)⟩, #Hown, #Hpeer⟩
  · ileft; iexact Hl
  · icases Hpeer with (#Hc | #Hpeer)
    · iexfalso; iapply Hnc $$ Hc
    · ihave #⟨HsI, HsR⟩ : iprop(status si.initShare si ∗ status si.respShare si) $$ []
      · cases rl
        · simp only [SessInfo.shareOf, Role.swap]; isplit; iexact Hown; iexact Hpeer
        · simp only [SessInfo.shareOf, Role.swap]; isplit; iexact Hpeer; iexact Hown
      icases connRel_released si $$ HsI HsR with (#Hf | #Hrel)
      · ileft; iexact Hf
      · iright
        iintro !> #Hpk
        ihave #Hr := Hok $$ Hpk
        inext
        iapply Hrel $$ Hr

/-- A `GenConn` session is compromised when a long-term key leaked and the session key is public. -/
@[rocq_alias cryptis.examples.gen_conn.compromised]
noncomputable abbrev compromised (si : SessInfo) : IProp GF :=
  iprop(failure si.init si.resp ∗ isPublic si.key)

@[rocq_alias cryptis.examples.gen_conn.compromised_public]
theorem compromised_isPublic (si : SessInfo) :
    compromised (GF := GF) si ⊢ isPublic si.key := by
  iintro ⟨-, H⟩; iexact H

/-- An uncompromised session whose key becomes public if and only if both parties release it. -/
@[rocq_alias cryptis.examples.gen_conn.session_ok]
noncomputable abbrev sessionOk (si : SessInfo) : IProp GF :=
  iprop(□ (isPublic si.key ↔ ▷ releasedSession si))

@[rocq_alias cryptis.examples.gen_conn.session_ok_persistent]
instance sessionOk_persistent (si : SessInfo) : Persistent (sessionOk (GF := GF) si) := by
  unfold sessionOk; infer_instance

@[rocq_alias cryptis.examples.gen_conn.session_ok_compromised]
theorem sessionOk_compromised (rl : Role) (si : SessInfo) :
    sessionOk (GF := GF) si -∗
    compromised si -∗
    releaseToken (si.shareOf rl) -∗
    ▷ False := by
  iintro #Hok ⟨-, #Hpk⟩ Hrel
  icases Hok with ⟨#Hlr, -⟩
  ihave Hcontra := Hlr $$ Hpk
  inext
  iapply releaseToken_releasedSession si rl $$ Hrel Hcontra

@[rocq_alias cryptis.examples.gen_conn.session_failed_failure]
theorem session_failed_failure (si : SessInfo) :
    compromised (GF := GF) si ⊢ failure si.init si.resp := by
  iintro ⟨#Hf, -⟩; iexact Hf

end SessionDefs

/-- Local namespaces for the per-session channel ghost state. -/
def chanN : Namespace := connN.@"chan"
def recvN : Namespace := chanN.@"recv"
def sentN : Namespace := chanN.@"sent"

def halfDFrac : DFrac := .own (Qp.half 1)

theorem halfDFrac_op_self : halfDFrac • halfDFrac = DFrac.own 1 := by
  change DFrac.own (Qp.half 1 + Qp.half 1) = DFrac.own 1
  congr 1
  exact Qp.half_add_half 1

def toMPL (ts : List Term) : MaxPrefixList (DiscreteO Term) :=
  toMaxPrefixList (ts.map DiscreteO.mk)

theorem toMPL_inj {ts1 ts2 : List Term} (h : toMPL ts1 = toMPL ts2) : ts1 = ts2 := by
  have h' := toMaxPrefixList_inj h
  exact List.map_injective_iff.mpr (fun _ _ he => congrArg DiscreteO.car he) h'

section ChannelDefs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [ConnGS GF]
local bi (IProp GF)

/-- Half-authoritative received-message counter for role `rl`. -/
@[rocq_alias cryptis.examples.gen_conn.recv_count]
def recvCount (gb : Term) (rl : Role) (n : Nat) : IProp GF :=
  termOwn (F := CountRF) gb (recvN.@rl) (Auth.auth halfDFrac (MaxNat.ofNat n))

instance recvCount_timeless (gb : Term) (rl : Role) (n : Nat) :
    Timeless (recvCount (GF := GF) gb rl n) := by
  unfold recvCount; infer_instance

@[rocq_alias cryptis.examples.gen_conn.recv_count_update]
theorem recvCount_update (gb : Term) (rl : Role) (n : Nat) :
    recvCount (GF := GF) gb rl n -∗
    recvCount gb rl n ==∗
    recvCount gb rl (n + 1) ∗ recvCount gb rl (n + 1) := by
  unfold recvCount
  iintro H1 H2
  ihave H := (termOwn_op (F := CountRF)).mpr $$ [$H1 $H2]
  have hop : Auth.auth halfDFrac (MaxNat.ofNat n) • Auth.auth halfDFrac (MaxNat.ofNat n) =
      (● MaxNat.ofNat n : Auth MaxNat) := by
    rw [← auth_dfrac_op, halfDFrac_op_self]
  rw [hop]
  imod termOwn_update (F := CountRF)
    (a' := (● MaxNat.ofNat (n + 1) : Auth MaxNat) • ◯ MaxNat.ofNat (n + 1))
    (auth_update_alloc (MaxNat.local_update (Nat.le_succ n))) $$ H with H
  icases (termOwn_op (F := CountRF)).mp $$ H with ⟨Hauth, -⟩
  have hsplit : (● MaxNat.ofNat (n + 1) : Auth MaxNat) =
      Auth.auth halfDFrac (MaxNat.ofNat (n + 1)) • Auth.auth halfDFrac (MaxNat.ofNat (n + 1)) := by
    rw [← auth_dfrac_op, halfDFrac_op_self]
  rw [hsplit]
  icases (termOwn_op (F := CountRF)).mp $$ Hauth with ⟨H1, H2⟩
  imodintro
  iframe H1 H2

@[rocq_alias cryptis.examples.gen_conn.recv_count_alloc]
theorem recvCount_alloc (gb : Term) (rl : Role) {E : CoPset} (h : ↑(recvN.@rl) ⊆ E) :
    termToken (GF := GF) gb E ==∗
    recvCount gb rl 0 ∗ recvCount gb rl 0 ∗ termToken gb (E \ ↑(recvN.@rl)) := by
  iintro Htok
  imod termOwn_alloc (F := CountRF) (● MaxNat.ofNat 0) h (auth_valid.mpr trivial) $$ Htok
    with ⟨Hauth, Htok⟩
  have hsplit : (● MaxNat.ofNat 0 : Auth MaxNat) =
      Auth.auth halfDFrac (MaxNat.ofNat 0) • Auth.auth halfDFrac (MaxNat.ofNat 0) := by
    rw [← auth_dfrac_op, halfDFrac_op_self]
  rw [hsplit]
  icases (termOwn_op (F := CountRF)).mp $$ Hauth with ⟨H1, H2⟩
  imodintro
  unfold recvCount
  iframe H1 H2 Htok

/-- Half-authoritative sent-message list for role `rl`. -/
@[rocq_alias cryptis.examples.gen_conn.sent_list]
def sentList (gb : Term) (rl : Role) (ts : List Term) : IProp GF :=
  termOwn (F := ChannelRF) gb (sentN.@rl) (Auth.auth halfDFrac (toMPL ts))

instance sentList_timeless (gb : Term) (rl : Role) (ts : List Term) :
    Timeless (sentList (GF := GF) gb rl ts) := by
  unfold sentList; infer_instance

/-- Half-authoritative sent-message count for role `rl`. -/
@[rocq_alias cryptis.examples.gen_conn.sent_count]
def sentCount (gb : Term) (rl : Role) (n : Nat) : IProp GF :=
  iprop(∃ ts : List Term, ⌜ts.length = n⌝ ∧
    termOwn (F := ChannelRF) gb (sentN.@rl) (Auth.auth halfDFrac (toMPL ts)))

/-- Persistent fragment witnessing that `t` was sent at sequence number `n`. -/
@[rocq_alias cryptis.examples.gen_conn.sent_at]
def sentAt (gb : Term) (rl : Role) (t : Term) (n : Nat) : IProp GF :=
  iprop(∃ ts : List Term, ⌜ts.length = n⌝ ∧
    termOwn (F := ChannelRF) gb (sentN.@rl) (◯ toMPL (ts ++ [t])))

instance sentAt_persistent (gb : Term) (rl : Role) (t : Term) (n : Nat) :
    Persistent (sentAt (GF := GF) gb rl t n) := by
  unfold sentAt
  have : ∀ ts : List Term, Persistent (termOwn (GF := GF) (F := ChannelRF) gb (sentN.@rl)
      (◯ toMPL (ts ++ [t]))) := fun _ => termOwn_persistent (F := ChannelRF)
  infer_instance

@[rocq_alias cryptis.examples.gen_conn.sent_update]
theorem sent_update (t : Term) (gb : Term) (rl : Role) (ts : List Term) (n : Nat) :
    sentCount (GF := GF) gb rl n -∗
    sentList gb rl ts ==∗
    sentCount gb rl (n + 1) ∗ sentList gb rl (ts ++ [t]) ∗ sentAt gb rl t n := by
  unfold sentCount sentList sentAt
  iintro ⟨%ts', %hlen, H1⟩ H2
  subst hlen
  ihave #Hv := termOwn_valid_2 (F := ChannelRF) $$ H1 H2
  icases Hv with %hv
  have heq : ts' = ts := toMPL_inj (auth_dfrac_op_valid.mp hv).2.1
  subst heq
  ihave H := (termOwn_op (F := ChannelRF)).mpr $$ [$H1 $H2]
  have hop : Auth.auth halfDFrac (toMPL ts') • Auth.auth halfDFrac (toMPL ts') =
      (● toMPL ts' : Auth (MaxPrefixList (DiscreteO Term))) := by
    rw [← auth_dfrac_op, halfDFrac_op_self]
  rw [hop]
  have hlu : (toMPL ts', (UORA.unit : MaxPrefixList (DiscreteO Term))) ~l~>
      (toMPL (ts' ++ [t]), toMPL (ts' ++ [t])) := by
    intro n mz hv heq
    refine ⟨toMaxPrefixList_validN _, ?_⟩
    have hpref : (ts'.map DiscreteO.mk) <+: ((ts' ++ [t]).map DiscreteO.mk) := by
      simp only [List.map_append]; exact List.prefix_append _ _
    cases mz with
    | none => exact .rfl
    | some z =>
      have hz : toMPL ts' ≡{n}≡ z := heq.trans (OFE.Dist.of_eq UORA.unit_left_id)
      have h1 : toMPL (ts' ++ [t]) ≡{n}≡ toMPL (ts' ++ [t]) • toMPL ts' :=
        OFE.Dist.of_eq (toMaxPrefixList_op_right hpref).symm
      exact h1.trans hz.op_r
  imod termOwn_update (F := ChannelRF)
    (a' := (● toMPL (ts' ++ [t]) : Auth (MaxPrefixList (DiscreteO Term))) • ◯ toMPL (ts' ++ [t]))
    (auth_update_alloc hlu) $$ H with H
  icases (termOwn_op (F := ChannelRF)).mp $$ H with ⟨Hauth, #Hfrag⟩
  have hsplit : (● toMPL (ts' ++ [t]) : Auth (MaxPrefixList (DiscreteO Term))) =
      Auth.auth halfDFrac (toMPL (ts' ++ [t])) • Auth.auth halfDFrac (toMPL (ts' ++ [t])) := by
    rw [← auth_dfrac_op, halfDFrac_op_self]
  rw [hsplit]
  icases (termOwn_op (F := ChannelRF)).mp $$ Hauth with ⟨H1, H2⟩
  imodintro
  isplitl [H1]
  · iexists (ts' ++ [t])
    isplit
    · ipureintro; simp
    · iexact H1
  isplitl [H2]
  · iexact H2
  · iexists ts'
    isplit
    · ipureintro; rfl
    · iexact Hfrag

@[rocq_alias cryptis.examples.gen_conn.sent_alloc]
theorem sent_alloc (gb : Term) (rl : Role) {E : CoPset} (h : ↑(sentN.@rl) ⊆ E) :
    termToken (GF := GF) gb E ==∗
    sentCount gb rl 0 ∗ sentList gb rl [] ∗ termToken gb (E \ ↑(sentN.@rl)) := by
  iintro Htok
  imod termOwn_alloc (F := ChannelRF) (● toMPL []) h
    (auth_valid.mpr (toMaxPrefixList_valid _)) $$ Htok with ⟨Hauth, Htok⟩
  have hsplit : (● toMPL [] : Auth (MaxPrefixList (DiscreteO Term))) =
      Auth.auth halfDFrac (toMPL []) • Auth.auth halfDFrac (toMPL []) := by
    rw [← auth_dfrac_op, halfDFrac_op_self]
  rw [hsplit]
  icases (termOwn_op (F := ChannelRF)).mp $$ Hauth with ⟨H1, H2⟩
  imodintro
  unfold sentCount sentList
  isplitl [H1]
  · iexists []
    isplit
    · ipureintro; rfl
    · iexact H1
  iframe H2 Htok

/-- In-flight messages `ts` on the unidirectional channel sent by `rl`. -/
@[rocq_alias cryptis.examples.gen_conn.chan]
abbrev chan (gb : Term) (rl : Role) (ts : List Term) : IProp GF :=
  iprop(∃ ts' : List Term, sentList gb rl (ts' ++ ts) ∗ recvCount gb rl.swap ts'.length)

/-- View of the channel invariant `ci` from the perspective of role `rl`. -/
@[rocq_alias cryptis.examples.gen_conn.chan_inv_for]
abbrev chanInvFor (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) (rl : Role) (tsSend tsRecv : List Term) : IProp GF :=
  ci skI skR si
    (match rl with | .init => tsSend | .resp => tsRecv)
    (match rl with | .init => tsRecv | .resp => tsSend)

/-- The channel invariant stored in Iris invariant `connN`. -/
@[rocq_alias cryptis.examples.gen_conn.chan_ctx]
abbrev chanCtx (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) (rl : Role) : IProp GF :=
  iprop(∃ tsSend tsRecv : List Term,
    chan si.respShare rl tsSend ∗
    chan si.respShare rl.swap tsRecv ∗
    chanInvFor ci skI skR si rl tsSend tsRecv)

/-- Per-party channel counters and invariant handle. -/
@[rocq_alias cryptis.examples.gen_conn.counters]
abbrev counters (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) (rl : Role) (n m : Nat) : IProp GF :=
  iprop(sentCount si.respShare rl n ∗
    recvCount si.respShare rl m ∗
    inv connN (chanCtx ci skI skR si rl))

@[rocq_alias cryptis.examples.gen_conn.chan_send]
theorem chan_send (t : Term) (gb : Term) (rl : Role) (n : Nat) (ts : List Term) :
    sentCount (GF := GF) gb rl n -∗
    chan gb rl ts ==∗
    sentCount gb rl (n + 1) ∗ chan gb rl (ts ++ [t]) ∗ sentAt gb rl t n := by
  iintro Hsc ⟨%ts', Hsl, Hrc⟩
  imod sent_update t gb rl (ts' ++ ts) n $$ Hsc Hsl with ⟨Hsc, Hsl, #Hsa⟩
  imodintro
  iframe Hsc Hsa
  iexists ts'
  rw [List.append_assoc]
  iframe Hsl Hrc

private theorem recvCount_agree (gb : Term) (rl : Role) (n1 n2 : Nat) :
    recvCount (GF := GF) gb rl n1 -∗ recvCount gb rl n2 -∗ ⌜n1 = n2⌝ := by
  unfold recvCount
  iintro H1 H2
  ihave #Hv := termOwn_valid_2 (F := CountRF) $$ H1 H2
  icases Hv with %hv
  ipureintro
  exact congrArg MaxNat.toNat (auth_dfrac_op_valid.mp hv).2.1

@[rocq_alias cryptis.examples.gen_conn.chan_recv]
theorem chan_recv (t : Term) (gb : Term) (rl : Role) (n : Nat) (ts : List Term) :
    chan (GF := GF) gb rl ts -∗
    sentAt gb rl t n -∗
    recvCount gb rl.swap n ==∗
    ⌜ts = t :: ts.drop 1⌝ ∗ chan gb rl (ts.drop 1) ∗ recvCount gb rl.swap (n + 1) := by
  unfold chan sentAt
  iintro ⟨%ts1, Hsent, Hrecv1⟩ ⟨%ts2, %hlen, #Hfrag⟩ Hrecv2
  subst hlen
  ihave %he := recvCount_agree gb rl.swap ts1.length ts2.length $$ Hrecv1 Hrecv2
  unfold sentList
  ihave #Hv2 := termOwn_valid_2 (F := ChannelRF) $$ Hsent Hfrag
  icases Hv2 with %hv2
  have hinc : toMPL (ts2 ++ [t]) ≼ toMPL (ts1 ++ ts) :=
    (both_dfrac_valid_discrete.mp hv2).2.1
  have hpref : (ts2 ++ [t]).map DiscreteO.mk <+: (ts1 ++ ts).map DiscreteO.mk :=
    toMaxPrefixList_inc_iff.mp hinc
  obtain ⟨suf, hsuf⟩ := hpref
  have hsuf' : ts1 ++ ts = ts2 ++ [t] ++ suf.map DiscreteO.car := by
    have hmap := congrArg (List.map DiscreteO.car) hsuf
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id'] at hmap
    exact hmap.symm
  rw [List.append_assoc] at hsuf'
  have ⟨hts12, hts⟩ := List.append_inj hsuf' he
  subst hts12
  imod recvCount_update gb rl.swap ts1.length $$ Hrecv1 Hrecv2 with ⟨Hrecv1, Hrecv2⟩
  imodintro
  isplit
  · ipureintro; simp [hts]
  isplitl [Hsent Hrecv1]
  · iexists (ts1 ++ [t])
    have hlen' : (ts1 ++ [t]).length = ts1.length + 1 := by simp
    have happ : ts1 ++ [t] ++ ts.drop 1 = ts1 ++ ts := by
      simp [hts, List.append_assoc]
    rw [hlen', happ]
    iframe Hsent Hrecv1
  · iexact Hrecv2

@[rocq_alias cryptis.examples.gen_conn.chan_alloc]
theorem chan_alloc (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) :
    termToken si.respShare ↑chanN -∗
    ci skI skR si [] [] ={⊤}=∗
    inv connN (chanCtx ci skI skR si .init) ∗
    recvCount si.respShare .init 0 ∗
    recvCount si.respShare .resp 0 ∗
    sentCount si.respShare .init 0 ∗
    sentCount si.respShare .resp 0 := by
  iintro Htok HI
  have hrecv : ↑recvN ⊆ (↑chanN : CoPset) := by unfold chanN recvN; solve_ndisj
  have hsent : ↑sentN ⊆ ((↑chanN : CoPset) \ ↑recvN) := by unfold chanN recvN sentN; solve_ndisj
  icases (termToken_difference hrecv).mp $$ Htok with ⟨HtokR, Htok⟩
  icases (termToken_difference hsent).mp $$ Htok with ⟨HtokS, -⟩
  have hr1 : ↑(recvN.@Role.init) ⊆ (↑recvN : CoPset) := by solve_ndisj
  have hr2 : ↑(recvN.@Role.resp) ⊆ ((↑recvN : CoPset) \ ↑(recvN.@Role.init)) := by solve_ndisj
  have hs1 : ↑(sentN.@Role.init) ⊆ (↑sentN : CoPset) := by solve_ndisj
  have hs2 : ↑(sentN.@Role.resp) ⊆ ((↑sentN : CoPset) \ ↑(sentN.@Role.init)) := by solve_ndisj
  imod recvCount_alloc si.respShare .init hr1 $$ HtokR with ⟨HrI, HrI', HtokR⟩
  imod recvCount_alloc si.respShare .resp hr2 $$ HtokR with ⟨HrR, HrR', -⟩
  imod sent_alloc si.respShare .init hs1 $$ HtokS with ⟨HsI', HsI, HtokS⟩
  imod sent_alloc si.respShare .resp hs2 $$ HtokS with ⟨HsR', HsR, -⟩
  imod inv_alloc connN ⊤ (chanCtx ci skI skR si .init) $$ [HsI HrR HsR HrI HI] with #Hinv
  · inext
    iexists [], []
    isplitl [HsI HrR]
    · iexists []; simp only [List.nil_append, List.length_nil, Role.swap]; iframe HsI HrR
    isplitl [HsR HrI]
    · iexists []; simp only [List.nil_append, List.length_nil, Role.swap]; iframe HsR HrI
    iexact HI
  imodintro
  iframe Hinv HrI' HrR' HsI' HsR'

@[rocq_alias cryptis.examples.gen_conn.counters_alloc]
theorem counters_alloc (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) :
    termToken si.respShare ↑chanN -∗
    ci skI skR si [] [] ={⊤}=∗
    counters ci skI skR si .init 0 0 ∗ counters ci skI skR si .resp 0 0 := by
  iintro Htok HI
  imod chan_alloc ci skI skR si $$ Htok HI with ⟨#Hinv, HrI, HrR, HsI, HsR⟩
  imodintro
  isplitl [HsI HrI]
  · unfold counters; iframe HsI HrI Hinv
  unfold counters
  iframe HsR HrR
  iapply inv_iff $$ Hinv []
  iintro !> !>
  isplit
  · iintro ⟨%tsI, %tsR, H1, H2, H3⟩
    iexists tsR, tsI
    simp only [Role.swap]
    isplitl [H2]; · iexact H2
    isplitl [H1]; · iexact H1
    iexact H3
  · iintro ⟨%tsR, %tsI, H1, H2, H3⟩
    iexists tsI, tsR
    simp only [Role.swap]
    isplitl [H2]; · iexact H2
    isplitl [H1]; · iexact H1
    iexact H3

/-- Wire format of a connection message: `[role_int, seq_num, payload]`. -/
@[rocq_alias cryptis.examples.gen_conn.conn_wrap_msg]
noncomputable def connWrapMsg (rl : Role) (n : Nat) (msg : Term) : Term :=
  Spec.ofList [
    int (match rl with | .init => 1 | .resp => 0),
    int n,
    msg
  ]

/-- Symmetric encryption predicate for `connN`: payload is public and recorded in `sentAt`. -/
@[rocq_alias cryptis.examples.gen_conn.conn_msg_pred]
noncomputable abbrev connMsgPred (kS : Key .senc) (t : Term) : IProp GF :=
  iprop(∃ (si : SessInfo) (rl : Role) (n : Nat) (t' : Term),
    ⌜kS = si.key⌝ ∗
    ⌜t = connWrapMsg rl n t'⌝ ∗
    isPublic t' ∗
    sentAt si.respShare rl t' n)

@[rocq_alias cryptis.examples.gen_conn.counters_send]
theorem counters_send (φ : Key .sign → Key .sign → SessInfo → IProp GF)
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) (rl : Role) (n m : Nat) (msg : Term) :
    isPublic msg -∗
    counters ci skI skR si rl n m -∗
    (∀ tsSend tsRecv,
      ▷ chanInvFor ci skI skR si rl tsSend tsRecv ={⊤ \ ↑connN}=∗
      ▷ chanInvFor ci skI skR si rl (tsSend ++ [msg]) tsRecv ∗
      ▷ φ skI skR si) ={⊤}=∗
    counters ci skI skR si rl (n + 1) m ∗
    ▷ φ skI skR si ∗
    connMsgPred si.key (connWrapMsg rl n msg) := by
  iintro #Hpm ⟨Hsent, Hrecv, #Hinv⟩ Hupd
  iinv Hinv with ⟨%tsSend, %tsRecv, >Hchan, >Hchan', Hctx⟩ Hclose
  imod chan_send msg si.respShare rl n tsSend $$ Hsent Hchan with ⟨Hsent, Hchan, #Hsa⟩
  imod Hupd $$ %tsSend %tsRecv Hctx with ⟨Hctx, Hφ⟩
  imod Hclose $$ [Hchan Hchan' Hctx] with -
  · inext
    iexists (tsSend ++ [msg]), tsRecv
    iframe Hchan Hchan' Hctx
  imodintro
  isplitl [Hsent Hrecv]
  · unfold counters; iframe Hsent Hrecv Hinv
  isplitl [Hφ]
  · iexact Hφ
  iexists si, rl, n, msg
  iframe Hpm Hsa
  ipureintro; exact ⟨rfl, rfl⟩

@[rocq_alias cryptis.examples.gen_conn.counters_recv]
theorem counters_recv (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (si : SessInfo) (rl : Role) (n m : Nat) (t : Term) :
    counters ci skI skR si rl n m -∗
    sentAt si.respShare rl.swap t m -∗
    (∀ tsSend tsRecv,
      ▷ chanInvFor ci skI skR si rl tsSend (t :: tsRecv) ={⊤ \ ↑connN}=∗
      ▷ chanInvFor ci skI skR si rl tsSend tsRecv ∗
      ▷ φ skI skR si t) ={⊤}=∗
    counters ci skI skR si rl n (m + 1) ∗
    ▷ φ skI skR si t := by
  iintro ⟨Hsent, Hrecv, #Hinv⟩ #Hsa Hupd
  iinv Hinv with ⟨%tsSend, %tsRecv, >Hchan, >Hchan', Hctx⟩ Hclose
  have hswap : rl.swap.swap = rl := Role.swap_swap rl
  have Hrecv_eq : recvCount (GF := GF) si.respShare rl m = recvCount si.respShare rl.swap.swap m := by
    rw [hswap]
  rw [Hrecv_eq]
  imod chan_recv t si.respShare rl.swap m tsRecv $$ Hchan' Hsa Hrecv with ⟨%hts, Hchan', Hrecv⟩
  rw [hswap]
  rw [hts]
  imod Hupd $$ %tsSend %(tsRecv.drop 1) Hctx with ⟨Hctx, Hφ⟩
  imod Hclose $$ [Hchan Hchan' Hctx] with -
  · inext
    iexists tsSend, (tsRecv.drop 1)
    simp only [List.drop_succ_cons, List.drop_zero]
    iframe Hchan Hchan' Hctx
  imodintro
  isplitl [Hsent Hrecv]
  · unfold counters; iframe Hsent Hrecv Hinv
  iexact Hφ

/-- Base context registering the symmetric encryption predicate on `connN`. -/
@[rocq_alias cryptis.examples.gen_conn.base_ctx]
noncomputable abbrev baseCtx : IProp GF :=
  keyPred .senc connN connMsgPred

@[rocq_alias cryptis.examples.gen_conn.base_ctx_alloc]
theorem baseCtx_alloc {E : CoPset} (h : ↑connN ⊆ E) :
    sealPredToken (GF := GF) .senc E ==∗ baseCtx ∗ sealPredToken .senc (E \ ↑connN) :=
  keyPred_set .senc connN connMsgPred h

/-- Ownership of an established connection `cs`. -/
@[rocq_alias cryptis.examples.gen_conn.connected]
noncomputable abbrev connected
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) : IProp GF :=
  iprop(⌜cs.si.init = skI⌝ ∗
    ⌜cs.si.resp = skR⌝ ∗
    ⌜cs.role = rl⌝ ∗
    baseCtx ∗
    Cryptis.channel cs.chan ∗
    connSession rl cs.si ∗
    ∃ (n m : Nat), cs.ts ↦∗ [hl_val(#(n : Int)), hl_val(#(m : Int))] ∗
      (isPublic cs.si.key ∨ counters ci skI skR cs.si rl n m))

@[rocq_alias cryptis.examples.gen_conn.connected_channel]
theorem connected_channel
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗ Cryptis.channel cs.chan := by
  iintro ⟨-, -, -, -, #Hc, -⟩; iexact Hc

@[rocq_alias cryptis.examples.gen_conn.connected_public_key]
theorem connected_isPublic_key
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗
    releaseToken (cs.si.shareOf rl) -∗
    isPublic cs.si.key -∗
    ◇ compromised cs.si := by
  iintro ⟨-, -, %hrl, -, -, #Hsess, -⟩ Hrel #Hpk
  subst hrl
  icases connSession_cases cs.role cs.si $$ Hsess with (#Hf | #Hok)
  · imodintro; unfold compromised; iframe Hf Hpk
  · ihave Hr := Hok $$ Hpk
    ihave Hfalse : iprop(▷ False) $$ [Hrel Hr]
    · inext
      iapply releaseToken_releasedSession cs.si cs.role $$ Hrel Hr
    imod Hfalse with ⟨⟩

@[rocq_alias cryptis.examples.gen_conn.connected_public_key_or]
theorem connected_isPublic_key_or
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) (P : IProp GF) :
    connected ci skI skR rl cs -∗
    releaseToken (cs.si.shareOf rl) -∗
    (isPublic cs.si.key ∨ P) -∗
    connected ci skI skR rl cs ∗
    releaseToken (cs.si.shareOf rl) ∗
    ◇ (compromised cs.si ∨ P) := by
  iintro Hconn Hrel (#Hfail | HP)
  · ihave H : iprop(◇ compromised cs.si ∧
        (connected ci skI skR rl cs ∗ releaseToken (cs.si.shareOf rl))) $$ [Hconn Hrel]
    · isplit
      · iapply connected_isPublic_key ci skI skR rl cs $$ Hconn Hrel Hfail
      · iframe Hconn Hrel
    icases persistent_and_sep_mp $$ H with ⟨#Hcomp, ⟨Hconn, Hrel⟩⟩
    iframe Hconn Hrel
    imod Hcomp with #Hcomp
    imodintro; ileft; iexact Hcomp
  · iframe Hconn Hrel
    imodintro; iright; iexact HP

@[rocq_alias cryptis.examples.gen_conn.connected_released_session]
theorem connected_releasedSession
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗
    □ (▷ releasedSession cs.si → isPublic cs.si.key) := by
  iintro ⟨-, -, -, -, -, ⟨⟨-, #Hrel, -⟩, -⟩, -⟩ !> #Hr
  iapply Hrel
  inext; imodintro; ileft; iexact Hr

@[rocq_alias cryptis.examples.gen_conn.connected_keyE]
theorem connected_keyE
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗
    ⌜skI = cs.si.init⌝ ∗ ⌜skR = cs.si.resp⌝ ∗ ⌜rl = cs.role⌝ := by
  iintro ⟨%h1, %h2, %h3, -⟩
  ipureintro; exact ⟨h1.symm, h2.symm, h3.symm⟩

@[rocq_alias cryptis.examples.gen_conn.connected_session_ok]
theorem connected_sessionOk
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗
    failure skI skR ∨ sessionOk cs.si := by
  iintro ⟨%h1, %h2, -, -, -, #Hsess, -⟩
  subst h1; subst h2
  icases connSession_cases rl cs.si $$ Hsess with (#Hf | #Hok)
  · ileft; iexact Hf
  · iright
    iintro !>
    isplit
    · iexact Hok
    · iintro #Hr
      icases Hsess with ⟨⟨-, #Hrel, -⟩, -⟩
      iapply Hrel
      inext; imodintro; ileft; iexact Hr

@[rocq_alias cryptis.examples.gen_conn.connected_ok]
theorem connected_ok
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗
    secret skI -∗
    secret skR -∗
    ◇ sessionOk cs.si := by
  iintro Hconn HsI HsR
  icases connected_sessionOk ci skI skR rl cs $$ Hconn with ((#Hp | #Hp) | #Hok)
  · imod secret_not_isPublic skI $$ HsI Hp with ⟨⟩
  · imod secret_not_isPublic skR $$ HsR Hp with ⟨⟩
  · imodintro; iexact Hok

@[rocq_alias cryptis.examples.gen_conn.connected_failure]
theorem connected_failure
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    connected ci skI skR rl cs -∗
    releaseToken (cs.si.shareOf rl) -∗
    isPublic cs.si.key -∗
    ◇ failure skI skR := by
  iintro Hconn Hrel #Hfail
  icases Hconn with ⟨%h1, %h2, %h3, -, -, #Hsess, -⟩
  subst h1; subst h2; subst h3
  icases connSession_cases cs.role cs.si $$ Hsess with (#Hf | #Hok)
  · imodintro; iexact Hf
  · ihave Hr := Hok $$ Hfail
    ihave Hfalse : iprop(▷ False) $$ [Hrel Hr]
    · inext
      iapply releaseToken_releasedSession cs.si cs.role $$ Hrel Hr
    imod Hfalse with ⟨⟩

/-- Resources gifted through ISO-DH: the responder gives the initiator its `initPred`, its end of
the channel `counters`, and its status; the initiator gives the responder its status. -/
@[rocq_alias cryptis.examples.gen_conn.conn_gift]
noncomputable abbrev connGift (ps : Params GF) (si : SessInfo) (rl : Role) : IProp GF :=
  match rl with
  | .init =>
      iprop(ps.initPred si.init si.resp si .init ∗
        counters ps.chanInv si.init si.resp si .init 0 0 ∗
        status si.respShare si)
  | .resp =>
      status si.initShare si

/-- Protocol context for a `GenConn` instance at namespace `N`. -/
@[rocq_alias cryptis.examples.gen_conn.ctx]
noncomputable abbrev ctx [IsoDHGS GF] (N : Namespace) (ps : Params GF) : IProp GF :=
  iprop(baseCtx ∗ isoDHCtx ∗ isoDHPred N (connGift ps) connRel)

@[rocq_alias cryptis.examples.gen_conn.ctx_alloc]
theorem ctx_alloc [IsoDHGS GF] (N : Namespace) (ps : Params GF) {E : CoPset} (h : ↑N ⊆ E) :
    baseCtx -∗
    isoDHCtx -∗
    isoDHToken E ==∗
    ctx N ps ∗ isoDHToken (E \ ↑N) := by
  iintro #Hbase #Hdh Htok
  imod isoDHPred_set N (connGift ps) connRel h $$ Htok with ⟨#Hpred, Htok⟩
  imodintro
  unfold ctx
  iframe Hbase Hdh Hpred Htok

end ChannelDefs

end CryptisExamples.GenConn
