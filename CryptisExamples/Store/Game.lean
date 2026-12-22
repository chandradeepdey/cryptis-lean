module

public import Iris.HeapLang.Lib.Assert
public import Cryptis.Adequacy
public import Cryptis.Primitives.Attacker
public import CryptisExamples.Store

/-! End-to-end security game for the `Store` case study.

The game creates client and server signing keys, spawns the server loop, connects the client,
creates a key-value entry, closes the connection, leaks the first session key, reconnects,
leaks both long-term signing keys, and finally loads the stored value and asserts integrity. -/

@[expose] public section

namespace CryptisExamples.Store

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  Term CryptisExamples.IsoDH

section Game

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPC.RPCGS GF] [StoreGS GF] [TicketLock.TicketLockG GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.store.gameN]
def gameN : Namespace := nroot.@"game"

@[rocq_alias cryptis.examples.store.server_loop]
def serverLoop : Val := hl_val%
  rec loop c srv :=
    &Server.listen c srv;
    loop c srv

@[rocq_alias cryptis.examples.store.start_server]
def startServer : Val := hl_val%
  λ c skR,
    let srv := &Server.start skR;
    &serverLoop c srv

@[rocq_alias cryptis.examples.store.game]
def game : Val := hl_val%
  λ c,
    let skI := &HL.mkSignKey #();
    let skR := &HL.mkSignKey #();
    let pkI := &HL.pkey skI;
    let pkR := &HL.pkey skR;
    &HL.send c pkI;
    &HL.send c pkR;
    fork(&startServer c skR);
    let conn := &Client.connect c skI pkR;
    let k := &HL.recv c;
    let v := &HL.recv c;
    &Client.create conn k v;
    &Client.close conn;
    &HL.send c (&GenConn.sessionKey conn);
    let conn := &Client.connect c skI pkR;
    &HL.send c skI;
    &HL.send c skR;
    let v' := &Client.load conn k;
    assert(&HL.eqTerm v v')

@[rocq_alias cryptis.examples.store.wp_server_loop]
theorem wp_serverLoop (c : Val) (ss : ServerState) :
    {{ cryptisCtx ∗ Cryptis.channel c ∗ storeCtx ∗ server ss }}
      hl(&serverLoop &c &(encode ss))
    {{ RET hl_val(#()); True }} := by
  iintro %Ψ ⟨#Hctx, #Hc, #HstoreCtx, Hsrv⟩ Hpost
  iloeb as IH generalizing Hsrv Hpost
  wp_rec
  wp_pures
  wp_apply wp_server_listen c ss $$ [$Hctx $Hc $HstoreCtx $Hsrv] with Hsrv
  wp_pures
  iapply IH $$ Hsrv Hpost

@[rocq_alias cryptis.examples.store.wp_start_server]
theorem wp_startServer (c : Val) (skR : Key .sign) :
    {{ cryptisCtx ∗ Cryptis.channel c ∗ storeCtx ∗ minted skR ∗ termToken skR ⊤ }}
      hl(&startServer &c &(encode skR))
    {{ RET hl_val(#()); True }} := by
  iintro %Ψ ⟨#Hctx, #Hc, #HstoreCtx, #HmR, Htok⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_server_start c skR CoPset.subseteq_top $$ [$Hc $HmR $Htok] with %ss Hsrv
  wp_pures
  wp_apply wp_serverLoop c ss $$ [$Hctx $Hc $HstoreCtx $Hsrv] with -
  iapply Hpost $$ [//]

@[rocq_alias cryptis.examples.store.wp_game]
theorem wp_game (c : Val) :
    cryptisCtx -∗
    Cryptis.channel c -∗
    storeCtx -∗
    WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #HstoreCtx
  wp_rec
  wp_pures
  wp_apply HL.wp_mkSignKey $$ Hctx with %skI #HmI HsecI HtokI
  wp_pures
  wp_apply HL.wp_mkSignKey $$ Hctx with %skR #HmR HsecR HtokR
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_sign skI).mpr $$ HmI
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_sign skR).mpr $$ HmR
  wp_pures
  wp_apply wp_fork $$ [HsecI HsecR HtokI]
  on_goal 2 =>
    wp_apply wp_startServer c skR $$ [$Hctx $Hc $HstoreCtx $HmR $HtokR] with -
    itrivial
  wp_pures
  imod client_alloc skI skR CoPset.subseteq_top $$ HtokI with ⟨Hclient, Hfree, -⟩
  wp_apply wp_client_connect c skI skR $$ [$Hc $Hctx $HstoreCtx $HmI $HmR $Hclient]
    with %cs Hclient
  wp_pures
  ihave #Hok := dbConnected_ok skI skR cs $$ Hclient HsecI HsecR
  imod Hok with #Hok
  wp_apply HL.wp_recv $$ Hc with %k #Hpk
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %v #Hpv
  wp_pures
  icases (dbFreeAt_diff skI skR (T1 := {k}) (T2 := Set.univ) (Set.subset_univ _)).mp $$ Hfree
    with ⟨HfreeK, -⟩
  wp_apply wp_client_create skI skR cs k v $$ [$Hctx $HstoreCtx $Hpk $Hpv $Hclient $HfreeK]
    with ⟨Hclient, Hkv⟩
  wp_pures
  wp_apply wp_client_close skI skR cs $$ [$Hctx $HstoreCtx $Hclient] with ⟨Hclient, #HpSk⟩
  wp_pures
  wp_apply GenConn.wp_sessionKey cs $$ [//] with -
  wp_apply HL.wp_send $$ Hc HpSk
  wp_pures
  wp_apply wp_client_connect c skI skR $$ [$Hc $Hctx $HstoreCtx $HmI $HmR $Hclient]
    with %cs' Hclient
  wp_pures
  ihave #Hok' := dbConnected_ok skI skR cs' $$ Hclient HsecI HsecR
  imod Hok' with #Hok'
  imod secret_isPublic $$ HsecI with #HpSkI
  imod secret_isPublic $$ HsecR with #HpSkR
  wp_apply HL.wp_send $$ Hc HpSkI
  wp_pures
  wp_apply HL.wp_send $$ Hc HpSkR
  wp_pures
  wp_apply wp_client_load skI skR cs' k v $$ [$Hctx $HstoreCtx $Hpk $Hclient $Hkv]
    with %v' ⟨Hclient, Hkv, -, (#Hfail | %rfl)⟩
  · ihave Hfalse := dbConnected_ok_compromised skI skR cs' $$ Hclient Hok' Hfail
    wp_pure
    icases Hfalse with ⟨⟩
  wp_pures
  wp_apply Assert.wp_assert
  wp_apply HL.wp_eqTerm
  simp only [decide_true]
  ipureintro; exact ⟨trivial, trivial⟩

end Game

#rocq_ignore cryptis.examples.store.F
  "Subsumed by BundledGFunctors typeclass synthesis: store_secure holds for any suitable GF"

/-- The store game never gets stuck: the final integrity assertion always succeeds. -/
@[rocq_alias cryptis.examples.store.store_secure]
theorem store_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [IsoDHGpreS GF] [GenConn.ConnGS GF] [RPC.RPCGpreS GF] [StoreGS GF]
    {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  let := CryptisGpreS.tlock (GF := GF)
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, HsignTok, HsencTok, -⟩
  imod isoDHGS_alloc (E := ⊤) CoPset.subseteq_top $$ HsignTok with ⟨%_, #Hiso, HisoTok, -⟩
  imod Conn.baseCtx_alloc (E := ⊤) CoPset.subseteq_top $$ HsencTok with ⟨#Hbase, -⟩
  imod RPC.ctx_alloc (E := ⊤) CoPset.subseteq_top $$ Hbase Hiso HisoTok
    with ⟨%_, #HrpcCtx, -, HrpcTok⟩
  imod storeCtx_alloc (E := ⊤ \ ↑RPC.rpcN) (by solve_ndisj) $$ HrpcTok HrpcCtx
    with ⟨#HstoreCtx, -⟩
  iapply wp_game $$ Hctx Hc HstoreCtx

end CryptisExamples.Store
