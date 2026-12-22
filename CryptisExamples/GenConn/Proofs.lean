module

public import CryptisExamples.GenConn.Proofs.Base

/-! Specifications for the `GenConn` connection operations: `connect`, `listen`, `confirm`,
`send`, `recv`, `free`, and field accessors. -/

@[expose] public section

namespace CryptisExamples.GenConn

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Proofs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [ConnGS GF]
  [IsoDHGS GF]
local bi (IProp GF)

omit [CryptisGS GF] [ConnGS GF] [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_channel]
theorem wp_channel (cs : State) :
    {{ True }} hl(&channel &(encode cs)) {{ RET cs.chan; True }} := by
  iintro %Φ - Hpost
  wp_rec
  simp only [encode]
  wp_pures
  iapply Hpost $$ [//]

omit [CryptisGS GF] [ConnGS GF] [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_session_key]
theorem wp_sessionKey (cs : State) :
    {{ True }} hl(&sessionKey &(encode cs)) {{ RET encode cs.si.key; True }} := by
  iintro %Φ - Hpost
  wp_rec
  simp only [encode]
  wp_pures
  iapply Hpost $$ [//]

omit [CryptisGS GF] [ConnGS GF] [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_role]
theorem wp_role (cs : State) :
    {{ True }} hl(&role &(encode cs)) {{ RET encode cs.role; True }} := by
  iintro %Φ - Hpost
  wp_rec
  simp only [encode]
  wp_pures
  iapply Hpost $$ [//]

/-- Resources the initiator keeps on its share when the ISO-DH handshake completes. -/
@[rocq_alias cryptis.examples.gen_conn.init_keep]
abbrev initKeep (failed : Bool) (si : SessInfo) : IProp GF :=
  iprop(releaseToken si.initShare ∗
    termToken si.initShare ((⊤ \ ↑isoDHN) \ ↑connN) ∗
    termMeta si.initShare (connN.@"failed") failed)

@[rocq_alias cryptis.examples.gen_conn.wp_connect]
theorem wp_connect (P : IProp GF) (c : Val) (skI skR : Key .sign) (N : Namespace)
    (ps : Params GF) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ ctx N ps ∗ minted skI ∗ minted skR ∗
        (failure skI skR ∨ P) }}
      hl(&connect &c &(encode skI) &(encode (Spec.pkey skR)) &(encode (ofNamespace N)))
    {{ (cs : State), RET encode cs;
      connected ps.chanInv skI skR .init cs ∗
      (isPublic cs.si.key ∨ P) ∗
      (isPublic cs.si.key ∨ ps.initPred skI skR cs.si .init) ∗
      releaseToken cs.si.initShare ∗
      termToken cs.si.initShare ((⊤ \ ↑isoDHN) \ ↑connN) }} := by
  iintro %Φ ⟨#Hc, #Hctx, ⟨#Hbase, #Hdh, #Hpred⟩, #HmI, #HmR, HP⟩ Hpost
  ihave ⟨%failed, HP⟩ : iprop(∃ failed : Bool, if failed then failure skI skR else P) $$ [HP]
  · icases HP with (#Hf | HP)
    · iexists true; simp only [↓reduceIte]; iexact Hf
    · iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iexact HP
  ihave #Hfail : iprop(if failed then failure skI skR else True) $$ [HP]
  · cases failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · itrivial
    · iexact HP
  wp_rec
  wp_pures
  wp_bind (&doUntil _)
  iapply wp_frame_wand $$ Hpost
  iapply wp_frame_wand $$ HP
  wp_apply wp_doUntil'
  iintro !>
  wp_pures
  wp_apply wp_initiator c skI skR N (connGift ps) connRel (initKeep failed) iprop(True) $$ []
  · iframe Hc Hctx Hdh Hpred HmI HmR
    isplit
    · itrivial
    · iintro %a %gb Htok
      icases (termToken_difference (E1 := ↑connN) (by solve_ndisj)).mp $$ Htok with ⟨HtokConn, Htok⟩
      icases (termToken_difference (E1 := ↑(connN.@"failed")) (by solve_ndisj)).mp $$ HtokConn
        with ⟨HtokFailed, HtokConn⟩
      icases (termToken_difference (E1 := ↑(connN.@"released")) (by solve_ndisj)).mp $$ HtokConn
        with ⟨HtokRel, -⟩
      imod termMeta_set failed Std.LawfulSet.subset_refl $$ HtokFailed with #Hst
      imodintro
      isplitr [HtokRel Htok]
      · iexists failed; iframe Hst Hfail
      · unfold initKeep releaseToken
        iframe HtokRel Htok Hst
  iintro %res (⟨%rfl, -⟩ | ⟨%a, %gb, %rfl, #Hsess, ⟨Hrel, Htok, #Hst⟩, Hres⟩)
  · simp only [encode_none]
    ileft; ipureintro; trivial
  · simp only [encode_some]
    let si : SessInfo := ⟨skI, skR, (int 0).exp a, gb, gb.exp a⟩
    ihave #Hown : status si.initShare si $$ []
    · iexists failed; iframe Hst Hfail
    iright
    iexists _
    isplit
    · ipureintro; rfl
    iintro HP Hpost
    wp_pures
    wp_apply wp_allocN (n := 2) _ (by omega) $$ [//] with %ts ⟨Hts, -⟩
    wp_pures
    let cs : State := ⟨si, ts, c, .init⟩
    ihave HP' : iprop(isPublic si.key ∨ P) $$ [HP]
    · cases failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iright; iexact HP
      · ileft
        ihave #HrelKey := session_release $$ Hsess
        iapply HrelKey
        inext; imodintro; iright; ileft; iexact Hst
    imodintro
    have hcs : hl_val((((#ts, &(encode (si.key : Term))), &c), #(1 : Int))) = encode cs := by
      simp [cs, encode]
    dsimp only [si] at hcs
    rw [hcs]
    iapply Hpost $$ %cs
    have hrep : List.replicate (Int.toNat 2) hl_val(#(0 : Int)) =
        [hl_val(#(0 : Nat)), hl_val(#(0 : Nat))] := rfl
    rw [hrep]
    iframe HP' Hrel Htok
    icases Hres with (#Hcomp | ⟨Hinit, Hcnt, #Hpeer⟩)
    · ihave ⟨-, #Hpk⟩ := session_compromised $$ Hsess Hcomp
      isplitl [Hts]
      · unfold connected connSession
        isplit; ipureintro; rfl
        isplit; ipureintro; rfl
        isplit; ipureintro; rfl
        iframe Hbase Hc Hsess Hown
        isplit
        · ileft; iexact Hcomp
        iexists 0, 0
        iframe Hts
        ileft; iexact Hpk
      · ileft; iexact Hpk
    · isplitl [Hts Hcnt]
      · unfold connected connSession
        isplit; ipureintro; rfl
        isplit; ipureintro; rfl
        isplit; ipureintro; rfl
        iframe Hbase Hc Hsess Hown
        isplit
        · iright; dsimp only [cs, si, SessInfo.shareOf, Role.swap]; iexact Hpeer
        iexists 0, 0
        iframe Hts
        iright; iexact Hcnt
      · iright; iexact Hinit

omit [ConnGS GF] [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_listen]
theorem wp_listen (c : Val) :
    {{ Cryptis.channel c ∗ cryptisCtx }}
      hl(&listen &c)
    {{ (ga : Term) (skI : Key .sign), RET encode (ga, Spec.pkey skI);
      isPublic ga ∗ minted skI }} := by
  iintro %Φ ⟨#Hc, #Hctx⟩ Hpost
  wp_rec
  wp_apply wp_responderListen c $$ [$Hc $Hctx] with %ga %skI ⟨#Hpga, #HmI⟩
  iapply Hpost $$ %ga %skI
  iframe Hpga HmI

/-- Resources the responder keeps on its share when the ISO-DH handshake completes. -/
@[rocq_alias cryptis.examples.gen_conn.resp_keep]
abbrev respKeep (ps : Params GF) (failed : Bool) (si : SessInfo) : IProp GF :=
  iprop(releaseToken si.respShare ∗
    termToken si.respShare ((⊤ \ ↑isoDHN) \ ↑connN) ∗
    termMeta si.respShare (connN.@"failed") failed ∗
    ps.initPred si.init si.resp si .resp ∗
    counters ps.chanInv si.init si.resp si .resp 0 0)

@[rocq_alias cryptis.examples.gen_conn.wp_confirm]
theorem wp_confirm (P : IProp GF) (ps : Params GF) (c : Val) (skI skR : Key .sign)
    (ga : Term) (N : Namespace) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ ctx N ps ∗
        isPublic ga ∗ minted skI ∗ minted skR ∗
        □ (∀ b : Nonce,
          let gb := (int 0).exp b
          let gab := ga.exp b
          let si : SessInfo := ⟨skI, skR, ga, gb, gab⟩
          iprop(termToken si.respShare ↑(connN.@"res") ={⊤}=∗
            ps.initPred skI skR si .init ∗
            ps.initPred skI skR si .resp ∗
            ps.chanInv skI skR si [] [])) ∗
        (failure skI skR ∨ P) }}
      hl(&confirm &c &(encode skR) &(encode (ofNamespace N)) &(encode (ga, Spec.pkey skI)))
    {{ (cs : State), RET encode cs;
      connected ps.chanInv skI skR .resp cs ∗
      (isPublic cs.si.key ∨ P) ∗
      (isPublic cs.si.key ∨ ps.initPred skI skR cs.si .resp) ∗
      releaseToken cs.si.respShare ∗
      termToken cs.si.respShare ((⊤ \ ↑isoDHN) \ ↑connN) }} := by
  iintro %Φ ⟨#Hc, #Hctx, ⟨#Hbase, #Hdh, #Hpred⟩, #Hpga, #HmI, #HmR, #Hmk, HP⟩ Hpost
  ihave ⟨%failed, HP⟩ : iprop(∃ failed : Bool, if failed then failure skI skR else P) $$ [HP]
  · icases HP with (#Hf | HP)
    · iexists true; simp only [↓reduceIte]; iexact Hf
    · iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iexact HP
  ihave #Hfail : iprop(if failed then failure skI skR else True) $$ [HP]
  · cases failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · itrivial
    · iexact HP
  wp_rec
  wp_pures
  wp_bind (&doUntil _)
  iapply wp_frame_wand $$ Hpost
  iapply wp_frame_wand $$ HP
  wp_apply wp_doUntil'
  iintro !>
  wp_pures
  wp_apply wp_responderConfirm c skI skR ga N (connGift ps) connRel (respKeep ps failed) $$ []
  · iframe Hc Hctx Hdh Hpred Hpga HmI HmR
    iintro %b Htok
    icases (termToken_difference (E1 := ↑connN) (by solve_ndisj)).mp $$ Htok with ⟨HtokConn, Htok⟩
    icases (termToken_difference (E1 := ↑chanN) (by unfold chanN; solve_ndisj)).mp $$ HtokConn
      with ⟨HtokChan, HtokConn⟩
    icases (termToken_difference (E1 := ↑(connN.@"res")) (by unfold chanN; solve_ndisj)).mp
      $$ HtokConn with ⟨HtokRes, HtokConn⟩
    icases (termToken_difference (E1 := ↑(connN.@"failed")) (by unfold chanN; solve_ndisj)).mp
      $$ HtokConn with ⟨HtokFailed, HtokConn⟩
    icases (termToken_difference (E1 := ↑(connN.@"released")) (by unfold chanN; solve_ndisj)).mp
      $$ HtokConn with ⟨HtokRel, -⟩
    let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
    imod Hmk $$ %b HtokRes with ⟨HinitI, HinitR, Hinv⟩
    imod counters_alloc ps.chanInv skI skR si $$ HtokChan Hinv with ⟨Hc1, Hc2⟩
    imod termMeta_set failed Std.LawfulSet.subset_refl $$ HtokFailed with #Hst
    imodintro
    isplitl [HinitI Hc1]
    · unfold connGift status
      dsimp only
      iframe HinitI Hc1
      iexists failed; iframe Hst Hfail
    · unfold respKeep releaseToken
      iframe HtokRel Htok Hst HinitR Hc2
  iintro %osi (%rfl | ⟨%b, %rfl, #Hsess, ⟨Hrel, Htok, #Hst, HinitR, Hcnt⟩, Hres⟩)
  · simp only [encode_none]
    ileft; ipureintro; trivial
  · simp only [encode_some]
    let si : SessInfo := ⟨skI, skR, ga, (int 0).exp b, ga.exp b⟩
    ihave #Hown : status si.respShare si $$ []
    · iexists failed; iframe Hst Hfail
    iright
    iexists _
    isplit
    · ipureintro; rfl
    iintro HP Hpost
    wp_pures
    wp_apply wp_allocN (n := 2) _ (by omega) $$ [//] with %ts ⟨Hts, -⟩
    wp_pures
    let cs : State := ⟨si, ts, c, .resp⟩
    ihave HP' : iprop(isPublic si.key ∨ P) $$ [HP]
    · cases failed <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · iright; iexact HP
      · ileft
        ihave #HrelKey := session_release $$ Hsess
        iapply HrelKey
        inext; imodintro; iright; iright; iexact Hst
    imodintro
    have hcs : hl_val((((#ts, &(encode (si.key : Term))), &c), #(0 : Int))) = encode cs := by
      simp [cs, encode]
    dsimp only [si] at hcs
    rw [hcs]
    iapply Hpost $$ %cs
    have hrep : List.replicate (Int.toNat 2) hl_val(#(0 : Int)) =
        [hl_val(#(0 : Nat)), hl_val(#(0 : Nat))] := rfl
    rw [hrep]
    iframe HP' Hrel Htok
    isplitl [Hts Hcnt Hres]
    · unfold connected connSession
      isplit; ipureintro; rfl
      isplit; ipureintro; rfl
      isplit; ipureintro; rfl
      iframe Hbase Hc Hsess Hown
      isplit
      · icases Hres with (#Hcomp | #Hpeer)
        · ileft; iexact Hcomp
        · iright; dsimp only [cs, si, SessInfo.shareOf, Role.swap]; iexact Hpeer
      iexists 0, 0
      iframe Hts
      iright; iexact Hcnt
    · iright; iexact HinitR

#rocq_ignore cryptis.examples.gen_conn.wp_send_fupdN
  "Iris-Lean's HeapLang has no steps_lb; wp_send proves the non-step-indexed spec directly"

omit [CryptisGS GF] [ConnGS GF] [IsoDHGS GF] in
private theorem wp_sent (cs : State) :
    {{ True }} hl(&sent &(encode cs)) {{ RET hl_val(#cs.ts); True }} := by
  iintro %Φ - Hpost
  wp_rec
  simp only [encode]
  wp_pures
  have hloc0 : cs.ts + (0 : Int) = cs.ts := by ext; change cs.ts.n + 0 = cs.ts.n; omega
  rw [hloc0]
  iapply Hpost $$ [//]

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_send]
theorem wp_send (φ : Key .sign → Key .sign → SessInfo → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) (t : Term)
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF) :
    {{ isPublic t ∗ connected ci skI skR rl cs ∗
        (isPublic cs.si.key ∨
          (∀ tsSend tsRecv,
            ▷ chanInvFor ci skI skR cs.si rl tsSend tsRecv ={⊤ \ ↑connN}=∗
            ▷ chanInvFor ci skI skR cs.si rl (tsSend ++ [t]) tsRecv ∗
            ▷ φ skI skR cs.si)) }}
      hl(&send &(encode cs) &(encode t))
    {{ RET hl_val(#()); connected ci skI skR rl cs ∗ (isPublic cs.si.key ∨ φ skI skR cs.si) }} := by
  iintro %Φ ⟨#Hpt, ⟨%hI, %hR, %hrl, #Hbase, #Hc, #Hsess, %n, %m, Hstate, Hcnt⟩, Hupd⟩ Hpost
  subst hI; subst hR; subst hrl
  icases array_cons.mp $$ Hstate with ⟨HsentL, Hstate⟩
  icases array_cons.mp $$ Hstate with ⟨HrecvL, -⟩
  wp_rec
  wp_pures
  wp_apply wp_channel cs $$ [//] with -
  wp_pures
  wp_apply wp_sent cs $$ [//] with -
  wp_pures
  wp_apply wp_sessionKey cs $$ [//] with -
  wp_pures
  wp_cons
  wp_load
  wp_apply HL.wp_tint
  wp_cons
  wp_apply wp_role cs $$ [//] with -
  cases hrl : cs.role <;> simp only [encode]
  all_goals
    wp_apply HL.wp_tint
    wp_cons
    wp_term_of_list
    let msg := connWrapMsg cs.role n t
    have hmsg : Spec.ofList [int (match cs.role with | .init => 1 | .resp => 0), int n, t] = msg := by
      rfl
    have hmsg' : Spec.ofList [int (if cs.role == .init then 1 else 0), int n, t] = msg := by
      simp [msg, connWrapMsg, hrl]
    ihave #Hpmsg : isPublic msg $$ []
    · unfold msg connWrapMsg
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      isplit; · iapply (isPublic_int _).mpr; itrivial
      isplit; · iapply (isPublic_int _).mpr; itrivial
      iexact Hpt
    rw [← hrl]
    ihave HupdRes : iprop(|={⊤}=>
        (isPublic cs.si.key ∨ counters ci cs.si.init cs.si.resp cs.si cs.role (n + 1) m) ∗
        (isPublic cs.si.key ∨ ▷ φ cs.si.init cs.si.resp cs.si) ∗
        (isPublic cs.si.key ∨ connMsgPred cs.si.key msg)) $$ [Hcnt Hupd]
    · icases Hcnt with (#Hfail | Hcnt)
      · imodintro; isplitl []; · ileft; iexact Hfail
        isplitl []; · ileft; iexact Hfail
        · ileft; iexact Hfail
      icases Hupd with (#Hfail | Hupd)
      · imodintro; isplitl []; · ileft; iexact Hfail
        isplitl []; · ileft; iexact Hfail
        · ileft; iexact Hfail
      imod counters_send φ ci cs.si.init cs.si.resp cs.si cs.role n m t
        $$ Hpt Hcnt Hupd with ⟨Hcnt, Hφ, Hmp⟩
      imodintro
      isplitl [Hcnt]; · iright; iexact Hcnt
      isplitl [Hφ]; · iright; iexact Hφ
      · iright; iexact Hmp
    imod HupdRes with ⟨Hcnt, Hφ, #Hmp⟩
    have hmsg_goal : Spec.ofList [int (match cs.role with | .init => 1 | .resp => 0), int n, t] = msg := rfl
    simp only [hrl] at hmsg_goal
    rw [hmsg_goal]
    wp_pures
    wp_apply HL.wp_senc cs.si.key connN msg connMsgPred $$ Hbase [] [] [] []
    · icases Hsess with ⟨#Hsess', -⟩
      iapply session_minted $$ Hsess'
    · iapply isPublic_minted $$ Hpmsg
    · icases Hmp with (#Hfail | #Hmp)
      · ileft; iexact Hfail
      · iright; iintro !>; iexact Hmp
    · iintro !> -; iexact Hpmsg
    iintro %ct #Hpct
    wp_pures
    wp_apply HL.wp_send $$ Hc Hpct
    wp_pures
    wp_load
    wp_pures
    have hsucc : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by omega
    rw [hsucc]
    wp_store
    imodintro
    iapply Hpost
    isplitl [HsentL HrecvL Hcnt]
    · unfold connected
      isplit; ipureintro; rfl
      isplit; ipureintro; rfl
      isplit; ipureintro; rfl
      iframe Hbase Hc Hsess
      iexists (n + 1), m
      isplitl [HsentL HrecvL]
      · rw [array_cons.to_eq, array_cons.to_eq, array_nil.to_eq]
        iframe HsentL HrecvL
      · iexact Hcnt
    · icases Hφ with (#Hfail | Hφ)
      · ileft; iexact Hfail
      · iright; iexact Hφ

omit [IsoDHGS GF] in
private theorem recv_failure_aux
    {ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF}
    {cs : State} {n m : Nat} {P Q : IProp GF} :
    baseCtx -∗ Cryptis.channel cs.chan -∗ connSession cs.role cs.si -∗
    cs.ts ↦ hl_val(#(n : Int)) -∗
    (cs.ts + (1 : Int)) ↦ hl_val(#(m : Int)) -∗
    (isPublic cs.si.key ∨ counters ci cs.si.init cs.si.resp cs.si cs.role n m) -∗
    P -∗
    (⌜hl_val(none()) = hl_val(none())⌝ ∗ connected ci cs.si.init cs.si.resp cs.role cs ∗ P) ∨ Q := by
  iintro #Hbase #Hc #Hsess HsentL HrecvL Hcnt HP
  ileft
  isplit
  · ipureintro; rfl
  isplitr [HP]
  · unfold connected
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    isplit; · ipureintro; rfl
    iframe Hbase Hc Hsess
    iexists n, m
    isplitl [HsentL HrecvL]
    · rw [array_cons.to_eq, array_cons.to_eq, array_nil.to_eq]
      iframe HsentL HrecvL
    · iexact Hcnt
  · iexact HP

set_option hygiene false in
local macro "recv_failure" : tactic => `(tactic|
  ((try wp_pures); (try imodintro);
   iapply recv_failure_aux $$ Hbase Hc Hsess HsentL HrecvL Hcnt Hrecv))

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_recv]
theorem wp_recv (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State)
    (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF) :
    {{ connected ci skI skR rl cs ∗
        (isPublic cs.si.key ∨
          (∀ t tsSend tsRecv,
            ▷ chanInvFor ci skI skR cs.si rl tsSend (t :: tsRecv) ={⊤ \ ↑connN}=∗
            ▷ chanInvFor ci skI skR cs.si rl tsSend tsRecv ∗
            ▷ ▷ φ skI skR cs.si t)) }}
      hl(&recv &(encode cs))
    {{ (t : Term), RET encode t;
      connected ci skI skR rl cs ∗ isPublic t ∗ (isPublic cs.si.key ∨ φ skI skR cs.si t) }} := by
  iintro %Φ ⟨Hconn, Hrecv⟩ Hpost
  ihave #Hc := connected_channel ci skI skR rl cs $$ Hconn
  wp_rec
  wp_apply wp_channel cs $$ [//] with -
  wp_pures
  wp_apply wp_role cs $$ [//] with -
  wp_pures
  wp_apply wp_sessionKey cs $$ [//] with -
  wp_pures
  iapply wp_frame_wand $$ Hpost
  iapply wp_doUntil _ iprop(connected ci skI skR rl cs ∗
      (isPublic cs.si.key ∨
        (∀ t tsSend tsRecv,
          ▷ chanInvFor ci skI skR cs.si rl tsSend (t :: tsRecv) ={⊤ \ ↑connN}=∗
          ▷ chanInvFor ci skI skR cs.si rl tsSend tsRecv ∗
          ▷ ▷ φ skI skR cs.si t))) _ $$ [] [$Hconn $Hrecv]
  iintro !> ⟨⟨%hI, %hR, %hrl, #Hbase, -, #Hsess, %n, %m, Hstate, Hcnt⟩, Hrecv⟩
  subst hI; subst hR; subst hrl
  icases array_cons.mp $$ Hstate with ⟨HsentL, Hstate⟩
  icases array_cons.mp $$ Hstate with ⟨HrecvL, -⟩
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %ct #Hpct
  wp_pures
  wp_rec
  simp only [encode]
  wp_pures
  wp_apply HL.wp_sdec cs.si.key connN ct connMsgPred $$ Hbase Hpct
  isplit
  on_goal 2 => recv_failure
  iintro %t #Hmt #Hinvt #Hst
  wp_pures
  wp_list_of_term ts
  on_goal 2 => recv_failure
  wp_list_match rl' r' msg
  on_goal 2 => recv_failure
  wp_apply HL.wp_toInt
  cases hrl' : Spec.toInt rl' with
  | none =>
    simp only [encode_none]
    wp_expr_simp; recv_failure
  | some rlInt =>
    simp only [encode_some]
    wp_expr_simp; wp_pures
    wp_apply HL.wp_toInt
    cases hr' : Spec.toInt r' with
    | none =>
      simp only [encode_none]
      wp_expr_simp; recv_failure
    | some rInt =>
      simp only [encode_some]
      wp_expr_simp; wp_pures
      have hrl_eq : rl' = int rlInt := Spec.toInt_eq_some_iff.mp hrl'
      have hr_eq : r' = int rInt := Spec.toInt_eq_some_iff.mp hr'
      subst hrl_eq; subst hr_eq
      simp only [Cryptis.encode_int]
      cases hcsrl : cs.role
      all_goals
        wp_pures
        by_cases hne : (match cs.role with | .init => (1 : Int) | .resp => (0 : Int)) = rlInt
        · simp only [hcsrl] at hne
          subst hne
          have hbeq : (hl_val(#(match cs.role with | .init => (1 : Int) | .resp => (0 : Int))) ==
              hl_val(#(match cs.role with | .init => (1 : Int) | .resp => (0 : Int)))) = true := by
            simp [hcsrl]
          simp only [hcsrl] at hbeq
          rw [hbeq]
          wp_pures; rw [← hcsrl]; recv_failure
        · simp only [hcsrl] at hne
          have hbeq : (hl_val(#(match cs.role with | .init => (1 : Int) | .resp => (0 : Int))) ==
              hl_val(#rlInt)) = false := by
            simp only [hcsrl, beq_eq_false_iff_ne, ne_eq]
            intro h; apply hne; injection h with h; injection h
          simp only [hcsrl] at hbeq
          rw [hbeq]
          wp_pures
          wp_load
          wp_pures
          by_cases hm : ((m : Int) = rInt)
          · subst hm
            have hbeq2 : (hl_val(#(m : Int)) == hl_val(#(m : Int))) = true := by simp
            rw [hbeq2]
            wp_pures
            wp_load
            wp_pures
            have hsucc : ((m : Int) + 1) = ((m + 1 : Nat) : Int) := by omega
            rw [hsucc]
            -- Open the invariant BEFORE wp_store so wp_store strips the later on ▷ φ!
            ihave #HsMsg : □ (isPublic cs.si.key → isPublic msg) $$ []
            · iintro !> #Hfail
              ihave #Hpt := Hst $$ Hfail
              simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
              icases Hpt with ⟨-, -, #Hpmsg⟩
              iexact Hpmsg
            rw [← hcsrl]
            ihave HupdRes : iprop(|={⊤}=>
                isPublic msg ∗
                (isPublic cs.si.key ∨ counters ci cs.si.init cs.si.resp cs.si cs.role n (m + 1)) ∗
                (isPublic cs.si.key ∨ ▷ ▷ φ cs.si.init cs.si.resp cs.si msg)) $$ [Hcnt Hrecv]
            · icases Hrecv with (#Hfail | Hrecv)
              · imodintro
                isplitl []; · iapply HsMsg $$ Hfail
                isplitl []; · ileft; iexact Hfail
                · ileft; iexact Hfail
              icases Hinvt with (#Hfail | ⟨%si, %rl'', %m', %t', %hek, %het, #Hpt', #Hsa⟩)
              · imodintro
                isplitl []; · iapply HsMsg $$ Hfail
                isplitl []; · ileft; iexact Hfail
                · ileft; iexact Hfail
              icases Hcnt with (#Hfail | Hcnt)
              · imodintro
                isplitl []; · iapply HsMsg $$ Hfail
                isplitl []; · ileft; iexact Hfail
                · ileft; iexact Hfail
              have hsi : cs.si = si := SessInfo.key_injective hek
              subst hsi
              unfold connWrapMsg at het
              have hlist := Spec.ofList_injective het
              simp only [List.cons.injEq, _root_.and_true] at hlist
              obtain ⟨hrlEq, hmEq, htEq⟩ := hlist
              have hm' : m = m' := by
                have := congrArg Spec.toInt hmEq
                simp only [Spec.toInt, Option.some.injEq] at this
                omega
              subst hm'; subst htEq
              have hrl'' : rl'' = cs.role.swap := by
                have hint := congrArg Spec.toInt hrlEq
                simp only [Spec.toInt, Option.some.injEq] at hint
                cases h1 : rl'' <;> simp_all [Role.swap]
              subst hrl''
              imod counters_recv (fun skI skR si t => iprop(▷ φ skI skR si t)) ci cs.si.init cs.si.resp cs.si cs.role n m msg
                $$ Hcnt Hsa Hrecv with ⟨Hcnt, Hφ⟩
              imodintro
              iframe Hpt'
              isplitl [Hcnt]; · iright; iexact Hcnt
              · iright; iexact Hφ
            imod HupdRes with ⟨#Hpmsg, Hcnt, Hφ⟩
            wp_store
            wp_pures
            imodintro
            iright
            iexists (encode msg)
            isplit
            · ipureintro; rfl
            iintro Hpost
            iapply Hpost $$ %msg
            iframe Hpmsg
            isplitl [HsentL HrecvL Hcnt]
            · unfold connected
              isplit; · ipureintro; rfl
              isplit; · ipureintro; rfl
              isplit; · ipureintro; rfl
              iframe Hbase Hc Hsess
              iexists n, (m + 1)
              isplitl [HsentL HrecvL]
              · rw [array_cons.to_eq, array_cons.to_eq, array_nil.to_eq]
                iframe HsentL HrecvL
              · iexact Hcnt
            · icases Hφ with (#Hfail | Hφ)
              · ileft; iexact Hfail
              · iright; iexact Hφ
          · have hbeq2 : (hl_val(#(m : Int)) == hl_val(#rInt)) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]
              intro h; apply hm; injection h with h; injection h
            rw [hbeq2]
            wp_pures; rw [← hcsrl]; recv_failure

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.gen_conn.wp_free]
theorem wp_free (ci : Key .sign → Key .sign → SessInfo → List Term → List Term → IProp GF)
    (skI skR : Key .sign) (rl : Role) (cs : State) :
    {{ connected ci skI skR rl cs }}
      hl(&free &(encode cs))
    {{ RET hl_val(#()); True }} := by
  iintro %Φ ⟨-, -, -, -, -, -, %n, %m, Hts, -⟩ Hpost
  icases array_cons.mp $$ Hts with ⟨HsentL, Hts⟩
  icases array_cons.mp $$ Hts with ⟨HrecvL, -⟩
  wp_rec
  simp only [encode]
  wp_pures
  wp_free
  wp_pures
  wp_free
  iapply Hpost $$ [//]

end Proofs

end CryptisExamples.GenConn
