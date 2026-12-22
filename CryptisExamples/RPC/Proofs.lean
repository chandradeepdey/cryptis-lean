module

public import CryptisExamples.RPC.Proofs.Base

/-! Specifications for the RPC layer: `connect`, `listen`, `confirm`, `call`, `handleGen`,
`handle`, `handleClose`, `select`, `server`, and `close`. -/

@[expose] public section

namespace CryptisExamples.RPC

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

/-- A registered RPC handler closure. -/
@[rocq_alias cryptis.examples.rpc.handler]
structure Handler where
  val : Val

attribute [rocq_alias cryptis.examples.rpc.Handler] Handler.mk
attribute [rocq_alias cryptis.examples.rpc.handler_val] Handler.val

@[rocq_alias cryptis.examples.rpc.repr_handler]
instance : Encode Handler where
  encode h := h.val

theorem encode_handler (h : Handler) : encode h = h.val := rfl

section Proofs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [IsoDHGS GF]
  [GenConn.ConnGS GF] [RPCGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.rpc.wp_connect]
theorem wp_connect (P : IProp GF) (c : Val) (skI skR : Key .sign) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ ctx ∗ minted skI ∗ minted skR ∗
        (GenConn.failure skI skR ∨ P) }}
      hl(&connect &c &(encode skI) &(encode (Spec.pkey skR)))
    {{ (cs : GenConn.State), RET encode cs;
      clientConnected skI skR cs ∗ (GenConn.compromised cs.si ∨ P) }} := by
  iintro %Φ ⟨#Hc, #Hctx, ⟨#Hclose, #HconnCtx⟩, #HmI, #HmR, HP⟩ Hpost
  wp_rec
  wp_pures
  iapply wp_fupd
  wp_apply Conn.wp_connect P c skI skR rpcN connParams $$ [$Hc $Hctx $HconnCtx $HmI $HmR $HP]
    with %cs ⟨Hconn, HP, Hrel, Htok⟩
  imod respPredToken_alloc cs.si (by apply nclose_subseteq'; solve_ndisj)
    $$ Htok with ⟨Ht1, Ht2, -⟩
  icases Conn.connected_isPublic_key_or connParams skI skR .init cs P $$ Hconn Hrel HP
    with ⟨Hconn, Hrel, HP⟩
  imod HP with HP
  imodintro
  iapply Hpost $$ %cs
  unfold clientConnected clientTokens
  iframe Hconn Hrel HP
  iright; iframe Ht1 Ht2

omit [IsoDHGS GF] [GenConn.ConnGS GF] [RPCGS GF] in
@[rocq_alias cryptis.examples.rpc.wp_listen]
theorem wp_listen (c : Val) :
    {{ Cryptis.channel c ∗ cryptisCtx }}
      hl(&listen &c)
    {{ (ga : Term) (skI : Key .sign), RET encode (ga, Spec.pkey skI);
      isPublic ga ∗ minted skI }} := by
  iintro %Φ ⟨#Hc, #Hctx⟩ Hpost
  wp_rec
  wp_apply Conn.wp_listen c $$ [$Hc $Hctx] with %ga %skI ⟨#Hpga, #HmI⟩
  iapply Hpost $$ %ga %skI
  iframe Hpga HmI

@[rocq_alias cryptis.examples.rpc.wp_confirm]
theorem wp_confirm (P : IProp GF) (c : Val) (skI skR : Key .sign) (ga : Term) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ ctx ∗
        isPublic ga ∗ minted skI ∗ minted skR ∗
        (GenConn.failure skI skR ∨ P) }}
      hl(&confirm &c &(encode skR) &(encode (ga, Spec.pkey skI)))
    {{ (cs : GenConn.State), RET encode cs;
      serverConnected skI skR cs ∗ (GenConn.compromised cs.si ∨ P) }} := by
  iintro %Φ ⟨#Hc, #Hctx, ⟨#Hclose, #HconnCtx⟩, #Hpga, #HmI, #HmR, HP⟩ Hpost
  wp_rec
  wp_pures
  iapply wp_fupd
  wp_apply Conn.wp_confirm P connParams c skI skR ga rpcN
    $$ [$Hc $Hctx $HconnCtx $Hpga $HmI $HmR $HP] with %cs ⟨Hconn, Hdis, Hrel, -⟩
  icases Conn.connected_isPublic_key_or connParams skI skR .resp cs P $$ Hconn Hrel Hdis
    with ⟨Hconn, Hrel, Hdis⟩
  imod Hdis with Hdis
  imodintro
  iapply Hpost $$ %cs
  unfold serverConnected
  iframe Hconn Hrel Hdis

@[rocq_alias cryptis.examples.rpc.wp_call_gen]
theorem wp_callGen (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF)
    (skI skR : Key .sign) (cs : GenConn.State) (t : Term) :
    {{ cryptisCtx ∗ ctx ∗ isPublic t ∗
        rpcPred N φ ψ ∗
        connected skI skR .init cs ∗
        clientTokens cs ∗
        (isPublic cs.si.key ∨ φ skI skR cs.si t) }}
      hl(&call &(encode cs) &(encode (ofNamespace N)) &(encode t))
    {{ (t' : Term), RET encode t';
      connected skI skR .init cs ∗
      clientTokens cs ∗
      (isPublic cs.si.key ∨ ψ skI skR cs.si t t') ∗
      isPublic t' }} := by
  iintro %Φ ⟨#Hctx, ⟨#Hclose, #HconnCtx⟩, #Hpt, #HN, Hconn, HrespPred, Hinv⟩ Hpost
  imod (show ⊢ (clientTokens cs -∗
      (isPublic cs.si.key ∨ φ skI skR cs.si t) ==∗
      (isPublic cs.si.key ∨ respPredToken cs.si N t) ∗
      (isPublic cs.si.key ∨ respPredToken cs.si N t ∗ φ skI skR cs.si t)) by
    iintro (#Hfail | ⟨Ht1, Ht2⟩) Hinv
    · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
    · imod respPredToken_update cs.si N t rpcN rpcN (int 0) (int 0) $$ Ht1 Ht2 with ⟨Ht1, Ht2⟩
      icases Hinv with (#Hfail | Hinv)
      · imodintro; isplitr; ileft; iexact Hfail; ileft; iexact Hfail
      · imodintro
        isplitl [Ht1]; · iright; iexact Ht1
        · iright; iframe Ht2 Hinv) $$ HrespPred Hinv with ⟨HrespPred, Hinv⟩
  wp_rec
  wp_pures
  wp_tag
  wp_apply Conn.wp_send skI skR .init cs (Spec.tag (ofNamespace N) t) connParams $$ [Hconn Hinv]
    with Hconn
  · isplit
    · iapply (isPublic_tag _ _).mpr; iexact Hpt
    isplitl [Hconn]; · iexact Hconn
    icases Hinv with (#Hfail | ⟨Ht2, Hφ⟩)
    · ileft; iexact Hfail
    · iright
      iexists N, t, φ, ψ
      iframe HN Hφ Ht2
      ipureintro; rfl
  wp_pures
  iapply wp_fupd
  wp_apply GenConn.wp_recv
    (fun skI skR si t' => iprop(respPredToken si N t ∗ respPredToken si N t ∗ ψ skI skR si t t'))
    skI skR .init cs (Conn.chanInv connParams) $$ [Hconn HrespPred] with %t' ⟨Hconn, #Hpt', Hres⟩
  · isplitl [Hconn]; · iexact Hconn
    icases HrespPred with (#Hfail | Ht1)
    · ileft; iexact Hfail
    · iright
      iintro %t' %tsSend %tsRecv Hinv
      dsimp only [GenConn.chanInvFor, Conn.chanInv, connParams]
      icases Hinv with ⟨Hinv1, Hinv2⟩
      icases Hinv2 with ⟨Hmsg, Hinv2⟩
      imodintro
      isplitl [Hinv1 Hinv2]; · iframe Hinv1 Hinv2
      inext
      icases Hmsg with ⟨%N', %t0, %φ', %ψ', #HN', Hψ', Ht2⟩
      ihave ⟨%hN, %ht0⟩ := respPredToken_agree cs.si N N' t t0 $$ Ht1 Ht2
      subst hN; subst ht0
      icases rpcPred_agree N φ φ' ψ ψ' $$ HN HN' with ⟨-, #Hψeq⟩
      inext
      ispecialize Hψeq $$ %skI %skR %cs.si %t %t'
      iframe Ht1 Ht2
      irewrite [Hψeq]
      · exact OFE.id_ne
      iexact Hψ'
  icases Hres with (#Hfail | ⟨Ht1, Ht2, Hψ⟩)
  · imodintro
    iapply Hpost $$ %t'
    iframe Hconn Hpt'
    isplitr; · ileft; iexact Hfail
    · ileft; iexact Hfail
  · imod respPredToken_update cs.si rpcN (int 0) N N t t $$ Ht1 Ht2 with ⟨Ht1, Ht2⟩
    imodintro
    iapply Hpost $$ %t'
    iframe Hconn Hpt'
    isplitl [Ht1 Ht2]; · iright; iframe Ht1 Ht2
    · iright; iexact Hψ

@[rocq_alias cryptis.examples.rpc.wp_call]
theorem wp_call (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF)
    (skI skR : Key .sign) (cs : GenConn.State) (t : Term) :
    {{ cryptisCtx ∗ ctx ∗ isPublic t ∗
        rpcPred N φ ψ ∗
        clientConnected skI skR cs ∗
        (GenConn.compromised cs.si ∨ φ skI skR cs.si t) }}
      hl(&call &(encode cs) &(encode (ofNamespace N)) &(encode t))
    {{ (t' : Term), RET encode t';
      clientConnected skI skR cs ∗
      (GenConn.compromised cs.si ∨ ψ skI skR cs.si t t') ∗
      isPublic t' }} := by
  iintro %Φ ⟨#Hctx, #HrpcCtx, #Hpt, #HN, ⟨Hconn, Hrel, Htok⟩, Hinv⟩ Hpost
  iapply wp_fupd
  wp_apply wp_callGen N φ ψ skI skR cs t $$ [Hconn Htok Hinv] with %t' ⟨Hconn, Htok, Hres, #Hpt'⟩
  · iframe Hctx HrpcCtx Hpt HN Hconn Htok
    icases Hinv with (#Hcomp | Hφ)
    · ileft; iapply GenConn.compromised_isPublic $$ Hcomp
    · iright; iexact Hφ
  icases Conn.connected_isPublic_key_or connParams skI skR .init cs (ψ skI skR cs.si t t')
    $$ Hconn Hrel Hres with ⟨Hconn, Hrel, Hres⟩
  imod Hres with Hres
  imodintro
  iapply Hpost $$ %t'
  unfold clientConnected
  iframe Hconn Hrel Htok Hres Hpt'

/-- Well-formedness of an RPC handler `h` maintaining server invariant `Φ`. -/
@[rocq_alias cryptis.examples.rpc.wf_handler]
noncomputable def wfHandler (Φ : IProp GF) (skI skR : Key .sign) (cs : GenConn.State)
    (h : Handler) : IProp GF :=
  iprop(□ ∀ (t : Term),
    {{ isPublic t ∗
        (isPublic cs.si.key ∨ rpcMsgPred skI skR cs.si .init t) ∗
        serverConnected skI skR cs ∗
        Φ }}
      hl(&(encode h) &(encode cs) &(encode t))
    {{ (ob : Option Bool), RET encode ob;
      match ob with
      | some true => Φ ∗ serverConnected skI skR cs
      | some false => Φ ∗ isPublic cs.si.key
      | none => Φ ∗ serverConnected skI skR cs ∗
          (isPublic cs.si.key ∨ rpcMsgPred skI skR cs.si .init t) }})

@[rocq_alias cryptis.examples.rpc.persistent_wf_handler]
instance wfHandler_persistent (Φ : IProp GF) (skI skR : Key .sign) (cs : GenConn.State)
    (h : Handler) : Persistent (wfHandler (GF := GF) Φ skI skR cs h) := by
  unfold wfHandler; infer_instance

@[rocq_alias cryptis.examples.rpc.wp_handle_gen]
theorem wp_handleGen (Φ : IProp GF) (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF)
    (skI skR : Key .sign) (cs : GenConn.State) (f : Val) :
    {{ rpcPred N φ ψ ∗ ctx ∗
        □ (∀ t : Term,
          {{ ▷ isPublic t ∗
              ▷ (GenConn.compromised cs.si ∨ φ skI skR cs.si t) ∗
              GenConn.releaseToken cs.si.respShare ∗
              Φ }}
            hl(&f &(encode t))
          {{ (ores : Option (Bool × Term)), RET encode ores;
            (match ores with
            | some (cont, t') =>
              isPublic t' ∗
              if cont then
                (isPublic cs.si.key ∨ ψ skI skR cs.si t t') ∗
                GenConn.releaseToken cs.si.respShare
              else isPublic cs.si.key ∨ GenConn.releasedSession cs.si
            | none => GenConn.releaseToken cs.si.respShare) ∗ Φ }}) }}
      hl(&handleGen &(encode (ofNamespace N)) &f)
    {{ (h : Handler), RET encode h; wfHandler Φ skI skR cs h }} := by
  iintro %Ξ ⟨#HN, ⟨#Hclose, #HconnCtx⟩, #Hwp⟩ Hpost
  wp_rec
  wp_pures
  imodintro
  iapply Hpost $$ %⟨_⟩
  unfold wfHandler
  iintro !> %t %Ξ !> ⟨#Hpt, Hinvt, ⟨Hconn, Hrel⟩, Hinv⟩ Hpost
  rw [encode_handler]
  wp_pures
  wp_untag t
  on_goal 2 =>
    wp_pures
    imodintro
    iapply Hpost $$ %none
    dsimp only
    unfold serverConnected
    iframe Hinv Hconn Hrel Hinvt
  wp_pures
  have hpt : isPublic (GF := GF) (Spec.tag (ofNamespace N) t) = isPublic t :=
    (isPublic_tag N t).to_eq
  rw [hpt]
  ihave ⟨Hconn, Hrel, HtokOpt, Hinvt'⟩ : iprop(
      connected skI skR .resp cs ∗
      GenConn.releaseToken cs.si.respShare ∗
      (isPublic cs.si.key ∨ respPredToken cs.si N t) ∗
      ▷ (GenConn.compromised cs.si ∨ φ skI skR cs.si t)) $$ [Hconn Hrel Hinvt]
  · icases Hinvt with (#Hfail | ⟨%N', %t', %φ', %ψ', %he, #HN', Hφ', Htok⟩)
    · icases Conn.connected_isPublic_key_or connParams skI skR .resp cs iprop(False)
        $$ Hconn Hrel [Hfail] with ⟨Hconn, Hrel, Hcomp⟩
      · ileft; iexact Hfail
      iframe Hconn Hrel
      isplitr; · ileft; iexact Hfail
      · ihave Hcomp' := except0_into_later $$ Hcomp
        inext
        icases Hcomp' with (Hc | ⟨⟩)
        ileft; iexact Hc
    · have ⟨hN, ht⟩ := Spec.tag_inj.mp he
      have hN' : N = N' := ofNamespace_injective hN
      subst hN'; subst ht
      icases rpcPred_agree N φ φ' ψ ψ' $$ HN HN' with ⟨#Hφeq, -⟩
      iframe Hconn Hrel
      isplitl [Htok]; · iright; iexact Htok
      · inext
        iright
        ispecialize Hφeq $$ %skI %skR %cs.si %t
        irewrite [Hφeq]
        · exact OFE.id_ne
        iexact Hφ'
  wp_apply Hwp $$ %t [$Hinv $Hrel Hinvt'] with %ores ⟨Hres, Hinv⟩
  · isplit; · inext; iexact Hpt
    iexact Hinvt'
  cases ores with
  | none =>
    simp only [encode_none]
    wp_expr_simp; wp_pures
    imodintro
    iapply Hpost $$ %(some true)
    dsimp only
    unfold serverConnected
    iframe Hinv Hconn Hres
  | some p =>
    obtain ⟨cont, t'⟩ := p
    simp only [encode_some, encode_prod]
    wp_expr_simp; wp_pures
    icases Hres with ⟨#Hpt', Hinvt'⟩
    ihave #Hsess := Conn.connected_releasedSession connParams skI skR .resp cs $$ Hconn
    ihave ⟨Hinvt', Hrel⟩ : iprop(
        (if cont then isPublic cs.si.key ∨ ψ skI skR cs.si t t' else isPublic cs.si.key) ∗
        (if cont then GenConn.releaseToken cs.si.respShare else isPublic cs.si.key)) $$ [Hinvt']
    · cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · icases Hinvt' with (#Hpk | #HrelS)
        · iframe Hpk
        · ihave #Hpk : isPublic cs.si.key $$ []
          · iapply Hsess; inext; iexact HrelS
          iframe Hpk
      · iexact Hinvt'
    wp_apply Conn.wp_send skI skR .resp cs t' connParams $$ [Hconn HtokOpt Hinvt'] with Hconn
    · iframe Hpt' Hconn
      icases HtokOpt with (#Hfail | Htok)
      · ileft; iexact Hfail
      · cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · ileft; iexact Hinvt'
        · icases Hinvt' with (#Hfail | Hψ)
          · ileft; iexact Hfail
          · iright; iexists N, t, φ, ψ; iframe HN Hψ Htok
    wp_pures
    cases cont <;> simp only [Bool.false_eq_true, ↓reduceIte, encode_bool] <;> wp_expr_simp
    · wp_pures
      wp_apply Conn.wp_free connParams skI skR .resp cs $$ Hconn with -
      wp_pures
      imodintro
      iapply Hpost $$ %(some false)
      dsimp only
      iframe Hinv Hrel
    · wp_pures
      imodintro
      iapply Hpost $$ %(some true)
      dsimp only
      unfold serverConnected
      iframe Hinv Hconn Hrel

@[rocq_alias cryptis.examples.rpc.wp_handle]
theorem wp_handle (Φ : IProp GF) (N : Namespace)
    (φ : Key .sign → Key .sign → SessInfo → Term → IProp GF)
    (ψ : Key .sign → Key .sign → SessInfo → Term → Term → IProp GF)
    (skI skR : Key .sign) (cs : GenConn.State) (f : Val) :
    {{ rpcPred N φ ψ ∗ ctx ∗
        □ (∀ t : Term,
          {{ ▷ isPublic t ∗
              ▷ (GenConn.compromised cs.si ∨ φ skI skR cs.si t) ∗
              Φ }}
            hl(&f &(encode t))
          {{ (ot' : Option Term), RET encode ot';
            (match ot' with
            | some t' => isPublic t' ∗ (GenConn.compromised cs.si ∨ ψ skI skR cs.si t t')
            | none => True) ∗ Φ }}) }}
      hl(&handle &(encode (ofNamespace N)) &f)
    {{ (h : Handler), RET encode h; wfHandler Φ skI skR cs h }} := by
  iintro %Ξ ⟨#HN, #Hctx, #Hwp⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_handleGen Φ N φ ψ skI skR cs _ $$ [] with %h #Hh
  · iframe HN Hctx
    iintro !> %t %Ξ' !> ⟨#Hpt, Hinvt, Hrel, Hinv⟩ Hpost'
    wp_pures
    wp_apply Hwp $$ %t [$Hpt $Hinvt $Hinv] with %ot' ⟨Hot', Hinv⟩
    cases ot' with
    | none =>
      simp only [encode_none]
      wp_expr_simp; wp_pures
      imodintro
      iapply Hpost' $$ %none
      iframe Hrel Hinv
    | some t' =>
      simp only [encode_some]
      wp_expr_simp; wp_pures
      imodintro
      iapply Hpost' $$ %(some (true, t'))
      simp only [↓reduceIte]
      icases Hot' with ⟨#Hpt', (Hcomp | Hψ)⟩
      · iframe Hpt' Hrel Hinv
        ileft; iapply GenConn.compromised_isPublic $$ Hcomp
      · iframe Hpt' Hrel Hinv
        iright; iexact Hψ
  iapply Hpost $$ %h
  iexact Hh

@[rocq_alias cryptis.examples.rpc.wp_handle_close]
theorem wp_handleClose (Φ : IProp GF) (skI skR : Key .sign) (cs : GenConn.State) :
    {{ ctx }}
      handleClose
    {{ (h : Handler), RET encode h; wfHandler Φ skI skR cs h }} := by
  iintro %Ξ ⟨#Hclose, #HconnCtx⟩ Hpost
  unfold handleClose
  wp_pures
  wp_apply wp_handleGen Φ (rpcN.@"close")
    (fun _ _ si _ => GenConn.released si.initShare)
    (fun _ _ _ _ _ => iprop(False))
    skI skR cs _ $$ [] with %h #Hh
  · unfold ctx
    iframe Hclose HconnCtx
    iintro !> %t %Ξ' !> ⟨#Hpt, #Hinvt, Hrel, Hinv⟩ Hpost'
    imod GenConn.release cs.si.respShare $$ Hrel with #HrelR
    wp_pures
    wp_apply HL.wp_tint
    wp_pures
    imodintro
    iapply Hpost' $$ %(some (false, int 0))
    iframe Hinv
    isplit
    · iapply (isPublic_int 0).mpr; itrivial
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hinvt with (#Hcomp | #HrelI)
      · ileft; iapply GenConn.compromised_isPublic $$ Hcomp
      · iright; unfold GenConn.releasedSession; isplit; iexact HrelI; iexact HrelR
  iapply Hpost $$ %h
  iexact Hh

@[rocq_alias cryptis.examples.rpc.wp_select]
theorem wp_select (Φ : IProp GF) (skI skR : Key .sign) (cs : GenConn.State)
    (handlers : List Handler) :
    {{ ctx ∗ serverConnected skI skR cs ∗ Φ ∗
        [∗list] h ∈ handlers, wfHandler Φ skI skR cs h }}
      hl(&select &(encode cs) &(encode handlers))
    {{ (ob : Option Bool), RET encode ob;
      match ob with
      | some false => Φ ∗ isPublic cs.si.key
      | _ => Φ ∗ serverConnected skI skR cs }} := by
  iintro %Ψ ⟨#Hctx, ⟨Hconn, Hrel⟩, Hinv, #Hhandlers⟩ Hpost
  wp_rec
  wp_pures
  wp_apply Conn.wp_recv skI skR .resp cs connParams $$ Hconn with %m ⟨Hconn, #Hpm, Hinvm⟩
  unfold handleClose
  wp_expr_simp
  wp_pures
  wp_apply wp_handleGen Φ (rpcN.@"close")
    (fun _ _ si _ => GenConn.released si.initShare)
    (fun _ _ _ _ _ => iprop(False))
    skI skR cs _ $$ [] with %h #Hh
  · icases Hctx with ⟨#Hclose, #HconnCtx⟩
    unfold ctx
    iframe Hclose HconnCtx
    iintro !> %t %Ξ' !> ⟨#Hpt, #Hinvt, Hrel, Hinv⟩ Hpost'
    imod GenConn.release cs.si.respShare $$ Hrel with #HrelR
    wp_pures
    wp_apply HL.wp_tint
    wp_pures
    imodintro
    iapply Hpost' $$ %(some (false, int 0))
    iframe Hinv
    isplit
    · iapply (isPublic_int 0).mpr; itrivial
    · simp only [Bool.false_eq_true, ↓reduceIte]
      icases Hinvt with (#Hcomp | #HrelI)
      · ileft; iapply GenConn.compromised_isPublic $$ Hcomp
      · iright; unfold GenConn.releasedSession; isplit; iexact HrelI; iexact HrelR
  wp_apply Cryptis.wp_cons h handlers
  wp_pures
  iapply wp_wand $$ [Hconn Hrel Hinv Hinvm] [Hpost]
  · iapply wp_scanList (wfHandler Φ skI skR cs)
      (fun v => iprop(∃ ob : Option Bool, ⌜v = encode ob⌝ ∗
        match ob with
        | some true => Φ ∗ serverConnected skI skR cs
        | some false => Φ ∗ isPublic cs.si.key
        | none => Φ ∗ serverConnected skI skR cs ∗
            (isPublic cs.si.key ∨ rpcMsgPred skI skR cs.si .init m)))
      _ (h :: handlers) $$ [] [Hconn Hrel Hinv Hinvm]
    · unfold wfHandler
      iintro !> %h' %Ψ' !> ⟨⟨%ob, %heq, Hst⟩, #Hwf⟩ Hpost'
      cases ob with
      | some b =>
        cases b <;> simp only [encode_some] at heq <;> exact absurd heq (by decide)
      | none =>
        icases Hst with ⟨Hinv, Hserv, Hinvm⟩
        wp_pures
        wp_apply Hwf $$ %m [$Hpm $Hinvm $Hserv $Hinv] with %ob Hres
        cases ob with
        | none =>
          iapply Hpost' $$ %none
          iexists none
          isplit; · ipureintro; rfl
          iexact Hres
        | some b =>
          have heqb : encode (some b) = encode (some hl_val(#b)) := by
            simp [encode_some, encode_bool]
          rw [heqb]
          iapply Hpost' $$ %(some hl_val(#b))
          iexists (some b)
          isplit; · ipureintro; exact heqb.symm
          cases b <;> iexact Hres
    · isplitl [Hinv Hconn Hrel Hinvm]
      · iexists none
        dsimp only
        unfold serverConnected
        iframe Hinv Hconn Hrel
        isplit; · ipureintro; rfl
        icases Hinvm with (#H1 | H2)
        · ileft; iexact H1
        · iright
          iapply (show rpcMsgPred skI skR cs.si Role.resp.swap m ⊢
            rpcMsgPred skI skR cs.si .init m from .rfl) $$ H2
      · rw [BigSepL.bigSepL_cons.to_eq]; iframe Hh Hhandlers
  · iintro %v ⟨%ob, %rfl, H⟩
    iapply Hpost $$ %ob
    cases ob with
    | none => dsimp only; icases H with ⟨H1, H2, -⟩; iframe H1 H2
    | some b => cases b <;> iexact H

@[rocq_alias cryptis.examples.rpc.wp_server]
theorem wp_server (Φ : IProp GF) (skI skR : Key .sign) (cs : GenConn.State)
    (handlers : List Handler) :
    {{ ctx ∗ serverConnected skI skR cs ∗ Φ ∗
        [∗list] h ∈ handlers, wfHandler Φ skI skR cs h }}
      hl(&server &(encode cs) &(encode handlers))
    {{ RET hl_val(#()); isPublic cs.si.key ∗ Φ }} := by
  iintro %Ψ ⟨#Hctx, Hconn, Hinv, #Hhandlers⟩ Hpost
  iloeb as IH generalizing Hconn Hinv Hpost
  wp_rec
  wp_pures
  wp_apply wp_select Φ skI skR cs handlers $$ [$Hctx $Hconn $Hinv $Hhandlers] with %ob H
  wp_pures
  cases ob with
  | none =>
    simp only [encode_none]
    wp_expr_simp; wp_pures
    icases H with ⟨Hinv, Hconn⟩
    iapply IH $$ Hconn Hinv Hpost
  | some b =>
    simp only [encode_some, encode_bool]
    wp_expr_simp; wp_pures
    cases b
    · wp_pures
      imodintro
      icases H with ⟨Hinv, #Hpk⟩
      iapply Hpost
      iframe Hpk Hinv
    · wp_pures
      icases H with ⟨Hinv, Hconn⟩
      iapply IH $$ Hconn Hinv Hpost

@[rocq_alias cryptis.examples.rpc.wp_close]
theorem wp_close (skI skR : Key .sign) (cs : GenConn.State) :
    {{ cryptisCtx ∗ ctx ∗ clientConnected skI skR cs }}
      hl(&close &(encode cs))
    {{ RET hl_val(#()); isPublic cs.si.key }} := by
  iintro %Φ ⟨#Hctx, ⟨#Hclose, #HconnCtx⟩, ⟨Hconn, Hrel, Htok⟩⟩ Hpost
  imod GenConn.release cs.si.initShare $$ Hrel with #HrelI
  wp_rec
  wp_pures
  wp_apply HL.wp_tint
  wp_apply wp_callGen (rpcN.@"close")
    (fun _ _ si _ => GenConn.released si.initShare)
    (fun _ _ _ _ _ => iprop(False))
    skI skR cs (int 0) $$ [Hconn Htok] with %t' ⟨Hconn, -, (#Hpk | ⟨⟩), -⟩
  · unfold ctx
    iframe Hctx Hclose HconnCtx Hconn Htok
    isplit; · iapply (isPublic_int 0).mpr; itrivial
    · iright; iexact HrelI
  wp_pures
  wp_apply Conn.wp_free connParams skI skR .init cs $$ Hconn with -
  iapply Hpost $$ Hpk

end Proofs

end CryptisExamples.RPC
