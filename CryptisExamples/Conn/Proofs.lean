module

public import Iris.BI.BigOp.BigSepList
public import CryptisExamples.Conn.Proofs.Base

/-! Specifications for the `Conn` connection operations. -/

@[expose] public section

namespace CryptisExamples.Conn

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term CryptisExamples.IsoDH

section Proofs

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [GenConn.ConnGS GF]
  [IsoDHGS GF]
local bi (IProp GF)

omit [CryptisGS GF] [GenConn.ConnGS GF] [IsoDHGS GF] in
@[rocq_alias cryptis.examples.conn.wp_channel]
theorem wp_channel (cs : GenConn.State) :
    {{ True }} hl(&GenConn.channel &(encode cs)) {{ RET cs.chan; True }} :=
  GenConn.wp_channel cs

@[rocq_alias cryptis.examples.conn.wp_connect]
theorem wp_connect (P : IProp GF) (c : Val) (skI skR : Key .sign) (N : Namespace)
    (ps : Params GF) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ ctx N ps ∗ minted skI ∗ minted skR ∗
        (GenConn.failure skI skR ∨ P) }}
      hl(&GenConn.connect &c &(encode skI) &(encode (Spec.pkey skR)) &(encode (ofNamespace N)))
    {{ (cs : GenConn.State), RET encode cs;
      connected ps skI skR .init cs ∗
      (isPublic cs.si.key ∨ P) ∗
      GenConn.releaseToken cs.si.initShare ∗
      termToken cs.si.initShare ((⊤ \ ↑isoDHN) \ ↑GenConn.connN) }} := by
  iintro %Φ ⟨#Hc, #Hctx, #HconnCtx, #HmI, #HmR, HP⟩ Hpost
  wp_apply GenConn.wp_connect P c skI skR N (genConnParams ps)
    $$ [$Hc $Hctx $HconnCtx $HmI $HmR $HP] with %cs ⟨Hconn, HP, -, Hrel, Htok⟩
  iapply Hpost $$ %cs
  unfold connected
  dsimp only [genConnParams] at *
  iframe Hconn HP Hrel Htok

omit [GenConn.ConnGS GF] [IsoDHGS GF] in
@[rocq_alias cryptis.examples.conn.wp_listen]
theorem wp_listen (c : Val) :
    {{ Cryptis.channel c ∗ cryptisCtx }}
      hl(&GenConn.listen &c)
    {{ (ga : Term) (skI : Key .sign), RET encode (ga, Spec.pkey skI);
      isPublic ga ∗ minted skI }} :=
  GenConn.wp_listen c

@[rocq_alias cryptis.examples.conn.wp_confirm]
theorem wp_confirm (P : IProp GF) (ps : Params GF) (c : Val) (skI skR : Key .sign)
    (ga : Term) (N : Namespace) :
    {{ Cryptis.channel c ∗ cryptisCtx ∗ ctx N ps ∗
        isPublic ga ∗ minted skI ∗ minted skR ∗
        (GenConn.failure skI skR ∨ P) }}
      hl(&GenConn.confirm &c &(encode skR) &(encode (ofNamespace N)) &(encode (ga, Spec.pkey skI)))
    {{ (cs : GenConn.State), RET encode cs;
      connected ps skI skR .resp cs ∗
      (isPublic cs.si.key ∨ P) ∗
      GenConn.releaseToken cs.si.respShare ∗
      termToken cs.si.respShare ((⊤ \ ↑isoDHN) \ ↑GenConn.connN) }} := by
  iintro %Φ ⟨#Hc, #Hctx, #HconnCtx, #Hpga, #HmI, #HmR, HP⟩ Hpost
  wp_apply GenConn.wp_confirm P (genConnParams ps) c skI skR ga N
    $$ [HP] with %cs ⟨Hconn, HP, -, Hrel, Htok⟩
  · iframe Hc Hctx HconnCtx Hpga HmI HmR HP
    iintro !> %b -
    imodintro
    unfold genConnParams chanInv
    isplit; itrivial; isplit; itrivial; isplit
    · iapply BigSepL.bigSepL_nil.mpr; iempintro
    · iapply BigSepL.bigSepL_nil.mpr; iempintro
  iapply Hpost $$ %cs
  unfold connected
  dsimp only [genConnParams] at *
  iframe Hconn HP Hrel Htok

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.conn.wp_send]
theorem wp_send (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) (t : Term)
    (ps : Params GF) :
    {{ isPublic t ∗ connected ps skI skR rl cs ∗
        (isPublic cs.si.key ∨ ps.msgInv skI skR cs.si rl t) }}
      hl(&GenConn.send &(encode cs) &(encode t))
    {{ RET hl_val(#()); connected ps skI skR rl cs }} := by
  iintro %Φ ⟨#Hpt, Hconn, Hinv⟩ Hpost
  wp_apply GenConn.wp_send (fun _ _ _ => iprop(True)) skI skR rl cs t (chanInv ps)
    $$ [Hconn Hinv] with ⟨Hconn, -⟩
  · iframe Hpt Hconn
    icases Hinv with (#Hfail | Hinv)
    · ileft; iexact Hfail
    · iright
      iintro %tsSend %tsRecv ⟨Hinv1, Hinv2⟩
      imodintro
      cases rl
      · isplitl [Hinv1 Hinv2 Hinv]
        · inext
          dsimp only [GenConn.chanInvFor, chanInv]
          rw [BiEntails.to_eq BigSepL.bigSepL_snoc]
          iframe Hinv1 Hinv2 Hinv
        · inext; itrivial
      · isplitl [Hinv1 Hinv2 Hinv]
        · inext
          dsimp only [GenConn.chanInvFor, chanInv]
          rw [BiEntails.to_eq BigSepL.bigSepL_snoc]
          iframe Hinv1 Hinv2 Hinv
        · inext; itrivial
  iapply Hpost $$ Hconn

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.conn.wp_recv]
theorem wp_recv (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) (ps : Params GF) :
    {{ connected ps skI skR rl cs }}
      hl(&GenConn.recv &(encode cs))
    {{ (t : Term), RET encode t;
      connected ps skI skR rl cs ∗ isPublic t ∗
      (isPublic cs.si.key ∨ ps.msgInv skI skR cs.si rl.swap t) }} := by
  iintro %Φ Hconn Hpost
  wp_apply GenConn.wp_recv (fun skI skR si t => ps.msgInv skI skR si rl.swap t)
    skI skR rl cs (chanInv ps) $$ [Hconn] with %t ⟨Hconn, #Hpt, Hmsg⟩
  · iframe Hconn
    iright
    cases rl
    · iintro %t %tsSend %tsRecv Hinv
      dsimp only [GenConn.chanInvFor, chanInv, Role.swap]
      icases Hinv with ⟨Hinv1, Hinv2⟩
      imodintro
      icases Hinv2 with ⟨Hmsg, Hinv2⟩
      isplitl [Hinv1 Hinv2]; · iframe Hinv1 Hinv2
      inext; iexact Hmsg
    · iintro %t %tsSend %tsRecv Hinv
      dsimp only [GenConn.chanInvFor, chanInv, Role.swap]
      icases Hinv with ⟨Hinv1, Hinv2⟩
      imodintro
      icases Hinv1 with ⟨Hmsg, Hinv1⟩
      isplitl [Hinv1 Hinv2]; · iframe Hinv1 Hinv2
      inext; iexact Hmsg
  iapply Hpost $$ %t
  iframe Hconn Hpt Hmsg

omit [IsoDHGS GF] in
@[rocq_alias cryptis.examples.conn.wp_free]
theorem wp_free (ps : Params GF) (skI skR : Key .sign) (rl : Role) (cs : GenConn.State) :
    {{ connected ps skI skR rl cs }}
      hl(&GenConn.free &(encode cs))
    {{ RET hl_val(#()); True }} :=
  GenConn.wp_free (chanInv ps) skI skR rl cs

end Proofs

end CryptisExamples.Conn
