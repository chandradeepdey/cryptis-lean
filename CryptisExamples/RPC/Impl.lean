module

public import CryptisExamples.GenConn.Impl

/-! Implementation of an RPC layer over `Conn`.

Clients invoke `call cs N t` to send a tagged request and wait for a response. Servers run
`server cs handlers` which loops over `select`, dispatching incoming requests to `handle_close`
or one of the registered handlers. -/

@[expose] public section

namespace CryptisExamples.RPC

open Cryptis Iris Iris.HeapLang CryptisExamples.GenConn

/-- The namespace of the RPC layer. -/
@[rocq_alias cryptis.examples.rpc.rpcN]
def rpcN : Namespace := nroot.@"rpc"

@[rocq_alias cryptis.examples.rpc.connect]
def connect : Val := hl_val%
  λ c skA pkB, &GenConn.connect c skA pkB &(encode (Term.ofNamespace rpcN))

@[rocq_alias cryptis.examples.rpc.listen]
def listen : Val := hl_val%
  λ c, &GenConn.listen c

@[rocq_alias cryptis.examples.rpc.confirm]
def confirm : Val := hl_val%
  λ c skB req, &GenConn.confirm c skB &(encode (Term.ofNamespace rpcN)) req

@[rocq_alias cryptis.examples.rpc.call]
def call : Val := hl_val%
  λ cs N t,
    &GenConn.send cs (&HL.tag N t);
    &GenConn.recv cs

@[rocq_alias cryptis.examples.rpc.handle_gen]
def handleGen : Val := hl_val%
  λ N f cs t,
    bind: t := &HL.untag N t in
    match f t with
    | injl(_) => some(#true)
    | injr(res) =>
      let cont := fst(res);
      let res := snd(res);
      &GenConn.send cs res;
      (if cont then #() else &GenConn.free cs);
      some(cont)

@[rocq_alias cryptis.examples.rpc.handle]
def handle : Val := hl_val%
  λ N f,
    &handleGen N (λ t,
      match f t with
      | injl(_) => none()
      | injr(res) => some((#true, res)))

@[rocq_alias cryptis.examples.rpc.close]
def close : Val := hl_val%
  λ cs,
    &call cs &(encode (Term.ofNamespace (rpcN.@"close"))) (&HL.tint #(0 : Int));
    &GenConn.free cs

@[rocq_alias cryptis.examples.rpc.handle_close]
def handleClose : Exp := hl%
  &handleGen &(encode (Term.ofNamespace (rpcN.@"close"))) (λ _, some((#false, &HL.tint #(0 : Int))))

@[rocq_alias cryptis.examples.rpc.select]
def select : Val := hl_val%
  λ cs handlers,
    let m := &GenConn.recv cs;
    let handlers := &handleClose :: handlers;
    &scanList (λ handler, handler cs m) handlers

@[rocq_alias cryptis.examples.rpc.server]
def server : Val := hl_val%
  rec loop cs handlers :=
    let res := &select cs handlers;
    match res with
    | injl(_) => loop cs handlers
    | injr(cont) => if cont then loop cs handlers else #()

end CryptisExamples.RPC
