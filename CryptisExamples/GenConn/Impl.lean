module

public import CryptisExamples.IsoDH.Impl

/-! Implementation of reliable, ordered, authenticated connections over ISO-DH.

A connection state is a 4-tuple `(counters, session_key, channel, role)` where `counters` is a
2-element array holding the sent and received message sequence numbers. Each message carries its
sender's role and sequence number, encrypted with the session key under `connN`. -/

@[expose] public section

namespace CryptisExamples.GenConn

open Cryptis Iris Iris.HeapLang CryptisExamples.IsoDH

/-- The namespace of the connection layer. -/
@[rocq_alias cryptis.examples.gen_conn.connN]
def connN : Namespace := nroot.@"conn"

@[rocq_alias cryptis.examples.gen_conn.channel]
def channel : Val := hl_val% λ cs, snd(fst(cs))

@[rocq_alias cryptis.examples.gen_conn.sent]
def sent : Val := hl_val% λ cs, fst(fst(fst(cs))) +ₗ #(0 : Int)

@[rocq_alias cryptis.examples.gen_conn.received]
def received : Val := hl_val% λ cs, fst(fst(fst(cs))) +ₗ #(1 : Int)

@[rocq_alias cryptis.examples.gen_conn.session_key]
def sessionKey : Val := hl_val% λ cs, snd(fst(fst(cs)))

@[rocq_alias cryptis.examples.gen_conn.role]
def role : Val := hl_val% λ cs, snd(cs)

@[rocq_alias cryptis.examples.gen_conn.connect]
def connect : Val := hl_val%
  λ c skA pkB N,
    let sk := &doUntil (λ _, &initiator c skA pkB N);
    let counters := allocn(#(2 : Int), #(0 : Int));
    (((counters, sk), c), #(1 : Int))

@[rocq_alias cryptis.examples.gen_conn.listen]
def listen : Val := hl_val%
  λ c, &responderListen c

@[rocq_alias cryptis.examples.gen_conn.confirm]
def confirm : Val := hl_val%
  λ c skB N req,
    let ga := fst(req);
    let pkA := snd(req);
    let sk := &doUntil (λ _, &responderConfirm c skB ga pkA N);
    let counters := allocn(#(2 : Int), #(0 : Int));
    let conn := (((counters, sk), c), #(0 : Int));
    conn

@[rocq_alias cryptis.examples.gen_conn.send]
def send : Val := hl_val%
  λ cs t,
    let c := &channel cs;
    let n := &sent cs;
    let sk := &sessionKey cs;
    let m := &HL.termOfList [&HL.tint (&role cs), &HL.tint (!n), t];
    let m := &HL.senc sk &(encode (Term.ofNamespace connN)) m;
    &HL.send c m;
    n ← !n + #(1 : Int)

@[rocq_alias cryptis.examples.gen_conn.recv]
def recv : Val := hl_val%
  λ cs,
    let c := &channel cs;
    let rl := &role cs;
    let sk := &sessionKey cs;
    &doUntil (λ _,
      let t := &HL.recv c;
      let r := &received cs;
      bind: t := &HL.sdec sk &(encode (Term.ofNamespace connN)) t in
      bind: t := &HL.listOfTerm t in
      list_match [rl', r', t] := t in
      bind: rl' := &HL.toInt rl' in
      bind: r' := &HL.toInt r' in
      guard: (~ (rl = rl')) && (!r = r') in
      r ← !r + #(1 : Int);
      some(t))

@[rocq_alias cryptis.examples.gen_conn.free]
def free : Val := hl_val%
  λ cs,
    let counters := fst(fst(fst(cs)));
    free(counters);
    free(counters +ₗ #(1 : Int))

end CryptisExamples.GenConn
