module

public import Cryptis.Primitives
public import Cryptis.Lib.ListMatch

/-! The Needham–Schroeder–Lowe Diffie–Hellman protocol.

An initiator `I` and a responder `R` agree on a session key by exchanging Diffie–Hellman key
shares encrypted under each other's public encryption keys:

```
I → R : {g^a, pkI}@pkR
R → I : {g^a, g^b, pkR, N}@pkI
I → R : {g^b}@pkR
```

The generator `g` is the integer `0`, and `N` tags the use of the protocol that both sides agree
on. The session key is derived by hashing both public keys, both shares and `g^ab`. -/

@[expose] public section

namespace CryptisExamples.NSLDH

open Cryptis Iris Iris.HeapLang

/-- The namespace of the protocol. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dhN]
def nslDHN : Namespace := nroot.@"nsl_dh"

/-- Generate a fresh Diffie–Hellman exponent and its key share `g^a`. -/
@[rocq_alias cryptis.examples.nsl_dh.mk_dh_keys]
def mkDHKeys : Val := hl_val%
  λ _,
    let a := &HL.mkNonce #();
    let ga := &HL.texp (&HL.tint #(0 : Int)) a;
    (a, ga)

/-- Derive a symmetric session key by hashing a tagged session secret. -/
@[rocq_alias cryptis.examples.nsl_dh.session_key]
def sessionKey : Val := hl_val%
  λ secret,
    &HL.deriveSEncKey (&HL.hash (&HL.tag &(encode (Term.ofNamespace (nslDHN.@"key"))) secret))

/-! ### Initiator subroutines -/

/-- Generate a fresh share and send the first message `{g^a, pkI}@pkR`. -/
@[rocq_alias cryptis.examples.nsl_dh.initiator_send_msg1]
def initiatorSendMsg1 : Val := hl_val%
  λ c skI pkR,
    let pkI := &HL.pkey skI;
    let keys := &mkDHKeys #();
    let ga := snd(keys);
    let m1 := &HL.aenc pkR &(encode (Term.ofNamespace (nslDHN.@"m1")))
      (&HL.termOfList [ga, pkI]);
    &HL.send c m1;
    keys

/-- Receive and check the second message `{g^a, g^b, pkR, N}@pkI`, returning `g^b`. -/
@[rocq_alias cryptis.examples.nsl_dh.initiator_recv_msg2]
def initiatorRecvMsg2 : Val := hl_val%
  λ c skI pkR N _a ga,
    bind: m2 := &HL.adec skI &(encode (Term.ofNamespace (nslDHN.@"m2"))) (&HL.recv c) in
    bind: m2 := &HL.listOfTerm m2 in
    list_match [ga', gb, pkR', N'] := m2 in
    guard: &HL.eqTerm ga ga' && &HL.eqTerm pkR pkR' && &HL.eqTerm N N' in
    some(gb)

/-- Send the third message `{g^b}@pkR` and derive the session key. -/
@[rocq_alias cryptis.examples.nsl_dh.initiator_send_msg3]
def initiatorSendMsg3 : Val := hl_val%
  λ c skI pkR a ga gb,
    let pkI := &HL.pkey skI;
    let gab := &HL.texp gb a;
    let secret := &HL.termOfList [pkI, pkR, ga, gb, gab];
    let m3 := &HL.aenc pkR &(encode (Term.ofNamespace (nslDHN.@"m3"))) gb;
    &HL.send c m3;
    &sessionKey secret

/-- The initiator, with secret key `skI`, talking to the responder with public key `pkR` for
the usage tagged `N`. It returns the session key, if the run succeeds. -/
@[rocq_alias cryptis.examples.nsl_dh.initiator]
def initiator : Val := hl_val%
  λ c skI pkR N,
    let keys := &initiatorSendMsg1 c skI pkR;
    let a := fst(keys);
    let ga := snd(keys);
    bind: gb := &initiatorRecvMsg2 c skI pkR N a ga in
    some(&initiatorSendMsg3 c skI pkR a ga gb)

/-! ### Responder subroutines -/

/-- Receive and check the first message `{g^a, pkI}@pkR`, returning `(g^a, pkI)`. -/
@[rocq_alias cryptis.examples.nsl_dh.responder_recv_msg1]
def responderRecvMsg1 : Val := hl_val%
  λ c skR,
    bind: m1 := &HL.adec skR &(encode (Term.ofNamespace (nslDHN.@"m1"))) (&HL.recv c) in
    bind: m1 := &HL.listOfTerm m1 in
    list_match [ga, pkI] := m1 in
    guard: &HL.isAEncKey pkI in
    some((ga, pkI))

/-- Generate a fresh share and send the second message `{g^a, g^b, pkR, N}@pkI`. -/
@[rocq_alias cryptis.examples.nsl_dh.responder_send_msg2]
def responderSendMsg2 : Val := hl_val%
  λ c skR pkI N ga,
    let pkR := &HL.pkey skR;
    let keys := &mkDHKeys #();
    let gb := snd(keys);
    let m2 := &HL.aenc pkI &(encode (Term.ofNamespace (nslDHN.@"m2")))
      (&HL.termOfList [ga, gb, pkR, N]);
    &HL.send c m2;
    keys

/-- Receive and check the third message `{g^b}@pkR`, and derive the session key. -/
@[rocq_alias cryptis.examples.nsl_dh.responder_recv_msg3]
def responderRecvMsg3 : Val := hl_val%
  λ c skR pkI ga b gb,
    let pkR := &HL.pkey skR;
    bind: m3 := &HL.adec skR &(encode (Term.ofNamespace (nslDHN.@"m3"))) (&HL.recv c) in
    guard: &HL.eqTerm m3 gb in
    let gab := &HL.texp ga b;
    let secret := &HL.termOfList [pkI, pkR, ga, gb, gab];
    some(&sessionKey secret)

/-- Listen for a first message. -/
@[rocq_alias cryptis.examples.nsl_dh.responder_listen]
def responderListen : Val := responderRecvMsg1

/-- Send the second message and wait for the third message, returning the session key. -/
@[rocq_alias cryptis.examples.nsl_dh.responder_confirm]
def responderConfirm : Val := hl_val%
  λ c skR pkI N ga,
    let keys := &responderSendMsg2 c skR pkI N ga;
    let b := fst(keys);
    let gb := snd(keys);
    &responderRecvMsg3 c skR pkI ga b gb

/-- The responder, with secret key `skR`, for the usage tagged `N`. It returns the public key of
its peer and the session key, if the run succeeds. -/
@[rocq_alias cryptis.examples.nsl_dh.responder]
def responder : Val := hl_val%
  λ c skR N,
    bind: info := &responderListen c skR in
    let ga := fst(info);
    let pkI := snd(info);
    bind: key := &responderConfirm c skR pkI N ga in
    some((pkI, key))

end CryptisExamples.NSLDH
