module

public import Cryptis
public import Cryptis.Lib.ListMatch
public import CryptisExamples.AList.Impl
public import CryptisExamples.HMQV.Impl

/-! The OPAQUE protocol with HMQV-C.

For each user `uid`, the server stores an OPRF key `k_s`, its long-term key pair `p_s, P_s`,
the client's long-term public key `P_u`, and an envelope encrypting `[p_u, P_u, P_s]` under `rw`,
the OPRF of the password `pw` under `k_s`:

```
U → S : uid, α = H'(pw)^r, X_u
S → U : β = α^k_s, X_s, envelope, A_s
U → S : A_u
```

The client unblinds `β` to `rw` and opens the envelope. Both parties hash the HMQV element into
`K`, and derive the authenticators `A_s` and `A_u` and the session key `SK` from `K` and
`ssid' = H(uid, α)`. -/

@[expose] public section

namespace CryptisExamples.OPAQUE

open Cryptis Iris Iris.HeapLang
open CryptisExamples

/-- The namespace of the protocol. -/
@[rocq_alias cryptis.examples.opaque.opN]
def opN : Namespace := nroot.@"op"

/-- Hash of a term tagged with `opN.@tag`. -/
@[rocq_alias cryptis.examples.opaque._H]
def tagHash (tag : String) : Val := hl_val%
  λ v, &HL.hash (&HL.tag &(encode (Term.ofNamespace (opN.@tag))) v)

/-- Hash of a list of terms tagged with `opN.@tag`. -/
@[rocq_alias cryptis.examples.opaque._H_list]
def tagHashList (tag : String) : Val := hl_val%
  λ v, &(tagHash tag) (&HL.termOfList v)

@[rocq_alias cryptis.examples.opaque.prf]
def prf : String → Val := tagHashList

/-- Hash of a list of terms under the `"H"` tag. -/
@[rocq_alias cryptis.examples.opaque.H]
def H : Val := tagHashList "H"

/-- Hash of a single term under the `"H"` tag. -/
@[rocq_alias cryptis.examples.opaque.H']
def H' : Val := tagHash "H"

/-- Authenticated symmetric encryption for the OPAQUE envelope. -/
@[rocq_alias cryptis.examples.opaque.AuthEnc]
def authEnc : Val := hl_val%
  λ key v, &HL.senc key &(encode (Term.ofNamespace (opN.@"AuthEnc"))) v

/-- Authenticated symmetric decryption for the OPAQUE envelope. -/
@[rocq_alias cryptis.examples.opaque.AuthDec]
def authDec : Val := hl_val%
  λ key v, &HL.sdec key &(encode (Term.ofNamespace (opN.@"AuthEnc"))) v

/-- The generator of the Diffie–Hellman group. -/
@[rocq_alias cryptis.examples.opaque.g]
def g : Term := .int 0

/-- The identity of the Diffie–Hellman group. -/
@[rocq_alias cryptis.examples.opaque.one]
noncomputable def one : Term := .gone

/-- Oblivious pseudorandom function `F_k(x) = H(x, H'(x)^k)`. -/
@[rocq_alias cryptis.examples.opaque.OPRF]
def oprf : Val := hl_val%
  λ k x, &H [x, &HL.texp (&H' x) k]

namespace Client

/-- The client session for user `uid` with password `pw` on channel `c`. -/
@[rocq_alias cryptis.examples.opaque.Client.session]
def session : Val := hl_val%
  λ uid c pw,
    let x_u := &HL.mkNonce #();
    let r := &HL.mkNonce #();
    let α := &HL.texp (&H' pw) r;
    let X_u := &HL.texp &(encode g) x_u;
    let m1 := &HL.termOfList [uid, α, X_u];
    &HL.send c m1;
    bind: m2 := &HL.listOfTerm (&HL.recv c) in
    list_match [β, X_s, envelope, A_s] := m2 in
    let rw := &HL.deriveSEncKey (&H [pw, &HL.texp β (&HL.tinv r)]);
    bind: envelope_dec := &authDec rw envelope in
    bind: list_envelope_dec := &HL.listOfTerm envelope_dec in
    list_match [p_u, P_u, P_s] := list_envelope_dec in
    let K := &H [&(HMQV.hmqvKE opN "d" "e") p_u x_u P_u X_u P_s X_s];
    let ssid' := &H [uid, α];
    let SK := &(prf "SK") [K, ssid'];
    guard: &HL.eqTerm A_s (&(prf "A_s") [K, ssid']) in
    let A_u := &(prf "A_u") [K, ssid'];
    let m3 := A_u;
    &HL.send c m3;
    some(&HL.termOfList [uid, SK])

end Client

namespace Server

/-- The first half of the server session: receive the client's message, look up `uid` in `db`,
send the response, and return the result paired with `(K, ssid')` for `finish`. -/
@[rocq_alias cryptis.examples.opaque.Server.accept]
noncomputable def accept : Val := hl_val%
  λ db c,
    bind: m1 := &HL.listOfTerm (&HL.recv c) in
    list_match [uid, α, X_u] := m1 in
    guard: ~ (&HL.eqTerm X_u &(encode one)) in
    bind: file := &AList.Impure.find db uid in
    bind: file_list := &HL.listOfTerm file in
    list_match [k_s, p_s, P_s, P_u, envelope] := file_list in
    let x_s := &HL.mkNonce #();
    let β := &HL.texp α k_s;
    let X_s := &HL.texp &(encode g) x_s;
    let K := &H [&(HMQV.hmqvKE opN "e" "d") p_s x_s P_s X_s P_u X_u];
    let ssid' := &H [uid, α];
    let SK := &(prf "SK") [K, ssid'];
    let A_s := &(prf "A_s") [K, ssid'];
    let m2 := &HL.termOfList [β, X_s, envelope, A_s];
    &HL.send c m2;
    some((&HL.termOfList [uid, SK], (K, ssid')))

/-- Extract the session result from the state returned by `accept`. -/
@[rocq_alias cryptis.examples.opaque.Server.result]
def result : Val := hl_val% λ st, fst(st)

/-- Receive and verify the client's authenticator `A_u`. -/
@[rocq_alias cryptis.examples.opaque.Server.finish]
def finish : Val := hl_val%
  λ c st,
    let K := fst(snd(st));
    let ssid' := snd(snd(st));
    let m3 := &HL.recv c;
    let A_u := m3;
    guard: &HL.eqTerm A_u (&(prf "A_u") [K, ssid']) in
    some(&result st)

/-- `accept` followed by `finish`. -/
@[rocq_alias cryptis.examples.opaque.Server.session]
noncomputable def session : Val := hl_val%
  λ db c,
    bind: st := &accept db c in
    &finish c st

/-- Create a server password file for `pw`. -/
@[rocq_alias cryptis.examples.opaque.Server.make_file]
def makeFile : Val := hl_val%
  λ pw,
    let k_s := &HL.mkNonce #();
    let rw := &HL.deriveSEncKey (&oprf k_s pw);
    let p_s := &HL.mkNonce #();
    let p_u := &HL.mkNonce #();
    let P_s := &HL.texp &(encode g) p_s;
    let P_u := &HL.texp &(encode g) p_u;
    let envelope := &authEnc rw (&HL.termOfList [p_u, P_u, P_s]);
    &HL.termOfList [k_s, p_s, P_s, P_u, envelope]

end Server

end CryptisExamples.OPAQUE
