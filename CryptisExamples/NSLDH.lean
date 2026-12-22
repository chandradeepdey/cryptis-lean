module

public import CryptisExamples.NSLDH.Impl
public import CryptisExamples.NSLDH.Proofs

/-! The Needham–Schroeder–Lowe Diffie–Hellman case study.

An initiator `I` and a responder `R` agree on a session key by exchanging Diffie–Hellman key
shares encrypted under each other's public keys:

```
I → R : {g^a, pkI}@pkR
R → I : {g^a, g^b, pkR, N}@pkI
I → R : {g^b}@pkR
```

`N` tags the use of the protocol, and the session key is derived by hashing both public keys, both
shares and `g^ab`. This module gathers the implementation and the specifications of both roles;
the secrecy game is in `CryptisExamples.NSLDH.Game`. -/
