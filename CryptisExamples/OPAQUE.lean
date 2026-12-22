module

public import CryptisExamples.OPAQUE.Impl
public import CryptisExamples.OPAQUE.Proofs

/-! The OPAQUE case study.

OPAQUE with HMQV-C in three messages. For each user `uid`, the server stores an OPRF key `k_s`,
its long-term key pair `p_s, P_s`, the client's long-term public key `P_u`, and an envelope that
encrypts `[p_u, P_u, P_s]` under `rw`, the OPRF of the password `pw` under `k_s`:

```
U → S : uid, α = H'(pw)^r, X_u
S → U : β = α^k_s, X_s, envelope, A_s
U → S : A_u
```

The client unblinds `β` to `rw` and opens the envelope. Both parties hash the HMQV element into
`K`, and derive the authenticators `A_s` and `A_u` and the session key `SK` from `K` and
`ssid' = H(uid, α)`. This module gathers the implementation and the specifications of both roles.
The games under `CryptisExamples.OPAQUE.Games` use them to prove agreement, forward secrecy,
resistance to key-compromise impersonation, key independence, offline-guessing resistance, and
OPRF evaluation bounds. -/
