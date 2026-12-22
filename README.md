# Cryptis in Lean: Cryptographic Reasoning in Separation Logic

[Cryptis](https://github.com/arthuraa/cryptis) is a separation logic for proving cryptographic
protocols correct against a Dolev-Yao-style symbolic attacker. This repository is its Lean port,
built on [Iris-Lean](https://github.com/leanprover-community/iris-lean) and
[Mathlib](https://github.com/leanprover-community/mathlib4). It covers the core library and all
case studies of Cryptis outside the Actris-based session library. [PORTING.md](PORTING.md) relates
every Rocq file to its Lean module, describes the conventions and design of the port, and lists the
Iris-Lean deficiencies that Cryptis works around.

## Core library

In the `Cryptis` directory you will find:

- `Lib/*`: Multisets, finite functions, signed multisets, multivariate polynomials, rational
  functions, free vectors, polynomial restriction, encodings of Lean data as HeapLang values,
  HeapLang list programs, ghost state indexed by namespaces and attached to ghost names, mutable
  term sets, literal-evaluation rules for WP tactics, and the adequacy of total WPs.
- `Lib/DH`: Diffie–Hellman key shares and secret-exponent lemmas.
- `Core/PreTerm/*`, `Core/Term/*`: Cryptographic terms, with rational-function exponents and
  free-module Diffie–Hellman values in normal form; the field of exponents acting on the
  Diffie–Hellman vector space; sizes, nonces, subterms, presentations, and message functions
  (`Spec`).
- `Core/Minted`, `Core/TermMeta`, `Core/Public`: Minted terms, meta data attached to terms, and
  the predicate `isPublic`, which says that the attacker may know a term.
- `Logic`, `Role`: The ghost state of Cryptis and its invariant, and the roles of a session.
- `Primitives/*`: HeapLang functions for manipulating cryptographic terms, encryption,
  signatures and network channels, with their specifications. Definition of the attacker.
- `Tactics`: Tactics for symbolically executing the HeapLang functions on terms.
- `Adequacy`: A program verified against the Cryptis invariant is safe when run against the
  attacker.
- `Upstream/*`: Generic additions to Iris-Lean, meant to be upstreamed.

## Case studies

In the `CryptisExamples` directory you will find:

- `AgreementLib`, `AList`: Shared ledgers, session runners, list checks, and term-keyed association
  lists for case studies.
- `ChallengeResponse`, `Permanent`, `Counter`, `NSLAuth`, `NSLSecr`: Small standalone protocols
  illustrating signatures, persistent state, monotonic counters, and Needham–Schroeder–Lowe
  authentication and secrecy.
- `NSL`, `NSLDH`, `IsoDH`: Needham–Schroeder–Lowe (public-key and Diffie–Hellman) and signed
  ISO-DH key-exchange protocols, each with a secrecy game.
- `HMQV`, `OPAQUE`: The HMQV authenticated key exchange and the OPAQUE asymmetric PAKE protocol,
  each with a suite of security games (forward secrecy, KCI, key independence, injective agreement,
  and for OPAQUE offline guessing and OPRF evaluation).
- `TLS13`, `CompositeGame`: A TLS 1.3 handshake model and a composite security game running
  NSL-DH, challenge-response, and chained TLS 1.3 sessions on the same network.
- `GenConn`, `Conn`, `RPC`, `Store`: Secure bidirectional connections built on ISO-DH, an RPC
  layer, and a replicated key-value store with its security game.

## Building

The Lean version is pinned in `lean-toolchain`, and Iris-Lean and Mathlib are pinned in
`lakefile.toml`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get   # download Mathlib's compiled files
lake build
```

Without a global elan install, `nix shell nixpkgs#elan --command lake build` works too. Set
`ELAN_HOME` to keep the toolchain somewhere other than `~/.elan`. The first build compiles the
Iris-Lean modules it needs.
