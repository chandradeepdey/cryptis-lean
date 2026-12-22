module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl

/-! TLS 1.3 handshake — shared proof infrastructure.

The PSK-namespace context (`Keys`) and the session-readiness predicate
(`tlsReady` / `tlsReady_alloc`). -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode

namespace Keys

section Keys
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.Keys.ctx]
abbrev ctx (N : Namespace) : IProp GF :=
  hashPred (N.@"psk") (fun _ => iprop(True))

@[rocq_alias cryptis.examples.tls13.Keys.ctx_alloc]
theorem ctx_alloc (N : Namespace) {E E' : CoPset} (h : (↑(N.@"psk") : CoPset) ⊆ E) :
    hashPredToken E ={E'}=∗ ctx N ∗ hashPredToken (E \ ↑(N.@"psk")) := by
  iintro Htok
  imod hashPred_set (N.@"psk") (fun _ => iprop(True)) h $$ Htok with ⟨Hctx, Htok⟩
  imodintro
  iframe Hctx Htok

end Keys

end Keys

section TlsLib
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.tls13.tls_ready]
abbrev tlsReady (N : Namespace)
    (P : Role → Term → Term → (Meth × Key .senc × Term) → IProp GF)
    (rl : Role) (cn sn : Term) (x : Meth × Key .senc × Term) : IProp GF :=
  escrow nroot
    (termToken (match rl with | .init => sn | .resp => cn) (↑(N.@"sess")))
    (P rl cn sn x)

@[rocq_alias cryptis.examples.tls13.tls_ready_alloc]
theorem tlsReady_alloc (N : Namespace)
    (P : Role → Term → Term → (Meth × Key .senc × Term) → IProp GF)
    (rl : Role) (cn sn : Term) (x : Meth × Key .senc × Term) (E : CoPset) :
    P rl cn sn x ={E}=∗ tlsReady N P rl cn sn x := by
  iintro HP
  iapply escrow_intro nroot E $$ [HP] []
  · inext; iexact HP
  · iapply termToken_switch (match rl with | .init => sn | .resp => cn) (N.@"sess")

end TlsLib

end CryptisExamples.TLS13
