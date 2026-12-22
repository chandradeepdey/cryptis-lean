module

public import Iris.Algebra.Auth
public import Iris.Algebra.Numbers
public import Cryptis.Adequacy
public import Cryptis.Tactics

/-! Monotone server counter verified by digital signatures.

A server maintains an integer counter that can be incremented on request or signed and returned. A
client polls the server until it receives a valid signature of an integer. Using the authoritative
`MaxNat` camera, `game_secure` shows that the value returned by the client is always a lower bound
on the server's current counter. -/

@[expose] public section

namespace CryptisExamples.Counter

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Iris.ORA Auth
  Language.Notation

local stepindex Nat

/-- Authoritative `MaxNat` functor for the monotone counter. -/
abbrev MCounterRF : COFE.OFunctorPre := constOF (Auth MaxNat)

/-- Ghost state for the monotone counter. -/
@[rocq_alias cryptis.examples.counter.mcounterG]
class MCounterG (GF : BundledGFunctors) where
  [inG : ElemG GF MCounterRF]

attribute [reducible, instance] MCounterG.inG

#rocq_ignore cryptis.examples.counter.«mcounterΣ»
  "Subsumed by BundledGFunctors typeclass synthesis."
#rocq_ignore cryptis.examples.counter.«subG_mcounterΣ»
  "Subsumed by BundledGFunctors typeclass synthesis."

/-- Allocate a new counter initialized to `0`. -/
@[rocq_alias cryptis.examples.counter.newcounter]
def newcounter : Val := hl_val%
  λ _, ref(#0)

/-- Atomically increment the counter at `l`. -/
@[rocq_alias cryptis.examples.counter.incr]
def incr : Val := hl_val%
  rec incr l :=
    let n := !l;
    if cas(l, n, #1 + n) then #() else incr l

/-- Read the counter at `l`. -/
@[rocq_alias cryptis.examples.counter.read]
def read : Val := hl_val%
  λ l, !l

/-- Serve increment (`0`) and signed read (any other message) requests in a loop. -/
@[rocq_alias cryptis.examples.counter.server]
def server : Val := hl_val%
  rec loop c l sk :=
    let m := &HL.recv c;
    if &HL.eqTerm m (&HL.tint #0) then
      &incr l
    else
      (let reply := &HL.sign sk &(encode (Term.ofNamespace nroot)) (&HL.tint (!l));
       &HL.send c reply;
       loop c l sk)

/-- Repeatedly query the server until a validly signed integer is received. -/
@[rocq_alias cryptis.examples.counter.client]
def client : Val := hl_val%
  λ c pk,
    &doUntil (λ _,
      let request := &HL.tint #1;
      &HL.send c request;
      let reply := &HL.recv c;
      bind: value := &HL.verify pk &(encode (Term.ofNamespace nroot)) reply in
      &HL.toInt value)

/-- Generate signing keys, initialize the counter, run server and client, and check that the
client's value is at most the server's current counter. -/
@[rocq_alias cryptis.examples.counter.game]
def game : Val := hl_val%
  λ c,
    let k := &HL.mkSignKey #();
    let pk := &HL.pkey k;
    &HL.send c pk;
    let l := &newcounter #();
    fork(&server c l k);
    let n' := &client c pk;
    n' ≤ !l

section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [MCounterG GF]
local bi (IProp GF)

/-- Signed integers carry a lower-bound witness `◯ MaxNat n`. -/
@[rocq_alias cryptis.examples.counter.msg_pred]
abbrev msgPred (γ : GName) (_sk : Key .sign) (t : Term) : IProp GF :=
  iprop(∃ n : Nat, ⌜t = Term.int n⌝ ∗ iOwn (F := MCounterRF) γ (◯ MaxNat.ofNat n))

/-- The server invariant ties the physical counter at `l` to the authoritative `MaxNat` value. -/
@[rocq_alias cryptis.examples.counter.server_inv]
abbrev serverInv (γ : GName) (l : Loc) : IProp GF :=
  inv nroot iprop(∃ n : Nat, l ↦ hl_val(#n) ∗
    iOwn (F := MCounterRF) γ (● MaxNat.ofNat n) ∗
    iOwn (F := MCounterRF) γ (◯ MaxNat.ofNat n))

@[rocq_alias cryptis.examples.counter.wp_newcounter]
theorem wp_newcounter (φ : Val → IProp GF) :
    sealPredToken .sign ⊤ -∗
    (∀ (γ : GName) (l : Loc), keyPred .sign nroot (msgPred γ) -∗ serverInv γ l -∗ φ hl_val(#l)) -∗
    WP hl(&newcounter #()) {{ v, φ v }} := by
  iintro Htok Hpost
  wp_rec
  wp_alloc l with Hl
  imod iOwn_alloc (F := MCounterRF) (op (● (MaxNat.ofNat 0)) (◯ (MaxNat.ofNat 0)))
    with ⟨%γ, Hown, #Hownf⟩
  · exact auth_both_valid_2 trivial (MaxNat.inc_iff.mpr (Nat.le_refl 0))
  imod keyPred_set .sign nroot (msgPred γ) CoPset.subseteq_top $$ Htok with ⟨#Hpred, -⟩
  imod inv_alloc nroot ⊤
    iprop(∃ n : Nat, l ↦ hl_val(#n) ∗
      iOwn (F := MCounterRF) γ (● MaxNat.ofNat n) ∗
      iOwn (F := MCounterRF) γ (◯ MaxNat.ofNat n))
    $$ [Hl Hown] with #Hinv
  · inext
    iexists 0
    iframe Hl Hown Hownf
  imodintro
  iapply Hpost $$ Hpred Hinv

omit [CryptisGS GF] in
@[rocq_alias cryptis.examples.counter.wp_incr]
theorem wp_incr (γ : GName) (l : Loc) :
    serverInv γ l -∗
    WP hl(&incr #l) {{ _v, True }} := by
  iintro #Hinv
  iloeb as IH
  wp_rec
  wp_bind !_
  iinv Hinv with ⟨%n, >Hl, >Hγ, >#Hγf1⟩ Hclose
  wp_load
  imod Hclose $$ [Hl Hγ] with -
  · inext; iexists n; iframe Hl Hγ Hγf1
  imodintro
  wp_pures
  wp_bind cmpXchg(_, _, _)
  iinv Hinv with ⟨%n', >Hl, >Hγ, >#Hγf2⟩ Hclose
  wp_cmpxchg with hsuc hfail
  · obtain rfl : n = n' := by grind
    imod iOwn_update_op (F := MCounterRF)
        (a' := op (● MaxNat.ofNat (n + 1)) (◯ MaxNat.ofNat (n + 1))) $$ [$Hγ $Hγf2] with ⟨Hγ, #Hγf3⟩
    · exact auth_update (MaxNat.local_update (Nat.le_succ n))
    imod Hclose $$ [Hl Hγ] with -
    · inext
      iexists (n + 1)
      rw [show ((n + 1 : Nat) : Int) = 1 + (n : Int) by omega]
      iframe Hl Hγ Hγf3
    imodintro
    wp_pures
    itrivial
  · imod Hclose $$ [Hl Hγ] with -
    · inext; iexists n'; iframe Hl Hγ Hγf2
    imodintro
    wp_pures
    iapply IH

@[rocq_alias cryptis.examples.counter.wp_server]
theorem wp_server (c : Val) (γ : GName) (l : Loc) (sk : Key .sign) :
    cryptisCtx -∗
    channel c -∗
    keyPred .sign nroot (msgPred γ) -∗
    minted sk -∗
    serverInv γ l -∗
    WP hl(&server &c #l &(encode sk)) {{ _v, True }} := by
  iintro #Hctx #Hc #Hpred #Hm #Hinv
  iloeb as IH
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %req -
  wp_pures
  wp_apply HL.wp_tint
  wp_eq_term e
  · wp_pures
    iapply wp_incr γ l $$ Hinv
  · wp_pures
    wp_bind !_
    iinv Hinv with ⟨%n, >Hl, >Hown, >#Hownf⟩ Hclose
    wp_load
    imod Hclose $$ [Hl Hown] with -
    · inext; iexists n; iframe Hl Hown Hownf
    imodintro
    wp_apply HL.wp_tint
    wp_apply HL.wp_sign sk nroot (Term.int n) (msgPred γ) $$ Hpred Hm [] [] with %m #Hpm
    · iapply isPublic_int; itrivial
    · iright
      iintro !>
      iexists n
      iframe Hownf
      ipureintro; rfl
    wp_pures
    wp_apply HL.wp_send $$ Hc Hpm
    wp_pures
    iapply IH

@[rocq_alias cryptis.examples.counter.wp_client]
theorem wp_client (c : Val) (γ : GName) (sk : Key .sign) (φ : Val → IProp GF) :
    cryptisCtx -∗
    channel c -∗
    keyPred .sign nroot (msgPred γ) -∗
    minted sk -∗
    □ (isPublic sk → ▷ False) -∗
    (∀ n : Nat, iOwn (F := MCounterRF) γ (◯ MaxNat.ofNat n) -∗ φ hl_val(#n)) -∗
    WP hl(&client &c &(encode (Spec.pkey sk))) {{ v, φ v }} := by
  iintro #Hctx #Hc #Hpred #Hm #Hs Hpost
  wp_rec
  wp_pures
  iapply wp_doUntil _ _ φ $$ [] Hpost
  iintro !> Hpost
  wp_pures
  wp_apply HL.wp_tint
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · iapply isPublic_int; itrivial
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %reply #Hpreply
  wp_pures
  wp_apply HL.wp_verify sk nroot reply (msgPred γ) $$ Hpred Hpreply
  isplit
  on_goal 2 =>
    wp_pures
    imodintro
    ileft
    isplitr
    · ipureintro; rfl
    · iexact Hpost
  iintro %m #Hpm (#Hfail | ⟨%n', %rfl, #Hownf⟩)
  · ihave Hcontra := Hs $$ Hfail
    wp_pures
    icases Hcontra with ⟨⟩
  · wp_pures
    wp_apply HL.wp_toInt
    rw [Spec.toInt_eq_some_iff.mpr rfl]
    simp only [encode_some, encode_int]
    iright
    iexists hl_val(#n')
    isplitr
    · ipureintro; rfl
    · iapply Hpost $$ Hownf

@[rocq_alias cryptis.examples.counter.wp_game]
theorem wp_game (c : Val) :
    cryptisCtx ∗ channel c ∗ sealPredToken .sign ⊤ -∗
    WP hl(&game &c) {{ v, ⌜v = hl_val(#true)⌝ }} := by
  iintro ⟨#Hctx, #Hc, Htok⟩
  wp_rec
  wp_pures
  wp_apply HL.wp_mkSignKey $$ Hctx with %sk #Hm Hsec -
  imod freeze_secret _ $$ Hsec with #Hs
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_sign sk).mpr $$ Hm
  wp_pures
  wp_apply wp_newcounter $$ Htok with %γ %l #Hpred #Hinv
  wp_pures
  wp_apply wp_fork $$ []
  · wp_pures
    wp_apply wp_client c γ sk $$ Hctx Hc Hpred Hm [] with %n' #Hownf
    · iintro !> #Hfail
      iapply Hs $$ Hfail
    wp_pures
    wp_bind !_
    iinv Hinv with ⟨%n, >Hl, >Hown, >#Hownf'⟩ Hclose
    ihave %Hv := iOwn_cmraValid_op (F := MCounterRF) $$ [Hown Hownf]
    · iframe Hown Hownf
    have hle : n' ≤ n := MaxNat.inc_iff.mp (auth_both_valid_discrete.mp Hv).1
    wp_load
    imod Hclose $$ [Hl Hown] with -
    · inext; iexists n; iframe Hl Hown Hownf'
    imodintro
    wp_pures
    ipureintro
    simp [hle]
  · iapply wp_server $$ Hctx Hc Hpred Hm Hinv

end

#rocq_ignore cryptis.examples.counter.F
  "Subsumed by BundledGFunctors typeclass synthesis: game_secure holds for any suitable GF"

/-- The client's returned value is always a lower bound on the server's counter. -/
@[rocq_alias cryptis.examples.counter.game_secure]
theorem game_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [MCounterG GF] {σ₁ σ₂ : State} {v : Val} {ts : List Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (Exp.val v :: ts, σ₂)) :
    v = hl_val(#true) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun v => v = hl_val(#true)) fun c => ?_).adequate_result
    ts σ₂ v h
  iintro #Hctx #Hc ⟨-, Htok, -⟩
  iapply wp_game
  iframe Hctx Hc Htok

end CryptisExamples.Counter
