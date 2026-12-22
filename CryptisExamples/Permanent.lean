module

public import Cryptis.Adequacy
public import Cryptis.Tactics

/-! Permanent server state verified by digital signatures.

A server stores a term chosen by the attacker in an immutable reference and signs it in response to
requests. A client polls the server until it receives a valid signature and returns the signed
value. `game_secure` shows that the value returned by the client agrees with the server's stored
value. -/

@[expose] public section

namespace CryptisExamples.Permanent

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation

/-- Wait for requests and reply with the signed contents of `l`. -/
@[rocq_alias cryptis.examples.permanent.server]
def server : Val := hl_val%
  rec loop c l sk :=
    let _ := &HL.recv c;
    let reply := &HL.sign sk &(encode (Term.ofNamespace nroot)) (!l);
    &HL.send c reply;
    loop c l sk

/-- Repeatedly request the server's value until a valid signature is received. -/
@[rocq_alias cryptis.examples.permanent.client]
def client : Val := hl_val%
  λ c pk,
    &doUntil (λ _,
      let request := &HL.tag &(encode (Term.ofNamespace (nroot.@"get"))) (&HL.tint #0);
      &HL.send c request;
      let reply := &HL.recv c;
      bind: value := &HL.verify pk &(encode (Term.ofNamespace nroot)) reply in
      some(value))

/-- Generate signing keys, initialize the server with an attacker-chosen term, run server and
client, and check that the client's result agrees with the server's state. -/
@[rocq_alias cryptis.examples.permanent.game]
def game : Val := hl_val%
  λ c,
    let k := &HL.mkSignKey #();
    let pk := &HL.pkey k;
    &HL.send c pk;
    let t := &HL.recv c;
    let l := ref(t);
    fork(&server c l k);
    let t' := &client c pk;
    &HL.eqTerm (!l) t'

section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- The signed term is permanently stored at `l`. -/
@[rocq_alias cryptis.examples.permanent.msg_pred]
abbrev msgPred (l : Loc) (_sk : Key .sign) (t : Term) : IProp GF :=
  iprop(l ↦{.discard} (encode t))

@[rocq_alias cryptis.examples.permanent.wp_server]
theorem wp_server (c : Val) (l : Loc) (sk : Key .sign) (t : Term) :
    cryptisCtx -∗
    channel c -∗
    keyPred .sign nroot (msgPred l) -∗
    minted sk -∗
    l ↦{.discard} (encode t) -∗
    isPublic t -∗
    WP hl(&server &c #l &(encode sk)) {{ _v, True }} := by
  iintro #Hctx #Hc #Hpred #Hm #Hl #Hpt
  iloeb as IH
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %req -
  wp_pures
  wp_load
  wp_apply HL.wp_sign sk nroot t (msgPred l) $$ Hpred Hm Hpt [] with %m #Hpm
  · iright; iintro !>; iexact Hl
  wp_pures
  wp_apply HL.wp_send $$ Hc Hpm
  wp_pures
  iapply IH

@[rocq_alias cryptis.examples.permanent.wp_client]
theorem wp_client (c : Val) (l : Loc) (sk : Key .sign) (φ : Val → IProp GF) :
    cryptisCtx -∗
    channel c -∗
    keyPred .sign nroot (msgPred l) -∗
    minted sk -∗
    □ (isPublic sk → ▷ False) -∗
    (∀ t : Term, l ↦{.discard} (encode t) -∗ φ (encode t)) -∗
    WP hl(&client &c &(encode (Spec.pkey sk))) {{ v, φ v }} := by
  iintro #Hctx #Hc #Hpred #Hm #Hs Hpost
  wp_rec
  wp_pures
  iapply wp_doUntil _ _ φ $$ [] Hpost
  iintro !> Hpost
  wp_pures
  wp_apply HL.wp_tint
  wp_tag
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · rw [(isPublic_tag _ _).to_eq]
    iapply isPublic_int
    itrivial
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %reply #Hpreply
  wp_pures
  wp_apply HL.wp_verify sk nroot reply (msgPred l) $$ Hpred Hpreply
  isplit
  on_goal 2 =>
    wp_pures
    imodintro
    ileft
    isplitr
    · ipureintro; rfl
    · iexact Hpost
  iintro %m #Hpm (#Hfail | #Hinvm)
  · ihave Hcontra := Hs $$ Hfail
    wp_pures
    icases Hcontra with ⟨⟩
  · wp_pures
    imodintro
    iright
    iexists encode m
    isplitr
    · ipureintro; rfl
    · iapply Hpost $$ Hinvm

@[rocq_alias cryptis.examples.permanent.wp_game]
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
  wp_apply HL.wp_recv $$ Hc with %t #Hpt
  wp_pures
  wp_alloc l with Hl
  imod HeapLang.pointsTo_persist $$ Hl with #Hl
  imod keyPred_set .sign nroot (msgPred l) CoPset.subseteq_top $$ Htok with ⟨#Hpred, -⟩
  wp_pures
  wp_apply wp_fork $$ []
  · wp_pures
    wp_apply wp_client c l sk $$ Hctx Hc Hpred Hm [] with %t' #Hl'
    · iintro !> #Hfail
      iapply Hs $$ Hfail
    icombine Hl' Hl gives ⟨-, %heq⟩
    obtain rfl : t' = t := Term.encode_injective heq
    wp_pures
    wp_load
    wp_apply HL.wp_eqTerm
    ipureintro
    simp
  · iapply wp_server $$ Hctx Hc Hpred Hm Hl Hpt

end

#rocq_ignore cryptis.examples.permanent.F
  "Subsumed by BundledGFunctors typeclass synthesis: game_secure holds for any suitable GF"

/-- The client's returned value always agrees with the server's state. -/
@[rocq_alias cryptis.examples.permanent.game_secure]
theorem game_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    {σ₁ σ₂ : State} {v : Val} {ts : List Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (Exp.val v :: ts, σ₂)) :
    v = hl_val(#true) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun v => v = hl_val(#true)) fun c => ?_).adequate_result
    ts σ₂ v h
  iintro #Hctx #Hc ⟨-, Htok, -⟩
  iapply wp_game
  iframe Hctx Hc Htok

end CryptisExamples.Permanent
