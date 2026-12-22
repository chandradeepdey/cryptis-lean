module

public import Cryptis.Adequacy
public import Cryptis.Lib.DH
public import CryptisExamples.ChallengeResponse
public import CryptisExamples.NSLDH
public import CryptisExamples.TLS13

/-! Composite security game combining NSL-DH, challenge-response, and TLS 1.3.

An environment runs unlimited concurrent sessions of NSL-DH, challenge-response, and a chained
TLS 1.3 server on the same network while leaking all long-term keys to the attacker. A TLS 1.3
client chains sessions starting from a fresh secret pre-shared key `psk`, and the attacker attempts
to guess the resulting session key. `composite_secure` shows that the attacker cannot guess it. -/

@[expose] public section

namespace CryptisExamples.CompositeGame

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation Term
  CryptisExamples.ChallengeResponse CryptisExamples.NSLDH CryptisExamples.TLS13

/-- Namespace for NSL-DH sessions in the composite game. -/
@[rocq_alias cryptis.examples.composite_game.nslN]
def nslN : Namespace := nroot.@"nsldh"

/-- Namespace for challenge-response sessions in the composite game. -/
@[rocq_alias cryptis.examples.composite_game.crN]
def crN : Namespace := nroot.@"cr"

/-- Namespace for TLS 1.3 sessions in the composite game. -/
@[rocq_alias cryptis.examples.composite_game.tlsN]
def tlsN : Namespace := nroot.@"tls"

/-- Run a thunk forever. -/
@[rocq_alias cryptis.examples.composite_game.loop]
def loop : Val := hl_val%
  λ f, (rec loop _ := f #(); loop #())

/-- Fork an infinite loop running `e`. -/
@[rocq_alias cryptis.examples.composite_game.fork_loop]
abbrev forkLoop (e : Exp) : Exp :=
  hl(fork(&loop (λ _, &e) #()))

/-- Repeatedly run the TLS 1.3 server, chaining each resulting session key as the next PSK. -/
@[rocq_alias cryptis.examples.composite_game.tls_server_loop]
def tlsServerLoop : Val := hl_val%
  λ c psk skR params,
    (rec loop psk :=
      bind: res := &(tlsServer tlsN) c psk &(encode (int 0)) skR params in
      let psk := &SShare.I.sessionKeyOf res;
      loop psk) psk

/-- Leak long-term keys and fork concurrent loops for NSL-DH, challenge-response, and TLS 1.3. -/
@[rocq_alias cryptis.examples.composite_game.environment]
def environment : Val := hl_val%
  λ c skI1 skI2 skR1 skR2 psk,
    &HL.send c skI1;
    &HL.send c skI2;
    &HL.send c skR1;
    &HL.send c skR2;
    let pkI1 := &HL.pkey skI1;
    let pkI2 := &HL.pkey skI2;
    let pkR1 := &HL.pkey skR1;
    let pkR2 := &HL.pkey skR2;
    &(forkLoop hl(
      let pkR' := &HL.recv c;
      guard: &HL.isAEncKey pkR' in
      &initiator c skI1 pkR' &(encode (ofNamespace nslN))));
    &(forkLoop hl(&responder c skR1 &(encode (ofNamespace nslN))));
    &(forkLoop hl(&(crInit crN) c skI2 pkR2));
    &(forkLoop hl(&(crResp crN) c skR2));
    let server_params := &HL.recv c;
    fork(&tlsServerLoop c psk skR2 server_params)

/-- Run a chain of TLS 1.3 client sessions with `PskDh` until the attacker signals to stop. -/
@[rocq_alias cryptis.examples.composite_game.tls_client_loop]
def tlsClientLoop : Val := hl_val%
  λ c psk,
    (rec loop psk :=
      let params := &HL.recv c;
      let m := &Meth.I.pskDh psk &(encode (int 0));
      bind: res := &(tlsClient tlsN) c m params in
      let psk' := snd(snd(snd(res)));
      let cont := &HL.recv c;
      if &HL.eqTerm cont &(encode (int 0)) then
        loop psk'
      else some(psk')) psk

/-- The top-level composite security game. -/
@[rocq_alias cryptis.examples.composite_game.game]
def game : Val := hl_val%
  λ c,
    let skI1 := &HL.mkAEncKey #();
    let skI2 := &HL.mkSignKey #();
    let skR1 := &HL.mkAEncKey #();
    let skR2 := &HL.mkSignKey #();
    let psk := &HL.mkNonce #();
    &environment c skI1 skI2 skR1 skR2 psk;
    bind: sk := &tlsClientLoop c psk in
    let m := &HL.recv c;
    some(~ (&HL.eqTerm m sk))

section Game

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [NslDHGS GF]
local bi (IProp GF)

/-- Trivial payload predicate for challenge-response sessions. -/
@[rocq_alias cryptis.examples.composite_game.trivP]
abbrev trivP : Role → Term → Term → Key .sign → Key .sign → IProp GF :=
  fun _ _ _ _ _ => iprop(True)

omit [CryptisGS GF] [NslDHGS GF] in
@[rocq_alias cryptis.examples.composite_game.wp_loop]
theorem wp_loop (e : Exp) :
    □ WP e {{ _v, True }} -∗
    {{ True }} hl(&loop (v(λ _, &e)) #()) {{ (v : Val), RET v; True }} := by
  iintro #He %Φ !> - -
  unfold loop
  wp_pures
  iloeb as IH
  wp_pures
  wp_bind (&e)
  iapply wp_wand $$ [He] []
  · iexact He
  iintro %v' -
  wp_pures
  iexact IH

omit [CryptisGS GF] [NslDHGS GF] in
@[rocq_alias cryptis.examples.composite_game.wp_fork_loop]
theorem wp_forkLoop (e : Exp) :
    □ WP e {{ _v, True }} -∗
    {{ True }} hl(fork(&loop (λ _, &e) #())) {{ RET hl_val(#()); True }} := by
  iintro #He %Φ !> - Hpost
  wp_apply wp_fork $$ [Hpost]
  · iapply Hpost $$ [//]
  wp_pures
  iapply wp_loop $$ He [] []
  · ipureintro; trivial
  · inext; iintro %v -; itrivial

omit [NslDHGS GF] in
@[rocq_alias cryptis.examples.composite_game.wp_tls_server_loop]
theorem wp_tlsServerLoop (c : Val) (psk : Term) (skR : Key .sign) (params : Term) :
    channel c -∗
    tlsCtx tlsN -∗
    minted psk -∗
    minted (skR : Term) -∗
    isPublic params -∗
    {{ cryptisCtx }} hl(&tlsServerLoop &c &(encode psk) &(encode skR) &(encode params))
    {{ (v : Val), RET v; True }} := by
  iintro #Hc #Htls #Hpsk #HskR #Hparams %Φ !> #Hctx Hpost
  unfold tlsServerLoop
  wp_pures
  iloeb as IH generalizing! %psk
  wp_pures
  wp_apply wp_tlsServer tlsN c psk (int 0) skR params _ rfl $$ Hc Hctx Htls Hpsk [] HskR Hparams
  · iapply (isPublic_int 0).mpr; itrivial
  iintro %res Hres
  cases res with
  | none =>
    simp only [Option.map_eq_map, Option.map_none, encode_none]
    wp_expr_simp
    wp_pures
    iapply Hpost $$ [//]
  | some res =>
    simp only [Option.map_eq_map, Option.map_some, encode_some]
    wp_expr_simp
    wp_pures
    wp_apply wp_sshare_sessionKeyOf
    wp_pures
    icases Hres with ⟨-, -, #Hpsk', -⟩
    iapply IH $$ Hpost Hpsk'

@[rocq_alias cryptis.examples.composite_game.wp_environment]
theorem wp_environment (c : Val) (skI1 skR1 : Key .aenc) (skI2 skR2 : Key .sign) (psk : Term) :
    cryptisCtx -∗
    channel c -∗
    nslDHCtx -∗
    nslDHPred nslN (fun _ _ => iprop(True)) (fun _ => iprop(False)) -∗
    crCtx crN trivP -∗
    tlsCtx tlsN -∗
    isPublic (skI1 : Term) -∗
    isPublic (skR1 : Term) -∗
    isPublic (skI2 : Term) -∗
    isPublic (skR2 : Term) -∗
    minted psk -∗
    {{ True }}
      hl(&environment &c &(encode skI1) &(encode skI2) &(encode skR1) &(encode skR2) &(encode psk))
    {{ RET hl_val(#()); True }} := by
  iintro #Hctx #Hc #Hnsl #HnslP #Hcr #Htls #HpI1 #HpR1 #HpI2 #HpR2 #Hmpsk %Φ !> - Hpost
  unfold environment
  wp_pures
  wp_apply HL.wp_send_of_isPublic $$ Hc HpI1
  wp_pures
  wp_apply HL.wp_send_of_isPublic $$ Hc HpI2
  wp_pures
  wp_apply HL.wp_send_of_isPublic $$ Hc HpR1
  wp_pures
  wp_apply HL.wp_send_of_isPublic $$ Hc HpR2
  wp_pures
  wp_apply HL.wp_pkey; wp_pures
  wp_apply HL.wp_pkey; wp_pures
  wp_apply HL.wp_pkey; wp_pures
  wp_apply HL.wp_pkey; wp_pures
  wp_apply wp_forkLoop $$ [] [] with -
  · iintro !>
    wp_apply HL.wp_recv $$ Hc with %pkR' #HpkR'
    wp_pures
    wp_apply HL.wp_isAEncKey $$ []
    · iapply isPublic_minted $$ HpkR'
    isplit
    on_goal 2 => wp_pures; itrivial
    iintro %skR' %rfl #HmR'
    wp_pures
    wp_apply wp_initiator c skI1 skR' nslN (fun _ _ => iprop(True)) (fun _ => iprop(False))
      (fun _ => iprop(True)) iprop(True) $$ [] with %r -
    · iframe Hc Hctx Hnsl HnslP HmR'
      isplit
      · iapply isPublic_minted $$ HpI1
      · isplit
        · itrivial
        · iintro %a %gb -
          imodintro
          isplit <;> itrivial
    · itrivial
  · itrivial
  wp_pures
  wp_apply wp_forkLoop $$ [] [] with -
  · iintro !>
    wp_apply wp_responder c skR1 nslN (fun _ _ => iprop(True)) (fun _ => iprop(False))
      (fun _ => iprop(True)) $$ [] with %r -
    · iframe Hc Hctx Hnsl HnslP
      isplit
      · iapply isPublic_minted $$ HpR1
      · iintro %skI %ga %b -
        imodintro
        isplit <;> itrivial
    · itrivial
  · itrivial
  wp_pures
  wp_apply wp_forkLoop $$ [] [] with -
  · iintro !>
    wp_apply wp_crInit crN trivP c skI2 skR2 $$ Hc Hctx Hcr [] [] []
    · iintro %nA %nB; itrivial
    · iapply isPublic_minted $$ HpI2
    · iapply isPublic_minted $$ HpR2
    · iintro %onB -; itrivial
  · itrivial
  wp_pures
  wp_apply wp_forkLoop $$ [] [] with -
  · iintro !>
    wp_apply wp_crResp crN trivP c skR2 $$ Hc Hctx Hcr [] []
    · iapply isPublic_minted $$ HpR2
    · iintro %skA %nA %nB; itrivial
    · iintro %ot -; itrivial
  · itrivial
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %params #Hparams
  wp_pures
  wp_apply wp_fork $$ [Hpost]
  · iapply Hpost $$ [//]
  iapply wp_tlsServerLoop c psk skR2 params $$ Hc Htls Hmpsk [] Hparams Hctx []
  · iapply isPublic_minted $$ HpR2
  · inext; iintro %v -; itrivial

omit [NslDHGS GF] in
@[rocq_alias cryptis.examples.composite_game.wp_tls_client_loop]
theorem wp_tlsClientLoop (c : Val) (psk : Term) :
    channel c -∗
    cryptisCtx -∗
    tlsCtx tlsN -∗
    minted psk -∗
    {{ isPublic psk → ▷ False }}
      hl(&tlsClientLoop &c &(encode psk))
    {{ (res : Option Term), RET encode res;
      match res with
      | some psk' => iprop(isPublic psk' → ▷ False)
      | none => iprop(True) }} := by
  iintro #Hc #Hctx #Htls #Hpsk %Φ !> Hspsk Hpost
  unfold tlsClientLoop
  wp_pures
  iloeb as IH generalizing! %psk
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %params #Hparams
  wp_pures
  wp_apply wp_meth_pskDh $$ [//] with %v %rfl
  wp_pures
  wp_apply wp_tlsClient tlsN c (.pskDh psk (int 0)) params $$ Hc Hctx Htls [] Hparams
  · unfold methWf
    isplit; · iexact Hpsk
    isplit
    · ipureintro; rfl
    · iapply (isPublic_int 0).mpr; itrivial
  iintro %res Hres
  cases res with
  | none =>
    simp only [encode_none]
    wp_expr_simp
    wp_pures
    iapply Hpost $$ %none [//]
  | some res =>
    rcases res with ⟨pk, cn, sn, sk⟩
    simp only [encode_some, Cryptis.encode_pair, Key.encode_eq]
    wp_expr_simp
    wp_pures
    icases Hres with ⟨%sk', -, -, -, -, #Htsk, -, Hres⟩
    wp_apply HL.wp_recv $$ Hc with %cont _
    icases Hres with (⟨-, #Hcontra⟩ | ⟨-, #Hspsk'⟩)
    · dsimp only [Meth.pskOf] at *
      ihave Hbot := Hspsk $$ Hcontra
      wp_pures
      icases Hbot with ⟨⟩
    dsimp only [Meth.hasDh] at *
    wp_pures
    wp_eq_term e
    · wp_pures
      iapply IH $$ [] Hpost Htsk
      iintro #Hcontra
      ihave #Hbot := Hspsk' $$ Hcontra
      imod Hbot with ⟨⟩
    · wp_pures
      iapply Hpost $$ %(some (sk : Term))
      imodintro
      iintro #Hcontra
      ihave #Hbot := Hspsk' $$ Hcontra
      imod Hbot with ⟨⟩

@[rocq_alias cryptis.examples.composite_game.wp_game]
theorem wp_game (c : Val) :
    cryptisCtx ∗
    channel c ∗
    nslDHCtx ∗
    nslDHToken ⊤ ∗
    sealPredToken .sign ⊤ ∗
    sealPredToken .senc ⊤ ∗
    hashPredToken (⊤ \ ↑nslDHN) -∗
    WP hl(&game &c) {{ v, ⌜v = encode (none : Option Bool) ∨ v = encode (some true)⌝ }} := by
  iintro ⟨#Hctx, #Hc, #Hnsl, HnslTok, HsignTok, HsencTok, HhashTok⟩
  unfold game
  wp_pures
  imod nslDHPred_set nslN (fun _ _ => iprop(True)) (fun _ => iprop(False)) (by solve_ndisj)
    $$ HnslTok with ⟨#HnslP, HnslTok⟩
  imod crCtx_alloc crN trivP (by solve_ndisj) $$ HsignTok with ⟨#Hcr, HsignTok⟩
  have hsub1 : (↑tlsN : CoPset) ⊆ ⊤ := by solve_ndisj
  have hsub2 : (↑tlsN : CoPset) ⊆ ⊤ \ ↑crN :=
    nclose_subset_diff CoPset.subseteq_top (by unfold tlsN crN; solve_ndisj)
  have hsub3 : (↑tlsN : CoPset) ⊆ ⊤ \ ↑nslDHN :=
    nclose_subset_diff CoPset.subseteq_top (by unfold tlsN nslDHN; solve_ndisj)
  imod tlsCtx_alloc tlsN hsub1 hsub2 hsub3 $$ HsencTok HsignTok HhashTok
    with ⟨#Htls, HsencTok, HsignTok, HhashTok⟩
  wp_apply HL.wp_mkAEncKey $$ Hctx with %skI1 #HmI1 HsI1 -
  imod secret_isPublic $$ HsI1 with #HpI1
  wp_pures
  wp_apply HL.wp_mkSignKey $$ Hctx with %skI2 #HmI2 HsI2 -
  imod secret_isPublic $$ HsI2 with #HpI2
  wp_pures
  wp_apply HL.wp_mkAEncKey $$ Hctx with %skR1 #HmR1 HsR1 -
  imod secret_isPublic $$ HsR1 with #HpR1
  wp_pures
  wp_apply HL.wp_mkSignKey $$ Hctx with %skR2 #HmR2 HsR2 -
  imod secret_isPublic $$ HsR2 with #HpR2
  wp_pures
  wp_apply HL.wp_mkNonce (fun psk => termMeta psk (nroot.@"pub") ()) (fun _ => iprop(False))
    $$ Hctx with %psk #Htpsk #Hppsk - - Htokpsk
  wp_pures
  wp_apply wp_environment c skI1 skR1 skI2 skR2 psk
    $$ Hctx Hc Hnsl HnslP Hcr Htls HpI1 HpR1 HpI2 HpR2 Htpsk [//] with -
  wp_pures
  wp_apply wp_tlsClientLoop c psk $$ Hc Hctx Htls Htpsk [Htokpsk]
  · iintro #Hppsk'
    ihave #Hm := Hppsk $$ Hppsk'
    inext
    iapply termMeta_token (E := ⊤) (by solve_ndisj) $$ Htokpsk Hm
  iintro %res H1
  cases res with
  | none =>
    simp only [encode_none]
    wp_expr_simp
    wp_pures
    ipureintro; left; rfl
  | some sk =>
    simp only [encode_some]
    wp_expr_simp
    wp_pures
    wp_apply HL.wp_recv $$ Hc with %m #Hpm
    wp_pures
    wp_eq_term e
    · subst e
      ihave Hbot := H1 $$ Hpm
      wp_pures
      icases Hbot with ⟨⟩
    · wp_pures
      ipureintro; right; rfl

end Game

#rocq_ignore cryptis.examples.composite_game.F
  "Subsumed by BundledGFunctors typeclass synthesis: composite_secure holds for any suitable GF"

@[rocq_alias cryptis.examples.composite_game.composite_secure]
theorem composite_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [NslDHGpreS GF] {σ₁ σ₂ : State} {v : Val} {ts : List Exp}
    (hstep : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (Exp.val v :: ts, σ₂)) :
    v = encode (none : Option Bool) ∨ v = encode (some true) := by
  refine (cryptis_adequacy (GF := GF) game σ₁
    (fun v => v = encode (none : Option Bool) ∨ v = encode (some true)) fun c => ?_).adequate_result
    ts σ₂ v hstep
  iintro #Hctx #Hc ⟨Haenc, Hsign, Hsenc, Hhash⟩
  imod nslDHGS_alloc (E := ⊤) CoPset.subseteq_top $$ Haenc Hhash
    with ⟨%_, #Hnsl, HnslTok, -, Hhash⟩
  iapply wp_game c $$ [HnslTok Hsign Hsenc Hhash]
  iframe Hctx Hc Hnsl HnslTok Hsign Hsenc Hhash

end CryptisExamples.CompositeGame
