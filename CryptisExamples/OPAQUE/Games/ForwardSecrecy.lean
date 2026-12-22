module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import CryptisExamples.OPAQUE.Games.Base

/-! Forward secrecy for OPAQUE.

The client and the server run sessions in parallel while the attacker may compromise both the
password and the server's file at any time. Any session completed before the compromise keeps its
key unguessable afterwards. -/

@[expose] public section

namespace CryptisExamples.OPAQUE.ForwardSecrecy

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  BigSepM Term Iris.Std
open CryptisExamples CryptisExamples.OPAQUE CryptisExamples.OPAQUE.Games

/-- The namespace of the game invariant. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.gameN]
def gameN : Namespace := nroot.@"game"

/-- Mark the game compromised and send the password and server file to the attacker. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.compromise_long_term_keys]
def compromiseLongTermKeys : Val := hl_val%
  λ c compromised pw file,
    compromised ← #true;
    &HL.send c pw;
    &HL.send c file

/-- Spin until the compromise flag is set. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wait_for_compromise]
def waitForCompromise : Val := hl_val%
  rec loop compromised :=
    if !compromised then #() else loop compromised

/-- If the long-term secrets are still uncompromised, wait for compromise and check that the
attacker cannot guess `r`. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.check_key_secrecy]
def checkKeySecrecy : Val := hl_val%
  λ c compromised r,
    if ~ (!compromised) then
      (&waitForCompromise compromised;
       let guess := &HL.recv c;
       assert(~ (&HL.eqTerm r guess)))
    else #()

/-- Repeatedly spawn client sessions and check secrecy of each completed session. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.do_client]
def doClient : Val := hl_val%
  rec loop c compromised uid pw :=
    fork(loop c compromised uid pw);
    (bind: r := &Client.session uid c pw in
     &checkKeySecrecy c compromised r);
    #()

/-- Repeatedly spawn server sessions and check secrecy of each completed session. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.do_server]
noncomputable def doServer : Val := hl_val%
  rec loop c compromised lk db :=
    fork(loop c compromised lk db);
    (bind: r := &lockedServer lk db c in
     &checkKeySecrecy c compromised r);
    #()

/-- Set up the user and server, then fork client sessions, server sessions, and compromise. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.game]
noncomputable def game : Val := hl_val%
  λ c,
    let uid := &(encode (Term.int 0));
    let pw := &mkPassword #();
    let db := &AList.Impure.new #();
    let file := &register db uid pw;
    let lk := &newServerLock #();
    let compromised := ref(#false);
    fork(&doClient c compromised uid pw);
    fork(&doServer c compromised lk db);
    fork(&compromiseLongTermKeys c compromised pw file)

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- The game invariant tracking whether the password and server file have been compromised. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.game_inv]
abbrev gameInv (lcomp : Loc) (pw : Term) : IProp GF :=
  iprop(∃ b : Bool, lcomp ↦ hl_val(#b) ∗
    if b then isPublic pw ∗ stolen pw else secret pw ∗ fileSecret pw)

@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wp_compromise_long_term_keys]
theorem wp_compromiseLongTermKeys [OpaqueGS GF] (c : Val) (lcomp : Loc) (pw : Term) (file : Val) :
    {{ cryptisCtx ∗ channel c ∗ opaqueFile pw file ∗ inv gameN (gameInv lcomp pw) }}
      hl(&compromiseLongTermKeys &c #lcomp &(encode pw) &file)
    {{ RET hl_val(#()); True }} := by
  iintro %Φ ⟨-, #Hc, #Hfile, #Hinv⟩ HΦ
  wp_rec; wp_pures
  wp_bind (_ ← _)
  iinv Hinv with ⟨%b, >Hl, Hb⟩
  wp_store
  ihave Hp : |={⊤ \ ↑gameN}=> isPublic pw ∗ stolen pw $$ [Hb]
  · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · icases Hb with ⟨Hspw, Hsfile⟩
      imod secret_isPublic _ $$ Hspw with #Hppw
      imod steal_file $$ Hsfile with #Hst
      imodintro; iframe Hppw Hst
    · imodintro; iexact Hb
  imod Hp with ⟨#Hppw, #Hst⟩
  imodintro
  isplitl [Hl]
  · inext; iexists true; simp only [↓reduceIte]; iframe Hl Hppw Hst
  icases isPublic_opaqueFile $$ Hfile Hst with ⟨%t, %rfl, #Hpt⟩
  wp_pures
  wp_apply HL.wp_send $$ Hc Hppw
  wp_pures
  wp_apply HL.wp_send $$ Hc Hpt
  iapply HΦ $$ [//]

@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wp_wait_for_compromise]
theorem wp_waitForCompromise (lcomp : Loc) (pw : Term) :
    {{ cryptisCtx ∗ inv gameN (gameInv lcomp pw) }}
      hl(&waitForCompromise #lcomp)
    {{ RET hl_val(#()); isPublic pw ∗ stolen pw }} := by
  iintro %Φ ⟨#Hctx, #Hinv⟩ HΦ
  iloeb as IH
  wp_rec
  wp_bind (! _)
  iinv Hinv with ⟨%b, >Hl, Hb⟩
  wp_load
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · imodintro
    isplitl [Hl Hb]
    · inext; iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hl Hb
    wp_pures
    iapply IH $$ HΦ
  · icases Hb with ⟨#Hppw, #Hst⟩
    imodintro
    isplitl [Hl]
    · inext; iexists true; simp only [↓reduceIte]; iframe Hl Hppw Hst
    wp_pures
    iapply HΦ $$ []
    iframe Hppw Hst

@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wp_check_key_secrecy]
theorem wp_checkKeySecrecy (c : Val) (lcomp : Loc) (pw : Term) (rl : Role) (si : SessInfo) :
    {{ cryptisCtx ∗ channel c ∗ inv gameN (gameInv lcomp pw) ∗
       session pw (fun _ => iprop(False)) rl si }}
      hl(&checkKeySecrecy &c #lcomp &(encode si.result))
    {{ RET hl_val(#()); True }} := by
  iintro %Φ ⟨#Hctx, #Hc, #Hinv, #Hsess⟩ HΦ
  wp_rec; wp_pures
  wp_bind (! _)
  iinv Hinv with ⟨%b, >Hl, Hb⟩
  wp_load
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · icases Hb with ⟨Hspw, Hsfile⟩
    ihave Hsec : ◇ (secret pw ∗ fileSecret pw ∗ □ (isPublic si.key ↔ ▷ □ False))
      $$ [Hspw Hsfile]
    · cases rl
      · iapply secret_session_ok pw _ .init si $$ Hspw Hsfile Hsess
      · imod secret_session_ok pw _ .resp si $$ Hspw [//] Hsess with ⟨Hspw, -, #Hsk⟩
        imodintro; iframe Hspw Hsfile Hsk
    imod Hsec with ⟨Hspw, Hsfile, #Hsk⟩
    imodintro
    isplitl [Hl Hspw Hsfile]
    · inext; iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hl Hspw Hsfile
    wp_pures
    wp_apply wp_waitForCompromise lcomp pw $$ [] with -
    · iframe Hctx Hinv
    wp_pures
    wp_apply HL.wp_recv $$ Hc with %guess #Hpg
    by_cases e : si.result = guess
    · subst e
      ihave Hf : ▷ False $$ []
      · icases (isPublic_si_result si).mp $$ Hpg with ⟨-, #Hpk⟩
        icases Hsk with ⟨#Hsk₁, -⟩
        ihave #Hf := Hsk₁ $$ Hpk
        inext; icases Hf with #⟨⟩
      wp_pures
      wp_apply Assert.wp_assert
      wp_apply HL.wp_eqTerm
      wp_pures
      icases Hf with ⟨⟩
    · wp_pures
      wp_apply Assert.wp_assert
      wp_apply HL.wp_eqTerm
      wp_pures
      imodintro
      isplit
      · ipureintro; simp [SessInfo.result, Spec.ofList] at e; simp [e]
      · inext; iapply HΦ $$ [//]
  · imodintro
    isplitl [Hl Hb]
    · inext; iexists true; simp only [↓reduceIte]; iframe Hl Hb
    wp_pures
    iapply HΦ $$ [//]

variable [OpaqueGS GF]

@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wp_do_client]
theorem wp_doClient (c : Val) (lcomp : Loc) (uid pw : Term) :
    {{ channel c ∗ cryptisCtx ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) ∗
       isPublic uid ∗ minted pw ∗ inv gameN (gameInv lcomp pw) }}
      hl(&doClient &c #lcomp &(encode uid) &(encode pw))
    {{ RET hl_val(#()); True }} := by
  iloeb as IH
  iintro %Φ ⟨#Hc, #Hctx, #Hoctx, #Hpred, #Hpuid, #Hmpw, #Hinv⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_fork $$ [HΦ]
  · wp_pures
    wp_apply wp_client_session uid pw c (fun _ _ => iprop(True)) (fun _ => iprop(False))
      (fun _ => iprop(True)) iprop(True) $$ [] with %r (⟨%rfl, -⟩ | ⟨%si, %rfl, -, #Hsess, -⟩)
    · iframe Hctx Hoctx Hpred Hc Hpuid Hmpw
      isplit
      · itrivial
      · iintro %si - !>; isplit <;> itrivial
    · simp only [encode_none]; wp_expr_simp; wp_pures; iapply HΦ $$ [//]
    · simp only [encode_some]; wp_expr_simp; wp_pures
      wp_apply wp_checkKeySecrecy c lcomp pw .init si $$ [] with -
      · iframe Hctx Hc Hinv Hsess
      wp_pures; iapply HΦ $$ [//]
  · iapply IH $$ [] []
    · iframe Hc Hctx Hoctx Hpred Hpuid Hmpw Hinv
    · inext; iintro -; itrivial

@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wp_do_server]
theorem wp_doServer [TicketLock.TicketLockG GF] (c : Val) (lcomp : Loc) (lk db : Val)
    (alist : Cryptis.TermMap Val) (pw : Term) :
    {{ channel c ∗ cryptisCtx ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) ∗
       serverLock lk db (fun _ => pw) alist ∗ opaqueDB (fun _ => pw) alist ∗
       inv gameN (gameInv lcomp pw) }}
      hl(&doServer &c #lcomp &lk &db)
    {{ RET hl_val(#()); True }} := by
  iloeb as IH
  iintro %Φ ⟨#Hc, #Hctx, #Hoctx, #Hpred, #Hlock, #Hodb, #Hinv⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_fork $$ [HΦ]
  · wp_pures
    wp_apply wp_lockedServer lk db c (fun _ => pw) alist (fun _ _ => iprop(True))
      (fun _ => iprop(False)) (fun _ => iprop(True)) $$ []
      with %r (%rfl | ⟨%si, %rfl, -, -, #Hsess, -⟩)
    · iframe Hctx Hoctx Hpred Hc Hlock Hodb
      iintro %si - !>; isplit <;> itrivial
    · simp only [encode_none]; wp_expr_simp; wp_pures; iapply HΦ $$ [//]
    · simp only [encode_some]; wp_expr_simp; wp_pures
      wp_apply wp_checkKeySecrecy c lcomp pw .resp si $$ [] with -
      · iframe Hctx Hc Hinv Hsess
      wp_pures; iapply HΦ $$ [//]
  · iapply IH $$ [] []
    · iframe Hc Hctx Hoctx Hpred Hlock Hodb Hinv
    · inext; iintro -; itrivial

@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.wp_game]
theorem wp_game [TicketLock.TicketLockG GF] (c : Val) :
    cryptisCtx -∗ channel c -∗ opaqueCtx -∗
    opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) -∗
    WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #Hoctx #Hpred
  wp_rec; wp_pures
  ihave #Hpuid : isPublic (Term.int 0) $$ []
  · exact true_intro.trans (isPublic_int 0).mpr
  wp_apply wp_mkPassword $$ Hctx with %pw ⟨#Hmpw, Hspw, Hsfile, Htok⟩
  wp_pures
  wp_apply AList.Impure.wp_empty ⊤ $$ [//] with %db Hdb
  wp_pures
  wp_apply wp_register db (∅ : Cryptis.TermMap Val) (fun _ => (pw : Term)) (Term.int 0) pw
    (by simp) rfl $$ [Htok Hdb] with %file ⟨#Hfile, Hdb, Hlogs, #Hodb⟩
  · iframe Hctx Hoctx Hpuid Hmpw Htok Hdb
    unfold opaqueLogs opaqueDB
    rw [(bigSepM_empty).to_eq, (bigSepM_empty).to_eq]
    isplit <;> itrivial
  wp_pures
  wp_apply wp_newServerLock db (fun _ => (pw : Term)) _ $$ [Hdb Hlogs] with %lk #Hlock
  · iframe Hdb Hlogs
  wp_pures
  wp_alloc lcomp with Hlcomp
  imod inv_alloc gameN ⊤ (gameInv lcomp pw) $$ [Hlcomp Hspw Hsfile] with #Hinv
  · inext; iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe Hlcomp Hspw Hsfile
  wp_pures
  wp_apply wp_fork $$ []
  · wp_pures
    wp_apply wp_fork $$ []
    · wp_pures
      wp_apply wp_fork $$ []
      · itrivial
      · wp_apply wp_compromiseLongTermKeys c lcomp pw (encode file) $$ [] with -
        · iframe Hctx Hc Hfile Hinv
        itrivial
    · wp_apply wp_doServer c lcomp lk db _ pw $$ [] with -
      · iframe Hc Hctx Hoctx Hpred Hlock Hodb Hinv
      itrivial
  · wp_apply wp_doClient c lcomp (Term.int 0) pw $$ [] with -
    · iframe Hc Hctx Hoctx Hpred Hpuid Hmpw Hinv
    itrivial

end

#rocq_ignore cryptis.examples.opaque.games.forward_secrecy.F
  "Subsumed by BundledGFunctors typeclass synthesis: opaque_forward_secrecy holds for any suitable GF"

/-- The forward secrecy game never gets stuck: sessions completed before compromise keep their
keys secret afterwards. -/
@[rocq_alias cryptis.examples.opaque.games.forward_secrecy.opaque_forward_secrecy]
theorem opaque_forward_secrecy {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [TicketLock.TicketLockG GF] [OpaqueGpreS GF] {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, Hsenc, Hhash⟩
  imod opaqueGS_alloc CoPset.subseteq_top $$ Hhash Hsenc with ⟨%_, #Hoctx, Htok, -, -⟩
  imod opaquePred_set (fun _ _ => iprop(True)) (fun _ => iprop(False)) $$ Htok with #Hpred
  iapply wp_game $$ Hctx Hc Hoctx Hpred

end CryptisExamples.OPAQUE.ForwardSecrecy
