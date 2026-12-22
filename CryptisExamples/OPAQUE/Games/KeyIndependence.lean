module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import CryptisExamples.OPAQUE.Games.Base

/-! Key independence for OPAQUE.

The client and the server run sessions in parallel while neither the password nor the file leaks.
Each time the server completes a session, it checks that the attacker cannot guess the key, and
then leaks the key. -/

@[expose] public section

namespace CryptisExamples.OPAQUE.KeyIndependence

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  BigSepM Term Iris.Std
open CryptisExamples CryptisExamples.OPAQUE CryptisExamples.OPAQUE.Games

/-- The namespace used to mark released sessions. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.gameN]
def gameN : Namespace := nroot.@"game"

/-- Receive a guess and assert it does not equal `r`. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.check_key_secrecy]
def checkKeySecrecy : Val := hl_val%
  λ c r,
    let guess := &HL.recv c;
    assert(~ (&HL.eqTerm r guess))

/-- Repeatedly spawn client sessions. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.do_client]
def doClient : Val := hl_val%
  rec loop c uid pw :=
    fork(loop c uid pw);
    &Client.session uid c pw;
    #()

/-- Repeatedly spawn server sessions, checking each session key before leaking it. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.do_server]
noncomputable def doServer : Val := hl_val%
  rec loop c lk db :=
    fork(loop c lk db);
    (bind: r := &lockedServer lk db c in
     &checkKeySecrecy c r;
     &HL.send c r);
    #()

/-- Set up the user and server, fork client sessions, and run server sessions. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.game]
noncomputable def game : Val := hl_val%
  λ c,
    let uid := &(encode (Term.int 0));
    let pw := &mkPassword #();
    let db := &AList.Impure.new #();
    &register db uid pw;
    let lk := &newServerLock #();
    fork(&doClient c uid pw);
    &doServer c lk db

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- The server releases `si` once it has checked its key. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.released]
def released (si : SessInfo) : IProp GF := termMeta si.sshare gameN ()

instance released_persistent (si : SessInfo) : Persistent (released (GF := GF) si) := by
  unfold released; infer_instance

@[rocq_alias cryptis.examples.opaque.games.key_independence.wp_check_key_secrecy]
theorem wp_checkKeySecrecy (c : Val) (si : SessInfo) :
    {{ channel c ∗ termToken si.sshare ↑gameN ∗ □ (isPublic si.key → ▷ □ released si) }}
      hl(&checkKeySecrecy &c &(encode si.result))
    {{ RET hl_val(#()); termToken si.sshare ↑gameN }} := by
  iintro %Φ ⟨#Hc, Htok, #Hsk⟩ HΦ
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %guess #Hpg
  by_cases e : si.result = guess
  · subst e
    ihave Hf : ▷ False $$ [Htok]
    · icases (isPublic_si_result si).mp $$ Hpg with ⟨-, #Hpk⟩
      ihave Hrel := Hsk $$ Hpk
      inext
      unfold released
      iapply termMeta_token CoPset.subseteq_refl $$ Htok Hrel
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
    · inext; iapply HΦ $$ Htok

variable [OpaqueGS GF]

@[rocq_alias cryptis.examples.opaque.games.key_independence.wp_do_client]
theorem wp_doClient (c : Val) (uid pw : Term) :
    {{ channel c ∗ cryptisCtx ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) released ∗
       isPublic uid ∗ minted pw }}
      hl(&doClient &c &(encode uid) &(encode pw))
    {{ RET hl_val(#()); True }} := by
  iloeb as IH
  iintro %Φ ⟨#Hc, #Hctx, #Hoctx, #Hpred, #Hpuid, #Hmpw⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_fork $$ [HΦ]
  · wp_pures
    wp_apply wp_client_session uid pw c (fun _ _ => iprop(True)) released
      (fun _ => iprop(True)) iprop(True) $$ [] with %r -
    · iframe Hctx Hoctx Hpred Hc Hpuid Hmpw
      isplit
      · itrivial
      · iintro %si - !>; isplit <;> itrivial
    wp_pures; iapply HΦ $$ [//]
  · iapply IH $$ [] []
    · iframe Hc Hctx Hoctx Hpred Hpuid Hmpw
    · inext; iintro -; itrivial

@[rocq_alias cryptis.examples.opaque.games.key_independence.wp_do_server]
theorem wp_doServer [TicketLock.TicketLockG GF] (c lk db : Val) (alist : Cryptis.TermMap Val)
    (pw : Term) :
    {{ channel c ∗ cryptisCtx ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) released ∗
       serverLock lk db (fun _ => pw) alist ∗ opaqueDB (fun _ => pw) alist ∗
       □ (isPublic pw ↔ ▷ False) }}
      hl(&doServer &c &lk &db)
    {{ RET hl_val(#()); True }} := by
  iloeb as IH
  iintro %Φ ⟨#Hc, #Hctx, #Hoctx, #Hpred, #Hlock, #Hodb, #Hspw⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_fork $$ [HΦ]
  · wp_pures
    wp_apply wp_lockedServer lk db c (fun _ => pw) alist (fun _ _ => iprop(True)) released
      (fun si => termToken si.sshare (⊤ \ ↑opN)) $$ []
      with %r (%rfl | ⟨%si, %rfl, -, ⟨-, #Hpuid, -⟩, #Hsess, Htok, -⟩)
    · iframe Hctx Hoctx Hpred Hc Hlock Hodb
      iintro %si Htok !>
      isplit
      · itrivial
      · iexact Htok
    · simp only [encode_none]; wp_expr_simp; wp_pures; iapply HΦ $$ [//]
    · simp only [encode_some]; wp_expr_simp; wp_pures
      ihave Hsk : ◇ □ (isPublic si.key → ▷ □ released si) $$ []
      · icases session_cases $$ Hsess with (#Hc' | #Hnc)
        · icases session_compromised $$ Hsess Hc' with ⟨-, (#Hppw | ⟨%h, -⟩)⟩
          · icases Hspw with ⟨#Hspw₁, -⟩
            ihave #Hf := Hspw₁ $$ Hppw
            imod Hf with ⟨⟩
          · exact Role.noConfusion h
        · ihave #Hok := session_ok $$ Hsess Hnc
          imodintro; iintro !> #Hpk
          icases Hok with ⟨#Hok₁, -⟩
          iapply Hok₁ $$ Hpk
      imod Hsk with #Hsk
      have hSub : (↑gameN : CoPset) ⊆ (⊤ : CoPset) \ ↑opN := by
        have hd : ↑gameN ## ↑opN := by solve_ndisj
        intro x hx
        exact LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top x hx, fun ho => hd x ⟨hx, ho⟩⟩
      ihave Htok := termToken_drop hSub $$ Htok
      wp_apply wp_checkKeySecrecy c si $$ [Htok] with Htok
      · iframe Hc Htok Hsk
      imod termMeta_set (N := gameN) () CoPset.subseteq_refl $$ Htok with #Hrel
      ihave #Hpr : isPublic si.result $$ []
      · iapply (isPublic_si_result si).mpr
        isplit; · iexact Hpuid
        iapply session_release $$ Hsess []
        inext; iintro !>; unfold released; iexact Hrel
      wp_pures
      wp_apply HL.wp_send $$ Hc Hpr
      wp_pures
      iapply HΦ $$ [//]
  · iapply IH $$ [] []
    · iframe Hc Hctx Hoctx Hpred Hlock Hodb Hspw
    · inext; iintro -; itrivial

@[rocq_alias cryptis.examples.opaque.games.key_independence.wp_game]
theorem wp_game [TicketLock.TicketLockG GF] (c : Val) :
    cryptisCtx -∗ channel c -∗ opaqueCtx -∗
    opaquePred (fun _ _ => iprop(True)) released -∗
    WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #Hoctx #Hpred
  wp_rec; wp_pures
  ihave #Hpuid : isPublic (Term.int 0) $$ []
  · exact true_intro.trans (isPublic_int 0).mpr
  wp_apply wp_mkPassword $$ Hctx with %pw ⟨#Hmpw, Hspw, -, Htok⟩
  wp_pures
  imod freeze_secret _ $$ Hspw with #Hspw
  wp_apply AList.Impure.wp_empty ⊤ $$ [//] with %db Hdb
  wp_pures
  wp_apply wp_register db (∅ : Cryptis.TermMap Val) (fun _ => (pw : Term)) (Term.int 0) pw
    (by simp) rfl $$ [Htok Hdb] with %file ⟨-, Hdb, Hlogs, #Hodb⟩
  · iframe Hctx Hoctx Hpuid Hmpw Htok Hdb
    unfold opaqueLogs opaqueDB
    rw [(bigSepM_empty).to_eq, (bigSepM_empty).to_eq]
    isplit <;> itrivial
  wp_pures
  wp_apply wp_newServerLock db (fun _ => (pw : Term)) _ $$ [Hdb Hlogs] with %lk #Hlock
  · iframe Hdb Hlogs
  wp_pures
  wp_apply wp_fork $$ []
  · wp_pures
    wp_apply wp_doServer c lk db _ pw $$ [] with -
    · iframe Hc Hctx Hoctx Hpred Hlock Hodb Hspw
    itrivial
  · wp_apply wp_doClient c (Term.int 0) pw $$ [] with -
    · iframe Hc Hctx Hoctx Hpred Hpuid Hmpw
    itrivial

end

#rocq_ignore cryptis.examples.opaque.games.key_independence.F
  "Subsumed by BundledGFunctors typeclass synthesis: opaque_key_independence holds for any suitable GF"

/-- The key independence game never gets stuck: leaking keys of other sessions does not help
the attacker guess a session's key. -/
@[rocq_alias cryptis.examples.opaque.games.key_independence.opaque_key_independence]
theorem opaque_key_independence {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [TicketLock.TicketLockG GF] [OpaqueGpreS GF] {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, Hsenc, Hhash⟩
  imod opaqueGS_alloc CoPset.subseteq_top $$ Hhash Hsenc with ⟨%_, #Hoctx, Htok, -, -⟩
  imod opaquePred_set (fun _ _ => iprop(True)) released $$ Htok with #Hpred
  iapply wp_game $$ Hctx Hc Hoctx Hpred

end CryptisExamples.OPAQUE.KeyIndependence
