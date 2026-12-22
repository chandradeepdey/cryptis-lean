module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import Iris.HeapLang.Lib.Par
public import CryptisExamples.OPAQUE.Games.Base

/-! Key-compromise impersonation (KCI) resistance for OPAQUE.

An attacker who steals the server's file can impersonate the server, but cannot impersonate the
client to the server. In this game, the server's file leaks, one client and one server session
run in parallel, and the key returned by the server must stay unguessable. -/

@[expose] public section

namespace CryptisExamples.OPAQUE.KCI

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  BigSepM Term Iris.Std
open CryptisExamples CryptisExamples.OPAQUE CryptisExamples.OPAQUE.Games

/-- Receive a guess from the attacker and assert it does not equal the returned session result. -/
@[rocq_alias cryptis.examples.opaque.games.kci.check_key_secrecy]
def checkKeySecrecy : Val := hl_val%
  λ c r,
    bind: r := r in
    let guess := &HL.recv c;
    assert(~ (&HL.eqTerm r guess))

/-- Leak the server's file, run one client and one server session in parallel, and check that
the server's result stays unguessable. -/
@[rocq_alias cryptis.examples.opaque.games.kci.game]
noncomputable def game : Val := hl_val%
  λ c,
    let uid := &(encode (Term.int 0));
    let pw := &mkPassword #();
    let db := &AList.Impure.new #();
    let file := &register db uid pw;
    &HL.send c file;
    let rs := (&Client.session uid c pw ‖ &Server.session db c);
    &checkKeySecrecy c (snd(rs))

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- KCI resistance for the server: nothing is assumed about the file. -/
@[rocq_alias cryptis.examples.opaque.games.kci.kci_key_secrecy]
theorem kci_key_secrecy (pw : Term) (si : SessInfo) :
    session (GF := GF) pw (fun _ => iprop(False)) .resp si -∗
    □ (isPublic si.key → ▷ ◇ isPublic pw) := by
  iintro #Hsess !> #Hpk
  icases session_cases $$ Hsess with (#Hc | #Hnc)
  · icases session_compromised $$ Hsess Hc with ⟨-, (#Hppw | ⟨%h, -⟩)⟩
    · inext; imodintro; iexact Hppw
    · exact Role.noConfusion h
  · ihave #Hok := session_ok $$ Hsess Hnc
    icases Hok with ⟨#Hok₁, -⟩
    ihave #Hf := Hok₁ $$ Hpk
    inext; icases Hf with #⟨⟩

/-- The server's session result: if it succeeded, its key is public only if `pw` is. -/
@[rocq_alias cryptis.examples.opaque.games.kci.kci_res]
abbrev kciRes (pw : Term) (v : Val) : IProp GF :=
  iprop(⌜v = encode (none : Option Term)⌝ ∨
    ∃ si : SessInfo, ⌜v = encode (some si.result)⌝ ∗ □ (isPublic si.key → ▷ ◇ isPublic pw))

@[rocq_alias cryptis.examples.opaque.games.kci.wp_check_key_secrecy]
theorem wp_checkKeySecrecy (c v : Val) (pw : Term) :
    channel c -∗ □ (isPublic pw ↔ ▷ False) -∗ kciRes pw v -∗
      WP hl(&checkKeySecrecy &c &v) {{ _v, True }} := by
  iintro #Hc #Hspw (%rfl | ⟨%si, %rfl, #Hsk⟩) <;> wp_expr_simp
  · wp_rec; wp_pures; itrivial
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %guess #Hpg
  -- Split before the pure steps of `assert` so they strip the laters.
  by_cases e : si.result = guess
  · subst e
    ihave Hf : ▷ ▷ False $$ []
    · icases (isPublic_si_result si).mp $$ Hpg with ⟨-, #Hpk⟩
      ihave H := Hsk $$ Hpk
      inext
      iapply except0_later
      imod H with #Hppw
      imodintro
      icases Hspw with ⟨#Hspw₁, -⟩
      iapply Hspw₁ $$ Hppw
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
    · inext; itrivial

variable [OpaqueGS GF]

@[rocq_alias cryptis.examples.opaque.games.kci.wp_kci_client]
theorem wp_kci_client (c : Val) (uid pw : Term) :
    channel c -∗ cryptisCtx -∗ opaqueCtx -∗
    opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) -∗
    isPublic uid -∗ minted pw -∗
    WP hl(&Client.session &(encode uid) &c &(encode pw)) {{ _v, True }} := by
  iintro #Hc #Hctx #Hoctx #Hpred #Hpuid #Hmpw
  wp_apply wp_client_session uid pw c (fun _ _ => iprop(True)) (fun _ => iprop(False))
    (fun _ => iprop(True)) iprop(True) $$ [] with %r -
  · iframe Hctx Hoctx Hpred Hc Hpuid Hmpw
    isplit
    · itrivial
    · iintro %si - !>; isplit <;> itrivial
  · itrivial

@[rocq_alias cryptis.examples.opaque.games.kci.wp_kci_server]
theorem wp_kci_server (c db : Val) (alist : Cryptis.TermMap Val) (pw : Term) :
    channel c -∗ cryptisCtx -∗ opaqueCtx -∗
    opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) -∗
    opaqueDB (fun _ => pw) alist -∗
    AList.Impure.isAList db alist -∗
    opaqueLogs (fun _ => pw) alist -∗
    WP hl(&Server.session &db &c) {{ kciRes pw }} := by
  iintro #Hc #Hctx #Hoctx #Hpred #Hodb Hdb Hlogs
  wp_apply wp_server_session db c (fun _ => pw) alist (fun _ _ => iprop(True))
    (fun _ => iprop(False)) (fun _ => iprop(True)) $$ [Hdb Hlogs]
    with %r ⟨-, -, (%rfl | ⟨%si, %rfl, -, -, -, #Hsess, -⟩)⟩
  · iframe Hctx Hoctx Hpred Hc Hdb Hlogs Hodb
    iintro %si - !>; isplit <;> itrivial
  · ileft; ipureintro; rfl
  · iright
    iexists si
    isplit; · ipureintro; rfl
    iapply kci_key_secrecy $$ Hsess

@[rocq_alias cryptis.examples.opaque.games.kci.wp_game]
theorem wp_game [Spawn.SpawnG GF] (c : Val) :
    cryptisCtx -∗ channel c -∗ opaqueCtx -∗
    opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) -∗
    WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #Hoctx #Hpred
  wp_rec; wp_pures
  ihave #Hpuid : isPublic (Term.int 0) $$ []
  · exact true_intro.trans (isPublic_int 0).mpr
  wp_apply wp_mkPassword $$ Hctx with %pw ⟨#Hmpw, Hspw, Hsfile, Htok⟩
  wp_pures
  imod freeze_secret _ $$ Hspw with #Hspw
  wp_apply AList.Impure.wp_empty ⊤ $$ [//] with %db Hdb
  wp_pures
  wp_apply wp_register db (∅ : Cryptis.TermMap Val) (fun _ => (pw : Term)) (Term.int 0) pw
    (by simp) rfl $$ [Htok Hdb] with %file ⟨#Hfile, Hdb, Hlogs, #Hodb⟩
  · iframe Hctx Hoctx Hpuid Hmpw Htok Hdb
    unfold opaqueLogs opaqueDB
    rw [(bigSepM_empty).to_eq, (bigSepM_empty).to_eq]
    isplit <;> itrivial
  wp_pures
  imod steal_file $$ Hsfile with #Hst
  icases isPublic_opaqueFile $$ Hfile Hst with ⟨%t, %ht, #Hpt⟩
  rw [ht]
  wp_apply HL.wp_send $$ Hc Hpt
  wp_pures
  wp_apply Par.wp_par (fun _ => iprop(True)) (kciRes pw) $$ [] [Hdb Hlogs] with %vc %vs ⟨-, Hres⟩
  · iapply wp_kci_client $$ Hc Hctx Hoctx Hpred Hpuid Hmpw
  · iapply wp_kci_server $$ Hc Hctx Hoctx Hpred Hodb Hdb Hlogs
  inext
  wp_pures
  iapply wp_checkKeySecrecy $$ Hc Hspw Hres

end

#rocq_ignore cryptis.examples.opaque.games.kci.F
  "Subsumed by BundledGFunctors typeclass synthesis: opaque_kci_secure holds for any suitable GF"

/-- The KCI game never gets stuck: stealing the server's file does not let the attacker
impersonate the client to the server. -/
@[rocq_alias cryptis.examples.opaque.games.kci.opaque_kci_secure]
theorem opaque_kci_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [Spawn.SpawnG GF] [OpaqueGpreS GF] {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, Hsenc, Hhash⟩
  imod opaqueGS_alloc CoPset.subseteq_top $$ Hhash Hsenc with ⟨%_, #Hoctx, Htok, -, -⟩
  imod opaquePred_set (fun _ _ => iprop(True)) (fun _ => iprop(False)) $$ Htok with #Hpred
  iapply wp_game $$ Hctx Hc Hoctx Hpred

end CryptisExamples.OPAQUE.KCI
