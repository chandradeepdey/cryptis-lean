module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import CryptisExamples.OPAQUE.Games.Base

/-! Resistance against offline guessing for OPAQUE.

The client and the server run as many sessions as the attacker wants, while the attacker may also
query an OPRF oracle. The oracle has a dictionary of passwords, made of the client's password and of
any terms the attacker chooses; given a key `k`, it outputs `F_k(p)` for every password `p` of the
dictionary. At some point the server's file leaks, and the attacker may not query the oracle
anymore. Even then, the attacker cannot guess the envelope key derived from the password,
`F_{k_s}(pw)`. -/

@[expose] public section

namespace CryptisExamples.OPAQUE.OfflineGuessing

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  BigSepM Term Iris.Std
open CryptisExamples CryptisExamples.OPAQUE CryptisExamples.OPAQUE.Games

/-- The OPRF output at `p` under `k`. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.oprf]
noncomputable abbrev oprf (k p : Term) : Term :=
  hashResult "H" (Spec.ofList [p, (hashResult "H" p).exp k])

/-- Answer a query for the passwords `ps` under `k`. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.oracle_answer]
def oracleAnswer : Val := hl_val%
  rec loop c k ps :=
    match ps with
    | none() => #()
    | some(p) =>
      &HL.send c (&OPAQUE.oprf k (fst(p)));
      loop c k (snd(p))

/-- One query: the attacker picks a key and a dictionary, to which the oracle adds the password. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.oracle_query]
def oracleQuery : Val := hl_val%
  λ c pw,
    let k := &HL.recv c;
    bind: dict := &HL.listOfTerm (&HL.recv c) in
    &oracleAnswer c k (some((pw, dict)))

/-- The oracle answers queries until the attacker stops it. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.oracle_phase]
def oraclePhase : Val := hl_val%
  rec loop c pw :=
    if &HL.eqTerm (&HL.recv c) &(encode (Term.int 0)) then #()
    else (&oracleQuery c pw; loop c pw)

/-- The envelope key, which the game computes from the password and the file. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.envelope_key]
def envelopeKey : Val := hl_val%
  λ pw file,
    bind: l := &HL.listOfTerm file in
    list_match [k_s, _p_s, _P_s, _P_u, _envelope] := l in
    some(&HL.deriveSEncKey (&OPAQUE.oprf k_s pw))

/-- Repeatedly spawn client sessions. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.do_client]
def doClient : Val := hl_val%
  rec loop c uid pw :=
    fork(loop c uid pw);
    &Client.session uid c pw;
    #()

/-- Repeatedly spawn server sessions. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.do_server]
noncomputable def doServer : Val := hl_val%
  rec loop c lk db :=
    fork(loop c lk db);
    &lockedServer lk db c;
    #()

/-- Run client and server sessions in parallel with the oracle phase, then leak the file and check
that the attacker cannot guess the envelope key. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.game]
noncomputable def game : Val := hl_val%
  λ c,
    let uid := &(encode (Term.int 0));
    let pw := &mkPassword #();
    let db := &AList.Impure.new #();
    let file := &register db uid pw;
    let lk := &newServerLock #();
    fork(&doClient c uid pw);
    fork(&doServer c lk db);
    &oraclePhase c pw;
    &HL.send c file;
    bind: rw := &envelopeKey pw file in
    let guess := &HL.recv c;
    assert(~ (&HL.eqTerm rw guess))

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_oracle_answer]
theorem wp_oracleAnswer (c : Val) (pw k : Term) (ps : List Term) :
    {{ channel c ∗ hashPred (opN.@"H") HPred ∗
       isPublic k ∗ minted pw ∗ □ oracleOk pw k ∗
       □ (∀ p : Term, ⌜p ∈ ps⌝ → isPublic p ∨ ⌜p = pw⌝) }}
      hl(&oracleAnswer &c &(encode k) &(encode ps))
    {{ RET hl_val(#()); True }} := by
  induction ps with
  | nil =>
    iintro %Φ ⟨#Hc, #HpredH, #Hpk, #Hmpw, #Hok, #Hps⟩ HΦ
    rw [encode_nil]
    wp_rec; wp_pures
    iapply HΦ $$ [//]
  | cons p ps ih =>
    iintro %Φ ⟨#Hc, #HpredH, #Hpk, #Hmpw, #Hok, #Hps⟩ HΦ
    rw [encode_cons]
    wp_rec; wp_pures
    ihave #Hpp : isPublic p ∨ ⌜p = pw⌝ $$ []
    · iapply Hps $$ %p
      ipureintro; exact List.mem_cons_self
    unfold OPAQUE.oprf
    wp_pures
    wp_apply wp_H'
    wp_apply HL.wp_texp_exp
    wp_list
    wp_apply wp_H
    wp_apply HL.wp_send $$ Hc []
    · icases Hpp with (#Hpp | %hpw)
      · iapply (isPublic_hash _).mpr; ileft
        iapply (isPublic_tag _ _).mpr
        simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
        isplit; · iexact Hpp
        iapply isPublic_exp $$ [] Hpk
        iapply (isPublic_hash _).mpr; ileft
        iapply (isPublic_tag _ _).mpr; iexact Hpp
      · subst p
        iapply isPublic_hash_intro $$ HpredH [] []
        · simp only [minted_ofList_cons_cons, minted_ofList_singleton]
          isplit; · iexact Hmpw
          iapply minted_exp_intro
          isplit
          · iapply (minted_hashResult "H" _).mpr $$ Hmpw
          · iapply isPublic_minted $$ Hpk
        · inext; iintro !>
          iexists pw, k
          isplit; · ipureintro; rfl
          iexact Hok
    wp_pures
    iapply ih $$ [] HΦ
    iframe Hc HpredH Hpk Hmpw Hok
    iintro !> %p' %hp'
    iapply Hps $$ %p'
    ipureintro; exact List.mem_cons_of_mem p hp'

variable [OpaqueGS GF]

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_oracle_query]
theorem wp_oracleQuery (c : Val) (pw : Term) (file : Val) :
    {{ cryptisCtx ∗ channel c ∗ opaqueCtx ∗ minted pw ∗
       opaqueFile pw file ∗ oracleUsed pw ∗ termToken pw ↑(opN.@"stolen") }}
      hl(&oracleQuery &c &(encode pw))
    {{ (v : Val), RET v; termToken pw ↑(opN.@"stolen") }} := by
  iintro %Φ ⟨#Hctx, #Hc, ⟨#HpredH, -⟩, #Hmpw, #Hfile, #Hused, Htok⟩ HΦ
  icases Hfile with ⟨%k_s, %p_s, %p_u, %envelope, %rfl, -, #Hkey, #Hsk, -⟩
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %k #Hpk
  by_cases hne : k = (k_s : Term)
  · subst hne
    icases Hsk with ⟨#Hsk₁, -⟩
    ihave #Hst := Hsk₁ $$ Hpk
    wp_pures
    icases Hst with #Hst
    iunfold stolen at Hst
    icases termMeta_token CoPset.subseteq_refl $$ Htok Hst with ⟨⟩
  · wp_pures
    wp_apply HL.wp_recv $$ Hc with %dict #Hpdict
    wp_apply HL.wp_listOfTerm
    cases h : Spec.toList dict with
    | none =>
      simp only [encode_none]; wp_expr_simp; wp_pures
      iapply HΦ $$ Htok
    | some l =>
      have hdict : dict = Spec.ofList l := Spec.toList_eq_some_iff.mp h
      subst hdict
      simp only [encode_some]; wp_expr_simp; wp_pures
      have hcons : hl_val(some((&(encode pw), &(encode l)))) = encode (pw :: l) := by
        rw [encode_cons]
      rw [hcons]
      wp_apply wp_oracleAnswer c pw k (pw :: l) $$ [] with -
      · iframe Hc HpredH Hpk Hmpw
        isplit
        · iintro !>
          isplit; · iexact Hused
          iexists k_s
          iframe Hkey
          ipureintro; exact hne
        · irevert Hpdict
          rw [(isPublic_ofList l).to_eq]
          iintro #Hpl !> %p %hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · iright; ipureintro; rfl
          · ileft
            iapply BigSepL.bigSepL_mem hp' $$ Hpl
      iapply HΦ $$ Htok

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_oracle_phase]
theorem wp_oraclePhase (c : Val) (pw : Term) (file : Val) :
    {{ cryptisCtx ∗ channel c ∗ opaqueCtx ∗ minted pw ∗
       opaqueFile pw file ∗ oracleUsed pw ∗ termToken pw ↑(opN.@"stolen") }}
      hl(&oraclePhase &c &(encode pw))
    {{ RET hl_val(#()); termToken pw ↑(opN.@"stolen") }} := by
  iintro %Φ ⟨#Hctx, #Hc, #Hoctx, #Hmpw, #Hfile, #Hused, Htok⟩ HΦ
  iloeb as IH generalizing Htok
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %m -
  wp_eq_term hm
  · wp_pures; iapply HΦ $$ Htok
  · wp_pures
    wp_apply wp_oracleQuery c pw file $$ [Htok] with %_v Htok
    · iframe Hctx Hc Hoctx Hmpw Hfile Hused Htok
    wp_pures
    iapply IH $$ Htok HΦ

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_envelope_key]
theorem wp_envelopeKey (pw : Term) (file : Val) :
    {{ opaqueFile pw file }}
      hl(&envelopeKey &(encode pw) &file)
    {{ (k_s : Nonce), RET encode (some (((⟨oprf (k_s : Term) pw⟩ : Key .senc) : Term)));
      oprfKey pw k_s }} := by
  iintro %Φ ⟨%k_s, %p_s, %p_u, %envelope, %rfl, -, #Hkey, -⟩ HΦ
  wp_rec; wp_pures
  wp_apply HL.wp_listOfTerm
  rw [Spec.toList_ofList]
  simp only [encode_some]; wp_expr_simp; wp_pures
  wp_list_match k_s' p_s' P_s' P_u' envelope' with hlistEq
  · simp only [List.cons.injEq, and_true] at hlistEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hlistEq
    unfold OPAQUE.oprf
    wp_pures
    wp_apply wp_H'
    wp_apply HL.wp_texp_exp
    wp_list
    wp_apply wp_H
    wp_apply HL.wp_deriveSEncKey
    wp_pures
    imodintro
    rw [Key.encode_eq]
    iapply HΦ $$ %k_s Hkey
  · simp at hlistEq

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_do_client]
theorem wp_doClient (c : Val) (uid pw : Term) :
    {{ channel c ∗ cryptisCtx ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) ∗
       isPublic uid ∗ minted pw }}
      hl(&doClient &c &(encode uid) &(encode pw))
    {{ RET hl_val(#()); True }} := by
  iloeb as IH
  iintro %Φ ⟨#Hc, #Hctx, #Hoctx, #Hpred, #Hpuid, #Hmpw⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_fork $$ [HΦ]
  · wp_pures
    wp_apply wp_client_session uid pw c (fun _ _ => iprop(True)) (fun _ => iprop(False))
      (fun _ => iprop(True)) iprop(True) $$ [] with %r -
    · iframe Hctx Hoctx Hpred Hc Hpuid Hmpw
      isplit
      · itrivial
      · iintro %si - !>; isplit <;> itrivial
    wp_pures; iapply HΦ $$ [//]
  · iapply IH $$ [] []
    · iframe Hc Hctx Hoctx Hpred Hpuid Hmpw
    · inext; iintro -; itrivial

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_do_server]
theorem wp_doServer [TicketLock.TicketLockG GF] (c lk db : Val) (alist : Cryptis.TermMap Val)
    (pw : Term) :
    {{ channel c ∗ cryptisCtx ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) ∗
       serverLock lk db (fun _ => pw) alist ∗ opaqueDB (fun _ => pw) alist }}
      hl(&doServer &c &lk &db)
    {{ RET hl_val(#()); True }} := by
  iloeb as IH
  iintro %Φ ⟨#Hc, #Hctx, #Hoctx, #Hpred, #Hlock, #Hodb⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_fork $$ [HΦ]
  · wp_pures
    wp_apply wp_lockedServer lk db c (fun _ => pw) alist (fun _ _ => iprop(True))
      (fun _ => iprop(False)) (fun _ => iprop(True)) $$ [] with %r -
    · iframe Hctx Hoctx Hpred Hc Hlock Hodb
      iintro %si - !>; isplit <;> itrivial
    wp_pures; iapply HΦ $$ [//]
  · iapply IH $$ [] []
    · iframe Hc Hctx Hoctx Hpred Hlock Hodb
    · inext; iintro -; itrivial

@[rocq_alias cryptis.examples.opaque.games.offline_guessing.wp_game]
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
  wp_apply wp_newServerLock db (fun _ => (pw : Term)) _ $$ [Hdb Hlogs] with %lk #Hlock
  · iframe Hdb Hlogs
  wp_pures
  wp_apply wp_fork $$ [Hsfile]
  · wp_pures
    wp_apply wp_fork $$ [Hsfile]
    · wp_pures
      imod use_oracle $$ Hsfile with ⟨#Hused, Htok⟩
      wp_apply wp_oraclePhase c pw (encode file) $$ [Htok] with Htok
      · iframe Hctx Hc Hoctx Hmpw Hfile Hused Htok
      wp_pures
      imod termMeta_set (N := opN.@"stolen") true CoPset.subseteq_refl $$ Htok with #Hst
      ihave #Hst' : stolen (pw : Term) $$ []
      · unfold stolen; iexact Hst
      icases isPublic_opaqueFile $$ Hfile Hst' with ⟨%t, %ht, #Hpt⟩
      obtain rfl : file = t := Term.encode_injective ht
      wp_apply HL.wp_send $$ Hc Hpt
      wp_pures
      wp_apply wp_envelopeKey pw (encode file) $$ Hfile with %k_s #Hkey
      simp only [encode_some]; wp_expr_simp; wp_pures
      wp_apply HL.wp_recv $$ Hc with %guess #Hpguess
      by_cases e : ((⟨oprf (k_s : Term) pw⟩ : Key .senc) : Term) = guess
      · subst e
        icases Hoctx with ⟨#HpredH, -⟩
        irevert Hpguess
        rw [(isPublic_coe_key _).to_eq]
        unfold oprf
        iintro #Hpguess
        ihave #Hf : ▷ False $$ []
        · icases isPublic_hash_elim $$ HpredH Hpguess with (#Hp | ⟨-, #Hcontra⟩)
          · irevert Hp
            simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
            iintro ⟨#Hppw, -⟩
            icases Hspw with ⟨#Hspw₁, -⟩
            iapply Hspw₁ $$ Hppw
          · inext
            iapply HPred_oprfKey $$ Hkey Hcontra
        wp_pures
        icases Hf with ⟨⟩
      · wp_pures
        wp_apply Assert.wp_assert
        wp_apply HL.wp_eqTerm
        wp_pures
        imodintro
        isplit
        · ipureintro; simp [e]
        · inext; itrivial
    · wp_apply wp_doServer c lk db _ pw $$ [] with -
      · iframe Hc Hctx Hoctx Hpred Hlock Hodb
      itrivial
  · wp_apply wp_doClient c (Term.int 0) pw $$ [] with -
    · iframe Hc Hctx Hoctx Hpred Hpuid Hmpw
    itrivial

end

#rocq_ignore cryptis.examples.opaque.games.offline_guessing.F
  "Subsumed by BundledGFunctors typeclass synthesis: opaque_offline_guessing holds for any suitable GF"

/-- The offline guessing game never gets stuck: even after querying the OPRF oracle and stealing
the server file, the attacker cannot guess the envelope key. -/
@[rocq_alias cryptis.examples.opaque.games.offline_guessing.opaque_offline_guessing]
theorem opaque_offline_guessing {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [TicketLock.TicketLockG GF] [OpaqueGpreS GF] {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, Hsenc, Hhash⟩
  imod opaqueGS_alloc CoPset.subseteq_top $$ Hhash Hsenc with ⟨%_, #Hoctx, Htok, -, -⟩
  imod opaquePred_set (fun _ _ => iprop(True)) (fun _ => iprop(False)) $$ Htok with #Hpred
  iapply wp_game $$ Hctx Hc Hoctx Hpred

end CryptisExamples.OPAQUE.OfflineGuessing
