module

public import Cryptis.Adequacy
public import Cryptis.Upstream.Iris.HeapLangAssert
public import Iris.HeapLang.Lib.Assert
public import Iris.HeapLang.Lib.Par
public import CryptisExamples.OPAQUE.Games.Base

/-! Unpredictability of the server's OPRF in OPAQUE.

The client and the server run as many rounds of OPAQUE as the attacker wants, each round a client
and a server session in parallel. Once they stop, the game hands a fresh value `p` to the attacker,
which must guess `F_{k_s}(p)` without interacting with the server or seeing the file. -/

@[expose] public section

namespace CryptisExamples.OPAQUE.OprfEvaluation

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation
  BigSepFinset BigSepS BigSepM Term Iris.Std
open CryptisExamples CryptisExamples.OPAQUE CryptisExamples.OPAQUE.Games

/-- Run one server session and one client session in parallel. -/
@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.round]
noncomputable def round : Val := hl_val%
  λ c db uid pw,
    (&Server.session db c ‖ &Client.session uid c pw)

/-- Run rounds until the attacker sends `Term.int 0`. -/
@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.rounds]
noncomputable def rounds : Val := hl_val%
  rec loop c db uid pw :=
    if &HL.eqTerm (&HL.recv c) &(encode (Term.int 0)) then #()
    else (&round c db uid pw; loop c db uid pw)

/-- Hand a fresh value `p` to the attacker and check that it cannot guess `F_{k_s}(p)`. -/
@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.oprf_challenge]
def oprfChallenge : Val := hl_val%
  λ c file,
    bind: file_l := &HL.listOfTerm file in
    list_match [k_s, _p_s, _P_s, _P_u, _envelope] := file_l in
    let p := &HL.mkNonce #();
    &HL.send c p;
    assert(~ (&HL.eqTerm (&HL.recv c) (&OPAQUE.oprf k_s p)))

/-- Set up the user and server, run rounds, and then run the OPRF challenge. -/
@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.game]
noncomputable def game : Val := hl_val%
  λ c,
    let uid := &(encode (Term.int 0));
    let pw := &mkPassword #();
    let db := &AList.Impure.new #();
    let file := &register db uid pw;
    &rounds c db uid pw;
    &oprfChallenge c file

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [OpaqueGS GF]
local bi (IProp GF)

@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.wp_rounds]
theorem wp_rounds [Spawn.SpawnG GF] (c db : Val) (alist : Cryptis.TermMap Val)
    (pwOf : Term → Term) (uid pw : Term) :
    {{ cryptisCtx ∗ channel c ∗ opaqueCtx ∗
       opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) ∗
       opaqueDB pwOf alist ∗ isPublic uid ∗ minted pw ∗
       AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist }}
      hl(&rounds &c &db &(encode uid) &(encode pw))
    {{ RET hl_val(#()); AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist }} := by
  iintro %Φ ⟨#Hctx, #Hc, #Hoctx, #Hpred, #Hodb, #Hpuid, #Hmpw, Hdb, Hlogs⟩ HΦ
  iloeb as IH generalizing Hdb Hlogs
  wp_rec; wp_pures
  wp_apply HL.wp_recv $$ Hc with %m -
  wp_eq_term hm
  · wp_pures; iapply HΦ $$ [Hdb Hlogs]; iframe Hdb Hlogs
  · wp_pures
    unfold round
    wp_pures
    wp_apply Par.wp_par
        (fun _ => iprop(AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist))
        (fun _ => iprop(True))
      $$ [Hdb Hlogs] [] with %_v₁ %_v₂ ⟨⟨Hdb, Hlogs⟩, -⟩
    · wp_apply wp_server_session db c pwOf alist (fun _ _ => iprop(True)) (fun _ => iprop(False))
        (fun _ => iprop(True)) $$ [Hdb Hlogs] with %_r ⟨Hdb, Hlogs, -⟩
      · iframe Hctx Hoctx Hpred Hc Hdb Hlogs Hodb
        iintro %si - !>; isplit <;> itrivial
      iframe Hdb Hlogs
    · wp_apply wp_client_session uid pw c (fun _ _ => iprop(True)) (fun _ => iprop(False))
        (fun _ => iprop(True)) iprop(True) $$ [] with %_r -
      · iframe Hctx Hoctx Hpred Hc Hpuid Hmpw
        isplit
        · itrivial
        · iintro %si - !>; isplit <;> itrivial
      itrivial
    inext
    wp_pures
    iapply IH $$ Hdb Hlogs HΦ

@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.wp_oprf_challenge]
theorem wp_oprfChallenge (c : Val) (pw : Term) (file : Val) (B : OprfTermSet) :
    {{ cryptisCtx ∗ channel c ∗ opaqueCtx ∗ opaqueFile pw file ∗
       oprfLog pw B ∗ fileSecret pw }}
      hl(&oprfChallenge &c &file)
    {{ (v : Val), RET v; True }} := by
  iintro %Φ ⟨#Hctx, #Hc, ⟨#HpredH, -⟩, #Hfile, ⟨Hauth, #HmB⟩, Hsfile⟩ HΦ
  icases Hfile with ⟨%k_s, %p_s, %p_u, %envelope, %rfl, -, -, #Hsk, #Hek, -⟩
  wp_rec; wp_pures
  wp_apply HL.wp_listOfTerm
  rw [Spec.toList_ofList]
  simp only [encode_some]; wp_expr_simp; wp_pures
  wp_list_match k_s' p_s' P_s' P_u' envelope' with hlistEq
  · simp only [List.cons.injEq, and_true] at hlistEq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hlistEq
    wp_apply HL.wp_mkNonce_freshN B.toList.toFinset (fun _ => iprop(True)) (fun _ => iprop(False))
        (fun t => {(t : Term)}) $$ Hctx [] [] with %p %hFresh #Hmp #Hpp - - Htokp
    · iintro %t %ht
      have htB : t ∈ B := by
        simpa using ht
      iapply bigSepS_forall.mp $$ HmB %t %htB
    · iintro %t
      iapply (bigSepFinset_singleton (t : Term)).mpr
      iintro !>; isplit <;> (iintro #H; iexact H)
    ihave Htokp : termToken (p : Term) ⊤ $$ [Htokp]
    · iapply (bigSepFinset_singleton (p : Term)).mp $$ Htokp
    wp_pures
    wp_apply HL.wp_send $$ Hc []
    · icases Hpp with ⟨-, #Hpp₂⟩
      iapply Hpp₂; inext; iintro !>; itrivial
    wp_pures
    wp_apply Assert.wp_assert
    unfold OPAQUE.oprf
    wp_pures
    wp_apply wp_H'
    wp_apply HL.wp_texp_exp
    wp_list
    wp_apply wp_H
    wp_apply HL.wp_recv $$ Hc with %y #Hpy
    wp_eq_term hy
    · subst hy
      icases isPublic_hash_elim $$ HpredH Hpy with (#Hp | ⟨-, #Hcontra⟩)
      · irevert Hp
        simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
        iintro ⟨-, #Hp⟩
        have hnd : (hashResult "H" (p : Term)).isDh = false := rfl
        ihave #Hq := isPublic_oprf pw k_s (hashResult "H" (p : Term)) hnd $$ Hsk Hek Hp
        wp_pures
        icases Hq with (#Hst | #Hq)
        · icases fileSecret_stolen $$ Hsfile Hst with ⟨⟩
        · ihave %hpB := oprfLog_queried pw B (hashResult "H" (p : Term)) $$ [Hauth] Hq
          · unfold oprfLog; iframe Hauth HmB
          have hpMem : hashResult "H" (p : Term) ∈ B.toList.toFinset := by
            simpa using hpB
          exfalso
          refine hFresh _ hpMem ?_
          exact Term.Subterm.hash (Term.Subterm.tag Term.Subterm.refl)
      · wp_pures
        ihave #Hused := HPred_oracleUsed (p : Term) _ $$ Hcontra
        iunfold oracleUsed at Hused
        icases termMeta_token CoPset.subseteq_top $$ Htokp Hused with ⟨⟩
    · wp_pures
      imodintro
      isplit
      · ipureintro; rfl
      · inext; iapply HΦ $$ [//]
  · simp at hlistEq

@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.wp_game]
theorem wp_game [Spawn.SpawnG GF] (c : Val) :
    cryptisCtx -∗ channel c -∗ opaqueCtx -∗
    opaquePred (fun _ _ => iprop(True)) (fun _ => iprop(False)) -∗
    WP hl(&game &c) {{ _v, True }} := by
  iintro #Hctx #Hc #Hoctx #Hpred
  wp_rec; wp_pures
  ihave #Hpuid : isPublic (Term.int 0) $$ []
  · exact true_intro.trans (isPublic_int 0).mpr
  wp_apply wp_mkPassword $$ Hctx with %pw ⟨#Hmpw, -, Hsfile, Htok⟩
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
  wp_apply wp_rounds c db _ (fun _ => (pw : Term)) (Term.int 0) pw $$ [Hdb Hlogs] with ⟨-, Hlogs⟩
  · iframe Hctx Hc Hoctx Hpred Hodb Hpuid Hmpw Hdb Hlogs
  wp_pures
  have hins : (∅ : Cryptis.TermMap Val).insert (Term.int 0) (encode file) =
      Iris.Std.insert (∅ : Cryptis.TermMap Val) (Term.int 0) (encode file) := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    by_cases hku : Term.int 0 = k
    · subst hku
      simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, ↓reduceIte]
      exact (LawfulPartialMap.get?_insert_eq (m := (∅ : Cryptis.TermMap Val))
        (k := Term.int 0) (v := encode file) rfl).symm
    · simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, hku,
        ↓reduceIte]
      exact (LawfulPartialMap.get?_insert_ne (m := (∅ : Cryptis.TermMap Val))
        (k := Term.int 0) (k' := k) (v := encode file) hku).symm
  irevert Hlogs
  unfold opaqueLogs
  rw [hins]
  iintro Hlogs
  icases (bigSepM_insert (m := (∅ : Cryptis.TermMap Val)) (i := Term.int 0) (x := encode file)
    (LawfulPartialMap.get?_empty (k := Term.int 0))).mp $$ Hlogs with ⟨⟨%B, Hlog⟩, -⟩
  wp_apply wp_oprfChallenge c pw (encode file) B $$ [Hlog Hsfile] with %_v -
  · iframe Hctx Hc Hoctx Hfile Hlog Hsfile
  itrivial

end

#rocq_ignore cryptis.examples.opaque.games.oprf_evaluation.F
  "Subsumed by BundledGFunctors typeclass synthesis: opaque_oprf_secure holds for any suitable GF"

/-- The OPRF evaluation game never gets stuck: the attacker cannot evaluate the server's OPRF on a
fresh value without interacting with the server or stealing the file. -/
@[rocq_alias cryptis.examples.opaque.games.oprf_evaluation.opaque_oprf_secure]
theorem opaque_oprf_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF]
    [Spawn.SpawnG GF] [OpaqueGpreS GF] {σ₁ σ₂ : State} {t₂ : List Exp} {e₂ : Exp}
    (h : ([hl(&HL.runNetwork &game)], σ₁) -·->ₜₚ* (t₂, σ₂)) (he : e₂ ∈ t₂) :
    PrimStep.NotStuck (e₂, σ₂) := by
  refine (cryptis_adequacy (GF := GF) game σ₁ (fun _ => True) fun c => ?_).adequate_not_stuck
    t₂ σ₂ e₂ rfl h he
  iintro #Hctx #Hc ⟨-, -, Hsenc, Hhash⟩
  imod opaqueGS_alloc CoPset.subseteq_top $$ Hhash Hsenc with ⟨%_, #Hoctx, Htok, -, -⟩
  imod opaquePred_set (fun _ _ => iprop(True)) (fun _ => iprop(False)) $$ Htok with #Hpred
  iapply wp_game $$ Hctx Hc Hoctx Hpred

end CryptisExamples.OPAQUE.OprfEvaluation
