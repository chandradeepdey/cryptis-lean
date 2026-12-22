module

public import Iris.HeapLang.Lib.Par
public import Cryptis.Adequacy
public import Cryptis.Role
public import Cryptis.Tactics

/-! Mutual authentication game for Needham–Schroeder–Lowe (NSL).

```
A --> B: {nA; pkA}@pkB
B --> A: {nA; nB; pkB}@pkA
A --> B: {nB}@pkB
```

An initiator and a responder run in parallel against the attacker, each recording its view of the
completed session `(pkI, pkR, [nI, nR])` in a reference `lI` or `lR`. If both complete and at least
one believes it talked to the honest peer, `nsl_secure` shows that both recorded the same session. -/

@[expose] public section

namespace CryptisExamples.NSLAuth

open Cryptis Iris Iris.BI Iris.HeapLang Iris.HeapLang.Par Iris.HeapLang.Spawn Iris.ProofMode
  Iris.ProgramLogic Language.Notation

/-- Initiator role of NSL, recording the session in `l`. -/
@[rocq_alias cryptis.examples.nsl_auth.init]
def init (N : Namespace) : Val := hl_val%
  λ c l skI pkR,
    let nI := &HL.mkNonce #();
    let pkI := &HL.pkey skI;
    let m1 := &HL.aenc pkR &(encode (Term.ofNamespace (N.@"m1")))
      (&HL.termOfList (nI :: pkI :: []));
    &HL.send c m1;
    bind: m2 := &HL.adec skI &(encode (Term.ofNamespace (N.@"m2"))) (&HL.recv c) in
    bind: m2 := &HL.listOfTerm m2 in
    list_match [nI', nR, pkR'] := m2 in
    guard: &HL.eqTerm nI' nI && &HL.eqTerm pkR' pkR in
    l ← &HL.termOfList (pkI :: pkR :: (&HL.termOfList (nI :: nR :: [])) :: []);
    let m3 := &HL.aenc pkR &(encode (Term.ofNamespace (N.@"m3"))) nR;
    &HL.send c m3;
    some(&HL.termOfList (nI :: nR :: []))

/-- Responder role of NSL, recording the session in `lR`. -/
@[rocq_alias cryptis.examples.nsl_auth.resp]
def resp (N : Namespace) : Val := hl_val%
  λ c lR skR,
    let pkR := &HL.pkey skR;
    bind: m1 := &HL.adec skR &(encode (Term.ofNamespace (N.@"m1"))) (&HL.recv c) in
    bind: m1 := &HL.listOfTerm m1 in
    list_match [nI, pkI] := m1 in
    guard: &HL.isAEncKey pkI in
    let nR := &HL.mkNonce #();
    lR ← &HL.termOfList (pkI :: pkR :: (&HL.termOfList (nI :: nR :: [])) :: []);
    let m2 := &HL.aenc pkI &(encode (Term.ofNamespace (N.@"m2")))
      (&HL.termOfList (nI :: nR :: pkR :: []));
    &HL.send c m2;
    bind: m3 := &HL.adec skR &(encode (Term.ofNamespace (N.@"m3"))) (&HL.recv c) in
    guard: &HL.eqTerm m3 nR in
    some((pkI, &HL.termOfList (nI :: nR :: [])))

/-- Authentication game: run initiator and responder in parallel and check that their recorded
sessions agree whenever either believes it talked to the honest peer. -/
@[rocq_alias cryptis.examples.nsl_auth.game]
def game (N : Namespace) : Val := hl_val%
  λ c,
    let skI := &HL.mkAEncKey #();
    let skR := &HL.mkAEncKey #();
    let pkI := &HL.pkey skI;
    let pkR := &HL.pkey skR;
    &HL.send c pkI;
    &HL.send c pkR;
    let pkR' := &HL.recv c;
    guard: &HL.isAEncKey pkR' in
    let lI := ref(&HL.recv c);
    let lR := ref(&HL.recv c);
    let res := &(init N) c lI skI pkR' ‖ &(resp N) c lR skR;
    bind: _ := fst(res) in
    bind: resR := snd(res) in
    let pkI' := fst(resR);
    if &HL.eqTerm pkR pkR' || &HL.eqTerm pkI pkI' then
      some(&HL.eqTerm (!lI) (!lR))
    else some(#true)

section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- One of the two participants is compromised. -/
@[rocq_alias cryptis.examples.nsl_auth.corrupt]
noncomputable abbrev corrupt (skI skR : Key .aenc) : IProp GF :=
  iprop(isPublic skI ∨ isPublic skR)

@[rocq_alias cryptis.examples.nsl_auth.corrupt_persistent]
instance corrupt_persistent (skI skR : Key .aenc) : Persistent (corrupt (GF := GF) skI skR) :=
  inferInstance

@[rocq_alias cryptis.examples.nsl_auth.corruptE]
theorem corrupt_elim (skI skR : Key .aenc) :
    corrupt (GF := GF) skI skR -∗
    □ (isPublic skI ↔ ▷ False) -∗
    □ (isPublic skR ↔ ▷ False) -∗
    ▷ False := by
  iintro (#H | #H) #HsI #HsR
  · iapply HsI $$ H
  · iapply HsR $$ H

/-- The session `(pkI, pkR, sk)` is permanently recorded at `l`. -/
@[rocq_alias cryptis.examples.nsl_auth.session]
abbrev session (l : Loc) (skI skR : Key .aenc) (sk : Term) : IProp GF :=
  iprop(l ↦{.discard} (encode (Spec.ofList [Spec.pkey skI, Spec.pkey skR, sk])))

@[rocq_alias cryptis.examples.nsl_auth.session_persistent]
instance session_persistent (l : Loc) (skI skR : Key .aenc) (sk : Term) :
    Persistent (session (GF := GF) l skI skR sk) :=
  inferInstance

/-- Predicate for message 1: `nI` is public iff one of the participants is compromised. -/
@[rocq_alias cryptis.examples.nsl_auth.msg1_pred]
noncomputable abbrev msg1Pred (skR : Key .aenc) (m1 : Term) : IProp GF :=
  iprop(∃ (nI : Term) (skI : Key .aenc),
    ⌜m1 = Spec.ofList [nI, Spec.pkey skI]⌝ ∧
    (isPublic nI ↔ ▷ corrupt skI skR))

/-- Predicate for message 2: responder recorded the session in `lR`, and `nR` is public iff one of
the participants is compromised. -/
@[rocq_alias cryptis.examples.nsl_auth.msg2_pred]
noncomputable abbrev msg2Pred (lR : Loc) (skI : Key .aenc) (m2 : Term) : IProp GF :=
  iprop(∃ (nI nR : Term) (skR : Key .aenc),
    ⌜m2 = Spec.ofList [nI, nR, Spec.pkey skR]⌝ ∧
    session lR skI skR (Spec.ofList [nI, nR]) ∧
    (isPublic nR ↔ ▷ corrupt skI skR))

/-- Predicate for message 3: initiator recorded the session in `lI`, and if `skR` is honest then
the responder recorded it in `lR`. -/
@[rocq_alias cryptis.examples.nsl_auth.msg3_pred]
noncomputable abbrev msg3Pred (lI lR : Loc) (skR : Key .aenc) (nR : Term) : IProp GF :=
  iprop(∃ (nI : Term) (skI : Key .aenc),
    session lI skI skR (Spec.ofList [nI, nR]) ∧
    (□ (isPublic skR ↔ ▷ False) -∗ ▷ session lR skI skR (Spec.ofList [nI, nR])))

/-- The encryption predicates of the protocol. -/
@[rocq_alias cryptis.examples.nsl_auth.nsl_ctx]
noncomputable abbrev nslCtx (N : Namespace) (lI lR : Loc) : IProp GF :=
  iprop(keyPred .aenc (N.@"m1") msg1Pred ∧
    keyPred .aenc (N.@"m2") (msg2Pred lR) ∧
    keyPred .aenc (N.@"m3") (msg3Pred lI lR))

@[rocq_alias cryptis.examples.nsl_auth.nsl_ctx_persistent]
instance nslCtx_persistent (N : Namespace) (lI lR : Loc) :
    Persistent (nslCtx (GF := GF) N lI lR) :=
  inferInstance

@[rocq_alias cryptis.examples.nsl_auth.nsl_alloc]
theorem nslCtx_alloc (N : Namespace) (lI lR : Loc) {E₁ E₂ : CoPset} (h : ↑N ⊆ E₁) :
    sealPredToken .aenc E₁ ={E₂}=∗ nslCtx N lI lR ∗ sealPredToken .aenc (E₁ \ ↑N) := by
  iintro Htok
  rw [(sealPredToken_difference h).to_eq]
  icases Htok with ⟨Htok, Htok'⟩
  imod keyPred_set .aenc (N.@"m1") msg1Pred (by solve_ndisj) $$ Htok with ⟨#H1, Htok⟩
  imod keyPred_set .aenc (N.@"m2") (msg2Pred lR) (by solve_ndisj) $$ Htok with ⟨#H2, Htok⟩
  imod keyPred_set .aenc (N.@"m3") (msg3Pred lI lR) (by solve_ndisj) $$ Htok with ⟨#H3, -⟩
  imodintro
  unfold nslCtx
  iframe Htok' H1 H2 H3

set_option hygiene false in
/-- Return `none` from a failed run. -/
local macro "protocol_failure" : tactic =>
  `(tactic| ((try wp_pures); iapply Hpost $$ %none [//]))

@[rocq_alias cryptis.examples.nsl_auth.wp_init]
theorem wp_init (N : Namespace) (c : Val) (lI : Loc) (v0 : Val) (lR : Loc)
    (skI skR : Key .aenc) :
    {{ channel c ∗ cryptisCtx ∗ nslCtx N lI lR ∗ minted skI ∗ □ (isPublic skI ↔ ▷ False) ∗
        minted skR ∗ lI ↦ v0 }}
      hl(&(init N) &c #lI &(encode skI) &(encode (Spec.pkey skR)))
    {{ (ts : Option Term), RET encode ts;
      match ts with
      | some sk =>
        session lI skI skR sk ∗
        □ (□ (isPublic skR ↔ ▷ False) -∗ ▷ session lR skI skR sk)
      | none => iprop(True) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨#H1, #H2, #H3⟩, #HmI, #HsI, #HmR, Hl⟩ Hpost
  ihave #HpI := (isPublic_pkey_aenc skI).mpr $$ HmI
  ihave #HpR := (isPublic_pkey_aenc skR).mpr $$ HmR
  wp_rec
  wp_pures
  wp_apply HL.wp_mkNonce (fun _ => corrupt skI skR) (fun _ => iprop(False)) $$ Hctx
    with %nI #HmnI #HsnI - - -
  simp only [later_intuitionistically_eq]
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_list
  wp_term_of_list
  wp_apply HL.wp_aenc skR (N.@"m1") (Spec.ofList [↑nI, Spec.pkey skI]) msg1Pred
    $$ H1 HmR [] [] with %m1 #Hm1
  · simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
    iframe HmnI HmI
  · iright
    isplit
    · iintro !>
      iexists ↑nI, skI
      iframe HsnI
      ipureintro; rfl
    · iintro !> #HpskR
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iframe HpI
      iapply HsnI
      inext
      iright
      iexact HpskR
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm1
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m2 #Hm2
  wp_apply HL.wp_adec skI (N.@"m2") m2 (msg2Pred lR) $$ H2 Hm2
  isplit
  on_goal 2 => protocol_failure
  iintro %m2 #Hmm2 #Hinv2
  wp_pures
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match nI' nR pkR'
  on_goal 2 => protocol_failure
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst nI'
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst pkR'
  icases (minted_ofList _).mp $$ Hmm2 with ⟨-, #HmnR, -⟩
  ihave #HsessR : ▷ □ ((isPublic nR ↔ ▷ corrupt skI skR) ∧
      (□ (isPublic skR ↔ ▷ False) -∗ ▷ session lR skI skR (Spec.ofList [↑nI, nR]))) $$ [#]
  · icases Hinv2 with (#Hp | ⟨#Hinv2, -⟩)
    · icases (isPublic_ofList _).mp $$ Hp with ⟨#HpnI, #HpnR, -⟩
      ihave #Hcor := HsnI $$ HpnI
      inext
      iintro !>
      isplit
      · isplit
        · iintro -; iexact Hcor
        · iintro -; iexact HpnR
      · iintro #HsR
        ihave Hcontra := corrupt_elim skI skR $$ Hcor HsI HsR
        inext
        iexfalso
        iexact Hcontra
    · icases Hinv2 with ⟨%nI', %nR', %skR', %e, #HsessR, #HsnR⟩
      simp [Key.pkey_injective.eq_iff] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      inext
      iintro !>
      isplit
      · iexact HsnR
      · iintro -; inext; iexact HsessR
  wp_pures
  wp_list
  wp_bind (&HL.termOfList _)
  wp_term_of_list
  wp_list
  wp_term_of_list
  wp_store
  imod HeapLang.pointsTo_persist $$ Hl with #Hl
  icases HsessR with ⟨#HsnR, #HsessR⟩
  wp_apply HL.wp_aenc skR (N.@"m3") nR (msg3Pred lI lR) $$ H3 HmR HmnR [] with %m3 #Hm3
  · iright
    isplit
    · iintro !>
      iexists ↑nI, skI
      isplit
      · iexact Hl
      · iexact HsessR
    · iintro !> #HpskR
      iapply HsnR
      inext
      iright
      iexact HpskR
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm3
  wp_pures
  wp_list
  wp_term_of_list
  wp_pures
  imodintro
  iapply Hpost $$ %(some (Spec.ofList [↑nI, nR]))
  isplit
  · iexact Hl
  · iintro !>
    iexact HsessR

@[rocq_alias cryptis.examples.nsl_auth.wp_resp]
theorem wp_resp (N : Namespace) (c : Val) (lI lR : Loc) (v0 : Val) (skR : Key .aenc) :
    {{ channel c ∗ cryptisCtx ∗ nslCtx N lI lR ∗ minted skR ∗ □ (isPublic skR ↔ ▷ False) ∗
        lR ↦ v0 }}
      hl(&(resp N) &c #lR &(encode skR))
    {{ (ts : Option (Term × Term)), RET encode ts;
      match ts with
      | some (pkI, sk) =>
        ∃ skI : Key .aenc,
          ⌜pkI = Spec.pkey skI⌝ ∗
          minted skI ∗
          session lR skI skR sk ∗
          □ (□ (isPublic skI ↔ ▷ False) -∗ ▷ ▷ session lI skI skR sk)
      | none => iprop(True) }} := by
  iintro %Ψ ⟨#Hc, #Hctx, ⟨#H1, #H2, #H3⟩, #HmR, #HsR, Hl⟩ Hpost
  ihave #HpR := (isPublic_pkey_aenc skR).mpr $$ HmR
  wp_rec
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m1 #Hm1
  wp_apply HL.wp_adec skR (N.@"m1") m1 msg1Pred $$ H1 Hm1
  isplit
  on_goal 2 => protocol_failure
  iintro %m1 #Hmm1 #Hinv1
  wp_list_of_term ts
  on_goal 2 => protocol_failure
  wp_list_match nI pkI
  on_goal 2 => protocol_failure
  icases (minted_ofList _).mp $$ Hmm1 with ⟨#HmnI, #HmpkI, -⟩
  wp_apply HL.wp_isAEncKey pkI $$ HmpkI
  isplit
  on_goal 2 => protocol_failure
  iintro %skI %rfl #HmI
  wp_pures
  ihave #HsnI : □ (▷ corrupt skI skR → isPublic nI) $$ [#]
  · iintro !>
    icases Hinv1 with (#Hp | ⟨#Hinv1, -⟩)
    · icases (isPublic_ofList _).mp $$ Hp with ⟨#HpnI, -⟩
      iintro -; iexact HpnI
    · icases Hinv1 with ⟨%nI', %skI', %e, #HsnI⟩
      simp [Key.pkey_injective.eq_iff] at e
      obtain ⟨rfl, rfl⟩ := e
      iintro #Hfail
      iapply HsnI $$ Hfail
  wp_apply HL.wp_mkNonce (fun _ => corrupt skI skR) (fun _ => iprop(False)) $$ Hctx
    with %nR #HmnR #HsnR - - -
  simp only [later_intuitionistically_eq]
  wp_pures
  wp_bind (&HL.termOfList _)
  wp_list
  wp_term_of_list
  wp_list
  wp_term_of_list
  wp_store
  imod HeapLang.pointsTo_persist $$ Hl with #Hl
  wp_list
  wp_term_of_list
  wp_apply HL.wp_aenc skI (N.@"m2") (Spec.ofList [nI, ↑nR, Spec.pkey skR]) (msg2Pred lR)
    $$ H2 HmI [] [] with %m2 #Hm2
  · simp only [minted_ofList_cons_cons, minted_ofList_singleton, (minted_pkey _).to_eq]
    iframe HmnI HmnR HmR
  · iright
    isplit
    · iintro !>
      iexists nI, ↑nR, skR
      iframe Hl HsnR
      ipureintro; rfl
    · iintro !> #HpskI
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iframe HpR
      isplit
      · iapply HsnI; inext; ileft; iexact HpskI
      · iapply HsnR; inext; ileft; iexact HpskI
  wp_pures
  wp_apply HL.wp_send $$ Hc Hm2
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %m3 #Hm3
  wp_apply HL.wp_adec skR (N.@"m3") m3 (msg3Pred lI lR) $$ H3 Hm3
  isplit
  on_goal 2 => protocol_failure
  iintro %m3 #Hmm3 #Hinv3
  wp_pures
  wp_eq_term e
  on_goal 2 => protocol_failure
  subst m3
  wp_pures
  wp_list
  wp_term_of_list
  wp_pures
  imodintro
  iapply Hpost $$ %(some (Spec.pkey skI, Spec.ofList [nI, ↑nR]))
  iexists skI
  isplitr
  · ipureintro; rfl
  iframe HmI Hl
  iintro !> #HsI
  icases Hinv3 with (#HpnR | ⟨#Hinv3, -⟩)
  · ihave #Hcor := HsnR $$ HpnR
    inext
    ihave Hcontra := corrupt_elim skI skR $$ Hcor HsI HsR
    inext
    iexfalso
    iexact Hcontra
  · icases Hinv3 with ⟨%nI', %skI', #HsessI, #HsessR⟩
    ihave #HsessR := HsessR $$ HsR
    inext
    icombine HsessR Hl gives ⟨-, %heq⟩
    have heq := Spec.ofList_injective (Term.encode_injective heq)
    simp only [List.cons.injEq, Key.pkey_injective.eq_iff] at heq
    obtain ⟨rfl, -, hsk, -⟩ := heq
    have hsk := Spec.ofList_injective hsk
    simp only [List.cons.injEq] at hsk
    obtain ⟨rfl, -⟩ := hsk
    inext
    iexact HsessI

variable [SpawnG GF]

@[rocq_alias cryptis.examples.nsl_auth.wp_game]
theorem wp_game (N : Namespace) (c : Val) :
    cryptisCtx -∗
    channel c -∗
    sealPredToken .aenc ⊤ -∗
    WP hl(&(game N) &c) {{ v, ⌜v = hl_val(none()) ∨ v = hl_val(some(#true))⌝ }} := by
  iintro #Hctx #Hc Htok
  wp_rec
  wp_pures
  wp_apply HL.wp_mkAEncKey $$ Hctx with %skI #HmI HsecI -
  wp_pures
  wp_apply HL.wp_mkAEncKey $$ Hctx with %skR #HmR HsecR -
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  wp_apply HL.wp_pkey
  wp_pures
  imod freeze_secret _ $$ HsecI with #HsI
  imod freeze_secret _ $$ HsecR with #HsR
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_aenc skI).mpr $$ HmI
  wp_pures
  wp_apply HL.wp_send $$ Hc []
  · iapply (isPublic_pkey_aenc skR).mpr $$ HmR
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %pkR' #HpkR'
  wp_pures
  wp_apply HL.wp_isAEncKey pkR' $$ []
  · iapply isPublic_minted $$ HpkR'
  isplit
  on_goal 2 =>
    wp_pures
    ipureintro
    left; rfl
  iintro %skR' %rfl #HmR'
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %vI -
  wp_alloc lI with HlI
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %vR -
  wp_alloc lR with HlR
  imod nslCtx_alloc N lI lR CoPset.subseteq_top $$ Htok with ⟨#Hnsl, -⟩
  wp_pures
  wp_bind (&par _ _)
  wp_apply wp_par
    (fun v => iprop(∃ a : Option Term, ⌜v = encode a⌝ ∗
      match a with
      | some sk => session lI skI skR' sk ∗
          □ (□ (isPublic skR' ↔ ▷ False) -∗ ▷ session lR skI skR' sk)
      | none => iprop(True)))
    (fun v => iprop(∃ b : Option (Term × Term), ⌜v = encode b⌝ ∗
      match b with
      | some (pkI, sk) => ∃ skI' : Key .aenc,
          ⌜pkI = Spec.pkey skI'⌝ ∗ minted skI' ∗ session lR skI' skR sk ∗
          □ (□ (isPublic skI' ↔ ▷ False) -∗ ▷ ▷ session lI skI' skR sk)
      | none => iprop(True)))
    $$ [HlI] [HlR]
  · wp_apply wp_init N c lI (encode vI) lR skI skR' $$ [HlI] with %a Ha
    · iframe Hc Hctx Hnsl HmI HsI HmR' HlI
    iexists a
    iframe Ha
    ipureintro; rfl
  · wp_apply wp_resp N c lI lR (encode vR) skR $$ [HlR] with %b Hb
    · iframe Hc Hctx Hnsl HmR HsR HlR
    iexists b
    iframe Hb
    ipureintro; rfl
  iintro %v1 %v2 ⟨⟨%a, %rfl, H1⟩, ⟨%b, %rfl, H2⟩⟩
  inext
  wp_pures
  cases a with
  | none =>
    wp_expr_simp
    wp_pures
    ipureintro; left; rfl
  | some sessKeyI =>
    wp_expr_simp
    wp_pures
    cases b with
    | none =>
      wp_expr_simp
      wp_pures
      ipureintro; left; rfl
    | some p =>
      rcases p with ⟨pkI', sessKeyR⟩
      wp_expr_simp
      wp_pures
      icases H1 with ⟨#HsessI, #HsessR⟩
      icases H2 with ⟨%skI', %rfl, #HmI', #HsessR', #HsessI'⟩
      wp_eq_term eR
      · obtain rfl := Key.pkey_injective eR
        ihave #HsessR := HsessR $$ HsR
        wp_pures
        wp_load
        wp_load
        icombine HsessR HsessR' gives ⟨-, %heq⟩
        have heq := Spec.ofList_injective (Term.encode_injective heq)
        simp only [List.cons.injEq, Key.pkey_injective.eq_iff, and_true] at heq
        obtain ⟨rfl, -, rfl⟩ := heq
        wp_apply HL.wp_eqTerm
        wp_pures
        ipureintro; right; simp
      · wp_pures
        wp_eq_term eI
        · obtain rfl := Key.pkey_injective eI
          ihave #HsessI' := HsessI' $$ HsI
          wp_pures
          wp_load
          wp_load
          icombine HsessI HsessI' gives ⟨-, %heq⟩
          have heq := Spec.ofList_injective (Term.encode_injective heq)
          simp only [List.cons.injEq, Key.pkey_injective.eq_iff, and_true] at heq
          obtain ⟨-, rfl, rfl⟩ := heq
          wp_apply HL.wp_eqTerm
          wp_pures
          ipureintro; right; simp
        · wp_pures
          ipureintro; right; rfl

end

#rocq_ignore cryptis.examples.nsl_auth.F
  "Subsumed by BundledGFunctors typeclass synthesis: nsl_secure holds for any suitable GF"

/-- Whenever both roles complete and at least one believes it talked to the honest peer, they
record the same session. -/
@[rocq_alias cryptis.examples.nsl_auth.nsl_secure]
theorem nsl_secure {GF : BundledGFunctors} [HeapLangGpreS .hasLC GF] [CryptisGpreS GF] [SpawnG GF]
    {σ₁ σ₂ : State} {v : Val} {ts : List Exp}
    (h : ([hl(&HL.runNetwork &(game nroot))], σ₁) -·->ₜₚ* (Exp.val v :: ts, σ₂)) :
    v = hl_val(none()) ∨ v = hl_val(some(#true)) := by
  refine (cryptis_adequacy (GF := GF) (game nroot) σ₁
    (fun v => v = hl_val(none()) ∨ v = hl_val(some(#true))) fun c => ?_).adequate_result
    ts σ₂ v h
  iintro #Hctx #Hc ⟨Htok, -⟩
  iapply wp_game $$ Hctx Hc Htok

end CryptisExamples.NSLAuth
