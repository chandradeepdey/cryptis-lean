module

public import Cryptis
public import Iris.Algebra.Lib.FracAuth
public import Iris.Algebra.LeibnizSet
public import Iris.HeapLang.Lib.Par
public import Iris.Std.GenSetsInstances

/-! Shared machinery for injective-agreement games.

Protocol-independent pieces of the injective-agreement games:
- A ledger in which a party commits to the keys of its sessions, so that once all of the party's
  sessions are back, any key its peer was promised is one of them.
- `sessions c f`, which runs `f` in parallel as many times as the attacker wants and collects the
  results.
- List checks on terms (`allIn`, `noDups`), the projections of a responder's records (`answered`,
  `confirmed`), and `excl_nodup`, which discharges `noDups` for keys owned through exclusive
  tokens. -/

@[expose] public section

namespace CryptisExamples.AgreementLib

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic Language.Notation Term
  Iris.Std

local stepindex Nat

/-! ### Ledgers -/

/-- The sets of keys that the parties commit to. -/
abbrev KeySet : Type := Std.ExtTreeSet Term compare

/-- The camera of the commitments of a party, split among its sessions. -/
abbrev CommitsF : COFE.OFunctorPre := constOF (FracAuth (A := LeibnizSet KeySet))

/-- The camera of the witnesses of the commitments of a party. -/
abbrev CommittedF : COFE.OFunctorPre := constOF (Auth (LeibnizSet KeySet))

/-- The ghost state of the ledgers. -/
@[rocq_alias cryptis.examples.agreement_lib.commitG]
class CommitG (GF : BundledGFunctors) where
  commits : ElemG GF CommitsF
  committed : ElemG GF CommittedF

attribute [reducible, instance] CommitG.commits CommitG.committed

#rocq_ignore cryptis.examples.agreement_lib.«commitΣ»
  "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.agreement_lib.subG_commitG
  "Subsumed by BundledGFunctors typeclass synthesis"

section Ledger

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CommitG GF]
local bi (IProp GF)

/-- A party committed to the key `k`. -/
@[rocq_alias cryptis.examples.agreement_lib.committed]
def committed (γw : GName) (k : Term) : IProp GF :=
  iOwn (F := CommittedF) γw (◯ (.valid {k} : LeibnizSet KeySet))

instance committed_persistent (γw : GName) (k : Term) :
    Persistent (committed (GF := GF) γw k) := by
  unfold committed; infer_instance

/-- The share `q` of the commitments of a party, to the keys `X`. -/
@[rocq_alias cryptis.examples.agreement_lib.commits]
def commits (γ : GName) (q : Qp) (X : KeySet) : IProp GF :=
  iOwn (F := CommitsF) γ (◯F{q} (.valid X : LeibnizSet KeySet))

/-- The ledger of a party: once all shares of its commitments are back, the committed keys are
those of the shares. -/
@[rocq_alias cryptis.examples.agreement_lib.ledger]
def ledger (N : Namespace) (γ γw : GName) : IProp GF :=
  inv N iprop(∃ X : KeySet, iOwn (F := CommitsF) γ (●F (.valid X : LeibnizSet KeySet)) ∗
    iOwn (F := CommittedF) γw (● (.valid X : LeibnizSet KeySet)))

instance ledger_persistent (N : Namespace) (γ γw : GName) :
    Persistent (ledger (GF := GF) N γ γw) := by
  unfold ledger; infer_instance

@[rocq_alias cryptis.examples.agreement_lib.ledger_alloc]
theorem ledger_alloc (N : Namespace) :
    ⊢ |={⊤}=> ∃ γ γw, ledger (GF := GF) N γ γw ∗ commits γ 1 ∅ := by
  imod iOwn_alloc (F := CommitsF)
    ((●F (.valid ∅ : LeibnizSet KeySet)) • ◯F (.valid ∅ : LeibnizSet KeySet))
    (FracAuth.valid trivial) with ⟨%γ, H⟩
  icases iOwn_op.mp $$ H with ⟨Ha, Hf⟩
  imod iOwn_alloc (F := CommittedF) (● (.valid ∅ : LeibnizSet KeySet))
    (Auth.auth_valid.mpr trivial) with ⟨%γw, Hw⟩
  imod inv_alloc N ⊤ iprop(∃ X : KeySet,
      iOwn (F := CommitsF) γ (●F (.valid X : LeibnizSet KeySet)) ∗
      iOwn (F := CommittedF) γw (● (.valid X : LeibnizSet KeySet))) $$ [Ha Hw] with #Hinv
  · inext
    iexists ∅
    iframe Ha Hw
  imodintro
  iexists γ, γw
  unfold ledger commits
  iframe Hinv Hf

@[rocq_alias cryptis.examples.agreement_lib.commits_split]
theorem commits_split (γ : GName) (q : Qp) :
    commits (GF := GF) γ q ∅ ⊢ commits γ q.half ∅ ∗ commits γ q.half ∅ := by
  unfold commits
  refine .trans (.of_eq ?_) iOwn_op.mp
  rw [← FracAuth.frag_op, LeibnizSet.op_union, LawfulSet.union_empty_left, Qp.half_add_half]

@[rocq_alias cryptis.examples.agreement_lib.commits_join]
theorem commits_join (γ : GName) (q : Qp) (X₁ X₂ : KeySet) :
    commits (GF := GF) γ q.half X₁ ∗ commits γ q.half X₂ ⊢ commits γ q (X₁ ∪ X₂) := by
  unfold commits
  refine iOwn_op.mpr.trans (.of_eq ?_)
  rw [← FracAuth.frag_op, LeibnizSet.op_union, Qp.half_add_half]

#rocq_ignore cryptis.examples.agreement_lib.commit_update
  "Inlined in commit, as LocalUpdate.op_discrete"

@[rocq_alias cryptis.examples.agreement_lib.commit]
theorem commit (N : Namespace) (γ γw : GName) (q : Qp) (k : Term) :
    ledger N γ γw -∗ commits (GF := GF) γ q ∅ ={⊤}=∗ commits γ q {k} ∗ committed γw k := by
  unfold ledger commits committed
  iintro #Hinv Hf
  iinv Hinv with ⟨%X, >Ha, >Hw⟩
  have hup := LocalUpdate.op_discrete (.valid X : LeibnizSet KeySet) (.valid ∅) (.valid {k})
    fun _ => trivial
  rw [LeibnizSet.op_union, LeibnizSet.op_union, LawfulSet.union_empty_right] at hup
  imod iOwn_update (F := CommitsF) (FracAuth.update hup) $$ [Ha Hf] with H
  · iapply iOwn_op.mpr
    iframe Ha Hf
  icases iOwn_op.mp $$ H with ⟨Ha, Hf⟩
  imod iOwn_update (F := CommittedF) (Auth.auth_update_alloc hup) $$ Hw with H
  icases iOwn_op.mp $$ H with ⟨Hw, #Hk⟩
  imodintro
  isplitl [Ha Hw]
  · inext
    iexists {k} ∪ X
    iframe Ha Hw
  iframe Hf Hk

@[rocq_alias cryptis.examples.agreement_lib.commits_full]
theorem commits_full (N : Namespace) (γ γw : GName) (X : KeySet) (ks : List Term) :
    ledger N γ γw -∗ commits (GF := GF) γ 1 X -∗ ([∗list] k ∈ ks, committed γw k) ={⊤}=∗
      ⌜∀ k ∈ ks, k ∈ X⌝ := by
  unfold ledger commits
  iintro #Hinv Hf #Hks
  iinv Hinv with ⟨%X', >Ha, >Hw⟩
  icombine Ha Hf gives %h
  obtain rfl : X' = X := LeibnizSet.valid.inj (FracAuth.agree h)
  ihave %hks : ⌜∀ k ∈ ks, k ∈ X'⌝ $$ [Hw]
  · iintro %k %hk
    ihave #Hk := BigSepL.bigSepL_mem hk $$ Hks
    unfold committed
    icombine Hw Hk gives %h
    ipureintro
    exact (LeibnizSet.included_iff_subset _ _).mp (Auth.auth_both_valid_discrete.mp h).1 k
      (mem_singleton.mpr rfl)
  imodintro
  isplitl [Ha Hw]
  · inext
    iexists X'
    iframe Ha Hw
  ipureintro
  exact hks

end Ledger

/-- The set of the keys of a list. -/
def keySet (ks : List Term) : KeySet := ks.foldr (fun k X => {k} ∪ X) ∅

@[simp]
theorem keySet_nil : keySet [] = ∅ := rfl

@[simp]
theorem keySet_singleton (k : Term) : keySet [k] = {k} := LawfulSet.union_empty_right

theorem keySet_append (ks₁ ks₂ : List Term) : keySet (ks₁ ++ ks₂) = keySet ks₁ ∪ keySet ks₂ := by
  induction ks₁ with
  | nil => exact LawfulSet.union_empty_left.symm
  | cons k ks ih =>
    simp only [List.cons_append, keySet, List.foldr_cons] at ih ⊢
    rw [ih, LawfulSet.union_assoc]

theorem mem_keySet {k : Term} {ks : List Term} : k ∈ keySet ks ↔ k ∈ ks := by
  induction ks with
  | nil => simp [LawfulSet.mem_empty]
  | cons k' ks ih =>
    simp only [keySet, List.foldr_cons, LawfulSet.mem_union, LawfulSet.mem_singleton, List.mem_cons]
      at ih ⊢
    rw [ih]

/-! ### Sessions and list checks -/

/-- Run sessions `f` in parallel until the attacker sends `0`, and return the list of the results
of the sessions that return one. -/
@[rocq_alias cryptis.examples.agreement_lib.sessions]
def sessions : Val := hl_val%
  rec loop c f :=
    if &HL.eqTerm (&HL.recv c) &(encode (Term.int 0)) then none()
    else
      let r := (f #() ‖ loop c f);
      match fst(r) with
      | none() => snd(r)
      | some(k) => some((k, snd(r)))

/-- An equality test that takes a step, as `wp_memList` wants. -/
@[rocq_alias cryptis.examples.agreement_lib.teq]
def teq : Val := hl_val% λ x y, &HL.eqTerm x y

/-- Whether every element of `xs` is in `ys`. -/
@[rocq_alias cryptis.examples.agreement_lib.all_in]
def allIn : Val := hl_val%
  rec loop xs ys :=
    match xs with
    | none() => #true
    | some(p) => &memList &teq (fst(p)) ys && loop (snd(p)) ys

/-- Whether `xs` has no duplicates. -/
@[rocq_alias cryptis.examples.agreement_lib.no_dups]
def noDups : Val := hl_val%
  rec loop xs :=
    match xs with
    | none() => #true
    | some(p) => (~ (&memList &teq (fst(p)) (snd(p)))) && loop (snd(p))

/-- The key of one of a responder's records. -/
@[rocq_alias cryptis.examples.agreement_lib.rec_key]
def recKey : Val := hl_val% λ r, fst(r)

/-- Whether the initiator confirmed one of a responder's records. -/
@[rocq_alias cryptis.examples.agreement_lib.rec_confirmed]
def recConfirmed : Val := hl_val% λ r, snd(r)

/-- The keys of a responder's records. -/
@[rocq_alias cryptis.examples.agreement_lib.answered]
def answered : Val := hl_val% λ rs, &mapList &recKey rs

/-- The keys of a responder's records that the initiator confirmed. -/
@[rocq_alias cryptis.examples.agreement_lib.confirmed]
def confirmed : Val := hl_val% λ rs, &mapList &recKey (&filterList &recConfirmed rs)

section Lists

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

/-- A list of exclusive resources on terms cannot repeat a term. -/
@[rocq_alias cryptis.examples.agreement_lib.excl_NoDup]
theorem excl_nodup (P : Term → IProp GF) (ks : List Term) :
    □ (∀ k, P k -∗ P k -∗ False) -∗ ([∗list] k ∈ ks, P k) -∗ ⌜ks.Nodup⌝ := by
  induction ks with
  | nil => iintro - -; ipureintro; exact List.nodup_nil
  | cons k ks ih =>
    iintro #Hexcl ⟨Hk, Hks⟩
    ihave %hk : ⌜k ∉ ks⌝ $$ [Hk Hks]
    · iintro %hk
      icases BigSepL.bigSepL_mem_acc hk $$ Hks with ⟨Hk', -⟩
      iapply Hexcl $$ Hk Hk'
    ihave %hks := ih $$ Hexcl Hks
    ipureintro
    exact List.nodup_cons.mpr ⟨hk, hks⟩

@[rocq_alias cryptis.examples.agreement_lib.wp_teq]
theorem wp_teq (t₁ t₂ : Term) :
    {{ True }} hl(&teq &(encode t₁) &(encode t₂)) {{ RET hl_val(#(decide (t₁ = t₂))); True }} := by
  iintro %Φ - HΦ
  wp_rec
  wp_pures
  wp_apply HL.wp_eqTerm
  iapply HΦ $$ [//]

@[rocq_alias cryptis.examples.agreement_lib.wp_all_in]
theorem wp_allIn (ks₁ ks₂ : List Term) (h : ∀ k ∈ ks₁, k ∈ ks₂) :
    {{ True }} hl(&allIn &(encode ks₁) &(encode ks₂)) {{ RET hl_val(#true); True }} := by
  induction ks₁ with
  | nil =>
    iintro %Φ - HΦ
    wp_rec
    simp only [encode_nil]
    wp_pures
    iapply HΦ $$ [//]
  | cons k ks ih =>
    iintro %Φ - HΦ
    wp_rec
    simp only [encode_cons]
    wp_pures
    wp_apply wp_memList teq k ks₂ wp_teq $$ [//] with -
    rw [decide_eq_true (h k List.mem_cons_self)]
    wp_pures
    wp_apply ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) $$ [//] with -
    iapply HΦ $$ [//]

@[rocq_alias cryptis.examples.agreement_lib.wp_no_dups]
theorem wp_noDups (ks : List Term) (h : ks.Nodup) :
    {{ True }} hl(&noDups &(encode ks)) {{ RET hl_val(#true); True }} := by
  induction ks with
  | nil =>
    iintro %Φ - HΦ
    wp_rec
    simp only [encode_nil]
    wp_pures
    iapply HΦ $$ [//]
  | cons k ks ih =>
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp h
    iintro %Φ - HΦ
    wp_rec
    simp only [encode_cons]
    wp_pures
    wp_apply wp_memList teq k ks wp_teq $$ [//] with -
    rw [decide_eq_false hk]
    wp_pures
    wp_apply ih hks $$ [//] with -
    iapply HΦ $$ [//]

@[rocq_alias cryptis.examples.agreement_lib.wp_answered]
theorem wp_answered (rs : List (Term × Bool)) :
    {{ True }} hl(&answered &(encode rs)) {{ RET encode (rs.map Prod.fst); True }} := by
  have hf (r : Term × Bool) (_ : r ∈ rs) :
      [{ True }] hl(&recKey &(encode r)) [{ RET encode r.1; True }] := by
    iintro %Ψ - HΨ
    twp_rec
    simp only [encode_prod]
    twp_pures
    iapply HΨ $$ [//]
  iintro %Φ - HΦ
  wp_rec
  iapply twp.to_wp
  iapply twp_mapList Prod.fst recKey rs hf $$ [//]
  iexact HΦ

@[rocq_alias cryptis.examples.agreement_lib.wp_confirmed]
theorem wp_confirmed (rs : List (Term × Bool)) :
    {{ True }} hl(&confirmed &(encode rs))
    {{ RET encode ((rs.filter Prod.snd).map Prod.fst); True }} := by
  have hf (r : Term × Bool) :
      {{ True }} hl(&recConfirmed &(encode r)) {{ RET hl_val(#r.2); True }} := by
    iintro %Ψ - HΨ
    wp_rec
    simp only [encode_prod]
    wp_pures
    iapply HΨ $$ [//]
  have hg (r : Term × Bool) (_ : r ∈ rs.filter Prod.snd) :
      [{ True }] hl(&recKey &(encode r)) [{ RET encode r.1; True }] := by
    iintro %Ψ - HΨ
    twp_rec
    simp only [encode_prod]
    twp_pures
    iapply HΨ $$ [//]
  iintro %Φ - HΦ
  wp_rec
  wp_apply wp_filterList Prod.snd recConfirmed rs hf $$ [//] with -
  iapply twp.to_wp
  iapply twp_mapList Prod.fst recKey _ hg $$ [//]
  iexact HΦ

@[rocq_alias cryptis.examples.agreement_lib.NoDup_confirmed]
theorem nodup_confirmed {rs : List (Term × Bool)} (h : (rs.map Prod.fst).Nodup) :
    ((rs.filter Prod.snd).map Prod.fst).Nodup :=
  h.sublist ((List.filter_sublist).map _)

@[rocq_alias cryptis.examples.agreement_lib.big_sepL_answered]
theorem bigSepL_answered (P : Term → IProp GF) (rs : List (Term × Bool)) :
    ([∗list] r ∈ rs, P r.1) -∗ [∗list] k ∈ rs.map Prod.fst, P k := by
  induction rs with
  | nil =>
    iintro -
    simp only [List.map_nil]
    iapply BigSepL.bigSepL_nil.mpr
    itrivial
  | cons r rs ih =>
    iintro ⟨Hr, Hrs⟩
    simp only [List.map_cons]
    isplitl [Hr]
    · iexact Hr
    · iapply ih $$ Hrs

@[rocq_alias cryptis.examples.agreement_lib.big_sepL_confirmed]
theorem bigSepL_confirmed (P : Term → IProp GF) (rs : List (Term × Bool)) :
    ([∗list] r ∈ rs, if r.2 then P r.1 else True) -∗
      [∗list] k ∈ (rs.filter Prod.snd).map Prod.fst, P k := by
  induction rs with
  | nil =>
    iintro -
    simp only [List.filter_nil, List.map_nil]
    iapply BigSepL.bigSepL_nil.mpr
    itrivial
  | cons r rs ih =>
    obtain ⟨k, b⟩ := r
    iintro ⟨Hr, Hrs⟩
    cases b
    · simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      iapply ih $$ Hrs
    · simp only [List.filter_cons, ↓reduceIte, List.map_cons]
      isplitl [Hr]
      · iexact Hr
      · iapply ih $$ Hrs

end Lists

section Sessions

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

/-- The result of a session: its record, if any, with `Q` of it, and `R` of the list of its
records. -/
@[rocq_alias cryptis.examples.agreement_lib.session_res]
abbrev sessionRes {A : Type} [Encode A] (R : List A → IProp GF) (Q : A → IProp GF) (v : Val) :
    IProp GF :=
  iprop(∃ o : Option A, ⌜v = encode o⌝ ∗ match o with
    | some x => R [x] ∗ Q x
    | none => R [])

@[rocq_alias cryptis.examples.agreement_lib.wp_sessions]
theorem wp_sessions [Spawn.SpawnG GF] {A : Type} [Encode A] (c f : Val)
    (R : Qp → List A → IProp GF) (Q : A → IProp GF) (q : Qp) :
    channel c -∗ □ (∀ q, R q [] -∗ R q.half [] ∗ R q.half []) -∗
      □ (∀ q xs₁ xs₂, R q.half xs₁ -∗ R q.half xs₂ -∗ R q (xs₁ ++ xs₂)) -∗
      □ (∀ q, R q [] -∗ WP hl(&f #()) {{ sessionRes (R q) Q }}) -∗ R q [] -∗
      WP hl(&sessions &c &f)
        {{ v, ∃ xs : List A, ⌜v = encode xs⌝ ∗ R q xs ∗ [∗list] x ∈ xs, Q x }} := by
  iintro #Hc #Hsplit #Hjoin #Hf
  iloeb as IH generalizing %q
  iintro Hr
  wp_rec
  wp_pures
  wp_apply HL.wp_recv $$ Hc with %t -
  wp_eq_term e
  · wp_pures
    imodintro
    iexists []
    iframe Hr
    isplit
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.mpr; itrivial
  icases Hsplit $$ Hr with ⟨Hr₁, Hr₂⟩
  wp_pures
  wp_apply Par.wp_par (sessionRes (R q.half) Q)
      (fun v => iprop(∃ xs : List A, ⌜v = encode xs⌝ ∗ R q.half xs ∗ [∗list] x ∈ xs, Q x))
    $$ [Hr₁] [Hr₂] with %v₁ %v₂ ⟨⟨%o, %rfl, Hr₁⟩, ⟨%xs, %rfl, Hr₂, HQ⟩⟩
  · iapply Hf $$ Hr₁
  · iapply IH $$ Hr₂
  inext
  cases o with
  | none =>
    wp_pures
    ihave Hr := Hjoin $$ %q %([] : List A) %xs Hr₁ Hr₂
    rw [List.nil_append]
    imodintro
    iexists xs
    iframe Hr HQ
    ipureintro; rfl
  | some x =>
    icases Hr₁ with ⟨Hr₁, Hx⟩
    wp_pures
    ihave Hr := Hjoin $$ %q %([x]) %xs Hr₁ Hr₂
    rw [List.singleton_append]
    imodintro
    iexists (x :: xs)
    iframe Hr Hx HQ
    ipureintro
    simp only [encode_cons]

end Sessions

end CryptisExamples.AgreementLib
