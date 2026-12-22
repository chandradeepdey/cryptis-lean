module

public import Iris.HeapLang.Lib.TicketLock
public import CryptisExamples.OPAQUE.Proofs

/-! Shared setup for the OPAQUE security games.

The parties' long-term secrets are the password for the client and the password file for the
server. `mkPassword` and `register` create passwords and register users in the server's database.
`Server.accept` owns the database and the OPRF logs, so games that run server sessions in parallel
guard it with a lock (`lockedAccept` and `lockedServer`). -/

@[expose] public section

namespace CryptisExamples.OPAQUE.Games

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.ProgramLogic BigSepM Term Iris.Std
open CryptisExamples
open CryptisExamples.OPAQUE

/-- Create a fresh password nonce. -/
@[rocq_alias cryptis.examples.opaque.games.base.mk_password]
def mkPassword : Val := hl_val% λ _, &HL.mkNonce #()

/-- Register `uid` with password `pw` in the server database `db`, returning the file. -/
@[rocq_alias cryptis.examples.opaque.games.base.register]
def register : Val := hl_val%
  λ db uid pw,
    let file := &Server.makeFile pw;
    &AList.Impure.insert db uid file;
    file

/-- Allocate a lock guarding the server's database and OPRF logs. -/
@[rocq_alias cryptis.examples.opaque.games.base.new_server_lock]
def newServerLock : Val := hl_val% λ _, &TicketLock.newlock #()

/-- `Server.accept` guarded by a lock. -/
@[rocq_alias cryptis.examples.opaque.games.base.locked_accept]
noncomputable def lockedAccept : Val := hl_val%
  λ lk db c,
    &TicketLock.acquire lk;
    let r := &Server.accept db c;
    &TicketLock.release lk;
    r

/-- `lockedAccept` followed by `Server.finish`. -/
@[rocq_alias cryptis.examples.opaque.games.base.locked_server]
noncomputable def lockedServer : Val := hl_val%
  λ lk db c,
    bind: st := &lockedAccept lk db c in
    &Server.finish c st

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF] [OpaqueGS GF]
local bi (IProp GF)

omit [OpaqueGS GF] in
/-- A fresh password: `secret pw` controls password leakage and `fileSecret pw` controls file
compromise and oracle use. -/
@[rocq_alias cryptis.examples.opaque.games.base.wp_mk_password]
theorem wp_mkPassword :
    {{ cryptisCtx }}
      hl(&mkPassword #())
    {{ (pw : Nonce), RET encode (pw : Term);
      minted (pw : Term) ∗ secret (pw : Term) ∗ fileSecret (pw : Term) ∗
      termToken (pw : Term) (↑(opN.@"log") ∪ ↑(opN.@"key")) }} := by
  iintro %Φ #Hctx HΦ
  wp_rec
  imod pending_alloc (GF := GF) with ⟨%γ, Hpend⟩
  wp_apply HL.wp_mkNonce (fun _ => shot γ 1) (fun _ => iprop(False)) $$ Hctx
    with %pw #Hmpw #Hspw - - Htok
  icases (termToken_difference (t := (pw : Term))
      (E1 := (↑(opN.@"log") ∪ ↑(opN.@"key") : CoPset)) (E2 := ⊤) CoPset.subseteq_top).mp $$ Htok
    with ⟨HtokLog, Htok⟩
  have hFileSub : (↑(opN.@"stolen") ∪ ↑(opN.@"oracle") : CoPset) ⊆
      (⊤ : CoPset) \ (↑(opN.@"log") ∪ ↑(opN.@"key")) := by
    have hd₁ : ↑(opN.@"stolen") ## ↑(opN.@"log") := by solve_ndisj
    have hd₂ : ↑(opN.@"stolen") ## ↑(opN.@"key") := by solve_ndisj
    have hd₃ : ↑(opN.@"oracle") ## ↑(opN.@"log") := by solve_ndisj
    have hd₄ : ↑(opN.@"oracle") ## ↑(opN.@"key") := by solve_ndisj
    intro x hx
    refine LawfulSet.mem_diff.mpr ⟨CoPset.subseteq_top x hx, fun hlk => ?_⟩
    rcases LawfulSet.mem_union.mp hx with hs | ho
    · rcases LawfulSet.mem_union.mp hlk with hl | hk
      · exact hd₁ x ⟨hs, hl⟩
      · exact hd₂ x ⟨hs, hk⟩
    · rcases LawfulSet.mem_union.mp hlk with hl | hk
      · exact hd₃ x ⟨ho, hl⟩
      · exact hd₄ x ⟨ho, hk⟩
  ihave Hsfile := termToken_drop hFileSub $$ Htok
  ihave #Hspw' : □ (isPublic (pw : Term) ↔ ▷ shot γ 1) $$ []
  · simp only [later_intuitionistically_eq]
    iexact Hspw
  ihave Hsec := secret_alloc (pw : Term) γ $$ Hspw' Hpend
  iapply HΦ $$ %pw
  iframe Hmpw Hsec Hsfile HtokLog

/-- Register `uid` with password `pw` (which `pwOf` already assigns to `uid`). -/
@[rocq_alias cryptis.examples.opaque.games.base.wp_register]
theorem wp_register (db : Val) (alist : Cryptis.TermMap Val) (pwOf : Term → Term) (uid pw : Term)
    (hFresh : alist[uid]? = none) (hPw : pwOf uid = pw) :
    {{ cryptisCtx ∗ opaqueCtx ∗ isPublic uid ∗ minted pw ∗
       termToken pw (↑(opN.@"log") ∪ ↑(opN.@"key")) ∗
       AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist ∗ opaqueDB pwOf alist }}
      hl(&register &db &(encode uid) &(encode pw))
    {{ (file : Term), RET encode file;
      opaqueFile pw (encode file) ∗
      AList.Impure.isAList db (alist.insert uid (encode file)) ∗
      opaqueLogs pwOf (alist.insert uid (encode file)) ∗
      opaqueDB pwOf (alist.insert uid (encode file)) }} := by
  iintro %Φ ⟨#Hctx, #Hoctx, #Hpuid, #Hmpw, Htok, Hdb, Hlogs, #Hodb⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_makeFile pw $$ [Htok] with %file ⟨#Hfile, Hlog⟩
  · iframe Hctx Hoctx Hmpw Htok
  wp_pures
  wp_apply AList.Impure.wp_insert ⊤ db alist uid (encode file) $$ Hdb with Hdb
  wp_pures
  iapply HΦ $$ %file
  imodintro
  isplit; · iexact Hfile
  isplitl [Hdb]; · iexact Hdb
  have hins : alist.insert uid (encode file) = Iris.Std.insert alist uid (encode file) := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    by_cases hku : uid = k
    · subst hku
      simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, ↓reduceIte]
      exact (LawfulPartialMap.get?_insert_eq (m := alist) (k := uid) (v := encode file) rfl).symm
    · simp only [Std.ExtTreeMap.getElem?_insert, Std.LawfulEqOrd.compare_eq_iff_eq, hku,
        ↓reduceIte]
      exact (LawfulPartialMap.get?_insert_ne (m := alist) (k := uid) (k' := k) (v := encode file)
        hku).symm
  isplitl [Hlogs Hlog]
  · unfold opaqueLogs
    rw [hins]
    iapply (bigSepM_insert (m := alist) (i := uid) (x := encode file) hFresh).mpr
    isplitl [Hlog]
    · iexists ∅; rw [hPw]; iexact Hlog
    · iexact Hlogs
  · unfold opaqueDB
    rw [hins]
    iapply (bigSepM_insert (m := alist) (i := uid) (x := encode file) hFresh).mpr
    isplit
    · rw [hPw]; iframe Hpuid Hfile
    · iexact Hodb

section Lock

variable [TicketLock.TicketLockG GF]

/-- A lock guarding the server's database and OPRF logs. -/
@[rocq_alias cryptis.examples.opaque.games.base.server_lock]
def serverLock (lk db : Val) (pwOf : Term → Term) (alist : Cryptis.TermMap Val) : IProp GF :=
  iprop(∃ γ, TicketLock.isLock γ lk iprop(AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist))

instance serverLock_persistent (lk db : Val) (pwOf : Term → Term) (alist : Cryptis.TermMap Val) :
    Persistent (serverLock (GF := GF) lk db pwOf alist) := by
  unfold serverLock; infer_instance

@[rocq_alias cryptis.examples.opaque.games.base.wp_new_server_lock]
theorem wp_newServerLock (db : Val) (pwOf : Term → Term) (alist : Cryptis.TermMap Val) :
    {{ AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist }}
      hl(&newServerLock #())
    {{ (lk : Val), RET lk; serverLock lk db pwOf alist }} := by
  iintro %Φ Hres HΦ
  wp_rec
  iapply wp_fupd
  wp_apply TicketLock.newlock_spec $$ [//] with %lk %γ Hinit
  imod Hinit $$ %iprop(AList.Impure.isAList db alist ∗ opaqueLogs pwOf alist) %⊤ Hres with #Hlock
  imodintro
  iapply HΦ $$ %lk
  unfold serverLock
  iexists γ; iexact Hlock

/-- `wp_server_accept`, with the database behind `serverLock`. -/
@[rocq_alias cryptis.examples.opaque.games.base.wp_locked_accept]
theorem wp_lockedAccept (lk db c : Val) (pwOf : Term → Term) (alist : Cryptis.TermMap Val)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (ψ : SessInfo → IProp GF) (R : IProp GF) :
    {{ cryptisCtx ∗ opaqueCtx ∗ opaquePred φ ρ ∗ channel c ∗
       serverLock lk db pwOf alist ∗ opaqueDB pwOf alist ∗
       (R ∧ ∀ si, termToken si.sshare (⊤ \ ↑opN) ={⊤}=∗ φ si .init ∗ ψ si) }}
      hl(&lockedAccept &lk &db &c)
    {{ (v : Val), RET v;
      ⌜v = hl_val(none())⌝ ∗ R ∨ ∃ si,
        ⌜v = hl_val(some(&(serverStateVal si)))⌝ ∗
        ⌜serverSession si⌝ ∗
        opaqueSessionFor si.uid si ∗
        serverState pwOf si ∗ ψ si }} := by
  unfold serverLock
  iintro %Φ ⟨#Hctx, #Hoctx, #HNφ, #Hchan, ⟨%γ, #Hlock⟩, #Hodb, Hhook⟩ HΦ
  wp_rec; wp_pures
  wp_apply TicketLock.acquire_spec γ lk _ $$ Hlock with ⟨Hlocked, Hdb, Hlogs⟩
  wp_pures
  wp_apply wp_server_accept db c pwOf alist φ ρ ψ R $$ [Hdb Hlogs Hhook] with %v ⟨Hdb, Hlogs, Hres⟩
  · iframe Hctx Hoctx HNφ Hchan Hdb Hlogs Hodb Hhook
  wp_pures
  wp_apply TicketLock.release_spec γ lk _ $$ [Hlocked Hdb Hlogs] with -
  · iframe Hlock Hlocked Hdb Hlogs
  wp_pures
  iapply HΦ $$ %v
  imodintro
  icases Hres with (Hres | ⟨%si, %rfl, %hss, #Hsf, -, Hst, Hψ⟩)
  · ileft; iexact Hres
  · iright
    iexists si
    isplit; · ipureintro; rfl
    isplit; · ipureintro; exact hss
    iframe Hsf Hst Hψ

/-- `wp_server_session`, with the database behind `serverLock`. -/
@[rocq_alias cryptis.examples.opaque.games.base.wp_locked_server]
theorem wp_lockedServer (lk db c : Val) (pwOf : Term → Term) (alist : Cryptis.TermMap Val)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (ψ : SessInfo → IProp GF) :
    {{ cryptisCtx ∗ opaqueCtx ∗ opaquePred φ ρ ∗ channel c ∗
       serverLock lk db pwOf alist ∗ opaqueDB pwOf alist ∗
       (∀ si, termToken si.sshare (⊤ \ ↑opN) ={⊤}=∗ φ si .init ∗ ψ si) }}
      hl(&lockedServer &lk &db &c)
    {{ (r : Option Term), RET encode r;
      ⌜r = none⌝ ∨ ∃ si,
        ⌜r = some si.result⌝ ∗
        ⌜serverSession si⌝ ∗
        opaqueSessionFor si.uid si ∗
        session (pwOf si.uid) ρ .resp si ∗ ψ si ∗
        (compromised .resp si ∨ φ si .resp) }} := by
  iintro %Φ ⟨#Hctx, #Hoctx, #HNφ, #Hchan, #Hlock, #Hodb, Hhook⟩ HΦ
  wp_rec; wp_pures
  wp_apply wp_lockedAccept lk db c pwOf alist φ ρ ψ iprop(True) $$ [Hhook]
    with %v (⟨%rfl, -⟩ | ⟨%si, %rfl, %hss, #Hsf, Hst, Hψ⟩)
  · iframe Hctx Hoctx HNφ Hchan Hlock Hodb
    isplit
    · ipureintro; trivial
    · iexact Hhook
  · wp_pures
    iapply HΦ $$ %none
    imodintro
    ileft; ipureintro; rfl
  · wp_pures
    wp_apply wp_server_finish c pwOf si φ ρ $$ [Hst] with %r (⟨%rfl⟩ | ⟨%rfl, #Hsess, Hres⟩)
    · iframe Hctx Hoctx HNφ Hchan Hst
    · iapply HΦ $$ %none
      ileft; ipureintro; rfl
    · iapply HΦ $$ %(some si.result)
      iright
      iexists si
      isplit; · ipureintro; rfl
      isplit; · ipureintro; exact hss
      iframe Hsf Hsess Hψ Hres

end Lock

omit [OpaqueGS GF] in
/-- The key of a session is public iff its result is (together with `uid`). -/
@[rocq_alias cryptis.examples.opaque.games.base.public_si_result]
theorem isPublic_si_result (si : SessInfo) :
    isPublic (GF := GF) si.result ⊣⊢ isPublic si.uid ∗ isPublic si.key := by
  rw [SessInfo.result, isPublic_ofList_cons_cons, isPublic_ofList_singleton]
  exact persistent_and_sep

omit [OpaqueGS GF] in
/-- A session completed while the password (and, for the client, the file) is secret was not
compromised, so its key is public iff released, while keeping the secrets. -/
@[rocq_alias cryptis.examples.opaque.games.base.secret_session_ok]
theorem secret_session_ok (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    ⊢ (secret (GF := GF) pw -∗
      (match rl with | .init => fileSecret (GF := GF) pw | .resp => (⌜True⌝ : IProp GF)) -∗
      session pw ρ rl si -∗
      ◇ (secret pw ∗
        (match rl with | .init => fileSecret (GF := GF) pw | .resp => (⌜True⌝ : IProp GF)) ∗
        □ (isPublic si.key ↔ ▷ □ ρ si)) : IProp GF) := by
  iintro Hsec Hfile #Hsess
  icases Hsess with ⟨-, #Hrel, (⟨-, -, (#Hpw | ⟨%rfl, #Hst⟩)⟩ | ⟨-, #Hok, -⟩)⟩
  · imod secret_not_isPublic $$ Hsec Hpw with ⟨⟩
  · icases fileSecret_impersonable $$ Hfile Hst with ⟨⟩
  · imodintro
    iframe Hsec Hfile
    iintro !>
    isplit
    · iexact Hok
    · iexact Hrel

end

end CryptisExamples.OPAQUE.Games
