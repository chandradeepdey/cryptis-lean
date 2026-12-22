module

public import Cryptis.Lib.DH
public import Cryptis.Role
public import CryptisExamples.NSLDH.Impl

/-! The invariants of the NSL-DH protocol.

A session records both encryption keys, both shares and the shared secret. Each use of the
protocol, named by a namespace `N`, fixes two things: the resources that the two sides hand each
other when a session completes, and the condition under which a session key may be released to the
attacker. A session that completes is either compromised, meaning that a message its owner checked
may have been forged by an attacker holding a long-term key, or its key is public only when the
session was released.

- The ghost state lets each use `N` register its resources and release condition with `nslDHPred`.
- `session` is what a completed run guarantees, and the lemmas after it take it apart.
- `dhKey` characterizes a DH exponent whose share leaks only with a long-term key, and
  `isPublic_dhSecret` shows the shared secret leaks only with one of its exponents.
- The message invariants attach the share secrecy to the first message, the responder's share and
  escrow to the second, and the initiator's confirmation to the third. `nslDHCtx` registers them
  along with the hash predicate for key release. -/

@[expose] public section

namespace CryptisExamples.NSLDH

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Term BigSepFinset

/-- The participants of a session, their shares and the shared secret. -/
@[rocq_alias cryptis.examples.nsl_dh.sess_info]
structure SessInfo where
  init : Key .aenc
  resp : Key .aenc
  initShare : Term
  respShare : Term
  secret : Term
deriving Inhabited

attribute [rocq_alias cryptis.examples.nsl_dh.SessInfo] SessInfo.mk
attribute [rocq_alias cryptis.examples.nsl_dh.si_init] SessInfo.init
attribute [rocq_alias cryptis.examples.nsl_dh.si_resp] SessInfo.resp
attribute [rocq_alias cryptis.examples.nsl_dh.si_init_share] SessInfo.initShare
attribute [rocq_alias cryptis.examples.nsl_dh.si_resp_share] SessInfo.respShare
attribute [rocq_alias cryptis.examples.nsl_dh.si_secret] SessInfo.secret
attribute [rocq_alias cryptis.examples.nsl_dh.sess_info_inhabited] instInhabitedSessInfo

namespace SessInfo

/-- The share that the participant `rl` contributes to a session. -/
@[rocq_alias cryptis.examples.nsl_dh.si_share_of]
abbrev shareOf : Role → SessInfo → Term
  | .init => initShare
  | .resp => respShare

/-- The list of session components hashed to derive the session key. -/
@[rocq_alias cryptis.examples.nsl_dh.si_seed]
abbrev seed (si : SessInfo) : Term :=
  Spec.ofList [Spec.pkey si.init, Spec.pkey si.resp, si.initShare, si.respShare, si.secret]

/-- The session key, derived by hashing the tagged session seed so releasing it does not reveal
the shares. -/
@[rocq_alias cryptis.examples.nsl_dh.si_key]
def key (si : SessInfo) : Key .senc :=
  ⟨hash (Spec.tag (ofNamespace (nslDHN.@"key")) si.seed)⟩

@[rocq_alias cryptis.examples.nsl_dh.session_agree]
theorem key_injective : Function.Injective key := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  simp_all [key, seed, Key.pkey_injective.eq_iff]

end SessInfo

/-- The ghost state of NSL-DH, without its ghost name. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dhGpreS]
class NslDHGpreS (GF : BundledGFunctors) where
  metaGS : MetaGS GF
  savedPred : SavedPredG GF (SessInfo × Option Role)

/-- The ghost state of NSL-DH. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dhGS]
class NslDHGS (GF : BundledGFunctors) extends NslDHGpreS GF where
  name : GName

attribute [rocq_alias cryptis.examples.nsl_dh.NslDhGPreS] NslDHGpreS.mk
attribute [rocq_alias cryptis.examples.nsl_dh.nsl_dhGpreS_meta] NslDHGpreS.metaGS
attribute [rocq_alias cryptis.examples.nsl_dh.nsl_dhGpreS_pred] NslDHGpreS.savedPred
attribute [rocq_alias cryptis.examples.nsl_dh.NslDhGS] NslDHGS.mk
attribute [rocq_alias cryptis.examples.nsl_dh.nsl_dh_inG] NslDHGS.toNslDHGpreS
attribute [rocq_alias cryptis.examples.nsl_dh.nsl_dh_name] NslDHGS.name

#rocq_ignore cryptis.examples.nsl_dh.«nsl_dhΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.nsl_dh.subG_nsl_dhGpreS
  "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance] NslDHGpreS.metaGS NslDHGpreS.savedPred

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

section Ghost

variable [NslDHGS GF]

/-- The right to register the usages of the namespaces in `E`. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_token]
def nslDHToken (E : CoPset) : IProp GF := gmetaToken (NslDHGS.name GF) E

/-- The usage `N` gives `φ si rl` to the participant `rl` of a completed session, and releases
its key when `ρ si` holds: one saved predicate, at `some rl` and at `none`. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_pred]
def nslDHPred (N : Namespace) (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF) :
    IProp GF :=
  nown (NslDHGS.name GF) N <| savedPred .discard fun p : SessInfo × Option Role =>
    match p.2 with
    | some rl => φ p.1 rl
    | none => ρ p.1

instance nslDHPred_persistent (N : Namespace) (φ : SessInfo → Role → IProp GF)
    (ρ : SessInfo → IProp GF) : Persistent (nslDHPred N φ ρ) := by
  unfold nslDHPred; infer_instance

variable {N : Namespace} {E E₁ E₂ : CoPset} {φ φ' : SessInfo → Role → IProp GF}
  {ρ ρ' : SessInfo → IProp GF}

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_pred_set]
theorem nslDHPred_set (N : Namespace) (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (h : ↑N ⊆ E) : nslDHToken E ==∗ nslDHPred N φ ρ ∗ nslDHToken (E \ ↑N) :=
  nown_alloc _ h (savedPred_valid.mpr DFrac.valid_discard)

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_token_difference]
theorem nslDHToken_difference (h : E₁ ⊆ E₂) :
    nslDHToken (GF := GF) E₂ ⊣⊢ nslDHToken E₁ ∗ nslDHToken (E₂ \ E₁) :=
  gmetaToken_difference h

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_token_drop]
theorem nslDHToken_drop (h : E₁ ⊆ E₂) : nslDHToken (GF := GF) E₂ -∗ nslDHToken E₁ :=
  gmetaToken_drop h

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_pred_agree]
theorem nslDHPred_agree :
    nslDHPred N φ ρ -∗ nslDHPred N φ' ρ' -∗
      (∀ si rl, ▷ (φ si rl ≡ φ' si rl)) ∗ (∀ si, ▷ (ρ si ≡ ρ' si)) := by
  unfold nslDHPred
  iintro #H1 #H2
  ihave #Hv := nown_valid_2 $$ H1 H2
  icases savedPred_op_validI.mp $$ Hv with ⟨-, #Heq⟩
  isplitl
  · iintro %si %rl
    iapply Heq $$ %(si, some rl)
  · iintro %si
    iapply Heq $$ %(si, none)

end Ghost

/-! ### Session key derivation -/

@[rocq_alias cryptis.examples.nsl_dh.wp_session_key]
theorem wp_sessionKey (si : SessInfo) (Ψ : Val → IProp GF) {s : Stuckness} {E : CoPset} :
    Ψ (encode si.key) ⊢ WP hl(&sessionKey &(encode si.seed)) @ s; E {{ Ψ }} := by
  unfold SessInfo.key
  iintro H
  wp_rec
  wp_apply HL.wp_tag
  wp_apply HL.wp_hash
  wp_apply HL.wp_deriveSEncKey
  iexact H

@[rocq_alias cryptis.examples.nsl_dh.minted_si_key]
theorem minted_si_key (si : SessInfo) :
    minted (GF := GF) si.key ⊣⊢ minted si.seed := by
  unfold SessInfo.key
  rw [(minted_coe_key _).to_eq, (minted_hash _).to_eq, (minted_tag _ _).to_eq]
  exact .rfl

variable [CryptisGS GF]

/-- A share predicate requiring both a leaked long-term key and a valid DH share form. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_key_share]
noncomputable abbrev nslDHKeyShare (skI skR : Key .aenc) (t : Term) : IProp GF :=
  iprop((isPublic skI ∨ isPublic skR) ∧ dhKeyShare t)

/-- The responder records the usage of a session on its share. -/
@[rocq_alias cryptis.examples.nsl_dh.usage]
def usage (gb : Term) (N : Namespace) : IProp GF := termMeta gb (nslDHN.@"usage") N

instance usage_persistent (gb : Term) (N : Namespace) : Persistent (usage (GF := GF) gb N) := by
  unfold usage; infer_instance

/-- The responder records the peer and initiator share it answers on its own share. -/
@[rocq_alias cryptis.examples.nsl_dh.resp_peer]
noncomputable def respPeer (gb : Term) (skI : Key .aenc) (ga : Term) : IProp GF :=
  termMeta gb (nslDHN.@"peer") (skI.seed, ga)

instance respPeer_persistent (gb : Term) (skI : Key .aenc) (ga : Term) :
    Persistent (respPeer (GF := GF) gb skI ga) := by
  unfold respPeer; infer_instance

/-- When `rl` completed `si`, it could not rule out a forged message. -/
@[rocq_alias cryptis.examples.nsl_dh.compromised]
def compromised (rl : Role) (si : SessInfo) : IProp GF :=
  termMeta (si.shareOf rl) (nslDHN.@"compromised") true

@[rocq_alias cryptis.examples.nsl_dh.compromised_persistent]
instance compromised_persistent (rl : Role) (si : SessInfo) :
    Persistent (compromised (GF := GF) rl si) := by
  unfold compromised; infer_instance

@[rocq_alias cryptis.examples.nsl_dh.compromised_timeless]
instance compromised_timeless (rl : Role) (si : SessInfo) :
    Timeless (compromised (GF := GF) rl si) := by
  unfold compromised; infer_instance

/-- A compromised session has a leaked long-term key, and the initiator then also makes the key
public. Otherwise, the key is public only when the session is released. -/
@[rocq_alias cryptis.examples.nsl_dh.session]
noncomputable abbrev session (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) : IProp GF :=
  iprop(minted si.key ∗ □ (▷ □ ρ si → isPublic si.key) ∗
    (compromised rl si ∗ (isPublic si.init ∨ isPublic si.resp) ∗
        (match rl with | .init => isPublic si.key | .resp => True) ∨
      □ (compromised rl si → False) ∗ □ (isPublic si.key → ▷ ▷ □ ρ si)))

@[rocq_alias cryptis.examples.nsl_dh.session_persistent]
instance session_persistent (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    Persistent (session ρ rl si) := by
  cases rl <;> infer_instance

variable {ρ : SessInfo → IProp GF} {rl : Role} {si : SessInfo}

@[rocq_alias cryptis.examples.nsl_dh.session_minted]
theorem session_minted : session ρ rl si -∗ minted si.key := by
  iintro ⟨#H, -⟩
  iexact H

@[rocq_alias cryptis.examples.nsl_dh.session_release]
theorem session_release : session ρ rl si -∗ □ (▷ □ ρ si → isPublic si.key) := by
  iintro ⟨-, #H, -⟩
  iexact H

@[rocq_alias cryptis.examples.nsl_dh.session_ok]
theorem session_ok :
    session ρ rl si -∗ (compromised rl si → False) -∗ □ (isPublic si.key → ▷ ▷ □ ρ si) := by
  iintro ⟨-, -, (⟨#Hc, -⟩ | ⟨-, #Hok⟩)⟩ Hnc
  · iexfalso
    iapply Hnc $$ Hc
  · iexact Hok

@[rocq_alias cryptis.examples.nsl_dh.session_compromised]
theorem session_compromised :
    session ρ rl si -∗ compromised rl si -∗
      (isPublic si.init ∨ isPublic si.resp) ∗
        (match rl with | .init => isPublic si.key | .resp => True) := by
  iintro ⟨-, -, (⟨-, #Hl, Hp⟩ | ⟨#Hnc, -⟩)⟩ #Hc
  · isplitr
    · iexact Hl
    · iexact Hp
  · iexfalso
    iapply Hnc $$ Hc

@[rocq_alias cryptis.examples.nsl_dh.secret_session]
theorem secret_session :
    secret si.init -∗ secret si.resp -∗ session ρ rl si -∗ ◇ □ (compromised rl si → False) := by
  iintro HsI HsR ⟨-, -, (⟨-, (#Hl | #Hl), -⟩ | ⟨#Hnc, -⟩)⟩
  · ihave H := secret_not_isPublic _ $$ HsI Hl
    imod H with ⟨⟩
  · ihave H := secret_not_isPublic _ $$ HsR Hl
    imod H with ⟨⟩
  · iintro !> !>
    iexact Hnc

/-! ### Diffie–Hellman exponents and shares -/

/-- A DH exponent that leaks when `P` holds, and whose share leaks with a long-term key. -/
@[rocq_alias cryptis.examples.nsl_dh.dh_key]
noncomputable abbrev dhKey (skI skR : Key .aenc) (P : IProp GF) (a : Nonce) : IProp GF :=
  iprop(minted (a : Term) ∧ □ (isPublic (a : Term) ↔ ▷ □ P) ∧
    □ (∀ t, expPred (a : Term) t ↔ ▷ □ nslDHKeyShare skI skR t))

@[rocq_alias cryptis.examples.nsl_dh.dh_key_persistent]
instance dhKey_persistent (skI skR : Key .aenc) (P : IProp GF) (a : Nonce) :
    Persistent (dhKey skI skR P a) := inferInstance

@[rocq_alias cryptis.examples.nsl_dh.wp_mk_dh_keys]
theorem wp_mkDHKeys (T : Finset Term) (skI skR : Key .aenc) (P : Term → IProp GF)
    (Ψ : Val → IProp GF) :
    cryptisCtx -∗
    (∀ t, ⌜t ∈ T⌝ -∗ minted t) -∗
    (∀ a : Nonce,
      let ga := (int 0).exp a
      iprop(⌜∀ t' ∈ T, ¬ (a : Term).Subterm t'⌝ -∗
      dhKey skI skR (P ga) a -∗
      termToken ga ⊤ -∗
      Ψ (encode ((a : Term), ga)))) -∗
    WP hl(&mkDHKeys #()) {{ Ψ }} := by
  iintro #Hctx #Hminted Hpost
  have gD : (int 0).isDh = false := rfl
  wp_rec
  wp_apply HL.wp_mkNonce_freshN T (fun a => P ((int 0).exp a)) (nslDHKeyShare skI skR)
      (fun a => {(int 0).exp a}) $$ Hctx Hminted [] with %a %hfresh #Hma #Hsa #Hdha - Htok
  · iintro %a
    have hnz : toFrac (a : Term) ≠ 0 := by rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _
    rw [(bigSepFinset_singleton _).to_eq, (minted_exp gD hnz).to_eq, (minted_int 0).to_eq]
    iintro !>
    isplit
    · iintro #H; isplit; itrivial; iexact H
    · iintro ⟨-, #H⟩; iexact H
  rw [(bigSepFinset_singleton _).to_eq]
  wp_pures
  wp_apply HL.wp_tint
  wp_apply HL.wp_texp_exp
  wp_pures
  iapply Hpost $$ %a %hfresh [] Htok
  unfold dhKey
  iframe Hma Hsa Hdha

@[rocq_alias cryptis.examples.nsl_dh.public_dh_share]
theorem isPublic_dhShare (skI skR : Key .aenc) (P : IProp GF) (a : Nonce) :
    dhKey skI skR P a -∗
    ▷ (isPublic skI ∨ isPublic skR) -∗
    isPublic ((int 0).exp a) := by
  iintro ⟨#Hma, -, #Hpreda⟩ Hcorr
  have gD : (int 0).isDh = false := rfl
  have na : (a : Term).isMod = false := rfl
  ihave #Hdp : expPred (a : Term) ((int 0).exp a) $$ [Hcorr]
  · icases Hpreda $$ %((int 0).exp a) with ⟨-, #Hpreda⟩
    iapply Hpreda
    inext
    icases Hcorr with #Hcorr
    iintro !>
    unfold nslDHKeyShare dhKeyShare
    isplit
    · iexact Hcorr
    · ipureintro; exact ⟨int 0, a, gD, na, rfl⟩
  iapply (isPublic_exp_iff gD na).mpr
  isplit
  · iapply (minted_int 0).mpr; itrivial
  isplit
  · iexact Hma
  isplit
  · iright; iexact Hdp
  · iintro !> -
    iapply (isPublic_int 0).mpr; itrivial

/-- The DH secret leaks only with one of its exponents. -/
@[rocq_alias cryptis.examples.nsl_dh.public_dh_secret]
theorem isPublic_dhSecret (skI skR : Key .aenc) (Pa Pb : IProp GF) (a b : Nonce) :
    dhKey skI skR Pa a -∗
    dhKey skI skR Pb b -∗
    isPublic (((int 0).exp a).exp b) -∗
    ▷ □ (Pa ∨ Pb) := by
  have gD : (int 0).isDh = false := rfl
  have na : (a : Term).isMod = false := rfl
  have nb : (b : Term).isMod = false := rfl
  have hmul : ((int 0).exp a).exp b = (int 0).exp ((a : Term).mul b) := by
    apply Term.preVec_injective; simp only [Term.preVec_exp, Term.preFrac_mul]
    rw [_root_.mul_comm]; exact (mul_smul (b : Term).preFrac (a : Term).preFrac (int 0).preVec).symm
  rw [hmul]
  iintro ⟨-, #Hsa, #Hpreda⟩ ⟨-, #Hsb, #Hpredb⟩ #Hp
  have hlog := log_exp_pair gD na nb
  have hne : ({(a : Term), (b : Term)} : Multiset Term) ≠ 0 := by
    rw [Multiset.insert_eq_cons]; exact fun h => Multiset.cons_ne_zero h
  icases isPublic_inv_dh hlog le_rfl hne $$ Hp with ⟨%c, %hc, (#Hpc | ⟨%μ, %habμ, %hμab, #He⟩)⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · ihave #HP := Hsa $$ Hpc
      inext; iintro !>; ileft; iexact HP
    · ihave #HP := Hsb $$ Hpc
      inext; iintro !>; iright; iexact HP
  · ihave #Hks : ▷ □ nslDHKeyShare skI skR (expMono (int 0) μ) $$ []
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · icases Hpreda $$ %(expMono (int 0) μ) with ⟨#H, -⟩; iapply H $$ He
      · icases Hpredb $$ %(expMono (int 0) μ) with ⟨#H, -⟩; iapply H $$ He
    have μA : ∀ y ∈ μ, y.isMod = false := by
      intro y hy
      have := Multiset.mem_of_le hμab hy
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    inext
    unfold nslDHKeyShare
    icases Hks with ⟨-, #Hks⟩
    iexfalso
    iapply dhKeyShare_pair gD μA habμ $$ Hks

/-! ### Escrow and message predicates -/

variable [NslDHGS GF] {N : Namespace} {φ : SessInfo → Role → IProp GF}

/-- The resources that a participant escrows for its peer `rl`, which `rl` redeems once with the
`ready` part of the token of its share. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_ready]
def nslDHReady (N : Namespace) (si : SessInfo) (rl : Role) : IProp GF :=
  iprop(∀ φ ρ, nslDHPred N φ ρ → termToken (si.shareOf rl) ↑(nslDHN.@"ready") ={⊤}=∗ ▷ φ si rl)

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_ready_alloc]
theorem nslDHReady_alloc (N : Namespace) (si : SessInfo) (rl : Role) :
    nslDHPred N φ ρ -∗ φ si rl ={⊤}=∗ □ nslDHReady N si rl := by
  iintro #Hφ Hts
  ihave Hsw := termToken_switch (si.shareOf rl) (nslDHN.@"ready") (φ si rl)
  imod escrow_intro nroot ⊤ _ _ $$ [Hts] Hsw with #He
  · inext; iexact Hts
  unfold nslDHReady
  iintro !> !> %φ' %ρ' #Hφ' Hready
  icases nslDHPred_agree $$ Hφ Hφ' with ⟨#Heq, -⟩
  ispecialize Heq $$ %si %rl
  imod escrow_elim CoPset.subseteq_top _ _ $$ He Hready with Hres
  iintro !> !>
  irewrite [← Heq]
  · exact OFE.id_ne
  iexact Hres

/-- The first message carries the initiator's share, which is public if a long-term key leaks. -/
@[rocq_alias cryptis.examples.nsl_dh.msg1_pred]
noncomputable abbrev msg1Pred (skR : Key .aenc) (m1 : Term) : IProp GF :=
  iprop(∃ (ga : Term) (skI : Key .aenc),
    ⌜m1 = Spec.ofList [ga, Spec.pkey skI]⌝ ∧
    (isPublic skI ∨ isPublic skR → isPublic ga))

/-- The responder's voucher for its share, peer, usage and escrow. -/
@[rocq_alias cryptis.examples.nsl_dh.msg2_pred']
noncomputable abbrev msg2Pred' (skI skR : Key .aenc) (ga gb : Term) (N : Namespace) : IProp GF :=
  iprop(∃ b : Nonce,
    let si : SessInfo := ⟨skI, skR, ga, gb, ga.exp b⟩
    iprop(⌜gb = (int 0).exp b⌝ ∧
    ⌜¬ (b : Term).Subterm ga⌝ ∧
    dhKey skI skR iprop(False) b ∧
    respPeer gb skI ga ∧
    usage gb N ∧
    nslDHReady N si .init))

/-- The second message carries both shares, the responder's public key, the usage `N`, and the
responder's voucher. -/
@[rocq_alias cryptis.examples.nsl_dh.msg2_pred]
noncomputable abbrev msg2Pred (skI : Key .aenc) (m2 : Term) : IProp GF :=
  iprop(∃ (ga gb : Term) (skR : Key .aenc) (N : Namespace),
    ⌜m2 = Spec.ofList [ga, gb, Spec.pkey skR, ofNamespace N]⌝ ∧
    msg2Pred' skI skR ga gb N)

/-- The initiator vouches for the session that the responder recorded on its share: the
initiator's exponent is honest, and the gift is escrowed. -/
@[rocq_alias cryptis.examples.nsl_dh.msg3_pred]
noncomputable abbrev msg3Pred (skR : Key .aenc) (gb : Term) : IProp GF :=
  iprop(∀ (skI : Key .aenc) (ga : Term) (b : Nonce),
    let si : SessInfo := ⟨skI, skR, ga, gb, ga.exp b⟩
    iprop(⌜gb = (int 0).exp b⌝ →
    respPeer gb skI ga →
    ∃ a : Nonce, ⌜ga = (int 0).exp a⌝ ∧
      dhKey skI skR (compromised .init si) a ∧
      □ (compromised .init si → False) ∧
      ∃ N : Namespace, usage gb N ∧ nslDHReady N si .resp))

/-- The hash predicate allowing a session key to be released when its usage's release condition
holds. -/
@[rocq_alias cryptis.examples.nsl_dh.key_pred]
noncomputable abbrev sessionKeyPred (t : Term) : IProp GF :=
  iprop(∃ (si : SessInfo) (N : Namespace) (φ : SessInfo → Role → IProp GF)
      (ρ : SessInfo → IProp GF),
    ⌜t = si.seed⌝ ∗ usage si.respShare N ∗ nslDHPred N φ ρ ∗ □ ρ si)

/-- The message and hash predicates of the protocol. -/
@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_ctx]
noncomputable abbrev nslDHCtx : IProp GF :=
  iprop(keyPred .aenc (nslDHN.@"m1") msg1Pred ∧
    keyPred .aenc (nslDHN.@"m2") msg2Pred ∧
    keyPred .aenc (nslDHN.@"m3") msg3Pred ∧
    hashPred (nslDHN.@"key") sessionKeyPred)

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_ctx_persistent]
instance nslDHCtx_persistent : Persistent (nslDHCtx (GF := GF)) := inferInstance

@[rocq_alias cryptis.examples.nsl_dh.nsl_dh_ctx_alloc]
theorem nslDHCtx_alloc {E₁ E₂ : CoPset} (h : ↑nslDHN ⊆ E₁) :
    sealPredToken .aenc E₁ -∗ hashPredToken E₁ ={E₂}=∗
      nslDHCtx ∗ sealPredToken .aenc (E₁ \ ↑nslDHN) ∗ hashPredToken (E₁ \ ↑nslDHN) := by
  iintro Htok Hhtok
  rw [(sealPredToken_difference h).to_eq, (hashPredToken_difference h).to_eq]
  icases Htok with ⟨Htok, Htok'⟩
  icases Hhtok with ⟨Hhtok, Hhtok'⟩
  imod keyPred_set .aenc (nslDHN.@"m1") msg1Pred (by solve_ndisj) $$ Htok with ⟨#H1, Htok⟩
  imod keyPred_set .aenc (nslDHN.@"m2") msg2Pred (by solve_ndisj) $$ Htok with ⟨#H2, Htok⟩
  imod keyPred_set .aenc (nslDHN.@"m3") msg3Pred (by solve_ndisj) $$ Htok with ⟨#H3, -⟩
  imod hashPred_set (nslDHN.@"key") sessionKeyPred (by solve_ndisj) $$ Hhtok with ⟨#H4, -⟩
  imodintro
  unfold nslDHCtx
  iframe Htok' Hhtok' H1 H2 H3 H4

/-- The usage on the responder's share finds the release condition. -/
@[rocq_alias cryptis.examples.nsl_dh.key_release]
theorem key_release (N : Namespace) (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF)
    (si : SessInfo) :
    nslDHCtx -∗ nslDHPred N φ ρ -∗ usage si.respShare N -∗ minted si.key -∗
      □ (▷ □ ρ si → isPublic si.key) := by
  iintro ⟨-, -, -, #Hkey⟩ #HNφ #Huse #Hmk !> #Hrel
  ihave #Hms := (minted_si_key si).mp $$ Hmk
  unfold SessInfo.key
  rw [(isPublic_coe_key _).to_eq]
  iapply isPublic_hash_intro $$ Hkey Hms []
  inext; iintro !>
  iexists si, N, φ, ρ
  iframe Huse HNφ Hrel
  ipureintro; rfl

/-- Both exponents are honest, so only release can publish the key. -/
@[rocq_alias cryptis.examples.nsl_dh.honest_session]
theorem honest_session (skI skR : Key .aenc) (N : Namespace) (φ : SessInfo → Role → IProp GF)
    (ρ : SessInfo → IProp GF) (a b : Nonce) :
    let ga := (int 0).exp a
    let gb := (int 0).exp b
    let si : SessInfo := ⟨skI, skR, ga, gb, ga.exp b⟩
    nslDHCtx -∗ nslDHPred N φ ρ -∗ dhKey skI skR (compromised .init si) a -∗
      dhKey skI skR iprop(False) b -∗ □ (compromised .init si → False) -∗
      usage gb N -∗ minted si.key -∗
      □ (▷ □ ρ si → isPublic si.key) ∗ □ (isPublic si.key → ▷ ▷ □ ρ si) := by
  intro ga gb si
  iintro #Hctx #HNφ #Hdha #Hdhb #Hnc #Huse #Hmk
  isplit
  · iapply key_release N φ ρ si $$ Hctx HNφ Huse Hmk
  icases Hctx with ⟨-, -, -, #Hkey⟩
  unfold SessInfo.key
  iintro !> #Hpk
  ihave #Hpk' := (isPublic_coe_key _).mp $$ Hpk
  icases isPublic_hash_elim $$ Hkey Hpk' with (#Hpt | ⟨-, #Hrel⟩)
  · icases (isPublic_ofList _).mp $$ Hpt with ⟨-, -, -, -, #Hpgab, -⟩
    ihave #Hf := isPublic_dhSecret skI skR (compromised .init si) iprop(False) a b
      $$ Hdha Hdhb Hpgab
    inext
    icases Hf with (#Hc | #⟨⟩)
    iexfalso
    iapply Hnc $$ Hc
  · inext
    icases Hrel with ⟨%si', %N', %φ', %ρ', %e, #Huse', #HNφ', #Hr⟩
    have hsi : si = si' := by
      apply SessInfo.key_injective
      unfold SessInfo.key
      rw [e]
    subst hsi
    unfold usage
    icases termMeta_agree $$ Huse Huse' with %rfl
    icases nslDHPred_agree $$ HNφ HNφ' with ⟨-, #Hρeq⟩
    ispecialize Hρeq $$ %si
    inext
    irewrite [Hρeq]
    iexact Hr

omit [NslDHGS GF] in
@[rocq_alias cryptis.examples.nsl_dh.nsl_dhGS_alloc]
theorem nslDHGS_alloc [NslDHGpreS GF] {E : CoPset} (h : ↑nslDHN ⊆ E) :
    sealPredToken .aenc E -∗ hashPredToken E ={⊤}=∗ ∃ _ : NslDHGS GF,
      nslDHCtx ∗ nslDHToken ⊤ ∗ sealPredToken .aenc (E \ ↑nslDHN) ∗ hashPredToken (E \ ↑nslDHN) := by
  iintro Htok Hhtok
  imod gmetaToken_alloc (GF := GF) with ⟨%γ, Hown⟩
  let _ : NslDHGS GF := ⟨γ⟩
  imod nslDHCtx_alloc (E₂ := ⊤) h $$ Htok Hhtok with ⟨#Hctx, Htok, Hhtok⟩
  imodintro
  iexists ‹NslDHGS GF›
  unfold nslDHToken
  iframe Hctx Htok Hhtok Hown

end CryptisExamples.NSLDH
