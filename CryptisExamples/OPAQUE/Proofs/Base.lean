module

public import Cryptis.Tactics
public import Cryptis.Role
public import Iris.Algebra.LeibnizSet
public import Iris.Std.GenSetsInstances
public import CryptisExamples.HMQV.Proofs.Key
public import CryptisExamples.OPAQUE.Impl

/-! Shared definitions and invariants for the OPAQUE protocol.

- Session information: `SessInfo` records the client identity, both long-term public keys, the
  blinded password, both ephemeral public keys, and the HMQV group element. `serverSession_key_inj`
  shows that a server session with a vetted client long-term key shares its session key with no other
  vetted session.
- Usages: `opaquePred` registers what each role receives from its peer and when a session key is
  released. Each party escrows its peer's resource in `opaqueReady`, redeemable once with the
  `ready` slice of the token on the peer's share.
- Password file and OPRF oracle: `stolen` marks a leaked server file, `oracleUsed` and `oracleOk`
  track OPRF oracle queries, and `oprfLog` records the bases evaluated by the server.
- Compromise and sessions: `session` is the persistent guarantee exported by a completed run.
- Message predicates: `HPred`, `AsPred`, `AuPred`, `envelopePred`, and `opaqueCtx`. -/

@[expose] public section

namespace CryptisExamples.OPAQUE

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode BigSepFinset BigSepS Term Iris.Std
open CryptisExamples.HMQV (hmqvK hmqvK_inj hmqvK_sym hmqvKey hmqvEphemeral isPublic_hmqvK_honest)

local stepindex Nat

/-! ### Basic term helpers -/

/-- Hash of `t` tagged with `opN.@tag`. -/
@[rocq_alias cryptis.examples.opaque.hash_result]
abbrev hashResult (tag : String) (t : Term) : Term :=
  .hash (Spec.tag (ofNamespace (opN.@tag)) t)

theorem isDh_g : g.isDh = false := rfl

theorem d_ne_e : "d" ≠ "e" := by decide

@[rocq_alias cryptis.examples.opaque.hash_result_inj]
theorem hashResult_inj {tag₁ tag₂ : String} {t₁ t₂ : Term}
    (h : hashResult tag₁ t₁ = hashResult tag₂ t₂) : tag₁ = tag₂ ∧ t₁ = t₂ := by
  have h1 : ofNamespace (opN.@tag₁) = ofNamespace (opN.@tag₂) ∧ t₁ = t₂ := by
    simpa [hashResult, Spec.tag_inj] using h
  have h2 := Term.ofNamespace_inj.mp h1.1
  exact ⟨(ndot_inj.mp h2).2, h1.2⟩

@[rocq_alias cryptis.examples.opaque.TExp_g_inj]
theorem exp_g_inj {p p' : Nonce} (h : g.exp p = g.exp p') : p = p' := by
  have h1 := congrArg (fun u => (log g u).toFrac) h
  have hg : (log g g).toFrac = 1 := by rw [Term.toFrac_log_of_not_isDh isDh_g, ite_eq_left rfl]
  rw [toFrac_log_exp, toFrac_log_exp, hg, _root_.one_mul, _root_.one_mul] at h1
  exact Term.nonce.inj (Term.toFrac_injective h1)

theorem bases_exp_atom {t : Term} {k : Nonce} (hd : t.isDh = false) :
    (t.exp k).bases = {t} := by
  have hk : preFrac (k : Term) ≠ 0 := atom_preFrac_ne_zero rfl
  have hpv : preVec t = Finsupp.single t.unfold 1 := PreTerm.toVec_of_not_isDh hd
  ext b
  simp only [bases, Finset.mem_image, Finset.mem_singleton, preVec_exp, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hpv] at hp
    change ((k : Term).preFrac • Finsupp.single t.unfold (1 : Frac PreTerm)) p ≠ 0 at hp
    rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one] at hp
    have hpe : p = t.unfold := by
      by_contra hne
      exact hp (Finsupp.single_eq_of_ne hne)
    rw [hpe, fold_unfold]
  · intro hb
    rw [hb]
    refine ⟨t.unfold, ?_, fold_unfold t⟩
    rw [hpv]
    change ((k : Term).preFrac • Finsupp.single t.unfold (1 : Frac PreTerm)) t.unfold ≠ 0
    rw [Finsupp.smul_single, smul_eq_mul, _root_.mul_one, Finsupp.single_eq_same]
    exact hk

/-! ### Session information -/

/-- All data relevant to an OPAQUE session. -/
@[rocq_alias cryptis.examples.opaque.sess_info]
structure SessInfo where
  /-- Client identity (public). -/
  uid : Term
  /-- Client long-term public key `P_u = g^p_u`. -/
  ckey : Term
  /-- Server long-term public key `P_s = g^p_s`. -/
  skey : Term
  /-- Blinded password `α = H'(pw)^r`. -/
  blind : Term
  /-- Client ephemeral public key `X_u = g^x_u`. -/
  cshare : Term
  /-- Server ephemeral public key `X_s = g^x_s`. -/
  sshare : Term
  /-- HMQV group element. -/
  secret : Term

attribute [rocq_alias cryptis.examples.opaque.SessInfo] SessInfo.mk
attribute [rocq_alias cryptis.examples.opaque.si_uid] SessInfo.uid
attribute [rocq_alias cryptis.examples.opaque.si_ckey] SessInfo.ckey
attribute [rocq_alias cryptis.examples.opaque.si_skey] SessInfo.skey
attribute [rocq_alias cryptis.examples.opaque.si_blind] SessInfo.blind
attribute [rocq_alias cryptis.examples.opaque.si_cshare] SessInfo.cshare
attribute [rocq_alias cryptis.examples.opaque.si_sshare] SessInfo.sshare
attribute [rocq_alias cryptis.examples.opaque.si_secret] SessInfo.secret

noncomputable instance : Inhabited SessInfo :=
  ⟨⟨default, default, default, default, default, default, Term.gone⟩⟩

namespace SessInfo

@[rocq_alias cryptis.examples.opaque.si_ssid]
abbrev ssid (si : SessInfo) : Term := hashResult "H" (Spec.ofList [si.uid, si.blind])

@[rocq_alias cryptis.examples.opaque.si_K]
abbrev K (si : SessInfo) : Term := hashResult "H" (Spec.ofList [si.secret])

@[rocq_alias cryptis.examples.opaque.si_key]
abbrev key (si : SessInfo) : Term := hashResult "SK" (Spec.ofList [si.K, si.ssid])

@[rocq_alias cryptis.examples.opaque.si_result]
abbrev result (si : SessInfo) : Term := Spec.ofList [si.uid, si.key]

end SessInfo

/-- Build a `SessInfo` from the values accessible by the server. -/
@[rocq_alias cryptis.examples.opaque.server_si]
noncomputable abbrev serverSI (uid α X_u P_u p_s x_s : Term) : SessInfo :=
  ⟨uid, P_u, g.exp p_s, α, X_u, g.exp x_s,
    hmqvK opN "e" "d" p_s x_s (g.exp p_s) (g.exp x_s) P_u X_u⟩

/-- Build a `SessInfo` from the values accessible by the client. -/
@[rocq_alias cryptis.examples.opaque.client_si]
noncomputable abbrev clientSI (uid P_u P_s α x_u X_s p_u : Term) : SessInfo :=
  ⟨uid, P_u, P_s, α, g.exp x_u, X_s,
    hmqvK opN "d" "e" p_u x_u P_u (g.exp x_u) P_s X_s⟩

/-- The fresh set minted by the client for its blind `α = H'(pw)^r`. -/
@[rocq_alias cryptis.examples.opaque.client_fresh_set]
noncomputable def clientFreshSet (pw : Term) (t : Nonce) : Finset Term :=
  {(hashResult "H" pw).exp t}

@[rocq_alias cryptis.examples.opaque.server_si_key_inj]
theorem serverSI_key_inj {uid α X_u uid' α' : Term} {p_u p_s x_s x_u' p_u' p_s' x_s' : Nonce}
    (h : (serverSI uid α X_u (g.exp p_u) p_s x_s).key =
         (serverSI uid' α' (g.exp x_u') (g.exp p_u') p_s' x_s').key) :
    serverSI uid α X_u (g.exp p_u) p_s x_s =
      serverSI uid' α' (g.exp x_u') (g.exp p_u') p_s' x_s' := by
  have h1 := (hashResult_inj h).2
  have h2 := Spec.ofList_inj.mp h1
  simp only [List.cons.injEq, and_true] at h2
  have hK := (hashResult_inj h2.1).2
  have hS := (hashResult_inj h2.2).2
  have hK' := Spec.ofList_inj.mp hK
  have hS' := Spec.ofList_inj.mp hS
  simp only [List.cons.injEq, and_true] at hK' hS'
  obtain ⟨rfl, rfl⟩ := hS'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hmqvK_inj isDh_g d_ne_e.symm hK'
  rfl

/-- A server session with a vetted client long-term key. -/
@[rocq_alias cryptis.examples.opaque.server_session]
def serverSession (si : SessInfo) : Prop :=
  ∃ (uid α X_u : Term) (p_u p_s x_s : Nonce), si = serverSI uid α X_u (g.exp p_u) p_s x_s

/-- A server session whose client and server long-term and ephemeral keys are all vetted. -/
@[rocq_alias cryptis.examples.opaque.vetted_server]
def vettedServer (si : SessInfo) : Prop :=
  ∃ (uid α : Term) (x_u p_u p_s x_s : Nonce),
    si = serverSI uid α (g.exp x_u) (g.exp p_u) p_s x_s

@[rocq_alias cryptis.examples.opaque.server_session_key_inj]
theorem serverSession_key_inj {si₁ si₂ : SessInfo}
    (h₁ : serverSession si₁) (h₂ : vettedServer si₂) (h : si₁.key = si₂.key) : si₁ = si₂ := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h₁
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h₂
  exact serverSI_key_inj h

@[rocq_alias cryptis.examples.opaque.si_key_blind_inj]
theorem si_key_blind_inj {si₁ si₂ : SessInfo} (h : si₁.key = si₂.key) : si₁.blind = si₂.blind := by
  have h1 := Spec.ofList_inj.mp (hashResult_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have h2 := Spec.ofList_inj.mp (hashResult_inj h1.2).2
  simp only [List.cons.injEq, and_true] at h2
  exact h2.2

/-- The term each role holds a token on. -/
@[rocq_alias cryptis.examples.opaque.share_of]
abbrev shareOf (rl : Role) (si : SessInfo) : Term :=
  match rl with
  | .init => si.blind
  | .resp => si.sshare

/-- What the game must know about a session to read its share off its key. -/
@[rocq_alias cryptis.examples.opaque.session_of]
abbrev sessionOf (rl : Role) (si : SessInfo) : Prop :=
  match rl with
  | .init => True
  | .resp => vettedServer si

@[rocq_alias cryptis.examples.opaque.share_of_key_inj]
theorem shareOf_key_inj {rl : Role} {si₁ si₂ : SessInfo}
    (h₁ : sessionOf rl si₁) (h₂ : sessionOf rl si₂) (h : si₁.key = si₂.key) :
    shareOf rl si₁ = shareOf rl si₂ := by
  cases rl with
  | init => exact si_key_blind_inj h
  | resp =>
    obtain ⟨uid, α, x_u, p_u, p_s, x_s, rfl⟩ := h₁
    have ss₁ : serverSession (serverSI uid α (g.exp x_u) (g.exp p_u) p_s x_s) :=
      ⟨uid, α, g.exp x_u, p_u, p_s, x_s, rfl⟩
    rw [serverSession_key_inj ss₁ h₂ h]

/-! ### Ghost state -/

/-- Finite sets of terms for the OPRF log camera. -/
abbrev OprfTermSet : Type := Std.ExtTreeSet Term compare

/-- The camera for the OPRF evaluation log. -/
abbrev OprfLogF : COFE.OFunctorPre := constOF (Auth (LeibnizSet OprfTermSet))

/-- Convert a `Finset Term` to an `OprfTermSet`. -/
noncomputable def oprfTermSetOfFinset (s : Finset Term) : OprfTermSet :=
  Std.ExtTreeSet.ofList s.toList compare

theorem mem_oprfTermSetOfFinset {s : Finset Term} {t : Term} :
    t ∈ oprfTermSetOfFinset s ↔ t ∈ s := by
  simp [oprfTermSetOfFinset]

/-- The ghost state of OPAQUE, without its ghost name. -/
@[rocq_alias cryptis.examples.opaque.opaqueGpreS]
class OpaqueGpreS (GF : BundledGFunctors) where
  metaGS : MetaGS GF
  savedPred : SavedPredG GF (SessInfo × Role)
  log : ElemG GF OprfLogF

/-- The ghost state of OPAQUE. -/
@[rocq_alias cryptis.examples.opaque.opaqueGS]
class OpaqueGS (GF : BundledGFunctors) extends OpaqueGpreS GF where
  name : GName

attribute [rocq_alias cryptis.examples.opaque.OpaqueGPreS] OpaqueGpreS.mk
attribute [rocq_alias cryptis.examples.opaque.opaqueGpreS_meta] OpaqueGpreS.metaGS
attribute [rocq_alias cryptis.examples.opaque.opaqueGpreS_pred] OpaqueGpreS.savedPred
attribute [rocq_alias cryptis.examples.opaque.opaqueGpreS_log] OpaqueGpreS.log
attribute [rocq_alias cryptis.examples.opaque.OpaqueGS] OpaqueGS.mk
attribute [rocq_alias cryptis.examples.opaque.opaque_inG] OpaqueGS.toOpaqueGpreS
attribute [rocq_alias cryptis.examples.opaque.opaque_name] OpaqueGS.name

#rocq_ignore cryptis.examples.opaque.«opaqueΣ» "Subsumed by BundledGFunctors typeclass synthesis"
#rocq_ignore cryptis.examples.opaque.subG_opaqueGpreS "Subsumed by BundledGFunctors typeclass synthesis"

attribute [local instance_reducible, local instance]
  OpaqueGpreS.metaGS OpaqueGpreS.savedPred OpaqueGpreS.log

noncomputable section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
local bi (IProp GF)

/-! ### Hash program specifications -/

@[rocq_alias cryptis.examples.opaque._wp_H]
theorem wp_tagHash (tag : String) (v : Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hashResult tag v)) ⊢ WP hl(&(tagHash tag) &(encode v)) {{ Ψ }} := by
  iintro H
  wp_rec
  wp_tag
  wp_hash
  iexact H

@[rocq_alias cryptis.examples.opaque._wp_H_list]
theorem wp_tagHashList (tag : String) (vs : List Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hashResult tag (Spec.ofList vs))) ⊢
      WP hl(&(tagHashList tag) &(encode vs)) {{ Ψ }} := by
  iintro H
  wp_rec
  wp_term_of_list
  wp_apply wp_tagHash
  iexact H

@[rocq_alias cryptis.examples.opaque.wp_prf]
theorem wp_prf (tag : String) (vs : List Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hashResult tag (Spec.ofList vs))) ⊢
      WP hl(&(prf tag) &(encode vs)) {{ Ψ }} :=
  wp_tagHashList tag vs Ψ

@[rocq_alias cryptis.examples.opaque.wp_H]
theorem wp_H (vs : List Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hashResult "H" (Spec.ofList vs))) ⊢ WP hl(&H &(encode vs)) {{ Ψ }} :=
  wp_tagHashList "H" vs Ψ

@[rocq_alias cryptis.examples.opaque.wp_H']
theorem wp_H' (v : Term) (Ψ : Val → IProp GF) :
    Ψ (encode (hashResult "H" v)) ⊢ WP hl(&H' &(encode v)) {{ Ψ }} :=
  wp_tagHash "H" v Ψ

@[rocq_alias cryptis.examples.opaque.minted_hash_result]
theorem minted_hashResult [CryptisGS GF] (tag : String) (t : Term) :
    minted (GF := GF) (hashResult tag t) ⊣⊢ minted t :=
  (minted_hash _).trans (minted_tag _ _)

@[rocq_alias cryptis.examples.opaque.client_fresh_set_minted]
theorem clientFreshSet_minted [CryptisGS GF] (pw : Term) :
    minted (GF := GF) pw -∗
    ∀ r : Nonce, [∗finset] t' ∈ clientFreshSet pw r, □ (minted (r : Term) ↔ minted t') := by
  iintro #Hmpw %r
  unfold clientFreshSet
  iapply (bigSepFinset_singleton _).mpr
  have hnz : toFrac (r : Term) ≠ 0 := by
    rw [toFrac_of_not_isMod rfl]; exact Frac.var_ne_zero _
  have hd : (hashResult "H" pw).isDh = false := rfl
  rw [(minted_exp hd hnz).to_eq, (minted_hashResult _ _).to_eq]
  iintro !>
  isplit
  · iintro #Hr
    isplit
    · iexact Hmpw
    · iexact Hr
  · iintro ⟨-, #Hr⟩
    iexact Hr

@[rocq_alias cryptis.examples.opaque.hmqv_key_public]
theorem hmqvKey_isPublic [CryptisGS GF] (p : Nonce) :
    hmqvKey (GF := GF) p -∗ isPublic (g.exp p) := by
  unfold hmqvKey
  iintro ⟨#Hm, #Hp⟩
  iapply isPublic_dh_share isDh_g rfl $$ [] Hm Hp
  exact true_intro.trans (isPublic_int 0).mpr

section CryptisOnly

variable [CryptisGS GF]

/-- The identity equations exported by the specifications. -/
@[rocq_alias cryptis.examples.opaque.opaque_session_for]
abbrev opaqueSessionFor (uid : Term) (si : SessInfo) : IProp GF :=
  iprop(⌜si.uid = uid⌝ ∗ isPublic si.uid ∗ minted si.key ∗ isPublic si.ckey ∗ isPublic si.skey)

/-! ### The password file and OPRF oracle -/

/-- The server's file for `pw` has been stolen. -/
@[rocq_alias cryptis.examples.opaque.stolen]
def stolen (pw : Term) : IProp GF := termMeta pw (opN.@"stolen") true

instance stolen_persistent (pw : Term) : Persistent (stolen (GF := GF) pw) := by
  unfold stolen; infer_instance

instance stolen_timeless (pw : Term) : Timeless (stolen (GF := GF) pw) := by
  unfold stolen; infer_instance

/-- The server's OPRF key recorded on `pw`. -/
@[rocq_alias cryptis.examples.opaque.oprf_key]
def oprfKey (pw : Term) (k_s : Nonce) : IProp GF := termMeta pw (opN.@"key") (k_s : Term)

instance oprfKey_persistent (pw : Term) (k_s : Nonce) :
    Persistent (oprfKey (GF := GF) pw k_s) := by
  unfold oprfKey; infer_instance

/-- The OPRF oracle has been used on `pw`. -/
@[rocq_alias cryptis.examples.opaque.oracle_used]
def oracleUsed (pw : Term) : IProp GF := termMeta pw (opN.@"oracle") ()

instance oracleUsed_persistent (pw : Term) : Persistent (oracleUsed (GF := GF) pw) := by
  unfold oracleUsed; infer_instance

instance oracleUsed_timeless (pw : Term) : Timeless (oracleUsed (GF := GF) pw) := by
  unfold oracleUsed; infer_instance

/-- The attacker knows `F_k(pw)`: the oracle evaluated it with a key other than the server's. -/
@[rocq_alias cryptis.examples.opaque.oracle_ok]
abbrev oracleOk (pw k : Term) : IProp GF :=
  iprop(oracleUsed pw ∗ ∃ k_s : Nonce, oprfKey pw k_s ∗ ⌜k ≠ (k_s : Term)⌝)

/-- The client cannot tell the server from whoever stole its file or used the oracle on `pw`. -/
@[rocq_alias cryptis.examples.opaque.impersonable]
abbrev impersonable (pw : Term) : IProp GF := iprop(stolen pw ∨ oracleUsed pw)

/-- Whoever holds this token decides when the file is stolen and whether the oracle may be used. -/
@[rocq_alias cryptis.examples.opaque.file_secret]
abbrev fileSecret (pw : Term) : IProp GF :=
  termToken pw (↑(opN.@"stolen") ∪ ↑(opN.@"oracle"))

@[rocq_alias cryptis.examples.opaque.file_secret_stolen]
theorem fileSecret_stolen (pw : Term) : fileSecret (GF := GF) pw -∗ stolen pw -∗ False := by
  unfold fileSecret stolen
  iintro Htok Hst
  iapply termMeta_token (fun _ h => LawfulSet.mem_union.mpr (.inl h)) $$ Htok Hst

@[rocq_alias cryptis.examples.opaque.file_secret_impersonable]
theorem fileSecret_impersonable (pw : Term) :
    fileSecret (GF := GF) pw -∗ impersonable pw -∗ False := by
  iintro Htok (Hst | Hor)
  · iapply fileSecret_stolen $$ Htok Hst
  · unfold fileSecret oracleUsed
    iapply termMeta_token (fun _ h => LawfulSet.mem_union.mpr (.inr h)) $$ Htok Hor

@[rocq_alias cryptis.examples.opaque.steal_file]
theorem steal_file (pw : Term) : fileSecret (GF := GF) pw ==∗ stolen pw := by
  unfold fileSecret stolen
  iapply termMeta_set true (fun _ h => LawfulSet.mem_union.mpr (.inl h))

@[rocq_alias cryptis.examples.opaque.use_oracle]
theorem use_oracle (pw : Term) :
    fileSecret (GF := GF) pw ==∗ oracleUsed pw ∗ termToken pw ↑(opN.@"stolen") := by
  unfold fileSecret oracleUsed
  iintro Htok
  imod termMeta_set_difference (N := opN.@"oracle") ()
    (fun _ h => LawfulSet.mem_union.mpr (.inr h)) $$ Htok with ⟨#Hor, Htok⟩
  imodintro
  isplit
  · iexact Hor
  · iapply termToken_drop _ $$ Htok
    have hd : ↑(opN.@"stolen") ## ↑(opN.@"oracle") := by solve_ndisj
    intro x hx
    exact LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_union.mpr (.inl hx), fun ho =>
      hd x ⟨hx, ho⟩⟩

/-- The hash `H` leaks only with its input, except for the oracle's outputs. -/
@[rocq_alias cryptis.examples.opaque.H_pred]
abbrev HPred (t : Term) : IProp GF :=
  iprop(∃ p k, ⌜t = Spec.ofList [p, (hashResult "H" p).exp k]⌝ ∗ oracleOk p k)

@[rocq_alias cryptis.examples.opaque.H_pred_single]
theorem HPred_single (t : Term) : HPred (GF := GF) (Spec.ofList [t]) -∗ False := by
  iintro ⟨%p, %k, %he, -⟩
  exact absurd (Spec.ofList_inj.mp he) (by simp)

@[rocq_alias cryptis.examples.opaque.H_pred_oprf_key]
theorem HPred_oprfKey (pw : Term) (k_s : Nonce) :
    oprfKey (GF := GF) pw k_s -∗
    HPred (Spec.ofList [pw, (hashResult "H" pw).exp k_s]) -∗ False := by
  iintro #Hkey ⟨%p, %k, %he, -, %k_s', #Hkey', %hne⟩
  have h1 := Spec.ofList_inj.mp he
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨rfl, hk⟩ := h1
  have hk' : (k_s : Term) = k := by
    have hlog := congrArg (fun u => (log (hashResult "H" pw) u).toFrac) hk
    have hd : (hashResult "H" pw).isDh = false := rfl
    have hb : (log (hashResult "H" pw) (hashResult "H" pw)).toFrac = 1 := by
      rw [Term.toFrac_log_of_not_isDh hd, ite_eq_left rfl]
    rw [toFrac_log_exp, toFrac_log_exp, hb, _root_.one_mul, _root_.one_mul] at hlog
    exact Term.toFrac_injective hlog
  unfold oprfKey
  icases termMeta_agree $$ Hkey Hkey' with %heq
  ipureintro
  exact hne (hk'.symm.trans heq)

@[rocq_alias cryptis.examples.opaque.H_pred_oracle_used]
theorem HPred_oracleUsed (pw t : Term) :
    HPred (GF := GF) (Spec.ofList [pw, t]) -∗ oracleUsed pw := by
  iintro ⟨%p, %k, %he, #Hused, -⟩
  have h1 := Spec.ofList_inj.mp he
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨rfl, -⟩ := h1
  iexact Hused

/-! ### Compromise and sessions -/

/-- When `rl` completed `si`, it could not rule out a forged authenticator. -/
@[rocq_alias cryptis.examples.opaque.compromised]
def compromised (rl : Role) (si : SessInfo) : IProp GF :=
  termMeta (shareOf rl si) (opN.@"compromised") true

instance compromised_persistent (rl : Role) (si : SessInfo) :
    Persistent (compromised (GF := GF) rl si) := by
  unfold compromised; infer_instance

instance compromised_timeless (rl : Role) (si : SessInfo) :
    Timeless (compromised (GF := GF) rl si) := by
  unfold compromised; infer_instance

/-- Persistent guarantee exported by a completed OPAQUE session. -/
@[rocq_alias cryptis.examples.opaque.session]
abbrev session (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) : IProp GF :=
  iprop(minted si.key ∗
    □ (▷ □ ρ si → isPublic si.key) ∗
    (compromised rl si ∗ isPublic si.key ∗
       (isPublic pw ∨ ⌜rl = .init⌝ ∗ impersonable pw) ∨
     □ (¬ compromised rl si) ∗ □ (isPublic si.key → ▷ □ ρ si) ∗ ⌜vettedServer si⌝))

@[rocq_alias cryptis.examples.opaque.session_minted]
theorem session_minted (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    session pw ρ rl si -∗ minted si.key := by
  iintro ⟨#Hm, -⟩; iexact Hm

@[rocq_alias cryptis.examples.opaque.session_release]
theorem session_release (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    session pw ρ rl si -∗ □ (▷ □ ρ si → isPublic si.key) := by
  iintro ⟨-, #Hrel, -⟩; iexact Hrel

@[rocq_alias cryptis.examples.opaque.session_ok]
theorem session_ok (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    session pw ρ rl si -∗ ¬ compromised rl si -∗ □ (isPublic si.key ↔ ▷ □ ρ si) := by
  iintro ⟨-, #Hrel, (⟨#Hc, -⟩ | ⟨-, #Hok, -⟩)⟩ Hnc
  · icases Hnc $$ Hc with ⟨⟩
  · iintro !>
    isplit
    · iexact Hok
    · iexact Hrel

@[rocq_alias cryptis.examples.opaque.session_compromised]
theorem session_compromised (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    session pw ρ rl si -∗ compromised rl si -∗
      isPublic si.key ∗ (isPublic pw ∨ ⌜rl = .init⌝ ∗ impersonable pw) := by
  iintro ⟨-, -, (⟨-, #Hp, #Hpw⟩ | ⟨#Hnc, -⟩)⟩ #Hc
  · isplit
    · iexact Hp
    · iexact Hpw
  · icases Hnc $$ Hc with ⟨⟩

@[rocq_alias cryptis.examples.opaque.session_cases]
theorem session_cases (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    session pw ρ rl si -∗ compromised rl si ∨ □ ¬ compromised rl si := by
  iintro ⟨-, -, (⟨#Hc, -⟩ | ⟨#Hnc, -⟩)⟩
  · ileft; iexact Hc
  · iright; iexact Hnc

@[rocq_alias cryptis.examples.opaque.session_vetted]
theorem session_vetted (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    session pw ρ rl si -∗ compromised rl si ∨ ⌜vettedServer si⌝ := by
  iintro ⟨-, -, (⟨#Hc, -⟩ | ⟨-, -, %hv⟩)⟩
  · ileft; iexact Hc
  · iright; ipureintro; exact hv

@[rocq_alias cryptis.examples.opaque.secret_session]
theorem secret_session (pw : Term) (ρ : SessInfo → IProp GF) (rl : Role) (si : SessInfo) :
    secret pw -∗
    (match rl with | .init => fileSecret pw | .resp => True) -∗
    session pw ρ rl si -∗
    ◇ □ ¬ compromised rl si := by
  iintro Hsec Hfile ⟨-, -, (⟨-, -, (#Hpw | ⟨%hrl, #Himp⟩)⟩ | ⟨#Hnc, -⟩)⟩
  · imod secret_not_isPublic $$ Hsec Hpw with ⟨⟩
  · subst hrl
    icases fileSecret_impersonable $$ Hfile Himp with ⟨⟩
  · imodintro
    iexact Hnc

/-- The long-term keys registered with `pw`: the client's is as secret as `pw`, and the server's
is as secret as the file. -/
@[rocq_alias cryptis.examples.opaque.opaque_keys]
abbrev opaqueKeys (pw : Term) (p_u p_s : Nonce) : IProp GF :=
  iprop(hmqvKey p_u ∗ hmqvKey p_s ∗
    □ (isPublic (p_u : Term) ↔ ▷ □ isPublic pw) ∗
    □ (isPublic (p_s : Term) ↔ ▷ □ stolen pw))

/-- The envelope predicate pins the password through the symmetric key. -/
@[rocq_alias cryptis.examples.opaque.envelope_pred]
abbrev envelopePred (sk : Key .senc) (t : Term) : IProp GF :=
  iprop(∃ (pw β : Term) (p_u p_s : Nonce),
    ⌜sk = ⟨hashResult "H" (Spec.ofList [pw, β])⟩⌝ ∗
    ⌜t = Spec.ofList [(p_u : Term), g.exp p_u, g.exp p_s]⌝ ∗
    opaqueKeys pw p_u p_s)

end CryptisOnly

section Opaque

variable [CryptisGS GF] [OpaqueGS GF]

/-! ### Usages and escrow -/

/-- The hash predicate for the session key: released sessions publish their key through it. -/
@[rocq_alias cryptis.examples.opaque.SK_pred]
abbrev SKPred (ρ : SessInfo → IProp GF) (t : Term) : IProp GF :=
  iprop(∃ si, ⌜t = Spec.ofList [si.K, si.ssid]⌝ ∗ ⌜serverSession si⌝ ∗ □ ρ si)

/-- Token to register OPAQUE's single usage. -/
@[rocq_alias cryptis.examples.opaque.opaque_token]
abbrev opaqueToken : IProp GF :=
  iprop(gmetaToken (OpaqueGS.name GF) ↑(opN.@"res") ∗ hashPredToken ↑(opN.@"SK"))

/-- OPAQUE's usage: `φ si rl` is what `rl` receives from its peer in `si`, and `ρ si` releases
the session key of `si`. -/
@[rocq_alias cryptis.examples.opaque.opaque_pred]
abbrev opaquePred (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF) : IProp GF :=
  iprop(nown (OpaqueGS.name GF) (opN.@"res")
      (savedPred .discard fun p : SessInfo × Role => φ p.1 p.2) ∗
    hashPred (opN.@"SK") (SKPred ρ))

@[rocq_alias cryptis.examples.opaque.opaque_pred_set]
theorem opaquePred_set (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF) :
    opaqueToken ==∗ opaquePred φ ρ := by
  unfold opaqueToken opaquePred
  iintro ⟨Htok, Hsk⟩
  imod hashPred_set (opN.@"SK") (SKPred ρ) CoPset.subseteq_refl $$ Hsk with ⟨#Hsk', -⟩
  imod nown_alloc (N := opN.@"res")
    (savedPred .discard fun p : SessInfo × Role => φ p.1 p.2)
    CoPset.subseteq_refl (savedPred_valid.mpr DFrac.valid_discard)
    $$ Htok with ⟨Hres, -⟩
  imodintro
  isplitl [Hres]
  · iexact Hres
  · iexact Hsk'

/-- The resource a party escrows for its peer, redeemable once with the `ready` slice of the
token on the peer's share. -/
@[rocq_alias cryptis.examples.opaque.opaque_ready]
abbrev opaqueReady (si : SessInfo) (rl : Role) : IProp GF :=
  iprop(∀ (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF), opaquePred φ ρ →
    termToken (shareOf rl si) ↑(opN.@"ready") ={⊤}=∗ ▷ φ si rl)

@[rocq_alias cryptis.examples.opaque.opaque_ready_alloc]
theorem opaqueReady_alloc {si : SessInfo} {rl : Role}
    {φ : SessInfo → Role → IProp GF} {ρ : SessInfo → IProp GF} :
    opaquePred φ ρ -∗ φ si rl ={⊤}=∗ □ opaqueReady si rl := by
  iintro ⟨#Hφ, -⟩ H
  imod escrow_intro nroot ⊤ (termToken (shareOf rl si) ↑(opN.@"ready")) (φ si rl) $$ [H] []
    with #Hesc
  · inext; iexact H
  · iapply termToken_switch
  imodintro
  unfold opaqueReady
  iintro !> %φ' %ρ' ⟨#Hφ', -⟩ Htok
  ihave #Hv := nown_valid_2 $$ Hφ Hφ'
  icases savedPred_op_validI.mp $$ Hv with ⟨-, #Heq⟩
  imod escrow_elim CoPset.subseteq_top _ _ $$ Hesc Htok with H
  imodintro
  ispecialize Heq $$ %(si, rl)
  inext
  irewrite [← Heq]
  · exact OFE.id_ne
  iexact H

/-! ### OPRF evaluation log -/

/-- Authoritative log of bases evaluated by the server under `pw`'s OPRF key. -/
@[rocq_alias cryptis.examples.opaque.oprf_log]
abbrev oprfLog (pw : Term) (B : OprfTermSet) : IProp GF :=
  iprop(termOwn (F := OprfLogF) pw (opN.@"log") (● (.valid B : LeibnizSet OprfTermSet)) ∗
    [∗set] b ∈ B, minted b)

/-- Witness that the server evaluated `pw`'s OPRF key at base `b`. -/
@[rocq_alias cryptis.examples.opaque.oprf_queried]
def oprfQueried (pw b : Term) : IProp GF :=
  termOwn (F := OprfLogF) pw (opN.@"log") (◯ (.valid {b} : LeibnizSet OprfTermSet))

instance oprfQueried_persistent (pw b : Term) :
    Persistent (oprfQueried (GF := GF) pw b) := by
  unfold oprfQueried; infer_instance

/-- Exponentiation predicate for the server's OPRF key. -/
@[rocq_alias cryptis.examples.opaque.oprf_pred]
abbrev oprfPred (pw t : Term) : IProp GF :=
  iprop(∃ b, oprfQueried pw b ∗ ⌜t.bases = {b}⌝)

@[rocq_alias cryptis.examples.opaque.oprf_log_alloc]
theorem oprfLog_alloc (pw : Term) :
    termToken (GF := GF) pw ↑(opN.@"log") ==∗ oprfLog pw ∅ := by
  iintro Htok
  imod termOwn_alloc (F := OprfLogF) (N := opN.@"log")
    (● (.valid ∅ : LeibnizSet OprfTermSet)) CoPset.subseteq_refl
    (Auth.auth_valid.mpr trivial) $$ Htok with ⟨Hown, -⟩
  imodintro
  unfold oprfLog
  isplitl [Hown]
  · iexact Hown
  · iapply bigSepS_forall.mpr
    iintro %b %hb
    simp at hb

@[rocq_alias cryptis.examples.opaque.oprf_log_queried]
theorem oprfLog_queried (pw : Term) (B : OprfTermSet) (b : Term) :
    oprfLog (GF := GF) pw B -∗ oprfQueried pw b -∗ ⌜b ∈ B⌝ := by
  unfold oprfLog oprfQueried
  iintro ⟨Hauth, -⟩ Hfrag
  ihave #Hv := termOwn_valid_2 $$ Hauth Hfrag
  icases Hv with %hv
  ipureintro
  exact (LeibnizSet.included_iff_subset _ _).mp (Auth.auth_both_valid_discrete.mp hv).1 b
    (by simp)

@[rocq_alias cryptis.examples.opaque.oprf_log_query]
theorem oprfLog_query (pw : Term) (B B' : OprfTermSet) :
    ([∗set] b ∈ B', minted b) -∗
    oprfLog (GF := GF) pw B ==∗
    oprfLog pw (B' ∪ B) ∗ [∗set] b ∈ B', oprfQueried pw b := by
  unfold oprfLog
  iintro #Hm' ⟨Hauth, #Hm⟩
  have hloc := LocalUpdate.op_discrete (.valid B : LeibnizSet OprfTermSet) (.valid ∅) (.valid B')
    fun _ => trivial
  rw [LeibnizSet.op_union, LeibnizSet.op_union, LawfulSet.union_empty_right] at hloc
  have hup := Auth.auth_update_alloc hloc
  imod termOwn_update (F := OprfLogF) hup $$ Hauth with Hauth
  icases termOwn_op.mp $$ Hauth with ⟨Hauth, #Hfrag⟩
  imodintro
  isplitl [Hauth]
  · isplitl [Hauth]
    · iexact Hauth
    · iapply bigSepS_forall.mpr
      iintro %b %hb
      rcases LawfulSet.mem_union.mp hb with hb' | hb
      · iapply bigSepS_forall.mp $$ Hm' %b %hb'
      · iapply bigSepS_forall.mp $$ Hm %b %hb
  · iapply bigSepS_forall.mpr
    iintro %b %hb
    unfold oprfQueried
    iapply termOwn_mono _ $$ Hfrag
    apply Auth.frag_inc_of_inc
    exact (LeibnizSet.included_iff_subset _ _).mpr fun x hx => by
      simp only [LawfulSet.mem_singleton] at hx
      exact hx ▸ hb

/-- Before the file is stolen, the attacker knows the OPRF at a point only if the server evaluated
it at that point. -/
@[rocq_alias cryptis.examples.opaque.public_oprf]
theorem isPublic_oprf (pw : Term) (k_s : Nonce) (t : Term) (ht : t.isDh = false) :
    □ (isPublic (k_s : Term) ↔ ▷ □ stolen pw) -∗
    □ (∀ t', expPred (k_s : Term) t' ↔ ▷ □ oprfPred pw t') -∗
    isPublic (GF := GF) (t.exp k_s) -∗
    ▷ (stolen pw ∨ oprfQueried pw t) := by
  iintro #Hsk #Hek #Hp
  icases (isPublic_exp_iff ht rfl).mp $$ Hp with ⟨-, -, (Hp' | He'), -⟩
  · icases Hsk with ⟨#Hsk₁, -⟩
    ihave #Hs := Hsk₁ $$ Hp'
    inext
    ileft
    iexact Hs
  · icases Hek $$ %(t.exp k_s) with ⟨#Hek₁, -⟩
    ihave #Hq := Hek₁ $$ He'
    inext
    icases Hq with ⟨%b, #Hq, %he⟩
    iright
    have heb : (t.exp k_s).bases = {t} := bases_exp_atom ht
    rw [heb] at he
    have hbt : b = t := Finset.singleton_injective he.symm
    subst hbt
    iexact Hq

/-! ### Protocol predicates and context -/

/-- The client's authenticator vouches for its ephemeral and escrows the server's resources. -/
@[rocq_alias cryptis.examples.opaque.A_u_pred]
abbrev AuPred (t : Term) : IProp GF :=
  iprop(∃ (si : SessInfo) (x_u : Nonce),
    ⌜t = Spec.ofList [si.K, si.ssid]⌝ ∗
    ⌜serverSession si⌝ ∗
    ⌜si.cshare = g.exp x_u⌝ ∗
    hmqvEphemeral x_u ∗
    opaqueReady si .resp)

/-- The server's authenticator vouches for its ephemeral and escrows the client's resources. -/
@[rocq_alias cryptis.examples.opaque.A_s_pred]
abbrev AsPred (t : Term) : IProp GF :=
  iprop(∃ (uid α X_u : Term) (p_u p_s x_s : Nonce),
    ⌜t = Spec.ofList [(serverSI uid α X_u (g.exp p_u) p_s x_s).K,
      (serverSI uid α X_u (g.exp p_u) p_s x_s).ssid]⌝ ∗
    hmqvEphemeral x_s ∗
    isPublic (serverSI uid α X_u (g.exp p_u) p_s x_s).ckey ∗
    isPublic (serverSI uid α X_u (g.exp p_u) p_s x_s).skey ∗
    opaqueReady (serverSI uid α X_u (g.exp p_u) p_s x_s) .init)

/-- The persistent OPAQUE context registering all protocol hash and encryption predicates. -/
@[rocq_alias cryptis.examples.opaque.opaque_ctx]
abbrev opaqueCtx : IProp GF :=
  iprop(hashPred (opN.@"H") HPred ∗
    hashPred (opN.@"A_s") AsPred ∗
    hashPred (opN.@"A_u") AuPred ∗
    keyPred .senc (opN.@"AuthEnc") envelopePred)

@[rocq_alias cryptis.examples.opaque.opaque_alloc]
theorem opaque_alloc {E : CoPset} (hE : ↑opN ⊆ E) :
    hashPredToken (GF := GF) E -∗
    sealPredToken .senc E ==∗
    opaqueCtx ∗
    hashPredToken ↑(opN.@"SK") ∗
    hashPredToken (E \ ↑opN) ∗
    sealPredToken .senc (E \ ↑opN) := by
  iintro Hh Hs
  icases (hashPredToken_difference hE).mp $$ Hh with ⟨Hh, HhRest⟩
  imod hashPred_set (opN.@"H") HPred (by solve_ndisj) $$ Hh with ⟨#HH, Hh⟩
  imod hashPred_set (opN.@"A_s") AsPred (by solve_ndisj) $$ Hh with ⟨#HAs, Hh⟩
  imod hashPred_set (opN.@"A_u") AuPred (by solve_ndisj) $$ Hh with ⟨#HAu, Hh⟩
  have hEnc : ↑(opN.@"AuthEnc") ⊆ E :=
    CoPset.subseteq_trans (nclose_subseteq' "AuthEnc" CoPset.subseteq_refl) hE
  imod keyPred_set (F := .senc) (opN.@"AuthEnc") envelopePred hEnc $$ Hs with ⟨#HEnv, Hs⟩
  imodintro
  isplitl []
  · unfold opaqueCtx
    iframe HH HAs HAu HEnv
  isplitl [Hh]
  · iapply hashPredToken_drop _ $$ Hh
    solve_ndisj
  isplitl [HhRest]
  · iexact HhRest
  · iapply sealPredToken_drop _ $$ Hs
    intro x hx
    have ⟨hxE, hxN⟩ := LawfulSet.mem_diff.mp hx
    exact LawfulSet.mem_diff.mpr ⟨hxE, fun h => hxN (nclose_subseteq' "AuthEnc" CoPset.subseteq_refl x h)⟩

/-- Both roles conclude the same way once they know the peer's share is an honest ephemeral: only
release can publish the key. -/
@[rocq_alias cryptis.examples.opaque.honest_session]
theorem honest_session (uid α : Term) (p_u p_s x_u x_s : Nonce)
    (φ : SessInfo → Role → IProp GF) (ρ : SessInfo → IProp GF) :
    let si := serverSI uid α (g.exp x_u) (g.exp p_u) p_s x_s
    opaquePred φ ρ -∗
    hashPred (opN.@"H") HPred -∗
    isPublic uid -∗
    isPublic α -∗
    hmqvKey p_u -∗
    hmqvKey p_s -∗
    hmqvEphemeral x_u -∗
    hmqvEphemeral x_s -∗
    minted si.key -∗
    □ (isPublic si.key ↔ ▷ □ ρ si) := by
  intro si
  iintro ⟨-, #HpredSK⟩ #HpredH #Hpuid #Hpα #HkeyPu #HkeyPs ⟨#HkeyXu, #HsXu⟩ ⟨#HkeyXs, #HsXs⟩ #HmSK
  have hss : serverSession si := ⟨uid, α, g.exp x_u, p_u, p_s, x_s, rfl⟩
  have hvs : vettedServer si := ⟨uid, α, x_u, p_u, p_s, x_s, rfl⟩
  iintro !>
  isplit
  · iintro #HpSK
    icases isPublic_hash_elim $$ HpredSK HpSK with (#Hpt | ⟨-, #Hrel⟩)
    · irevert Hpt
      simp only [isPublic_ofList_cons_cons, isPublic_ofList_singleton]
      iintro ⟨#HpK, -⟩
      icases isPublic_hash_elim $$ HpredH HpK with (#Hpt' | ⟨-, #Hcontra⟩)
      · irevert Hpt'
        simp only [isPublic_ofList_singleton]
        iintro #Hpt'
        ihave #Hcase : isPublic (p_s : Term) ∗ isPublic (x_s : Term) ∨
            isPublic (p_u : Term) ∗ isPublic (x_u : Term) $$ []
        · iapply isPublic_hmqvK_honest opN g "e" "d" p_s x_s p_u x_u isDh_g d_ne_e.symm
            $$ HkeyPs HkeyXs HkeyPu HkeyXu Hpt'
        icases Hcase with (⟨-, #Hp⟩ | ⟨-, #Hp⟩)
        · icases HsXs with ⟨#HsXs₁, -⟩
          ihave #Hf := HsXs₁ $$ Hp
          inext
          icases Hf with #⟨⟩
        · icases HsXu with ⟨#HsXu₁, -⟩
          ihave #Hf := HsXu₁ $$ Hp
          inext
          icases Hf with #⟨⟩
      · inext
        icases HPred_single $$ Hcontra with ⟨⟩
    · inext
      icases Hrel with ⟨%si', %he, %hss', #Hrel'⟩
      have hek : si'.key = si.key := by simp only [SessInfo.key, he]
      rw [← serverSession_key_inj hss' hvs hek]
      iexact Hrel'
  · iintro #Hrel
    iapply isPublic_hash_intro $$ HpredSK [] []
    · iapply (minted_hashResult "SK" _).mp $$ HmSK
    · inext
      iintro !>
      iexists si
      isplit; · ipureintro; rfl
      isplit; · ipureintro; exact hss
      iexact Hrel

end Opaque

@[rocq_alias cryptis.examples.opaque.opaqueGS_alloc]
theorem opaqueGS_alloc [CryptisGS GF] [Hpre : OpaqueGpreS GF] {E : CoPset} (hE : ↑opN ⊆ E) :
    hashPredToken (GF := GF) E -∗
    sealPredToken .senc E ={⊤}=∗
    ∃ _ : OpaqueGS GF,
      opaqueCtx ∗ opaqueToken ∗
      hashPredToken (E \ ↑opN) ∗
      sealPredToken .senc (E \ ↑opN) := by
  iintro Hh Hs
  imod gmetaToken_alloc (GF := GF) with ⟨%γ, Hown⟩
  let inst : OpaqueGS GF := { toOpaqueGpreS := Hpre, name := γ }
  imod opaque_alloc (GF := GF) hE $$ Hh Hs with ⟨#Hctx, Hsk, HhRest, HsRest⟩
  imodintro
  iexists inst
  isplitl []
  · iexact Hctx
  isplitl [Hown Hsk]
  · unfold opaqueToken
    isplitl [Hown]
    · iapply gmetaToken_drop _ $$ Hown
      exact CoPset.subseteq_top
    · iexact Hsk
  isplitl [HhRest]
  · iexact HhRest
  · iexact HsRest

end

end CryptisExamples.OPAQUE
