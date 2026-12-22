module

public import Cryptis
public import Cryptis.Lib.DH
public import CryptisExamples.TLS13.Impl
public import CryptisExamples.TLS13.Proofs.Base
public import CryptisExamples.TLS13.Proofs.Meth
public import CryptisExamples.TLS13.Proofs.CShare
public import CryptisExamples.TLS13.Proofs.SShare
public import CryptisExamples.TLS13.Proofs.CParams
public import CryptisExamples.TLS13.Proofs.SParams

/-! TLS 1.3 handshake — the top-level protocol.

The `tlsClient` and `tlsServer` programs, the protocol invariant `tlsCtx`
(bundling every component context) and its allocation, and the two WP
specifications `wp_tlsClient` and `wp_tlsServer`. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.BI Iris.HeapLang Iris.ProofMode Iris.Std

section Protocol
variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] [CryptisGS GF]
local bi (IProp GF)

variable (N : Namespace)

/-- Session-agreement payload predicate (placeholder). -/
@[rocq_alias cryptis.examples.tls13.P]
abbrev sessionPayload (_rl : Role) (_t1 _t2 : Term) (_x : Meth × Key .senc × Term) : IProp GF :=
  iprop(True)

@[rocq_alias cryptis.examples.tls13.tls_client]
def tlsClient : Val := hl_val%
  λ c kex other,
    let kex := &CShare.I.new kex;
    let cp := &HL.termOfList [kex, other];
    let ch := &(CParams.I.hello N) cp;
    &HL.send c ch;
    let sh := &HL.recv c;
    bind: res := &(SParams.I.check N) cp sh in
    let pkey := fst(res);
    let kex := snd(res);
    let session_key := &SShare.I.sessionKeyOf' kex;
    let ack := &HL.senc session_key &(encode (Term.ofNamespace (N.@"ack"))) sh;
    &HL.send c ack;
    some((pkey, (&SShare.I.cnonce kex, (&SShare.I.snonce kex, session_key))))

@[rocq_alias cryptis.examples.tls13.ack_pred]
noncomputable abbrev ackPred (_k : Key .senc) (t : Term) : IProp GF :=
  iprop(∀ sp : SParams, ⌜t = SParams.hello N sp⌝ →
    tlsReady N sessionPayload .init (SShare.cnonce sp.share) (SShare.snonce sp.share)
      (SShare.methOf sp.share, SShare.sessionKeyOf sp.share, sp.other) ∧
    ∃ ke : SShare, ⌜SShare.encode' N ke = SShare.encode N sp.share⌝ ∧
      cshareWf (SShare.cshareOf ke))

@[rocq_alias cryptis.examples.tls13.tls_ctx]
noncomputable abbrev tlsCtx : IProp GF :=
  iprop(Keys.ctx N ∧
        cparamsCtx N ∧
        sparamsCtx N sessionPayload ∧
        keyPred .senc (N.@"ack") (ackPred N))

@[rocq_alias cryptis.examples.tls13.tls_ctx_alloc]
theorem tlsCtx_alloc {E1 E2 E3 E' : CoPset}
    (h1 : (↑N : CoPset) ⊆ E1) (h2 : (↑N : CoPset) ⊆ E2) (h3 : (↑N : CoPset) ⊆ E3) :
    sealPredToken .senc E1 -∗
    sealPredToken .sign E2 -∗
    hashPredToken E3 ={E'}=∗
    tlsCtx N ∗
    sealPredToken .senc (E1 \ ↑N) ∗
    sealPredToken .sign (E2 \ ↑N) ∗
    hashPredToken (E3 \ ↑N) := by
  have hsub_psk : (↑(N.@"psk") : CoPset) ⊆ E3 := nclose_subseteq' "psk" h3
  have hsub_binder : (↑(N.@"binder") : CoPset) ⊆ E3 \ ↑(N.@"psk") :=
    nclose_subset_diff (nclose_subseteq' "binder" h3) (by solve_ndisj)
  have hsub_sh : (↑(N.@"server_hello") : CoPset) ⊆ E1 := nclose_subseteq' "server_hello" h1
  have hsub_sig : (↑(N.@"server_hello_sig") : CoPset) ⊆ E2 := nclose_subseteq' "server_hello_sig" h2
  have hsub_ack : (↑(N.@"ack") : CoPset) ⊆ E1 \ ↑(N.@"server_hello") :=
    nclose_subset_diff (nclose_subseteq' "ack" h1) (by solve_ndisj)
  iintro Hsenc Hsign Hhash
  imod Keys.ctx_alloc N hsub_psk $$ Hhash with ⟨#Hkctx, Hhash⟩
  imod cparamsCtx_alloc N hsub_binder $$ Hkctx Hhash with ⟨#Hcctx, Hhash⟩
  imod sparamsCtx_alloc N sessionPayload hsub_sh hsub_sig $$ Hkctx Hsenc Hsign
    with ⟨#Hsctx, Hsenc, Hsign⟩
  imod keyPred_set .senc (N.@"ack") (ackPred N) hsub_ack $$ Hsenc with ⟨#Hack, Hsenc⟩
  imodintro
  isplitr [Hsenc Hsign Hhash]
  · isplit; · iexact Hkctx
    isplit; · iexact Hcctx
    isplit; · iexact Hsctx
    iexact Hack
  isplitl [Hsenc]
  · iapply sealPredToken_drop _ $$ Hsenc
    intro x hx
    have ⟨hxE, hxN⟩ := LawfulSet.mem_diff.mp hx
    exact LawfulSet.mem_diff.mpr
      ⟨LawfulSet.mem_diff.mpr ⟨hxE, fun h => hxN (nclose_subseteq' "server_hello" CoPset.subseteq_refl x h)⟩,
       fun h => hxN (nclose_subseteq' "ack" CoPset.subseteq_refl x h)⟩
  isplitl [Hsign]
  · iapply sealPredToken_drop _ $$ Hsign
    intro x hx
    have ⟨hxE, hxN⟩ := LawfulSet.mem_diff.mp hx
    exact LawfulSet.mem_diff.mpr
      ⟨hxE, fun h => hxN (nclose_subseteq' "server_hello_sig" CoPset.subseteq_refl x h)⟩
  iapply hashPredToken_drop _ $$ Hhash
  intro x hx
  have ⟨hxE, hxN⟩ := LawfulSet.mem_diff.mp hx
  exact LawfulSet.mem_diff.mpr
    ⟨LawfulSet.mem_diff.mpr ⟨hxE, fun h => hxN (nclose_subseteq' "psk" CoPset.subseteq_refl x h)⟩,
     fun h => hxN (nclose_subseteq' "binder" CoPset.subseteq_refl x h)⟩

@[rocq_alias cryptis.examples.tls13.wp_tls_client]
theorem wp_tlsClient (c : Val) (ke : Meth) (other : Term) (Φ : Val → IProp GF) :
    channel c -∗
    cryptisCtx -∗
    tlsCtx N -∗
    methWf ke -∗
    isPublic other -∗
    (∀ res : Option (Term × Term × Term × Key .senc),
      (match res with
       | some (pkey, cn, sn, sk) =>
         iprop(∃ sk' : Key .sign,
           ⌜pkey = Spec.pkey sk'⌝ ∧
           minted (sk' : Term) ∧
           isPublic cn ∧
           isPublic sn ∧
           minted (sk : Term) ∧
           tlsReady N sessionPayload .init cn sn (ke, sk, other) ∧
           ▷ (isPublic (sk : Term) ∧ isPublic (Meth.pskOf ke) ∨
              tlsReady N sessionPayload .resp cn sn (ke, sk, other) ∧
              □ (isPublic (sk : Term) -∗
                ◇ (if Meth.hasDh ke then iprop(False) else isPublic (Meth.pskOf ke)))))
       | none => iprop(True)) -∗
      Φ (encode res)) -∗
    WP hl(&(tlsClient N) &c &(encode (Meth.termOf ke)) &(encode other)) {{ Φ }} := by
  iintro #Hch #Hctx ⟨#Hkctx, #Hcctx, #Hsctx, #HackP⟩ #Hke #Hother Hpost
  unfold tlsClient
  wp_pures
  wp_apply wp_cshare_new $$ Hctx Hke
  iintro %ke' %he #Hpke' Htok
  wp_pures
  icases (termToken_difference (E1 := ↑(N.@"binder")) (E2 := ⊤) (by solve_ndisj)).mp $$ Htok
    with ⟨Hbinder, Htok⟩
  let cp : CParams := ⟨ke', other⟩
  imod cparamsWf_set N cp $$ Hpke' Hbinder Hother with #Hwfcp
  wp_list; wp_term_of_list; wp_pures
  have hcp_term : Spec.ofList [ke'.termOf, other] = cp.termOf := rfl
  rw [hcp_term]
  wp_apply wp_cparams_hello (cp := cp)
  wp_pures
  wp_apply HL.wp_send_of_isPublic $$ Hch []
  · iapply cparams_public_hello $$ Hcctx Hwfcp
  wp_pures
  wp_apply HL.wp_recv $$ Hch
  iintro %sh #Hpsh
  wp_pures
  wp_apply wp_sparams_check (cp := cp)
  cases hchk : SParams.check N cp sh with
  | none =>
    simp only [Option.map_eq_map, Option.map_none, encode_none]
    wp_expr_simp; wp_pures; imodintro
    iapply Hpost $$ %none []
    ipureintro; trivial
  | some res =>
    rcases res with ⟨pkey, ke''⟩
    simp only [Option.map_eq_map, Option.map_some, encode_some, encode_pair]
    wp_expr_simp; wp_pures
    icases sparams_public_checkE N sessionPayload hchk $$ Hsctx Hpsh with
      ⟨%k, %hek, %heshare, #Hmk, #Hpcn, #Hpsn, #Hmsk, %hehello, Hrest⟩
    subst hek
    have hke' : ke' = SShare.cshareOf ke'' := heshare
    subst hke'
    imod tlsReady_alloc N sessionPayload .init (SShare.cnonce ke'') (SShare.snonce ke'')
      (SShare.methOf ke'', SShare.sessionKeyOf' ke'', other) ⊤ $$ [] with #Hready
    · ipureintro; trivial
    wp_apply wp_sshare_sessionKeyOf'
    wp_pures
    simp only [Key.encode_eq]
    wp_apply HL.wp_senc'
    wp_pures
    have hke_meth : ke = SShare.methOf ke'' := he
    icases Hrest with (⟨#HfailVsk, #HfailPsk⟩ | #Hsucc)
    · imod sshare_public_sessionKeyOf' ke'' $$ HfailPsk with #Hfail
      wp_apply HL.wp_send_of_isPublic $$ Hch []
      · simp only [Spec.enc]
        iapply isPublic_senc_intro (SShare.sessionKeyOf' ke'') (N.@"ack") (ackPred N) sh $$
          HackP Hmsk [] [] []
        · iapply isPublic_minted $$ Hpsh
        · iintro !> %sp %hesp
          have ⟨hcn, hsn, hsk, _, henc, hmeth, hoth⟩ := hehello sp hesp
          isplit
          · rw [hcn, hsn, hsk, ← hmeth, hoth]; iexact Hready
          · iexists ke''; isplit; · ipureintro; exact henc
            iexact Hpke'
        · iintro !> _; iexact Hpsh
      wp_pures
      wp_apply wp_sshare_snonce
      wp_pures
      wp_apply wp_sshare_cnonce
      wp_pures; imodintro
      ispecialize Hpost $$ %(some (Spec.pkey k, SShare.cnonce ke'', SShare.snonce ke'', SShare.sessionKeyOf' ke''))
      irevert Hpost; simp only [encode_some, encode_pair, Key.encode_eq]; iintro Hpost
      iapply Hpost $$ []
      iexists k
      isplit; · ipureintro; rfl
      isplit; · iexact Hmk
      isplit; · iexact Hpcn
      isplit; · iexact Hpsn
      isplit; · iexact Hmsk
      isplit; · rw [hke_meth]; iexact Hready
      inext; ileft
      isplit; · iexact HfailPsk
      have hpsk_eq : Meth.pskOf ke = SShare.pskOf ke'' := by rw [hke_meth]; rfl
      rw [hpsk_eq]; iexact Hfail
    · wp_apply HL.wp_send_of_isPublic $$ Hch []
      · simp only [Spec.enc]
        iapply isPublic_senc_intro (SShare.sessionKeyOf' ke'') (N.@"ack") (ackPred N) sh $$
          HackP Hmsk [] [] []
        · iapply isPublic_minted $$ Hpsh
        · iintro !> %sp %hesp
          have ⟨hcn, hsn, hsk, _, henc, hmeth, hoth⟩ := hehello sp hesp
          isplit
          · rw [hcn, hsn, hsk, ← hmeth, hoth]; iexact Hready
          · iexists ke''; isplit; · ipureintro; exact henc
            iexact Hpke'
        · iintro !> _; iexact Hpsh
      icases Hsucc with ⟨%sp, %hsp, #Hwfsp, #HrespReady⟩
      have ⟨hcn, hsn, hsk, _, henc, hmeth, hoth⟩ := hehello sp hsp
      wp_pures
      wp_apply wp_sshare_snonce
      wp_pures
      wp_apply wp_sshare_cnonce
      wp_pures; imodintro
      ispecialize Hpost $$ %(some (Spec.pkey k, SShare.cnonce ke'', SShare.snonce ke'', SShare.sessionKeyOf' ke''))
      irevert Hpost; simp only [encode_some, encode_pair, Key.encode_eq]; iintro Hpost
      iapply Hpost $$ []
      iexists k
      isplit; · ipureintro; rfl
      isplit; · iexact Hmk
      isplit; · iexact Hpcn
      isplit; · iexact Hpsn
      isplit; · iexact Hmsk
      isplit; · rw [hke_meth]; iexact Hready
      inext; iright
      isplit; · rw [hke_meth]; iexact HrespReady
      iintro !> #Hpsk
      irevert Hpsk; rw [← hsk]; iintro #Hpsk
      have hhas : Meth.hasDh ke = SShare.hasDh ke'' := by rw [hke_meth]; rfl
      have hpsk : Meth.pskOf ke = SShare.pskOf ke'' := by rw [hke_meth]; rfl
      rw [hhas, hpsk]
      iapply sshare_public_sessionKeyOf henc $$ Hpke' Hwfsp Hpsk

@[rocq_alias cryptis.examples.tls13.tls_server]
def tlsServer : Val := hl_val%
  λ c psk g verif_key other,
    let ch := &HL.recv c;
    bind: ke := &(CParams.I.check N) psk g other ch in
    let ke' := &SShare.I.new ke;
    let sp := &HL.termOfList [ke', verif_key, other];
    let sh := &(SParams.I.hello N) sp;
    &HL.send c sh;
    let session_key := &SShare.I.sessionKeyOf ke';
    let ack := &HL.recv c;
    bind: ack := &HL.sdec session_key &(encode (Term.ofNamespace (N.@"ack"))) ack in
    guard: &HL.eqTerm ack sh in
    some(ke')

@[rocq_alias cryptis.examples.tls13.wp_tls_server]
theorem wp_tlsServer (c : Val) (psk g : Term) (verifKey : Key .sign) (other : Term)
    (Φ : Val → IProp GF) (hgD : g.isDh = false) :
    channel c -∗
    cryptisCtx -∗
    tlsCtx N -∗
    minted psk -∗
    isPublic g -∗
    minted (verifKey : Term) -∗
    isPublic other -∗
    (∀ ke : Option SShare,
      (match ke with
       | some ke =>
         iprop(isPublic (SShare.cnonce ke) ∧
               isPublic (SShare.snonce ke) ∧
               minted (SShare.sessionKeyOf ke : Term) ∧
               tlsReady N sessionPayload .resp (SShare.cnonce ke) (SShare.snonce ke)
                 (SShare.methOf ke, SShare.sessionKeyOf ke, other) ∧
               ▷ (isPublic (SShare.pskOf ke) ∨
                  tlsReady N sessionPayload .init (SShare.cnonce ke) (SShare.snonce ke)
                    (SShare.methOf ke, SShare.sessionKeyOf ke, other) ∧
                  □ (isPublic (SShare.sessionKeyOf ke : Term) -∗
                    ◇ (if SShare.hasDh ke then iprop(False) else isPublic (SShare.pskOf ke)))))
       | none => iprop(True)) -∗
      Φ (encode (SShare.termOf <$> ke))) -∗
    WP hl(&(tlsServer N) &c &(encode psk) &(encode g) &(encode verifKey) &(encode other)) {{ Φ }} := by
  iintro #Hch #Hctx ⟨#Hkctx, #Hcctx, #Hsctx, #HackP⟩ #Hpsk #Hg #Hvk #Hother Hpost
  unfold tlsServer
  wp_pures
  wp_apply HL.wp_recv $$ Hch
  iintro %ch #Hpch
  wp_pures
  wp_apply wp_cparams_check
  cases hchk : CParams.check N psk g other ch with
  | none =>
    simp only [Option.map_eq_map, Option.map_none, encode_none]
    wp_expr_simp; wp_pures; imodintro
    ispecialize Hpost $$ %none
    irevert Hpost; simp only [Option.map_none, encode_none]; iintro Hpost
    iapply Hpost $$ []; ipureintro; trivial
  | some ke =>
    simp only [Option.map_eq_map, Option.map_some, encode_some]
    wp_expr_simp; wp_pures
    icases cparams_public_checkE hchk $$ Hcctx Hpch with ⟨%hcompat, #Hpke, #Hpch'⟩
    wp_apply wp_sshare_new N psk g ke _ hgD hcompat $$ Hctx Hpsk Hg Hpke
    iintro %ke' %hke' #Hpke' Htok
    subst hke'
    wp_pures
    simp only [Key.encode_eq]
    wp_list; wp_term_of_list; wp_pures
    let sp : SParams := ⟨ke', verifKey, other⟩
    ihave #Hwfsp : sparamsWf sp $$ [Hpke' Hvk Hother]
    · isplit; · iexact Hpke'
      isplit; · iexact Hvk
      iexact Hother
    have hsp_term : Spec.ofList [ke'.termOf, ↑verifKey, other] = sp.termOf := rfl
    rw [hsp_term]
    wp_apply wp_sparams_hello (sp := sp)
    imod sparams_public_hello N sessionPayload (E := ⊤) sp $$ Hsctx Hwfsp [] with ⟨#Hphello, #Hsess⟩
    · ipureintro; trivial
    wp_pures
    wp_apply HL.wp_send_of_isPublic $$ Hch Hphello
    wp_pures
    wp_apply wp_sshare_sessionKeyOf
    wp_pures
    wp_apply HL.wp_recv $$ Hch
    iintro %ack #Hpack
    wp_pures
    wp_sdec ack' with hack
    · subst hack; wp_pures
      wp_eq_term heq
      · subst heq; wp_pures; imodintro
        ispecialize Hpost $$ %(some ke')
        irevert Hpost; simp only [Option.map_some, encode_some]; iintro Hpost
        iapply Hpost $$ []
        isplit
        · rw [← SShare.cnonce_encode N]
          iapply sshare_public_cnonce
          iapply sshare_public_encode $$ Hkctx Hpke'
        isplit
        · rw [← SShare.snonce_encode N]
          iapply sshare_public_snonce
          iapply sshare_public_encode $$ Hkctx Hpke'
        isplit
        · iapply sshare_minted_sessionKeyOf $$ Hpke'
        isplit; · iexact Hsess
        icases isPublic_senc_elim (SShare.sessionKeyOf ke') (N.@"ack") (ackPred N)
          (SParams.hello N sp) $$ Hpack HackP with ⟨-, (#Hfail | #Hsucc), -⟩
        · ihave #HfailPsk := sshare_public_sessionKeyOfW ke' $$ Hpke' Hfail
          irevert HfailPsk; unfold BIBase.except0; iintro (#Hfalse | #HpskPub)
          · inext; icases Hfalse with ⟨⟩
          · inext; ileft; iexact HpskPub
        · inext; iright
          icases Hsucc $$ %sp %rfl with ⟨#Hsess', %ke0, %henc, #Hwf0⟩
          isplit; · iexact Hsess'
          iintro !> #HskPub
          have ⟨_, _, _, hhas, hpsk, _⟩ := SShare.encode_eq henc
          rw [← hhas, ← hpsk]
          iapply sshare_public_sessionKeyOf henc $$ Hwf0 Hpke' HskPub
      · wp_pures; imodintro
        ispecialize Hpost $$ %none
        irevert Hpost; simp only [Option.map_none, encode_none]; iintro Hpost
        iapply Hpost $$ []; ipureintro; trivial
    · wp_pures; imodintro
      ispecialize Hpost $$ %none
      irevert Hpost; simp only [Option.map_none, encode_none]; iintro Hpost
      iapply Hpost $$ []; ipureintro; trivial

end Protocol

end CryptisExamples.TLS13
