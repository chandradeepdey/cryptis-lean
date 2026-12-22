module

public import Cryptis
public import Cryptis.Lib.DH
public import Cryptis.Lib.ListMatch

/-! TLS 1.3 handshake — executable layer.

Pure term models and HeapLang implementations (`I`) of every protocol component (`Meth`,
`CShare`, `SShare`, `CParams`, `SParams`).

The key exchange is carried out using one of the following methods:
- `Meth.psk psk`: exchange of public client and server nonces authenticated with a common
  secret pre-shared key `psk`.
- `Meth.dh g`: Diffie–Hellman key exchange using `g` as the base group element.
- `Meth.pskDh psk g`: a combination of the previous two methods. -/

@[expose] public section

namespace CryptisExamples.TLS13

open Cryptis Iris Iris.HeapLang

/-! ## Key-exchange methods -/

/-- Key-exchange method. -/
@[rocq_alias cryptis.examples.tls13.Meth.t]
inductive Meth where
  | psk (psk : Term)
  | dh (g : Term)
  | pskDh (psk g : Term)
  deriving DecidableEq

namespace Meth

/-- Hash pre-shared keys so the method can be sent over the network. -/
@[rocq_alias cryptis.examples.tls13.Meth.encode]
def encode (N : Namespace) : Meth → Meth
  | .psk k => .psk (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k))
  | .dh g => .dh g
  | .pskDh k g => .pskDh (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) g

@[rocq_alias cryptis.examples.tls13.Meth.term_of]
def termOf : Meth → Term
  | .psk k => Spec.tag (Term.ofNamespace (nroot.@"psk")) k
  | .dh g => Spec.tag (Term.ofNamespace (nroot.@"dh")) g
  | .pskDh k g => Spec.tag (Term.ofNamespace (nroot.@"pskdh")) (Spec.ofList [k, g])

@[rocq_alias cryptis.examples.tls13.Meth.of_term]
def ofTerm (ke : Term) : Option Meth :=
  match Spec.untag (Term.ofNamespace (nroot.@"psk")) ke with
  | some args => some (.psk args)
  | none =>
  match Spec.untag (Term.ofNamespace (nroot.@"dh")) ke with
  | some args => some (.dh args)
  | none =>
  match Spec.untag (Term.ofNamespace (nroot.@"pskdh")) ke with
  | some args =>
    match Spec.toList args with
    | some [k, g] => some (.pskDh k g)
    | _ => none
  | none => none

@[rocq_alias cryptis.examples.tls13.Meth.term_of_cancel]
theorem termOf_cancel (ke : Meth) : ofTerm (termOf ke) = some ke := by
  cases ke with
  | psk k => simp only [ofTerm, termOf, Spec.untag_tag]
  | dh g =>
    have hne : Term.ofNamespace (nroot.@"psk") ≠ Term.ofNamespace (nroot.@"dh") := by
      intro h; have := Term.ofNamespace_inj.mp h; exact absurd (ndot_inj.mp this).2 (by decide)
    simp only [ofTerm, termOf, Spec.untag_tag_of_ne hne, Spec.untag_tag]
  | pskDh k g =>
    have hne1 : Term.ofNamespace (nroot.@"psk") ≠ Term.ofNamespace (nroot.@"pskdh") := by
      intro h; have := Term.ofNamespace_inj.mp h; exact absurd (ndot_inj.mp this).2 (by decide)
    have hne2 : Term.ofNamespace (nroot.@"dh") ≠ Term.ofNamespace (nroot.@"pskdh") := by
      intro h; have := Term.ofNamespace_inj.mp h; exact absurd (ndot_inj.mp this).2 (by decide)
    simp only [ofTerm, termOf, Spec.untag_tag_of_ne hne1, Spec.untag_tag_of_ne hne2, Spec.untag_tag,
      Spec.toList_ofList]

@[rocq_alias cryptis.examples.tls13.Meth.meth_countable]
noncomputable instance : Pos.Countable Meth :=
  Pos.Countable.ofLeftInjection termOf ofTerm termOf_cancel

@[rocq_alias cryptis.examples.tls13.Meth.psk]
def pskOf : Meth → Term
  | .psk k => k
  | .dh _ => Spec.zero
  | .pskDh k _ => k

@[rocq_alias cryptis.examples.tls13.Meth.has_dh]
def hasDh : Meth → Bool
  | .psk _ => false
  | _ => true

@[rocq_alias cryptis.examples.tls13.Meth.has_psk]
def hasPsk : Meth → Bool
  | .dh _ => false
  | _ => true

@[rocq_alias cryptis.examples.tls13.Meth.compatible]
def compatible (psk g : Term) : Meth → Prop
  | .psk psk' => psk' = psk
  | .dh g' => g' = g
  | .pskDh psk' g' => psk' = psk ∧ g' = g

namespace I

@[rocq_alias cryptis.examples.tls13.Meth.I.Psk]
def psk : Val := hl_val%
  λ psk, &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) psk

@[rocq_alias cryptis.examples.tls13.Meth.I.Dh]
def dh : Val := hl_val%
  λ g, &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) g

@[rocq_alias cryptis.examples.tls13.Meth.I.PskDh]
def pskDh : Val := hl_val%
  λ psk g, &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) (&HL.termOfList [psk, g])

@[rocq_alias cryptis.examples.tls13.Meth.I.case]
def case : Val := hl_val%
  λ ke f_psk f_dh f_pskdh,
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) ke with
    | some(psk) => f_psk psk
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) ke with
    | some(g) => f_dh g
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [psk, g] := l in
      f_pskdh psk g
    | none() => none()

end I
end Meth

instance : Coe Meth Term := ⟨Meth.termOf⟩

/-! ## Client shares -/

/-- Client share: a key-exchange method together with fresh keying material from the client. -/
@[rocq_alias cryptis.examples.tls13.CShare.t]
inductive CShare where
  | psk (psk cn : Term)
  | dh (g cn x : Term)
  | pskDh (psk g cn x : Term)
  deriving DecidableEq

namespace CShare

@[rocq_alias cryptis.examples.tls13.CShare.meth_of]
def methOf : CShare → Meth
  | .psk k _ => .psk k
  | .dh g _ _ => .dh g
  | .pskDh k g _ _ => .pskDh k g

@[rocq_alias cryptis.examples.tls13.CShare.has_dh]
def hasDh (ke : CShare) : Bool := Meth.hasDh (methOf ke)

@[rocq_alias cryptis.examples.tls13.CShare.has_psk]
def hasPsk (ke : CShare) : Bool := Meth.hasPsk (methOf ke)

@[rocq_alias cryptis.examples.tls13.CShare.encode]
noncomputable def encode (N : Namespace) : CShare → CShare
  | .psk k cn => .psk (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) cn
  | .dh g cn x => .dh g cn (g.exp x)
  | .pskDh k g cn x => .pskDh (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) g cn (g.exp x)

@[rocq_alias cryptis.examples.tls13.CShare.encode']
def encode' (N : Namespace) : CShare → CShare
  | .psk k cn => .psk (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) cn
  | .dh g cn gx => .dh g cn gx
  | .pskDh k g cn gx => .pskDh (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) g cn gx

@[rocq_alias cryptis.examples.tls13.CShare.term_of]
def termOf : CShare → Term
  | .psk k cn => Spec.tag (Term.ofNamespace (nroot.@"psk")) (Spec.ofList [k, cn])
  | .dh g cn x => Spec.tag (Term.ofNamespace (nroot.@"dh")) (Spec.ofList [g, cn, x])
  | .pskDh k g cn x => Spec.tag (Term.ofNamespace (nroot.@"pskdh")) (Spec.ofList [k, g, cn, x])

@[rocq_alias cryptis.examples.tls13.CShare.of_term]
def ofTerm (ke : Term) : Option CShare :=
  match Spec.untag (Term.ofNamespace (nroot.@"psk")) ke with
  | some args =>
    match Spec.toList args with
    | some [k, cn] => some (.psk k cn)
    | _ => none
  | none =>
  match Spec.untag (Term.ofNamespace (nroot.@"dh")) ke with
  | some args =>
    match Spec.toList args with
    | some [g, cn, gx] => some (.dh g cn gx)
    | _ => none
  | none =>
  match Spec.untag (Term.ofNamespace (nroot.@"pskdh")) ke with
  | some args =>
    match Spec.toList args with
    | some [k, g, cn, gx] => some (.pskDh k g cn gx)
    | _ => none
  | none => none

@[rocq_alias cryptis.examples.tls13.CShare.term_ofK]
theorem termOfK (ke : CShare) : ofTerm (termOf ke) = some ke := by
  cases ke with
  | psk k cn => simp only [ofTerm, termOf, Spec.untag_tag, Spec.toList_ofList]
  | dh g cn gx =>
    have hne : Term.ofNamespace (nroot.@"psk") ≠ Term.ofNamespace (nroot.@"dh") := by
      intro h; have := Term.ofNamespace_inj.mp h; exact absurd (ndot_inj.mp this).2 (by decide)
    simp only [ofTerm, termOf, Spec.untag_tag_of_ne hne, Spec.untag_tag, Spec.toList_ofList]
  | pskDh k g cn gx =>
    have hne1 : Term.ofNamespace (nroot.@"psk") ≠ Term.ofNamespace (nroot.@"pskdh") := by
      intro h; have := Term.ofNamespace_inj.mp h; exact absurd (ndot_inj.mp this).2 (by decide)
    have hne2 : Term.ofNamespace (nroot.@"dh") ≠ Term.ofNamespace (nroot.@"pskdh") := by
      intro h; have := Term.ofNamespace_inj.mp h; exact absurd (ndot_inj.mp this).2 (by decide)
    simp only [ofTerm, termOf, Spec.untag_tag_of_ne hne1, Spec.untag_tag_of_ne hne2, Spec.untag_tag,
      Spec.toList_ofList]

@[rocq_alias cryptis.examples.tls13.CShare.term_of_inj]
theorem termOf_inj {ke1 ke2 : CShare} (h : termOf ke1 = termOf ke2) : ke1 = ke2 := by
  have := congrArg ofTerm h
  simpa [termOfK] using this

@[rocq_alias cryptis.examples.tls13.CShare.of_termK]
theorem ofTermK {ke : Term} {ke' : CShare} (h : ofTerm ke = some ke') : ke = termOf ke' := by
  unfold ofTerm at h
  cases h1 : Spec.untag (Term.ofNamespace (nroot.@"psk")) ke with
  | some args =>
    simp only [h1] at h
    have hke := Spec.untag_eq_some_iff.mp h1
    cases h2 : Spec.toList args with
    | none => simp [h2] at h
    | some l =>
      simp only [h2] at h
      have hargs := Spec.toList_eq_some_iff.mp h2
      rcases l with _ | ⟨k, _ | ⟨cn, _ | _⟩⟩ <;> simp at h; subst h; simp [hke, hargs, termOf]
  | none =>
    simp only [h1] at h
    cases h2 : Spec.untag (Term.ofNamespace (nroot.@"dh")) ke with
    | some args =>
      simp only [h2] at h
      have hke := Spec.untag_eq_some_iff.mp h2
      cases h3 : Spec.toList args with
      | none => simp [h3] at h
      | some l =>
        simp only [h3] at h
        have hargs := Spec.toList_eq_some_iff.mp h3
        rcases l with _ | ⟨g, _ | ⟨cn, _ | ⟨gx, _ | _⟩⟩⟩ <;> simp at h; subst h; simp [hke, hargs, termOf]
    | none =>
      simp only [h2] at h
      cases h3 : Spec.untag (Term.ofNamespace (nroot.@"pskdh")) ke with
      | none => simp [h3] at h
      | some args =>
        simp only [h3] at h
        have hke := Spec.untag_eq_some_iff.mp h3
        cases h4 : Spec.toList args with
        | none => simp [h4] at h
        | some l =>
          simp only [h4] at h
          have hargs := Spec.toList_eq_some_iff.mp h4
          rcases l with _ | ⟨k, _ | ⟨g, _ | ⟨cn, _ | ⟨gx, _ | _⟩⟩⟩⟩ <;> simp at h; subst h; simp [hke, hargs, termOf]

/-- The pre-shared key associated with a share, or zero if no pre-shared key is used. -/
@[rocq_alias cryptis.examples.tls13.CShare.psk]
def pskOf (ke : CShare) : Term := Meth.pskOf (methOf ke)

@[rocq_alias cryptis.examples.tls13.CShare.psk_meth_of]
theorem pskOf_methOf (ke : CShare) : Meth.pskOf (methOf ke) = pskOf ke := rfl

@[rocq_alias cryptis.examples.tls13.CShare.cnonce]
def cnonce : CShare → Term
  | .psk _ cn | .dh _ cn _ | .pskDh _ _ cn _ => cn

/-- Check whether a client share is compatible with the server parameters `psk` and `g`. -/
@[rocq_alias cryptis.examples.tls13.CShare.check]
def check (N : Namespace) (psk g : Term) : CShare → Option CShare
  | .psk psk' cn =>
    if psk' = .hash (Spec.tag (Term.ofNamespace (N.@"psk")) psk) then
      some (.psk psk cn)
    else none
  | .dh g' cn gx =>
    if g' = g then some (.dh g cn gx) else none
  | .pskDh psk' g' cn gx =>
    if psk' = .hash (Spec.tag (Term.ofNamespace (N.@"psk")) psk) ∧ g' = g then
      some (.pskDh psk g cn gx)
    else none

namespace I

@[rocq_alias cryptis.examples.tls13.CShare.I.case]
def case : Val := hl_val%
  λ ke f_psk f_dh f_pskdh,
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [psk, cn] := l in
      f_psk psk cn
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [g, cn, x] := l in
      f_dh g cn x
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [psk, g, cn, x] := l in
      f_pskdh psk g cn x
    | none() => none()

@[rocq_alias cryptis.examples.tls13.CShare.I.encode]
def encode (N : Namespace) : Val := hl_val%
  λ ke,
    &case ke
      (λ psk cn,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk")))
          (&HL.termOfList [&HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk), cn]))
      (λ g cn x,
        let gx := &HL.texp g x;
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) (&HL.termOfList [g, cn, gx]))
      (λ psk g cn x,
        let gx := &HL.texp g x;
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh")))
          (&HL.termOfList [&HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk), g, cn, gx]))

@[rocq_alias cryptis.examples.tls13.CShare.I.psk]
def psk : Val := hl_val%
  λ ke,
    &case ke
      (λ psk _, psk)
      (λ _ _ _, &(Cryptis.encode Spec.zero))
      (λ psk _ _ _, psk)

@[rocq_alias cryptis.examples.tls13.CShare.I.of_term]
def ofTerm : Val := hl_val%
  λ ke,
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) ke with
    | some(args) =>
      bind: args := &HL.listOfTerm args in
      list_match [_psk, _cn] := args in
      some(ke)
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) ke with
    | some(args) =>
      bind: args := &HL.listOfTerm args in
      list_match [_g, _cn, _gx] := args in
      some(ke)
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) ke with
    | some(args) =>
      bind: args := &HL.listOfTerm args in
      list_match [_psk, _g, _cn, _gx] := args in
      some(ke)
    | none() => none()

@[rocq_alias cryptis.examples.tls13.CShare.I.check]
def check (N : Namespace) : Val := hl_val%
  λ psk g ke,
    &case ke
      (λ psk' cn,
        if &HL.eqTerm psk' (&HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk)) then
          some(&HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) (&HL.termOfList [psk, cn]))
        else none())
      (λ g' cn gx,
        if &HL.eqTerm g' g then
          some(&HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) (&HL.termOfList [g, cn, gx]))
        else none())
      (λ psk' g' cn gx,
        if (&HL.eqTerm psk' (&HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk))) &&
           (&HL.eqTerm g' g) then
          some(&HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) (&HL.termOfList [psk, g, cn, gx]))
        else none())

@[rocq_alias cryptis.examples.tls13.CShare.I.new]
def new : Val := hl_val%
  λ ke,
    &Meth.I.case ke
      (λ psk,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) (&HL.termOfList [psk, &HL.mkNonce #()]))
      (λ g,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) (&HL.termOfList [g, &HL.mkNonce #(), &HL.mkDH #()]))
      (λ psk g,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) (&HL.termOfList [psk, g, &HL.mkNonce #(), &HL.mkDH #()]))

end I
end CShare

instance : Coe CShare Term := ⟨CShare.termOf⟩

/-! ## Server shares -/

/-- Server share. -/
@[rocq_alias cryptis.examples.tls13.SShare.t]
inductive SShare where
  | psk (psk cn sn : Term)
  | dh (g cn sn x y : Term)
  | pskDh (psk g cn sn x y : Term)
  deriving DecidableEq

namespace SShare

@[rocq_alias cryptis.examples.tls13.SShare.encode]
noncomputable def encode (N : Namespace) : SShare → SShare
  | .psk k cn sn => .psk (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) cn sn
  | .dh g cn sn gx y => .dh g cn sn gx (g.exp y)
  | .pskDh k g cn sn gx y => .pskDh (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) g cn sn gx (g.exp y)

@[rocq_alias cryptis.examples.tls13.SShare.encode']
noncomputable def encode' (N : Namespace) : SShare → SShare
  | .psk k cn sn => .psk (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) cn sn
  | .dh g cn sn x gy => .dh g cn sn (g.exp x) gy
  | .pskDh k g cn sn x gy => .pskDh (.hash (Spec.tag (Term.ofNamespace (N.@"psk")) k)) g cn sn (g.exp x) gy

@[rocq_alias cryptis.examples.tls13.SShare.term_of]
def termOf : SShare → Term
  | .psk k cn sn => Spec.tag (Term.ofNamespace (nroot.@"psk")) (Spec.ofList [k, cn, sn])
  | .dh g cn sn x y => Spec.tag (Term.ofNamespace (nroot.@"dh")) (Spec.ofList [g, cn, sn, x, y])
  | .pskDh k g cn sn x y => Spec.tag (Term.ofNamespace (nroot.@"pskdh")) (Spec.ofList [k, g, cn, sn, x, y])

@[rocq_alias cryptis.examples.tls13.SShare.term_of_inj]
theorem termOf_inj {ke1 ke2 : SShare} (h : termOf ke1 = termOf ke2) : ke1 = ke2 := by
  cases ke1 <;> cases ke2 <;> simp only [termOf] at h
  all_goals
    have ⟨htag, hargs⟩ := Spec.tag_inj.mp h
    have hns := (ndot_inj.mp (Term.ofNamespace_inj.mp htag)).2
  all_goals first
    | exact absurd hns (by decide)
    | (have hl := Spec.ofList_inj.mp hargs; simp at hl; rcases hl with ⟨rfl, rfl, rfl⟩; rfl)
    | (have hl := Spec.ofList_inj.mp hargs; simp at hl; rcases hl with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl)
    | (have hl := Spec.ofList_inj.mp hargs; simp at hl; rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)

@[rocq_alias cryptis.examples.tls13.SShare.cshare_of]
def cshareOf : SShare → CShare
  | .psk k cn _ => .psk k cn
  | .dh g cn _ x _ => .dh g cn x
  | .pskDh k g cn _ x _ => .pskDh k g cn x

@[rocq_alias cryptis.examples.tls13.SShare.meth_of]
def methOf (ke : SShare) : Meth := CShare.methOf (cshareOf ke)

@[rocq_alias cryptis.examples.tls13.SShare.has_psk]
def hasPsk (ke : SShare) : Bool := CShare.hasPsk (cshareOf ke)

@[rocq_alias cryptis.examples.tls13.SShare.has_dh]
def hasDh (ke : SShare) : Bool := CShare.hasDh (cshareOf ke)

@[rocq_alias cryptis.examples.tls13.SShare.cnonce]
def cnonce : SShare → Term
  | .psk _ cn _ | .dh _ cn _ _ _ | .pskDh _ _ cn _ _ _ => cn

@[rocq_alias cryptis.examples.tls13.SShare.cnonce_cshare_of]
theorem cnonce_cshareOf (kex : SShare) : CShare.cnonce (cshareOf kex) = cnonce kex := by
  cases kex <;> rfl

@[rocq_alias cryptis.examples.tls13.SShare.snonce]
def snonce : SShare → Term
  | .psk _ _ sn | .dh _ _ sn _ _ | .pskDh _ _ _ sn _ _ => sn

@[rocq_alias cryptis.examples.tls13.SShare.cnonce_encode]
theorem cnonce_encode (N : Namespace) (ke : SShare) : cnonce (encode N ke) = cnonce ke := by
  cases ke <;> rfl

@[rocq_alias cryptis.examples.tls13.SShare.snonce_encode]
theorem snonce_encode (N : Namespace) (ke : SShare) : snonce (encode N ke) = snonce ke := by
  cases ke <;> rfl

@[rocq_alias cryptis.examples.tls13.SShare.cnonce_encode']
theorem cnonce_encode' (N : Namespace) (ke : SShare) : cnonce (encode' N ke) = cnonce ke := by
  cases ke <;> rfl

@[rocq_alias cryptis.examples.tls13.SShare.snonce_encode']
theorem snonce_encode' (N : Namespace) (ke : SShare) : snonce (encode' N ke) = snonce ke := by
  cases ke <;> rfl

@[rocq_alias cryptis.examples.tls13.SShare.psk]
def pskOf (ke : SShare) : Term := CShare.pskOf (cshareOf ke)

/-- Session key computed by the server from its share. -/
@[rocq_alias cryptis.examples.tls13.SShare.session_key_of]
noncomputable def sessionKeyOf : SShare → Key .senc
  | .psk k cn sn => ⟨Spec.ofList [k, cn, sn]⟩
  | .dh _ _ _ gx y => ⟨gx.exp y⟩
  | .pskDh k _ _ _ gx y => ⟨Spec.ofList [k, gx.exp y]⟩

/-- Session key computed by the client from its checked share. -/
@[rocq_alias cryptis.examples.tls13.SShare.session_key_of']
noncomputable def sessionKeyOf' : SShare → Key .senc
  | .psk k cn sn => ⟨Spec.ofList [k, cn, sn]⟩
  | .dh _ _ _ x gy => ⟨gy.exp x⟩
  | .pskDh k _ _ _ x gy => ⟨Spec.ofList [k, gy.exp x]⟩

@[rocq_alias cryptis.examples.tls13.SShare.encode_eq]
theorem encode_eq {N : Namespace} {kex1 kex2 : SShare} (h : encode' N kex1 = encode N kex2) :
    cnonce kex1 = cnonce kex2 ∧
    snonce kex1 = snonce kex2 ∧
    sessionKeyOf' kex1 = sessionKeyOf kex2 ∧
    hasDh kex1 = hasDh kex2 ∧
    pskOf kex1 = pskOf kex2 ∧
    methOf kex1 = methOf kex2 := by
  cases kex1 <;> cases kex2 <;> simp only [encode', encode] at h <;> cases h <;>
    simp [cnonce, snonce, sessionKeyOf', sessionKeyOf, hasDh, pskOf, methOf, cshareOf,
      CShare.methOf, CShare.hasDh, CShare.pskOf, Meth.hasDh, Meth.pskOf, Term.exp_comm]

/-- Check a server share against a client share. -/
@[rocq_alias cryptis.examples.tls13.SShare.check]
noncomputable def check (N : Namespace) (cKex : CShare) (ke : Term) : Option SShare :=
  match cKex with
  | .psk k cn =>
    match Spec.untag (Term.ofNamespace (nroot.@"psk")) ke with
    | some sKex =>
      match Spec.toList sKex with
      | some [psk', cn', sn] =>
        if psk' = .hash (Spec.tag (Term.ofNamespace (N.@"psk")) k) ∧ cn' = cn then
          some (.psk k cn sn)
        else none
      | _ => none
    | none => none
  | .dh g cn x =>
    match Spec.untag (Term.ofNamespace (nroot.@"dh")) ke with
    | some sKex =>
      match Spec.toList sKex with
      | some [g', cn', sn, gx, gy] =>
        if g' = g ∧ cn' = cn ∧ gx = g.exp x then
          some (.dh g cn sn x gy)
        else none
      | _ => none
    | none => none
  | .pskDh k g cn x =>
    match Spec.untag (Term.ofNamespace (nroot.@"pskdh")) ke with
    | some sKex =>
      match Spec.toList sKex with
      | some [psk', g', cn', sn, gx, gy] =>
        if psk' = .hash (Spec.tag (Term.ofNamespace (N.@"psk")) k) ∧ g' = g ∧ cn' = cn ∧ gx = g.exp x then
          some (.pskDh k g cn sn x gy)
        else none
      | _ => none
    | none => none

namespace I

@[rocq_alias cryptis.examples.tls13.SShare.I.case]
def case : Val := hl_val%
  λ ke f_psk f_dh f_pskdh,
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [psk, cn, sn] := l in
      f_psk psk cn sn
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [g, cn, sn, x, y] := l in
      f_dh g cn sn x y
    | none() =>
    match &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) ke with
    | some(args) =>
      bind: l := &HL.listOfTerm args in
      list_match [psk, g, cn, sn, x, y] := l in
      f_pskdh psk g cn sn x y
    | none() => none()

@[rocq_alias cryptis.examples.tls13.SShare.I.cnonce]
def cnonce : Val := hl_val%
  λ ke,
    &case ke
      (λ _ cn _, cn)
      (λ _ cn _ _ _, cn)
      (λ _ _ cn _ _ _, cn)

@[rocq_alias cryptis.examples.tls13.SShare.I.snonce]
def snonce : Val := hl_val%
  λ ke,
    &case ke
      (λ _ _ sn, sn)
      (λ _ _ sn _ _, sn)
      (λ _ _ _ sn _ _, sn)

@[rocq_alias cryptis.examples.tls13.SShare.I.encode]
def encode (N : Namespace) : Val := hl_val%
  λ ke,
    &case ke
      (λ psk cn sn,
        let psk := &HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk);
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) (&HL.termOfList [psk, cn, sn]))
      (λ g cn sn gx y,
        let gy := &HL.texp g y;
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) (&HL.termOfList [g, cn, sn, gx, gy]))
      (λ psk g cn sn gx y,
        let psk := &HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk);
        let gy := &HL.texp g y;
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) (&HL.termOfList [psk, g, cn, sn, gx, gy]))

@[rocq_alias cryptis.examples.tls13.SShare.I.session_key_of]
def sessionKeyOf : Val := hl_val%
  λ ke,
    &case ke
      (λ psk c_nonce s_nonce,
        &HL.deriveSEncKey (&HL.termOfList [psk, c_nonce, s_nonce]))
      (λ _ _ _ gx y, &HL.deriveSEncKey (&HL.texp gx y))
      (λ psk _ _ _ gx y,
        &HL.deriveSEncKey (&HL.termOfList [psk, &HL.texp gx y]))

@[rocq_alias cryptis.examples.tls13.SShare.I.session_key_of']
def sessionKeyOf' : Val := hl_val%
  λ ke,
    &case ke
      (λ psk c_nonce s_nonce,
        &HL.deriveSEncKey (&HL.termOfList [psk, c_nonce, s_nonce]))
      (λ _ _ _ x gy, &HL.deriveSEncKey (&HL.texp gy x))
      (λ psk _ _ _ x gy,
        &HL.deriveSEncKey (&HL.termOfList [psk, &HL.texp gy x]))

@[rocq_alias cryptis.examples.tls13.SShare.I.check]
def check (N : Namespace) : Val := hl_val%
  λ c_kex s_kex,
    &CShare.I.case c_kex
      (λ psk cn,
        bind: s_kex := &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) s_kex in
        bind: s_kex := &HL.listOfTerm s_kex in
        list_match [psk', cn', sn] := s_kex in
        if (&HL.eqTerm psk' (&HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk))) &&
           (&HL.eqTerm cn' cn) then
          some(&HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk"))) (&HL.termOfList [psk, cn, sn]))
        else none())
      (λ g cn x,
        bind: s_kex := &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) s_kex in
        bind: s_kex := &HL.listOfTerm s_kex in
        list_match [g', cn', sn, gx, gy] := s_kex in
        if (&HL.eqTerm g' g) && (&HL.eqTerm cn' cn) && (&HL.eqTerm gx (&HL.texp g x)) then
          some(&HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh"))) (&HL.termOfList [g, cn, sn, x, gy]))
        else none())
      (λ psk g cn x,
        bind: s_kex := &HL.untag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) s_kex in
        bind: s_kex := &HL.listOfTerm s_kex in
        list_match [psk', g', cn', sn, gx, gy] := s_kex in
        if (&HL.eqTerm psk' (&HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"psk"))) psk))) &&
           (&HL.eqTerm g' g) && (&HL.eqTerm cn' cn) && (&HL.eqTerm gx (&HL.texp g x)) then
          some(&HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh"))) (&HL.termOfList [psk, g, cn, sn, x, gy]))
        else none())

@[rocq_alias cryptis.examples.tls13.SShare.I.new]
def new : Val := hl_val%
  λ ke,
    &CShare.I.case ke
      (λ psk c_nonce,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"psk")))
          (&HL.termOfList [psk, c_nonce, &HL.mkNonce #()]))
      (λ g cn gx,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"dh")))
          (&HL.termOfList [g, cn, &HL.mkNonce #(), gx, &HL.mkDH #()]))
      (λ psk g cn gx,
        &HL.tag &(Cryptis.encode (Term.ofNamespace (nroot.@"pskdh")))
          (&HL.termOfList [psk, g, cn, &HL.mkNonce #(), gx, &HL.mkDH #()]))

end I
end SShare

instance : Coe SShare Term := ⟨SShare.termOf⟩

/-! ## Client parameters -/

/-- Client parameters. -/
@[rocq_alias cryptis.examples.tls13.CParams.t]
structure CParams where
  share : CShare
  other : Term

namespace CParams

@[rocq_alias cryptis.examples.tls13.CParams.encode]
noncomputable def encode (N : Namespace) (cp : CParams) : CParams where
  share := CShare.encode N cp.share
  other := cp.other

@[rocq_alias cryptis.examples.tls13.CParams.term_of]
def termOf (cp : CParams) : Term :=
  Spec.ofList [CShare.termOf cp.share, cp.other]

@[rocq_alias cryptis.examples.tls13.CParams.hello_pub]
noncomputable def helloPub (N : Namespace) (cp : CParams) : Term :=
  termOf (encode N cp)

@[rocq_alias cryptis.examples.tls13.CParams.hello_mac]
noncomputable def helloMac (N : Namespace) (cp : CParams) : Term :=
  let ch := helloPub N cp
  let psk := CShare.pskOf cp.share
  .hash (Spec.tag (Term.ofNamespace (N.@"binder")) (Spec.ofList [psk, ch]))

@[rocq_alias cryptis.examples.tls13.CParams.hello]
noncomputable def hello (N : Namespace) (cp : CParams) : Term :=
  Spec.ofList [helloPub N cp, helloMac N cp]

@[rocq_alias cryptis.examples.tls13.CParams.check]
def check (N : Namespace) (psk g other ch : Term) : Option CShare :=
  match Spec.toList ch with
  | some [ch, mac] =>
    match Spec.toList ch with
    | some [ke, other'] =>
      match CShare.ofTerm ke with
      | some ke =>
        match CShare.check N psk g ke with
        | some ke =>
          let psk := CShare.pskOf ke
          let mac' := Term.hash (Spec.tag (Term.ofNamespace (N.@"binder")) (Spec.ofList [psk, ch]))
          if other' = other ∧ mac' = mac then some ke else none
        | none => none
      | none => none
    | _ => none
  | _ => none

namespace I

@[rocq_alias cryptis.examples.tls13.CParams.I.hello]
def hello (N : Namespace) : Val := hl_val%
  λ cp,
    bind: cp := &HL.listOfTerm cp in
    list_match [kex, other] := cp in
    let ts := &HL.termOfList [&(CShare.I.encode N) kex, other];
    let psk := &CShare.I.psk kex;
    let mac := &HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"binder"))) (&HL.termOfList [psk, ts]));
    &HL.termOfList [ts, mac]

@[rocq_alias cryptis.examples.tls13.CParams.I.check]
def check (N : Namespace) : Val := hl_val%
  λ psk g other ch,
    bind: ch := &HL.listOfTerm ch in
    list_match [ch, mac] := ch in
    bind: ch' := &HL.listOfTerm ch in
    list_match [ke, other'] := ch' in
    bind: ke := &CShare.I.ofTerm ke in
    bind: ke := &(CShare.I.check N) psk g ke in
    let psk := &CShare.I.psk ke;
    let mac' := &HL.hash (&HL.tag &(Cryptis.encode (Term.ofNamespace (N.@"binder"))) (&HL.termOfList [psk, ch]));
    if (&HL.eqTerm other' other) && (&HL.eqTerm mac' mac) then some(ke) else none()

end I
end CParams

instance : Coe CParams Term := ⟨CParams.termOf⟩

/-! ## Server parameters -/

/-- Server parameters. -/
@[rocq_alias cryptis.examples.tls13.SParams.t]
structure SParams where
  share : SShare
  verifKey : Key .sign
  other : Term

namespace SParams

@[rocq_alias cryptis.examples.tls13.SParams.encode]
noncomputable def encode (N : Namespace) (sp : SParams) : SParams where
  share := SShare.encode N sp.share
  verifKey := sp.verifKey
  other := sp.other

@[rocq_alias cryptis.examples.tls13.SParams.term_of]
def termOf (sp : SParams) : Term :=
  Spec.ofList [SShare.termOf sp.share, (sp.verifKey : Term), sp.other]

@[rocq_alias cryptis.examples.tls13.SParams.hello_pub]
noncomputable def helloPub (N : Namespace) (sp : SParams) : Term :=
  Spec.ofList [SShare.termOf (SShare.encode N sp.share), sp.other]

@[rocq_alias cryptis.examples.tls13.SParams.hello_priv]
noncomputable def helloPriv (N : Namespace) (sp : SParams) : Term :=
  let pub := helloPub N sp
  Spec.ofList [
    Spec.pkey (sp.verifKey : Term),
    .sealed (sp.verifKey : Term) (Spec.tag (Term.ofNamespace (N.@"server_hello_sig")) (.hash pub))
  ]

@[rocq_alias cryptis.examples.tls13.SParams.hello]
noncomputable def hello (N : Namespace) (sp : SParams) : Term :=
  let pub := helloPub N sp
  let enc := helloPriv N sp
  let sessionKey := SShare.sessionKeyOf sp.share
  Spec.ofList [
    pub,
    .sealed (sessionKey : Term) (Spec.tag (Term.ofNamespace (N.@"server_hello")) enc)
  ]

@[rocq_alias cryptis.examples.tls13.SParams.verify]
def verify (k N x sig : Term) : Bool :=
  match Spec.dec k N sig with
  | some y => decide (y = .hash x)
  | none => false

@[rocq_alias cryptis.examples.tls13.SParams.check]
noncomputable def check (N : Namespace) (cp : CParams) (sp : Term) : Option (Term × SShare) :=
  match Spec.toList sp with
  | some [pub, sig] =>
    match Spec.toList pub with
    | some [kex, other'] =>
      match SShare.check N cp.share kex with
      | some res =>
        let sessionKey := SShare.sessionKeyOf' res
        match Spec.dec (sessionKey : Term) (Term.ofNamespace (N.@"server_hello")) sig with
        | some decSig =>
          match Spec.toList decSig with
          | some [verifKey, sig] =>
            if Spec.hasKeyType .verify verifKey then
              if other' = cp.other then
                if verify verifKey (Term.ofNamespace (N.@"server_hello_sig")) pub sig then
                  some (verifKey, res)
                else none
              else none
            else none
          | _ => none
        | none => none
      | none => none
    | _ => none
  | _ => none

namespace I

@[rocq_alias cryptis.examples.tls13.SParams.I.case]
def case : Val := hl_val%
  λ sp f,
    bind: sp' := &HL.listOfTerm sp in
    list_match [kex, verif_key, other] := sp' in
    f kex verif_key other

@[rocq_alias cryptis.examples.tls13.SParams.I.hello_pub]
def helloPub (N : Namespace) : Val := hl_val%
  λ sp,
    &case sp (λ kex _verif_key other,
      &HL.termOfList [&(SShare.I.encode N) kex, other])

@[rocq_alias cryptis.examples.tls13.SParams.I.hello]
def hello (N : Namespace) : Val := hl_val%
  λ sp,
    &case sp (λ kex verif_key _other,
      let pub := &(helloPub N) sp;
      let enc := &HL.sign verif_key &(Cryptis.encode (Term.ofNamespace (N.@"server_hello_sig"))) (&HL.hash pub);
      let enc := &HL.termOfList [&HL.pkey verif_key, enc];
      let session_key := &SShare.I.sessionKeyOf kex;
      let enc := &HL.senc session_key &(Cryptis.encode (Term.ofNamespace (N.@"server_hello"))) enc;
      &HL.termOfList [pub, enc])

@[rocq_alias cryptis.examples.tls13.SParams.I.verify]
def verify : Val := hl_val%
  λ k N x sig,
    match &HL.verify k N sig with
    | some(y) => &HL.eqTerm y (&HL.hash x)
    | none() => #false

@[rocq_alias cryptis.examples.tls13.SParams.I.check]
def check (N : Namespace) : Val := hl_val%
  λ cp sh,
    bind: cp := &HL.listOfTerm cp in
    list_match [c_kex, c_other] := cp in
    bind: sh := &HL.listOfTerm sh in
    list_match [pub, sig] := sh in
    bind: pub' := &HL.listOfTerm pub in
    list_match [s_kex, s_other] := pub' in
    bind: res := &(SShare.I.check N) c_kex s_kex in
    let session_key := &SShare.I.sessionKeyOf' res;
    bind: dec_sig := &HL.sdec session_key &(Cryptis.encode (Term.ofNamespace (N.@"server_hello"))) sig in
    bind: dec_sig := &HL.listOfTerm dec_sig in
    list_match [verif_key, sig] := dec_sig in
    guard: &HL.isVerifyKey verif_key in
    if &HL.eqTerm s_other c_other then
      if &verify verif_key &(Cryptis.encode (Term.ofNamespace (N.@"server_hello_sig"))) pub sig then
        some((verif_key, res))
      else none()
    else none()

end I
end SParams

instance : Coe SParams Term := ⟨SParams.termOf⟩

end CryptisExamples.TLS13
