module

public import Iris.HeapLang.ProofMode

/-! Literal evaluation for the WP tactics and a total-WP Hoare-triple helper.

- `triple_of_twp` turns a total-WP specification in continuation form into a Hoare triple.
- The opt-in simp set `Cryptis.WpLit`: after `open scoped Cryptis.WpLit`, the WP tactics also
  decide equalities and comparisons of literals. -/

namespace Iris.HeapLang

open Iris.BI

@[expose] public section

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF] {s : Stuckness} {E : CoPset}
local bi (IProp GF)

/-- A specification in continuation form, as a Hoare triple. -/
theorem triple_of_twp {e : Exp} {v : Val}
    (h : ∀ Ψ : Val → IProp GF, Ψ v ⊢ WP e @ s; E [{ Ψ }]) :
    [{ True }] e @ s; E [{ RET v; True }] := by
  iintro %Φ - HΦ
  iapply h
  iapply HΦ $$ [//]

end

end Iris.HeapLang

/-! ### Literal evaluation -/

-- Negations of boolean literals, which `~ #true` produces.
attribute [wp_expr_simp] Bool.not_true Bool.not_false

namespace Cryptis.WpLit

@[expose] public section

/-- `Int.reduceEq`, for the simp set of the WP tactics. -/
simproc_decl reduceIntEq ((_ : Int) = _) := Int.reduceEq
/-- `Int.reduceLT`, for the simp set of the WP tactics. -/
simproc_decl reduceIntLT ((_ : Int) < _) := Int.reduceLT
/-- `Int.reduceLE`, for the simp set of the WP tactics. -/
simproc_decl reduceIntLE ((_ : Int) ≤ _) := Int.reduceLE

attribute [scoped wp_expr_simp] Bool.beq_eq_decide_eq Iris.HeapLang.Val.lit.injEq
  Iris.HeapLang.BaseLit.int.injEq Iris.HeapLang.BaseLit.bool.injEq Iris.HeapLang.BaseLit.loc.injEq
  _root_.decide_true _root_.decide_false reduceIntEq reduceIntLT reduceIntLE

end

end Cryptis.WpLit
