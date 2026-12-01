module

public import Cryptis.Lib.Poly
public import Cryptis.Lib.SMS
public import Cryptis.Primitives.MSet

/-! HeapLang implementations of signed-multiset operations, parameterized by closures for element
equality (`eq`) and ordering (`le`).

A signed multiset is encoded as the pair of its positive and negative multisets (`Poly.encode_sms_eq`).
`HL.smsTo` takes two multisets and returns their differences, cancelling common elements;
`HL.smsDisjUnion`, `HL.smsBind`, and `HL.smsMap` all end with `HL.smsTo`. -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic

namespace HL

/-! ## Programs -/

@[rocq_alias cryptis.sms_to]
def smsTo : Val := hl_val%
  λ eq X Y, (&msetDifference eq X Y, &msetDifference eq Y X)

@[rocq_alias cryptis.sms_eq]
def smsEq : Val := hl_val%
  λ eq s1 s2, &msetEq eq (fst(s1)) (fst(s2)) && &msetEq eq (snd(s1)) (snd(s2))

@[rocq_alias cryptis.sms_inv]
def smsInv : Val := hl_val% λ s, (snd(s), fst(s))

@[rocq_alias cryptis.sms_disj_union]
def smsDisjUnion : Val := hl_val%
  λ eq le s1 s2,
    &smsTo eq (&msetDisjUnion le (fst(s1)) (fst(s2))) (&msetDisjUnion le (snd(s1)) (snd(s2)))

@[rocq_alias cryptis.sms_count]
def smsCount : Val := hl_val%
  λ eq x s, &msetCount eq x (fst(s)) - &msetCount eq x (snd(s))

@[rocq_alias cryptis.sms_flat]
def smsFlat : Val := hl_val%
  λ f l,
    &foldrList
      (λ x acc,
        let s := f x;
        (&appendLists (fst(s)) (fst(acc)), &appendLists (snd(s)) (snd(acc))))
      ([], []) l

@[rocq_alias cryptis.sms_bind]
def smsBind : Val := hl_val%
  λ eq le f s,
    let P := &smsFlat f (fst(s));
    let N := &smsFlat f (snd(s));
    &smsTo eq (&msetOfList le (&appendLists (fst(P)) (snd(N))))
      (&msetOfList le (&appendLists (snd(P)) (fst(N))))

@[rocq_alias cryptis.sms_map]
def smsMap : Val := hl_val%
  λ eq le f s,
    &smsTo eq (&msetOfList le (&mapList f (fst(s))))
      (&msetOfList le (&mapList f (snd(s))))

/-! ## Specifications -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset}
local bi (IProp GF)

section BasicProofs

variable {T : Type _} [Encode T] [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] [DecidableEq T]
variable (eqv lev : Val)
  (heqv : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlev : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lev &(encode x) &(encode y)) @ s; E [{ Ψ }])

include heqv in
@[rocq_alias cryptis.twp_sms_to]
theorem twp_smsTo (X Y : Multiset T) (Ψ : Val → IProp GF) :
    Ψ (encode (SMS.make X Y)) ⊢ WP hl(&smsTo &eqv &(encode X) &(encode Y)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_sms_eq, SMS.posPart_make, SMS.negPart_make, encode_pair]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_msetDifference eqv heqv
  twp_apply twp_msetDifference eqv heqv
  twp_pures; iexact H

include heqv in
@[rocq_alias cryptis.twp_sms_eq]
theorem twp_smsEq (s₁ s₂ : SMS T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (s₁ = s₂))) ⊢ WP hl(&smsEq &eqv &(encode s₁) &(encode s₂)) @ s; E [{ Ψ }] := by
  have heq : decide (s₁ = s₂) = (decide (s₁.posPart = s₂.posPart) && decide (s₁.negPart = s₂.negPart)) := by
    cases s₁; cases s₂; simp
  rw [heq, Poly.encode_sms_eq s₁, Poly.encode_sms_eq s₂, encode_pair, encode_pair]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_msetEq eqv heqv
  by_cases hp : s₁.posPart = s₂.posPart
  · simp only [hp, decide_true, Bool.true_and]
    twp_pures
    twp_apply twp_msetEq eqv heqv
    iexact H
  · simp only [hp, decide_false, Bool.false_and]
    twp_pures; iexact H

omit [DecidableEq T] in
@[rocq_alias cryptis.twp_sms_inv]
theorem twp_smsInv (x : SMS T) (Ψ : Val → IProp GF) :
    Ψ (encode (-x)) ⊢ WP hl(&smsInv &(encode x)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_sms_eq x, Poly.encode_sms_eq (-x), SMS.posPart_neg, SMS.negPart_neg, encode_pair, encode_pair]
  iintro H
  twp_rec; twp_pures; iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_sms_disj_union]
theorem twp_smsDisjUnion (s₁ s₂ : SMS T) (Ψ : Val → IProp GF) :
    Ψ (encode (s₁ + s₂)) ⊢ WP hl(&smsDisjUnion &eqv &lev &(encode s₁) &(encode s₂)) @ s; E [{ Ψ }] := by
  have hadd : s₁ + s₂ = SMS.make (s₁.posPart + s₂.posPart) (s₁.negPart + s₂.negPart) := by
    rw [← SMS.make_add_make, SMS.make_posPart_negPart, SMS.make_posPart_negPart]
  rw [hadd, Poly.encode_sms_eq s₁, Poly.encode_sms_eq s₂, encode_pair, encode_pair]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_msetDisjUnion lev hlev; twp_pures
  twp_apply twp_msetDisjUnion lev hlev
  twp_apply twp_smsTo eqv heqv
  iexact H

include heqv in
@[rocq_alias cryptis.twp_sms_count]
theorem twp_smsCount (x : T) (m : SMS T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(m.count x)) ⊢ WP hl(&smsCount &eqv &(encode x) &(encode m)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_sms_eq m, encode_pair, SMS.count]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_msetCount eqv heqv; twp_pures
  twp_apply twp_msetCount eqv heqv; twp_pures
  iexact H

end BasicProofs

section BindProofs

variable {T U : Type _} [Encode T] [Encode U]
variable [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] [DecidableEq T]
variable [Ord U] [Std.TransOrd U] [Std.LawfulEqOrd U] [DecidableEq U]
variable (eqv lev : Val)
  (heqv : ∀ (x y : U) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlev : ∀ (x y : U) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lev &(encode x) &(encode y)) @ s; E [{ Ψ }])

omit [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] [DecidableEq T] [DecidableEq U] in
private theorem twp_smsFlat (f : T → SMS U) (fv : Val) (l : List T) (Ψ : Val → IProp GF)
    (hfv : ∀ (x : T) (Ψ : Val → IProp GF), Ψ (encode (f x)) ⊢ WP hl(&fv &(encode x)) @ s; E [{ Ψ }]) :
    Ψ (encode (l.flatMap (fun x => MSet.toSortedList (f x).posPart),
               l.flatMap (fun x => MSet.toSortedList (f x).negPart))) ⊢
      WP hl(&smsFlat &fv &(encode l)) @ s; E [{ Ψ }] := by
  have hfold : ∀ l' : List T,
      l'.foldr (fun x (acc : List U × List U) =>
        (MSet.toSortedList (f x).posPart ++ acc.1, MSet.toSortedList (f x).negPart ++ acc.2)) ([], []) =
      (l'.flatMap (fun x => MSet.toSortedList (f x).posPart),
       l'.flatMap (fun x => MSet.toSortedList (f x).negPart)) := by
    intro l'
    induction l' with
    | nil => rfl
    | cons x l' ih => simp [ih]
  have hf (x : T) (acc : List U × List U) :
      [{ True }] hl(v(λ x acc,
        let s := &fv x;
        (&appendLists (fst(s)) (fst(acc)), &appendLists (snd(s)) (snd(acc))))
        &(encode x) &(encode acc)) @ s; E
        [{ RET encode (MSet.toSortedList (f x).posPart ++ acc.1,
                       MSet.toSortedList (f x).negPart ++ acc.2); True }] := by
    iintro %Φ - HΦ
    rw [encode_prod acc]
    twp_pures
    twp_apply hfv
    rw [Poly.encode_sms_eq (f x), encode_pair (f x).posPart, MSet.encode_eq, MSet.encode_eq]
    twp_pures
    twp_apply twp_appendLists; twp_pures
    twp_apply twp_appendLists; twp_pures
    iapply HΦ $$ [//]
  rw [← hfold]
  iintro H
  twp_rec; twp_pures
  rw [show hl_val((none(), none())) = encode (([] : List U), ([] : List U)) from rfl]
  twp_apply twp_foldrList
    (fun (x : T) (acc : List U × List U) =>
      (MSet.toSortedList (f x).posPart ++ acc.1, MSet.toSortedList (f x).negPart ++ acc.2))
    _ l ([], []) hf $$ [//] with -
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_sms_bind]
theorem twp_smsBind (f : T → SMS U) (fv : Val) (m : SMS T) (Ψ : Val → IProp GF)
    (hfv : ∀ (x : T) (Ψ : Val → IProp GF), Ψ (encode (f x)) ⊢ WP hl(&fv &(encode x)) @ s; E [{ Ψ }]) :
    Ψ (encode (m.bind f)) ⊢ WP hl(&smsBind &eqv &lev &fv &(encode m)) @ s; E [{ Ψ }] := by
  have hflat (M : Multiset T) (g : T → Multiset U) :
      M.bind g = (((MSet.toSortedList M).flatMap (fun x => MSet.toSortedList (g x)) : List U) : Multiset U) := by
    rw [← Multiset.coe_bind, MSet.coe_toSortedList]
    exact Multiset.bind_congr fun x _ => (MSet.coe_toSortedList _).symm
  have hbind : m.bind f =
      SMS.make
        (((MSet.toSortedList m.posPart).flatMap (fun x => MSet.toSortedList (f x).posPart) ++
          (MSet.toSortedList m.negPart).flatMap (fun x => MSet.toSortedList (f x).negPart) : List U) : Multiset U)
        (((MSet.toSortedList m.posPart).flatMap (fun x => MSet.toSortedList (f x).negPart) ++
          (MSet.toSortedList m.negPart).flatMap (fun x => MSet.toSortedList (f x).posPart) : List U) : Multiset U) := by
    conv_lhs => rw [← SMS.make_posPart_negPart m, SMS.bind_make]
    rw [hflat m.posPart (fun x => (f x).posPart), hflat m.negPart (fun x => (f x).negPart),
        hflat m.posPart (fun x => (f x).negPart), hflat m.negPart (fun x => (f x).posPart),
        ← Multiset.coe_add, ← Multiset.coe_add]
  rw [hbind, Poly.encode_sms_eq m, encode_pair, MSet.encode_eq, MSet.encode_eq]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_smsFlat f fv _ _ hfv
  rw [encode_pair]; twp_pures
  twp_apply twp_smsFlat f fv _ _ hfv
  rw [encode_pair]; twp_pures
  twp_apply twp_appendLists
  twp_apply twp_msetOfList lev hlev; twp_pures
  twp_apply twp_appendLists
  twp_apply twp_msetOfList lev hlev
  twp_apply twp_smsTo eqv heqv
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_sms_map]
theorem twp_smsMap (f : T → U) (fv : Val) (m : SMS T) (Ψ : Val → IProp GF)
    (hfv : ∀ (x : T) (Ψ : Val → IProp GF), Ψ (encode (f x)) ⊢ WP hl(&fv &(encode x)) @ s; E [{ Ψ }]) :
    Ψ (encode (m.map f)) ⊢ WP hl(&smsMap &eqv &lev &fv &(encode m)) @ s; E [{ Ψ }] := by
  have hmap : m.map f =
      SMS.make (((MSet.toSortedList m.posPart).map f : List U) : Multiset U)
        (((MSet.toSortedList m.negPart).map f : List U) : Multiset U) := by
    conv_lhs => rw [← SMS.make_posPart_negPart m, SMS.map_make]
    rw [← Multiset.map_coe, ← Multiset.map_coe, MSet.coe_toSortedList, MSet.coe_toSortedList]
  rw [hmap, Poly.encode_sms_eq m, encode_pair, MSet.encode_eq, MSet.encode_eq]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_mapList f fv _ (fun x _ => triple_of_twp (hfv x)) $$ [//] with -
  twp_apply twp_msetOfList lev hlev; twp_pures
  twp_apply twp_mapList f fv _ (fun x _ => triple_of_twp (hfv x)) $$ [//] with -
  twp_apply twp_msetOfList lev hlev
  twp_apply twp_smsTo eqv heqv
  iexact H

end BindProofs

end HL

end Cryptis
