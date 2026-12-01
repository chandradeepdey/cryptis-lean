module

public import Cryptis.Primitives.MSet
public import Cryptis.Primitives.SMS
public import Cryptis.Primitives.PolyGcd

/-! HeapLang implementations of multivariate polynomial operations, parameterized by closures for
variable equality (`eq`) and ordering (`le`).

A polynomial is encoded as its signed multiset of monomials (`Poly.toSMS`), where monomials are
multisets of variables compared with `HL.msetEq` and `HL.msetLe`. `HL.polyGcd`, `HL.polyDiv`, and
`HL.polyCancel` implement primitive pseudo-remainder sequences and canonical fraction reduction,
specified against `PolyGcd` and `Frac.num` / `Frac.den`. -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic

namespace HL

/-! ## Programs -/

@[rocq_alias cryptis.poly_coeff]
def polyCoeff : Val := hl_val%
  λ eq m p,
    let meq := (λ X Y, &msetEq eq X Y);
    &smsCount meq m p

@[rocq_alias cryptis.poly_mono]
def polyMono : Val := hl_val% λ m, (m :: [], [])

@[rocq_alias cryptis.poly_zero]
def polyZero : Val := hl_val(([], []))

@[rocq_alias cryptis.poly_one]
def polyOne : Val := hl_val(([[]], []))

@[rocq_alias cryptis.poly_var]
def polyVar : Val := hl_val% λ x, &polyMono (x :: [])

@[rocq_alias cryptis.poly_add]
def polyAdd : Val := hl_val%
  λ eq le p q,
    let meq := (λ X Y, &msetEq eq X Y);
    let mle := (λ X Y, &msetLe eq le X Y);
    &smsDisjUnion meq mle p q

@[rocq_alias cryptis.poly_opp]
def polyOpp : Val := hl_val% λ p, &smsInv p

@[rocq_alias cryptis.poly_mul]
def polyMul : Val := hl_val%
  λ eq le p q,
    let meq := (λ X Y, &msetEq eq X Y);
    let mle := (λ X Y, &msetLe eq le X Y);
    &smsBind meq mle
      (λ m, &smsMap meq mle (λ n, &msetDisjUnion le m n) q)
      p

@[rocq_alias cryptis.poly_eq]
def polyEq : Val := hl_val%
  λ eq p q,
    let meq := (λ X Y, &msetEq eq X Y);
    &smsEq meq p q

@[rocq_alias cryptis.poly_const]
def polyConst : Val := hl_val%
  λ eq le n,
    let meq := (λ X Y, &msetEq eq X Y);
    let mle := (λ X Y, &msetLe eq le X Y);
    &smsTo meq (&msetOfList mle (&replicateList n v([])))
      (&msetOfList mle (&replicateList (-n) v([])))

@[rocq_alias cryptis.poly_sub]
def polySub : Val := hl_val%
  λ eq le p q, &polyAdd eq le p (&polyOpp q)

@[rocq_alias cryptis.poly_vpow]
def polyVpow : Val := hl_val%
  λ le x k, &msetOfList le (&replicateList k x)

@[rocq_alias cryptis.poly_deg]
def polyDeg : Val := hl_val%
  λ eq x p,
    &foldrList
      (λ m n,
        let c := &msetCount eq x m;
        if n < c then c else n)
      #0 (&appendLists (fst(p)) (snd(p)))

@[rocq_alias cryptis.poly_coeffx]
def polyCoeffx : Val := hl_val%
  λ eq le x k p,
    let meq := (λ X Y, &msetEq eq X Y);
    let mle := (λ X Y, &msetLe eq le X Y);
    let xk := &polyVpow le x k;
    &smsBind meq mle
      (λ m, if &msetCount eq x m = k
            then &polyMono (&msetDifference eq m xk) else &polyZero)
      p

@[rocq_alias cryptis.poly_lcx]
def polyLcx : Val := hl_val%
  λ eq le x p, &polyCoeffx eq le x (&polyDeg eq x p) p

@[rocq_alias cryptis.poly_vars]
def polyVars : Val := hl_val%
  λ eq p,
    &removeDupsList eq
      (&foldrList &appendLists v([]) (&appendLists (fst(p)) (snd(p))))

@[rocq_alias cryptis.poly_prem_loop]
def polyPremLoop : Val := hl_val%
  rec loop eq le x b d l fuel r :=
    if fuel = #0 then r
    else if &polyEq eq r &polyZero || (&polyDeg eq x r < d) then r
    else
      let k := &polyDeg eq x r - d;
      let t := &polyMul eq le (&polyLcx eq le x r) (&polyMono (&polyVpow le x k));
      loop eq le x b d l (fuel - #1)
        (&polySub eq le (&polyMul eq le l r) (&polyMul eq le t b))

@[rocq_alias cryptis.poly_prem]
def polyPrem : Val := hl_val%
  λ eq le x a b,
    &polyPremLoop eq le x b (&polyDeg eq x b) (&polyLcx eq le x b)
      (&polyDeg eq x a + #1) a

@[rocq_alias cryptis.poly_div_loop]
def polyDivLoop : Val := hl_val%
  rec loop eq le dv x g d l fuel r q :=
    if fuel = #0 then q
    else if &polyEq eq r &polyZero then q
    else
      let k := &polyDeg eq x r - d;
      let c := &polyMul eq le (dv (&polyLcx eq le x r) l) (&polyMono (&polyVpow le x k));
      loop eq le dv x g d l (fuel - #1)
        (&polySub eq le r (&polyMul eq le c g))
        (&polyAdd eq le q c)

@[rocq_alias cryptis.poly_div_lvl]
def polyDivLvl : Val := hl_val%
  λ eq le dv x p g,
    &polyDivLoop eq le dv x g (&polyDeg eq x g) (&polyLcx eq le x g)
      (&polyDeg eq x p + #1) p &polyZero

@[rocq_alias cryptis.poly_cont_loop]
def polyContLoop : Val := hl_val%
  rec loop eq le gc x p i n :=
    if n = #0 then &polyZero
    else gc (&polyCoeffx eq le x i p) (loop eq le gc x p (i + #1) (n - #1))

@[rocq_alias cryptis.poly_cont]
def polyCont : Val := hl_val%
  λ eq le gc x p, &polyContLoop eq le gc x p #0 (&polyDeg eq x p + #1)

@[rocq_alias cryptis.poly_prs]
def polyPrs : Val := hl_val%
  rec loop eq le gc dv x fuel a b :=
    if fuel = #0 then a
    else if &polyEq eq b &polyZero then a
    else
      let r := &polyPrem eq le x a b;
      loop eq le gc dv x (fuel - #1) b
        (&polyDivLvl eq le dv x r (&polyCont eq le gc x r))

@[rocq_alias cryptis.poly_gcd_lvl]
def polyGcdLvl : Val := hl_val%
  λ eq le gc dv x p q,
    if &polyEq eq p &polyZero then q
    else if &polyEq eq q &polyZero then p
    else
      let cp := &polyCont eq le gc x p;
      let cq := &polyCont eq le gc x q;
      let a := &polyDivLvl eq le dv x p cp;
      let b := &polyDivLvl eq le dv x q cq;
      let da := &polyDeg eq x a;
      let db := &polyDeg eq x b;
      let g :=
        if da < db then &polyPrs eq le gc dv x (da + #2) b a
        else &polyPrs eq le gc dv x (db + #2) a b;
      &polyMul eq le (gc cp cq) g

@[rocq_alias cryptis.int_gcd]
def intGcdVal : Val := hl_val%
  rec loop a b :=
    if b = #0 then (if a < #0 then -a else a)
    else loop b (a % b)

@[rocq_alias cryptis.poly_div_vs]
def polyDivVs : Val := hl_val%
  rec loop eq le vs p q :=
    match vs with
    | none() => &polyConst eq le (&polyCoeff eq v([]) p / &polyCoeff eq v([]) q)
    | some(c) =>
      &polyDivLvl eq le (λ a b, loop eq le (snd(c)) a b) (fst(c)) p q

@[rocq_alias cryptis.poly_gcd_vs]
def polyGcdVs : Val := hl_val%
  rec loop eq le vs p q :=
    match vs with
    | none() => &polyConst eq le (&intGcdVal (&polyCoeff eq v([]) p) (&polyCoeff eq v([]) q))
    | some(c) =>
      &polyGcdLvl eq le
        (λ a b, loop eq le (snd(c)) a b)
        (λ a b, &polyDivVs eq le (snd(c)) a b)
        (fst(c)) p q

@[rocq_alias cryptis.poly_gcd]
def polyGcd : Val := hl_val%
  λ eq le p q,
    let vs := &removeDupsList eq (&appendLists (&polyVars eq p) (&polyVars eq q));
    &polyGcdVs eq le vs p q

@[rocq_alias cryptis.poly_div]
def polyDiv : Val := hl_val%
  λ eq le p q,
    let vs := &removeDupsList eq (&appendLists (&polyVars eq p) (&polyVars eq q));
    &polyDivVs eq le vs p q

@[rocq_alias cryptis.poly_first_neg]
def polyFirstNeg : Val := hl_val%
  λ eq le p,
    let mle := (λ X Y, &msetLe eq le X Y);
    match &msetGrlexMin eq le (&msetDisjUnion mle (fst(p)) (snd(p))) with
    | none() => #false
    | some(m) => &polyCoeff eq m p < #0

@[rocq_alias cryptis.poly_cancel_with]
def polyCancelWith : Val := hl_val%
  λ eq le g p q p' q',
    if &polyEq eq (&polyMul eq le g p') p && &polyEq eq (&polyMul eq le g q') q then
      if &polyFirstNeg eq le q' then (&polyOpp p', &polyOpp q')
      else (p', q')
    else (p, q)

@[rocq_alias cryptis.poly_cancel]
def polyCancel : Val := hl_val%
  λ eq le p q,
    let g := &polyGcd eq le p q;
    &polyCancelWith eq le g p q (&polyDiv eq le p g) (&polyDiv eq le q g)

/-! ## Specifications -/

variable {GF : BundledGFunctors} {hlc : HasLC} [HeapLangGS hlc GF]
variable {s : Stuckness} {E : CoPset}
local bi (IProp GF)

section Proofs

variable {T : Type _} [Encode T] [LinearOrder T]
variable (eqv lev : Val)
  (heqv : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlev : ∀ (x y : T) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lev &(encode x) &(encode y)) @ s; E [{ Ψ }])

omit [LinearOrder T] in
private theorem encode_mset_zero [Ord T] [Std.TransOrd T] [Std.LawfulEqOrd T] :
    encode (0 : Multiset T) = hl_val([]) := by
  simp [MSet.encode_eq]

@[rocq_alias cryptis.repr_poly_zero]
theorem encode_poly_zero : encode (0 : Poly T) = polyZero := by
  simp [Poly.encode_eq, Poly.encode_sms_eq, MSet.encode_eq, polyZero]

@[rocq_alias cryptis.repr_poly_one]
theorem encode_poly_one : encode (1 : Poly T) = polyOne := by
  simp [Poly.encode_eq, Poly.encode_sms_eq, MSet.encode_eq, polyOne]

include heqv in
private theorem meqP (m n : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (m = n))) ⊢
      WP hl(v(λ X Y, &msetEq &eqv X Y) &(encode m) &(encode n)) @ s; E [{ Ψ }] := by
  iintro H; twp_pures; twp_apply twp_msetEq eqv heqv; iexact H

include heqv hlev in
private theorem mleP (m n : Multiset T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#((compare m n).isLE)) ⊢
      WP hl(v(λ X Y, &msetLe &eqv &lev X Y) &(encode m) &(encode n)) @ s; E [{ Ψ }] := by
  iintro H; twp_pures; twp_apply twp_msetLe eqv lev heqv hlev; iexact H

include heqv in
@[rocq_alias cryptis.twp_poly_coeff]
theorem twp_polyCoeff (m : Multiset T) (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(p.coeff m.toFinsupp)) ⊢
      WP hl(&polyCoeff &eqv &(encode m) &(encode p)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_eq, ← Poly.count_toSMS]
  iintro H; twp_rec; twp_pures
  twp_apply twp_smsCount _ (meqP eqv heqv)
  iexact H

@[rocq_alias cryptis.twp_poly_mono]
theorem twp_polyMono (m : Multiset T) (Ψ : Val → IProp GF) :
    Ψ (encode (Poly.mono m)) ⊢ WP hl(&polyMono &(encode m)) @ s; E [{ Ψ }] := by
  have heq : encode (Poly.mono m) = hl_val((some((&(encode m), none())), none())) := by
    simp [Poly.encode_eq, Poly.encode_sms_eq, MSet.encode_eq]
  rw [heq]
  iintro H; twp_rec; twp_pures
  rw [show hl_val(none()) = encode ([] : List (Multiset T)) from rfl]
  twp_apply twp_cons m ([] : List (Multiset T))
  rw [encode_cons, encode_nil]
  twp_pures; iexact H

@[rocq_alias cryptis.twp_poly_zero]
theorem twp_polyZero (Ψ : Val → IProp GF) :
    Ψ (encode (0 : Poly T)) ⊢ WP hl(v(&polyZero)) @ s; E [{ Ψ }] := by
  rw [encode_poly_zero (T := T)]; iintro H; twp_pures; iexact H

@[rocq_alias cryptis.twp_poly_one]
theorem twp_polyOne (Ψ : Val → IProp GF) :
    Ψ (encode (1 : Poly T)) ⊢ WP hl(v(&polyOne)) @ s; E [{ Ψ }] := by
  rw [encode_poly_one]; iintro H; twp_pures; iexact H

@[rocq_alias cryptis.twp_poly_var]
theorem twp_polyVar (x : T) (Ψ : Val → IProp GF) :
    Ψ (encode (MvPolynomial.X x : Poly T)) ⊢ WP hl(&polyVar &(encode x)) @ s; E [{ Ψ }] := by
  rw [← Poly.mono_singleton]
  iintro H; twp_rec; twp_pures
  rw [show hl_val(none()) = encode ([] : List T) from rfl]
  twp_apply twp_cons x ([] : List T)
  rw [show encode ([x] : List T) = encode ({x} : Multiset T) by simp [MSet.encode_eq]]
  twp_apply twp_polyMono
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_add]
theorem twp_polyAdd (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (p + q)) ⊢ WP hl(&polyAdd &eqv &lev &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_eq (p + q), Poly.toSMS_add, Poly.encode_eq p, Poly.encode_eq q]
  iintro H; twp_rec; twp_pures
  twp_apply twp_smsDisjUnion _ _ (meqP eqv heqv) (mleP eqv lev heqv hlev)
  iexact H

@[rocq_alias cryptis.twp_poly_opp]
theorem twp_polyOpp (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (-p)) ⊢ WP hl(&polyOpp &(encode p)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_eq (-p), Poly.toSMS_neg, Poly.encode_eq p]
  iintro H; twp_rec
  twp_apply twp_smsInv
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_mul]
theorem twp_polyMul (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (p * q)) ⊢ WP hl(&polyMul &eqv &lev &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  rw [Poly.encode_eq (p * q), Poly.toSMS_mul, Poly.encode_eq p, Poly.encode_eq q]
  iintro H; twp_rec; twp_pures
  twp_apply twp_smsBind _ _ (meqP eqv heqv) (mleP eqv lev heqv hlev)
    (fun m => (Poly.toSMS q).map (fun n => m + n)) _ _ _ (fun m Φ => by
      iintro HΦ; twp_pures
      twp_apply twp_smsMap _ _ (meqP eqv heqv) (mleP eqv lev heqv hlev)
        (fun n => m + n) _ _ _ (fun n Φ' => by
          iintro HΦ'; twp_pures
          twp_apply twp_msetDisjUnion lev hlev
          iexact HΦ')
      iexact HΦ)
  iexact H

include heqv in
@[rocq_alias cryptis.twp_poly_eq]
theorem twp_polyEq (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (p = q))) ⊢ WP hl(&polyEq &eqv &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  have heq : decide (p = q) = decide (Poly.toSMS p = Poly.toSMS q) :=
    decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => Poly.toSMS_injective h⟩
  rw [heq, Poly.encode_eq p, Poly.encode_eq q]
  iintro H; twp_rec; twp_pures
  twp_apply twp_smsEq _ (meqP eqv heqv)
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_const]
theorem twp_polyConst (z : Int) (Ψ : Val → IProp GF) :
    Ψ (encode (MvPolynomial.C z : Poly T)) ⊢ WP hl(&polyConst &eqv &lev #z) @ s; E [{ Ψ }] := by
  have hsms : Poly.toSMS (MvPolynomial.C z : Poly T) =
      SMS.make ((List.replicate z.toNat (0 : Multiset T) : List (Multiset T)) : Multiset (Multiset T))
               ((List.replicate (-z).toNat (0 : Multiset T) : List (Multiset T)) : Multiset (Multiset T)) := by
    apply SMS.ext
    intro m
    rw [Poly.count_toSMS, SMS.count_make, Multiset.coe_count, Multiset.coe_count,
        List.count_replicate, List.count_replicate, MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp; omega
    · have hne : (0 : T →₀ ℕ) ≠ m.toFinsupp := fun h =>
        hm (Multiset.toFinsupp.injective (by simpa using h.symm))
      simp [hne, Ne.symm hm]
  rw [Poly.encode_eq, hsms]
  iintro H; twp_rec; twp_pures
  rw [show hl_val([]) = encode (0 : Multiset T) from encode_mset_zero.symm]
  twp_apply twp_replicateList (-z) (0 : Multiset T)
  twp_apply twp_msetOfList _ (mleP eqv lev heqv hlev)
  twp_apply twp_replicateList z (0 : Multiset T)
  twp_apply twp_msetOfList _ (mleP eqv lev heqv hlev)
  twp_apply twp_smsTo _ (meqP eqv heqv)
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_sub]
theorem twp_polySub (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (p - q)) ⊢ WP hl(&polySub &eqv &lev &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  rw [sub_eq_add_neg]
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyOpp
  twp_apply twp_polyAdd eqv lev heqv hlev
  iexact H

include hlev in
@[rocq_alias cryptis.twp_poly_vpow]
theorem twp_polyVpow (x : T) (k : Nat) (Ψ : Val → IProp GF) :
    Ψ (encode (Multiset.replicate k x)) ⊢
      WP hl(&polyVpow &lev &(encode x) #(k : Int)) @ s; E [{ Ψ }] := by
  have hrep : (Multiset.replicate k x : Multiset T) =
      ((List.replicate (k : Int).toNat x : List T) : Multiset T) := by
    simp [Multiset.coe_replicate]
  rw [hrep]
  iintro H; twp_rec; twp_pures
  twp_apply twp_replicateList (k : Int) x
  twp_apply twp_msetOfList lev hlev
  iexact H

omit [Encode T] in
private theorem mono_replicate (x : T) (k : ℕ) :
    Poly.mono (Multiset.replicate k x) = (MvPolynomial.X x : Poly T) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, ← Multiset.singleton_add, Poly.mono_add, Poly.mono_singleton, ih,
        pow_succ']

include heqv in
@[rocq_alias cryptis.twp_poly_deg]
theorem twp_polyDeg (x : T) (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(PolyGcd.deg x p : Int)) ⊢
      WP hl(&polyDeg &eqv &(encode x) &(encode p)) @ s; E [{ Ψ }] := by
  have hfold : ∀ (l : List (Multiset T)),
      l.foldr (fun m (n : Int) => if n < (m.count x : Int) then (m.count x : Int) else n) 0 =
      ((l.foldr (fun m (n : ℕ) => max (m.count x) n) 0 : ℕ) : Int) := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      simp only [List.foldr_cons, ih]
      split_ifs with h <;> omega
  have hmax : ((MSet.toSortedList (Poly.toSMS p).posPart ++
      MSet.toSortedList (Poly.toSMS p).negPart).foldr (fun m (n : ℕ) => max (m.count x) n) 0) =
      PolyGcd.deg x p := by
    have hmem_iff (m : Multiset T) :
        m ∈ MSet.toSortedList (Poly.toSMS p).posPart ++ MSet.toSortedList (Poly.toSMS p).negPart ↔
        m ∈ Poly.monos p := by
      rw [List.mem_append, MSet.mem_toSortedList, MSet.mem_toSortedList, ← Multiset.mem_add]
      exact Poly.mem_toSMS_iff
    have hfold_le : ∀ (l : List (Multiset T)) (d : ℕ),
        l.foldr (fun m n => max (m.count x) n) 0 ≤ d ↔ ∀ m ∈ l, m.count x ≤ d := by
      intro l d
      induction l with
      | nil => simp
      | cons m l ih => simp [ih]
    apply le_antisymm
    · rw [hfold_le]
      intro m hm
      have hne := Poly.mem_monos.mp ((hmem_iff m).mp hm)
      have := PolyGcd.le_deg_of_coeff_ne_zero (x := x) hne
      simpa using this
    · rw [PolyGcd.deg_le_iff]
      intro d hd
      have hm : d.toMultiset ∈ Poly.monos p :=
        Poly.mem_monos.mpr (by simpa using MvPolynomial.mem_support_iff.mp hd)
      have hmem := (hmem_iff d.toMultiset).mpr hm
      have hle := (hfold_le _ _).mp le_rfl d.toMultiset hmem
      simpa using hle
  have hf (m : Multiset T) (n : Int) :
      [{ True }] hl(v(λ m n, let c := &msetCount &eqv &(encode x) m; if n < c then c else n)
        &(encode m) &(encode n)) @ s; E
        [{ RET encode (if n < (m.count x : Int) then (m.count x : Int) else n); True }] := by
    by_cases h : n < (m.count x : Int)
    · simp only [h, ite_true]
      iintro %Φ - HΦ; twp_pures
      twp_apply twp_msetCount eqv heqv; twp_pures
      simp only [decide_eq_true h]; twp_pures; iapply HΦ $$ [//]
    · simp only [h, ite_false]
      iintro %Φ - HΦ; twp_pures
      twp_apply twp_msetCount eqv heqv; twp_pures
      simp only [decide_eq_false h]; twp_pures; iapply HΦ $$ [//]
  rw [← hmax, ← hfold, Poly.encode_eq p, Poly.encode_sms_eq, encode_pair,
      MSet.encode_eq, MSet.encode_eq]
  iintro H; twp_rec; twp_pures
  twp_apply twp_appendLists; twp_pures
  rw [show hl_val(#(0 : Int)) = encode (0 : Int) from rfl]
  twp_apply twp_foldrList
    (fun (m : Multiset T) (n : Int) => if n < (m.count x : Int) then (m.count x : Int) else n)
    _ _ (0 : Int) hf $$ [//] with -
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_coeffx]
theorem twp_polyCoeffx (x : T) (k : Nat) (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.coeffx x k p)) ⊢
      WP hl(&polyCoeffx &eqv &lev &(encode x) #(k : Int) &(encode p)) @ s; E [{ Ψ }] := by
  have hbind : Poly.toSMS (PolyGcd.coeffx x k p) =
      (Poly.toSMS p).bind (fun m =>
        if m.count x = k then Poly.toSMS (Poly.mono (m - Multiset.replicate k x)) else 0) := by
    apply SMS.ext
    intro m'
    rw [Poly.count_toSMS, PolyGcd.coeff_coeffx, SMS.count_bind]
    have hcoeff_sum (q : Poly T) :
        (Poly.toSMS q).sum (fun m => (if m.count x = k then Poly.toSMS (Poly.mono (m - Multiset.replicate k x)) else 0).count m') =
        (PolyGcd.coeffx x k q).coeff m'.toFinsupp := by
      have h1 (m : Multiset T) :
          (if m.count x = k then Poly.toSMS (Poly.mono (m - Multiset.replicate k x)) else 0).count m' =
          (PolyGcd.coeffx x k (Poly.mono m)).coeff m'.toFinsupp := by
        rw [PolyGcd.coeffx_mono]
        split_ifs with h
        · rw [Poly.count_toSMS]
        · simp
      have h2 : (Poly.toSMS q).sum (fun m => (PolyGcd.coeffx x k (Poly.mono m)).coeff m'.toFinsupp) =
          (PolyGcd.coeffx x k q).coeff m'.toFinsupp := by
        induction q using MvPolynomial.induction_on' with
        | monomial d a =>
          rw [Poly.toSMS_monomial]
          have hsum_zsmul : ∀ (n : ℤ) (s : SMS (Multiset T)) (f : Multiset T → ℤ),
              (n • s).sum f = n * s.sum f := by
            intro n s f
            have : (AddMonoidHom.mk' (fun u : SMS (Multiset T) => u.sum f) (SMS.sum_add f)) (n • s) =
                n • (AddMonoidHom.mk' (fun u : SMS (Multiset T) => u.sum f) (SMS.sum_add f)) s :=
              map_zsmul _ n s
            simpa using this
          rw [hsum_zsmul, SMS.sum_singleton]
          rw [PolyGcd.coeff_coeffx, PolyGcd.coeff_coeffx]
          split_ifs with h0
          · simp [Poly.mono, MvPolynomial.coeff_monomial]
          · simp
        | add p₁ p₂ ih₁ ih₂ =>
          rw [Poly.toSMS_add, SMS.sum_add, ih₁, ih₂, PolyGcd.coeffx_add]
          simp
      rw [← h2]
      exact congrArg (Poly.toSMS q).sum (funext h1)
    have hp := (hcoeff_sum p).symm
    rw [PolyGcd.coeff_coeffx, SMS.sum] at hp
    exact hp
  rw [Poly.encode_eq (PolyGcd.coeffx x k p), hbind, Poly.encode_eq p]
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyVpow lev hlev; twp_pures
  twp_apply twp_smsBind _ _ (meqP eqv heqv) (mleP eqv lev heqv hlev)
    (fun m => if m.count x = k then Poly.toSMS (Poly.mono (m - Multiset.replicate k x)) else 0)
    _ _ _ (fun m Φ => by
      by_cases h : m.count x = k
      · simp only [h, ite_true]
        iintro HΦ; twp_pures
        twp_apply twp_msetCount eqv heqv; twp_pures
        have heq : (Val.lit (.int (m.count x : Int)) == Val.lit (.int (k : Int))) = true := by
          simp [h]
        simp only [heq]; twp_pures
        twp_apply twp_msetDifference eqv heqv
        twp_apply twp_polyMono
        rw [Poly.encode_eq]
        iexact HΦ
      · simp only [h, ite_false]
        iintro HΦ; twp_pures
        twp_apply twp_msetCount eqv heqv; twp_pures
        have hne : (Val.lit (.int (m.count x : Int)) == Val.lit (.int (k : Int))) = false := by
          simp; omega
        simp only [hne]; twp_pures
        rw [← encode_poly_zero (T := T), Poly.encode_eq, Poly.toSMS_zero]
        iexact HΦ)
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_lcx]
theorem twp_polyLcx (x : T) (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.lcx x p)) ⊢
      WP hl(&polyLcx &eqv &lev &(encode x) &(encode p)) @ s; E [{ Ψ }] := by
  unfold PolyGcd.lcx
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyDeg eqv heqv
  twp_apply twp_polyCoeffx eqv lev heqv hlev
  iexact H

include heqv in
@[rocq_alias cryptis.twp_poly_vars]
theorem twp_polyVars (p : Poly T) (Ψ : Val → IProp GF) :
    (∀ vs : List T, ⌜∀ y ∈ p.vars, y ∈ vs⌝ -∗ Ψ (encode vs)) ⊢
      WP hl(&polyVars &eqv &(encode p)) @ s; E [{ Ψ }] := by
  have hfold_mem : ∀ (ls : List (List T)) (y : T),
      y ∈ ls.foldr (· ++ ·) [] ↔ ∃ l ∈ ls, y ∈ l := by
    intro ls y
    induction ls with
    | nil => simp
    | cons l ls ih => simp [ih]
  have hf (l₁ l₂ : List T) :
      [{ True }] hl(&appendLists &(encode l₁) &(encode l₂)) @ s; E
        [{ RET encode (l₁ ++ l₂); True }] := by
    iintro %Φ - HΦ; twp_apply twp_appendLists; iapply HΦ $$ [//]
  rw [Poly.encode_eq p, Poly.encode_sms_eq, encode_pair, MSet.encode_eq, MSet.encode_eq]
  iintro H; twp_rec; twp_pures
  twp_apply twp_appendLists
  rw [show hl_val([]) = encode ([] : List T) from rfl]
  have hms_enc : ∀ (ms : List (Multiset T)),
      encode ms = encode (ms.map MSet.toSortedList) := by
    intro ms
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [encode_cons, MSet.encode_eq, ih]
  rw [hms_enc]
  twp_apply twp_foldrList (· ++ ·) _ _ ([] : List T) hf $$ [//] with -
  twp_apply twp_removeDupsList eqv _ (fun a b => triple_of_twp (heqv a b)) $$ [//] with -
  iapply H $$ %((MSet.toSortedList (Poly.toSMS p).posPart ++
    MSet.toSortedList (Poly.toSMS p).negPart).map MSet.toSortedList |>.foldr (· ++ ·) [] |>.dedup)
  refine BI.pure_intro fun y hy => ?_
  rw [List.mem_dedup, hfold_mem]
  obtain ⟨m, hm, hym⟩ := Poly.mem_vars_iff.mp hy
  refine ⟨MSet.toSortedList m, List.mem_map_of_mem ?_, MSet.mem_toSortedList.mpr hym⟩
  rw [List.mem_append, MSet.mem_toSortedList, MSet.mem_toSortedList, ← Multiset.mem_add]
  exact Poly.mem_toSMS_iff.mpr hm

include heqv hlev in
private theorem twp_polyPremLoop (x : T) (b : Poly T) (d : Nat) (l : Poly T) (fuel : Nat)
    (r : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.premLoop x b d l fuel r)) ⊢
      WP hl(&polyPremLoop &eqv &lev &(encode x) &(encode b) #(d : Int) &(encode l)
        #(fuel : Int) &(encode r)) @ s; E [{ Ψ }] := by
  induction fuel generalizing r Ψ with
  | zero =>
    simp only [PolyGcd.premLoop, Nat.cast_zero]
    iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures; iexact H
  | succ fuel ih =>
    simp only [PolyGcd.premLoop]
    have hne0 : (Val.lit (.int ((fuel + 1 : Nat) : Int)) == Val.lit (.int 0)) = false := by
      simp; omega
    by_cases hr0 : r = 0
    · simp only [hr0, _root_.true_or, ite_true]
      iintro H; twp_rec; twp_pures
      simp only [hne0]; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [_root_.decide_true]; twp_pures; iexact H
    · by_cases hlt : PolyGcd.deg x r < d
      · simp only [hr0, hlt, _root_.or_true, ite_true]
        iintro H; twp_rec; twp_pures
        simp only [hne0]; twp_pures
        rw [← encode_poly_zero (T := T)]
        twp_apply twp_polyEq eqv heqv
        simp only [hr0, _root_.decide_false]; twp_pures
        twp_apply twp_polyDeg eqv heqv; twp_pures
        have hltZ : ((PolyGcd.deg x r : Int) < (d : Int)) := Int.ofNat_lt.mpr hlt
        simp only [hltZ, _root_.decide_true]; twp_pures; iexact H
      · simp only [hr0, hlt, _root_.or_self, ite_false]
        iintro H; twp_rec; twp_pures
        simp only [hne0]; twp_pures
        rw [← encode_poly_zero (T := T)]
        twp_apply twp_polyEq eqv heqv
        simp only [hr0, _root_.decide_false]; twp_pures
        twp_apply twp_polyDeg eqv heqv; twp_pures
        have hltZ : ¬ ((PolyGcd.deg x r : Int) < (d : Int)) := fun h => hlt (Int.ofNat_lt.mp h)
        simp only [hltZ, _root_.decide_false]; twp_pures
        twp_apply twp_polyDeg eqv heqv; twp_pures
        have hsub : ((PolyGcd.deg x r : Int) - (d : Int)) = ((PolyGcd.deg x r - d : Nat) : Int) := by
          omega
        rw [hsub]
        twp_apply twp_polyVpow lev hlev
        twp_apply twp_polyMono
        rw [mono_replicate]
        twp_apply twp_polyLcx eqv lev heqv hlev
        twp_apply twp_polyMul eqv lev heqv hlev; twp_pures
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polySub eqv lev heqv hlev; twp_pures
        have hfuel : (((fuel + 1 : Nat) : Int) - 1) = (fuel : Int) := by omega
        rw [hfuel]
        twp_apply ih
        iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_prem]
theorem twp_polyPrem (x : T) (a b : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.prem x a b)) ⊢
      WP hl(&polyPrem &eqv &lev &(encode x) &(encode a) &(encode b)) @ s; E [{ Ψ }] := by
  unfold PolyGcd.prem
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyDeg eqv heqv; twp_pures
  twp_apply twp_polyLcx eqv lev heqv hlev
  twp_apply twp_polyDeg eqv heqv
  rw [show ((PolyGcd.deg x a : Int) + 1) = ((PolyGcd.deg x a + 1 : Nat) : Int) by omega]
  twp_apply twp_polyPremLoop eqv lev heqv hlev
  iexact H

include heqv hlev in
private theorem twp_polyDivLoop (dv : Poly T → Poly T → Poly T) (dvv : Val)
    (hdvv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (dv a b)) ⊢ WP hl(&dvv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (x : T) (g : Poly T) (d : Nat) (l : Poly T) (fuel : Nat)
    (r q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.divLoop dv x g d l fuel r q)) ⊢
      WP hl(&polyDivLoop &eqv &lev &dvv &(encode x) &(encode g) #(d : Int) &(encode l)
        #(fuel : Int) &(encode r) &(encode q)) @ s; E [{ Ψ }] := by
  induction fuel generalizing r q Ψ with
  | zero =>
    simp only [PolyGcd.divLoop, Nat.cast_zero]
    iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures; iexact H
  | succ fuel ih =>
    simp only [PolyGcd.divLoop]
    have hne0 : (Val.lit (.int ((fuel + 1 : Nat) : Int)) == Val.lit (.int 0)) = false := by
      simp; omega
    by_cases hr0 : r = 0
    · simp only [hr0, ite_true]
      iintro H; twp_rec; twp_pures
      simp only [hne0]; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [_root_.decide_true]; twp_pures; iexact H
    · simp only [hr0, ite_false]
      iintro H; twp_rec; twp_pures
      simp only [hne0]; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [hr0, _root_.decide_false]; twp_pures
      twp_apply twp_polyDeg eqv heqv; twp_pures
      by_cases hge : d ≤ PolyGcd.deg x r
      · have hsub : ((PolyGcd.deg x r : Int) - (d : Int)) = ((PolyGcd.deg x r - d : Nat) : Int) := by
          omega
        rw [hsub]
        twp_apply twp_polyVpow lev hlev
        twp_apply twp_polyMono
        rw [mono_replicate]
        twp_apply twp_polyLcx eqv lev heqv hlev
        twp_apply hdvv
        twp_apply twp_polyMul eqv lev heqv hlev; twp_pures
        twp_apply twp_polyAdd eqv lev heqv hlev
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polySub eqv lev heqv hlev; twp_pures
        have hfuel : (((fuel + 1 : Nat) : Int) - 1) = (fuel : Int) := by omega
        rw [hfuel]
        twp_apply ih
        iexact H
      · have hneg : ((PolyGcd.deg x r : Int) - (d : Int)).toNat = PolyGcd.deg x r - d := by omega
        twp_rec; twp_pures
        twp_apply twp_replicateList ((PolyGcd.deg x r : Int) - (d : Int)) x
        rw [hneg]
        twp_apply twp_msetOfList lev hlev
        rw [show ((List.replicate (PolyGcd.deg x r - d) x : List T) : Multiset T) =
            Multiset.replicate (PolyGcd.deg x r - d) x by simp [Multiset.coe_replicate]]
        twp_apply twp_polyMono
        rw [mono_replicate]
        twp_apply twp_polyLcx eqv lev heqv hlev
        twp_apply hdvv
        twp_apply twp_polyMul eqv lev heqv hlev; twp_pures
        twp_apply twp_polyAdd eqv lev heqv hlev
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polySub eqv lev heqv hlev; twp_pures
        have hfuel : (((fuel + 1 : Nat) : Int) - 1) = (fuel : Int) := by omega
        rw [hfuel]
        twp_apply ih
        iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_div_lvl]
theorem twp_polyDivLvl (dv : Poly T → Poly T → Poly T) (dvv : Val)
    (hdvv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (dv a b)) ⊢ WP hl(&dvv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (x : T) (p g : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.divLvl dv x p g)) ⊢
      WP hl(&polyDivLvl &eqv &lev &dvv &(encode x) &(encode p) &(encode g)) @ s; E [{ Ψ }] := by
  unfold PolyGcd.divLvl
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyDeg eqv heqv; twp_pures
  twp_apply twp_polyLcx eqv lev heqv hlev
  twp_apply twp_polyDeg eqv heqv
  rw [show ((PolyGcd.deg x p : Int) + 1) = ((PolyGcd.deg x p + 1 : Nat) : Int) by omega,
      ← encode_poly_zero (T := T)]
  twp_apply twp_polyDivLoop eqv lev heqv hlev dv dvv hdvv
  iexact H

include heqv hlev in
private theorem twp_polyContLoop (gc : Poly T → Poly T → Poly T) (gcv : Val)
    (hgcv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (gc a b)) ⊢ WP hl(&gcv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (x : T) (p : Poly T) (i n : Nat) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.contLoop gc x p i n)) ⊢
      WP hl(&polyContLoop &eqv &lev &gcv &(encode x) &(encode p) #(i : Int) #(n : Int)) @ s; E [{ Ψ }] := by
  induction n generalizing i Ψ with
  | zero =>
    simp only [PolyGcd.contLoop, encode_poly_zero (T := T), Nat.cast_zero]
    iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures; iexact H
  | succ n ih =>
    simp only [PolyGcd.contLoop]
    have hne0 : (Val.lit (.int ((n + 1 : Nat) : Int)) == Val.lit (.int 0)) = false := by
      simp; omega
    iintro H; twp_rec; twp_pures
    simp only [hne0]; twp_pures
    rw [show (((n + 1 : Nat) : Int) - 1) = (n : Int) by omega,
        show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega]
    twp_apply ih
    twp_apply twp_polyCoeffx eqv lev heqv hlev
    twp_apply hgcv
    iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_cont]
theorem twp_polyCont (gc : Poly T → Poly T → Poly T) (gcv : Val)
    (hgcv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (gc a b)) ⊢ WP hl(&gcv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (x : T) (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.cont gc x p)) ⊢
      WP hl(&polyCont &eqv &lev &gcv &(encode x) &(encode p)) @ s; E [{ Ψ }] := by
  unfold PolyGcd.cont
  iintro H; twp_rec; twp_pures
  twp_apply twp_polyDeg eqv heqv; twp_pures
  rw [show ((PolyGcd.deg x p : Int) + 1) = ((PolyGcd.deg x p + 1 : Nat) : Int) by omega,
      show (0 : Int) = ((0 : Nat) : Int) from rfl]
  twp_apply twp_polyContLoop eqv lev heqv hlev gc gcv hgcv
  iexact H

include heqv hlev in
private theorem twp_polyPrs (gc dv : Poly T → Poly T → Poly T) (gcv dvv : Val)
    (hgcv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (gc a b)) ⊢ WP hl(&gcv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (hdvv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (dv a b)) ⊢ WP hl(&dvv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (x : T) (fuel : Nat) (a b : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.prs gc dv x fuel a b)) ⊢
      WP hl(&polyPrs &eqv &lev &gcv &dvv &(encode x) #(fuel : Int) &(encode a) &(encode b))
        @ s; E [{ Ψ }] := by
  induction fuel generalizing a b Ψ with
  | zero =>
    simp only [PolyGcd.prs, Nat.cast_zero]
    iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures; iexact H
  | succ fuel ih =>
    simp only [PolyGcd.prs]
    have hne0 : (Val.lit (.int ((fuel + 1 : Nat) : Int)) == Val.lit (.int 0)) = false := by
      simp; omega
    by_cases hb0 : b = 0
    · simp only [hb0, ite_true]
      iintro H; twp_rec; twp_pures
      simp only [hne0]; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [_root_.decide_true]; twp_pures; iexact H
    · simp only [hb0, ite_false]
      iintro H; twp_rec; twp_pures
      simp only [hne0]; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [hb0, _root_.decide_false]; twp_pures
      twp_apply twp_polyPrem eqv lev heqv hlev; twp_pures
      twp_apply twp_polyCont eqv lev heqv hlev gc gcv hgcv
      twp_apply twp_polyDivLvl eqv lev heqv hlev dv dvv hdvv; twp_pures
      rw [show (((fuel + 1 : Nat) : Int) - 1) = (fuel : Int) by omega]
      twp_apply ih
      iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_gcd_lvl]
theorem twp_polyGcdLvl (gc dv : Poly T → Poly T → Poly T) (gcv dvv : Val)
    (hgcv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (gc a b)) ⊢ WP hl(&gcv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (hdvv : ∀ (a b : Poly T) (Ψ : Val → IProp GF),
      Ψ (encode (dv a b)) ⊢ WP hl(&dvv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (x : T) (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.gcdLvl gc dv x p q)) ⊢
      WP hl(&polyGcdLvl &eqv &lev &gcv &dvv &(encode x) &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  by_cases hp0 : p = 0
  · simp only [PolyGcd.gcdLvl, hp0, ite_true]
    iintro H; twp_rec; twp_pures
    rw [← encode_poly_zero (T := T)]
    twp_apply twp_polyEq eqv heqv
    simp only [_root_.decide_true]; twp_pures; iexact H
  by_cases hq0 : q = 0
  · simp only [PolyGcd.gcdLvl, hp0, hq0, ite_false, ite_true]
    iintro H; twp_rec; twp_pures
    rw [← encode_poly_zero (T := T)]
    twp_apply twp_polyEq eqv heqv
    simp only [hp0, _root_.decide_false]; twp_pures
    twp_apply twp_polyEq eqv heqv
    simp only [_root_.decide_true]; twp_pures; iexact H
  · simp only [PolyGcd.gcdLvl, hp0, hq0, ite_false]
    by_cases hlt : PolyGcd.deg x (PolyGcd.divLvl dv x p (PolyGcd.cont gc x p)) <
                   PolyGcd.deg x (PolyGcd.divLvl dv x q (PolyGcd.cont gc x q))
    · simp only [hlt, ite_true]
      iintro H; twp_rec; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [hp0, _root_.decide_false]; twp_pures
      twp_apply twp_polyEq eqv heqv
      simp only [hq0, _root_.decide_false]; twp_pures
      twp_apply twp_polyCont eqv lev heqv hlev gc gcv hgcv; twp_pures
      twp_apply twp_polyCont eqv lev heqv hlev gc gcv hgcv; twp_pures
      twp_apply twp_polyDivLvl eqv lev heqv hlev dv dvv hdvv; twp_pures
      twp_apply twp_polyDivLvl eqv lev heqv hlev dv dvv hdvv; twp_pures
      twp_apply twp_polyDeg eqv heqv; twp_pures
      twp_apply twp_polyDeg eqv heqv; twp_pures
      have hltZ : ((PolyGcd.deg x (PolyGcd.divLvl dv x p (PolyGcd.cont gc x p)) : Int) <
                   (PolyGcd.deg x (PolyGcd.divLvl dv x q (PolyGcd.cont gc x q)) : Int)) :=
        Int.ofNat_lt.mpr hlt
      simp only [decide_eq_true hltZ]; twp_pures
      rw [show ((PolyGcd.deg x (PolyGcd.divLvl dv x p (PolyGcd.cont gc x p)) : Int) + 2) =
          ((PolyGcd.deg x (PolyGcd.divLvl dv x p (PolyGcd.cont gc x p)) + 2 : Nat) : Int) by omega]
      twp_apply twp_polyPrs eqv lev heqv hlev gc dv gcv dvv hgcv hdvv; twp_pures
      twp_apply hgcv
      twp_apply twp_polyMul eqv lev heqv hlev
      iexact H
    · simp only [hlt, ite_false]
      iintro H; twp_rec; twp_pures
      rw [← encode_poly_zero (T := T)]
      twp_apply twp_polyEq eqv heqv
      simp only [hp0, _root_.decide_false]; twp_pures
      twp_apply twp_polyEq eqv heqv
      simp only [hq0, _root_.decide_false]; twp_pures
      twp_apply twp_polyCont eqv lev heqv hlev gc gcv hgcv; twp_pures
      twp_apply twp_polyCont eqv lev heqv hlev gc gcv hgcv; twp_pures
      twp_apply twp_polyDivLvl eqv lev heqv hlev dv dvv hdvv; twp_pures
      twp_apply twp_polyDivLvl eqv lev heqv hlev dv dvv hdvv; twp_pures
      twp_apply twp_polyDeg eqv heqv; twp_pures
      twp_apply twp_polyDeg eqv heqv; twp_pures
      have hltZ : ¬ ((PolyGcd.deg x (PolyGcd.divLvl dv x p (PolyGcd.cont gc x p)) : Int) <
                     (PolyGcd.deg x (PolyGcd.divLvl dv x q (PolyGcd.cont gc x q)) : Int)) :=
        fun h => hlt (Int.ofNat_lt.mp h)
      simp only [decide_eq_false hltZ]; twp_pures
      rw [show ((PolyGcd.deg x (PolyGcd.divLvl dv x q (PolyGcd.cont gc x q)) : Int) + 2) =
          ((PolyGcd.deg x (PolyGcd.divLvl dv x q (PolyGcd.cont gc x q)) + 2 : Nat) : Int) by omega]
      twp_apply twp_polyPrs eqv lev heqv hlev gc dv gcv dvv hgcv hdvv; twp_pures
      twp_apply hgcv
      twp_apply twp_polyMul eqv lev heqv hlev
      iexact H

omit [Encode T] [LinearOrder T] in
@[rocq_alias cryptis.twp_int_gcd]
theorem twp_intGcd (a b : Int) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(PolyGcd.intGcd a b)) ⊢ WP hl(&intGcdVal #a #b) @ s; E [{ Ψ }] := by
  induction hn : b.natAbs using Nat.strong_induction_on generalizing a b Ψ with
  | ind n ih =>
    rw [PolyGcd.intGcd]
    by_cases hb : b = 0
    · subst hb
      simp only [ite_true]
      by_cases ha : a < 0
      · simp only [ha, ite_true]
        iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures
        rw [decide_eq_true ha]; twp_pures; iexact H
      · simp only [ha, ite_false]
        iintro H; twp_rec; twp_pures; simp only [beq_self_eq_true]; twp_pures
        rw [decide_eq_false ha]; twp_pures; iexact H
    · simp only [hb, ite_false]
      have hne0 : (Val.lit (.int b) == Val.lit (.int 0)) = false := by simp [hb]
      have hlt : (a.tmod b).natAbs < n := by
        rw [← hn, Int.natAbs_tmod]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb)
      iintro H; twp_rec; twp_pures
      simp only [hne0]; twp_pures
      twp_apply ih _ hlt b (a.tmod b) Ψ rfl
      iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_div_vs]
theorem twp_polyDivVs (vs : List T) (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.divVs vs p q)) ⊢
      WP hl(&polyDivVs &eqv &lev &(encode vs) &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  induction vs generalizing p q Ψ with
  | nil =>
    simp only [PolyGcd.divVs, encode_nil]
    iintro H; twp_rec; twp_pures
    rw [show hl_val([]) = encode (0 : Multiset T) from encode_mset_zero.symm]
    twp_apply twp_polyCoeff eqv heqv
    twp_apply twp_polyCoeff eqv heqv
    twp_pures
    twp_apply twp_polyConst eqv lev heqv hlev
    simp only [Multiset.toFinsupp_zero]
    iexact H
  | cons x vs ih =>
    simp only [PolyGcd.divVs, encode_cons]
    iintro H; twp_rec; twp_pures
    twp_apply twp_polyDivLvl eqv lev heqv hlev (PolyGcd.divVs vs) _ (fun a b Φ => by
      iintro HΦ; twp_pures; twp_apply ih; iexact HΦ)
    iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_gcd_vs]
theorem twp_polyGcdVs (vs : List T) (p q : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.gcdVs vs p q)) ⊢
      WP hl(&polyGcdVs &eqv &lev &(encode vs) &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  induction vs generalizing p q Ψ with
  | nil =>
    simp only [PolyGcd.gcdVs, encode_nil]
    iintro H; twp_rec; twp_pures
    rw [show hl_val([]) = encode (0 : Multiset T) from encode_mset_zero.symm]
    twp_apply twp_polyCoeff eqv heqv
    twp_apply twp_polyCoeff eqv heqv
    twp_apply twp_intGcd
    twp_apply twp_polyConst eqv lev heqv hlev
    simp only [Multiset.toFinsupp_zero]
    iexact H
  | cons x vs ih =>
    simp only [PolyGcd.gcdVs, encode_cons]
    iintro H; twp_rec; twp_pures
    twp_apply twp_polyGcdLvl eqv lev heqv hlev (PolyGcd.gcdVs vs) (PolyGcd.divVs vs) _ _
      (fun a b Φ => by iintro HΦ; twp_pures; twp_apply ih; iexact HΦ)
      (fun a b Φ => by iintro HΦ; twp_pures; twp_apply twp_polyDivVs eqv lev heqv hlev; iexact HΦ)
    iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_first_neg]
theorem twp_polyFirstNeg (p : Poly T) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(Poly.firstNeg p)) ⊢ WP hl(&polyFirstNeg &eqv &lev &(encode p)) @ s; E [{ Ψ }] := by
  rw [Poly.firstNeg, Poly.minMono, Poly.encode_eq p, Poly.encode_sms_eq, encode_pair]
  iintro H; twp_rec; twp_pures
  twp_apply twp_msetDisjUnion _ (mleP eqv lev heqv hlev)
  rw [← SMS.elements, MSet.encode_eq]
  twp_apply twp_msetGrlexMin eqv lev heqv hlev
  cases hm : MSet.grlexMin (MSet.toSortedList (Poly.toSMS p).elements) with
  | none =>
    simp only [encode_none]
    twp_pures; iexact H
  | some m =>
    simp only [encode_some]
    twp_pures
    rw [← encode_pair, ← Poly.encode_sms_eq, ← Poly.encode_eq]
    twp_apply twp_polyCoeff eqv heqv
    twp_pures; iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_cancel_with]
theorem twp_polyCancelWith (g p q p' q' : Poly T) (Ψ : Val → IProp GF) :
    Ψ (encode (PolyGcd.cancelWith g p q p' q')) ⊢
      WP hl(&polyCancelWith &eqv &lev &(encode g) &(encode p) &(encode q) &(encode p') &(encode q'))
        @ s; E [{ Ψ }] := by
  unfold PolyGcd.cancelWith
  by_cases hgp : g * p' = p
  · by_cases hgq : g * q' = q
    · simp only [hgp, hgq, and_self, ite_true]
      by_cases hfn : Poly.firstNeg q' = true
      · simp only [hfn, ite_true, encode_pair]
        iintro H; twp_rec; twp_pures
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polyEq eqv heqv
        simp only [hgp, decide_true]; twp_pures
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polyEq eqv heqv
        simp only [hgq, decide_true]; twp_pures
        twp_apply twp_polyFirstNeg eqv lev heqv hlev
        simp only [hfn]; twp_pures
        twp_apply twp_polyOpp; twp_apply twp_polyOpp; twp_pures; iexact H
      · have hfn' : Poly.firstNeg q' = false := Bool.eq_false_iff.mpr hfn
        simp only [hfn', Bool.false_eq_true, ite_false, encode_pair]
        iintro H; twp_rec; twp_pures
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polyEq eqv heqv
        simp only [hgp, decide_true]; twp_pures
        twp_apply twp_polyMul eqv lev heqv hlev
        twp_apply twp_polyEq eqv heqv
        simp only [hgq, decide_true]; twp_pures
        twp_apply twp_polyFirstNeg eqv lev heqv hlev
        simp only [hfn']; twp_pures; iexact H
    · simp only [hgp, hgq, and_false, ite_false, encode_pair]
      iintro H; twp_rec; twp_pures
      twp_apply twp_polyMul eqv lev heqv hlev
      twp_apply twp_polyEq eqv heqv
      simp only [hgp, decide_true]; twp_pures
      twp_apply twp_polyMul eqv lev heqv hlev
      twp_apply twp_polyEq eqv heqv
      simp only [hgq, decide_false]; twp_pures; iexact H
  · simp only [hgp, false_and, ite_false, encode_pair]
    iintro H; twp_rec; twp_pures
    twp_apply twp_polyMul eqv lev heqv hlev
    twp_apply twp_polyEq eqv heqv
    simp only [hgp, decide_false]; twp_pures; iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_poly_cancel]
theorem twp_polyCancel (p q : Poly T) (hq : q ≠ 0) (Ψ : Val → IProp GF) :
    Ψ (encode (Frac.num (Frac.ofPoly p / Frac.ofPoly q),
               Frac.den (Frac.ofPoly p / Frac.ofPoly q))) ⊢
      WP hl(&polyCancel &eqv &lev &(encode p) &(encode q)) @ s; E [{ Ψ }] := by
  iintro H; twp_rec; twp_pures
  -- Evaluate `polyGcd eq le p q`
  twp_rec; twp_pures
  twp_apply twp_polyVars eqv heqv
  iintro %vsq %hvsq
  twp_apply twp_polyVars eqv heqv
  iintro %vsp %hvsp
  twp_apply twp_appendLists
  twp_apply twp_removeDupsList eqv _ (fun a b => triple_of_twp (heqv a b)) $$ [//] with -
  twp_pures
  let vs := (vsp ++ vsq).dedup
  have hp_ov : PolyGcd.Over vs p :=
    PolyGcd.over_of_vars fun y hy => List.mem_dedup.mpr (List.mem_append_left _ (hvsp y hy))
  have hq_ov : PolyGcd.Over vs q :=
    PolyGcd.over_of_vars fun y hy => List.mem_dedup.mpr (List.mem_append_right _ (hvsq y hy))
  twp_apply twp_polyGcdVs eqv lev heqv hlev; twp_pures
  -- Evaluate `polyDiv eq le q g`
  let g := PolyGcd.gcdVs vs p q
  have hg_spec := (PolyGcd.gcdSpec_vs vs).1 p q hp_ov hq_ov
  have hg0 : g ≠ 0 := fun h => hq (zero_dvd_iff.mp (h ▸ hg_spec.2.2.1))
  twp_rec; twp_pures
  twp_apply twp_polyVars eqv heqv
  iintro %vsg1 %hvsg1
  twp_apply twp_polyVars eqv heqv
  iintro %vsq1 %hvsq1
  twp_apply twp_appendLists
  twp_apply twp_removeDupsList eqv _ (fun a b => triple_of_twp (heqv a b)) $$ [//] with -
  twp_pures
  let vs1 := (vsq1 ++ vsg1).dedup
  twp_apply twp_polyDivVs eqv lev heqv hlev
  -- Evaluate `polyDiv eq le p g`
  twp_rec; twp_pures
  twp_apply twp_polyVars eqv heqv
  iintro %vsg2 %hvsg2
  twp_apply twp_polyVars eqv heqv
  iintro %vsp2 %hvsp2
  twp_apply twp_appendLists
  twp_apply twp_removeDupsList eqv _ (fun a b => triple_of_twp (heqv a b)) $$ [//] with -
  twp_pures
  let vs2 := (vsp2 ++ vsg2).dedup
  twp_apply twp_polyDivVs eqv lev heqv hlev
  -- Now both quotients equal `divVs vs` because `g * q' = q` and `g * p' = p` and `Poly T` is a domain!
  have hq1_ov : PolyGcd.Over vs1 q :=
    PolyGcd.over_of_vars fun y hy => List.mem_dedup.mpr (List.mem_append_left _ (hvsq1 y hy))
  have hg1_ov : PolyGcd.Over vs1 g :=
    PolyGcd.over_of_vars fun y hy => List.mem_dedup.mpr (List.mem_append_right _ (hvsg1 y hy))
  have hp2_ov : PolyGcd.Over vs2 p :=
    PolyGcd.over_of_vars fun y hy => List.mem_dedup.mpr (List.mem_append_left _ (hvsp2 y hy))
  have hg2_ov : PolyGcd.Over vs2 g :=
    PolyGcd.over_of_vars fun y hy => List.mem_dedup.mpr (List.mem_append_right _ (hvsg2 y hy))
  have hq'_eq : PolyGcd.divVs vs1 q g = PolyGcd.divVs vs q g :=
    mul_left_cancel₀ hg0 <|
      ((PolyGcd.gcdSpec_vs vs1).2 q g hq1_ov hg1_ov hg0 hg_spec.2.2.1).trans
        ((PolyGcd.gcdSpec_vs vs).2 q g hq_ov hg_spec.1 hg0 hg_spec.2.2.1).symm
  have hp'_eq : PolyGcd.divVs vs2 p g = PolyGcd.divVs vs p g :=
    mul_left_cancel₀ hg0 <|
      ((PolyGcd.gcdSpec_vs vs2).2 p g hp2_ov hg2_ov hg0 hg_spec.2.1).trans
        ((PolyGcd.gcdSpec_vs vs).2 p g hp_ov hg_spec.1 hg0 hg_spec.2.1).symm
  rw [hq'_eq, hp'_eq]
  twp_apply twp_polyCancelWith eqv lev heqv hlev
  have hcan := PolyGcd.cancelVs_eq hp_ov hq_ov hq
  dsimp only [PolyGcd.cancelVs] at hcan
  rw [hcan]
  iexact H

end Proofs

end HL

end Cryptis
