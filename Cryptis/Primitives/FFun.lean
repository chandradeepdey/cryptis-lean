module

public import Mathlib.Data.Finsupp.Basic
public import Cryptis.Lib.FFun
public import Cryptis.Lib.List

/-! HeapLang implementations of finite-map operations on sorted association lists, specified
against Mathlib's `Finsupp` (`T →₀ S`).

Each operation is parameterized by closures for key equality (`eq`) and ordering (`le`), and by a
value equality test (`eqs`) used to drop bindings to the default value `0`. A finitely supported
function is encoded as `FFun.toSortedList m` (keys strictly increasing, values non-zero). -/

@[expose] public section

namespace Cryptis

open Iris Iris.HeapLang BI ProgramLogic

namespace HL

/-! ## Programs -/

@[rocq_alias cryptis.ffun_empty]
def ffunEmpty : Val := hl_val(none())

@[rocq_alias cryptis.ffun_lookup]
def ffunLookup : Val := hl_val%
  rec loop eq d k m :=
    match m with
    | none() => d
    | some(p) =>
      if eq k (fst(fst(p))) then snd(fst(p))
      else loop eq d k (snd(p))

@[rocq_alias cryptis.ffun_cons_nd]
def ffunConsNd : Val := hl_val%
  λ eq d k v l, if eq v d then l else some(((k, v), l))

@[rocq_alias cryptis.ffun_singleton]
def ffunSingleton : Val := hl_val%
  λ eq d k v, &ffunConsNd eq d k v (none())

@[rocq_alias cryptis.ffun_eq]
def ffunEq : Val := hl_val%
  λ eq eqs m1 m2,
    &eqList (λ p1 p2, eq (fst(p1)) (fst(p2)) && eqs (snd(p1)) (snd(p2))) m1 m2

@[rocq_alias cryptis.ffun_le]
def ffunLe : Val := hl_val%
  λ eq le eqs les m1 m2,
    &leqList
      (λ p1 p2, eq (fst(p1)) (fst(p2)) && eqs (snd(p1)) (snd(p2)))
      (λ p1 p2,
        if eq (fst(p1)) (fst(p2)) then les (snd(p1)) (snd(p2))
        else le (fst(p1)) (fst(p2)))
      m1 m2

@[rocq_alias cryptis.ffun_merge_loop]
def ffunMergeLoop : Val := hl_val%
  rec loop eq le cons f d1 d2 xs ys :=
    match xs with
    | none() =>
      (match ys with
       | none() => none()
       | some(q) =>
         cons (fst(fst(q))) (f d1 (snd(fst(q))))
           (loop eq le cons f d1 d2 (none()) (snd(q))))
    | some(p) =>
      (match ys with
       | none() =>
         cons (fst(fst(p))) (f (snd(fst(p))) d2)
           (loop eq le cons f d1 d2 (snd(p)) (none()))
       | some(q) =>
         let k1 := fst(fst(p));
         let k2 := fst(fst(q));
         if eq k1 k2 then
           cons k1 (f (snd(fst(p))) (snd(fst(q))))
             (loop eq le cons f d1 d2 (snd(p)) (snd(q)))
         else if le k1 k2 then
           cons k1 (f (snd(fst(p))) d2)
             (loop eq le cons f d1 d2 (snd(p)) ys)
         else
           cons k2 (f d1 (snd(fst(q))))
             (loop eq le cons f d1 d2 xs (snd(q))))

@[rocq_alias cryptis.ffun_merge]
def ffunMerge : Val := hl_val%
  λ eq le eqs f d1 d2 m1 m2,
    let d := f d1 d2;
    let cons := (λ k v l, &ffunConsNd eqs d k v l);
    &ffunMergeLoop eq le cons f d1 d2 m1 m2

@[rocq_alias cryptis.ffun_insert]
def ffunInsert : Val := hl_val%
  λ eq le eqs d k v m,
    &ffunMerge eq le eqs
      (λ a o, match o with | none() => a | some(b) => b)
      d (none()) m (some(((k, some(v)), none())))

@[rocq_alias cryptis.ffun_delete]
def ffunDelete : Val := hl_val%
  λ eq le eqs d k m, &ffunInsert eq le eqs d k d m

@[rocq_alias cryptis.ffun_map_loop]
def ffunMapLoop : Val := hl_val%
  rec loop cons f m :=
    match m with
    | none() => none()
    | some(p) => cons (fst(fst(p))) (f (snd(fst(p)))) (loop cons f (snd(p)))

@[rocq_alias cryptis.ffun_map]
def ffunMap : Val := hl_val%
  λ eqs f d m,
    let d' := f d;
    let cons := (λ k v l, &ffunConsNd eqs d' k v l);
    &ffunMapLoop cons f m

/-! ## Pure association-list helpers -/

section PureHelpers

variable {T : Type _} [LinearOrder T]

/-- Prepend `(k, v)` to an association list only if `v ≠ d`. -/
def consNd {S : Type _} [DecidableEq S] (d : S) (k : T) (v : S) (l : List (T × S)) :
    List (T × S) :=
  if v = d then l else (k, v) :: l

/-- Pure merge of two key-sorted association lists. -/
def mergeList {S₁ S₂ S : Type _} [DecidableEq S]
    (d₁ : S₁) (d₂ : S₂) (f : S₁ → S₂ → S) :
    List (T × S₁) → List (T × S₂) → List (T × S)
  | [], [] => []
  | [], (k, b) :: ys => consNd (f d₁ d₂) k (f d₁ b) (mergeList d₁ d₂ f [] ys)
  | (k, a) :: xs, [] => consNd (f d₁ d₂) k (f a d₂) (mergeList d₁ d₂ f xs [])
  | (k₁, a) :: xs, (k₂, b) :: ys =>
    if k₁ = k₂ then
      consNd (f d₁ d₂) k₁ (f a b) (mergeList d₁ d₂ f xs ys)
    else if k₁ ≤ k₂ then
      consNd (f d₁ d₂) k₁ (f a d₂) (mergeList d₁ d₂ f xs ((k₂, b) :: ys))
    else
      consNd (f d₁ d₂) k₂ (f d₁ b) (mergeList d₁ d₂ f ((k₁, a) :: xs) ys)

/-- Lookup in an association list with default `d`. -/
private def lookupList {S : Type _} (d : S) (k : T) : List (T × S) → S
  | [] => d
  | (k', v) :: l => if k = k' then v else lookupList d k l

private theorem lookupList_toSortedList {S : Type _} [Zero S] (m : T →₀ S) (k : T) :
    lookupList (0 : S) k (FFun.toSortedList m) = m k := by
  have haux : ∀ (l : List (T × S)),
      (∀ p ∈ l, m p.1 = p.2 ∧ p.2 ≠ 0) →
      (m k ≠ 0 → (k, m k) ∈ l) →
      lookupList (0 : S) k l = m k := by
    intro l
    induction l with
    | nil =>
      intro _ hmem
      by_cases h : m k = 0
      · exact h.symm
      · exact absurd (hmem h) (List.not_mem_nil)
    | cons p l ih =>
      intro hall hmem
      obtain ⟨k', v⟩ := p
      simp only [lookupList]
      by_cases hk : k = k'
      · subst hk
        simp only [ite_true]
        exact (hall (k, v) List.mem_cons_self).1.symm
      · simp only [hk, ite_false]
        apply ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
        intro hne
        rcases List.mem_cons.mp (hmem hne) with heq | htail
        · exact absurd (Prod.mk.inj heq).1 hk
        · exact htail
  exact haux _ (fun p hp => FFun.mem_toSortedList.mp hp)
    (fun hne => FFun.mem_toSortedList.mpr ⟨rfl, hne⟩)

private theorem toSortedList_eq_of_spec {S : Type _} [Zero S] (m : T →₀ S) (l : List (T × S))
    (hsort : (l.map Prod.fst).Pairwise (· < ·))
    (hspec : ∀ k v, (k, v) ∈ l ↔ m k = v ∧ v ≠ 0) :
    l = FFun.toSortedList m := by
  have hkeys : l.map Prod.fst = m.support.sort (· ≤ ·) := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h1 h2)
      (hsort.imp le_of_lt) (Finset.pairwise_sort m.support (· ≤ ·))
    rw [List.perm_ext_iff_of_nodup (hsort.imp ne_of_lt) (m.support.sort_nodup (· ≤ ·))]
    intro k
    simp only [List.mem_map, Prod.exists, Finset.mem_sort, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨_, v, hkv, rfl⟩
      exact (hspec _ v).mp hkv |>.2 |> fun hv => (hspec _ v).mp hkv |>.1 ▸ hv
    · intro hne
      exact ⟨k, m k, (hspec k (m k)).mpr ⟨rfl, hne⟩, rfl⟩
  have hmap : l = (l.map Prod.fst).map (fun k => (k, m k)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id l]
    apply List.map_congr_left
    rintro ⟨k, v⟩ hkv
    exact Prod.ext rfl ((hspec k v).mp hkv).1.symm
  rw [hmap, hkeys]
  rfl

private theorem pairwise_consNd {S : Type _} [DecidableEq S] (d : S) (k : T) (v : S)
    {l : List (T × S)} (h : (l.map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ l, k < p.1) :
    ((consNd d k v l).map Prod.fst).Pairwise (· < ·) := by
  unfold consNd
  split_ifs
  · exact h
  · simp only [List.map_cons, List.pairwise_cons]
    exact ⟨fun k' hk' => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk'
      exact hlt p hp, h⟩

omit [LinearOrder T] in
private theorem mem_consNd_iff {S : Type _} [DecidableEq S] (d : S) (k : T) (v : S)
    (l : List (T × S)) (k' : T) (v' : S) :
    (k', v') ∈ consNd d k v l ↔ ((k' = k ∧ v' = v ∧ v ≠ d) ∨ (k', v') ∈ l) := by
  unfold consNd
  split_ifs with hv
  · simp [hv]
  · simp [hv]

private theorem mergeList_props {S₁ S₂ S : Type _} [DecidableEq S]
    (d₁ : S₁) (d₂ : S₂) (f : S₁ → S₂ → S)
    (xs : List (T × S₁)) (ys : List (T × S₂))
    (hxs : (xs.map Prod.fst).Pairwise (· < ·))
    (hys : (ys.map Prod.fst).Pairwise (· < ·)) :
    ((mergeList d₁ d₂ f xs ys).map Prod.fst).Pairwise (· < ·) ∧
    (∀ p ∈ mergeList d₁ d₂ f xs ys,
      (∃ p₁ ∈ xs, p₁.1 = p.1) ∨ (∃ p₂ ∈ ys, p₂.1 = p.1)) ∧
    (∀ k v, (k, v) ∈ mergeList d₁ d₂ f xs ys ↔
      f (lookupList d₁ k xs) (lookupList d₂ k ys) = v ∧ v ≠ f d₁ d₂) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil =>
      refine ⟨by simp [mergeList], fun _ h => by simp [mergeList] at h, fun k v => ?_⟩
      simp [mergeList, lookupList, eq_comm]
    | cons q ys ihy =>
      obtain ⟨k₂, b⟩ := q
      rw [List.map_cons, List.pairwise_cons] at hys
      obtain ⟨hsort, hdom, hmem⟩ := ihy hys.2
      have hlt : ∀ p ∈ mergeList d₁ d₂ f [] ys, k₂ < p.1 := by
        intro p hp
        rcases hdom p hp with ⟨_, h1, _⟩ | ⟨p₂, hp₂, hEq⟩
        · cases h1
        · rw [← hEq]; exact hys.1 p₂.1 (List.mem_map_of_mem hp₂)
      simp only [mergeList]
      refine ⟨pairwise_consNd _ _ _ hsort hlt, ?_, ?_⟩
      · rintro ⟨k', v'⟩ hp
        rw [mem_consNd_iff] at hp
        rcases hp with ⟨hk', hv', _⟩ | hp
        · rw [hk', hv']; exact .inr ⟨(k₂, b), List.mem_cons_self, rfl⟩
        · rcases hdom (k', v') hp with ⟨_, h1, _⟩ | ⟨p₂, hp₂, hEq⟩
          · cases h1
          · exact .inr ⟨p₂, List.mem_cons_of_mem _ hp₂, hEq⟩
      · intro k v
        rw [mem_consNd_iff]
        simp only [lookupList]
        by_cases hk : k = k₂
        · subst hk
          have hnot : (k, v) ∉ mergeList d₁ d₂ f [] ys := fun h => lt_irrefl k (hlt (k, v) h)
          simp only [hnot, _root_.or_false, _root_.true_and, ite_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.symm ▸ h2⟩⟩
        · rw [hmem]; simp [hk, lookupList]
  | cons p xs ihx =>
    obtain ⟨k₁, a⟩ := p
    rw [List.map_cons, List.pairwise_cons] at hxs
    induction ys with
    | nil =>
      obtain ⟨hsort, hdom, hmem⟩ := ihx [] hxs.2 List.Pairwise.nil
      have hlt : ∀ q ∈ mergeList d₁ d₂ f xs [], k₁ < q.1 := by
        intro q hq
        rcases hdom q hq with ⟨p₁, hp₁, hEq⟩ | ⟨_, h2, _⟩
        · rw [← hEq]; exact hxs.1 p₁.1 (List.mem_map_of_mem hp₁)
        · cases h2
      simp only [mergeList]
      refine ⟨pairwise_consNd _ _ _ hsort hlt, ?_, ?_⟩
      · rintro ⟨k', v'⟩ hq
        rw [mem_consNd_iff] at hq
        rcases hq with ⟨hk', hv', _⟩ | hq
        · rw [hk', hv']; exact .inl ⟨(k₁, a), List.mem_cons_self, rfl⟩
        · rcases hdom (k', v') hq with ⟨p₁, hp₁, hEq⟩ | ⟨_, h2, _⟩
          · exact .inl ⟨p₁, List.mem_cons_of_mem _ hp₁, hEq⟩
          · cases h2
      · intro k v
        rw [mem_consNd_iff]
        simp only [lookupList]
        by_cases hk : k = k₁
        · subst hk
          have hnot : (k, v) ∉ mergeList d₁ d₂ f xs [] := fun h => lt_irrefl k (hlt (k, v) h)
          simp only [hnot, _root_.or_false, _root_.true_and, ite_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.symm ▸ h2⟩⟩
        · rw [hmem]; simp [hk, lookupList]
    | cons q ys ihy =>
      obtain ⟨k₂, b⟩ := q
      have hys' := hys
      rw [List.map_cons, List.pairwise_cons] at hys'
      simp only [mergeList]
      by_cases h12 : k₁ = k₂
      · subst h12
        simp only [ite_true]
        obtain ⟨hsort, hdom, hmem⟩ := ihx ys hxs.2 hys'.2
        have hlt : ∀ r ∈ mergeList d₁ d₂ f xs ys, k₁ < r.1 := by
          intro r hr
          rcases hdom r hr with ⟨p₁, hp₁, hEq⟩ | ⟨p₂, hp₂, hEq⟩
          · rw [← hEq]; exact hxs.1 p₁.1 (List.mem_map_of_mem hp₁)
          · rw [← hEq]; exact hys'.1 p₂.1 (List.mem_map_of_mem hp₂)
        refine ⟨pairwise_consNd _ _ _ hsort hlt, ?_, ?_⟩
        · rintro ⟨k', v'⟩ hr
          rw [mem_consNd_iff] at hr
          rcases hr with ⟨hk', hv', _⟩ | hr
          · rw [hk', hv']; exact .inl ⟨(k₁, a), List.mem_cons_self, rfl⟩
          · rcases hdom (k', v') hr with ⟨p₁, hp₁, hEq⟩ | ⟨p₂, hp₂, hEq⟩
            · exact .inl ⟨p₁, List.mem_cons_of_mem _ hp₁, hEq⟩
            · exact .inr ⟨p₂, List.mem_cons_of_mem _ hp₂, hEq⟩
        · intro k v
          rw [mem_consNd_iff]
          simp only [lookupList]
          by_cases hk : k = k₁
          · subst hk
            have hnot : (k, v) ∉ mergeList d₁ d₂ f xs ys := fun h => lt_irrefl k (hlt (k, v) h)
            simp only [hnot, _root_.or_false, _root_.true_and, ite_true]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.symm ▸ h2⟩⟩
          · rw [hmem]; simp [hk]
      · simp only [h12, ite_false]
        by_cases hle : k₁ ≤ k₂
        · have hlt12 : k₁ < k₂ := lt_of_le_of_ne hle h12
          simp only [hle, ite_true]
          obtain ⟨hsort, hdom, hmem⟩ := ihx ((k₂, b) :: ys) hxs.2 hys
          have hlt : ∀ r ∈ mergeList d₁ d₂ f xs ((k₂, b) :: ys), k₁ < r.1 := by
            intro r hr
            rcases hdom r hr with ⟨p₁, hp₁, hEq⟩ | ⟨p₂, hp₂, hEq⟩
            · rw [← hEq]; exact hxs.1 p₁.1 (List.mem_map_of_mem hp₁)
            · rw [← hEq]
              rcases List.mem_cons.mp hp₂ with rfl | hp₂
              · exact hlt12
              · exact lt_trans hlt12 (hys'.1 p₂.1 (List.mem_map_of_mem hp₂))
          refine ⟨pairwise_consNd _ _ _ hsort hlt, ?_, ?_⟩
          · rintro ⟨k', v'⟩ hr
            rw [mem_consNd_iff] at hr
            rcases hr with ⟨hk', hv', _⟩ | hr
            · rw [hk', hv']; exact .inl ⟨(k₁, a), List.mem_cons_self, rfl⟩
            · rcases hdom (k', v') hr with ⟨p₁, hp₁, hEq⟩ | ⟨p₂, hp₂, hEq⟩
              · exact .inl ⟨p₁, List.mem_cons_of_mem _ hp₁, hEq⟩
              · exact .inr ⟨p₂, hp₂, hEq⟩
          · intro k v
            rw [mem_consNd_iff]
            simp only [lookupList]
            by_cases hk : k = k₁
            · subst hk
              have hnot : (k, v) ∉ mergeList d₁ d₂ f xs ((k₂, b) :: ys) :=
                fun h => lt_irrefl k (hlt (k, v) h)
              have hlookupY : lookupList d₂ k ys = d₂ := by
                have hneY : ∀ p₂ ∈ ys, k ≠ p₂.1 := fun p₂ hp₂ =>
                  ne_of_lt (lt_trans hlt12 (hys'.1 p₂.1 (List.mem_map_of_mem hp₂)))
                clear hsort hdom hmem hlt hnot hxs hys hys' ihx ihy
                induction ys with
                | nil => rfl
                | cons r ys ih =>
                  simp only [lookupList, hneY r List.mem_cons_self, ite_false]
                  exact ih fun p₂ hp₂ => hneY p₂ (List.mem_cons_of_mem _ hp₂)
              simp only [hnot, h12, hlookupY, _root_.or_false, _root_.true_and, ite_true, ite_false]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.symm ▸ h2⟩⟩
            · rw [hmem]; simp [hk, lookupList]
        · have hlt21 : k₂ < k₁ := lt_of_not_ge hle
          simp only [hle, ite_false]
          obtain ⟨hsort, hdom, hmem⟩ := ihy hys'.2
          have hlt : ∀ r ∈ mergeList d₁ d₂ f ((k₁, a) :: xs) ys, k₂ < r.1 := by
            intro r hr
            rcases hdom r hr with ⟨p₁, hp₁, hEq⟩ | ⟨p₂, hp₂, hEq⟩
            · rw [← hEq]
              rcases List.mem_cons.mp hp₁ with rfl | hp₁
              · exact hlt21
              · exact lt_trans hlt21 (hxs.1 p₁.1 (List.mem_map_of_mem hp₁))
            · rw [← hEq]; exact hys'.1 p₂.1 (List.mem_map_of_mem hp₂)
          refine ⟨pairwise_consNd _ _ _ hsort hlt, ?_, ?_⟩
          · rintro ⟨k', v'⟩ hr
            rw [mem_consNd_iff] at hr
            rcases hr with ⟨hk', hv', _⟩ | hr
            · rw [hk', hv']
              exact .inr ⟨(k₂, b), List.mem_cons_self, rfl⟩
            · rcases hdom (k', v') hr with ⟨p₁, hp₁, hEq⟩ | ⟨p₂, hp₂, hEq⟩
              · exact .inl ⟨p₁, hp₁, hEq⟩
              · exact .inr ⟨p₂, List.mem_cons_of_mem _ hp₂, hEq⟩
          · intro k v
            rw [mem_consNd_iff]
            simp only [lookupList]
            by_cases hk : k = k₂
            · subst hk
              have hnot : (k, v) ∉ mergeList d₁ d₂ f ((k₁, a) :: xs) ys :=
                fun h => lt_irrefl k (hlt (k, v) h)
              have hlookupX : lookupList d₁ k xs = d₁ := by
                have hneX : ∀ p₁ ∈ xs, k ≠ p₁.1 := fun p₁ hp₁ =>
                  ne_of_lt (lt_trans hlt21 (hxs.1 p₁.1 (List.mem_map_of_mem hp₁)))
                clear hsort hdom hmem hlt hnot hxs hys hys' ihx ihy
                induction xs with
                | nil => rfl
                | cons r xs ih =>
                  simp only [lookupList, hneX r List.mem_cons_self, ite_false]
                  exact ih fun p₁ hp₁ => hneX p₁ (List.mem_cons_of_mem _ hp₁)
              simp only [hnot, Ne.symm h12, hlookupX, _root_.or_false, _root_.true_and, ite_true, ite_false]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.symm ▸ h2⟩⟩
            · rw [hmem]; simp [hk, lookupList]

private theorem mergeList_zipWith {S₁ S₂ S : Type _} [Zero S₁] [Zero S₂] [Zero S] [DecidableEq S]
    (f : S₁ → S₂ → S) (hf : f 0 0 = 0) (m₁ : T →₀ S₁) (m₂ : T →₀ S₂) :
    mergeList (0 : S₁) (0 : S₂) f (FFun.toSortedList m₁) (FFun.toSortedList m₂) =
      FFun.toSortedList (Finsupp.zipWith f hf m₁ m₂) := by
  obtain ⟨hsort, _, hmem⟩ :=
    mergeList_props (0 : S₁) (0 : S₂) f (FFun.toSortedList m₁) (FFun.toSortedList m₂)
      (FFun.pairwise_keys_toSortedList m₁) (FFun.pairwise_keys_toSortedList m₂)
  apply toSortedList_eq_of_spec _ _ hsort
  intro k v
  rw [hmem, lookupList_toSortedList, lookupList_toSortedList, hf, Finsupp.zipWith_apply]

private theorem mergeList_update {S : Type _} [Zero S] [DecidableEq S]
    (k : T) (v : S) (m : T →₀ S) :
    mergeList (0 : S) (none : Option S) (fun a o => o.getD a) (FFun.toSortedList m) [(k, some v)] =
      FFun.toSortedList (m.update k v) := by
  obtain ⟨hsort, _, hmem⟩ :=
    mergeList_props (0 : S) (none : Option S) (fun a o => o.getD a)
      (FFun.toSortedList m) [(k, some v)]
      (FFun.pairwise_keys_toSortedList m) (by simp)
  apply toSortedList_eq_of_spec _ _ hsort
  intro k' v'
  rw [hmem, lookupList_toSortedList]
  simp only [lookupList, Option.getD_none, Finsupp.coe_update, Function.update]
  by_cases hk : k' = k <;> simp [hk]

private theorem mergeList_mapRange {S₁ S₂ : Type _} [Zero S₁] [Zero S₂] [DecidableEq S₂]
    (f : S₁ → S₂) (hf : f 0 = 0) (m : T →₀ S₁) :
    mergeList (0 : S₁) () (fun a _ => f a) (FFun.toSortedList m) [] =
      FFun.toSortedList (m.mapRange f hf) := by
  obtain ⟨hsort, _, hmem⟩ :=
    mergeList_props (0 : S₁) () (fun a _ => f a)
      (FFun.toSortedList m) []
      (FFun.pairwise_keys_toSortedList m) List.Pairwise.nil
  apply toSortedList_eq_of_spec _ _ hsort
  intro k v
  rw [hmem, lookupList_toSortedList, hf, Finsupp.mapRange_apply]

end PureHelpers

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

@[rocq_alias cryptis.ffun_emptyE]
theorem ffunEmpty_eq {S : Type _} [Zero S] [Encode S] :
    ffunEmpty = encode (0 : T →₀ S) := by
  simp [ffunEmpty, FFun.encode_eq]

section Basic

variable {S : Type _} [Encode S] [Zero S] [DecidableEq S] (eqsv : Val)
  (heqsv : ∀ (x y : S) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqsv &(encode x) &(encode y)) @ s; E [{ Ψ }])

omit [DecidableEq S] in
include heqv in
@[rocq_alias cryptis.twp_ffun_lookup]
theorem twp_ffunLookup (k : T) (m : T →₀ S) (Ψ : Val → IProp GF) :
    Ψ (encode (m k)) ⊢
      WP hl(&ffunLookup &eqv &(encode (0 : S)) &(encode k) &(encode m)) @ s; E [{ Ψ }] := by
  rw [FFun.encode_eq, ← lookupList_toSortedList]
  generalize FFun.toSortedList m = l
  induction l generalizing Ψ with
  | nil =>
    iintro H
    simp only [encode_nil, lookupList]
    twp_rec; twp_pures; iexact H
  | cons p l ih =>
    obtain ⟨k', v⟩ := p
    simp only [encode_cons, encode_pair, lookupList]
    by_cases h : k = k'
    · simp only [h, ite_true]
      iintro H
      twp_rec; twp_pures
      twp_apply heqv
      simp only [decide_true]
      twp_pures; iexact H
    · simp only [h, ite_false]
      iintro H
      twp_rec; twp_pures
      twp_apply heqv
      simp only [h, decide_false]
      twp_pures
      twp_apply ih
      iexact H

omit [LinearOrder T] [Zero S] in
include heqsv in
@[rocq_alias cryptis.twp_ffun_cons_nd]
theorem twp_ffunConsNd (d : S) (k : T) (v : S) (l : List (T × S)) (Ψ : Val → IProp GF) :
    Ψ (encode (consNd d k v l)) ⊢
      WP hl(&ffunConsNd &eqsv &(encode d) &(encode k) &(encode v) &(encode l)) @ s; E [{ Ψ }] := by
  unfold consNd
  by_cases h : v = d
  · simp only [h, ite_true]
    iintro H
    twp_rec; twp_pures
    twp_apply heqsv
    simp only [decide_true]
    twp_pures; iexact H
  · simp only [h, ite_false, encode_cons, encode_pair]
    iintro H
    twp_rec; twp_pures
    twp_apply heqsv
    simp only [h, decide_false]
    twp_pures; iexact H

include heqsv in
@[rocq_alias cryptis.twp_ffun_singleton]
theorem twp_ffunSingleton (k : T) (v : S) (Ψ : Val → IProp GF) :
    Ψ (encode (Finsupp.single k v)) ⊢
      WP hl(&ffunSingleton &eqsv &(encode (0 : S)) &(encode k) &(encode v)) @ s; E [{ Ψ }] := by
  have heq : FFun.toSortedList (Finsupp.single k v) = consNd (0 : S) k v [] := by
    rw [FFun.toSortedList_single]; rfl
  rw [FFun.encode_eq, heq]
  iintro H
  twp_rec; twp_pures
  rw [show hl_val(none()) = encode ([] : List (T × S)) from rfl]
  twp_apply twp_ffunConsNd eqsv heqsv
  iexact H

include heqv heqsv in
@[rocq_alias cryptis.twp_ffun_eq]
theorem twp_ffunEq (m₁ m₂ : T →₀ S) (Ψ : Val → IProp GF) :
    Ψ hl_val(#(decide (m₁ = m₂))) ⊢
      WP hl(&ffunEq &eqv &eqsv &(encode m₁) &(encode m₂)) @ s; E [{ Ψ }] := by
  have heq : decide (m₁ = m₂) = decide (FFun.toSortedList m₁ = FFun.toSortedList m₂) :=
    decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => FFun.toSortedList_injective h⟩
  rw [heq, FFun.encode_eq m₁, FFun.encode_eq m₂]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_eqList _ (FFun.toSortedList m₁) (FFun.toSortedList m₂) _ (fun p₁ _ p₂ Φ => by
    obtain ⟨k₁, v₁⟩ := p₁
    obtain ⟨k₂, v₂⟩ := p₂
    rw [encode_pair, encode_pair]
    iintro HΦ
    twp_pures
    twp_apply heqv
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [decide_true]
      twp_pures
      twp_apply heqsv
      have hv : decide (v₁ = v₂) = decide ((k₁, v₁) = (k₁, v₂)) := by simp
      rw [hv]; iexact HΦ
    · simp only [hk, decide_false]
      twp_pures
      have hne : decide ((k₁, v₁) = (k₂, v₂)) = false := by simp [hk]
      rw [hne]; iexact HΦ)
  iexact H

end Basic

section Merge

variable {S₁ S₂ S : Type _} [Encode S₁] [Encode S₂] [Encode S] [DecidableEq S]

include heqv hlev in
private theorem twp_ffunMergeLoop (d₁ : S₁) (d₂ : S₂) (f : S₁ → S₂ → S) (fv consv : Val)
    (hfv : ∀ (a : S₁) (b : S₂) (Ψ : Val → IProp GF),
      Ψ (encode (f a b)) ⊢ WP hl(&fv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (hconsv : ∀ (k : T) (v : S) (l : List (T × S)) (Ψ : Val → IProp GF),
      Ψ (encode (consNd (f d₁ d₂) k v l)) ⊢
        WP hl(&consv &(encode k) &(encode v) &(encode l)) @ s; E [{ Ψ }])
    (xs : List (T × S₁)) (ys : List (T × S₂)) (Ψ : Val → IProp GF) :
    Ψ (encode (mergeList d₁ d₂ f xs ys)) ⊢
      WP hl(&ffunMergeLoop &eqv &lev &consv &fv &(encode d₁) &(encode d₂) &(encode xs) &(encode ys))
        @ s; E [{ Ψ }] := by
  induction xs generalizing ys Ψ with
  | nil =>
    induction ys generalizing Ψ with
    | nil =>
      simp only [encode_nil, mergeList]
      iintro H
      twp_rec; twp_pures; iexact H
    | cons q ys ihy =>
      obtain ⟨k₂, b⟩ := q
      simp only [encode_nil, encode_cons, encode_pair, mergeList]
      iintro H
      twp_rec; twp_pures
      rw [show hl_val(none()) = encode ([] : List (T × S₁)) from rfl]
      twp_apply ihy; twp_pures
      twp_apply hfv; twp_pures
      twp_apply hconsv
      iexact H
  | cons p xs ihx =>
    obtain ⟨k₁, a⟩ := p
    induction ys generalizing Ψ with
    | nil =>
      simp only [encode_nil, encode_cons, encode_pair, mergeList]
      iintro H
      twp_rec; twp_pures
      rw [show hl_val(none()) = encode ([] : List (T × S₂)) from rfl]
      twp_apply ihx; twp_pures
      twp_apply hfv; twp_pures
      twp_apply hconsv
      iexact H
    | cons q ys ihy =>
      obtain ⟨k₂, b⟩ := q
      simp only [encode_cons, encode_pair, mergeList]
      by_cases h12 : k₁ = k₂
      · simp only [h12, ite_true]
        iintro H
        twp_rec; twp_pures
        twp_apply heqv
        simp only [decide_true]
        twp_pures
        twp_apply ihx; twp_pures
        twp_apply hfv
        twp_apply hconsv
        iexact H
      · simp only [h12, ite_false]
        by_cases hle : k₁ ≤ k₂
        · have hcmp : (compare k₁ k₂).isLE = true := by
            rcases lt_or_eq_of_le hle with h | h
            · simp [compare_lt_iff_lt.mpr h]
            · exact absurd h h12
          simp only [hle, ite_true]
          iintro H
          twp_rec; twp_pures
          twp_apply heqv
          simp only [h12, decide_false]
          twp_pures
          twp_apply hlev
          simp only [hcmp]
          twp_pures
          rw [show hl_val(some(((&(encode k₂), &(encode b)), &(encode ys)))) =
              encode ((k₂, b) :: ys) by rw [encode_cons, encode_pair]]
          twp_apply ihx; twp_pures
          twp_apply hfv
          twp_apply hconsv
          iexact H
        · have hcmp : (compare k₁ k₂).isLE = false := by
            have : k₂ < k₁ := lt_of_not_ge hle
            simp [compare_gt_iff_gt.mpr this]
          simp only [hle, ite_false]
          iintro H
          twp_rec; twp_pures
          twp_apply heqv
          simp only [h12, decide_false]
          twp_pures
          twp_apply hlev
          simp only [hcmp]
          twp_pures
          rw [show hl_val(some(((&(encode k₁), &(encode a)), &(encode xs)))) =
              encode ((k₁, a) :: xs) by rw [encode_cons, encode_pair]]
          twp_apply ihy; twp_pures
          twp_apply hfv
          twp_apply hconsv
          iexact H

include heqv hlev in
theorem twp_ffunMerge_list (d₁ : S₁) (d₂ : S₂) (eqsv : Val)
    (heqsv : ∀ (x y : S) (Ψ : Val → IProp GF),
      Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqsv &(encode x) &(encode y)) @ s; E [{ Ψ }])
    (f : S₁ → S₂ → S) (fv : Val)
    (hfv : ∀ (a : S₁) (b : S₂) (Ψ : Val → IProp GF),
      Ψ (encode (f a b)) ⊢ WP hl(&fv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (xs : List (T × S₁)) (ys : List (T × S₂)) (Ψ : Val → IProp GF) :
    Ψ (encode (mergeList d₁ d₂ f xs ys)) ⊢
      WP hl(&ffunMerge &eqv &lev &eqsv &fv &(encode d₁) &(encode d₂) &(encode xs) &(encode ys))
        @ s; E [{ Ψ }] := by
  iintro H
  twp_rec; twp_pures
  twp_apply hfv; twp_pures
  twp_apply twp_ffunMergeLoop eqv lev heqv hlev d₁ d₂ f fv _ hfv (fun k v l Φ => by
    iintro HΦ; twp_pures; twp_apply twp_ffunConsNd eqsv heqsv; iexact HΦ)
  iexact H

include heqv hlev in
@[rocq_alias cryptis.twp_ffun_merge]
theorem twp_ffunMerge [Zero S₁] [Zero S₂] [Zero S] (eqsv : Val)
    (heqsv : ∀ (x y : S) (Ψ : Val → IProp GF),
      Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqsv &(encode x) &(encode y)) @ s; E [{ Ψ }])
    (f : S₁ → S₂ → S) (hf : f 0 0 = 0) (fv : Val)
    (hfv : ∀ (a : S₁) (b : S₂) (Ψ : Val → IProp GF),
      Ψ (encode (f a b)) ⊢ WP hl(&fv &(encode a) &(encode b)) @ s; E [{ Ψ }])
    (m₁ : T →₀ S₁) (m₂ : T →₀ S₂) (Ψ : Val → IProp GF) :
    Ψ (encode (Finsupp.zipWith f hf m₁ m₂)) ⊢
      WP hl(&ffunMerge &eqv &lev &eqsv &fv &(encode (0 : S₁)) &(encode (0 : S₂))
        &(encode m₁) &(encode m₂)) @ s; E [{ Ψ }] := by
  rw [FFun.encode_eq (Finsupp.zipWith f hf m₁ m₂), ← mergeList_zipWith f hf m₁ m₂,
      FFun.encode_eq m₁, FFun.encode_eq m₂]
  exact twp_ffunMerge_list eqv lev heqv hlev 0 0 eqsv heqsv f fv hfv _ _ Ψ

end Merge

section Insert

variable {S : Type _} [Encode S] [Zero S] [DecidableEq S] (eqsv : Val)
  (heqsv : ∀ (x y : S) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqsv &(encode x) &(encode y)) @ s; E [{ Ψ }])

include heqv hlev heqsv in
@[rocq_alias cryptis.twp_ffun_insert]
theorem twp_ffunInsert (k : T) (v : S) (m : T →₀ S) (Ψ : Val → IProp GF) :
    Ψ (encode (m.update k v)) ⊢
      WP hl(&ffunInsert &eqv &lev &eqsv &(encode (0 : S)) &(encode k) &(encode v) &(encode m))
        @ s; E [{ Ψ }] := by
  rw [FFun.encode_eq (m.update k v), ← mergeList_update k v m, FFun.encode_eq m]
  iintro H
  twp_rec; twp_pures
  rw [show hl_val(some(((&(encode k), some(&(encode v))), none()))) =
      encode ([(k, some v)] : List (T × Option S)) by
    rw [encode_cons, encode_nil, encode_pair, encode_some]]
  rw [show hl_val(none()) = encode (none : Option S) from rfl]
  twp_apply twp_ffunMerge_list eqv lev heqv hlev (0 : S) (none : Option S) eqsv heqsv
    (fun a o => o.getD a) _ (fun a o Φ => by
      cases o with
      | none => simp only [Option.getD_none, encode_none]; iintro HΦ; twp_pures; imodintro; iexact HΦ
      | some b => simp only [Option.getD_some, encode_some]; iintro HΦ; twp_pures; imodintro; iexact HΦ)
  iexact H

include heqv hlev heqsv in
@[rocq_alias cryptis.twp_ffun_delete]
theorem twp_ffunDelete (k : T) (m : T →₀ S) (Ψ : Val → IProp GF) :
    Ψ (encode (m.erase k)) ⊢
      WP hl(&ffunDelete &eqv &lev &eqsv &(encode (0 : S)) &(encode k) &(encode m))
        @ s; E [{ Ψ }] := by
  have heq : m.erase k = m.update k 0 := by
    ext k'
    by_cases h : k' = k <;> simp [h, Finsupp.erase_ne]
  rw [heq]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_ffunInsert eqv lev heqv hlev eqsv heqsv
  iexact H

end Insert

section Map

variable {S₁ S₂ : Type _} [Encode S₁] [Encode S₂] [Zero S₁] [Zero S₂] [DecidableEq S₂]
variable (eqsv : Val)
  (heqsv : ∀ (x y : S₂) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqsv &(encode x) &(encode y)) @ s; E [{ Ψ }])

omit [Zero S₂] in
private theorem twp_ffunMapLoop (f : S₁ → S₂) (fv consv : Val)
    (hfv : ∀ (a : S₁) (Ψ : Val → IProp GF), Ψ (encode (f a)) ⊢ WP hl(&fv &(encode a)) @ s; E [{ Ψ }])
    (hconsv : ∀ (k : T) (v : S₂) (l : List (T × S₂)) (Ψ : Val → IProp GF),
      Ψ (encode (consNd (f 0) k v l)) ⊢
        WP hl(&consv &(encode k) &(encode v) &(encode l)) @ s; E [{ Ψ }])
    (xs : List (T × S₁)) (Ψ : Val → IProp GF) :
    Ψ (encode (mergeList (0 : S₁) () (fun a _ => f a) xs [])) ⊢
      WP hl(&ffunMapLoop &consv &fv &(encode xs)) @ s; E [{ Ψ }] := by
  induction xs generalizing Ψ with
  | nil =>
    simp only [encode_nil, mergeList]
    iintro H
    twp_rec; twp_pures; iexact H
  | cons p xs ih =>
    obtain ⟨k, a⟩ := p
    simp only [encode_cons, encode_pair, mergeList]
    iintro H
    twp_rec; twp_pures
    twp_apply ih; twp_pures
    twp_apply hfv; twp_pures
    twp_apply hconsv
    iexact H

include heqsv in
@[rocq_alias cryptis.twp_ffun_map]
theorem twp_ffunMap (f : S₁ → S₂) (hf : f 0 = 0) (fv : Val)
    (hfv : ∀ (a : S₁) (Ψ : Val → IProp GF), Ψ (encode (f a)) ⊢ WP hl(&fv &(encode a)) @ s; E [{ Ψ }])
    (m : T →₀ S₁) (Ψ : Val → IProp GF) :
    Ψ (encode (m.mapRange f hf)) ⊢
      WP hl(&ffunMap &eqsv &fv &(encode (0 : S₁)) &(encode m)) @ s; E [{ Ψ }] := by
  rw [FFun.encode_eq (m.mapRange f hf), ← mergeList_mapRange f hf m, FFun.encode_eq m]
  iintro H
  twp_rec; twp_pures
  twp_apply hfv; twp_pures
  twp_apply twp_ffunMapLoop f fv _ hfv (fun k v l Φ => by
    iintro HΦ; twp_pures; twp_apply twp_ffunConsNd eqsv heqsv; iexact HΦ)
  iexact H

end Map

section Lexico

variable {S : Type _} [Encode S] [Zero S] [Ord S] [Std.TransOrd S] [Std.LawfulEqOrd S] [DecidableEq S]
variable (eqsv lesv : Val)
  (heqsv : ∀ (x y : S) (Ψ : Val → IProp GF),
    Ψ hl_val(#(decide (x = y))) ⊢ WP hl(&eqsv &(encode x) &(encode y)) @ s; E [{ Ψ }])
  (hlesv : ∀ (x y : S) (Ψ : Val → IProp GF),
    Ψ hl_val(#((compare x y).isLE)) ⊢ WP hl(&lesv &(encode x) &(encode y)) @ s; E [{ Ψ }])

local instance : Ord (T × S) := lexOrd
local instance : Std.LawfulEqOrd (T × S) where
  eq_of_compare {a b} h := by
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨b₁, b₂⟩ := b
    simp only [compare, compareLex, compareOn] at h
    cases hc : compare a₁ b₁ with
    | lt => simp [hc] at h
    | gt => simp [hc] at h
    | eq =>
      simp [hc] at h
      exact Prod.ext (Std.LawfulEqCmp.eq_of_compare hc) h

omit [Std.TransOrd S] in
include heqv hlev heqsv hlesv in
@[rocq_alias cryptis.twp_ffun_le]
theorem twp_ffunLe (m₁ m₂ : T →₀ S) (Ψ : Val → IProp GF) :
    Ψ hl_val(#((compare (FFun.toSortedList m₁) (FFun.toSortedList m₂)).isLE)) ⊢
      WP hl(&ffunLe &eqv &lev &eqsv &lesv &(encode m₁) &(encode m₂)) @ s; E [{ Ψ }] := by
  have hfeq (p₁ p₂ : T × S) :
      [{ True }] hl(v(λ p1 p2, &eqv (fst(p1)) (fst(p2)) && &eqsv (snd(p1)) (snd(p2)))
        &(encode p₁) &(encode p₂)) @ s; E
        [{ RET hl_val(#(decide (p₁ = p₂))); True }] := by
    obtain ⟨k₁, v₁⟩ := p₁
    obtain ⟨k₂, v₂⟩ := p₂
    iintro %Φ - HΦ
    rw [encode_pair, encode_pair]
    twp_pures
    twp_apply heqv
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [decide_true]
      twp_pures
      twp_apply heqsv
      have hv : decide (v₁ = v₂) = decide ((k₁, v₁) = (k₁, v₂)) := by simp
      rw [hv]; iapply HΦ $$ [//]
    · simp only [hk, decide_false]
      twp_pures
      have hne : decide ((k₁, v₁) = (k₂, v₂)) = false := by simp [hk]
      rw [hne]; iapply HΦ $$ [//]
  have hfle (p₁ : T × S) (_ : p₁ ∈ FFun.toSortedList m₁) (p₂ : T × S) :
      [{ True }] hl(v(λ p1 p2,
        if &eqv (fst(p1)) (fst(p2)) then &lesv (snd(p1)) (snd(p2))
        else &lev (fst(p1)) (fst(p2))) &(encode p₁) &(encode p₂)) @ s; E
        [{ RET hl_val(#((compare p₁ p₂).isLE)); True }] := by
    obtain ⟨k₁, v₁⟩ := p₁
    obtain ⟨k₂, v₂⟩ := p₂
    iintro %Φ - HΦ
    rw [encode_pair, encode_pair]
    twp_pures
    twp_apply heqv
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [decide_true]
      twp_pures
      twp_apply hlesv
      have hcmp : (compare v₁ v₂).isLE = (compare (k₁, v₁) (k₁, v₂)).isLE := by
        simp [compare, compareLex, compareOn]
      rw [hcmp]; iapply HΦ $$ [//]
    · simp only [hk, decide_false]
      twp_pures
      twp_apply hlev
      have hcmp : (compare k₁ k₂).isLE = (compare (k₁, v₁) (k₂, v₂)).isLE := by
        simp only [compare, compareLex, compareOn]
        cases hc : compare k₁ k₂ with
        | lt => rfl
        | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare hc) hk
        | gt => rfl
      rw [hcmp]; iapply HΦ $$ [//]
  rw [FFun.encode_eq m₁, FFun.encode_eq m₂]
  iintro H
  twp_rec; twp_pures
  twp_apply twp_leqList _ _ (FFun.toSortedList m₁) (FFun.toSortedList m₂) hfeq hfle $$ [//] with -
  iexact H

end Lexico

end Proofs

end HL

end Cryptis
