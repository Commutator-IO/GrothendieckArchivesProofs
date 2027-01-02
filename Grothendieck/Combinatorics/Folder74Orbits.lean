/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Trihexagon
public import LeanPool.TwentySevenLines.TripleOrbits
import Grothendieck.Attr

/-!
# Folder 74: the orbits of the group of a trihexagon on the triads (page 60)

`T0 = {X₀, X₁, X₂}` is a partition of the 27 lines into three bitriangles, and `stabT` its group
(of order `1296`, `Folder74Trihexagon.card_stabT`).

## Main results

* `page60_orbits`: `stabT` has four orbits on the 720 triads, of sizes `18`, `162`, `216`, `324`
  (« trois » corrected to « quatre » on the page): the 18 triads contained in one of the `X_α`
  (`orb_zero`), the 216 meeting each `X_α` in one line (`orb_two`), and two orbits of triads
  meeting one `X_α` in two lines and another in one (`orb_one_three`), told apart by `phc`.

## Implementation notes

Transitivity: spanning trees of the four orbits under three explicit generators of `stabT`
(`gtab`), checked by the kernel (`chk`). Separation: the invariant `kap`, a pair of numbers
computed from the intersections with the pavés of `T0`, is constant on each orbit with four
different values. The four computed orbits are disjoint and have `720` elements in all, hence
cover the triads (`card_triads`).

## Not formalised

The names « types I, II, III » of the page: its drawings are not reproduced, and the three
orbits outside the `X_α` are not matched with them.

## References

* A. Grothendieck, folder 74, p. 60; modernised reading `transcripts/74/74.modern.tex`
* lean-pool, `LeanPool.TwentySevenLines` (the proofs taken from there)
-/

@[expose] public section

namespace Grothendieck.Folder74Orbits

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons
  Folder74 Folder74Orders Folder74Groups Folder74Positions Folder74Trihexagon

theorem mem_stabT_of_fwd {g : C ≃g C} (h : ∀ Z ∈ T0, Z.image g ∈ T0) : g ∈ stabT := by
  have sub : T0.image (Finset.image g) ⊆ T0 := fun W hW => by
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hW
    exact h V hV
  have hs : T0.image (Finset.image g) = T0 := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective T0 (Finset.image_injective g.injective)).ge
  intro Z
  refine ⟨h Z, fun hZ => ?_⟩
  rw [← hs] at hZ
  obtain ⟨V, hV, e⟩ := Finset.mem_image.1 hZ
  rwa [← Finset.image_injective g.injective e]

theorem T0_image {g : C ≃g C} (hg : g ∈ stabT) : T0.image (Finset.image g) = T0 :=
  mem_stabT_iff.1 hg

/-- Three generators of the stabiliser of `T0` (`c3` and two others), as tables. -/
def gtab : Fin 3 → Fin 27 → Fin 27 := LeanPool.TwentySevenLines.generatorTable

/-- Spanning tree of the orbit 0: `(t, k, p)` means `t = gtab k (p)`. -/
def cert0 : List (ℕ × ℕ × ℕ) := LeanPool.TwentySevenLines.spanningTree0

/-- Spanning tree of the orbit 1: `(t, k, p)` means `t = gtab k (p)`. -/
def cert1 : List (ℕ × ℕ × ℕ) := LeanPool.TwentySevenLines.spanningTree1

/-- Spanning tree of the orbit 2: `(t, k, p)` means `t = gtab k (p)`. -/
def cert2 : List (ℕ × ℕ × ℕ) := LeanPool.TwentySevenLines.spanningTree2

/-- Spanning tree of the orbit 3: `(t, k, p)` means `t = gtab k (p)`. -/
def cert3 : List (ℕ × ℕ × ℕ) := LeanPool.TwentySevenLines.spanningTree3


theorem gtab_spec : ∀ k, (∀ u v, gtab k u = gtab k v → u = v) ∧
    ∀ u v, mt (gtab k u) (gtab k v) = mt u v :=
  LeanPool.TwentySevenLines.generatorTable_spec

/-- The generator `gtab k` as an automorphism. -/
noncomputable def gen (k : Fin 3) : C ≃g C :=
  isoOfFun C (gtab k) (fun u v h => (gtab_spec k).1 u v h) fun u v => by
    rw [adj_iff, adj_iff, (gtab_spec k).2]

/-- The permutation of the pavés of `T0` by the generators. -/
def gperm : Fin 3 → Fin 3 → Fin 3 := ![![1, 2, 0], ![2, 1, 0], ![0, 2, 1]]

theorem gtab_Zk : ∀ k l, (Zk l).image (gtab k) = Zk (gperm k l) :=
  LeanPool.TwentySevenLines.generatorTable_basePair

theorem gtab_T0 (k : Fin 3) : ∀ Z ∈ T0, Z.image (gtab k) ∈ T0 := fun Z hZ => by
  obtain ⟨l, rfl⟩ := mem_T0.1 hZ
  rw [gtab_Zk]
  exact mem_T0.2 ⟨_, rfl⟩

theorem gen_mem (k : Fin 3) : gen k ∈ stabT :=
  mem_stabT_of_fwd (gtab_T0 k)

/-- The triad of code `n = 729 a + 27 b + c`. -/
def dec (n : ℕ) : Finset (Fin 27) := {Fin.ofNat 27 (n / 729), Fin.ofNat 27 (n / 27), Fin.ofNat 27 n}

/-- Check of a spanning tree: each entry `(t, k, p)` has its parent `p` already reached and
`t = gtab k (p)`. -/
def chk : List (ℕ × ℕ × ℕ) → List ℕ → Bool := LeanPool.TwentySevenLines.checkTree

theorem chk_sound (r : Finset (Fin 27)) : ∀ (L : List (ℕ × ℕ × ℕ)) (seen : List ℕ),
    chk L seen = true → (∀ s ∈ seen, ∃ g ∈ stabT, dec s = r.image g) →
      ∀ e ∈ L, ∃ g ∈ stabT, dec e.1 = r.image g := by
  simp only [mem_stabT_iff]
  exact LeanPool.TwentySevenLines.checkTree_sound r

/-- Codes of the four representatives. -/
def root : Fin 4 → ℕ := ![29, 48, 100, 30]

/-- The four spanning trees. -/
def cert : Fin 4 → List (ℕ × ℕ × ℕ) := ![cert0, cert1, cert2, cert3]

/-- The codes of the four orbits. -/
def orbL (i : Fin 4) : List ℕ := root i :: (cert i).map Prod.fst

/-- The four orbits, as computed. -/
def orb (i : Fin 4) : Finset (Finset (Fin 27)) := ((orbL i).map dec).toFinset

theorem mem_orb {i : Fin 4} {t : Finset (Fin 27)} : t ∈ orb i ↔ ∃ n ∈ orbL i, dec n = t := by
  rw [orb, List.mem_toFinset, List.mem_map]

theorem chk_all : ∀ i, chk (cert i) [root i] = true := by
  decide +kernel

theorem orb_sub {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ orb i) :
    ∃ g ∈ stabT, t = (dec (root i)).image g := by
  obtain ⟨g, hg, e⟩ := LeanPool.TwentySevenLines.baseOrbit_sub ht
  exact ⟨g, mem_stabT_iff.2 hg, e⟩

/-- A code with three increasing digits. -/
def Valid (n : ℕ) : Prop := n < 19683 ∧ n / 729 < n / 27 % 27 ∧ n / 27 % 27 < n % 27

instance : DecidablePred Valid := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem dec_inj {n m : ℕ} (hn : Valid n) (hm : Valid m) (e : dec n = dec m) : n = m :=
  LeanPool.TwentySevenLines.decode_injective hn hm e

theorem orbL_ok : ∀ i, (orbL i).Nodup ∧ ∀ n ∈ orbL i, Valid n :=
  LeanPool.TwentySevenLines.orbitCodes_valid

theorem card_orb' (i : Fin 4) : (orb i).card = (orbL i).length :=
  LeanPool.TwentySevenLines.card_baseOrbit' i

theorem card_orb : (orb 0).card = 18 ∧ (orb 1).card = 162 ∧ (orb 2).card = 216 ∧
    (orb 3).card = 324 := by
  rw [card_orb', card_orb', card_orb', card_orb']
  decide +kernel

/-! ## The invariant -/

/-- `∑_{Z ∈ T0} |t ∩ Z|²`. -/
def sqc (t : Finset (Fin 27)) : ℕ := ∑ Z ∈ T0, (t ∩ Z).card ^ 2

/-- The number of pavés `Z` of `T0` meeting `t` in two lines whose third line `c` in `Z` (linked to
neither) is linked to a line of `t`. -/
def phc (t : Finset (Fin 27)) : ℕ :=
  (T0.filter fun Z => (t ∩ Z).card = 2 ∧
    ∃ c ∈ Z, c ∉ t ∧ (∀ y ∈ t ∩ Z, ¬ C.Adj c y) ∧ ∃ w ∈ t, C.Adj w c).card

/-- The invariant separating the four orbits. -/
def kap (t : Finset (Fin 27)) : ℕ × ℕ := (sqc t, phc t)

/-- Its values on the four orbits. -/
def vals : Fin 4 → ℕ × ℕ := ![(9, 0), (5, 1), (3, 0), (5, 0)]

theorem kap_orbL : ∀ i, ∀ n ∈ orbL i, kap (dec n) = vals i := by
  decide +kernel

theorem kap_orb (i : Fin 4) (t : Finset (Fin 27)) (ht : t ∈ orb i) : kap t = vals i :=
  LeanPool.TwentySevenLines.tripleInvariant_of_mem_baseOrbit ht

theorem vals_inj : Injective vals :=
  LeanPool.TwentySevenLines.invariantValue_injective

theorem inter_img (g : C ≃g C) (t Z : Finset (Fin 27)) :
    t.image g ∩ Z.image g = (t ∩ Z).image g :=
  (Finset.image_inter t Z g.injective).symm

theorem kap_image {g : C ≃g C} (hg : g ∈ stabT) (t : Finset (Fin 27)) :
    kap (t.image g) = kap t := by
  have h := LeanPool.TwentySevenLines.tripleInvariant_image g T0 t
  rw [show LeanPool.TwentySevenLines.moveFamily g T0 = T0 from T0_image hg] at h
  exact h

/-! ## The four orbits -/

theorem root_triads : ∀ i, dec (root i) ∈ triads :=
  LeanPool.TwentySevenLines.root_mem_skewTriples

theorem orb_triads {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ orb i) : t ∈ triads :=
  LeanPool.TwentySevenLines.baseOrbit_skewTriples ht

theorem orb_disj {i j : Fin 4} (hij : i ≠ j) : Disjoint (orb i) (orb j) :=
  LeanPool.TwentySevenLines.baseOrbit_disjoint hij

theorem triads_eq : triads = Finset.univ.biUnion orb :=
  LeanPool.TwentySevenLines.skewTriples_eq_biUnion

theorem orb_closed {i : Fin 4} {t : Finset (Fin 27)} (ht : t ∈ orb i) {g : C ≃g C}
    (hg : g ∈ stabT) : t.image g ∈ orb i := by
  have h := image_mem_triads g (orb_triads ht)
  rw [triads_eq] at h
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
  have e := (kap_orb j _ hj).symm.trans ((kap_image hg t).trans (kap_orb i t ht))
  rwa [← vals_inj e]

theorem orb_trans {i : Fin 4} {t t' : Finset (Fin 27)} (ht : t ∈ orb i) (ht' : t' ∈ orb i) :
    ∃ g ∈ stabT, t' = t.image g := by
  obtain ⟨g, hg, e⟩ := LeanPool.TwentySevenLines.baseOrbit_trans ht ht'
  exact ⟨g, mem_stabT_iff.2 hg, e.symm⟩

theorem orbL_zero : ∀ n ∈ orbL 0, ∃ k, dec n ⊆ Zk k := by
  decide +kernel

theorem root_zero : ∀ j, (∃ k, dec (root j) ⊆ Zk k) → j = 0 := by
  decide +kernel

/-- `orb 0` is formed of the triads contained in one of the pavés of `T0`. -/
theorem orb_zero {t : Finset (Fin 27)} (ht : t ∈ triads) : t ∈ orb 0 ↔ ∃ k, t ⊆ Zk k := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := mem_orb.1 h
    exact orbL_zero n hn
  · rintro ⟨k, hk⟩
    rw [triads_eq] at ht
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨g, hg, e⟩ := orb_trans hj (show dec (root j) ∈ orb j from
      mem_orb.2 ⟨root j, List.mem_cons_self, rfl⟩)
    have hsub : dec (root j) ⊆ Zk (πf g k) := by
      rw [e, πf_spec hg]
      exact Finset.image_subset_image hk
    rwa [root_zero j ⟨_, hsub⟩] at hj

theorem orbL_two : ∀ n ∈ orbL 2, ∀ k, (dec n ∩ Zk k).card = 1 := by
  decide +kernel

/-- `orb 2` is formed of triads meeting each pavé of `T0` in one line. -/
theorem orb_two {t : Finset (Fin 27)} (ht : t ∈ orb 2) (k : Fin 3) : (t ∩ Zk k).card = 1 := by
  obtain ⟨n, hn, rfl⟩ := mem_orb.1 ht
  exact orbL_two n hn k

theorem orbL_one_three : ∀ n ∈ orbL 1 ++ orbL 3, ∃ k l, k ≠ l ∧ (dec n ∩ Zk k).card = 2 ∧
    (dec n ∩ Zk l).card = 1 := by
  decide +kernel

/-- `orb 1` and `orb 3` are formed of triads meeting one pavé of `T0` in two lines and another in
one; `phc` tells them apart. -/
theorem orb_one_three {t : Finset (Fin 27)} (ht : t ∈ orb 1 ∨ t ∈ orb 3) :
    ∃ k l, k ≠ l ∧ (t ∩ Zk k).card = 2 ∧ (t ∩ Zk l).card = 1 := by
  rcases ht with ht | ht <;> obtain ⟨n, hn, rfl⟩ := mem_orb.1 ht
  · exact orbL_one_three n (List.mem_append_left _ hn)
  · exact orbL_one_three n (List.mem_append_right _ hn)

/-- **Page 60.** The group `G ≃ 𝔖₃ · 𝔖₃³` of a partition of the 27 lines into three bitriangles
`X_α` has four orbits on the triads (« quatre », corrected from « trois »): the computed sets
`orb 0`, `orb 1`, `orb 2`, `orb 3`, of `18`, `162`, `216` and `324` triads, partition the triads,
each is stable under `G`, and `G` is transitive on each. `orb 0` is formed of the triads contained
in one of the `X_α` (`orb_zero`). -/
@[montpellier "74, 60"]
theorem page60_orbits : triads = Finset.univ.biUnion orb ∧
    (∀ i j, i ≠ j → Disjoint (orb i) (orb j)) ∧
    (∀ i, ∀ t ∈ orb i, ∀ g ∈ stabT, t.image g ∈ orb i) ∧
    (∀ i, ∀ t ∈ orb i, ∀ t' ∈ orb i, ∃ g ∈ stabT, t' = t.image g) ∧
    (orb 0).card = 18 ∧ (orb 1).card = 162 ∧ (orb 2).card = 216 ∧ (orb 3).card = 324 :=
  ⟨triads_eq, fun _ _ => orb_disj, fun _ _ ht _ hg => orb_closed ht hg,
    fun _ _ ht _ ht' => orb_trans ht ht', card_orb⟩

end Grothendieck.Folder74Orbits
