/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00412: membership nerves, the linear flag, stable-graph meets

Alderliefste (AI-produced research programme; not checked by a human), *Diagrams of open sets
recover `n`-truncated sheaves exactly when their membership nerves are `(n+1)`-connected*,
hexagon:2612.00412, version 2 (14 December 2026, https://hexagonmath.org/2612.00412v2), read in
the TeX source posted on Hexagon. The finite, combinatorial part of the paper.

Folder 151 (« Le théorème de recollement des tubes »). The paper's « scans » are the edition's
pages plus one: its scan 54 is the question (24) of page 53, its scan 69 the gluing of page 68.
The edition already has `Grothendieck/Topology/Folder151.lean`: page 68 fails in depth 2 (the
colimit of the covering-pair diagram for `ℝ² ⊃ ℝ × {0} ⊃ {0}` carries a strictly finer
topology), which is « Contre-exemple 74.3 of hexagon:2611.00125v3 » that the paper cites and
extends; and it holds in depth 1. This file does not repeat it.

## Main results

**The least index (pages 53–54; the paper's Proposition 4.1).** For a family `(X_i)_{i ∈ I}`
over a poset with `X_i ∩ X_j = ⋃_{k ≤ i, j} X_k` (condition (21 d) of page 51, the paper's
intersection formula, `InterFormula`):
* `exists_least` (page 53, (25)): if the family is locally finite and covers `X`, each point has
  a least index `i(x)` (`exists_least_of_finite`: finitely many indices suffice);
* `mem_starX_iff`, `pairwise_disjoint_starX`, `iUnion_starX` (the Proposition of page 54): the
  `X_i^* = X_i ∖ ⋃_{j<i} X_j` (the paper's `S_i`) are disjoint, cover `X`, and `x ∈ X_i^*` iff
  `i = i(x)`;
* `iUnion_tube`, `isClosed_farX`, `isOpen_tube` (Proposition 4.1, first sentence and the start
  of its proof): for neighbourhoods `N_i ⊇ X_i` the sets `W_i = N_i ∖ R_i`,
  `R_i = ⋃_{i ≰ j} X_j`, cover `X`; for a locally finite closed family and open `N_i` they are
  open.

**Theorem 1.1 and Corollary 1.2 at `n = 0`, at one point.** The paper's elementary form of the
test for sheaves of sets: every two paths in the membership diagram with the same endpoints
become equal after inverting its arrows, i.e. every local system of sets on the membership poset
`C_x` is constant (`LocalSystem`, `LocalSystem.IsTrivial`).
* `isTrivial_faces_three`: on the poset of nonempty subsets with at most three elements of any
  nonempty index set (finite or not), every local system of sets is trivial: keeping the
  intersections of at most `n + 3 = 3` members suffices at `n = 0` (Corollary 1.2, the bound);
* `hexagon`, `hexagon_not_isTrivial`: on three identical opens and their three pairwise
  intersections (the poset of nonempty subsets of `{0, 1, 2}` with at most two elements, whose
  nerve is a hexagon) the two-element set transported around the hexagon is interchanged, and
  this local system is not constant: the bound cannot be lowered at `n = 0` (Corollary 1.2,
  sharpness; the paper's example after its proof).

**Proposition 4.4 (the linear flag), the finite witness.** The two sheaves on the two-point
ordered space `0 < 1` of the proof are the arrows `D → D`, `D = {0, 1}`, constant-zero (on the
origin tube `R`) and identity (on the line tube `Q`):
* `card_image_normal`, `not_arrowIso_normal`: their ranks are one and two, so even independent
  permutations of the two stalks do not identify them (`card_image_eq_of_arrowIso`);
* `arrowIso_const`: the contrasting test of §8, the two constant arrows are isomorphic.

**The counterexample after Proposition 5.1.** The seven proper subsets of `{0, 1, 2}` (a finite
meet-semilattice, `inter_mem_proper`), one point `*` over `∅` and `{*, 0, 1}` over the others,
identity maps except along `{0} ⊆ {0, 1}`, where `0, 1` are exchanged:
* `step_refl`, `step_trans`, `step_antisymm`, `twist_injective`: the incidence relation `X_{Δ₁}`
  is a partial order on `X_{Δ₀}` (so the diagram is functorial) and its transition maps are
  injective;
* `colim_identifies`, `colim_not_injective`: in the colimit (the quotient of `X_{Δ₀}` by the
  equivalence relation `X_{Δ₁}` generates) the two points `0, 1` of the member over `{0}` are
  identified, so its map to the colimit is not injective.
With the discrete topologies, these are the hypotheses (23) a), b) of page 52 with `I` finite
and closed under infima, and the member `X_{{0}}` does not embed in `X_{Δ₀} / X_{Δ₁}`; the
conclusion that the `X_i → X` are closed immersions, at the end of page 52, is read after an
illegible word, and no `montpellier` attribute is put here.

**Theorem 1.3, the four finite types.** The paper's table of one-edge contractions for the types
`(1, 1)`, `(1, 2)`, `(2, 0)`, `(1, 3)` (`table11`, …, `table13`):
* `genTable_eq`: it is, row for row, the output of the paper's enumeration recipe (`genTable`:
  vertex weights, legs, edge multisets, normal form the least renumbering, rows ordered by edge
  count then lexicographically; 2, 5, 7 and 23 graphs), run by the kernel;
* `counts_tables`: the paper's counts of pairs of rows with no common refinement, with a greatest
  one, and with common refinements but no greatest one, `0, 1, 0`; `2, 8, 0`; `3, 18, 0`;
  `146, 107, 0`, so in these four types every pair with a common refinement has a greatest one;
* `counts_two_one`: by the same enumeration, type `(2, 1)` (16 graphs) has 2 pairs with common
  refinements but no greatest one, as the paper says of `(2, 1)`.

## Discrepancies

None found: every finite statement checked here is as the paper states it.

## Not formalised

Sheaves themselves. Theorem 1.1 is not formalised: neither the identification of
`lim_{c} Sh_{≤n}(U_c)` with local data (here only its one-point, `n = 0` form, local systems of
sets on `C_x`, is taken as the definition), nor the realization `K_x = |N C_x|` and its
connectivity (the equivalence « every local system of sets on `C_x` is constant ⇔ `K_x` is
nonempty, connected and simply connected » is classical covering theory, not proved here), nor
the cases `n ≥ 1`, the hypercomplete case and the bicategorical colimit of topoi. Corollary 1.2
is proved only at `n = 0`, pointwise. Of Proposition 4.1, the recovery statement and the
pro-topos assertion; Propositions 4.2 and 4.3 (germs, pullbacks);
of Proposition 4.4, the flag in `ℝ^{2d}`, the germs, the half-ray computation and the passage
from sheaves on the two-point space to arrows; of Proposition 5.1, its positive assertions (the
zigzag criterion and the pullback condition); Example 5.2; the genus-zero case of Theorem 1.3
(splits of trees), its negative families for `g ≥ 2`, `g = 1, m ≥ 4`, the paper's `(1, 4)` count
(163 types, 21 pairs), and the passage to closures of strata in the moduli stack; and the
specification of the enumeration (that its normal forms are exactly the isomorphism classes of
stable graphs and `contract` is edge contraction) — only its output is checked. Sections 6
and 7 (germs with one representative, links and exit categories) are not touched.

## References

* A. Grothendieck, folder 151, « Le théorème de recollement des tubes », pp. 51–54 and 68;
  transcription `transcripts/151/batch-03.fr.tex`, `batch-04.fr.tex`, modernised reading
  `transcripts/151/151.modern.tex`
* Alderliefste, hexagon:2612.00412v2, Theorems 1.1, 1.3, Corollary 1.2, Propositions 4.1, 4.4,
  5.1 and the examples following Corollary 1.2 and Proposition 5.1
* Contre-exemple 74.3 of hexagon:2611.00125v3 (`Grothendieck/Topology/Folder151.lean`)
-/

@[expose] public section

namespace Literature.Alderliefste2612_00412MembershipNerves

open Set

/-! ## The least index of a point (folder 151, pp. 53–54; the paper's Proposition 4.1) -/

section LeastIndex

variable {X I : Type*} [PartialOrder I] (Xs : I → Set X)

/-- Condition (21 d) of folder 151, page 51, the paper's intersection formula of §4:
`X_i ∩ X_j = ⋃_{k ≤ i, j} X_k`. -/
def InterFormula : Prop :=
  ∀ i j, Xs i ∩ Xs j = ⋃ (k : I) (_ : k ≤ i ∧ k ≤ j), Xs k

/-- `Ẋ_i = ⋃_{j < i} X_j` (folder 151, p. 54, (26)). -/
def dotX (i : I) : Set X := ⋃ (j : I) (_ : j < i), Xs j

/-- `X_i^* = X_i ∖ Ẋ_i` (folder 151, p. 54, (26)), the paper's `S_i`. -/
def starX (i : I) : Set X := Xs i \ dotX Xs i

/-- The paper's deleted set `R_i = ⋃_{i ≰ j} X_j`. -/
def farX (i : I) : Set X := ⋃ (j : I) (_ : ¬ i ≤ j), Xs j

variable {Xs}

theorem exists_le_le_mem (h : InterFormula Xs) {x : X} {i j : I} (hi : x ∈ Xs i)
    (hj : x ∈ Xs j) : ∃ k, k ≤ i ∧ k ≤ j ∧ x ∈ Xs k := by
  have hx : x ∈ Xs i ∩ Xs j := ⟨hi, hj⟩
  rw [h i j] at hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
  exact ⟨k, hk.1, hk.2, hxk⟩

/-- If the indices of the members through `x` are finitely many, there is a least one. -/
theorem exists_least_of_finite (h : InterFormula Xs) {x : X} (hfin : {i | x ∈ Xs i}.Finite)
    (hx : x ∈ ⋃ i, Xs i) : ∃ i, x ∈ Xs i ∧ ∀ j, x ∈ Xs j → i ≤ j := by
  obtain ⟨i, hi⟩ := hfin.exists_minimal (mem_iUnion.1 hx)
  refine ⟨i, hi.prop, fun j hj => ?_⟩
  obtain ⟨k, hki, hkj, hk⟩ := exists_le_le_mem h hi.prop hj
  exact (hi.le_of_le hk hki).trans hkj

/-- Folder 151, page 53, (25): for a locally finite family covering `X` and satisfying (21 d),
every point `x` has a least index `i(x)` among the `i` with `x ∈ X_i`. -/
@[montpellier "151, 53"]
theorem exists_least [TopologicalSpace X] (hlf : LocallyFinite Xs) (hc : ⋃ i, Xs i = univ)
    (h : InterFormula Xs) (x : X) : ∃ i, x ∈ Xs i ∧ ∀ j, x ∈ Xs j → i ≤ j :=
  exists_least_of_finite h (hlf.point_finite x) (hc ▸ mem_univ x)

/-- Folder 151, page 54: `x ∈ X_i^*` exactly when `i` is the least index of `x`. -/
@[montpellier "151, 54"]
theorem mem_starX_iff (h : InterFormula Xs) {x : X} {i : I} :
    x ∈ starX Xs i ↔ x ∈ Xs i ∧ ∀ j, x ∈ Xs j → i ≤ j := by
  constructor
  · rintro ⟨hi, hd⟩
    refine ⟨hi, fun j hj => ?_⟩
    obtain ⟨k, hki, hkj, hk⟩ := exists_le_le_mem h hi hj
    rcases hki.lt_or_eq with hlt | rfl
    · exact absurd (mem_iUnion₂.2 ⟨k, hlt, hk⟩) hd
    · exact hkj
  · rintro ⟨hi, hmin⟩
    refine ⟨hi, fun hd => ?_⟩
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hd
    exact lt_irrefl _ (hji.trans_le (hmin j hj))

/-- Folder 151, page 54: the `X_i^*` are mutually disjoint. -/
@[montpellier "151, 54"]
theorem pairwise_disjoint_starX (h : InterFormula Xs) :
    Pairwise fun i j => Disjoint (starX Xs i) (starX Xs j) := by
  intro i j hij
  refine Set.disjoint_left.2 fun x hi hj => hij (le_antisymm ?_ ?_)
  · exact ((mem_starX_iff h).1 hi).2 j ((mem_starX_iff h).1 hj).1
  · exact ((mem_starX_iff h).1 hj).2 i ((mem_starX_iff h).1 hi).1

/-- Folder 151, page 54: the `X_i^*` cover `X`. -/
@[montpellier "151, 54"]
theorem iUnion_starX [TopologicalSpace X] (hlf : LocallyFinite Xs) (hc : ⋃ i, Xs i = univ)
    (h : InterFormula Xs) : ⋃ i, starX Xs i = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := exists_least hlf hc h x
  exact mem_iUnion.2 ⟨i, (mem_starX_iff h).2 hi⟩

theorem notMem_farX {x : X} {i : I} (hmin : ∀ j, x ∈ Xs j → i ≤ j) : x ∉ farX Xs i := by
  intro hx
  obtain ⟨j, hij, hj⟩ := mem_iUnion₂.1 hx
  exact hij (hmin j hj)

/-- The paper's Proposition 4.1, set-theoretic part: for any neighbourhoods `N_i ⊇ X_i`, the sets
`W_i = N_i ∖ R_i` cover `X` (a point lies in `W_{i(x)}`). -/
theorem iUnion_tube [TopologicalSpace X] (hlf : LocallyFinite Xs) (hc : ⋃ i, Xs i = univ)
    (h : InterFormula Xs) (N : I → Set X) (hN : ∀ i, Xs i ⊆ N i) :
    ⋃ i, (N i \ farX Xs i) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi, hmin⟩ := exists_least hlf hc h x
  exact mem_iUnion.2 ⟨i, hN i hi, notMem_farX hmin⟩

/-- For a locally finite family of closed sets, each `R_i` is closed. -/
theorem isClosed_farX [TopologicalSpace X] (hlf : LocallyFinite Xs) (hcl : ∀ i, IsClosed (Xs i))
    (i : I) : IsClosed (farX Xs i) := by
  have e : farX Xs i = ⋃ j : {j // ¬ i ≤ j}, Xs j := by
    ext x
    simp [farX]
  rw [e]
  exact (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hcl j

/-- The paper's Proposition 4.1, topological part: `W_i = N_i ∖ R_i` is open. -/
theorem isOpen_tube [TopologicalSpace X] (hlf : LocallyFinite Xs) (hcl : ∀ i, IsClosed (Xs i))
    {N : I → Set X} (hN : ∀ i, IsOpen (N i)) (i : I) : IsOpen (N i \ farX Xs i) :=
  (hN i).sdiff (isClosed_farX hlf hcl i)

end LeastIndex

/-! ## Local systems of sets on a membership poset (the case `n = 0` of Theorem 1.1) -/

section LocalSystems

universe u v

/-- A local system of sets on a preorder `P`: a set over each object and a bijection along each
arrow, compatible with composition. On a one-point space with a diagram of copies of the point
indexed by `P`, these are the objects of `lim_{c ∈ Pᵒᵖ} Sh(U_c)`. -/
structure LocalSystem (P : Type v) [Preorder P] where
  /-- The fibre over an object. -/
  F : P → Type u
  /-- The bijection along an arrow. -/
  map : ∀ {c d : P}, c ≤ d → F c ≃ F d
  map_trans : ∀ {c d e : P} (h₁ : c ≤ d) (h₂ : d ≤ e),
    map (h₁.trans h₂) = (map h₁).trans (map h₂)

/-- A local system is trivial if it is isomorphic to a constant one: it is then the restriction
of a single set. -/
def LocalSystem.IsTrivial {P : Type v} [Preorder P] (L : LocalSystem.{u} P) : Prop :=
  ∃ (A : Type u) (φ : ∀ c, A ≃ L.F c),
    ∀ {c d : P} (h : c ≤ d) (a : A), L.map h (φ c a) = φ d a

/-- The nonempty subsets of `ι` with at most `r` elements, ordered by inclusion: the membership
poset at a point lying in the members of a cover indexed by `ι`, when the intersections of at
most `r` members are kept and the larger ones deleted. -/
abbrev Faces (ι : Type*) (r : ℕ) := {s : Finset ι // s.Nonempty ∧ s.card ≤ r}

variable {ι : Type*} [DecidableEq ι]

/-- The vertex `{j}`. -/
def sing (r : ℕ) (hr : 1 ≤ r) (j : ι) : Faces ι r :=
  ⟨{j}, Finset.singleton_nonempty j, by simpa⟩

/-- The edge `{j, k}`. -/
def pair (r : ℕ) (hr : 2 ≤ r) (j k : ι) : Faces ι r :=
  ⟨{j, k}, Finset.insert_nonempty _ _, Finset.card_le_two.trans hr⟩

/-- The triangle `{j, k, l}`. -/
def triple (j k l : ι) : Faces ι 3 :=
  ⟨{j, k, l}, Finset.insert_nonempty _ _, Finset.card_le_three⟩

omit [DecidableEq ι] in
theorem sing_le {r : ℕ} (hr : 1 ≤ r) {j : ι} {c : Faces ι r} (h : j ∈ c.val) :
    sing r hr j ≤ c :=
  Finset.singleton_subset_iff.2 h

omit [DecidableEq ι] in
/-- **The case `n = 0` of Corollary 1.2, sufficiency, at one point.** Keeping the intersections
of at most three members, every local system of sets on the membership poset is trivial: the
deleted intersections are not needed for sheaves of sets. -/
theorem isTrivial_faces_three [Nonempty ι] (L : LocalSystem.{u} (Faces ι 3)) : L.IsTrivial := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have h1 : 1 ≤ 3 := by norm_num
  have h2 : 2 ≤ 3 := by norm_num
  let s : ι → Faces ι 3 := sing 3 h1
  let q : ι → Faces ι 3 := pair 3 h2 j₀
  have h0q : ∀ j, j₀ ∈ (q j).val := fun j => by simp [q, pair]
  have hjq : ∀ j, j ∈ (q j).val := fun j => by simp [q, pair]
  -- transport from the base vertex `{j₀}` to `{j}` through the edge `{j₀, j}`
  let ψ : ∀ j, L.F (s j₀) ≃ L.F (s j) := fun j =>
    (L.map (sing_le h1 (h0q j))).trans (L.map (sing_le h1 (hjq j))).symm
  have key : ∀ (j : ι) (t : Faces ι 3) (h0 : j₀ ∈ t.val) (hj : j ∈ t.val),
      (ψ j).trans (L.map (sing_le h1 hj)) = L.map (sing_le h1 h0) := by
    intro j t h0 hj
    have hq : q j ≤ t := Finset.insert_subset_iff.2 ⟨h0, Finset.singleton_subset_iff.2 hj⟩
    have e1 : L.map (sing_le h1 (c := t) hj) = (L.map (sing_le h1 (hjq j))).trans (L.map hq) :=
      L.map_trans _ _
    have e2 : L.map (sing_le h1 (c := t) h0) = (L.map (sing_le h1 (h0q j))).trans (L.map hq) :=
      L.map_trans _ _
    rw [e1, e2]
    ext a
    simp [ψ]
  have indep : ∀ (c : Faces ι 3) (j k : ι) (hj : j ∈ c.val) (hk : k ∈ c.val),
      (ψ j).trans (L.map (sing_le h1 hj)) = (ψ k).trans (L.map (sing_le h1 hk)) := by
    intro c j k hj hk
    let p : Faces ι 3 := pair 3 h2 j k
    let t : Faces ι 3 := triple j₀ j k
    have hp : p ≤ c := Finset.insert_subset_iff.2 ⟨hj, Finset.singleton_subset_iff.2 hk⟩
    have hpt : p ≤ t := by
      intro x hx
      simp only [p, t, pair, triple, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    have hjp : j ∈ p.val := by simp [p, pair]
    have hkp : k ∈ p.val := by simp [p, pair]
    have h0t : j₀ ∈ t.val := by simp [t, triple]
    have hjt : j ∈ t.val := by simp [t, triple]
    have hkt : k ∈ t.val := by simp [t, triple]
    have ej : L.map (sing_le h1 (c := t) hjt) = (L.map (sing_le h1 hjp)).trans (L.map hpt) :=
      L.map_trans _ _
    have ek : L.map (sing_le h1 (c := t) hkt) = (L.map (sing_le h1 hkp)).trans (L.map hpt) :=
      L.map_trans _ _
    have kj := key j t h0t hjt
    have kk := key k t h0t hkt
    rw [ej] at kj
    rw [ek] at kk
    have ep : (ψ j).trans (L.map (sing_le h1 hjp)) = (ψ k).trans (L.map (sing_le h1 hkp)) := by
      ext a
      apply (L.map hpt).injective
      have := congrArg (fun f : L.F (s j₀) ≃ L.F t => f a) (kj.trans kk.symm)
      simpa using this
    have ecj : L.map (sing_le h1 (c := c) hj) = (L.map (sing_le h1 hjp)).trans (L.map hp) :=
      L.map_trans _ _
    have eck : L.map (sing_le h1 (c := c) hk) = (L.map (sing_le h1 hkp)).trans (L.map hp) :=
      L.map_trans _ _
    rw [ecj, eck, ← Equiv.trans_assoc, ep, Equiv.trans_assoc]
  refine ⟨L.F (s j₀),
    fun c => (ψ c.property.1.choose).trans (L.map (sing_le h1 c.property.1.choose_spec)),
    fun {c d} h a => ?_⟩
  have hd : c.property.1.choose ∈ d.val := h c.property.1.choose_spec
  have e : L.map (sing_le h1 (c := d) hd) =
      (L.map (sing_le h1 (c := c) c.property.1.choose_spec)).trans (L.map h) := L.map_trans _ _
  change L.map h
      ((ψ c.property.1.choose).trans (L.map (sing_le h1 c.property.1.choose_spec)) a) =
    ((ψ d.property.1.choose).trans (L.map (sing_le h1 d.property.1.choose_spec))) a
  rw [indep d d.property.1.choose c.property.1.choose d.property.1.choose_spec hd, e]
  rfl

/-! ### The hexagon: three identical opens and their three pairwise intersections -/

/-- The bijection along the arrow `c ⊆ d` of the hexagon: the transposition along
`{0} ⊆ {0, 1}`, the identity along the five other arrows. -/
def hexTwist (c d : Finset (Fin 3)) (b : Bool) : Bool :=
  if c = {0} ∧ d = {0, 1} then !b else b

theorem hexTwist_involutive (c d : Finset (Fin 3)) : Function.Involutive (hexTwist c d) := by
  intro b
  unfold hexTwist
  split_ifs <;> simp

/-- The twist as a bijection. -/
def hexEquiv (c d : Finset (Fin 3)) : Bool ≃ Bool :=
  (hexTwist_involutive c d).toPerm _

theorem hexTwist_trans :
    ∀ c d e : Faces (Fin 3) 2, c ≤ d → d ≤ e → ∀ b,
      hexTwist c.val e.val b = hexTwist d.val e.val (hexTwist c.val d.val b) := by
  decide +kernel

/-- **The hexagon local system** on the membership poset of three identical opens with their
three pairwise intersections (Corollary 1.2 at `n = 0`, sharpness; the paper's example after the
proof of Corollary 1.2): the two-element set, transported around the hexagon, is interchanged. -/
def hexagon : LocalSystem.{0} (Faces (Fin 3) 2) where
  F _ := Bool
  map {c d} _ := hexEquiv c.val d.val
  map_trans {c d e} h₁ h₂ := by
    ext b
    exact hexTwist_trans c d e h₁ h₂ b

/-- The vertex `{i}` of the hexagon. -/
def hv (i : Fin 3) : Faces (Fin 3) 2 := sing 2 (by norm_num) i

/-- The edge `{i, j}` of the hexagon. -/
def he (i j : Fin 3) : Faces (Fin 3) 2 := pair 2 le_rfl i j

/-- **The hexagon is not trivial**: transport around the six arrows interchanges the two points,
so this compatible datum on three identical opens and their pairwise intersections is not the
restriction of any set. -/
theorem hexagon_not_isTrivial : ¬ hexagon.IsTrivial := by
  rintro ⟨A, φ, hφ⟩
  let a : A := (φ (hv 0)).symm true
  let b : Faces (Fin 3) 2 → Bool := fun c => φ c a
  have ha : b (hv 0) = true := (φ (hv 0)).apply_symm_apply true
  have s1 : hexTwist (hv 0).val (he 0 1).val (b (hv 0)) = b (he 0 1) :=
    hφ (show hv 0 ≤ he 0 1 by decide) a
  have s2 : hexTwist (hv 1).val (he 0 1).val (b (hv 1)) = b (he 0 1) :=
    hφ (show hv 1 ≤ he 0 1 by decide) a
  have s3 : hexTwist (hv 1).val (he 1 2).val (b (hv 1)) = b (he 1 2) :=
    hφ (show hv 1 ≤ he 1 2 by decide) a
  have s4 : hexTwist (hv 2).val (he 1 2).val (b (hv 2)) = b (he 1 2) :=
    hφ (show hv 2 ≤ he 1 2 by decide) a
  have s5 : hexTwist (hv 2).val (he 0 2).val (b (hv 2)) = b (he 0 2) :=
    hφ (show hv 2 ≤ he 0 2 by decide) a
  have s6 : hexTwist (hv 0).val (he 0 2).val (b (hv 0)) = b (he 0 2) :=
    hφ (show hv 0 ≤ he 0 2 by decide) a
  have t1 : ∀ b, hexTwist (hv 0).val (he 0 1).val b = !b := by decide
  have t2 : ∀ b, hexTwist (hv 1).val (he 0 1).val b = b := by decide
  have t3 : ∀ b, hexTwist (hv 1).val (he 1 2).val b = b := by decide
  have t4 : ∀ b, hexTwist (hv 2).val (he 1 2).val b = b := by decide
  have t5 : ∀ b, hexTwist (hv 2).val (he 0 2).val b = b := by decide
  have t6 : ∀ b, hexTwist (hv 0).val (he 0 2).val b = b := by decide
  rw [t1, ha] at s1
  rw [t2] at s2
  rw [t3] at s3
  rw [t4] at s4
  rw [t5] at s5
  rw [t6, ha] at s6
  have := s6.trans (s5.symm.trans (s4.trans (s3.symm.trans (s2.trans s1.symm))))
  exact absurd this (by decide)

end LocalSystems

/-! ## The linear flag: two normal restriction maps of different ranks (Proposition 4.4) -/

section Flag

/-- Two arrows `f, g : α → β` (sheaves of sets on the two-point ordered space `0 < 1`, as in the
proof of Proposition 4.4) are isomorphic over the strata if bijections of the two stalks
intertwine them. -/
def ArrowIso {α β : Type*} (f g : α → β) : Prop :=
  ∃ (e₁ : α ≃ α) (e₂ : β ≃ β), ∀ a, g (e₁ a) = e₂ (f a)

/-- The rank (size of the image) is an isomorphism invariant. -/
theorem card_image_eq_of_arrowIso {α β : Type*} [Fintype α] [DecidableEq β]
    {f g : α → β} (h : ArrowIso f g) :
    (Finset.univ.image f).card = (Finset.univ.image g).card := by
  classical
  obtain ⟨e₁, e₂, he⟩ := h
  have hg : g ∘ e₁ = e₂ ∘ f := funext he
  calc (Finset.univ.image f).card = ((Finset.univ.image f).image e₂).card :=
        (Finset.card_image_of_injective _ e₂.injective).symm
    _ = (Finset.univ.image (g ∘ e₁)).card := by rw [Finset.image_image, hg]
    _ = ((Finset.univ.image e₁).image g).card := by rw [Finset.image_image]
    _ = (Finset.univ.image g).card := by
        rw [Finset.image_univ_of_surjective e₁.surjective]

/-- The normal arrow of the sheaf on the origin tube `R`: the constant-zero arrow `D → D`,
`D = {0, 1}`. -/
def normalR : Bool → Bool := fun _ => false

/-- The normal arrow of the sheaf on the line tube `Q`: the identity of `D`. -/
def normalQ : Bool → Bool := id

/-- The two normal arrows have ranks one and two. -/
theorem card_image_normal :
    (Finset.univ.image normalR).card = 1 ∧ (Finset.univ.image normalQ).card = 2 := by
  decide

/-- **Proposition 4.4, finite witness.** The two sheaves on the two-point ordered space, which
agree on both strata, are not isomorphic: even independent permutations of the two stalks do
not identify a constant arrow with a bijective one. -/
theorem not_arrowIso_normal : ¬ ArrowIso normalR normalQ := fun h => by
  have := card_image_eq_of_arrowIso h
  rw [card_image_normal.1, card_image_normal.2] at this
  exact absurd this (by norm_num)

/-- The contrasting test of §8: the two constant arrows are isomorphic (exchange the labels). -/
theorem arrowIso_const : ArrowIso (fun _ : Bool => false) (fun _ : Bool => true) :=
  ⟨Equiv.refl _, Equiv.swap false true, by decide⟩

end Flag

/-! ## A meet-semilattice diagram of embeddings whose colimit identifies two points
(the counterexample after Proposition 5.1) -/

section Twisted

/-- The seven proper subsets of `{0, 1, 2}`, a meet-semilattice under `∩`. -/
abbrev Proper := {s : Finset (Fin 3) // s.card ≤ 2}

theorem inter_mem_proper (c d : Proper) : (c.val ∩ d.val).card ≤ 2 :=
  (Finset.card_le_card Finset.inter_subset_left).trans c.property

/-- The transition maps: `* = none` is fixed; `0, 1` are exchanged along `{0} ⊆ {0, 1}`. -/
def twist (c d : Finset (Fin 3)) (v : Option Bool) : Option Bool :=
  if c = {0} ∧ d = {0, 1} then v.map (!·) else v

/-- The points of the disjoint union `X_{Δ₀} = ∐_c X_c`: one point `*` over `∅` and
`{*, 0, 1}` over each other proper subset. -/
abbrev Pt := {p : Proper × Option Bool // p.1.val = ∅ → p.2 = none}

/-- The relation `X_{Δ₁}`: `(c, v) ≤ (d, w)` when `c ⊆ d` and `w` is the image of `v`. -/
def Step (x y : Pt) : Prop := x.val.1 ≤ y.val.1 ∧ y.val.2 = twist x.val.1.val y.val.1.val x.val.2

instance : DecidableRel Step := fun _ _ => by unfold Step; infer_instance

instance : DecidableEq Pt := by unfold Pt; infer_instance

/-- The point `v` over `s`. -/
def pt (s : Finset (Fin 3)) (v : Option Bool) (hs : s.card ≤ 2 := by decide)
    (hv : s = ∅ → v = none := by decide) : Pt :=
  ⟨(⟨s, hs⟩, v), hv⟩

/-- `X_{Δ₁}` is a partial order on `X_{Δ₀}` (so the diagram is functorial). -/
theorem step_refl : ∀ x : Pt, Step x x := by decide +kernel

theorem step_trans : ∀ x y z : Pt, Step x y → Step y z → Step x z := by decide +kernel

theorem step_antisymm : ∀ x y : Pt, Step x y → Step y x → x = y := by decide +kernel

/-- Each transition map is injective (an embedding of discrete finite spaces). -/
theorem twist_injective (c d : Finset (Fin 3)) : Function.Injective (twist c d) := by
  intro v w hvw
  unfold twist at hvw
  split_ifs at hvw
  · exact Option.map_injective (fun a b h => by simpa using h) hvw
  · exact hvw

/-- **The twisted diagram.** In the colimit of the diagram (the quotient of `X_{Δ₀}` by the
equivalence relation generated by `X_{Δ₁}`), the two distinct points `0` and `1` of the member
`X_{{0}}` are identified: transport around the six nonempty proper subsets exchanges them. -/
theorem colim_identifies :
    Quot.mk Step (pt {0} (some false)) = Quot.mk Step (pt {0} (some true)) :=
  calc Quot.mk Step (pt {0} (some false)) = Quot.mk Step (pt {0, 1} (some true)) :=
        Quot.sound (by decide)
    _ = Quot.mk Step (pt {1} (some true)) := (Quot.sound (by decide)).symm
    _ = Quot.mk Step (pt {1, 2} (some true)) := Quot.sound (by decide)
    _ = Quot.mk Step (pt {2} (some true)) := (Quot.sound (by decide)).symm
    _ = Quot.mk Step (pt {0, 2} (some true)) := Quot.sound (by decide)
    _ = Quot.mk Step (pt {0} (some true)) := (Quot.sound (by decide)).symm

/-- So the map from the member `X_{{0}}` to the colimit is not injective, and not a closed
embedding. -/
theorem colim_not_injective :
    ∃ x y : Pt, x.val.1 = y.val.1 ∧ x ≠ y ∧ Quot.mk Step x = Quot.mk Step y :=
  ⟨pt {0} (some false), pt {0} (some true), rfl, by decide, colim_identifies⟩

end Twisted

/-! ## Stable-graph types: the finite cases of Theorem 1.3 -/

section StableGraphs

/-- The paper's table of one-edge contraction sets, row by row (rows numbered from `1`): row `k`
lists the rows obtained from row `k` by contracting one edge. -/
def table11 : List (List ℕ) := [[], [1]]

/-- Type `(1, 2)`. -/
def table12 : List (List ℕ) := [[], [1], [1], [2, 3], [2]]

/-- Type `(2, 0)`. -/
def table20 : List (List ℕ) := [[], [1], [1], [2], [2, 3], [4, 5], [4]]

/-- Type `(1, 3)`. -/
def table13 : List (List ℕ) :=
  [[], [1], [1], [1], [1], [1],
   [2, 3], [2], [2, 4], [2], [2, 5], [2, 6], [2],
   [3, 4], [3, 5], [3, 6], [7, 9, 14], [8, 9],
   [7, 11, 15], [10, 11], [7, 12, 16], [12, 13], [8, 10, 13]]

/-- `A_k = {k} ∪ ⋃_{h ∈ P_k} A_h`, computed with `fuel` steps: the rows to which row `k`
contracts. -/
def contractsTo (t : List (List ℕ)) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, k => k :: (t.getD (k - 1) []).flatMap (contractsTo t fuel)

/-- `A_k`. -/
def downSet (t : List (List ℕ)) (k : ℕ) : List ℕ := contractsTo t k k

/-- `J = {k : {i, j} ⊆ A_k}`, the common refinements of rows `i` and `j`. -/
def common (t : List (List ℕ)) (i j : ℕ) : List ℕ :=
  (List.range' 1 t.length).filter fun k => (downSet t k).contains i && (downSet t k).contains j

/-- `J` has a greatest member: some `k ∈ J` lies in every `A_{k'}`, `k' ∈ J`. -/
def hasGreatest (t : List (List ℕ)) (i j : ℕ) : Bool :=
  (common t i j).any fun k => (common t i j).all fun k' => (downSet t k').contains k

/-- The pairs `i < j` of rows. -/
def rowPairs (t : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range' 1 t.length).flatMap fun i =>
    (List.range' (i + 1) (t.length - i)).map fun j => (i, j)

/-- The three counts of the paper: pairs with empty `J`, with a greatest member, without. -/
def counts (t : List (List ℕ)) : ℕ × ℕ × ℕ :=
  ((rowPairs t).countP fun p => (common t p.1 p.2).isEmpty,
   (rowPairs t).countP fun p => !(common t p.1 p.2).isEmpty && hasGreatest t p.1 p.2,
   (rowPairs t).countP fun p => !(common t p.1 p.2).isEmpty && !hasGreatest t p.1 p.2)

/-- Every listed contraction is to an earlier row. -/
def wellOrdered (t : List (List ℕ)) : Bool :=
  (List.range' 1 t.length).all fun k => (t.getD (k - 1) []).all fun h => 1 ≤ h && h < k

theorem wellOrdered_tables :
    wellOrdered table11 ∧ wellOrdered table12 ∧ wellOrdered table20 ∧
      wellOrdered table13 := by
  decide +kernel

/-- **Theorem 1.3, the four finite cases, from the paper's table.** The counts of the paper:
`(1,1)`: `0, 1, 0`; `(1,2)`: `2, 8, 0`; `(2,0)`: `3, 18, 0`; `(1,3)`: `146, 107, 0`. In particular
every pair with a common refinement has a greatest one. -/
theorem counts_tables :
    counts table11 = (0, 1, 0) ∧ counts table12 = (2, 8, 0) ∧ counts table20 = (3, 18, 0) ∧
      counts table13 = (146, 107, 0) := by
  decide +kernel

/-! ### The enumeration behind the table

A row is a graph on the vertices `0, …, v - 1`: its vertex weights, the vertex of each numbered
leg, and its edges, an edge `{a, b}` with `a ≤ b` coded as `8a + b`. The paper's normal form is
the lexicographically least `(weights, legs, sorted edges)` over all renumberings of the
vertices; its rows are ordered by edge count, then lexicographically. The functions below are
that recipe, run by the kernel. -/

/-- `l < l'` lexicographically. -/
def lexLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)

/-- A graph: vertex weights, the vertex of each leg, coded edges (sorted). -/
structure Row where
  /-- The weight `g_v` of each vertex. -/
  w : List ℕ
  /-- The vertex carrying each numbered leg. -/
  legs : List ℕ
  /-- The edges, `{a, b}` (`a ≤ b`) coded as `8a + b`, sorted. -/
  edges : List ℕ
deriving DecidableEq

/-- The lexicographic order on triples. -/
def Row.lt (r s : Row) : Bool :=
  lexLt r.w s.w || (r.w == s.w &&
    (lexLt r.legs s.legs || (r.legs == s.legs && lexLt r.edges s.edges)))

/-- Insertion into a sorted list. -/
def insBy {α : Type*} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt y x then y :: insBy lt x ys else x :: y :: ys

/-- Insertion sort. -/
def sortBy {α : Type*} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insBy lt x (sortBy lt xs)

/-- The code `8a + b` of the edge `{a, b}`, `a ≤ b`. -/
def code (a b : ℕ) : ℕ := if a ≤ b then a * 8 + b else b * 8 + a

/-- Sorting natural numbers. -/
def sortN (l : List ℕ) : List ℕ := sortBy (fun a b => a < b) l

/-- The arrangements of `n` elements of `l`. -/
def perms : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, l => l.flatMap fun x => (perms n (l.erase x)).map (x :: ·)

/-- Renumbering: the new vertex `j` is the old vertex `π[j]`. -/
def relabel (r : Row) (π : List ℕ) : Row :=
  let σ : ℕ → ℕ := fun i => π.idxOf i
  { w := π.map fun i => r.w.getD i 0
    legs := r.legs.map σ
    edges := sortN (r.edges.map fun c => code (σ (c / 8)) (σ (c % 8))) }

/-- The least element of a list of rows. -/
def minBy (lt : Row → Row → Bool) : Row → List Row → Row
  | r, [] => r
  | r, s :: ss => minBy lt (if lt s r then s else r) ss

/-- The normal form: the least renumbering. -/
def canon (r : Row) : Row :=
  minBy Row.lt r ((perms r.w.length (List.range r.w.length)).map (relabel r))

/-- The lists of length `n` with entries in `{0, …, k - 1}`. -/
def tuples (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range k).flatMap fun a => (tuples k n).map (a :: ·)

/-- A nondecreasing list. -/
def nondecr : List ℕ → Bool
  | a :: b :: l => a ≤ b && nondecr (b :: l)
  | _ => true

/-- The codes of the `{a, b}`, `a ≤ b < v`. -/
def pairCodes (v : ℕ) : List ℕ :=
  (List.range v).flatMap fun a => ((List.range v).filter (a ≤ ·)).map (code a)

/-- The valence of a vertex: its legs, and its edges, a loop counted twice. -/
def valence (r : Row) (i : ℕ) : ℕ :=
  r.legs.count i +
    (r.edges.map fun c => (if c / 8 = i then 1 else 0) + (if c % 8 = i then 1 else 0)).sum

/-- Stability: `2 g_v - 2 + d_v > 0` at each vertex. -/
def stable (r : Row) : Bool :=
  (List.range r.w.length).all fun i => 3 ≤ 2 * r.w.getD i 0 + valence r i

/-- One step of the search for the vertices joined to a set. -/
def reachStep (r : Row) (s : List ℕ) : List ℕ :=
  (List.range r.w.length).filter fun i => s.contains i || r.edges.any fun c =>
    (c / 8 = i && s.contains (c % 8)) || (c % 8 = i && s.contains (c / 8))

/-- Connectedness. -/
def connected (r : Row) : Bool :=
  ((List.range r.w.length).foldl (fun s _ => reachStep r s) [0]).length == r.w.length

/-- The paper's enumeration: `1 ≤ v ≤ 2g - 2 + m` vertices, weights of sum at most `g`, exactly
`g + v - 1 - Σ w` edges, any legs; keep the connected stable ones, in normal form. -/
def candidates (g m : ℕ) : List Row :=
  (List.range' 1 (2 * g - 2 + m)).flatMap fun v =>
    ((tuples (g + 1) v).filter fun w => w.sum ≤ g).flatMap fun w =>
      let pc := pairCodes v
      let edgeSets := ((tuples pc.length (g + v - 1 - w.sum)).filter nondecr).map
        fun idx => idx.map fun i => pc.getD i 0
      edgeSets.flatMap fun es => (tuples v m).filterMap fun legs =>
        let r : Row := ⟨w, legs, es⟩
        if stable r && connected r then some (canon r) else none

/-- The stable graphs of type `(g, m)`, in the paper's row order. -/
def graphs (g m : ℕ) : List Row :=
  sortBy (fun r s => r.edges.length < s.edges.length ||
    (r.edges.length == s.edges.length && Row.lt r s)) (candidates g m).dedup

/-- Contracting the edge coded `c`: a loop adds one to its vertex's weight; a nonloop merges its
endpoints, adding their weights. -/
def contract (r : Row) (c : ℕ) : Row :=
  let a := c / 8
  let b := c % 8
  let es := r.edges.erase c
  if a = b then canon { r with w := r.w.set a (r.w.getD a 0 + 1), edges := es }
  else
    let σ : ℕ → ℕ := fun x => if x = b then a else if b < x then x - 1 else x
    canon { w := (r.w.set a (r.w.getD a 0 + r.w.getD b 0)).eraseIdx b
            legs := r.legs.map σ
            edges := sortN (es.map fun c => code (σ (c / 8)) (σ (c % 8))) }

/-- The table computed from the enumeration: for each row, the rows of its one-edge
contractions. -/
def genTable (g m : ℕ) : List (List ℕ) :=
  let rows := graphs g m
  rows.map fun r => sortN (r.edges.map fun c => rows.idxOf (contract r c) + 1).dedup

/-- **The paper's table is the output of its enumeration**, row for row, in the four types
`(1, 1)`, `(1, 2)`, `(2, 0)`, `(1, 3)` (2, 5, 7 and 23 graphs). -/
theorem genTable_eq : genTable 1 1 = table11 ∧ genTable 1 2 = table12 ∧
    genTable 2 0 = table20 ∧ genTable 1 3 = table13 := by
  decide +kernel

/-- Type `(2, 1)`, outside the paper's list, by the same enumeration: 16 graphs; 30 pairs have no
common refinement, 88 have a greatest one, and 2 have common refinements but no greatest one. -/
theorem counts_two_one : counts (genTable 2 1) = (30, 88, 2) := by
  decide +kernel

end StableGraphs

end Literature.Alderliefste2612_00412MembershipNerves
