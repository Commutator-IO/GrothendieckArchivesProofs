/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Lines
public import Grothendieck.Combinatorics.Folder74Symmetries
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Grothendieck.Attr
import LeanPool.TwentySevenLines.TrihedralPairs

/-!
# Folder 74: bases and pavés of the cubic graph (pages 25, 28, 62–63, 66)

The cubic graph of folder 74 is the graph of the twenty-seven lines, `Folder69.C` on `Fin 27`,
two lines linked when they meet. A *triad* is three pairwise non-linked lines; a *base*
(« hexaplet », p. 46) six pairwise non-linked lines; a *pavé* (« bitriangle ») nine lines on which
the graph is the pavé `3 × 3` (`Folder74.rook`: two cells linked when they share a row or a
column).

## Main results

* (p. 28, Prop.) every triad lies in exactly two bases (`page28_two_bases`);
* (p. 28) there are `72` bases (`card_bases`);
* (p. 63, (20)) a triad `τ` lies in exactly one pavé, formed of `τ` and the six lines linked to
  exactly two lines of `τ` (`page63`); `Folder74Lines.page64_hbar` shows these six form a
  hexagon;
* (pp. 25, 62, 66) there are `120` pavés (`card_paves`).

## Implementation notes

The automorphisms of the graph are transitive on triads (`triad_transitive`, from the
transitivity on ordered skew pairs and the orbits of row 3° of folder 69, p. 61), so the
statements about one triad are checked by the kernel on `τ₀ = {a₀, a₁, a₂}` only and moved by
automorphisms. `72` and `120` then come by double counting against the `720` triads
(`Folder74Lines.card_triads`): a base contains `C(6, 3) = 20` triads and a triad lies in two
bases; a pavé contains six triads (its transversals, `rookTriads`) and a triad lies in one pavé.
A direct enumeration of the `6`-subsets (or of the pavés as `Finset`s) runs the kernel out of
memory.

## Not formalised

The `36` double-sixes (« bitriades », p. 28), the `40` trihexagons (p. 28) and the `120`
hexagons of linked triads (p. 46), which need the bases or the pavés listed; pp. 68–70.

## References

* A. Grothendieck, folder 74, pp. 25, 28, 46–47, 62–64, 66; modernised reading
  `transcripts/74/74.modern.tex`
* lean-pool, `LeanPool.TwentySevenLines` (the proofs taken from there)
-/

@[expose] public section

namespace Grothendieck.Folder74Counts

open Folder69 Folder69Skew Folder74Lines

/-! ## Bases -/

/-- The bases (« hexaplets »): six pairwise non-linked lines. -/
def bases : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 6).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ C.Adj x y

theorem mem_triads {τ : Finset (Fin 27)} :
    τ ∈ triads ↔ τ.card = 3 ∧ ∀ x ∈ τ, ∀ y ∈ τ, ¬ C.Adj x y := by
  simp [triads, Finset.mem_powersetCard]

theorem mem_bases {B : Finset (Fin 27)} :
    B ∈ bases ↔ B.card = 6 ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ C.Adj x y := by
  simp [bases, Finset.mem_powersetCard]

/-- `L(τ)`: the lines outside `τ` linked to no line of `τ` (p. 47). -/
def Lset (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ ∀ y ∈ τ, ¬ C.Adj x y

/-- The triads linked to `τ` (p. 46: disjoint from `τ`, with discrete union). -/
def linkedF (τ : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  ((Lset τ).powersetCard 3).filter fun σ => ∀ x ∈ σ, ∀ y ∈ σ, ¬ C.Adj x y

/-- The triad `{a₀, a₁, a₂}`. -/
def τ₀ : Finset (Fin 27) := {0, 1, 2}

theorem linkedF_τ₀ : (linkedF τ₀).card = 2 :=
  LeanPool.TwentySevenLines.skewExtensions_baseTriple

theorem τ₀_mem : τ₀ ∈ triads :=
  LeanPool.TwentySevenLines.baseTriple_mem

/-- **The automorphisms are transitive on triads.** -/
theorem triad_transitive {τ : Finset (Fin 27)} (hτ : τ ∈ triads) :
    ∃ h : C ≃g C, τ = τ₀.image h :=
  LeanPool.TwentySevenLines.exists_iso_skewTriple hτ

theorem image_mem_bases (h : C ≃g C) {B : Finset (Fin 27)} (hB : B ∈ bases) :
    B.image h ∈ bases :=
  LeanPool.TwentySevenLines.image_mem_sixes h hB

/-- Moving a triad by an automorphism does not change the number of members of an invariant
family containing it. -/
theorem card_filter_image (F : Finset (Finset (Fin 27)))
    (hF : ∀ (h : C ≃g C) X, X ∈ F → X.image h ∈ F) (h : C ≃g C) (τ : Finset (Fin 27)) :
    (F.filter (τ.image h ⊆ ·)).card = (F.filter (τ ⊆ ·)).card :=
  LeanPool.TwentySevenLines.card_filter_image F hF h τ

theorem mem_linkedF {τ σ : Finset (Fin 27)} (h : σ ∈ linkedF τ) :
    σ.card = 3 ∧ Disjoint τ σ ∧ (∀ x ∈ σ, ∀ y ∈ τ, ¬ C.Adj x y) ∧
      ∀ x ∈ σ, ∀ y ∈ σ, ¬ C.Adj x y :=
  LeanPool.TwentySevenLines.mem_skewExtensions h

/-- The bases containing a triad `τ` are the `τ ∪ σ`, `σ` a triad linked to `τ`. -/
theorem bases_above {τ : Finset (Fin 27)} (hτ : τ ∈ triads) :
    (bases.filter (τ ⊆ ·)).card = (linkedF τ).card :=
  LeanPool.TwentySevenLines.sixes_above hτ

/-- **Page 28, Proposition.** Every triad lies in exactly two bases. -/
@[montpellier "74, 28"]
theorem page28_two_bases : ∀ τ ∈ triads, (bases.filter (τ ⊆ ·)).card = 2 :=
  LeanPool.TwentySevenLines.two_sixes

/-- **Page 28.** There are `72` bases. -/
@[montpellier "74, 28"]
theorem card_bases : bases.card = 72 :=
  LeanPool.TwentySevenLines.card_sixes

/-! ## Pavés -/

/-- A pavé (bitriangle): nine lines on which the graph is the pavé `3 × 3`. -/
def IsPave (X : Finset (Fin 27)) : Prop :=
  ∃ e : Fin 9 ↪ Fin 27, (∀ u v, C.Adj (e u) (e v) ↔ Folder74.rook.Adj u v) ∧
    Finset.univ.map e = X

/-- The pavés of the cubic graph. -/
noncomputable def paves : Finset (Finset (Fin 27)) := by
  classical exact (Finset.univ.powersetCard 9).filter IsPave

theorem card_of_isPave {X : Finset (Fin 27)} (h : IsPave X) : X.card = 9 :=
  LeanPool.TwentySevenLines.card_of_isTrihedralPair h

theorem mem_paves {X : Finset (Fin 27)} : X ∈ paves ↔ IsPave X :=
  LeanPool.TwentySevenLines.mem_trihedralPairs

/-- The lines outside `τ` linked to exactly two lines of `τ`. -/
def lev2 (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ (τ.filter (C.Adj x)).card = 2

/-- The pavé of a triad (p. 63): `τ` and the six lines linked to exactly two lines of `τ`. -/
def paveOf (τ : Finset (Fin 27)) : Finset (Fin 27) := τ ∪ lev2 τ

/-- The cells of the pavé `3 × 3` read off a set of nine lines (`Folder74Lines.paveCells`). -/
def cellsOf (X : Finset (Fin 27)) (k : Fin 9) : Fin 27 :=
  (paveCells ((List.finRange 27).filter fun x => decide (x ∈ X))).getD k 0

/-- A finite check that `cellsOf X` labels `X` as a pavé. -/
def Check (X : Finset (Fin 27)) : Prop :=
  (∀ u v : Fin 9, cellsOf X u = cellsOf X v → u = v) ∧
    (∀ u v : Fin 9, mt (cellsOf X u) (cellsOf X v) = Folder74.radj u v) ∧
    Finset.univ.image (cellsOf X) = X

instance : DecidablePred Check := fun X => by unfold Check; infer_instance

theorem isPave_of_check {X : Finset (Fin 27)} (h : Check X) : IsPave X :=
  LeanPool.TwentySevenLines.isTrihedralPair_of_check h

theorem check_paveOf_τ₀ : Check (paveOf τ₀) := by
  decide +kernel

theorem image_isPave (h : C ≃g C) {X : Finset (Fin 27)} (hX : IsPave X) : IsPave (X.image h) :=
  LeanPool.TwentySevenLines.image_isTrihedralPair h hX

theorem lev2_image (h : C ≃g C) (τ : Finset (Fin 27)) : lev2 (τ.image h) = (lev2 τ).image h := by
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  have hf : (τ.image h).filter (C.Adj (h y)) = (τ.filter (C.Adj y)).image h := by
    rw [Finset.filter_image]
    exact congrArg (Finset.image h) (Finset.filter_congr fun z _ => h.map_adj_iff)
  rw [lev2, Finset.mem_filter, h.injective.mem_finset_image, h.injective.mem_finset_image, lev2,
    Finset.mem_filter, hf,
    Finset.card_image_of_injective _ h.injective]
  simp only [Finset.mem_univ, true_and]

theorem paveOf_image (h : C ≃g C) (τ : Finset (Fin 27)) :
    paveOf (τ.image h) = (paveOf τ).image h := by
  rw [paveOf, paveOf, Finset.image_union, lev2_image]

theorem isPave_paveOf {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : IsPave (paveOf τ) := by
  obtain ⟨h, rfl⟩ := triad_transitive hτ
  rw [paveOf_image]
  exact image_isPave h (isPave_of_check check_paveOf_τ₀)

/-- The independent `3`-sets of the pavé `3 × 3` (its transversals). -/
def rookTriads : Finset (Finset (Fin 9)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ Folder74.rook.Adj x y

theorem card_rookTriads : rookTriads.card = 6 :=
  LeanPool.TwentySevenLines.card_gridTransversals

theorem rook_two : ∀ s ∈ rookTriads, ∀ u, u ∉ s → (s.filter (Folder74.rook.Adj u)).card = 2 :=
  LeanPool.TwentySevenLines.grid_two

/-- The triads contained in a pavé are the images of the transversals. -/
theorem triads_in_pave (e : Fin 9 ↪ Fin 27)
    (hadj : ∀ u v, C.Adj (e u) (e v) ↔ Folder74.rook.Adj u v) :
    triads.filter (· ⊆ Finset.univ.map e) = rookTriads.image (Finset.map e) :=
  LeanPool.TwentySevenLines.skewTriples_in_trihedralPair e hadj

theorem pave_eq {X τ : Finset (Fin 27)} (hX : IsPave X) (hτ : τ ∈ triads) (hτX : τ ⊆ X) :
    X = paveOf τ :=
  LeanPool.TwentySevenLines.trihedralPair_eq hX hτ hτX

/-- **Page 63, (20).** A triad `τ` lies in exactly one pavé, formed of `τ` and the six lines of
`S ∖ τ` linked to exactly two lines of `τ`. -/
@[montpellier "74, 63"]
theorem page63 : ∀ τ ∈ triads, ∀ X, X ∈ paves ∧ τ ⊆ X ↔ X = paveOf τ :=
  LeanPool.TwentySevenLines.subset_trihedralPair_iff

/-- **Pages 25, 62, 66.** There are `120` pavés. -/
@[montpellier "74, 25, 62, 66"]
theorem card_paves : paves.card = 120 :=
  LeanPool.TwentySevenLines.card_trihedralPairs

end Grothendieck.Folder74Counts
