/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78ContourCat
import Grothendieck.Attr

/-!
# Folder 78, page 50: geometric realisations of a combinatorial polygon

Page 50 of folder 78 (transcription `transcripts/78/batch-03.fr.tex`) recalls what a geometric
realisation of a combinatorial polygon `Π = (S, A, R)` is: maps `φ_S : S → E` (vertices to
points of an affine space) and `φ_A : A → Dr(E)` (edges to lines) compatible with incidence. The
page then makes two claims.

* If `φ_S(s) ≠ φ_S(s')` whenever `s`, `s'` are adjacent, then `φ_A` is determined by `φ_S`, and
  `φ_S` can otherwise be chosen arbitrarily.
* A realisation is *faithful* (« fidèle ») if `φ_S(s) ∈ φ_A(a) ⟹ s` is incident to `a`. This
  implies that `φ_S` and `φ_A` are injective and that their images form a polygon of `E`.

The page numbers are those of the archive (our transcription). Contours are
`Folder78ContourCat.Contour`; a line of `E` is an affine subspace whose direction has dimension
`1` (`IsLine`).

For the second claim we assume that two distinct vertices lie on at most one common edge. This
holds for the `n`-gons with `n ≥ 3`. For the digon (`n = 2`), each vertex lies on each edge, so
every realisation is faithful.

## Main results

* `phiA_of_phiS`: `φ_A` exists and is unique once `φ_S` separates adjacent vertices.
* `faithful_spec`: a faithful realisation is injective on vertices and on edges, and
  `φ_S(s) ∈ φ_A(a) ⟺ s` is incident to `a`, so the image is a copy of `Π`.

## References

* A. Grothendieck, folder 78 (Montpellier), p. 50.
-/

@[expose] public section

universe u

namespace Grothendieck.Folder78Incidence

open Folder78ContourCat

variable {k V P : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]

variable (k) in
/-- A line of the affine space `E`: an affine subspace with a direction of dimension `1`. -/
def IsLine (L : AffineSubspace k P) : Prop := Module.finrank k L.direction = 1

variable (k) in
theorem isLine_pair {p q : P} (hpq : p ≠ q) : IsLine k line[k, p, q] := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 hpq)]

/-- A line through two distinct points is the line they span. -/
theorem line_eq {L : AffineSubspace k P} (hL : IsLine k L) {p q : P} (hpq : p ≠ q) (hp : p ∈ L)
    (hq : q ∈ L) : line[k, p, q] = L := by
  have : FiniteDimensional k L.direction := Module.finite_of_finrank_eq_succ hL
  have hle := affineSpan_pair_le_of_mem_of_mem hp hq
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
    ⟨p, left_mem_affineSpan_pair k p q⟩ hle
  refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
  rw [hL]
  exact isLine_pair k hpq

/-! ## The two ends of an edge, the two edges at a vertex -/

variable (X : Contour.{u})

/-- One end of the edge `a`. -/
noncomputable def e1 (a : X.A) : {s // X.R s a} := (nonempty_of_card (X.deg_A a)).some

/-- The other end of the edge `a`. -/
noncomputable def e2 (a : X.A) : {s // X.R s a} := oth (X.deg_A a) (e1 X a)

theorem e1_ne_e2 (a : X.A) : (e1 X a).val ≠ (e2 X a).val := fun h =>
  oth_ne (X.deg_A a) (e1 X a) (Subtype.ext h).symm

theorem eq_e1_or_e2 {a : X.A} {s : X.S} (h : X.R s a) : s = (e1 X a).val ∨ s = (e2 X a).val := by
  by_cases h1 : (⟨s, h⟩ : {s // X.R s a}) = e1 X a
  · exact Or.inl (congrArg Subtype.val h1)
  · exact Or.inr (congrArg Subtype.val (eq_oth (X.deg_A a) h1))

/-- One edge at the vertex `s`. -/
noncomputable def b1 (s : X.S) : {a // X.R s a} := (nonempty_of_card (X.deg_S s)).some

/-- The other edge at the vertex `s`. -/
noncomputable def b2 (s : X.S) : {a // X.R s a} := oth (X.deg_S s) (b1 X s)

theorem b1_ne_b2 (s : X.S) : (b1 X s).val ≠ (b2 X s).val := fun h =>
  oth_ne (X.deg_S s) (b1 X s) (Subtype.ext h).symm

/-! ## Page 50 -/

/-- **Page 50, b).** If `φ_S` separates adjacent vertices, the map `φ_A : A → Dr(E)` compatible
with incidence exists and is unique: « `φ_A` est connu quand on connaît `φ_S`, qui peut être pris
arbitrairement par ailleurs ». -/
@[montpellier "78, 50"]
theorem phiA_of_phiS (φS : X.S → P)
    (hadj : ∀ a s s', X.R s a → X.R s' a → s ≠ s' → φS s ≠ φS s') :
    ∃! φA : X.A → AffineSubspace k P, (∀ a, IsLine k (φA a)) ∧ ∀ s a, X.R s a → φS s ∈ φA a := by
  have hne : ∀ a, φS (e1 X a).val ≠ φS (e2 X a).val := fun a =>
    hadj a _ _ (e1 X a).property (e2 X a).property (e1_ne_e2 X a)
  refine ⟨fun a => line[k, φS (e1 X a).val, φS (e2 X a).val],
    ⟨fun a => isLine_pair k (hne a), fun s a h => ?_⟩, fun ψ ⟨hl, hm⟩ => funext fun a => ?_⟩
  · rcases eq_e1_or_e2 X h with rfl | rfl
    · exact left_mem_affineSpan_pair k _ _
    · exact right_mem_affineSpan_pair k _ _
  · exact (line_eq (hl a) (hne a) (hm _ a (e1 X a).property) (hm _ a (e2 X a).property)).symm

/-- **Page 50.** A realisation `(φ_S, φ_A)` is faithful (« fidèle ») if
`φ_S(s) ∈ φ_A(a) ⟹ s` incident to `a`. -/
def IsFaithful (φS : X.S → P) (φA : X.A → AffineSubspace k P) : Prop :=
  ∀ s a, φS s ∈ φA a → X.R s a

/-- **Page 50.** A faithful realisation has `φ_S`, `φ_A` injective, and the images
`S̄ = φ_S(S)`, `Ā = φ_A(A)` with the incidence `p ∈ L` form a copy of `Π`: `φ_S(s) ∈ φ_A(a)` iff
`s` is incident to `a`. Assumed: two distinct vertices lie on at most one common edge (`n ≥ 3`). -/
@[montpellier "78, 50"]
theorem faithful_spec (φS : X.S → P) (φA : X.A → AffineSubspace k P)
    (hc : ∀ s a, X.R s a → φS s ∈ φA a) (hf : IsFaithful X φS φA)
    (hX : ∀ a a' s s', a ≠ a' → s ≠ s' → X.R s a → X.R s' a → X.R s a' → X.R s' a' → False) :
    Function.Injective φS ∧ Function.Injective φA ∧ ∀ s a, φS s ∈ φA a ↔ X.R s a := by
  refine ⟨fun s s' h => ?_, fun a a' h => ?_, fun s a => ⟨hf s a, hc s a⟩⟩
  · by_contra hne
    have h1 : ∀ b : {a // X.R s a}, X.R s' b.val := fun b =>
      hf s' b.val (h ▸ hc s b.val b.property)
    exact hX _ _ s s' (b1_ne_b2 X s) hne (b1 X s).property (h1 _) (b2 X s).property (h1 _)
  · by_contra hne
    have h1 : ∀ t : {s // X.R s a}, X.R t.val a' := fun t =>
      hf t.val a' (h ▸ hc t.val a t.property)
    exact hX a a' _ _ hne (e1_ne_e2 X a) (e1 X a).property (e2 X a).property (h1 _) (h1 _)

end Grothendieck.Folder78Incidence
