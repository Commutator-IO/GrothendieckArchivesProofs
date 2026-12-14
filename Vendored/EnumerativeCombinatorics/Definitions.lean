/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib
public import EnumerativeCombinatorics.Attr

/-!
# Definitions of Chapters 1-7

The definitions in which the main results of Chapters 1, 2, 3 and 4 of Stanley, *Enumerative
Combinatorics* Vol. 1, and of Chapters 5, 6 and 7 of Vol. 2 and the appendices to Chapter 7, are
stated.
-/

@[expose] public section

namespace EnumerativeCombinatorics

/-! ### Generating functions and words (Sections 1.1-1.2) -/

section GeneratingFunctions

open Finset

end GeneratingFunctions

/-! ### Lattice paths (Section 1.2) -/

section LatticePaths

open Finset

end LatticePaths

/-! ### Statistics of words and permutations (Sections 1.3-1.4) -/

section PermutationStatistics

open Finset Polynomial

variable {α : Type*} [LinearOrder α] {n : ℕ}

end PermutationStatistics

/-! ### The standard form and the cycle indicator (Section 1.3) -/

section Cycles

open Finset

variable {n : ℕ}

end Cycles

/-! ### Inversion tables (Section 1.3) -/

section Inversions

open Finset Polynomial

variable {n : ℕ}

end Inversions

/-! ### Excedances (Section 1.4) -/

section Excedances

open Finset

variable {n : ℕ}

end Excedances

/-! ### Compatible functions (Section 1.4) -/

section Compatible

open Finset

variable {n : ℕ}

end Compatible

/-! ### The Foata map and the inverse descent set (Section 1.4) -/

section Foata

open Finset Polynomial
open scoped List

variable {α : Type*} [LinearOrder α] {n : ℕ}

end Foata

/-! ### Pattern avoidance (Section 1.5) -/

section PatternAvoidance

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

end PatternAvoidance

/-! ### Binary trees and increasing trees (Section 1.5) -/

section IncreasingTrees

open Finset

variable {n : ℕ}

end IncreasingTrees

/-! ### The secant and tangent series (Section 1.6) -/

section SecTan

open Finset PowerSeries

end SecTan

/-! ### Flip equivalence of binary trees (Section 1.6) -/

section FlipEquivalence

open Finset

end FlipEquivalence

/-! ### The ab-index and the cd-index (Section 1.6) -/

section CDIndex

open Finset

variable {n : ℕ}

end CDIndex

/-! ### q-binomial coefficients and partition counts (Section 1.7) -/

section QBinomial

open Finset Polynomial

end QBinomial

/-! ### Parts and conjugates of partitions (Sections 1.7-1.8) -/

section Partitions

open Finset Polynomial

end Partitions

/-! ### q-multinomial coefficients (Section 1.7) -/

section QMultinomial

open Finset Polynomial

variable (R : Type*) [CommSemiring R]

end QMultinomial

/-! ### The equivalences of the Twelvefold Way (Section 1.9) -/

section TwelvefoldWay

open Finset

variable {N X : Type*}

end TwelvefoldWay

/-! ### Complete flags (Section 1.10) -/

section Flags

open Finset

variable (F : Type*) [Field F] [Fintype F] {n : ℕ}

end Flags

/-! ### Monic irreducible polynomials and partitions (Section 1.10) -/

section MonicIrreducible

open Finset Polynomial

end MonicIrreducible

/-! ### Orbit types (Section 1.10) -/

section OrbitType

open Finset Polynomial

variable {K : Type*} [Field K] {n : ℕ}

end OrbitType

/-! ### Conjugacy classes of matrices (Section 1.10) -/

section ConjClasses

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

end ConjClasses

/-! ### The cycle indicator of matrices (Section 1.10) -/

section CycleIndicator

open Finset Polynomial

variable (F : Type*) [Field F] [Fintype F]

end CycleIndicator

/-! ## Chapter 2 -/

/-! ### The weighted counts `f_=`, `f_≥`, `f_≤` (Section 2.1) -/

section Sieve

open Finset

variable {A S G : Type*} [Fintype A] [DecidableEq S] [AddCommMonoid G]

end Sieve

/-! ### The maps `φ`, `ψ` of Theorem 2.1.1 (Section 2.1) -/

section SubsetSums

open Finset

variable {S K : Type*} [Fintype S] [DecidableEq S]

end SubsetSums

/-! ### The index sequence of Proposition 2.2.6 (Section 2.2) -/

section Boundary

end Boundary

/-! ### Rook numbers, hit numbers and Ferrers boards (Sections 2.3-2.4) -/

section Rooks

open Finset Polynomial

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

end Rooks

section Menage

open Finset Polynomial

end Menage

/-! ### Unimodal sequences and V-partitions (Section 2.5) -/

section Unimodal

open Finset

end Unimodal

/-! ### Sign-reversing involutions (Section 2.6) -/

section InvolutionPrinciple

variable {ι κ : Type*} (τ : ι → ι) (τ' : κ → κ) (f : ι ≃ κ)

end InvolutionPrinciple

section SieveEquivalence

variable {ι κ : Type*} (Y : Set ι) (Y' : Set κ) (f : ι ≃ κ) (g : Y ≃ Y')

end SieveEquivalence

/-! ### Nonintersecting lattice paths (Section 2.7) -/

section LatticePathDeterminants

open Finset

end LatticePathDeterminants

/-! ## Chapter 3 -/

/-! ### Posets: chains, ranks, lattices, order complexes, flag vectors (Sections 3.1-3.13) -/

section PosetGraded

open Finset Polynomial Order IncidenceAlgebra

/-! ### Chains, gradings and ranks (Sections 3.1-3.2) -/

section Chains

variable {α : Type*} [PartialOrder α]

end Chains

namespace Hat

variable (α : Type*)

end Hat

/-! ### Lattices, order ideals and linear extensions (Sections 3.3-3.5) -/

section Lattices

variable (α : Type*) [PartialOrder α]

variable [Fintype α] [DecidableEq α] [DecidableLE α]

end Lattices

/-! ### Order complexes and Eulerian posets (Sections 3.6-3.8) -/

section Eulerian

variable (α : Type*) [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

end Eulerian

/-! ### Zeta polynomials and flag vectors (Sections 3.12-3.14) -/

section Flags

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

end Flags

end PosetGraded

/-! ### Lattices as properties of a poset (Section 3.3) -/

section PosetLattice

variable {α : Type*}

section Poset

variable [PartialOrder α]

end Poset

end PosetLattice

/-! ### The lattice of flats of a finite set of vectors (Section 3.3) -/

section PosetFlats

variable (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

namespace Flats

variable {K} {S : Finset V}

end Flats

end PosetFlats

/-! ### Chain counts (Section 3.6) -/

section PosetChains

open Finset IncidenceAlgebra

end PosetChains

/-! ### The Möbius algebra (Section 3.9) -/

section IncidenceAlgebraMoebiusAlgebra

open Finset Polynomial IncidenceAlgebra

namespace MeetMonoid

variable {L : Type*}

end MeetMonoid

open MeetMonoid

variable {L : Type*} [Lattice L] [BoundedOrder L] (K : Type*) [CommRing K]

variable [Fintype L] [DecidableEq L] [DecidableLE L] [LocallyFiniteOrder L]

end IncidenceAlgebraMoebiusAlgebra

/-! ### Hyperplane arrangements (Section 3.11) -/

section HyperplaneArrangement

open Module Polynomial Finset Pointwise

/-! ### Hyperplanes and arrangements (p. 321) -/

section Field

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Arrangement


end Arrangement

end Field

/-! ### Regions of a real arrangement (pp. 325-326) -/

namespace Arrangement


end Arrangement

/-! ### Arrangements defined over `ℤ` (p. 328) -/

namespace IntArrangement


end IntArrangement

/-! ### The Shi arrangement (p. 330) -/

end HyperplaneArrangement

/-! ### Zeta units, natural labelings and R-labelings (Sections 3.12-3.14) -/

section IncidenceAlgebraLabelings

open IncidenceAlgebra

variable {α : Type*} [PartialOrder α]

end IncidenceAlgebraLabelings

/-! ### The R-labeling of `J(P)` (Section 3.14) -/

section PosetLowerSetLabel

open Finset

section RLabelings

variable {α : Type*} [PartialOrder α]

end RLabelings

end PosetLowerSetLabel

/-! ### (P,ω)-partitions (Section 3.15) -/

section PPartition

open Finset Polynomial Order

variable {α : Type*} [PartialOrder α] {p : ℕ}

/-! ### (P,ω)-partitions and their multivariate generating function -/

/-! ### Specializations -/

variable [Fintype α] [DecidableEq α] [DecidableLE α]

omit [Fintype α] [DecidableEq α] [DecidableLE α]

/-! ### Reciprocity -/

/-! ### Natural labelings -/

end PPartition

/-! ### Eulerian posets and the cd-index (Sections 3.16-3.17) -/

section PosetEulerian

open Finset Polynomial

/-! ### Simplicial posets (Section 3.16, p. 353) -/

section Simplicial

variable (α : Type*) [PartialOrder α] [OrderBot α]

end Simplicial

/-! ### The toric `h`- and `g`-polynomials (Section 3.16, (3.74)-(3.76)) -/

section Toric

variable (α : Type*) [PartialOrder α] [OrderBot α] [Fintype α] [DecidableEq α]
  [LocallyFiniteOrder α]

end Toric

/-! ### The `ab`-index (Section 3.17, p. 359) -/

section ABIndex

variable (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]
  [BoundedOrder α]

end ABIndex

/-! ### Spans of flag `h`-vectors of Eulerian posets (Section 3.17, p. 362) -/

section FlagSpan

end FlagSpan

end PosetEulerian

/-! ### Binomial posets and rank-selected intervals (Sections 3.18-3.19) -/

section IncidenceAlgebraBinomial

open Finset PowerSeries

/-! ### Binomial posets (Section 3.18) -/

section Binomial

variable (α : Type*) [PartialOrder α]

namespace FinDimSubspace

variable (F : Type*) [Field F]

end FinDimSubspace

variable [OrderBot α]

namespace Veronese

variable {α} (k : ℕ)

end Veronese

end Binomial

/-! ### The reduced incidence algebra (Section 3.18) -/

section Reduced

variable (K : Type*) [Field K] {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

variable (α) [DecidableEq α]

end Reduced

/-! ### Rank-selected intervals (Section 3.19) -/

section RankSelected

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

variable (K : Type*) [Ring K]

end RankSelected

end IncidenceAlgebraBinomial

/-! ### Promotion and evacuation (Section 3.20) -/

section PosetPromotion

section Labels

variable {α : Type*}

variable [Fintype α]

end Labels

section Promotion

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

end Promotion

section Words

end Words

end PosetPromotion

/-! ### Differential posets (Section 3.21) -/

section PosetDifferential

open Finset

section Differential

variable (α : Type*) [PartialOrder α]

end Differential

section Operators

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

end Operators

section Counts

variable (α : Type*) [PartialOrder α] [OrderBot α]

end Counts

section Exp

variable {A : Type*} [Ring A] [Algebra ℚ A]

end Exp

section Levels

variable (K : Type*) [CommRing K] (α : Type*) [PartialOrder α]

end Levels

end PosetDifferential

/-! ### Young's lattice (Section 3.21) -/

section PosetYoung

end PosetYoung

/-! ## Chapter 4 -/

section RationalSeriesBasic

open Finset Polynomial

/-! ### Rational power series (Sections 4.1-4.2) -/

section RationalSeries

end RationalSeries

/-! ### Quasipolynomials (Section 4.4) -/

section Quasipolynomials

variable {K : Type*}

end Quasipolynomials

/-! ### Linear homogeneous diophantine equations (Section 4.5) -/

section Diophantine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

end Diophantine

/-! ### Faces and triangulations of pointed cones (Section 4.5, pp. 549-552) -/

section Cones

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

namespace TriangHat

variable (Γ : Finset (PointedCone 𝕜 V))

end TriangHat

variable {ι : Type*}

end Cones

end RationalSeriesBasic

/-! ### Rational functions, recurrences and quasipolynomials (Sections 4.1-4.4) -/

section RationalSeriesOneVariable

open Finset Polynomial

variable {K : Type*}

section Field

variable [Field K]

end Field

section Recurrence

variable [Semiring K]

end Recurrence

section Quasipolynomials

variable [Semiring K]

end Quasipolynomials

end RationalSeriesOneVariable

/-! ### The boundary and interior of a triangulation (Section 4.5) -/

section PolyhedralTriangulations

section Triangulations

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V]
  [Module 𝕜 V]

end Triangulations

end PolyhedralTriangulations

/-! ### Simplicial monoids (Section 4.5) -/

section PolyhedralSimplicialMonoids

variable {ι : Type*}

variable [Fintype ι]

end PolyhedralSimplicialMonoids

/-! ### Magic squares and polytopes (Section 4.6) -/

section PolyhedralPolytopes

open Finset Polynomial Pointwise

/-! ### Magic squares (Section 4.6.1) -/

section MagicSquares

end MagicSquares

/-! ### Polytopes and lattice points (Section 4.6.2) -/

section Polytopes

variable {ι : Type*} [Fintype ι]

end Polytopes

end PolyhedralPolytopes

/-! ### Digraphs, walks and factors of words (Sections 4.7.1-4.7.3) -/

section DigraphTransferMatrix

open Finset Polynomial

namespace FinDigraph


end FinDigraph

end DigraphTransferMatrix

/-! ### Free monoids and compositions (Sections 4.7.4-4.7.5) -/

section DigraphFreeMonoids

open Finset PowerSeries

open scoped Computability

section FreeMonoids

variable {α R : Type*} [CommRing R]

open Classical in
/-- The generating function `C(λ) = ∑_{u ∈ C} w(u) λ^{ℓ(u)}` of a set `C` of words over a finite
alphabet: the coefficient of `λⁿ` is `∑_{u ∈ Cₙ} w(u)`, the words of length `n` being enumerated as
`List.ofFn v` for `v : Fin n → α` (p. 581). -/
@[enumerative_combinatorics "def_4_7_p581_weight_gf"]
noncomputable def wordGF [Fintype α] (w : α → R) (C : Language α) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ v : Fin n → α with List.ofFn v ∈ C, ∏ i, w (v i)

/-- Unique circular factorization (UCF) of `B*` (p. 581): whenever `u = b₁ ⋯ b_k` with `bᵢ ∈ B`
is written `u = x y` and the cyclic shift `y x` lies in `B*`, the cut between `x` and `y` is one
of the cuts of the factorization, i.e. `x = b₁ ⋯ b_j` for some `j`. (The book takes `i ∈ [n]`,
i.e. `y ≠ []`; for `y = []` the conclusion holds with `j = k`.) -/
def HasUCF (B : Language α) : Prop :=
  ∀ L : List (List α), (∀ b ∈ L, b ∈ B) → ∀ x y : List α, x ++ y = L.flatten →
    y ++ x ∈ B∗ → ∃ j, x = (L.take j).flatten

/-- `B*` is very pure (p. 581): it is freely generated by `B` and has unique circular
factorization. -/
@[enumerative_combinatorics "def_4_7_p581_very_pure"]
def IsVeryPure (B : Language α) : Prop :=
  InformationTheory.IsUniquelyDecodable (B : Set (List α)) ∧ HasUCF B

end FreeMonoids

section Compositions

variable {R : Type*} [CommRing R]

end Compositions

end DigraphFreeMonoids

/-! ## Chapter 5 -/

/-! ### Volume 1 definitions in which Chapter 5 is stated -/

section PowerSeriesBinomialPow

open PowerSeries

end PowerSeriesBinomialPow

section ExponentialFormulaBasic

open Finset PowerSeries

/-! ### Partitions of a finite set (Sections 5.1, 5.5) -/

/-! ### The series `∑ f(n) xⁿ / n` (Sections 5.1, 5.5) -/

/-! ### Composition of power series (Sections 5.1-5.4) -/

/-- `g` is a compositional inverse of `f`: both have zero constant term and
`f(g(x)) = g(f(x)) = x` (EC2 p. 14, Example 5.2.5; recalled p. 36). -/
@[enumerative_combinatorics "def_5_2_p14_compositional_inverse"]
def IsCompInverse {K : Type*} [CommRing K] (f g : PowerSeries K) : Prop :=
  constantCoeff f = 0 ∧ constantCoeff g = 0 ∧ f.subst g = X ∧ g.subst f = X

end ExponentialFormulaBasic

/-! ### The exponential and compositional formulas (Sections 5.1-5.2) -/

section ExponentialFormula

open Finset PowerSeries

section Sums

variable {K : Type*} [CommRing K] [Algebra ℚ K]

end Sums

/-! #### The partition induced on the blocks below a block (p. 7) -/

section InducedBlockPartition

variable {α : Type*} [DecidableEq α] {S : Finset α}

end InducedBlockPartition

/-! #### Multiplicative functions on `Π = (Π_1, Π_2, …)` (pp. 7-8) -/

section Multiplicative

variable {K : Type*} [CommRing K]

end Multiplicative

end ExponentialFormula

/-! ### Trees (Section 5.3) -/

section Tree

open Finset PowerSeries

open scoped Computability

/-- A planted forest on `V` (p. 23): a predecessor map `π : V → V ⊔ {⊥}` (`none` is `⊥`), extended
by `π(⊥) = ⊥`, such that every `v ∈ V` reaches `⊥` after finitely many steps. -/
@[enumerative_combinatorics "def_5_3_p23_planted_forest"]
structure PlantedForest (V : Type*) where
  /-- The predecessor of a vertex, `none` for a root. -/
  parent : V → Option V
  exists_iterate_eq_none : ∀ v, ∃ j, (fun o => o.bind parent)^[j] (some v) = none

/-- Two planted forests with the same predecessor map are equal. -/
@[ext]
theorem PlantedForest.ext {V : Type*} {x y : PlantedForest V} (parent : x.parent = y.parent) :
    x = y := by
  cases x
  cases y
  cases parent
  rfl

namespace PlantedForest

variable {V : Type*}

instance [Finite V] : Finite (PlantedForest V) :=
  Finite.of_injective PlantedForest.parent fun _ _ h => PlantedForest.ext h

noncomputable instance [Finite V] : Fintype (PlantedForest V) := Fintype.ofFinite _

variable [Fintype V] [DecidableEq V]

/-- The roots `{v ∈ V : π(v) = ⊥}` of a planted forest (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_roots"]
def roots (σ : PlantedForest V) : Finset V :=
  univ.filter fun v => σ.parent v = none

/-- The successors (children) `{u ∈ V : π(u) = v}` of a vertex `v` (p. 29). -/
def children (σ : PlantedForest V) (v : V) : Finset V :=
  univ.filter fun u => σ.parent u = some v

/-- The degree `deg_σ v` of `v`, its number of successors (p. 29); `v` is an endpoint iff
`deg_σ v = 0`, and for `V = [n]` the ordered degree sequence `Δ(σ)` is the function
`σ.numChildren`. -/
@[enumerative_combinatorics "def_5_3_p29_degree"]
def numChildren (σ : PlantedForest V) (v : V) : ℕ :=
  #(σ.children v)

end PlantedForest

/-- `p_k(n)`, the number of planted forests on `[n]` with `k` components (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_forest_counts"]
noncomputable def numPlantedForests (k n : ℕ) : ℕ :=
  #(univ.filter fun σ : PlantedForest (Fin n) => #σ.roots = k)

/-- `p_S(n)`, the number of planted forests on `[n]` with root set `S` (p. 23). -/
@[enumerative_combinatorics "def_5_3_p23_root_set_count"]
noncomputable def numPlantedForestsWithRoots (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  #(univ.filter fun σ : PlantedForest (Fin n) => σ.roots = S)

/-- `p(n)`, the number of planted forests on `[n]` (p. 24). -/
@[enumerative_combinatorics "def_5_3_p24_planted_forest_count"]
noncomputable def numAllPlantedForests (n : ℕ) : ℕ :=
  Fintype.card (PlantedForest (Fin n))

/-- The weight `φ(w₁ ⋯ w_j) = ∑ φ(wᵢ)` of a word, `φ(xᵢ) = i - 1` (p. 31). -/
@[enumerative_combinatorics "def_5_3_p31_luk_weight"]
def lukWeight (w : List ℕ) : ℤ :=
  (w.map fun i => (i : ℤ) - 1).sum

/-- The Łukasiewicz words `𝓑` (5.50): `φ(w) = -1`, and `φ(u) ≥ 0` whenever `w = uv` with
`v ≠ 1`. The monoid `𝓑*` is `lukasiewicz∗`. -/
@[enumerative_combinatorics "def_5_3_p31_lukasiewicz"]
def lukasiewicz : Language ℕ :=
  {w | lukWeight w = -1 ∧ ∀ u v, w = u ++ v → v ≠ [] → 0 ≤ lukWeight u}

/-- Plane trees (p. 30): `node [τ₁, …, τ_j]` is a root whose subtrees, in order, are `τ₁, …, τ_j`.
-/
@[enumerative_combinatorics "def_5_3_p30_plane_forest"]
inductive PlaneTree : Type
  | node : List PlaneTree → PlaneTree

/-- A plane forest: a finite sequence of plane trees, its components (p. 30). -/
abbrev PlaneForest : Type := List PlaneTree

mutual

/-- The number of vertices of a plane tree. -/
def PlaneTree.numVertices : PlaneTree → ℕ
  | .node ts => 1 + PlaneTree.forestNumVertices ts

/-- The number of vertices `N(τ₁, …, τ_k) = ∑ N(τᵢ)` of a plane forest (p. 30). -/
@[enumerative_combinatorics "def_5_3_p30_plane_num_vertices"]
def PlaneTree.forestNumVertices : PlaneForest → ℕ
  | [] => 0
  | t :: ts => t.numVertices + PlaneTree.forestNumVertices ts

end

mutual

/-- `rᵢ` of a plane tree, the number of its vertices of degree `i`. -/
def PlaneTree.typeCount (i : ℕ) : PlaneTree → ℕ
  | .node ts => (if ts.length = i then 1 else 0) + PlaneTree.forestTypeCount i ts

/-- `rᵢ` of a plane forest (p. 30), the number of its vertices of degree `i`. -/
@[enumerative_combinatorics "def_5_3_p30_plane_type"]
def PlaneTree.forestTypeCount (i : ℕ) : PlaneForest → ℕ
  | [] => 0
  | t :: ts => t.typeCount i + PlaneTree.forestTypeCount i ts

end

mutual

/-- The word `w(⟨τ₁, …, τ_j⟩) = x_j w(τ₁) ⋯ w(τ_j)` of a plane tree. -/
def PlaneTree.word : PlaneTree → List ℕ
  | .node ts => ts.length :: PlaneTree.forestWord ts

/-- The word `w(τ₁, …, τ_k) = w(τ₁) ⋯ w(τ_k)` of a plane forest (p. 34): the degrees of its
vertices read in preorder. -/
@[enumerative_combinatorics "def_5_3_p34_word"]
def PlaneTree.forestWord : PlaneForest → List ℕ
  | [] => []
  | t :: ts => t.word ++ PlaneTree.forestWord ts

end

end Tree

/-! ### The Lagrange inversion formula (Section 5.4) -/

section PowerSeriesLagrange

open PowerSeries

variable {K : Type*} [Field K]

end PowerSeriesLagrange

/-! ### Exponential structures (Section 5.5) -/

section ExponentialFormulaStructures

open Finset PowerSeries

universe u

section ExponentialStructure

variable (Q : ℕ → Type u) [∀ n, PartialOrder (Q n)] [∀ n, Fintype (Q n)]

variable {Q}

variable (Q)

end ExponentialStructure

/-! #### `r`-partitions (Example 5.5.2(d)) -/

section RPartitions

variable {r : ℕ} {α : Type*} [DecidableEq α]

end RPartitions

/-! #### Matrices with equal line sums (pp. 51-53) -/

section LineSumMatrices

end LineSumMatrices

end ExponentialFormulaStructures

/-! ### Oriented trees and the Matrix-Tree Theorem (Section 5.6) -/

section DigraphOrientedTrees

open Finset

namespace FinDigraph


end FinDigraph

namespace FinGraph


end FinGraph

end DigraphOrientedTrees

/-! ## Chapter 6 -/

/-! ### Algebraic power series, the diagonal and series in noncommuting variables -/

section AlgebraicSeriesBasic

open PowerSeries Polynomial

/-! ### Algebraic power series (Section 6.1) -/

section Algebraic

variable {K : Type*} [Field K]

end Algebraic

/-! ### Rational series in several variables and the diagonal (Section 6.3) -/

section Diagonal

end Diagonal

/-! ### Formal series in noncommuting variables (Section 6.5) -/

/-- A formal series in the alphabet `X` over `K` is a function `S : X* → K` on the free monoid
`X*`, written `S = ∑_{w ∈ X*} ⟨S, w⟩ w`; `NCPowerSeries X K` is `K⟨⟨X⟩⟩` (Definition 6.5.1). -/
@[enumerative_combinatorics "def_6_5_1"]
def NCPowerSeries (X : Type*) (K : Type*) : Type _ := FreeMonoid X → K

namespace NCPowerSeries

open Finset Matrix

variable {X K : Type*}

/-- The `i`-th factorization `w = (w₁ ⋯ wᵢ)(wᵢ₊₁ ⋯ wₙ)` of a word. -/
def splitAt (w : FreeMonoid X) (i : Fin (w.toList.length + 1)) : FreeMonoid X × FreeMonoid X :=
  (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))

/-- Distinct cut positions give distinct factorizations of a word. -/
theorem splitAt_injective (w : FreeMonoid X) : Function.Injective (splitAt w) := by
  intro i j h
  have h1 := congrArg (fun p => (FreeMonoid.toList p.1).length) h
  simp only [splitAt, FreeMonoid.toList_ofList, List.length_take] at h1
  have hi := i.isLt
  have hj := j.isLt
  ext
  omega

/-- The factorizations `w = uv` of a word `w`, a finite set with `|w| + 1` elements. -/
def splits (w : FreeMonoid X) : Finset (FreeMonoid X × FreeMonoid X) :=
  Finset.univ.map ⟨splitAt w, splitAt_injective w⟩

/-- A pair `(u, v)` is a factorization of `w` exactly when `u v = w`. -/
theorem mem_splits {w : FreeMonoid X} {p : FreeMonoid X × FreeMonoid X} :
    p ∈ splits w ↔ p.1 * p.2 = w := by
  constructor
  · intro hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
    change (splitAt w i).1 * (splitAt w i).2 = w
    exact congrArg FreeMonoid.ofList (List.take_append_drop _ _)
  · intro hp
    refine Finset.mem_map.mpr ⟨⟨p.1.toList.length, ?_⟩, Finset.mem_univ _, ?_⟩
    · rw [← hp, FreeMonoid.toList_mul, List.length_append]; omega
    · subst hp
      change splitAt (p.1 * p.2) _ = p
      ext <;> simp [splitAt, FreeMonoid.toList_mul]

/-- The empty word has the single factorization `1 = 1 · 1`. -/
theorem splits_one : splits (1 : FreeMonoid X) = {(1, 1)} := by
  ext p
  rw [mem_splits, Finset.mem_singleton]
  constructor
  · intro h
    have h' := congrArg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_one, List.append_eq_nil_iff] at h'
    exact Prod.ext (FreeMonoid.toListEquiv.injective (h'.1.trans FreeMonoid.toList_one.symm))
      (FreeMonoid.toListEquiv.injective (h'.2.trans FreeMonoid.toList_one.symm))
  · rintro rfl
    exact one_mul 1

noncomputable section

section Semiring

variable [Semiring K]

/-- `⟨S, w⟩`, the coefficient of the word `w` in the series `S` (Definition 6.5.1). -/
def coeff (w : FreeMonoid X) (S : NCPowerSeries X K) : K := S w

omit [Semiring K] in
/-- Two series with the same coefficients are equal. -/
@[ext]
theorem ext {S T : NCPowerSeries X K} (h : ∀ w, coeff w S = coeff w T) : S = T :=
  funext h

instance : AddCommMonoid (NCPowerSeries X K) :=
  inferInstanceAs (AddCommMonoid (FreeMonoid X → K))

open Classical in
/-- The identity `1` of `K⟨⟨X⟩⟩`: the empty word with coefficient `1`. -/
instance : One (NCPowerSeries X K) := ⟨fun w => if w = 1 then 1 else 0⟩

/-- The product `⟨ST, w⟩ = ∑_{uv = w} ⟨S, u⟩⟨T, v⟩` (p. 196). -/
instance : Mul (NCPowerSeries X K) :=
  ⟨fun S T w => ∑ p ∈ splits w, S p.1 * T p.2⟩

/-- The coefficient of `w` in `S T` is `∑_{w = u v} ⟨S, u⟩ ⟨T, v⟩`. -/
theorem coeff_mul (S T : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (S * T) = ∑ p ∈ splits w, coeff p.1 S * coeff p.2 T := rfl

/-- Coefficients are additive: `⟨S + T, w⟩ = ⟨S, w⟩ + ⟨T, w⟩`. -/
theorem coeff_add (S T : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (S + T) = coeff w S + coeff w T := rfl

/-- Every coefficient of the series `0` is `0`. -/
theorem coeff_zero (w : FreeMonoid X) : coeff w (0 : NCPowerSeries X K) = 0 := rfl

open Classical in
/-- The series `1` has coefficient `1` at the empty word and `0` at every other word. -/
theorem coeff_one (w : FreeMonoid X) :
    coeff w (1 : NCPowerSeries X K) = if w = 1 then 1 else 0 := rfl

/-- Multiplication of series is associative. -/
protected theorem mul_assoc (S T U : NCPowerSeries X K) : S * T * U = S * (T * U) := by
  ext w
  simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 * x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 * x.2.1, x.2.2), (x.1.1, x.2.1)⟩)
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h ⊢
    exact ⟨by rw [← mul_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨a, r⟩, ⟨b, c⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h ⊢
    exact ⟨by rw [mul_assoc, h.2, h.1], trivial⟩
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h
    simp [h.2]
  · rintro ⟨⟨a, r⟩, ⟨b, c⟩⟩ h
    simp only [Finset.mem_sigma, mem_splits] at h
    simp [h.2]
  · rintro ⟨⟨p, q⟩, ⟨a, b⟩⟩ -
    simp [mul_assoc, coeff]

/-- The series `1` is a left identity for multiplication. -/
protected theorem one_mul (S : NCPowerSeries X K) : 1 * S = S := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single (1, w)]
  · rw [coeff_one, ite_eq_left rfl, one_mul]
  · rintro ⟨u, v⟩ h hne
    rw [mem_splits] at h
    rw [coeff_one, ite_eq_right, zero_mul]
    rintro rfl
    simp only [one_mul] at h
    exact hne (by rw [h])
  · intro h
    exact absurd (mem_splits.mpr (one_mul w)) h

/-- The series `1` is a right identity for multiplication. -/
protected theorem mul_one (S : NCPowerSeries X K) : S * 1 = S := by
  ext w
  rw [coeff_mul, Finset.sum_eq_single (w, 1)]
  · rw [coeff_one, ite_eq_left rfl, mul_one]
  · rintro ⟨u, v⟩ h hne
    rw [mem_splits] at h
    rw [coeff_one, ite_eq_right, mul_zero]
    rintro rfl
    simp only [mul_one] at h
    exact hne (by rw [h])
  · intro h
    exact absurd (mem_splits.mpr (mul_one w)) h

/-- Multiplication distributes over addition from the left. -/
protected theorem mul_add (S T U : NCPowerSeries X K) : S * (T + U) = S * T + S * U := by
  ext w
  simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]

/-- Multiplication distributes over addition from the right. -/
protected theorem add_mul (S T U : NCPowerSeries X K) : (S + T) * U = S * U + T * U := by
  ext w
  simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]

/-- The series `0` times any series is `0`. -/
protected theorem zero_mul (S : NCPowerSeries X K) : 0 * S = 0 := by
  ext w
  simp [coeff_mul, coeff_zero]

/-- Any series times the series `0` is `0`. -/
protected theorem mul_zero (S : NCPowerSeries X K) : S * 0 = 0 := by
  ext w
  simp [coeff_mul, coeff_zero]

/-- `K⟨⟨X⟩⟩` is a (noncommutative) semiring under the sum and product of p. 196. -/
@[enumerative_combinatorics "def_6_5_p196_ring"]
instance : Semiring (NCPowerSeries X K) where
  mul_assoc := NCPowerSeries.mul_assoc
  one_mul := NCPowerSeries.one_mul
  mul_one := NCPowerSeries.mul_one
  zero_mul := NCPowerSeries.zero_mul
  mul_zero := NCPowerSeries.mul_zero
  left_distrib := NCPowerSeries.mul_add
  right_distrib := NCPowerSeries.add_mul

/-- The constant term `⟨S, 1⟩` of a series, a ring homomorphism `K⟨⟨X⟩⟩ → K` (p. 195). -/
@[enumerative_combinatorics "def_6_5_p195_monomial"]
def constantCoeff : NCPowerSeries X K →+* K where
  toFun S := coeff 1 S
  map_one' := ite_eq_left rfl
  map_mul' S T := by
    rw [coeff_mul, splits_one, Finset.sum_singleton]
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
/-- The monomial `u` of a word `u ∈ X*`: coefficient `1` at `u` and `0` elsewhere (p. 195). -/
@[enumerative_combinatorics "def_6_5_p195_monomial"]
def ofWord (u : FreeMonoid X) : NCPowerSeries X K := fun w => if w = u then 1 else 0

/-- The series `x` of a letter `x ∈ X` (p. 195). -/
@[enumerative_combinatorics "def_6_5_p195_monomial"]
def ofLetter (x : X) : NCPowerSeries X K := ofWord (FreeMonoid.of x)

end Semiring

section CommRing

variable [CommRing K]

instance : AddCommGroup (NCPowerSeries X K) :=
  inferInstanceAs (AddCommGroup (FreeMonoid X → K))

/-- `K⟨⟨X⟩⟩` is a ring (p. 195). -/
@[enumerative_combinatorics "def_6_5_p196_ring"]
instance : Ring (NCPowerSeries X K) :=
  { (inferInstance : Semiring (NCPowerSeries X K)),
    (inferInstance : AddCommGroup (NCPowerSeries X K)) with }

instance : Module K (NCPowerSeries X K) := inferInstanceAs (Module K (FreeMonoid X → K))

/-- Scalar multiplication acts on coefficients: `⟨c S, w⟩ = c ⟨S, w⟩`. -/
theorem coeff_smul (c : K) (S : NCPowerSeries X K) (w : FreeMonoid X) :
    coeff w (c • S) = c * coeff w S := rfl

/-- `K⟨⟨X⟩⟩` is a `K`-algebra (p. 195). -/
@[enumerative_combinatorics "def_6_5_p196_ring"]
instance : Algebra K (NCPowerSeries X K) :=
  Algebra.ofModule
    (fun c S T => funext fun _ =>
      (Finset.sum_congr rfl fun p _ => mul_assoc c (S p.1) (T p.2)).trans
        (Finset.mul_sum _ _ c).symm)
    (fun c S T => funext fun _ =>
      (Finset.sum_congr rfl fun p _ => mul_left_comm (S p.1) c (T p.2)).trans
        (Finset.mul_sum _ _ c).symm)

/-- The polynomials `K⟨X⟩`: the series `S` that are finite sums `∑ ⟨S, w⟩ w`, a subalgebra of
`K⟨⟨X⟩⟩` (Definition 6.5.2(a)). -/
@[enumerative_combinatorics "def_6_5_2a"]
def polynomials : Subalgebra K (NCPowerSeries X K) where
  carrier := {S | (Function.support S).Finite}
  mul_mem' {S T} hS hT := by
    refine ((Set.Finite.prod hS hT).image fun p => p.1 * p.2).subset ?_
    intro w hw
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact ⟨p, ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩, mem_splits.mp hp⟩
  add_mem' {S T} hS hT := (hS.union hT).subset (Function.support_add S T)
  algebraMap_mem' c := by
    classical
    refine (Set.finite_singleton (1 : FreeMonoid X)).subset ?_
    intro w hw
    by_contra h
    apply hw
    change c * (if w = 1 then (1 : K) else 0) = 0
    rw [ite_eq_right (by simpa using h), mul_zero]

/-- The rational series `K_rat⟨⟨X⟩⟩`: the smallest subalgebra of `K⟨⟨X⟩⟩` containing `K⟨X⟩`
such that `S⁻¹` belongs to it whenever `S` does and `S⁻¹` exists (Definition 6.5.2(b)). -/
@[enumerative_combinatorics "def_6_5_2b"]
def ratSubalgebra : Subalgebra K (NCPowerSeries X K) :=
  sInf {A | polynomials ≤ A ∧ ∀ S ∈ A, ∀ h : IsUnit S,
    ((h.unit⁻¹ : (NCPowerSeries X K)ˣ) : NCPowerSeries X K) ∈ A}

/-- `S` is a rational series: `S ∈ K_rat⟨⟨X⟩⟩` (Definition 6.5.2(b)). -/
@[enumerative_combinatorics "def_6_5_2b"]
def IsRational (S : NCPowerSeries X K) : Prop := S ∈ ratSubalgebra

/-- `S` is recognizable if for some `n ≥ 1` there are a monoid homomorphism
`μ : X* → K^{n × n}`, a row vector `λ` and a column vector `γ` with `⟨S, w⟩ = λ μ(w) γ` for all
`w ∈ X⁺ = X* \ {1}` (Definition 6.5.3, (6.41)). -/
@[enumerative_combinatorics "def_6_5_3"]
def IsRecognizable (S : NCPowerSeries X K) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (μ : FreeMonoid X →* Matrix (Fin n) (Fin n) K) (l g : Fin n → K),
    ∀ w, w ≠ 1 → coeff w S = l ⬝ᵥ (μ w *ᵥ g)

/-! #### The abelianization `φ : K⟨⟨X⟩⟩ → K[[X]]` (p. 197) -/

open Classical in
/-- The words whose multiset of letters is `n`: the finitely many rearrangements of `n`. -/
def wordsWithContent (n : X →₀ ℕ) : Finset (FreeMonoid X) :=
  (Multiset.lists (Finsupp.toMultiset n)).toFinset.map
    ⟨FreeMonoid.ofList, fun a b h => by simpa using congrArg FreeMonoid.toList h⟩

/-- The abelianization `φ(S)` of `S`: the image of `S` when the letters are made to commute,
`[x^n] φ(S) = ∑ ⟨S, w⟩` over the words `w` with multiset of letters `n` (p. 197). -/
@[enumerative_combinatorics "def_6_5_p197_abelianization"]
def abelianize (S : NCPowerSeries X K) : MvPowerSeries X K :=
  fun n => ∑ w ∈ wordsWithContent n, coeff w S

end CommRing

end

end NCPowerSeries

end AlgebraicSeriesBasic

/-! ### Algebraic and fractional series (Section 6.1) -/

section AlgebraicSeries

open PowerSeries Polynomial

open scoped RatFunc

variable (K : Type*) [Field K]

/-! ### Algebraic power series -/

/-! ### Fractional (Puiseux) series -/

variable {K}

/-! ### Conjugates -/

/-! ### Laurent series in several variables and `f(1, …, 1)` -/

end AlgebraicSeries

/-! ### Examples of algebraic series (Section 6.2) -/

section TreeSTrees

/-! ### Plane `S`-trees (pp. 168, 172) -/

/-- A plane `S`-tree (p. 168): a plane tree in which every vertex that is not an endpoint has its
degree (number of successors) in `S`; that is, no vertex has a degree `i ≥ 1` outside `S`. -/
@[enumerative_combinatorics "def_6_2_p168_plane_S_tree"]
def IsSTree (S : Set ℕ) (τ : PlaneTree) : Prop :=
  ∀ i, 1 ≤ i → i ∉ S → τ.typeCount i = 0

/-- The plane `S`-trees with `n` vertices and `m` endpoints (vertices of degree `0`): class (i) of
Proposition 6.2.1. -/
def sTrees (S : Set ℕ) (n m : ℕ) : Set PlaneTree :=
  {τ | IsSTree S τ ∧ τ.numVertices = n ∧ τ.typeCount 0 = m}

/-- `T_S(m, n)`, the number of plane `S`-trees with `n` vertices and `m` endpoints (p. 172). -/
@[enumerative_combinatorics "def_6_2_p172_tree_counts"]
noncomputable def numSTrees (S : Set ℕ) (m n : ℕ) : ℕ :=
  (sTrees S n m).ncard

/-- `T_S(n)`, the total number of plane `S`-trees with `n` vertices (p. 172). -/
@[enumerative_combinatorics "def_6_2_p172_vertex_counts"]
noncomputable def numSTreesOfVertices (S : Set ℕ) (n : ℕ) : ℕ :=
  {τ : PlaneTree | IsSTree S τ ∧ τ.numVertices = n}.ncard

/-! ### The classes (ii)-(v) of Proposition 6.2.1 (p. 169) -/

/-- The letters of a bracketed word: the letter `x` and the two parentheses. -/
inductive BracketLetter
  | x
  | lp
  | rp
  deriving DecidableEq

/-- `S`-bracketings (class (iii) of Proposition 6.2.1): a single letter `x` (no operation), or
`(W₁ W₂ ⋯ W_k)` for `S`-bracketings `W₁, …, W_k` and `k ∈ S` (one `k`-ary operation, contributing
one pair of parentheses). -/
@[enumerative_combinatorics "def_6_2_p169_bracketing"]
inductive IsSBracketing (S : Set ℕ) : List BracketLetter → Prop
  | letter : IsSBracketing S [.x]
  | op (ws : List (List BracketLetter)) : ws.length ∈ S → (∀ w ∈ ws, IsSBracketing S w) →
      IsSBracketing S (.lp :: ws.flatten ++ [.rp])

/-- The `S`-bracketings of a word of length `m` subject to `n - m` operations: class (iii) of
Proposition 6.2.1. -/
def sBracketings (S : Set ℕ) (n m : ℕ) : Set (List BracketLetter) :=
  {w | IsSBracketing S w ∧ w.count .x = m ∧ w.count .lp = n - m}

/-! ### Dissections of a convex polygon (class (vi) of Proposition 6.2.1, pp. 169-170) -/

/-- A diagonal `(i, j)` of the convex `(m + 1)`-gon with vertices `0, 1, …, m`: two vertices
`i < j ≤ m` that are not adjacent (`i + 1 < j` and `(i, j) ≠ (0, m)`). -/
@[enumerative_combinatorics "def_6_2_p169_polygon_diagonal"]
def IsPolygonDiagonal (m : ℕ) (d : ℕ × ℕ) : Prop :=
  d.1 + 1 < d.2 ∧ d.2 ≤ m ∧ d ≠ (0, m)

/-- An edge of the convex `(m + 1)`-gon with vertices `0, 1, …, m`: `(i, i + 1)` with `i + 1 ≤ m`,
or the root edge `e₀ = (0, m)`. -/
@[enumerative_combinatorics "def_6_2_p169_polygon_edge"]
def IsPolygonEdge (m : ℕ) (d : ℕ × ℕ) : Prop :=
  (d.1 + 1 = d.2 ∧ d.2 ≤ m) ∨ d = (0, m)

/-- Two chords `d = (a, b)`, `e = (c, d')` of a convex polygon, with `d` starting first, cross in
their interiors: `a < c < b < d'`. -/
@[enumerative_combinatorics "def_6_2_p169_crosses"]
def Crosses (d e : ℕ × ℕ) : Prop :=
  d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2

open scoped Classical in
/-- The number of sides of the region of a dissection `D` (a set of noncrossing diagonals) lying
directly below the chord `c = (a, b)`: the number of vertices `v ∈ [a, b]` not strictly inside a
chord `d ≠ c` of `D` with `a ≤ d.1` and `d.2 ≤ b`. -/
@[enumerative_combinatorics "def_6_2_p169_region_sides"]
noncomputable def regionSides (D : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : ℕ :=
  ((Finset.Icc c.1 c.2).filter fun v =>
    ¬ ∃ d ∈ D, d ≠ c ∧ c.1 ≤ d.1 ∧ d.2 ≤ c.2 ∧ d.1 < v ∧ v < d.2).card

/-- A dissection of the convex `(m + 1)`-gon into `n - m` regions, each a `k`-gon with
`k - 1 ∈ S` (class (vi) of Proposition 6.2.1): a set `D` of pairwise noncrossing diagonals and,
for each chord `c` (an edge or a member of `D`), a number `μ c` of extra curved copies of `c`,
each bounding a `2`-gon. The straight regions are the regions directly below the chords of
`D ∪ {e₀}`; each is a `k`-gon with `k - 1 ∈ S`; 2-gons occur only if `1 ∈ S`; and there are
`#D + 1 + ∑ μ = n - m` regions in all. -/
@[enumerative_combinatorics "def_6_2_p169_dissection"]
def IsSDissection (S : Set ℕ) (n m : ℕ) (D : Finset (ℕ × ℕ)) (μ : ℕ × ℕ →₀ ℕ) : Prop :=
  (∀ d ∈ D, IsPolygonDiagonal m d) ∧ (∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) ∧
    (∀ c ∈ μ.support, c ∈ D ∨ IsPolygonEdge m c) ∧
    (∀ c ∈ insert (0, m) D, regionSides D c - 1 ∈ S) ∧ (μ ≠ 0 → 1 ∈ S) ∧
    D.card + 1 + μ.sum (fun _ r => r) = n - m

/-- The dissections of the convex `(m + 1)`-gon of class (vi) of Proposition 6.2.1. -/
def sDissections (S : Set ℕ) (n m : ℕ) : Set (Finset (ℕ × ℕ) × (ℕ × ℕ →₀ ℕ)) :=
  {p | IsSDissection S n m p.1 p.2}

/-! ### Catalan objects (Corollary 6.2.3, p. 173) -/

/-- Ballot sequences of length `2n` (Corollary 6.2.3(ii)): sequences `i₁ ⋯ i_{2n}` of `1`'s and
`-1`'s with `i₁ + ⋯ + i_j ≥ 0` for all `j` and `i₁ + ⋯ + i_{2n} = 0`. -/
@[enumerative_combinatorics "def_6_2_p173_ballot"]
def ballotSeqs (n : ℕ) : Set (List ℤ) :=
  {l | l.length = 2 * n ∧ (∀ i ∈ l, i = 1 ∨ i = -1) ∧ (∀ j, 0 ≤ (l.take j).sum) ∧ l.sum = 0}

/-- Dyck paths (Corollary 6.2.3(iv)): lattice paths, as lists of steps, from `(0, 0)` to
`(2n, 0)` with steps `(1, 1)` and `(1, -1)`, never passing below the `x`-axis. -/
@[enumerative_combinatorics "def_6_2_p173_dyck_path"]
def dyckPaths (n : ℕ) : Set (List (ℤ × ℤ)) :=
  {p | (∀ s ∈ p, s = (1, 1) ∨ s = (1, -1)) ∧ p.sum = (2 * (n : ℤ), 0) ∧
    ∀ j, 0 ≤ (p.take j).sum.2}

/-- Triangulations of the convex `(n + 2)`-gon with vertices `0, 1, …, n + 1` (Corollary
6.2.3(vi)): sets of `n - 1` pairwise noncrossing diagonals all of whose regions are triangles. -/
@[enumerative_combinatorics "def_6_2_p173_triangulation"]
def polygonTriangulations (n : ℕ) : Set (Finset (ℕ × ℕ)) :=
  {D | (∀ d ∈ D, IsPolygonDiagonal (n + 1) d) ∧ (∀ d ∈ D, ∀ e ∈ D, ¬ Crosses d e) ∧
    D.card = n - 1 ∧ ∀ c ∈ insert (0, n + 1) D, regionSides D c = 3}

/-! ### Generating functions (Proposition 6.2.4, p. 173) -/

end TreeSTrees

/-! ### Lattice paths in the plane (Section 6.3) -/

section LatticePathStepSets

end LatticePathStepSets

/-! ### D-finite series and P-recursive functions (Section 6.4) -/

section AlgebraicSeriesDFinite

open PowerSeries Polynomial Filter
open scoped RatFunc

variable {K : Type*} [Field K]

/-! ### D-finite series (p. 187) -/

/-! ### P-recursive functions (p. 188) -/

end AlgebraicSeriesDFinite

/-! ### Algebraic formal series and noncommutative diagonals (Sections 6.6-6.7) -/

section NoncommutativeSeries

open NCPowerSeries

open scoped RatFunc

noncomputable section

section ProperSystems

variable {X K ι : Type*} [CommRing K]

end ProperSystems

namespace NCPowerSeries

variable {X K : Type*}

/-- The support `supp(S) = {w ∈ X* : ⟨S, w⟩ ≠ 0}` of a series, a language over `X`
(Definition 6.6.4(b)). Words are Mathlib's lists, as `Language X = Set (List X)`. -/
@[enumerative_combinatorics "def_6_6_4b"]
def support [Zero K] (S : NCPowerSeries X K) : Language X :=
  {l | coeff (FreeMonoid.ofList l) S ≠ 0}

open Classical in
/-- A language `L ⊆ X*` read as the series `∑_{w ∈ L} w` (p. 206). -/
@[enumerative_combinatorics "def_6_6_p206_char_series"]
def ofLanguage (K : Type*) [Zero K] [One K] (L : Language X) : NCPowerSeries X K :=
  fun w => if w.toList ∈ L then 1 else 0

/-- The Hadamard product `S ⊙ T = ∑_w ⟨S, w⟩⟨T, w⟩ w` of two series (p. 207). -/
@[enumerative_combinatorics "def_6_6_p207_hadamard"]
def hadamard [Mul K] (S T : NCPowerSeries X K) : NCPowerSeries X K :=
  fun w => coeff w S * coeff w T

end NCPowerSeries

section Languages

variable {X : Type*}

end Languages

section FreeGroup

variable {α : Type*}

end FreeGroup

section Specialization

variable {α K : Type*} [Field K]

end Specialization

end

end NoncommutativeSeries

/-! ## Chapter 7 -/

section CountingCompositions

open Finset

end CountingCompositions

section PermutationPatternAvoidance

open Finset

variable {α : Type*} [LinearOrder α] {n : ℕ}

end PermutationPatternAvoidance

section Partition

open Finset Polynomial

end Partition

section SymmetricFunction

open MvPowerSeries Finsupp Finset

/-! ### Two alphabets -/

noncomputable section

/-! ### The ring of symmetric functions (Section 7.1) -/

section Lambda

variable (R : Type*) [CommRing R]

end Lambda

/-! ### Partitions (Section 7.2) -/

section Partitions

end Partitions

/-! ### The bases `m_λ`, `e_λ`, `h_λ`, `p_λ` (Sections 7.3-7.7) -/

section Bases

variable (R : Type*) [CommRing R]

end Bases

/-! ### `ℕ`-matrices and the Cauchy kernels (Sections 7.4-7.5) -/

section Matrices

variable (R : Type*) [CommRing R]

end Matrices

/-! ### `z_λ` and `ε_λ` (Section 7.7) -/

section PartitionNumbers

end PartitionNumbers

/-! ### Coordinates, `ω` and the scalar product (Sections 7.6, 7.9) -/

section Coordinates

variable (R : Type*) [CommRing R]

end Coordinates

/-! ### Specializations (Sections 7.5, 7.8) -/

section Specializations

variable (R : Type*) [CommRing R]

end Specializations

/-! ### Tableaux, Schur functions and Kostka numbers (Section 7.10) -/

section Tableaux

namespace SkewSemistandardYoungTableau

variable {lam μ : YoungDiagram}

end SkewSemistandardYoungTableau

end Tableaux

/-! ### Hook lengths, contents and `b(λ)` (Section 7.21) -/

section Hooks

end Hooks

/-! ### Alternants (Section 7.15) -/

section Alternant

variable (R : Type*) [CommRing R]

end Alternant

/-! ### `q`-factorials `[k]! = (1 - q)(1 - q²) ⋯ (1 - q^k)` (Sections 7.19-7.23) -/

/-! ### Quasisymmetric functions (Section 7.19) -/

section QSym

variable (R : Type*) [CommRing R]

end QSym

/-! ### Border strips (Section 7.17) -/

section BorderStrips

end BorderStrips

/-! ### Plane partitions (Section 7.20) -/

namespace PlanePartition


end PlanePartition

end

section RSK

end RSK

end SymmetricFunction

section PartitionRevLex

open Finset

end PartitionRevLex

section SymmetricFunctionSpecialization

open MvPolynomial

noncomputable section

variable (R : Type*) [CommRing R]

end

end SymmetricFunctionSpecialization

section SymmetricFunctionSchur

open MvPowerSeries

noncomputable section

variable (R : Type*) [CommRing R]

end

end SymmetricFunctionSchur

section SymmetricGroupCharacter

open MvPowerSeries Finset

noncomputable section

/-! ### Border-strip tableaux and `χ^{λ/μ}(α)` (pp. 346-347) -/

section BorderStripTableaux

end BorderStripTableaux

/-! ### Class functions, induction and the characteristic map (pp. 349-354) -/

section ClassFunctions

end ClassFunctions

end

end SymmetricGroupCharacter

section SymmetricFunctionQuasiSymmetric

open MvPowerSeries Finsupp Finset

noncomputable section

/-! ### Quasisymmetric functions (pp. 356-357) -/

section QSym

variable (R : Type*) [CommRing R]

end QSym

/-! ### Reverse compatible functions and reverse `(P, ω)`-partitions (pp. 358-360) -/

section ReversePartitions

variable {α : Type*} [PartialOrder α] {p : ℕ}

variable (R : Type*) [CommRing R]

end ReversePartitions

/-! ### The poset `P_{λ/μ}` and the Schur labeling (p. 360) -/

section SkewPoset

end SkewPoset

/-! ### Standard Young tableaux of skew shape and their descents (pp. 361-364) -/

section SkewSYT

variable {lam mu : YoungDiagram}

end SkewSYT

end

end SymmetricFunctionQuasiSymmetric

section PlanePartitionBasic

open Finset

namespace PlanePartition


end PlanePartition

end PlanePartitionBasic

section YoungTableauBorderStrip

open Finset

/-! ### Border strips of compositions (p. 383) -/

/-! ### Increasing and decreasing subsequences (pp. 386, 389) -/

section Subsequences

variable {α : Type*} [LinearOrder α] {n : ℕ}

end Subsequences

/-! ### The shape of a permutation (p. 387) -/

/-! ### Column insertion (p. 388) -/

end YoungTableauBorderStrip

section SymmetricFunctionPowerSums

open MvPowerSeries Finset

variable (R : Type*) [CommRing R]

end SymmetricFunctionPowerSums

section YoungTableauStandard

open Finset

end YoungTableauStandard

section YoungTableauDualRSK

open MvPowerSeries Finsupp

open scoped MvPowerSeries.WithPiTopology

noncomputable section

/-! ### The transpose of a tableau (p. 332) -/

/-! ### `ω_y` and Lemma 7.14.4 -/

section OmegaY

variable (R : Type*) [CommRing R]

end OmegaY

end

end YoungTableauDualRSK

section YoungTableauGrowth

open Finsupp

noncomputable section

end

end YoungTableauGrowth

section YoungTableauInversionPoset

open Finset

/-! ### The inversion poset -/

/-! ### The antichains `I₁, I₂, …` -/

end YoungTableauInversionPoset

section PlanePartitionHillmanGrassl

open Finset

noncomputable section

/-! ### Weak reverse plane partitions (p. 379) -/

namespace WeakRPP

variable {μ : YoungDiagram}

end WeakRPP

end

end PlanePartitionHillmanGrassl

section SymmetricFunctionPolya

open MvPowerSeries Finset

noncomputable section

attribute [local instance] arrowAction

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Cycle indicators (Definition 7.24.1) -/

section CycleIndicator

variable (R : Type*) [CommRing R]

end CycleIndicator

/-! ### Colorings and the pattern inventory (pp. 391-392) -/

end

end SymmetricFunctionPolya

/-! ## Chapter 7 appendices -/

section YoungTableauInsertion

open MvPowerSeries Finsupp Finset

/-! ### Two alphabets -/

section RSK

end RSK

end YoungTableauInsertion

section YoungTableauReading

open CategoryTheory Finset

universe u v

/-! ### `f^λ > 0` -/

end YoungTableauReading

section YoungTableauKnuth

open Finset

/-! ### Reading words and Knuth equivalence -/

end YoungTableauKnuth

section YoungTableauRestrictRows

/-! ### A tableau is determined by the Knuth class of its reading word -/

end YoungTableauRestrictRows

section YoungTableauSkewFilling

open MvPolynomial

section SharedA1

open Finset

namespace SkewFilling

end SkewFilling

end SharedA1

noncomputable section SharedA2

open Module

variable {n : ℕ}

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

end SharedA2

end YoungTableauSkewFilling

section YoungTableauKnuthTransformation

end YoungTableauKnuthTransformation

section YoungTableauJeuDeTaquin

open Finset

namespace SkewFilling

end SkewFilling

/-! ### The Schützenberger involution (Definition A1.2.8) -/

end YoungTableauJeuDeTaquin

section YoungTableauLittlewoodRichardson

open Finset

variable {lam mu : YoungDiagram}

/-! ### Reverse reading words and Littlewood-Richardson tableaux -/

/-! ### The partial sums `N_i` and the tableau `P_ν` -/

/-! ### Standardization -/

namespace SkewSemistandardYoungTableau

end SkewSemistandardYoungTableau

/-! ### Boxes weakly northwest and southwest of each other -/

/-! ### Mutually inverse words -/

/-! ### Berenstein-Zelevinsky patterns -/

end YoungTableauLittlewoodRichardson

section GLRepresentation

open MvPolynomial Module

noncomputable section

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-! ## Rational, homogeneous and completely reducible representations of `GL(n, ℂ)` -/

/-! ## Laurent polynomials: evaluation, symmetry, homogeneity -/

/-! ## Multiplicities -/

/-! ## Representations of `SL(n, ℂ)` -/

end

end GLRepresentation

section SymmetricFunctionPlethysm

end SymmetricFunctionPlethysm

section SymmetricGroupCharacterWreath

open scoped TensorProduct

variable {k m : ℕ}

end SymmetricGroupCharacterWreath

end EnumerativeCombinatorics
