/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Grothendieck.Attr

/-!
# Open problems of the Montpellier notes whose objects the libraries lack, on assumed data

Nine problems of the note on the open problems of the Montpellier notes
(`docs/problems/article.tex`) are about objects that neither Mathlib nor the Stacks library
defines: mixed Hodge structures on the cohomology of a deleted neighbourhood (p:box), `ℰxt` on the
big fppf site (p:ext2), Weil cohomology with hyperplane sections and the standard conjectures
(p:lef), Picard torsors of polarised abelian schemes (p:surf), local equivalence relations and
their quotient topoi (p:fol), Picard stacks (p:pic), stacks of multigaloisian categories (p:domram),
profinite fundamental groupoids of curves (p:gal), deleted tubular neighbourhoods of normal
crossings divisors (p:nc).

For each, this file states the page's question with its quantifiers over a **structure of
assumed data**: the missing objects are fields (types, maps, predicates), named and documented
after what they stand for, and whatever the libraries do have is used as it is (sheaves of
abelian groups on a site and their morphisms for p:pic, the absolute Galois group for p:gal,
fundamental groupoids of spaces and pushouts of groupoids for p:nc, sheaves of modules on schemes
for p:ext2). Such a proposition is the problem only at the actual objects, which cannot be built
in Lean today; at arbitrary data it is not meaningful. It records the shape of the statement (what
is quantified over, what is concluded) so that a later formalisation of the objects can
instantiate it. None is settled here.

## Main definitions

* `HodgeBoxProblem` (p:box): status, believed true (the page's bounds give it, proved as a count
  in `Grothendieck/AlgebraicGeometry/Folder12ImmersionLevel.lean`); the question asks for a
  reference and a relative form; open in Lean.
* `ExtTwoVanishing` (p:ext2): status, a positive answer argued (hexagon:2612.04459, AI-produced,
  and the edition's argument), awaiting a specialist; open in Lean.
* `LefschetzReduction` (p:lef): open (can `A⁰(Y_T)` be dropped?).
* `EvenPolarisationTorsorTrivial` (p:surf): an argument of the edition awaits a specialist; open.
* `FoliationQuotientEquivalence` (p:fol): open.
* `PicardSymmetryRealised` (p:pic): open (the 1974 argument is withdrawn).
* `RamificationHomFullyFaithful` (p:domram): open (Proposition 6 of the page, without proof).
* `GaloisImageCharacterised` (p:gal): open.
* `DeletedNeighbourhoodVanKampen` (p:nc): open.

## References

* the note on the open problems (`docs/problems/article.tex`), problems p:box, p:ext2, p:lef,
  p:surf, p:fol, p:pic, p:domram, p:gal, p:nc, and the folders it cites for each
-/

@[expose] public section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace OpenProblems.ProblemsAssumedData

/-! ## p:box -/

/-- The box of p:box in dimension `n`, for `h i p q = h^{p,q}(H^i)`: a nonzero Hodge number has
`p, q ∈ [max(0, i - n + 1), min(i, n)]` (in `ℕ`, `i + 1 - n` is `max(0, i - n + 1)`). -/
def HodgeBox (n : ℕ) (h : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ i p q, h i p q ≠ 0 → (i + 1 - n ≤ p ∧ p ≤ min i n) ∧ (i + 1 - n ≤ q ∧ q ≤ min i n)

/-- Assumed data for p:box: the situations of the page and the Hodge numbers of the mixed Hodge
structure on the cohomology of the deleted neighbourhood. -/
structure LinkHodgeData where
  /-- The situations in dimension `n`: a complex algebraic variety `Y` of dimension `n`, an open
  immersion `j : X ↪ Y` with `X` smooth and dense, and a point `y ∈ Y \ X`. -/
  Situation : ℕ → Type u
  /-- `h^{p,q}(H^i)` for `H^i = H^i(X ∩ B_y) = (R^i j_* ℚ)_y` with its mixed Hodge structure. -/
  hodge : ∀ {n : ℕ}, Situation n → ℕ → ℕ → ℕ → ℕ

/-- **p:box** (folder 12, pp. 115–119): for every situation of dimension `n`, the Hodge numbers of
`H^i(X ∩ B_y)` lie in the box `HodgeBox n`.

Status: the page's own bounds on the Leray spectral sequence give the box (the count is proved in
`Grothendieck/AlgebraicGeometry/Folder12ImmersionLevel.lean`, the geometry being hypotheses);
the box is implicit in the literature for isolated singularities; the question asks for a
reference in general and for the relative statement for a proper morphism, which is not stated
here. Open in Lean: mixed Hodge structures and `R^i j_* ℚ` are not in Mathlib. -/
def HodgeBoxProblem (D : LinkHodgeData.{u}) : Prop :=
  ∀ (n : ℕ) (s : D.Situation n), HodgeBox n (D.hodge s)

/-! ## p:ext2 -/

/-- Assumed data for p:ext2 over a scheme `S`: the finite locally free commutative group schemes
over `S`, and the vanishing of `ℰxt²_ℤ(G, M)` on the big fppf site of `S`. -/
structure FppfExtData (S : Scheme.{u}) where
  /-- The finite locally free commutative group schemes over `S`. -/
  FiniteFlatGroup : Type (u + 1)
  /-- `ℰxt²_ℤ(G, M) = 0` on the big fppf site of `S`, `M` viewed as an fppf sheaf. -/
  extTwoVanishes : FiniteFlatGroup → S.Modules → Prop

/-- **p:ext2** (folder 129, p. 95, *Notes séminaire Montréal*): on a base on which `2` is
invertible, is `ℰxt²_ℤ(G, M) = 0` for every finite locally free commutative group scheme `G` and
every quasi-coherent `M`?

Status: a positive answer is argued (hexagon:2612.04459, AI-produced, checked by no person, and
the edition's own argument), awaiting a specialist's check; its split-exactness lemma is proved
in `Literature/RingTheory/Alderliefste2612_04459SplitExact.lean`. Open in Lean: the big fppf site
with its abelian sheaves and `ℰxt` are not in Mathlib. -/
def ExtTwoVanishing (D : ∀ S : Scheme.{u}, FppfExtData S) : Prop :=
  ∀ S : Scheme.{u}, IsUnit (2 : S.presheaf.obj (op ⊤)) → ∀ (G : (D S).FiniteFlatGroup)
    (M : S.Modules), M.IsQuasicoherent → (D S).extTwoVanishes G M

/-! ## p:lef -/

/-- Assumed data for p:lef: smooth projective varieties over an algebraically closed field with a
Weil cohomology, products, smooth hyperplane sections, and the conditions of the page. -/
structure LefschetzData where
  /-- Smooth projective varieties over the field. -/
  Var : Type u
  /-- The product `X × X'`. -/
  prod : Var → Var → Var
  /-- `IsSmoothHyperplaneSection Y X`: `Y` is a smooth hyperplane section of `X`. -/
  IsSmoothHyperplaneSection : Var → Var → Prop
  /-- The Lefschetz standard conjecture `C(X)`. -/
  C : Var → Prop
  /-- The critical one-sided condition `A'⁰(X)`. -/
  A'₀ : Var → Prop
  /-- The critical one-sided condition `A''⁰(X)`. -/
  A''₀ : Var → Prop

/-- **p:lef** (folder 16, p. 49, letter of January 1967): is the reduction
`C(X) ⟺ C(Y) + A'⁰(X × X) + A''⁰(X × X)` correct as stated, for every smooth projective `X` and
smooth hyperplane section `Y`, that is, without the condition `A⁰(Y_T)` on a hyperplane section of
`T = X × X`?

Status: open; with `A⁰(Y_T)` added the implication `⟸` holds by the page's splitting and
Kleiman's Theorem 2.13 (the linear-algebra halves are `split_even`, `split_odd`,
`split_odd_circular` in `Grothendieck/AlgebraicGeometry/Folder16.lean`). Open in Lean: the
standard conjectures and hyperplane sections are not written over the Stacks library's Weil
cohomology theories. -/
def LefschetzReduction (D : LefschetzData.{u}) : Prop :=
  ∀ X Y : D.Var, D.IsSmoothHyperplaneSection Y X →
    (D.C X ↔ D.C Y ∧ D.A'₀ (D.prod X X) ∧ D.A''₀ (D.prod X X))

/-! ## p:surf -/

/-- Assumed data for p:surf: abelian schemes of relative dimension `2` over bases, their
polarisations, the Euler characteristic, and the triviality of the torsor `Pic^δ`. -/
structure PolarisedAbelianSurfaceData where
  /-- The bases `S`. -/
  Base : Type u
  /-- The abelian schemes `A/S` of relative dimension `2`. -/
  Surface : Base → Type u
  /-- The polarisations `δ` of `A/S`: relatively ample sections of `NS_{A/S}`. -/
  Polarisation : ∀ {S : Base}, Surface S → Type u
  /-- `χ(δ)`. -/
  chi : ∀ {S : Base} {A : Surface S}, Polarisation A → ℤ
  /-- The torsor `Pic^δ_{A/S}` under the dual `B` is trivial. -/
  picTorsorTrivial : ∀ {S : Base} {A : Surface S}, Polarisation A → Prop

/-- **p:surf** (folder 59, p. 13): for an abelian scheme `A/S` of relative dimension `2` and a
polarisation `δ` with `χ(δ)` even, is the torsor `Pic^δ_{A/S}` under the dual trivial? Over a
field, the Poonen–Stoll class `c_δ` vanishes.

Status: open; the edition's argument awaits a specialist, and one abelian surface over a number
field with a polarisation of type `(1, 2)` and `c_δ ≠ 0` would refute it. The arithmetic of the
page is proved in `Grothendieck/AlgebraicGeometry/Folder59SurfaceTorsor.lean`. Open in Lean:
the Stacks library has abelian varieties and abelian schemes, not the dual abelian scheme,
`NS_{A/S}`, the torsors `Pic^δ_{A/S}` or `χ(δ)`. -/
def EvenPolarisationTorsorTrivial (D : PolarisedAbelianSurfaceData.{u}) : Prop :=
  ∀ (S : D.Base) (A : D.Surface S) (δ : D.Polarisation A), Even (D.chi δ) → D.picTorsorTrivial δ

/-! ## p:fol -/

/-- Assumed data for p:fol: the two categories of the page and the quotient functor between them. -/
structure FoliationQuotientData where
  /-- Pairs `(X, R)`: a topological space with a local equivalence relation, locally open with
  locally connected fibres. -/
  Pairs : Type (u + 1)
  [pairsCategory : Category.{u} Pairs]
  /-- Triples `(X, 𝒴, f)`: `f : Top(X) → 𝒴` a locally open geometric morphism with locally
  connected and connected fibres to a « multiplicité topologique ». -/
  Triples : Type (u + 1)
  [triplesCategory : Category.{u} Triples]
  /-- `(X, R) ↦ (X, Top(X/R), Top(X) → Top(X/R))` (SGA 4 IV 9.8.3 j)–k)). -/
  quotient : Pairs ⥤ Triples

attribute [instance] FoliationQuotientData.pairsCategory FoliationQuotientData.triplesCategory

/-- **p:fol** (folder 119, pp. 144–145, March 1986): is the quotient functor from pairs `(X, R)` to
triples `(X, 𝒴, f)` an equivalence of categories?

Status: open (the functors are in SGA 4 and in Kock and Moerdijk; no equivalence found). Open in
Lean: local equivalence relations, their quotient topoi and the conditions on geometric morphisms
are not in Mathlib or the Stacks library.

Choice: the equivalence asked for is read as the natural one, through the quotient topos; the
page's third condition on `f` is partly illegible. -/
def FoliationQuotientEquivalence (D : FoliationQuotientData.{u}) : Prop :=
  D.quotient.IsEquivalence

/-! ## p:pic -/

/-- Assumed data for p:pic on a site `(C, J)`: the Picard stacks pinned by `M` and `N`, and their
symmetry invariant, a morphism `M ⟶ N` killed by `2` (that is, a morphism `M ⟶ ₂N`). -/
structure PicardStackData {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) where
  /-- The Picard stacks with `π₀ = M` and `π₁ = N`. -/
  Pinned : Sheaf J AddCommGrpCat.{u} → Sheaf J AddCommGrpCat.{u} → Type (u + 1)
  /-- The symmetry invariant. -/
  symmetry : ∀ {M N : Sheaf J AddCommGrpCat.{u}}, Pinned M N → {f : M ⟶ N // (2 : ℤ) • f = 0}

/-- **p:pic** (folder 134-1, p. 5, letter to Deligne, 27 August 1974): for abelian sheaves `M`, `N`
on a topos (here sheaves of abelian groups on a small site), is every homomorphism `M → ₂N` the
symmetry invariant of a Picard stack pinned by `M` and `N`?

Status: open; the 1974 argument is withdrawn in the letter to Breen of 5 February 1975. Lemma 3.5
of an AI-produced note bearing on it is proved in
`Literature/CategoryTheory/Alderliefste2612_04459SymmetryLift.lean`. Open in Lean: stacks over a
topos and Picard stacks are not in Mathlib.

Choice: `Hom(M, ₂N)` is written as the morphisms `M ⟶ N` killed by `2`. -/
def PicardSymmetryRealised
    (D : ∀ (C : Type u) [SmallCategory C] (J : GrothendieckTopology C), PicardStackData J) :
    Prop :=
  ∀ (C : Type u) [SmallCategory C] (J : GrothendieckTopology C)
    (M N : Sheaf J AddCommGrpCat.{u}), Function.Surjective ((D C J).symmetry (M := M) (N := N))

/-! ## p:domram -/

/-- Assumed data for p:domram over a scheme `S`: the « domaines de ramification » (stacks of
multigaloisian categories over the étale site of `S` with a geometric realisation, axioms R1–R4 of
p. 190), their homomorphisms, and full faithfulness of a homomorphism. -/
structure RamificationDomainData (S : Scheme.{u}) where
  /-- The domains of ramification over `S`. -/
  Domain : Type (u + 1)
  /-- The homomorphisms of domains. -/
  Hom : Domain → Domain → Type (u + 1)
  /-- The domain is defined by a scheme `Z` with a finite group `G` of operators. -/
  IsDefinedByGaloisScheme : Domain → Prop
  /-- The homomorphism is fully faithful, as a morphism of stacks. -/
  IsFullyFaithful : ∀ {a b : Domain}, Hom a b → Prop

/-- **p:domram** (folder 29, p. 197, *Groupe fondamental*): for a domain defined by a scheme with
a finite group of operators, is every homomorphism of domains out of it fully faithful (the page's
Proposition 6, through the description of `Hom((R, r), (R', r'))` by galoisian objects)?

Status: open (the proposition is stated without proof; nothing found). Grothendieck's criterion of
p. 216, direction `⟸`, is proved for functors preserving finite limits
(`Literature/CategoryTheory/Alderliefste2612_04464SubobjectFullyFaithful.lean`). Open in Lean:
stacks of multigaloisian categories are not in Mathlib or the Stacks library, and the axioms R1–R4
have not been verified by the edition.

Choice: the conclusion stated is « fully faithful »; the description of the category of
homomorphisms by pairs `(P', α)` is not stated. -/
def RamificationHomFullyFaithful (D : ∀ S : Scheme.{u}, RamificationDomainData S) : Prop :=
  ∀ (S : Scheme.{u}) (a b : (D S).Domain), (D S).IsDefinedByGaloisScheme a →
    ∀ φ : (D S).Hom a b, (D S).IsFullyFaithful φ

/-! ## p:gal -/

/-- Assumed data for p:gal over a field `K`: anabelian curves over `K` with a finite set of base
points, the vertex-fixing automorphisms of their profinite fundamental groupoids, the action of
`Gal(K̄/K)`, and the page's necessary conditions. -/
structure GaloisImageData (K : Type u) [Field K] where
  /-- Anabelian curves `X` over `K`, each with a finite set `I` of base points. -/
  Curve : Type u
  /-- The vertex-fixing automorphisms of `Π̂₁(X, I)`. -/
  Aut : Curve → Type u
  [group : ∀ X, Group (Aut X)]
  /-- The action of the absolute Galois group. -/
  galoisAction : ∀ X, (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Aut X
  /-- The page's four conditions: lifting to every finite étale cover defined over `K`,
  preserving the kernels attached to `K`-morphisms of covers, compatibility with morphisms
  between covers, and the loop condition at the cusps with a single multiplier. -/
  SatisfiesConditions : ∀ X, Aut X → Prop

attribute [instance] GaloisImageData.group

/-- **p:gal** (folder 142, pp. 94–95, 98–101): for `K` of finite type over `ℚ` and an anabelian
curve over `K`, does every vertex-fixing automorphism of `Π̂₁(X, I)` satisfying the page's
conditions come from `Gal(K̄/K)`?

Status: open. Open in Lean: profinite fundamental groupoids of curves on several base points and
the outer Galois action are not in Mathlib (which has Galois categories and fibre functors). -/
def GaloisImageCharacterised (D : ∀ (K : Type u) [Field K], GaloisImageData K) : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K], Algebra.FiniteType ℚ K →
    ∀ (X : (D K).Curve) (Θ : (D K).Aut X), (D K).SatisfiesConditions X Θ →
      Θ ∈ ((D K).galoisAction X).range

/-! ## p:nc -/

/-- Assumed data for p:nc: for a normal crossings divisor `Θ` in a smooth complex analytic space
`X`, the deleted tubular neighbourhood `V*` and the groupoids of the torus bundles over the open
strata of codimension `1` and `2`, with their maps. -/
structure NormalCrossingsData where
  /-- The deleted tubular neighbourhood `V*_{Θ,X}`. -/
  V : TopCat.{u}
  /-- `Π̃₁`, the groupoid of the torus bundle over the open stratum of codimension `1`. -/
  G₁ : Grpd.{u, u}
  /-- `Π̃_{2,1}`. -/
  G₂₁ : Grpd.{u, u}
  /-- `Π̃₂`, over the open stratum of codimension `2`. -/
  G₂ : Grpd.{u, u}
  /-- `Π̃_{2,1} → Π̃₁`. -/
  i : G₂₁ ⟶ G₁
  /-- `Π̃_{2,1} → Π̃₂`. -/
  j : G₂₁ ⟶ G₂
  /-- `Π̃₁ → Π₁(V*)`. -/
  a : G₁ ⟶ Grpd.of (FundamentalGroupoid V)
  /-- `Π̃₂ → Π₁(V*)`. -/
  b : G₂ ⟶ Grpd.of (FundamentalGroupoid V)

/-- **p:nc** (folder 147, pp. 148–151, *Structure à l'infini des `M_{g,ν}`*): for every normal
crossings divisor, is the fundamental groupoid of the deleted tubular neighbourhood the
amalgamated sum `Π̃₁ ← Π̃_{2,1} → Π̃₂`? Stated as: the square of groupoids is a pushout.

Status: open (no gluing theorem found). Open in Lean: complex analytic spaces, normal crossings
divisors and their tubular neighbourhoods are not in Mathlib. The first half of the question (a
homotopy colimit of spaces) and its consequence for `Π₁(X \ Θ)` are not stated. -/
def DeletedNeighbourhoodVanKampen {Situation : Type u} (D : Situation → NormalCrossingsData.{u}) :
    Prop :=
  ∀ s, IsPushout (D s).i (D s).j (D s).a (D s).b

end OpenProblems.ProblemsAssumedData
