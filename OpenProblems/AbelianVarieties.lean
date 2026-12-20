/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Abelian varieties and reductive groups: the open problems, stated as propositions

Section « Abelian varieties and reductive groups » of the note on the open problems of the
Montpellier notes (`docs/problems/article.tex`): problems p:surf and p:kostant. Nothing here is
proved; a `def … : Prop` asserts nothing.

## Main definitions

* `KostantAllPairsOppositeTypeA` (p:kostant): the question of the letter as it is asked, in type
  `A_{n-1}` (`G = PGL_n(ℂ)`): both Borel subgroups `B ⊇ T` and `B' ⊇ T'` vary. False for `n = 4`:
  `Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_four`
  (`Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean`), and for every
  composite `n`: `Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_of_not_prime`
  (`Literature/RepresentationTheory/Alderliefste2612_01515Composite.lean`); true for every prime
  `n`: `Grothendieck.Alderliefste2612_01515.kostantAllPairsOppositeTypeA_of_prime`
  (`Literature/RepresentationTheory/Alderliefste2612_01515Prime.lean`, with Chebotarev's theorem),
  so that for `n ≥ 2` it holds iff `n` is prime (`kostantAllPairsOppositeTypeA_iff_prime`); true
  for `n ≤ 3` by a direct argument:
  `Grothendieck.Folder123KostantAllPairs.kostantAllPairsOppositeTypeA_of_le_three`
  (`Grothendieck/RepresentationTheory/Folder123KostantAllPairs.lean`).
* `KostantOppositeTypeA` (p:kostant): the case `B` fixed (the Borel defining the cyclic element),
  `B'` varying, for the groups of type `A_{n-1}` only. A special case of the question, not the
  question. Proved for every `n`: `Grothendieck.Folder123KostantOpposite.kostantOppositeTypeA`
  (`Grothendieck/RepresentationTheory/Folder123KostantOpposite.lean`).
* `KostantOppositeTypeC`, `KostantOppositeTypeB`, `KostantOppositeTypeD` (p:kostant): the same
  question for `Sp_{2n}`, `SO_{2n+1}`, `SO_{2n}` in their standard matrix models (the form pairing
  `e_i` with `e_{N-1-i}`, Kostant's cyclic element `cyclicElementC`, `cyclicElementB`,
  `cyclicElementD`). Proved in `Grothendieck/RepresentationTheory/Folder123KostantClassical.lean`:
  in types `C` and `B` every `E'`-stable complete flag is opposite to the standard one; in type `D`
  the isotropic steps `V_k`, `k < n`, are transverse (the statement), and so are their orthogonals,
  and of the two maximal isotropic subspaces through `V_{n-1}` exactly one meets `F_n` in `0`
  (`Grothendieck.Folder123KostantClassical.kostantOppositeTypeD_full`).

## Not formalised

* p:surf (is `Pic^δ_{A/S}` a trivial torsor under the dual `B` when `A/S` is an abelian scheme of
  relative dimension 2 and `χ(δ)` is even?). Stacks has abelian varieties over a field
  (`IsAbelianVariety`) and abelian schemes (`IsAbelianScheme`), but not the dual abelian scheme
  `Pic⁰_{A/S}`, the Néron–Severi sheaf `NS_{A/S}`, the torsors `Pic^δ_{A/S}`, or the Euler
  characteristic `χ(δ)` of a class; the Poonen–Stoll class `c_δ ∈ H¹(k, B)` needs all of them.
  Over a field the question reads: for an abelian surface `A/k` and a Galois-invariant class `δ`
  of `NS(A_{k̄})` with `χ(δ)` even, is `δ` the class of a line bundle defined over `k`? Even that
  needs `NS` of a base change and its Galois action.
* p:kostant in general (any simple adjoint group), in particular the exceptional types
  `E₆, E₇, E₈, F₄, G₂`: Mathlib has Lie algebras, Cartan subalgebras and root systems, but no
  reductive groups, Borel subgroups, principal elements `ρ^∨(e^{2πi/h})` or Kostant's cyclic
  elements in that generality, and no Bruhat decomposition; the classical types are done above
  in matrix models, which the exceptional types do not have. In all types, that general position
  of two Borels is the opposition of their flags, and that the Borels through `T'` are the
  stabilisers of the `E'`-stable flags, are used in the statements, not proved. The count of the
  quadruples, `|W|²/(h z φ(h))`, is checked as arithmetic in
  `Grothendieck/RepresentationTheory/Folder123Kostant.lean`. The question with both Borels varying
  is stated in type `A` only (`KostantAllPairsOppositeTypeA`); for every `n` it is answered in
  hexagon:2612.01515 (Theorem A, AI-produced, unchecked: true exactly for `n` prime), which rests
  on Chebotarev's theorem on the minors of the prime Fourier matrix; the composite case is
  formalised for every `n`, and so is the prime case (with Chebotarev's theorem). The second
  question (a distinguished
  conjugacy class of quadruples, stable under the outer automorphisms) is not stated either.

## References

* the note on the open problems of the Montpellier notes (`docs/problems/article.tex`), section
  « Abelian varieties and reductive groups », problems p:surf and p:kostant
-/

@[expose] public section


namespace OpenProblems.AbelianVarieties

open Matrix

/-- Kostant's cyclic element for `𝔰𝔩_n` with respect to the diagonal torus and the upper
triangular Borel: `E' = Σ_{i < n-1} cᵢ E_{i,i+1} + c_{n-1} E_{n-1,0}`, the sum of root vectors of
the simple roots and of the lowest root `-θ` with coefficients `cᵢ` (indices from `0`). Its entry
`(i, j)` is `c i` when `j ≡ i + 1 (mod n)` and `0` otherwise. -/
def cyclicElement (n : ℕ) (c : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (j : ℕ) = ((i : ℕ) + 1) % n then c i else 0

/-- **p:kostant, type `A_{n-1}`** (folder 123, pp. 21–22, letter to Kostant of 22 October 1969).
The letter asks whether, for maximal tori `T, T'` in apposition in Kostant's sense and Borel
subgroups `B ⊇ T`, `B' ⊇ T'`, the Borels `B` and `B'` are always in general position, that is
whether `B ∩ B'` is a maximal torus.

Stated for `G = PGL_n(ℂ)`. Up to conjugacy, `T` is the diagonal torus, `B` the upper triangular
Borel, the stabiliser of the standard flag `F_m = ⟨e₀, …, e_{m-1}⟩`, and `T'` the centraliser of
a cyclic element `E' = cyclicElement n c` with all `cᵢ ≠ 0`. Since `E'ⁿ = (∏ cᵢ) · 1`, `E'` is
regular semisimple, so the Borels through `T'` are the stabilisers of the complete flags
`V₀ ⊂ V₁ ⊂ ⋯ ⊂ Vₙ` stable under `E'`. Two Borels are in general position exactly when their flags
are opposite: `V_k ∩ F_{n-k} = 0` for every `k`, which is the conclusion below (`F_{n-k}` is the
set of vectors whose coordinates of index `≥ n - k` vanish).

Status: proved in type `A`, for every `n`, by
`Grothendieck.Folder123KostantOpposite.kostantOppositeTypeA`
(`Grothendieck/RepresentationTheory/Folder123KostantOpposite.lean`). The note checks type `A₂` by
hand (all 36 pairs opposite). The proof: `E'` is invertible, its inverse a weighted shift of the
coordinates up by one; a nonzero vector of an `E'`-stable `V_k` vanishing on the last `k`
coordinates would give, by `k` applications of that shift, `k + 1` linearly independent vectors of
`V_k`. The classical types `B`, `C`, `D` are `KostantOppositeTypeB`, `KostantOppositeTypeC`,
`KostantOppositeTypeD` below; the exceptional types are open (the note found nothing on the general
position).

A special case of the problem, not the problem. The letter asks about all quadruples
`(T, B, T', B')`. Up to conjugacy one may take `T` diagonal and `T'` the centraliser of the cyclic
element defined by the upper triangular Borel `B₀ ⊇ T`, but the Borel `B` of the quadruple is then
any Borel through `T`: moving it to `B₀` by an element of the normaliser of `T` moves `T'` to
another torus. This proposition is the case `B` fixed (the Borel defining the cyclic element),
which is what Theorems 2.1 and 3.1 of the edition's article answer; with `B` varying too the
question is `KostantAllPairsOppositeTypeA`, false for `n = 4`. In the « for some quadruple »
reading of the letter, this proposition answers yes (take `B` standard, any `B'`). -/
@[montpellier "123, 21–22"]
def KostantOppositeTypeA (n : ℕ) : Prop :=
  ∀ c : Fin n → ℂ, (∀ i, c i ≠ 0) →
    ∀ V : Fin (n + 1) → Submodule ℂ (Fin n → ℂ), Monotone V →
      (∀ k, Module.finrank ℂ (V k) = k) →
      (∀ k, ∀ v ∈ V k, (cyclicElement n c) *ᵥ v ∈ V k) →
      ∀ k : Fin (n + 1), ∀ v ∈ V k, (∀ j : Fin n, n - (k : ℕ) ≤ (j : ℕ) → v j = 0) → v = 0

/-- **p:kostant, type `A_{n-1}`, as the letter asks it** (folder 123, pp. 21–22, letter to Kostant
of 22 October 1969): for maximal tori `T, T'` in apposition and Borel subgroups `B ⊇ T`,
`B' ⊇ T'`, are `B` and `B'` in general position « for some or for all » such quadruples? This is
the « for all » question: both Borels vary.

Stated for `G = PGL_n(ℂ)`, `T` the diagonal torus and `T'` the centraliser of a cyclic element
`E' = cyclicElement n c`, all `cᵢ ≠ 0`, as in `KostantOppositeTypeA`. The Borels through `T` are
the stabilisers of the complete flags stable under `T`, that is of the coordinate flags
`F^π_m = ⟨e_{π 0}, …, e_{π (m-1)}⟩` for a permutation `π` of the coordinates (the vectors whose
coordinates of index `π j`, `j ≥ m`, vanish); the Borels through `T'` are the stabilisers of the
`E'`-stable complete flags `V`. The conclusion is `V_k ∩ F^π_{n-k} = 0` for every `k`: the two
flags are opposite. With `π = 1` this is `KostantOppositeTypeA`, the case `B` fixed; that the
`T`-stable complete flags are exactly the `F^π` is used in the statement, not proved.

Status:
* false for `n = 4`, by `Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_four`
  (`Literature/RepresentationTheory/Alderliefste2612_01515OppositeBorels.lean`): Example 2.3 of
  hexagon:2612.01515, `c = 1`, `π = (1, 3, 0, 2)` and the Fourier flag of the ordering
  `(0, 2, 1, 3)`, whose second steps meet in `e₁ + e₃`;
* true for `n ≤ 3`, by
  `Grothendieck.Folder123KostantAllPairs.kostantAllPairsOppositeTypeA_of_le_three`
  (`Grothendieck/RepresentationTheory/Folder123KostantAllPairs.lean`): a coordinate subspace of
  dimension `n - k`, `k ∈ {0, 1, n - 1, n}`, is the image of the standard one `F_{n-k}` under a
  cyclic rotation of the coordinates, which maps `E'` to another cyclic element;
* false for every composite `n`, by
  `Grothendieck.Alderliefste2612_01515.not_kostantAllPairsOppositeTypeA_of_not_prime`
  (`Literature/RepresentationTheory/Alderliefste2612_01515Composite.lean`): Proposition 2.2 of
  hexagon:2612.01515, negative half, the indicator of the multiples of `a` for `n = a b`;
* true when `n` is prime, by
  `Grothendieck.Alderliefste2612_01515.kostantAllPairsOppositeTypeA_of_prime`
  (`Literature/RepresentationTheory/Alderliefste2612_01515Prime.lean`): Theorem A of
  hexagon:2612.01515 in type `A`, through Chebotarev's theorem on the minors of the prime Fourier
  matrix, proved there after Frenkel.

`KostantOppositeTypeA` (`B` fixed) is what Theorems 2.1 and 3.1 of the edition's article answer;
it implies a positive answer to the « for some » reading, not to this one
(`Grothendieck.Folder123KostantAllPairs.kostantOppositeTypeA_of_allPairs` is the implication from
this proposition to that one). The second question of the letter (is there a distinguished
conjugacy class of quadruples, stable under the outer automorphisms?) is stated below as
`KostantOuterInvariantClassTypeA`. -/
@[montpellier "123, 21–22"]
def KostantAllPairsOppositeTypeA (n : ℕ) : Prop :=
  ∀ c : Fin n → ℂ, (∀ i, c i ≠ 0) → ∀ π : Equiv.Perm (Fin n),
    ∀ V : Fin (n + 1) → Submodule ℂ (Fin n → ℂ), Monotone V →
      (∀ k, Module.finrank ℂ (V k) = k) →
      (∀ k, ∀ v ∈ V k, (cyclicElement n c) *ᵥ v ∈ V k) →
      ∀ k : Fin (n + 1), ∀ v ∈ V k,
        (∀ j : Fin n, n - (k : ℕ) ≤ (j : ℕ) → v (π j) = 0) → v = 0

/-! ### The second question of the letter, in type `A`

A quadruple `(T, B, T', B')` of `PGL_n(ℂ)` is recorded by two ordered decompositions of `ℂⁿ` into
lines: `(T, B)` by the `T`-stable lines `L 0, …, L (n-1)`, ordered so that the flag of `B` is
`L 0 ⊕ ⋯ ⊕ L (k-1)` (the ordering is unique, since the flag of `B` is `T`-stable), and `(T', B')`
by the lines `L'` of `T'` in the same way. `T'` is in apposition to `(T, B)` when it is the
centraliser of a cyclic element written in a basis `P` adapted to `L`: its lines are the images
under `P` of the eigenlines of `cyclicElement n c`, all `c i ≠ 0` (`KostantQuadrupleTypeA`).

The outer automorphism `g ↦ (gᵀ)⁻¹` sends the stabiliser of a subspace `W` to that of its
orthogonal `W^⊥` for the standard dot product, so it sends the flag `F_k` to `F_{n-k}^⊥`; on
ordered lines it sends `L` to `outerLines L`, `outerLines L i = (⨁_{j ≠ rev i} L j)^⊥`. A
conjugacy class of quadruples is stable under it when some `g ∈ GL_n(ℂ)` carries the image back
(`KostantOuterInvariantClassTypeA`). -/

/-- The orthogonal, for the standard dot product, of the sum of the lines `L j`, `j ≠ rev i`: the
`i`-th line of the image of the ordered decomposition `L` under the outer automorphism. -/
noncomputable def outerLines {n : ℕ} (L : Fin n → Submodule ℂ (Fin n → ℂ)) (i : Fin n) :
    Submodule ℂ (Fin n → ℂ) :=
  (⨆ (j : Fin n) (_ : j ≠ i.rev), L j).orthogonalBilin
    (Matrix.toLinearMap₂' ℂ (1 : Matrix (Fin n) (Fin n) ℂ))

/-- `(L, L')` records a quadruple `(T, B, T', B')` with `T'` in apposition to `(T, B)`: in a basis
`P` whose columns span the lines `L i`, the lines `L'` are the images of the `n` eigenlines of a
cyclic element `cyclicElement n c`, all `c i ≠ 0`. -/
def KostantQuadrupleTypeA (n : ℕ) (L L' : Fin n → Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℂ) (c : Fin n → ℂ), IsUnit P.det ∧ (∀ i, c i ≠ 0) ∧
    (∀ i, L i = ℂ ∙ fun k => P k i) ∧ Function.Injective L' ∧
    ∀ j, ∃ w : Fin n → ℂ, w ≠ 0 ∧ (∃ μ : ℂ, cyclicElement n c *ᵥ w = μ • w) ∧
      L' j = ℂ ∙ (P *ᵥ w)

/-- **p:kostant, second question, type `A_{n-1}`** (folder 123, pp. 21–22): is there a conjugacy
class of quadruples `(T, B, T', B')` of `PGL_n(ℂ)`, `T'` in apposition to `(T, B)`, stable under
the outer automorphism? Stated as: some quadruple is carried back to itself by some `g ∈ GL_n(ℂ)`
after the outer automorphism.

Status:
* false for `n = 2l + 1 ≥ 3`, by the edition's Kostant article (Theorem 10.1): no class is
  invariant. Its arithmetic is
  `Grothendieck.Folder123KostantOuter.outer_fixes_no_class`; the group theory that produces its
  data (`T ∩ N(T')` cyclic of order `n`, generated by a regular diagonal element, and the action of
  the outer automorphism on it and on the eigenlines of `T'`) is argued there, not formalised, so
  the negation is not proved here;
* for `n` even the article finds invariant classes (by computation in types `A_{2l+1}`), so the
  question as asked, « distinguished », is not settled by invariance; « distinguished » is not
  stated.

The Prop asks for stability only; it does not ask for uniqueness. -/
@[montpellier "123, 21–22"]
def KostantOuterInvariantClassTypeA (n : ℕ) : Prop :=
  ∃ L L' : Fin n → Submodule ℂ (Fin n → ℂ), KostantQuadrupleTypeA n L L' ∧
    ∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ i,
      (outerLines L i).map (g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = L i ∧
        (outerLines L' i).map (g : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = L' i

/-! ### The classical types `B`, `C`, `D`

The standard matrix models: coordinates `0, …, N - 1`, the bilinear form pairs `e_i` with
`e_{N-1-i}`, the diagonal torus is a maximal torus and the upper triangular matrices of the group
form a Borel subgroup, the stabiliser of the standard (isotropic) flag `F_m = ⟨e₀, …, e_{m-1}⟩`.
The simple root vectors lie on the superdiagonal (and, in type `D`, at the fork of the diagram);
the lowest root vector `X_{-θ}` lies in the bottom left corner. Kostant's cyclic element `E'` is
`Σ aᵢ X_{αᵢ} + a_n X_{-θ}` with all `aᵢ ≠ 0`; its centraliser is a maximal torus `T'` in
apposition to the diagonal one, and the Borels through `T'` are the stabilisers of the
`E'`-stable isotropic flags. -/

/-- The coefficients `a₀, …, a_n` read as a function on `ℕ` (zero beyond `n`). -/
def kostantCoeff (n : ℕ) (a : Fin (n + 1) → ℂ) (i : ℕ) : ℂ :=
  if h : i < n + 1 then a ⟨i, h⟩ else 0

/-- The symmetric form of `ℂ^N` pairing `e_i` with `e_{N-1-i}` (the antidiagonal matrix). The
orthogonal groups `SO_{2n+1}`, `SO_{2n}` are the groups of this form. -/
def antidiagForm (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if (i : ℕ) + j + 1 = N then 1 else 0

/-- The symplectic form of `ℂ^{2n}`: `ω(e_i, e_{2n-1-i}) = 1` for `i < n`, `-1` for `i ≥ n`. -/
def sympForm (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i j => if (i : ℕ) + j + 1 = 2 * n then (if (i : ℕ) < n then 1 else -1) else 0

/-- The superdiagonal and corner coefficients of Kostant's cyclic element of `𝔰𝔭_{2n}`: the simple
roots `εᵢ - εᵢ₊₁` (`i < n - 1`) have the root vectors `E_{i,i+1} - E_{2n-2-i,2n-1-i}`, the long
simple root `2ε_{n-1}` the root vector `E_{n-1,n}`, the lowest root `-2ε₀` the root vector
`E_{2n-1,0}`. -/
def coeffC (n : ℕ) (a : Fin (n + 1) → ℂ) (i : Fin (2 * n)) : ℂ :=
  if (i : ℕ) < n then kostantCoeff n a i
  else if (i : ℕ) + 1 = 2 * n then kostantCoeff n a n
  else -kostantCoeff n a (2 * n - 2 - i)

/-- Kostant's cyclic element of `𝔰𝔭_{2n}`: `Σ_{i<n} aᵢ X_{αᵢ} + a_n X_{-θ}`. In the ordered basis
`e₀, …, e_{2n-1}` it has exactly the shape of the type `A_{2n-1}` cyclic element:
`cyclicElement (2n) (coeffC n a)`. -/
def cyclicElementC (n : ℕ) (a : Fin (n + 1) → ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  cyclicElement (2 * n) (coeffC n a)

/-- Kostant's cyclic element of `𝔰𝔬_{2n+1}` (type `B_n`, `n ≥ 1`): the simple roots `εᵢ - εᵢ₊₁`
(`i < n - 1`) and `ε_{n-1}` have the root vectors `E_{i,i+1} - E_{2n-1-i,2n-i}` (`i < n`), the
lowest root `-(ε₀ + ε₁)` the root vector `E_{2n-1,0} - E_{2n,1}`; coefficients `a₀, …, a_n`. -/
def cyclicElementB (n : ℕ) (a : Fin (n + 1) → ℂ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ :=
  fun i j =>
    (if (j : ℕ) = i + 1 then
      (if (i : ℕ) < n then kostantCoeff n a i else -kostantCoeff n a (2 * n - 1 - i)) else 0)
    + (if (i : ℕ) + 2 = 2 * n + 1 ∧ (j : ℕ) = 0 then kostantCoeff n a n else 0)
    - (if (i : ℕ) = 2 * n ∧ (j : ℕ) = 1 then kostantCoeff n a n else 0)

/-- Kostant's cyclic element of `𝔰𝔬_{2n}` (type `D_n`, `n ≥ 3`): the simple roots `εᵢ - εᵢ₊₁`
(`i < n - 1`) have the root vectors `E_{i,i+1} - E_{2n-2-i,2n-1-i}`, the fork root
`ε_{n-2} + ε_{n-1}` the root vector `E_{n-2,n} - E_{n-1,n+1}`, the lowest root `-(ε₀ + ε₁)` the
root vector `E_{2n-2,0} - E_{2n-1,1}`; coefficients `a₀, …, a_{n-2}`, `a_{n-1}` (fork), `a_n`. -/
def cyclicElementD (n : ℕ) (a : Fin (n + 1) → ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun i j =>
    (if (j : ℕ) = i + 1 then
      (if (i : ℕ) + 1 < n then kostantCoeff n a i
        else if n ≤ (i : ℕ) then -kostantCoeff n a (2 * n - 2 - i) else 0) else 0)
    + (if (i : ℕ) + 2 = n ∧ (j : ℕ) = n then kostantCoeff n a (n - 1) else 0)
    - (if (i : ℕ) + 1 = n ∧ (j : ℕ) = n + 1 then kostantCoeff n a (n - 1) else 0)
    + (if (i : ℕ) + 2 = 2 * n ∧ (j : ℕ) = 0 then kostantCoeff n a n else 0)
    - (if (i : ℕ) + 1 = 2 * n ∧ (j : ℕ) = 1 then kostantCoeff n a n else 0)

/-- **p:kostant, type `C_n`** (folder 123, pp. 21–22), for `G = Sp_{2n}(ℂ)`. The Borels through
the centraliser `T'` of `E' = cyclicElementC n a` (all `aᵢ ≠ 0`) are the stabilisers of the
`E'`-stable isotropic flags `V₀ ⊂ ⋯ ⊂ V_n`, extended to complete self-orthogonal flags of
`ℂ^{2n}` by `V_{2n-k} = V_k^⊥`; such a Borel is in general position with respect to the upper
triangular Borel exactly when the complete flag is opposite to the standard one, which is the
conclusion.

Status: proved, by `Grothendieck.Folder123KostantClassical.kostantOppositeTypeC`
(`Grothendieck/RepresentationTheory/Folder123KostantClassical.lean`): in the basis
`e₀, …, e_{2n-1}`, `E'` is a type `A_{2n-1}` cyclic element, so type `A` applies to the whole flag,
self-orthogonal or not. -/
def KostantOppositeTypeC (n : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℂ, (∀ i, a i ≠ 0) →
    ∀ V : Fin (2 * n + 1) → Submodule ℂ (Fin (2 * n) → ℂ), Monotone V →
      (∀ k, Module.finrank ℂ (V k) = k) →
      (∀ k, ∀ v ∈ V k, (cyclicElementC n a) *ᵥ v ∈ V k) →
      (∀ k, V k.rev = (Matrix.toBilin' (sympForm n)).orthogonal (V k)) →
      ∀ k : Fin (2 * n + 1), ∀ v ∈ V k,
        (∀ j : Fin (2 * n), 2 * n - (k : ℕ) ≤ (j : ℕ) → v j = 0) → v = 0

/-- **p:kostant, type `B_n`** (folder 123, pp. 21–22), for `G = SO_{2n+1}(ℂ)`, `n ≥ 1`: every
`E'`-stable complete self-orthogonal flag of `ℂ^{2n+1}` (`E' = cyclicElementB n a`, all
`aᵢ ≠ 0`) is opposite to the standard one. Here `E'` is not invertible (its kernel is the line of
`a₀ e₀ + a_n e_{2n}`, the zero weight of `T'`).

Status: proved, by `Grothendieck.Folder123KostantClassical.kostantOppositeTypeB`
(`Grothendieck/RepresentationTheory/Folder123KostantClassical.lean`), for every `E'`-stable complete
flag. -/
def KostantOppositeTypeB (n : ℕ) : Prop :=
  1 ≤ n → ∀ a : Fin (n + 1) → ℂ, (∀ i, a i ≠ 0) →
    ∀ V : Fin (2 * n + 2) → Submodule ℂ (Fin (2 * n + 1) → ℂ), Monotone V →
      (∀ k, Module.finrank ℂ (V k) = k) →
      (∀ k, ∀ v ∈ V k, (cyclicElementB n a) *ᵥ v ∈ V k) →
      (∀ k, V k.rev = (Matrix.toBilin' (antidiagForm (2 * n + 1))).orthogonal (V k)) →
      ∀ k : Fin (2 * n + 2), ∀ v ∈ V k,
        (∀ j : Fin (2 * n + 1), 2 * n + 1 - (k : ℕ) ≤ (j : ℕ) → v j = 0) → v = 0

/-- **p:kostant, type `D_n`** (folder 123, pp. 21–22), for `G = SO_{2n}(ℂ)`, `n ≥ 3`, the part
that holds for every flag: for an `E'`-stable isotropic flag `V₀ ⊂ ⋯ ⊂ V_{n-1}` of `ℂ^{2n}`
(`E' = cyclicElementD n a`, all `aᵢ ≠ 0`; a Borel of `SO_{2n}` is the stabiliser of such a flag),
`V_k ∩ F_{2n-k} = 0` for every `k < n`. The steps `k > n` of the complete flag `V_{2n-k} = V_k^⊥`
are the orthogonal duals of these. The step `k = n` is not in the statement: `V_{n-1}` lies in two
maximal isotropic subspaces, and exactly one of the two is opposite to `F_n`. Both are proved in
`Grothendieck.Folder123KostantClassical.kostantOppositeTypeD_full`.

Status: proved, by `Grothendieck.Folder123KostantClassical.kostantOppositeTypeD`
(`Grothendieck/RepresentationTheory/Folder123KostantClassical.lean`). Here `E'` has a kernel of
dimension 2. -/
def KostantOppositeTypeD (n : ℕ) : Prop :=
  3 ≤ n → ∀ a : Fin (n + 1) → ℂ, (∀ i, a i ≠ 0) →
    ∀ V : Fin n → Submodule ℂ (Fin (2 * n) → ℂ), Monotone V →
      (∀ k, Module.finrank ℂ (V k) = k) →
      (∀ k, ∀ v ∈ V k, (cyclicElementD n a) *ᵥ v ∈ V k) →
      (∀ k, ∀ x ∈ V k, ∀ y ∈ V k, x ⬝ᵥ (antidiagForm (2 * n) *ᵥ y) = 0) →
      ∀ k : Fin n, ∀ v ∈ V k,
        (∀ j : Fin (2 * n), 2 * n - (k : ℕ) ≤ (j : ℕ) → v j = 0) → v = 0

end OpenProblems.AbelianVarieties
