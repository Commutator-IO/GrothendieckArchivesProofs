# Chapter 3 — The category of motives, weights and levels (folder 12)

Handwritten notes, a typescript of his and some typed leaves, undated (the versos of pp. 116 and
118 carry dates of March 1968, which date the paper, not the folder), folder 12 (167 pages).
Lean: `Grothendieck/AlgebraicGeometry/Folder12ImmersionLevel.lean` (pp. 115, 117, 119).
Issue #235, steps 0 and 1.
[Back to the register](README.md).

## 1. What the chapter does

The folder writes the theory of motives three times, at three altitudes, and keeps the dossiers
it spawned. (I) *Esquisse d'une théorie des motifs* (pp. 1–18, his §§ 1–14, no § 11): pure
motives over a field, the Tannakian formalism, the motivic Galois group, `π_1`, Frobenius, the
Hodge cocharacters, the Mumford–Tate group, the Hodge conjecture as `G = G_0`. (II) The plan
« Motifs » in 19 points (p. 20), carried out for motives over an arbitrary base (pp. 22–94):
operations, `ℓ`-adic realisation, Tate twists, independence of `ℓ`, weight and level filtrations,
Grothendieck rings, coniveau, the motivic Euler characteristic and birational invariants,
Galois characterisations, absolute cohomology and duality, rational points of abelian varieties
and Birch–Swinnerton-Dyer, positive forms, `L`-functions. Points 1–18 are treated; point 19 is
never written. (III) « Poids et niveaux » (pp. 95–136): weights and levels of the `ℓ`-adic
cohomology of arbitrary varieties, admissible `ℓ`-adic sheaves (Lemmes, Propositions,
Théorème 5.1), the case of an immersion; then smooth motives over a base (pp. 138–141) and the
abstract construction of a category of motives from correspondences: pseudo-abelian envelope,
grading, Tate object, level, duals, involutions, positive forms (pp. 142–166).

Almost everything in (I) and (II) is written « on veut que »: a list of requirements on a theory
that did not exist. Each such statement is a *conjecture* here, named. What is a theorem today is
said, with the reference; what is a formal consequence in an abstract model is *ready*. Part
(III) is mostly about `ℓ`-adic sheaves: the statements are theorems now (Deligne, Weil II and
Hodge III) and are *not formalised*, Mathlib having no étale cohomology. The abstract
construction of pp. 143–166 is category theory and linear algebra, within reach now.

Mathlib has: abelian, monoidal, rigid and braided categories; the Karoubi envelope
(`CategoryTheory.Idempotents.Karoubi`) and its universal property for idempotent complete
targets; semisimple rings and modules; Tannaka reconstruction for finite groups
(`RepresentationTheory/Tannaka.lean`) and Galois categories with fibre functors
(`CategoryTheory/Galois`); bilinear forms, adjoints, traces, characteristic polynomials;
quaternion algebras. It has no algebraic cycles, no Weil cohomology, no étale cohomology or
`ℓ`-adic sheaves, no Tannakian categories over a field of characteristic `0` with affine group
schemes, no reductive groups, no motivic cohomology.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| `𝓜^+(k)`, `𝓜(k)` (p. 1) | effective motives, motives (pure, homological or numerical) | — |
| `𝓜^+(X)`, `𝓜(X)` (p. 22) | mixed motives over a base, effective and not | — |
| `ℚ(-1)` « anti-Tate », `ℚ(n)`, `M(n)` (pp. 1, 25) | Lefschetz motive, Tate twists; `ℚ(-1)` of weight `2` | — |
| `T_ℓ`, `T^ℓ`, `T_B`, `T_DR`, `T_Hdg` (pp. 1, 24) | realisations | — |
| niveau, type dimensionnel `D_i` (pp. 2, 34, 154) | level (coniveau of the motive) | `lv` in `Grothendieck.Folder12.PageBounds` |
| poids `𝓜^{+i}` (p. 30) | weight filtration | `wt` in `PageBounds` |
| `M^+(X)`, `M(X)`, `Σ^+(X)`, `ξ`, `σ_i(X)` (pp. 35–40) | Grothendieck rings on the simple twisted-constant motives, the Lefschetz class, the primitive classes | — |
| `L(K)`, `σ : L(K) → M^+(K)` (p. 42) | Grothendieck ring of varieties, motivic Euler characteristic | — |
| `γ_j(X)`, `\underline{γ}^i(X)` (pp. 44–47) | birational invariants (bipure components) | — |
| `G`, `y`, `i_1`, `i_2`, `ε` (pp. 5, 14–15) | motivic Galois group, weight cocharacter, Hodge cocharacters, Tate character | — |
| `RΓ_X`, `H^i(X, M)`, `Ext^i(X; M, N)` (p. 59) | absolute (motivic) cohomology | — |
| spécial de poids `i`, effectivement admissible (pp. 110–113) | `ℓ`-adic sheaves « of geometric origin » | — |
| `𝓜^#` (p. 143) | Karoubi (pseudo-abelian) envelope | — |
| `Φ_X`, `Ψ_M` (pp. 158–166) | systems of positive forms (polarisations) | — |

Conventions, as in the modern reading: `ℚ(-1)` is effective of weight `2` everywhere,
`M(n) = M ⊗ ℚ(n)`; on pp. 143–166 the Tate object is `Λ(-1)` of degree `p` (`p = 2` in geometry).
Page numbers are the archive's; his own pagination of pp. 1–18 is one less from p. 11 on.

## 3. Results, in the order of the pages

*Pages without his statements (not in the count).* Blank or absent: 10, 19, 102, 109, 123.
Typescripts by others, EGA galleys, a Bourbaki exposé, versos: 21, 60, 65, 67, 69, 71, 80, 82, 84,
125–137 (odd), 159, 161, 163, 165, 167. Personal or printed versos: 116, 118. Covers in his hand
(their words are headings): 95, 138, 142. Page 14's § 14 « Structure de positivité » is a title
only. Page 20 is the plan, a table of contents. Pages 96–97 (typed introduction), 98 (plan of the
paper), 99 and 101 (typed English leaves on cycle classes, author not named), and 120, 122 (two
typed leaves of a report on Deligne's work) state a programme or report others' results; they are
listed in § 5, not counted.

### I. Esquisse d'une théorie des motifs (pp. 1–18)

**12.1 — Effective motives over a field (p. 1, §§ 2–3).** `𝓜^+(k)` is a semisimple abelian
`⊗`-category, graded, with faithful multiplicative realisations `T_DR`, `T_Hdg`, `T_B`, `T^ℓ`, and
the `h^i(X)`.
**Lean:** none. Status: *conjecture* (Grothendieck's standard conjectures). Semisimplicity holds
unconditionally for numerical motives (Jannsen, Invent. Math. 107, 1992); faithfulness of the
realisations on them is the standard conjecture D.

**12.2 — `𝓜^{+1}(k)° ≃ Isab(k)` (p. 1, § 4).** Motives of weight `1` are abelian varieties up to
isogeny, `X ↦ Pic^{00}_X`, `A ↦ h^1(Â)`.
**Lean:** none. Status: *reading to check*. With the page's two formulas the functor is covariant;
both transcriptions read the exponent `°`. The equivalence itself is classical for the `h^1` of
curves and abelian varieties.

**12.3 — Base change between algebraically closed fields (p. 1).** For `k → k'` an extension of
algebraically closed fields, `𝓜^e(k) → 𝓜^e(k')` is fully faithful.
**Lean:** none. Status: *conjecture* (existence of the category; standard conjectures).

**12.4 — Universal property of `𝓜(k)` (p. 1, § 5).** `⊗`-functors `𝓜(k) → 𝓒` correspond to
functors `T : 𝒱(k)° → 𝓒` satisfying Künneth with `T(ℚ(-1))` invertible; they commute with internal
`Hom` automatically.
**Lean:** none. Status: *conjecture* (standard conjectures; the universal property of pure motives
as source of Weil cohomologies).

**12.5 — Level and its decomposition (p. 2, § 6).** Level `≤ i`, pure level; unique
decomposition `M = ∐ M_i`; for `M` of weight `n` the `i` have the parity of `n` and
`M = ∐ M'_i((n-i)/2)`.
**Lean:** none. Status: *suspect*. With `ℚ(-1)` of weight `2` the twist is `(i-n)/2`; both
transcriptions read `(n-i)/2`. Weight bookkeeping, within reach once the convention is fixed.

**12.6 — Level and dimension (p. 2).** Motives of level `≤ i` come, up to twist, from varieties of
dimension `≤ i`: `h(X)` has level `≤ dim X`; `h^i(X) ↪ h^i(Y)` for a linear section of dimension
`i`; for `i ≥ n = dim X`, `h^i(X)` has level `≤ 2n - i`.
**Lean:** none. Status: *conjecture* (standard conjecture of Lefschetz type for the motivic
statements; the cohomological weak and hard Lefschetz theorems are theorems).

**12.7 — Coniveau (pp. 2–3).** `Filt^j H^i(X̄, ℚ_ℓ)` (kernels to opens with complement of
codimension `≥ j`) is the realisation of the largest submotive of `h^i(X)` of level `≤ i - 2j`;
hence ranks independent of `ℓ`, graded pieces pure.
**Lean:** none. Status: *conjecture* (generalised Hodge conjecture in its motivic and `ℓ`-adic
form, with resolution and the standard conjectures). The page says the graded pieces are « purs de
poids `i - 2j` »: of level is meant.

**12.8 — Tannakian reconstruction (pp. 3–4, § 7).** A rigid `⊗`-category over `K` with a fibre
functor is `(Modf(G), oubli)` for an affine group `G`; `G ↦ (Modf(G), oubli)` is fully faithful;
finite type iff `G` of finite type; semisimple iff `G` pro-reductive.
**Lean:** none. Status: *not formalised*. Theorems (Saavedra Rivano, LNM 265, 1972;
Deligne–Milne, LNM 900, 1982; semisimple ⟺ pro-reductive in characteristic `0`). Mathlib has the
finite-group case only.

**12.9 — Tensor operations, twisting by torsors, gerbes (pp. 4–5).** `Λ`, `Sym` independent of
`F`; every fibre functor is `P ×^G F`, with group `ad(P)`; two fibre functors become isomorphic
over a finite extension (finite type); a fibre functor exists over a finite extension; description
by a gerbe.
**Lean:** none. Status: *not formalised*. Theorems (Saavedra; Deligne, « Catégories
tannakiennes », 1990, for existence in characteristic `0`).

**12.10 — Motives over a regular base (p. 5, § 8).** `𝓜(S)` through the generic fibre,
`𝓜(S) → 𝓜(η)` fully faithful, `f^*` for regular `S`.
**Lean:** none. Status: *gap* (« à expliciter »).

**12.11 — Betti fibre functor, motivic Galois group (pp. 5–6).** A complex point gives a
pro-reductive `G` over `ℚ`; for different points the groups differ by a twist.
**Lean:** none. Status: *conjecture* (standard conjectures).

**12.12 — No fibre functor over `ℚ` in characteristic `p` (p. 6).** « Contre-exemple de Serre »,
supersingular elliptic curves.
**Lean:** none. Status: *ready*. The algebraic core: the endomorphism algebra of a supersingular
curve is a definite quaternion algebra over `ℚ`, which has no representation on `ℚ²`; for `p = 2`
it is Hamilton's `ℍ[ℚ]`, a division ring in Mathlib, and a ring map `ℍ[ℚ] → M_2(ℚ)` would be an
isomorphism onto a ring with zero divisors.

**12.13 — `ℓ`-adic fibre functors (p. 6).** A fibre functor over `ℚ_ℓ` at every geometric point of
characteristic `≠ ℓ`, hence over a finite extension `K/ℚ` on a subcategory of finite type, and a
reductive `G_K`.
**Lean:** none. Status: *conjecture* (standard conjectures).

**12.14 — Artin motives and `π_1` (pp. 6–8, § 9).** Fibre functors associated to a point;
continuous `ℚ`-representations of `π_1` of finite rank are motives (fully faithful); an
epimorphism `G → π_1(S, ξ)`, factoring through `lim G_α/G_α^0`; boxed `(*)`
`lim G_α/G_α^0 → π_1(S, ξ)`, an isomorphism by Tate (or Hodge).
**Lean:** none. Status: *conjecture* (Tate conjecture; Hodge conjecture in generic
characteristic `0`). Our transcription reads `(*)` as « isomorphisme » before the argument, the
second « épimorphisme », which agrees with the argument that follows.

**12.15 — Étale covers (pp. 8–9).** If `F` comes from a connected étale cover `S'`, `G' → G` is a
monomorphism onto the inverse image of the open subgroup; bijectivity of `(*)` for all `S` is
equivalent to the connectedness of the `G` over algebraically closed fields.
**Lean:** none. Status: *conjecture* (framework of 12.14).

**12.16 — `ρ_ℓ` and `η_ℓ` (pp. 9–11, § 10).** For `F` compatible with `T^ℓ_ξ`,
`ρ_ℓ : π_1 → G(ℚ_ℓ)`, `η_ℓ : G(ℚ_ℓ) → π_1`, boxed `η_ℓ ρ_ℓ = id`; a commutative triangle through
`G_α/G_α^0`.
**Lean:** none. Status: *conjecture* (framework). The box is formal once the data are given.

**12.17 — Tate's conjecture as an algebraic hull (p. 11).** With semisimplicity, the Tate
conjecture is equivalent to `G_α` being the Zariski closure of the image of `ρ_ℓ`; margin: Tate in
the form « ½-invariants are spanned by algebraic classes » plus the standard conjectures gives
semisimplicity.
**Lean:** none. Status: *conjecture* (Tate conjecture, semisimplicity of Galois).

**12.18 — Finite fields (pp. 11–12).** `Frob_{k,F}` is central, defined over `ℚ`, the image of
`Frob_k` by `ρ_ℓ`; Tate for `k` ⟺ `G` is the algebraic hull of `⟨Frob⟩`; so `G` is commutative,
an extension of `Ẑ` by a (pro)torus.
**Lean:** none. Status: *conjecture* (Tate conjecture over finite fields; known for abelian
varieties, Tate, Invent. Math. 2, 1966).

**12.19 — The family of Frobenius (pp. 12–13).** For `s` with finite residue field, `f_s` in the
invariant scheme `I_G(ℚ)` (`T/W` for `G` connected), compatible with `G → π_1` and `ρ_ℓ`.
**Lean:** none. Status: *conjecture* (framework, Tate).

**12.20 — Gradings and cocharacters (p. 14, § 12 a)).** A `⊗`-grading of type `M` of the fibre
functor is a homomorphism `D_K(M) → G`; it comes from a grading of the category iff central.
**Lean:** none. Status: *not formalised*. Tannakian theorem (Saavedra).

**12.21 — Weight and Hodge cocharacters (pp. 14–15).** `y : 𝔾_m → G`; `i_1`, `i_2` with
`i_1(λ) i_2(λ) = y(λ)`; over `ℂ`, `\overline{i_1(λ)} = i_2(λ)`.
**Lean:** none. Status: *suspect*. On `V^{p,q}`, `\overline{i_1(λ)}` acts by `λ̄^p` and `i_2(λ)` by
`λ^p`; the right relation is `\overline{i_1(λ)} = i_2(λ̄)`. Both transcriptions read the page's
form. Within reach (a computation on diagonal tori).

**12.22 — `ε(y(λ)) = λ²` (p. 15, boxed).** The Tate character on the weight cocharacter.
**Lean:** none. Status: *ready*. Formal once `ℚ(-1)` has weight `2`.

**12.23 — Filtrations and unipotent torsors (pp. 15–16, c)).** If `F ≃ Gr F` over `K'` compatibly
with the filtrations, `P` has a canonical subtorsor under the unipotent `H`; `F` is obtained from
the graded `F'` by a torsor under `H(α)`.
**Lean:** none. Status: *gap* (« expliciter la construction de `H(α)` »).

**12.24 — The Mumford–Tate group (pp. 16–18, § 13).** Polarisable Hodge structures form a
semisimple `⊗`-category; the smallest `ℚ`-subgroup `G` of `GL(V_0)` whose complexification
contains `i_1`, `i_2` is reductive; its invariants are the classes of bidegree `(0,0)`; it is the
Galois group of the Hodge structure.
**Lean:** none. Status: *not formalised*. Classical (Mumford 1966; Deligne, LNM 900, 1982).

**12.25 — Hodge conjecture as `G = G_0` (p. 18).** For `V` from a motive, the Mumford–Tate group
`G` lies in the motivic Galois group `G_0`, and the Hodge conjecture is `G = G_0`.
**Lean:** none. Status: *conjecture* (Hodge conjecture).

### II. The plan carried out (pp. 22–94)

**12.26 — Motives over a base (pp. 22–25, points 1–4).** `𝓜^+(X)` abelian `ℚ`-linear with
right exact `⊗`, `D^b`, `f^*` exact, `Rf_*` (proper, or `Y` excellent), projection formula,
transitivity, limits `𝓜^+(lim X_i) ≃ lim 𝓜^+(X_i)`, `T_ℓ` exact faithful compatible with all of
it, Künneth.
**Lean:** none. Status: *conjecture* (existence of an abelian category of mixed motives with the
six operations; triangulated versions exist: Voevodsky, Ayoub, Cisinski–Déglise).

**12.27 — The Tate object and purity (pp. 25–27, point 5).** `ℚ(-1) = R^2 f_*(1)` for `ℙ^1_X`,
`T_ℓ(ℚ(-1)) = ℚ_ℓ(-1)`; `R^{2d} f_*(1_X) ≃ ℤ_S(-d)` for `f` smooth projective with connected
fibres, `R^{2d} f_!` for `f` quasi-projective; `Ri^!(1_X) ≃ ℚ_Y(-d)` for `Y ⊂ X` smooth of
codimension `d`.
**Lean:** none. Status: *conjecture* (framework of 12.26; the `ℓ`-adic statements are theorems:
SGA 4 XVIII, absolute purity by Gabber). The page writes `ℤ_S(-d)` for `ℚ_S(-d)`, and purity needs
the shift `[-2d]`.

**12.28 — Inverting `ℚ(-1)` (pp. 27–28, point 6).** `M ↦ M(-1)` is fully faithful, not an
equivalence; `𝓜(X)` as the pseudo-colimit; every object is `M_n(n)`; `T_ℓ` extends.
**Lean:** none. Status: *conjecture* (the full faithfulness is the cancellation property;
Voevodsky's cancellation theorem in `DM`). The pseudo-colimit construction is formal.

**12.29 — Internal Hom (p. 28, point 7).** `Hom`, `RHom` with the adjunction, compatible with
`T_ℓ`.
**Lean:** none. Status: *conjecture* (framework of 12.26).

**12.30 — Independence of `ℓ` (p. 29, point 8).** `T_ℓ(M)` twisted-constant iff `T_{ℓ'}(M)` is,
with the same ranks.
**Lean:** none. Status: *conjecture* (independence of `ℓ` for motives over a base).

**12.31 — Traces are rational (pp. 29–30, boxed).** For `u ∈ End(M)` over a field,
`Tr T_ℓ(u) = Tr T_{ℓ'}(u) ∈ ℚ`, hence equal characteristic polynomials, because `Tr T_ℓ(u)` is the
image of the contraction `c(u) ∈ Hom(1_X, 1_X)` and `Hom(1_X, 1_X) = ℚ` for `X` connected.
**Lean:** none. Status: *ready*. Formal in a rigid `⊗`-category with `End(1) = ℚ` and a
`⊗`-functor to vector spaces; duals exist in `𝓜(X)`, not in `𝓜^+(X)` (the modern reading). The
second transcription writes `Tr T_ℓ(u')` in the box, a slip.

**12.32 — The weight filtration (pp. 30–33, point 9, 1°).** `𝓜^{+0} ⊂ 𝓜^{+1} ⊂ ⋯` exhaustive,
checked fibrewise or at closed points (by Frobenius), local; `R^j f_!` raises weights by `j`;
generation over an algebraically closed field by subquotients of `R^j f_!(1)`; multiplicative;
`ℚ(-1)` of weight `2`; `M ∈ 𝓜^{+i} ⟺ M(-j) ∈ 𝓜^{+i+2j}`; the extension to `𝓜(X)`; strictness;
thickness.
**Lean:** none. Status: *conjecture* (weight filtration on mixed motives).

**12.33 — The graded pieces (p. 33).** `𝓖_i(X) ≃ 𝓖_{i+2j}(X)` by twisting, « en particulier tous
équivalents à `𝓖_0(X)` »; `𝓖_i^+` a thick full subcategory.
**Lean:** none. Status: *suspect*.
Twisting moves weights by even numbers: `𝓖_i ≃ 𝓖_0` for `i`
even, `𝓖_i ≃ 𝓖_1` for `i` odd. Both transcriptions agree.

**12.34 — The filtration by level `D_i` (pp. 34–35, b)).** The smallest thick filtration above
the weight filtration stable under `⊗ℚ(-1)`; stable under `f^*`; `R^j f_!` raises it by `j`,
`R^j f_*` with « ? »; `M ∈ D_i ⇒ M(-j) ∈ D_i` (« pas `D_{i+j}` !! »); `D_i ⊗ D_j ⊂ D_{i+j}`;
`Ext^i(D_j, D_k) ⊂ D_{j+k}`.
**Lean:** none. Status: *conjecture* (framework of 12.32).

**12.35 — Twisted-constant motives (pp. 35–36, point 10).** `𝓜^+(X)_{spéc}` is abelian, stable
under extensions, of finite length, stable under `⊗` and `Hom`, with `Ext^i = 0` for `i > 0`.
**Lean:** none. Status: *suspect*. `Ext^i = 0` cannot hold for mixed motives (Kummer extensions of
`ℚ(0)` by `ℚ(1)`); ours marks « sont nuls » doubtful, the second reads it plainly.

**12.36 — `ξ` is not a zero divisor (p. 36).** `M^+(X)` has the classes of simple objects as a
`ℤ`-basis, `x ↦ ξx` is induced by an injective map on them, so `ξ` is a non-zero-divisor and
`M(X) = M^+(X)[1/ξ]`; simplicity is preserved by twisting.
**Lean:** none. Status: *ready*. Combinatorics of a free `ℤ`-module with an injective map on its
basis.

**12.37 — The grading of `M^+(X)` (pp. 37–38).** `Σ^+_i · Σ^+_j ⊂ ℤ^{(Σ^+_{i+j})}`, so `M^+(X)` is
graded with `ξ` of degree `1`; `M^{pair} = M_0(X)[ξ]`, `M^{impair}`, the multiplication
`M_1 ⊗ M_1 → M_0`, `u, v ↦ ξ^{-1} uv`.
**Lean:** none. Status: *suspect*. `ℚ(-1)` has weight `2` (p. 31), so `ξ` has degree `2`, and
`M^{pair} = M_0[ξ, ξ^{-1}]`; `ξ^{-1}uv` for `u, v` of degree `1` needs degree `2`. Both
transcriptions read « degré 1 ».

**12.38 — Primitive classes and the filtration `D_i` on the ring (pp. 38–39).** `σ_i(X)`, the
partition `Σ_i = σ_i ∪ ξσ_{i-2} ∪ ⋯`, the table of `D_i(Σ^+) ∩ Σ^+_j`, and
`D_i/D_{i-1} ≃ ℤ^{σ_i + ξσ_{i-2} + ⋯}`.
**Lean:** none. Status: *suspect*. The modern reading recomputes the table with `ξ` of degree `2`.
Combinatorial, within reach.

**12.39 — Determination of the ring (pp. 39–40).** The family `(σ_i)` determines the additive
structure, both filtrations and `ξ ·`; the multiplication needs maps
`σ_i × σ_j → ℤ^{(…)}`; `σ^0`, `σ^1` to be made explicit « plus bas ».
**Lean:** none. Status: *gap* (announced, never done).

**12.40 — Duality and `λ`-operations on the ring (p. 40).** `x ↦ x̌ ξ^i` is an involution of
`σ_i`; « il résultera de la théorie projective » that it is the identity, i.e. `∨` on `M_i` is
`x ↦ ξ^{-i} x`; the `λ^i` through finite groups such as `𝔖_p`.
**Lean:** none. Status: *conjecture* (self-duality up to twist of pure motives, from a
polarisation: standard conjecture of Hodge type).

**12.41 — Coniveau spectral sequence (pp. 41–42, 57, point 11).** For `X` smooth, the coniveau
spectral sequence (`E_1`, the margin insists) comes from motives; the piece `≥ p` of `H^i` has
level `≤ i - 2p`, and should be exactly that part; p. 57 (cancelled): `gr^p H^n` of pure level
`n - 2p`.
**Lean:** none. Status: *conjecture* (generalised Hodge conjecture, coniveau form). Page 41
writes « type dimensionnel `n - p` », where its own bound gives `n - 2p`.

**12.42 — A birational invariant (p. 42, box).** For `U ⊂ X` dense, `H^i(X) → H^i(U)` is an
isomorphism modulo `D_{i-1}`; the component in `D_i/D_{i-1}` is a birational invariant.
**Lean:** none. Status: *conjecture* (framework of 12.32).

**12.43 — The motivic Euler characteristic (pp. 42–43, point 12).** A ring homomorphism
`σ : L(K) → M^+(K)`, `[X] ↦ Σ (-1)^i cl H^i_c(X)`; virtual Betti numbers « demandés par Serre ».
**Lean:** none. Status: *conjecture* (motives assumed); settled in characteristic `0` for Chow
motives (Gillet–Soulé, J. reine angew. Math. 478, 1996; Guillén–Navarro Aznar, Publ. IHÉS 95,
2002).

**12.44 — Questions on `L(K)` (pp. 43, 51).** Is `L_i(K) → D_i(M^+(K))` surjective, bijective
modulo torsion (« rien n'est connu » for `i = 1`)? Is `L_i/L_{i-1} → ℤ^{σ_i(K)}` injective,
surjective (p. 51, cancelled)? The class in `L(K)` of a surface knows its Albanese up to isogeny.
**Lean:** none. Status: *gap* (questions).

**12.45 — The invariants `γ_j(X)` (pp. 44–46).** `γ_n(X) + ξγ_{n-1}(X) + ⋯` from Serre's
`β_k(X)`, `n`-birational; for `X` smooth projective, `γ_j(X)` is the bipure component of `H^j(X)`;
for `X` smooth, `i ≤ n`, `H^i(X) → H^i(U)` is injective mod `D_{i-2}`, bijective mod `D_{i-1}`.
**Lean:** none. Status: *conjecture* (framework of 12.32–12.34).

**12.46 — The objects `\underline{γ}^i(X)` (p. 47).** The largest bipure submotive of
`lim_U H^i(U)`: functorial, zero for non-dominant maps, injective for dominant ones.
**Lean:** none. Status: *conjecture* (framework). The injectivity of `H^i(X) → H^i(X')` for
`X' → X` proper surjective between smooth varieties, used here, is a theorem.

**12.47 — Questions of fidelity (pp. 47–48).** Should every system of maps
`\underline{γ}_i(R) → \underline{γ}_i(R')` come from `R ↪ R'(δ_1, …, δ_N)`? 1) If two curves have
jacobians related by a map with finite kernel, is there a dominant `C' × 𝔸^N ⇢ C`? 2) If
`\underline{γ}_i = 0` for `i > 0` (all cohomology algebraic), is the variety unirational?
**Lean:** none. Status: *suspect*. Both have negative answers, also in characteristic `0`: two
non-isomorphic curves of the same genus `≥ 2` with isogenous jacobians (Riemann–Hurwitz); an
Enriques surface (not simply connected, hence not unirational in characteristic `0`).

**12.48 — Remarque: ruled varieties (p. 49).** Modulo ruled varieties, `gr_n L(K) ≃ ℤ^{σ_n(K)}`?
If `\underline{γ}_n(X) = 0`, is `X` ruled? (Margin: « Non en car. `p > 0` », `E × E`, `E`
supersingular.)
**Lean:** none. Status: *suspect*. Negative in characteristic `0` too (an Enriques surface).

**12.49 — The ranges for `X` smooth (p. 50).** `H^i_c(X)` and `H^i(X)` in the stated pieces of the
weight and level filtrations; the weights of `H^i(X, M)`, `M` pure of weight `ρ`, lie in
`[ρ + i, ρ + inf(2i, 2n)]`.
**Lean:** none. Status: *ready* (the count, with the geometric inputs as hypotheses as in
`Folder12ImmersionLevel.lean`; the inputs are theorems of Deligne).

**12.50 — `M^+(X) → M^+_ℓ(X)` is bijective (p. 52, point 13).** For `X` of finite type over `ℤ`.
**Lean:** none. Status: *conjecture* (Tate conjecture with semisimplicity).

**12.51 — Weight and effectivity by Frobenius (pp. 52–53).** `cl(E) ∈ M_i(X)` iff the Frobenius
eigenvalues at closed points have absolute value `N(x)^{i/2}` (« conjectures de Weil »); for `E`
simple, effective iff the characteristic polynomials of `Frob_x^{-1}` have integer coefficients
(« Conjectures de Tate ! »).
**Lean:** none. Status: *conjecture* (Tate conjecture; the purity of weights is Deligne's theorem,
Weil I, 1974; for effectivity only « ⇒ » is known).

**12.52 — Level by Frobenius (pp. 53–54).** `E ∈ D_i` iff `S_i`: for `i = 0`, `E` of even degree
`2β` with `E(β)` effective, the `ρ(x)/N(x)^β` algebraic integers, hence roots of unity (margin),
`π_1` acting through a finite quotient; for `i ≥ 1` likewise after the largest twist; the level
components « purement combinatoire en termes de Frobenius » (struck).
**Lean:** none. Status: *conjecture* (Tate conjecture). The margin's step, algebraic integers all of
whose conjugates have absolute value `1` are roots of unity, is Kronecker's theorem, in Mathlib.

**12.53 — Tate conjecture and commutation theorems (pp. 55–56, point 14).**
`𝒜^i(X) ⊗ ℚ_ℓ ≃ H^{2i}(X̄, ℚ_ℓ(i))^Π`; `𝒰^i(X)` semisimple (« via Hodge »); `𝒰^i ⊗ ℚ_ℓ` is the
commutant of `Π` and the enveloping algebra of `Π` the commutant of `𝒰^i`; N.B. a), b).
**Lean:** none. Status: *conjecture* (Tate conjecture, semisimplicity; Hodge standard conjecture
for the semisimplicity of `𝒰^i`).

**12.54 — « Le deuxième énoncé + injectivité … entraîne tout » (p. 55).** **Lean:** none.
Status: *ready*. The double centraliser theorem for a semisimple subalgebra of `End(V)`.

**12.55 — Passage to `𝔤_ℓ`, and a question (p. 56).** Invariants under the Lie algebra of the
`ℓ`-adic image are `𝒜^i(X̄) ⊗ ℚ_ℓ`; how to characterise the image of `𝔤_ℓ` in `End(H^i)`?
« Cela doit être une sous-algèbre de Lie réductive ».
**Lean:** none. Status: *conjecture* (Tate conjecture; reductivity is known for abelian varieties
over number fields, Faltings 1983).

**12.56 — The Lie motive (p. 58).** The image of `𝔤_ℓ` in `M̌_ℓ ⊗ M_ℓ` comes from a motive
`𝔤_M` independent of `ℓ`; the « pro-motif fondamental ».
**Lean:** none. Status: *conjecture* (motivic Galois group; Mumford–Tate-type conjecture).

**12.57 — Its algebraic part (p. 58).** Over a finite field it is all of it (`ℤ(0)`); in every
other case « je pense qu'il est nul ».
**Lean:** none. Status: *suspect*. Too strong: the weight cocharacter is central and its Lie
algebra (the homotheties) is algebraic.

**12.58 — Absolute cohomology: requirements (pp. 59–62, point 15).** `RΓ_X : D^b(𝓜^+(X)) → D^b(Ab)`
commuting with limits, transitivity `RΓ_X = RΓ_Y Rf_*` and Leray; `H^i = 0` for `i < 0`,
`H^0 = Hom(ℚ_X(0), M)`; `Ext^i(X; M, N) = H^i(X, RHom(M, N))`, `Ext^1` classifying extensions
(hoped), doubts on effaceability; two spectral sequences.
**Lean:** none. Status: *conjecture* (motivic cohomology formalism, Beilinson).

**12.59 — Comparison with `ℓ`-adic cohomology (pp. 62–63, 4°).** `H^i(X, M) ⊗ ℚ_ℓ ≃
H^i(X, T_ℓ M)`, and for `Ext`, for `X` of finite type over `ℤ`, with `H^*(X, M)` finite-dimensional;
over an algebraically closed field `H^i(k, M) = 0` for `i > 0`.
**Lean:** none. Status: *conjecture* (Tate–Beilinson conjectures on motivic cohomology over finite
fields; Beilinson's conjectures in general).

**12.60 — Tate's theorem reformulated (pp. 63–64, boxed).**
`a^i(X) ⊗ ℚ ≃ Im[H^{2i}(X, ℚ(i)) → H^{2i}(X, ℚ_ℓ(i))]`; off degree `2i` the image is `0` by
weights.
**Lean:** none. Status: *conjecture* (Tate conjecture).

**12.61 — The table over `F̄_p` (pp. 64, 70).** `H^i(X, ℚ(j)) = 0` except for `i = 2j`
(`a^j(X) ⊗ ℚ`, canonically) and `i = 2j + 1` (`a^j(X) ⊗ ℚ`, not canonically).
**Lean:** none. Status: *suspect*. With the vanishing of p. 63 over an algebraically closed field,
Leray gives `H^{2j+1}(X, ℚ(j)) = 0`; the table is the limit over finite fields of p. 70, not the
cohomology over `F̄_p`. The modern reading leaves the conflict open.

**12.62 — Absolute duality (pp. 66–68).** For `X` regular of dimension `n` of finite type over `ℤ`,
dualising complex `ℚ(n)[2n+1]`; `H^i(X, M)` dual to `Ext_c^{2n+1-i}(X; M, ℚ(n))`, and
`H^i_c` dual to `Ext^{2n+1-i}`; reduction to `Spec ℤ`, and to `Spec F_p` in the geometric case.
**Lean:** none. Status: *conjecture* (motivic Artin–Verdier duality; the étale version is a
theorem).

**12.63 — The check over `F_p` (p. 68).** `H^i(Ẑ, V)` and `H^{1-i}(Ẑ, V^*)` are dual, as the
invariants and coinvariants of one endomorphism (`H^1(F_p, ℚ(0)) ≃ ℚ`).
**Lean:** none. Status: *ready*.
Linear algebra: `ker(F - 1)` on `V` is dual to `coker(F^* - 1)`
on `V^*`.

**12.64 — Hochschild–Serre over a finite field (p. 70).** For `X` projective smooth geometrically
connected over `F_q`, `H^i(X, ℚ_ℓ(j)) = 0` except `i = 2j, 2j+1`, both `a^j(X) ⊗ ℚ_ℓ` by Tate (and
semisimplicity for `2j+1`); passage to the limit.
**Lean:** none. Status: *conjecture* (Tate conjecture, semisimplicity; the vanishing is Deligne's
theorem).

**12.65 — The weight count over `F_p` (p. 72).** For `M` pure of weight `ρ` on `S` smooth of
finite type over `F_p`: `H^i(S, M_ℓ) = 0` unless `-2i ≤ ρ ≤ -i + 1` (`i ≥ 2`), `-2 ≤ ρ ≤ 1`
(`i = 1`), `ρ = 0` (`i = 0`).
**Lean:** none. Status: *suspect*. For `i = 1` the two intervals the page writes,
`[2 - 2i, 1 - i]` and `[-2i, -i]`, give `[-2, 0]`, not `[-2, 1]`. Both transcriptions read `1`. A
count over `ℤ`, ready to refute and correct in Lean as in `Folder12ImmersionLevel.lean`.

**12.66 — Rational points of abelian varieties (pp. 73–74, point 16).**
`A(S) ⊗ ℚ ≃ H^1(S, T_{mot}(A))`, `H^0 = 0` by weights; the Kummer sequence; boxed:
`H^1(S, A)(ℓ)` finite for `ℓ` prime to `S` (true for `S = Spec F_q`, Lang).
**Lean:** none. Status: *conjecture* (finiteness of the `ℓ`-part of the Tate–Šafarevič group). The
page gives `T_{mot}(A)` weight `1`; `R^1 f_* ℚ(1)` has weight `-1`.

**12.67 — Over `F_p`: the diagram (D) (pp. 75–78).** The conjecture becomes `H^1(S̄, Ā)(ℓ)^π`
finite (boxed), and roughly, through jacobians, `H^2(S, 𝔾_m) → H^2(X, 𝔾_m)` surjective modulo
finite groups (« ?? »).
**Lean:** none. Status: *conjecture* (same; the Brauer form is of Artin–Tate type). The modern
reading: the last vertical arrow of (D) is surjective with finite kernel, not bijective.

**12.68 — `H^2(S, T_ℓ(A)) ≠ 0` (p. 77).** `H^i(S, A)(ℓ)` finite for `i ≥ 3`; for `S` a proper
curve and `A = J × S`, `H^2(S, T_ℓ(A)) ≃ End(J) ⊗ ℚ_ℓ ≠ 0`.
**Lean:** none. Status: *not formalised* (étale cohomology). Contradicts p. 81 (12.70).

**12.69 — Birch–Swinnerton-Dyer (p. 79).** The conjecture means
`rank_{ℚ_ℓ} H^1(S̄, V_ℓ(Ā))^π = rank_ℤ A(K)`, « essentiellement équivalente » to BSD.
**Lean:** none. Status: *conjecture* (Birch–Swinnerton-Dyer; function-field case: Tate's
Bourbaki talk 306, 1966).

**12.70 — A curve over a finite field (p. 81).** For `A` over `C/F_q`: `H^i(C, A) = 0` for
`i ≥ 2`, `H^1(C, A) = 0` « sans doute »; `H^1(U, A) = H^1(K_x, A)` dual to `H^0(K_x, A^*)`, finite.
**Lean:** none. Status: *suspect*. `H^2(C, A) ≠ 0` in general (p. 77); `H^1(C, A)` is expected
finite, not zero; `H^1(K_x, A)` is finite in its prime-to-`p` part only.

**12.71 — Calculations on `ℚ_ℓ(1)` (p. 83).** `H^i(X, ℚ_ℓ(1))` for `i ≤ 3` in terms of units,
`Pic` and `T_ℓ` of the Brauer group; is it `0` for `i ≥ 4`?
**Lean:** none. Status: *not formalised* (Kummer theory in étale cohomology).

**12.72 — Artin's conjecture (p. 83).** The Brauer group of `X` proper over `ℤ` is finite (true
for a projective smooth curve over `F_p`, false after removing points).
**Lean:** none. Status: *conjecture* (Artin's conjecture on the finiteness of the Brauer group;
open in general).

**12.73 — Positive forms: the axioms (pp. 85–87, point 17).** For `M` semisimple pure of weight
`ρ` over `k` algebraically closed: `𝓛^s(M)`, a closed convex cone `𝓛^+(M)` of « pseudo-amples »
forms, axioms (i)–(viii).
**Lean:** none. Status: *conjecture* (polarisation of pure motives; standard conjecture of Hodge
type). The axioms hold for polarisations of Hodge structures.

**12.74 — Positive forms: consequences (pp. 87–88).** `𝓛^s(M) ≃ 𝓛^s(M(n))` respects the cones; for
`ρ = 0` an ample form is definite positive on `Γ_k M`; reduction to isotypic pieces `I ⊗_A V`.
**Lean:** none. Status: *ready*. Formal from the axioms; the modern reading uses (iv) and (vii),
not (vi), and needs the `M_α` self-dual up to twist for orthogonality.

**12.75 — `L`-functions: the algebraic dictionary (pp. 89–90, point 18).** `L : R(ℕ, k) →
1 + t k[[t]]`, `(V, f) ↦ 1/det(1 - tf)`, a `λ`-ring map after `φ(t) ↦ 1/φ(-t)`; « lorsque `k` est
corps, l'hom. précédent est injectif »; `Λ = L'/L = Σ Tr(f^n) t^{n-1}`, invertible by `exp ∫` in
characteristic `0`, « alors injectif ».
**Lean:** none. Status: *suspect*.
Nilpotent `f` gives `L = 1`, so the class of `(k, 0) ≠ 0` is in
the kernel; injective on the classes with `f` invertible, the only case used. Both transcriptions
agree. Ready to refute in Lean (polynomials and power series only).

**12.76 — Lefschetz–Weil–Grothendieck (pp. 91–92).** `L(X, F)` is equivalent to
`χ(F) ∈ R(ℕ, ℚ_ℓ)`; under Weil it decomposes into the `h^i(F)` of weight `i`; for `X` complete
smooth and `F` pure of weight `ρ`, `h^i(F) = (-1)^ρ cl H^{i-ρ}(X̄, F̄)`.
**Lean:** none. Status: *not formalised*. The trace formula (SGA 4½, « Rapport ») and Weil I are
theorems. The sign `(-1)^ρ` is the modern reading's.

**12.77 — Birational content of `L` (pp. 92–93).** `L(X, F)` modulo functions of weight
`≤ 2n - 2 + ρ` is a birational invariant, equivalent to `cl H^{2n}_c - cl H^{2n-1}_c`; for
`F = ℚ_ℓ`, the coarse birational `ζ` amounts, modulo Tate, to `π_0(X̄)` as a Frobenius-set and the
Albanese.
**Lean:** none. Status: *conjecture* (Tate conjecture for the last part). The page's weights of
`H^{2n}_c`, `H^{2n-1}_c` must be shifted by `ρ`.

**12.78 — A programme (p. 94).** For `f : X → Y` smooth proper and `F` twisted-constant, does
`L(X, F)` modulo the `L(f^{-1}(Y'), F)` recover the fundamental birational invariants of the generic
fibre?
**Lean:** none. Status: *gap* (programme).

### III. Weights and levels; abstract constructions (pp. 95–166)

**12.79 — A counterexample (p. 100).** Two crossing lines `T ⊂ ℙ²`, `T' = {a, b}`: is
`H^1_c(X) → H^1_c(Ỹ)` injective (« inj ? »)?
**Lean:** none. Status: *not formalised*. The modern reading computes: no (the weight-`0` class
dies on the normalisation).

**12.80 — Tables for `H^1`, `H^2` (p. 103).** Weights and levels in the proper and smooth cases;
semisimplicity of the pure pieces; `H^2_!` mixing weights « dans le mauvais sens ».
**Lean:** none. Status: *not formalised* (theorems of Deligne, Hodge III and Weil II).

**12.81 — Proposition 1 (p. 104).** `X` smooth quasi-projective of dimension `n`: `H^i_c(X)` has
weights in `[0, i]`, the weight-`i` part the image in `H^i(X')`; for `i ≥ n` level `≤ 2n - i`,
weights `≥ 2(i - n)`, the piece of weight `2(i - n) + k` of level `≤ k`.
**Lean:** none. Status: *not formalised*. A theorem (Deligne, Hodge III, 1974; Weil II, 1980).
The count is within reach as in `Folder12ImmersionLevel.lean`.

**12.82 — Corollaire 1 (p. 105).** By duality `H^i(X)` has weights in `[i, 2n]`, the levels as
listed.
**Lean:** none. Status: *not formalised* (as 12.81).

**12.83 — Non-proper, non-separated, singular (pp. 105–107, A) (2)–(4)).** For `X` arbitrary,
`H^i(X)` effective of weight `≤ 2 inf(i, n)` and level `≤ inf(i, n)`; `H^i_c` of weight `≤ i`.
**Lean:** none. Status: *not formalised* (theorem: Deligne, Hodge III, 8.2.4 over `ℂ`; Weil II).
The margin asks whether the level is `≤ 2n - i` in the non-separated case.

**12.84 — B) Twisted coefficients (pp. 106–107).** For `F = R^j f_* ℚ_ℓ`, `f` smooth projective:
degeneration by Deligne, `H^i(X, F)` a piece of `H^{i+j}(Y)`, weights in `[i + j, 2n + 2j]`.
**Lean:** none. Status: *not formalised* (Deligne, Publ. IHÉS 35, 1968). Three margin questions;
the weights are `≥ j` since `≥ i + j`.

**12.85 — C) Effective coefficients of weight and level `j` (p. 108).** `H^i(X, F)` of weight
`≤ inf(2i, 2n)`, level `≤ inf(i, n)`.
**Lean:** none. Status: *suspect*.
The bounds lack `j` (already `H^0(X, F)` has weight `j`); the
modern reading supplies `+ 2j`, `+ j`.

**12.86 — Lemme 2.2 (p. 110).** « Spécial de poids `i` » is stable under sums, tensor products
(weights add), pull-backs, `F ↦ F̌(-i)`; `ℚ_ℓ(-i)` is special of weight `2i`.
**Lean:** none. Status: *not formalised*. d) needs the relative hard Lefschetz theorem (Deligne,
Weil II).

**12.87 — Corollaire 2.3 (p. 110).** `F` special of weight `i`, `n ≥ i`: `F̌(-n)` special of
weight `2n - i`.
**Lean:** none. Status: *not formalised*.

**12.88 — Proposition 3.3 (p. 111).** « Effectivement admissible à poids dans `P` »: stable under
constructible subsheaves, quotients, sums, extensions, tensor (`P + P'`), base change; d) duality
`F̌(-n)` with weights in `2n - P`.
**Lean:** none. Status: *not formalised*. Both transcriptions write `2n - P = {n - i}`; the
reading takes `{2n - i}` and the twist `(-n)`.

**12.89 — Proposition 4.2 (p. 112).** The same with levels `≤ ν`; d) for `n = ν + k + h`.
**Lean:** none. Status: *not formalised*. The twist in d) is overwritten; read `(-n)`.

**12.90 — Théorème 5.1 (pp. 112–113).** `f` separated of finite presentation, fibres of
dimension `≤ n`, `F` strictly special of weight `j`: `R^i f_! F` effectively admissible, weights
`≤ i + j`, levels `≤ inf(i + j, 2n - i + j)`; for `i ≥ n` weights in `[2(i - n), i + j]`, the
weight `2(i - n) + k` of level `≤ k`.
**Lean:** none. Status: *not formalised*. A theorem today (Deligne, Weil II, and the
decomposition theorem of 1968, which gives a direct summand where the page has « quotient d'un
sous-faisceau »).

**12.91 — Corollaire 5.2 (p. 113).** Under the « semi-simplicité » part of Tate's conjectures, the
same for `F` effectively admissible of weight `≤ j`.
**Lean:** none. Status: *conjecture* (semisimplicity of Frobenius, Tate).

**12.92 — Corollaire 5.3 (p. 113).** Without Tate: `R^i f_!` of an effectively admissible sheaf is
effectively admissible.
**Lean:** none. Status: *not formalised*.

**12.93 — Corollaire 5.4 (p. 114).** Over a field, `X` smooth: `R^i f_* F` effectively admissible,
weights in `[i + j, 2n + 2j]`, levels `2n - i + j, …, 0` (`i ≤ n`: weights `i + j, …, 2(i + j)`).
**Lean:** none. Status: *not formalised*.

**12.94 — The immersion: bounds on `E_2` (p. 115).** For `f = h ∘ g`, `g` an open immersion with
normal-crossings complement, `h` proper: `E_2^{p0}` of weight `≤ p`, level
`≤ inf(p, 2n - 2 - p)`; `E_2^{pq}` of weight `≤ p + 2q`, level `≤ inf(p, 2n - 2q - p)`;
margin `p + 2q ≤ 2n`.
**Lean:** `Grothendieck.Folder12.PageBounds` (the bounds as hypotheses). Status: *not formalised*.
The geometry (purity, the spectral sequence, the factorisation by resolution) is not in Lean; the
structure records the page's bounds as assumptions.

**12.95 — The summary line (p. 115).** « niveau `≤ Inf(i, 2n - 2 - i)` » for `R^i f_*`.
**Lean:** `Grothendieck.Folder12.not_summary_bound`, `level_zero_general`. Status: *refuted*. For
`n = 2`, `E_2^{1,1}` satisfies the page's bounds with level `1`, where the line gives `0`. Page 119
has `n - 1`, not `n - 2`.

**12.96 — The tables by rows (p. 117).** Weights and levels of `E_2^{i-q, q}` for `i ≤ n - 1` and
`i ≥ n`.
**Lean:** `Grothendieck.Folder12.exists_weight_eq`, `exists_level_eq`, `weight_eq_two_mul`,
`level_add_one_eq`. Status: *partial*. The maxima are attained; the lower bounds of the weights and
the pairing of weights with levels column by column (overwritten on the page) are not formalised.

**12.97 — The box (p. 119).** Constituents of `R^i f_* ℚ_ℓ` have weight `≤ 2 inf(i, n)` and level
`≤ inf(i, n - 1)`.
**Lean:** `Grothendieck.Folder12.weight_le`, `level_le_sharp`, `level_le`, `boxed`. Status:
*partial*. The count is proved from the bounds of p. 115; the geometric inputs and the passage
from `E_2` to the abutment (a constituent comes from some `E_2^{p,q}`, not on the sheets) are
hypotheses. The bound itself is a theorem over `ℂ` (the modern reading's proof by Durfee's weight
spectral sequence and Hodge III 8.2.4).

**12.98 — Extensions with « ? » (p. 119).** For `F` special of weight `j`, « poids
`≤ 2 Inf(i, n) + j ?` », level `+ j`; the relative case, « peut-on le remplacer par `n - 1` … ? ».
**Lean:** none. Status: *gap* (questions).

**12.99 — Point 2) (p. 121).** For `F = R^d φ_* ℚ_ℓ` from a square over `X → Y`, `R^i f_* F` is a
piece of `R^{i+j}(fφ)_* ℚ_ℓ` « par Deligne »; bounds on weight and level.
**Lean:** none. Status: *not formalised*.

**12.100 — Admissible sheaves of type `≤ d`; Lemme 1 (p. 124).** Locally a finite filtration with
pieces sums of `R^n g_* ℚ_ℓ`, `g` projective smooth with fibres of dimension `≤ d`; Lemme 1: a thick
abelian subcategory.
**Lean:** none. Status: *suspect*. With the page's definition (direct sums, not subquotients) the
Lemme fails; the modern reading adds subquotients and strata.

**12.101 — Lemme 2 (p. 124).** Stable under inverse images, « trivial ».
**Lean:** none. Status: *not formalised*.

**12.102 — Lemme 3 (pp. 126–132).** `f` of relative dimension `≤ d'`, `F` of type `≤ d`:
`R^i f_! F` of type `≤ d + d'`, by induction, Artin's good neighbourhoods and resolution.
**Lean:** none. Status: *not formalised* (`ℓ`-adic; resolution).

**12.103 — Proposition 1 (pp. 132–136).** `i : U → X` open, `X` excellent of dimension `≤ d`, `F`
`d'`-admissible: `R^n i_* F` is `(d + d' - 1)`-admissible. The proof reduces to `R^n j_* ℚ_ℓ`,
« qui reste à traiter…!! ».
**Lean:** none. Status: *suspect*. With `- 1` it fails for `F = ℚ_ℓ` (a point where `d` components
of the boundary meet carries `ℚ_ℓ(-d)`); `d + d'` is what the proof can give, and the proof is
incomplete. The second transcription labels it « Proposition 4 »; both read `d + d' - 1`.

**12.104 — Smooth isomotifs and smooth motives (pp. 139–140).** Definitions; motives over `S` →
motives over `K` fully faithful, `Hom` finitely generated, abelian; the functor to smooth isomotifs
exact, essentially surjective, with kernel the finite groups unramified over each `S[1/ℓ]`; `⊗`,
`Hom`; `R^i f_*(ℤ_X)`.
**Lean:** none. Status: *conjecture* (motives assumed; the independence of `ℓ` for
non-ramification is conjectural in general).

**12.105 — Group schemes and good reduction (pp. 140–141).** The functor `𝔓(A)` from proper smooth
commutative group schemes to smooth motives is fully faithful; its essential image asks whether
`T_ℓ(A)` unramified for all `ℓ` forces good reduction: yes in dimension `1` and in characteristic
`0`, perhaps not for `S` regular local of dimension `2` of mixed characteristic; « Pb » on
pull-backs of smooth motives.
**Lean:** none. Status: *gap*. Dimension `1`: the Néron–Ogg–Šafarevič criterion (Serre–Tate,
Ann. of Math. 88, 1968).

**12.106 — The pseudo-abelian envelope (pp. 143–145).** `𝓜^#` of pairs `(X, π)`, `π² = π`;
`X ↦ (X, id)` fully faithful; for `𝓒` with images of projectors,
`Fonc_add(𝓜^#, 𝓒) ≃ Fonc_add(𝒱, 𝓒)`, quasi-inverse `ψ(H)(X, π) = Im H(π)`.
**Lean:** none. Status: *ready*.
Mathlib has `CategoryTheory.Idempotents.Karoubi`, `toKaroubi`
fully faithful, and the extension of functors to idempotent complete targets.

**12.107 — Semisimplicity (pp. 145–147).** If the `Fl(X, X)` are finite-dimensional semisimple,
`𝓜` is abelian semisimple: (i) chain conditions; (ii) every morphism is `A ⊕ B → B ⊕ C`,
`(a, b) ↦ (b, 0)`; p. 146: for `u` in a semisimple ring there is `v` with `vu = π`, `uv = ϖ`
idempotents.
**Lean:** none. Status: *ready*. This is Jannsen's lemma (Invent. Math. 107, 1992). The page states
(ii) for monomorphisms with a formula that is not a monomorphism; it is the normal form of any
morphism.

**12.108 — Tensor structures (p. 148).** Biadditive functors extend to the envelopes; a symmetric
associative unital `⊠` gives `⊗`; in characteristic `0`, `⊗^n`, `∧^n`, `S^n` as images of
idempotents of `ℚ[𝔖_n]`.
**Lean:** none. Status: *ready*.

**12.109 — Faithfulness (p. 149).** For `T` exact: faithful ⟺ `T(M) = 0 ⇒ M = 0` ⟺ conservative
⟺ injective on the `End(M)`.
**Lean:** none. Status: *ready* (on a semisimple abelian category).

**12.110 — The example of varieties (pp. 149–151).** Correspondences of degree `0` modulo
`ℓ`-adic homological equivalence; if hom = num and the Hodge inequality hold, the `End` are
Castelnuovo–Weil algebras, `𝓜` is semisimple; `T_ℓ` exact, faithful, conservative; Hodge, De Rham,
Betti functors; Künneth makes `T_ℓ` a `⊗`-functor.
**Lean:** none. Status: *conjecture* (standard conjectures D and of Hodge type; the
`⊗`-compatibility needs the commutativity constraint modified by Koszul signs, i.e. the Künneth
conjecture C). Semisimplicity holds for numerical motives without conjecture (Jannsen).

**12.111 — Grading and the Tate object (pp. 151–153).** Central projectors `π_i` give
`𝓜 = ∏ 𝓜^i`, a graded `λ`-ring; `Λ(-1)` of degree `p` with `M ↦ M(-1)` fully faithful; `𝓜̃` the
pseudo-colimit, periodic of period `p`.
**Lean:** none. Status: *ready* (abstract). In geometry the `π_i` are the Künneth projectors
(standard conjecture C).

**12.112 — Level, third version (p. 154).** Level `≤ i - kp` is a thick subcategory;
`𝓜^i ≃ 𝓟^i × 𝓟^{i-p}(-1) × 𝓟^{i-2p}(-2) × ⋯`, `𝓟^j` the primitive motives; the products through
the projections.
**Lean:** none. Status: *ready*. The page writes `K_{i,k}` for `K_{i+j,k}`.

**12.113 — Duals and bilinear forms (pp. 155–156).** `M^* = Hom(M, Λ(-i))` of degree `i`;
`Hom(M, N(-i)) ≃ M^* ⊗ N`; `M̌ = Hom(M, Λ(0))`; `B(M, N) ≃ Hom(M, N^*) ≃ Hom(N, M^*)`;
`M → N^*` mono ⟺ `N → M^*` epi, the same for `M = N` (« ? » on the page).
**Lean:** none. Status: *ready*. The « ? » is answered yes (lengths).

**12.114 — Involutions (p. 157).** `u' = α̃^{-1} ∘ ^t u ∘ β̃`; `(u ± v)' = u' ± v'`,
`(uv)' = v'u'`, `1' = 1`, `u'' = u` for forms of the same type; `End(M)` an involutive
`ℚ`-algebra; changing forms, `u'' = A^{-1} u' B`.
**Lean:** none. Status: *ready* (linear algebra; Mathlib has adjoint pairs of bilinear forms).

**12.115 — Axioms on the fundamental forms (p. 160).** Sets `Φ_X` of forms `φ_i` on
`\underline{h}^i(X)`: (i) sums, (ii) tensor products, (iii₀) positive on `h^0`, (iii)
`Tr(s_u^{(i)} u^{(i)}) ≥ 0` with equality only if `u^{(i)} = 0`.
**Lean:** none. Status: *conjecture* (Weil's positivity, from the standard conjecture of Hodge
type; a theorem in characteristic `0`). The page writes `u^{(i)} : h^i(Y) → h^i(Y)` for
`h^i(Y) → h^i(X)`.

**12.116 — Riemann algebras and the sign (p. 158).** The `End(h^i(X))` are algebras with positive
involution, hence semisimple; `φ_i ↦ ε_i φ_i` keeps (i), (iii); (iii₀) and (ii) force
`ε_i = ε^i`; the sign is fixed by the polarisations of abelian varieties.
**Lean:** none. Status: *ready*. A finite-dimensional algebra with an involution such that
`Tr(u'u) > 0` for `u ≠ 0` is semisimple: within reach.

**12.117 — (iii bis) and equivalent forms (p. 162).** (iii) ⟺ the form induced by `φ_{2i}` on
`Hom(Λ(-i), h^{2i}(X))` is definite positive (given (ii), (iii₀), duality); for `φ, ψ ∈ Φ_X` with
`ψ̃ = φ̃ A`, `Tr(u u' A) ≥ 0`, so `A` is in the positive cone: the same Riemannian structure.
**Lean:** none. Status: *ready*. The page writes `φ_i` for `φ_{2i}`.

**12.118 — Forms on an effective motive (p. 164).** For `M` embedded by `λ`, `μ` in `h^i(X)`,
`h^i(Y)`, the induced forms are definite and equivalent:
`Tr (μuλ')'(μuλ') = Tr u'u`; hence a class `Ψ_M`.
**Lean:** none. Status: *ready* (linear algebra).

**12.119 — Twists and non-effective motives (p. 166).** `B(M(-1), M(-1)) ≃ B(M, M)`; that
`Ψ_{M(-1)}` corresponds to `Ψ_M` « doit pouvoir se faire », reduced by (ii) to
`1 ∈ Ψ_{Λ(-1)}`; hence positive forms on all motives. The folder ends here.
**Lean:** none. Status: *gap* (the verification is announced, not written).

## 4. Status table

| No. | Page | Label | Assumes | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 12.1 | 1 | § 2–3 | | — | conjecture | Standard conjectures; Jannsen for numerical motives. |
| 12.2 | 1 | § 4 | | — | reading to check | Variance; exponent `°`. |
| 12.3 | 1 | § 4 | | — | conjecture | Standard conjectures. |
| 12.4 | 1 | § 5 | | — | conjecture | Universal property of pure motives. |
| 12.5 | 2 | § 6 | | — | suspect | Twist `(i-n)/2`, not `(n-i)/2`. |
| 12.6 | 2 | § 6 | Lefschetz | — | conjecture | Lefschetz standard conjecture. |
| 12.7 | 2–3 | § 6 | resolution, standard conj. | — | conjecture | Generalised Hodge conjecture (coniveau). |
| 12.8 | 3–4 | § 7 | | — | not formalised | Saavedra; Deligne–Milne. |
| 12.9 | 4–5 | § 7, Cor. | | — | not formalised | Deligne 1990. |
| 12.10 | 5 | § 8 | | — | gap | « à expliciter ». |
| 12.11 | 5–6 | § 8 | | — | conjecture | Standard conjectures. |
| 12.12 | 6 | § 8 | | — | ready | Quaternion algebra, no rep. on `ℚ²`. |
| 12.13 | 6 | § 8 | | — | conjecture | Standard conjectures. |
| 12.14 | 6–8 | § 9, `(*)` | Tate, Hodge | — | conjecture | `(*)` epi, iso under Tate. |
| 12.15 | 8–9 | § 9, NB | | — | conjecture | |
| 12.16 | 9–11 | § 10 | | — | conjecture | Box formal given the data. |
| 12.17 | 11 | § 10 | | — | conjecture | Tate conjecture. |
| 12.18 | 11–12 | § 10 | | — | conjecture | Tate over finite fields. |
| 12.19 | 12–13 | § 10 | | — | conjecture | |
| 12.20 | 14 | § 12 a) | | — | not formalised | Tannakian theorem. |
| 12.21 | 14–15 | § 12 | | — | suspect | `\overline{i_1(λ)} = i_2(λ̄)`. |
| 12.22 | 15 | § 12 b), box | | — | ready | |
| 12.23 | 15–16 | § 12 c) | | — | gap | `H(α)` not explicit. |
| 12.24 | 16–18 | § 13 | | — | not formalised | Mumford; Deligne. |
| 12.25 | 18 | § 13 | | — | conjecture | Hodge conjecture. |
| 12.26 | 22–25 | 1)–4) | | — | conjecture | Mixed motives. |
| 12.27 | 25–27 | 5) | | — | conjecture | `ℤ_S` for `ℚ_S`; purity shift. |
| 12.28 | 27–28 | 6) | | — | conjecture | Cancellation. |
| 12.29 | 28 | 7) | | — | conjecture | |
| 12.30 | 29 | 8) | | — | conjecture | Independence of `ℓ`. |
| 12.31 | 29–30 | 8), boxes | `End(1) = ℚ` | — | ready | Formal trace argument. |
| 12.32 | 30–33 | 9) 1° | | — | conjecture | Weight filtration. |
| 12.33 | 33 | 9) | | — | suspect | Only even `i`. |
| 12.34 | 34–35 | 9) b) | | — | conjecture | |
| 12.35 | 35–36 | 10) | | — | suspect | `Ext^i = 0` fails (Kummer). |
| 12.36 | 36 | 10) | | — | ready | |
| 12.37 | 37–38 | 10) | | — | suspect | `ξ` of degree `2`. |
| 12.38 | 38–39 | 10) | | — | suspect | Table recomputed. |
| 12.39 | 39–40 | 10), N.B. | | — | gap | Announced. |
| 12.40 | 40 | 10) | | — | conjecture | Hodge standard conjecture. |
| 12.41 | 41–42, 57 | 11) | `X` smooth | — | conjecture | Generalised Hodge conjecture; `n - p` for `n - 2p`. |
| 12.42 | 42 | 11), box | | — | conjecture | |
| 12.43 | 42–43 | 12) | | — | conjecture | Settled in char. 0 (Gillet–Soulé; Guillén–Navarro Aznar). |
| 12.44 | 43, 51 | 12), questions | | — | gap | |
| 12.45 | 44–46 | 12) | | — | conjecture | |
| 12.46 | 47 | 12) | | — | conjecture | |
| 12.47 | 47–48 | Question, Ex. | | — | suspect | Negative answers. |
| 12.48 | 49 | Remarque | | — | suspect | Enriques surface. |
| 12.49 | 50 | | `X` smooth | — | ready | A count. |
| 12.50 | 52 | 13) | | — | conjecture | Tate conjecture. |
| 12.51 | 52–53 | 13) | | — | conjecture | Weil (Deligne); Tate. |
| 12.52 | 53–54 | 13), box | | — | conjecture | Kronecker step in Mathlib. |
| 12.53 | 55–56 | 14) | | — | conjecture | Tate conjecture. |
| 12.54 | 55 | 14) | | — | ready | Double centraliser. |
| 12.55 | 56 | 14), Question | | — | conjecture | Tate; Faltings for abelian varieties. |
| 12.56 | 58 | | | — | conjecture | Motivic Lie algebra. |
| 12.57 | 58 | | | — | suspect | Weight cocharacter. |
| 12.58 | 59–62 | 15) | | — | conjecture | Motivic cohomology. |
| 12.59 | 62–63 | 15) 4° | | — | conjecture | Tate–Beilinson. |
| 12.60 | 63–64 | box | | — | conjecture | Tate conjecture. |
| 12.61 | 64, 70 | table | | — | suspect | Conflicts with p. 63. |
| 12.62 | 66–68 | dualité absolue | | — | conjecture | Motivic Artin–Verdier. |
| 12.63 | 68 | | | — | ready | Linear algebra. |
| 12.64 | 70 | | | — | conjecture | Tate; Deligne for vanishing. |
| 12.65 | 72 | | | — | suspect | `i = 1`: `ρ ≤ 0`, not `≤ 1`. |
| 12.66 | 73–74 | 16), box | | — | conjecture | Finiteness of Ш(ℓ). |
| 12.67 | 75–78 | (D), box | | — | conjecture | Brauer form. |
| 12.68 | 77 | NB | | — | not formalised | `H^2 ≠ 0`. |
| 12.69 | 79 | | | — | conjecture | Birch–Swinnerton-Dyer. |
| 12.70 | 81 | | | — | suspect | Contradicts p. 77. |
| 12.71 | 83 | | | — | not formalised | Kummer theory. |
| 12.72 | 83 | | | — | conjecture | Artin's conjecture (Brauer). |
| 12.73 | 85–87 | 17), axioms | | — | conjecture | Hodge standard conjecture. |
| 12.74 | 87–88 | 17) | axioms | — | ready | Formal. |
| 12.75 | 89–90 | 18) | | — | suspect | Nilpotent `f`: `L = 1`. |
| 12.76 | 91–92 | 18) | Weil | — | not formalised | Trace formula. |
| 12.77 | 92–93 | 18) | | — | conjecture | Tate. |
| 12.78 | 94 | 18) | | — | gap | Programme. |
| 12.79 | 100 | « inj ? » | | — | not formalised | Answer no. |
| 12.80 | 103 | | | — | not formalised | Deligne. |
| 12.81 | 104 | Proposition 1 | resolution, Weil | — | not formalised | Hodge III, Weil II. |
| 12.82 | 105 | Corollaire 1 | | — | not formalised | |
| 12.83 | 105–107 | A) (2)–(4) | | — | not formalised | Hodge III 8.2.4. |
| 12.84 | 106–107 | B) | | — | not formalised | Deligne 1968. |
| 12.85 | 108 | C) | | — | suspect | Bounds lack `j`. |
| 12.86 | 110 | Lemme 2.2 | | — | not formalised | Relative hard Lefschetz. |
| 12.87 | 110 | Corollaire 2.3 | | — | not formalised | |
| 12.88 | 111 | Proposition 3.3 | | — | not formalised | `2n - P` slip. |
| 12.89 | 112 | Proposition 4.2 | | — | not formalised | |
| 12.90 | 112–113 | Théorème 5.1 | | — | not formalised | Weil II, decomposition. |
| 12.91 | 113 | Corollaire 5.2 | Tate (semisimplicity) | — | conjecture | Semisimplicity of Frobenius. |
| 12.92 | 113 | Corollaire 5.3 | | — | not formalised | |
| 12.93 | 114 | Corollaire 5.4 | | — | not formalised | |
| 12.94 | 115 | `E_2` bounds | | `Grothendieck.Folder12.PageBounds` | not formalised | Hypotheses in Lean. |
| 12.95 | 115 | summary line | | `Grothendieck.Folder12.not_summary_bound`, `level_zero_general` | refuted | `E_2^{1,1}`, `n = 2`. |
| 12.96 | 117 | tables | | `Grothendieck.Folder12.exists_weight_eq`, `exists_level_eq`, `weight_eq_two_mul`, `level_add_one_eq` | partial | Maxima only. |
| 12.97 | 119 | box | `PageBounds`, abutment | `Grothendieck.Folder12.weight_le`, `level_le_sharp`, `level_le`, `boxed` | partial | Count proved; geometry assumed. |
| 12.98 | 119 | « ? » | | — | gap | |
| 12.99 | 121 | 2) | | — | not formalised | |
| 12.100 | 124 | Lemme 1 | | — | suspect | Needs subquotients. |
| 12.101 | 124 | Lemme 2 | | — | not formalised | |
| 12.102 | 126–132 | Lemme 3 | resolution | — | not formalised | |
| 12.103 | 132–136 | Proposition 1 | | — | suspect | `- 1` fails; proof incomplete. |
| 12.104 | 139–140 | motifs lisses | | — | conjecture | |
| 12.105 | 140–141 | | | — | gap | Néron–Ogg–Šafarevič in dim. 1. |
| 12.106 | 143–145 | enveloppe | | — | ready | Mathlib `Karoubi`. |
| 12.107 | 145–147 | | semisimple `End` | — | ready | Jannsen's lemma. |
| 12.108 | 148 | | char. 0 | — | ready | |
| 12.109 | 149 | | | — | ready | |
| 12.110 | 149–151 | Exemple | hom = num, Hodge | — | conjecture | Standard conjectures C, D, Hodge. |
| 12.111 | 151–153 | | | — | ready | |
| 12.112 | 154 | Niveau | | — | ready | `K_{i+j,k}`. |
| 12.113 | 155–156 | Duals | | — | ready | |
| 12.114 | 157 | Involutions | | — | ready | |
| 12.115 | 160 | axioms | | — | conjecture | Hodge standard conjecture. |
| 12.116 | 158 | | | — | ready | Positive involution ⇒ semisimple. |
| 12.117 | 162 | (iii bis) | | — | ready | |
| 12.118 | 164 | | | — | ready | |
| 12.119 | 166 | | | — | gap | « doit pouvoir se faire ». |

Totals: refuted 1, partial 2, not formalised 24, ready 19, gap 8, suspect 16, conjecture 48,
reading to check 1; 119 statements.

## 5. Divergences and doubts

1. **Refuted** (12.95, p. 115). The summary line `Inf(i, 2n - 2 - i)` does not follow from the
   page's own bounds (`not_summary_bound`). The box of p. 119 does (`level_le`), as a count.
2. **Hypotheses Lean adds** (12.94–12.97). `PageBounds` records the bounds of p. 115 as
   hypotheses; `boxed` assumes that a constituent of `R^i f_*` comes from some `E_2^{p,q}` with
   `p + q = i`, which is not on the sheets; subtraction on `ℕ` is truncated (it only weakens the
   hypotheses).
3. **Suspect and within reach of Lean now** (step 9 brought forward): 12.65 (`i = 1` of p. 72, a
   count), 12.75 (`L` not injective, nilpotent classes), 12.33 and 12.37–12.38 (parity and the
   degree of `ξ`), 12.21 (the conjugation of the Hodge cocharacters), 12.5 (the twist). Each is a
   statement over `ℤ`, polynomials or diagonal tori.
4. **Ready, in Mathlib's reach**: 12.12 (Serre's quaternion obstruction), 12.31 (traces in a rigid
   category), 12.36, 12.54 (double centraliser), 12.63, 12.74, and the abstract construction
   12.106–12.118 (Karoubi envelope, Jannsen's lemma, involutions, positive involutions and
   semisimplicity, the trace identities of pp. 162–164).
5. **Conjectures named**: standard conjectures (Lefschetz B, Künneth C, D, Hodge type), Tate
   conjecture with semisimplicity, Hodge conjecture, generalised Hodge conjecture (coniveau), the
   formalism of mixed motives (abelian category, weight filtration, independence of `ℓ`,
   cancellation), Beilinson's and Tate–Beilinson conjectures on motivic cohomology, motivic
   Artin–Verdier duality, finiteness of Ш, Birch–Swinnerton-Dyer, Artin's conjecture on the
   Brauer group, the Mumford–Tate-type statement of p. 58. Settled since: the motivic Euler
   characteristic in characteristic `0` (12.43); Weil (Deligne), used in 12.51, 12.64, 12.76;
   everything in 12.80–12.93 except 12.91.
6. **Inconsistencies inside the folder**: p. 63 against pp. 64 and 70 (12.61); p. 77 against p. 81
   (12.68, 12.70); p. 31 (`ℚ(-1)` of weight `2`) against p. 38 (`ξ` of degree `1`).
7. **Transcriptions.** The two agree on every slip listed above. They differ on p. 8 (the boxed
   `(*)`: « isomorphisme » in ours, « épimorphisme » in the second, which the argument supports),
   on p. 132 (« Proposition 1 » / « Proposition 4 »), and on p. 36 (« sont nuls » doubtful in
   ours); see `review/transcriptions.md`.
8. **Not compared line by line.** The second transcription was read on pp. 1, 2, 8, 11, 15, 29,
   30, 33, 36, 38, 39, 72, 89, 90, 132, 146, 154, 157, and searched for the key formulas on
   pp. 111, 115, 119, 124, 126; on the other pages only the scan alignment (scan = page + 1,
   checked on pp. 1, 2, 29, 33, 115, 154) was checked. A reviewer should compare the rest.
