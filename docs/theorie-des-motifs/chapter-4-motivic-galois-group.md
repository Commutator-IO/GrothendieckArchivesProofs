# Chapter 4 — Motivic Galois group, Hodge group, periods (folder 13)

*Groupe de Hodge*, a letter in English of 1 November 1965 (Algiers) with its postscript, and the
runs *Descriptions transcendantes de motifs en car. 0 … doubles réseaux etc.*, *Foncteurs
pleinement fidèles sur catégories des motifs, liés à théorie de Hodge* and *Remarques sur la
caractérisation des classes de coh. D.R. essentiellement algébriques*; folder 13 (51 pages).
Lean: `Grothendieck/AlgebraicGeometry/Folder13.lean` (pp. 33, 47), restated in
`Solution/Folder13.lean`; `Folder13Hodge.lean` (pp. 3–5); `Folder13Connections.lean` (pp. 22–24);
`Folder13DoubleLattices.lean` (pp. 33–34, 48).
Issue #235, steps 0, 1 and 5.
[Back to the register](README.md).

## 1. What the chapter does

One question in five registers: how much of a category of motives can be recovered from its fibre
functors and the comparison isomorphisms between them? (1) pp. 3–11: a functorial Hodge
bigrading on `Rep(G)` is a homomorphism `j : 𝕊 → G_ℝ` (`𝕊` the Deligne torus); conditions a), b)
tie `j` to the weight `i` and the Tate character `ε`; a Théorème characterises polarisability by
the centraliser of `j(√-1)` being maximal compact; `G`-subordinations over an analytic space and
the space `𝒥` that classifies them, with its quotients `𝒥/Γ_0`. (2) pp. 13–19: the letter, which
withdraws conjectures that contradict Tate's, builds `𝒥` from motivic Galois theory, notes that
`𝒥` is not in general symmetric, runs into an apparent contradiction with Tate (« So I really do
not know what to believe! ») and asks whether `G(ℤ)` is Zariski-dense. (3) pp. 22–31: integrable
connections on a fibre functor; the torsor of periods `P = Isom(T_B ⊗ k, T_DR)`, its point
`φ ∈ P(ℂ)`, the data a)–g) and the factor `2iπ`. (4) pp. 33–43: the abstract « double lattice »
(`V ∩ T'(V) = V^H`, full faithfulness iff `V^H = V^G`), the adelic data, the period map and the
descent to `k`. (5) pp. 45–51: six candidate realisation functors, each asked whether it is fully
faithful and under which conjecture; the « double réseau » question
`V^G = V ∩ g(V̄)`, which is the de Rham–Betti form of Grothendieck's period conjecture; essentially
algebraic de Rham classes.

The whole folder presupposes a neutral Tannakian category of motives, which the standard
conjectures would give. Most statements are therefore *conjecture* here, with the conjecture
named. The formal parts (characters of tori, bilinear forms, connections, group actions) are
proved in step 5 on groups of points or in matrix models; § 5, item 5, says what was found.

Mathlib has group actions and their fixed points, sets with pointwise actions, algebraic numbers
and `Transcendental`, Lie algebras and derivations, bilinear forms, `ℂ` and complex conjugation.
It has no affine group schemes over a field with their representations (beyond finite groups),
no real reductive groups, maximal compact subgroups or Cartan involutions, no Hodge structures,
no period domains, no Tannakian categories in characteristic `0`, and not the transcendence of
`π` (only the analytic part of Lindemann–Weierstrass, at the pinned revision).

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| `𝕊 = ∏_{ℂ/ℝ} 𝔾_m`, `𝕌` (p. 3) | Deligne torus, its norm-one subtorus | on real points: `ℂˣ`, `Grothendieck.Folder13.circleU` |
| `λ^p λ̄^q` (p. 3, N.B.) | character of `𝕊` of type `(p, q)` | `Grothendieck.Folder13.chi` |
| `j : 𝕊 → G_ℝ`, `i`, `ε` (pp. 3–4) | Hodge cocharacter datum, weight, Tate character | on real points: `Grothendieck.Folder13.HodgeHom` |
| `G' = Ker ε` (p. 5; `G^1` in the reading) | | `ε.ker`; `Grothendieck.Folder13.CircleHom` |
| `G`-subordination, `𝒥` (pp. 6–11) | variation of Hodge structure of type `G`, period domain (Mumford–Tate domain) | — |
| `T_B`, `T_DR`, `T_Hdg`, `T_{B-H}` (pp. 26, 45) | Betti, de Rham, Hodge, Betti–Hodge realisations | — |
| `P = Isom(T_B ⊗ k, T_DR)`, `φ ∈ P(ℂ)` (p. 26) | torsor of periods, the period point | — |
| `H'`, `Q`, `G''`, `i_1`, `i_2` (pp. 26–27) | unipotent radical of the filtration, splitting torsor, `Aut(T_Hdg)`, Hodge cocharacters | — |
| doubles réseaux, `T'(V) = g(V ⊗ K)` (p. 33) | two rational structures on one vector space | `Grothendieck.Folder13.mem_inter_smul_iff` (as sets with a group action) |
| `ġ ∈ G(ℂ)/G(ℚ̄)`, `V ∩ g(V̄)` (p. 47) | position of the de Rham lattice | `Grothendieck.Folder13.invariants_subset_inter_smul` |
| `ℚ(n)`, Betti line `ℚ`, de Rham line `(2πi)^n ℚ̄` | Tate motive and its periods (the edition's model, not on the page) | `Grothendieck.Folder13.tate` |

The reading separates two of his collisions: `G'` (p. 5, `Ker ε`; pp. 26–43, `ad(P)`) and `Γ`
(p. 10, `G(ℚ)`; pp. 38–43, `π_1`).

## 3. Results, in the order of the pages

*Pages without statements (not in the count).* Page 1 (cover « Groupe de Hodge / Lettre à
Mumford ») and page 20 (a second cover); pages 2, 12, 21, 25, 32, 35, 44 blank or show-through;
page 37 a jotting of five symbols. In the letter, the questions about theta functions (p. 14) and
about a lecture at Boulder (p. 19: is the image of `𝒥/Γ` in the Siegel modular variety algebraic,
or constructible?) are personal or about another's work, and are not counted.

**13.1 — `Rep(𝕊)` (p. 3).** Real representations of `𝕊` are real vector spaces with a bigrading
of `V_ℂ` satisfying `V^{p,q} = \overline{V^{q,p}}`; `λ` acts by `λ^p λ̄^q`.
**Lean:** none. Status: *not formalised*. Classical (Deligne, Théorie de Hodge II, 1971, § 2.1);
Mathlib has no representations of algebraic tori over `ℝ`.

**13.2 — Bigradings as cocharacters (p. 3).** A bigrading of the fibre functor
`Rep(G) → Modf(ℂ)`, functorial, compatible with the `ℚ`-structure and with complex conjugation,
is the same as `j : 𝕊 → G_ℝ`.
**Lean:** none. Status: *not formalised* (Tannakian).

**13.3 — Conditions a) and b) (pp. 3–4).** For `i` central, `V^n_ℂ = ⊕_{p+q=n} V^{p,q}` iff
`j|_{𝔾_m} = i` (a); for `ε` with `ε i(λ) = λ²`, the Tate object has bidegree `(1,1)` iff
`ε j = Norm` (b), i.e. `ε j(λ) = λ²` on `ℝ^*` and `ε j(u) = 1` on `𝕌`.
**Lean:** `Grothendieck.Folder13.weight_iff`, `star_iff_norm`, `bidegree_iff` (with `chi`,
`chi_ofReal`, `chi_one_one`). Status: *proved*, on the real points `𝕊(ℝ) = ℂ*`, which are
Zariski-dense in `𝕊`, so equalities of characters are decided there. (a): `λ^p λ̄^q` restricted to
`ℝ*` is `λ^n` iff `p + q = n`. « (*) i.e. (b) »: any homomorphism `χ : ℂ* → ℂ*` with `χ(λ) = λ²`
on `ℝ*` and `χ = 1` on the unit circle is `z ↦ z z̄`, and conversely; the line on which `𝕊` acts
by `λ^p λ̄^q` satisfies (*) iff `(p, q) = (1, 1)`. That the algebraic characters of `𝕊` are the
`λ^p λ̄^q` is not formalised (no algebraic tori in Mathlib); the statement takes them in that
form, as the page's N.B. does. The page writes « `ℚ(1)` est de bidegré `(1,1)` » for the object on
which `G` acts by `ε`, which it calls `ℚ(-1)` two lines before (both transcriptions).

**13.4 — Polarisations (pp. 4–5).** `φ : V ⊗ V → ℚ(-n)` polarises the Hodge structure given by
`j` iff `φ_ℝ(x, Cy)` is definite positive, `C = j(√-1)`; then `φ` is alternating for `n` odd,
symmetric for `n` even.
**Lean:** `Grothendieck.Folder13.polarisation_parity`, `not_parity_of_pos` (with `skewForm`).
Status: *proved*. The bracket of p. 5: from `C² = (-1)^n` on weight `n` (condition a): `C² = j(-1)
= i(-1)`), `φ(Cx, Cy) = φ(x, y)` (condition b): `ε(C) = Norme(√-1) = 1`) and the symmetry of
`φ(x, Cy)`, `φ(y, x) = (-1)^n φ(x, y)`; positivity is not needed. The « iff » of (**) is the
definition of a polarisation (Deligne's, without the factor `(2πi)^n`). **Reading:** the word
« symétrique » before « définie positive » is struck in ours and inserted in Book II (scan 005);
the proof uses the symmetric form, Book II's reading and the usual sense of « forme définie
positive ». `not_parity_of_pos` shows the symmetry is needed: on `ℝ²` in weight `0` with `C = id`,
`x₀y₀ + x₁y₁ + x₀y₁ - x₁y₀` has `φ(x, Cx) > 0` for `x ≠ 0` and is not symmetric. Not false on the
page under either reading in the usual sense.

**13.5 — `G ≃ G' ×_{ℤ/2} 𝔾_m` (p. 5, margin).** With `G' = Ker ε`, `G` is recovered from `G'`
and `η = i(-1)`; `j` satisfying a), b) is the same as `j' : 𝕌 → G'_ℝ` with `j'(-1) = η`.
**Lean:** `Grothendieck.Folder13.mulMap`, `mulMap_surjective`, `mulMap_eq_one_iff`, `recover`,
`neg_one_mem_ker`; `hodgeEquiv` (with `HodgeHom`, `CircleHom`, `circleU`, `ofRealU`, `normU`,
`dirU`). Status: *partial*. On points over a field where every element is a square, with `i`
central and `ε i(λ) = λ²`: `(g, λ) ↦ g i(λ)` maps `G' × K*` onto `G` with kernel
`{(1, 1), (η, -1)}`, so `G ≃ (G' × K*)/⟨(η, -1)⟩`. On real points, restriction to the unit circle
is a bijection between the `j : ℂ* → G` with a) and b) and the `j' : 𝕌(ℝ) → G'` with
`j'(-1) = η`, the inverse being `z ↦ i(|z|) j'(z/|z|)`. Not formalised: the same for group
schemes (fppf quotient by `μ_2`, homomorphisms of algebraic groups rather than of groups of
points).

**13.6 — Théorème (p. 5).** For `j` with a), b), the conditions (i) every `V` of weight `n` has a
`G`-invariant polarising form; (i bis) the same for a faithful family; (ii) the same over `ℝ` —
are equivalent and imply (iii) the centraliser of `C` in `G'^0_ℝ` is a maximal compact subgroup;
margin: (iii) ⟺ (iii bis), (iii ter) on `G^{ad}`.
**Lean:** none. Status: *not formalised*.
Under `G` reductive (iii) is equivalent to the others:
`ad(C)` is a Cartan involution of `G^{ad}_ℝ` (Deligne's criterion; Deligne, « Variétés de
Shimura », Proc. Symp. Pure Math. 33, 1979, § 1.1). Mathlib has no real reductive groups. The
reductivity of `G` is written inside (i bis) only.

**13.7 — `G`-subordinations and `𝒥` (pp. 6–7).** A `G`-subordination over an analytic space `S` is
a `⊗`-functor from `Rep(G)` to polarisable Hodge structures over `S`; rigidified ones are
`Mor(S, 𝒥)` for a complex manifold `𝒥` of such `j`; `G(ℝ)` acts with open orbits; components
`G(ℝ)^∘/H(ℝ) ∩ G(ℝ)^∘`.
**Lean:** none. Status: *not formalised* (period domains; Griffiths–Schmid).

**13.8 — Classification over a connected base (pp. 8–10).** Pairs `(F, φ)` correspond to pairs
`(f, α)`, `α : π_1 → G(ℚ)`, `f : S̃ → 𝒥` equivariant; without base point, to `(P, g)` with `P` a
principal covering of group `G(ℚ)` and `g : P → 𝒥` a `Γ`-morphism.
**Lean:** none. Status: *not formalised*.

**13.9 — Rigidified subordinations and moduli (pp. 10–11).** `Γ_0`-rigidified subordinations; the
moduli space `𝒥/Γ_0`, analytic when `Γ_0` acts properly, a « variété de modules » of level
`Γ_0`.
**Lean:** none. Status: *not formalised* (period domains and complex analytic spaces are not in
Mathlib). What the page asserts holds: the quotient of a complex manifold by a group acting
properly discontinuously is a normal complex analytic space (H. Cartan, 1957), a manifold for
`Γ_0` torsion-free. « Variété de modules » in the algebraic sense holds only in the Hermitian case
(Baily–Borel, 1966), not in general (Griffiths–Robles–Toledo, « Quotients of non-classical flag
domains are not algebraic », 2014).

**13.10 — The letter: Tate forbids non-constant algebraic families (p. 13).** By Tate's conjecture,
a polarised analytic family of Hodge structures over a smooth connected simply connected `X` over
`ℂ` is « algebraic » only if constant.
**Lean:** none. Status: *conjecture* (Tate conjecture, as the page argues). For families of
geometric origin it is a theorem without conjecture: the monodromy is trivial and the theorem of
the fixed part (Deligne, Théorie de Hodge II, § 4.1) makes the family constant.

**13.11 — A question to test it (p. 14).** Is there a smooth projective surface with `H^{1,1}`
spanned by algebraic cycles and `h^{0,2} ≥ 2`?
**Lean:** none. Status: *not formalised* (no Hodge theory of surfaces in Mathlib). The answer is
yes. Take `Y = C × C` with `C` of genus `g ≥ 2` whose Jacobian is isogenous to `E^g`, `E` with
complex multiplication. For example, `y² = x⁶ + 1` has the two quotients `y² = u³ + 1` (by
`x ↦ -x` and by `x ↦ 1/x`), both with `j = 0`. Then `ρ(Y) = 2 + rk End(J(C)) = 2 + 2g² = h^{1,1}(Y)`
and `h^{0,2}(Y) = g² ≥ 4`. The formula `NS(C × C) ≅ ℤ² ⊕ End(J(C))` is classical (Birkenhake–Lange,
*Complex abelian varieties*, § 11.5); Beauville, « Some surfaces with maximal Picard number »
(2014), discusses such examples. His preceding question (can a single Hodge structure with even
partial degrees, `G_ℝ` compact and `G` not commutative, be algebraic?) is not counted and not
answered here.

**13.12 — The postscript: `𝒥` and its families (pp. 15–16).** `𝒥 = G(ℝ)^∘/(G(ℝ)^∘ ∩ C_ℝ(ℝ))` has a
`G(ℝ)`-invariant complex structure; each `(V, V_0)` gives a polarisable analytic family of Hodge
structures on `𝒥`; margin: `𝒥` is in general not Riemannian symmetric but fibred over one, with
projective homogeneous fibres under `K_ℂ`, hence simply connected.
**Lean:** none. Status: *not formalised* (Griffiths–Schmid).

**13.13 — Modular varieties `𝒥/Γ` (pp. 16–18).** The modular varieties are the `𝒥/Γ`, `Γ`
commensurable with `G(ℤ)`, possibly under extra arithmetic or geometric conditions; for
`G = SO(φ)` they generalise Siegel's half-space and should be universal.
**Lean:** none. Status: *conjecture* (his programme). Settled since: for `𝒥` not Hermitian
symmetric the `𝒥/Γ` are not algebraic (Griffiths–Robles–Toledo, 2014). The class that works is
that of Shimura varieties (Deligne, « Travaux de Shimura », Sém. Bourbaki 389, 1971; « Variétés de
Shimura », 1979). Their condition that `𝔤` carry only the types `(-1,1)`, `(0,0)`, `(1,-1)` is the
« geometric » condition on `G_ℝ` he foresees. See also 13.9.

**13.14 — An apparent contradiction (p. 18).** For `G(ℝ)` compact, `𝒥` is a projective homogeneous
space (Borel); with the GAGA yoga the family would be a motive over a simply connected `X`,
contradicting Tate. « So I really do not know what to believe! »
**Lean:** none. Status: *not formalised* (period domains). The page does not decide. Resolved
since by Griffiths transversality (1968), which the 1965 letter does not have. A family of Hodge
structures of geometric origin has a horizontal period map, with tangent in `𝔤^{-1,1}`. For
`G(ℝ)` compact, `ad C` is trivial on `𝔤`, so `𝔤` has only the types `(p, -p)` with `p` even and
`𝔤^{-1,1} = 0`. Every horizontal map to `𝒥` is then constant, and the tautological family on `𝒥`
is not a variation of Hodge structure, hence not a motive over `X`. So there is no contradiction
with Tate's conjecture. The premise of 13.10 (« polarized complex analytic family ») should
include transversality.

**13.15 — A necessary condition (p. 19).** Granting Tate and Hodge, for `𝒥/Γ` and `V/Γ` to be
algebraic, the smallest algebraic subgroup containing `g i_0(𝕌_ℝ) g^{-1}` and `Γ_0` must be `G`.
**Lean:** none. Status: *conjecture* (Tate and Hodge conjectures). A struck block draws the
consequence for the Siegel space.

**13.16 — Zariski density (p. 19).** If `G_ℝ` is semisimple without compact factors, is `G(ℤ)`
Zariski-dense?
**Lean:** none. Status: *not formalised*. Yes: Borel's density theorem (Ann. of Math. 72, 1960),
`G(ℤ)` being a lattice (Borel–Harish-Chandra, 1962).

**13.17 — Connections on a fibre functor (pp. 22–23).** `⊗`-compatible integrable connections on
the `V ⊗ K` differ from the canonical one by `ω : Der(K/k_0) → 𝔤_K`, `K`-linear, subject to
`Θ_{0X} ω(Y) - Θ_{0Y} ω(X) = ω([X, Y]) - [ω(X), ω(Y)]`; usually
`ω ∈ Ω^1_{K/k_0} ⊗ 𝔤`.
**Lean:** `Grothendieck.Folder13.curvature_eq`, `integrable_iff` (with `theta0`, `theta`).
Status: *partial*. For `ω` with values in `n × n` matrices over `K` acting on `Kⁿ` (the case
`G = GL_n`, and any `𝔤 ⊂ 𝔤𝔩_n` by restriction), the curvature of `Θ = Θ₀ + ω` is multiplication by
`Θ_{0X} ω(Y) - Θ_{0Y} ω(X) - ω([X, Y]) + [ω(X), ω(Y)]`, so integrability is exactly the page's
identity. Not formalised: that a `⊗`-compatible connection is given by an `ω` with values in
`𝔤_K` (derivations of the fibre functor as elements of `Lie G`, Tannakian).

**13.18 — The subspace `𝔫` (p. 24).** A morphism commutes with the connections iff it commutes with
the smallest `𝔫 ⊂ 𝔤` with `ω(x) ∈ 𝔫_K`; « on voit facilement » that `𝔫` is a Lie subalgebra; it
suffices that `𝔫 = 𝔤`.
**Lean:** `Grothendieck.Folder13.lieSpan_le_commutant` (with `commutant`),
`not_lie_subalgebra` (with `omegaEx`, `omegaEx_smul`, `omegaEx_integrable`, `mem_of_mem_spanK`,
`ratDerivQ`). Status: *corrected*. **False on the page:** « en fait on se convainc facilement que
`𝔲` est déjà une algèbre de Lie » (Book II, scan 025; ours « on le voit facilement que `𝔫` est
déjà une sous-algèbre de Lie »; not struck in either). Over `k₀ = ℚ`, `K = ℚ(t)`, `G = GL₂`
(connected, characteristic `0`, as the page asks), `ω(X) = X(t)·(E + tF)`, i.e.
`ω = dt ⊗ E + t dt ⊗ F`, is `K`-linear and integrable (`Θ_{0X} ω(Y) - Θ_{0Y} ω(X) = [X,Y](t)(E + tF)
= ω([X, Y])` and `[ω(X), ω(Y)] = 0`). Every `W ⊂ 𝔤` with `W_K ∋ ω(d/dt) = E + tF` contains `E` and
`F` (`1`, `t` are independent over `ℚ`), so `𝔫 = span(E, F)`, and `[E, F] = H ∉ 𝔫`. The reason: the
integrability identity constrains `[ω, ω]` only through 2-forms, and `Ω²_{K/k₀} = 0` when
`K/k₀` has transcendence degree 1. **Corrected form, his own:** the elements of `𝔤` commuting
with `u` form a Lie subalgebra, so `u` commutes with the Lie algebra generated by `𝔫`, and it
suffices that this be `𝔤` (his N.B.: « il suffirait que l'algèbre de Lie engendrée par `𝔲` dans
`𝔤` soit `𝔤` »); his last line replaces `𝔫` by the algebraic Lie algebra it generates, which is
consistent with this. The base-change step (`u_K` commutes with the `ω(X)`, hence `u` commutes with
`𝔫`) is linear algebra, by hand. The letter `𝔫` (ours, doubtful) is `𝔲` in Book II.

**13.19 — The torsor of periods (pp. 26–27).** For `𝓜` of finite type over `k ⊂ ℂ`:
`T_DR`, `T_B`, `φ : T_B ⊗ ℂ ≃ T_DR ⊗ ℂ`; `P = Isom(T_B ⊗ k, T_DR)` a `G_k`-torsor,
`T_DR = P ×^{G_k} (T_B ⊗ k)`, `φ ∈ P(ℂ)`; `G' = ad(P) = Aut(T_DR)`; `H'` unipotent; `Q`, `H''`,
`G'' = Aut(T_Hdg)`; `i_1, i_2 : 𝔾_m → G''` with `ε i_1 = ε i_2 = id`, `i_1 i_2 = i`. `(G, P, φ)`
recovers `𝓜` with (1)–(3).
**Lean:** none. Status: *conjecture*
(a neutral Tannakian category of motives over `k`: standard
conjectures). For motives of abelian varieties, unconditionally with absolute Hodge cycles
(Deligne, LNM 900, 1982). The page's (12) writes `G'` for `G''`.

**13.20 — The data a)–g) and the conditions 1)–3) (pp. 27–28).** The data recover `𝓜`, `T_B` with
its Hodge structure, `T_DR` with its filtration; conditions: 1) Hodge structures; 2) intrinsic;
3) restriction of scalars. « On ne sait pas expliciter 2) et 3) directement en termes des
données a) … ! »
**Lean:** none. Status: *conjecture* (as 13.19: the data exist only given a neutral Tannakian
category of motives over `k`). The reconstruction is then Tannakian duality (Saavedra Rivano,
1972; Deligne–Milne, 1982), not in Mathlib. Condition 2) (« intrinsèque ») is not defined on the
page. His N.B., that 2) and 3) cannot be made explicit in terms of a)–g), is a remark of
ignorance, not a claim to check. Today 3) is the question of descending Hodge cycles to `k`,
answered for abelian varieties by absolute Hodge cycles (Deligne, LNM 900, 1982).

**13.21 — The image of the motivic `π_1` (p. 29).** The image of the connected component in `G`
should lie in (be) the `ℚ`-subgroup generated by `i_1`, `i_2` (the Mumford–Tate group).
**Lean:** none. Status: *conjecture* (Hodge conjecture). Ours reads « doit être dans », the second
transcription « doit être alors ».

**13.22 — The element `ψ` (p. 29).** Condition 1) alone defines `ψ ∈ Q(ℂ)` with `ψ̄ = ψ^{-1}`.
**Lean:** none. Status: *reading to check*. The defining condition differs between the
transcriptions. Ours has `ψ̄ = ψ^{-1}`. Book II (scan 030) has the bigrading transported by `φ`
satisfying `\overline{T^{pq}} = T^{qp}`, which is Hodge symmetry and the usual way of splitting the
Hodge filtration by its conjugate. Under Book II's reading the statement is the existence of that
splitting for a Hodge structure, classical (Deligne, Hodge II, § 1.2). Ours would be a condition on
`ψ` itself whose meaning depends on how complex conjugation acts on `Q(ℂ)`.

**13.23 — The factor `2iπ` (p. 29).** On `P ×^G 𝔾_m`, `φ̇ = (2iπ)^{-1} α_ℂ` (« à voir »), an
arithmetic restriction on the data.
**Lean:** none. Status: *not formalised*. It is the period `2πi` of `ℚ(1)` (de Rham class of
`dz/z` against the loop); the Tate case of 13.38 uses it.

**13.24 — The converse question (pp. 30–31).** If `(V_ℚ, V^{p,q}, V_k)` comes from a motive over
`k`, then `G'_ℂ` is definable over `k` through `V_k` (necessary, « très restrictive »), equal to
`G_ℂ` for `k` algebraically closed; not sufficient (`k = ℚ`); to be completed by transcendence
arguments.
**Lean:** none. Status: *conjecture* (Hodge conjecture for necessity).

**13.25 — Double lattices: the data (p. 33).** For `T` over `k`, `T'` over `K`, `φ : T ⊗ L ≃ T' ⊗ L`:
`(G, P, φ)` recovers everything; if `P` is trivial, `ġ ∈ G(L)/G(K)` is equivalent data,
`T'(V) = g(V ⊗ K)` and `V ∩ T'(V) = {x ∈ V | g^{-1} x ∈ V ⊗ K}`.
**Lean:** `Grothendieck.Folder13.mem_inter_smul_iff`. Status: *partial*. The last description, for
sets with a group action; the equivalence of the data is not formalised.

**13.26 — `V ∩ T'(V) = V^H` (pp. 33–34).** `R` the closure of `(s, t) ↦ t s^{-1}` on the orbit
closure of `g`; `x ∈ V ∩ T'(V)` iff `R ⊂ G_{x,K}` (faithfully flat descent); with `H` the closed
subgroup generated by the image of `R` in `G`, `V ∩ T'(V) = V^H`; the functor to double lattices
is fully faithful iff `V^H = V^G` for all `V`; the same for any `P` through the bitorsor map
`P × P → G_K`.
**Lean:** `Grothendieck.Folder13.inter_eq_invariants`, `mem_smul_fixedPts_iff`, `closure_pairs`,
`transporter_mul`, `inter_eq_iff` (with `fixedPts`, `transporter`, `groupH`, `invariantsIn`).
Status: *partial*. Proved with Galois descent on points in place of faithfully flat descent. A
group `A` (for `Aut(L/K)`) acts on `𝒢 = G(L)` by automorphisms and compatibly on `V ⊗ L`, and
`V ⊗ K` is the set of `A`-fixed points. Then `x ∈ V` lies in `g(V ⊗ K)` iff every `g σ(g)⁻¹`
fixes `x`, and `V ∩ T'(V) = V^H` with `H` generated by these. `H` is also generated by all
`t s⁻¹` with `s`, `t` conjugates of `g` (the page's form), and does not change when `g` becomes
`g a` with `a ∈ G(K)`. For each `V`, `V ∩ T'(V) = V^G` iff `V^H = V^G`. Not formalised: `H` as a
closed algebraic subgroup of `G` over `k` (the conjugates of `g` stand for the points of its locus
`T_K`), the faithfully flat descent, and the case of a non-trivial `P`. The page writes `T'(W)`
where `T'(V)` is meant (both transcriptions).

**13.27 — The adelic recapitulation (pp. 36–37).** Data A)–G) for a category of motives over
`K ⊂ ℂ` (`π_1 → G(𝔸)`, the torsors, the connection) and properties 1)–9): 1) `i_2^ℂ` and `i_1^ℂ`
conjugate; 2) monodromy through `G(ℚ)`; 3), 4) compatibilities; 5) `ε` is the cyclotomic
character; 6) `π_1 → (G/G^0)(ℚ)` onto, `G/G^0` constant; 7) Frobenius (« redonne Weil »); 8)
`G_ℝ` a Hodge group; 9) open image in `G(ℚ_ℓ)`, semisimple action.
**Lean:** none. Status: *conjecture* (Tate, Hodge, standard conjectures; 9) is the
Mumford–Tate/Tate open-image form; 7) uses Weil, now Deligne's theorem). Ours reads 1) as
`i_2^ℂ = i_1^ℂ`, the second `i_2^ℂ = \overline{i_1^ℂ}`, which is right.

**13.28 — The transcendental datum (p. 38, 12)).** `f : S̄_ℂ → Γ_G` (the space of Hodge structures),
`f(ξ̄)` given by `i_1^ℂ`, `i_2^ℂ`, equivariant for `w : π_1(S(ℂ)) → G(ℚ)`, holomorphic.
**Lean:** none. Status: *not formalised* (the period map; Griffiths).

**13.29 — Constancy and compatibility (p. 38, the two 13)).** Granting Hodge, the composite to
`Γ_{G̃}` is constant; `f(s̄)` is compatible with the torsor `P_t` and its trivialisation.
**Lean:** none. Status: *conjecture* (Hodge conjecture). The page numbers both 13).

**13.30 — `G^0` is generated by `i_1^ℂ` (p. 39, 10)).** Granting Hodge.
**Lean:** none. Status: *conjecture* (Hodge conjecture: the motivic Galois group equals the
Mumford–Tate group).

**13.31 — Monodromy and descent (p. 39, 16)).** The group `R` generated by the monodromy is normal
(granting 9)); granting Hodge, `(P/R, G/R)` with its connection descends to `k`, and so do `H'`,
`Q`, `i_1`, `i_2` modulo `R`.
**Lean:** none. Status: *conjecture* (Hodge conjecture, and 9) of 13.27).

**13.32 — Over a base (pp. 40–43).** For `S` regular of finite type over `ℚ`: `P` a `G_S`-torsor
with integrable connection, `T_DR` with a `⊗`-filtration; data A)–E); N.B.: A), B), C) and
`f(ξ_0)` should determine D) and E); « Formule analytique de prolongement de `f` ? Relations entre
D) et E) ?? [Jugendtraum ?] ».
**Lean:** none. Status: *conjecture* (questions, on a conjectural category of motives over the base).
That D) is determined by its value at one point when B) carries the Hodge filtration is analytic
continuation of the period map (Griffiths). The relations between the transcendental data D) and
the adelic data E) are of the kind of the Mumford–Tate conjecture and of Kronecker's
« Jugendtraum » (Hilbert's twelfth problem). Both are open in general and settled for CM motives
(Shimura–Taniyama; Deligne, LNM 900).

**13.33 — Full faithfulness via Hodge (p. 45, 1)).** For `S` regular over `ℚ` with `ξ` over the
generic point: a) `M ↦ (T_DR(M_y)` filtered, `T_B(M_ξ)`, `φ_M)` is fully faithful (« moyennant
conj. de Hodge simple »); b) the same with `T_Hdg` bigraded.
**Lean:** none. Status: *conjecture* (Hodge conjecture).

**13.34 — Full faithfulness via Tate (p. 46, 2)).** `M ↦ (T_B(M_ξ), ρ_{ℓ,M})` fully faithful for
`S` of finite type over `ℚ` (Tate, and Griffiths' result); over `ℂ`, with `π_1(S(ℂ))` and the
Betti–Hodge realisation (Hodge).
**Lean:** none. Status: *conjecture* (Tate conjecture; Hodge conjecture for the variant). For
abelian varieties over number fields, Faltings (1983).

**13.35 — With Gauss–Manin (p. 46, 3)).** `M ↦ (T_DR(M)` filtered, `σ`, `T_B(M_y)`, `φ)` fully
faithful (Hodge, and Griffiths).
**Lean:** none. Status: *conjecture* (Hodge conjecture).

**13.36 — The double lattice (p. 47, 4)).** For `k` algebraic over `ℚ`, is
`M ↦ (T_DR(M), T_B(M), φ)`, without filtration or Hodge structure, fully faithful? Equivalent to
`(4.2)` `M ↦ (T_B(M), σ)` for `k = ℚ̄`, and to: for every `G`-module `V`,
`V^G ⊂ V ∩ g(V̄)` is an equality; one may take `V` simple.
**Lean:** none. Status: *conjecture* (Grothendieck's period conjecture, de Rham–Betti form; open).

**13.37 — The inclusion `V^G ⊂ V ∩ g(V̄)` (p. 47).** **Lean:**
`Grothendieck.Folder13.invariants_subset_inter_smul`. Status: *proved*. For a group acting on a set,
`B ⊆ Λ`: an element of `B` fixed by the whole group lies in `B ∩ g • Λ`.

**13.38 — Rank one (p. 47).** « S'il est de dim. 1, c'est une puissance de Tate, et ça marche. »
**Lean:** `Grothendieck.Folder13.tate`, `isAlgebraic_I`, `isAlgebraic_of_zpow`. Status: *partial*.
`ℚ ∩ (2πi)^n ℚ̄` is `ℚ` for `n = 0` and `{0}` otherwise, under the hypothesis `hπ` that `π` is
transcendental (Lindemann 1882, not in Mathlib); the identification of `ℚ(n)` with these two
lines and of `V^G` is the edition's model, written on neither page.

**13.39 — The reduction inside `G` (p. 48).** `x ∈ V̄ ∩ g(V̄)` iff `R̄ ⊂ G_x`, `R̄` the closure of
`(s, t) ↦ s^{-1} t`; the group `H` of pp. 33–34.
**Lean:** `Grothendieck.Folder13.fixed_inter_eq_invariants`. Status: *partial*, as 13.26, with
`K = ℚ̄`, `L = ℂ`. The page writes `(s, t) ↦ s^{-1} t` for `R̄`, two lines after
`t s^{-1} ∈ G_x(ℂ)` (both transcriptions). The form `t s^{-1}` of p. 33 is the one for which the
criterion holds, and for which the margin's « `R̄`, `H̄` ne dépendent pas du choix de `g` mod
`G(ℚ̄)` » holds (`transporter_mul`). The Lean uses it. Book II also reads, unstruck, « Il suffit
que l'on ait `H = G`, mais cette condition n'est pas nécessaire à priori, car un `k`-gpe de Borel de
`G` a cette propriété ». Ours has it inside the struck block. The remark is true: for `G` connected
and `B` a Borel subgroup, `V^B = V^G`, because `g ↦ g v` factors through the projective `G/B`
into the affine `V` (outside the count, recorded in `review/transcriptions.md`).

**13.40 — Not fully faithful off `ℚ̄` (p. 48, 5)).** For `k` of finite type over `ℚ`, `(4.1)` is not
fully faithful in general (« idiot ! »); a « disproportion » result might hold for `M` fixed.
**Lean:** none. Status: *not formalised* (transcendence degree of periods).

**13.41 — Over an algebraically closed field (p. 49, 6)).** `(4.2)` should be fully faithful,
reducing to `k = ℂ`, as a consequence of the « double niveau » conjecture with Tate or Hodge; the
functor of 3) without filtration is fully faithful if the double-level conjecture holds.
**Lean:** none. Status: *conjecture* (period conjecture, with Tate or Hodge).

**13.42 — Classes of algebraic origin (p. 50).** A submodule of `T_DR(M)` from algebraic classes is
a) in the `(0,0)` part, b) real.
**Lean:** none. Status: *not formalised* (classical: cycle classes are rational of type `(0,0)`).

**13.43 — No converse for a) and b) together (p. 50, 1°).** For `G` of weight `0` a) is empty; an
example with a Galois group makes b) empty too; reduce to `G` connected and `K = ℚ̄`.
**Lean:** none. Status: *reading to check*. The paragraph is largely illegible in both
transcriptions.

**13.44 — No converse for a) alone (p. 50, 2°).** With a motivic Galois group of dimension `≥ 3`,
a faithful representation `V'` with `V'^T ≠ V'^{G'}`, `T` the image of
`(j_1, j_2) : G_K × G_K → G'`.
**Lean:** none. Status: *reading to check*. Partly illegible; the shape is that of the criterion
of pp. 33–34.

**13.45 — The converse of b) (p. 51, 3°).** Taking all embeddings `K → ℂ`, with a) if needed.
**Lean:** none. Status: *conjecture* (question, the last line of the folder; open). A positive
answer would characterise the de Rham classes of algebraic origin by reality conditions at all
complex places, a strong form of the Hodge conjecture combined with the period conjecture of
13.36. It is not settled even for abelian varieties.

## 4. Status table

| No. | Page | Label | Assumes | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 13.1 | 3 | `Rep(𝕊)` | | — | not formalised | Deligne, Hodge II. |
| 13.2 | 3 | bigrading ⟺ `j` | | — | not formalised | Tannakian. |
| 13.3 | 3–4 | (a), (b) | | `Grothendieck.Folder13.weight_iff`, `Grothendieck.Folder13.star_iff_norm`, `Grothendieck.Folder13.bidegree_iff` | proved | On `𝕊(ℝ) = ℂ*`; `ℚ(1)` / `ℚ(-1)`. |
| 13.4 | 4–5 | (**) | | `Grothendieck.Folder13.polarisation_parity`, `Grothendieck.Folder13.not_parity_of_pos` | proved | « symétrique » struck (ours) / inserted (Book II); needed. |
| 13.5 | 5 | N.B. `G'` | | `Grothendieck.Folder13.mulMap_eq_one_iff`, `Grothendieck.Folder13.recover`, `Grothendieck.Folder13.hodgeEquiv` | partial | On points; fppf not in Mathlib. |
| 13.6 | 5 | Théorème | `G` reductive | — | not formalised | Cartan involution; (iii) equivalent under reductivity. |
| 13.7 | 6–7 | `G`-subordination, `𝒥` | | — | not formalised | Griffiths–Schmid. |
| 13.8 | 8–10 | classification | | — | not formalised | |
| 13.9 | 10–11 | `𝒥/Γ_0` | | — | not formalised | Analytic (Cartan); not algebraic in general (GRT 2014). |
| 13.10 | 13 | letter | Tate | — | conjecture | Fixed part theorem for geometric families. |
| 13.11 | 14 | question | | — | not formalised | Yes: `C × C`, `J(C) ~ E^g`, `E` CM. |
| 13.12 | 15–16 | P.S., `𝒥` | | — | not formalised | Griffiths–Schmid. |
| 13.13 | 16–18 | `𝒥/Γ` | | — | conjecture | Programme; Shimura varieties; GRT 2014. |
| 13.14 | 18 | Borel argument | GAGA yoga, Tate | — | not formalised | Resolved by Griffiths transversality. |
| 13.15 | 19 | necessary condition | Tate, Hodge | — | conjecture | |
| 13.16 | 19 | question | | — | not formalised | Borel density. |
| 13.17 | 22–23 | connections | | `Grothendieck.Folder13.curvature_eq`, `Grothendieck.Folder13.integrable_iff` | partial | Matrices; Tannakian step not formalised. |
| 13.18 | 24 | `𝔫` | | `Grothendieck.Folder13.not_lie_subalgebra`, `Grothendieck.Folder13.lieSpan_le_commutant` | corrected | `𝔫` not a Lie subalgebra (`GL₂`, `ℚ(t)`); Lie span suffices. |
| 13.19 | 26–27 | torsor of periods | standard conj. | — | conjecture | (12): `G'` for `G''`. |
| 13.20 | 27–28 | a)–g), 1)–3) | standard conj. | — | conjecture | « On ne sait pas expliciter ». |
| 13.21 | 29 | image of `π` | Hodge | — | conjecture | « dans » / « alors ». |
| 13.22 | 29 | `ψ` | | — | reading to check | `ψ̄ = ψ^{-1}` / Hodge symmetry (Book II). |
| 13.23 | 29 | `2iπ` | | — | not formalised | Period of `ℚ(1)`. |
| 13.24 | 30–31 | converse | Hodge | — | conjecture | Not sufficient. |
| 13.25 | 33 | doubles réseaux | | `Grothendieck.Folder13.mem_inter_smul_iff` | partial | Sets with an action. |
| 13.26 | 33–34 | `V^H = V^G` | | `Grothendieck.Folder13.inter_eq_invariants`, `Grothendieck.Folder13.inter_eq_iff`, `Grothendieck.Folder13.closure_pairs` | partial | Galois descent on points; `T'(W)`. |
| 13.27 | 36–37 | A)–G), 1)–9) | Tate, Hodge | — | conjecture | 1): conjugate (second transcription). |
| 13.28 | 38 | 12) | | — | not formalised | Period map. |
| 13.29 | 38 | 13), 13) | Hodge | — | conjecture | Two items numbered 13). |
| 13.30 | 39 | 10) | Hodge | — | conjecture | MT group = motivic group. |
| 13.31 | 39 | 16) | Hodge, 9) | — | conjecture | |
| 13.32 | 40–43 | A)–E), N.B. | motives over S | — | conjecture | Questions; « Jugendtraum ? ». |
| 13.33 | 45 | 1) a), b) | Hodge | — | conjecture | |
| 13.34 | 46 | 2) | Tate; Hodge | — | conjecture | Faltings for abelian varieties. |
| 13.35 | 46 | 3) | Hodge | — | conjecture | |
| 13.36 | 47 | 4) double réseau | | — | conjecture | Period conjecture; open. |
| 13.37 | 47 | `V^G ⊂ V ∩ g(V̄)` | | `Grothendieck.Folder13.invariants_subset_inter_smul` | proved | |
| 13.38 | 47 | rank one | `π` transcendental | `Grothendieck.Folder13.tate`, `isAlgebraic_I`, `isAlgebraic_of_zpow` | partial | Lindemann as hypothesis; model not on the page. |
| 13.39 | 48 | `R̄ ⊂ G_x` | | `Grothendieck.Folder13.fixed_inter_eq_invariants` | partial | As 13.26; `s^{-1}t` read `t s^{-1}`. |
| 13.40 | 48 | 5) | | — | not formalised | « idiot ! ». |
| 13.41 | 49 | 6) | Tate or Hodge | — | conjecture | Double-level conjecture. |
| 13.42 | 50 | a), b) | | — | not formalised | Classical. |
| 13.43 | 50 | 1° | | — | reading to check | Illegible. |
| 13.44 | 50 | 2° | | — | reading to check | Partly illegible. |
| 13.45 | 51 | 3° | | — | conjecture | Question, open. |

Totals: proved 3, corrected 1, partial 6, not formalised 14, conjecture 18, reading to check 3; no
ready, gap or suspect left; 45 statements.

## 5. Divergences and doubts

1. **What Lean proves, and its hypotheses** (13.25, 13.37, 13.38). `mem_inter_smul_iff` and
   `invariants_subset_inter_smul` are statements about a group acting on a set, not on lattices in
   a vector space; they are the set-theoretic skeleton of pp. 33 and 47, faithful to it. `tate`
   assumes the transcendence of `π` (`hπ`), a theorem absent from Mathlib, and works in the
   edition's model of `ℚ(n)` (Betti line `ℚ`, de Rham line `(2πi)^n ℚ̄`, `G = 𝔾_m` acting by the
   `n`-th power), which neither page writes. `Solution/Folder13.lean` restates `tate` for the
   challenge file and adds nothing.
2. **Conjectures named**: the standard conjectures (existence of the Tannakian category), Tate's
   conjecture (with semisimplicity and the open-image form), the Hodge conjecture (equivalently
   here: motivic Galois group = Mumford–Tate group), Grothendieck's period conjecture (the
   « double réseau », de Rham–Betti form, 13.36, 13.41). Settled since: Borel density (13.16);
   Faltings for abelian varieties (13.34); the fixed part theorem for 13.10 in the geometric case.
3. **Slips of the page** (both transcriptions agree): p. 4 `ℚ(1)` for the object of bidegree
   `(1,1)`; p. 5 « impliquent (iii) » where, under reductivity, (iii) is equivalent; p. 27 (12)
   `G'` for `G''`; p. 34 `T'(W)` for `T'(V)`; p. 38 two items numbered 13); p. 48
   `(s, t) ↦ s^{-1} t` for `t s^{-1}` (13.39).
4. **Transcriptions differ** on p. 36, property 1) (ours `i_2^ℂ = i_1^ℂ`, the second
   `\overline{i_1^ℂ}`), on p. 29 (« dans » / « alors » the subgroup; the condition defining `ψ`,
   13.22), on p. 4 (« symétrique » struck or inserted in (**), 13.4), on p. 24 (the N.B., 13.18)
   and on p. 48 (the Borel remark, struck in ours); see `review/transcriptions.md`.
5. **Step 5 of #235** (20 December). Every row has a final status.
   - Pp. 3–5 (`Folder13Hodge.lean`, #290): 13.3 and 13.4 *proved*, 13.5 *partial*, all on points.
     The bracket of p. 5 needs the symmetry of `φ(x, Cy)` (struck in ours, inserted in Book II).
   - Pp. 22–24 (`Folder13Connections.lean`, #292): 13.17 *partial*. 13.18 *corrected*: the claim
     that `𝔫` is a Lie subalgebra is false (`GL₂` over `ℚ(t)`), and the Lie algebra it generates
     suffices, as his own N.B. says.
   - Pp. 33–34 and 48 (`Folder13DoubleLattices.lean`): 13.26 and 13.39 *partial*, by Galois
     descent on points, with `H` the abstract subgroup generated by the `g σ(g)⁻¹`.
   - Reclassified with their reasons: 13.9, 13.11, 13.14 *not formalised*, with the answers known
     today. 13.13, 13.20, 13.32, 13.45 *conjecture*. 13.22 *reading to check*.
   - Still open in Lean: 13.38 without `hπ` (Lindemann is not in Mathlib at the pinned revision),
     and everything that needs affine group schemes, Tannakian duality or period domains.
6. **Compared with the second transcription**: read on pp. 1, 3–5, 14, 18, 22–24, 29, 33–34,
   47–48, searched for the key formulas on pp. 19, 36, 38 (scan = page + 1, checked by the
   « archive sheet number » of each scan read). The other pages are left to the reviewer.
