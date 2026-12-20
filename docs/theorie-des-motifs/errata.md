# Errata — false or incomplete statements

Every statement of folders 10 to 18 found false or incomplete so far: the refuted and corrected
ones, the false parts of partial ones, the suspect ones with their evidence, and misprints that
change a statement. The number is that of the chapter's status table (`—` for a statement outside
the count); the status itself is only in the chapter. These are private working notes: many
failures are his own question marks. Rows are grouped by folder, in the order of the pages.
[Back to the register](README.md).

## 10

Found by reading in steps 0–1 of #235; in step 4 the rows with a Lean name were checked in Lean
(counterexample or corrected form). After the review of chapter 1, rows 10.107 (p. 118: his hand
correction already says « sans doute pas » a formal consequence) and 10.162 (p. 166: « $= 1$ » is
the convolution unit $\eta\varepsilon$) were removed: neither is false on the page. The number is that of
[chapter 1](chapter-1-tensor-categories.md); the status is only in the chapter.

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| 10.61 | 10, 74 | « à pente $\ge 0$ (i.e. … de pente $> 0$) »: the two inequalities disagree (both transcriptions). | — | Slopes $\ge 0$. |
| 10.64 | 10, 77–78 | The sign of $\xi$ under $\mathrm{Br}(\mathbb{Q}_p) \simeq \mathbb{Q}/\mathbb{Z}$ is not checked (« sauf erreur de signe »). | — | Depends on the convention for $\mathrm{End}(E_\lambda)$ (invariant $\pm\lambda$). |
| 10.67 | 10, 79 (margin) | $E_\lambda \otimes E_{\lambda'} \simeq E_{\lambda\lambda'}^{n}$ (ours) / $E_{\lambda,\lambda'}^{n}$ (second transcription). | — | The tensor product is isotypic of slope $\lambda + \lambda'$. |
| 10.83 | 10, 97 | « $\nu + \mu \le \alpha$ i.e. $\mu \le 0$ » concludes the opposite of what the argument needs (both transcriptions). | `fil_stable` | $\mu \ge 0$: $\mathfrak p = \sum_{\alpha \ge 0} \mathfrak g^\alpha$, as the page then states. |
| 10.88 | 10, 101 | The Tate motive is said to be « de rang 2 » (both transcriptions). | — | Rank 1, weight 2. |
| 10.97 | 10, 107 | « La catégorie des pré-structures de Hodge est semi-simple ». | — | False without polarisation (a weight-0 structure on $\mathbb{Q}^3$ with $V^{1,-1} = \mathbb{C}(\sqrt2, 1, i)$ has the sub-object $\mathbb{Q}e_0$ without complement); true for polarisable Hodge structures, which is probably what is meant. |
| 10.113 | 10, 121 | « Pas de foncteur fibre » for graded spaces with the Koszul symmetry, over any field. | `two_eq_zero_of_koszul_line` | Characteristic $\ne 2$ (in characteristic 2 the Koszul rule changes nothing). |
| 10.120 | 10, 125 | Unit condition written « $\varepsilon \in 1 + U^+ \hat\otimes U^+$ » (both transcriptions); hexagon « du style » $\sigma^{12}\sigma^{13}$, not checked. | — | $\sigma \in 1 + U^+ \hat\otimes U^+$; order of factors as for a triangular structure, to be fixed by convention. |
| 10.122 | 10, 128 | Question whether $B$ is commutative when $A$ is. | `twisted_group_algebra_not_comm`, `pauli_not_coboundary` | No: a non-trivial class of $H^2(G, k^*)$ gives a twisted group algebra (his own p. 130). |
| 10.129 | 10, 131 | « Sans doute … même résultat négatif en toute caractéristique » for graded fibre functors: true or false according to the grading group. | `int_degree_eq_zero`, `two_eq_zero_of_int_graded` | $\mathbb{Z}$-graded targets (n° 8): his guess holds for $G$ finite (degrees vanish); $\mathbb{Z}/2$-graded targets (margin of p. 130): false, $G = \mathbb{Z}/2$, $\sigma(1,1) = -1$ is the category of super vector spaces, with a super fibre functor. |
| 10.135 | 10, 135 | Conjecture: cocompleteness ⟺ $G$ « fini unipotent » for $G$ of finite type. | — | « Unipotent » ($\mathbb{G}_a$ is cocomplete and not finite); the margin word « unipotent » may already replace « fini unipotent ». |
| 10.141 | 10, 143 | (5) $A^u I^u(M) = M^{[G':G]}$. | `res_ind_sgn_ne` | Mackey's formula; fails for $\langle(12)\rangle \subset \mathfrak S_3$, $M$ the sign. |
| — | 10, 143 (margin, second transcription only) | $A^{u_{p,q}}(M * M') = (M \boxtimes M')^{(p+q)!/p!\,q!}$, the module form of (29). | `res_ind_sgn_ne` | Mackey's formula; fails for $p = 2$, $q = 1$, $M = \mathrm{sgn}$, $M' = 1$ (see 10.141, 10.148). |
| 10.146 | 10, 146 | (26) $A(u)I(u) = I(u)A(u) =$ multiplication by $[G':G]$ (both transcriptions). | `ind_res_one_ne` | $I(u)A(u)(\beta) = \beta \cdot I(u)(1)$ (projection formula); $A(u)I(u)$ by Mackey. |
| 10.148 | 10, 147 | (29) $A(u_{p,q})(\alpha * \beta) = \binom{p+q}{p}\alpha \boxdot \beta$; (30) $(2p)!/p!\,q!$. | `res_ind_sgn_ne` | Mackey's formula; (30) coefficient $(2p)!/(p!)^2$ as on p. 149, which is still false in general. |
| 10.150 | 10, 149 | (iii) $\frac{(2p)!}{(p!)^2}\alpha\beta = A(u_p)(\alpha * \beta)$; (iv) $T^q(\alpha)$ for $T^q(\beta)$. | `res_ind_diag_ne` | Mackey's formula; $T^q(\beta)$. |
| 10.152 | 10, 151 | Lemme: linear forms with $\sigma^1 = \dots = \sigma^{n-1} = 0$, $\sigma^n$ given. | `lemme_151_false`, `lemme_151_false_of_three_le` | False with genuine forms for every $n \ge 2$ ($n = 2$: $\sigma^2 \le 0$; $n \ge 3$: $\sigma^1 = \sigma^2 = 0$ forces every form to vanish); holds with virtual families, which is all the density claim needs. |
| 10.155 | 10, 153 | « $\lambda x^i = 1 - x^i t$ » in the brace, against « $\lambda(\chi) = 1 + \chi t$ » on the next line (both transcriptions). | — | $1 + x^i t$: $\lambda_t$ of a line is $1 + \chi t$. |
| 10.170 | 10, 181 | $i * \check\imath$ always contains $e$ (ours « une unité », second transcription « non nulle »). | `no_trivial_summand` | False in characteristic $p$ for both readings ($k[\mathbb{Z}/p]$, Benson–Carlson). In characteristic 0: « non nulle » is true; « une unité » (multiplicity 1) needs $V$ absolutely indecomposable — the rotation of order 4 on $\mathbb{R}^2$ gives multiplicity 2. |
| 10.172 | 10, 183 | Representations of $k$ classified by nilpotent operators. | `frobRep_not_exp` | Characteristic 0 only (p. 185–186; his margin « Caractéristique 0 ? »). |
| 10.177 | 10, 187 | « $\xi^n$ combinaison des $E_1, \dots, E_n$ … celui de $E_n$ étant 1 ». | — | $E_1, \dots, E_{n+1}$, coefficient of $E_{n+1}$ equal to 1. |
| 10.178 | 10, 188 | $\xi^n = \sum_{i=1}^{n} c_{ni}E_i$, $c_{nn} = 1$; $E_5 = \xi^4 - 3\xi^2 + 5$ (both transcriptions). | `table_188` | Sum to $n+1$, $c_{n,n+1} = 1$; $E_5 = \xi^4 - 3\xi^2 + 1$. |

## 11

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| [11.22](chapter-2-correspondences.md) | 11, 37 | Evaluation at a point is not an equivalence on all simplicial bivariant algebras with Poincaré value: the constant object `I ↦ P` and `I ↦ P^{⊗I}` have the same value and are not isomorphic. | `Folder11.Simplicial.constFun_not_full`, `constFun_not_special` | On special objects (Künneth isomorphisms, multiplicative gauges), commutative case (`evaluation_equivalence`). |
| [11.10](chapter-2-correspondences.md) | 11, 22 | `A_sp(X)` « identique à l'ens. des `f_*(1_Y)` »: the set is not closed under products (`E · E = -[pt]` on a blow-up). | — | The group generated by the `f_*(1_Y)` (modern reading). |
| [11.12](chapter-2-correspondences.md) | 11, 24 | `B(X) = A'(X) ∪ {1} ∪ {φ(x_1, …, x_n)}` (Book II's « `1` ou ») is not closed under sums: for the constant theory `ℤ[a]`, `A' = ℤ`, `E = {a}`, it misses `1 + a`. | `Folder11.Correspondences.Bivariant.pageSet_counterexample` | Finite sums of such values (modern reading; `Folder11.Correspondences.Bivariant.Sub.gen_spec`, commutative case); without sums the page's set is right (`Folder11.Correspondences.Bivariant.Sub.pageSet_closed`). |
| [11.16](chapter-2-correspondences.md) | 11, 2, 30 | The exchange formula for all cartesian squares fails in cohomology (square of two diagonals: excess intersection, `δ² = χ y_1 y_2`). | `Folder11.table_two` | Exchange for transversal squares, the cases listed on p. 8. |
| [11.33](chapter-2-correspondences.md) | 11, 56 | The push-forward of `δ_I` along the projection forgetting `i` is written `δ_I` (our transcription notes a stroke on the index, perhaps his mark for `I − {i}`: possibly no slip). | `Folder11.push_diag` | `δ_{I ∖ {i}}`. |
| — | 11, 14 | « `= x` » for `f_*(x)`; `f : Y → X` for `X → Y`. | — | `φ(f)(x) = f_*(x)`. |
| — | 11, 41 | Degrees in `[1, d(A)]`, while `k` sits in degree `0`. | — | `[0, d(A)]`. |
| — | 11, 50 | `δ ∈ H^n(X)`; degree-`2n` « base » `y_1 y_2 y_3` on `X × X`; the « bases » are not free in general. | — | `δ ∈ H^n(X × X)`; `y_1 y_2`; spanning families. |

## 12

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| [12.95](chapter-3-category-of-motives.md) | 12, 115 | The summary line « niveau `≤ Inf(i, 2n - 2 - i)` » does not follow from the page's bounds on `E_2` (`E_2^{1,1}`, `n = 2`). | `Grothendieck.Folder12.not_summary_bound` | `≤ inf(i, 2n - 1 - i)`, hence `≤ inf(i, n - 1)` as boxed on p. 119 (`Grothendieck.Folder12.level_le_sharp`, `level_le`). |
| [12.5](chapter-3-category-of-motives.md) | 12, 2 | `M = ∐ M'_i((n - i)/2)` with `ℚ(-1)` of weight `2`. | — | `M'_i((i - n)/2)`. |
| [12.7](chapter-3-category-of-motives.md) | 12, 3 | Graded pieces « purs de poids `i - 2j` ». | — | Of pure level `i - 2j`. |
| [12.21](chapter-3-category-of-motives.md) | 12, 15 | `\overline{i_1(λ)} = i_2(λ)`. | — | `\overline{i_1(λ)} = i_2(λ̄)`. |
| [12.27](chapter-3-category-of-motives.md) | 12, 26–27 | `R^{2d} f_*(1_X) ≃ ℤ_S(-d)`; purity without shift. | — | `ℚ_S(-d)`; `Ri^!(1_X) ≃ ℚ_Y(-d)[-2d]`. |
| [12.33](chapter-3-category-of-motives.md) | 12, 33 | All `𝓖_i` equivalent to `𝓖_0`. | — | For `i` even; `𝓖_i ≃ 𝓖_1` for `i` odd. |
| [12.35](chapter-3-category-of-motives.md) | 12, 36 | `Ext^i = 0` (`i > 0`) on twisted-constant motives (Kummer extensions). | — | — |
| [12.37](chapter-3-category-of-motives.md), [12.38](chapter-3-category-of-motives.md) | 12, 37–39 | `ξ` of degree `1`, against `ℚ(-1)` of weight `2` (p. 31); the table of `D_i ∩ Σ^+_j` built on it. | — | `ξ` of degree `2`; `M^{pair} = M_0[ξ, ξ^{-1}]`; table recomputed in the modern reading. |
| [12.41](chapter-3-category-of-motives.md) | 12, 41 | « type dimensionnel `n - p` » for the piece `≥ p` of `H^n`. | — | `n - 2p`, as the page's own bound. |
| [12.47](chapter-3-category-of-motives.md), [12.48](chapter-3-category-of-motives.md) | 12, 47–49 | Questions with negative answers, also in characteristic `0`: isogenous jacobians do not give dominant maps; all cohomology algebraic does not give unirational or ruled (Enriques surfaces). | — | — |
| [12.57](chapter-3-category-of-motives.md) | 12, 58 | The algebraic part of the fundamental pro-motive « nul » off finite fields. | — | Contains at least the central weight cocharacter. |
| [12.61](chapter-3-category-of-motives.md) | 12, 63–64, 70 | `H^{2j+1}(X, ℚ(j)) ≠ 0` over `F̄_p`, against the vanishing of p. 63 with Leray. | — | Left open. |
| [12.65](chapter-3-category-of-motives.md) | 12, 72 | For `i = 1`, `-2 ≤ ρ ≤ 1`. | — | `-2 ≤ ρ ≤ 0`. |
| [12.66](chapter-3-category-of-motives.md) | 12, 73 | `T_{mot}(A)` of weight `1`. | — | Weight `-1`. |
| [12.70](chapter-3-category-of-motives.md) | 12, 81 | `H^i(C, A) = 0` for `i ≥ 2`, `H^1(C, A) = 0`; `H^1(K_x, A)` finite. | — | `H^2 ≠ 0` in general (p. 77); `H^1(C, A)` finite (conjecturally); finiteness of the prime-to-`p` part. |
| [12.75](chapter-3-category-of-motives.md) | 12, 90 | `L : R(ℕ, k) → 1 + t k[[t]]` « injectif » for `k` a field; `Λ` likewise. | — | Injective on the classes with `f` invertible; nilpotent classes have `L = 1`. |
| [12.85](chapter-3-category-of-motives.md) | 12, 108 | Bounds for coefficients of weight `j` without `j`. | — | Weight `≤ 2 inf(i, n) + 2j`, level `≤ inf(i, n) + j` (modern reading). |
| [12.88](chapter-3-category-of-motives.md) | 12, 111 | `2n - P = {n - i}`. | — | `{2n - i}`, twist `(-n)`. |
| [12.100](chapter-3-category-of-motives.md) | 12, 124 | Lemme 1 with « sommes directes » in the definition. | — | Sub-quotients of sums, on strata. |
| [12.103](chapter-3-category-of-motives.md) | 12, 132 | `(d + d' - 1)`-admissible fails for `F = ℚ_ℓ`; the proof stops (« à traiter…!! »). | — | `d + d'`, not established. |
| [12.107](chapter-3-category-of-motives.md) | 12, 147 | (ii) stated for monomorphisms with a map that is not one. | — | Normal form `A ⊕ B → B ⊕ C` of any morphism. |
| — | 12, 113 | « quotient d'un sous-faisceau ». | — | A direct summand (Deligne's decomposition, 1968). |
| — | 12, 154, 160, 162 | `K_{i,k}`; `u^{(i)} : h^i(Y) → h^i(Y)`; `φ_i` on `h^{2i}`. | — | `K_{i+j,k}`; `h^i(Y) → h^i(X)`; `φ_{2i}`. |

## 13

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| [13.3](chapter-4-motivic-galois-group.md) | 13, 4 | « `ℚ(1)` est de bidegré `(1,1)` » for the object on which `G` acts by `ε`. | — | `ℚ(-1)`. |
| [13.6](chapter-4-motivic-galois-group.md) | 13, 5 | « équivalentes et impliquent (iii) »; reductivity only inside (i bis). | — | `G` reductive as a hypothesis; then (iii) is equivalent. |
| [13.18](chapter-4-motivic-galois-group.md) | 13, 24 | « on se convainc facilement que `𝔲` est déjà une algèbre de Lie » (both transcriptions, not struck). | `not_lie_subalgebra` | False: `ω = dt ⊗ E + t dt ⊗ F` over `ℚ(t)`, `G = GL₂`, gives `𝔲 = span(E, F)`, not closed under the bracket. Use the Lie algebra generated by `𝔲` (his own preceding N.B.; `lieSpan_le_commutant`). |
| [13.19](chapter-4-motivic-galois-group.md) | 13, 27 | (12) has target `G'`. | — | `G''`. |
| [13.26](chapter-4-motivic-galois-group.md) | 13, 34 | `T'(W)`. | — | `T'(V)`. |
| [13.29](chapter-4-motivic-galois-group.md) | 13, 38 | Two items numbered 13). | — | 13) and 14). |

## 14

Statements of folder 14 found false, incomplete or mis-written, from the literature and the
modernised reading; nothing here is checked in Lean yet. The number is that of
[chapter 5](chapter-5-algebraic-cycles.md) (`—` for a slip inside a statement or outside the
count); the status is only in the chapter.

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| 14.2 | 2 | Finitely many types of effective motives of each weight: false for all motives (non-isogenous elliptic curves). | — | Within a subcategory of finite type. |
| 14.3 | 4 | « $E(n)$ » where the twist $E(-n)$ is meant (as on p. 2; the second transcription has $E(-n)$). | — | $E(-n) \in \mathrm{Pl}(i)$ for $n \gg 0$. |
| — | 23, 25 | $S_Y$ for $S_T$ (old name of the parameter variety). | — | $S_T$. |
| 14.12 | 25 | Announces $\mathfrak{z} - \mathfrak{z}'$, computes $\mathfrak{z} + \mathfrak{z}'$ (the step $-\mathfrak{z}$ is struck). | — | Closure under sums and negatives. |
| 14.16, 14.18 | 28, 29 | Questions whether Albanese = rational equivalence for 0-cycles, whether $((x)-(y)) \times ((x')-(y'))$ is rationally trivial: answered no (Mumford 1969). | — | — |
| 14.20, 14.37 | 33, 53 | « diviseur » for a cycle of codimension $i$, for a 0-cycle. | — | Cycle; 0-cycle. |
| 14.28, 14.29, 14.32 | 43–45 | Conjectures A, A' (and A'', stated equivalent to A') for algebraic equivalence: false (Griffiths 1969, Clemens 1983). | — | Homological form: the Lefschetz standard conjecture, open. |
| 14.31 | 44 | « $\tau$-equivalence = numerical equivalence » as a consequence of B: false (Griffiths 1969). | — | — |
| 14.34, 14.42 | 50, 58 | $\varphi_X$ for $\psi_X$ (case II); $\varphi_X^{(1)}$ for $\varphi_Y^{(1)}$. | — | — |
| 14.55 | 82, 80 | $\bigwedge^{2n-1}$ for $\bigwedge^{2n-i}$; $\mathcal{C}^{n'-n}(A)$ for $\mathcal{C}^{n'-n}(A')$. | — | — |
| 14.58 | 91 | $A_\tau \simeq A_{\mathrm{num}}$, $A_\tau \simeq A_{\mathrm{hom}}$, $\mathrm{CH} \simeq A_{\mathrm{alb}}$ (« ? »): false (Griffiths, Clemens, Mumford). | — | — |
| 14.61 | 93 | Numerical criterion $D \cdot C > 0$, $D^d > 0$ omits the intermediate conditions. | — | Nakai–Moishezon: $D^{\dim V} \cdot V > 0$ for all $V$. |
| 14.63 | 95 | « $\ell(nx) \ge 2$ si $n$ grand » for effectivity. | — | $h^0(nx) \ge 1$ for some $n$. |
| 14.64 | 95 | Question $x \cdot P > 0 \Rightarrow x$ ample: answered no (Mumford's example, $D^2 = 0$). | — | Nakai: $x \cdot P > 0$ and $x^2 > 0$. |
| 14.66 | 99 | $P_i^{+\circ} P_j^{+\circ} \subset P_{i+j}^{+\circ}$: false in higher codimension (Debarre–Ein–Lazarsfeld–Voisin 2011). | — | True for divisors (Kleiman 1966). |
| 14.72 | 107 | $N = 4$: « $\mathcal{A}^1(X) \to \mathcal{A}^1(Y)$ bij. »: false (3-dimensional node, $\mathrm{Pic}(X) = 0$, $\mathrm{Pic}(Y) = \mathbb{Z}$). | — | Injective. |
| 14.74 | 110 | $2i = n-1$: « $\mathcal{A}^i_a(X) \to \mathcal{A}^i_a(Y)$ bijectif »: false (quadric in $\mathbb{P}^3$). | — | Bijective on classes algebraically equivalent to zero. |
| 14.74, 14.75, 14.79 | 110–115 | The parts on 0-cycles: false over $\mathbb{C}$ when $p_g > 0$ (Mumford 1969); $\mathrm{CH}_0$ of a K3 section of $\mathbb{P}^3$. | — | — |
| 14.77 | 112 | $\dim E = 2n+1$ (both transcriptions); exponents of $L$ in the primitive parts. | — | $\dim E = n+1$; $L^{n-2i+1}$, $L^{n-2i+2}$. |
| 14.80, 14.84 | 117, 125 | Hypotheses 1), 2) and the statements 1°–6° bis: false over $\mathbb{C}$ (Griffiths, Clemens; Mumford). | — | — |
| 14.83 | 120 | « $Z \in M$ » for $Z \in M'$. | — | — |
| 14.86 | 130 | $y'$ for $y_y = i'^*_y(y')$. | — | — |

## 15

Statements of folder 15 found false, incomplete or mis-written; nothing here is checked in Lean
yet. Numbers are those of [chapter 6](chapter-6-arithmetic-theory.md).

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| 15.3 | 4 | $\Gamma$ defined by integrality and $\nu \ge 0$ is a monoid (effective motives). | — | The group of Weil $p$-numbers. |
| 15.5 | 4 | $i|\mu_2 : \mu_2 \to H^0$ cannot split $H \to \mu_2$. | — | $i|\mu_2 : \mu_2 \to H$, a section of $H \to \mu_2$. |
| 15.9 | 10 | « on connaît $\xi$ » from its local components. | — | Needs $\text{Ш}^2(\mathbb{Q}, H^0) = 0$. |
| 15.18 | 16 | $\mathcal{O}\mathcal{O}' \subset K$. | — | $\subset E$. |
| 15.20 | 17 | Strictly Deuring categories ↔ « $\mathrm{Br}(K)$ ». | — | ↔ isomorphism classes of central simple algebras (class and degree). |
| 15.22 | 18 | $\mathrm{Brd} = \pi_1$, $\mathcal{O}^{\natural *} = \pi_0$. | — | $\pi_0$ and $\pi_1$ exchanged. |
| 15.36 | 29 | Local case: $\pi_0 = 1$. | — | Only when $E$ is unramified; else $\mathbb{Z}/e$ (p. 69). |
| 15.42 | 39 | « $= H^1(\mathbb{Z}_p, \mu_2)$ ». | — | $H^1(\mathbb{Q}_p, \mu_2) = \mathbb{Z}_p^*/\mathbb{Z}_p^{*2} \times \mathbb{Z}/2$, split. |
| 15.46 | 45 | $\mathbb{F}_p[T]/\Phi_{p^n-1}(T)$ « $= \mathbb{F}_{p^n}$ ». | — | A product of $\varphi(p^n-1)/n$ fields $\mathbb{F}_{p^n}$ (e.g. $\Phi_{15} = (T^4+T+1)(T^4+T^3+1)$ over $\mathbb{F}_2$). |
| 15.51 | 55 | « $R$ l'anneau des entiers de $\mathbb{Q}[T]/(T^2+p)$ ». | — | $\mathbb{Z}[\sqrt{-p}]$, the ring of integers only when $-p \equiv 2, 3 \bmod 4$; $F^2 + p = 0$ needs $p \ge 5$. |
| 15.57 | 65 | « si $\mathrm{Brdt}(A) = 0$ ». | — | $\mathrm{Pic}(A)$; no hypothesis needed for the stabiliser. |
| 15.60 | 69 | $j = 0 \leftrightarrow \mathbb{Z}/4$, $j = 12^3 \leftrightarrow \mathbb{Z}/6$ (both transcriptions). | — | $j = 1728 \leftrightarrow \mathbb{Z}/4$, $j = 0 \leftrightarrow \mathbb{Z}/6$ ($p \ne 2, 3$). |
| 15.68 | 83 | $\varphi(u)\varphi(u)' = \varepsilon(u)$. | — | $\varepsilon(u)^w$ for $E$ of weight $w$. |
| 15.69 | 85 | The $L_i$ all CM. | — | CM or totally real with trivial involution. |
| 15.71 | 89 | c) stable under $\otimes$, $\oplus$, subobjects. | — | And under duals. |
| 15.75 | 93 | Real Weil numbers $(q^{1/2})^i$. | — | $\pm(q^{1/2})^i$. |
| 15.77 | 95 | Proof concludes divisor $h(\mathfrak{p} - \mathfrak{p}')$, computes $2h$. | — | $2h(\mathfrak{p} - \mathfrak{p}')$ (the statement allows any $h$). |
| 15.79 | 97 | $\lambda \in K$. | — | $\lambda \in L$. |
| 15.80 | 99 | Struck 4): $v_{\mathfrak{p}}(\lambda) + v_{\mathfrak{p}'}(\lambda) = in/2$. | — | $in$. |
| 15.82 | 101 | $M(q) \simeq \mathbb{Z} \times M^\circ(q)$ « si $q$ … pair ». | — | For every $q$. |
| 15.89 | 109 | $M_0(q)/\mathrm{tors} \simeq (\mathbb{Z}^{\mathcal{P}})'$. | — | A subgroup of finite index (p. 97); equality fails in general (p. 113). |
| 15.96 | 118 | $\varepsilon = \mathrm{pr}_2$, $j = j_1^2$. | — | $\chi = \mathrm{pr}_2$, $\varepsilon = \chi^2$. |
| 15.106 | 130 | $Q \in \mathbb{Q}^*$. | — | $Q > 0$ (all conditions fail for $Q < 0$). |
| 15.107 | 132 | $\lambda\bar\lambda = Q$. | — | $Q^i$. |
| 15.113 | 141 | $[K_0 : K] = r$. | — | $[K_0 : \mathbb{Q}] = r$. |
| 15.127 | 158 | $\mathrm{Gal}^{\mathrm{ab}}$ an extension of $\mathrm{Pic}(A)$ by $\underline{A}^*(\widehat{\mathbb{Z}})/E^\circ$. | — | Of the narrow class group by $\underline{A}^*(\widehat{\mathbb{Z}})/\overline{E^\circ}$. |
| 15.134 | 172 | $\mathbb{H}^i(\operatorname{Spec}\mathbb{Z}, \mathbb{Q}(n)) \simeq \mathbb{H}^i(U, \mathbb{Q}(n))$ for $n \ne 0$. | — | $n \ne 1$ (as p. 173). |
| 15.153 | 204 | Level-$\rho$ part $= \xi_{\mathbb{Q}} \cap F^\rho \cap f_\infty F^\rho$ (Hodge's 1950 form). | — | The largest rational sub-Hodge structure in $F^\rho$ (Grothendieck 1969). |
| 15.154 | 206 | Distinct places give non-isomorphic integral fibre functors. | — | His own margin: « faux, cf. groupoïde fondamental sur $\mathbb{Z}$ ». |
| — | 167 | « Unités » (another hand): $[K : K'] = 2$ written while the degree is set to $p \ge 2$; « $0 \ge r_1 + 2r'_2$ ». | — | The statement is true. |

## 16

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| [16.8](chapter-7-hard-lefschetz.md) | 16, 8–9 | Théorème (v), and « donc l'unicité des $\pi_i$ » of p. 8: the $\pi_i$ are not the only family of $\mathcal{E}$ satisfying (1.1) and (1.3); in $\Phi_0$ for $n = 1$, $\pi'_0 = \pi_0 + \pi_1$, $\pi'_1 = 0$, $\pi'_2 = \pi_2$ has the same homogeneous elements. | `seule_famille_fausse` | Unique among the gradings for which $L$ satisfies (6.3) (`unicite_lefschetz`), or for which $(3.1)$, $(3.2)$ hold (`unicite_projecteurs`). |
| [16.10](chapter-7-hard-lefschetz.md) | 16, 12 | « (iv) implique (ii) » (marked « Démonstration à fournir »): all $\pi_{i,\alpha}$ in $\mathcal{E}$ does not give the inverses of $L^{n-i}$ in $\mathcal{E}$. | `reciproque_trois_un_fausse` | The $\pi_i$ do lie in $\mathcal{E}$ (`projecteurs_mem_of_primitifs`); (iii) ⇔ (i) needs $\Lambda \in \mathcal{E}$ (`lefschetz_iff_pseudoInverse`). |
| [16.13](chapter-7-hard-lefschetz.md) | 16, 13 | Over $\mathbb{Z}$, for $n \ge 2$, the exterior model does not satisfy (6.1), and the contraction $\Lambda_0$ is not the pseudo-inverse of (6.15) ($\Lambda_0L_0(1) = n$). | `L₀_pow_ne_vol`, `lambda0_L0_un_ne_un` | Over $\mathbb{Q}$, with $\Lambda_0$ in the sense of (6.15) (the reading's; not formalised). |
| [16.14](chapter-7-hard-lefschetz.md) | 16, 14 | $\Phi_0 = \mathbb{Z}[L_0, \Lambda_0]$ cannot contain the $\varphi^{\beta,\alpha}_i$ for $n \ge 2$ (they involve the $\pi_{i,\alpha}$); the range $\alpha, \beta \le 2n - i$ adds zero elements ($L^\beta P^i = 0$ for $\beta > n - i$). | `DecompositionPrimitive.pow_mul_eq_zero` | The ring given by the basis $\varphi^{\beta,\alpha}_i$, $\alpha, \beta \le n - i$, and the table (`HomPhi0`, `proposition_page_14`). |
| [16.16](chapter-7-hard-lefschetz.md) | 16, 16 | First sentence: the $\pi_i$ are not determined by the graded ring through (1.1) and (1.3) (as p. 9 (v); $\mathcal{E} = \Phi_0$, $n = 1$, $u = \mathrm{id}$). The existence criterion $(w_iL^{n-i} - 1)\pi_{2n-i} = 0$ asks $L^{n-i}$ to be injective on $M^{2n-i}$; it fails in $\Phi_0$ for $n = 1$, where $L$ is Lefschetz. | `seule_famille_fausse`, `cor_page_16_tel_quel` | Unique among the gradings admitting such a $u$ (`unicite_lefschetz`); the two conditions of $(6.3)_i$ (`proposition_page_14`). |
| [16.39](chapter-7-hard-lefschetz.md) | 16, 39 | $\varphi_*p^{i,j}_Y\varphi^*$ is not a projector; his margin « $L$ ? » asks for an operator. | — | $\varphi_*p^{i,j}_Y\Lambda_Y\varphi^* = p^{i,j+1}_X$ for $i + j < n - 1$ (Book II's range; checked by hand; false for $i + j = n - 1$, and with $L_Y$ it is not a projector). |
| [16.43](chapter-7-hard-lefschetz.md) | 16, 47 | (a) ⇒ (b), i.e. $D(X)$ ⇒ rational characteristic polynomials, is « sketched already » and not on these leaves. | — | (b) ⇒ $C(X)$ holds (`inverse_Lefschetz_algebrique`). |
| [16.47](chapter-7-hard-lefschetz.md) | 16, 49 | « $C_\chi(Y)$ trivially implies $A''$, take $y = \Lambda_Y\varphi^+(x)$ »: by (5), $\varphi_*\Lambda_Y\varphi^*x = x - \sum_ip^X_ix$, which in the critical degree misses the component of $x$ on $L_XP^{n-1}(X)$. | `formule_encadree_q` | $y = \varphi^*\Lambda_Xx$, under $C(X)$; $A^0(X) \Rightarrow A''^0(X)$ for $n$ odd (`aDoublePrimeZero_odd_of_aZero`). |
| [16.48](chapter-7-hard-lefschetz.md) | 16, 49 | Factoring the critical operator through $Y$ does not by itself give $A^0$ from $A'^0 + A''^0$ (a linear-algebra model, not a variety). | `odd_step_fails_without_splitting` | $n$ odd: with the splitting of $Z(Y)$ along $\operatorname{Im}\varphi^* \oplus \operatorname{Ker}\varphi_*$ (`aZero_odd_iff`); $n$ even: with $A''$ in the next degree and $A^0(Y)$ (`aZero_even_of`). |
| [16.50](chapter-7-hard-lefschetz.md) | 16, 52 | « $\zeta^{n-k}T_k$ est nul sur $H^j$, $j \neq k$ » does not follow: $T_k$ keeps the band $[k, 2n-k]$. The Lemme itself is true. | — | Proof by homogeneous components, transposition and no. 5 (`lemme_page_50`). |

## 18

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| [18.3](chapter-8-hodge-theory.md) | 18, 8 | $\mathrm{Gr}^W_i(\mathcal{E}(-1)) \simeq (\mathrm{Gr}^W_i\mathcal{E})(-1)$ has the right side of weight $i + 2$. | — | $(\mathrm{Gr}^W_{i-2}\mathcal{E})(-1)$. |
| [18.22](chapter-8-hodge-theory.md) | 18, 34 | $H^*(X(\mathbb{R}), \mathbb{Q}) = V^f$ fails for $X = \mathbb{P}^1_\mathbb{R}$ (checked by hand). | — | $V^f = H^*(X(\mathbb{C})/\mathrm{conj}, \mathbb{Q})$, as on p. 39 (Book II's margin). |
| [18.25](chapter-8-hodge-theory.md) | 18, 35 | $f_\infty = 1$ does not force $M$ generated by even Tate twists: $\mathbb{Q}(-1) \otimes \varepsilon$ (finding `18-real-frobenius-trivial-converse`, by hand). | — | $M$ generated by the $\mathbb{Q}(-n) \otimes \varepsilon^n$. |
| [18.28](chapter-8-hodge-theory.md) | 18, 37 | Same: $f_{\infty M} = \mathrm{id}$ without $M$ a sum of powers of $\mathbb{Q}(2)$. | — | As for 18.25. |
| [18.33](chapter-8-hodge-theory.md) | 18, 44 | The bound $5$ for $C \times C'$ is below the period count $6$ over $k(\pi)$. | — | — |
