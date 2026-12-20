# Chapter 8 — Motives and Hodge theory (folder 18)

*Motifs et théorie de Hodge*: handwritten notes, undated (the archive gives « à partir de
1969 – vers 1972 »), folder 18 (61 leaves; 36 in his hand, the rest foreign typescripts used as
paper). Lean: `Grothendieck/AlgebraicGeometry/Folder18.lean`,
`Grothendieck/AlgebraicGeometry/Folder18Coboundary.lean`.
[Back to the register](README.md).

## 1. What the chapter does

Five runs, each opened by a cover in his hand, on one question: how the realisations of a motive
(Betti, de Rham, Hodge, $\ell$-adic, crystalline) are compared, and what the comparisons cost in
periods. Pages 4–8: two parallel lists of conjectural descriptions of motives (over a number
field, and for $p$-divisible groups over a local field), an extension with two splittings, and the
Tate twist of mixed Hodge structures. Pages 10–12: the comparisons as torsors $P$, $P'$, $P''$, the
transcendence conjecture $\deg\mathrm{tr}\, k(g_0) = \dim G - 1$ (today Grothendieck's period
conjecture), and three questions on elliptic curves. Pages 14–28: the analytic and topological
fundamental classes differ by $(2i\pi)^p$, for cycles, proper maps and correspondences; over a
field abstractly isomorphic to $\mathbb{C}$ the choice is that of $\sqrt{-1}$. Pages 31–40: real
Hodge theory, the real Frobenius $f_\infty$, the period torsor of a motive over $\mathbb{R}$ as the
form of $G$ twisted by $f_\infty$, and a Hodge decomposition for each archimedean topology. Pages
42–61: lattices $M^\mathbb{Z}_v$ at the places of $k$, a transcendence bound $(n-1)\dim G$, the
strengthened Tate conjecture, and a Galois 1-cocycle $\varphi_v : \mathrm{Gal}(k/k_0) \to G(k)$
whose change of place is a coboundary (p. 61).

Mathlib has Weierstrass $\wp$ and period pairs, algebraic independence, group actions and
group cohomology in low degree; it has no motives, no Hodge structures, no comparison
isomorphisms, no Mumford–Tate groups. Only two things are in Lean: the elliptic case of the period
conjecture, as a statement (p. 12), and the group-theoretic content of the cocycle and coboundary
of pp. 56 and 61. Most of the folder is conjectural or rests on the theory of motives; its
computations (pp. 14–40) are classical Hodge theory, not formalised.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| $T_B$, $T_{DR}$, $T_{Hdg}$; Betti( ), DR( ) | fibre functors (realisations) | — |
| $G$, $G_{M,\xi_0}$, $\mathrm{Aut}_\otimes(T_B)$ | motivic Galois (Mumford–Tate) group | the group `A` of `Folder18Coboundary.lean` |
| $P = \mathrm{Isom}(T_B \otimes k, T_{DR})$, $P'$, $P''$ | period torsors | — |
| $G''$ (ours), $G^{u}$ (Book II) (p. 11) | the group of dimension $\dim G - 1$ | — |
| $P_{\mathrm{top}}$, $P_{\mathrm{an}}$, $P_{\mathrm{alg}}$, $a^p(X)$ | cycle class maps, cycles of codim. $p$ | — |
| $\xi = \xi_K$ (pp. 26–28) | integral Betti functor over $K \simeq \mathbb{C}$ | — |
| $f_\mathbb{R} = f_\infty$ | real Frobenius $F_\infty$ | — |
| $S_\mathbb{R}$, $U_\mathbb{R}$, $i = j$ | Deligne torus, its circle, $h : S \to G_\mathbb{R}$ | — |
| $\varepsilon$ (p. 35) | character of $G$ on the Tate motive | — |
| $W$, « Betti tordu » (p. 34) | twisted Betti subspace | — |
| $M^\mathbb{Z}_v$, $M^{\mathbb{A}_\mathbb{C}}$, $G(\mathbb{A}_\mathbb{C})$ | lattice at a place, adelic module | — |
| $\varphi_v$, $\psi_v = \varphi_v^{-1}$ (p. 56) | Galois 1-cocycle (his convention) | `IsCocycle`, `IsCocycleStd` |
| $\varphi_w(\sigma) = g^\sigma_\infty\varphi_v(\sigma)g_\infty^{-1}$ (p. 61) | coboundary | `Cohomologous` |
| periods and quasi-periods of an elliptic curve | $\omega_1, \omega_2, \eta_1, \eta_2$ | `PeriodPair`, `eta₁`, `eta₂`, `HasCM` |

## 3. Results, in the order of the pages

Our transcription is `transcripts/18/batch-0{1,2,3,4}.fr.tex`; the second transcription is
Book II (scan = page + 1, checked on pp. 12 and 35). The modernised reading is
`transcripts/18/18.modern.tex`. The folder has few labels: a statement here is a labelled one
(Conjecture, Corollaire, Question, Remarque, Lemme), a boxed formula, or an assertion he sets out
as a result.

**18.1 — Descriptions conjecturales (p. 4).** Six conjectural descriptions of the category of
motives over a number field (double lattice Betti–de Rham, Betti–Hodge, Hodge structure,
Betti–Gauss–Manin, Betti–Tate, filtered crystalline de Rham), and four for $p$-divisible groups
(« pseudo-motifs ») over a local field (Hodge structure, double lattice Tate–Hodge, $\ell$-adic
Galois module, filtered crystal with $\sigma$-semilinear action), closing on « Pourquoi remplacer
1', 4' ?? ».
**Lean:** none. Status: *conjecture* (a programme of conjectural descriptions, not precise
statements). For $p$-divisible groups the comparison is today $p$-adic Hodge theory; step 10
records what is settled.

**18.2 — Two splittings of an extension (p. 5).** For $1 \to G'(\mathbb{Q}) \to E \to \pi \to 1$
with splittings $\sigma_1$, $\sigma_2$ corrected by $u : \pi \to G(\mathbb{Q}_p)$ and $j_2\chi$:
$\sigma_1(\gamma)^{-1}\sigma_2(\gamma) = u(\gamma)\, j_2(\chi(\gamma^{-1}))$; on $\ker\chi$ this is
$u$; $\ker u = \{\chi = 1, \varphi = 1\}$; $\Pi_1 = \pi/\ker u$.
**Lean:** none. Status: *reading to check*. Two arrow labels ($p$, $j_1$) and most of the prose are
doubtful in ours; the setting is not recoverable from the leaf.

**18.3 — Twist de Tate sur structures de Hodge mixtes (p. 8).** $W_i(\mathcal{E}(-1)) =
W_{i-2}(\mathcal{E})$, $F^i(\mathcal{E}(-1)) = F^{i-1}(\mathcal{E})$; $\mathrm{Gr}^W_i$ of the twist
is the twist of $\mathrm{Gr}^W_i$; the general twist by $W_{i+2n}$, $F^{i+n}$.
**Lean:** none. Status: *reading to check*. The general twist is « $\mathcal{E}(-n)$ » in ours
(wrong sign; the reading calls it a slip of the leaf) and « $\mathcal{E}(n)$ » in Book II (right
sign). The $\mathrm{Gr}$ formula as written in both has the right side of weight $i + 2$; $\mathrm{Gr}^W_{i-2}$ is
meant (the reading's correction).

**18.4 — Three torsors (p. 10).** $P = \mathrm{Isom}(T_B \otimes k, T_{DR})$, $P' =
\mathrm{Isom}(T_{DR}, T_{Hdg})$, $P'' = \mathrm{Isom}(T_{Hdg}, T_B \otimes k)$, composition maps
$P \times P' \to P''$ and cyclically, $\beta\alpha = \gamma^{-1}$, $\gamma\beta = \alpha^{-1}$,
$\alpha\gamma = \beta^{-1}$; $\mathrm{Big} \to \mathrm{Fil}$ is a torsor under a unipotent group;
$U' \subset B' \subset G'$, $B'/U' \simeq L'$ with a central $G_m$.
**Lean:** none. Status: *ready*. Standard (splittings of a filtration form a torsor under its
unipotent radical).

**18.5 — Conjecture (p. 11).** For $k$ suitable (Book II: « pré-minimal pour $M$ »),
$\deg\mathrm{tr}\, k(g_0) = \dim G''$ $(= \dim G - 1)$, i.e. $g_0$ is a generic point. It
« contains Schneider's theorem » for elliptic curves without complex multiplication, the
transcendence degree being $3$, the only relation being Legendre's (Book II reads
$\omega'_1\eta'_2 - \omega'_2\eta'_1 = 1$ for the normalised periods).
**Lean:** none. Status: *conjecture*: Grothendieck's period conjecture (in the form « transcendence
degree of the periods = dimension of the motivic Galois group », the $-1$ coming from $2i\pi$
counted apart). Open in general; for an elliptic curve with complex multiplication it holds
(Chudnovsky, as cited in `Folder18.lean`). The whole leaf is crossed by two diagonals; Book II
reads it as struck throughout and much more fully than ours.

**18.6 — Corollaire (p. 11).** $G''$ is the algebraic group generated by $g_0$ (Book II: if $G$
connected, $G^u$ is the $k$-group generated by $g_0$, and $G$ by $g_0$ and the homotheties).
**Lean:** none. Status: *conjecture* (follows from 18.5).

**18.7 — Question a) (p. 12).** For an elliptic curve $C$ over $\overline{\mathbb{Q}}$ with
motivic group $G$ ($GL_2$, or the torus of the CM field) and $g \in G(\mathbb{C})/G(\overline{
\mathbb{Q}})$ the Betti–de Rham comparison: does $\mathbb{Q}(g)$ have transcendence degree $\dim
G$ ($4$, or $2$)?
**Lean:** `EllipticPeriodConjecture`, `HasCM` in `Grothendieck/AlgebraicGeometry/Folder18.lean`
(with `eta₁`, `eta₂`). Status: *conjecture*. Stated, not proved: for a lattice with algebraic
$g_2$, $g_3$ and no CM, $\omega_1, \omega_2, \eta_1, \eta_2$ algebraically independent over
$\mathbb{Q}$ (Bost–Charles 2016, Conj. 2.12, as cited). Lean states only the non-CM case, and in
terms of periods and quasi-periods rather than the point $g$; the CM case (degree 2) is known
(Chudnovsky 1976, cited in the file, not checked here). Lean adds nothing to the page but this
translation. The convergence of the Weierstrass $\zeta$-series is not proved in Lean.

**18.8 — Question b) (p. 12).** If $T$ is the locus of $g$ over $\overline{\mathbb{Q}}$
(translated to contain $e$) and $H$ the group it generates, is $H = G$?
**Lean:** none. Status: *conjecture* (part of the period conjecture for $C$).

**18.9 — Question c), and the margin (p. 12).** Is the period $h \in \mathbb{C}/\overline{\mathbb{Q}}$
splitting the de Rham filtration (via Hodge theory) transcendental when $C$ has no CM? Margin: with
CM, $h \in \overline{\mathbb{Q}}$ always.
**Lean:** none. Status: *conjecture*. The margin is right (with CM the Hodge decomposition is the
eigenspace decomposition of the CM action, defined over $\overline{\mathbb{Q}}$; checked by hand).

**18.10 — Analytic and topological fundamental classes (pp. 14–16).** For $Y \subset X$ of
codimension $p$, reduction to $Y$ a point by a transverse section, the residue
$df_1 \wedge \cdots \wedge df_p / f_1\cdots f_p$; for $p = 1$, $\lambda = \int_C dz/z = 2i\pi$;
boxed: $P_{\mathrm{an}}(\frac{1}{2i\pi}1_Y) = P_{\mathrm{top}}(1_Y)$.
**Lean:** none. Status: *ready*. Classical; the computation is on the page.

**18.11 — Ex. (Book II « Cor. ») (p. 16).** The square $H^i(Y) \to H^{i+p}(X)$ comparing
$P_{\mathrm{top}}$ and $P_{\mathrm{an}}$ commutes with the factor $1/(2i\pi)^p$ (Book II: « Il est
commutatif »).
**Lean:** none. Status: *ready*. The degree $i + p$ is written in both transcriptions; the Gysin
map of a codimension-$p$ subvariety raises degree by $2p$ (Divergence 2).

**18.12 — $P^{(p)}_\sigma = (2i\pi)^{-p}P_{\mathrm{alg}}$ (p. 18).** Over $k$ abstractly
isomorphic to $\mathbb{C}$, $P_{\mathrm{alg}} : a^p(X) \to H^{2p}(X, \Omega^\bullet_X)$ needs no
choice, $P^{(p)}_\sigma$ depends on $\sigma : k \simeq \mathbb{C}$, and $P^{(p)}_\sigma =
(1/2i\pi)^pP_{\mathrm{alg}}$.
**Lean:** none. Status: *ready*.

**18.13 — The boxed square of p. 20, and N.B.** $a^i(X) \to H^{2i}(X, \mathbb{Z})$ against
$(1/2i\pi)^pP_{\mathrm{an}}$; the analytic direct image does not carry integral classes to integral
classes without the factor $1/(2i\pi)^p$.
**Lean:** none. Status: *ready*. The exponent $p$ in the box should be $i$ (Divergence 3).

**18.14 — Proper morphisms (p. 22, boxed).** For $f : X \to Y$ proper of relative codimension $p$,
$f^{\mathrm{top}}_*$ on $H^*(\ ,\mathbb{C})$ corresponds to $(1/(2i\pi)^p)f^{\mathrm{an}}_*$ on
$H^*(\ ,\Omega^\bullet)$.
**Lean:** none. Status: *ready*. Degrees ($2i \to 2i - 2p$) doubtful in ours.

**18.15 — Correspondences (p. 24, boxed).** For $\xi \in a^n(X \times Y)$, $\xi(x) =
\mathrm{pr}^{\mathrm{top}}_{2*}(\mathrm{pr}^*_1(x)P_{\mathrm{top}}(\xi))$ with $P_{\mathrm{top}}(\xi)
= (1/2i\pi)^nP_{\mathrm{alg}}(\xi)$; the canonical isomorphism $\xi(H^i(X,\mathbb{Q}(0)))
\otimes \mathbb{C} \to H^i(X, \Omega^*_X)$ is functorial for correspondences (« Ouf ! »).
**Lean:** none. Status: *ready*.

**18.16 — $K \simeq \mathbb{C}$, no isomorphism chosen (p. 26).** The functor $\xi_K$ with values
in $\mathbb{Z}$-modules, $\xi \otimes \mathbb{Z}_\ell \simeq \xi_\ell$, $\xi \otimes K \simeq
\xi_K$; $\xi(H^2(\mathbb{P}^1, \mathbb{Z}(0))) = \xi(\mathbb{Z}(-1)) \simeq \mathbb{Z}$, not
canonically; the choice amounts to an orientation of $\mathbb{P}^1_K$, i.e. a square root of $-1$
in $K$.
**Lean:** none. Status: *ready*.

**18.17 — $\alpha_\infty(u) = \frac{1}{2\sqrt{-1}\pi}v$; $K \simeq \mathbb{R}$ (p. 28).** With
the choice made, the formula against the canonical generator $v$ of $H^2(\mathbb{P}^1,
\Omega^1)$; for $K \simeq \mathbb{R}$ a functor to $\mathbb{Z}$-modules with action of
$\mathbb{Z}/2\mathbb{Z}$, lattices in $\prod_\ell M_\ell \times M_{\infty\mathbb{C}}$.
**Lean:** none. Status: *ready*.

**18.18 — Betti$(M)_K \simeq$ DR$(M)$ (p. 31).** For $K$ topological $\simeq \mathbb{C}$ and $M$ a
motive over $K$: canonical $\otimes$-isomorphism Betti$(M)_K \simeq DR(M)$; a real structure on
$DR(M)$; with the Hodge filtration it splits into a bigrading.
**Lean:** none. Status: *ready*. Classical Hodge theory.

**18.19 — Independence of $u$; $\sigma$ and $\tau$ commute (p. 32).** The bigrading obtained by
transport of structure does not depend on $u : K \simeq \mathbb{C}$ (replacing $u$ by $\bar u$
does not replace it by the symmetric one); for $K_0 = \mathbb{R}$, $DR(M)_K = DR(M_K)$ has two
$\mathbb{R}$-structures, $\sigma$ (not respecting the filtration) and $\tau$ (respecting it); they
commute and $\sigma\tau = \tau\sigma = f_\mathbb{R}$.
**Lean:** none. Status: *ready*. Both transcriptions read « ne dépend pas » (ours partly
illegible); the modernised reading says « dépend » (Divergence 5).

**18.20 — The real Frobenius (p. 33).** A motive over $\mathbb{R}$ defines a Hodge structure $V$
and a real antilinear automorphism of $V_K$ exchanging the filtration and its opposite: the
« Frobenius réel » $f_\mathbb{R} \in G(\mathbb{Q})$, of order 2, whose image generates
$G/G^0$, with $f_\mathbb{R}\, i(\lambda) f_\mathbb{R}^{-1} = i(\lambda')$, hence $=
i(\lambda^{-1})$ on $U_\mathbb{R}$.
**Lean:** none. Status: *ready*.

**18.21 — Full faithfulness (p. 33).** The functor $M \mapsto$ (Hodge structure, $f_\mathbb{R}$)
is fully faithful (« … des conj. de Hodge », partly illegible).
**Lean:** none. Status: *conjecture*: it depends on the Hodge conjecture (for motives over
$\mathbb{R}$), which is open.

**18.22 — The twisted Betti subspace (p. 34).** The elements $z = x + iy$ ($fx = x$, $fy = -y$) of
$DR(M)_K$ form $W$, the « sous-espace de Betti tordu »; $H^*(X(\mathbb{R}), \mathbb{Q}) = V \cap
W = V^f$; $W$ is a second fibre functor, deduced from the first by twisting by the cocycle of
$f_\mathbb{R}$.
**Lean:** none. Status: *suspect*. As written, $H^*(X(\mathbb{R}), \mathbb{Q}) = V^f$ fails: for
$X = \mathbb{P}^1_\mathbb{R}$, $V^f = H^0 = \mathbb{Q}$ (conjugation reverses the orientation of
$\mathbb{P}^1(\mathbb{C})$) while $X(\mathbb{R})$ is a circle; $V^f$ is the cohomology of the
quotient $X(\mathbb{C})/\mathrm{conj}$, as the margin of p. 39 says in Book II's reading (checked
by hand). Both transcriptions read $X(\mathbb{R})$. Book II adds that the isomorphism $V \simeq W$
is not compatible with $\otimes$ and that the two functors may not be isomorphic as
$\otimes$-functors.

**18.23 — $\bar\alpha = f_\infty\alpha$ (p. 35).** Hence $f_\infty = 1 \iff \alpha \in
P(\mathbb{R}) \iff \mathbb{R}(\alpha) = \mathbb{R}$.
**Lean:** none. Status: *ready*.

**18.24 — $\varepsilon(f_\infty) = -1$ (p. 35, boxed twice).** So $f_\infty \neq 1$ and
$\mathbb{R}(\alpha) = \mathbb{C}$ when $M$ contains the Tate motive.
**Lean:** none. Status: *ready*. Complex conjugation acts by $-1$ on $\mathbb{Q}(1)$. Our first
pass read $\varepsilon(f_\infty)\varepsilon(f_\infty) = -1$; the revision and Book II read one factor.

**18.25 — The boxed chain (p. 35).** $(f_\infty = 1) \iff (\mathbb{R}(\alpha) = \mathbb{R}) \iff
M$ is generated by the $\mathbb{Q}(-2n)$ $\iff G \simeq G_m$ or $\{e\}$, « moyennant conj. de
Hodge ».
**Lean:** none. Status: *suspect*. The edition's findings list it as refuted
(`18-real-frobenius-trivial-converse`), by a hand counterexample: $H^2$ of $\mathbb{P}^1_\mathbb{C}$
viewed over $\mathbb{R}$ contains $\mathbb{Q}(-1) \otimes \varepsilon$ ($\varepsilon$ the sign
Artin motive), on which $F_\infty = +1$, and which is not generated by even Tate twists. No Lean
counterexample, hence not *refuted* here. The first equivalence and « $f_\infty = 1 \Rightarrow G
\in \{G_m, e\}$ » (granting the Hodge conjecture) are not contested; the corrected class is
generated by the $\mathbb{Q}(-n) \otimes \varepsilon^n$. The p. 35 margin (« $\mathbb{Q}$ tordu et
… $\mathbb{Q}(2)$ ») may reach for the correction.

**18.26 — Motifs sur $\mathbb{R}$ (p. 36).** $f_\infty \in G(\mathbb{Q})$ (boxed),
$f_\infty^2 = 1$; $\tau_M = (f_\infty)_M\sigma_M = \sigma_M(f_\infty)_M$; the torsor $P =
\mathrm{Isom}_\otimes(T_B \otimes \mathbb{R}, T_{DR})$ over $G_\mathbb{R}$ is that of the 1-cocycle
on $\mathbb{Z}/2\mathbb{Z}$ with value $f_\infty$; the twisted form is $\mathrm{int}(f_\infty)
\times \sigma_\mathbb{C}$; boxed $f_\infty j(\lambda) f_\infty^{-1} = j(\lambda')$.
**Lean:** none. Status: *ready*.

**18.27 — $\mathbb{R}(\gamma) = \mathbb{R}(\alpha)$ (p. 37).** Since $\beta \in Q(\mathbb{R})$,
$\mathbb{R}(\gamma) = \mathbb{R}(\beta, \gamma) = \mathbb{R}(\beta, \alpha) = \mathbb{R}(\alpha)$,
equal to $\mathbb{C}$ outside the exceptional case.
**Lean:** none. Status: *ready*. « The exceptional case » is that of 18.25, which needs the
correction.

**18.28 — Remarque (p. 37).** $f_{\infty M} = \mathrm{id}_M$ only if $M$ is a sum of tensor powers
of $\mathbb{Q}(2)$.
**Lean:** none. Status: *suspect*. Same counterexample as 18.25 ($\mathbb{Q}(-1) \otimes
\varepsilon$); same finding. The struck computation below it (normaliser of $\{C, C^{-1}\}$) is not
in the count.

**18.29 — Independence of $u$, $K \simeq \mathbb{C}$ (p. 38).** $H^*(X_{\mathrm{top}}, K) \to
H^*(X)$ does not depend on $u : K \simeq \mathbb{C}$; hence $H^*(X_{\mathrm{top}}, \mathbb{R})
\hookrightarrow H^*(X)$; for $X$ projective non-singular, $\varphi : \coprod H^q(X, \Omega^p_X)
\simeq H^*(X)$, compatible with the filtration, independent of $u$.
**Lean:** none. Status: *ready*.

**18.30 — $K \simeq \mathbb{R}$, descent (p. 39, boxed).** The isomorphisms over $K'$ commute
with $\pi = \mathbb{Z}/2\mathbb{Z}$ and descend; for $X$ projective non-singular over a locally
compact archimedean field, $H^{p,q}(X) = \varphi(H^q(X,\Omega^p_X)) \subset F^pH^q(X)$.
**Lean:** none. Status: *ready*. « $F^pH^q$ » for $F^pH^{p+q}$, both transcriptions (Divergence 4).

**18.31 — One decomposition per archimedean topology (p. 40).** For $K$ not topological, each
archimedean topology $T$ gives $\varphi_T$ (boxed), subspaces $H^{p,q}_T(X)$,
$H^{p,q}_T(X,\mathbb{R})$ over $\mathbb{R}_T$, and $K_r \simeq \bigcap_T\mathbb{R}_T$, the largest
totally real subfield, algebraic over $\mathbb{Q}$.
**Lean:** none. Status: *ready*. The reading restricts « $K_r$ algebraic » to $K$ algebraic; it
holds for any $K$ embeddable in $\mathbb{C}$ (a transcendental element has a non-real image under
some embedding; checked by hand).

**18.32 — Problems 1)–4) (p. 42).** Compare Betti and de Rham lattices, Betti lattices for
different topologies, real structures and splittings; Betti and $\ell$-adic; de Rham and $p$-adic
cohomology over a complete non-archimedean field; define a $p$-adic cohomology at every $p$.
**Lean:** none. Status: *conjecture* (open problems on the page). Problems 3) and 4) are today
$p$-adic Hodge theory and crystalline cohomology; step 10 gives the references.

**18.33 — $C \times C'$ (p. 44).** For non-isogenous $C$, $C'$ without CM, $G \simeq SL_2 \times
SL_2 \times G_m$ (up to isogeny, $\dim 7$), $B \simeq B(2) \times B(2) \times G_m$ ($\dim 5$), so
$K$ has transcendence degree $\le 5$ over $k(\pi)$, where $\dim G - 1 = 6$ was expected (Book II:
« et non pas égal à … 6 »); « for every embedding $k \subset \mathbb{C}$ ».
**Lean:** none. Status: *suspect*. The period conjecture predicts transcendence degree
$\dim G = 7$ for the periods of $C \times C'$, i.e. $6$ over $k(\pi)$; a bound $5$ would contradict
it unless $K$ is smaller than the period field. $K$ is not defined on the leaf.

**18.34 — The bound $(n-1)\dim G$ (pp. 46–48).** For $n$ places $v_1, \ldots, v_n$, the torsors
$P_i = \mathrm{Isom}(\xi, \xi_{v_i})$ give a point of $[(\prod P_i)/G](\widehat{\mathbb{Q}})$, a
double coset of $GL(n, \widehat{\mathbb{Z}})^n \backslash GL(n, \widehat{\mathbb{Q}})^n /
GL(n, \widehat{\mathbb{Q}})$, and the transcendence degree is $\le (n-1)d$, $d = \dim G$ (Book II:
« au lieu de $(n-1)m^2$ »).
**Lean:** none. Status: *ready*. A dimension count (finding `18-archimedean-lattice-cocycle`).

**18.35 — Conjecture de Tate renforcée (p. 48).** $\mathrm{Gal}(k/k_0) \to G(\widehat{\mathbb{Z}})$
has an image of finite index.
**Lean:** none. Status: *conjecture*: an adelic open-image (Mumford–Tate type) conjecture. Known
for elliptic curves without CM by Serre's open image theorem; open in general. Step 10 gives the
references.

**18.36 — The lemma in brackets (p. 48).** $G$ affine connected over $\mathbb{Q}$, $U$ an open
(Book II: open compact) subgroup of $G(\widehat{\mathbb{Q}})$, $P = U.a$ a coset: some element of
$P$ has all its components generic over $\mathbb{Q}$.
**Lean:** none. Status: *gap*. Stated, not proved (« Donc en admettant ce lemme », p. 50). It
holds: each $U_\ell$ is open in $G(\mathbb{Q}_\ell)$, and the countably many proper
$\overline{\mathbb{Q}}$-subvarieties have empty interior (Baire); checked by hand.

**18.37 — Modifying the places (p. 50).** Any system $v_1, \ldots, v_n$ can be modified to be
generic at every $\ell$; for generic $v_i$ the lattices $M^\mathbb{Z}_{v_i}$ are commensurable; a
converse is begun; the choice of the $\tau_i$ depends on $M$.
**Lean:** none. Status: *reading to check*. Most of the page is illegible in ours; read in part by
the revision of 4 December 2026.

**18.38 — The adelic module (p. 52).** For $k \simeq \mathbb{C}$, $M^\mathbb{Z}_v \subset
M^{\mathbb{A}_\mathbb{C}} = \prod_{\ell \le \infty}M(\ell)$; $M^\mathbb{Z}_{\sigma v} =
\dot\sigma M^\mathbb{Z}_v$ with $\dot\sigma = (\sigma_\ell, \dot\sigma_\infty)$, $\dot\sigma_\infty$
semilinear via $M_k(\infty) \simeq M_{k_0}(\infty) \otimes_{k_0} k$.
**Lean:** none. Status: *ready*.

**18.39 — $M^\mathbb{Z}_w = gM^\mathbb{Z}_v$ (p. 54).** Some $g \in G(\mathbb{A}_\mathbb{C})$,
determined modulo $G(\widehat{\mathbb{Z}})$, assuming (« pour simplifier ») the fibre functors at
$v$ and $w$ isomorphic; margin: fixing $g_\infty$ (indeterminate mod $G(\mathbb{Z})$) determines
the $g_\ell$. A first boxed map $\varphi_v$ to $G(\mathbb{A}_\mathbb{C})/G(\widehat{\mathbb{Z}})$
is struck.
**Lean:** none. Status: *ready*. The assumption is the page's.

**18.40 — The archimedean component and the cocycle (p. 56).** $\dot\sigma_\infty$ is « un élément
bien déterminé dans $G(k)$ !!! »; a canonical $\varphi_{v,\infty} : \mathrm{Gal}(k/k_0) \to G(k)$;
« on vérifie aussitôt » $\varphi_v(\tau\sigma) = {}^\tau\varphi_v(\sigma)\varphi_v(\tau)$ and
$\psi_v(\tau\sigma) = \psi_v(\tau)\,{}^\tau\psi_v(\sigma)$ for $\psi_v = \varphi_v^{-1}$.
**Lean:** `IsCocycle`, `IsCocycleStd`, `isCocycle_iff_inv` in
`Grothendieck/AlgebraicGeometry/Folder18Coboundary.lean`. Status: *partial*. Proved: the two
identities are exchanged by $\varphi \mapsto \varphi^{-1}$ (his passage to $\psi_v$). Not proved:
that $\varphi_v$ satisfies them, nor that $\dot\sigma_\infty$ lies in $G(k)$; these are taken as
hypotheses, as the page does.

**18.41 — The torsor $P_{v,k}$ (p. 58).** $\varphi$ is a 1-cocycle, hence a principal homogeneous
space $P_{v,k}$ under $G(k)$ with Galois operations, and a form $P_{v,k_0}$ over $k_0$; $P$ is the
torsor of isomorphisms between $\xi_{M,\infty}$ and $\xi^\mathbb{Z}_{M,v} \otimes k_0$.
**Lean:** none. Status: *ready*. Galois descent.

**18.42 — Genericity and Zariski density (p. 58).** « Par la conjecture », the point given on
$P_k$ is generic iff $\varphi_v$ has Zariski-dense image in $G(k)$ (margin « à vérifier / ok »,
struck).
**Lean:** none. Status: *conjecture* (rests on the period conjecture, 18.5).

**18.43 — Density in $G(\mathbb{A}_\mathbb{C})$ (p. 60).** The image of the kernel of
$\mathrm{Gal}(k/k_0) \to G(\mathbb{A}_f)$ under $\varphi_{v,\infty}$ is dense; the image of
$\varphi_v$ dominates an open subset of $G(\mathbb{A}_\mathbb{C})$.
**Lean:** none. Status: *reading to check*. Much of the page is illegible; whether the last sentence
ends on the leaf is undecided.

**18.44 — The boxed coboundary (p. 61).** For $M^\mathbb{Z}_w = gM^\mathbb{Z}_v$:
$\sigma'_* = \dot\sigma g \dot\sigma^{-1}\sigma_*g^{-1}$, $\sigma'_\ell = \sigma_\ell$, and
$\varphi_w(\sigma) = g^\sigma_\infty\varphi_v(\sigma)g_\infty^{-1}$ (« $M$-équivalents »).
**Lean:** `Cohomologous`, `isCocycle_coboundary`, `cohomologous_equivalence`, `inv_coboundary`,
`smul_eq_of_lattice`, `coboundary_eq_conj`, `not_isCocycle_conj`, `not_isCocycleStd_coboundary`
in `Grothendieck/AlgebraicGeometry/Folder18Coboundary.lean`. Status: *proved*. His computation
(`smul_eq_of_lattice`) and the fact that the box is a coboundary for the convention of p. 56
(`isCocycle_coboundary`) hold for any group with an action by automorphisms; the box is not a
coboundary for the usual convention, and the plain conjugation (the first transcription's reading)
is not one either. The geometric inputs (existence of $g$, the cocycle identity of $\varphi_v$) are
hypotheses, as on the page. The exponent $\sigma$ in the box was confirmed on the facsimile.

### Not in the count

- P. 6: a typed leaf of another text (its own pagination « 18 », §§ 7.13.10–7.13.12 on the
  specialisation of cycle classes, citing « SGA 5 IV » and « XIV 4.1 »), corrected by hand
  (finding `18-p6-foreign-typescript`). Listed outside the count, as issue #235 asks.
- P. 1: an NSF proposal inscribed « Papiers donnés à Saav[edra] ». Foreign leaves: pp. 2, 7, 15,
  17, 19, 21 (unrelated typescripts, a Bourbaki « Tribu »), 23, 25, 27, 29 (« Tribu » n° 59), 43–59
  odd (an English typescript, Bourbaki fascicles; p. 59 a plate of the $G_2$ root system). Covers
  3, 9, 13, 30, 41.
- P. 37: the struck computation in $\mathrm{Norm}_{G_\mathbb{R}}(C, C^{-1})$.
- Lean: `isCocycleStd_coboundary` (the usual coboundary, no attribute), `weierstrassZeta`.

## 4. Status table

| No. | Page | Label | Content | Assumes | Lean | Status | Notes |
|---|---|---|---|---|---|---|---|
| 18.1 | 4 | Descriptions conjecturales | realisations describing motives | — | — | conjecture | Programme. |
| 18.2 | 5 | — | two splittings, $\sigma_1^{-1}\sigma_2$ | — | — | reading to check | Labels doubtful. |
| 18.3 | 8 | Twist de Tate | twist of a mixed Hodge structure | — | — | reading to check | Sign of $n$ differs; Gr misprint. |
| 18.4 | 10 | — | torsors $P, P', P''$; Big over Fil | — | — | ready | |
| 18.5 | 11 | Conjecture | $\deg\mathrm{tr}\,k(g_0) = \dim G - 1$ | — | — | conjecture | Period conjecture; leaf struck. |
| 18.6 | 11 | Corollaire | $g_0$ generates $G''$ | 18.5 | — | conjecture | |
| 18.7 | 12 | Question a) | $\deg\mathrm{tr}\,\mathbb{Q}(g) = 4$ or $2$ | $C$ over $\overline{\mathbb{Q}}$ | `EllipticPeriodConjecture`, `HasCM` | conjecture | Statement only; non-CM case. |
| 18.8 | 12 | Question b) | locus of $g$ generates $G$ | — | — | conjecture | |
| 18.9 | 12 | Question c), N.B. | splitting period transcendental | no CM | — | conjecture | Margin (CM) right. |
| 18.10 | 14–16 | boxed | $P_{\mathrm{an}} = 2i\pi P_{\mathrm{top}}$ | — | — | ready | |
| 18.11 | 16 | Ex. | square with $(2i\pi)^{-p}$ commutes | — | — | ready | Degree $i + p$ for $i + 2p$. |
| 18.12 | 18 | — | $P^{(p)}_\sigma = (2i\pi)^{-p}P_{\mathrm{alg}}$ | $k \simeq \mathbb{C}$ | — | ready | |
| 18.13 | 20 | boxed, N.B. | integral classes need $(2i\pi)^{-p}$ | — | — | ready | Exponent $p$ for $i$. |
| 18.14 | 22 | boxed | proper morphisms | — | — | ready | |
| 18.15 | 24 | boxed | correspondences; functorial iso | — | — | ready | « Ouf ! ». |
| 18.16 | 26 | — | $\xi(\mathbb{Z}(-1)) \simeq \mathbb{Z}$ via $\sqrt{-1}$ | $K \simeq \mathbb{C}$ | — | ready | |
| 18.17 | 28 | — | $\alpha_\infty(u)$; $K \simeq \mathbb{R}$ | — | — | ready | |
| 18.18 | 31 | — | Betti$(M)_K \simeq$ DR$(M)$, bigrading | — | — | ready | |
| 18.19 | 32 | — | independence of $u$; $\sigma\tau = f_\mathbb{R}$ | — | — | ready | Reading says « dépend ». |
| 18.20 | 33 | — | real Frobenius $f_\mathbb{R}$ | motive over $\mathbb{R}$ | — | ready | |
| 18.21 | 33 | — | $M \mapsto (V, f_\mathbb{R})$ fully faithful | Hodge conj. | — | conjecture | |
| 18.22 | 34 | — | Betti tordu; $H^*(X(\mathbb{R})) = V^f$ | — | — | suspect | $\mathbb{P}^1_\mathbb{R}$. |
| 18.23 | 35 | — | $f_\infty = 1 \iff \mathbb{R}(\alpha) = \mathbb{R}$ | — | — | ready | |
| 18.24 | 35 | boxed | $\varepsilon(f_\infty) = -1$ | Tate motive in $M$ | — | ready | |
| 18.25 | 35 | boxed | $f_\infty = 1 \iff$ even Tate twists | Hodge conj. | — | suspect | Finding: refuted by hand. |
| 18.26 | 36 | Motifs sur $\mathbb{R}$, boxed | $P$ = twist of $G$ by $f_\infty$ | — | — | ready | |
| 18.27 | 37 | — | $\mathbb{R}(\gamma) = \mathbb{R}(\alpha)$ | — | — | ready | |
| 18.28 | 37 | Remarque | $f_\infty = \mathrm{id}$ ⇒ powers of $\mathbb{Q}(2)$ | — | — | suspect | Same counterexample. |
| 18.29 | 38 | — | comparison independent of $u$ | $K \simeq \mathbb{C}$ | — | ready | |
| 18.30 | 39 | boxed | $H^{p,q}(X)$ over archimedean $K$ | — | — | ready | $F^pH^{p+q}$ meant. |
| 18.31 | 40 | boxed | $\varphi_T$; $K_r$ totally real | — | — | ready | |
| 18.32 | 42 | Pbs 1)–4) | comparison problems | — | — | conjecture | 3), 4): $p$-adic theories. |
| 18.33 | 44 | — | $C \times C'$: bound 5, expected 6 | no CM | — | suspect | Contradicts the period count. |
| 18.34 | 46–48 | — | $\deg\mathrm{tr} \le (n-1)\dim G$ | — | — | ready | |
| 18.35 | 48 | conjecture de Tate renforcée | Galois image open in $G(\widehat{\mathbb{Z}})$ | — | — | conjecture | Serre for non-CM elliptic curves. |
| 18.36 | 48 | lemma (bracket) | generic element in $U.a$ | $U$ open | — | gap | True (Baire); not proved on the page. |
| 18.37 | 50 | — | generic places, commensurable lattices | 18.35, 18.36 | — | reading to check | |
| 18.38 | 52 | — | $M^\mathbb{Z}_{\sigma v} = \dot\sigma M^\mathbb{Z}_v$ | — | — | ready | |
| 18.39 | 54 | — | $M^\mathbb{Z}_w = gM^\mathbb{Z}_v$ | fibre functors isomorphic | — | ready | |
| 18.40 | 56 | — | $\varphi_{v,\infty}$; cocycle identities | — | `IsCocycle`, `IsCocycleStd`, `isCocycle_iff_inv` | partial | Identity assumed, not derived. |
| 18.41 | 58 | — | torsor $P_{v,k}$, form over $k_0$ | — | — | ready | |
| 18.42 | 58 | — | generic ⟺ Zariski-dense image | 18.5 | — | conjecture | |
| 18.43 | 60 | — | density in $G(\mathbb{A}_\mathbb{C})$ | — | — | reading to check | |
| 18.44 | 61 | boxed | change of place is a coboundary | $v$, $w$ $M$-equivalent | `Cohomologous`, `isCocycle_coboundary`, `cohomologous_equivalence`, `inv_coboundary`, `smul_eq_of_lattice`, `not_isCocycle_conj` | proved | His convention of p. 56. |

## 5. Divergences and doubts

1. **Misprint** (18.3, p. 8). $\mathrm{Gr}^W_i(\mathcal{E}(-1)) \simeq (\mathrm{Gr}^W_{i-2}
   \mathcal{E})(-1)$ is meant (both transcriptions write $i$). The sign of the general twist differs
   between the transcriptions: Book II's $\mathcal{E}(n)$ makes the leaf consistent, against the
   reading's « discordance sur le feuillet ».
2. **Misprint** (18.11, p. 16). $H^{i+p}(X)$ for $H^{i+2p}(X)$, both transcriptions. Checked by hand.
3. **Misprint** (18.13, p. 20). Exponent $p$ in a square indexed by $i$; his.
4. **Misprint** (18.30, p. 39). $F^pH^q$ for $F^pH^{p+q}$; both transcriptions.
5. **The reading** (18.19, p. 32). The modernised reading says the bigrading « dépend » of $u$;
   both transcriptions say it does not, consistently with p. 38. To correct in the reading.
6. **False** (18.22, p. 34). $H^*(X(\mathbb{R}), \mathbb{Q}) \neq V^f$ for $X = \mathbb{P}^1_\mathbb{R}$
   ($V^f = \mathbb{Q}$ in degree 0, $H^1(S^1) \neq 0$); $V^f = H^*(X(\mathbb{C})/\mathrm{conj})$, as
   p. 39's margin has it in Book II. Checked by hand.
7. **False** (18.25, 18.28, pp. 35, 37). $\mathbb{Q}(-1) \otimes \varepsilon$ over $\mathbb{R}$ has
   $F_\infty = 1$ and is not generated by even Tate twists. Finding
   `18-real-frobenius-trivial-converse` (status refuted there, by hand; no Lean). The modernised
   reading repeats the chain and needs the correction. A Lean counterexample would need motives over
   $\mathbb{R}$ (or at least the linear-algebra shadow: a $\mathbb{Z}/2$-graded Hodge structure with
   involution); not attempted.
8. **Doubt** (18.33, p. 44). The bound $5$ against the expected $6$: either the argument bounds a
   smaller field than the periods, or it contradicts the period conjecture. Not resolved.
9. **Doubt** (18.36, p. 48). Book II reads « ouvert cpt »; the lemma holds either way.
10. **Reading** (18.31, p. 40). The reading's reservation « when $K$ is algebraic over $\mathbb{Q}$ »
    is unnecessary.
11. **Lean scope** (18.7). `EllipticPeriodConjecture` states the non-CM case in the Bost–Charles
    form; the page asks a question about $\mathbb{Q}(g)$ for both cases. Nothing depends on it.
