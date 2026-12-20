# Errata — false or incomplete statements of folders 10 to 18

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
