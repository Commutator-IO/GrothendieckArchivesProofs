# Errata — false or incomplete statements of folders 10 to 18

## 10

Found by reading only (steps 0–1 of #235); nothing here is proved in Lean yet. The number is that
of [chapter 1](chapter-1-tensor-categories.md); the status is only in the chapter.

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| 10.61 | 10, 74 | « à pente $\ge 0$ (i.e. … de pente $> 0$) »: the two inequalities disagree (both transcriptions). | — | Slopes $\ge 0$. |
| 10.64 | 10, 77–78 | The sign of $\xi$ under $\mathrm{Br}(\mathbb{Q}_p) \simeq \mathbb{Q}/\mathbb{Z}$ is not checked (« sauf erreur de signe »). | — | Depends on the convention for $\mathrm{End}(E_\lambda)$ (invariant $\pm\lambda$). |
| 10.67 | 10, 79 (margin) | $E_\lambda \otimes E_{\lambda'} \simeq E_{\lambda\lambda'}^{n}$ (ours) / $E_{\lambda,\lambda'}^{n}$ (second transcription). | — | The tensor product is isotypic of slope $\lambda + \lambda'$. |
| 10.83 | 10, 97 | « $\nu + \mu \le \alpha$ i.e. $\mu \le 0$ » concludes the opposite of what the argument needs (both transcriptions). | — | $\mu \ge 0$: $\mathfrak p = \sum_{\alpha \ge 0} \mathfrak g^\alpha$, as the page then states. |
| 10.88 | 10, 101 | The Tate motive is said to be « de rang 2 » (both transcriptions). | — | Rank 1, weight 2. |
| 10.107 | 10, 118 | Compatibility of a morphism of ⊗-functors with the unit is « peut-être conséquence formelle » of compatibility with $c$. | — | False in general (zero transformation of additive ⊗-functors); true when the component at $\mathbf 1$ is invertible. |
| 10.113 | 10, 121 | « Pas de foncteur fibre » for graded spaces with the Koszul symmetry, over any field. | — | Characteristic $\ne 2$ (in characteristic 2 the Koszul rule changes nothing). |
| 10.120 | 10, 125 | Unit condition written « $\varepsilon \in 1 + U^+ \hat\otimes U^+$ » (both transcriptions); hexagon « du style » $\sigma^{12}\sigma^{13}$, not checked. | — | $\sigma \in 1 + U^+ \hat\otimes U^+$; order of factors as for a triangular structure, to be fixed by convention. |
| 10.122 | 10, 128 | Question whether $B$ is commutative when $A$ is. | — | No: a non-trivial class of $H^2(G, k^*)$ gives a twisted group algebra (his own p. 130). |
| 10.129 | 10, 131 | « Sans doute … même résultat négatif en toute caractéristique » for graded fibre functors. | — | False: for $G = \mathbb{Z}/2$, $\sigma(1,1) = -1$ is the category of super vector spaces, with a super fibre functor. |
| 10.135 | 10, 135 | Conjecture: cocompleteness ⟺ $G$ « fini unipotent » for $G$ of finite type. | — | « Unipotent » ($\mathbb{G}_a$ is cocomplete and not finite); the margin word « unipotent » may already replace « fini unipotent ». |
| 10.141 | 10, 143 | (5) $A^u I^u(M) = M^{[G':G]}$. | — | Mackey's formula; fails for $\langle(12)\rangle \subset \mathfrak S_3$, $M$ the sign. |
| 10.146 | 10, 146 | (26) $A(u)I(u) = I(u)A(u) =$ multiplication by $[G':G]$ (both transcriptions). | — | $I(u)A(u)(\beta) = \beta \cdot I(u)(1)$ (projection formula); $A(u)I(u)$ by Mackey. |
| 10.148 | 10, 147 | (29) $A(u_{p,q})(\alpha * \beta) = \binom{p+q}{p}\alpha \boxdot \beta$; (30) $(2p)!/p!\,q!$. | — | Mackey's formula; (30) coefficient $(2p)!/(p!)^2$ as on p. 149, which is still false in general. |
| 10.150 | 10, 149 | (iii) $\frac{(2p)!}{(p!)^2}\alpha\beta = A(u_p)(\alpha * \beta)$; (iv) $T^q(\alpha)$ for $T^q(\beta)$. | — | Mackey's formula; $T^q(\beta)$. |
| 10.152 | 10, 151 | Lemme: linear forms with $\sigma^1 = \dots = \sigma^{n-1} = 0$, $\sigma^n$ given. | — | False with genuine forms ($n = 2$, $\sigma^2 = X^2$); holds with virtual families, which is all the density claim needs. |
| 10.162 | 10, 166–167 | $P(\vee \otimes 1)\Delta = P(1 \otimes \vee)\Delta = 1$. | — | $= \eta \circ \varepsilon$ (antipode axiom). |
| 10.170 | 10, 181 | $i * \check\imath$ always contains $e$. | — | Characteristic 0 (fails for $k[\mathbb{Z}/p]$ in characteristic $p$, Benson–Carlson). |
| 10.172 | 10, 183 | Representations of $k$ classified by nilpotent operators. | — | Characteristic 0 only (p. 185–186; his margin « Caractéristique 0 ? »). |
| 10.177 | 10, 187 | « $\xi^n$ combinaison des $E_1, \dots, E_n$ … celui de $E_n$ étant 1 ». | — | $E_1, \dots, E_{n+1}$, coefficient of $E_{n+1}$ equal to 1. |
| 10.178 | 10, 188 | $\xi^n = \sum_{i=1}^{n} c_{ni}E_i$, $c_{nn} = 1$; $E_5 = \xi^4 - 3\xi^2 + 5$ (both transcriptions). | — | Sum to $n+1$, $c_{n,n+1} = 1$; $E_5 = \xi^4 - 3\xi^2 + 1$. |
