# Review of chapter III (folder 156-3): tronçons and cuts

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `7af50892f896b676489888f185f33cc733e491a8` (origin/main)
- Register: [chapter-3-troncons.md](../chapter-3-troncons.md)
- Sources read: our transcription `transcripts/156-3/batch-01.fr.tex`, `batch-02.fr.tex` (pp. 1–40,
  whole); Book V pages `156-3_scan026`, `scan028`, `scan029`; the Lean files `Folder156_3.lean`,
  `Folder156_3Moderate.lean`. Nothing was compiled.

Working notes of 8–9 June 1986. The author closes the folder by dropping the question as an
exercise probably done long ago (p. 40).

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| U pp. 11–15 | *faithful* | Not in the count; `order_of_cuts`, `middle_iff` and the rest match pp. 14–15 (the three pieces $X_\varepsilon$ and « On gagne »). `btwLe_reading_fails` concerns the modern reading, not the page. |
| 3.1 | *faithful* | p. 11, `troncon_order_of_btw`. `Troncon` has a)–d) of p. 8 as fields (the vacuous « si $\mathcal{L}_{>a} \neq \emptyset$ » dropped). Comparability read on betweenness by density, as the page's proof says. |
| 3.2 | *faithful with remarks* | p. 13, `lemma_p13`, `lemma_p13'`. Lean takes « entre » non-strict (`BtwLe`), a weaker hypothesis than the strict « entre » of p. 12, so the Lean statement implies the page's. Both b) and c) versions, as the brace « une des deux suffit ». |
| U p. 22 | *faithful* | `DO.troncon`: the doubled origin satisfies a)–d); checked against the four fields. |
| 3.3 | *faithful with remarks* | p. 18, `PT.thm18_unique`, `PT.thm18_comps`, `PT.thm18_frontier`, `PT.union_eq_empty_iff`. « Tronçon binordonné » read as tronçon (p. 8) and moderate position read on all ends: both recorded (divergences 7, 8) and harmless (an extreme element is comparable to everything). The page gives no proof. |
| 3.4 | *faithful with remarks* | p. 19, `PT.prop19_inter`, `PT.prop19_sup`, `…_family`. The least upper bound is taken among closed moderate parts, as the family statement says (the two-part statement says « parties modérées »). The intersection for families needs a non-empty family: recorded. No proof on the page; the Book V margin's « double récurrence » is followed and cited. |
| 3.5 | *faithful with remarks* | p. 27, `PT.prop27`. Proved for the encoding `PT` (a part together with its ends). In a non-totally ordered tronçon a pseudo-tronçon's ends are not determined by its points (M1), so « $\partial(T \cap T')$ » is a statement about chosen ends; the register should say that the ends are data. |
| 3.6 | *to correct* | p. 28, `PT.Prop28`, `DO.not_prop28`, `DO.not_prop28Set`. The counterexample $T = {]-1, 0[}$, $T' = \{0'\}$ takes $a = 0$ as « $\operatorname{Sup} T$ », but in the doubled origin $]-1, 0[$ has no supremum: $0$ and $0'$ are both minimal upper bounds. The page states the Proposition « si $a = \operatorname{Sup} T$, $b = \operatorname{Inf} T'$ » (both transcriptions). With $a$, $b$ genuine supremum and infimum the Proposition, and the description of $S$ as $\{x \mid T < x < T'\}$, hold in any dense poset (hand check, M1). The refutation is valid only if $a$ is read as the upper end of a chosen closure; the real fault is the claim of p. 25 that this closure is unique. |
| 3.7 | *faithful with remarks* | p. 28, `PT.Cor1`, `DO.not_cor1`. Valid as stated: Cor. 1 assumes no supremum, and the strict minorants of $]0, 1[$ in the doubled origin, $\mathcal{L}_{<0} \cup \{0, 0'\}$, form no pseudo-tronçon. The corrected form `cor1_corrected` describes $S$ through the chosen lower end $c$, the same ambiguity as M1. |
| 3.8 | *faithful with remarks* | p. 28, `PT.Cor2`, `DO.not_cor2`. On the page « Cor 2 » is a definition (the left interstitial) followed by « on définit de même » the right one; `Cor2` formalises the dual statement that this implies. Book V reads the label as struck. Verdict as 3.7. |
| 3.9 | *faithful with remarks* | p. 29, `PT.prop29`, `PT.prop29_comps`, `PT.flag_pairwiseDisjoint`. `Ll` is the strict form « $T \subset \mathcal{L}_{<x}$, $T' \subset \mathcal{L}_{>x}$ »; the page's subscript on p. 27 is unclear but $<$ is the only form equivalent to « $\prec$ and proper position ». Stated on parts, which sidesteps M1. The rest of p. 29 (Fr, components) and pp. 30–40 have no row (M2). |

Counts: 1 faithful, 7 faithful with remarks, 1 to correct (numbered statements); the two
unlabelled lines are faithful.

## Main comments

**M1 — In a non-total tronçon a pseudo-tronçon has no well-defined ends.**
*Location:* p. 25 (margin NB: the writing $T' = T \smallsetminus \alpha$ is unique, $T$ the
smallest closed sub-tronçon containing $T'$); p. 27 (« $T$ a un plus grand élément $a$ »); 3.5–3.8.
*Observation:* in the doubled origin `DO`, $]-1, 0[ = [-1, 0] \smallsetminus \{-1, 0\} = [-1, 0']
\smallsetminus \{-1, 0'\}$: two closures, no smallest one, and no supremum. Both transcriptions read
the uniqueness claim and the hypothesis « $a = \operatorname{Sup} T$ ». So the claim of p. 25 is
false outside totally ordered tronçons, and this, not the relation $\prec$, is what makes 3.6
fail. Conversely, if $a = \sup T$ and $b = \inf T'$ exist, $T \prec T'$ gives $a \le b$ (every
$t'$ bounds $T$, so $a \le t'$), then a) ⇒ b) by density, b) ⇒ a), c) with the interstitial of
ends $a$, $b$, and $\{x \mid T < x < T'\} = [a, b]$ minus the ends lying in $T$ or $T'$: the
Proposition of p. 28 holds as the page states it.
*Evidence:* `DO.lt_iff`, `DO.not_cmp` for the two closures; the positive direction checked by hand.
*Action:* (1) add the p. 25 uniqueness claim to the register and errata as *false* (doubled
origin, two closures of $]-1, 0[$); (2) restate 3.6: « as stated, with $a$, $b$ the supremum and
infimum, true (hand check; worth a Lean statement with `IsLUB`/`IsGLB`); with $a$, $b$ the ends of a
chosen closure, false (`DO.not_prop28`), true in moderate position (`prop28_corrected`) »; the
status could become *proved* once the `IsLUB` form is in Lean; (3) in 3.5, 3.7, 3.8 say that the
encoding `PT` carries its ends as data.

**M2 — Pages 16, 19–21, 25 and 30–40 have no row.**
*Location:* chapter document, section 3.
*Observation:* labelled or plainly asserted statements left out:
- p. 16, Remarques (1): there is a largest full subcategory of tronçons with a)–c′), stable under
  reversal.
- p. 19, Ex: $[a, b] \cup_{\mathrm{mod}} [b, c] = [a, c]$, and p. 20: $\mathcal{L}$ is totally ordered
  iff $\mathcal{L}_{\le b} \cup_{\mathrm{mod}} \mathcal{L}_{\ge b} = \mathcal{L}_{\le b} \cup
  \mathcal{L}_{\ge b}$ for every $b$.
- p. 20, **Th** (partie localement fermée modérée): a least closed moderate $Z$ containing
  $C_{\mathrm{mod}}(Y, X)$, and p. 21: $C_{\mathrm{mod}}(Y, X) = C_{\mathrm{mod}}(F, Z)$. Only partly
  legible.
- p. 25, the boxed $\partial T = (\dot T \cap T) \sqcup (T \cap \partial \mathcal{L})$, and the
  uniqueness NB (M1).
- pp. 30–31: $X'$ is the largest moderate part disjoint from $X$ and in moderate position with it,
  its flag is formed of the interstitials, and $n' \in \{n-1, n, n+1\}$ with the three cases.
- pp. 31–33, « Propriétés » 1)–8) of $\mathcal{M} = \mathrm{Mod}(L)$ (involutive anti-isomorphism
  $X \mapsto X'$, closure, frontier) and the three equivalent conditions of p. 33 (rare ⇔ finite).
- pp. 34–36: 1)–7) hold for $\mathcal{M}_A$; pp. 37–38: the components of $A = X_\Phi$ are its
  $T_i$; p. 39: the Boolean algebra generated by mutually moderate parts is determined by the
  chain of their frontier points.
*Evidence:* our transcription pp. 16–40 (checked by hand).
*Action:* add rows (most as *ready* or *not formalised*), or a paragraph « pp. 30–40, not in the
count » with the reason. The Th of p. 20 is labelled and should at least have a row.

**M3 — The margin of p. 27.**
*Location:* p. 27, divergence 4, `DO.prec_not_moderate`.
*Observation:* the refutation of the margin « read as a claim » again uses $]-1, 0[$, whose
supremum does not exist; it shows that $\prec$ does not make the chosen ends comparable, which is
M1 seen once more. Reading the margin as a requirement, as our transcription does, remains the
sensible choice.
*Evidence:* `DO.prec_not_moderate` (checked by hand).
*Action:* add one sentence to divergence 4 pointing to M1.
