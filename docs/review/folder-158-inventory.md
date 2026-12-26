# Folder 158 (*Autour des Dérivateurs*): inventory of the statements

Step 1 of [issue #414](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/414).
Folder 158 (85 pages, c. 1990–91) is transcribed in the edition (`transcripts/158/batch-01.fr.tex`
to `batch-05.fr.tex`) and read in `transcripts/158/158.modern.tex`. Pages are those of the edition
(`\page{N}`); his own paginations restart five times and are not used here.

Despite the folder's title, no page uses derivators, Kan extensions or the localisation of a
category: the folder is about « tout objet 0-connexe de X^ est 1-connexe ⇒ X cofiltrante » for
small categories. What it needs beyond Mathlib is the fundamental group of a category and
fundamental localisers (`Loc(6)`, `Loc(6a)`, `Loc(8)`, `W₀`, `W₁`, `W₂`, `W_∞`), which it invokes
by name without stating them. **No statement of the folder needs Der 1–4.**

`F158` is [`Grothendieck/CategoryTheory/Folder158.lean`](../../Grothendieck/CategoryTheory/Folder158.lean),
`F158I` is [`Grothendieck/CategoryTheory/Folder158Inventory.lean`](../../Grothendieck/CategoryTheory/Folder158Inventory.lean)
(all in namespace `Grothendieck.Folder158`).

| Page | Statement (in our words) | Mathlib | Status |
|---|---|---|---|
| 1–4 | `π̃\B`: objects `(b, E)`, `E ⊆ π(b)` non-empty, arrows `u` with `π(u)(E) ⊆ E'`; the product `(b × b', p₁*E ∩ p₂*E')`; cofibred over `B` | Grothendieck construction (`CategoryTheory.Grothendieck`) | trial sheets, no stated result; not formalised |
| 6–9 | under (H), the morphism of topoi `f : Ŷ → Ẑ` is `W₀`-, then `W₁`-aspheric; (H) passes to `Z` | no asphericity of morphisms of topoi | not formalised |
| 10 | Lemme (?): `Z = (Δ̃/π)°` satisfying (H), `π(Δ̃₀)` a point ⇒ `π` final; Corollaires 1, 2 | — | conjectural on the page (« je conjecture »); not formalised |
| 14 | Lemme 1: `C → B` fibred, limits of type `I` in `B` and in the fibres ⇒ they exist in `C` and are preserved | `Functor.IsFibered` (no limit statement) | Mathlib-only, not done |
| 14 | `u_* = π(u)(−)` has right adjoint `π(u)⁻¹(−)`, which keeps non-empty parts if `π(u)` is onto | `Set.image_subset_iff`, `Set.Nonempty.preimage` | in Mathlib |
| 17 | `Δ(E)`, generators `[x,y]`, relations `[x,x] = 1`, `[x,y][y,x] = 1`, `[x,y][y,z] = [x,z]`, is free on `gᵢ = [i, i+1]`, of rank `n − 1` | `PresentedGroup`, `FreeGroup` | **done**: `F158I.deltaFree`, `F158I.deltaFree_of` |
| 17 | the realisation `[x,y] = x⁻¹y` identifies `Δ(E)` with `ker(L(E) → ℤ)` | `FreeGroup` | Mathlib-only, not done |
| 17 | presentation of `π₁(X, e)` by `Δ(Hom(e, a))` for `e` least, `a` largest | no `π₁` of a category | not proved on the page; not formalised |
| 19–20 | Proposition 1 a)–c): `π₁(M) ↠ π₁(X, e)` and its kernel, `X` pseudo-cofiltrant with least object | no `π₁` of a category | not formalised |
| 22 | `M₀ = {f | φ^p ψ f = φ^q ψ}`; under (B) `q − p` is well defined | — | **done**: `F158I.M0`, `F158I.degree_unique` |
| 23 | `δ : M₀ → ℤ` is additive | — | **done**: `F158I.delta` |
| 25–30 | `δ₀` kills the relations of Proposition 1 c) | needs `π₁` | the case `φ = ψ` is `F158.quotPsi_not_simplyConnected` |
| 31–33 | Proposition 2: `π₁(X, e) ↠ ℤ` | needs `π₁` | done in the cocycle form for `φ = ψ`: `F158.quotPsi_not_simplyConnected` |
| 33 | an invertible element is not minimal unless `M` is a group | — | **done**: `F158I.isUnit_of_minimal_isUnit` |
| 33 | Corollaire, condition c) for `Ep(E)`: a minimal `φ` has distinct powers | — | **done**: `F158I.ep_pow_injective` (for `Mon(E)`: not done) |
| 33 | Corollaire: `Ep(E)`, `Mon(E)` give `Y/F` 0-connected, not 1-connected | needs `π₁` | done in the cocycle form for `Ep(E)` via `F158.quotPsi_not_simplyConnected`, `F158I.ep_minimal_fst`, `F158I.ep_pow_injective` |
| 35 | a right-simplifiable monoid with a minimal invertible element is a group | — | **done** (simplification not needed): `F158I.isUnit_of_minimal_isUnit` |
| 35 | Proposition 3 | — | breaks off on the page; not formalised |
| 36 | N.B.: `ψ` minimal ⇒ (0), (1) | — | **done**: `F158I.cond01_of_minimal` |
| 36 | N.B.: `ψ` minimal ⇒ ((2) ⇔ some `φ^β` minimal) | — | **done**: `F158I.cond2_iff` |
| 36 | N.B.: in `M̄ = M/R₀` (`uψ = vψ`), `ūf̄ = v̄f̄ ⇒ ū = v̄`; « filtrant que s'il est réduit à 1 » | — | **done**: `F158I.cancel_mod_minimal`, `F158I.trivial_mod_of_filtering` |
| 37 | `δ(f) = 1` for `ψf = φψ`, so `δ ≠ 0` | — | **done**: `F158I.delta_eq_one` |
| 37, 39–41 | Corollaire: `M` with a minimal element, 0-connected objects 1-connected ⇒ `M` cofiltered | — | done: `F158.cofiltrant_iff_simplyConnected`; the `H¹(−, ℚ)` variant not done (no `H¹` of a category) |
| 39–41 | Théorème (interrupted) and Conclusion, for categories | — | interrupted on the page; its finite case is `F158.isCofiltered_of_H` |
| 44–46 | Proposition 1: finite, pseudo-cofiltrant, trivial group completion ⇒ `up = p` for all `u`, cofiltered | — | done: `F158.etape1`, `F158.proposition1` |
| 46–48 | Proposition 2 (??) | — | abandoned on the page; not formalised |
| 49 | Corollaire | — | « Faux ! revoir la démonstration » in his margin; not formalised |
| 50 | Proposition 1, 1°: `H_x = ⋂ fM` is the smallest `fM` | — | **done**: `F158I.HypABC.exists_fM_eq_Hx` |
| 50 | Proposition 1, 2°: `H_y = f·H_x`, `card H_y ≤ card H_x` | — | **done**: `F158I.HypABC.Hx_eq_image` |
| 51 | Proposition 1, 3°: `e` also largest ⇒ `λ ↦ fλ : H_x ≃ H_y` | — | **done**: `F158I.HypABC.Hx_bijective` |
| 51 | Proposition 1, 4°: `X` 1-connected ⇒ `fu = gu` for `u ∈ H_e` | — | through the idempotent form in the proof of `F158.isCofiltered_of_H`; not stated separately |
| 52–53 | Proposition 2, Corollaire (with `X` connected; false without, discrete category on two objects) | — | done: `F158.isCofiltered_of_H`, `F158.discrete_counterexample`, `F158.cone_objs_of_H`, `F158.square_of_H` |
| 55, 1° | `Ep(E)`: `uf = vf ⇒ u = v`, hence not cofiltered | — | **done**: `F158I.ep_mul_right_cancel`, `F158I.ep_not_cofiltrant` |
| 55, 2° | `Ep(E)` pseudo-cofiltrant with minimal elements; `uw = w`, `u² = u` only for `u = 1` | cardinal arithmetic | **done**: `F158I.ep_pseudoCofiltrant`, `F158I.ep_minimal_fst`, `F158I.ep_eq_one_of_mul` |
| 55, 2° | the minimal `w` are those with `card w⁻¹(x) = card E` for every `x` | cardinal arithmetic | **done**: `F158I.ep_minimal_iff_card` |
| 55, 3° | the minimal elements are the `w₀σ`, `σ ∈ M* = Aut(E)` | — | **done**: `F158I.ep_minimal_iff_mul_perm`, `F158I.ep_isUnit_iff` |
| 55, 4° | there are `w` minimal and `f` with `fw = f`, so `w̄ = 1` | — | **done**: `F158I.ep_exists_minimal_absorbed` |
| 55–56, 5° | the `σ ∈ Aut(E)` with `fσ = f` for some `f` generate `Aut(E)` | no generation result for `Perm E`, `E` infinite | Mathlib-only, not done; 6° is proved without it |
| 56, 6° | the group completion of `Ep(E)` is trivial | — | **done**: `F158I.ep_groupeEnveloppantTrivial`; with 1°, 2°: `F158I.ep_finiteness_needed` (finiteness is needed in Proposition 1 of p. 44) |
| 56, II | `Mon(E)` satisfies the dual properties 1°–6° | — | 1° and 6° **done**: `F158I.mon_mul_left_cancel`, `F158I.mon_groupeEnveloppantTrivial`; 2°–5° not done |
| 57 | Lemme: `X` locally irreducible ⇒ `X//a ∩ X//b ≠ ∅` is the `π₀` relation, its classes are 0-connected; 1-connected if the `X//a` are | — | « localement irréductible » not legibly defined (`P_S * 1'` uncertain); not formalised |
| 61 | `B × C = ∅` in `X̂`, `β × γ = ∅` in `X^∨` ⇒ `X` not 1-connected | needs `π₁` | least legible passage of the batch; not formalised |
| 62, 66–69 | `e\X ∼ S¹`, `X' ∼ S²`; `H²(X') ≅ H²(S²)` for `X` 0-connected not filtered | no homotopy type of a category | not formalised |
| 70 | Proposition and Corollaire: total `W`-asphericity of `X°` | no fundamental localisers | not formalised |
| 72 | Lemme: `X/F` irreducible; Corollaire on the squares `a ⇉ ξ, ξ' ⇇ b` | — | partly illegible; not formalised |
| 74, 77 | `Hom_{X'}(x, e) ≃ E(x)/R(x)` for the pushout `X' = X ⊔_S Z` | no such computation of pushouts in `Cat` | not formalised; the relation `(*)` is `F158I.relStar` |
| 76–78 | Lemme de recouvrement: `X̃//ξ̃ ∩ X̃//ξ̃' = X̃//ã ∪ X̃//b̃` | — | **done** on `E(x)/R(x)`: `F158I.factor_of_eqvGen` (the inclusion proved on p. 78), `F158I.eqvGen_of_factor_l`, `F158I.eqvGen_of_factor_m` |
| 79 | Corollaire: `T = ∅` ⇒ `X' ∼ S²`, hence `T ≠ ∅` | needs `W_∞`, suspensions | not formalised |
| 81, 83 | `λ'v = μ'w` ⇒ `λv ∼ μw`, « mais nullement `λv = μw` »; the closing question | — | **done**: `F158I.eqvGen_of_eq`, `F158I.not_eq_counterexample`; the question is left open on the page |

## What remains formalisable with Mathlib alone

* Lemme 1 of p. 14 (limits in a fibred category).
* The realisation of `Δ(E)` in the free group `L(E)` (p. 17).
* 5° of p. 55 (generation of `Aut(E)`), and 2°–5° for `Mon(E)` (p. 56).

Everything else either is not established on the page (conjectural, interrupted, abandoned or
repudiated by its author), or needs the fundamental group or the homotopy type of a small
category, or fundamental localisers, which Mathlib does not have.
