/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Prefigures
import Grothendieck.Attr

/-!
# Folder 156-9, pages 4–15: the strates of `𝒜(L)` and `𝒜̂(L)`, and the complementary préfigure

On 5 July 1986 (pages 4 to 15 of folder 156-9, chapter IX of *Vers une géométrie des formes*)
Grothendieck starts again from the simplest example: an ordered set `L` gives the atelier
`𝒜(L)` of its points `x` and intervals `I_{a,b}`, `a < b`, ordered from left to right
(pages 4–7); then he adds the infinite intervals `I_{<a}` (`a` not minimal) and `I_{>a}`
(`a` not maximal), which give `𝒜̂(L)` (pages 8–11), so that every finite préfigure `𝔉` has a
*complementary préfigure* `𝔉* = 𝔉̂ ∖ 𝔉` (pages 12–14) and the cosupport of `𝔉` is the shadow
of `𝔉*` (page 15). Numbers are those of the register `docs/registers/geometrie-des-formes/`
(statements 9.1–9.7).

**Reuse.** `𝒜(L)` is the magasin of an ordered set of folder 156-8, and the objects coincide:
the strates are `Cell L` (`pt x`, `iv a b`), the incidence `⊴` is `cle`, `≪̊` is `cintLe`, `≪`
is `cref`, `δX` is `verts`, `or X`, `ex X` are `lo X`, `hi X`, the order `<` of page 5 is the
order of position `posLt` of 156-8 page 105, `|o|` is `dis`, compatibility `≍` is `Compat cle
dis`, a préfigure is `IsPrefig`, `cosupp°` and `supp°` on parts of `𝒜(L)` are `cosupp`, `supp`,
and `Omb°(X)` is `ombInt X` (files `Folder156_8.lean`, `Folder156_8Magasin.lean`,
`Folder156_8Prefigures.lean`). The dispositions and spatios of `Folder156_9Spatios.lean` are not
needed here: the supports of `𝒜(L)` are those of 156-8.

## Main results

* 9.1, page 5, the Proposition: `prop_p5_le` (`X < Y`, `X' ≪ X`, `Y' ≪ Y` ⇒ `X' ≤ Y'`) and
  `prop_p5` (⇒ `X' < Y'` or `X' = ex X = Y' = or Y`). His proof is the one-line comparison of
  vertices, done here with `lo`/`hi`.
* 9.2, page 5, the Corollaire: `cor_p5` (with `≪̊`, `X' < Y'`), by his argument: in the
  exceptional case `X' ⊴ X` and `X' ≪̊ X` force `X' = X`, likewise `Y' = Y`, so `X = Y`.
  With `dis_iff_posLt_p5` (the Déf of page 5), this is Mag 3 (At 3), as he says;
  `dis_of_incid` is his Mag 4.
* 9.3, page 6, the Proposition: `prop_p6` (`X ≍ Y` iff `X = Y` or `X |o| Y`). The statement is
  the NB of 156-8 page 91 (`compat_iff`), whose proof (Proposition 2 of 156-8 for ⇒, a case
  check for ⇐) is used; his key remark, `X̃ ∩ Ỹ = δX ∩ δY` of cardinal `0` or `1` for `X ≠ Y`,
  is `tilde_inter_tilde` and `verts_inter_subsingleton`.
* 9.4, page 6, the Corollaire: `cor_p6`, a part of `𝒜(L)` is a préfigure iff it is totally
  ordered by `≤`. The page says « finie »; finiteness is not needed.
* `𝒜̂(L)` (pages 8–10): `HStrate`, `hverts` (`δ`), `hlt` (the order of page 10), `hdis`
  (`|o|`), `ombo` (`Omb°_𝒜(X)`, the strates of `𝒜(L)` interior to `X`, page 9). `hlt_cell`:
  on `𝒜(L)` the order is that of page 5; `hlt_irrefl`, `hlt_trans`; `hlt_left_right_iff`,
  `not_hlt_right_left` (the NB of page 10); `mag3_hat` (« Mag 3 OK », page 10).
* 9.5, page 11, the Lemme: `lemme_p11`, for `X, Y ∈ 𝒜̂(L)`, `X |o| Y` iff `X' |o| Y'` for all
  `X' ≪̊ X`, `Y' ≪̊ Y` in `𝒜(L)` (`𝒜(L)` is « très dense » in `𝒜̂(L)`). Necessity is
  `mag3_hat`. Sufficiency: the case `X = I_{<a}`, `Y ∈ 𝒜(L)` is his proof (`hlt_left_cell`, with
  `X' = I_{a',a}`, then `X' = Y`); the cases he leaves are checked: `I_{>b}` with a finite strate
  (`hlt_cell_right`, the mirror image), two infinite intervals on the same side (never
  disjoint, `not_left_left`, `not_right_right`: a point `a'` below both is in both shadows), and
  `I_{<a}`, `I_{>b}` (`hlt_left_right`: `I_{a',a}`, `I_{b,b'}` disjoint force `a ≤ b`).
  `lemme_p11_cell`: the one-sided form of the reading (`Y ∈ 𝒜(L)`, only `X'` varies).
* 9.6, page 15, the Théorème: `theoreme_p15`, for a non-empty finite chain `𝔉` of `𝒜̂(L)`,
  `cosupp°_𝒜(𝔉) = cosupp°(Omb°_𝒜 𝔉) = Omb°_𝒜(𝔉*)`. The page gives no proof; the one here is
  the modernised reading's: the first equality is the Lemme of page 11
  (`hcosupp_eq_cosupp_hOmb`, for every part `𝔉`); for the second, a strate disjoint from every
  element of `𝔉` lies in a gap of the flag `δ𝔉` (`exists_gap`), hence inside an interstitial
  strate that is not in `𝔉`, and conversely the interstitial strates form a chain
  (`hdis_of_interstitial`) and the Lemme carries disjointness to their shadows. `hatF`,
  `HInterstitial` (the « strates interstitielles généralisées » of page 12), `star` (`𝔉*`,
  page 13). `theoreme_p15_of_finite_delta` only asks `δ𝔉` finite.
* 9.7, page 15, Corollaire 1: as on the page, « sous la condition `H_L` », it is false:
  `Cor1Page`, `cor1_page_false` (`L` a point, `𝔉 = {L}`: `𝔉* = ∅` and `supp° 𝔉 = 𝒜(L) ≠ ∅ =
  Omb°(𝔉**)`). The first equality holds for every `𝔉` (`hsupp_eq_supp_hOmb`). Corrected, with
  the hypothesis `𝔉* ≠ ∅` of the modernised reading in place of `H_L`: `cor1_p15`, by the
  Théorème applied to `𝔉` and to `𝔉*`.

## What differs from the page

* Page 9, `X ≪̊ I_{<a}`: our transcription reads `X ≤ a`, the second transcription (Book V)
  reads `X < a` (a bar under `<` struck), and the modernised reading corrects to `X < a`
  (`a ◁ I_{<a}` is a face, not interior). `ombo` uses `X < a`. With `X ≤ a` (`omboPage`) the
  Lemme of page 11 is false (`lemme_p11_page_false`, `L = Fin 3`, `a = 1`: `I_{<1} |o| I_{>1}`
  but `1` is in both shadows).
* Page 10: `≤` is defined by 1°) `δX ≤ δY` and 2°) a), b); 1°) fails for `X = Y` an interval,
  so `≤` is read as « `=` or `<` », with `X < Y` iff `X ≠ Y`, 1°) and 2°) (the first line of the
  page: « (`X ≠ Y` et) `X < Y ⇔ |X| ≤ |Y|` »).
* Page 15, Corollaire 1: `H_L` does not make it true (above); `𝔉* ≠ ∅` does.
* The full `≪̊` on `𝒜̂(L)` (`I_{<a} ≪̊ I_{<b} ⇔ a ≤ b`) is not encoded: only the shadows
  `Omb°_𝒜(X)` in `𝒜(L)` enter the statements 9.5–9.7.

## The two transcriptions

* Page 5, last line: ours « Mag 3 », « Mag 4 », « `X ◁ Y ⟹ X |o| Y` »; the second « Maq 3 »,
  « Maq 4 » and a two-way arrow. The converse is false (`incid_iff_dis_false`, two points).
* Page 6, Corollaire: ours « (i.e. `𝔉` soit une figure) », the second « (i.e. `Φ̄` soit une
  figure) ».
* Page 9: `X ≤ a` (ours) against `X < a` (second), above. The margin: ours reads « `X ≪̊ Y ⇔
  |X| ⊂ |Y|` et `X` non incident à `Y` » with doubt; the second reads that this no longer holds
  on `𝒜̂(L)` unless `L` has neither least nor greatest element.
* Page 11, the Lemme: ours « il f. et s. », the second « il faut »; the proof proves
  sufficiency, the necessity is Mag 3. Both are proved (`lemme_p11`).
* Page 15: ours « `𝒜̂`-préfigure », the second « `𝒜̂`-polygone ».

## Not formalised

* The Corollaire of page 11 (`Σ_{𝒜̂(L)} ≅ Σ_{𝒜(L)}`), the description of `𝔉**` by erasing the
  redundant vertices (pages 13–14), the formula `δ𝔉* = δ𝔉 ∖ 𝔉_red`, and Corollaire 2 (page 15,
  unfinished on the page).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter IX (5 July 1986), Folder 156-9,
  pp. 4–15 (transcription `transcripts/156-9/batch-01.fr.tex`, reading
  `transcripts/156-9/156-9.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_9

namespace Strates

open Grothendieck.Folder156_8

variable {L : Type*} [PartialOrder L]

/-! ## The atelier `𝒜(L)` (pages 4 to 7) -/

section Finite

theorem lo_le_of_mem_verts {X : Cell L} {u : L} (hu : u ∈ verts X) : lo X ≤ u := by
  rcases mem_verts_lo_hi hu with rfl | rfl
  · exact le_rfl
  · exact lo_le_hi X

theorem le_hi_of_mem_verts {X : Cell L} {u : L} (hu : u ∈ verts X) : u ≤ hi X := by
  rcases mem_verts_lo_hi hu with rfl | rfl
  · exact lo_le_hi X
  · exact le_rfl

/-- Page 5: `X < Y` iff `X ≠ Y` and every vertex of `X` is below every vertex of `Y`. -/
@[montpellier "156-9, 5"]
theorem posLt_iff_verts {X Y : Cell L} :
    posLt X Y ↔ X ≠ Y ∧ ∀ x ∈ verts X, ∀ y ∈ verts Y, x ≤ y := by
  rw [posLt_iff]
  constructor
  · rintro ⟨h, hne⟩
    exact ⟨hne, fun x hx y hy =>
      (le_hi_of_mem_verts hx).trans (h.trans (lo_le_of_mem_verts hy))⟩
  · rintro ⟨hne, h⟩
    exact ⟨h _ (hi_mem_verts X) _ (lo_mem_verts Y), hne⟩

/-- The Déf of page 5: `X |o| Y` iff `X < Y` or `Y < X`. -/
@[montpellier "156-9, 5"]
theorem dis_iff_posLt_p5 {X Y : Cell L} : dis X Y ↔ posLt X Y ∨ posLt Y X := dis_iff_posLt

theorem lo_hi_of_cref {X' X : Cell L} (h : cref X' X) : lo X ≤ lo X' ∧ hi X' ≤ hi X := by
  rcases X' with x | ⟨⟨a, b⟩, hab⟩ <;> rcases X with y | ⟨⟨c, d⟩, hcd⟩
  · have e : x = y := h
    subst e
    exact ⟨le_rfl, le_rfl⟩
  · exact h
  · exact h.elim
  · exact h

/-- If the last vertex of `X` and the first vertex of `Y` are separated by `t`, and one of
them is not the point `t`, then `X < Y`. -/
theorem posLt_of_bounds {X Y : Cell L} {t : L} (h1 : hi X ≤ t) (h2 : t ≤ lo Y)
    (h3 : X ≠ pt t ∨ Y ≠ pt t) : posLt X Y := by
  refine posLt_iff.2 ⟨h1.trans h2, fun e => ?_⟩
  subst e
  have hl := lo_le_hi X
  have e1 : lo X = hi X := by order
  have e2 : X = pt t := by
    calc X = pt (lo X) := eq_pt_of_lo_eq_hi e1
      _ = pt t := by rw [show lo X = t by order]
  rcases h3 with h3 | h3 <;> exact h3 e2

/-- **9.1, Proposition (page 5), first form**: `X < Y`, `X' ≪ X`, `Y' ≪ Y` give `X' ≤ Y'`. -/
@[montpellier "156-9, 5"]
theorem prop_p5_le {X Y X' Y' : Cell L} (hX : cref X' X) (hY : cref Y' Y) (h : posLt X Y) :
    X' = Y' ∨ posLt X' Y' := by
  have h1 := lo_hi_of_cref hX
  have h2 := lo_hi_of_cref hY
  have h3 := (posLt_iff.1 h).1
  by_cases he : X' = Y'
  · exact Or.inl he
  · exact Or.inr (posLt_iff.2 ⟨by order, he⟩)

/-- **9.1, Proposition (page 5)**: `X < Y`, `X' ≪ X`, `Y' ≪ Y` give `X' < Y'`, or
`X' = ex X = Y' = or Y`. -/
@[montpellier "156-9, 5"]
theorem prop_p5 {X Y X' Y' : Cell L} (hX : cref X' X) (hY : cref Y' Y) (h : posLt X Y) :
    posLt X' Y' ∨ (X' = pt (hi X) ∧ Y' = pt (lo Y) ∧ hi X = lo Y) := by
  rcases prop_p5_le hX hY h with he | hlt
  · subst he
    right
    have h1 := lo_hi_of_cref hX
    have h2 := lo_hi_of_cref hY
    have h3 := (posLt_iff.1 h).1
    have hl := lo_le_hi X'
    have e1 : lo X' = hi X' := by order
    have e2 : X' = pt (hi X) := by
      calc X' = pt (lo X') := eq_pt_of_lo_eq_hi e1
        _ = pt (hi X) := by rw [show lo X' = hi X by order]
    refine ⟨e2, ?_, by order⟩
    rw [e2, show hi X = lo Y by order]
  · exact Or.inl hlt

theorem cle_pt_hi (X : Cell L) : cle (pt (hi X)) X := by
  rcases X with x | s
  · rfl
  · exact Or.inr rfl

theorem cle_pt_lo (X : Cell L) : cle (pt (lo X)) X := by
  rcases X with x | s
  · rfl
  · exact Or.inl rfl

/-- `≪̊` and `⊴` together force equality: an interior refinement is never a strict face. -/
theorem eq_of_cintLe_of_cle {X' X : Cell L} (h1 : cintLe X' X) (h2 : cle X' X) : X' = X := by
  rcases X' with x | ⟨⟨a, b⟩, hab⟩ <;> rcases X with y | ⟨⟨c, d⟩, hcd⟩
  · exact congrArg Sum.inl h1
  · rcases h2 with h | h
    · exact absurd h1.1 (by simp [h])
    · exact absurd h1.2 (by simp [h])
  · exact h1.elim
  · exact h2 ▸ rfl

/-- **9.2, Corollaire (page 5)**: `X < Y`, `X' ≪̊ X`, `Y' ≪̊ Y` give `X' < Y'`. His proof: in
the exceptional case of `prop_p5`, `X' ⊴ X` and `Y' ⊴ Y`, so `X' = X`, `Y' = Y` and `X = Y`. -/
@[montpellier "156-9, 5"]
theorem cor_p5 {X Y X' Y' : Cell L} (h : posLt X Y) (hX : cintLe X' X) (hY : cintLe Y' Y) :
    posLt X' Y' := by
  rcases prop_p5 (cref_of_cintLe hX) (cref_of_cintLe hY) h with h' | ⟨h1, h2, h3⟩
  · exact h'
  · have e1 : X' = X := eq_of_cintLe_of_cle hX (by rw [h1]; exact cle_pt_hi X)
    have e2 : Y' = Y := eq_of_cintLe_of_cle hY (by rw [h2]; exact cle_pt_lo Y)
    have e3 : X = Y := by rw [← e1, ← e2, h1, h2, h3]
    exact absurd h (e3 ▸ posLt_irrefl X)

/-- Page 5, Mag 4: `X ◁ Y` (a strict face) gives `X |o| Y`. -/
@[montpellier "156-9, 5"]
theorem dis_of_incid {X Y : Cell L} (h : cle X Y) (hne : X ≠ Y) : dis X Y :=
  isMagasin'_cell.mag4' X Y h hne

/-- The two-way arrow that the second transcription reads on page 5 (`X ◁ Y ⇔ X |o| Y`) is
false: two distinct points are disjoint and not incident. -/
theorem incid_iff_dis_false : ¬ ∀ X Y : Cell (Fin 2), (cle X Y ∧ X ≠ Y) ↔ dis X Y := by
  intro h
  have := (h (pt 0) (pt 1)).2 (Or.inl (by decide))
  exact absurd this.1 (by simp [cle])

theorem cle_pt_iff_mem_verts {u : L} {X : Cell L} : cle (pt u) X ↔ u ∈ verts X := by
  rcases X with x | s <;> simp [cle, verts]

theorem eq_of_cle_iv {s : {p : L × L // p.1 < p.2}} {X : Cell L} (h : cle (.inr s) X) :
    X = .inr s := by
  rcases X with x | t
  · exact h.elim
  · exact congrArg Sum.inr (show s = t from h).symm

/-- His remark on page 6: for `X ≠ Y`, the common faces of `X` and `Y` are the points of
`δX ∩ δY`. -/
@[montpellier "156-9, 6"]
theorem tilde_inter_tilde {X Y : Cell L} (hne : X ≠ Y) :
    tilde X ∩ tilde Y = pt '' (verts X ∩ verts Y) := by
  ext Z
  constructor
  · rintro ⟨hX, hY⟩
    rcases Z with u | s
    · exact ⟨u, ⟨cle_pt_iff_mem_verts.1 hX, cle_pt_iff_mem_verts.1 hY⟩, rfl⟩
    · exact (hne ((eq_of_cle_iv hX).trans (eq_of_cle_iv hY).symm)).elim
  · rintro ⟨u, ⟨hX, hY⟩, rfl⟩
    exact ⟨cle_pt_iff_mem_verts.2 hX, cle_pt_iff_mem_verts.2 hY⟩

/-- His remark on page 6: for `X ≠ Y`, `δX ∩ δY` has at most one element. -/
@[montpellier "156-9, 6"]
theorem verts_inter_subsingleton {X Y : Cell L} (hne : X ≠ Y) :
    (verts X ∩ verts Y).Subsingleton := by
  rintro u ⟨huX, huY⟩ v ⟨hvX, hvY⟩
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact (show u = x from huX).trans (show v = x from hvX).symm
  rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · exact (show u = y from huY).trans (show v = y from hvY).symm
  have hab' : a < b := hab
  have hcd' : c < d := hcd
  simp only [verts, Set.mem_insert_iff, Set.mem_singleton_iff] at huX huY hvX hvY
  by_contra huv
  apply hne
  have key : a = c ∧ b = d := by
    rcases huX with rfl | rfl <;> rcases hvX with rfl | rfl <;>
      rcases huY with h1 | h1 <;> rcases hvY with h2 | h2 <;>
      first
      | exact absurd rfl huv
      | (constructor <;> order)
  obtain ⟨rfl, rfl⟩ := key
  rfl

/-- **9.3, Proposition (page 6)**: `X ≍ Y` iff `X = Y` or `X |o| Y`. This is the NB of 156-8
page 91, `compat_iff`. -/
@[montpellier "156-9, 6"]
theorem prop_p6 {X Y : Cell L} : Compat cle dis X Y ↔ X = Y ∨ dis X Y := compat_iff

/-- **9.4, Corollaire (page 6)**: a part of `𝒜(L)` is a préfigure iff it is totally ordered by
`≤` (`X ≤ Y` iff `X = Y` or `X < Y`). The page says « finie »; it is not needed. -/
@[montpellier "156-9, 6"]
theorem cor_p6 (Φ : Set (Cell L)) :
    IsPrefig Φ ↔ IsChain (fun X Y => X = Y ∨ posLt X Y) Φ := by
  rw [isPrefig_iff]
  constructor
  · intro h X hX Y hY hne
    rcases h X hX Y hY with e | d
    · exact absurd e hne
    · rcases dis_iff_posLt.1 d with p | p
      · exact Or.inl (Or.inr p)
      · exact Or.inr (Or.inr p)
  · intro h X hX Y hY
    by_cases hne : X = Y
    · exact Or.inl hne
    · rcases h hX hY hne with (e | p) | (e | p)
      · exact Or.inl e
      · exact Or.inr (dis_iff_posLt.2 (Or.inl p))
      · exact Or.inl e.symm
      · exact Or.inr (dis_iff_posLt.2 (Or.inr p))

end Finite

/-! ## The enlarged atelier `𝒜̂(L)` (pages 8 to 11) -/

section Hat

/-- The strates of `𝒜̂(L)` (page 8): those of `𝒜(L)`, and the infinite intervals `I_{<a}` for
`a` not minimal and `I_{>a}` for `a` not maximal. -/
inductive HStrate (L : Type*) [PartialOrder L] where
  /-- A strate `x` or `I_{a,b}` of `𝒜(L)`. -/
  | cell : Cell L → HStrate L
  /-- `I_{<a}`, for `a` not minimal. -/
  | left (a : L) : ¬ IsMin a → HStrate L
  /-- `I_{>a}`, for `a` not maximal. -/
  | right (a : L) : ¬ IsMax a → HStrate L

open HStrate

/-- `δX` (pages 4 and 8): `δ I_{<a} = δ I_{>a} = {a}`. -/
@[montpellier "156-9, 8"]
def hverts : HStrate L → Set L
  | cell X => verts X
  | left a _ => {a}
  | right a _ => {a}

/-- `X` is an `I_{<a}`. -/
def IsLeft : HStrate L → Prop
  | left _ _ => True
  | _ => False

/-- `X` is an `I_{>a}`. -/
def IsRight : HStrate L → Prop
  | right _ _ => True
  | _ => False

/-- The order `X < Y` of page 10: `X ≠ Y`, 1°) `δX ≤ δY`, and 2°) `Y` is not an `I_{<a}`,
`X` is not an `I_{>a}`. -/
@[montpellier "156-9, 10"]
def hlt (X Y : HStrate L) : Prop :=
  X ≠ Y ∧ (∀ x ∈ hverts X, ∀ y ∈ hverts Y, x ≤ y) ∧ ¬ IsLeft Y ∧ ¬ IsRight X

/-- `X ≤ Y` iff `X = Y` or `X < Y`. -/
def hle (X Y : HStrate L) : Prop := X = Y ∨ hlt X Y

/-- `X |o| Y` on `𝒜̂(L)` (page 10): `X < Y` or `Y < X`. -/
@[montpellier "156-9, 10"]
def hdis (X Y : HStrate L) : Prop := hlt X Y ∨ hlt Y X

/-- `Omb°_𝒜(X)`, the strates of `𝒜(L)` interior to `X` (pages 9 and 14): `Z ≪̊ X` for `X` in
`𝒜(L)`, `Z < a` for `I_{<a}`, `Z > a` for `I_{>a}` (page 9 read with `<`, as the second
transcription and the modernised reading). -/
@[montpellier "156-9, 9"]
def ombo : HStrate L → Set (Cell L)
  | cell X => ombInt X
  | left a _ => {Z | posLt Z (pt a)}
  | right a _ => {Z | posLt (pt a) Z}

/-- `Omb°_𝒜(X)` as our transcription of page 9 reads it: `X ≤ a` for `I_{<a}`. -/
def omboPage : HStrate L → Set (Cell L)
  | cell X => ombInt X
  | left a _ => {Z | Z = pt a ∨ posLt Z (pt a)}
  | right a _ => {Z | Z = pt a ∨ posLt (pt a) Z}

theorem hverts_nonempty (X : HStrate L) : (hverts X).Nonempty := by
  cases X with
  | cell X => exact ⟨lo X, lo_mem_verts X⟩
  | left a _ => exact ⟨a, rfl⟩
  | right a _ => exact ⟨a, rfl⟩

theorem hverts_finite (X : HStrate L) : (hverts X).Finite := by
  cases X with
  | cell X =>
    rcases X with x | s
    · exact Set.finite_singleton x
    · exact (Set.finite_singleton _).insert _
  | left a _ => exact Set.finite_singleton a
  | right a _ => exact Set.finite_singleton a

theorem hverts_comparable (X : HStrate L) {x y : L} (hx : x ∈ hverts X) (hy : y ∈ hverts X) :
    x ≤ y ∨ y ≤ x := by
  cases X with
  | cell X =>
    rcases mem_verts_lo_hi (X := X) hx with rfl | rfl <;>
      rcases mem_verts_lo_hi (X := X) hy with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inl (lo_le_hi X)
    · exact Or.inr (lo_le_hi X)
    · exact Or.inl le_rfl
  | left a _ =>
    exact Or.inl (le_of_eq ((show x = a from hx).trans (show y = a from hy).symm))
  | right a _ =>
    exact Or.inl (le_of_eq ((show x = a from hx).trans (show y = a from hy).symm))

theorem hlt_verts {X Y : HStrate L} (h : hlt X Y) {x y : L} (hx : x ∈ hverts X)
    (hy : y ∈ hverts Y) : x ≤ y :=
  h.2.1 x hx y hy

/-- On `𝒜(L)`, the order of page 10 is that of page 5. -/
@[montpellier "156-9, 10"]
theorem hlt_cell {X Y : Cell L} : hlt (cell X) (cell Y) ↔ posLt X Y := by
  rw [posLt_iff_verts]
  constructor
  · rintro ⟨hne, hv, -, -⟩
    exact ⟨fun e => hne (congrArg cell e), hv⟩
  · rintro ⟨hne, hv⟩
    exact ⟨fun e => hne (cell.inj e), hv, fun h => h, fun h => h⟩

theorem hdis_cell {X Y : Cell L} : hdis (cell X) (cell Y) ↔ dis X Y := by
  rw [hdis, hlt_cell, hlt_cell, dis_iff_posLt]

theorem hlt_irrefl (X : HStrate L) : ¬ hlt X X := fun h => h.1 rfl

/-- Page 10: `<` is a strict order on `𝒜̂(L)`. -/
@[montpellier "156-9, 10"]
theorem hlt_trans {X Y Z : HStrate L} (h1 : hlt X Y) (h2 : hlt Y Z) : hlt X Z := by
  obtain ⟨y, hy⟩ := hverts_nonempty Y
  refine ⟨fun e => ?_, fun x hx z hz => (hlt_verts h1 hx hy).trans (hlt_verts h2 hy hz),
    h2.2.2.1, h1.2.2.2⟩
  subst e
  cases X with
  | cell X =>
    cases Y with
    | cell Y => exact posLt_asymm (hlt_cell.1 h1) (hlt_cell.1 h2)
    | left b _ => exact h1.2.2.1 trivial
    | right b _ => exact h2.2.2.2 trivial
  | left a _ => exact h2.2.2.1 trivial
  | right a _ => exact h1.2.2.2 trivial

theorem hdis_symm {X Y : HStrate L} (h : hdis X Y) : hdis Y X := h.symm

theorem hdis_irrefl (X : HStrate L) : ¬ hdis X X := by
  rintro (h | h) <;> exact hlt_irrefl X h

/-- The NB of page 10: `I_{<a} < I_{>b}` iff `a ≤ b`. -/
@[montpellier "156-9, 10"]
theorem hlt_left_right_iff {a b : L} (ha : ¬ IsMin a) (hb : ¬ IsMax b) :
    hlt (left a ha) (right b hb) ↔ a ≤ b := by
  constructor
  · intro h
    exact hlt_verts h rfl rfl
  · intro h
    refine ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
    rw [show x = a from hx, show y = b from hy]
    exact h

/-- The NB of page 10: never `I_{>a} ≤ I_{<b}`. -/
@[montpellier "156-9, 10"]
theorem not_hlt_right_left {a b : L} (ha : ¬ IsMax a) (hb : ¬ IsMin b) :
    ¬ hlt (right a ha) (left b hb) := fun h => h.2.2.1 trivial

theorem cintLe_refl (X : Cell L) : cintLe X X := isMagasin'_cell.intLe_refl X

theorem lo_hi_of_cintLe {X' X : Cell L} (h : cintLe X' X) : lo X ≤ lo X' ∧ hi X' ≤ hi X :=
  lo_hi_of_cref (cref_of_cintLe h)

/-- « Mag 3 OK » (page 10): `X < Y`, `X' ≪̊ X`, `Y' ≪̊ Y` in `𝒜(L)` give `X' < Y'`. -/
@[montpellier "156-9, 10"]
theorem mag3_hat {X Y : HStrate L} {X' Y' : Cell L} (h : hlt X Y) (hX : X' ∈ ombo X)
    (hY : Y' ∈ ombo Y) : posLt X' Y' := by
  cases X with
  | cell X =>
    cases Y with
    | cell Y => exact cor_p5 (hlt_cell.1 h) hX hY
    | left b _ => exact (h.2.2.1 trivial).elim
    | right b _ =>
      have hb : hi X ≤ b := hlt_verts h (hi_mem_verts X) rfl
      have h1 := lo_hi_of_cintLe hX
      obtain ⟨h2, h3⟩ := posLt_iff.1 hY
      exact posLt_of_bounds (t := b) (by order) h2 (Or.inr fun e => h3 e.symm)
  | left a _ =>
    cases Y with
    | cell Y =>
      have ha : a ≤ lo Y := hlt_verts h rfl (lo_mem_verts Y)
      have h1 := lo_hi_of_cintLe hY
      obtain ⟨h2, h3⟩ := posLt_iff.1 hX
      exact posLt_of_bounds (t := a) h2 (by order) (Or.inl h3)
    | left b _ => exact (h.2.2.1 trivial).elim
    | right b _ =>
      have hab : a ≤ b := hlt_verts h rfl rfl
      obtain ⟨h2, h3⟩ := posLt_iff.1 hX
      obtain ⟨h4, -⟩ := posLt_iff.1 hY
      have h4' : b ≤ lo Y' := h4
      exact posLt_of_bounds (t := a) h2 (by order) (Or.inl h3)
  | right a _ => exact (h.2.2.2 trivial).elim

theorem iv_mem_left {a a' : L} (ha : ¬ IsMin a) (h : a' < a) :
    iv a' a h ∈ ombo (left a ha) :=
  show a ≤ a from le_rfl

theorem iv_mem_right {b b' : L} (hb : ¬ IsMax b) (h : b < b') :
    iv b b' h ∈ ombo (right b hb) :=
  show b ≤ b from le_rfl

theorem pt_mem_left {a z : L} (ha : ¬ IsMin a) (h : z < a) : pt z ∈ ombo (left a ha) := h

theorem pt_mem_right {b z : L} (hb : ¬ IsMax b) (h : b < z) : pt z ∈ ombo (right b hb) := h

/-- The case of the Lemme of page 11 that his proof treats: `X = I_{<a}`, `Y ∈ 𝒜(L)`. With
`X' = I_{a',a}`: either `Y ≥ a`, or `Y ≤ a'`, and then `Y ≪̊ I_{<a}`, and `X' = Y` gives
`Y |o| Y`. -/
theorem hlt_left_cell {a : L} (ha : ¬ IsMin a) (Y : Cell L)
    (h : ∀ X' ∈ ombo (left a ha), dis X' Y) : hlt (left a ha) (cell Y) := by
  obtain ⟨a', ha'⟩ := not_isMin_iff.1 ha
  rcases dis_iff_posLt.1 (h _ (iv_mem_left ha ha')) with p | p
  · have h1 : a ≤ lo Y := (posLt_iff.1 p).1
    refine ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
    rw [show x = a from hx]
    exact h1.trans (lo_le_of_mem_verts hy)
  · have h1 : hi Y ≤ a' := (posLt_iff.1 p).1
    have hY : Y ∈ ombo (left a ha) := posLt_of_bounds (t := a) (by order) le_rfl
      (Or.inl fun e => by subst e; have : a ≤ a' := h1; order)
    exact absurd (h Y hY) (dis_irrefl Y)

/-- The mirror case: `X = I_{>b}`, `Y ∈ 𝒜(L)`. -/
theorem hlt_cell_right {b : L} (hb : ¬ IsMax b) (Y : Cell L)
    (h : ∀ X' ∈ ombo (right b hb), dis X' Y) : hlt (cell Y) (right b hb) := by
  obtain ⟨b', hb'⟩ := not_isMax_iff.1 hb
  rcases dis_iff_posLt.1 (h _ (iv_mem_right hb hb')) with p | p
  · have h1 : b' ≤ lo Y := (posLt_iff.1 p).1
    have hY : Y ∈ ombo (right b hb) := posLt_of_bounds (t := b) le_rfl (by order)
      (Or.inr fun e => by subst e; have : b' ≤ b := h1; order)
    exact absurd (h Y hY) (dis_irrefl Y)
  · have h1 : hi Y ≤ b := (posLt_iff.1 p).1
    refine ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
    rw [show y = b from hy]
    exact (le_hi_of_mem_verts hx).trans h1

/-- Two intervals infinite on the left are never separated by their shadows: a point below
both lies in both. -/
theorem not_left_left {a b : L} (ha : ¬ IsMin a) (hb : ¬ IsMin b)
    (h : ∀ X' ∈ ombo (left a ha), ∀ Y' ∈ ombo (left b hb), dis X' Y') : False := by
  obtain ⟨a', ha'⟩ := not_isMin_iff.1 ha
  obtain ⟨b', hb'⟩ := not_isMin_iff.1 hb
  rcases dis_iff_posLt.1 (h _ (iv_mem_left ha ha') _ (iv_mem_left hb hb')) with p | p
  · have : a ≤ b' := (posLt_iff.1 p).1
    exact dis_irrefl _ (h _ (pt_mem_left ha ha') _ (pt_mem_left hb (by order)))
  · have : b ≤ a' := (posLt_iff.1 p).1
    exact dis_irrefl _ (h _ (pt_mem_left ha (by order)) _ (pt_mem_left hb hb'))

/-- The mirror case, two intervals infinite on the right. -/
theorem not_right_right {a b : L} (ha : ¬ IsMax a) (hb : ¬ IsMax b)
    (h : ∀ X' ∈ ombo (right a ha), ∀ Y' ∈ ombo (right b hb), dis X' Y') : False := by
  obtain ⟨a', ha'⟩ := not_isMax_iff.1 ha
  obtain ⟨b', hb'⟩ := not_isMax_iff.1 hb
  rcases dis_iff_posLt.1 (h _ (iv_mem_right ha ha') _ (iv_mem_right hb hb')) with p | p
  · have : a' ≤ b := (posLt_iff.1 p).1
    exact dis_irrefl _ (h _ (pt_mem_right ha (by order)) _ (pt_mem_right hb hb'))
  · have : b' ≤ a := (posLt_iff.1 p).1
    exact dis_irrefl _ (h _ (pt_mem_right ha ha') _ (pt_mem_right hb (by order)))

/-- `I_{<a}` and `I_{>b}`: disjoint shadows force `a ≤ b`. -/
theorem hlt_left_right {a b : L} (ha : ¬ IsMin a) (hb : ¬ IsMax b)
    (h : ∀ X' ∈ ombo (left a ha), ∀ Y' ∈ ombo (right b hb), dis X' Y') :
    hlt (left a ha) (right b hb) := by
  obtain ⟨a', ha'⟩ := not_isMin_iff.1 ha
  obtain ⟨b', hb'⟩ := not_isMax_iff.1 hb
  rcases dis_iff_posLt.1 (h _ (iv_mem_left ha ha') _ (iv_mem_right hb hb')) with p | p
  · exact (hlt_left_right_iff ha hb).2 (posLt_iff.1 p).1
  · have : b' ≤ a' := (posLt_iff.1 p).1
    exact (dis_irrefl _ (h _ (pt_mem_left ha (by order)) _ (pt_mem_right hb hb'))).elim

/-- **9.5, Lemme (page 11)**: `𝒜(L)` is « très dense » in `𝒜̂(L)`: for `X, Y ∈ 𝒜̂(L)`,
`X |o| Y` iff `X' |o| Y'` for all `X' ≪̊ X`, `Y' ≪̊ Y` in `𝒜(L)`. Necessity is Mag 3
(`mag3_hat`); sufficiency is his proof for `I_{<a}` against a finite strate, and the cases
he leaves, checked here. -/
@[montpellier "156-9, 11"]
theorem lemme_p11 (X Y : HStrate L) :
    hdis X Y ↔ ∀ X' ∈ ombo X, ∀ Y' ∈ ombo Y, dis X' Y' := by
  constructor
  · rintro (h | h) X' hX Y' hY
    · exact dis_iff_posLt.2 (Or.inl (mag3_hat h hX hY))
    · exact dis_iff_posLt.2 (Or.inr (mag3_hat h hY hX))
  · intro h
    have hs : ∀ Y' ∈ ombo Y, ∀ X' ∈ ombo X, dis Y' X' :=
      fun Y' hY X' hX => dis_symm (h X' hX Y' hY)
    cases X with
    | cell X =>
      cases Y with
      | cell Y => exact hdis_cell.2 (h X (cintLe_refl X) Y (cintLe_refl Y))
      | left b hb => exact Or.inr (hlt_left_cell hb X fun X' hX' => hs X' hX' X (cintLe_refl X))
      | right b hb =>
        exact Or.inl (hlt_cell_right hb X fun X' hX' => hs X' hX' X (cintLe_refl X))
    | left a ha =>
      cases Y with
      | cell Y => exact Or.inl (hlt_left_cell ha Y fun X' hX' => h X' hX' Y (cintLe_refl Y))
      | left b hb => exact (not_left_left ha hb h).elim
      | right b hb => exact Or.inl (hlt_left_right ha hb h)
    | right a ha =>
      cases Y with
      | cell Y => exact Or.inr (hlt_cell_right ha Y fun X' hX' => h X' hX' Y (cintLe_refl Y))
      | left b hb => exact Or.inr (hlt_left_right hb ha hs)
      | right b hb => exact (not_right_right ha hb h).elim

/-- The Lemme of page 11 in the one-sided form of the modernised reading: for `Y ∈ 𝒜(L)`,
`X |o| Y` iff `X' |o| Y` for every `X' ≪̊ X` in `𝒜(L)`. -/
theorem lemme_p11_cell (X : HStrate L) (Y : Cell L) :
    hdis X (cell Y) ↔ ∀ X' ∈ ombo X, dis X' Y := by
  rw [lemme_p11]
  constructor
  · intro h X' hX'
    exact h X' hX' Y (cintLe_refl Y)
  · intro h X' hX' Y' hY'
    exact isMagasin'_cell.mag3' X' Y X' Y' (h X' hX') (cintLe_refl X') hY'

/-- The Lemme of page 11 with `Omb°` read as our transcription reads page 9 (`X ≤ a`) is
false: in `L = Fin 3`, `I_{<1} |o| I_{>1}`, but the point `1` is in both shadows. -/
theorem lemme_p11_page_false :
    ¬ ∀ X Y : HStrate (Fin 3),
      hdis X Y ↔ ∀ X' ∈ omboPage X, ∀ Y' ∈ omboPage Y, dis X' Y' := by
  intro h
  have h1 : ¬ IsMin (1 : Fin 3) := not_isMin_iff.2 ⟨0, by decide⟩
  have h2 : ¬ IsMax (1 : Fin 3) := not_isMax_iff.2 ⟨2, by decide⟩
  have hd : hdis (left 1 h1) (right 1 h2) := Or.inl ((hlt_left_right_iff h1 h2).2 le_rfl)
  exact dis_irrefl (pt 1) ((h _ _).1 hd (pt 1) (Or.inl rfl) (pt 1) (Or.inl rfl))

end Hat

/-! ## The complementary préfigure and the theorem of page 15 (pages 12 to 15) -/

section Complement

open HStrate

/-- `cosupp°_𝒜(𝔉)`: the strates of `𝒜(L)` disjoint from every element of `𝔉 ⊂ 𝒜̂(L)`. -/
@[montpellier "156-9, 15"]
def hcosupp (F : Set (HStrate L)) : Set (Cell L) := {Z | ∀ X ∈ F, hdis X (cell Z)}

/-- `supp°_𝒜(𝔉) = cosupp°(cosupp°_𝒜 𝔉)`. -/
@[montpellier "156-9, 15"]
def hsupp (F : Set (HStrate L)) : Set (Cell L) := cosupp (hcosupp F)

/-- `Omb°_𝒜(𝔉) = ⋃_{X ∈ 𝔉} Omb°_𝒜(X)` (page 14). -/
@[montpellier "156-9, 14"]
def hOmb (F : Set (HStrate L)) : Set (Cell L) := ⋃ X ∈ F, ombo X

/-- `δ𝔉 = ⋃_{X ∈ 𝔉} δX` (page 12). -/
@[montpellier "156-9, 12"]
def hdelta (F : Set (HStrate L)) : Set L := ⋃ X ∈ F, hverts X

/-- The interstitial strates (« généralisées ») of a flag `T` (page 12): the points of `T`, the
`I_{t,t'}` for consecutive `t < t'` in `T`, `I_{<t₁}` for `t₁ = min T` and `I_{>tₙ}` for
`tₙ = max T`. -/
@[montpellier "156-9, 12"]
def HInterstitial (T : Set L) : HStrate L → Prop
  | cell X => Interstitial T X
  | left a _ => a ∈ T ∧ ∀ t ∈ T, a ≤ t
  | right a _ => a ∈ T ∧ ∀ t ∈ T, t ≤ a

/-- `𝔉̂`, the largest `𝒜̂`-préfigure with `δ𝔉̂ = T` (page 12). -/
@[montpellier "156-9, 12"]
def hatF (T : Set L) : Set (HStrate L) := {X | HInterstitial T X}

/-- The complementary préfigure `𝔉* = 𝔉̂ ∖ 𝔉`, `𝔉̂` formed on `T = δ𝔉` (page 13). -/
@[montpellier "156-9, 13"]
def star (F : Set (HStrate L)) : Set (HStrate L) := hatF (hdelta F) \ F

/-- An `𝒜̂`-préfigure (page 12): a finite part of `𝒜̂(L)` totally ordered by `≤`. -/
@[montpellier "156-9, 12"]
def IsHPrefig (F : Set (HStrate L)) : Prop := F.Finite ∧ IsChain hle F

theorem mem_hOmb {F : Set (HStrate L)} {Z : Cell L} : Z ∈ hOmb F ↔ ∃ X ∈ F, Z ∈ ombo X := by
  simp [hOmb]

theorem mem_hdelta {F : Set (HStrate L)} {t : L} : t ∈ hdelta F ↔ ∃ X ∈ F, t ∈ hverts X := by
  simp [hdelta]

theorem hdelta_finite {F : Set (HStrate L)} (hF : F.Finite) : (hdelta F).Finite :=
  hF.biUnion fun X _ => hverts_finite X

theorem hdis_of_isChain {F : Set (HStrate L)} (hF : IsChain hle F) {X Y : HStrate L}
    (hX : X ∈ F) (hY : Y ∈ F) (hne : X ≠ Y) : hdis X Y := by
  rcases hF hX hY hne with (e | h) | (e | h)
  · exact absurd e hne
  · exact Or.inl h
  · exact absurd e.symm hne
  · exact Or.inr h

/-- `δ𝔉` is a flag. -/
theorem isChain_hdelta {F : Set (HStrate L)} (hF : IsChain hle F) :
    IsChain (· ≤ ·) (hdelta F) := by
  intro x hx y hy _
  obtain ⟨X, hX, hxX⟩ := mem_hdelta.1 hx
  obtain ⟨Y, hY, hyY⟩ := mem_hdelta.1 hy
  by_cases e : X = Y
  · subst e
    exact hverts_comparable X hxX hyY
  · rcases hdis_of_isChain hF hX hY e with h | h
    · exact Or.inl (hlt_verts h hxX hyY)
    · exact Or.inr (hlt_verts h hyY hxX)

theorem hverts_subset_of_interstitial {T : Set L} {X : HStrate L} (h : HInterstitial T X) :
    hverts X ⊆ T := by
  cases X with
  | cell X =>
    rcases X with x | s
    · intro u hu
      rw [show u = x from hu]
      exact h
    · intro u hu
      rcases hu with rfl | hu
      · exact h.1
      · rw [show u = s.val.2 from hu]
        exact h.2.1
  | left a _ =>
    intro u hu
    rw [show u = a from hu]
    exact h.1
  | right a _ =>
    intro u hu
    rw [show u = a from hu]
    exact h.1

/-- The elements of a préfigure `𝔉` are interstitial for `δ𝔉`: `𝔉 ⊂ 𝔉̂` (page 12). -/
theorem interstitial_of_mem {F : Set (HStrate L)} (hF : IsChain hle F) {X : HStrate L}
    (hX : X ∈ F) : HInterstitial (hdelta F) X := by
  cases X with
  | cell X =>
    rcases X with x | ⟨⟨a, b⟩, hab⟩
    · exact mem_hdelta.2 ⟨_, hX, rfl⟩
    · refine ⟨mem_hdelta.2 ⟨_, hX, Or.inl rfl⟩, mem_hdelta.2 ⟨_, hX, Or.inr rfl⟩, ?_⟩
      rintro t ht ⟨h1, h2⟩
      obtain ⟨W, hW, htW⟩ := mem_hdelta.1 ht
      by_cases e : W = cell (iv a b hab)
      · subst e
        rcases mem_verts_lo_hi (X := iv a b hab) htW with rfl | rfl
        · exact lt_irrefl _ h1
        · exact lt_irrefl _ h2
      · rcases hdis_of_isChain hF hW hX e with h | h
        · have := hlt_verts h htW (show a ∈ hverts (cell (iv a b hab)) from Or.inl rfl)
          order
        · have := hlt_verts h (show b ∈ hverts (cell (iv a b hab)) from Or.inr rfl) htW
          order
  | left a ha =>
    refine ⟨mem_hdelta.2 ⟨_, hX, rfl⟩, fun t ht => ?_⟩
    obtain ⟨W, hW, htW⟩ := mem_hdelta.1 ht
    by_cases e : W = left a ha
    · subst e
      exact le_of_eq (show t = a from htW).symm
    · rcases hdis_of_isChain hF hW hX e with h | h
      · exact (h.2.2.1 trivial).elim
      · exact hlt_verts h rfl htW
  | right a ha =>
    refine ⟨mem_hdelta.2 ⟨_, hX, rfl⟩, fun t ht => ?_⟩
    obtain ⟨W, hW, htW⟩ := mem_hdelta.1 ht
    by_cases e : W = right a ha
    · subst e
      exact le_of_eq (show t = a from htW)
    · rcases hdis_of_isChain hF hW hX e with h | h
      · exact hlt_verts h htW rfl
      · exact (h.2.2.2 trivial).elim

/-- The interstitial strates of a flag are mutually disjoint: `𝔉̂` is a chain (page 12). -/
theorem hdis_of_interstitial {T : Set L} (hT : IsChain (· ≤ ·) T) {X Y : HStrate L}
    (hX : HInterstitial T X) (hY : HInterstitial T Y) (hne : X ≠ Y) : hdis X Y := by
  have vX := hverts_subset_of_interstitial hX
  have vY := hverts_subset_of_interstitial hY
  cases X with
  | cell X =>
    cases Y with
    | cell Y =>
      have hc := isPrefig_canonFig hT
      rcases isPrefig_iff.1 hc X hX Y hY with e | d
      · exact (hne (congrArg cell e)).elim
      · exact hdis_cell.2 d
    | left b hb =>
      refine Or.inr ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
      rw [show x = b from hx]
      exact hY.2 y (vX hy)
    | right b hb =>
      refine Or.inl ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
      rw [show y = b from hy]
      exact hY.2 x (vX hx)
  | left a ha =>
    cases Y with
    | cell Y =>
      refine Or.inl ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
      rw [show x = a from hx]
      exact hX.2 y (vY hy)
    | left b hb =>
      have e : a = b := le_antisymm (hX.2 b hY.1) (hY.2 a hX.1)
      subst e
      exact (hne rfl).elim
    | right b hb => exact Or.inl ((hlt_left_right_iff ha hb).2 (hX.2 b hY.1))
  | right a ha =>
    cases Y with
    | cell Y =>
      refine Or.inr ⟨nofun, fun x hx y hy => ?_, fun h => h, fun h => h⟩
      rw [show y = a from hy]
      exact hX.2 x (vY hx)
    | left b hb => exact Or.inr ((hlt_left_right_iff hb ha).2 (hY.2 a hX.1))
    | right b hb =>
      have e : a = b := le_antisymm (hY.2 a hX.1) (hX.2 b hY.1)
      subst e
      exact (hne rfl).elim

/-- A finite non-empty flag `T` and a gap `[u, v]` that no element of `T` enters: either two
consecutive elements of `T` frame the gap, or it lies below `min T`, or above `max T`. -/
theorem exists_gap {T : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite) (hne : T.Nonempty)
    {u v : L} (h : ∀ t ∈ T, t ≤ u ∨ v ≤ t) :
    (∃ s ∈ T, ∃ s' ∈ T, s ≤ u ∧ v ≤ s' ∧ ∀ t ∈ T, t ≤ s ∨ s' ≤ t) ∨
      (∃ s' ∈ T, v ≤ s' ∧ ∀ t ∈ T, s' ≤ t) ∨ (∃ s ∈ T, s ≤ u ∧ ∀ t ∈ T, t ≤ s) := by
  have hmax : ∀ A ⊆ T, A.Nonempty → ∃ s ∈ A, ∀ t ∈ A, t ≤ s := by
    intro A hA hAne
    obtain ⟨s, hs⟩ := (hfin.subset hA).exists_maximal hAne
    refine ⟨s, hs.prop, fun t ht => ?_⟩
    rcases eq_or_ne t s with rfl | hts
    · exact le_rfl
    rcases hT (hA ht) (hA hs.prop) hts with h | h
    · exact h
    · exact hs.2 ht h
  have hmin : ∀ A ⊆ T, A.Nonempty → ∃ s ∈ A, ∀ t ∈ A, s ≤ t := by
    intro A hA hAne
    obtain ⟨s, hs⟩ := (hfin.subset hA).exists_minimal hAne
    refine ⟨s, hs.prop, fun t ht => ?_⟩
    rcases eq_or_ne t s with rfl | hts
    · exact le_rfl
    rcases hT (hA ht) (hA hs.prop) hts with h | h
    · exact hs.2 ht h
    · exact h
  by_cases hA : {t ∈ T | t ≤ u}.Nonempty
  · obtain ⟨s, ⟨hsT, hsu⟩, hs⟩ := hmax _ (Set.sep_subset _ _) hA
    by_cases hB : {t ∈ T | v ≤ t}.Nonempty
    · obtain ⟨s', ⟨hs'T, hs'v⟩, hs'⟩ := hmin _ (Set.sep_subset _ _) hB
      refine Or.inl ⟨s, hsT, s', hs'T, hsu, hs'v, fun t ht => ?_⟩
      rcases h t ht with h1 | h1
      · exact Or.inl (hs t ⟨ht, h1⟩)
      · exact Or.inr (hs' t ⟨ht, h1⟩)
    · refine Or.inr (Or.inr ⟨s, hsT, hsu, fun t ht => ?_⟩)
      rcases h t ht with h1 | h1
      · exact hs t ⟨ht, h1⟩
      · exact (hB ⟨t, ht, h1⟩).elim
  · obtain ⟨t₀, ht₀⟩ := hne
    have hB : {t ∈ T | v ≤ t}.Nonempty := by
      rcases h t₀ ht₀ with h1 | h1
      · exact (hA ⟨t₀, ht₀, h1⟩).elim
      · exact ⟨t₀, ht₀, h1⟩
    obtain ⟨s', ⟨hs'T, hs'v⟩, hs'⟩ := hmin _ (Set.sep_subset _ _) hB
    refine Or.inr (Or.inl ⟨s', hs'T, hs'v, fun t ht => ?_⟩)
    rcases h t ht with h1 | h1
    · exact (hA ⟨t, ht, h1⟩).elim
    · exact hs' t ⟨ht, h1⟩

/-- The first equality of the Théorème of page 15, for every part `𝔉` of `𝒜̂(L)`: it is the
Lemme of page 11. -/
@[montpellier "156-9, 15"]
theorem hcosupp_eq_cosupp_hOmb (F : Set (HStrate L)) : hcosupp F = cosupp (hOmb F) := by
  ext Z
  constructor
  · intro h Y hY
    obtain ⟨X, hX, hYX⟩ := mem_hOmb.1 hY
    exact (lemme_p11_cell X Z).1 (h X hX) Y hYX
  · intro h X hX
    exact (lemme_p11_cell X Z).2 fun X' hX' => h X' (mem_hOmb.2 ⟨X, hX, hX'⟩)

/-- `Omb°_𝒜(𝔉*) ⊂ cosupp°_𝒜(𝔉)`: `𝔉̂` is a chain and the Lemme carries disjointness to the
shadows. -/
theorem hOmb_star_subset {F : Set (HStrate L)} (hF : IsChain hle F) :
    hOmb (star F) ⊆ hcosupp F := by
  intro Z hZ X hX
  obtain ⟨Y, ⟨hYi, hYF⟩, hZY⟩ := mem_hOmb.1 hZ
  have hne : X ≠ Y := fun e => hYF (e ▸ hX)
  have hXY := hdis_of_interstitial (isChain_hdelta hF) (interstitial_of_mem hF hX) hYi hne
  rw [lemme_p11_cell]
  intro X' hX'
  exact (lemme_p11 X Y).1 hXY X' hX' Z hZY

/-- `cosupp°_𝒜(𝔉) ⊂ Omb°_𝒜(𝔉*)`: a strate disjoint from all of `𝔉` lies in a gap of `δ𝔉`,
inside an interstitial strate, which is then not in `𝔉`. -/
theorem hcosupp_subset_hOmb_star {F : Set (HStrate L)} (hF : IsChain hle F)
    (hfin : (hdelta F).Finite) (hne : F.Nonempty) : hcosupp F ⊆ hOmb (star F) := by
  intro Z hZ
  have hT := isChain_hdelta hF
  have hTne : (hdelta F).Nonempty := by
    obtain ⟨X₀, hX₀⟩ := hne
    obtain ⟨t, ht⟩ := hverts_nonempty X₀
    exact ⟨t, mem_hdelta.2 ⟨X₀, hX₀, ht⟩⟩
  have hside : ∀ t ∈ hdelta F, t ≤ lo Z ∨ hi Z ≤ t := by
    intro t ht
    obtain ⟨X, hX, htX⟩ := mem_hdelta.1 ht
    rcases hZ X hX with h | h
    · exact Or.inl (hlt_verts h htX (lo_mem_verts Z))
    · exact Or.inr (hlt_verts h (hi_mem_verts Z) htX)
  suffices ∃ Y, HInterstitial (hdelta F) Y ∧ Z ∈ ombo Y by
    obtain ⟨Y, hY, hZY⟩ := this
    refine mem_hOmb.2 ⟨Y, ⟨hY, fun hYF => ?_⟩, hZY⟩
    exact dis_irrefl Z ((lemme_p11_cell Y Z).1 (hZ Y hYF) Z hZY)
  rcases Z with z | ⟨⟨c, d⟩, hcd⟩
  · by_cases hz : z ∈ hdelta F
    · exact ⟨cell (pt z), hz, cintLe_refl (pt z)⟩
    have hside' : ∀ t ∈ hdelta F, t ≤ z ∨ z ≤ t := hside
    have hne' : ∀ t ∈ hdelta F, t ≠ z := fun t ht e => hz (e ▸ ht)
    rcases exists_gap hT hfin hTne hside' with
      ⟨s, hs, s', hs', h1, h2, h3⟩ | ⟨s', hs', h2, h3⟩ | ⟨s, hs, h1, h3⟩
    · have l1 : s < z := lt_of_le_of_ne h1 (hne' s hs)
      have l2 : z < s' := lt_of_le_of_ne h2 fun e => hne' s' hs' e.symm
      refine ⟨cell (iv s s' (l1.trans l2)), ⟨hs, hs', fun t ht ⟨a1, a2⟩ => ?_⟩, l1, l2⟩
      rcases h3 t ht with h | h <;> order
    · have l2 : z < s' := lt_of_le_of_ne h2 fun e => hne' s' hs' e.symm
      exact ⟨left s' (not_isMin_iff.2 ⟨z, l2⟩), ⟨hs', h3⟩, l2⟩
    · have l1 : s < z := lt_of_le_of_ne h1 (hne' s hs)
      exact ⟨right s (not_isMax_iff.2 ⟨z, l1⟩), ⟨hs, h3⟩, l1⟩
  · have hcd' : c < d := hcd
    have hside' : ∀ t ∈ hdelta F, t ≤ c ∨ d ≤ t := hside
    rcases exists_gap hT hfin hTne hside' with
      ⟨s, hs, s', hs', h1, h2, h3⟩ | ⟨s', hs', h2, h3⟩ | ⟨s, hs, h1, h3⟩
    · refine ⟨cell (iv s s' (by order)), ⟨hs, hs', fun t ht ⟨a1, a2⟩ => ?_⟩, h1, h2⟩
      rcases h3 t ht with h | h <;> order
    · exact ⟨left s' (not_isMin_iff.2 ⟨c, by order⟩), ⟨hs', h3⟩, h2⟩
    · exact ⟨right s (not_isMax_iff.2 ⟨d, by order⟩), ⟨hs, h3⟩, h1⟩

/-- The Théorème of page 15 for a non-empty chain `𝔉` of `𝒜̂(L)` with `δ𝔉` finite. -/
theorem theoreme_p15_of_finite_delta {F : Set (HStrate L)} (hF : IsChain hle F)
    (hfin : (hdelta F).Finite) (hne : F.Nonempty) :
    hcosupp F = cosupp (hOmb F) ∧ cosupp (hOmb F) = hOmb (star F) := by
  refine ⟨hcosupp_eq_cosupp_hOmb F, ?_⟩
  rw [← hcosupp_eq_cosupp_hOmb]
  exact Set.Subset.antisymm (hcosupp_subset_hOmb_star hF hfin hne) (hOmb_star_subset hF)

/-- **9.6, Théorème (page 15)**: for a non-empty `𝒜̂`-préfigure `𝔉`,
`cosupp°_𝒜(𝔉) = cosupp°(Omb°_𝒜 𝔉) = Omb°_𝒜(𝔉*)`. -/
@[montpellier "156-9, 15"]
theorem theoreme_p15 {F : Set (HStrate L)} (hF : IsHPrefig F) (hne : F.Nonempty) :
    hcosupp F = cosupp (hOmb F) ∧ cosupp (hOmb F) = hOmb (star F) :=
  theoreme_p15_of_finite_delta hF.2 (hdelta_finite hF.1) hne

theorem hdelta_star_subset (F : Set (HStrate L)) : hdelta (star F) ⊆ hdelta F := by
  intro t ht
  obtain ⟨X, ⟨hX, -⟩, htX⟩ := mem_hdelta.1 ht
  exact hverts_subset_of_interstitial hX htX

/-- `𝔉*` is a chain. -/
theorem isChain_star {F : Set (HStrate L)} (hF : IsChain hle F) : IsChain hle (star F) := by
  intro X hX Y hY hne
  rcases hdis_of_interstitial (isChain_hdelta hF) hX.1 hY.1 hne with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

/-- The first equality of Corollaire 1 (page 15), `supp°_𝒜(𝔉) = supp°(Omb°_𝒜 𝔉)`, for every
part `𝔉`. -/
@[montpellier "156-9, 15"]
theorem hsupp_eq_supp_hOmb (F : Set (HStrate L)) : hsupp F = supp (hOmb F) := by
  rw [hsupp, hcosupp_eq_cosupp_hOmb, supp]

/-- **9.7, Corollaire 1 (page 15), as on the page**: under `H_L`, for every non-empty
`𝒜̂`-préfigure `𝔉`, `supp°_𝒜(𝔉) = supp°(Omb°_𝒜 𝔉) = Omb°_𝒜(𝔉**)`. -/
@[montpellier "156-9, 15"]
def Cor1Page (L : Type*) [PartialOrder L] : Prop :=
  HypH L → ∀ F : Set (HStrate L), IsHPrefig F → F.Nonempty →
    hsupp F = supp (hOmb F) ∧ supp (hOmb F) = hOmb (star (star F))

theorem unit_eq_cell (Y : HStrate Unit) : Y = cell (pt ()) := by
  rcases Y with Y | ⟨a, h⟩ | ⟨a, h⟩
  · rcases Y with u | ⟨⟨a, b⟩, h⟩
    · rfl
    · exact absurd h (by simp)
  · exact absurd (fun b _ => le_of_eq (Subsingleton.elim a b)) h
  · exact absurd (fun b _ => le_of_eq (Subsingleton.elim b a)) h

/-- Corollaire 1 as on the page is false: `L` a point satisfies `H_L`, `𝔉 = {L}` has `𝔉* = ∅`,
and `supp° 𝔉` is all of `𝒜(L)` while `Omb°(𝔉**) = ∅`. -/
theorem cor1_page_false : ¬ Cor1Page Unit := by
  intro h
  have hH : HypH Unit := ⟨Or.inl ⟨(), fun _ => le_of_eq (Subsingleton.elim _ _)⟩,
    Or.inl ⟨(), fun _ => le_of_eq (Subsingleton.elim _ _)⟩⟩
  have hF : IsHPrefig ({cell (pt ())} : Set (HStrate Unit)) :=
    ⟨Set.finite_singleton _, Set.subsingleton_singleton.isChain⟩
  have e := (h hH _ hF (Set.singleton_nonempty _)).2
  have h1 : pt () ∈ supp (hOmb ({cell (pt ())} : Set (HStrate Unit))) :=
    subset_supp _ (mem_hOmb.2 ⟨_, rfl, cintLe_refl (pt ())⟩)
  rw [e] at h1
  obtain ⟨Y, hY, -⟩ := mem_hOmb.1 h1
  rw [unit_eq_cell Y] at hY
  obtain ⟨W, ⟨-, hWF⟩, -⟩ := mem_hdelta.1 hY.1
  exact hWF (by rw [unit_eq_cell W]; rfl)

/-- **9.7, Corollaire 1 (page 15), corrected**: with `𝔉* ≠ ∅` (the modernised reading's
hypothesis) in place of `H_L`, `supp°_𝒜(𝔉) = supp°(Omb°_𝒜 𝔉) = Omb°_𝒜(𝔉**)`, by the
Théorème applied to `𝔉` and to `𝔉*`. -/
theorem cor1_p15 {F : Set (HStrate L)} (hF : IsHPrefig F) (hne : F.Nonempty)
    (hstar : (star F).Nonempty) :
    hsupp F = supp (hOmb F) ∧ supp (hOmb F) = hOmb (star (star F)) := by
  have hfin := hdelta_finite hF.1
  have h1 := theoreme_p15_of_finite_delta hF.2 hfin hne
  have h2 := theoreme_p15_of_finite_delta (isChain_star hF.2)
    (hfin.subset (hdelta_star_subset F)) hstar
  refine ⟨hsupp_eq_supp_hOmb F, ?_⟩
  rw [supp, h1.2, h2.2]

end Complement

end Strates

end Grothendieck.Folder156_9
