/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Prefigures
import Grothendieck.Attr

/-!
# Folder 156-8, pages 118–124: the vertices of a préfigure, and the data that describe it

On 4 July 1986 (pages 117–126 of folder 156-8, chapter VIII of *Vers une géométrie des
formes*) Grothendieck sorts the vertices of a préfigure `Φ` of the magasin of an ordered set `L`
by their order `ord(a, Φ)`, the number of intervals of `Φ` of which `a` is a vertex (pages
118–119: isolated, border proper or improper, internal redundant or lacunary), and describes a
préfigure by data (pages 120–124): the figure `Ψ` of its maximal runs of intervals,
`a_1 < b_1 < ⋯ < a_n < b_n`; the proper border vertices `∂_0 ⊂ ∂Ψ`; the flag `Δ ⊃ ∂Ψ` of its
vertices; the lacunary vertices `Δ_lac ⊂ Δ_int = Δ ∩ Omb°(Ψ)`. The cells, `δ` (`deltaF`), `F_T`
(`canonFig`), préfigures (`IsPrefig`) and redundant vertices (`IsRedundantVertex`, `Irredundant`)
are those of `Folder156_8Magasin` and `Folder156_8Prefigures`.

**What the formalisation finds.** The Proposition of pages 121–124 holds as stated, for the
préfigures that are non-empty and have finitely many vertices (`Δ ∈ Drap*(𝓛)`), in any ordered
set `L`, without Hypothesis H: the data determine the préfigure, and every préfigure comes from
data (`prefigEquiv`), with all the identities the page lists (`δΦ = Δ`, `∂Φ = ∂Ψ`,
`∂_0 Φ = ∂_0`, `∂_imp Φ = ∂Ψ ∖ ∂_0`, `Φ_is = Δ_is`, `Φ_red = Δ_red`, `Φ_lac = Δ_lac`).
Corollary 1 of page 124 holds, both on the data and intrinsically.

## Main results

* Pages 118–119 (vertices): `IncBelow`, `IncAbove`, `incIv`, `ordV` (`ord(a, Φ)`), `ordV_eq`,
  `ordV_le_two`; `isolV`, `bordV`, `bord0V`, `intV`, `redV`, `lacV`; the Lemma of page 118,
  `pt_mem_of_mem_isolV`; `isRedundantVertex_iff` (a redundant vertex is an internal vertex in
  `Φ`).
* **8.28**, pages 121–124: `PrefigData` (the data 1°)–4°)), `PrefigData.Valid` (the conditions),
  `PrefigData.toPrefig` (the préfigure of page 123); `isPrefig_toPrefig`, `deltaF_toPrefig`,
  `bordV_toPrefig`, `bord0V_toPrefig`, `bordImp_toPrefig`, `intV_toPrefig`, `isolV_toPrefig`,
  `redV_toPrefig`, `lacV_toPrefig` (the « on aura » of page 124); uniqueness
  `toPrefig_injective` (through `D_eq`, `D` read off `Φ`); existence `dataOf`, `valid_dataOf`,
  `toPrefig_dataOf`; the bijection `prefigEquiv`.
* **8.29**, page 124, Corollary 1: `irredundant_toPrefig_iff` (`Φ` irredundant iff
  `Δ_lac = Δ_int`); intrinsically `irredundant_iff_lacV_eq_intV`.

## Proofs

The page gives the construction and the identities, without proof. Ours: on the data side, a
vertex `t ∈ Δ` is left to the right by an interval of `Φ` iff it is some `a_i` or interior to some
`S_{a_i, b_i}` (the next vertex of `Δ` stays in `[a_i, b_i]`), and reached from the left iff it is
some `b_i` or interior; the flag condition keeps left ends, right ends and interior points apart,
which gives the classification of vertices, and `D` is read off `Φ` as the `S_{a,b}` between a
vertex left to the right and one reached from the left with no border vertex in between. For
existence, a run of intervals of `Φ` started at a vertex is followed to the right (`run_right`)
or to the left (`run_left`) to the last vertex of `Δ` up to which every interstitial interval is in
`Φ` (a maximal element of a finite set), which is a border vertex.

## What differs from the page

* `Ψ` is given by its intervals `D` (`PrefigData.D`), a flag for `<|`: two distinct intervals
  `S_{a,b}`, `S_{a',b'}` of `D` have `b < a'` or `b' < a` (`Valid.flag`). The page also describes
  `Ψ` by the sequence `a_1 < b_1 < ⋯ < b_n`; `D` is that sequence paired.
* `Drap*(𝓛)` is read as the non-empty finite flags (as for `D` in 8.25), so the empty préfigure is
  left out.
* `ord(a, Φ)` is the cardinal (`Set.ncard`) of the set of intervals of `Φ` with `a` as a vertex;
  for a préfigure it is `0`, `1` or `2` (`ordV_eq`). Vertices of order `0` are taken in `δΦ`, as
  on page 118.

## Where the two transcriptions differ

* Page 124: ours reads « Toute préfigure s'obtient de façon unique… », the second transcription
  (Book V) « Toute figure s'obtient… »; préfigure is what the Proposition (page 122) states.
* Page 122: the first datum, the figure `Ψ`, is numbered « 1°) » in ours and « 4°) » in Book V;
  both then number `Δ` « 3°) », `Δ_lac` « 4°) » (over a struck « 3°) ») and `∂_0` « 2°) » (over a
  struck « 3°) »), and page 124 refers to « 1°) 2°) 3°) 4°) ». The numbering does not change the
  statement.

## Not formalised

The « présentation plus simple » and the complementary préfigure of pages 125–126.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) » (26 June – 4 July 1986), Folder 156-8, pp. 117–124 (reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

variable {L : Type*} [PartialOrder L]

/-! ## Zoology of the vertices (pages 118 and 119) -/

section Vertices

/-- `Φ` has an interval `S_{u,t}` ending at `t`. -/
def IncBelow (Φ : Set (Cell L)) (t : L) : Prop := ∃ u, ∃ h : u < t, iv u t h ∈ Φ

/-- `Φ` has an interval `S_{t,v}` starting at `t`. -/
def IncAbove (Φ : Set (Cell L)) (t : L) : Prop := ∃ v, ∃ h : t < v, iv t v h ∈ Φ

/-- The intervals of `Φ` of which `a` is a vertex, `{X ∈ Φ_1 | a ◁ X}` (page 118). -/
def incIv (Φ : Set (Cell L)) (a : L) : Set (Cell L) := {X | X ∈ Φ ∧ X ≠ pt a ∧ cle (pt a) X}

/-- The order `ord(a, Φ)` of `a` with respect to `Φ` (page 118). -/
@[montpellier "156-8, 118"]
noncomputable def ordV (Φ : Set (Cell L)) (a : L) : ℕ := (incIv Φ a).ncard

/-- The isolated vertices `Φ_is` (page 118): vertices of order `0`. -/
@[montpellier "156-8, 118"]
def isolV (Φ : Set (Cell L)) : Set L := {a | a ∈ deltaF Φ ∧ ordV Φ a = 0}

/-- The border `∂Φ` (page 118): the vertices of order `1`. -/
@[montpellier "156-8, 118"]
def bordV (Φ : Set (Cell L)) : Set L := {a | ordV Φ a = 1}

/-- The proper border vertices `∂_0 Φ = Φ_0 ∩ ∂Φ` (page 118). -/
@[montpellier "156-8, 118"]
def bord0V (Φ : Set (Cell L)) : Set L := {a | a ∈ bordV Φ ∧ pt a ∈ Φ}

/-- The internal vertices `δ_int Φ` (page 118): the vertices of order `2`. -/
@[montpellier "156-8, 118"]
def intV (Φ : Set (Cell L)) : Set L := {a | ordV Φ a = 2}

/-- The redundant vertices `Φ_red` (page 119): internal vertices in `Φ`. -/
@[montpellier "156-8, 119"]
def redV (Φ : Set (Cell L)) : Set L := {a | a ∈ intV Φ ∧ pt a ∈ Φ}

/-- The lacunary vertices `Φ_lac` (page 119): internal vertices not in `Φ`. -/
@[montpellier "156-8, 119"]
def lacV (Φ : Set (Cell L)) : Set L := {a | a ∈ intV Φ ∧ pt a ∉ Φ}

theorem iv_ne_pt {u v : L} (h : u < v) (a : L) : iv u v h ≠ pt a := Sum.inr_ne_inl

theorem lo_unique {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {a b c : L} {hab : a < b} {hac : a < c}
    (h1 : iv a b hab ∈ Φ) (h2 : iv a c hac ∈ Φ) : b = c := by
  rcases isPrefig_iff.1 hΦ _ h1 _ h2 with he | hd
  · simp only [iv, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact he.2
  · rcases dis_iff_posLt.1 hd with h | h
    · exact (lt_irrefl _ (hab.trans_le (posLt_iff.1 h).1)).elim
    · exact (lt_irrefl _ (hac.trans_le (posLt_iff.1 h).1)).elim

theorem hi_unique {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {a b c : L} {hac : a < c} {hbc : b < c}
    (h1 : iv a c hac ∈ Φ) (h2 : iv b c hbc ∈ Φ) : a = b := by
  rcases isPrefig_iff.1 hΦ _ h1 _ h2 with he | hd
  · simp only [iv, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact he.1
  · rcases dis_iff_posLt.1 hd with h | h
    · exact (lt_irrefl _ (hbc.trans_le (posLt_iff.1 h).1)).elim
    · exact (lt_irrefl _ (hac.trans_le (posLt_iff.1 h).1)).elim

theorem mem_incIv {Φ : Set (Cell L)} {a : L} {X : Cell L} :
    X ∈ incIv Φ a ↔ X ∈ Φ ∧ ∃ s : {p : L × L // p.1 < p.2}, X = .inr s ∧
      (a = s.val.1 ∨ a = s.val.2) := by
  simp only [incIv, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨fun ⟨hne, hc⟩ => ?_, ?_⟩
  · rcases cle_pt_iff.1 hc with h | ⟨s, rfl, hs⟩
    · exact (hne h).elim
    · exact ⟨s, rfl, hs⟩
  · rintro ⟨s, rfl, hs⟩
    exact ⟨Sum.inr_ne_inl, cle_pt_iff.2 (Or.inr ⟨s, rfl, hs⟩)⟩

open Classical in
/-- For a préfigure, `ord(a, Φ)` counts an interval of `Φ` ending at `a` and one starting at `a`;
in particular `ord(a, Φ) ∈ {0, 1, 2}` (page 118). -/
@[montpellier "156-8, 118"]
theorem ordV_eq {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (a : L) :
    ordV Φ a = (if IncBelow Φ a then 1 else 0) + (if IncAbove Φ a then 1 else 0) := by
  have key : ∀ X, X ∈ incIv Φ a ↔
      (∃ u, ∃ h : u < a, X = iv u a h ∧ X ∈ Φ) ∨ (∃ v, ∃ h : a < v, X = iv a v h ∧ X ∈ Φ) := by
    intro X
    rw [mem_incIv]
    constructor
    · rintro ⟨hX, ⟨⟨u, v⟩, huv⟩, rfl, rfl | rfl⟩
      · exact Or.inr ⟨v, huv, rfl, hX⟩
      · exact Or.inl ⟨u, huv, rfl, hX⟩
    · rintro (⟨u, h, rfl, hX⟩ | ⟨v, h, rfl, hX⟩)
      · exact ⟨hX, _, rfl, Or.inr rfl⟩
      · exact ⟨hX, _, rfl, Or.inl rfl⟩
  unfold ordV
  by_cases hb : IncBelow Φ a <;> by_cases ha : IncAbove Φ a <;> simp only [hb, ha, ↓reduceIte]
  · obtain ⟨u, hu, hU⟩ := hb
    obtain ⟨v, hv, hV⟩ := ha
    have : incIv Φ a = {iv u a hu, iv a v hv} := by
      ext X
      rw [key, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨u', h', rfl, hX⟩ | ⟨v', h', rfl, hX⟩)
        · obtain rfl := hi_unique hΦ hX hU
          exact Or.inl rfl
        · obtain rfl := lo_unique hΦ hV hX
          exact Or.inr rfl
      · rintro (rfl | rfl)
        exacts [Or.inl ⟨u, hu, rfl, hU⟩, Or.inr ⟨v, hv, rfl, hV⟩]
    rw [this, Set.ncard_pair]
    intro he
    simp only [iv, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact hu.ne he.1
  · obtain ⟨u, hu, hU⟩ := hb
    have : incIv Φ a = {iv u a hu} := by
      ext X
      rw [key, Set.mem_singleton_iff]
      constructor
      · rintro (⟨u', h', rfl, hX⟩ | ⟨v', h', rfl, hX⟩)
        · obtain rfl := hi_unique hΦ hX hU
          rfl
        · exact (ha ⟨v', h', hX⟩).elim
      · rintro rfl
        exact Or.inl ⟨u, hu, rfl, hU⟩
    rw [this, Set.ncard_singleton]
  · obtain ⟨v, hv, hV⟩ := ha
    have : incIv Φ a = {iv a v hv} := by
      ext X
      rw [key, Set.mem_singleton_iff]
      constructor
      · rintro (⟨u', h', rfl, hX⟩ | ⟨v', h', rfl, hX⟩)
        · exact (hb ⟨u', h', hX⟩).elim
        · obtain rfl := lo_unique hΦ hV hX
          rfl
      · rintro rfl
        exact Or.inr ⟨v, hv, rfl, hV⟩
    rw [this, Set.ncard_singleton]
  · have : incIv Φ a = ∅ := by
      ext X
      rw [key]
      simp only [Set.mem_empty_iff_false, iff_false, not_or, not_exists, not_and]
      exact ⟨fun u h hX hm => hb ⟨u, h, hX ▸ hm⟩, fun v h hX hm => ha ⟨v, h, hX ▸ hm⟩⟩
    rw [this, Set.ncard_empty]

theorem ordV_le_two {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) (a : L) : ordV Φ a ≤ 2 := by
  rw [ordV_eq hΦ]
  split_ifs <;> omega

theorem mem_bordV {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {a : L} :
    a ∈ bordV Φ ↔ (IncBelow Φ a ↔ ¬ IncAbove Φ a) := by
  simp only [bordV, Set.mem_ofPred_eq, ordV_eq hΦ]
  by_cases hb : IncBelow Φ a <;> by_cases ha : IncAbove Φ a <;> simp [hb, ha]

theorem mem_intV {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {a : L} :
    a ∈ intV Φ ↔ IncBelow Φ a ∧ IncAbove Φ a := by
  simp only [intV, Set.mem_ofPred_eq, ordV_eq hΦ]
  by_cases hb : IncBelow Φ a <;> by_cases ha : IncAbove Φ a <;> simp [hb, ha]

theorem ordV_eq_zero {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {a : L} :
    ordV Φ a = 0 ↔ ¬ IncBelow Φ a ∧ ¬ IncAbove Φ a := by
  rw [ordV_eq hΦ]
  by_cases hb : IncBelow Φ a <;> by_cases ha : IncAbove Φ a <;> simp [hb, ha]

/-- **Lemma** (page 118): a vertex of order `0` is in `Φ`. -/
@[montpellier "156-8, 118"]
theorem pt_mem_of_mem_isolV {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {a : L} (ha : a ∈ isolV Φ) :
    pt a ∈ Φ := by
  obtain ⟨hδ, h0⟩ := ha
  obtain ⟨hb, hab⟩ := (ordV_eq_zero hΦ).1 h0
  obtain ⟨X, hX, haX⟩ := mem_deltaF.1 hδ
  rcases X with x | ⟨⟨u, v⟩, huv⟩
  · exact (show a = x from haX) ▸ hX
  · rcases haX with rfl | rfl
    · exact (hab ⟨v, huv, hX⟩).elim
    · exact (hb ⟨u, huv, hX⟩).elim

/-- A redundant vertex (`IsRedundantVertex`, page 115) is an internal vertex in `Φ`. -/
theorem isRedundantVertex_iff {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) {c : L} :
    IsRedundantVertex Φ c ↔ c ∈ redV Φ := by
  simp only [redV, Set.mem_ofPred_eq, mem_intV hΦ]
  constructor
  · rintro ⟨hP, X, hX, Y, hY, hXY, hXc, hYc, hcX, hcY⟩
    obtain ⟨-, s, rfl, hs⟩ := mem_incIv.1 ⟨hX, hXc, hcX⟩
    obtain ⟨-, t, rfl, ht⟩ := mem_incIv.1 ⟨hY, hYc, hcY⟩
    obtain ⟨⟨s1, s2⟩, hs12⟩ := s
    obtain ⟨⟨t1, t2⟩, ht12⟩ := t
    simp only at hs ht hs12 ht12
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact (hXY (by obtain rfl := lo_unique hΦ hX hY; rfl)).elim
    · exact ⟨⟨⟨_, ht12, hY⟩, ⟨_, hs12, hX⟩⟩, hP⟩
    · exact ⟨⟨⟨_, hs12, hX⟩, ⟨_, ht12, hY⟩⟩, hP⟩
    · exact (hXY (by obtain rfl := hi_unique hΦ hX hY; rfl)).elim
  · rintro ⟨⟨⟨u, hu, hU⟩, ⟨v, hv, hV⟩⟩, hP⟩
    refine ⟨hP, _, hU, _, hV, fun he => ?_, iv_ne_pt hu c, iv_ne_pt hv c,
      cle_pt_iff.2 (Or.inr ⟨_, rfl, Or.inr rfl⟩), cle_pt_iff.2 (Or.inr ⟨_, rfl, Or.inl rfl⟩)⟩
    simp only [iv, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at he
    exact hu.ne he.1

/-- **Corollary 1** (page 124), intrinsically: a préfigure is irredundant iff its lacunary
vertices are all its internal vertices, `Δ_lac = Δ_int`. -/
@[montpellier "156-8, 124"]
theorem irredundant_iff_lacV_eq_intV {Φ : Set (Cell L)} (hΦ : IsPrefig Φ) :
    Irredundant Φ ↔ lacV Φ = intV Φ := by
  simp only [Irredundant, isRedundantVertex_iff hΦ, redV, lacV, Set.mem_ofPred_eq, not_and]
  constructor
  · intro h
    ext a
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, h a ha⟩⟩
  · intro h a ha hP
    rw [← h] at ha
    exact ha.2 hP

end Vertices

/-! ## The data of a préfigure (pages 120 to 124) -/

section Data

/-- The data 1°)–4°) of the Proposition of pages 121–124. -/
@[ext]
structure PrefigData (L : Type*) [PartialOrder L] where
  /-- 1°) The intervals `X_i = S_{a_i, b_i}` of the figure `Ψ = ⋃ X̃_i`. -/
  D : Set {p : L × L // p.1 < p.2}
  /-- 2°) `∂_0 ⊂ ∂Ψ`, the proper border vertices. -/
  bd0 : Set L
  /-- 3°) the flag `Δ ⊃ ∂Ψ` of vertices. -/
  delta : Set L
  /-- 4°) `Δ_lac ⊂ Δ_int`, the lacunary vertices. -/
  lac : Set L

namespace PrefigData

variable (d : PrefigData L)

/-- `∂Ψ = δΨ = {a_1, b_1, …, a_n, b_n}` (page 122). -/
def bdPsi : Set L := {t | ∃ p ∈ d.D, t = p.val.1 ∨ t = p.val.2}

/-- The points of `Omb°(Ψ)`: interior to one of the `S_{a_i, b_i}`. -/
def ombIntPsi : Set L := {t | ∃ p ∈ d.D, p.val.1 < t ∧ t < p.val.2}

/-- `S_{u,v} ∈ Omb(Ψ)`: inside one of the `S_{a_i, b_i}`. -/
def InOmbPsi (u v : L) : Prop := ∃ p ∈ d.D, p.val.1 ≤ u ∧ v ≤ p.val.2

/-- `Δ_int = Δ ∩ Omb°(Ψ)` (page 123). -/
def dInt : Set L := d.delta ∩ d.ombIntPsi

/-- `Δ_is = (Δ ∖ ∂Ψ) ∖ Δ_int` (page 123). -/
def dIs : Set L := (d.delta \ d.bdPsi) \ d.dInt

/-- `Δ_red = Δ_int ∖ Δ_lac` (page 123). -/
def dRed : Set L := d.dInt \ d.lac

/-- The conditions on the data (pages 122–124): `D = (X_1 <| ⋯ <| X_n)` is a flag of intervals,
`a_1 < b_1 < a_2 < ⋯ < b_n`; `Δ ∈ Drap*(𝓛)` (a non-empty finite flag) contains `∂Ψ`;
`∂_0 ⊂ ∂Ψ`; `Δ_lac ⊂ Δ_int`. -/
@[montpellier "156-8, 122–124"]
structure Valid : Prop where
  flag : ∀ p ∈ d.D, ∀ q ∈ d.D, p ≠ q → p.val.2 < q.val.1 ∨ q.val.2 < p.val.1
  chain : IsChain (· ≤ ·) d.delta
  finite : d.delta.Finite
  nonempty : d.delta.Nonempty
  bd_sub : d.bdPsi ⊆ d.delta
  bd0_sub : d.bd0 ⊆ d.bdPsi
  lac_sub : d.lac ⊆ d.dInt

/-- The préfigure attached to the data (page 123): `Φ_0 = ∂_0 ∪ Δ_red ∪ Δ_is`, and `Φ_1` the
interstitial intervals of `Δ` in `Omb(Ψ)`. -/
@[montpellier "156-8, 123"]
def toPrefig : Set (Cell L) :=
  pt '' (d.bd0 ∪ d.dRed ∪ d.dIs) ∪
    Sum.inr '' {s | Interstitial d.delta (.inr s) ∧ d.InOmbPsi s.val.1 s.val.2}

variable {d}

theorem pt_mem_toPrefig {t : L} : pt t ∈ d.toPrefig ↔ t ∈ d.bd0 ∪ d.dRed ∪ d.dIs := by
  simp [toPrefig, pt]

theorem iv_mem_toPrefig {u v : L} {h : u < v} :
    iv u v h ∈ d.toPrefig ↔ Interstitial d.delta (iv u v h) ∧ d.InOmbPsi u v := by
  simp [toPrefig, iv]

theorem toPrefig_subset (hd : d.Valid) : d.toPrefig ⊆ canonFig d.delta := by
  rintro X (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
  · change t ∈ d.delta
    rcases ht with (ht | ht) | ht
    · exact hd.bd_sub (hd.bd0_sub ht)
    · exact ht.1.1
    · exact ht.1.1
  · exact hs.1

theorem isPrefig_toPrefig (hd : d.Valid) : IsPrefig d.toPrefig :=
  (isPrefig_canonFig hd.chain).mono (toPrefig_subset hd)

/-- Left ends, right ends and interior points of the `S_{a_i, b_i}` are pairwise distinct. -/
theorem Valid.not_left_interior (hd : d.Valid) {p q} (hp : p ∈ d.D) (hq : q ∈ d.D)
    (h1 : q.val.1 < p.val.1) (h2 : p.val.1 < q.val.2) : False := by
  by_cases he : p = q
  · subst he; exact lt_irrefl _ h1
  rcases hd.flag p hp q hq he with h | h
  · exact lt_irrefl _ (p.property.trans (h.trans h1))
  · exact lt_irrefl _ (h.trans h2)

theorem Valid.not_right_interior (hd : d.Valid) {p q} (hp : p ∈ d.D) (hq : q ∈ d.D)
    (h1 : q.val.1 < p.val.2) (h2 : p.val.2 < q.val.2) : False := by
  by_cases he : p = q
  · subst he; exact lt_irrefl _ h2
  rcases hd.flag p hp q hq he with h | h
  · exact lt_irrefl _ (h.trans h1)
  · exact lt_irrefl _ (h.trans (p.property.trans h2))

theorem Valid.not_left_right (hd : d.Valid) {p q} (hp : p ∈ d.D) (hq : q ∈ d.D)
    (h : p.val.1 = q.val.2) : False := by
  by_cases he : p = q
  · subst he; exact lt_irrefl _ (h ▸ p.property)
  rcases hd.flag p hp q hq he with h' | h'
  · exact lt_irrefl _ (p.property.trans (h'.trans (h ▸ q.property)))
  · exact lt_irrefl _ (h ▸ h')

/-- The next vertex of `Δ` after a point `t < b` of `Δ`, `b ∈ Δ`, is at most `b`. -/
theorem Valid.exists_next_le (hd : d.Valid) {t b : L} (ht : t ∈ d.delta) (hb : b ∈ d.delta)
    (htb : t < b) : ∃ v, ∃ h : t < v, v ≤ b ∧ Interstitial d.delta (iv t v h) := by
  obtain ⟨v, hv, htv, hn⟩ := exists_next hd.finite hb htb
  refine ⟨v, htv, ?_, ht, hv, hn⟩
  rcases comp_of_chain hd.chain hv hb with h | h
  · exact h
  · rcases eq_or_lt_of_le h with e | h
    · exact e ▸ le_rfl
    · exact (hn b hb ⟨htb, h⟩).elim

theorem Valid.exists_prev_ge (hd : d.Valid) {t a : L} (ht : t ∈ d.delta) (ha : a ∈ d.delta)
    (hat : a < t) : ∃ u, ∃ h : u < t, a ≤ u ∧ Interstitial d.delta (iv u t h) := by
  obtain ⟨u, hu, hut, hn⟩ := exists_prev hd.finite ha hat
  refine ⟨u, hut, ?_, hu, ht, hn⟩
  rcases comp_of_chain hd.chain ha hu with h | h
  · exact h
  · rcases eq_or_lt_of_le h with e | h
    · exact e ▸ le_rfl
    · exact (hn a ha ⟨h, hat⟩).elim

theorem incAbove_toPrefig (hd : d.Valid) {t : L} (ht : t ∈ d.delta) :
    IncAbove d.toPrefig t ↔ (∃ p ∈ d.D, t = p.val.1) ∨ t ∈ d.ombIntPsi := by
  constructor
  · rintro ⟨v, htv, hX⟩
    obtain ⟨-, p, hp, h1, h2⟩ := iv_mem_toPrefig.1 hX
    rcases eq_or_lt_of_le h1 with e | h1
    · exact Or.inl ⟨p, hp, e.symm⟩
    · exact Or.inr ⟨p, hp, h1, htv.trans_le h2⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, h1, h2⟩)
    · obtain ⟨v, htv, hvb, hI⟩ := hd.exists_next_le ht (hd.bd_sub ⟨p, hp, Or.inr rfl⟩)
        p.property
      exact ⟨v, htv, iv_mem_toPrefig.2 ⟨hI, p, hp, le_rfl, hvb⟩⟩
    · obtain ⟨v, htv, hvb, hI⟩ := hd.exists_next_le ht (hd.bd_sub ⟨p, hp, Or.inr rfl⟩) h2
      exact ⟨v, htv, iv_mem_toPrefig.2 ⟨hI, p, hp, h1.le, hvb⟩⟩

theorem incBelow_toPrefig (hd : d.Valid) {t : L} (ht : t ∈ d.delta) :
    IncBelow d.toPrefig t ↔ (∃ p ∈ d.D, t = p.val.2) ∨ t ∈ d.ombIntPsi := by
  constructor
  · rintro ⟨u, hut, hX⟩
    obtain ⟨-, p, hp, h1, h2⟩ := iv_mem_toPrefig.1 hX
    rcases eq_or_lt_of_le h2 with e | h2
    · exact Or.inl ⟨p, hp, e⟩
    · exact Or.inr ⟨p, hp, h1.trans_lt hut, h2⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, h1, h2⟩)
    · obtain ⟨u, hut, hau, hI⟩ := hd.exists_prev_ge ht (hd.bd_sub ⟨p, hp, Or.inl rfl⟩)
        p.property
      exact ⟨u, hut, iv_mem_toPrefig.2 ⟨hI, p, hp, hau, le_rfl⟩⟩
    · obtain ⟨u, hut, hau, hI⟩ := hd.exists_prev_ge ht (hd.bd_sub ⟨p, hp, Or.inl rfl⟩) h1
      exact ⟨u, hut, iv_mem_toPrefig.2 ⟨hI, p, hp, hau, h2.le⟩⟩

theorem mem_delta_of_incAbove {t : L} (h : IncAbove d.toPrefig t) :
    t ∈ d.delta := by
  obtain ⟨v, htv, hX⟩ := h
  exact (iv_mem_toPrefig.1 hX).1.1

theorem mem_delta_of_incBelow {t : L} (h : IncBelow d.toPrefig t) :
    t ∈ d.delta := by
  obtain ⟨u, hut, hX⟩ := h
  exact (iv_mem_toPrefig.1 hX).1.2.1

/-- `δΦ = Δ` (page 124). -/
@[montpellier "156-8, 124"]
theorem deltaF_toPrefig (hd : d.Valid) : deltaF d.toPrefig = d.delta := by
  refine Set.Subset.antisymm ?_ fun t ht => ?_
  · rw [← deltaF_canonFig d.delta]
    exact deltaF_mono (toPrefig_subset hd)
  rw [mem_deltaF]
  by_cases hP : t ∈ d.bd0 ∪ d.dRed ∪ d.dIs
  · exact ⟨pt t, pt_mem_toPrefig.2 hP, rfl⟩
  have hcase : t ∈ d.bdPsi ∨ t ∈ d.ombIntPsi := by
    by_contra hn
    push Not at hn
    exact hP (Or.inr ⟨⟨ht, hn.1⟩, fun h => hn.2 h.2⟩)
  rcases hcase with ⟨p, hp, rfl | rfl⟩ | hi
  · obtain ⟨v, htv, hX⟩ := (incAbove_toPrefig hd ht).2 (Or.inl ⟨p, hp, rfl⟩)
    exact ⟨_, hX, Or.inl rfl⟩
  · obtain ⟨u, hut, hX⟩ := (incBelow_toPrefig hd ht).2 (Or.inl ⟨p, hp, rfl⟩)
    exact ⟨_, hX, Or.inr rfl⟩
  · obtain ⟨v, htv, hX⟩ := (incAbove_toPrefig hd ht).2 (Or.inr hi)
    exact ⟨_, hX, Or.inl rfl⟩

theorem not_mem_ombIntPsi_of_bdPsi (hd : d.Valid) {t : L} (ht : t ∈ d.bdPsi) :
    t ∉ d.ombIntPsi := by
  rintro ⟨q, hq, h1, h2⟩
  obtain ⟨p, hp, rfl | rfl⟩ := ht
  · exact hd.not_left_interior hp hq h1 h2
  · exact hd.not_right_interior hp hq h1 h2

/-- `∂Φ = ∂Ψ` (page 124). -/
@[montpellier "156-8, 124"]
theorem bordV_toPrefig (hd : d.Valid) : bordV d.toPrefig = d.bdPsi := by
  ext t
  rw [mem_bordV (isPrefig_toPrefig hd)]
  by_cases ht : t ∈ d.delta
  · rw [incAbove_toPrefig hd ht, incBelow_toPrefig hd ht]
    constructor
    · intro h
      by_contra hn
      have hi : t ∉ d.ombIntPsi := fun hi => (h.1 (Or.inr hi)) (Or.inr hi)
      have hl : ¬ ∃ p ∈ d.D, t = p.val.1 := fun ⟨p, hp, e⟩ => hn ⟨p, hp, Or.inl e⟩
      have hr : ¬ ∃ p ∈ d.D, t = p.val.2 := fun ⟨p, hp, e⟩ => hn ⟨p, hp, Or.inr e⟩
      exact (h.2 (by simp [hl, hi])).elim (fun h' => hr h') fun h' => hi h'
    · intro hb
      have hi := not_mem_ombIntPsi_of_bdPsi hd hb
      obtain ⟨p, hp, hpt⟩ := hb
      rcases hpt with rfl | rfl
      · have hr : ¬ ∃ q ∈ d.D, p.val.1 = q.val.2 := fun ⟨q, hq, e⟩ => hd.not_left_right hp hq e
        simp only [hr, hi, or_false, false_iff, not_not]
        exact ⟨p, hp, rfl⟩
      · have hl : ¬ ∃ q ∈ d.D, p.val.2 = q.val.1 := fun ⟨q, hq, e⟩ =>
          hd.not_left_right hq hp e.symm
        simp only [hl, hi, or_false]
        exact ⟨fun _ => not_false, fun _ => ⟨p, hp, rfl⟩⟩
  · have ha : ¬ IncAbove d.toPrefig t := fun h => ht (mem_delta_of_incAbove h)
    have hb : ¬ IncBelow d.toPrefig t := fun h => ht (mem_delta_of_incBelow h)
    simp only [ha, hb, not_false_eq_true, iff_true, false_iff]
    exact fun h => ht (hd.bd_sub h)

theorem mem_intV_toPrefig (hd : d.Valid) {t : L} : t ∈ intV d.toPrefig ↔ t ∈ d.dInt := by
  rw [mem_intV (isPrefig_toPrefig hd)]
  by_cases ht : t ∈ d.delta
  · rw [incAbove_toPrefig hd ht, incBelow_toPrefig hd ht]
    refine ⟨fun ⟨hb, ha⟩ => ⟨ht, ?_⟩, fun h => ⟨Or.inr h.2, Or.inr h.2⟩⟩
    rcases ha with ⟨p, hp, rfl⟩ | hi
    · rcases hb with ⟨q, hq, e⟩ | hi
      · exact (hd.not_left_right hp hq e).elim
      · exact hi
    · exact hi
  · exact ⟨fun h => (ht (mem_delta_of_incAbove h.2)).elim, fun h => (ht h.1).elim⟩

/-- `Δ_int = δ_int Φ`: the internal vertices of `Φ` are `Δ ∩ Omb°(Ψ)`. -/
@[montpellier "156-8, 123"]
theorem intV_toPrefig (hd : d.Valid) : intV d.toPrefig = d.dInt :=
  Set.ext fun _ => mem_intV_toPrefig hd

/-- `Φ_is = Δ_is` (page 124). -/
@[montpellier "156-8, 124"]
theorem isolV_toPrefig (hd : d.Valid) : isolV d.toPrefig = d.dIs := by
  ext t
  simp only [isolV, Set.mem_ofPred_eq, deltaF_toPrefig hd, ordV_eq_zero (isPrefig_toPrefig hd),
    dIs, dInt, Set.mem_sdiff, Set.mem_inter_iff]
  constructor
  · rintro ⟨ht, hb, ha⟩
    rw [incAbove_toPrefig hd ht] at ha
    rw [incBelow_toPrefig hd ht] at hb
    refine ⟨⟨ht, ?_⟩, fun h => ha (Or.inr h.2)⟩
    rintro ⟨p, hp, rfl | rfl⟩
    exacts [ha (Or.inl ⟨p, hp, rfl⟩), hb (Or.inl ⟨p, hp, rfl⟩)]
  · rintro ⟨⟨ht, hbd⟩, hi⟩
    have hi' : t ∉ d.ombIntPsi := fun h => hi ⟨ht, h⟩
    rw [incAbove_toPrefig hd ht, incBelow_toPrefig hd ht]
    refine ⟨ht, ?_, ?_⟩ <;> rintro (⟨p, hp, rfl⟩ | h)
    exacts [hbd ⟨p, hp, Or.inr rfl⟩, hi' h, hbd ⟨p, hp, Or.inl rfl⟩, hi' h]

theorem not_mem_dInt_of_bdPsi (hd : d.Valid) {t : L} (ht : t ∈ d.bdPsi) : t ∉ d.dInt :=
  fun h => not_mem_ombIntPsi_of_bdPsi hd ht h.2

/-- `∂_0 Φ = ∂_0` (page 124). -/
@[montpellier "156-8, 124"]
theorem bord0V_toPrefig (hd : d.Valid) : bord0V d.toPrefig = d.bd0 := by
  ext t
  simp only [bord0V, Set.mem_ofPred_eq, bordV_toPrefig hd, pt_mem_toPrefig]
  refine ⟨fun ⟨hb, h⟩ => ?_, fun h => ⟨hd.bd0_sub h, Or.inl (Or.inl h)⟩⟩
  rcases h with (h | h) | h
  · exact h
  · exact (not_mem_dInt_of_bdPsi hd hb h.1).elim
  · exact (h.1.2 hb).elim

/-- `∂_imp Φ = ∂Ψ ∖ ∂_0` (page 124): the border vertices not in `Φ`. -/
@[montpellier "156-8, 124"]
theorem bordImp_toPrefig (hd : d.Valid) :
    {a | a ∈ bordV d.toPrefig ∧ pt a ∉ d.toPrefig} = d.bdPsi \ d.bd0 := by
  ext t
  have := Set.ext_iff.1 (bord0V_toPrefig hd) t
  simp only [bord0V, Set.mem_ofPred_eq, bordV_toPrefig hd] at this ⊢
  rw [Set.mem_sdiff, ← this]
  tauto

/-- `Φ_red = Δ_red` (page 124). -/
@[montpellier "156-8, 124"]
theorem redV_toPrefig (hd : d.Valid) : redV d.toPrefig = d.dRed := by
  ext t
  simp only [redV, Set.mem_ofPred_eq, mem_intV_toPrefig hd, pt_mem_toPrefig]
  refine ⟨fun ⟨hi, h⟩ => ?_, fun h => ⟨h.1, Or.inl (Or.inr h)⟩⟩
  rcases h with (h | h) | h
  · exact (not_mem_dInt_of_bdPsi hd (hd.bd0_sub h) hi).elim
  · exact h
  · exact (h.2 hi).elim

/-- `Φ_lac = Δ_lac` (page 124). -/
@[montpellier "156-8, 124"]
theorem lacV_toPrefig (hd : d.Valid) : lacV d.toPrefig = d.lac := by
  ext t
  simp only [lacV, Set.mem_ofPred_eq, mem_intV_toPrefig hd, pt_mem_toPrefig]
  refine ⟨fun ⟨hi, h⟩ => by_contra fun hl => h (Or.inl (Or.inr ⟨hi, hl⟩)), fun h => ?_⟩
  have hi := hd.lac_sub h
  refine ⟨hi, ?_⟩
  rintro ((h' | h') | h')
  · exact not_mem_dInt_of_bdPsi hd (hd.bd0_sub h') hi
  · exact h'.2 h
  · exact h'.2 hi

/-- `D` is read off `Φ`: its intervals are the `S_{a,b}` with `a`, `b` border vertices, `Φ`
leaving `a` to the right and reaching `b` from the left, with no border vertex in between. -/
theorem D_eq (hd : d.Valid) :
    d.D = {s | s.val.1 ∈ bordV d.toPrefig ∧ IncAbove d.toPrefig s.val.1 ∧
      s.val.2 ∈ bordV d.toPrefig ∧ IncBelow d.toPrefig s.val.2 ∧
      ∀ c ∈ bordV d.toPrefig, ¬ (s.val.1 < c ∧ c < s.val.2)} := by
  ext s
  simp only [Set.mem_ofPred_eq, bordV_toPrefig hd]
  constructor
  · intro hs
    have h1 : s.val.1 ∈ d.bdPsi := ⟨s, hs, Or.inl rfl⟩
    have h2 : s.val.2 ∈ d.bdPsi := ⟨s, hs, Or.inr rfl⟩
    refine ⟨h1, (incAbove_toPrefig hd (hd.bd_sub h1)).2 (Or.inl ⟨s, hs, rfl⟩), h2,
      (incBelow_toPrefig hd (hd.bd_sub h2)).2 (Or.inl ⟨s, hs, rfl⟩), fun c hc hcs => ?_⟩
    exact not_mem_ombIntPsi_of_bdPsi hd hc ⟨s, hs, hcs.1, hcs.2⟩
  · rintro ⟨h1, ha, h2, hb, hn⟩
    obtain ⟨p, hp, hp1⟩ := ((incAbove_toPrefig hd (hd.bd_sub h1)).1 ha).resolve_right
      (not_mem_ombIntPsi_of_bdPsi hd h1)
    obtain ⟨q, hq, hq2⟩ := ((incBelow_toPrefig hd (hd.bd_sub h2)).1 hb).resolve_right
      (not_mem_ombIntPsi_of_bdPsi hd h2)
    have hpq : p = q := by
      by_contra hne
      rcases hd.flag p hp q hq hne with h | h
      · exact hn p.val.2 ⟨p, hp, Or.inr rfl⟩ ⟨hp1 ▸ p.property, h.trans (hq2 ▸ q.property)⟩
      · exact lt_irrefl _ (s.property.trans (hq2 ▸ hp1 ▸ h))
    subst hpq
    have : s = p := Subtype.ext (Prod.ext hp1 hq2)
    exact this ▸ hp

/-- Uniqueness in the Proposition of pages 121–124: the data are determined by the préfigure. -/
@[montpellier "156-8, 124"]
theorem toPrefig_injective {d d' : PrefigData L} (hd : d.Valid) (hd' : d'.Valid)
    (h : d.toPrefig = d'.toPrefig) : d = d' := by
  ext1
  · rw [D_eq hd, D_eq hd', h]
  · rw [← bord0V_toPrefig hd, ← bord0V_toPrefig hd', h]
  · rw [← deltaF_toPrefig hd, ← deltaF_toPrefig hd', h]
  · rw [← lacV_toPrefig hd, ← lacV_toPrefig hd', h]

/-- **Corollary 1** (page 124), on the data: `Φ` is irredundant iff `Δ_lac = Δ_int`. -/
@[montpellier "156-8, 124"]
theorem irredundant_toPrefig_iff (hd : d.Valid) :
    Irredundant d.toPrefig ↔ d.lac = d.dInt := by
  rw [irredundant_iff_lacV_eq_intV (isPrefig_toPrefig hd), lacV_toPrefig hd, intV_toPrefig hd]

end PrefigData

/-! ### Every préfigure comes from data -/

section Existence

variable {Φ : Set (Cell L)}

theorem interstitial_of_mem (hΦ : IsPrefig Φ) {u v : L} {h : u < v} (hX : iv u v h ∈ Φ) :
    Interstitial (deltaF Φ) (iv u v h) :=
  (isPrefig_iff_subset_canonFig.1 hΦ).2 hX

theorem mem_deltaF_of_incAbove {t : L} (h : IncAbove Φ t) : t ∈ deltaF Φ :=
  let ⟨_, _, hX⟩ := h; mem_deltaF.2 ⟨_, hX, Or.inl rfl⟩

theorem mem_deltaF_of_incBelow {t : L} (h : IncBelow Φ t) : t ∈ deltaF Φ :=
  let ⟨_, _, hX⟩ := h; mem_deltaF.2 ⟨_, hX, Or.inr rfl⟩

theorem next_le {T : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite) {t b : L} (ht : t ∈ T)
    (hb : b ∈ T) (htb : t < b) : ∃ v, ∃ h : t < v, v ≤ b ∧ Interstitial T (iv t v h) := by
  obtain ⟨v, hv, htv, hn⟩ := exists_next hfin hb htb
  refine ⟨v, htv, ?_, ht, hv, hn⟩
  rcases comp_of_chain hT hv hb with h | h
  · exact h
  · rcases eq_or_lt_of_le h with e | h
    · exact e ▸ le_rfl
    · exact (hn b hb ⟨htb, h⟩).elim

theorem prev_ge {T : Set L} (hT : IsChain (· ≤ ·) T) (hfin : T.Finite) {t a : L} (ht : t ∈ T)
    (ha : a ∈ T) (hat : a < t) : ∃ u, ∃ h : u < t, a ≤ u ∧ Interstitial T (iv u t h) := by
  obtain ⟨u, hu, hut, hn⟩ := exists_prev hfin ha hat
  refine ⟨u, hut, ?_, hu, ht, hn⟩
  rcases comp_of_chain hT ha hu with h | h
  · exact h
  · rcases eq_or_lt_of_le h with e | h
    · exact e ▸ le_rfl
    · exact (hn a ha ⟨h, hat⟩).elim

/-- An interstitial interval inside an interstitial interval is that interval. -/
theorem iv_eq_of_interstitial {T : Set L} (hT : IsChain (· ≤ ·) T) {a b u v : L} {hab : a < b}
    {huv : u < v} (h1 : Interstitial T (iv a b hab)) (h2 : Interstitial T (iv u v huv))
    (hau : a ≤ u) (hvb : v ≤ b) : iv u v huv = iv a b hab := by
  obtain rfl : u = a := by
    rcases eq_or_lt_of_le hau with e | h
    · exact e.symm
    · exact (h1.2.2 u h2.1 ⟨h, huv.trans_le hvb⟩).elim
  obtain rfl := eq_of_interstitial_lo hT h1 h2
  rfl

/-- Walking right from a vertex that `Φ` leaves to the right (pages 120–124): the run of
intervals of `Φ` stops at a vertex `b` reached from the left and not left to the right; every
vertex in between has an interval of `Φ` on each side, and every interstitial interval in
`[a, b]` is in `Φ`. -/
theorem run_right (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) {a : L} (ha : IncAbove Φ a) :
    ∃ b, a < b ∧ IncBelow Φ b ∧ ¬ IncAbove Φ b ∧
      (∀ w ∈ deltaF Φ, a < w → w < b → IncBelow Φ w ∧ IncAbove Φ w) ∧
      ∀ u v (h : u < v), Interstitial (deltaF Φ) (iv u v h) → a ≤ u → v ≤ b → iv u v h ∈ Φ := by
  set T := deltaF Φ
  have hT : IsChain (· ≤ ·) T := (isPrefig_iff_subset_canonFig.1 hΦ).1
  have haT : a ∈ T := mem_deltaF_of_incAbove ha
  let S : Set L := {w | w ∈ T ∧ a < w ∧ ∀ u v (h : u < v), Interstitial T (iv u v h) → a ≤ u →
    v ≤ w → iv u v h ∈ Φ}
  obtain ⟨v₀, hv₀, hX₀⟩ := ha
  have hI₀ := interstitial_of_mem hΦ hX₀
  have hS : v₀ ∈ S := ⟨hI₀.2.1, hv₀, fun u v h hI hau hvb => by
    rw [iv_eq_of_interstitial hT hI₀ hI hau hvb]; exact hX₀⟩
  obtain ⟨b, hb⟩ := (hfin.subset fun w (hw : w ∈ S) => hw.1).exists_maximal ⟨v₀, hS⟩
  obtain ⟨hbT, hab, hP⟩ := hb.prop
  refine ⟨b, hab, ?_, ?_, fun w hw haw hwb => ⟨?_, ?_⟩, hP⟩
  · obtain ⟨u, hub, hau, hI⟩ := prev_ge hT hfin hbT haT hab
    exact ⟨u, hub, hP u b hub hI hau le_rfl⟩
  · rintro ⟨c, hbc, hX⟩
    have hI := interstitial_of_mem hΦ hX
    have hc : c ∈ S := ⟨hI.2.1, hab.trans hbc, fun u v h hI' hau hvc => by
      rcases interstitial_side hT hbT hI' with h' | h'
      · exact hP u v h hI' hau h'
      · rw [iv_eq_of_interstitial hT hI hI' h' hvc]; exact hX⟩
    exact lt_irrefl _ (hbc.trans_le (hb.2 hc hbc.le))
  · obtain ⟨u, huw, hau, hI⟩ := prev_ge hT hfin hw haT haw
    exact ⟨u, huw, hP u w huw hI hau hwb.le⟩
  · obtain ⟨v, hwv, hvb, hI⟩ := next_le hT hfin hw hbT hwb
    exact ⟨v, hwv, hP w v hwv hI haw.le hvb⟩

/-- Walking left from a vertex that `Φ` reaches from the left: the mirror of `run_right`. -/
theorem run_left (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) {b : L} (hb : IncBelow Φ b) :
    ∃ a, a < b ∧ IncAbove Φ a ∧ ¬ IncBelow Φ a ∧
      (∀ w ∈ deltaF Φ, a < w → w < b → IncBelow Φ w ∧ IncAbove Φ w) ∧
      ∀ u v (h : u < v), Interstitial (deltaF Φ) (iv u v h) → a ≤ u → v ≤ b → iv u v h ∈ Φ := by
  set T := deltaF Φ
  have hT : IsChain (· ≤ ·) T := (isPrefig_iff_subset_canonFig.1 hΦ).1
  have hbT : b ∈ T := mem_deltaF_of_incBelow hb
  let S : Set L := {w | w ∈ T ∧ w < b ∧ ∀ u v (h : u < v), Interstitial T (iv u v h) → w ≤ u →
    v ≤ b → iv u v h ∈ Φ}
  obtain ⟨u₀, hu₀, hX₀⟩ := hb
  have hI₀ := interstitial_of_mem hΦ hX₀
  have hS : u₀ ∈ S := ⟨hI₀.1, hu₀, fun u v h hI hau hvb => by
    rw [iv_eq_of_interstitial hT hI₀ hI hau hvb]; exact hX₀⟩
  obtain ⟨a, ha⟩ := (hfin.subset fun w (hw : w ∈ S) => hw.1).exists_minimal ⟨u₀, hS⟩
  obtain ⟨haT, hab, hP⟩ := ha.prop
  refine ⟨a, hab, ?_, ?_, fun w hw haw hwb => ⟨?_, ?_⟩, hP⟩
  · obtain ⟨v, hav, hvb, hI⟩ := next_le hT hfin haT hbT hab
    exact ⟨v, hav, hP a v hav hI le_rfl hvb⟩
  · rintro ⟨c, hca, hX⟩
    have hI := interstitial_of_mem hΦ hX
    have hc : c ∈ S := ⟨hI.1, hca.trans hab, fun u v h hI' hcu hvb => by
      rcases interstitial_side hT haT hI' with h' | h'
      · rw [iv_eq_of_interstitial hT hI hI' hcu h']; exact hX
      · exact hP u v h hI' h' hvb⟩
    exact lt_irrefl _ (hca.trans_le (ha.2 hc hca.le))
  · obtain ⟨u, huw, hau, hI⟩ := prev_ge hT hfin hw haT haw
    exact ⟨u, huw, hP u w huw hI hau hwb.le⟩
  · obtain ⟨v, hwv, hvb, hI⟩ := next_le hT hfin hw hbT hwb
    exact ⟨v, hwv, hP w v hwv hI haw.le hvb⟩

/-- The data of a préfigure `Φ` (pages 120–122): `D` the runs `S_{a,b}` of intervals of `Φ`
between border vertices, `∂_0 = ∂_0 Φ`, `Δ = δΦ`, `Δ_lac = Φ_lac`. -/
def dataOf (Φ : Set (Cell L)) : PrefigData L where
  D := {s | s.val.1 ∈ bordV Φ ∧ IncAbove Φ s.val.1 ∧ s.val.2 ∈ bordV Φ ∧ IncBelow Φ s.val.2 ∧
    ∀ c ∈ bordV Φ, ¬ (s.val.1 < c ∧ c < s.val.2)}
  bd0 := bord0V Φ
  delta := deltaF Φ
  lac := lacV Φ

theorem not_bordV_of_both (hΦ : IsPrefig Φ) {w : L} (h : IncBelow Φ w ∧ IncAbove Φ w) :
    w ∉ bordV Φ := fun hw => ((mem_bordV hΦ).1 hw).1 h.1 h.2

theorem mem_deltaF_of_bordV (hΦ : IsPrefig Φ) {c : L} (hc : c ∈ bordV Φ) : c ∈ deltaF Φ := by
  by_cases hB : IncBelow Φ c
  · exact mem_deltaF_of_incBelow hB
  · exact mem_deltaF_of_incAbove (by have := (mem_bordV hΦ).1 hc; tauto)

/-- A run started at a border vertex is an interval of `D`. -/
theorem run_right_mem (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) {a : L}
    (ha : IncAbove Φ a) (hb : ¬ IncBelow Φ a) :
    ∃ b, ∃ h : a < b, (⟨(a, b), h⟩ : {p : L × L // p.1 < p.2}) ∈ (dataOf Φ).D ∧
      ∀ u v (h : u < v), Interstitial (deltaF Φ) (iv u v h) → a ≤ u → v ≤ b → iv u v h ∈ Φ := by
  obtain ⟨b, hab, hbB, hbA, hint, hP⟩ := run_right hΦ hfin ha
  refine ⟨b, hab, ⟨(mem_bordV hΦ).2 ⟨fun h => (hb h).elim, fun h' => (h' ha).elim⟩, ha,
    (mem_bordV hΦ).2 ⟨fun _ => hbA, fun _ => hbB⟩, hbB, fun c hc hac => ?_⟩, hP⟩
  have hcT : c ∈ deltaF Φ := mem_deltaF_of_bordV hΦ hc
  exact not_bordV_of_both hΦ (hint c hcT hac.1 hac.2) hc

/-- From the left end of an interval of `D`, the run reaches at least its right end. -/
theorem run_right_of_mem_D (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite)
    {s : {p : L × L // p.1 < p.2}} (hs : s ∈ (dataOf Φ).D) :
    (∀ w ∈ deltaF Φ, s.val.1 < w → w < s.val.2 → IncBelow Φ w ∧ IncAbove Φ w) ∧
      ∀ u v (h : u < v), Interstitial (deltaF Φ) (iv u v h) → s.val.1 ≤ u → v ≤ s.val.2 →
        iv u v h ∈ Φ := by
  obtain ⟨h1, ha, h2, hb, hn⟩ := hs
  have hT : IsChain (· ≤ ·) (deltaF Φ) := (isPrefig_iff_subset_canonFig.1 hΦ).1
  obtain ⟨b', hab', hbB, hbA, hint, hP⟩ := run_right hΦ hfin ha
  have hb'B : b' ∈ bordV Φ := (mem_bordV hΦ).2 ⟨fun _ => hbA, fun _ => hbB⟩
  have hle : s.val.2 ≤ b' := by
    rcases comp_of_chain hT (mem_deltaF_of_bordV hΦ h2) (mem_deltaF_of_bordV hΦ hb'B) with h | h
    · exact h
    · rcases eq_or_lt_of_le h with e | h
      · exact e ▸ le_rfl
      · exact (hn b' hb'B ⟨hab', h⟩).elim
  exact ⟨fun w hw h1 h2 => hint w hw h1 (h2.trans_le hle),
    fun u v h hI hu hv => hP u v h hI hu (hv.trans hle)⟩

theorem bdPsi_dataOf (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) :
    (dataOf Φ).bdPsi = bordV Φ := by
  refine Set.Subset.antisymm ?_ fun a ha => ?_
  · rintro t ⟨s, hs, rfl | rfl⟩
    exacts [hs.1, hs.2.2.1]
  · by_cases hB : IncBelow Φ a
    · obtain ⟨c, hca, hcA, hcB, hint, -⟩ := run_left hΦ hfin hB
      refine ⟨⟨(c, a), hca⟩, ⟨(mem_bordV hΦ).2 ⟨fun h => (hcB h).elim, fun h' => (h' hcA).elim⟩,
        hcA, ha, hB, fun w hw hcw => ?_⟩, Or.inr rfl⟩
      exact not_bordV_of_both hΦ (hint w (mem_deltaF_of_bordV hΦ hw) hcw.1 hcw.2) hw
    · have hA : IncAbove Φ a := by have := (mem_bordV hΦ).1 ha; tauto
      obtain ⟨b, hab, hs, -⟩ := run_right_mem hΦ hfin hA hB
      exact ⟨_, hs, Or.inl rfl⟩

theorem dInt_dataOf (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) :
    (dataOf Φ).dInt = intV Φ := by
  have hT : IsChain (· ≤ ·) (deltaF Φ) := (isPrefig_iff_subset_canonFig.1 hΦ).1
  ext t
  rw [mem_intV hΦ]
  constructor
  · rintro ⟨ht, s, hs, h1, h2⟩
    exact (run_right_of_mem_D hΦ hfin hs).1 t ht h1 h2
  · rintro ⟨hB, hA⟩
    have ht := mem_deltaF_of_incAbove hA
    obtain ⟨c, hct, hcA, hcB, hintl, -⟩ := run_left hΦ hfin hB
    obtain ⟨b, htb, hbB, hbA, hintr, -⟩ := run_right hΦ hfin hA
    refine ⟨ht, ⟨(c, b), hct.trans htb⟩, ⟨(mem_bordV hΦ).2 ⟨fun h => (hcB h).elim,
      fun h' => (h' hcA).elim⟩, hcA, (mem_bordV hΦ).2 ⟨fun _ => hbA, fun _ => hbB⟩, hbB,
      fun w hw hcw => ?_⟩, hct, htb⟩
    have hwT := mem_deltaF_of_bordV hΦ hw
    rcases comp_of_chain hT hwT ht with h | h
    · rcases eq_or_lt_of_le h with rfl | h
      · exact not_bordV_of_both hΦ ⟨hB, hA⟩ hw
      · exact not_bordV_of_both hΦ (hintl w hwT hcw.1 h) hw
    · rcases eq_or_lt_of_le h with rfl | h
      · exact not_bordV_of_both hΦ ⟨hB, hA⟩ hw
      · exact not_bordV_of_both hΦ (hintr w hwT h hcw.2) hw

/-- The data of a non-empty préfigure with finitely many vertices satisfy the conditions of the
Proposition. -/
theorem valid_dataOf (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) (hne : Φ.Nonempty) :
    (dataOf Φ).Valid := by
  have hT : IsChain (· ≤ ·) (deltaF Φ) := (isPrefig_iff_subset_canonFig.1 hΦ).1
  have key : ∀ s ∈ (dataOf Φ).D, ∀ s' ∈ (dataOf Φ).D, s.val.1 < s'.val.1 →
      s.val.2 < s'.val.1 := by
    intro s hs s' hs' h
    obtain ⟨-, -, h2, hb, hn⟩ := hs
    obtain ⟨h1', ha', -, -, -⟩ := hs'
    rcases comp_of_chain hT (mem_deltaF_of_bordV hΦ h2) (mem_deltaF_of_bordV hΦ h1') with h' | h'
    · rcases eq_or_lt_of_le h' with e | h'
      · exact (((mem_bordV hΦ).1 h2).1 hb (e ▸ ha')).elim
      · exact h'
    · rcases eq_or_lt_of_le h' with e | h'
      · exact (((mem_bordV hΦ).1 h2).1 hb (e ▸ ha')).elim
      · exact (hn _ h1' ⟨h, h'⟩).elim
  refine ⟨fun s hs s' hs' hne' => ?_, hT, hfin, ?_, ?_, ?_, ?_⟩
  · rcases comp_of_chain hT (mem_deltaF_of_bordV hΦ hs.1) (mem_deltaF_of_bordV hΦ hs'.1)
      with h | h
    · rcases eq_or_lt_of_le h with e | h
      · exfalso
        rcases comp_of_chain hT (mem_deltaF_of_bordV hΦ hs.2.2.1)
          (mem_deltaF_of_bordV hΦ hs'.2.2.1) with h2 | h2
        · rcases eq_or_lt_of_le h2 with e2 | h2
          · exact hne' (Subtype.ext (Prod.ext e e2))
          · exact hs'.2.2.2.2 _ hs.2.2.1 ⟨e ▸ s.property, h2⟩
        · rcases eq_or_lt_of_le h2 with e2 | h2
          · exact hne' (Subtype.ext (Prod.ext e e2.symm))
          · exact hs.2.2.2.2 _ hs'.2.2.1 ⟨e.symm ▸ s'.property, h2⟩
      · exact Or.inl (key s hs s' hs' h)
    · rcases eq_or_lt_of_le h with e | h
      · exfalso
        rcases comp_of_chain hT (mem_deltaF_of_bordV hΦ hs.2.2.1)
          (mem_deltaF_of_bordV hΦ hs'.2.2.1) with h2 | h2
        · rcases eq_or_lt_of_le h2 with e2 | h2
          · exact hne' (Subtype.ext (Prod.ext e.symm e2))
          · exact hs'.2.2.2.2 _ hs.2.2.1 ⟨e ▸ s.property, h2⟩
        · rcases eq_or_lt_of_le h2 with e2 | h2
          · exact hne' (Subtype.ext (Prod.ext e.symm e2.symm))
          · exact hs.2.2.2.2 _ hs'.2.2.1 ⟨e.symm ▸ s'.property, h2⟩
      · exact Or.inr (key s' hs' s hs h)
  · obtain ⟨X, hX⟩ := hne
    rcases X with x | ⟨⟨u, v⟩, huv⟩
    · exact ⟨x, mem_deltaF.2 ⟨_, hX, rfl⟩⟩
    · exact ⟨u, mem_deltaF.2 ⟨_, hX, Or.inl rfl⟩⟩
  · rw [bdPsi_dataOf hΦ hfin]
    exact fun t ht => mem_deltaF_of_bordV hΦ ht
  · rw [bdPsi_dataOf hΦ hfin]
    exact fun t ht => ht.1
  · rw [dInt_dataOf hΦ hfin]
    exact fun t ht => ht.1

/-- Existence in the Proposition of pages 121–124: every non-empty préfigure with finitely many
vertices is obtained from its data. -/
@[montpellier "156-8, 124"]
theorem toPrefig_dataOf (hΦ : IsPrefig Φ) (hfin : (deltaF Φ).Finite) :
    (dataOf Φ).toPrefig = Φ := by
  have hT : IsChain (· ≤ ·) (deltaF Φ) := (isPrefig_iff_subset_canonFig.1 hΦ).1
  ext X
  rcases X with t | ⟨⟨u, v⟩, huv⟩
  · change pt t ∈ _ ↔ pt t ∈ Φ
    rw [PrefigData.pt_mem_toPrefig]
    simp only [PrefigData.dRed, PrefigData.dIs, dInt_dataOf hΦ hfin, bdPsi_dataOf hΦ hfin]
    simp only [dataOf, bord0V, lacV, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨-, h⟩ | ⟨hi, hl⟩) | ⟨⟨ht, hb⟩, hi⟩)
      · exact h
      · by_contra h
        exact hl ⟨hi, h⟩
      · refine pt_mem_of_mem_isolV hΦ ⟨ht, ?_⟩
        have := ordV_le_two hΦ t
        simp only [bordV, intV, Set.mem_ofPred_eq] at hb hi
        omega
    · intro hP
      by_cases hb : t ∈ bordV Φ
      · exact Or.inl (Or.inl ⟨hb, hP⟩)
      by_cases hi : t ∈ intV Φ
      · exact Or.inl (Or.inr ⟨hi, fun h => h.2 hP⟩)
      · exact Or.inr ⟨⟨mem_deltaF.2 ⟨_, hP, rfl⟩, hb⟩, hi⟩
  · change iv u v huv ∈ _ ↔ iv u v huv ∈ Φ
    rw [PrefigData.iv_mem_toPrefig]
    constructor
    · rintro ⟨hI, s, hs, h1, h2⟩
      exact (run_right_of_mem_D hΦ hfin hs).2 u v huv hI h1 h2
    · intro hX
      have hI := interstitial_of_mem hΦ hX
      refine ⟨hI, ?_⟩
      have hA : IncAbove Φ u := ⟨v, huv, hX⟩
      have hside : ∀ b ∈ deltaF Φ, u < b → v ≤ b := fun b hb hub =>
        (interstitial_side hT hb hI).resolve_right fun h => (lt_irrefl _ (hub.trans_le h))
      by_cases hB : IncBelow Φ u
      · obtain ⟨-, s, hs, h1, h2⟩ := (dInt_dataOf hΦ hfin).symm ▸
          (mem_intV hΦ).2 ⟨hB, hA⟩
        exact ⟨s, hs, h1.le, hside _ (mem_deltaF_of_bordV hΦ hs.2.2.1) h2⟩
      · obtain ⟨b, hub, hs, -⟩ := run_right_mem hΦ hfin hA hB
        exact ⟨_, hs, le_rfl, hside b (mem_deltaF_of_bordV hΦ hs.2.2.1) hub⟩

/-- **Proposition** (pages 121–124): a préfigure (non-empty, with finitely many vertices) is
determined by the data 1°)–4°), uniquely, and every such data comes from a préfigure: `d ↦ Φ_d`
is a bijection from the valid data onto these préfigures, with inverse `Φ ↦ dataOf Φ`. -/
@[montpellier "156-8, 121–124"]
def prefigEquiv : {d : PrefigData L // d.Valid} ≃
    {Φ : Set (Cell L) // IsPrefig Φ ∧ Φ.Nonempty ∧ (deltaF Φ).Finite} where
  toFun d := ⟨d.val.toPrefig, PrefigData.isPrefig_toPrefig d.property, by
      obtain ⟨t, ht⟩ := d.property.nonempty
      rw [← PrefigData.deltaF_toPrefig d.property] at ht
      obtain ⟨X, hX, -⟩ := mem_deltaF.1 ht
      exact ⟨X, hX⟩,
    by rw [PrefigData.deltaF_toPrefig d.property]; exact d.property.finite⟩
  invFun Φ := ⟨dataOf Φ.val, valid_dataOf Φ.property.1 Φ.property.2.2 Φ.property.2.1⟩
  left_inv d := Subtype.ext (PrefigData.toPrefig_injective
    (valid_dataOf (PrefigData.isPrefig_toPrefig d.property) (by
      rw [PrefigData.deltaF_toPrefig d.property]; exact d.property.finite) (by
      obtain ⟨t, ht⟩ := d.property.nonempty
      rw [← PrefigData.deltaF_toPrefig d.property] at ht
      obtain ⟨X, hX, -⟩ := mem_deltaF.1 ht
      exact ⟨X, hX⟩)) d.property
    (toPrefig_dataOf (PrefigData.isPrefig_toPrefig d.property) (by
      rw [PrefigData.deltaF_toPrefig d.property]; exact d.property.finite)))
  right_inv Φ := Subtype.ext (toPrefig_dataOf Φ.property.1 Φ.property.2.2)

end Existence

end Data

end Grothendieck.Folder156_8
