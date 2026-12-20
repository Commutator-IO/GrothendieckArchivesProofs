/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Figures
import Grothendieck.Attr

/-!
# Folder 156-8: Proposition 2 of page 9 as the second transcription reads it, and two remarks

Answers to the review of chapter VIII (`docs/registers/geometrie-des-formes/review/chapter-8.md`).
The numbers 8.x are those of `docs/registers/geometrie-des-formes/chapter-8-magasins.md`.

## Main results

* 8.2, margin of p. 9, Proposition 2. The two transcriptions disagree. Ours reads « si
  `X ≠ Y`, `X |∘| Y ⟺ X ≶ Y` » (the « `X ≠ Y` » uncertain), refuted by `twoSegments_not_compat`.
  The second transcription (Book V) reads « si `X ≶ Y`, `X |∘| Y ⟺ X ≠ Y` », and the margin's
  own proof (« ⇒ par Mag 3 a) », « Inv. ») fits only that reading. As Book V reads it, the
  Proposition holds (`prop2_p9`): `⇒` by the antireflexivity of `|∘|`, `⇐` is `dis_of_compat`.
* 8.2a, p. 13, Corollaire 2, its first assertion: for `G ≪ F = ⋃ Fᵢ` (closed `Fᵢ`), `G ≤ F` iff
  `G|Fᵢ ≤ Fᵢ` for every `i` (`cor2_p13`). The tests of `≶`, `∥`, `≪` on the `G_{Fᵢ}` (« idem
  pour ») are not formalised.
* The remark of p. 38 (« two distinct lieux need not be disjoint »): in the magasin of a
  divisible ordered set, Mag L 1 holds, the lieux are the points, and two incomparable points are
  distinct lieux that are not interiorly disjoint (`lieux_not_dis`).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) » (26 June – 4 July 1986), Folder 156-8, pp. 9, 13, 38, 89–92 (reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

section Answers

variable {M : Type*} {le ref dis : M → M → Prop}

/-- **Proposition 2** (margin of page 9) as the second transcription reads it: for compatible
`X ≶ Y`, `X |∘| Y ⟺ X ≠ Y`. `⇒` is Mag 3 a) (antireflexivity), `⇐` is `dis_of_compat`. -/
theorem prop2_p9 (h : IsMagasin le ref dis) {X Y : M} (hXY : Compat le dis X Y) :
    dis X Y ↔ X ≠ Y :=
  ⟨fun hd e => h.dis_irrefl X (e ▸ hd), fun hne => dis_of_compat h hne hXY⟩

/-- **Corollaire 2** (page 13), first assertion: for a refinement `G ≪ F` of `F = ⋃ Fᵢ`, a
figure with closed `Fᵢ`, `G ≤ F` (inclusion) iff `G|Fᵢ ≤ Fᵢ` for every `i`. -/
@[montpellier "156-8, 13"]
theorem cor2_p13 (h : IsMagasin le ref dis) {ι : Type*} {F : ι → Set M}
    (hF : ∀ i, IsFerme le (F i)) (hU : IsFigure le dis (⋃ i, F i)) {G : Set M}
    (hG : FigRef ref G (⋃ i, F i)) : G ⊆ ⋃ i, F i ↔ ∀ i, restr ref G (F i) ⊆ F i := by
  constructor
  · rintro hGF i Y ⟨hY, X, hX, hYX⟩
    have hc : Compat le dis Y X := hU.2 Y (hGF hY) X (Set.mem_iUnion.2 ⟨i, hX⟩)
    exact hF i X hX Y ((ref_iff_le_of_compat h hc).1 hYX)
  · intro hr Y hY
    rw [eq_iUnion_restr hG] at hY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    exact Set.mem_iUnion.2 ⟨i, hr i hi⟩

end Answers

section Lieux

variable {L : Type*} [PartialOrder L]

/-- The remark of page 38: two distinct lieux need not be interiorly disjoint. In the magasin of
a divisible ordered set `L` (Mag L 1 holds, the lieux are the points), two incomparable points
`P_x`, `P_y` are distinct lieux and not `P_x |∘| P_y`. -/
theorem lieux_not_dis (hd : Divisible L) {x y : L} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    MagL1 (cle (L := L)) cref ∧ IsLieu cref (pt x) ∧ IsLieu cref (pt y) ∧ pt x ≠ pt y ∧
      ¬ dis (pt x) (pt y) := by
  refine ⟨magL1_iff.2 hd, isLieu_cref_iff.2 ⟨x, rfl⟩, isLieu_cref_iff.2 ⟨y, rfl⟩,
    fun e => hxy (Sum.inl_injective e).le, ?_⟩
  simp only [dis]
  rintro (h | h)
  · exact hxy h.le
  · exact hyx h.le

end Lieux

end Grothendieck.Folder156_8
