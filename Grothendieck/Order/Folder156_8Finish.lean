/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Figures
public import Grothendieck.Order.Folder156_8Supports
import Grothendieck.Attr

/-!
# Folder 156-8: the tests of Corollaire 2, p. 13, and Corollaire 3, p. 50

The last open rows of chapter VIII (`docs/registers/geometrie-des-formes/chapter-8-magasins.md`).

## Main results

* 8.31, p. 13, Corollaire 2, the tests after the first assertion: for refinements `G`, `G'` of
  a figure `F = ⋃ Fᵢ` (closed `Fᵢ`), `G ≶ G'`, `G ∥ G'`, `G ≤ G'`, `G ≪ G'` hold iff they hold
  for the restrictions `G_{Fᵢ}`, `G'_{Fᵢ}` for every `i` (`cor2_p13_compat`, `cor2_p13_par`,
  `cor2_p13_le`, `cor2_p13_ref`), under Mag 1 to Mag 4 alone. The page states them without proof
  (« idem pour `∥`, `≤`, `≪` »). Ours: for faces of `G`, `G'` interior to two distinct elements
  of `F`, Mag 3 and Proposition 2 give disjointness, as in Proposition 5 (`figCompat_iff_restr`);
  otherwise both lie in one `G_{Fᵢ}`, `G'_{Fᵢ}`. For `≪`, the element of `F` in which a face is
  interior is unique (Corollary 2 of p. 9), which places the refining face of `G'` over `Fᵢ`.
* 8.32, p. 50, Corollaire 3, as the second transcription (Book V, scan 051) reads it: the family
  `(X_i)` is a set figure indexed by `I` (condition (i) of p. 45, with `i ≤ j ⇒ X_i ⊂ X_j` and
  every `X_i° ≠ ∅`, the setting of Cor. 2 of p. 48) iff a) `i ≤ j ⇒ X_i ⊂ X_j`;
  b) `i ≠ j ⟺ X_i° ∩ X_j° = ∅`; c) every `Φ_i = {X_j | j ≤ i}` is a set figure (every point of
  `|Φ_i|` lies in a least member) (`cor3_p50`). His proof (p. 51, struck, with the margin's
  « cqfd »): the open cell of `X_j` in `Φ_i` is contained in `X_j°`, the cells cover `X_i`, so
  `X_i = ⋃_{j ≤ i} X_j°`, which is (iii) of p. 45.

## Where the two transcriptions differ

Page 50: ours reads a) as « `X_i° ∩ X_j° = ∅` » and b) as illegible; Book V reads a)
`i ≤ j ⇒ X_i ⊂ X_j`, b) `i ≠ j ⟺ X_i° ∩ X_j° = ∅`, c) as ours. The margin NB (b ⟺ b′) `X_i° ≠ ∅`
and b″) pairwise disjoint) agrees with Book V's b), which is the reading formalised. Ours has
« Cor. Main 3 » (doubtful), Book V « Corollaire 3 ».

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) » (26 June – 4 July 1986), Folder 156-8, pp. 9–13, 45–51 (reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

section Page13

variable {M : Type*} {le ref dis : M → M → Prop}

variable {ι : Type*} {F : ι → Set M} {G G' : Set M}

/-- **Corollaire 2** (page 13), test of `≶`: for `G, G' ≪ F = ⋃ Fᵢ`, `G ≶ G'` iff
`G_{Fᵢ} ≶ G'_{Fᵢ}` for every `i`. -/
@[montpellier "156-8, 13"]
theorem cor2_p13_compat (h : IsMagasin le ref dis) (hU : IsFigure le dis (⋃ i, F i))
    (hG : G ∈ Raff le ref dis (⋃ i, F i)) (hG' : G' ∈ Raff le ref dis (⋃ i, F i)) :
    FigCompat le dis G G' ↔
      ∀ i, FigCompat le dis (restr ref G (F i)) (restr ref G' (F i)) := by
  refine ⟨fun hc i X hX Y hY => hc X hX.1 Y hY.1, fun hc X hX Y hY X' Y' h1 h2 h3 h4 => ?_⟩
  have hX' : X' ∈ G := hG.1.1 X hX X' h1
  have hY' : Y' ∈ G' := hG'.1.1 Y hY Y' h3
  obtain ⟨Z, hZ, hX'Z⟩ := hG.2 X' hX'
  obtain ⟨X₁, hX₁, hint1⟩ := exists_intLe_mem h hU.1 hZ hX'Z
  obtain ⟨W, hW, hY'W⟩ := hG'.2 Y' hY'
  obtain ⟨Y₁, hY₁, hint2⟩ := exists_intLe_mem h hU.1 hW hY'W
  by_cases he : X₁ = Y₁
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX₁
    have hne : X' ≠ Y' := fun e => h2 (e ▸ h3)
    exact dis_of_compat h hne (hc i X' ⟨hX', X₁, hi, hint1.1⟩ Y' ⟨hY', X₁, hi, he ▸ hint2.1⟩)
  · exact dis_of_intLe_of_ne h hU hX₁ hY₁ he hint1 hint2

/-- **Corollaire 2** (page 13), test of `∥`. -/
@[montpellier "156-8, 13"]
theorem cor2_p13_par (h : IsMagasin le ref dis) (hU : IsFigure le dis (⋃ i, F i))
    (hG : G ∈ Raff le ref dis (⋃ i, F i)) (hG' : G' ∈ Raff le ref dis (⋃ i, F i)) :
    FigPar le dis G G' ↔ ∀ i, FigPar le dis (restr ref G (F i)) (restr ref G' (F i)) := by
  refine ⟨fun hp i X hX Y hY => hp X hX.1 Y hY.1, fun hp => ?_⟩
  have hr : ∀ i, FigCompat le dis (restr ref G (F i)) (restr ref G' (F i)) ∧
      Disjoint (restr ref G (F i)) (restr ref G' (F i)) := fun i =>
    (figPar_iff h (isFigure_restr h hG.1).1 (isFigure_restr h hG'.1).1).1 (hp i)
  refine (figPar_iff h hG.1.1 hG'.1.1).2
    ⟨(cor2_p13_compat h hU hG hG').2 fun i => (hr i).1, Set.disjoint_left.2 fun Y hY hY' => ?_⟩
  obtain ⟨X, hX, hYX⟩ := hG.2 Y hY
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX
  exact Set.disjoint_left.1 (hr i).2 ⟨hY, X, hi, hYX⟩ ⟨hY', X, hi, hYX⟩

/-- **Corollaire 2** (page 13), test of `≤` (inclusion of figures). -/
@[montpellier "156-8, 13"]
theorem cor2_p13_le (hG : FigRef ref G (⋃ i, F i)) :
    G ⊆ G' ↔ ∀ i, restr ref G (F i) ⊆ restr ref G' (F i) := by
  refine ⟨fun hs i Y hY => ⟨hs hY.1, hY.2⟩, fun hs Y hY => ?_⟩
  rw [eq_iUnion_restr hG] at hY
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
  exact (hs i hi).1

/-- **Corollaire 2** (page 13), test of `≪`. -/
@[montpellier "156-8, 13"]
theorem cor2_p13_ref (h : IsMagasin le ref dis) (hF : ∀ i, IsFerme le (F i))
    (hU : IsFigure le dis (⋃ i, F i))
    (hG : G ∈ Raff le ref dis (⋃ i, F i)) (hG' : G' ∈ Raff le ref dis (⋃ i, F i)) :
    FigRef ref G G' ↔ ∀ i, FigRef ref (restr ref G (F i)) (restr ref G' (F i)) := by
  constructor
  · rintro hr i Y ⟨hY, X₀, hX₀, hYX₀⟩
    obtain ⟨X, hX, hYX⟩ := hr Y hY
    obtain ⟨X₁, hX₁X, hYX₁⟩ := exists_intLe h hYX
    have hX₁ : X₁ ∈ G' := hG'.1.1 X hX X₁ hX₁X
    obtain ⟨Z, hZ, hX₁Z⟩ := hG'.2 X₁ hX₁
    obtain ⟨Z₁, hZ₁, hint⟩ := exists_intLe_mem h hU.1 hZ hX₁Z
    obtain ⟨Z₀, hZ₀le, hint0⟩ := exists_intLe h hYX₀
    have hZ₀ : Z₀ ∈ F i := hF i X₀ hX₀ Z₀ hZ₀le
    have he : Z₁ = Z₀ := eq_of_intLe_mem h hU hZ₁ (Set.mem_iUnion.2 ⟨i, hZ₀⟩)
      (intLe_trans h hYX₁ hint) hint0
    exact ⟨X₁, ⟨hX₁, Z₀, hZ₀, he ▸ hint.1⟩, hYX₁.1⟩
  · intro hr Y hY
    rw [eq_iUnion_restr hG.2] at hY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    obtain ⟨X, hX, hYX⟩ := hr i Y hi
    exact ⟨X, hX.1, hYX⟩

end Page13

section Page50

variable {I X : Type*} [PartialOrder I] (Xf : I → Set X)

/-- A *set figure* (figure ensembliste), as used on page 50: every point of `|Φ|` lies in a least
member of `Φ`. -/
def IsSetFigure (Φ : Set (Set X)) : Prop := ∀ x ∈ ⋃₀ Φ, ∃ A, IsLeast {B | B ∈ Φ ∧ x ∈ B} A

/-- A set figure indexed by `I` (Corollary 2 of page 48): `i ≤ j ⇒ X_i ⊂ X_j`, condition (i)
of page 45, and every `X_i° ≠ ∅`. -/
def IsIndexedSetFigure : Prop := Monotone Xf ∧ FamCondI Xf ∧ ∀ i, (famInt Xf i).Nonempty

/-- **Corollaire 3** (page 50), as the second transcription reads it: `(X_i)` is a set figure
indexed by `I` iff a) `i ≤ j ⇒ X_i ⊂ X_j`, b) `i ≠ j ⟺ X_i° ∩ X_j° = ∅`, c) every
`Φ_i = {X_j | j ≤ i}` is a set figure. -/
@[montpellier "156-8, 50–51"]
theorem cor3_p50 : IsIndexedSetFigure Xf ↔ Monotone Xf ∧
    (∀ i j, i ≠ j ↔ Disjoint (famInt Xf i) (famInt Xf j)) ∧
    ∀ i, IsSetFigure (Xf '' Set.Iic i) := by
  constructor
  · rintro ⟨hmono, hI, hne⟩
    refine ⟨hmono, fun i j => ⟨(famCondIII_of_condI hmono hI).1 i j, ?_⟩, fun i => ?_⟩
    · rintro hd rfl
      exact (hne i).ne_empty (disjoint_self.1 hd)
    · rintro x ⟨_, ⟨j, hji, rfl⟩, hxj⟩
      obtain ⟨l, hl⟩ := hI x (mem_famSupp.2 ⟨j, hxj⟩)
      refine ⟨Xf l, ⟨⟨l, (hl.2 hxj).trans hji, rfl⟩, hl.1⟩, ?_⟩
      rintro _ ⟨⟨k, -, rfl⟩, hxk⟩
      exact hmono (hl.2 hxk)
  · rintro ⟨hmono, hb, hc⟩
    have hne : ∀ i, (famInt Xf i).Nonempty := fun i => by
      by_contra h
      exact (hb i i).2 (by rw [Set.not_nonempty_iff_eq_empty.1 h]; exact disjoint_bot_left) rfl
    refine ⟨hmono, famCondI_of_condIII ⟨fun i j hij => (hb i j).1 hij, fun i => ?_⟩, hne⟩
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨j, hji, hx⟩ => hmono hji (famInt_subset j hx)⟩
    obtain ⟨_, ⟨⟨j, hji, rfl⟩, hxj⟩, hleast⟩ := hc i x ⟨Xf i, ⟨i, le_rfl, rfl⟩, hx⟩
    refine ⟨j, hji, hxj, fun hbd => ?_⟩
    obtain ⟨k, hkj, hxk⟩ := mem_famBd.1 hbd
    have hjk : Xf j ⊆ Xf k := hleast ⟨⟨k, hkj.le.trans hji, rfl⟩, hxk⟩
    obtain ⟨y, hyj, hyb⟩ := hne j
    exact hyb (mem_famBd.2 ⟨k, hkj, hjk hyj⟩)

end Page50

end Grothendieck.Folder156_8
