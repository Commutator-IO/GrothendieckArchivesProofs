/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_5Contree
public import Grothendieck.Order.Folder156_7Supports
import Grothendieck.Attr

/-!
# Folders 156-5 and 156-7: three statements left open (5.12 (d), 7.15, 7.1)

Three statements of *Vers une géométrie des formes* recorded as reachable but not done: point (d)
of the Lemme of 156-5 p. 40, the sufficiency in the Proposition of 156-7 p. 42, and the converse
of Proposition 1 of 156-7 p. 8 from At 1–At 7 alone. The numbers 5.x, 7.x are those of the
registers `docs/registers/geometrie-des-formes/chapter-5-set-figures.md` and
`chapter-7-supports.md`.

## Main results

* 5.12 (d), 156-5 pp. 40–41. The preorder `glue` of `Folder156_5.lean` is the specialisation
  preorder of the topology `glueTop` of `Folder156_5Contree.lean` (`specRel_glueTop`,
  `specializationPreorder_glueTop`): for every topological space `(S, τ)`, every part `T` and
  every topology `τ'₀` on `T` finer than the induced one, `x ∈ closure_{τ'} {y}` iff `x ≤ y` for
  `glue (≤_τ) T (≤_{τ'₀})`. Neither `T` closed nor any Alexandrov hypothesis is needed for this.
  When `τ` and `τ'₀` are ultra-topologies (Alexandrov), so is `τ'` (`lemma_p40_d`), and its
  closed sets are exactly the parts closed downwards for `glue`
  (`isClosed_glueTop_iff_downClosed`): point (d) as the page states it, with its three cases
  (`x, y ∈ T` for `τ'₀`; `y ∈ U = S ∖ T` for `τ`). The page states (d) without proof; ours
  computes the closure of a point of `T` (the image of its `τ'₀`-closure) and of a point of `U`
  (its `τ`-closure) from the description of the closed sets in (b).
* 7.15, 156-7 p. 42, sufficiency. `MLambdaOrd` adds to `MLambda` (MΛ 0–MΛ 5) that `≪` is
  transitive and antisymmetric (reflexivity follows from MΛ 0): the data of the Théorème-Scholie
  are « un ensemble muni de deux relations d'ordre » (p. 33), and page 39 says « on va tout
  reprendre » in that setting. Under it the sufficiency holds (`MLambdaOrd.prop42_sufficiency`):
  the parts of `𝓜` closed under `≤` and formed of pairwise `≬` elements (`MLambdaOrd.Fig`), with
  inclusion and « every element refines an element », form an atelier (At 0–At 7,
  `MLambdaOrd.atelier`) whose multistrates are the `X̃ = 𝓜_{≤ X}`, `X ↦ X̃` an order embedding
  carrying `≪` and `≬` to `≪` and `≬`, and `Λ̃` dense. The page gives no proof (pp. 43–49 end
  on « Non », « on tourne en rond »); ours follows the construction of `Φ` of pp. 35–36
  (`ML.atelier`), with an element `Z ∈ Λ`, `Z ≪̊ X` (MΛ 2) in place of a lieu, and the Lemmes
  A, B, C and A′ of pp. 40–41 (`MLambdaOrd.at5`, `MLambdaOrd.exists_intLlD`,
  `MLambdaOrd.ll_of_intLlD`, `MLambdaOrd.le_of_intLlD_of_compat`, `MLambdaOrd.intLlD_trans`). The
  necessity, with the order axioms, is `Atelier.prop42_ord`.
* 7.1, 156-7 p. 8, the converse `F'_L ≬ G'_L ⇒ F' ≬ G'`: **false** from At 1–At 7 alone
  (`Atelier.not_prop1_8Mpr_N7`). The atelier is the one of the 7.15 construction on seven
  multistrates read from the drawing in the margin of p. 8 (« faux dans le cas simplicial ») : two
  triangles `T₁`, `T₂` (the halves of the rhombus) with common side `e` (the diagonal), two
  points `p`, `q` on `e` (the two heavy points), and two arcs `α ⊂ T₁`, `β ⊂ T₂` from `p` to `q`
  (the two halves of the circle). `≪` is inclusion of the drawn sets, `≬` the polyhedral
  compatibility (the intersection is a common face, or empty). With `F = T̃₁`, `G = T̃₂`,
  `L = ẽ`, `F' = α̃`, `G' = β̃`: `F'_L = G'_L = {p, q}` are compatible, but `α`, `β` meet in two
  points that are no common face, so `F'`, `G'` are not. Hence this atelier fails At L 3 or At CL
  (spéc) (`Atelier.not_atL3_and_atCL_N7`), under which the converse holds
  (`Atelier.prop1_8_mpr`, kept). The seven-element datum is an abstraction of the drawing, not a
  full simplicial complex (the vertices of the triangles are left out); the drawing's reading as
  a circle through the two points, cut by the diagonal into two arcs, is ours.

## Where the two transcriptions differ

156-7 p. 8: ours reads « Proposition 1 » and « At CD 1 », the second transcription (Book V)
« Propriété 1 » and « At DD 1 »; the margin note is read « Critère de compatibilité … » in both,
with the same drawing (a closed curve through two marked points of the diagonal). 156-7 p. 42:
MΛ 1 with `X' ≪ X` (ours) or `X' ≤ X` (Book V), as recorded in `Folder156_7Supports.lean`; `≤`
is used by `MLambda` and here.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter V, « Algèbre des figures »
  (14–18 June 1986), Folder 156-5, pp. 40–43; chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 8, 33–42 (readings
  `transcripts/156-5/156-5.modern.tex`, `transcripts/156-7/156-7.modern.tex`)
-/

@[expose] public section

/-! ## 5.12 (d): `glue` is the specialisation preorder of `glueTop` -/

namespace Grothendieck.Folder156_5

section GlueSpec

open Topology

/-- The specialisation preorder of a topology in the encoding of `Folder156_5.lean`:
`specRel t a b` iff `a ∈ closure {b}`. -/
def specRel {X : Type*} (t : TopologicalSpace X) (a b : X) : Prop := a ∈ closure[t] {b}

/-- The specialisation preorder of a topology `τ'₀` on a part `T ⊂ S`, read on `S`. -/
def specRelOn {S : Type*} (T : Set S) (τ₀ : TopologicalSpace T) (a b : S) : Prop :=
  ∃ (ha : a ∈ T) (hb : b ∈ T), (⟨a, ha⟩ : T) ∈ closure[τ₀] {(⟨b, hb⟩ : T)}

variable {S : Type*} {τ : TopologicalSpace S} {T : Set S} {τ₀ : TopologicalSpace T}

/-- For `y ∈ T`, the closure of `y` for `τ'` is the image of its closure for `τ'₀`. -/
theorem mem_closure_glueTop_of_mem {x y : S} (hy : y ∈ T) :
    x ∈ closure[glueTop τ T τ₀] {y} ↔ specRelOn T τ₀ x y := by
  constructor
  · intro hx
    have hC : IsClosed[glueTop τ T τ₀] (((↑) : T → S) '' closure[τ₀] {(⟨y, hy⟩ : T)}) := by
      refine isClosed_glueTop_iff.2 ⟨?_, ?_⟩
      · rw [Subtype.val_injective.preimage_image]
        exact @isClosed_closure _ τ₀ _
      · have e : ((↑) '' closure[τ₀] {(⟨y, hy⟩ : T)} : Set S) ∩ Tᶜ = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_compl_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨q, -, rfl⟩
          exact not_not.2 q.property
        rw [e, @closure_empty _ τ]
        exact Set.empty_subset _
    have hyC : y ∈ ((↑) '' closure[τ₀] {(⟨y, hy⟩ : T)} : Set S) :=
      ⟨⟨y, hy⟩, @subset_closure _ τ₀ _ _ (Set.mem_singleton _), rfl⟩
    obtain ⟨a, ha, rfl⟩ :=
      (@closure_minimal _ (glueTop τ T τ₀) _ _ (Set.singleton_subset_iff.2 hyC) hC) hx
    exact ⟨a.property, hy, ha⟩
  · rintro ⟨hx, hy₂, hxy⟩
    have hK := (isClosed_glueTop_iff.1 (@isClosed_closure _ (glueTop τ T τ₀) {y})).1
    have hy' : (⟨y, hy⟩ : T) ∈ ((↑) ⁻¹' closure[glueTop τ T τ₀] {y} : Set T) :=
      @subset_closure _ (glueTop τ T τ₀) _ _ (Set.mem_singleton y)
    exact (@closure_minimal _ τ₀ _ _ (Set.singleton_subset_iff.2 hy') hK) hxy

/-- For `y ∉ T`, the closure of `y` for `τ'` is its closure for `τ`. -/
theorem mem_closure_glueTop_of_not_mem (h₀ : τ₀ ≤ τ.induced ((↑) : T → S)) {x y : S}
    (hy : y ∉ T) : x ∈ closure[glueTop τ T τ₀] {y} ↔ x ∈ closure[τ] {y} := by
  constructor
  · intro hx
    have hC : IsClosed[glueTop τ T τ₀] (closure[τ] {y}) := by
      refine isClosed_glueTop_iff.2 ⟨IsClosed.mono ?_ h₀, ?_⟩
      · exact isClosed_induced_iff.2 ⟨_, @isClosed_closure _ τ _, rfl⟩
      · let _ := τ
        exact (closure_mono Set.inter_subset_left).trans closure_closure.le
    exact (@closure_minimal _ (glueTop τ T τ₀) _ _
      (Set.singleton_subset_iff.2 (@subset_closure _ τ _ _ (Set.mem_singleton y))) hC) hx
  · intro hx
    have h3 := (isClosed_glueTop_iff.1 (@isClosed_closure _ (glueTop τ T τ₀) {y})).2
    have hyK : ({y} : Set S) ⊆ closure[glueTop τ T τ₀] {y} ∩ Tᶜ :=
      Set.singleton_subset_iff.2
        ⟨@subset_closure _ (glueTop τ T τ₀) _ _ (Set.mem_singleton y), hy⟩
    exact h3 ((@closure_mono _ τ _ _ hyK) hx)

/-- **Lemme** (page 40) (5.12), point (d), the description of the preorder: for `τ'₀` finer than
the topology induced by `τ` on `T`, the specialisation preorder of `τ'` (`glueTop`) is `glue`
of the preorders of `τ` and `τ'₀`: on `T` the preorder of `τ'₀`, below a point of `U = S ∖ T`
the preorder of `τ`, never a point of `U` below a point of `T`. No hypothesis on `T` or of
Alexandrov type is needed. -/
@[montpellier "156-5, 41"]
theorem specRel_glueTop (h₀ : τ₀ ≤ τ.induced ((↑) : T → S)) (x y : S) :
    specRel (glueTop τ T τ₀) x y ↔ glue (specRel τ) T (specRelOn T τ₀) x y := by
  unfold specRel glue
  by_cases hy : y ∈ T
  · rw [mem_closure_glueTop_of_mem hy]
    constructor
    · intro h
      exact Or.inl ⟨h.fst, hy, h⟩
    · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd hy h
  · rw [mem_closure_glueTop_of_not_mem h₀ hy]
    constructor
    · exact fun h => Or.inr ⟨hy, h⟩
    · rintro (⟨-, h, -⟩ | ⟨-, h⟩)
      · exact absurd h hy
      · exact h

/-- 5.12 (d) in Mathlib's terms: `glue` is `specializationPreorder` of `glueTop`
(`x ≤ y ↔ y ⤳ x`). -/
theorem specializationPreorder_glueTop (h₀ : τ₀ ≤ τ.induced ((↑) : T → S)) (x y : S) :
    (@specializationPreorder S (glueTop τ T τ₀)).le x y ↔
      glue (specRel τ) T (specRelOn T τ₀) x y :=
  (@specializes_iff_mem_closure S (glueTop τ T τ₀) y x).trans (specRel_glueTop h₀ x y)

/-- **Lemme** (page 40) (5.12), point (d) whole: if `τ` and `τ'₀` are ultra-topologies
(Alexandrov) and `τ'₀` is finer than the topology induced on `T`, the closed sets of `τ'` are
exactly the parts closed downwards for `glue`: `τ'` is the ultra-topology of the preorder
`glue`. -/
@[montpellier "156-5, 41"]
theorem isClosed_glueTop_iff_downClosed (hτ : @AlexandrovDiscrete S τ)
    (hτ₀ : @AlexandrovDiscrete T τ₀) (h₀ : τ₀ ≤ τ.induced ((↑) : T → S)) (X : Set S) :
    IsClosed[glueTop τ T τ₀] X ↔ DownClosed (glue (specRel τ) T (specRelOn T τ₀)) X := by
  have hA := lemma_p40_d hτ hτ₀
  let _ := glueTop τ T τ₀
  rw [← isOpen_compl_iff, isOpen_iff_forall_specializes]
  constructor
  · intro h a b hab hb
    by_contra ha
    exact h b a (specializes_iff_mem_closure.2 ((specRel_glueTop h₀ a b).2 hab)) ha hb
  · intro h a b hab hb ha
    exact hb (h b a ((specRel_glueTop h₀ b a).1 (specializes_iff_mem_closure.1 hab)) ha)

end GlueSpec

end Grothendieck.Folder156_5

/-! ## 7.15: sufficiency of MΛ 0–MΛ 5 with `≪` an order -/

namespace Grothendieck.Folder156_7

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat IntLl mem_depl compat_of_le
  le_of_compat mem_depl_self)

/-- The data `(𝓜, ≤, ≪, ≬, Λ)` of page 42 with MΛ 0–MΛ 5 (`MLambda`) and `≪` an order, as for
the data of the Théorème-Scholie (page 33, « deux relations d'ordre »). Reflexivity of `≪`
follows from MΛ 0 (`MLambdaOrd.ll_refl`). -/
structure MLambdaOrd (M : Type*) [PartialOrder M] (ll compat : M → M → Prop) (Λ : Set M) : Prop
    extends MLambda M ll compat Λ where
  /-- `≪` is transitive. -/
  ll_trans : ∀ X Y Z : M, ll X Y → ll Y Z → ll X Z
  /-- `≪` is antisymmetric. -/
  ll_antisymm : ∀ X Y : M, ll X Y → ll Y X → X = Y

namespace MLambdaOrd

variable {M : Type*} [PartialOrder M] {ll compat : M → M → Prop} {Λ : Set M}

theorem ll_refl (H : MLambdaOrd M ll compat Λ) (X : M) : ll X X := H.mΛ0 X X le_rfl

theorem compat_of_le_le (H : MLambdaOrd M ll compat Λ) {X A B : M} (hA : A ≤ X) (hB : B ≤ X) :
    compat A B :=
  H.mΛ4.2.2 X X A B (H.mΛ4.1 X) hA hB

/-- Page 41, the Corollaire of Lemme B for `Z ∈ Λ` (by MΛ 5): `X ≬ Y`, `Z ≪̊ X`, `Z ≪ Y` give
`X ≤ Y`. -/
theorem le_of_intLlD_of_compat (H : MLambdaOrd M ll compat Λ) {Z X Y : M} (hZ : Z ∈ Λ)
    (hZX : IntLlD ll Z X) (hZY : ll Z Y) (hc : compat X Y) : X ≤ Y := by
  obtain ⟨Z', hZZ', hZ'X, hZ'Y⟩ := H.mΛ5 X Y Z hc hZ hZX.1 hZY
  rw [← hZX.2 Z' hZ'X hZZ']
  exact hZ'Y

/-- At 5 for the data (Lemme A′ of page 41): for `X ≬ Y`, `X ≪ Y ⇒ X ≤ Y`. -/
theorem at5 (H : MLambdaOrd M ll compat Λ) {X Y : M} (hc : compat X Y) (h : ll X Y) : X ≤ Y := by
  obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
  exact H.le_of_intLlD_of_compat hZ hZX (H.ll_trans _ _ _ hZX.1 h) hc

/-- Lemme C of page 40, (iii) ⇒ (i), from MΛ 1: if `Z ∈ Λ`, `Z ≪̊ Y`, `Y ≪ X ≥ X'` and
`Z ≪ X'`, then `Y ≪ X'`. -/
theorem ll_of_intLlD (H : MLambdaOrd M ll compat Λ) {Z Y X X' : M} (hZ : Z ∈ Λ)
    (hZY : IntLlD ll Z Y) (hYX : ll Y X) (hX' : X' ≤ X) (hZX' : ll Z X') : ll Y X' := by
  obtain ⟨⟨Y', hY'Y, hY'X', hZY'⟩, -⟩ := H.mΛ1 Y X X' Z hYX hX' hZ hZY.1 hZX'
  rw [← hZY.2 Y' hY'Y hZY']
  exact hY'X'

/-- At 7 for the data: the interior refinement is transitive. -/
theorem intLlD_trans (H : MLambdaOrd M ll compat Λ) {X Y W : M} (hXY : IntLlD ll X Y)
    (hYW : IntLlD ll Y W) : IntLlD ll X W := by
  refine ⟨H.ll_trans _ _ _ hXY.1 hYW.1, fun W' hW' hXW' => ?_⟩
  obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
  obtain ⟨⟨Y', hY'Y, hY'W', hZY'⟩, -⟩ := H.mΛ1 Y W W' Z hYW.1 hW' hZ
    (H.ll_trans _ _ _ hZX.1 hXY.1) (H.ll_trans _ _ _ hZX.1 hXW')
  have hXY' : ll X Y' := H.ll_of_intLlD hZ hZX hXY.1 hY'Y hZY'
  have he : Y' = Y := hXY.2 Y' hY'Y hXY'
  rw [he] at hY'W'
  exact hYW.2 W' hW' hY'W'

/-- Lemme B of page 40: `X ≪ Y` gives `X ≪̊ X' ≤ Y` for some `X'`. -/
theorem exists_intLlD (H : MLambdaOrd M ll compat Λ) {X Y : M} (h : ll X Y) :
    ∃ X', X' ≤ Y ∧ IntLlD ll X X' := by
  obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
  obtain ⟨X', hX'Y, hZX'⟩ := H.mΛ3 Y Z hZ (H.ll_trans _ _ _ hZX.1 h)
  exact ⟨X', hX'Y, H.ll_of_intLlD hZ hZX h hX'Y hZX'.1,
    fun X'' hX'' hXX'' => hZX'.2 X'' hX'' (H.ll_trans _ _ _ hZX.1 hXX'')⟩

/-- The Corollaire of page 41 in general: `X' ≬ W`, `X ≪̊ X'`, `X ≪ W` give `X' ≤ W`. -/
theorem le_of_intLlD_compat (H : MLambdaOrd M ll compat Λ) {X X' W : M} (hc : compat X' W)
    (hXX' : IntLlD ll X X') (hXW : ll X W) : X' ≤ W := by
  obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
  exact H.le_of_intLlD_of_compat hZ (H.intLlD_trans hZX hXX') (H.ll_trans _ _ _ hZX.1 hXW) hc

/-- The figures built from the data (page 35, `Φ`): parts of `𝓜` closed under `≤`, formed of
pairwise compatible elements. -/
def IsFig (compat : M → M → Prop) (F : Set M) : Prop :=
  IsLowerSet F ∧ ∀ X ∈ F, ∀ Y ∈ F, compat X Y

/-- The set `Φ` of figures, ordered by inclusion. -/
abbrev Fig (M : Type*) [PartialOrder M] (compat : M → M → Prop) : Type _ :=
  {F : Set M // IsFig compat F}

/-- The refinement of figures (page 35): every element of `F` refines an element of `G`. -/
def FigLl (ll : M → M → Prop) (F G : Set M) : Prop := ∀ X ∈ F, ∃ Y ∈ G, ll X Y

/-- The elementary figure `X̃ = 𝓜_{≤ X}`. -/
def tilde (H : MLambdaOrd M ll compat Λ) (X : M) : Fig M compat :=
  ⟨Set.Iic X, IsLowerSet.Iic X, fun _ hA _ hB => H.compat_of_le_le hA hB⟩

section Fig

variable (H : MLambdaOrd M ll compat Λ)

theorem tilde_val (X : M) : (tilde H X).val = Set.Iic X := rfl

theorem tilde_le_tilde {X Y : M} : tilde H X ≤ tilde H Y ↔ X ≤ Y := Set.Iic_subset_Iic

theorem tilde_le_iff {X : M} {F : Fig M compat} : tilde H X ≤ F ↔ X ∈ F.val :=
  ⟨fun hX => hX (Set.mem_Iic.2 le_rfl), fun hX _ hY => F.property.1 hY hX⟩

omit [PartialOrder M] in
theorem isFig_iUnion [PartialOrder M] {S : Set (Fig M compat)} {K : Fig M compat}
    (hK : ∀ F ∈ S, F ≤ K) : IsFig compat (⋃ F ∈ S, F.val) := by
  refine ⟨isLowerSet_iUnion₂ fun F _ => F.property.1, fun X hX Y hY => ?_⟩
  have hU : (⋃ F ∈ S, F.val) ⊆ K.val := Set.iUnion₂_subset fun F hF => hK F hF
  exact K.property.2 X (hU hX) Y (hU hY)

/-- The supremum of a family of figures is its union. -/
theorem isLUB_val {S : Set (Fig M compat)} {s : Fig M compat} (hs : IsLUB S s) :
    s.val = ⋃ F ∈ S, F.val := by
  have hfig := isFig_iUnion (compat := compat) (K := s) fun F hF => hs.1 hF
  have hUs : (⋃ F ∈ S, F.val) ⊆ s.val := Set.iUnion₂_subset fun F hF => hs.1 hF
  refine Set.Subset.antisymm ?_ hUs
  have hub : (⟨_, hfig⟩ : Fig M compat) ∈ upperBounds S := fun F hF =>
    Set.subset_biUnion_of_mem (u := fun F : Fig M compat => F.val) hF
  exact hs.2 hub

theorem isMult_tilde (X : M) : IsMult (tilde H X) := by
  intro S s hs hle
  have hX : X ∈ s.val := hle (Set.mem_Iic.2 le_rfl)
  rw [isLUB_val hs] at hX
  simp only [Set.mem_iUnion, exists_prop] at hX
  obtain ⟨F, hF, hXF⟩ := hX
  exact ⟨F, hF, (tilde_le_iff H).2 hXF⟩

theorem isLUB_tilde (F : Fig M compat) : IsLUB (tilde H '' F.val) F := by
  refine ⟨?_, fun K hK X hX => (tilde_le_iff H).1 (hK ⟨X, hX, rfl⟩)⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (tilde_le_iff H).2 hX

theorem exists_eq_tilde {F : Fig M compat} (hF : IsMult F) : ∃ X ∈ F.val, F = tilde H X := by
  obtain ⟨_, ⟨X, hX, rfl⟩, hFX⟩ := hF _ F (isLUB_tilde H F) le_rfl
  exact ⟨X, hX, le_antisymm hFX ((tilde_le_iff H).2 hX)⟩

theorem isMult_iff {F : Fig M compat} : IsMult F ↔ ∃ X, F = tilde H X :=
  ⟨fun hF => (exists_eq_tilde H hF).imp fun _ h => h.2, fun ⟨X, hX⟩ => hX ▸ isMult_tilde H X⟩

omit [PartialOrder M] in
theorem compat_iff [PartialOrder M] {F G : Fig M compat} :
    Compat F G ↔ ∀ X ∈ F.val ∪ G.val, ∀ Y ∈ F.val ∪ G.val, compat X Y := by
  constructor
  · intro hc
    obtain ⟨K, hFK, hGK⟩ := le_of_compat hc
    exact fun X hX Y hY => K.property.2 X (Set.union_subset hFK hGK hX) Y
      (Set.union_subset hFK hGK hY)
  · intro hc
    exact compat_of_le (H := ⟨_, F.property.1.union G.property.1, hc⟩)
      Set.subset_union_left Set.subset_union_right

theorem compat_tilde {X Y : M} : Compat (tilde H X) (tilde H Y) ↔ compat X Y := by
  rw [compat_iff]
  refine ⟨fun hc => hc X (Or.inl le_rfl) Y (Or.inr le_rfl), fun hc => ?_⟩
  rintro A (hA | hA) B (hB | hB)
  · exact H.compat_of_le_le hA hB
  · exact H.mΛ4.2.2 X Y A B hc hA hB
  · exact H.mΛ4.2.2 Y X A B (H.mΛ4.2.1 X Y hc) hA hB
  · exact H.compat_of_le_le hA hB

theorem figLl_tilde {X Y : M} : FigLl ll (tilde H X).val (tilde H Y).val ↔ ll X Y :=
  ⟨fun h => by
    obtain ⟨W, hW, hXW⟩ := h X (Set.mem_Iic.2 le_rfl)
    exact H.ll_trans _ _ _ hXW (H.mΛ0 _ _ hW),
   fun hXY X' hX' => ⟨Y, Set.mem_Iic.2 le_rfl, H.ll_trans _ _ _ (H.mΛ0 _ _ hX') hXY⟩⟩

include H in
/-- The refinement of figures is antisymmetric (the argument of `ML.figLl_subset`, with an
element of `Λ` interior to `X` in place of a lieu). -/
theorem figLl_subset {F G : Fig M compat} (h1 : FigLl ll F.val G.val) (h2 : FigLl ll G.val F.val) :
    F.val ⊆ G.val := by
  intro X hX
  obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
  obtain ⟨Y, hY, hXY⟩ := h1 X hX
  obtain ⟨Y', hY'Y, hZY'⟩ := H.mΛ3 Y Z hZ (H.ll_trans _ _ _ hZX.1 hXY)
  have hY'G : Y' ∈ G.val := G.property.1 hY'Y hY
  obtain ⟨X₃, hX₃, hY'X₃⟩ := h2 Y' hY'G
  have hXX₃ : X ≤ X₃ := H.le_of_intLlD_of_compat hZ hZX (H.ll_trans _ _ _ hZY'.1 hY'X₃)
    (F.property.2 X hX X₃ hX₃)
  have h3 : ll Y' X := H.ll_of_intLlD hZ hZY' hY'X₃ hXX₃ hZX.1
  have h4 : ll X Y' := H.ll_of_intLlD hZ hZX hXY hY'Y hZY'.1
  rw [H.ll_antisymm _ _ h4 h3]
  exact hY'G

theorem intLl_tilde {X Y : M} :
    IntLl (fun F G : Fig M compat => FigLl ll F.val G.val) (tilde H X) (tilde H Y) ↔
      IntLlD ll X Y := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(figLl_tilde H).1 h1, fun X' hX'Y hll => ?_⟩
    have := h2 (tilde H X') (isMult_tilde H X') ((figLl_tilde H).2 hll)
      ((tilde_le_tilde H).2 hX'Y)
    exact le_antisymm ((tilde_le_tilde H).1 this.le) ((tilde_le_tilde H).1 this.ge)
  · rintro ⟨h1, h2⟩
    refine ⟨(figLl_tilde H).2 h1, fun Y' hY' hll hle => ?_⟩
    obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde H hY'
    rw [h2 Y₀ ((tilde_le_tilde H).1 hle) ((figLl_tilde H).1 hll)]

end Fig

/-- Page 42, sufficiency: the figures `Φ` of the data (`Fig`), with inclusion and the refinement
of page 35, form an atelier (At 0 to At 7). -/
def atelier (H : MLambdaOrd M ll compat Λ) : Atelier (Fig M compat) where
  ll F G := FigLl ll F.val G.val
  ll_refl _ X hX := ⟨X, hX, H.ll_refl X⟩
  ll_trans _ _ _ h1 h2 X hX := by
    obtain ⟨Y, hY, hXY⟩ := h1 X hX
    obtain ⟨Z, hZ, hYZ⟩ := h2 Y hY
    exact ⟨Z, hZ, H.ll_trans _ _ _ hXY hYZ⟩
  ll_antisymm _ _ h1 h2 :=
    Subtype.ext (Set.Subset.antisymm (figLl_subset H h1 h2) (figLl_subset H h2 h1))
  at0 _ _ hFG X hX := ⟨X, hFG hX, H.ll_refl X⟩
  at1 := by
    refine ⟨⟨⟨∅, isLowerSet_empty, by simp⟩⟩, fun S ⟨K, hK⟩ => ?_⟩
    exact ⟨⟨_, isFig_iUnion (K := K) fun F hF => hK hF⟩,
      fun F hF => Set.subset_biUnion_of_mem (u := fun F : Fig M compat => F.val) hF,
      fun K hK => Set.iUnion₂_subset fun F hF => hK hF⟩
  at2 F := ⟨fun _ hX => (mem_depl.1 hX).2, fun K hK X hX => (tilde_le_iff H).1
    (hK (mem_depl.2 ⟨isMult_tilde H X, (tilde_le_iff H).2 hX⟩))⟩
  at3 F G hc := by
    rw [compat_iff]
    have key : ∀ X ∈ F.val, ∀ Y ∈ G.val, compat X Y := fun X hX Y hY =>
      (compat_tilde H).1 (hc _ (mem_depl.2 ⟨isMult_tilde H X, (tilde_le_iff H).2 hX⟩) _
        (mem_depl.2 ⟨isMult_tilde H Y, (tilde_le_iff H).2 hY⟩))
    rintro X (hX | hX) Y (hY | hY)
    · exact F.property.2 X hX Y hY
    · exact key X hX Y hY
    · exact H.mΛ4.2.1 _ _ (key Y hY X hX)
    · exact G.property.2 X hX Y hY
  at4 F G := by
    constructor
    · intro hll X hX
      obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde H (mem_depl.1 hX).1
      obtain ⟨Y₀, hY₀, hXY⟩ := hll X₀ ((tilde_le_iff H).1 (mem_depl.1 hX).2)
      exact ⟨tilde H Y₀, mem_depl.2 ⟨isMult_tilde H Y₀, (tilde_le_iff H).2 hY₀⟩,
        (figLl_tilde H).2 hXY⟩
    · intro h X hX
      obtain ⟨Y, hY, hXY⟩ := h (tilde H X) (mem_depl.2 ⟨isMult_tilde H X, (tilde_le_iff H).2 hX⟩)
      obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde H (mem_depl.1 hY).1
      exact ⟨Y₀, (tilde_le_iff H).1 (mem_depl.1 hY).2, (figLl_tilde H).1 hXY⟩
  at5 X Y hX hY hc hll := by
    obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde H hX
    obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde H hY
    exact (tilde_le_tilde H).2 (H.at5 ((compat_tilde H).1 hc) ((figLl_tilde H).1 hll))
  at6 X F hX hll := by
    obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde H hX
    obtain ⟨Y₀, hY₀, hXY⟩ := hll X₀ (Set.mem_Iic.2 le_rfl)
    obtain ⟨X', hX'Y, hint⟩ := H.exists_intLlD hXY
    have hX'F : X' ∈ F.val := F.property.1 hX'Y hY₀
    refine ⟨tilde H X', ⟨mem_depl.2 ⟨isMult_tilde H X', (tilde_le_iff H).2 hX'F⟩,
      (figLl_tilde H).2 hint.1⟩, ?_⟩
    rintro Y ⟨hY, hXY'⟩
    obtain ⟨Y₁, -, rfl⟩ := exists_eq_tilde H (mem_depl.1 hY).1
    exact (tilde_le_tilde H).2 (H.le_of_intLlD_compat (F.property.2 X' hX'F Y₁
      ((tilde_le_iff H).1 (mem_depl.1 hY).2)) hint ((figLl_tilde H).1 hXY'))
  at7 X Y Z hX hY hZ hXY hYZ := by
    obtain ⟨X₀, -, rfl⟩ := exists_eq_tilde H hX
    obtain ⟨Y₀, -, rfl⟩ := exists_eq_tilde H hY
    obtain ⟨Z₀, -, rfl⟩ := exists_eq_tilde H hZ
    exact (intLl_tilde H).2 (H.intLlD_trans ((intLl_tilde H).1 hXY) ((intLl_tilde H).1 hYZ))

theorem atelier_ll (H : MLambdaOrd M ll compat Λ) {F G : Fig M compat} :
    (atelier H).ll F G ↔ FigLl ll F.val G.val := Iff.rfl

/-- **Proposition** (page 42) (7.15), sufficiency, with `≪` an order: data satisfying MΛ 0 to
MΛ 5 come from an atelier with `Λ` dense. In the atelier `atelier H` (At 1 to At 7) the
multistrates are exactly the `X̃`, `X ↦ X̃` is an order embedding, and it carries `≪` and `≬`
of the data to those of the atelier; every multistrate has an interior refinement `Z̃`,
`Z ∈ Λ`. -/
@[montpellier "156-7, 42"]
theorem prop42_sufficiency (H : MLambdaOrd M ll compat Λ) :
    (∀ X, IsMult (tilde H X)) ∧ (∀ F : Fig M compat, IsMult F → ∃ X, F = tilde H X) ∧
      (∀ X Y, tilde H X ≤ tilde H Y ↔ X ≤ Y) ∧
      (∀ X Y, (atelier H).ll (tilde H X) (tilde H Y) ↔ ll X Y) ∧
      (∀ X Y, Compat (tilde H X) (tilde H Y) ↔ compat X Y) ∧
      (∀ X Y, IntLl (atelier H).ll (tilde H X) (tilde H Y) ↔ IntLlD ll X Y) ∧
      ∀ F : Fig M compat, IsMult F → ∃ Z ∈ Λ, IntLl (atelier H).ll (tilde H Z) F := by
  refine ⟨isMult_tilde H, fun F hF => (isMult_iff H).1 hF, fun X Y => tilde_le_tilde H,
    fun X Y => figLl_tilde H, fun X Y => compat_tilde H, fun X Y => intLl_tilde H,
    fun F hF => ?_⟩
  obtain ⟨X, rfl⟩ := (isMult_iff H).1 hF
  obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
  exact ⟨Z, hZ, (intLl_tilde H).2 hZX⟩

end MLambdaOrd

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- Page 42 (7.15), necessity with the order axioms: the multistrates of an atelier with a dense
part `Λ` satisfy `MLambdaOrd` (`Atelier.prop42`, and `≪` is an order in every atelier). -/
theorem prop42_ord (Λ : Set (Mult 𝔉)) (hd : ∀ X : Mult 𝔉, ∃ Z ∈ Λ, IntLl A.ll Z.val X.val) :
    MLambdaOrd (Mult 𝔉) (fun X Y => A.ll X.val Y.val) (fun X Y => Compat X.val Y.val) Λ :=
  { prop42 Λ hd with
    ll_trans := fun _ _ _ h1 h2 => A.ll_trans _ _ _ h1 h2
    ll_antisymm := fun _ _ h1 h2 => Subtype.ext (A.ll_antisymm _ _ h1 h2) }

/-- The converse of Proposition 1 of page 8 (« on voudrait », then posed as At CD 1): for
`F ≬ G`, `L = F ∩ G`, `F' ≪ F`, `G' ≪ G`, `F'_L ≬ G'_L ⇒ F' ≬ G'`. -/
@[montpellier "156-7, 8"]
def Prop1_8Mpr : Prop :=
  ∀ F G F' G' L R S : 𝔉, Compat F G → IsGLB {F, G} L → A.ll F' F → A.ll G' G →
    A.IsRestr F' L R → A.IsRestr G' L S → Compat R S → Compat F' G'

end Atelier

/-! ## 7.1: the simplicial example of the margin of page 8 -/

/-- The seven multistrates of the example in the margin of page 8: the two triangles of the
rhombus, their common side (the diagonal), two points on it, and the two arcs of the circle
through them, one in each triangle. -/
inductive N7
  /-- The first triangle of the rhombus. -/
  | T₁
  /-- The second triangle. -/
  | T₂
  /-- Their common side, the diagonal. -/
  | e
  /-- The first marked point on the diagonal. -/
  | p
  /-- The second marked point on the diagonal. -/
  | q
  /-- The half of the circle in `T₁`, from `p` to `q`. -/
  | α
  /-- The half of the circle in `T₂`, from `p` to `q`. -/
  | β
  deriving DecidableEq, Fintype

namespace N7

/-- The face order: `e` is a side of `T₁` and of `T₂`, `p` and `q` are the ends of `α` and of
`β`. -/
def le (a b : N7) : Prop :=
  a = b ∨ (a = e ∧ (b = T₁ ∨ b = T₂)) ∨ ((a = p ∨ a = q) ∧ (b = α ∨ b = β))

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ a b c : N7, le a b → le b c → le a c := by decide +kernel

theorem le_antisymm' : ∀ a b : N7, le a b → le b a → a = b := by decide +kernel

instance : PartialOrder N7 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (a b : N7) : Decidable (a ≤ b) := inferInstanceAs (Decidable (le a b))

/-- The refinements besides `≤`: inclusion of the drawn sets. -/
def llList : List (N7 × N7) :=
  [(p, e), (q, e), (p, T₁), (q, T₁), (p, T₂), (q, T₂), (α, T₁), (β, T₂)]

/-- The refinement `≪`. -/
def ll (a b : N7) : Prop := le a b ∨ (a, b) ∈ llList

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The compatible pairs besides `a ≬ a`: polyhedral compatibility, the intersection of the two
drawn sets is empty or a common face. `α` and `β` meet in `{p, q}`, which is no face of both. -/
def compatList : List (N7 × N7) :=
  [(T₁, T₂), (T₂, T₁), (T₁, e), (e, T₁), (T₂, e), (e, T₂), (p, q), (q, p), (p, α), (α, p),
    (q, α), (α, q), (p, β), (β, p), (q, β), (β, q)]

/-- The compatibility `≬`. -/
def compat (a b : N7) : Prop := a = b ∨ (a, b) ∈ compatList

instance : DecidableRel compat := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance (a b : N7) : Decidable (IntLlD ll a b) :=
  inferInstanceAs (Decidable (ll a b ∧ ∀ X', X' ≤ b → ll a X' → X' = b))

theorem mΛ1' : ∀ Y X X' Z : N7, ll Y X → X' ≤ X → ll Z Y → ll Z X' →
    (∃ Y', Y' ≤ Y ∧ ll Y' X' ∧ ll Z Y') ∧ (Y ≤ X → ∃ Y', Y' ≤ Y ∧ Y' ≤ X' ∧ ll Z Y') := by
  decide +kernel

theorem mΛ5' : ∀ X Y Z : N7, compat X Y → ll Z X → ll Z Y → ∃ Z', ll Z Z' ∧ Z' ≤ X ∧ Z' ≤ Y := by
  decide +kernel

end N7

/-- The data `N7`, with `Λ = 𝓜`, satisfy MΛ 0 to MΛ 5, and `≪` is an order. -/
theorem hN7 : MLambdaOrd N7 N7.ll N7.compat Set.univ where
  mΛ0 _ _ h := Or.inl h
  mΛ1 Y X X' Z h1 h2 _ h4 h5 := N7.mΛ1' Y X X' Z h1 h2 h4 h5
  mΛ2 X := ⟨X, Set.mem_univ X, by revert X; decide +kernel⟩
  mΛ3 X Z _ := by revert X Z; decide +kernel
  mΛ4 := by decide +kernel
  mΛ5 X Y Z h _ := N7.mΛ5' X Y Z h
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel

namespace Atelier

open MLambdaOrd

/-- The figure `{p, q}`, the restriction of `α̃` and of `β̃` to the diagonal. -/
def figPQ : Fig N7 N7.compat :=
  ⟨{z | z = N7.p ∨ z = N7.q},
    fun a b hba ha => by revert a b; decide +kernel,
    fun a ha b hb => by revert a b; decide +kernel⟩

theorem isRestr_N7 {a : N7} (ha : a = N7.α ∨ a = N7.β) :
    (MLambdaOrd.atelier hN7).IsRestr (tilde hN7 a) (tilde hN7 N7.e) figPQ := by
  have key : ∀ z : N7, (z = N7.p ∨ z = N7.q) ↔ (z ≤ a ∧ N7.ll z N7.e) := by
    revert a; decide +kernel
  refine ⟨fun z hz => ((key z).1 hz).1, Set.ext fun Z => ?_⟩
  constructor
  · rintro ⟨hZ, hZR⟩
    obtain ⟨z, rfl⟩ := (isMult_iff hN7).1 hZ
    have hz := (key z).1 (hZR (Set.mem_Iic.2 le_rfl))
    exact ⟨mem_depl.2 ⟨hZ, (tilde_le_tilde hN7).2 hz.1⟩, (figLl_tilde hN7).2 hz.2⟩
  · rintro ⟨hZ, hZL⟩
    obtain ⟨z, rfl⟩ := (isMult_iff hN7).1 (mem_depl.1 hZ).1
    refine ⟨(mem_depl.1 hZ).1, (tilde_le_iff hN7).2 ((key z).2 ⟨?_, ?_⟩)⟩
    · exact (tilde_le_tilde hN7).1 (mem_depl.1 hZ).2
    · exact (figLl_tilde hN7).1 hZL

/-- **Proposition 1** (page 8) (7.1), the converse, is **false** for ateliers satisfying only
At 1 to At 7: in the atelier of the simplicial example of the margin (« faux dans le cas
simplicial »), `T̃₁ ≬ T̃₂` with `T̃₁ ∩ T̃₂ = ẽ`, `α̃ ≪ T̃₁`, `β̃ ≪ T̃₂`, `α̃_ẽ = β̃_ẽ = {p, q}`
are compatible, but `α̃` and `β̃` are not. -/
@[montpellier "156-7, 8"]
theorem not_prop1_8Mpr_N7 : ¬ (MLambdaOrd.atelier hN7).Prop1_8Mpr := by
  intro h
  have hglb : IsGLB {tilde hN7 N7.T₁, tilde hN7 N7.T₂} (tilde hN7 N7.e) := by
    refine ⟨?_, fun K hK X hX => ?_⟩
    · rintro _ (rfl | rfl) <;> exact (tilde_le_tilde hN7).2 (by decide +kernel)
    · have h1 : X ≤ N7.T₁ := hK (Set.mem_insert _ _) hX
      have h2 : X ≤ N7.T₂ := hK (Set.mem_insert_of_mem _ rfl) hX
      have key : ∀ x : N7, x ≤ N7.T₁ → x ≤ N7.T₂ → x ≤ N7.e := by decide +kernel
      exact key X h1 h2
  have hc := h (tilde hN7 N7.T₁) (tilde hN7 N7.T₂) (tilde hN7 N7.α) (tilde hN7 N7.β)
    (tilde hN7 N7.e) figPQ figPQ ((compat_tilde hN7).2 (by decide +kernel)) hglb
    ((figLl_tilde hN7).2 (by decide +kernel)) ((figLl_tilde hN7).2 (by decide +kernel))
    (isRestr_N7 (Or.inl rfl)) (isRestr_N7 (Or.inr rfl))
    ((compat_iff).2 fun X hX Y hY => figPQ.property.2 X (by simpa using hX) Y (by simpa using hY))
  exact absurd ((compat_tilde hN7).1 hc) (by decide +kernel)

/-- Consequently the atelier of the example fails At L 3 or At CL (spéc), under which the
converse holds (`Atelier.prop1_8_mpr`). -/
theorem not_atL3_and_atCL_N7 :
    ¬ ((MLambdaOrd.atelier hN7).AtL3 ∧ (MLambdaOrd.atelier hN7).AtCL) := by
  rintro ⟨h3, hCL⟩
  exact not_prop1_8Mpr_N7 fun F G F' G' L R S hc hL hF' hG' hR hS h =>
    prop1_8_mpr h3 hCL hc hL hF' hG' hR hS h

end Atelier

end Grothendieck.Folder156_7

