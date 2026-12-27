/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_7Answers
public import Grothendieck.Order.Folder156_234
public import Grothendieck.Order.Folder156_6Answers
import Grothendieck.Attr

/-!
# Folder 156-7: the statements of pp. 17–19 (At C, At supp, At ens), pp. 40–41 (`Λ`), p. 55

The last open rows of chapter VII (`docs/registers/geometrie-des-formes/chapter-7-supports.md`), on
the ateliers of the third mouture (`Grothendieck.Folder156_7.Atelier`) and on the data
`(𝓜, ≤, ≪, ≬, Λ)` of pages 39–42 (`MLambdaOrd`, in `Folder156_234.lean`).

## Main results

* 7.42, p. 17, Cor. Main 1 « (Moyennant At C) Recollement des raffinements, quand
  `F = Sup Fᵢ` », in the version that glues on sub-figures: a compatible system `F'ᵢ ≪ Fᵢ`
  (`F'ᵢ`, `F'ⱼ` induce the same refinement of `Fᵢ ∩ Fⱼ`) is induced by a unique `F' ≪ F` as soon
  as the `F'ᵢ` are majorised (`Atelier.glue_of_bddAbove`, no further axiom), and under At C
  (`Atelier.AtC`, p. 14) when the family is finite (`Atelier.corMain1_17`): At C makes the
  strates of the `F'ᵢ` pairwise compatible, and At 3 bounds a finite family. For an infinite
  family the statement fails under At C (`Atelier.not_corMain1_17_infinite`,
  `Atelier.corMain1_17_infinite_false`): in the infinite atelier `ExInf` (points `x n`, `y n`,
  `y n` refining `x n`, figures holding finitely many `y n`), At 0 to At 7 and At C hold, the
  refinements `{y n} ≪ {x n}` of the strates of `F₀ = {x n | n ∈ ℕ}` are compatible, and no
  refinement of `F₀` induces them. The version that glues on the strates (the form of At 11 of
  156-6) fails in the same atelier (`Atelier.not_corMain1_17_strates`). The page gives no
  proof; the route is ours (At C for strates, then At 3).
* 7.44, p. 18, Prop.: At supp for a figure `F` in place of `X` (`Atelier.prop_18`), from
  At supp and At D. Proof: a multistrate `Y ∥ G` not disjoint from `F` is not disjoint from
  some strate `X` of `F`; At supp for `X` and `G|X` gives `Y' ≪ X`; At D, applied to `Y' ≪ X`
  and each strate `W` of `G` with its least strate in `F`, gives `Y' ∥ G`. The page gives no
  proof; the Question that follows invokes At D for the same step.
* 7.45, p. 18, Question: for `G ≪ F`, `Y ∥ G`, `Y` not disjoint from `F`, is there `Y' ≪ Y`
  with `Y' ≪ F`? Yes when `Y ≬ F` (`Atelier.question_18_of_compat`), and yes under At ens, as
  the page says (`Atelier.question_18_of_atEns`). No in general: the three-element atelier
  `Ex45` (two incompatible points) satisfies At 1 to At 7, At L 1, At L 2, At L 3, At D and
  At supp, and the answer there is no (`Ex45.not_question_18`); At ens fails in it.
* 7.46, p. 19, Cor 1–3 of At ens: `F ∥ G ⟺ Omb F ∩ Omb G = ∅` (`Atelier.cor1_19`),
  `x ∥ F ⟺ x ∉ omb F` (`Atelier.cor2_19`), `x ∥ y ⟺ x ≠ y` (`Atelier.cor3_19`); the NB
  At ens ⇒ At supp (`Atelier.atSupp_of_atEns`). Direct, as the page says.
* 7.49, 7.51, 7.52, 7.53, p. 40–41, Lemmes A, C, the Corollaire, Lemme A′, for the data with
  MΛ 0 to MΛ 5 and `≪` an order: all the equivalences, with `omb_Λ`, `omb_Λ°`
  (`MLambdaOrd.lemmeA_40`, `MLambdaOrd.lemmeC_40`, `MLambdaOrd.cor_40`,
  `MLambdaOrd.lemmeA'_41`). The page proves them by « les raisonnements précédents » (Lemme 1 of
  p. 25, Cor. 1–3 of p. 28); the proofs follow them, with MΛ 1, MΛ 2, MΛ 5 in place of the
  ML axioms.
* 7.58, p. 55, Lemme 1: for `Λ` dense in `𝓜`, `F' ↦ multomb_Λ F'` is a bijection from the
  sub-figures of `F` onto the sub-figures of the set figure `multomb_Λ F`
  (`Atelier.le_iff_ombΛ`, `Atelier.multombΛ_injOn`, `Atelier.exists_multombΛ_eq`). The argument
  of (1.53) in 156-6 (`Folder156_6.Atelier.exists_multomb_eq`), with `Λ` for the lieux, as the
  page says (« Ça a été vu pour `Λ = 𝓜` »).

## Where the two transcriptions differ

Page 40: the Corollaire's (iv) writes `X̃^Y = {X' ∈ X̃ | Z ≪ X'}` in ours, keeping the `Z` of
page 28; it is read with `Y`. Page 18: At supp's last words, « (choisie) », are uncertain in
ours; they do not change the statement.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 14–19, 39–41, 55–56 (reading
  `transcripts/156-7/156-7.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_7

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat Disj IntLl mem_depl
  not_isMult_of_isBot depl_mono mem_depl_self depl_of_isLUB compat_of_le le_of_compat SubFam)

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-! ### The axioms of pp. 14–18 -/

variable (A) in
/-- At C (page 14, criterion of compatibility of refinements of sub-figures): for `X ≬ Y`,
`L = X ∩ Y`, `X' ≪ X`, `Y' ≪ Y`, `X'_L ≬ Y'_L ⇒ X' ≬ Y'`. -/
@[montpellier "156-7, 14"]
def AtC : Prop :=
  ∀ X Y X' Y' L R S, IsMult X → IsMult Y → IsMult X' → IsMult Y' → A.ll X' X → A.ll Y' Y →
    Compat X Y → IsGLB {X, Y} L → A.IsRestr X' L R → A.IsRestr Y' L S → Compat R S →
      Compat X' Y'

variable (A) in
/-- At supp (page 18, axiom of the supports of a refinement): for `X ∈ 𝓜` and `G ≪ X`, if some
`Y ∈ 𝓜` is disjoint from `G` and not from `X`, there is one with `Y ≪ X`. -/
@[montpellier "156-7, 18"]
def AtSupp : Prop :=
  ∀ X G, IsMult X → A.ll G X → (∃ Y, IsMult Y ∧ Disj Y G ∧ ¬ Disj Y X) →
    ∃ Y, IsMult Y ∧ Disj Y G ∧ ¬ Disj Y X ∧ A.ll Y X

variable (A) in
/-- At ens (page 18, criterion of set-theoretic disjunction): for `X, Y ∈ 𝓜`, `X ∥ Y` iff
`Omb X ∩ Omb Y = ∅`, i.e. no `Z ∈ 𝓜` refines both. -/
@[montpellier "156-7, 18"]
def AtEns : Prop :=
  ∀ X Y, IsMult X → IsMult Y → (Disj X Y ↔ ∀ Z, IsMult Z → A.ll Z X → ¬ A.ll Z Y)

variable (A) in
/-- The Question of page 18: for `G ≪ F`, `Y ∥ G` and `Y` not disjoint from `F`, is there
`Y' ≪ Y` with `Y' ≪ F`? -/
def Question18 : Prop :=
  ∀ F G Y, A.ll G F → IsMult Y → Disj Y G → ¬ Disj Y F →
    ∃ Y', IsMult Y' ∧ A.ll Y' Y ∧ A.ll Y' F

/-! ### Helpers -/

section Helpers

theorem compat_comm' {F G : 𝔉} (h : Compat F G) : Compat G F := by
  obtain ⟨K, h1, h2⟩ := le_of_compat h
  exact compat_of_le h2 h1

theorem compat_mono {F G F' G' : 𝔉} (h : Compat F G) (hF : F' ≤ F) (hG : G' ≤ G) :
    Compat F' G' := by
  obtain ⟨K, h1, h2⟩ := le_of_compat h
  exact compat_of_le (hF.trans h1) (hG.trans h2)

/-- A strate refining a sub-figure `G` of `F`: the least strate of `F` it refines lies in `G`. -/
theorem least_le_of_ll {Z F G X : 𝔉} (hX : ∀ Y' ∈ depl F, A.ll Z Y' → X ≤ Y') (hGF : G ≤ F)
    (hZG : A.ll Z G) (hZ : IsMult Z) : X ≤ G := by
  obtain ⟨W, hW, hZW⟩ := (A.at4 Z G).1 hZG Z (mem_depl_self hZ)
  exact (hX W (depl_mono hGF hW) hZW).trans (mem_depl.1 hW).2

/-- A restriction `F'_L` refines `L` (At 4). -/
theorem IsRestr.ll' {F' L R : 𝔉} (h : A.IsRestr F' L R) : A.ll R L := by
  refine (A.at4 R L).2 fun Z hZ => ?_
  rw [h.2] at hZ
  exact (A.at4 Z L).1 hZ.2 Z (mem_depl_self (mem_depl.1 hZ.1).1)

/-- `Y` is disjoint from `F` as soon as it is disjoint from every strate of `F`. -/
theorem disj_of_forall_strate (A : Atelier 𝔉) {Y F : 𝔉} (h : ∀ X ∈ depl F, Disj Y X) :
    Disj Y F := by
  refine A.disj_of_strates fun Y₁ hY₁ X hX => disj_of_le (h X hX) (mem_depl.1 hY₁).2

/-- A non-empty figure has a strate. -/
theorem exists_strate (A : Atelier 𝔉) {H : 𝔉} (hH : ¬ IsBot H) : ∃ W, W ∈ depl H := by
  by_contra h
  push Not at h
  exact hH (A.isBot_iff_depl_eq_empty.2 (Set.eq_empty_iff_forall_notMem.2 h))

end Helpers

/-! ### Page 17, Cor. Main 1 (7.42) -/

section Page17

/-- The gluing of page 17 when the `F'ᵢ` are majorised: for `F = Sup Fᵢ` (`Fᵢ ∈ S`), a
compatible system `F'ᵢ ≪ Fᵢ` with an upper bound is induced by a unique refinement of `F`. -/
theorem glue_of_bddAbove {F : 𝔉} {S : Set 𝔉} (hS : IsLUB S F) {R : 𝔉 → 𝔉}
    (hR : ∀ G ∈ S, A.ll (R G) G)
    (hc : ∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂)
    (hb : BddAbove (R '' S)) :
    ∃ F', A.ll F' F ∧ (∀ G ∈ S, A.IsRestr F' G (R G)) ∧
      ∀ F'', A.ll F'' F → (∀ G ∈ S, A.IsRestr F'' G (R G)) → F'' = F' := by
  obtain ⟨F', hF'⟩ := A.at1.2 _ hb
  have hd : depl F' = ⋃ G ∈ S, depl (R G) := by
    rw [depl_of_isLUB hF']
    simp
  -- a strate `Z` of `R G₂` refining `G` is a strate of `R G`
  have key : ∀ G ∈ S, ∀ G₂ ∈ S, ∀ Z ∈ depl (R G₂), A.ll Z G → Z ∈ depl (R G) := by
    intro G hG G₂ hG₂ Z hZ hZG
    have hZm := (mem_depl.1 hZ).1
    have hZF : A.ll Z F := A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hZ).2)
      (A.ll_trans _ _ _ (hR G₂ hG₂) (A.at0 _ _ (hS.1 hG₂)))
    obtain ⟨X, -, hZX, hXmin⟩ := A.exists_least_strate hZm hZF
    have hXG : X ≤ G := least_le_of_ll hXmin (hS.1 hG) hZG hZm
    have hXG₂ : X ≤ G₂ := least_le_of_ll hXmin (hS.1 hG₂)
      (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hZ).2) (hR G₂ hG₂)) hZm
    obtain ⟨K, hK⟩ := A.exists_isGLB G G₂
    have hXK : X ≤ K := hK.2 fun _ h => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact hXG
      · exact hXG₂
    obtain ⟨K₁, hK₁⟩ := A.exists_restr (R G) K
    obtain ⟨K₂, hK₂⟩ := A.exists_restr (R G₂) K
    have e := hc G hG G₂ hG₂ K K₁ K₂ hK hK₁ hK₂
    have hZK₂ : Z ∈ depl K₂ := by
      rw [hK₂.2]
      exact ⟨hZ, A.ll_trans _ _ _ hZX.1 (A.at0 _ _ hXK)⟩
    rw [← e] at hZK₂
    exact depl_mono hK₁.1 hZK₂
  have hres : ∀ G ∈ S, A.IsRestr F' G (R G) := by
    intro G hG
    refine ⟨hF'.1 (Set.mem_image_of_mem R hG), Set.ext fun Z => ⟨fun hZ => ⟨?_, ?_⟩, ?_⟩⟩
    · rw [hd]
      exact Set.mem_biUnion hG hZ
    · exact A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hZ).2) (hR G hG)
    · rintro ⟨hZ, hZG⟩
      rw [hd] at hZ
      simp only [Set.mem_iUnion, exists_prop] at hZ
      obtain ⟨G₂, hG₂, hZ₂⟩ := hZ
      exact key G hG G₂ hG₂ Z hZ₂ hZG
  have hF'F : A.ll F' F := by
    refine (A.at4 F' F).2 fun Z hZ => ?_
    rw [hd] at hZ
    simp only [Set.mem_iUnion, exists_prop] at hZ
    obtain ⟨G, hG, hZG⟩ := hZ
    exact (A.at4 Z F).1 (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hZG).2)
      (A.ll_trans _ _ _ (hR G hG) (A.at0 _ _ (hS.1 hG)))) Z (mem_depl_self (mem_depl.1 hZG).1)
  refine ⟨F', hF'F, hres, fun F'' hF'' hR'' => le_antisymm ?_ ?_⟩
  · refine (A.at2 F'').2 fun Z hZ => ?_
    obtain ⟨X, hX, hZX⟩ := (A.at4 F'' F).1 hF'' Z hZ
    obtain ⟨G, hG, hXG⟩ := (mem_depl.1 hX).1 S F hS (mem_depl.1 hX).2
    have hZR : Z ∈ depl (R G) := by
      rw [(hR'' G hG).2]
      exact ⟨hZ, A.ll_trans _ _ _ hZX (A.at0 _ _ hXG)⟩
    exact (mem_depl.1 hZR).2.trans (hF'.1 (Set.mem_image_of_mem R hG))
  · exact hF'.2 fun _ ⟨G, hG, e⟩ => e ▸ (hR'' G hG).1

/-- Under At C, the strates of the members of a compatible system are pairwise compatible. -/
theorem compat_strates_of_atC (hC : A.AtC) {F : 𝔉} {S : Set 𝔉} (hS : IsLUB S F)
    {R : 𝔉 → 𝔉} (hR : ∀ G ∈ S, A.ll (R G) G)
    (hc : ∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂)
    {G₁ G₂ X' Y' : 𝔉} (h₁ : G₁ ∈ S) (h₂ : G₂ ∈ S) (hX' : X' ∈ depl (R G₁))
    (hY' : Y' ∈ depl (R G₂)) : Compat X' Y' := by
  have hX'm := (mem_depl.1 hX').1
  have hY'm := (mem_depl.1 hY').1
  have hX'G : A.ll X' G₁ := A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hX').2) (hR G₁ h₁)
  have hY'G : A.ll Y' G₂ := A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hY').2) (hR G₂ h₂)
  obtain ⟨X, hX, hX'X, hXmin⟩ :=
    A.exists_least_strate hX'm (A.ll_trans _ _ _ hX'G (A.at0 _ _ (hS.1 h₁)))
  obtain ⟨Y, hY, hY'Y, hYmin⟩ :=
    A.exists_least_strate hY'm (A.ll_trans _ _ _ hY'G (A.at0 _ _ (hS.1 h₂)))
  have hXG : X ≤ G₁ := least_le_of_ll hXmin (hS.1 h₁) hX'G hX'm
  have hYG : Y ≤ G₂ := least_le_of_ll hYmin (hS.1 h₂) hY'G hY'm
  obtain ⟨L, hL⟩ := A.exists_isGLB X Y
  obtain ⟨K, hK⟩ := A.exists_isGLB G₁ G₂
  have hLX : L ≤ X := hL.1 (by simp)
  have hLY : L ≤ Y := hL.1 (by simp)
  have hLK : L ≤ K := hK.2 fun _ h => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact hLX.trans hXG
    · exact hLY.trans hYG
  obtain ⟨R₁, hR₁⟩ := A.exists_restr X' L
  obtain ⟨S₁, hS₁⟩ := A.exists_restr Y' L
  obtain ⟨K₁, hK₁⟩ := A.exists_restr (R G₁) K
  obtain ⟨K₂, hK₂⟩ := A.exists_restr (R G₂) K
  have e := hc G₁ h₁ G₂ h₂ K K₁ K₂ hK hK₁ hK₂
  have hR₁K : R₁ ≤ K₁ := (A.le_iff_depl_subset).2 fun Z hZ => by
    rw [hR₁.2] at hZ
    rw [hK₁.2]
    exact ⟨depl_mono (mem_depl.1 hX').2 hZ.1, A.ll_trans _ _ _ hZ.2 (A.at0 _ _ hLK)⟩
  have hS₁K : S₁ ≤ K₁ := (A.le_iff_depl_subset).2 fun Z hZ => by
    rw [hS₁.2] at hZ
    rw [e, hK₂.2]
    exact ⟨depl_mono (mem_depl.1 hY').2 hZ.1, A.ll_trans _ _ _ hZ.2 (A.at0 _ _ hLK)⟩
  exact hC X Y X' Y' L R₁ S₁ (mem_depl.1 hX).1 (mem_depl.1 hY).1 hX'm hY'm hX'X.1 hY'Y.1
    (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hY).2) hL hR₁ hS₁ (compat_of_le hR₁K hS₁K)

/-- **Page 17, Cor. Main 1** (7.42), gluing on sub-figures, for a finite family: under At C, for
`F = Sup Fᵢ` (`Fᵢ ∈ S`, `S` finite), a compatible system `F'ᵢ ≪ Fᵢ` is induced by a unique
refinement of `F`. -/
@[montpellier "156-7, 17"]
theorem corMain1_17 (hC : A.AtC) {F : 𝔉} {S : Set 𝔉} (hfin : S.Finite) (hS : IsLUB S F)
    {R : 𝔉 → 𝔉} (hR : ∀ G ∈ S, A.ll (R G) G)
    (hc : ∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂) :
    ∃ F', A.ll F' F ∧ (∀ G ∈ S, A.IsRestr F' G (R G)) ∧
      ∀ F'', A.ll F'' F → (∀ G ∈ S, A.IsRestr F'' G (R G)) → F'' = F' := by
  refine glue_of_bddAbove hS hR hc ?_
  have hcs := fun {G₁ G₂ X' Y'} => compat_strates_of_atC (A := A) hC hS hR hc
    (G₁ := G₁) (G₂ := G₂) (X' := X') (Y' := Y')
  -- every finite subfamily is majorised
  suffices h : ∀ T : Set 𝔉, T.Finite → T ⊆ S → BddAbove (R '' T) from h S hfin le_rfl
  intro T hT
  refine Set.Finite.induction_on (motive := fun T _ => T ⊆ S → BddAbove (R '' T)) T hT ?_ ?_
  · intro _
    obtain ⟨b⟩ := A.at1.1
    exact ⟨b, by simp⟩
  · intro G T _ _ ih hsub
    obtain ⟨s, hs⟩ := A.at1.2 _ (ih ((Set.subset_insert G T).trans hsub))
    have hds : depl s = ⋃ G' ∈ T, depl (R G') := by
      rw [depl_of_isLUB hs]
      simp
    have hcs' : Compat s (R G) := A.at3 s (R G) fun X hX Y hY => by
      rw [hds] at hX
      simp only [Set.mem_iUnion, exists_prop] at hX
      obtain ⟨G', hG', hX⟩ := hX
      exact hcs (hsub (Set.mem_insert_of_mem G hG')) (hsub (Set.mem_insert G T)) hX hY
    obtain ⟨u, hsu, hGu⟩ := le_of_compat hcs'
    refine ⟨u, ?_⟩
    rintro _ ⟨G', hG', rfl⟩
    rcases hG' with rfl | hG'
    · exact hGu
    · exact (hs.1 (Set.mem_image_of_mem R hG')).trans hsu

end Page17

/-! ### Pages 18–19: At supp, the Question, At ens (7.44–7.46) -/

section Page18

/-- **Page 18, Prop.** (7.44): At supp with a figure `F` in place of `X ∈ 𝓜`, from At supp and
At D. -/
@[montpellier "156-7, 18"]
theorem prop_18 (hS : A.AtSupp) (hD : A.AtD) {F G : 𝔉} (hGF : A.ll G F)
    (hY : ∃ Y, IsMult Y ∧ Disj Y G ∧ ¬ Disj Y F) :
    ∃ Y, IsMult Y ∧ Disj Y G ∧ ¬ Disj Y F ∧ A.ll Y F := by
  obtain ⟨Y, hYm, hYG, hYF⟩ := hY
  obtain ⟨X, hX, hYX⟩ : ∃ X ∈ depl F, ¬ Disj Y X := by
    by_contra h
    push Not at h
    exact hYF (A.disj_of_forall_strate h)
  have hXm := (mem_depl.1 hX).1
  obtain ⟨R, hR⟩ := A.exists_restr G X
  have hRG : R ≤ G := hR.1
  obtain ⟨Y', hY'm, hY'R, hY'X, hY'Xll⟩ :=
    hS X R hXm hR.ll' ⟨Y, hYm, disj_comm (disj_of_le (disj_comm hYG) hRG), hYX⟩
  refine ⟨Y', hY'm, ?_, fun h => hY'X (disj_comm (disj_of_le (disj_comm h) (mem_depl.1 hX).2)),
    A.ll_trans _ _ _ hY'Xll (A.at0 _ _ (mem_depl.1 hX).2)⟩
  refine A.disj_of_forall_strate fun W hW => ?_
  have hWm := (mem_depl.1 hW).1
  obtain ⟨V, hV, hWV, -⟩ :=
    A.exists_least_strate hWm (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hW).2) hGF)
  obtain ⟨L, hL⟩ := A.exists_isGLB X V
  obtain ⟨R₁, hR₁⟩ := A.exists_restr Y' L
  obtain ⟨S₁, hS₁⟩ := A.exists_restr W L
  have hS₁R : S₁ ≤ R := (A.le_iff_depl_subset).2 fun Z hZ => by
    rw [hS₁.2] at hZ
    rw [hR.2]
    exact ⟨depl_mono (mem_depl.1 hW).2 hZ.1,
      A.ll_trans _ _ _ hZ.2 (A.at0 _ _ (hL.1 (by simp)))⟩
  have hd : Disj R₁ S₁ :=
    disj_comm (disj_of_le (disj_comm (disj_of_le hY'R hR₁.1)) hS₁R)
  exact hD X V Y' W L R₁ S₁ hXm (mem_depl.1 hV).1 hY'm hWm hY'Xll hWV.1
    (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hV).2) hL hR₁ hS₁ hd

/-- **Page 18, Question** (7.45), when `Y ≬ F`: the answer is yes (a strate of a common non-empty
sub-figure). -/
theorem question_18_of_compat {F Y : 𝔉} (hc : Compat Y F) (hYF : ¬ Disj Y F) :
    ∃ Y', IsMult Y' ∧ A.ll Y' Y ∧ A.ll Y' F := by
  obtain ⟨H, hHY, hHF, hH⟩ : ∃ H, H ≤ Y ∧ H ≤ F ∧ ¬ IsBot H := by
    by_contra h
    push Not at h
    exact hYF ⟨hc, fun H h1 h2 => h H h1 h2⟩
  obtain ⟨W, hW⟩ := A.exists_strate hH
  exact ⟨W, (mem_depl.1 hW).1, A.at0 _ _ ((mem_depl.1 hW).2.trans hHY),
    A.at0 _ _ ((mem_depl.1 hW).2.trans hHF)⟩

/-- **Page 19, Cor 1** (7.46): under At ens, `F ∥ G` iff `Omb F ∩ Omb G = ∅`. -/
@[montpellier "156-7, 19"]
theorem cor1_19 (hE : A.AtEns) {F G : 𝔉} :
    Disj F G ↔ ∀ Z, IsMult Z → A.ll Z F → ¬ A.ll Z G := by
  constructor
  · intro h Z hZ hZF hZG
    obtain ⟨X, hX, hZX⟩ := (A.at4 Z F).1 hZF Z (mem_depl_self hZ)
    obtain ⟨Y, hY, hZY⟩ := (A.at4 Z G).1 hZG Z (mem_depl_self hZ)
    have hXY : Disj X Y :=
      disj_comm (disj_of_le (disj_comm (disj_of_le h (mem_depl.1 hX).2)) (mem_depl.1 hY).2)
    exact (hE X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1).1 hXY Z hZ hZX hZY
  · intro h
    refine A.disj_of_strates fun X hX Y hY => ?_
    refine (hE X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1).2 fun Z hZ hZX hZY => ?_
    exact h Z hZ (A.ll_trans _ _ _ hZX (A.at0 _ _ (mem_depl.1 hX).2))
      (A.ll_trans _ _ _ hZY (A.at0 _ _ (mem_depl.1 hY).2))

/-- **Page 19, Cor 2** (7.46): under At ens, for a lieu `x`, `x ∥ F` iff `x ∉ omb F`. -/
@[montpellier "156-7, 19"]
theorem cor2_19 (hE : A.AtEns) {x F : 𝔉} (hx : A.IsLieu x) : Disj x F ↔ x ∉ A.omb F := by
  have hxm := A.isMult_of_isLieu hx
  rw [cor1_19 hE]
  constructor
  · exact fun h hxF => h x hxm (A.ll_refl x) hxF.2
  · intro h Z hZ hZx hZF
    rw [(isLieu_iff hxm).1 hx Z hZ hZx] at hZF
    exact h ⟨hx, hZF⟩

/-- **Page 19, Cor. 3** (7.46): under At ens, two lieux are disjoint iff they are distinct. -/
@[montpellier "156-7, 19"]
theorem cor3_19 (hE : A.AtEns) {x y : 𝔉} (hx : A.IsLieu x) (hy : A.IsLieu y) :
    Disj x y ↔ x ≠ y := by
  rw [cor2_19 hE hx]
  constructor
  · rintro h rfl
    exact h ⟨hx, A.ll_refl x⟩
  · intro hne hxy
    exact hne ((isLieu_iff (A.isMult_of_isLieu hy)).1 hy x (A.isMult_of_isLieu hx) hxy.2)

/-- **Page 19, NB**: At ens implies At supp (« trivialement »). -/
@[montpellier "156-7, 19"]
theorem atSupp_of_atEns (hE : A.AtEns) : A.AtSupp := by
  rintro X G hX - ⟨Y, hY, hYG, hYX⟩
  have hex : ∃ Z, IsMult Z ∧ A.ll Z Y ∧ A.ll Z X := by
    by_contra h
    push Not at h
    exact hYX ((hE Y X hY hX).2 fun Z hZ hZY => h Z hZ hZY)
  obtain ⟨Z, hZ, hZY, hZX⟩ := hex
  refine ⟨Z, hZ, (cor1_19 hE).2 fun W hW hWZ hWG => ?_, fun h => ?_, hZX⟩
  · exact (cor1_19 hE).1 hYG W hW (A.ll_trans _ _ _ hWZ hZY) hWG
  · exact (hE Z X hZ hX).1 h Z hZ (A.ll_refl Z) hZX

/-- **Page 18, Question** (7.45), under At ens: yes, as the page says. -/
@[montpellier "156-7, 18"]
theorem question_18_of_atEns (hE : A.AtEns) : A.Question18 := by
  intro F G Y _ _ _ hYF
  by_contra h
  push Not at h
  exact hYF ((cor1_19 hE).2 fun Z hZ hZY hZF => h Z hZ hZY hZF)

end Page18

/-! ### Page 55, Lemme 1 (7.58) -/

section Page55

variable (A) in
/-- `omb_Λ X`: the elements of `Λ` refining `X`. -/
def ombΛ (Λ : Set 𝔉) (X : 𝔉) : Set 𝔉 := {Z | Z ∈ Λ ∧ A.ll Z X}

variable (A) in
/-- `φ_Λ F = multomb_Λ F`: the family of the `omb_Λ` of the strates of `F` (page 55). -/
def multombΛ (Λ : Set 𝔉) (F : 𝔉) : Set (Set 𝔉) := A.ombΛ Λ '' depl F

/-- For `Λ` dense, `X ↦ omb_Λ X` is an order embedding on the strates of one figure. -/
theorem le_iff_ombΛ {Λ : Set 𝔉} (hΛm : ∀ Z ∈ Λ, IsMult Z)
    (hΛ : ∀ X, IsMult X → ∃ Z ∈ Λ, IntLl A.ll Z X) {F X Y : 𝔉}
    (hX : X ∈ depl F) (hY : Y ∈ depl F) : X ≤ Y ↔ A.ombΛ Λ X ⊆ A.ombΛ Λ Y := by
  refine ⟨fun h Z hZ => ⟨hZ.1, A.ll_trans _ _ _ hZ.2 (A.at0 _ _ h)⟩, fun h => ?_⟩
  obtain ⟨Z, hZΛ, hZX⟩ := hΛ X (mem_depl.1 hX).1
  have hZm := hΛm Z hZΛ
  obtain ⟨X₀, hX₀, hZX₀, hmin⟩ :=
    A.exists_least_strate hZm (A.ll_trans _ _ _ hZX.1 (A.at0 _ _ (mem_depl.1 hX).2))
  have e : X₀ = X := hZX.2 X₀ (mem_depl.1 hX₀).1 hZX₀.1 (hmin X hX hZX.1)
  exact e ▸ hmin Y hY (h ⟨hZΛ, hZX.1⟩).2

theorem depl_subset_of_multombΛ_subset {Λ : Set 𝔉} (hΛm : ∀ Z ∈ Λ, IsMult Z)
    (hΛ : ∀ X, IsMult X → ∃ Z ∈ Λ, IntLl A.ll Z X) {F F₁ F₂ : 𝔉} (h₁ : F₁ ≤ F) (h₂ : F₂ ≤ F)
    (h : A.multombΛ Λ F₁ ⊆ A.multombΛ Λ F₂) : depl F₁ ⊆ depl F₂ := by
  intro X hX
  obtain ⟨Y, hY, hYX⟩ := h (Set.mem_image_of_mem (A.ombΛ Λ) hX)
  have hXF := depl_mono h₁ hX
  have hYF := depl_mono h₂ hY
  have hXY : X ≤ Y := (le_iff_ombΛ hΛm hΛ hXF hYF).2 hYX.ge
  have hYX' : Y ≤ X := (le_iff_ombΛ hΛm hΛ hYF hXF).2 hYX.le
  exact le_antisymm hXY hYX' ▸ hY

/-- **Page 55, Lemme 1** (7.58), injectivity: for `Λ` dense, `F' ↦ multomb_Λ F'` is injective on
the sub-figures of `F`. -/
@[montpellier "156-7, 55"]
theorem multombΛ_injOn {Λ : Set 𝔉} (hΛm : ∀ Z ∈ Λ, IsMult Z)
    (hΛ : ∀ X, IsMult X → ∃ Z ∈ Λ, IntLl A.ll Z X) {F F₁ F₂ : 𝔉} (h₁ : F₁ ≤ F) (h₂ : F₂ ≤ F)
    (h : A.multombΛ Λ F₁ = A.multombΛ Λ F₂) : F₁ = F₂ :=
  le_antisymm ((A.le_iff_depl_subset).2 (depl_subset_of_multombΛ_subset hΛm hΛ h₁ h₂ h.le))
    ((A.le_iff_depl_subset).2 (depl_subset_of_multombΛ_subset hΛm hΛ h₂ h₁ h.ge))

/-- **Page 55, Lemme 1** (7.58): the image of a sub-figure is a sub-figure of `multomb_Λ F`. -/
@[montpellier "156-7, 55"]
theorem subFam_multombΛ {Λ : Set 𝔉} (hΛm : ∀ Z ∈ Λ, IsMult Z)
    (hΛ : ∀ X, IsMult X → ∃ Z ∈ Λ, IntLl A.ll Z X) {F F' : 𝔉} (h : F' ≤ F) :
    SubFam (A.multombΛ Λ F') (A.multombΛ Λ F) := by
  refine ⟨Set.image_mono (depl_mono h), ?_⟩
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hYX
  have hYX' : Y ≤ X := (le_iff_ombΛ hΛm hΛ hY (depl_mono h hX)).2 hYX
  exact ⟨Y, mem_depl.2 ⟨(mem_depl.1 hY).1, hYX'.trans (mem_depl.1 hX).2⟩, rfl⟩

/-- **Page 55, Lemme 1** (7.58), surjectivity: for `Λ` dense, every sub-figure (closed
sub-family) of `multomb_Λ F` is the `multomb_Λ` of a sub-figure of `F`. -/
@[montpellier "156-7, 55"]
theorem exists_multombΛ_eq {Λ : Set 𝔉} (hΛm : ∀ Z ∈ Λ, IsMult Z)
    (hΛ : ∀ X, IsMult X → ∃ Z ∈ Λ, IntLl A.ll Z X) {F : 𝔉} {Ψ : Set (Set 𝔉)}
    (hΨ : SubFam Ψ (A.multombΛ Λ F)) : ∃ F', F' ≤ F ∧ A.multombΛ Λ F' = Ψ := by
  set D : Set 𝔉 := {X | X ∈ depl F ∧ A.ombΛ Λ X ∈ Ψ} with hD
  obtain ⟨s, hs⟩ := A.at1.2 D ⟨F, fun X hX => (mem_depl.1 hX.1).2⟩
  have hds : depl s = D := by
    rw [depl_of_isLUB hs]
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun X hX Z hZ => ?_
      have hZF : Z ∈ depl F :=
        mem_depl.2 ⟨(mem_depl.1 hZ).1, (mem_depl.1 hZ).2.trans (mem_depl.1 hX.1).2⟩
      refine ⟨hZF, hΨ.2 _ hX.2 _ (Set.mem_image_of_mem (A.ombΛ Λ) hZF) ?_⟩
      exact (le_iff_ombΛ hΛm hΛ hZF hX.1).1 (mem_depl.1 hZ).2
    · intro X hX
      exact Set.mem_biUnion hX (mem_depl_self (mem_depl.1 hX.1).1)
  refine ⟨s, hs.2 fun X hX => (mem_depl.1 hX.1).2, ?_⟩
  rw [multombΛ, hds]
  apply Set.Subset.antisymm
  · rintro a ⟨X, hX, rfl⟩
    exact hX.2
  · intro a ha
    obtain ⟨X, hX, rfl⟩ := hΨ.1 ha
    exact ⟨X, ⟨hX, ha⟩, rfl⟩

end Page55

end Atelier

/-! ### Pages 40–41: Lemmes A, C, the Corollaire, Lemme A′ (7.49–7.53) -/

namespace MLambdaOrd

variable {M : Type*} [PartialOrder M] {ll compat : M → M → Prop} {Λ : Set M}

/-- `omb_Λ X = {Z ∈ Λ | Z ≪ X}` (page 39). -/
def ombΛ (ll : M → M → Prop) (Λ : Set M) (X : M) : Set M := {Z | Z ∈ Λ ∧ ll Z X}

/-- `omb_Λ(X)° = {Z ∈ Λ | Z ≪̊ X}` (page 39). -/
def ombΛInt (ll : M → M → Prop) (Λ : Set M) (X : M) : Set M := {Z | Z ∈ Λ ∧ IntLlD ll Z X}

/-- The equivalences of Lemme A for `X ≬ Y`. -/
theorem lemmeA_of_compat (H : MLambdaOrd M ll compat Λ) {X Y : M} (hc : compat X Y) :
    (X ≤ Y ↔ ll X Y) ∧ (X ≤ Y ↔ ombΛ ll Λ X ⊆ ombΛ ll Λ Y) ∧
      (X ≤ Y ↔ ombΛInt ll Λ X ⊆ ombΛ ll Λ Y) ∧
      (X ≤ Y ↔ (ombΛInt ll Λ X ∩ ombΛ ll Λ Y).Nonempty) := by
  have h1 : X ≤ Y → ll X Y := H.mΛ0 X Y
  have h2 : ll X Y → ombΛ ll Λ X ⊆ ombΛ ll Λ Y := fun h Z hZ => ⟨hZ.1, H.ll_trans _ _ _ hZ.2 h⟩
  have h3 : ombΛ ll Λ X ⊆ ombΛ ll Λ Y → ombΛInt ll Λ X ⊆ ombΛ ll Λ Y :=
    fun h Z hZ => h ⟨hZ.1, hZ.2.1⟩
  have h4 : ombΛInt ll Λ X ⊆ ombΛ ll Λ Y → (ombΛInt ll Λ X ∩ ombΛ ll Λ Y).Nonempty := by
    intro h
    obtain ⟨Z, hZ, hZX⟩ := H.mΛ2 X
    exact ⟨Z, ⟨hZ, hZX⟩, h ⟨hZ, hZX⟩⟩
  have h5 : (ombΛInt ll Λ X ∩ ombΛ ll Λ Y).Nonempty → X ≤ Y := by
    rintro ⟨Z, ⟨hZ, hZX⟩, -, hZY⟩
    exact H.le_of_intLlD_of_compat hZ hZX hZY hc
  exact ⟨⟨h1, fun h => h5 (h4 (h3 (h2 h)))⟩, ⟨fun h => h2 (h1 h), fun h => h5 (h4 (h3 h))⟩,
    ⟨fun h => h3 (h2 (h1 h)), fun h => h5 (h4 h)⟩, ⟨fun h => h4 (h3 (h2 (h1 h))), h5⟩⟩

/-- **Page 40, Lemme A** (7.49): for `X`, `Y` under a common element, (i) `X ≤ Y`,
(ii) `X ≪ Y`, (ii bis) `omb_Λ X ⊂ omb_Λ Y`, (iii) `omb_Λ(X)° ⊂ omb_Λ Y`,
(iv) `omb_Λ(X)° ∩ omb_Λ Y ≠ ∅` are equivalent. -/
@[montpellier "156-7, 40"]
theorem lemmeA_40 (H : MLambdaOrd M ll compat Λ) {X Y Z : M} (hXZ : X ≤ Z) (hYZ : Y ≤ Z) :
    (X ≤ Y ↔ ll X Y) ∧ (X ≤ Y ↔ ombΛ ll Λ X ⊆ ombΛ ll Λ Y) ∧
      (X ≤ Y ↔ ombΛInt ll Λ X ⊆ ombΛ ll Λ Y) ∧
      (X ≤ Y ↔ (ombΛInt ll Λ X ∩ ombΛ ll Λ Y).Nonempty) :=
  H.lemmeA_of_compat (H.compat_of_le_le hXZ hYZ)

/-- **Page 41, Lemme A′** (7.53): Lemme A with `X ≬ Y` in place of a common bound, under MΛ 5,
the axiom the page posits for it. -/
@[montpellier "156-7, 41"]
theorem lemmeA'_41 (H : MLambdaOrd M ll compat Λ) {X Y : M} (hc : compat X Y) :
    (X ≤ Y ↔ ll X Y) ∧ (X ≤ Y ↔ ombΛ ll Λ X ⊆ ombΛ ll Λ Y) ∧
      (X ≤ Y ↔ ombΛInt ll Λ X ⊆ ombΛ ll Λ Y) ∧
      (X ≤ Y ↔ (ombΛInt ll Λ X ∩ ombΛ ll Λ Y).Nonempty) :=
  H.lemmeA_of_compat hc

/-- **Page 40, Lemme C** (7.51): for `Y ≪ X ≥ X'`, (i) `Y ≪ X'`, (i bis)
`omb_Λ Y ⊂ omb_Λ X'`, (ii) `omb_Λ(Y)° ⊂ omb_Λ X'`, (iii) `omb_Λ(Y)° ∩ omb_Λ X' ≠ ∅` are
equivalent. -/
@[montpellier "156-7, 40"]
theorem lemmeC_40 (H : MLambdaOrd M ll compat Λ) {Y X X' : M} (hYX : ll Y X) (hX' : X' ≤ X) :
    (ll Y X' ↔ ombΛ ll Λ Y ⊆ ombΛ ll Λ X') ∧ (ll Y X' ↔ ombΛInt ll Λ Y ⊆ ombΛ ll Λ X') ∧
      (ll Y X' ↔ (ombΛInt ll Λ Y ∩ ombΛ ll Λ X').Nonempty) := by
  have h2 : ll Y X' → ombΛ ll Λ Y ⊆ ombΛ ll Λ X' := fun h Z hZ => ⟨hZ.1, H.ll_trans _ _ _ hZ.2 h⟩
  have h3 : ombΛ ll Λ Y ⊆ ombΛ ll Λ X' → ombΛInt ll Λ Y ⊆ ombΛ ll Λ X' :=
    fun h Z hZ => h ⟨hZ.1, hZ.2.1⟩
  have h4 : ombΛInt ll Λ Y ⊆ ombΛ ll Λ X' → (ombΛInt ll Λ Y ∩ ombΛ ll Λ X').Nonempty := by
    intro h
    obtain ⟨Z, hZ, hZY⟩ := H.mΛ2 Y
    exact ⟨Z, ⟨hZ, hZY⟩, h ⟨hZ, hZY⟩⟩
  have h5 : (ombΛInt ll Λ Y ∩ ombΛ ll Λ X').Nonempty → ll Y X' := by
    rintro ⟨Z, ⟨hZ, hZY⟩, -, hZX'⟩
    exact H.ll_of_intLlD hZ hZY hYX hX' hZX'
  exact ⟨⟨h2, fun h => h5 (h4 (h3 h))⟩, ⟨fun h => h3 (h2 h), fun h => h5 (h4 h)⟩,
    ⟨fun h => h4 (h3 (h2 h)), h5⟩⟩

/-- **Page 40, Corollaire** (7.52): for `Y ≪ X ≥ X'`, with `X̃^Y = {X'' ≤ X | Y ≪ X''}`,
(i) `Y ≪̊ X'`, (ii) `omb_Λ(Y)° ⊂ omb_Λ(X')°`, (iii) `omb_Λ(Y)° ∩ omb_Λ(X')° ≠ ∅`,
(iv) `X'` is minimal in `X̃^Y`, (v) `X'` is the least element of `X̃^Y` are equivalent. -/
@[montpellier "156-7, 40"]
theorem cor_40 (H : MLambdaOrd M ll compat Λ) {Y X X' : M} (hYX : ll Y X) (hX' : X' ≤ X) :
    (IntLlD ll Y X' ↔ ombΛInt ll Λ Y ⊆ ombΛInt ll Λ X') ∧
      (IntLlD ll Y X' ↔ (ombΛInt ll Λ Y ∩ ombΛInt ll Λ X').Nonempty) ∧
      (IntLlD ll Y X' ↔ (X' ≤ X ∧ ll Y X') ∧
        ∀ X'', X'' ≤ X → ll Y X'' → X'' ≤ X' → X'' = X') ∧
      (IntLlD ll Y X' ↔ IsLeast {X'' | X'' ≤ X ∧ ll Y X''} X') := by
  have h2 : IntLlD ll Y X' → ombΛInt ll Λ Y ⊆ ombΛInt ll Λ X' :=
    fun h Z hZ => ⟨hZ.1, H.intLlD_trans hZ.2 h⟩
  have h3 : ombΛInt ll Λ Y ⊆ ombΛInt ll Λ X' → (ombΛInt ll Λ Y ∩ ombΛInt ll Λ X').Nonempty := by
    intro h
    obtain ⟨Z, hZ, hZY⟩ := H.mΛ2 Y
    exact ⟨Z, ⟨hZ, hZY⟩, h ⟨hZ, hZY⟩⟩
  have h5 : (ombΛInt ll Λ Y ∩ ombΛInt ll Λ X').Nonempty →
      IsLeast {X'' | X'' ≤ X ∧ ll Y X''} X' := by
    rintro ⟨Z, ⟨hZ, hZY⟩, -, hZX'⟩
    refine ⟨⟨hX', H.ll_of_intLlD hZ hZY hYX hX' hZX'.1⟩, fun X'' hX'' => ?_⟩
    exact H.le_of_intLlD_of_compat hZ hZX' (H.ll_trans _ _ _ hZY.1 hX''.2)
      (H.compat_of_le_le hX' hX''.1)
  have h4 : IsLeast {X'' | X'' ≤ X ∧ ll Y X''} X' →
      (X' ≤ X ∧ ll Y X') ∧ ∀ X'', X'' ≤ X → ll Y X'' → X'' ≤ X' → X'' = X' :=
    fun h => ⟨h.1, fun X'' h1 h2 h3 => le_antisymm h3 (h.2 ⟨h1, h2⟩)⟩
  have h1 : ((X' ≤ X ∧ ll Y X') ∧ ∀ X'', X'' ≤ X → ll Y X'' → X'' ≤ X' → X'' = X') →
      IntLlD ll Y X' :=
    fun h => ⟨h.1.2, fun X'' hle hll => h.2 X'' (hle.trans hX') hll hle⟩
  exact ⟨⟨h2, fun h => h1 (h4 (h5 (h3 h)))⟩, ⟨fun h => h3 (h2 h), fun h => h1 (h4 (h5 h))⟩,
    ⟨fun h => h4 (h5 (h3 (h2 h))), h1⟩, ⟨fun h => h5 (h3 (h2 h)), fun h => h1 (h4 h)⟩⟩

end MLambdaOrd

/-! ### The atelier `Ex45`: the Question of page 18 has a negative answer in general -/

/-- Three figures: the empty one and two incompatible points. -/
inductive Ex45
  /-- The empty figure. -/
  | bot
  /-- The first point. -/
  | a
  /-- The second point. -/
  | b
  deriving DecidableEq, Fintype

namespace Ex45

/-- The order: `⊥` below everything, nothing else. -/
def le (p q : Ex45) : Prop := p = q ∨ p = bot

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ p q r : Ex45, le p q → le q r → le p r := by decide +kernel

theorem le_antisymm' : ∀ p q : Ex45, le p q → le q p → p = q := by decide +kernel

instance : PartialOrder Ex45 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (p q : Ex45) : Decidable (p ≤ q) := inferInstanceAs (Decidable (le p q))

theorem isMult_iff (p : Ex45) : IsMult p ↔ (p = a ∨ p = b) := by
  rw [Folder156_6.Atelier.isMult_iff_finset]
  revert p
  decide +kernel

instance : DecidablePred (IsMult : Ex45 → Prop) := fun p => decidable_of_iff _ (isMult_iff p).symm

/-- The atelier `Ex45`, with `≪ := ≤` (At 0 to At 7). -/
def atelier : Atelier Ex45 where
  ll := (· ≤ ·)
  ll_refl := le_refl
  ll_trans _ _ _ := le_trans
  ll_antisymm _ _ := le_antisymm
  at0 _ _ h := h
  at1 := ⟨⟨bot⟩, (Folder156_6.Atelier.forall_set_iff
    (P := fun S => BddAbove S → ∃ s, IsLUB S s)).2 (by
      simp only [Folder156_6.Atelier.bddAbove_iff', Folder156_6.Atelier.isLUB_iff',
        Finset.mem_coe]
      decide +kernel)⟩
  at2 := by
    simp only [Folder156_6.Atelier.isLUB_iff']
    decide +kernel
  at3 := by decide +kernel
  at4 := by decide +kernel
  at5 := by decide +kernel
  at6 := by
    simp only [Folder156_6.Atelier.isLeast_iff', Set.mem_ofPred_eq]
    decide +kernel
  at7 := by decide +kernel

instance : DecidableRel atelier.ll := inferInstanceAs (DecidableRel (· ≤ · : Ex45 → Ex45 → Prop))

instance (x : Ex45) : Decidable (atelier.IsLieu x) :=
  inferInstanceAs (Decidable (¬ IsBot x ∧ ∀ G, atelier.ll G x → IsBot G ∨ G = x))

/-- `Ex45` satisfies At L 1, At L 2, At L 3, At D and At supp, not At ens. -/
theorem axioms : atelier.AtL1 ∧ atelier.AtL2 ∧ atelier.AtL3 ∧ atelier.AtD ∧ atelier.AtSupp ∧
    ¬ atelier.AtEns := by
  have hL2 : atelier.AtL2 := by
    unfold Atelier.AtL2 Atelier.omb
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  have hL3 : atelier.AtL3 := by
    unfold Atelier.AtL3 Atelier.ombInt
    simp only [Set.mem_ofPred_eq]
    decide +kernel
  refine ⟨fun X hX => ?_, hL2, hL3, Atelier.atD_of_atL2_atL3 hL2 hL3, ?_, ?_⟩
  · have h : ∀ X, IsMult X → ∃ x, atelier.IsLieu x ∧ IntLl atelier.ll x X := by decide +kernel
    obtain ⟨x, hx⟩ := h X hX
    exact ⟨x, hx⟩
  · unfold Atelier.AtSupp
    decide +kernel
  · unfold Atelier.AtEns
    decide +kernel

/-- **Page 18, Question** (7.45): the answer is no in general. In `Ex45`, `bot ≪ a`,
`b ∥ bot`, `b` is not disjoint from `a` (they are not compatible), and nothing non-empty refines
both `a` and `b`. -/
theorem not_question_18 : ¬ atelier.Question18 := by
  unfold Atelier.Question18
  decide +kernel

end Ex45

/-! ### An infinite atelier: Cor. Main 1 of page 17 fails for infinite families

Points `x n`, `y n` (`n ∈ ℕ`), unordered; `y n` refines `x n`; all points are compatible except
`x n` and `y n`. The figures are the sets of points containing no pair `x n`, `y n` and only
finitely many `y n`. -/

/-- The points of `ExInf`. -/
inductive ExInfPt
  /-- The point `x n`. -/
  | x (n : ℕ)
  /-- The point `y n`, refining `x n`. -/
  | y (n : ℕ)
  deriving DecidableEq

namespace ExInf

open ExInfPt

/-- A set figure of `ExInf`: no pair `x n`, `y n`, and finitely many `y n`. -/
structure Good (s : Set ExInfPt) : Prop where
  /-- No pair `x n`, `y n`. -/
  noPair : ∀ n, ¬ (x n ∈ s ∧ y n ∈ s)
  /-- Finitely many `y n`. -/
  fin : {n | y n ∈ s}.Finite

theorem Good.mono {s t : Set ExInfPt} (ht : Good t) (hst : s ⊆ t) : Good s :=
  ⟨fun n h => ht.noPair n ⟨hst h.1, hst h.2⟩, ht.fin.subset fun _ hn => hst hn⟩

theorem good_singleton (p : ExInfPt) : Good {p} := by
  refine ⟨fun n ⟨h1, h2⟩ => ?_, Set.Subsingleton.finite fun a ha b hb => ?_⟩
  · rw [Set.mem_singleton_iff] at h1 h2
    exact ExInfPt.noConfusion (h1.trans h2.symm)
  · have e : y a = y b := (Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm
    exact ExInfPt.y.inj e

end ExInf

/-- The figures of `ExInf`, ordered by inclusion. -/
def ExInf : Type := {s : Set ExInfPt // ExInf.Good s}

namespace ExInf

open ExInfPt

instance : PartialOrder ExInf := inferInstanceAs (PartialOrder {s : Set ExInfPt // Good s})

theorem le_def {F G : ExInf} : F ≤ G ↔ F.val ⊆ G.val := Iff.rfl

theorem ext {F G : ExInf} (h : F.val = G.val) : F = G := Subtype.ext h

/-- The figure `{p}`. -/
def sing (p : ExInfPt) : ExInf := ⟨{p}, good_singleton p⟩

theorem sing_le {p : ExInfPt} {F : ExInf} : sing p ≤ F ↔ p ∈ F.val := Set.singleton_subset_iff

/-- A majorised family has the union as supremum. -/
theorem exists_isLUB {S : Set ExInf} (hS : BddAbove S) :
    ∃ u : ExInf, u.val = (⋃ G ∈ S, G.val) ∧ IsLUB S u := by
  obtain ⟨t, ht⟩ := hS
  refine ⟨⟨⋃ G ∈ S, G.val, t.property.mono (Set.iUnion₂_subset fun G hG => le_def.1 (ht hG))⟩, rfl,
    fun G hG => le_def.2 ?_,
    fun v hv => le_def.2 (Set.iUnion₂_subset fun G hG => le_def.1 (hv hG))⟩
  exact Set.subset_biUnion_of_mem (u := fun G : ExInf => G.val) hG

theorem val_of_isLUB {S : Set ExInf} {s : ExInf} (h : IsLUB S s) : s.val = ⋃ G ∈ S, G.val := by
  obtain ⟨u, hu, hlub⟩ := exists_isLUB ⟨s, h.1⟩
  rw [h.unique hlub, hu]

theorem isMult_iff {F : ExInf} : IsMult F ↔ ∃ p, F.val = {p} := by
  constructor
  · intro hF
    have hlub : IsLUB (sing '' F.val) F :=
      ⟨by rintro _ ⟨p, hp, rfl⟩; exact sing_le.2 hp,
        fun v hv p hp => sing_le.1 (hv ⟨p, hp, rfl⟩)⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hFp⟩ := hF _ F hlub le_rfl
    exact ⟨p, Set.Subset.antisymm (le_def.1 hFp) (Set.singleton_subset_iff.2 hp)⟩
  · rintro ⟨p, hp⟩ S s hs hFs
    have hmem : p ∈ s.val := le_def.1 hFs (hp ▸ Set.mem_singleton p)
    rw [val_of_isLUB hs, Set.mem_iUnion₂] at hmem
    obtain ⟨G, hG, hpG⟩ := hmem
    exact ⟨G, hG, le_def.2 (hp ▸ Set.singleton_subset_iff.2 hpG)⟩

theorem isMult_sing (p : ExInfPt) : IsMult (sing p) := isMult_iff.2 ⟨p, rfl⟩

theorem compat_iff {F G : ExInf} : Compat F G ↔ Good (F.val ∪ G.val) := by
  constructor
  · intro h
    obtain ⟨H, hF, hG⟩ := le_of_compat h
    exact H.property.mono (Set.union_subset hF hG)
  · intro h
    exact compat_of_le (H := ⟨_, h⟩) Set.subset_union_left Set.subset_union_right

theorem compat_symm {F G : ExInf} (h : Compat F G) : Compat G F := by
  obtain ⟨H, hF, hG⟩ := le_of_compat h
  exact compat_of_le hG hF

theorem not_compat_x_y {F G : ExInf} {n : ℕ} (hF : x n ∈ F.val) (hG : y n ∈ G.val) :
    ¬ Compat F G := fun h => (compat_iff.1 h).noPair n ⟨Or.inl hF, Or.inr hG⟩

/-- The refinement of points: `p = q`, or `p = y n` and `q = x n`. -/
def r (p q : ExInfPt) : Prop := p = q ∨ ∃ n, p = y n ∧ q = x n

theorem r_trans {p q s : ExInfPt} (h₁ : r p q) (h₂ : r q s) : r p s := by
  rcases h₁ with rfl | ⟨n, rfl, rfl⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨m, h, -⟩
    · exact Or.inr ⟨n, rfl, rfl⟩
    · exact ExInfPt.noConfusion h

theorem eq_of_r_x {n : ℕ} {q : ExInfPt} (h : r (x n) q) : q = x n := by
  rcases h with h | ⟨m, h, -⟩
  · exact h.symm
  · exact ExInfPt.noConfusion h

/-- `F ≪ G`: every point of `F` refines a point of `G`. -/
def ll (F G : ExInf) : Prop := ∀ p ∈ F.val, ∃ q ∈ G.val, r p q

theorem ll_antisymm' (F G : ExInf) (h₁ : ll F G) (h₂ : ll G F) : F = G := by
  have key : ∀ F G : ExInf, ll F G → ll G F → F.val ⊆ G.val := by
    intro F G h₁ h₂ p hp
    obtain ⟨q, hq, hpq⟩ := h₁ p hp
    rcases hpq with rfl | ⟨n, rfl, rfl⟩
    · exact hq
    · obtain ⟨p', hp', hqp'⟩ := h₂ _ hq
      exact absurd ⟨eq_of_r_x hqp' ▸ hp', hp⟩ (F.property.noPair n)
  exact ext (Set.Subset.antisymm (key F G h₁ h₂) (key G F h₂ h₁))

theorem r_unique {F : ExInf} {p q q' : ExInfPt} (h : r p q) (h' : r p q') (hq : q ∈ F.val)
    (hq' : q' ∈ F.val) : q = q' := by
  rcases h with h | ⟨n, hp, hq0⟩ <;> rcases h' with h' | ⟨m, hp', hq0'⟩
  · exact h.symm.trans h'
  · rw [hq0'] at hq'
    rw [← h, hp'] at hq
    exact absurd ⟨hq', hq⟩ (F.property.noPair m)
  · rw [hq0] at hq
    rw [← h', hp] at hq'
    exact absurd ⟨hq, hq'⟩ (F.property.noPair n)
  · rw [hq0, hq0', ExInfPt.y.inj (hp.symm.trans hp')]

theorem mem_depl_iff {X F : ExInf} : X ∈ depl F ↔ ∃ p ∈ F.val, X.val = {p} := by
  rw [mem_depl, isMult_iff]
  constructor
  · rintro ⟨⟨p, hp⟩, hXF⟩
    exact ⟨p, le_def.1 hXF (hp ▸ Set.mem_singleton p), hp⟩
  · rintro ⟨p, hp, hXp⟩
    exact ⟨⟨p, hXp⟩, le_def.2 (hXp ▸ Set.singleton_subset_iff.2 hp)⟩

theorem sing_mem_depl {p : ExInfPt} {F : ExInf} (hp : p ∈ F.val) : sing p ∈ depl F :=
  mem_depl_iff.2 ⟨p, hp, rfl⟩

/-- The infinite atelier `ExInf` (At 0 to At 7). -/
def atelier : Atelier ExInf where
  ll := ll
  ll_refl F p hp := ⟨p, hp, Or.inl rfl⟩
  ll_trans F G H h₁ h₂ p hp := by
    obtain ⟨q, hq, hpq⟩ := h₁ p hp
    obtain ⟨s, hs, hqs⟩ := h₂ q hq
    exact ⟨s, hs, r_trans hpq hqs⟩
  ll_antisymm := ll_antisymm'
  at0 F G h p hp := ⟨p, le_def.1 h hp, Or.inl rfl⟩
  at1 := ⟨⟨⟨∅, (good_singleton (x 0)).mono (Set.empty_subset _)⟩⟩,
    fun _ hS => (exists_isLUB hS).imp fun _ h => h.2⟩
  at2 F := ⟨fun _ hX => (mem_depl.1 hX).2,
    fun v hv => le_def.2 fun p hp => sing_le.1 (hv (sing_mem_depl hp))⟩
  at3 F G h := by
    refine compat_iff.2 ⟨fun n ⟨h1, h2⟩ => ?_, F.property.fin.union G.property.fin⟩
    have hc : ∀ p ∈ F.val ∪ G.val, ∀ q ∈ F.val ∪ G.val, (p ∈ F.val ∧ q ∈ G.val) →
        Compat (sing p) (sing q) := fun p _ q _ ⟨hp, hq⟩ =>
      h _ (sing_mem_depl hp) _ (sing_mem_depl hq)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact F.property.noPair n ⟨h1, h2⟩
    · exact not_compat_x_y (F := sing (x n)) (G := sing (y n)) (Set.mem_singleton _)
        (Set.mem_singleton _) (hc _ (Or.inl h1) _ (Or.inr h2) ⟨h1, h2⟩)
    · exact not_compat_x_y (F := sing (x n)) (G := sing (y n)) (Set.mem_singleton _)
        (Set.mem_singleton _) (compat_symm (hc _ (Or.inl h2) _ (Or.inr h1) ⟨h2, h1⟩))
    · exact G.property.noPair n ⟨h1, h2⟩
  at4 F G := by
    constructor
    · intro h X hX
      obtain ⟨p, hp, hXp⟩ := mem_depl_iff.1 hX
      obtain ⟨q, hq, hpq⟩ := h p hp
      refine ⟨sing q, sing_mem_depl hq, fun p' hp' => ⟨q, Set.mem_singleton q, ?_⟩⟩
      rw [hXp, Set.mem_singleton_iff] at hp'
      exact hp' ▸ hpq
    · intro h p hp
      obtain ⟨Y, hY, hpY⟩ := h (sing p) (sing_mem_depl hp)
      obtain ⟨q, hq, hYq⟩ := mem_depl_iff.1 hY
      obtain ⟨q', hq', hpq'⟩ := hpY p (Set.mem_singleton p)
      rw [hYq, Set.mem_singleton_iff] at hq'
      exact ⟨q, hq, hq' ▸ hpq'⟩
  at5 X Y hX hY hc h := by
    obtain ⟨p, hp⟩ := isMult_iff.1 hX
    obtain ⟨q, hq⟩ := isMult_iff.1 hY
    obtain ⟨q', hq', hpq'⟩ := h p (hp ▸ Set.mem_singleton p)
    rw [hq, Set.mem_singleton_iff] at hq'
    subst hq'
    rcases hpq' with rfl | ⟨n, rfl, rfl⟩
    · exact le_def.2 (hp.trans hq.symm).le
    · exact absurd (compat_symm hc) (not_compat_x_y (hq ▸ Set.mem_singleton _)
        (hp ▸ Set.mem_singleton _))
  at6 X F hX h := by
    obtain ⟨p, hp⟩ := isMult_iff.1 hX
    obtain ⟨q, hq, hpq⟩ := h p (hp ▸ Set.mem_singleton p)
    refine ⟨sing q, ⟨sing_mem_depl hq, fun p' hp' => ⟨q, Set.mem_singleton q, ?_⟩⟩,
      fun Y ⟨hY, hXY⟩ => ?_⟩
    · rw [hp, Set.mem_singleton_iff] at hp'
      exact hp' ▸ hpq
    · obtain ⟨q', hq'F, hYq'⟩ := mem_depl_iff.1 hY
      obtain ⟨q'', hq'', hpq''⟩ := hXY p (hp ▸ Set.mem_singleton p)
      rw [hYq', Set.mem_singleton_iff] at hq''
      refine sing_le.2 ?_
      rw [hYq', Set.mem_singleton_iff]
      exact r_unique hpq (hq'' ▸ hpq'') hq hq'F
  at7 X Y Z _ _ hZ h₁ h₂ := by
    refine ⟨fun p hp => ?_, fun Y' hY' _ hY'Z => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := h₁.1 p hp
      obtain ⟨s, hs, hqs⟩ := h₂.1 q hq
      exact ⟨s, hs, r_trans hpq hqs⟩
    · obtain ⟨c, hc⟩ := isMult_iff.1 hZ
      obtain ⟨c', hc'⟩ := isMult_iff.1 hY'
      have hsub := le_def.1 hY'Z
      rw [hc, hc', Set.singleton_subset_iff, Set.mem_singleton_iff] at hsub
      exact ext (hc'.trans (hsub ▸ hc.symm))

/-- In `ExInf`, a restriction is determined by its strates. -/
theorem eq_of_depl_eq {F G : ExInf} (h : depl F = depl G) : F = G :=
  (atelier.at2 F).unique (h ▸ atelier.at2 G)

/-- At C holds in `ExInf`: the only incompatible refinements are `x n`, `y n`, and then
`X = Y = x n` and the restrictions to `L ≥ x n` are `x n`, `y n` again. -/
theorem atC_aux {X Y X' Y' L R S : ExInf} {n : ℕ} (hX' : X'.val = {x n})
    (hY' : Y'.val = {y n}) (hX : IsMult X) (hY : IsMult Y) (h₁ : atelier.ll X' X)
    (h₂ : atelier.ll Y' Y) (hc : Compat X Y) (hL : IsGLB {X, Y} L)
    (hR : atelier.IsRestr X' L R) (hS : atelier.IsRestr Y' L S) : ¬ Compat R S := by
  obtain ⟨p, hp⟩ := isMult_iff.1 hX
  obtain ⟨q, hq⟩ := isMult_iff.1 hY
  obtain ⟨p', hp', hxp'⟩ := h₁ (x n) (hX' ▸ Set.mem_singleton _)
  rw [eq_of_r_x hxp'] at hp'
  obtain ⟨q', hq', hyq'⟩ := h₂ (y n) (hY' ▸ Set.mem_singleton _)
  have hq'x : q' = x n := by
    rcases hyq' with rfl | ⟨m, h, rfl⟩
    · exact absurd hc (not_compat_x_y hp' hq')
    · rw [ExInfPt.y.inj h]
  rw [hq'x] at hq'
  have hxL : x n ∈ L.val := sing_le.1 (hL.2 fun _ h => by
    rcases h with rfl | h
    · exact sing_le.2 hp'
    · exact (Set.mem_singleton_iff.1 h) ▸ sing_le.2 hq')
  have hxR : sing (x n) ∈ depl R := by
    rw [hR.2]
    exact ⟨sing_mem_depl (hX' ▸ Set.mem_singleton _),
      fun p hp => ⟨x n, hxL, Or.inl (Set.mem_singleton_iff.1 hp)⟩⟩
  have hyS : sing (y n) ∈ depl S := by
    rw [hS.2]
    exact ⟨sing_mem_depl (hY' ▸ Set.mem_singleton _),
      fun p hp => ⟨x n, hxL, Or.inr ⟨n, Set.mem_singleton_iff.1 hp, rfl⟩⟩⟩
  exact not_compat_x_y (sing_le.1 (mem_depl.1 hxR).2) (sing_le.1 (mem_depl.1 hyS).2)

theorem atC : atelier.AtC := by
  intro X Y X' Y' L R S hX hY hX' hY' h₁ h₂ hc hL hR hS hRS
  obtain ⟨a, ha⟩ := isMult_iff.1 hX'
  obtain ⟨b, hb⟩ := isMult_iff.1 hY'
  by_contra hn
  have hbad : ¬ Good ({a} ∪ {b}) := fun h => hn (compat_iff.2 (ha ▸ hb ▸ h))
  have hfin : {k | y k ∈ ({a} ∪ {b} : Set ExInfPt)}.Finite :=
    ((good_singleton a).fin.union (good_singleton b).fin).subset fun k hk => hk
  obtain ⟨k, hk1, hk2⟩ :
      ∃ k, x k ∈ ({a} ∪ {b} : Set ExInfPt) ∧ y k ∈ ({a} ∪ {b} : Set ExInfPt) := by
    by_contra h
    push Not at h
    exact hbad ⟨fun k hk => h k hk.1 hk.2, hfin⟩
  simp only [Set.mem_union, Set.mem_singleton_iff] at hk1 hk2
  rcases hk1 with rfl | rfl <;> rcases hk2 with h2 | h2
  · exact ExInfPt.noConfusion h2
  · exact atC_aux ha (h2 ▸ hb) hX hY h₁ h₂ hc hL hR hS hRS
  · exact atC_aux hb (h2 ▸ ha) hY hX h₂ h₁ (compat_symm hc) (Set.pair_comm X Y ▸ hL) hS hR
      (compat_symm hRS)
  · exact ExInfPt.noConfusion h2

/-- The figure `F₀ = {x n | n ∈ ℕ}`. -/
def F₀ : ExInf := ⟨Set.range x, fun n h => by
    obtain ⟨m, hm⟩ := h.2
    exact ExInfPt.noConfusion hm, Set.finite_empty.subset fun n hn => by
    obtain ⟨m, hm⟩ := hn
    exact ExInfPt.noConfusion hm⟩

/-- The family of its strates `{x n}`. -/
def S₀ : Set ExInf := Set.range fun n => sing (x n)

open Classical in
/-- The refinements: `{y n}` on `{x n}`. -/
noncomputable def R₀ (G : ExInf) : ExInf :=
  if h : ∃ n, G.val = {x n} then sing (y h.choose) else G

theorem R₀_sing (n : ℕ) : R₀ (sing (x n)) = sing (y n) := by
  have h : ∃ m, (sing (x n)).val = {x m} := ⟨n, rfl⟩
  rw [R₀, dite_eq_left_of_eq_true (eq_true h)]
  have e : x n = x h.choose := Set.singleton_eq_singleton_iff.1 h.choose_spec
  rw [← ExInfPt.x.inj e]

end ExInf

namespace Atelier

open ExInf ExInfPt

/-- **Page 17, Cor. Main 1** (7.42), **fails for infinite families**, under At C: in the infinite
atelier `ExInf`, `F₀ = {x n | n ∈ ℕ}` is the supremum of its strates `{x n}`, the refinements
`{y n} ≪ {x n}` form a compatible system (they induce the empty figure on the empty
intersections), and no refinement of `F₀` induces them all: it would contain every `y n`, and a
figure contains only finitely many. At C makes the `y n` pairwise compatible
(`compat_strates_of_atC`), but they have no upper bound. For a finite family the gluing holds
(`corMain1_17`). -/
@[montpellier "156-7, 17"]
theorem not_corMain1_17_infinite :
    ExInf.atelier.AtC ∧ IsLUB S₀ F₀ ∧ (∀ G ∈ S₀, ExInf.atelier.ll (R₀ G) G) ∧
      (∀ G₁ ∈ S₀, ∀ G₂ ∈ S₀, ∀ K K₁ K₂, IsGLB {G₁, G₂} K →
        ExInf.atelier.IsRestr (R₀ G₁) K K₁ → ExInf.atelier.IsRestr (R₀ G₂) K K₂ → K₁ = K₂) ∧
      ¬ ∃ F', ExInf.atelier.ll F' F₀ ∧ ∀ G ∈ S₀, ExInf.atelier.IsRestr F' G (R₀ G) := by
  refine ⟨ExInf.atC, ⟨?_, fun v hv => le_def.2 ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact sing_le.2 (Set.mem_range_self n)
  · rintro _ ⟨n, rfl⟩
    exact sing_le.1 (hv ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    rw [R₀_sing]
    intro p hp
    exact ⟨x n, Set.mem_singleton _, Or.inr ⟨n, Set.mem_singleton_iff.1 hp, rfl⟩⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ K K₁ K₂ hK h₁ h₂
    rw [R₀_sing] at h₁ h₂
    refine eq_of_depl_eq ?_
    rw [h₁.2, h₂.2]
    by_cases e : i = j
    · rw [e]
    · have hK0 : ∀ p, p ∉ K.val := fun p hp => by
        have h1 := le_def.1 (hK.1 (Set.mem_insert _ _)) hp
        have h2 := le_def.1 (hK.1 (Set.mem_insert_of_mem _ rfl)) hp
        exact e (ExInfPt.x.inj ((Set.mem_singleton_iff.1 h1).symm.trans
          (Set.mem_singleton_iff.1 h2)))
      have hZ : ∀ Z : ExInf, IsMult Z → ¬ ExInf.atelier.ll Z K := fun Z hZ hZK => by
        obtain ⟨p, hp⟩ := isMult_iff.1 hZ
        obtain ⟨q, hq, -⟩ := hZK p (hp ▸ Set.mem_singleton p)
        exact hK0 q hq
      ext Z
      exact ⟨fun h => absurd h.2 (hZ Z (mem_depl.1 h.1).1),
        fun h => absurd h.2 (hZ Z (mem_depl.1 h.1).1)⟩
  · rintro ⟨F', -, hF'⟩
    have hy : ∀ n, y n ∈ F'.val := fun n => by
      have h := (hF' _ ⟨n, rfl⟩).1
      rw [R₀_sing] at h
      exact sing_le.1 h
    exact Set.infinite_univ (F'.property.fin.subset fun n _ => hy n)

theorem mem_depl_F₀ {X : ExInf} : X ∈ depl F₀ ↔ X ∈ S₀ := by
  constructor
  · intro hX
    obtain ⟨p, ⟨n, rfl⟩, hXp⟩ := mem_depl_iff.1 hX
    exact ⟨n, ExInf.ext hXp.symm⟩
  · rintro ⟨n, rfl⟩
    exact sing_mem_depl (Set.mem_range_self n)

/-- **Page 17, Cor. Main 1** (7.42), in the version that glues on the strates (the form of At 11
of 156-6), **fails for infinite figures** under At C: in `ExInf` the strates of `F₀` are the
`{x n}`, no two comparable, so the compatibility condition is empty, and no refinement of `F₀`
induces all the `{y n} ≪ {x n}`. -/
@[montpellier "156-7, 17"]
theorem not_corMain1_17_strates :
    ExInf.atelier.AtC ∧ (∀ X ∈ depl F₀, ExInf.atelier.ll (R₀ X) X) ∧
      (∀ X ∈ depl F₀, ∀ Y ∈ depl F₀, Y < X → ExInf.atelier.IsRestr (R₀ X) Y (R₀ Y)) ∧
      ¬ ∃ F', ExInf.atelier.ll F' F₀ ∧ ∀ X ∈ depl F₀, ExInf.atelier.IsRestr F' X (R₀ X) := by
  obtain ⟨hC, -, hR, -, hn⟩ := not_corMain1_17_infinite
  refine ⟨hC, fun X hX => hR X (mem_depl_F₀.1 hX), fun X hX Y hY hYX => ?_,
    fun ⟨F', hF', h⟩ => hn ⟨F', hF', fun G hG => h G (mem_depl_F₀.2 hG)⟩⟩
  obtain ⟨n, rfl⟩ := mem_depl_F₀.1 hX
  obtain ⟨m, rfl⟩ := mem_depl_F₀.1 hY
  have e : x m = x n := Set.mem_singleton_iff.1 (le_def.1 hYX.le (Set.mem_singleton _))
  rw [ExInfPt.x.inj e] at hYX
  exact absurd hYX (lt_irrefl _)

/-- **Page 17, Cor. Main 1** (7.42): under At C, the gluing of a compatible system of refinements
on an infinite family of sub-figures need not exist (`not_corMain1_17_infinite`). -/
theorem corMain1_17_infinite_false :
    ¬ ∀ (𝔉 : Type) [PartialOrder 𝔉] (A : Atelier 𝔉), A.AtC → ∀ (F : 𝔉) (S : Set 𝔉)
      (R : 𝔉 → 𝔉), IsLUB S F → (∀ G ∈ S, A.ll (R G) G) →
      (∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
        A.IsRestr (R G₂) K K₂ → K₁ = K₂) →
      ∃ F', A.ll F' F ∧ ∀ G ∈ S, A.IsRestr F' G (R G) := fun h => by
  obtain ⟨hC, hS, hR, hc, hn⟩ := not_corMain1_17_infinite
  exact hn (h ExInf ExInf.atelier hC F₀ S₀ R₀ hS hR hc)

end Atelier

end Grothendieck.Folder156_7
