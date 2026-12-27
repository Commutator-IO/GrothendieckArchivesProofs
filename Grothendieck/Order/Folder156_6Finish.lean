/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_6Answers
import Grothendieck.Attr

/-!
# Folder 156-6: Corollaire 2 of p. 27, the gluings of pp. 69–70 and p. 86, (iv) of p. 84

The last open rows of chapter VI (`docs/registers/geometrie-des-formes/chapter-6-ateliers.md`), on
the ateliers of the second mouture (`Grothendieck.Folder156_6.Atelier`).

## Main results

* 6.26, p. 27, « Corollaire 2 de la prop. »: `F ≪ G` iff `Omb F ⊂ Omb G` and the equivalence
  relation of `φ_F` on `Omb F` is finer than the one induced by `φ_G` (`Atelier.cor2_27`, and
  `Atelier.cor2_27_multomb` for `Multomb F ≪ Multomb G`). True under At 1 to At 7. The page
  derives it from the proof of the Proposition of pp. 24–27 (« On n'a pas utilisé le fait que `f`
  soit croissante »); in fact the inclusion `Omb F ⊂ Omb G` alone suffices
  (`Atelier.ll_iff_Omb_subset`), since every strate of `F` is in `Omb F`, and At 4 applies. The
  margin doubts the statement; the second transcription (Book V, scan 028) reads the margin as
  doubting it « en passant aux petites multifigures », i.e. with `omb` in place of `Omb`. That
  version is false: in the atelier `Ex3` of `Folder156_6Answers.lean` (At 1 to At 13),
  `omb cell ⊂ omb pt`, the relation condition holds, and `cell ≪ pt` fails
  (`Ex3.cor2_27_petite_false`).
* 6.30, p. 69, Corollaire 2: for `F = Sup Fᵢ`, a compatible system of refinements `F'ᵢ ≪ Fᵢ`
  (`F'ᵢ`, `F'ⱼ` induce the same refinement of `Fᵢ ∩ Fⱼ`, as in Cor. 3 of p. 66) is induced by
  a unique refinement `F'` of `F` (`Atelier.cor2_69`), under At 11, for any family. His route
  (pp. 68–69): restrict to the strates `X` of `F` (each lies in some `Fᵢ`), glue by At 11, and
  compare `F'|Fᵢ` with `F'ᵢ` strate by strate through the least strate `φ_F Z`; uniqueness by
  Cor. 3 (iii) of p. 66 (`F' = Sup F'|Fᵢ`).
* 6.31 (ii), p. 70, Cor. 3: for `F ∥ G` and `H = F ⊔ G`, `(F', G') ↦ F' ⊔ G'` and
  `H' ↦ (H'|F, H'|G)` are inverse bijections between `Raff F × Raff G` and `Raff H`, under
  At 11 (`Atelier.cor3_70_sup`, `Atelier.cor3_70_restr`, `Atelier.raffEquiv`). The supremum
  exists by (i) (`Atelier.disj_of_ll`); a strate of `G'` refining `F` would refine both `F` and
  `G`, hence be empty.
* 6.39, p. 86, « Corollaire 2. Recollement des subdivisions. »: the page writes only this title,
  then posits At 14. Read as the gluing of subdivisions that the title names (the reading of
  Cor. 2 of p. 69 for `≼`): if the `F'ᵢ ≼ Fᵢ` are compatible, the glued `F'` is a subdivision
  of `F` (`Atelier.cor2_86`), under At 9 to At 11 and At 13, by 6.30 and the Corollaire of
  pp. 85–86 (`Atelier.subdiv_iff_restr`). The axiom At 14 itself (a subdivision of `G ≤ F`
  extends to one of `F`) is posited by the page and is not derived here.
* 6.21 (iv), p. 84, struck: « pour tout `F̄'` avec `F' ≪ F̄' ≪ F` on a `F' = F̄'` ». It says
  `F' = F` (`Atelier.cor83_iv_iff`, `F̄' = F`), so the page's question « Mais impliquent-elles
  (iv) ? » (do (i) to (iii) imply it) has the answer no: in `Ex3` (At 1 to At 13) the lieu `pt`
  is a subdivision of `cell` and differs from it (`Ex3.cor83_not_iv`,
  `Atelier.cor83_iv_not_of_iii`).

## Where the two transcriptions differ

Page 27: the margin is read only in part by ours (« Ce ne sera … vrai, il faut … `R_F` …
petites »); the second transcription (Book V, scan 028) reads it as a doubt about the passage
to the small multifigures, which is the version refuted here. Page 69: Book V reads « (définir
ce terme) » where ours has « (définition en termes …) »; neither defines « système compatible »,
which is taken from Cor. 3 (ii) of p. 66. Page 86: both read the title « Recollement des
subdivisions » with no statement before At 14.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 24–27, 66–70, 84–86 (reading
  `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

section Page27

variable (A) in
/-- `φ_F Z = φ_F Z'`: `Z` and `Z'` have the same least strate in `F` (At 5). -/
def SameStrate (F Z Z' : 𝔉) : Prop :=
  ∃ Y, IsLeast {Y | Y ∈ depl F ∧ A.ll Z Y} Y ∧ IsLeast {Y | Y ∈ depl F ∧ A.ll Z' Y} Y

/-- `F ≪ G` iff `Omb F ⊂ Omb G` (At 4). -/
theorem ll_iff_Omb_subset {F G : 𝔉} : A.ll F G ↔ A.Omb F ⊆ A.Omb G := by
  constructor
  · intro h Z hZ
    exact A.mem_Omb.2 ⟨(A.mem_Omb.1 hZ).1, A.ll_trans _ _ _ (A.mem_Omb.1 hZ).2 h⟩
  · intro h
    refine (A.at4 G F).2 fun X hX => ?_
    have hXG := h (A.mem_Omb.2 ⟨(mem_depl.1 hX).1, A.ll_of_le _ _ (mem_depl.1 hX).2⟩)
    exact (A.at4 G X).1 (A.mem_Omb.1 hXG).2 X (mem_depl_self (mem_depl.1 hX).1)

/-- Least strates compose (At 7): `φ_G (φ_F Z) = φ_G Z`. -/
theorem isLeast_comp {F G Z Y W : 𝔉} (hZ : IsMult Z)
    (hY : IsLeast {Y | Y ∈ depl F ∧ A.ll Z Y} Y) (hW : IsLeast {W | W ∈ depl G ∧ A.ll Y W} W) :
    IsLeast {W | W ∈ depl G ∧ A.ll Z W} W :=
  A.isLeast_of_intLl hZ hW.1.1 (A.at7 Z Y W hZ (mem_depl.1 hY.1.1).1 (mem_depl.1 hW.1.1).1
    (intLl_of_isLeast hY) (intLl_of_isLeast hW))

/-- **Page 27, Corollaire 2 de la prop.** (6.26): `F ≪ G` iff `Omb F ⊂ Omb G` and the
equivalence relation of `φ_F` on `Omb F` is finer than the one induced by `φ_G`. -/
@[montpellier "156-6, 27"]
theorem cor2_27 {F G : 𝔉} : A.ll F G ↔ A.Omb F ⊆ A.Omb G ∧
    ∀ Z ∈ A.Omb F, ∀ Z' ∈ A.Omb F, A.SameStrate F Z Z' → A.SameStrate G Z Z' := by
  refine ⟨fun h => ⟨ll_iff_Omb_subset.1 h, fun Z hZ Z' hZ' ⟨Y, hY, hY'⟩ => ?_⟩,
    fun h => ll_iff_Omb_subset.2 h.1⟩
  obtain ⟨W, hW⟩ := A.at5 Y G (mem_depl.1 hY.1.1).1 (A.ll_of_le_of_ll (mem_depl.1 hY.1.1).2 h)
  exact ⟨W, isLeast_comp (A.mem_Omb.1 hZ).1 hY hW, isLeast_comp (A.mem_Omb.1 hZ').1 hY' hW⟩

/-- **Page 27, Corollaire 2 de la prop.** (6.26), as written with the multiombres:
`Multomb F ≪ Multomb G` iff the same two conditions. -/
@[montpellier "156-6, 27"]
theorem cor2_27_multomb {F G : 𝔉} : A.MultombLl F G ↔ A.Omb F ⊆ A.Omb G ∧
    ∀ Z ∈ A.Omb F, ∀ Z' ∈ A.Omb F, A.SameStrate F Z Z' → A.SameStrate G Z Z' :=
  ll_iff_multombLl.symm.trans cor2_27

end Page27

section Page69

/-- Two members of a compatible system induce the same refinement of a common sub-figure. -/
theorem restr_eq_of_compat {S : Set 𝔉} {R : 𝔉 → 𝔉} (hR : ∀ G ∈ S, A.ll (R G) G)
    (hc : ∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂)
    {G₁ G₂ X P₁ P₂ : 𝔉} (h₁ : G₁ ∈ S) (h₂ : G₂ ∈ S) (hX₁ : X ≤ G₁) (hX₂ : X ≤ G₂)
    (hP₁ : A.IsRestr (R G₁) X P₁) (hP₂ : A.IsRestr (R G₂) X P₂) : P₁ = P₂ := by
  obtain ⟨K, hK⟩ := A.exists_isGLB G₁ G₂
  have hXK : X ≤ K := hK.2 fun _ h => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact hX₁
    · exact hX₂
  obtain ⟨K₁, hK₁, -⟩ := prop64 (hR G₁ h₁) (hK.1 (by simp))
  obtain ⟨K₂, hK₂, -⟩ := prop64 (hR G₂ h₂) (hK.1 (by simp))
  have e := hc G₁ h₁ G₂ h₂ K K₁ K₂ hK hK₁ hK₂
  subst e
  exact (hK₁.trans hP₁ hXK).eq (hK₂.trans hP₂ hXK)

/-- **Page 69, Corollaire 2** (6.30): for `F = Sup Fᵢ` (`Fᵢ ∈ S`), a compatible system of
refinements `F'ᵢ ≪ Fᵢ` (`F'ᵢ`, `F'ⱼ` induce the same refinement of `Fᵢ ∩ Fⱼ`) comes from a
refinement `F'` of `F`, necessarily unique (At 11). -/
@[montpellier "156-6, 69–70"]
theorem cor2_69 (h11 : A.At11) {F : 𝔉} {S : Set 𝔉} (hS : IsLUB S F) {R : 𝔉 → 𝔉}
    (hR : ∀ G ∈ S, A.ll (R G) G)
    (hc : ∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂) :
    ∃ F', A.ll F' F ∧ (∀ G ∈ S, A.IsRestr F' G (R G)) ∧
      ∀ F'', A.ll F'' F → (∀ G ∈ S, A.IsRestr F'' G (R G)) → F'' = F' := by
  classical
  -- each strate of `F` lies in some `Fᵢ`
  have hg : ∀ X, ∃ G, X ∈ depl F → G ∈ S ∧ X ≤ G := by
    intro X
    by_cases hX : X ∈ depl F
    · obtain ⟨G, hG, hXG⟩ := (mem_depl.1 hX).1 S F hS (mem_depl.1 hX).2
      exact ⟨G, fun _ => ⟨hG, hXG⟩⟩
    · exact ⟨X, fun h => absurd h hX⟩
  choose g hg using hg
  -- the restriction of `R G` to any `X ≤ G`
  have ht : ∀ X, ∃ T, X ∈ depl F → A.IsRestr (R (g X)) X T := by
    intro X
    by_cases hX : X ∈ depl F
    · obtain ⟨T, hT, -⟩ := prop64 (hR _ (hg X hX).1) (hg X hX).2
      exact ⟨T, fun _ => hT⟩
    · exact ⟨X, fun h => absurd h hX⟩
  choose T hT using ht
  have hTeq : ∀ X ∈ depl F, ∀ G ∈ S, X ≤ G → ∀ P, A.IsRestr (R G) X P → T X = P :=
    fun X hX G hG hXG P hP => restr_eq_of_compat hR hc (hg X hX).1 hG (hg X hX).2 hXG (hT X hX) hP
  obtain ⟨F', hF', hF'T⟩ := h11 F T (fun X hX => (hT X hX).ll) fun X hX Y hY hYX => by
    obtain ⟨P, hP, -⟩ := prop64 (hR _ (hg X hX).1) (hYX.le.trans (hg X hX).2)
    have e : T Y = P := hTeq Y hY (g X) (hg X hX).1 (hYX.le.trans (hg X hX).2) P hP
    rw [e]
    exact (hT X hX).trans hP hYX.le
  have hres : ∀ G ∈ S, A.IsRestr F' G (R G) := by
    intro G hG
    have hGF : G ≤ F := hS.1 hG
    refine ⟨A.le_iff_depl_subset.2 fun Z hZ => ?_, ?_⟩
    · obtain ⟨Y, hY⟩ := A.at5 Z F (mem_depl.1 hZ).1
        (A.ll_of_ll_of_le (A.ll_of_le_of_ll (mem_depl.1 hZ).2 (hR G hG)) hGF)
      have hYG : Y ≤ G := (ll_iff_least_le (mem_depl.1 hZ).1 hY hGF).1
        (A.ll_of_le_of_ll (mem_depl.1 hZ).2 (hR G hG))
      obtain ⟨P, hP, -⟩ := prop64 (hR G hG) hYG
      have hZP : Z ∈ depl P := by
        rw [hP.2]
        exact ⟨hZ, hY.1.2⟩
      rw [← hTeq Y hY.1.1 G hG hYG P hP] at hZP
      exact (A.le_iff_depl_subset.1 (hF'T Y hY.1.1).1) hZP
    · ext Z
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hZ
        refine ⟨?_, A.ll_of_le_of_ll (mem_depl.1 hZ).2 (hR G hG)⟩
        obtain ⟨Y, hY⟩ := A.at5 Z F (mem_depl.1 hZ).1
          (A.ll_of_ll_of_le (A.ll_of_le_of_ll (mem_depl.1 hZ).2 (hR G hG)) hGF)
        have hYG : Y ≤ G := (ll_iff_least_le (mem_depl.1 hZ).1 hY hGF).1
          (A.ll_of_le_of_ll (mem_depl.1 hZ).2 (hR G hG))
        obtain ⟨P, hP, -⟩ := prop64 (hR G hG) hYG
        have hZP : Z ∈ depl P := by
          rw [hP.2]
          exact ⟨hZ, hY.1.2⟩
        rw [← hTeq Y hY.1.1 G hG hYG P hP, (hF'T Y hY.1.1).2] at hZP
        exact hZP.1
      · rintro ⟨hZ, hZG⟩
        obtain ⟨Y, hY⟩ := A.at5 Z F (mem_depl.1 hZ).1 (A.ll_of_le_of_ll (mem_depl.1 hZ).2 hF')
        have hYG : Y ≤ G := (ll_iff_least_le (mem_depl.1 hZ).1 hY hGF).1 hZG
        obtain ⟨P, hP, -⟩ := prop64 (hR G hG) hYG
        have hZT : Z ∈ depl (T Y) := by
          rw [(hF'T Y hY.1.1).2]
          exact ⟨hZ, hY.1.2⟩
        rw [hTeq Y hY.1.1 G hG hYG P hP, hP.2] at hZT
        exact hZT.1
  exact ⟨F', hF', hres, fun F'' hF'' hR'' =>
    ((cor3_66 hF'' hS hR'').2.2).unique ((cor3_66 hF' hS hres).2.2)⟩

end Page69

section Page70

/-- **Page 70, Cor. 3** (6.31 (ii)), first map: for `F ∥ G` with `H = F ⊔ G`, `F' ≪ F`,
`G' ≪ G` and `H' = F' ⊔ G'`, `H' ≪ H`, `H'|F = F'` and `H'|G = G'`. -/
@[montpellier "156-6, 70"]
theorem cor3_70_sup {F G H F' G' H' : 𝔉} (hFG : Disj F G) (hH : IsLUB {F, G} H)
    (hF' : A.ll F' F) (hG' : A.ll G' G) (hH' : IsLUB {F', G'} H') :
    A.ll H' H ∧ A.IsRestr H' F F' ∧ A.IsRestr H' G G' := by
  have hd : depl H' = depl F' ∪ depl G' := by
    rw [depl_of_isLUB hH']
    simp
  have hFH : F ≤ H := hH.1 (by simp)
  have hGH : G ≤ H := hH.1 (by simp)
  have hF'H' : F' ≤ H' := hH'.1 (by simp)
  have hG'H' : G' ≤ H' := hH'.1 (by simp)
  have hno : ∀ Z, IsMult Z → A.ll Z F → A.ll Z G → False := fun Z hZ h1 h2 =>
    not_isMult_of_isBot (isBot_of_ll_of_ll hFG h1 h2) hZ
  refine ⟨(A.at4 H H').2 fun Z hZ => ?_, ⟨hF'H', ?_⟩, ⟨hG'H', ?_⟩⟩
  · rw [hd] at hZ
    rcases hZ with hZ | hZ
    · exact (A.at4 H Z).1 (A.ll_of_le_of_ll (mem_depl.1 hZ).2 (A.ll_of_ll_of_le hF' hFH)) Z
        (mem_depl_self (mem_depl.1 hZ).1)
    · exact (A.at4 H Z).1 (A.ll_of_le_of_ll (mem_depl.1 hZ).2 (A.ll_of_ll_of_le hG' hGH)) Z
        (mem_depl_self (mem_depl.1 hZ).1)
  · ext Z
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hZ => ⟨depl_mono hF'H' hZ, A.ll_of_le_of_ll (mem_depl.1 hZ).2 hF'⟩, ?_⟩
    rintro ⟨hZ, hZF⟩
    rw [hd] at hZ
    exact hZ.resolve_right fun hZ' =>
      hno Z (mem_depl.1 hZ').1 hZF (A.ll_of_le_of_ll (mem_depl.1 hZ').2 hG')
  · ext Z
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hZ => ⟨depl_mono hG'H' hZ, A.ll_of_le_of_ll (mem_depl.1 hZ).2 hG'⟩, ?_⟩
    rintro ⟨hZ, hZG⟩
    rw [hd] at hZ
    exact hZ.resolve_left fun hZ' =>
      hno Z (mem_depl.1 hZ').1 (A.ll_of_le_of_ll (mem_depl.1 hZ').2 hF') hZG

/-- **Page 70, Cor. 3** (6.31 (ii)), inverse map: for `H = F ⊔ G` and `H' ≪ H`,
`H' = H'|F ⊔ H'|G`. -/
@[montpellier "156-6, 70"]
theorem cor3_70_restr {F G H H' F₁ G₁ : 𝔉} (hH : IsLUB {F, G} H) (hH' : A.ll H' H)
    (hF₁ : A.IsRestr H' F F₁) (hG₁ : A.IsRestr H' G G₁) : IsLUB {F₁, G₁} H' := by
  have hd : depl H' ⊆ depl F₁ ∪ depl G₁ := by
    intro Z hZ
    obtain ⟨Y, hY, hZY⟩ := (A.at4 H H').1 hH' Z hZ
    obtain ⟨K, hK, hYK⟩ := (mem_depl.1 hY).1 {F, G} H hH (mem_depl.1 hY).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl
    · left
      rw [hF₁.2]
      exact ⟨hZ, A.ll_of_ll_of_le hZY hYK⟩
    · right
      rw [hG₁.2]
      exact ⟨hZ, A.ll_of_ll_of_le hZY hYK⟩
  refine ⟨fun K hK => ?_, fun U hU => A.le_iff_depl_subset.2 fun Z hZ => ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hK
    rcases hK with rfl | rfl
    · exact hF₁.1
    · exact hG₁.1
  · rcases hd hZ with h | h
    · exact A.le_iff_depl_subset.1 (hU (by simp)) h
    · exact A.le_iff_depl_subset.1 (hU (by simp)) h

/-- **Page 70, Cor. 3** (6.31 (ii)): for `F ∥ G` and `H = F ⊔ G`, the bijection
`Raff(F) × Raff(G) ≃ Raff(F ⊔ G)`, `(F', G') ↦ F' ⊔ G'`, with inverse `H' ↦ (H'|F, H'|G)`
(At 11, for the existence of `F' ⊔ G'`). -/
@[montpellier "156-6, 70"]
noncomputable def raffEquiv (h11 : A.At11) {F G H : 𝔉} (hFG : Disj F G)
    (hH : IsLUB {F, G} H) :
    {F' // A.ll F' F} × {G' // A.ll G' G} ≃ {H' // A.ll H' H} where
  toFun p :=
    ⟨(A.at1.2 _ (disj_of_ll h11 hFG p.1.property p.2.property).1).choose,
      (cor3_70_sup hFG hH p.1.property p.2.property
        (A.at1.2 _ (disj_of_ll h11 hFG p.1.property p.2.property).1).choose_spec).1⟩
  invFun H' :=
    (⟨(prop64 H'.property (hH.1 (by simp))).choose,
        (prop64 H'.property (hH.1 (by simp))).choose_spec.2.2.1⟩,
      ⟨(prop64 H'.property (hH.1 (by simp))).choose,
        (prop64 H'.property (hH.1 (by simp))).choose_spec.2.2.1⟩)
  left_inv p := by
    have h := cor3_70_sup hFG hH p.1.property p.2.property
      (A.at1.2 _ (disj_of_ll h11 hFG p.1.property p.2.property).1).choose_spec
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (prop64 h.1 (hH.1 (by simp))).choose_spec.1.eq h.2.1
    · exact (prop64 h.1 (hH.1 (by simp))).choose_spec.1.eq h.2.2
  right_inv H' := by
    apply Subtype.ext
    exact IsLUB.unique (Exists.choose_spec _) (cor3_70_restr hH H'.property
      (prop64 H'.property (hH.1 (by simp))).choose_spec.1
      (prop64 H'.property (hH.1 (by simp))).choose_spec.1)

end Page70

section Page86

/-- **Page 86, Corollaire 2, « Recollement des subdivisions »** (6.39), read as the gluing of
subdivisions: for `F = Sup Fᵢ` (`Fᵢ ∈ S`), a compatible system of subdivisions `F'ᵢ ≼ Fᵢ` is
induced by a unique refinement `F'` of `F`, and `F' ≼ F` (At 9 to At 11, At 13). -/
@[montpellier "156-6, 86"]
theorem cor2_86 (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13) {F : 𝔉} {S : Set 𝔉}
    (hS : IsLUB S F) {R : 𝔉 → 𝔉} (hR : ∀ G ∈ S, A.Subdiv (R G) G)
    (hc : ∀ G₁ ∈ S, ∀ G₂ ∈ S, ∀ K K₁ K₂, IsGLB {G₁, G₂} K → A.IsRestr (R G₁) K K₁ →
      A.IsRestr (R G₂) K K₂ → K₁ = K₂) :
    ∃ F', A.Subdiv F' F ∧ (∀ G ∈ S, A.IsRestr F' G (R G)) ∧
      ∀ F'', A.ll F'' F → (∀ G ∈ S, A.IsRestr F'' G (R G)) → F'' = F' := by
  obtain ⟨F', hF', hres, huniq⟩ := cor2_69 h11 hS (fun G hG => (hR G hG).1) hc
  exact ⟨F', (subdiv_iff_restr h9 h10 h11 h13 hF' hS hres).2 hR, hres, huniq⟩

end Page86

end Atelier

namespace Ex3

/-- The version of 6.26 with the small shadows `omb` (the margin's « petites multifigures »)
is false: in `Ex3` (At 1 to At 13), `omb cell ⊂ omb pt` and the relation condition holds, but
`cell ≪ pt` fails. -/
theorem cor2_27_petite_false : ¬ ∀ F G : Ex3, atelier.omb F ⊆ atelier.omb G →
    (∀ z ∈ atelier.omb F, ∀ z' ∈ atelier.omb F, atelier.SameStrate F z z' →
      atelier.SameStrate G z z') → atelier.ll F G := by
  intro h
  have hlt : ∀ z : Ex3, atelier.IsLieu z ∧ atelier.ll z cell → z = pt := by decide +kernel
  have hsub : atelier.omb cell ⊆ atelier.omb pt := fun z hz => by
    rw [Atelier.mem_omb] at hz ⊢
    obtain rfl := hlt z hz
    exact ⟨hz.1, atelier.ll_refl _⟩
  refine absurd (h cell pt hsub fun z hz z' hz' _ => ?_) (by decide +kernel)
  rw [Atelier.mem_omb] at hz hz'
  obtain rfl := hlt z hz
  obtain rfl := hlt z' hz'
  have hl : IsLeast {Y | Y ∈ Atelier.depl pt ∧ atelier.ll pt Y} pt := by
    simp only [Atelier.isLeast_iff', Set.mem_ofPred_eq]
    decide +kernel
  exact ⟨pt, hl, hl⟩

/-- **The question of page 84, « Mais impliquent-elles (iv) ? », answered: no.** In `Ex3`
(At 1 to At 13) the lieu `pt` refines `cell`, and every figure disjoint from `pt` is disjoint
from `cell`: (i) of the Corollaire of pages 83–84 holds, hence (ii) and (iii)
(`Atelier.cor83`), and `pt` is a subdivision of `cell`. The struck (iv) fails: `cell` lies
between `pt` and `cell` for `≪` and differs from `pt` (`Atelier.cor83_iv_iff`). -/
@[montpellier "156-6, 83–84"]
theorem cor83_not_iv : atelier.ll pt cell ∧ (∀ G, Atelier.Disj G pt → Atelier.Disj G cell) ∧
    ¬ ∀ F₁, atelier.ll pt F₁ → atelier.ll F₁ cell → pt = F₁ := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  exact absurd (h cell (by decide +kernel) (atelier.ll_refl cell)) (by decide +kernel)

end Ex3

namespace Atelier

/-- **Page 84: (i) to (iii) of the Corollaire of pages 83–84 do not imply the struck (iv)**,
even under At 8 to At 13 (`Ex3.cor83_not_iv`): (iv) says that `F'` is `F`. -/
theorem cor83_iv_not_of_iii :
    ¬ ∀ (𝔉 : Type) [PartialOrder 𝔉] (A : Atelier 𝔉), A.AxiomsLieux → ∀ F F' : 𝔉, A.ll F' F →
      (∀ G, Disj G F' → Disj G F) → ∀ F₁, A.ll F' F₁ → A.ll F₁ F → F' = F₁ := fun h =>
  Ex3.cor83_not_iv.2.2 (h Ex3 Ex3.atelier Ex3.axiomsLieux Ex3.cell Ex3.pt Ex3.cor83_not_iv.1
    Ex3.cor83_not_iv.2.1)

end Atelier

end Grothendieck.Folder156_6
