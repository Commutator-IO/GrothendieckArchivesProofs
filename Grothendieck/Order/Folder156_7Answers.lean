/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_7Supports
public import Mathlib.Tactic.DeriveFintype
import Grothendieck.Attr

/-!
# Folder 156-7: At D from At L 2 and At L 3, Lemme 1 of page 25, corollaries of pp. 8–20

Answers to the review of chapter VII (`docs/registers/geometrie-des-formes/review/chapter-7.md`).
The numbers 7.x are those of `docs/registers/geometrie-des-formes/chapter-7-supports.md`.

## Main results

* Page 22 (c) states At L 2 + At L 3 ⇒ At D ⇒ At D₀. The first implication is proved
  (`Atelier.atD_of_atL2_atL3`), in every atelier of the third mouture. Proof: by At L 2 for `X'`,
  `Y'` it suffices that a lieu `x ≪ X'` and a lieu `y ≪ Y'` are disjoint. Let `X₁`, `Y₁` be the
  least strates of `X`, `Y` refined by `x`, `y` (At 6, interior). If `X₁ ≠ Y₁`, At L 3 applies
  (`X₁`, `Y₁` lie under a common bound of `X`, `Y`). If `X₁ = Y₁`, it lies under `L = X ∩ Y`;
  then the least strate `W` of `X'` refined by `x` satisfies `W ≪̊ X₁` (At 6, At 7), so `W` is a
  strate of `X'_L`; likewise for `y`, and At L 2 for these two strates of the disjoint figures
  `X'_L`, `Y'_L` gives `x ∥ y`. The page gives no proof of (c); the argument is ours.
  Consequently the hypothesis At D is redundant wherever At L 2 and At L 3 are assumed: 7.21,
  7.22, 7.23 (a) and (d), 7.24 hold without it (`Atelier.lemme1_89_of_atL`,
  `Atelier.lemme2a_89_of_atL`, `Atelier.lemme2b_89_of_atL`, `Atelier.thm93_a_atelier_of_atL`,
  `Atelier.thm93_d_atelier_of_atL`, `Atelier.lemme3_94_of_atL`).
* Labelled statements of pp. 8–20 left out of the first inventory: Cor. Main 1 of p. 8 (also
  Cor. 3 of p. 9 and Cor. Main 1, « At D₀ », of p. 16) for figures under At D
  (`Atelier.corMain1_8`); Cor. Main 2 of p. 8 (also Propriété 1'₀ of p. 9 and the Proposition of
  p. 16), `F' ∥ G' ⟺ F'_L ∥ G'_L` for `F ≬ G`, under At D (`Atelier.corMain2_8`); Cor. 2 of
  p. 9 (`Atelier.cor2_9`); the Cor of At L 2 and the Cor of At L 3 on p. 20
  (`Atelier.cor_atL2_20`, `Atelier.cor_atL3_20`). The page derives them from the axioms it
  posits (At CD 1'₀, At D, At L 2, At L 3); the proofs are ours, strate by strate.
* 7.4, page 25, Lemme 1: the hypothesis « `X`, `Y` under a common element », added by the
  reading, is necessary. On the three-element datum `E73` (`X`, `Y` and a lieu `x` refining
  both, discrete order, empty `∥`), ML 0 to ML 5 hold, `x ∈ omb(X)° ∩ omb Y`, and `X ≰ Y`
  (`ML.lemme1_without_bound_false`).

## Where the two transcriptions differ

Page 25, the opening of Lemme 1: ours has an illegible word where the hypothesis would stand;
the second transcription (Book V, scan 026) reads no hypothesis. Read without one, the Lemme is
false (`ML.lemme1_without_bound_false`).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VII, « Analysis situs (troisième
  mouture) » (23–26 June 1986), Folder 156-7, pp. 8–9, 15–16, 20, 22, 25, 89–94 (reading
  `transcripts/156-7/156-7.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_7

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat Disj IntLl mem_depl compat_of_le
  le_of_compat depl_mono)

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

/-- A lieu `x ≪ X'` with `X' ≪ X`, whose least strate `X₁` in `X` lies under `L`, refines a
strate of the restriction `X'_L`. -/
theorem exists_strate_restr {x X X' X₁ L R : 𝔉} (hx : A.IsLieu x) (hxX' : A.ll x X')
    (hXX : A.ll X' X) (hX₁ : X₁ ∈ depl X) (hxX₁ : IntLl A.ll x X₁)
    (hX₁min : ∀ Y' ∈ depl X, A.ll x Y' → X₁ ≤ Y') (hX₁L : X₁ ≤ L) (hR : A.IsRestr X' L R) :
    ∃ W ∈ depl R, A.ll x W := by
  have hxm := A.isMult_of_isLieu hx
  obtain ⟨W, hW, hxW, -⟩ := A.exists_least_strate hxm hxX'
  have hWm := (mem_depl.1 hW).1
  obtain ⟨W₁, hW₁, hWW₁, -⟩ :=
    A.exists_least_strate hWm (A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hW).2) hXX)
  have hxW₁ : IntLl A.ll x W₁ := A.at7 x W W₁ hxm hWm (mem_depl.1 hW₁).1 hxW hWW₁
  have e : X₁ = W₁ := hxW₁.2 X₁ (mem_depl.1 hX₁).1 hxX₁.1 (hX₁min W₁ hW₁ hxW₁.1)
  refine ⟨W, ?_, hxW.1⟩
  rw [hR.2]
  exact ⟨hW, A.ll_trans _ _ _ hWW₁.1 (A.at0 _ _ (e ▸ hX₁L))⟩

/-- **Page 22 (c)**: At L 2 and At L 3 imply At D. -/
@[montpellier "156-7, 22"]
theorem atD_of_atL2_atL3 (hL2 : A.AtL2) (hL3 : A.AtL3) : A.AtD := by
  intro X Y X' Y' L R S hX hY hX' hY' hXX hYY hc hL hR hS hRS
  refine (hL2 X' Y' hX' hY').2 fun x hx y hy => ?_
  obtain ⟨X₁, hX₁, hxX₁, hX₁min⟩ :=
    A.exists_least_strate (A.isMult_of_isLieu hx.1) (A.ll_trans _ _ _ hx.2 hXX)
  obtain ⟨Y₁, hY₁, hyY₁, hY₁min⟩ :=
    A.exists_least_strate (A.isMult_of_isLieu hy.1) (A.ll_trans _ _ _ hy.2 hYY)
  obtain ⟨H, hXH, hYH⟩ := le_of_compat hc
  by_cases hne : X₁ = Y₁
  · subst hne
    have hX₁L : X₁ ≤ L := hL.2 (by
      rintro _ (rfl | h)
      · exact (mem_depl.1 hX₁).2
      · exact (Set.mem_singleton_iff.1 h) ▸ (mem_depl.1 hY₁).2)
    obtain ⟨W, hW, hxW⟩ := exists_strate_restr hx.1 hx.2 hXX hX₁ hxX₁ hX₁min hX₁L hR
    obtain ⟨V, hV, hyV⟩ := exists_strate_restr hy.1 hy.2 hYY hY₁ hyY₁ hY₁min hX₁L hS
    have hWV : Disj W V :=
      disj_comm (disj_of_le (disj_comm (disj_of_le hRS (mem_depl.1 hW).2)) (mem_depl.1 hV).2)
    exact (hL2 W V (mem_depl.1 hW).1 (mem_depl.1 hV).1).1 hWV x ⟨hx.1, hxW⟩ y ⟨hy.1, hyV⟩
  · exact hL3 X₁ Y₁ (mem_depl.1 hX₁).1 (mem_depl.1 hY₁).1
      (compat_of_le ((mem_depl.1 hX₁).2.trans hXH) ((mem_depl.1 hY₁).2.trans hYH)) hne
      x ⟨hx.1, hxX₁⟩ y ⟨hy.1, hyY₁⟩

/-- 7.21, page 89, Lemme 1, without At D (implied by At L 2, At L 3). -/
theorem lemme1_89_of_atL (hL2 : A.AtL2) (hL3 : A.AtL3) {X Y : 𝔉} (hX : IsMult X)
    (hY : IsMult Y) : Disj X Y ↔ ∀ X' ∈ depl X, ∀ Y' ∈ depl Y,
      ∀ U ∈ A.interior X', ∀ V ∈ A.interior Y', parM U V :=
  lemme1_89 hL2 hL3 (atD_of_atL2_atL3 hL2 hL3) hX hY

/-- 7.22, page 89, Lemme 2 a), without At D. -/
theorem lemme2a_89_of_atL (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) {X Y : 𝔉}
    (hX : IsMult X) (hY : IsMult Y) (hYX : A.ll Y X) :
    IntLl A.ll Y X ↔ A.interior Y ⊆ A.interior X :=
  lemme2a_89 hL1 hL2 hL3 (atD_of_atL2_atL3 hL2 hL3) hX hY hYX

/-- 7.22, page 89, Lemme 2 b), without At D. -/
theorem lemme2b_89_of_atL (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) {X Y : 𝔉}
    (hX : IsMult X) (hY : IsMult Y) (hYX : A.ll Y X) :
    (⟨Y, hY⟩ : Mult 𝔉) ∈ A.interior X ↔ ∀ Y' ∈ depl Y, A.interior Y' ⊆ A.interior X :=
  lemme2b_89 hL1 hL2 hL3 (atD_of_atL2_atL3 hL2 hL3) hX hY hYX

/-- 7.24, pages 93–94, Lemme 3, without At D. -/
theorem lemme3_94_of_atL (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) {X : Mult 𝔉}
    {B : Set (Mult 𝔉)} (hadm : ∀ Y ∈ insert X B, ∀ Z ∈ insert X B, Compat Y.val Z.val)
    (h : A.interior X.val ⊆ A.SA B) : X ∈ B :=
  lemme3_94 hL1 hL2 hL3 (atD_of_atL2_atL3 hL2 hL3) hadm h

/-- 7.23 (a), page 93, for ateliers, without At D. -/
theorem thm93_a_atelier_of_atL (hL1 : A.AtL1) (hL2 : A.AtL2) (hL3 : A.AtL3) {F : 𝔉}
    {B C : Set (Mult 𝔉)} (hB : B ⊆ deplM F) (hC : C ⊆ deplM F) : A.SA B ⊆ A.SA C ↔ B ⊆ C :=
  thm93_a_atelier hL1 hL2 hL3 (atD_of_atL2_atL3 hL2 hL3) hB hC

/-- 7.23 (d), page 93, for ateliers, without At D. -/
theorem thm93_d_atelier_of_atL (hL2 : A.AtL2) (hL3 : A.AtL3) (G : 𝔉) :
    A.SA (deplM G) = {Z : Mult 𝔉 | ∀ W : Mult 𝔉, Disj W.val G → parM Z W} ∧
      A.SA (deplM G) = supp parM (deplM G) :=
  thm93_d_atelier hL2 hL3 (atD_of_atL2_atL3 hL2 hL3) G

/-- **Page 8, Cor. Main 1** (and page 9, Cor. 3; page 16, Cor. Main 1, « At D₀ »): `F ∥ G`,
`F' ≪ F`, `G' ≪ G` give `F' ∥ G'`, for figures, under At D (strate by strate, `disj_of_ll`). -/
@[montpellier "156-7, 8, 9, 16"]
theorem corMain1_8 (hD : A.AtD) {F G F' G' : 𝔉} (h : Disj F G) (hF' : A.ll F' F)
    (hG' : A.ll G' G) : Disj F' G' := by
  refine disj_of_strates A fun X' hX' Y' hY' => ?_
  obtain ⟨X, hX, hX'X⟩ := (A.at4 F' F).1 hF' X' hX'
  obtain ⟨Y, hY, hY'Y⟩ := (A.at4 G' G).1 hG' Y' hY'
  have hXY : Disj X Y :=
    disj_comm (disj_of_le (disj_comm (disj_of_le h (mem_depl.1 hX).2)) (mem_depl.1 hY).2)
  exact disj_of_ll hD (mem_depl.1 hX).1 (mem_depl.1 hY).1 (mem_depl.1 hX').1 (mem_depl.1 hY').1
    hXY hX'X hY'Y

/-- **Page 8, Cor. Main 2** (and page 9, Propriété 1'₀; page 16, Proposition): for `F ≬ G`,
`L = F ∩ G`, `F' ≪ F`, `G' ≪ G`: `F' ∥ G' ⟺ F'_L ∥ G'_L`, under At D (the page posits the
converse as At CD 1'₀, which is At D for multistrates). Ours: reduce to strates `X' ≪ X`,
`Y' ≪ Y` and apply At D to `X ∩ Y ≤ L`. -/
@[montpellier "156-7, 8, 9, 16"]
theorem corMain2_8 (hD : A.AtD) {F G F' G' L R S : 𝔉} (hc : Compat F G) (hL : IsGLB {F, G} L)
    (hF' : A.ll F' F) (hG' : A.ll G' G) (hR : A.IsRestr F' L R) (hS : A.IsRestr G' L S) :
    Disj F' G' ↔ Disj R S := by
  refine ⟨fun h => disj_comm (disj_of_le (disj_comm (disj_of_le h hR.1)) hS.1), fun h => ?_⟩
  obtain ⟨H, hFH, hGH⟩ := le_of_compat hc
  refine disj_of_strates A fun X' hX' Y' hY' => ?_
  obtain ⟨X, hX, hX'X⟩ := (A.at4 F' F).1 hF' X' hX'
  obtain ⟨Y, hY, hY'Y⟩ := (A.at4 G' G).1 hG' Y' hY'
  obtain ⟨L₀, hL₀⟩ := A.exists_isGLB X Y
  obtain ⟨R₀, hR₀⟩ := A.exists_restr X' L₀
  obtain ⟨S₀, hS₀⟩ := A.exists_restr Y' L₀
  have hL₀L : L₀ ≤ L := hL.2 (by
    rintro _ (rfl | hW)
    · exact (hL₀.1 (by simp)).trans (mem_depl.1 hX).2
    · exact (Set.mem_singleton_iff.1 hW) ▸ (hL₀.1 (by simp)).trans (mem_depl.1 hY).2)
  have hR₀R : R₀ ≤ R := (A.le_iff_depl_subset).2 fun Z hZ => by
    rw [hR₀.2] at hZ
    rw [hR.2]
    exact ⟨depl_mono (mem_depl.1 hX').2 hZ.1, A.ll_trans _ _ _ hZ.2 (A.at0 _ _ hL₀L)⟩
  have hS₀S : S₀ ≤ S := (A.le_iff_depl_subset).2 fun Z hZ => by
    rw [hS₀.2] at hZ
    rw [hS.2]
    exact ⟨depl_mono (mem_depl.1 hY').2 hZ.1, A.ll_trans _ _ _ hZ.2 (A.at0 _ _ hL₀L)⟩
  have hRS₀ : Disj R₀ S₀ := disj_comm (disj_of_le (disj_comm (disj_of_le h hR₀R)) hS₀S)
  exact hD X Y X' Y' L₀ R₀ S₀ (mem_depl.1 hX).1 (mem_depl.1 hY).1 (mem_depl.1 hX').1
    (mem_depl.1 hY').1 hX'X hY'Y
    (compat_of_le ((mem_depl.1 hX).2.trans hFH) ((mem_depl.1 hY).2.trans hGH)) hL₀ hR₀ hS₀ hRS₀

/-- **Page 9, Cor. 2** (of At CD 1'₀): for `F ≬ G`, `F' ≪ F` with `F'_L = ∅`, `F'` is disjoint
from every refinement of `G` (under At D). -/
@[montpellier "156-7, 9"]
theorem cor2_9 (hD : A.AtD) {F G F' G' L R : 𝔉} (hc : Compat F G) (hL : IsGLB {F, G} L)
    (hF' : A.ll F' F) (hR : A.IsRestr F' L R) (hRb : IsBot R) (hG' : A.ll G' G) :
    Disj F' G' := by
  obtain ⟨S, hS⟩ := A.exists_restr G' L
  exact (corMain2_8 hD hc hL hF' hG' hR hS).2 (disj_of_isBot hRb)

/-- **Page 20, Cor** of At L 2: for figures, `F ∥ G` iff their lieux are pairwise disjoint. -/
@[montpellier "156-7, 20"]
theorem cor_atL2_20 (hL2 : A.AtL2) {F G : 𝔉} :
    Disj F G ↔ ∀ x ∈ A.omb F, ∀ y ∈ A.omb G, Disj x y := by
  constructor
  · intro h x hx y hy
    obtain ⟨X, hX, hxX⟩ := (A.at4 x F).1 hx.2 x (Folder156_6.Atelier.mem_depl_self
      (A.isMult_of_isLieu hx.1))
    obtain ⟨Y, hY, hyY⟩ := (A.at4 y G).1 hy.2 y (Folder156_6.Atelier.mem_depl_self
      (A.isMult_of_isLieu hy.1))
    have hXY : Disj X Y :=
      disj_comm (disj_of_le (disj_comm (disj_of_le h (mem_depl.1 hX).2)) (mem_depl.1 hY).2)
    exact (hL2 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1).1 hXY x ⟨hx.1, hxX⟩ y ⟨hy.1, hyY⟩
  · intro h
    refine disj_of_strates A fun X hX Y hY => ?_
    refine (hL2 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1).2 fun x hx y hy => h x ?_ y ?_
    · exact ⟨hx.1, A.ll_trans _ _ _ hx.2 (A.at0 _ _ (mem_depl.1 hX).2)⟩
    · exact ⟨hy.1, A.ll_trans _ _ _ hy.2 (A.at0 _ _ (mem_depl.1 hY).2)⟩

/-- **Page 20, Cor** of At L 3: two lieux interior to two distinct strates of a figure are
disjoint. -/
@[montpellier "156-7, 20"]
theorem cor_atL3_20 (hL3 : A.AtL3) {F X Y x y : 𝔉} (hX : X ∈ depl F) (hY : Y ∈ depl F)
    (hne : X ≠ Y) (hx : x ∈ A.ombInt X) (hy : y ∈ A.ombInt Y) : Disj x y :=
  hL3 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1
    (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hY).2) hne x hx y hy

end Atelier

/-! ## 7.4: the hypothesis of Lemme 1 of page 25 is needed -/

/-- Three elements: two multistrates `cX`, `cY` and a lieu `pt` refining both. -/
inductive E73
  /-- The first multistrate. -/
  | cX
  /-- The second multistrate. -/
  | cY
  /-- The lieu refining both. -/
  | pt
  deriving DecidableEq, Fintype

namespace E73

instance : PartialOrder E73 where
  le p q := p = q
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h _ := h

instance (p q : E73) : Decidable (p ≤ q) := inferInstanceAs (Decidable (p = q))

/-- The refinement: equality, and `pt ≪ cX`, `pt ≪ cY`. -/
def ll (p q : E73) : Prop := p = q ∨ (p = pt ∧ (q = cX ∨ q = cY))

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The datum `E73`: discrete order, `pt ≪ cX`, `pt ≪ cY`, empty disjunction; ML 0 to ML 5. -/
def D : ML E73 where
  ll := ll
  ll_refl := by decide +kernel
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel
  par _ _ := False
  ml0 := by decide +kernel
  ml1 := by decide +kernel
  ml2 := by decide +kernel
  ml3 := by decide +kernel
  ml4 := by decide +kernel
  ml5 := by decide +kernel

end E73

namespace ML

/-- **Page 25, Lemme 1** (7.4), read without the hypothesis « `X`, `Y` under a common element »
(the second transcription has none; ours has an illegible word): **false**. In `E73`,
`pt ∈ omb(cX)° ∩ omb cY` but `cX ≰ cY`. The hypothesis the reading adds is therefore
necessary. -/
theorem lemme1_without_bound_false :
    ¬ ∀ X Y : E73, X ≤ Y ↔ (E73.D.ombInt X ∩ E73.D.omb Y).Nonempty := by
  intro h
  have hl : E73.D.IsLieu E73.pt := by
    change ∀ y, E73.ll y E73.pt → y = E73.pt
    decide +kernel
  have hi : E73.D.IntLl E73.pt E73.cX := by
    change E73.ll _ _ ∧ ∀ X', X' ≤ E73.cX → E73.ll E73.pt X' → X' = E73.cX
    decide +kernel
  have ho : E73.D.ll E73.pt E73.cY := by
    change E73.ll _ _
    decide +kernel
  have hmem : E73.pt ∈ E73.D.ombInt E73.cX ∩ E73.D.omb E73.cY := ⟨⟨hl, hi⟩, hl, ho⟩
  exact absurd ((h E73.cX E73.cY).2 ⟨_, hmem⟩) (by decide +kernel)

end ML

end Grothendieck.Folder156_7

