/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_6Answers
public import Mathlib.Order.Zorn
import Grothendieck.Attr

/-!
# Folder 156-6: the two open questions on the ateliers (Cor. Main of p. 76, At 14 of p. 86)

Two questions left open in the register of chapter VI (`docs/registers/geometrie-des-formes/
chapter-6-ateliers.md`, items 6.32, 6.33 and 6.39), for the ateliers of the second mouture
(`Grothendieck.Folder156_6.Atelier`, numbering of this draft).

## Q1. Do At 1 to At 11 imply the two « Cor. Main » of p. 76?

Page 76 states the Cor. Main (for figures: `G ≤ F`, `F' ≪ F` with `F'|G ≤ G'`, `G' ≪ G` give
`F' ≬ G'` and `F' ∩ G' = F'|G`; for multistrates: `Y ≤ X`, `X' ≪̊ X`, `Y' ≪̊ Y`, `X'|Y ≬ Y'`
give `X' ≬ Y'`), asks « Est-ce que ça résulte des autres axiomes ? », and posits At 12, which
implies both (`Atelier.corMain_76`, `Atelier.corMain_76_mult`). **Answer: no.** The atelier `Ex6`
(six multistrates, thirteen figures) satisfies At 1 to At 11, and At 13 as well
(`Ex6.at8` … `Ex6.at13`), and both Cor. Main fail in it (`Ex6.not_corMain`,
`Ex6.not_corMainMult`, the second even with the interior refinements `≪̊` of the page); hence
At 12 fails there too (`Ex6.not_at12`). The general statements: `Atelier.corMain_not_of_at11`,
`Atelier.corMainMult_not_of_at11`.

The model. A multistrate `x` with a face `y < x`; a lieu `w` on the face (`w < y`); a lieu `f`
interior to `y` and a lieu `d` interior to `x`; a multistrate `u` with `u ≪̊ x`, the lieu `w` as
a face (`w < u`) and `d` interior. The figure `u` refines `x`, its restriction to `y` is the lieu
`w`, a sub-figure of `y`; but `u` and `y` are not compatible. At 9 and At 10 do not prevent this:
`u` and `y` share the lieu `w`, so At 9 says nothing on them, and At 10 only concerns lieux;
At 11 glues refinements across several strates of a figure, and cannot produce a common
refinement of `x` containing `u` and `y`. A computer search outside Lean (all finite ateliers with
at most five multistrates, by the reduction below) found no countermodel with fewer than six
multistrates: `Ex6` is of minimal size in that count.

A finite atelier is described by its multistrates (`SetModel`): an ordered set `𝓜`, a reflexive
symmetric compatibility on `𝓜` closed downwards, and the refinement `≪` on `𝓜`; the figures are
the down-sets of pairwise compatible multistrates, ordered by inclusion, and `G ≪ F` iff every
strate of `G` refines one of `F` (At 4). `SetModel.toAtelier` turns such data into an atelier,
proving At 1 to At 4 once for all; At 5 to At 13 are then checked by `decide`.

## Q2. Does At 14 (p. 86) follow from At 1 to At 13?

At 14: for `G ≤ F` and a subdivision `G' ≼ G`, some subdivision `F' ≼ F` induces `G'`
(`Atelier.At14`). **Answer: yes, for finite ateliers, and more generally whenever pairwise
compatible families of figures are majorised** (`Atelier.CoherentFamilies`, At 3 for families;
it holds in finite ateliers, `Atelier.coherentFamilies_of_finite`): `Atelier.at14_of_coherent`,
`Atelier.at14_of_finite`, from At 9, At 10, At 11 and At 13 (At 8 and At 12 are not used). The
subdivision built: `G'` together with a maximal family of pairwise compatible lieux of `F` that do
not refine `G`. They are compatible with `G'` by At 10 (their carriers in `F`, given by At 5, lie
outside `G`, those of the lieux of `G'` inside) and At 9; the restriction to `G` is `G'`; and it is
a subdivision by the Lemme of p. 82 and At 13 (`Atelier.exists_lieu_disj`): a lieu of `F`
disjoint from it would either refine `G`, against `G' ≼ G`, or be compatible with every lieu of
the family, against its maximality. The page's own route (reduce, « par le recollement des
subdivisions », to `F` a multistrate) is not followed. For an atelier with infinite families of
pairwise compatible figures not majorised, the question stays open.

Along the way: At 11 follows from its two-strate case `Atelier.At11Pair` when pairwise compatible
families are majorised (`Atelier.at11_of_at11Pair`); the page says as much for finite `F̃` on
p. 77 (« At 11 pour F̃ fini »).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 75–77, 82–86 (reading
  `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-! ## Majorised families, and At 11 from its case of two strates -/

variable (𝔉) in
/-- Families of pairwise compatible figures are majorised: At 3 for families of figures. -/
def CoherentFamilies : Prop := ∀ S : Set 𝔉, (∀ a ∈ S, ∀ b ∈ S, Compat a b) → BddAbove S

/-- The gluing of two refinements: for compatible multistrates `X`, `Y`, refinements `X' ≪ X`,
`Y' ≪ Y` with the same restriction to every common sub-multistrate `Z` are compatible. A form of
At 11' (p. 68), with the restriction to every `Z ≤ X ∩ Y` in place of the one to `X ∩ Y`. -/
def At11Pair : Prop :=
  ∀ X Y X' Y', IsMult X → IsMult Y → Compat X Y → A.ll X' X → A.ll Y' Y →
    (∀ Z W, IsMult Z → Z ≤ X → Z ≤ Y → (W ∈ depl X' ∧ A.ll W Z ↔ W ∈ depl Y' ∧ A.ll W Z)) →
      Compat X' Y'

/-- **At 14** (page 86, « Recollement des subdivisions »): for `G ≤ F` and a subdivision
`G' ≼ G`, there is a subdivision `F' ≼ F` inducing `G'`. The page posits it as an axiom. -/
@[montpellier "156-6, 86"]
def At14 : Prop :=
  ∀ F G G' : 𝔉, G ≤ F → A.Subdiv G' G → ∃ F', A.Subdiv F' F ∧ A.IsRestr F' G G'

/-- **Cor. Main** (page 76), for figures: for `G ≤ F`, `F' ≪ F` inducing `K = F'|G` and a
refinement `G' ≪ G` with `K ≤ G'`, the figures `F'` and `G'` are compatible and
`F' ∩ G' = K`. -/
@[montpellier "156-6, 76"]
def CorMain : Prop :=
  ∀ F G F' G' K : 𝔉, G ≤ F → A.ll F' F → A.ll G' G → A.IsRestr F' G K → K ≤ G' →
    Compat F' G' ∧ IsGLB {F', G'} K

/-- **Corollaire Main** (page 76), for multistrates, with the interior refinements of the page:
for `Y ≤ X` in `𝓜`, `X' ≪̊ X`, `Y' ≪̊ Y` and `K = X'|Y`, if `K ≬ Y'` then `X' ≬ Y'`. -/
@[montpellier "156-6, 76"]
def CorMainMult : Prop :=
  ∀ X Y X' Y' K : 𝔉, IsMult X → IsMult Y → Y ≤ X → IntLl A.ll X' X → IntLl A.ll Y' Y →
    A.IsRestr X' Y K → Compat K Y' → Compat X' Y'

variable {A}

/-- A finite family of pairwise compatible figures is majorised (At 1, At 3). -/
theorem bddAbove_of_pairwise_finset (A : Atelier 𝔉) (s : Finset 𝔉)
    (hs : ∀ a ∈ s, ∀ b ∈ s, Compat a b) :
    BddAbove (s : Set 𝔉) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A.at1.1.some, by simp⟩
  | @insert a s _ ih =>
    have ih' := ih fun b hb c hc =>
      hs b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    obtain ⟨t, ht⟩ := A.at1.2 _ ih'
    have hta : Compat t a := A.at3 t a fun X hX Y hY => by
      obtain ⟨b, hb, hXb⟩ := (mem_depl.1 hX).1 _ t ht (mem_depl.1 hX).2
      obtain ⟨H, hbH, haH⟩ :=
        le_of_compat (hs b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a s))
      exact compat_of_le (hXb.trans hbH) ((mem_depl.1 hY).2.trans haH)
    obtain ⟨H, htH, haH⟩ := le_of_compat hta
    refine ⟨H, fun c hc => ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hc
    rcases hc with rfl | hc
    · exact haH
    · exact (ht.1 (Finset.mem_coe.2 hc)).trans htH

/-- In a finite atelier, pairwise compatible families are majorised. -/
theorem coherentFamilies_of_finite (A : Atelier 𝔉) [Finite 𝔉] : CoherentFamilies 𝔉 :=
    fun S hS => by
  have h := bddAbove_of_pairwise_finset A (Set.toFinite S).toFinset
    (by simpa only [Set.Finite.mem_toFinset] using hS)
  rwa [Set.Finite.coe_toFinset] at h

/-- At 11 from its case of two strates, when pairwise compatible families are majorised. The
glued refinement is the supremum of the given ones; its restriction to a strate `X` is the given
`R X` because a strate of it refining `X` lies in `R Y` and refines the least strate `m ≤ X, Y`
of `F` that it refines (At 5), so lies in `R m ≤ R X`. -/
theorem at11_of_at11Pair (hc : CoherentFamilies 𝔉) (h : A.At11Pair) : A.At11 := by
  intro F R hR hRR
  have key : ∀ X ∈ depl F, ∀ Z ∈ depl F, Z ≤ X → ∀ W,
      (W ∈ depl (R X) ∧ A.ll W Z ↔ W ∈ depl (R Z)) := by
    intro X hX Z hZ hZX W
    rcases hZX.lt_or_eq with hlt | hEq
    · exact (Set.ext_iff.1 (hRR X hX Z hZ hlt).2 W).symm
    · subst hEq
      exact ⟨And.left, fun hW => ⟨hW, A.ll_of_le_of_ll (mem_depl.1 hW).2 (hR _ hZ)⟩⟩
  have hpair : ∀ a ∈ R '' depl F, ∀ b ∈ R '' depl F, Compat a b := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact h X Y (R X) (R Y) (mem_depl.1 hX).1 (mem_depl.1 hY).1
      (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hY).2) (hR X hX) (hR Y hY)
      fun Z W hZ hZX hZY =>
        (key X hX Z (mem_depl.2 ⟨hZ, hZX.trans (mem_depl.1 hX).2⟩) hZX W).trans
          (key Y hY Z (mem_depl.2 ⟨hZ, hZY.trans (mem_depl.1 hY).2⟩) hZY W).symm
  obtain ⟨F', hF'⟩ := A.at1.2 _ (hc _ hpair)
  have hstr : ∀ W ∈ depl F', ∃ Y ∈ depl F, W ≤ R Y := fun W hW => by
    obtain ⟨_, ⟨Y, hY, rfl⟩, hWY⟩ := (mem_depl.1 hW).1 _ F' hF' (mem_depl.1 hW).2
    exact ⟨Y, hY, hWY⟩
  refine ⟨F', (A.at4 F F').2 fun W hW => ?_, fun X hX => ⟨hF'.1 ⟨X, hX, rfl⟩, ?_⟩⟩
  · obtain ⟨Y, hY, hWY⟩ := hstr W hW
    exact ⟨Y, hY, A.ll_of_le_of_ll hWY (hR Y hY)⟩
  · ext W
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hW => ⟨depl_mono (hF'.1 ⟨X, hX, rfl⟩) hW,
      A.ll_of_le_of_ll (mem_depl.1 hW).2 (hR X hX)⟩, ?_⟩
    rintro ⟨hW, hWX⟩
    obtain ⟨Y, hY, hWY⟩ := hstr W hW
    have hWm := (mem_depl.1 hW).1
    have hWYl : A.ll W Y := A.ll_of_le_of_ll hWY (hR Y hY)
    obtain ⟨m, hm⟩ := A.at5 W F hWm (A.ll_of_ll_of_le hWYl (mem_depl.1 hY).2)
    have hmX : m ≤ X := hm.2 ⟨hX, hWX⟩
    have hmY : m ≤ Y := hm.2 ⟨hY, hWYl⟩
    have h1 : W ∈ depl (R m) := (key Y hY m hm.1.1 hmY W).1 ⟨mem_depl.2 ⟨hWm, hWY⟩, hm.1.2⟩
    exact ((key X hX m hm.1.1 hmX W).2 h1).1

/-! ## Q2: At 14 from At 9, At 10, At 11, At 13 -/

/-- A lieu `q ≪ F` not refining `G ≤ F` and a lieu `y ≪ G` are disjoint (At 10): their carriers
in `F` (At 5) are distinct, the first outside `G`, the second inside. -/
theorem disj_of_lieu_out (h10 : A.At10) {F G q y : 𝔉} (hGF : G ≤ F) (hq : A.IsLieu q)
    (hqF : A.ll q F) (hqG : ¬ A.ll q G) (hy : A.IsLieu y) (hyG : A.ll y G) : Disj q y := by
  have hqm := A.isMult_of_isLieu hq
  have hym := A.isMult_of_isLieu hy
  obtain ⟨m, hm⟩ := A.at5 q F hqm hqF
  obtain ⟨n, hn⟩ := A.at5 y F hym (A.ll_of_ll_of_le hyG hGF)
  obtain ⟨Z, hZ, hyZ⟩ := (A.at4 G y).1 hyG y (mem_depl_self hym)
  have hnZ : n ≤ Z := hn.2 ⟨depl_mono hGF hZ, hyZ⟩
  have hne : m ≠ n := by
    rintro rfl
    exact hqG (A.ll_of_ll_of_le hm.1.2 (hnZ.trans (mem_depl.1 hZ).2))
  exact h10 m n (mem_depl.1 hm.1.1).1 (mem_depl.1 hn.1.1).1 hne
    (compat_of_le (mem_depl.1 hm.1.1).2 (mem_depl.1 hn.1.1).2) q ⟨hq, intLl_of_isLeast hm⟩ y
    ⟨hy, intLl_of_isLeast hn⟩

/-- A lieu `q ≪ F` not refining `G ≤ F` is compatible with every refinement `G' ≪ G` (At 9,
At 10, At 3). -/
theorem compat_of_lieu_out (h9 : A.At9) (h10 : A.At10) {F G G' q : 𝔉} (hGF : G ≤ F)
    (hG' : A.ll G' G) (hq : A.IsLieu q) (hqF : A.ll q F) (hqG : ¬ A.ll q G) : Compat q G' := by
  refine A.at3 q G' fun X hX Y hY => ?_
  rw [depl_of_isLieu hq, Set.mem_singleton_iff] at hX
  subst hX
  have hYG : A.ll Y G := A.ll_of_le_of_ll (mem_depl.1 hY).2 hG'
  refine (h9 X Y (A.isMult_of_isLieu hq) (mem_depl.1 hY).1 fun x hx y hy => ?_).1
  have hxq : x = X := eq_of_isLieu_of_ll hq hx.1 hx.2
  subst hxq
  exact disj_of_lieu_out h10 hGF hq hqF hqG hy.1 (A.ll_trans _ _ _ hy.2 hYG)

/-- **At 14 (page 86) holds** in every atelier satisfying At 9, At 10, At 11, At 13 in which
pairwise compatible families are majorised. The subdivision: `G'` and a maximal family `T` of
pairwise compatible lieux of `F` not refining `G` (Zorn). Not the page's route (the page reduces
to `F ∈ 𝓜` by gluing). -/
theorem at14_of_coherent (hc : CoherentFamilies 𝔉) (h9 : A.At9) (h10 : A.At10) (h11 : A.At11)
    (h13 : A.At13) : A.At14 := by
  intro F G G' hGF hG'
  obtain ⟨T, ⟨hTL, hTc⟩, hTmax⟩ := zorn_subset
    {T : Set 𝔉 | T ⊆ {q | A.IsLieu q ∧ A.ll q F ∧ ¬ A.ll q G} ∧
      ∀ a ∈ T, ∀ b ∈ T, Compat a b} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨fun a ha => ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, has⟩ := Set.mem_sUnion.1 ha
      exact (hc hs).1 has
    intro a ha b hb
    obtain ⟨s, hs, ha⟩ := Set.mem_sUnion.1 ha
    obtain ⟨t, ht, hb⟩ := Set.mem_sUnion.1 hb
    rcases hch.total hs ht with hst | hts
    · exact (hc ht).2 a (hst ha) b hb
    · exact (hc hs).2 a ha b (hts hb))
  have hG'F : A.ll G' F := A.ll_of_ll_of_le hG'.1 hGF
  have hS : ∀ a ∈ insert G' T, ∀ b ∈ insert G' T, Compat a b := by
    have hqG' : ∀ q ∈ T, Compat q G' := fun q hq =>
      compat_of_lieu_out h9 h10 hGF hG'.1 (hTL hq).1 (hTL hq).2.1 (hTL hq).2.2
    rintro a (rfl | ha) b (rfl | hb)
    · exact compat_of_le le_rfl le_rfl
    · exact compat_comm.1 (hqG' b hb)
    · exact hqG' a ha
    · exact hTc a ha b hb
  obtain ⟨F', hF'⟩ := A.at1.2 _ (hc _ hS)
  have hG'F' : G' ≤ F' := hF'.1 (Set.mem_insert _ _)
  have hTF' : ∀ q ∈ T, q ≤ F' := fun q hq => hF'.1 (Set.mem_insert_of_mem _ hq)
  have hstr : ∀ W ∈ depl F', W ∈ depl G' ∨ W ∈ T := fun W hW => by
    obtain ⟨a, ha, hWa⟩ := (mem_depl.1 hW).1 _ F' hF' (mem_depl.1 hW).2
    rcases ha with rfl | ha
    · exact Or.inl (mem_depl.2 ⟨(mem_depl.1 hW).1, hWa⟩)
    · have hWa' : W ∈ depl a := mem_depl.2 ⟨(mem_depl.1 hW).1, hWa⟩
      rw [depl_of_isLieu (hTL ha).1, Set.mem_singleton_iff] at hWa'
      exact Or.inr (hWa' ▸ ha)
  have hF'F : A.ll F' F := (A.at4 F F').2 fun W hW => by
    have hWF : A.ll W F := by
      rcases hstr W hW with h | h
      · exact A.ll_of_le_of_ll (mem_depl.1 h).2 hG'F
      · exact (hTL h).2.1
    exact (A.at4 F W).1 hWF W (mem_depl_self (mem_depl.1 hW).1)
  refine ⟨F', ⟨hF'F, fun H hH => ?_⟩, hG'F', ?_⟩
  · by_contra hHF
    obtain ⟨z, hz, hzF'⟩ := exists_lieu_disj h9 h10 h11 h13 hF'F hH hHF
    by_cases hzG : A.ll z G
    · exact hz.1.1 (isBot_of_ll_of_ll (hG'.2 z (hzF'.mono_right hG'F')) (A.ll_refl z) hzG)
    · have hzc : ∀ b ∈ T, Compat z b := fun b hb => by
        obtain ⟨H, hzH, hF'H⟩ := le_of_compat hzF'.1
        exact compat_of_le hzH ((hTF' b hb).trans hF'H)
      have hins : insert z T ∈ {T : Set 𝔉 | T ⊆ {q | A.IsLieu q ∧ A.ll q F ∧ ¬ A.ll q G} ∧
          ∀ a ∈ T, ∀ b ∈ T, Compat a b} := by
        refine ⟨Set.insert_subset ⟨hz.1, hz.2, hzG⟩ hTL, ?_⟩
        rintro a (rfl | ha) b (rfl | hb)
        · exact compat_of_le le_rfl le_rfl
        · exact hzc b hb
        · exact compat_comm.1 (hzc a ha)
        · exact hTc a ha b hb
      have hzT : z ∈ T := hTmax hins (Set.subset_insert z T) (Set.mem_insert z T)
      exact hz.1.1 (hzF'.2 z le_rfl (hTF' z hzT))
  · ext W
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hW => ⟨depl_mono hG'F' hW, A.ll_of_le_of_ll (mem_depl.1 hW).2 hG'.1⟩, ?_⟩
    rintro ⟨hW, hWG⟩
    rcases hstr W hW with h | h
    · exact h
    · exact absurd hWG (hTL h).2.2

/-- **At 14 (page 86) holds in every finite atelier satisfying At 9, At 10, At 11, At 13**: on
finite ateliers the axiom the page posits is a consequence of the others. -/
theorem at14_of_finite [Finite 𝔉] (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13) :
    A.At14 :=
  at14_of_coherent (coherentFamilies_of_finite A) h9 h10 h11 h13

/-! ## Ateliers given by their multistrates -/

namespace SetModel

variable {M : Type*} [PartialOrder M] (C : M → M → Prop)

/-- A set figure on `M`: a down-set of pairwise compatible elements. -/
def IsFig (s : Set M) : Prop := IsLowerSet s ∧ ∀ i ∈ s, ∀ j ∈ s, C i j

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- `σ` identifies `𝔉` with the set figures on `M`, ordered by inclusion. -/
structure Rep (σ : 𝔉 → Set M) : Prop where
  /-- The order is inclusion. -/
  le_iff : ∀ p q, p ≤ q ↔ σ p ⊆ σ q
  /-- Every figure is a set figure. -/
  fig : ∀ p, IsFig C (σ p)
  /-- Every set figure is a figure. -/
  surj : ∀ s, IsFig C s → ∃ p, σ p = s
  /-- The principal down-sets are set figures. -/
  iic : ∀ i : M, IsFig C (Set.Iic i)

variable {C} {σ : 𝔉 → Set M} (R : Rep C σ)

namespace Rep

include R

theorem exists_iic (i : M) : ∃ p, σ p = Set.Iic i := R.surj _ (R.iic i)

omit R [PartialOrder 𝔉] in
theorem mem_of_eq_iic {p : 𝔉} {i : M} (hp : σ p = Set.Iic i) : i ∈ σ p := by
  rw [hp]
  exact Set.mem_Iic.2 le_rfl

theorem le_of_eq_iic {p F : 𝔉} {i : M} (hp : σ p = Set.Iic i) (hi : i ∈ σ F) : p ≤ F := by
  refine (R.le_iff p F).2 ?_
  rw [hp]
  exact fun j hj => (R.fig F).1 (Set.mem_Iic.1 hj) hi

theorem exists_isLUB {S : Set 𝔉} (hS : BddAbove S) :
    ∃ u, σ u = (⋃ p ∈ S, σ p) ∧ IsLUB S u := by
  obtain ⟨t, ht⟩ := hS
  have hfig : IsFig C (⋃ p ∈ S, σ p) := by
    refine ⟨fun i j hji hi => ?_, fun i hi j hj => ?_⟩
    · simp only [Set.mem_iUnion] at hi ⊢
      obtain ⟨p, hp, hip⟩ := hi
      exact ⟨p, hp, (R.fig p).1 hji hip⟩
    · simp only [Set.mem_iUnion] at hi hj
      obtain ⟨p, hp, hip⟩ := hi
      obtain ⟨q, hq, hjq⟩ := hj
      exact (R.fig t).2 i ((R.le_iff p t).1 (ht hp) hip) j ((R.le_iff q t).1 (ht hq) hjq)
  obtain ⟨u, hu⟩ := R.surj _ hfig
  refine ⟨u, hu, fun p hp => (R.le_iff p u).2 ?_, fun v hv => (R.le_iff u v).2 ?_⟩
  · rw [hu]
    exact Set.subset_biUnion_of_mem hp
  · rw [hu]
    exact Set.iUnion₂_subset fun p hp => (R.le_iff p v).1 (hv hp)

theorem sigma_eq_of_isLUB {S : Set 𝔉} {s : 𝔉} (h : IsLUB S s) : σ s = ⋃ p ∈ S, σ p := by
  obtain ⟨u, hu, hlub⟩ := R.exists_isLUB ⟨s, h.1⟩
  rw [h.unique hlub, hu]

/-- The multistrates are the principal down-sets. -/
theorem isMult_iff {X : 𝔉} : IsMult X ↔ ∃ i, σ X = Set.Iic i := by
  constructor
  · intro hX
    choose P hP using R.exists_iic
    have hlub : IsLUB (P '' σ X) X := by
      refine ⟨?_, fun v hv => (R.le_iff X v).2 fun i hi =>
        (R.le_iff _ v).1 (hv ⟨i, hi, rfl⟩) (mem_of_eq_iic (hP i))⟩
      rintro _ ⟨i, hi, rfl⟩
      exact R.le_of_eq_iic (hP i) hi
    obtain ⟨_, ⟨i, hi, rfl⟩, hXi⟩ := hX _ X hlub le_rfl
    refine ⟨i, Set.Subset.antisymm ?_ fun j hj => (R.fig X).1 (Set.mem_Iic.1 hj) hi⟩
    rw [← hP i]
    exact (R.le_iff _ _).1 hXi
  · rintro ⟨i, hi⟩ S s hs hXs
    have hmem : i ∈ σ s := (R.le_iff X s).1 hXs (mem_of_eq_iic hi)
    rw [R.sigma_eq_of_isLUB hs, Set.mem_iUnion₂] at hmem
    obtain ⟨p, hp, hip⟩ := hmem
    exact ⟨p, hp, R.le_of_eq_iic hi hip⟩

theorem at1 : Nonempty 𝔉 ∧ ∀ S : Set 𝔉, BddAbove S → ∃ s, IsLUB S s :=
  ⟨⟨(R.surj ∅ ⟨fun _ _ _ h => h.elim, by simp⟩).choose⟩,
    fun _ hS => (R.exists_isLUB hS).imp fun _ h => h.2⟩

theorem at2 (F : 𝔉) : IsLUB (depl F) F := by
  refine ⟨fun X hX => (mem_depl.1 hX).2, fun v hv => (R.le_iff F v).2 fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := R.exists_iic i
  exact (R.le_iff p v).1 (hv (mem_depl.2 ⟨R.isMult_iff.2 ⟨i, hp⟩, R.le_of_eq_iic hp hi⟩))
    (mem_of_eq_iic hp)

theorem at3 (F G : 𝔉) (h : ∀ X ∈ depl F, ∀ Y ∈ depl G, Compat X Y) : Compat F G := by
  have key : ∀ i ∈ σ F, ∀ j ∈ σ G, ∃ H, i ∈ σ H ∧ j ∈ σ H := fun i hi j hj => by
    obtain ⟨p, hp⟩ := R.exists_iic i
    obtain ⟨q, hq⟩ := R.exists_iic j
    obtain ⟨H, hpH, hqH⟩ := le_of_compat (h p (mem_depl.2 ⟨R.isMult_iff.2 ⟨i, hp⟩,
      R.le_of_eq_iic hp hi⟩) q (mem_depl.2 ⟨R.isMult_iff.2 ⟨j, hq⟩, R.le_of_eq_iic hq hj⟩))
    exact ⟨H, (R.le_iff p H).1 hpH (mem_of_eq_iic hp),
      (R.le_iff q H).1 hqH (mem_of_eq_iic hq)⟩
  have hfig : IsFig C (σ F ∪ σ G) := by
    refine ⟨fun a b hba ha => ha.elim (fun h => Or.inl ((R.fig F).1 hba h))
      (fun h => Or.inr ((R.fig G).1 hba h)), ?_⟩
    rintro i (hi | hi) j (hj | hj)
    · exact (R.fig F).2 i hi j hj
    · obtain ⟨H, h1, h2⟩ := key i hi j hj
      exact (R.fig H).2 i h1 j h2
    · obtain ⟨H, h1, h2⟩ := key j hj i hi
      exact (R.fig H).2 i h2 j h1
    · exact (R.fig G).2 i hi j hj
  obtain ⟨u, hu⟩ := R.surj _ hfig
  refine compat_of_le ((R.le_iff F u).2 ?_) ((R.le_iff G u).2 ?_)
  · rw [hu]
    exact Set.subset_union_left
  · rw [hu]
    exact Set.subset_union_right

theorem at4 {r : M → M → Prop} {ll : 𝔉 → 𝔉 → Prop}
    (hll : ∀ p q, ll p q ↔ ∀ i ∈ σ p, ∃ j ∈ σ q, r i j) (hr : ∀ i j, i ≤ j → r i j)
    (hrt : ∀ i j k, r i j → r j k → r i k) (F G : 𝔉) :
    ll G F ↔ ∀ X ∈ depl G, ∃ Y ∈ depl F, ll X Y := by
  constructor
  · intro h X hX
    obtain ⟨i, hi⟩ := R.isMult_iff.1 (mem_depl.1 hX).1
    obtain ⟨j, hj, hij⟩ :=
      (hll G F).1 h i ((R.le_iff X G).1 (mem_depl.1 hX).2 (mem_of_eq_iic hi))
    obtain ⟨q, hq⟩ := R.exists_iic j
    refine ⟨q, mem_depl.2 ⟨R.isMult_iff.2 ⟨j, hq⟩, R.le_of_eq_iic hq hj⟩,
      (hll X q).2 fun k hk => ⟨j, mem_of_eq_iic hq, hrt k i j (hr k i ?_) hij⟩⟩
    exact Set.mem_Iic.1 (hi ▸ hk)
  · intro h
    refine (hll G F).2 fun i hi => ?_
    obtain ⟨p, hp⟩ := R.exists_iic i
    obtain ⟨Y, hY, hpY⟩ := h p (mem_depl.2 ⟨R.isMult_iff.2 ⟨i, hp⟩, R.le_of_eq_iic hp hi⟩)
    obtain ⟨j, hj, hij⟩ := (hll p Y).1 hpY i (mem_of_eq_iic hp)
    exact ⟨j, (R.le_iff Y F).1 (mem_depl.1 hY).2 hj, hij⟩

end Rep

/-- The atelier of the set figures on `M`, with `G ≪ F` iff every element of `G` refines (`r`)
one of `F`; At 1 to At 4 hold by construction, At 5 to At 7 are hypotheses. -/
def toAtelier (R : Rep C σ) (ll : 𝔉 → 𝔉 → Prop) (r : M → M → Prop)
    (hll : ∀ p q, ll p q ↔ ∀ i ∈ σ p, ∃ j ∈ σ q, r i j) (hr : ∀ i j, i ≤ j → r i j)
    (hrt : ∀ i j k, r i j → r j k → r i k) (hanti : ∀ p q, ll p q → ll q p → p = q)
    (h5 : ∀ X F : 𝔉, IsMult X → ll X F → ∃ Y, IsLeast {Y | Y ∈ depl F ∧ ll X Y} Y)
    (h6 : ∀ X Y : 𝔉, IsMult X → IsMult Y → Compat X Y → ll X Y → X ≤ Y)
    (h7 : ∀ X Y Z : 𝔉, IsMult X → IsMult Y → IsMult Z → IntLl ll X Y → IntLl ll Y Z →
      IntLl ll X Z) : Atelier 𝔉 where
  ll := ll
  ll_refl p := (hll p p).2 fun i hi => ⟨i, hi, hr i i le_rfl⟩
  ll_trans p q s hpq hqs := (hll p s).2 fun i hi => by
    obtain ⟨j, hj, hij⟩ := (hll p q).1 hpq i hi
    obtain ⟨k, hk, hjk⟩ := (hll q s).1 hqs j hj
    exact ⟨k, hk, hrt i j k hij hjk⟩
  ll_antisymm := hanti
  ll_of_le p q h := (hll p q).2 fun i hi => ⟨i, (R.le_iff p q).1 h hi, hr i i le_rfl⟩
  at1 := R.at1
  at2 := R.at2
  at3 := R.at3
  at4 := R.at4 hll hr hrt
  at5 := h5
  at6 := h6
  at7 := h7

end SetModel

end Atelier

open Atelier (IsMult depl Compat Disj IntLl isLeast_iff' isRestr_iff)

/-! ## Q1: the atelier `Ex6` -/

namespace Ex6

/-- The six multistrates of `Ex6`. -/
inductive Pt
  /-- The multistrate. -/
  | x
  /-- Its face. -/
  | y
  /-- The lieu on the face, also a face of `u`. -/
  | w
  /-- The refinement of `x`. -/
  | u
  /-- The lieu interior to `x` and to `u`. -/
  | d
  /-- The lieu interior to `y`. -/
  | f
  deriving DecidableEq, Fintype

namespace Pt

/-- The order on the multistrates: `y < x`, `w < y`, `w < x`, `w < u`. -/
def le (i j : Pt) : Prop := i = j ∨ (i = y ∧ j = x) ∨ (i = w ∧ (j = x ∨ j = y ∨ j = u))

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem le_trans' : ∀ i j k : Pt, le i j → le j k → le i k := by decide +kernel

theorem le_antisymm' : ∀ i j : Pt, le i j → le j i → i = j := by decide +kernel

instance : PartialOrder Pt where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := le_trans'
  le_antisymm := le_antisymm'

instance (i j : Pt) : Decidable (i ≤ j) := inferInstanceAs (Decidable (le i j))

/-- The refinement on the multistrates: `≤`, `u ≪ x`, `d ≪ u`, `d ≪ x`, `f ≪ y`, `f ≪ x`. -/
def r (i j : Pt) : Prop :=
  i ≤ j ∨ (i = u ∧ j = x) ∨ (i = d ∧ (j = x ∨ j = u)) ∨ (i = f ∧ (j = x ∨ j = y))

instance : DecidableRel r := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The compatible pairs that are not comparable: `y, d`; `w, d`; `w, f`; `u, f`; `d, f`. -/
def cp (i j : Pt) : Prop :=
  (i = y ∧ j = d) ∨ (i = w ∧ j = d) ∨ (i = w ∧ j = f) ∨ (i = u ∧ j = f) ∨ (i = d ∧ j = f)

instance : DecidableRel cp := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The compatibility of multistrates. -/
def C (i j : Pt) : Prop := i ≤ j ∨ j ≤ i ∨ cp i j ∨ cp j i

instance : DecidableRel C := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

end Pt

end Ex6

/-- The thirteen figures of `Ex6`, named by their strates. -/
inductive Ex6
  /-- The empty figure. -/
  | bot
  /-- `{w}`. -/
  | w
  /-- `{y, w}`, the face. -/
  | y
  /-- `{x, y, w}`, the multistrate. -/
  | x
  /-- `{u, w}`, the refinement. -/
  | u
  /-- `{d}`. -/
  | d
  /-- `{w, d}`. -/
  | wd
  /-- `{y, w, d}`. -/
  | yd
  /-- `{f}`. -/
  | f
  /-- `{w, f}`. -/
  | wf
  /-- `{u, w, f}`. -/
  | uf
  /-- `{d, f}`. -/
  | df
  /-- `{w, d, f}`. -/
  | wdf
  deriving DecidableEq, Fintype

namespace Ex6

/-- The strates of a figure. -/
def pts : Ex6 → List Pt
  | bot => []
  | w => [.w]
  | y => [.y, .w]
  | x => [.x, .y, .w]
  | u => [.u, .w]
  | d => [.d]
  | wd => [.w, .d]
  | yd => [.y, .w, .d]
  | f => [.f]
  | wf => [.w, .f]
  | uf => [.u, .w, .f]
  | df => [.d, .f]
  | wdf => [.w, .d, .f]

/-- The order: inclusion of the sets of strates. -/
def le (p q : Ex6) : Prop := ∀ i, i ∈ pts p → i ∈ pts q

instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (∀ _, _))

theorem le_antisymm' : ∀ p q : Ex6, le p q → le q p → p = q := by decide +kernel

instance : PartialOrder Ex6 where
  le := le
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ i hi := h₂ i (h₁ i hi)
  le_antisymm := le_antisymm'

instance (p q : Ex6) : Decidable (p ≤ q) := inferInstanceAs (Decidable (le p q))

instance (p q : Ex6) : Decidable (p < q) := inferInstanceAs (Decidable (p ≤ q ∧ ¬ q ≤ p))

/-- The refinement: every strate of `p` refines one of `q`. -/
def ll (p q : Ex6) : Prop := ∀ i, i ∈ pts p → ∃ j, j ∈ pts q ∧ Pt.r i j

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (∀ _, _))

/-- The set of strates. -/
def σ (p : Ex6) : Set Pt := {i | i ∈ pts p}

theorem fig_dec : ∀ p : Ex6, (∀ i j : Pt, j ≤ i → i ∈ pts p → j ∈ pts p) ∧
    ∀ i, i ∈ pts p → ∀ j, j ∈ pts p → Pt.C i j := by decide +kernel

theorem surj_dec : ∀ g : Pt → Bool, ((∀ i j : Pt, j ≤ i → g i = true → g j = true) ∧
    ∀ i, g i = true → ∀ j, g j = true → Pt.C i j) → ∃ p : Ex6, ∀ i, i ∈ pts p ↔ g i = true := by
  decide +kernel

theorem iic_dec : ∀ i j k : Pt, j ≤ i → k ≤ i → Pt.C j k := by decide +kernel

theorem rep : Atelier.SetModel.Rep Pt.C σ where
  le_iff _ _ := Iff.rfl
  fig p := ⟨fun i j hji hi => ((fig_dec p).1 i j hji hi), fun i hi j hj => (fig_dec p).2 i hi j hj⟩
  surj s hs := by
    classical
    obtain ⟨p, hp⟩ := surj_dec (fun i => decide (i ∈ s))
      ⟨fun i j hji hi => by simpa using hs.1 hji (by simpa using hi),
        fun i hi j hj => hs.2 i (by simpa using hi) j (by simpa using hj)⟩
    exact ⟨p, Set.ext fun i => by simpa [σ] using hp i⟩
  iic i := ⟨fun _ _ hba ha => Set.mem_Iic.2 (hba.trans (Set.mem_Iic.1 ha)),
    fun j hj k hk => iic_dec i j k hj hk⟩

theorem isMult_iff (p : Ex6) : IsMult p ↔ ∃ i : Pt, ∀ k, k ∈ pts p ↔ k ≤ i := by
  rw [rep.isMult_iff]
  simp only [Set.ext_iff, σ, Set.mem_ofPred_eq, Set.mem_Iic]

instance : DecidablePred (IsMult : Ex6 → Prop) := fun p =>
  decidable_of_iff _ (isMult_iff p).symm

theorem hll : ∀ p q : Ex6, ll p q ↔ ∀ i ∈ σ p, ∃ j ∈ σ q, Pt.r i j := fun _ _ => Iff.rfl

theorem hr : ∀ i j : Pt, i ≤ j → Pt.r i j := fun _ _ h => Or.inl h

theorem hrt : ∀ i j k : Pt, Pt.r i j → Pt.r j k → Pt.r i k := by decide +kernel

theorem hanti : ∀ p q : Ex6, ll p q → ll q p → p = q := by decide +kernel

theorem h5 : ∀ X F : Ex6, IsMult X → ll X F → ∃ Y, IsLeast {Y | Y ∈ depl F ∧ ll X Y} Y := by
  simp only [isLeast_iff', Set.mem_ofPred_eq]
  decide +kernel

theorem h6 : ∀ X Y : Ex6, IsMult X → IsMult Y → Compat X Y → ll X Y → X ≤ Y := by
  decide +kernel

theorem h7 : ∀ X Y Z : Ex6, IsMult X → IsMult Y → IsMult Z → IntLl ll X Y → IntLl ll Y Z →
    IntLl ll X Z := by
  decide +kernel

/-- The atelier `Ex6` (At 1 to At 7). -/
def atelier : Atelier Ex6 :=
  Atelier.SetModel.toAtelier rep ll Pt.r hll hr hrt hanti h5 h6 h7

instance : DecidableRel atelier.ll := inferInstanceAs (DecidableRel ll)

theorem at8 : atelier.At8 := by
  unfold Atelier.At8
  decide +kernel

theorem at9 : atelier.At9 := by
  unfold Atelier.At9
  simp only [Atelier.mem_omb]
  decide +kernel

theorem at10 : atelier.At10 := by
  unfold Atelier.At10
  simp only [Atelier.mem_ombInt]
  decide +kernel

theorem at11Pair : atelier.At11Pair := by
  unfold Atelier.At11Pair
  decide +kernel

theorem at11 : atelier.At11 :=
  Atelier.at11_of_at11Pair (Atelier.coherentFamilies_of_finite atelier) at11Pair

theorem at13 : atelier.At13 := by
  unfold Atelier.At13
  simp only [Atelier.mem_omb]
  decide +kernel

/-- The restriction of the refinement `u ≪ x` to the face `y` is the lieu `w`. -/
theorem isRestr_u_y : atelier.IsRestr u y w := by
  rw [isRestr_iff]
  decide +kernel

/-- `u` and `y` are not compatible. -/
theorem not_compat_u_y : ¬ Compat u y := by decide +kernel

/-- The Cor. Main of p. 76 for figures fails in `Ex6`: `F = x`, `G = y`, `F' = u`, `G' = y`. -/
theorem not_corMain : ¬ atelier.CorMain := fun h =>
  not_compat_u_y (h x y u y w (by decide +kernel) (by decide +kernel) (by decide +kernel)
    isRestr_u_y (by decide +kernel)).1

/-- The Corollaire Main of p. 76 for multistrates fails in `Ex6`, with the interior refinements
`u ≪̊ x` and `y ≪̊ y` of the page. -/
theorem not_corMainMult : ¬ atelier.CorMainMult := fun h =>
  not_compat_u_y (h x y u y w (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) isRestr_u_y (by decide +kernel))

/-- At 12 fails in `Ex6` (it implies the Cor. Main, `Atelier.corMain_76_mult`). -/
theorem not_at12 : ¬ atelier.At12 := fun h =>
  not_compat_u_y (Atelier.corMain_76_mult (X := x) (Y := y) (X' := u) (Y' := y) (K := w) h
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) isRestr_u_y (by decide +kernel))

end Ex6

namespace Atelier

/-- **Q1, page 76, answered: the Cor. Main for figures does not follow from At 1 to At 11**
(nor with At 13 added). The page asks « Est-ce que ça résulte des autres axiomes ? » and posits
At 12; the atelier `Ex6` satisfies At 1 to At 11 and At 13 and not the Cor. Main. -/
theorem corMain_not_of_at11 :
    ¬ ∀ (𝔉 : Type) [PartialOrder 𝔉] (A : Atelier 𝔉),
      A.At8 → A.At9 → A.At10 → A.At11 → A.At13 → A.CorMain := fun h =>
  Ex6.not_corMain (h Ex6 Ex6.atelier Ex6.at8 Ex6.at9 Ex6.at10 Ex6.at11 Ex6.at13)

/-- **Q1, page 76, answered: the Corollaire Main for multistrates does not follow from At 1 to
At 11** (nor with At 13 added), even with the interior refinements `≪̊` of the page. -/
theorem corMainMult_not_of_at11 :
    ¬ ∀ (𝔉 : Type) [PartialOrder 𝔉] (A : Atelier 𝔉),
      A.At8 → A.At9 → A.At10 → A.At11 → A.At13 → A.CorMainMult := fun h =>
  Ex6.not_corMainMult (h Ex6 Ex6.atelier Ex6.at8 Ex6.at9 Ex6.at10 Ex6.at11 Ex6.at13)

end Atelier


end Grothendieck.Folder156_6
