/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147AutomorphismGroups
public import Grothendieck.Combinatorics.Folder147Contraction
import Grothendieck.Attr

/-!
# Folder 147, pages 55–58: stable graphs of modular dimension 1 and 2

The modular dimension (67) of a stable graph is the sum of the non-negative numbers
`δ_α = 3 (g_α - 1) + ν̂_α`. This file proves what pp. 55–58 deduce from it, and completes
`Folder147AutomorphismGroups` for the isolated vertices (70) and for the images in `𝔖₄` of (73).

* `Stable.vertexDim_eq_one_iff`, `Stable.vertexDim_eq_two_iff`: `δ_α = 1` for the types `(1, 1)` and
  `(0, 4)` (p. 55, (68)), `δ_α = 2` for `(0, 5)` and `(1, 2)` (p. 58, 1°).
* `Stable.modularDim_eq_one_iff`: the graphs of modular dimension `1` (p. 55, (68) and (69)).
* `Stable.modularDim_eq_two_iff`: the graphs of modular dimension `2` (p. 58, 1° and 2°).
* `fourPoints`, `genusOnePoint`: the isolated vertices of (70); `IsMD.classification_isolated`: they
  are the MD-graphs of modular dimension `1` without edge; their groups are `𝔖₄` and `1`.
* `WeightedGraph.starHom`: the homomorphism (72), the action of `Γ` on the half-edges at a vertex
  which all automorphisms fix; `IsMD.exists_forall_fixed` gives this vertex in dimension `1`.
* `range_starHom_threeTwo`, `starHom_loopTwo_injective`: the images of (73), isomorphic to `𝔖₃` for
  the first graph and to `Γ` for the second one.

P. 57 also says, « sauf erreur », that the image of (72) must be able to be any subgroup of `𝔖₄`.
`Folder147ImageS4` proves that it is never `𝔄₄`, and `Folder147ImagesRealised` that every other
subgroup occurs.

## References

* A. Grothendieck, folder 147, pp. 55–58, transcription `transcripts/147/batch-03.fr.tex` (the
  facsimile was read for pp. 57 and 58 only).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

namespace WeightedGraph

/-! ### Dimension one and two -/

section Dim

variable {S H : Type*} [Fintype H] [DecidableEq S] {G : WeightedGraph S H}

/-- P. 55, (68): the vertices with `δ_α = 1` are those of type `(1, 1)` and `(0, 4)`. -/
@[montpellier "147, 55"]
theorem Stable.vertexDim_eq_one_iff (hG : G.Stable) (α : S) :
    3 * ((G.genus α : ℤ) - 1) + G.valence α = 1 ↔
      (G.genus α = 1 ∧ G.valence α = 1) ∨ (G.genus α = 0 ∧ G.valence α = 4) := by
  have := hG α
  lia

/-- P. 58, 1°: the vertices with `δ_α = 2` are those of type `(0, 5)` and `(1, 2)`. -/
@[montpellier "147, 58"]
theorem Stable.vertexDim_eq_two_iff (hG : G.Stable) (α : S) :
    3 * ((G.genus α : ℤ) - 1) + G.valence α = 2 ↔
      (G.genus α = 0 ∧ G.valence α = 5) ∨ (G.genus α = 1 ∧ G.valence α = 2) := by
  have := hG α
  lia

/-- A sum of non-negative integers is `1` when one term is `1` and the others `0`. -/
theorem sum_eq_one_iff_aux {T : Type*} (s : Finset T) (f : T → ℤ)
    (hf : ∀ α, 0 ≤ f α) :
    ∑ α ∈ s, f α = 1 ↔ ∃ α ∈ s, f α = 1 ∧ ∀ β ∈ s, β ≠ α → f β = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨α, hα, h1⟩ : ∃ α ∈ s, f α ≠ 0 := by
      by_contra! h1
      rw [sum_eq_zero h1] at h
      lia
    have h2 := add_sum_erase s f hα
    have h3 : 0 ≤ ∑ β ∈ s.erase α, f β := sum_nonneg fun β _ => hf β
    have h4 := hf α
    refine ⟨α, hα, by lia, fun β hβ hβα => ?_⟩
    exact (sum_eq_zero_iff_of_nonneg fun β _ => hf β).1 (by lia : ∑ β ∈ s.erase α, f β = 0) β
      (mem_erase.2 ⟨hβα, hβ⟩)
  · rintro ⟨α, hα, h1, h2⟩
    rw [← add_sum_erase s f hα, h1, sum_eq_zero fun β hβ =>
      h2 β (mem_erase.1 hβ).2 (mem_erase.1 hβ).1, add_zero]

/-- A sum of non-negative integers is `2` when one term is `2`, or two terms are `1`, and the others
are `0`. -/
theorem sum_eq_two_iff_aux {T : Type*} [Fintype T] (f : T → ℤ) (hf : ∀ α, 0 ≤ f α) :
    ∑ α, f α = 2 ↔ (∃ α, f α = 2 ∧ ∀ β, β ≠ α → f β = 0) ∨
      ∃ α β, α ≠ β ∧ f α = 1 ∧ f β = 1 ∧ ∀ γ, γ ≠ α → γ ≠ β → f γ = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨α, h1⟩ : ∃ α, f α ≠ 0 := by
      by_contra! h1
      rw [sum_eq_zero fun α _ => h1 α] at h
      lia
    have h2 := add_sum_erase univ f (mem_univ α)
    have h3 : 0 ≤ ∑ β ∈ univ.erase α, f β := sum_nonneg fun β _ => hf β
    have h4 := hf α
    rcases (by lia : f α = 2 ∨ f α = 1) with h5 | h5
    · refine .inl ⟨α, h5, fun β hβ => ?_⟩
      exact (sum_eq_zero_iff_of_nonneg fun β _ => hf β).1
        (by lia : ∑ β ∈ univ.erase α, f β = 0) β (mem_erase.2 ⟨hβ, mem_univ β⟩)
    · obtain ⟨β, hβ, h6, h7⟩ := (sum_eq_one_iff_aux (univ.erase α) f hf).1 (by lia)
      exact .inr ⟨α, β, (mem_erase.1 hβ).1.symm, h5, h6, fun γ h8 h9 =>
        h7 γ (mem_erase.2 ⟨h8, mem_univ γ⟩) h9⟩
  · rintro (⟨α, h1, h2⟩ | ⟨α, β, hαβ, h1, h2, h3⟩)
    · rw [← add_sum_erase univ f (mem_univ α), h1, sum_eq_zero fun β hβ =>
        h2 β (mem_erase.1 hβ).1, add_zero]
    · rw [← add_sum_erase univ f (mem_univ α), h1, (sum_eq_one_iff_aux (univ.erase α) f hf).2
        ⟨β, mem_erase.2 ⟨hαβ.symm, mem_univ β⟩, h2, fun γ hγ h8 => h3 γ (mem_erase.1 hγ).1 h8⟩]
      norm_num

variable [Fintype S]

/-- P. 55, (68) and (69): a stable graph has modular dimension `1` when one vertex is of type
`(1, 1)` or `(0, 4)` and the others are of genus `0` and total weight `3`. -/
@[montpellier "147, 55"]
theorem Stable.modularDim_eq_one_iff (hG : G.Stable) : G.modularDim = 1 ↔
    ∃ α₀, ((G.genus α₀ = 1 ∧ G.valence α₀ = 1) ∨ (G.genus α₀ = 0 ∧ G.valence α₀ = 4)) ∧
      ∀ α, α ≠ α₀ → G.genus α = 0 ∧ G.valence α = 3 := by
  rw [modularDim, sum_eq_one_iff_aux _ _ fun α => hG.vertexDim_nonneg α]
  simp only [mem_univ, true_and, forall_const, hG.vertexDim_eq_one_iff, hG.vertexDim_eq_zero_iff]

/-- P. 58, 1° and 2°: a stable graph has modular dimension `2` when either one vertex is of type
`(0, 5)` or `(1, 2)`, or two vertices are each of type `(1, 1)` or `(0, 4)`, the others being of
genus `0` and total weight `3`. -/
@[montpellier "147, 58"]
theorem Stable.modularDim_eq_two_iff (hG : G.Stable) : G.modularDim = 2 ↔
    (∃ α₀, ((G.genus α₀ = 0 ∧ G.valence α₀ = 5) ∨ (G.genus α₀ = 1 ∧ G.valence α₀ = 2)) ∧
      ∀ α, α ≠ α₀ → G.genus α = 0 ∧ G.valence α = 3) ∨
    ∃ α₀ α₁, α₀ ≠ α₁ ∧
      ((G.genus α₀ = 1 ∧ G.valence α₀ = 1) ∨ (G.genus α₀ = 0 ∧ G.valence α₀ = 4)) ∧
      ((G.genus α₁ = 1 ∧ G.valence α₁ = 1) ∨ (G.genus α₁ = 0 ∧ G.valence α₁ = 4)) ∧
      ∀ α, α ≠ α₀ → α ≠ α₁ → G.genus α = 0 ∧ G.valence α = 3 := by
  simp only [← hG.vertexDim_eq_one_iff, ← hG.vertexDim_eq_two_iff, ← hG.vertexDim_eq_zero_iff]
  exact sum_eq_two_iff_aux _ hG.vertexDim_nonneg

/-- P. 57: in modular dimension `1` there is a vertex, the one of (68), which all automorphisms
fix. -/
theorem IsMD.exists_forall_fixed (hG : G.IsMD) (h : G.modularDim = 1) : ∃ α₀,
    ((G.genus α₀ = 1 ∧ G.valence α₀ = 1) ∨ (G.genus α₀ = 0 ∧ G.valence α₀ = 4)) ∧
      ∀ p ∈ G.autGroup, p.1 α₀ = α₀ := by
  obtain ⟨α₀, h1, h2⟩ := hG.stable.modularDim_eq_one_iff.1 h
  refine ⟨α₀, h1, fun p hp => ?_⟩
  by_contra h3
  have h4 := h2 _ h3
  have h5 := (G.autGroupEquivIso ⟨p, hp⟩).valence_eq α₀
  have h6 := hp.2.2 α₀
  change G.valence (p.1 α₀) = _ at h5
  lia

end Dim

/-! ### The action on the half-edges at a vertex -/

section Star

variable {S H : Type*} (G : WeightedGraph S H)

/-- P. 57, (72): the action of `Γ = Aut(G)` on the half-edges at a vertex `α₀` fixed by all the
automorphisms. -/
def starHom {α₀ : S} (hα : ∀ p ∈ G.autGroup, p.1 α₀ = α₀) :
    G.autGroup →* Equiv.Perm {h // G.origin h = α₀} where
  toFun p := p.val.2.subtypePerm fun h => by
    rw [p.property.1]
    exact ⟨fun h1 => p.val.1.injective (h1.trans (hα _ p.property).symm), fun h1 => by
      rw [h1]
      exact hα _ p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem coe_starHom {α₀ : S} (hα : ∀ p ∈ G.autGroup, p.1 α₀ = α₀) (p : G.autGroup)
    (h : {h // G.origin h = α₀}) : (G.starHom hα p h : H) = p.val.2 h := rfl

end Star

end WeightedGraph

open WeightedGraph

/-! ### The isolated vertices of (70) -/

/-- P. 56, (70), first graph: one vertex of genus `0` with four marked points. -/
def fourPoints : WeightedGraph (Fin 1) (Fin 4) where
  origin := ![0, 0, 0, 0]
  inv := ![0, 1, 2, 3]
  inv_inv := by decide
  genus := ![0]

/-- P. 56, (70), second graph: one vertex of genus `1` with one marked point. -/
def genusOnePoint : WeightedGraph (Fin 1) (Fin 1) where
  origin := ![0]
  inv := ![0]
  inv_inv := by decide
  genus := ![1]

theorem isMD_fourPoints : fourPoints.IsMD :=
  ⟨connected_of_reachable 0 fun α => by rw [Subsingleton.elim α 0], by decide⟩

theorem isMD_genusOnePoint : genusOnePoint.IsMD :=
  ⟨connected_of_reachable 0 fun α => by rw [Subsingleton.elim α 0], by decide⟩

/-- The two graphs of (70) have modular dimension `1` and no edge. -/
@[montpellier "147, 56"]
theorem modularDim_isolated : (fourPoints.modularDim = 1 ∧ fourPoints.edges = ∅) ∧
    genusOnePoint.modularDim = 1 ∧ genusOnePoint.edges = ∅ := by
  decide

/-- Pp. 56–57: an MD-graph of modular dimension `1` and of ambient dimension `1`, that is without
edge, is one of the two graphs of (70). -/
@[montpellier "147, 56–57"]
theorem _root_.Grothendieck.Folder147.WeightedGraph.IsMD.classification_isolated {S H : Type*}
    [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq H] {G : WeightedGraph S H} (hG : G.IsMD)
    (h1 : G.modularDim = 1) (h2 : G.ambientDim = 1) :
    Nonempty (Iso fourPoints G) ∨ Nonempty (Iso genusOnePoint G) := by
  obtain ⟨hS, hinv⟩ := (modularDim_eq_ambientDim_iff_unique hG.connected).1 (h1.trans h2.symm)
  obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 hS
  obtain ⟨α₀, h3, -⟩ := hG.stable.modularDim_eq_one_iff.1 h1
  obtain rfl := hα α₀
  have h4 : G.valence α₀ = Fintype.card H := by
    rw [valence, filter_true_of_mem fun h _ => hα _, card_univ]
  let v : Fin 1 ≃ S := ⟨fun _ => α₀, fun _ => 0, fun _ => Subsingleton.elim _ _,
    fun β => (hα β).symm⟩
  rcases h3 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · right
    refine ⟨⟨v, (Fintype.equivFinOfCardEq (h4.symm.trans h6)).symm, fun h => hα _, fun h => ?_,
      fun β => ?_⟩⟩
    · rw [hinv, Subsingleton.elim (genusOnePoint.inv h) h]
    · rw [Subsingleton.elim β 0]
      exact h5
  · left
    refine ⟨⟨v, (Fintype.equivFinOfCardEq (h4.symm.trans h6)).symm, fun h => hα _, fun h => ?_,
      fun β => ?_⟩⟩
    · rw [hinv, (by decide : ∀ h, fourPoints.inv h = h) h]
    · rw [Subsingleton.elim β 0]
      exact h5

/-- P. 56, (70): the group of the vertex of genus `0` with four marked points is `𝔖₄`. -/
@[montpellier "147, 56"]
noncomputable def autFourPoints : Equiv.Perm (Fin 4) ≃* fourPoints.autGroup :=
  autEquiv (MonoidHom.inr _ _) (by decide) (fun γ => ⟨fun _ => Subsingleton.elim _ _, fun h => by
      rw [(by decide : ∀ h, fourPoints.inv h = h), (by decide : ∀ h, fourPoints.inv h = h)],
      fun _ => rfl⟩) (fun _ h => congrArg Prod.snd h) fun f hf _ _ _ =>
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun _ => rfl⟩

@[montpellier "147, 56"]
theorem fixLegs_fourPoints : fourPoints.fixLegs = ⊥ :=
  fixLegs_eq_bot autFourPoints fun γ h => Equiv.ext fun i => h i (by revert i; decide)

/-- P. 56, (70): the vertex of genus `1` with one marked point has no automorphism but the
identity. -/
@[montpellier "147, 56"]
theorem autGroup_genusOnePoint : genusOnePoint.autGroup = ⊥ ∧ genusOnePoint.fixLegs = ⊥ :=
  ⟨eq_bot_iff.2 fun p _ => Subgroup.mem_bot.2 (Subsingleton.elim p 1),
    eq_bot_iff.2 fun p _ => Subgroup.mem_bot.2 (Subtype.ext (Subsingleton.elim p.val 1))⟩

/-! ### The images of (73) -/

/-- The vertex of genus `0` and total weight `4` of `threeTwo` is fixed by the automorphisms. -/
theorem threeTwo_fixed : ∀ p ∈ threeTwo.autGroup, p.1 0 = 0 := by
  obtain ⟨α₀, h1, h2⟩ := isMD_threeTwo.exists_forall_fixed modularDim_eq_one.1
  obtain rfl : α₀ = 0 := (by decide : ∀ α, (threeTwo.genus α = 1 ∧ threeTwo.valence α = 1) ∨
    (threeTwo.genus α = 0 ∧ threeTwo.valence α = 4) → α = 0) α₀ h1
  exact h2

theorem loopTwo_fixed : ∀ p ∈ loopTwo.autGroup, p.1 0 = 0 := fun _ _ => Subsingleton.elim _ _

/-- The half-edges at the vertex `α₀` of the first two graphs of (73) are four in number, whence the
`𝔖₄` of the page. -/
theorem card_star : Fintype.card {h // threeTwo.origin h = 0} = 4 ∧
    Fintype.card {h // loopTwo.origin h = 0} = 4 := by decide

/-- P. 58, (73): the image of `Γ` in the group of the permutations of the four half-edges at `α₀`
is, for the first graph, isomorphic to `𝔖₃`. -/
@[montpellier "147, 58"]
theorem range_starHom_threeTwo :
    Nonempty ((threeTwo.starHom threeTwo_fixed).range ≃* Equiv.Perm (Fin 3)) := by
  let φ : Equiv.Perm (Fin 3) →* Equiv.Perm {h // threeTwo.origin h = 0} :=
    (threeTwo.starHom threeTwo_fixed).comp (autThreeTwo.toMonoidHom.comp (MonoidHom.inl _ _))
  have h1 : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro γ hγ
    have h2 : ∀ h : {h // threeTwo.origin h = 0}, (rhoThreeTwo (γ, 1)).2 h = h := fun h =>
      congrArg Subtype.val (DFunLike.congr_fun hγ h)
    revert h2
    clear hγ
    revert γ
    decide
  have h2 : (threeTwo.starHom threeTwo_fixed).range = φ.range := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      obtain ⟨γ, rfl⟩ := autThreeTwo.surjective p
      refine ⟨γ.1, Equiv.ext fun h => Subtype.ext ?_⟩
      change (rhoThreeTwo (γ.1, 1)).2 h = (rhoThreeTwo γ).2 h
      exact (by decide +kernel : ∀ (γ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) (h : Fin 7),
        threeTwo.origin h = 0 → (rhoThreeTwo (γ.1, 1)).2 h = (rhoThreeTwo γ).2 h) γ h h.property
    · rintro _ ⟨γ, rfl⟩
      exact ⟨_, rfl⟩
  rw [h2]
  exact ⟨(MonoidHom.ofInjective h1).symm⟩

/-- P. 58, (73): for the second graph the homomorphism (72) is injective, so its image is isomorphic
to `Γ`. -/
@[montpellier "147, 58"]
theorem starHom_loopTwo_injective : Function.Injective (loopTwo.starHom loopTwo_fixed) := by
  rw [injective_iff_map_eq_one]
  intro p hp
  refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Equiv.ext fun h => ?_))
  exact congrArg Subtype.val (DFunLike.congr_fun hp ⟨h, Subsingleton.elim _ _⟩)

/-- P. 58, (73): the image for the second graph is `𝔖₂ × 𝔖₂`. -/
@[montpellier "147, 58"]
theorem range_starHom_loopTwo : Nonempty ((loopTwo.starHom loopTwo_fixed).range ≃*
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) :=
  ⟨(autLoopTwo.trans (MonoidHom.ofInjective starHom_loopTwo_injective)).symm⟩

end Grothendieck.Folder147
