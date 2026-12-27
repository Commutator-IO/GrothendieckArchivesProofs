/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147DimensionZero
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Grothendieck.Attr

/-!
# Folder 147, pages 54 and 57–58: automorphism groups of small stable graphs

Page 54 gives, for each of the six MD-graphs of modular dimension `0` and ambient dimension at most
`2`, the group `Γ` of its automorphisms and the subgroup `Γ^!` of those which fix the marked points;
page 58 does the same for the three MD-graphs with one edge and ambient dimension `2` of
page 57.

## Main definitions

* `WeightedGraph.autGroup`: the group `Γ` of automorphisms, as pairs of permutations of the vertices
  and of the half-edges.
* `WeightedGraph.fixLegs`: the subgroup `Γ^!`.
* `threeTwo`, `loopTwo`, `genusOneTwo`: the three graphs of p. 57, (72); they are the only
  MD-graphs with one edge and ambient dimension `2` (`IsMD.classification_one_edge`).

## Main results

| graph | `Γ` | `Γ^!` | statements |
|---|---|---|---|
| `tripod` | `𝔖₃` | `1` | `autTripod`, `fixLegs_tripod` |
| `segment` | `D₄` (order 8) | `1` | `autSegment`, `fixLegs_segment` |
| `chain` | `D₄` (order 8) | `1` | `autChain`, `fixLegs_chain` |
| `loop` | `ℤ/2` | `ℤ/2` | `autLoop`, `fixLegs_loop` |
| `doubleEdge` | `D₂` (order 4) | `ℤ/2` | `autDoubleEdge`, `fixLegs_doubleEdge` |
| `loopTail` | `ℤ/2 × ℤ/2` | `ℤ/2` | `autLoopTail`, `fixLegs_loopTail` |
| `threeTwo` | `𝔖₃ × 𝔖₂` | `1` | `autThreeTwo`, `fixLegs_threeTwo` |
| `loopTwo` | `𝔖₂ × 𝔖₂` | `𝔖₂` | `autLoopTwo`, `fixLegs_loopTwo` |
| `genusOneTwo` | `𝔖₂` | `1` | `autGenusOneTwo`, `fixLegs_genusOneTwo` |

These are the groups given on the two pages. The images of `Γ` in `𝔖₄`, also given on page 58, are
in `Folder147DimensionOne`.

## Implementation notes

An automorphism of a graph whose vertices all have a half-edge is determined by its action on the
half-edges.
For each graph the group is written as an explicit homomorphism from the group named on the page;
that it is bijective is a finite check, in which the values of the automorphism on the half-edges
are enumerated one after the other so that few cases remain.

## References

* A. Grothendieck, folder 147, pp. 54, 57–58, transcription `transcripts/147/batch-03.fr.tex` (the
  facsimile was not consulted).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

namespace WeightedGraph

variable {S H : Type*} (G : WeightedGraph S H)

/-- The automorphism group `Γ = Aut(G)`: the pairs of permutations of the vertices and of the
half-edges compatible with the origins, the reversal and the genera. -/
def autGroup : Subgroup (Equiv.Perm S × Equiv.Perm H) where
  carrier := {p | (∀ h, G.origin (p.2 h) = p.1 (G.origin h)) ∧
    (∀ h, G.inv (p.2 h) = p.2 (G.inv h)) ∧ ∀ α, G.genus (p.1 α) = G.genus α}
  mul_mem' {p q} hp hq :=
    ⟨fun h => by simp [hp.1, hq.1], fun h => by simp [hp.2.1, hq.2.1],
      fun α => by simp [hp.2.2, hq.2.2]⟩
  one_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  inv_mem' {p} hp := by
    refine ⟨fun h => ?_, fun h => ?_, fun α => ?_⟩
    · obtain ⟨k, rfl⟩ := p.2.surjective h
      change G.origin (p.2.symm (p.2 k)) = p.1.symm (G.origin (p.2 k))
      rw [hp.1, p.1.symm_apply_apply, p.2.symm_apply_apply]
    · obtain ⟨k, rfl⟩ := p.2.surjective h
      change G.inv (p.2.symm (p.2 k)) = p.2.symm (G.inv (p.2 k))
      rw [hp.2.1, p.2.symm_apply_apply, p.2.symm_apply_apply]
    · obtain ⟨β, rfl⟩ := p.1.surjective α
      change G.genus (p.1.symm (p.1 β)) = G.genus (p.1 β)
      rw [hp.2.2, p.1.symm_apply_apply]

theorem mem_autGroup {p : Equiv.Perm S × Equiv.Perm H} : p ∈ G.autGroup ↔
    (∀ h, G.origin (p.2 h) = p.1 (G.origin h)) ∧
    (∀ h, G.inv (p.2 h) = p.2 (G.inv h)) ∧ ∀ α, G.genus (p.1 α) = G.genus α := Iff.rfl

instance [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
    (p : Equiv.Perm S × Equiv.Perm H) : Decidable (p ∈ G.autGroup) :=
  decidable_of_iff _ G.mem_autGroup.symm

/-- The automorphisms are the isomorphisms of `G` with itself. -/
def autGroupEquivIso : G.autGroup ≃ Iso G G where
  toFun p := ⟨p.val.1, p.val.2, p.property.1, p.property.2.1, p.property.2.2⟩
  invFun f := ⟨(f.vert, f.half), f.origin_half, f.inv_half, f.genus_vert⟩

/-- The subgroup `Γ^!` of the automorphisms which fix the marked points (p. 49, (59)). -/
def fixLegs : Subgroup G.autGroup where
  carrier := {p | ∀ h, G.inv h = h → (p : Equiv.Perm S × Equiv.Perm H).2 h = h}
  mul_mem' {p q} hp hq h hh := by
    change (p : Equiv.Perm S × Equiv.Perm H).2 ((q : Equiv.Perm S × Equiv.Perm H).2 h) = h
    rw [hq h hh, hp h hh]
  one_mem' _ _ := rfl
  inv_mem' {p} hp h hh := by
    change (p : Equiv.Perm S × Equiv.Perm H).2⁻¹ h = h
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (hp h hh).symm

theorem mem_fixLegs {p : G.autGroup} : p ∈ G.fixLegs ↔
    ∀ h, G.inv h = h → (p : Equiv.Perm S × Equiv.Perm H).2 h = h := Iff.rfl

variable {G}

/-- When every vertex has a half-edge, a homomorphism to the automorphism group which reaches every
permutation of the half-edges induced by an automorphism, and is injective, is an isomorphism. -/
noncomputable def autEquiv {Γ : Type*} [Group Γ] (ρ : Γ →* Equiv.Perm S × Equiv.Perm H)
    (hG : Function.Surjective G.origin) (hρ : ∀ γ, ρ γ ∈ G.autGroup)
    (hinj : ∀ γ, ρ γ = 1 → γ = 1)
    (hsurj : ∀ f : H → H, Function.Injective f → (∀ h, G.inv (f h) = f (G.inv h)) →
      (∀ h k, G.origin h = G.origin k → G.origin (f h) = G.origin (f k)) →
      (∀ h, G.genus (G.origin (f h)) = G.genus (G.origin h)) → ∃ γ, ∀ h, (ρ γ).2 h = f h) :
    Γ ≃* G.autGroup :=
  MulEquiv.ofBijective (ρ.codRestrict G.autGroup hρ) (by
    constructor
    · rw [injective_iff_map_eq_one]
      exact fun γ hγ => hinj γ (congrArg Subtype.val hγ)
    · rintro ⟨p, hp⟩
      obtain ⟨γ, hγ⟩ := hsurj p.2 p.2.injective hp.2.1
        (fun h k e => by rw [hp.1, hp.1, e]) (fun h => by rw [hp.1, hp.2.2])
      refine ⟨γ, Subtype.ext (Prod.ext (Equiv.ext fun α => ?_) (Equiv.ext hγ))⟩
      obtain ⟨h, rfl⟩ := hG α
      exact ((hρ γ).1 h).symm.trans ((congrArg G.origin (hγ h)).trans (hp.1 h)))

@[simp] theorem coe_autEquiv {Γ : Type*} [Group Γ] (ρ : Γ →* Equiv.Perm S × Equiv.Perm H)
    (hG hρ hinj hsurj) (γ : Γ) :
    (autEquiv (G := G) ρ hG hρ hinj hsurj γ : Equiv.Perm S × Equiv.Perm H) = ρ γ := rfl

/-- `Γ^!` is trivial when no element but `1` fixes the marked points. -/
theorem fixLegs_eq_bot {Γ : Type*} [Group Γ] (e : Γ ≃* G.autGroup)
    (h : ∀ γ, (∀ h, G.inv h = h → (e γ : Equiv.Perm S × Equiv.Perm H).2 h = h) → γ = 1) :
    G.fixLegs = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  obtain ⟨γ, rfl⟩ := e.surjective p
  rw [h γ hp, map_one]
  exact Subgroup.one_mem _

/-- `Γ^!` has two elements when `Γ` has exactly two elements which fix the marked points. -/
theorem nonempty_fixLegs_equiv {Γ : Type*} [Group Γ] (e : Γ ≃* G.autGroup) (γ₀ : Γ) (h1 : γ₀ ≠ 1)
    (h : ∀ γ, (∀ h, G.inv h = h → (e γ : Equiv.Perm S × Equiv.Perm H).2 h = h) ↔
      γ = 1 ∨ γ = γ₀) :
    Nonempty (G.fixLegs ≃* Multiplicative (ZMod 2)) := by
  have hc : Nat.card G.fixLegs = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨1, ⟨e γ₀, (h γ₀).2 (.inr rfl)⟩, fun h2 => h1 ?_, ?_⟩
    · have := congrArg Subtype.val h2
      exact e.injective (this.symm.trans (map_one e).symm)
    · rw [Set.eq_univ_iff_forall]
      rintro ⟨p, hp⟩
      obtain ⟨γ, rfl⟩ := e.surjective p
      rcases (h γ).1 hp with rfl | rfl
      · exact .inl (Subtype.ext (map_one e))
      · exact .inr rfl
  exact ⟨mulEquivOfPrimeCardEq (p := 2) hc (by simp)⟩

end WeightedGraph

open WeightedGraph

/-! ### Page 54: dimension zero -/

/-- The action of `𝔖₃` on the graph with one vertex and three marked points. -/
def rhoTripod : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 1) × Equiv.Perm (Fin 3) :=
  MonoidHom.inr _ _

/-- P. 54: the group of the vertex with three marked points is `𝔖₃`. -/
@[montpellier "147, 54"]
noncomputable def autTripod : Equiv.Perm (Fin 3) ≃* tripod.autGroup :=
  autEquiv rhoTripod (by decide) (by decide) (by decide) fun f hf _ _ _ =>
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun _ => rfl⟩

@[montpellier "147, 54"]
theorem fixLegs_tripod : tripod.fixLegs = ⊥ :=
  fixLegs_eq_bot autTripod (by simp only [autTripod, coe_autEquiv]; decide)

/-- The homomorphism from the dihedral group of order `2 n` given by a rotation `R` and a reflection
`T`. -/
def dihedralHom {M : Type*} [Group M] {n : ℕ} [NeZero n] (R T : M) (hR : R ^ n = 1)
    (hT : T * T = 1) (hRT : R * T = T * R⁻¹) : DihedralGroup n →* M := by
  have h1 : ∀ i j : ZMod n, R ^ (i + j).val = R ^ i.val * R ^ j.val := fun i j => by
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hR]
  have h2 : ∀ k : ℕ, R ^ k * T = T * (R ^ k)⁻¹ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hRT, ← mul_assoc, ih, mul_assoc, ← mul_inv_rev,
        ← pow_succ', pow_succ]
  have h3 : ∀ i j : ZMod n, R ^ (j - i).val = (R ^ i.val)⁻¹ * R ^ j.val := fun i j => by
    rw [eq_inv_mul_iff_mul_eq, ← h1, add_sub_cancel]
  exact
  { toFun := fun γ => match γ with
      | .r i => R ^ i.val
      | .sr i => T * R ^ i.val
    map_one' := by
      change R ^ (0 : ZMod n).val = 1
      simp
    map_mul' := by
      rintro (i | i) (j | j)
      · rw [DihedralGroup.r_mul_r]
        exact h1 i j
      · rw [DihedralGroup.r_mul_sr]
        change T * R ^ (j - i).val = R ^ i.val * (T * R ^ j.val)
        rw [h3, ← mul_assoc, ← mul_assoc, h2]
      · rw [DihedralGroup.sr_mul_r]
        change T * R ^ (i + j).val = T * R ^ i.val * R ^ j.val
        rw [h1, mul_assoc]
      · rw [DihedralGroup.sr_mul_sr]
        change R ^ (j - i).val = T * R ^ i.val * (T * R ^ j.val)
        rw [h3, ← mul_assoc, mul_assoc T, h2, ← mul_assoc, hT, one_mul] }

section Dihedral

variable {M : Type*} [Group M] {n : ℕ} [NeZero n] {R T : M} (hR : R ^ n = 1) (hT : T * T = 1)
  (hRT : R * T = T * R⁻¹)

theorem dihedralHom_r (i : ZMod n) : dihedralHom R T hR hT hRT (.r i) = R ^ i.val := rfl

theorem dihedralHom_sr (i : ZMod n) : dihedralHom R T hR hT hRT (.sr i) = T * R ^ i.val := rfl

theorem dihedralHom_mem {K : Subgroup M} (h1 : R ∈ K) (h2 : T ∈ K) (γ : DihedralGroup n) :
    dihedralHom R T hR hT hRT γ ∈ K := by
  rcases γ with i | i
  · exact K.pow_mem h1 _
  · exact K.mul_mem h2 (K.pow_mem h1 _)

end Dihedral

/-- The rotation of order `4` of the segment. -/
def segmentR : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  (⟨![1, 0], ![1, 0], by decide, by decide⟩,
    ⟨![4, 5, 3, 2, 1, 0], ![5, 4, 3, 2, 0, 1], by decide, by decide⟩)

/-- The exchange of the two marked points of the first vertex of the segment. -/
def segmentT : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  (1, ⟨![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], by decide, by decide⟩)

/-- The action of `D₄` on the segment. -/
def rhoSegment : DihedralGroup 4 →* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  dihedralHom segmentR segmentT (by decide) (by decide) (by decide)

/-- The permutations of the half-edges of the segment, enumerated. -/
theorem segment_enum : ∀ a₀, segment.inv a₀ = a₀ →
    ∀ a₁, segment.inv a₁ = a₁ ∧ a₀ ≠ a₁ ∧ segment.origin a₀ = segment.origin a₁ →
    ∀ a₂, segment.inv a₂ ≠ a₂ ∧ segment.origin a₀ = segment.origin a₂ →
    ∀ a₄, segment.inv a₄ = a₄ ∧ a₀ ≠ a₄ ∧ a₁ ≠ a₄ →
    ∀ a₅, segment.inv a₅ = a₅ ∧ a₀ ≠ a₅ ∧ a₁ ≠ a₅ ∧ a₄ ≠ a₅ →
    ∃ i : ZMod 4, (∀ h, (segmentR ^ i.val).2 h = ![a₀, a₁, a₂, segment.inv a₂, a₄, a₅] h) ∨
      ∀ h, (segmentT * segmentR ^ i.val).2 h = ![a₀, a₁, a₂, segment.inv a₂, a₄, a₅] h := by
  decide

/-- P. 54: the group of the segment with two marked points at each end is `D₄`, of order `8`. -/
@[montpellier "147, 54"]
noncomputable def autSegment : DihedralGroup 4 ≃* segment.autGroup :=
  autEquiv rhoSegment (by decide)
    (dihedralHom_mem _ _ _ (by decide) (by decide))
    (by
      rintro (i | i) h
      · change segmentR ^ i.val = 1 at h
        revert i
        decide
      · change segmentT * segmentR ^ i.val = 1 at h
        revert i
        decide)
    (fun f hf h1 h2 _ => by
      have hne : ∀ {a b}, a ≠ b → f a ≠ f b := fun h => hf.ne h
      have h3 : f 3 = segment.inv (f 2) := (h1 2).symm
      have hf : f = ![f 0, f 1, f 2, segment.inv (f 2), f 4, f 5] := by
        funext h
        fin_cases h
        all_goals first | rfl | exact h3
      obtain ⟨i, hi | hi⟩ := segment_enum (f 0) (h1 0) (f 1) ⟨h1 1, hne (by decide), h2 0 1 rfl⟩
        (f 2) ⟨by rw [h1]; exact hne (by decide), h2 0 2 rfl⟩
        (f 4) ⟨h1 4, hne (by decide), hne (by decide)⟩
        (f 5) ⟨h1 5, hne (by decide), hne (by decide), hne (by decide)⟩
      · exact ⟨.r i, fun h => (hi h).trans (congrFun hf h).symm⟩
      · exact ⟨.sr i, fun h => (hi h).trans (congrFun hf h).symm⟩)

@[montpellier "147, 54"]
theorem fixLegs_segment : segment.fixLegs = ⊥ :=
  fixLegs_eq_bot autSegment (by
    rintro (i | i) h
    · change ∀ h, segment.inv h = h → (segmentR ^ i.val).2 h = h at h
      revert i
      decide
    · change ∀ h, segment.inv h = h → (segmentT * segmentR ^ i.val).2 h = h at h
      exfalso
      revert i
      decide)

/-- The rotation of order `4` of the chain. -/
def chainR : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 9) :=
  (⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩,
    ⟨![7, 8, 6, 5, 4, 3, 2, 1, 0], ![8, 7, 6, 5, 4, 3, 2, 0, 1], by decide, by decide⟩)

/-- The exchange of the two marked points of the first vertex of the chain. -/
def chainT : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 9) :=
  (1, ⟨![1, 0, 2, 3, 4, 5, 6, 7, 8], ![1, 0, 2, 3, 4, 5, 6, 7, 8], by decide, by decide⟩)

/-- The action of `D₄` on the chain. -/
def rhoChain : DihedralGroup 4 →* Equiv.Perm (Fin 3) × Equiv.Perm (Fin 9) :=
  dihedralHom chainR chainT (by decide) (by decide) (by decide)

/-- The permutations of the half-edges of the chain, enumerated. -/
theorem chain_enum : ∀ a₀, chain.inv a₀ = a₀ →
    ∀ a₁, chain.inv a₁ = a₁ ∧ a₀ ≠ a₁ ∧ chain.origin a₀ = chain.origin a₁ →
    ∀ a₂, chain.inv a₂ ≠ a₂ ∧ chain.origin a₀ = chain.origin a₂ →
    ∀ a₇, chain.inv a₇ = a₇ ∧ a₀ ≠ a₇ ∧ a₁ ≠ a₇ →
    ∀ a₈, chain.inv a₈ = a₈ ∧ a₀ ≠ a₈ ∧ a₁ ≠ a₈ ∧ a₇ ≠ a₈ ∧ chain.origin a₇ = chain.origin a₈ →
    ∀ a₆, chain.inv a₆ ≠ a₆ ∧ chain.origin a₇ = chain.origin a₆ →
    ∀ a₄, chain.inv a₄ = a₄ ∧ a₀ ≠ a₄ ∧ a₁ ≠ a₄ ∧ a₇ ≠ a₄ ∧ a₈ ≠ a₄ →
    ∃ i : ZMod 4,
      (∀ h, (chainR ^ i.val).2 h = ![a₀, a₁, a₂, chain.inv a₂, a₄, chain.inv a₆, a₆, a₇, a₈] h) ∨
      ∀ h, (chainT * chainR ^ i.val).2 h =
        ![a₀, a₁, a₂, chain.inv a₂, a₄, chain.inv a₆, a₆, a₇, a₈] h := by
  decide

/-- P. 54: the group of the chain with two, one and two marked points is `D₄`, of order `8`. -/
@[montpellier "147, 54"]
noncomputable def autChain : DihedralGroup 4 ≃* chain.autGroup :=
  autEquiv rhoChain (by decide)
    (dihedralHom_mem _ _ _ (by decide) (by decide))
    (by
      rintro (i | i) h
      · change chainR ^ i.val = 1 at h
        revert i
        decide
      · change chainT * chainR ^ i.val = 1 at h
        revert i
        decide)
    (fun f hf h1 h2 _ => by
      have hne : ∀ {a b}, a ≠ b → f a ≠ f b := fun h => hf.ne h
      have h3 : f 3 = chain.inv (f 2) := (h1 2).symm
      have h5 : f 5 = chain.inv (f 6) := (h1 6).symm
      have hf : f = ![f 0, f 1, f 2, chain.inv (f 2), f 4, chain.inv (f 6), f 6, f 7, f 8] := by
        funext h
        fin_cases h
        all_goals first | rfl | exact h3 | exact h5
      obtain ⟨i, hi | hi⟩ := chain_enum (f 0) (h1 0) (f 1) ⟨h1 1, hne (by decide), h2 0 1 rfl⟩
        (f 2) ⟨by rw [h1]; exact hne (by decide), h2 0 2 rfl⟩
        (f 7) ⟨h1 7, hne (by decide), hne (by decide)⟩
        (f 8) ⟨h1 8, hne (by decide), hne (by decide), hne (by decide), h2 7 8 rfl⟩
        (f 6) ⟨by rw [h1]; exact hne (by decide), h2 7 6 rfl⟩
        (f 4) ⟨h1 4, hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩
      · exact ⟨.r i, fun h => (hi h).trans (congrFun hf h).symm⟩
      · exact ⟨.sr i, fun h => (hi h).trans (congrFun hf h).symm⟩)

@[montpellier "147, 54"]
theorem fixLegs_chain : chain.fixLegs = ⊥ :=
  fixLegs_eq_bot autChain (by
    rintro (i | i) h
    · change ∀ h, chain.inv h = h → (chainR ^ i.val).2 h = h at h
      revert i
      decide
    · change ∀ h, chain.inv h = h → (chainT * chainR ^ i.val).2 h = h at h
      exfalso
      revert i
      decide)

/-- The reversal of the loop. -/
def loopR : Equiv.Perm (Fin 1) × Equiv.Perm (Fin 3) :=
  (1, ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩)

/-- The action of `ℤ/2` on the loop with a marked point. -/
def rhoLoop : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 1) × Equiv.Perm (Fin 3) where
  toFun γ := loopR ^ γ.toAdd.val
  map_one' := by decide
  map_mul' := by decide

/-- P. 54: the group of the loop with one marked point is `ℤ/2`. -/
@[montpellier "147, 54"]
noncomputable def autLoop : Multiplicative (ZMod 2) ≃* loop.autGroup :=
  autEquiv rhoLoop (by decide) (by decide) (by decide) (fun f hf h1 _ _ => by
    have h3 : f = ![f 0, f 1, loop.inv (f 1)] := by
      funext h
      fin_cases h
      all_goals first | rfl | exact (h1 1).symm
    have key : ∀ a₀, loop.inv a₀ = a₀ → ∀ a₁, loop.inv a₁ ≠ a₁ →
        ∃ γ, ∀ h, (rhoLoop γ).2 h = ![a₀, a₁, loop.inv a₁] h := by decide
    obtain ⟨γ, hγ⟩ := key (f 0) (h1 0) (f 1) (by rw [h1]; exact hf.ne (by decide))
    exact ⟨γ, fun h => (hγ h).trans (congrFun h3 h).symm⟩)

@[montpellier "147, 54"]
theorem fixLegs_loop : Nonempty (loop.fixLegs ≃* Multiplicative (ZMod 2)) :=
  nonempty_fixLegs_equiv autLoop (Multiplicative.ofAdd 1) (by decide)
    (by simp only [autLoop, coe_autEquiv]; decide)

/-- The exchange of the two edges of `doubleEdge`. -/
def doubleEdgeR : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  (1, ⟨![0, 2, 1, 3, 5, 4], ![0, 2, 1, 3, 5, 4], by decide, by decide⟩)

/-- The exchange of the two vertices of `doubleEdge`, each edge being reversed. -/
def doubleEdgeT : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  (⟨![1, 0], ![1, 0], by decide, by decide⟩,
    ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩)

/-- The action of `D₂` on the double edge. -/
def rhoDoubleEdge : DihedralGroup 2 →* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  dihedralHom doubleEdgeR doubleEdgeT (by decide) (by decide) (by decide)

/-- P. 54: the group of two vertices with one marked point each, joined by two edges, is `D₂`, of
order `4`. -/
@[montpellier "147, 54"]
noncomputable def autDoubleEdge : DihedralGroup 2 ≃* doubleEdge.autGroup :=
  autEquiv rhoDoubleEdge (by decide)
    (dihedralHom_mem _ _ _ (by decide) (by decide))
    (by
      rintro (i | i) h
      · change doubleEdgeR ^ i.val = 1 at h
        revert i
        decide
      · change doubleEdgeT * doubleEdgeR ^ i.val = 1 at h
        revert i
        decide)
    (fun f hf h1 h2 _ => by
      have h3 : f = ![f 0, f 1, f 2, f 3, doubleEdge.inv (f 1), doubleEdge.inv (f 2)] := by
        funext h
        fin_cases h
        all_goals first | rfl | exact (h1 1).symm | exact (h1 2).symm
      have key : ∀ a₀, doubleEdge.inv a₀ = a₀ →
          ∀ a₁, doubleEdge.inv a₁ ≠ a₁ ∧ doubleEdge.origin a₀ = doubleEdge.origin a₁ →
          ∀ a₂, doubleEdge.inv a₂ ≠ a₂ ∧ a₁ ≠ a₂ ∧
            doubleEdge.origin a₀ = doubleEdge.origin a₂ →
          ∀ a₃, doubleEdge.inv a₃ = a₃ ∧ a₀ ≠ a₃ → ∃ i : ZMod 2,
            (∀ h, (doubleEdgeR ^ i.val).2 h =
              ![a₀, a₁, a₂, a₃, doubleEdge.inv a₁, doubleEdge.inv a₂] h) ∨
            ∀ h, (doubleEdgeT * doubleEdgeR ^ i.val).2 h =
              ![a₀, a₁, a₂, a₃, doubleEdge.inv a₁, doubleEdge.inv a₂] h := by decide
      obtain ⟨i, hi | hi⟩ := key (f 0) (h1 0)
        (f 1) ⟨by rw [h1]; exact hf.ne (by decide), h2 0 1 rfl⟩
        (f 2) ⟨by rw [h1]; exact hf.ne (by decide), hf.ne (by decide), h2 0 2 rfl⟩
        (f 3) ⟨h1 3, hf.ne (by decide)⟩
      · exact ⟨.r i, fun h => (hi h).trans (congrFun h3 h).symm⟩
      · exact ⟨.sr i, fun h => (hi h).trans (congrFun h3 h).symm⟩)

@[montpellier "147, 54"]
theorem fixLegs_doubleEdge : Nonempty (doubleEdge.fixLegs ≃* Multiplicative (ZMod 2)) :=
  nonempty_fixLegs_equiv autDoubleEdge (.r 1) (by decide) (by
    rintro (i | i)
    · change (∀ h, doubleEdge.inv h = h → (doubleEdgeR ^ i.val).2 h = h) ↔ _
      revert i
      decide
    · change (∀ h, doubleEdge.inv h = h → (doubleEdgeT * doubleEdgeR ^ i.val).2 h = h) ↔ _
      revert i
      decide)

/-- The exchange of the two marked points of `loopTail`. -/
def loopTailR : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  (1, ⟨![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 4, 5], by decide, by decide⟩)

/-- The reversal of the loop of `loopTail`. -/
def loopTailT : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) :=
  (1, ⟨![0, 1, 2, 3, 5, 4], ![0, 1, 2, 3, 5, 4], by decide, by decide⟩)

/-- The action of `ℤ/2 × ℤ/2` on the loop with a tail. -/
def rhoLoopTail : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →*
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 6) where
  toFun γ := loopTailR ^ γ.1.toAdd.val * loopTailT ^ γ.2.toAdd.val
  map_one' := by decide
  map_mul' := by decide

/-- P. 54: the group of the loop with a tail ending in two marked points is `ℤ/2 × ℤ/2`. -/
@[montpellier "147, 54"]
noncomputable def autLoopTail :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* loopTail.autGroup :=
  autEquiv rhoLoopTail (by decide) (by decide) (by decide) (fun f hf h1 h2 _ => by
    have h3 : f = ![f 0, f 1, f 2, loopTail.inv (f 2), f 4, loopTail.inv (f 4)] := by
      funext h
      fin_cases h
      all_goals first | rfl | exact (h1 2).symm | exact (h1 4).symm
    have key : ∀ a₀, loopTail.inv a₀ = a₀ → ∀ a₁, loopTail.inv a₁ = a₁ ∧ a₀ ≠ a₁ →
        ∀ a₂, loopTail.inv a₂ ≠ a₂ ∧ loopTail.origin a₀ = loopTail.origin a₂ →
        ∀ a₄, loopTail.inv a₄ ≠ a₄ ∧ a₂ ≠ a₄ ∧ loopTail.inv a₂ ≠ a₄ →
        ∃ γ, ∀ h, (rhoLoopTail γ).2 h =
          ![a₀, a₁, a₂, loopTail.inv a₂, a₄, loopTail.inv a₄] h := by decide
    obtain ⟨γ, hγ⟩ := key (f 0) (h1 0) (f 1) ⟨h1 1, hf.ne (by decide)⟩
      (f 2) ⟨by rw [h1]; exact hf.ne (by decide), h2 0 2 rfl⟩
      (f 4) ⟨by rw [h1]; exact hf.ne (by decide), hf.ne (by decide),
        by rw [h1]; exact hf.ne (by decide)⟩
    exact ⟨γ, fun h => (hγ h).trans (congrFun h3 h).symm⟩)

@[montpellier "147, 54"]
theorem fixLegs_loopTail : Nonempty (loopTail.fixLegs ≃* Multiplicative (ZMod 2)) :=
  nonempty_fixLegs_equiv autLoopTail (1, Multiplicative.ofAdd 1) (by decide)
    (by simp only [autLoopTail, coe_autEquiv]; decide)

/-! ### Pages 57–58: one edge, ambient dimension two -/

/-- P. 57, (72), first graph: two vertices of genus `0` joined by an edge, with three and two marked
points; type `(0, 5)`. The edge is `{3, 4}`. -/
def threeTwo : WeightedGraph (Fin 2) (Fin 7) where
  origin := ![0, 0, 0, 0, 1, 1, 1]
  inv := ![0, 1, 2, 4, 3, 5, 6]
  inv_inv := by decide
  genus := ![0, 0]

/-- P. 57, (72), second graph: a loop on a vertex of genus `0` with two marked points; type
`(1, 2)`. The loop is `{2, 3}`. -/
def loopTwo : WeightedGraph (Fin 1) (Fin 4) where
  origin := ![0, 0, 0, 0]
  inv := ![0, 1, 3, 2]
  inv_inv := by decide
  genus := ![0]

/-- P. 57, (72), third graph: a vertex of genus `1` without marked point joined to a vertex of genus
`0` with two marked points; type `(1, 2)`. The edge is `{0, 1}`. -/
def genusOneTwo : WeightedGraph (Fin 2) (Fin 4) where
  origin := ![0, 1, 1, 1]
  inv := ![1, 0, 2, 3]
  inv_inv := by decide
  genus := ![1, 0]

theorem isMD_threeTwo : threeTwo.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact threeTwo.reachable_origin_inv 3, by decide⟩

theorem isMD_loopTwo : loopTwo.IsMD :=
  ⟨connected_of_reachable 0 fun α => by rw [Subsingleton.elim α 0], by decide⟩

theorem isMD_genusOneTwo : genusOneTwo.IsMD :=
  ⟨connected_of_reachable 0 fun α => by
    fin_cases α
    · exact .rfl
    · exact genusOneTwo.reachable_origin_inv 0, by decide⟩

/-- The types of the three graphs, as stated on p. 57. -/
@[montpellier "147, 57"]
theorem type_eq_of_one_edge :
    (threeTwo.totalGenus = 0 ∧ threeTwo.nu = 5) ∧ (loopTwo.totalGenus = 1 ∧ loopTwo.nu = 2) ∧
    (genusOneTwo.totalGenus = 1 ∧ genusOneTwo.nu = 2) := by
  have h1 := isMD_threeTwo.connected.totalGenus_add_card
  have h2 := isMD_loopTwo.connected.totalGenus_add_card
  have h3 := isMD_genusOneTwo.connected.totalGenus_add_card
  have e1 : threeTwo.edges.card = 1 := by decide
  have e2 : loopTwo.edges.card = 1 := by decide
  have e3 : genusOneTwo.edges.card = 1 := by decide
  have g1 : ∑ α, threeTwo.genus α = 0 := by decide
  have g2 : ∑ α, loopTwo.genus α = 0 := by decide
  have g3 : ∑ α, genusOneTwo.genus α = 1 := by decide
  simp only [e1, e2, e3, g1, g2, g3, Fintype.card_fin] at *
  exact ⟨⟨by lia, by decide⟩, ⟨by lia, by decide⟩, ⟨by lia, by decide⟩⟩

/-- The three graphs have modular dimension `1`. -/
theorem modularDim_eq_one :
    threeTwo.modularDim = 1 ∧ loopTwo.modularDim = 1 ∧ genusOneTwo.modularDim = 1 := by
  decide

section OneEdge

variable {S H : Type*} [Fintype S] [Fintype H] [DecidableEq S] [DecidableEq H]
  {G : WeightedGraph S H}

omit [DecidableEq S] in
/-- Two vertices can be numbered in a given order. -/
theorem exists_equiv_fin_two (hs : Fintype.card S = 2) {a b : S} (hab : a ≠ b) :
    ∃ v : S ≃ Fin 2, v a = 0 ∧ v b = 1 := by
  let u := Fintype.equivFinOfCardEq hs
  have h : ∀ x y : Fin 2, x ≠ y → ∃ w : Equiv.Perm (Fin 2), w x = 0 ∧ w y = 1 := by decide
  obtain ⟨w, h1, h2⟩ := h (u a) (u b) (u.injective.ne hab)
  exact ⟨u.trans w, h1, h2⟩

/-- P. 57: an MD-graph with one edge and ambient dimension `3 (g - 1) + ν = 2` is isomorphic to one
of the three graphs of (72). -/
@[montpellier "147, 57"]
theorem IsMD.classification_one_edge (hG : G.IsMD) (hE : G.edges.card = 1)
    (h2 : G.ambientDim = 2) :
    Nonempty (Iso G threeTwo) ∨ Nonempty (Iso G loopTwo) ∨ Nonempty (Iso G genusOneTwo) := by
  obtain ⟨e, he⟩ := G.exists_isNumbering hE
  have hg := hG.connected.totalGenus_add_card
  have hs1 := hG.connected.card_le
  have hs0 : 0 < Fintype.card S := Fintype.card_pos_iff.2 hG.connected.nonempty
  have hsum := G.sum_valence
  rw [ambientDim] at h2
  rw [hE] at hg hs1 hsum
  obtain hs | hs : Fintype.card S = 1 ∨ Fintype.card S = 2 := by lia
  · let u := Fintype.equivFinOfCardEq hs
    have : Subsingleton S := u.subsingleton
    have h3 : ∀ f : S → ℕ, ∀ α, ∑ β, f β = f α := fun f α => Fintype.sum_subsingleton f α
    have h4 : ∀ α, G.genus α = 0 ∧ G.valence α = 4 := fun α => by
      have := hG.stable α
      rw [h3 _ α] at hg hsum
      constructor <;> lia
    have hk : loopTwo.IsNumbering ![2] := by unfold IsNumbering; decide
    have hK : ∀ α, loopTwo.genus α = 0 ∧ loopTwo.valence α = 4 := by decide
    exact .inr (.inl (exists_iso_of_ends he hk u 1 (fun _ => rfl)
      (fun _ => Subsingleton.elim _ _) (fun α => by rw [(hK _).2, (h4 α).2])
      fun α => by rw [(hK _).1, (h4 α).1]))
  · let a := G.origin (e 0)
    let b := G.origin (G.inv (e 0))
    have hends : ∀ x : Fin 1 × Bool, G.origin (G.ends e x) = if x.2 then a else b := by
      rintro ⟨i, _ | _⟩ <;> obtain rfl := Subsingleton.elim i 0 <;> rfl
    have hab : a ≠ b := by
      have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.1 (by lia)
      obtain ⟨β, hβ⟩ := exists_ne a
      obtain ⟨⟨i, z⟩, h3, h4⟩ := hG.connected.exists_ends he hβ
      rw [hends] at h3 h4
      cases z
      · exact fun _ => h4 rfl
      · exact fun h => h4 h.symm
    -- the case where the vertex `x` goes to `0` and `y` to `1`
    have main : ∀ x y : S, x ≠ y → (∃ σ : Equiv.Perm (Fin 1 × Bool),
          (∀ z, σ (z.1, !z.2) = ((σ z).1, !(σ z).2)) ∧
          ∀ z, G.origin (G.ends e z) = if (σ z).2 then x else y) →
        G.genus y = 0 ∧ G.valence y = 3 →
        (G.genus x = 0 ∧ G.valence x = 4 → Nonempty (Iso G threeTwo)) ∧
        (G.genus x = 1 ∧ G.valence x = 1 → Nonempty (Iso G genusOneTwo)) := by
      rintro x y hxy ⟨σ, hσ, hz⟩ ⟨hy1, hy2⟩
      obtain ⟨v, hvx, hvy⟩ := exists_equiv_fin_two hs hxy
      have hS : ∀ α, α = x ∨ α = y := fun α => by
        have : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
        rcases this (v α) with h | h
        · exact .inl (v.injective (h.trans hvx.symm))
        · exact .inr (v.injective (h.trans hvy.symm))
      constructor
      · rintro ⟨hx1, hx2⟩
        have hk : threeTwo.IsNumbering ![3] := by unfold IsNumbering; decide
        have hk' : ∀ z, threeTwo.origin (threeTwo.ends ![3] z) = if z.2 then 0 else 1 := by decide
        refine exists_iso_of_ends he hk v σ hσ (fun z => ?_) (fun α => ?_) fun α => ?_
        · rw [hz, hk']
          cases (σ z).2
          · exact hvy
          · exact hvx
        · rcases hS α with rfl | rfl
          · rw [hvx, hx2]; decide
          · rw [hvy, hy2]; decide
        · rcases hS α with rfl | rfl
          · rw [hvx, hx1]; rfl
          · rw [hvy, hy1]; rfl
      · rintro ⟨hx1, hx2⟩
        have hk : genusOneTwo.IsNumbering ![0] := by unfold IsNumbering; decide
        have hk' : ∀ z, genusOneTwo.origin (genusOneTwo.ends ![0] z) = if z.2 then 0 else 1 := by
          decide
        refine exists_iso_of_ends he hk v σ hσ (fun z => ?_) (fun α => ?_) fun α => ?_
        · rw [hz, hk']
          cases (σ z).2
          · exact hvy
          · exact hvx
        · rcases hS α with rfl | rfl
          · rw [hvx, hx2]; decide
          · rw [hvy, hy2]; decide
        · rcases hS α with rfl | rfl
          · rw [hvx, hx1]; rfl
          · rw [hvy, hy1]; rfl
    have hsum2 : ∀ f : S → ℕ, ∑ α, f α = f a + f b := fun f => by
      obtain ⟨v, hva, hvb⟩ := exists_equiv_fin_two hs hab
      rw [← v.symm.sum_comp, Fin.sum_univ_two, ← hva, ← hvb, v.symm_apply_apply,
        v.symm_apply_apply]
    rw [hsum2] at hg hsum
    have ha := hG.stable a
    have hb := hG.stable b
    have m1 := main a b hab ⟨1, fun _ => rfl, hends⟩
    have m2 := main b a hab.symm ⟨Equiv.prodCongr (Equiv.refl _) Equiv.boolNot, fun _ => rfl,
      fun z => by rw [hends]; rcases z with ⟨i, _ | _⟩ <;> rfl⟩
    obtain h | h | h | h : (G.genus b = 0 ∧ G.valence b = 3) ∧ (G.genus a = 0 ∧ G.valence a = 4) ∨
        (G.genus a = 0 ∧ G.valence a = 3) ∧ (G.genus b = 0 ∧ G.valence b = 4) ∨
        (G.genus b = 0 ∧ G.valence b = 3) ∧ (G.genus a = 1 ∧ G.valence a = 1) ∨
        (G.genus a = 0 ∧ G.valence a = 3) ∧ (G.genus b = 1 ∧ G.valence b = 1) := by
      clear main m1 m2 hsum2 hends
      generalize G.genus a = p at *
      generalize G.genus b = q at *
      generalize G.valence a = x at *
      generalize G.valence b = y at *
      have h1 : p + q ≤ 1 := by lia
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 ∨ p = 1 ∧ q = 0 ∨
          p = 0 ∧ q = 1 := by lia
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : x = 4 ∧ y = 3 ∨ x = 3 ∧ y = 4 := by lia
        · simp
        · simp
      · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 3 := by lia
        simp
      · obtain ⟨rfl, rfl⟩ : x = 3 ∧ y = 1 := by lia
        simp
    · exact .inl ((m1 h.1).1 h.2)
    · exact .inl ((m2 h.1).1 h.2)
    · exact .inr (.inr ((m1 h.1).2 h.2))
    · exact .inr (.inr ((m2 h.1).2 h.2))

end OneEdge

/-- The action of `𝔖₃ × 𝔖₂` on the marked points of `threeTwo`. -/
def rhoThreeTwo : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) →*
    Equiv.Perm (Fin 2) × Equiv.Perm (Fin 7) where
  toFun γ := (1,
    { toFun := ![![0, 1, 2] (γ.1 0), ![0, 1, 2] (γ.1 1), ![0, 1, 2] (γ.1 2), 3, 4,
        ![5, 6] (γ.2 0), ![5, 6] (γ.2 1)]
      invFun := ![![0, 1, 2] (γ.1.symm 0), ![0, 1, 2] (γ.1.symm 1), ![0, 1, 2] (γ.1.symm 2), 3, 4,
        ![5, 6] (γ.2.symm 0), ![5, 6] (γ.2.symm 1)]
      left_inv := by revert γ; decide
      right_inv := by revert γ; decide })
  map_one' := by decide
  map_mul' := by decide

set_option synthInstance.maxSize 512 in
-- the decision procedure for the nested enumeration `key` is a large term
/-- P. 58, (73): the group of `threeTwo` is `𝔖₃ × 𝔖₂`. -/
@[montpellier "147, 58"]
noncomputable def autThreeTwo : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2) ≃* threeTwo.autGroup :=
  autEquiv rhoThreeTwo (by decide) (by decide) (by decide) (fun f hf h1 h2 _ => by
    have h3 : f = ![f 0, f 1, f 2, f 3, threeTwo.inv (f 3), f 5, f 6] := by
      funext h
      fin_cases h
      all_goals first | rfl | exact (h1 3).symm
    have key : ∀ a₀, threeTwo.inv a₀ = a₀ →
        ∀ a₁, threeTwo.inv a₁ = a₁ ∧ a₀ ≠ a₁ ∧ threeTwo.origin a₀ = threeTwo.origin a₁ →
        ∀ a₂, threeTwo.inv a₂ = a₂ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧
          threeTwo.origin a₀ = threeTwo.origin a₂ →
        ∀ a₃, threeTwo.inv a₃ ≠ a₃ ∧ threeTwo.origin a₀ = threeTwo.origin a₃ →
        ∀ a₅, threeTwo.inv a₅ = a₅ ∧ a₀ ≠ a₅ ∧ a₁ ≠ a₅ ∧ a₂ ≠ a₅ →
        ∀ a₆, threeTwo.inv a₆ = a₆ ∧ a₀ ≠ a₆ ∧ a₁ ≠ a₆ ∧ a₂ ≠ a₆ ∧ a₅ ≠ a₆ →
        ∃ γ, ∀ h, (rhoThreeTwo γ).2 h =
          ![a₀, a₁, a₂, a₃, threeTwo.inv a₃, a₅, a₆] h := by decide
    obtain ⟨γ, hγ⟩ := key (f 0) (h1 0) (f 1) ⟨h1 1, hf.ne (by decide), h2 0 1 rfl⟩
      (f 2) ⟨h1 2, hf.ne (by decide), hf.ne (by decide), h2 0 2 rfl⟩
      (f 3) ⟨by rw [h1]; exact hf.ne (by decide), h2 0 3 rfl⟩
      (f 5) ⟨h1 5, hf.ne (by decide), hf.ne (by decide), hf.ne (by decide)⟩
      (f 6) ⟨h1 6, hf.ne (by decide), hf.ne (by decide), hf.ne (by decide), hf.ne (by decide)⟩
    exact ⟨γ, fun h => (hγ h).trans (congrFun h3 h).symm⟩)

@[montpellier "147, 58"]
theorem fixLegs_threeTwo : threeTwo.fixLegs = ⊥ :=
  fixLegs_eq_bot autThreeTwo (by simp only [autThreeTwo, coe_autEquiv]; decide)

/-- The action of `𝔖₂ × 𝔖₂` on `loopTwo`: on the marked points and on the halves of the loop. -/
def rhoLoopTwo : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) →*
    Equiv.Perm (Fin 1) × Equiv.Perm (Fin 4) where
  toFun γ := (1,
    { toFun := ![![0, 1] (γ.1 0), ![0, 1] (γ.1 1), ![2, 3] (γ.2 0), ![2, 3] (γ.2 1)]
      invFun := ![![0, 1] (γ.1.symm 0), ![0, 1] (γ.1.symm 1), ![2, 3] (γ.2.symm 0),
        ![2, 3] (γ.2.symm 1)]
      left_inv := by revert γ; decide
      right_inv := by revert γ; decide })
  map_one' := by decide
  map_mul' := by decide

/-- P. 58, (73): the group of `loopTwo` is `𝔖₂ × 𝔖₂`. -/
@[montpellier "147, 58"]
noncomputable def autLoopTwo : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ≃* loopTwo.autGroup :=
  autEquiv rhoLoopTwo (by decide) (by decide) (by decide) (fun f hf h1 _ _ => by
    have h3 : f = ![f 0, f 1, f 2, loopTwo.inv (f 2)] := by
      funext h
      fin_cases h
      all_goals first | rfl | exact (h1 2).symm
    have key : ∀ a₀, loopTwo.inv a₀ = a₀ → ∀ a₁, loopTwo.inv a₁ = a₁ ∧ a₀ ≠ a₁ →
        ∀ a₂, loopTwo.inv a₂ ≠ a₂ →
        ∃ γ, ∀ h, (rhoLoopTwo γ).2 h = ![a₀, a₁, a₂, loopTwo.inv a₂] h := by decide
    obtain ⟨γ, hγ⟩ := key (f 0) (h1 0) (f 1) ⟨h1 1, hf.ne (by decide)⟩
      (f 2) (by rw [h1]; exact hf.ne (by decide))
    exact ⟨γ, fun h => (hγ h).trans (congrFun h3 h).symm⟩)

@[montpellier "147, 58"]
theorem fixLegs_loopTwo : Nonempty (loopTwo.fixLegs ≃* Multiplicative (ZMod 2)) :=
  nonempty_fixLegs_equiv autLoopTwo (1, Equiv.swap 0 1) (by decide)
    (by simp only [autLoopTwo, coe_autEquiv]; decide)

/-- The action of `𝔖₂` on the marked points of `genusOneTwo`. -/
def rhoGenusOneTwo : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 4) where
  toFun γ := (1,
    { toFun := ![0, 1, ![2, 3] (γ 0), ![2, 3] (γ 1)]
      invFun := ![0, 1, ![2, 3] (γ.symm 0), ![2, 3] (γ.symm 1)]
      left_inv := by revert γ; decide
      right_inv := by revert γ; decide })
  map_one' := by decide
  map_mul' := by decide

/-- P. 58, (73): the group of `genusOneTwo` is `𝔖₂`. -/
@[montpellier "147, 58"]
noncomputable def autGenusOneTwo : Equiv.Perm (Fin 2) ≃* genusOneTwo.autGroup :=
  autEquiv rhoGenusOneTwo (by decide) (by decide) (by decide) (fun f hf h1 _ h4 => by
    have h3 : f = ![f 0, genusOneTwo.inv (f 0), f 2, f 3] := by
      funext h
      fin_cases h
      all_goals first | rfl | exact (h1 0).symm
    have key : ∀ a₀, genusOneTwo.inv a₀ ≠ a₀ ∧ genusOneTwo.genus (genusOneTwo.origin a₀) = 1 →
        ∀ a₂, genusOneTwo.inv a₂ = a₂ → ∀ a₃, genusOneTwo.inv a₃ = a₃ ∧ a₂ ≠ a₃ →
        ∃ γ, ∀ h, (rhoGenusOneTwo γ).2 h = ![a₀, genusOneTwo.inv a₀, a₂, a₃] h := by decide
    obtain ⟨γ, hγ⟩ := key (f 0) ⟨by rw [h1]; exact hf.ne (by decide), h4 0⟩ (f 2) (h1 2)
      (f 3) ⟨h1 3, hf.ne (by decide)⟩
    exact ⟨γ, fun h => (hγ h).trans (congrFun h3 h).symm⟩)

@[montpellier "147, 58"]
theorem fixLegs_genusOneTwo : genusOneTwo.fixLegs = ⊥ :=
  fixLegs_eq_bot autGenusOneTwo (by simp only [autGenusOneTwo, coe_autEquiv]; decide)

end Grothendieck.Folder147
