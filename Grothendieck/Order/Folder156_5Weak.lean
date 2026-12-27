/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_5Contree
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Inseparable
import Grothendieck.Attr

/-!
# Folder 156-5, page 46: weak contractibility in the homotopical Corollaire (5.13)

The Corollaire of page 46 (« Cas ultratopologiques ») says that if `φ*` is homotopically proper,
its fibres being « faiblement contractiles », then so is `φ`. `cor_p46`
(`Folder156_5Contree.lean`) proves it, by the page's step, for every property of a preordered
part that depends only on the induced preorder and holds when the part has a greatest element.
This file supplies the property itself: weak contractibility of the ultra-topological space.

## Main results

* `WeaklyContractible`: a space is weakly contractible if it is non-empty and every continuous
  map from a sphere `S^n` (`n ≥ 0`) extends continuously to the ball `D^{n+1}`. This is the
  usual notion (`X → pt` a weak homotopy equivalence): a map `S^n → X` extends to the ball iff
  it is null-homotopic, so the condition says that `X` is path-connected and that every
  homotopy group `πₙ(X, x)`, `n ≥ 1`, at every base point, is trivial.
* `weaklyContractible_of_generic`: a space with a point lying in every non-empty open set is
  weakly contractible (the extension of `f` is `f` on the sphere and that point inside).
* `ultraTop p Z`: the ultra-topology (Alexandrov topology) of a relation `p` on a part `Z`, whose
  open sets are the parts of `Z` closed upwards for `p`, so that its closed sets are the
  down-closed ones (`DownClosed`, `Folder156_5.lean`). `FaiblementContractile p Z` is the weak
  contractibility of `Z` with it; it depends only on `p` on `Z` (`faiblementContractile_congr`)
  and holds when `Z` has a greatest element (`faiblementContractile_of_greatest`).
* `cor_p46_weak`: the Corollaire of page 46 with « faiblement contractile » itself.
* `weaklyContractible_separationQuotient_iff`: weak contractibility does not change under the
  passage to the Kolmogorov (T₀) quotient `SeparationQuotient`, which for an ultra-topology is
  the passage from the preordered set to the ordered set of its classes (`I`, `I'` of page 41).
  So the preorder encoding loses nothing.

For a finite ultra-topological space, weak contractibility is that of the nerve of its ordered
quotient (McCord's theorem, not formalised); the page works with the spaces.
-/

@[expose] public section

namespace Grothendieck.Folder156_5

open Metric

/-! ## Weak contractibility -/

section Weak

/-- A topological space is *weakly contractible*: it is non-empty, and every continuous map from
the sphere `S^n ⊂ ℝ^{n+1}`, `n ≥ 0`, extends continuously to the closed ball. Equivalently `X`
is path-connected and all its homotopy groups, at every base point, are trivial. -/
def WeaklyContractible (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ n : ℕ, ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X),
    ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, X),
      ∀ x, g ⟨x.val, sphere_subset_closedBall x.property⟩ = f x

variable {X : Type*} [TopologicalSpace X]

/-- A space with a point `m` lying in every open set that meets it is weakly contractible: a map
from a sphere extends by `m` inside the ball. -/
theorem weaklyContractible_of_generic (m : X) (hm : ∀ U : Set X, IsOpen U → ∀ x ∈ U, m ∈ U) :
    WeaklyContractible X := by
  refine ⟨⟨m⟩, fun n f => ?_⟩
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let g : closedBall (0 : E) 1 → X := fun v =>
    if h : ‖(v : E)‖ = 1 then f ⟨v, mem_sphere_zero_iff_norm.2 h⟩ else m
  have hg : Continuous g := by
    refine continuous_def.2 fun U hU => ?_
    by_cases hmU : m ∈ U
    · obtain ⟨t, ht, htf⟩ := isOpen_induced_iff.1 (continuous_def.1 f.continuous U hU)
      have e : g ⁻¹' U = Subtype.val ⁻¹' (ball (0 : E) 1 ∪ t) := by
        ext v
        have hv : ‖(v : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.property
        simp only [Set.mem_preimage, Set.mem_union, mem_ball_zero_iff, g]
        by_cases h : ‖(v : E)‖ = 1
        · simp only [h, ↓reduceDIte]
          have hf : f ⟨v, mem_sphere_zero_iff_norm.2 h⟩ ∈ U ↔ (v : E) ∈ t := by
            rw [← Set.mem_preimage, ← htf]
            rfl
          rw [hf]
          simp
        · simp only [h, ↓reduceDIte]
          exact ⟨fun _ => Or.inl (lt_of_le_of_ne hv h), fun _ => hmU⟩
      rw [e]
      exact continuous_subtypeVal.isOpen_preimage _ (isOpen_ball.union ht)
    · have e : g ⁻¹' U = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact fun hv => hmU (hm U hU _ hv)
      rw [e]
      exact isOpen_empty
  refine ⟨⟨g, hg⟩, fun x => ?_⟩
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  change g _ = f x
  simp only [g, hx, ↓reduceDIte]

/-- Two maps whose values are inseparable at every point are continuous together. -/
theorem continuous_of_inseparable {Y : Type*} [TopologicalSpace Y] {F G : Y → X}
    (hF : Continuous F) (h : ∀ y, Inseparable (F y) (G y)) : Continuous G := by
  refine continuous_def.2 fun U hU => ?_
  have e : G ⁻¹' U = F ⁻¹' U := Set.ext fun y => ((h y).mem_open_iff hU).symm
  rw [e]
  exact hF.isOpen_preimage U hU

/-- A section of the Kolmogorov quotient map is continuous. -/
theorem continuous_separationQuotient_section :
    Continuous (Function.surjInv (SeparationQuotient.surjective_mk (X := X))) := by
  set s := Function.surjInv (SeparationQuotient.surjective_mk (X := X))
  have hs : ∀ y, SeparationQuotient.mk (s y) = y :=
    Function.surjInv_eq SeparationQuotient.surjective_mk
  refine continuous_def.2 fun U hU => ?_
  have e : s ⁻¹' U = SeparationQuotient.mk '' U := by
    ext y
    refine ⟨fun hy => ⟨s y, hy, hs y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have : Inseparable (s (SeparationQuotient.mk x)) x :=
      SeparationQuotient.mk_eq_mk.1 (hs _)
    exact (this.mem_open_iff hU).2 hx
  rw [e]
  exact SeparationQuotient.isOpenMap_mk U hU

/-- Weak contractibility passes to and from the Kolmogorov (T₀) quotient `SeparationQuotient`.
For an ultra-topology this quotient is the ordered set of the classes of the preorder. -/
theorem weaklyContractible_separationQuotient_iff :
    WeaklyContractible (SeparationQuotient X) ↔ WeaklyContractible X := by
  set s := Function.surjInv (SeparationQuotient.surjective_mk (X := X))
  have hs : ∀ y, SeparationQuotient.mk (s y) = y :=
    Function.surjInv_eq SeparationQuotient.surjective_mk
  have hsc : Continuous s := continuous_separationQuotient_section
  have hq : Continuous (SeparationQuotient.mk : X → SeparationQuotient X) :=
    SeparationQuotient.continuous_mk
  constructor
  · rintro ⟨⟨y⟩, h⟩
    refine ⟨⟨s y⟩, fun n f => ?_⟩
    obtain ⟨g, hg⟩ := h n ⟨fun x => SeparationQuotient.mk (f x), hq.comp f.continuous⟩
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let G : closedBall (0 : E) 1 → X := fun v =>
      if h : ‖(v : E)‖ = 1 then f ⟨v, mem_sphere_zero_iff_norm.2 h⟩ else s (g v)
    have hG : Continuous G := by
      refine continuous_of_inseparable (hsc.comp g.continuous) fun v => ?_
      simp only [Function.comp_apply, G]
      split_ifs with h
      · have e := hg ⟨v, mem_sphere_zero_iff_norm.2 h⟩
        have e' : g v = SeparationQuotient.mk (f ⟨v, mem_sphere_zero_iff_norm.2 h⟩) := e
        rw [e']
        exact SeparationQuotient.mk_eq_mk.1 (hs _)
      · exact Inseparable.refl _
    refine ⟨⟨G, hG⟩, fun x => ?_⟩
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    change G _ = f x
    simp only [G, hx, ↓reduceDIte]
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨⟨SeparationQuotient.mk x⟩, fun n f => ?_⟩
    obtain ⟨g, hg⟩ := h n ⟨fun v => s (f v), hsc.comp f.continuous⟩
    refine ⟨⟨fun v => SeparationQuotient.mk (g v), hq.comp g.continuous⟩, fun v => ?_⟩
    change SeparationQuotient.mk (g _) = f v
    rw [hg v]
    exact hs _

end Weak

/-! ## The ultra-topology of a preordered part -/

section Ultra

variable {α : Type*}

/-- The ultra-topology (Alexandrov topology) of the relation `p` on the part `Z`: the open sets
are the parts of `Z` closed upwards for `p`, the closed sets the parts closed downwards. -/
@[instance_reducible]
def ultraTop (p : α → α → Prop) (Z : Set α) : TopologicalSpace Z where
  IsOpen U := ∀ x ∈ U, ∀ y : Z, p x y → y ∈ U
  isOpen_univ _ _ _ _ := Set.mem_univ _
  isOpen_inter _ _ hU hV x hx y hxy := ⟨hU x hx.1 y hxy, hV x hx.2 y hxy⟩
  isOpen_sUnion _ h := by
    rintro x ⟨U, hU, hx⟩ y hxy
    exact ⟨U, hU, h U hU x hx y hxy⟩

/-- « `Z` est faiblement contractile » for the preorder `p`: the ultra-topological space of `Z`
is weakly contractible. -/
def FaiblementContractile (p : α → α → Prop) (Z : Set α) : Prop :=
  @WeaklyContractible Z (ultraTop p Z)

/-- Weak contractibility of `Z` depends only on the relation induced on `Z`. -/
theorem faiblementContractile_congr {p q : α → α → Prop} {Z : Set α}
    (h : ∀ x ∈ Z, ∀ y ∈ Z, (p x y ↔ q x y)) (hp : FaiblementContractile p Z) :
    FaiblementContractile q Z := by
  have e : ultraTop p Z = ultraTop q Z := by
    refine TopologicalSpace.ext (funext fun U => propext ?_)
    exact forall₂_congr fun x _ =>
      forall_congr' fun y => imp_congr_left (h x x.property y y.property)
  unfold FaiblementContractile
  rw [← e]
  exact hp

/-- A part with a greatest element is weakly contractible: its greatest element lies in every
non-empty open set. -/
theorem faiblementContractile_of_greatest {p : α → α → Prop} {Z : Set α} {z : α} (hz : z ∈ Z)
    (h : ∀ x ∈ Z, p x z) : FaiblementContractile p Z :=
  @weaklyContractible_of_generic Z (ultraTop p Z) ⟨z, hz⟩
    fun _ hU x hx => hU x hx ⟨z, hz⟩ (h x x.property)

variable {r r₀ : α → α → Prop} {T : Set α}

/-- **Corollaire** (page 46) (5.13), with « faiblement contractile » itself, in the preorder
encoding of `Folder156_5.lean` (`I`, `I'` replaced by `S` with the preorders `r` of `τ` and
`glue r T r₀` of `τ'`; the passage to the ordered quotients does not change weak
contractibility, `weaklyContractible_separationQuotient_iff`): if the fibres
`φ*⁻¹(J_{≤x}) = {s ∈ T | r s x}`, `x ∈ J`, are weakly contractible for `r₀`, so are the fibres
`φ⁻¹(I_{≤x}) = {s | r s x}` for the preorder of `τ'`. -/
@[montpellier "156-5, 46"]
theorem cor_p46_weak (hr : IsPre r) (hT : DownClosed r T)
    (h : ∀ x ∈ T, FaiblementContractile r₀ {s | s ∈ T ∧ r s x}) (x : α) :
    FaiblementContractile (glue r T r₀) {s | r s x} :=
  cor_p46 hr hT FaiblementContractile (fun _ _ _ hpq hp => faiblementContractile_congr hpq hp)
    (fun _ _ _ hz hzZ => faiblementContractile_of_greatest hz hzZ) h x

end Ultra

end Grothendieck.Folder156_5
