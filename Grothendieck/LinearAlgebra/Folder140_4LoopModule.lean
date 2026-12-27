/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.GroupTheory.Folder140_4Splitting
import Grothendieck.Attr

/-!
# Folder 140-4, pages 47, 48, 60 and 61: the linear map `(1 − ρ_M)α₀ − (1 − σ_M)β₀`

`M = ℤλ₀ + ℤλ₁` is the abelianised group of `Π₀`, on which `ρ` and `σ` act by
`ρ_M(aλ₀ + bλ₁) = −bλ₀ + (a − b)λ₁` and `σ_M(aλ₀ + bλ₁) = bλ₀ + aλ₁`. Page 48 studies the map
`M × M → M`, `(α₀, β₀) ↦ (1 − ρ_M)α₀ − (1 − σ_M)β₀`, whose kernel `P` describes the kernel of
`Z̃_{ρ,σ} → 𝔾_m × μ × μ`, and pages 60 and 61 the same map with values in
`M₀ = {c₀λ₀ + c₁λ₁ | c₀ + c₁ ≡ 0 (3)}`.

* `loopMap_apply`: (60) and (61), in coordinates, over any commutative ring;
* `range_loopMap`: (62), the image over `ℤ` is `M₀` (`Folder140_4Splitting.M0`);
* `loopMap_surjective_iff`: over a ring `R` the map is surjective if and only if 3 is invertible;
  pages 47 (margin) and 48 observe that it is not surjective in characteristic 3;
* `kerEquiv`, `kerEquivThree`: (59), `P` is free of rank 2 if 3 is not a zero divisor; if `3 = 0`
  the kernel is free of rank 3 (margin of page 48);
* `loopMapNu_mem`, `loopMapNu_surjective`: (101) of page 60;
* `loopMap₀_surjective`, `kerEquiv₀`: (106) of page 61. In the basis `λ₁ − λ₀, 3λ₁` of `M₀` the map
  `M × M → M₀` is surjective after any base change, and its kernel stays free of rank 2; this is
  what the page expresses by « épi lisse ».

The groups `Z̃_{ρ,σ}` and `N_{ρ,σ}` of these pages are in `Folder140_4LoopGroups`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_4LoopModule

open Folder140_4Splitting

variable (R : Type*) [CommRing R]

/-- `ρ_M`, on the coordinates of `aλ₀ + bλ₁`; for `R = ℤ` see
`Folder140_4Splitting.conj_inclM_rho`. -/
def rhoM : R × R →ₗ[R] R × R where
  toFun a := (-a.2, a.1 - a.2)
  map_add' a b := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c a := Prod.ext (by simp) (by simp; ring)

/-- `σ_M`, on the coordinates of `aλ₀ + bλ₁`; for `R = ℤ` see
`Folder140_4Splitting.conj_inclM_sigma`. -/
def sigmaM : R × R →ₗ[R] R × R where
  toFun b := (b.2, b.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `M × M → M`, `(α₀, β₀) ↦ (1 − ρ_M)α₀ − (1 − σ_M)β₀`, (59). -/
@[montpellier "140-4, 48"]
def loopMap : (R × R) × (R × R) →ₗ[R] R × R :=
  (LinearMap.id - rhoM R).comp (LinearMap.fst R _ _) -
    (LinearMap.id - sigmaM R).comp (LinearMap.snd R _ _)

variable {R}

/-- (60): `(1 − ρ_M)α₀` and `(1 − σ_M)β₀` in coordinates. -/
@[montpellier "140-4, 48"]
theorem sub_apply (a₀ a₁ b₀ b₁ : R) :
    (a₀, a₁) - rhoM R (a₀, a₁) = (a₀ + a₁, 2 * a₁ - a₀) ∧
      (b₀, b₁) - sigmaM R (b₀, b₁) = (b₀ - b₁, b₁ - b₀) :=
  ⟨Prod.ext (by simp [rhoM]) (by simp [rhoM]; ring), rfl⟩

/-- (61): `(α₀, β₀) ↦ c₀λ₀ + c₁λ₁` with `c₀ = a₀ + a₁ + (b₁ − b₀)`,
`c₁ = 2a₁ − a₀ − (b₁ − b₀)`. -/
@[montpellier "140-4, 48"]
theorem loopMap_apply (a₀ a₁ b₀ b₁ : R) : loopMap R ((a₀, a₁), (b₀, b₁)) =
    (a₀ + a₁ + (b₁ - b₀), 2 * a₁ - a₀ - (b₁ - b₀)) := by
  change ((a₀, a₁) - rhoM R (a₀, a₁)) - ((b₀, b₁) - sigmaM R (b₀, b₁)) = _
  rw [(sub_apply a₀ a₁ b₀ b₁).1, (sub_apply a₀ a₁ b₀ b₁).2]
  exact Prod.ext (by change a₀ + a₁ - (b₀ - b₁) = _; ring)
    (by change 2 * a₁ - a₀ - (b₁ - b₀) = _; ring)

/-- (62): `c₀ + c₁ = 3a₁`. -/
@[montpellier "140-4, 48"]
theorem sum_loopMap (x : (R × R) × (R × R)) :
    (loopMap R x).1 + (loopMap R x).2 = 3 * x.1.2 := by
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := x
  rw [loopMap_apply]
  ring

/-- (62): the image of `M × M → M` is `M₀ = {c₀λ₀ + c₁λ₁ | c₀ + c₁ ≡ 0 (3)}`. -/
@[montpellier "140-4, 48", montpellier "140-4, 60"]
theorem range_loopMap : (LinearMap.range (loopMap ℤ)).toAddSubgroup = M0 := by
  ext c
  change (∃ x, loopMap ℤ x = c) ↔ _
  rw [mem_M0]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, sum_loopMap x⟩
  · rintro ⟨k, hk⟩
    refine ⟨((c.1 - k, k), (0, 0)), ?_⟩
    rw [loopMap_apply]
    exact Prod.ext (by simp) (by simp; linear_combination -hk)

/-- Over `R` the map is surjective if and only if 3 is invertible in `R`. Pages 47
(margin) and 48 observe that it is not surjective in characteristic 3. -/
@[montpellier "140-4, 47", montpellier "140-4, 48"]
theorem loopMap_surjective_iff : Function.Surjective (loopMap R) ↔ IsUnit (3 : R) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h (1, 0)
    have := sum_loopMap x
    rw [hx, add_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  · rintro h ⟨c₀, c₁⟩
    obtain ⟨t, ht⟩ := h.exists_right_inv
    refine ⟨((c₀ - t * (c₀ + c₁), t * (c₀ + c₁)), (0, 0)), ?_⟩
    rw [loopMap_apply]
    exact Prod.ext (by simp) (by simp; linear_combination (c₀ + c₁) * ht)

lemma mem_ker_iff (h3 : ∀ x : R, 3 * x = 0 → x = 0) (x : (R × R) × (R × R)) :
    x ∈ LinearMap.ker (loopMap R) ↔ x.1.2 = 0 ∧ x.2.1 = x.1.1 + x.2.2 := by
  have hs := sum_loopMap x
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    rw [h] at hs
    have ha : a₁ = 0 := h3 _ (by simpa using hs.symm)
    rw [loopMap_apply] at h
    have h1 : a₀ + a₁ + (b₁ - b₀) = 0 := congrArg Prod.fst h
    subst ha
    exact ⟨rfl, by linear_combination -h1⟩
  · rintro ⟨h1, h2⟩
    change a₁ = 0 at h1
    change b₀ = a₀ + b₁ at h2
    subst h1 h2
    rw [loopMap_apply]
    exact Prod.ext (by simp) (by simp)

/-- (59): the kernel `P` of `M × M → M` is free of rank 2, the coordinates being `a₀` and `b₁`. Here
the ring is any one in which 3 is not a zero divisor, such as `ℤ`. -/
@[montpellier "140-4, 48"]
def kerEquiv (h3 : ∀ x : R, 3 * x = 0 → x = 0) : LinearMap.ker (loopMap R) ≃ₗ[R] R × R where
  toFun x := ((x : (R × R) × (R × R)).1.1, (x : (R × R) × (R × R)).2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨((y.1, 0), (y.1 + y.2, y.2)), (mem_ker_iff h3 _).2 ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := (mem_ker_iff h3 _).1 x.property
    exact Subtype.ext (Prod.ext (Prod.ext rfl h1.symm) (Prod.ext h2.symm rfl))
  right_inv _ := rfl

/-- Margin of page 48: in characteristic 3 the kernel has rank 3, the coordinates being `a₀`, `a₁`
and `b₁`. -/
@[montpellier "140-4, 48"]
def kerEquivThree (h3 : (3 : R) = 0) : LinearMap.ker (loopMap R) ≃ₗ[R] R × R × R where
  toFun x := ((x : (R × R) × (R × R)).1.1, (x : (R × R) × (R × R)).1.2,
    (x : (R × R) × (R × R)).2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨((y.1, y.2.1), (y.1 + y.2.1 + y.2.2, y.2.2)), by
    rw [LinearMap.mem_ker, loopMap_apply]
    exact Prod.ext (by simp) (by simp; linear_combination y.2.1 * h3)⟩
  left_inv x := by
    obtain ⟨⟨⟨a₀, a₁⟩, b₀, b₁⟩, hx⟩ := x
    have h : a₀ + a₁ + (b₁ - b₀) = 0 :=
      congrArg Prod.fst ((loopMap_apply a₀ a₁ b₀ b₁).symm.trans hx)
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
    change a₀ + a₁ + b₁ = b₀
    linear_combination h
  right_inv _ := rfl

/-! ## The map with values in `M₀`, pages 60 and 61 -/

/-- (101): `M × M × ℤ → M`, `(α₀, β₀, ν″) ↦ (1 − ρ_M)(α₀ + ν″(λ₁ − λ₀)) + (1 − σ_M)β₀`. The sign
before `ν″` is overwritten on the page; (96) and (106) have `−` there and before `(1 − σ_M)`. The
image is the same. -/
@[montpellier "140-4, 60"]
def loopMapNu (α β : ℤ × ℤ) (n : ℤ) : ℤ × ℤ :=
  (α + n • (-1, 1) - rhoM ℤ (α + n • (-1, 1))) + (β - sigmaM ℤ β)

lemma loopMapNu_eq (α β : ℤ × ℤ) (n : ℤ) :
    loopMapNu α β n = loopMap ℤ (α + n • (-1, 1), -β) := by
  change _ = (α + n • (-1, 1) - rhoM ℤ (α + n • (-1, 1))) - (-β - sigmaM ℤ (-β))
  rw [loopMapNu, map_neg]
  abel

/-- (101): the values of the map are in `M₀`. -/
@[montpellier "140-4, 60"]
theorem loopMapNu_mem (α β : ℤ × ℤ) (n : ℤ) : loopMapNu α β n ∈ M0 := by
  rw [loopMapNu_eq, ← range_loopMap]
  exact ⟨_, rfl⟩

/-- Every element of `M₀` is a value of (101), already for `ν″ = 0`. -/
theorem loopMapNu_surjective {c : ℤ × ℤ} (hc : c ∈ M0) : ∃ α β, loopMapNu α β 0 = c := by
  rw [← range_loopMap] at hc
  obtain ⟨⟨α, β⟩, h⟩ := hc
  refine ⟨α, -β, ?_⟩
  rw [loopMapNu_eq, zero_smul, add_zero, neg_neg, h]

/-- The inclusion `M₀ → M` after base change, in the basis `λ₁ − λ₀, 3λ₁` of `M₀`
(`Folder140_4Splitting.M0_eq`). -/
def incl₀ : R × R →ₗ[R] R × R where
  toFun y := (-y.1, y.1 + 3 * y.2)
  map_add' x y := Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c x := Prod.ext (by simp) (by simp; ring)

variable (R) in
/-- (106): `M × M → M₀`, `(α̃₀, β₀) ↦ (1 − ρ_M)α̃₀ − (1 − σ_M)β₀`, in the basis `λ₁ − λ₀, 3λ₁` of
`M₀`, after base change to `R`; see `incl₀_loopMap₀`. -/
@[montpellier "140-4, 61"]
def loopMap₀ : (R × R) × (R × R) →ₗ[R] R × R where
  toFun x := (x.2.1 - x.2.2 - x.1.1 - x.1.2, x.1.2)
  map_add' x y := Prod.ext (by simp; ring) rfl
  map_smul' c x := Prod.ext (by simp; ring) rfl

/-- `loopMap₀` followed by the inclusion `M₀ → M` is `loopMap`. -/
theorem incl₀_loopMap₀ (x : (R × R) × (R × R)) : incl₀ (loopMap₀ R x) = loopMap R x := by
  obtain ⟨⟨a₀, a₁⟩, b₀, b₁⟩ := x
  rw [loopMap_apply]
  exact Prod.ext (by simp [incl₀, loopMap₀]; ring) (by simp [incl₀, loopMap₀]; ring)

/-- (106): `M × M → M₀` is surjective, and stays so after any base change. -/
@[montpellier "140-4, 61"]
theorem loopMap₀_surjective : Function.Surjective (loopMap₀ R) := fun y =>
  ⟨((-y.1 - y.2, y.2), (0, 0)), Prod.ext (by simp [loopMap₀]) rfl⟩

/-- The solutions of (105) in `M₀` form a free module of rank 2 over any commutative ring, with the
coordinates `ã₀` and `b₁`. -/
@[montpellier "140-4, 61"]
def kerEquiv₀ : LinearMap.ker (loopMap₀ R) ≃ₗ[R] R × R where
  toFun x := ((x : (R × R) × (R × R)).1.1, (x : (R × R) × (R × R)).2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨((y.1, 0), (y.1 + y.2, y.2)), by
    rw [LinearMap.mem_ker]
    exact Prod.ext (by simp [loopMap₀]) rfl⟩
  left_inv x := by
    obtain ⟨⟨⟨a₀, a₁⟩, b₀, b₁⟩, hx⟩ := x
    have h1 : b₀ - b₁ - a₀ - a₁ = 0 := congrArg Prod.fst hx
    have h2 : a₁ = 0 := congrArg Prod.snd hx
    subst h2
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
    change a₀ + b₁ = b₀
    linear_combination -h1
  right_inv _ := rfl

end Grothendieck.Folder140_4LoopModule
