/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.GTPentagon

/-!
# The pairs with (I) and (II) form a group

For `λ ∈ Ẑ^*` and `f` in the closed derived subgroup of `F̂₂`, let `F` be the endomorphism
`x ↦ x^λ`, `y ↦ f⁻¹ y^λ f`. The law is the one of Lochak–Schneps, Invent. Math. 127, page 572,
formula (2): `(λ, f) (μ, g) = (λ μ, f F(g))`, which is the composition `F ∘ G`.

* `relI_mul_iff`, `relII_mul_iff`: if `(λ, f)` satisfies (I) and (II) and `F` is injective, the
  product satisfies (I), respectively (II), if and only if `(μ, g)` does.
* `GTPair`: the pairs with (I) and (II) form a group; the inverse is `(λ⁻¹, F⁻¹(f⁻¹))`, which exists
  since `F` is bijective (`bijective_gtHom`).
* `GTPair.toMulAut_injective`: this group embeds into `Aut(F̂₂)`.

Lochak and Schneps, *The Grothendieck–Teichmüller group and automorphisms of braid groups*, page 4,
write the law in the opposite convention, and define `ĜT₀` as the group of the invertible elements
of the semigroup of the pairs with (I) and (II); by the above every element is invertible. The
relation (III) is in `GTPentagonGroup`.

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.

## References

* P. Lochak, L. Schneps, *A cohomological interpretation of the Grothendieck–Teichmüller group*,
  Invent. Math. 127 (1997), pp. 571–572
* P. Lochak, L. Schneps, *The Grothendieck–Teichmüller group and automorphisms of braid groups*, in
  The Grothendieck Theory of Dessins d'Enfants, LMS Lecture Note Ser. 200 (1994), p. 4
-/

@[expose] public section

namespace Grothendieck.GTInvertibility

open Folder140_2 Folder140_3
open scoped commutatorElement

universe u

variable {π : Type u} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π] {x y : π}

/-! ### The composition law and the relations (I) and (II) -/

section Law

variable (hb : IsFreeProfinite ![x, y])

lemma gtHom_x (l : ZHat) (f : π) : gtHom hb l f x = pow x l := subst_x hb _ _

lemma gtHom_y (l : ZHat) (f : π) : gtHom hb l f y = f⁻¹ * pow y l * f := subst_y hb _ _

lemma gtHom_one : gtHom hb 1 1 = ContinuousMonoidHom.id π :=
  hom_ext' hb (by rw [gtHom_x, pow_one]; rfl)
    (by rw [gtHom_y, pow_one, inv_one, one_mul, mul_one]; rfl)

/-- The endomorphism of `(λ, f) (μ, g) = (λ μ, f F(g))`, where `F` is the endomorphism of `(λ, f)`,
is the composite of the two endomorphisms. -/
lemma gtHom_mul (l k : ZHat) (f g : π) :
    gtHom hb (l * k) (f * gtHom hb l f g) = (gtHom hb l f).comp (gtHom hb k g) := by
  refine hom_ext' hb ?_ ?_
  · change _ = gtHom hb l f (gtHom hb k g x)
    rw [gtHom_x, gtHom_x, map_pow, gtHom_x, pow_mul]
  · change _ = gtHom hb l f (gtHom hb k g y)
    rw [gtHom_y, gtHom_y, map_mul, map_mul, map_inv, map_pow, gtHom_y]
    have h : pow (f⁻¹ * pow y l * f) k = f⁻¹ * pow y (l * k) * f := by
      have h1 := conj_pow f⁻¹ (pow y l) k
      rwa [inv_inv, ← pow_mul] at h1
    rw [h]
    simp only [mul_assoc, mul_inv_rev]

variable {hb}

/-- For `(λ, f)` with (I), the exchange of `x` and `y` commutes with the endomorphism up to
conjugation by `f`. -/
lemma swap_gtHom {f : π} (h1 : RelI hb f) (l : ZHat) (g : π) :
    subst hb y x (gtHom hb l f g) = f * gtHom hb l f (subst hb y x g) * f⁻¹ := by
  have hs : subst hb y x f = f⁻¹ := by rw [h1.symm, subst_self]
  have h : (subst hb y x).comp (gtHom hb l f) =
      (conjHom f).comp ((gtHom hb l f).comp (subst hb y x)) := by
    refine hom_ext' hb ?_ ?_
    · change subst hb y x (gtHom hb l f x) = f * gtHom hb l f (subst hb y x x) * f⁻¹
      rw [gtHom_x, map_pow, subst_x, gtHom_y]
      group
    · change subst hb y x (gtHom hb l f y) = f * gtHom hb l f (subst hb y x y) * f⁻¹
      rw [subst_y, gtHom_x, gtHom_y, map_mul, map_mul, map_inv, map_pow, subst_y, hs, inv_inv]
  exact congr($h g)

/-- The relation (I) for the product. -/
lemma relI_mul_iff {f : π} (h1 : RelI hb f) {l : ZHat}
    (hF : Function.Injective (gtHom hb l f)) (g : π) :
    RelI hb (f * gtHom hb l f g) ↔ RelI hb g := by
  have hs : subst hb y x f = f⁻¹ := by rw [h1.symm, subst_self]
  have h : f * gtHom hb l f g * subst hb y x (f * gtHom hb l f g) =
      f * gtHom hb l f (g * subst hb y x g) * f⁻¹ := by
    rw [map_mul (subst hb y x), swap_gtHom h1, hs, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [RelI, RelI, subst_self, subst_self, h, conj_eq_one_iff]
  exact hF.eq_iff' (map_one _)

/-- The image of `z = (x y)⁻¹`. -/
lemma gtHom_z {l m : ZHat} (hm : l = 2 * m + 1) {f : π} (h1 : RelI hb f) (h2 : RelII hb m f) :
    gtHom hb l f (x * y)⁻¹ = pow x m * subst hb (x * y)⁻¹ x f * pow (x * y)⁻¹ l *
      (pow x m * subst hb (x * y)⁻¹ x f)⁻¹ := by
  have h := image_z hb hm h1 h2
  rw [inv_inv] at h
  rw [map_inv, map_mul, gtHom_x, gtHom_y]
  exact inv_eq_of_mul_eq_one_right h

/-- The relation (II) for the product. -/
lemma relII_mul_iff {l m : ZHat} (hm : l = 2 * m + 1) {f : π} (h1 : RelI hb f)
    (h2 : RelII hb m f) (hF : Function.Injective (gtHom hb l f)) (n : ZHat) (g : π) :
    RelII hb (m + l * n) (f * gtHom hb l f g) ↔ RelII hb n g := by
  have hz := gtHom_z hm h1 h2
  have h2' := h2
  rw [RelII, subst_self] at h2'
  -- the two substitutions of order three
  have t1 (w : π) : subst hb (x * y)⁻¹ x (gtHom hb l f w) =
      (subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹ * gtHom hb l f (subst hb (x * y)⁻¹ x w) *
        (pow x m * subst hb (x * y)⁻¹ x f) := by
    have h : (subst hb (x * y)⁻¹ x).comp (gtHom hb l f) =
        (conjHom ((subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹)).comp
          ((gtHom hb l f).comp (subst hb (x * y)⁻¹ x)) := by
      refine hom_ext' hb ?_ ?_
      · change subst hb (x * y)⁻¹ x (gtHom hb l f x) = (subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹ *
          gtHom hb l f (subst hb (x * y)⁻¹ x x) * ((subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹)⁻¹
        rw [gtHom_x, map_pow, subst_x, hz]
        group
      · change subst hb (x * y)⁻¹ x (gtHom hb l f y) = (subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹ *
          gtHom hb l f (subst hb (x * y)⁻¹ x y) * ((subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹)⁻¹
        have hc : (pow x m)⁻¹ * pow x l * pow x m = pow x l := by
          rw [mul_assoc, ← pow_add, add_comm, pow_add, inv_mul_cancel_left]
        rw [gtHom_y, map_mul, map_mul, map_inv, map_pow, subst_y, gtHom_x]
        nth_rw 1 [← hc]
        group
    have h3 := congr($h w)
    change subst hb (x * y)⁻¹ x (gtHom hb l f w) = (subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹ *
      gtHom hb l f (subst hb (x * y)⁻¹ x w) * ((subst hb (x * y)⁻¹ x f)⁻¹ * (pow x m)⁻¹)⁻¹ at h3
    rw [h3]
    group
  have t2 (w : π) : subst hb y (x * y)⁻¹ (gtHom hb l f w) =
      pow y m * f * gtHom hb l f (subst hb y (x * y)⁻¹ w) * (pow y m * f)⁻¹ := by
    have h : (subst hb y (x * y)⁻¹).comp (gtHom hb l f) =
        (conjHom (pow y m * f)).comp ((gtHom hb l f).comp (subst hb y (x * y)⁻¹)) := by
      refine hom_ext' hb ?_ ?_
      · change subst hb y (x * y)⁻¹ (gtHom hb l f x) = pow y m * f *
          gtHom hb l f (subst hb y (x * y)⁻¹ x) * (pow y m * f)⁻¹
        have hc : pow y m * pow y l * (pow y m)⁻¹ = pow y l := by
          rw [← pow_add, add_comm, pow_add, mul_inv_cancel_right]
        rw [gtHom_x, map_pow, subst_x, gtHom_y]
        nth_rw 1 [← hc]
        group
      · change subst hb y (x * y)⁻¹ (gtHom hb l f y) = pow y m * f *
          gtHom hb l f (subst hb y (x * y)⁻¹ y) * (pow y m * f)⁻¹
        have hc : (pow (x * y)⁻¹ m)⁻¹ * pow (x * y)⁻¹ l * pow (x * y)⁻¹ m = pow (x * y)⁻¹ l := by
          rw [mul_assoc, ← pow_add, add_comm, pow_add, inv_mul_cancel_left]
        have hk : pow y m * f * (pow x m * subst hb (x * y)⁻¹ x f) =
            (subst hb y (x * y)⁻¹ f)⁻¹ * (pow (x * y)⁻¹ m)⁻¹ := by
          have h3 : f * pow x m * subst hb (x * y)⁻¹ x f *
              (pow (x * y)⁻¹ m * subst hb y (x * y)⁻¹ f * pow y m) = 1 := by
            simpa only [mul_assoc] using h2'
          have h4 := eq_inv_of_mul_eq_one_left h3
          calc _ = pow y m * (f * pow x m * subst hb (x * y)⁻¹ x f) := by simp only [mul_assoc]
            _ = _ := by rw [h4]; group
        rw [gtHom_y, map_mul, map_mul, map_inv, map_pow, subst_y, hz]
        calc _ = (subst hb y (x * y)⁻¹ f)⁻¹ * ((pow (x * y)⁻¹ m)⁻¹ * pow (x * y)⁻¹ l *
              pow (x * y)⁻¹ m) * subst hb y (x * y)⁻¹ f := by rw [hc]
          _ = pow y m * f * (pow x m * subst hb (x * y)⁻¹ x f) * pow (x * y)⁻¹ l *
              (pow y m * f * (pow x m * subst hb (x * y)⁻¹ x f))⁻¹ := by rw [hk]; group
          _ = _ := by group
    exact congr($h w)
  have hP : f * gtHom hb l f g * pow x (m + l * n) *
      subst hb (x * y)⁻¹ x (f * gtHom hb l f g) * pow (x * y)⁻¹ (m + l * n) *
      subst hb y (x * y)⁻¹ (f * gtHom hb l f g) * pow y (m + l * n) =
      f * gtHom hb l f (g * pow x n * subst hb (x * y)⁻¹ x g * pow (x * y)⁻¹ n *
        subst hb y (x * y)⁻¹ g * pow y n) * f⁻¹ := by
    have p1 : gtHom hb l f (pow x n) = pow x (l * n) := by rw [map_pow, gtHom_x, pow_mul]
    have p2 : gtHom hb l f (pow y n) = f⁻¹ * pow y (l * n) * f := by
      have := conj_pow f⁻¹ (pow y l) n
      rwa [inv_inv, ← pow_mul, ← gtHom_y hb, ← map_pow] at this
    have p3 : gtHom hb l f (pow (x * y)⁻¹ n) = pow x m * subst hb (x * y)⁻¹ x f *
        pow (x * y)⁻¹ (l * n) * (pow x m * subst hb (x * y)⁻¹ x f)⁻¹ := by
      rw [map_pow, hz, conj_pow, pow_mul]
    have hh : pow (x * y)⁻¹ m * subst hb y (x * y)⁻¹ f * pow y m * f =
        (pow x m * subst hb (x * y)⁻¹ x f)⁻¹ := by
      have h3 : f * (pow x m * subst hb (x * y)⁻¹ x f) *
          (pow (x * y)⁻¹ m * subst hb y (x * y)⁻¹ f * pow y m) = 1 := by
        simpa only [mul_assoc] using h2'
      have h4 := eq_inv_of_mul_eq_one_right h3
      rw [h4]
      group
    simp only [map_mul] at t1 t2 ⊢
    rw [t1, t2, p1, p2, p3, pow_add y]
    rw [show pow x (m + l * n) = pow x (l * n) * pow x m by rw [add_comm, pow_add],
      show pow (x * y)⁻¹ (m + l * n) = pow (x * y)⁻¹ (l * n) * pow (x * y)⁻¹ m by
        rw [add_comm, pow_add]]
    generalize gtHom hb l f (subst hb y (x * y)⁻¹ g) = v3 at *
    generalize gtHom hb l f (subst hb (x * y)⁻¹ x g) = v2 at *
    generalize gtHom hb l f g = v1 at *
    generalize subst hb y (x * y)⁻¹ f = c at *
    generalize subst hb (x * y)⁻¹ x f = b at *
    calc _ = f * v1 * pow x (l * n) * v2 * (pow x m * b) * pow (x * y)⁻¹ (l * n) *
          (pow (x * y)⁻¹ m * c * pow y m * f) * v3 * f⁻¹ * pow y (l * n) := by group
      _ = _ := by rw [hh]; group
  rw [RelII, RelII, subst_self, subst_self, hP, conj_eq_one_iff]
  exact hF.eq_iff' (map_one _)

end Law

/-! ### The exponent and the element are determined by the endomorphism -/

section Unique

variable (hb : IsFreeProfinite ![x, y])

/-- The coordinate `F̂₂ → Ẑ` with `x ↦ a`, `y ↦ b`, for `a`, `b` in `Ẑ` written multiplicatively. -/
noncomputable def coord (a b : TauCeti.zHat.{u}) : π →ₜ* TauCeti.zHat.{0} :=
  (TauCeti.zHat.lift.{u} TauCeti.zHat.gen.{0}).comp (subst hb a b)

lemma commute_zHat (a b : TauCeti.zHat.{u}) : Commute a b := mul_comm' a b

lemma pow_gen (l : ZHat) : pow TauCeti.zHat.gen.{0} l = l.toMul := by
  have h : TauCeti.zHat.lift.{0} TauCeti.zHat.gen.{0} = ContinuousMonoidHom.id _ :=
    TauCeti.zHat.hom_ext (by rw [TauCeti.zHat.lift_gen]; rfl)
  exact congr($h l.toMul)

lemma coord_x (b : TauCeti.zHat.{u}) (l : ZHat) :
    coord hb TauCeti.zHat.gen b (pow x l) = l.toMul := by
  rw [map_pow, ← pow_gen l]
  congr 1
  change TauCeti.zHat.lift.{u} _ (subst hb _ _ x) = _
  rw [subst_x, TauCeti.zHat.lift_gen]

lemma coord_y (a : TauCeti.zHat.{u}) (l : ZHat) :
    coord hb a TauCeti.zHat.gen (pow y l) = l.toMul := by
  rw [map_pow, ← pow_gen l]
  congr 1
  change TauCeti.zHat.lift.{u} _ (subst hb _ _ y) = _
  rw [subst_y, TauCeti.zHat.lift_gen]

lemma coord_derived (a b : TauCeti.zHat.{u}) {f : π}
    (hf : f ∈ (commutator π).topologicalClosure) : coord hb a b f = 1 := by
  change TauCeti.zHat.lift.{u} _ (subst hb a b f) = 1
  rw [subst_eq_one hb (commute_zHat a b) hf, map_one]

include hb in
lemma pow_x_injective : Function.Injective (pow x : ZHat → π) := fun l l' h => by
  have h1 := congr_arg (coord hb TauCeti.zHat.gen 1) h
  rw [coord_x, coord_x] at h1
  exact h1

/-- An element of the closed subgroup of `g` is a power `g^k`, `k ∈ Ẑ`. -/
lemma exists_pow_of_mem {g w : π} (h : w ∈ closedZpowers g) : ∃ k : ZHat, pow g k = w := by
  have h1 : closedZpowers g ≤ (TauCeti.zHat.lift.{0} g).toMonoidHom.range := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨(1 : ZHat).toMul, ?_⟩) ?_
    · exact pow_one g
    · exact (isCompact_range (map_continuous (TauCeti.zHat.lift.{0} g))).isClosed
  obtain ⟨k, hk⟩ := h1 h
  exact ⟨Additive.ofMul k, hk⟩

/-- The pair `(λ, f)`, with `λ` a unit and `f` in the closed derived subgroup, is determined by its
endomorphism. -/
theorem gtHom_injective {l l' : ZHatˣ} {f f' : π} (hf : f ∈ (commutator π).topologicalClosure)
    (hf' : f' ∈ (commutator π).topologicalClosure)
    (h : gtHom hb (l : ZHat) f = gtHom hb (l' : ZHat) f') : l = l' ∧ f = f' := by
  have hx := congr($h x)
  rw [gtHom_x, gtHom_x] at hx
  have hl : l = l' := Units.ext (pow_x_injective hb hx)
  subst hl
  refine ⟨rfl, ?_⟩
  have hy := congr($h y)
  rw [gtHom_y, gtHom_y] at hy
  have h1 : Commute (f' * f⁻¹) (pow y (l : ZHat)) := by
    change f' * f⁻¹ * pow y (l : ZHat) = pow y (l : ZHat) * (f' * f⁻¹)
    calc _ = f' * (f⁻¹ * pow y (l : ZHat) * f) * f⁻¹ := by group
      _ = _ := by rw [hy]; group
  have h2 : Commute (f' * f⁻¹) y := by
    refine commute_of_mem_closedZpowers h1 ?_
    rw [closedZpowers_pow]
    exact mem_closedZpowers y
  have h3 : f' * f⁻¹ ∈ closedZpowers y := by
    have h4 := hb.centralizer_pow 1 one_ne_zero
    rw [_root_.pow_one] at h4
    change Subgroup.centralizer {y} = closedZpowers y at h4
    rw [← h4]
    exact Subgroup.mem_centralizer_singleton_iff.2 h2.eq
  obtain ⟨k, hk⟩ := exists_pow_of_mem h3
  have h5 := coord_derived hb 1 TauCeti.zHat.gen (mul_mem hf' (inv_mem hf))
  rw [← hk, coord_y] at h5
  have h6 : k = 0 := h5
  rw [h6] at hk
  have h7 : pow y 0 = 1 := map_one (TauCeti.zHat.lift.{0} y)
  rw [h7] at hk
  exact (mul_inv_eq_one.1 hk.symm).symm

end Unique

/-! ### The group of the pairs with (I) and (II) -/

omit [CompactSpace π] [TotallyDisconnectedSpace π] in
/-- A continuous homomorphism preserves the closed derived subgroup. -/
lemma map_mem_derived (φ : π →ₜ* π) {f : π} (hf : f ∈ (commutator π).topologicalClosure) :
    φ f ∈ (commutator π).topologicalClosure := by
  have h : (commutator π).topologicalClosure ≤
      (commutator π).topologicalClosure.comap φ.toMonoidHom := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      ((Subgroup.isClosed_topologicalClosure _).preimage (map_continuous φ))
    rw [commutator_def, Subgroup.commutator_le]
    intro v _ w _
    refine Subgroup.le_topologicalClosure _ ?_
    change φ ⁅v, w⁆ ∈ _
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact h hf

/-- The pairs `(λ, f)`, `λ ∈ Ẑ^*`, `f` in the closed derived subgroup of `F̂₂`, that satisfy (I)
and (II). -/
@[ext]
structure GTPair (hb : IsFreeProfinite ![x, y]) where
  /-- The exponent `λ`. -/
  l : ZHatˣ
  /-- The element `f`. -/
  f : π
  mem : f ∈ (commutator π).topologicalClosure
  relI : RelI hb f
  relII : ∃ m : ZHat, (l : ZHat) = 2 * m + 1 ∧ RelII hb m f

namespace GTPair

variable {hb : IsFreeProfinite ![x, y]}

/-- The endomorphism `x ↦ x^λ`, `y ↦ f⁻¹ y^λ f`. -/
noncomputable def hom (p : GTPair hb) : π →ₜ* π := gtHom hb (p.l : ZHat) p.f

lemma bijective_hom (p : GTPair hb) : Function.Bijective p.hom := by
  obtain ⟨m, hm, h⟩ := p.relII
  exact bijective_gtHom hb p.l hm p.relI h

/-- The law `(λ, f) (μ, g) = (λ μ, f F(g))`, where `F` is the endomorphism of `(λ, f)`. -/
noncomputable instance : Mul (GTPair hb) where
  mul p q :=
    { l := p.l * q.l
      f := p.f * p.hom q.f
      mem := mul_mem p.mem (map_mem_derived _ q.mem)
      relI := (relI_mul_iff p.relI p.bijective_hom.1 _).2 q.relI
      relII := by
        obtain ⟨m, hm, h⟩ := p.relII
        obtain ⟨n, hn, h'⟩ := q.relII
        refine ⟨m + p.l * n, ?_, (relII_mul_iff hm p.relI h p.bijective_hom.1 n _).2 h'⟩
        rw [Units.val_mul, hn, mul_add, mul_one]
        nth_rw 2 [hm]
        ring }

@[simp] lemma mul_l (p q : GTPair hb) : (p * q).l = p.l * q.l := rfl

@[simp] lemma mul_f (p q : GTPair hb) : (p * q).f = p.f * p.hom q.f := rfl

noncomputable instance : One (GTPair hb) where
  one :=
    { l := 1
      f := 1
      mem := one_mem _
      relI := by rw [RelI, map_one, map_one, mul_one]
      relII := ⟨0, by rw [Units.val_one, mul_zero, zero_add], by
        have h (g : π) : pow g 0 = 1 := map_one (TauCeti.zHat.lift.{0} g)
        simp only [RelII, map_one, h, mul_one]⟩ }

@[simp] lemma one_l : (1 : GTPair hb).l = 1 := rfl

@[simp] lemma one_f : (1 : GTPair hb).f = 1 := rfl

lemma hom_one : (1 : GTPair hb).hom = ContinuousMonoidHom.id π := gtHom_one hb

/-- The endomorphism of a product is the composite. -/
lemma hom_mul (p q : GTPair hb) : (p * q).hom = p.hom.comp q.hom := gtHom_mul hb _ _ _ _

/-- The inverse `(λ⁻¹, F⁻¹(f⁻¹))`; it exists because `F` is bijective (`bijective_gtHom`). -/
noncomputable instance : Inv (GTPair hb) where
  inv p :=
    let e := Equiv.ofBijective p.hom p.bijective_hom
    have he : p.hom (e.symm p.f⁻¹) = p.f⁻¹ := e.apply_symm_apply _
    have he1 : p.f * p.hom (e.symm p.f⁻¹) = 1 := by rw [he, mul_inv_cancel]
    { l := p.l⁻¹
      f := e.symm p.f⁻¹
      mem := by
        let ψ : π →ₜ* π :=
          { (MulEquiv.ofBijective p.hom.toMonoidHom p.bijective_hom).symm.toMonoidHom with
            continuous_toFun := (map_continuous p.hom).continuous_symm_of_equiv_compact_to_t2
              (f := e) }
        exact map_mem_derived ψ (inv_mem p.mem)
      relI := by
        refine (relI_mul_iff p.relI p.bijective_hom.1 _).1 ?_
        change RelI hb (p.f * p.hom (e.symm p.f⁻¹))
        rw [he1]
        exact (1 : GTPair hb).relI
      relII := by
        obtain ⟨m, hm, h⟩ := p.relII
        have h1 : m + (p.l : ZHat) * -(((p.l⁻¹ : ZHatˣ) : ZHat) * m) = 0 := by
          rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
        refine ⟨-(((p.l⁻¹ : ZHatˣ) : ZHat) * m), ?_,
          (relII_mul_iff hm p.relI h p.bijective_hom.1 _ _).1 ?_⟩
        · calc ((p.l⁻¹ : ZHatˣ) : ZHat) =
              ((p.l⁻¹ : ZHatˣ) : ZHat) * (p.l - 2 * m) := by rw [hm]; ring
            _ = _ := by rw [mul_sub, Units.inv_mul]; ring
        · rw [h1]
          change RelII hb 0 (p.f * p.hom (e.symm p.f⁻¹))
          rw [he1]
          have h2 (g : π) : pow g 0 = 1 := map_one (TauCeti.zHat.lift.{0} g)
          simp only [RelII, map_one, h2, mul_one] }

@[simp] lemma inv_l (p : GTPair hb) : p⁻¹.l = p.l⁻¹ := rfl

lemma hom_inv_f (p : GTPair hb) : p.hom p⁻¹.f = p.f⁻¹ :=
  (Equiv.ofBijective p.hom p.bijective_hom).apply_symm_apply _

/-- **The pairs with (I) and (II) form a group** for the law `(λ, f) (μ, g) = (λ μ, f F(g))`. -/
noncomputable instance : Group (GTPair hb) :=
  Group.ofRightAxioms
    (fun p q r => GTPair.ext (mul_assoc _ _ _) (by
      rw [mul_f, mul_f, mul_f, mul_f, hom_mul, map_mul, mul_assoc]
      rfl))
    (fun p => GTPair.ext (mul_one _) (by rw [mul_f, one_f, map_one, mul_one]))
    (fun p => GTPair.ext (mul_inv_cancel _) (by rw [mul_f, hom_inv_f, mul_inv_cancel]; rfl))

/-- The automorphism of `F̂₂` of a pair with (I) and (II). -/
noncomputable def toMulAut : GTPair hb →* MulAut π where
  toFun p := MulEquiv.ofBijective p.hom.toMonoidHom p.bijective_hom
  map_one' := MulEquiv.ext fun g => congr($(hom_one (hb := hb)) g)
  map_mul' p q := MulEquiv.ext fun g => congr($(hom_mul p q) g)

lemma toMulAut_apply (p : GTPair hb) (g : π) : toMulAut p g = gtHom hb (p.l : ZHat) p.f g := rfl

/-- **The group of the pairs with (I) and (II) embeds into `Aut(F̂₂)`**. -/
theorem toMulAut_injective : Function.Injective (toMulAut (hb := hb)) := fun p q h => by
  obtain ⟨h1, h2⟩ := gtHom_injective hb p.mem q.mem (ContinuousMonoidHom.ext fun g => congr($h g))
  exact GTPair.ext h1 h2

/-- The automorphism of a pair is a homeomorphism. -/
lemma continuous_toMulAut (p : GTPair hb) :
    Continuous (toMulAut p) ∧ Continuous (toMulAut p).symm := by
  refine ⟨map_continuous p.hom, ?_⟩
  have h : (toMulAut p).symm = toMulAut p⁻¹ := (map_inv toMulAut p).symm
  rw [h]
  exact map_continuous p⁻¹.hom

end GTPair

end Grothendieck.GTInvertibility
