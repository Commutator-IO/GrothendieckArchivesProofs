/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.AmpleCharacterization.ClauseSixConverse
public import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Affine
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Composition
public import StacksFrontier.AlgebraicGeometry.PicardGroup.TensorPower
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleReduction.Basic
public import StacksFrontier.AlgebraicGeometry.TensorPowerProduct.Basic
public import Mathlib.Analysis.Convex.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: the ample cone in `Pic(X) ⊗ ℚ`

Let `f : X ⟶ Y` be a morphism of schemes. The sheaves which are ample relative to `f` define a
convex cone in `Pic(X) ⊗ ℚ`; if `Y` is quasi-compact and there is at least one ample sheaf, this
cone spans the vector space.

## Main results

* `Buffalo.AG.Part07.isRelativelyAmple_tensor`: the tensor product of two sheaves which are ample
  relative to `f` is ample relative to `f`.
* `Buffalo.AG.Part07.prop_27035`: the classes in `Pic(X) ⊗ ℚ` which have an ample multiple form a
  convex cone.
* `Buffalo.AG.Part07.isRelativelyAmple_id`: every invertible sheaf is ample relative to `𝟙 X`.
* `Buffalo.AG.Part07.prop_27219`: for `Y` quasi-compact, `L` ample and `M` invertible,
  `L ^ n ⊗ M` is ample for `n` large; the ample cone spans `Pic(X) ⊗ ℚ`.
* `Buffalo.AG.Part07.prop_33600`: `X` is quasi-affine if and only if it carries an invertible sheaf
  `L` such that `L` and its inverse are ample.

These statements are deduced from the Stacks development (tags 01CX, 01PS, 01Q3, 0890, 0C4K).

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:30:35 to 9:20:00)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Ample (IsInvertibleModule IsAmple tensorPowModule unitModule)
open Stacks.RelativeAmple (IsRelativelyAmple)
open Stacks.RelativeVeryAmple (tensorModules)
open Stacks.SheafOfModules (picardClass picardClass_eq_iff)
open scoped TensorProduct

universe u

namespace Buffalo.AG.Part07

variable {X Y : Scheme.{u}}

/-- The Picard group of a scheme, written additively. -/
abbrev Pic (X : Scheme.{u}) : Type _ :=
  Stacks.SheafOfModules.PicardGroup X.presheaf X.ringCatIsSheaf

/-- The class in the Picard group of an invertible sheaf. -/
noncomputable def picClass (L : X.Modules) [IsInvertibleModule X L] : Pic X :=
  picardClass X.presheaf X.ringCatIsSheaf L (.ofAlgebraicGeometry _ _ L ‹_›)

theorem picClass_eq_iff (L M : X.Modules) [IsInvertibleModule X L] [IsInvertibleModule X M] :
    picClass L = picClass M ↔ Nonempty (L ≅ M) :=
  picardClass_eq_iff _ _ _ _ _ _

theorem exists_picClass_eq (c : Pic X) :
    ∃ (L : X.Modules) (_ : IsInvertibleModule X L), picClass L = c := by
  obtain ⟨L, hL, h⟩ := Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c
  exact ⟨L, (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).1 hL, h⟩

theorem picClass_tensor (L M : X.Modules) [IsInvertibleModule X L] [IsInvertibleModule X M] :
    picClass (tensorModules X L M) = picClass L + picClass M :=
  (Stacks.SheafOfModules.picardClass_tensorSheaf X.presheaf X.ringCatIsSheaf L M _ _ _).symm

theorem picClass_tensorPow (L : X.Modules) [IsInvertibleModule X L] (n : ℤ) :
    picClass (tensorPowModule X L n) = n • picClass L := by
  refine Eq.trans ?_ (Stacks.SheafOfModules.picardClass_schemeTensorPower X L
    (.ofAlgebraicGeometry _ _ L ‹_›) n)
  exact (picardClass_eq_iff _ _ _ _ _ _).2
    ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso X L n).symm⟩

theorem picClass_unit : picClass (unitModule X) = 0 :=
  Stacks.SheafOfModules.picardClass_zero X.presheaf X.ringCatIsSheaf

/-- Ampleness depends only on the class in the Picard group. -/
theorem IsRelativelyAmple.of_picClass_eq {f : X ⟶ Y} {L M : X.Modules} [IsInvertibleModule X L]
    [IsInvertibleModule X M] (h : IsRelativelyAmple f L) (e : picClass L = picClass M) :
    IsRelativelyAmple f M := by
  obtain ⟨i⟩ := (picClass_eq_iff L M).1 e
  exact (Stacks.RelativeVeryAmple.isRelativelyAmple_congr f L M i).1 h

/-- The tensor product of two ample invertible sheaves is ample. -/
theorem isAmple_tensor (L M : X.Modules) [IsInvertibleModule X L] [IsInvertibleModule X M]
    (hL : IsAmple X L) (hM : IsAmple X M) : IsAmple X (tensorModules X L M) := by
  refine (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).1
    (Scheme.Modules.isAmple_tensor_of_power_sections_cover X L M
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).2 hL) fun x => ?_)
  obtain ⟨n, hn, s, hs, -⟩ := ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X M).2 hM).2 x
  exact ⟨n, hn, s, hs⟩

theorem isInvertibleModule_tensorModules (L M : X.Modules) [IsInvertibleModule X L]
    [IsInvertibleModule X M] : IsInvertibleModule X (tensorModules X L M) := inferInstance

/-- The tensor product of two sheaves which are ample relative to `f` is ample relative to `f`. -/
theorem isRelativelyAmple_tensor (f : X ⟶ Y) (L M : X.Modules) [IsInvertibleModule X L]
    [IsInvertibleModule X M] (hL : IsRelativelyAmple f L) (hM : IsRelativelyAmple f M) :
    IsRelativelyAmple f (tensorModules X L M) := by
  refine ⟨hL.1, fun V hV => ?_⟩
  exact (@Stacks.RelativeVeryAmple.isAmple_congr _ _ _ (isInvertibleModule_tensorModules _ _) _
    (Stacks.RelativeVeryAmple.pullbackTensorModulesIso (f ⁻¹ᵁ V).ι L M).symm).1
    (isAmple_tensor _ _ (hL.2 V hV) (hM.2 V hV))

/-- The positive tensor powers of a sheaf which is ample relative to `f` are ample relative
to `f`. -/
theorem isRelativelyAmple_tensorPow (f : X ⟶ Y) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsRelativelyAmple f L) (n : ℕ) (hn : 1 ≤ n) :
    IsRelativelyAmple f (tensorPowModule X L (n : ℤ)) :=
  Stacks.Tag01VUReduction.isRelativelyAmple_tensorPowModule_of_isRelativelyAmple f L n hn
    hL

/-! ### The ample cone -/

/-- The classes in `Pic(X) ⊗ ℚ` some positive multiple of which is the class of a sheaf ample
relative to `f`. -/
def ampleCone (f : X ⟶ Y) : Set (ℚ ⊗[ℤ] Pic X) :=
  {x | ∃ (n : ℕ) (L : X.Modules) (_ : IsInvertibleModule X L), 0 < n ∧ IsRelativelyAmple f L ∧
    (n : ℚ) • x = 1 ⊗ₜ[ℤ] picClass L}

theorem natCast_smul_tmul {P : Type*} [AddCommGroup P] (n : ℕ) (c : P) :
    (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] c) = 1 ⊗ₜ[ℤ] ((n : ℤ) • c) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  simp

/-- The class of a sheaf which is ample relative to `f` belongs to the ample cone. -/
theorem tmul_picClass_mem_ampleCone (f : X ⟶ Y) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsRelativelyAmple f L) : 1 ⊗ₜ[ℤ] picClass L ∈ ampleCone f :=
  ⟨1, L, ‹_›, Nat.one_pos, hL, by rw [Nat.cast_one, one_smul]⟩

theorem ampleCone_add_mem (f : X ⟶ Y) {x y : ℚ ⊗[ℤ] Pic X} (hx : x ∈ ampleCone f)
    (hy : y ∈ ampleCone f) : x + y ∈ ampleCone f := by
  obtain ⟨n, L, _, hn, hL, hx⟩ := hx
  obtain ⟨m, M, _, hm, hM, hy⟩ := hy
  refine ⟨m * n, tensorModules X (tensorPowModule X L (m : ℤ)) (tensorPowModule X M (n : ℤ)),
    inferInstance, Nat.mul_pos hm hn, isRelativelyAmple_tensor f _ _
      (isRelativelyAmple_tensorPow f L hL m hm) (isRelativelyAmple_tensorPow f M hM n hn), ?_⟩
  rw [picClass_tensor, picClass_tensorPow, picClass_tensorPow, TensorProduct.tmul_add,
    ← natCast_smul_tmul, ← natCast_smul_tmul, ← hx, ← hy, smul_add, smul_smul, smul_smul,
    Nat.cast_mul, mul_comm (n : ℚ) (m : ℚ)]

theorem ampleCone_smul_mem (f : X ⟶ Y) {q : ℚ} (hq : 0 < q) {x : ℚ ⊗[ℤ] Pic X}
    (hx : x ∈ ampleCone f) : q • x ∈ ampleCone f := by
  obtain ⟨n, L, _, hn, hL, hx⟩ := hx
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq).le
  have ha0 : 0 < a := by
    have := Rat.num_pos.2 hq
    omega
  refine ⟨q.den * n, tensorPowModule X L (a : ℤ), inferInstance, Nat.mul_pos q.den_pos hn,
    isRelativelyAmple_tensorPow f L hL a ha0, ?_⟩
  have h : ((q.den * n : ℕ) : ℚ) * q = (a : ℚ) * n := by
    have h' : q * q.den = q.num := Rat.mul_den_eq_num q
    rw [ha] at h'
    push_cast at h' ⊢
    rw [← h']
    ring
  rw [picClass_tensorPow, ← natCast_smul_tmul, ← hx, smul_smul, smul_smul, h]

/-- Oqhr-Gt66es-27035 (7:30:35) [prop] The classes of `Pic(X) ⊗ ℚ` some positive multiple of which
is ample (relative to `f : X ⟶ Y`) form a convex cone: they are stable under addition and under
multiplication by the positive rational numbers. -/
@[buffalo "Oqhr-Gt66es-27035"]
theorem prop_27035 (f : X ⟶ Y) :
    Convex ℚ (ampleCone f) ∧ (∀ x ∈ ampleCone f, ∀ y ∈ ampleCone f, x + y ∈ ampleCone f) ∧
      ∀ q : ℚ, 0 < q → ∀ x ∈ ampleCone f, q • x ∈ ampleCone f := by
  refine ⟨fun x hx y hy a b ha hb hab => ?_, fun x hx y hy => ampleCone_add_mem f hx hy,
    fun q hq x hx => ampleCone_smul_mem f hq hx⟩
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    rwa [hab, zero_smul, one_smul, zero_add]
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero] at hab
    rwa [hab, zero_smul, one_smul, add_zero]
  exact ampleCone_add_mem f (ampleCone_smul_mem f ha hx) (ampleCone_smul_mem f hb hy)

/-- Every invertible sheaf on an affine scheme is ample. -/
theorem isAmple_of_isAffine [IsAffine X] (L : X.Modules) [IsInvertibleModule X L] :
    IsAmple X L :=
  (Stacks.AmpleCharacterization.isAmple_iff_quasiSeparatedSpace_and_isEventuallyGloballyGenerated
    L).2 ⟨inferInstance,
      Stacks.AmpleEventualGeneration.isEventuallyGloballyGenerated_of_isAffine L⟩

/-- Every invertible sheaf on `X` is ample relative to the identity of `X`. -/
theorem isRelativelyAmple_id (L : X.Modules) [IsInvertibleModule X L] :
    IsRelativelyAmple (𝟙 X) L := by
  refine ⟨inferInstance, fun V hV => ?_⟩
  have : IsAffine (𝟙 X ⁻¹ᵁ V).toScheme := hV
  exact isAmple_of_isAffine _

/-- Oqhr-Gt66es-27219 (7:33:39) [prop] Let `Y` be quasi-compact, `L` ample relative to `f : X ⟶ Y`
and `M` any invertible sheaf on `X`. Then `L ^ n ⊗ M` is ample relative to `f` for `n` large
enough. -/
@[buffalo "Oqhr-Gt66es-27219"]
theorem prop_27219 [CompactSpace Y] (f : X ⟶ Y) (L M : X.Modules) [IsInvertibleModule X L]
    [IsInvertibleModule X M] (hL : IsRelativelyAmple f L) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsRelativelyAmple f (tensorModules X (tensorPowModule X L (n : ℤ)) M) := by
  obtain ⟨n₀, h⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp (𝟙 X) f M L
    (isRelativelyAmple_id M) hL
  refine ⟨n₀, fun n hn => ?_⟩
  have h' := h n hn
  rw [Category.id_comp] at h'
  refine IsRelativelyAmple.of_picClass_eq h' ?_
  refine (picClass_tensor M _).trans ((add_comm _ _).trans ?_)
  rw [picClass_tensor]
  congr 1
  exact (picClass_eq_iff _ _).2
    ⟨(Scheme.Modules.pullbackId X).app (tensorPowModule X L (n : ℤ))⟩

/-- Oqhr-Gt66es-27219 (7:33:39) [prop] (second assertion) If `Y` is quasi-compact and `X` carries a
sheaf which is ample relative to `f : X ⟶ Y`, the ample cone spans the vector space
`Pic(X) ⊗ ℚ`. -/
@[buffalo "Oqhr-Gt66es-27219"]
theorem prop_27219_span [CompactSpace Y] (f : X ⟶ Y) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsRelativelyAmple f L) : Submodule.span ℚ (ampleCone f) = ⊤ := by
  refine eq_top_iff.2 fun t _ => ?_
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul q c =>
    obtain ⟨M, _, rfl⟩ := exists_picClass_eq c
    obtain ⟨n₀, h⟩ := prop_27219 f L M hL
    have h₁ := tmul_picClass_mem_ampleCone f _ (h (n₀ + 1) (Nat.le_succ _))
    have h₂ := tmul_picClass_mem_ampleCone f _
      (isRelativelyAmple_tensorPow f L hL (n₀ + 1) (Nat.succ_pos _))
    have e : q ⊗ₜ[ℤ] picClass M = q • ((1 : ℚ) ⊗ₜ[ℤ] picClass
        (tensorModules X (tensorPowModule X L ((n₀ + 1 : ℕ) : ℤ)) M) -
          1 ⊗ₜ[ℤ] picClass (tensorPowModule X L ((n₀ + 1 : ℕ) : ℤ))) := by
      rw [picClass_tensor, TensorProduct.tmul_add, add_sub_cancel_left, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _
      (sub_mem (Submodule.subset_span h₁) (Submodule.subset_span h₂))

/-- Oqhr-Gt66es-33600 (9:20:00) [prop] A scheme `X` is quasi-affine if and only if there is an
invertible sheaf `L` on `X` such that `L` and its inverse `L ^ (-1)` are ample. -/
@[buffalo "Oqhr-Gt66es-33600"]
theorem prop_33600 (X : Scheme.{u}) :
    X.IsQuasiAffine ↔ ∃ (L : X.Modules) (_ : IsInvertibleModule X L),
      IsAmple X L ∧ IsAmple X (tensorPowModule X L (-1)) := by
  rw [Stacks.Ample.isQuasiAffine_iff_isAmple X]
  constructor
  · intro h
    refine ⟨unitModule X, inferInstance, h, ?_⟩
    obtain ⟨e⟩ := (picClass_eq_iff (unitModule X) (tensorPowModule X (unitModule X) (-1))).1 (by
      rw [picClass_tensorPow, picClass_unit, smul_zero])
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).1 h
  · rintro ⟨L, _, h₁, h₂⟩
    obtain ⟨e⟩ := (picClass_eq_iff (tensorModules X L (tensorPowModule X L (-1)))
      (unitModule X)).1 (by
        rw [picClass_tensor, picClass_tensorPow, picClass_unit, neg_one_smul, add_neg_cancel])
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).1 (isAmple_tensor _ _ h₁ h₂)

/-- Oqhr-Gt66es-31946 (8:52:26) [def] An invertible sheaf `L` on a scheme `X` is ample if `X` is
quasi-compact and every point has an affine neighbourhood of the form `X_s`, for a section `s` of a
power `L ^ n`, `n ≥ 1`. On a quasi-compact and quasi-separated scheme this is equivalent to: for
every quasi-coherent module `F` of finite type, `F ⊗ L ^ n` is generated by finitely many global
sections for `n` large. -/
@[buffalo "Oqhr-Gt66es-31946"]
theorem def_31946 [CompactSpace X] [QuasiSeparatedSpace X] (L : X.Modules)
    [IsInvertibleModule X L] :
    IsAmple X L ↔ Stacks.AmpleGlobalGeneration.IsEventuallyGloballyGenerated X L :=
  (Stacks.AmpleCharacterization.isAmple_iff_quasiSeparatedSpace_and_isEventuallyGloballyGenerated
    L).trans ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

end Buffalo.AG.Part07
