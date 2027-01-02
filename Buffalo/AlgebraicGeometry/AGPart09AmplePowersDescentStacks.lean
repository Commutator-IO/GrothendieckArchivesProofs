/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07VeryAmplePowersStacks
public import Buffalo.AlgebraicGeometry.AGPart09PairDescentStacks
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent and the powers of an ample module

Let `g : S' ⟶ S` be faithfully flat and quasi-compact with `S'` quasi-compact, `X'` a scheme of
finite type over `S'` and `L'` an invertible module on `X'`, ample relative to `S'`, with a descent
datum on `(X', L')`. Some power of `L'` is very ample and carries a descent datum too, so that the
descent of the pairs with an ample module is reduced to the case of a very ample module.

## Main results

* `Buffalo.AG.Part09.exists_isCocycle_of_descended`: the inverse image of a module on `X` has a
  descent datum.
* `Buffalo.AG.Part09.rem_18420`: the very ample power and its descent datum.

## Implementation notes

The descent datum on `L'^{⊗ n}` is obtained here from the module `L` on `X` of which `L'` is the
inverse image, as the canonical datum on the inverse image of `L^{⊗ n}`; the compatibility of the
tensor powers with composites of inverse images is not used.

## References

* Buffalo lectures, algebraic geometry (1973)
* SGA 1, VIII, 7.8
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat (pullHom)
open Stacks.Ample (IsInvertibleModule tensorPowModule)
open Stacks.Tag01VMVeryAmple (IsRelativelyVeryAmple)
open Buffalo.AG.Part08

universe u

namespace Buffalo.AG.Part09

section Generic

open Bicategory Pseudofunctor

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
  {X X' R : C} {p : X' ⟶ X} {r₁ r₂ : R ⟶ X'} {N' : F.obj (.mk (op X'))}

/-- An object isomorphic to an object with a descent datum has an isomorphism between its inverse
images with the cocycle condition, compatible with that of the descent datum. -/
theorem exists_cocycle_of_iso (w : r₁ ≫ p = r₂ ≫ p)
    (D : F.DescentData (fun _ : PUnit.{1} => p)) (ν : D.obj ⟨⟩ ≅ N') :
    ∃ κ : (F.map r₁.op.toLoc).toFunctor.obj N' ≅ (F.map r₂.op.toLoc).toFunctor.obj N',
      (∀ {T : C} (a₁₂ a₂₃ a₁₃ : T ⟶ R) (t₁ t₂ t₃ : T ⟶ X')
        (h₁₂₁ : a₁₂ ≫ r₁ = t₁) (h₁₂₂ : a₁₂ ≫ r₂ = t₂) (h₂₃₁ : a₂₃ ≫ r₁ = t₂)
        (h₂₃₂ : a₂₃ ≫ r₂ = t₃) (h₁₃₁ : a₁₃ ≫ r₁ = t₁) (h₁₃₂ : a₁₃ ≫ r₂ = t₃),
        pullHom κ.hom a₁₂ t₁ t₂ h₁₂₁ h₁₂₂ ≫ pullHom κ.hom a₂₃ t₂ t₃ h₂₃₁ h₂₃₂ =
          pullHom κ.hom a₁₃ t₁ t₃ h₁₃₁ h₁₃₂) ∧
      (F.map r₁.op.toLoc).toFunctor.map ν.hom ≫ κ.hom =
        D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (r₁ ≫ p) r₁ r₂ rfl w.symm ≫
          (F.map r₂.op.toLoc).toFunctor.map ν.hom := by
  let c := D.iso (i₁ := ⟨⟩) (i₂ := ⟨⟩) (r₁ ≫ p) r₁ r₂ rfl w.symm
  let κ := (F.map r₁.op.toLoc).toFunctor.mapIso ν.symm ≪≫ c ≪≫
    (F.map r₂.op.toLoc).toFunctor.mapIso ν
  have hκ : (F.map r₁.op.toLoc).toFunctor.map ν.hom ≫ κ.hom =
      D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (r₁ ≫ p) r₁ r₂ rfl w.symm ≫
        (F.map r₂.op.toLoc).toFunctor.map ν.hom := by
    simp only [κ, c, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, DescentData.iso_hom]
    rw [← Category.assoc, ← Functor.map_comp, ν.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  refine ⟨κ, ?_, hκ⟩
  intro T a₁₂ a₂₃ a₁₃ t₁ t₂ t₃ h₁ h₂ h₃ h₄ h₅ h₆
  have q₂ : t₂ ≫ p = t₁ ≫ p := by rw [← h₁, ← h₂, Category.assoc, Category.assoc, w]
  have q₃ : t₃ ≫ p = t₁ ≫ p := by rw [← h₅, ← h₆, Category.assoc, Category.assoc, w]
  have key : ∀ (a : T ⟶ R) (s₁ s₂ : T ⟶ X') (k₁ : a ≫ r₁ = s₁) (k₂ : a ≫ r₂ = s₂)
      (m₁ : s₁ ≫ p = t₁ ≫ p) (m₂ : s₂ ≫ p = t₁ ≫ p),
      (F.map s₁.op.toLoc).toFunctor.map ν.hom ≫ pullHom κ.hom a s₁ s₂ k₁ k₂ =
        D.hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) (t₁ ≫ p) s₁ s₂ m₁ m₂ ≫
          (F.map s₂.op.toLoc).toFunctor.map ν.hom := by
    intro a s₁ s₂ k₁ k₂ m₁ m₂
    refine (pullHom_comm _ κ.hom ν.hom ν.hom hκ a s₁ s₂ k₁ k₂).trans ?_
    refine congrArg (· ≫ _) ?_
    exact D.pullHom_hom a (r₁ ≫ p) (t₁ ≫ p) (by rw [← Category.assoc, k₁, m₁]) (i₁ := ⟨⟩)
      (i₂ := ⟨⟩) r₁ r₂ rfl w.symm s₁ s₂ k₁ k₂
  rw [← cancel_epi ((F.map t₁.op.toLoc).toFunctor.map ν.hom), ← Category.assoc,
    key a₁₂ t₁ t₂ h₁ h₂ rfl q₂, key a₁₃ t₁ t₃ h₅ h₆ rfl q₃, Category.assoc,
    key a₂₃ t₂ t₃ h₃ h₄ q₂ q₃, ← Category.assoc, D.hom_comp]

end Generic

/-- The inverse image of a module on `X` has a compatible descent datum. -/
theorem exists_isCocycle_of_descended {X X' R : Scheme.{u}} {p : X' ⟶ X} {r₁ r₂ : R ⟶ X'}
    (w : r₁ ≫ p = r₂ ≫ p) {N : X.Modules} {N' : X'.Modules}
    (ν : (Scheme.Modules.pullback p).obj N ≅ N') :
    ∃ κ : (Scheme.Modules.pullback r₁).obj N' ≅ (Scheme.Modules.pullback r₂).obj N',
      IsCocycle κ ∧ IsCompatible w κ ν :=
  exists_cocycle_of_iso (F := modulePullbackPseudofunctor) w
    ((modulePullbackPseudofunctor.toDescentData (fun _ : PUnit.{1} => p)).obj N) ν

/-- The powers of a module coming from `X` come from `X`, with a compatible descent datum. -/
theorem exists_isCocycle_tensorPow {X X' R : Scheme.{u}} {p : X' ⟶ X} {r₁ r₂ : R ⟶ X'}
    (w : r₁ ≫ p = r₂ ≫ p) (L : X.Modules) [IsInvertibleModule X L] (L' : X'.Modules)
    [IsInvertibleModule X' L'] (e : (Scheme.Modules.pullback p).obj L ≅ L') (n : ℕ) :
    ∃ (κ : (Scheme.Modules.pullback r₁).obj (tensorPowModule X' L' (n : ℤ)) ≅
        (Scheme.Modules.pullback r₂).obj (tensorPowModule X' L' (n : ℤ)))
      (eₙ : (Scheme.Modules.pullback p).obj (tensorPowModule X L (n : ℤ)) ≅
        tensorPowModule X' L' (n : ℤ)), IsCocycle κ ∧ IsCompatible w κ eₙ := by
  let a : (Scheme.Modules.pullback p).obj L ≅ Stacks.AmpleLocallyClosed.pullbackModule p L :=
    (Stacks.ProjectiveBundleQuotients.pullbackIso p).app L
  let b : (Scheme.Modules.pullback p).obj (tensorPowModule X L (n : ℤ)) ≅
      Stacks.AmpleLocallyClosed.pullbackModule p (tensorPowModule X L (n : ℤ)) :=
    (Stacks.ProjectiveBundleQuotients.pullbackIso p).app _
  let eₙ : (Scheme.Modules.pullback p).obj (tensorPowModule X L (n : ℤ)) ≅
      tensorPowModule X' L' (n : ℤ) :=
    b ≪≫ Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso p L n ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso _ _ _ (a.symm ≪≫ e) n
  obtain ⟨κ, hκ⟩ := exists_isCocycle_of_descended w eₙ
  exact ⟨κ, eₙ, hκ⟩

/-- Very ampleness descends, for a module isomorphic to an inverse image. -/
theorem isRelativelyVeryAmple_of_iso_pullback {X X' S S' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} [Flat g] [Surjective g] [QuasiCompact g] [QuasiCompact f]
    (sq : IsPullback p f' f g) (N : X.Modules) [IsInvertibleModule X N] (N' : X'.Modules)
    [IsInvertibleModule X' N'] (e : (Scheme.Modules.pullback p).obj N ≅ N')
    (h : IsRelativelyVeryAmple f' N') : IsRelativelyVeryAmple f N := by
  have : IsInvertibleModule X' ((Scheme.Modules.pullback p).obj N) :=
    Stacks.SheafOfModules.Invertible.isInvertible_of_iso _ _ e.symm
  obtain ⟨E, hE, i, hi, hf, ⟨e'⟩⟩ := h
  exact ((prop_15139 sq N).2).mpr ⟨E, hE, i, hi, hf, ⟨e ≪≫ e'⟩⟩

variable {S S' : Scheme.{u}} {g : S' ⟶ S} [Flat g] [Surjective g] [QuasiCompact g]

/-- vuys5SNs2eQ-18420 (5:07:00) [rem] Let `g : S' ⟶ S` be faithfully flat and quasi-compact, `S'`
quasi-compact, `X'` of finite type over `S'` with a descent datum and `L'` an invertible module on
`X'`, ample relative to `S'`, with a compatible descent datum. Then some power `L'^{⊗ n}`, `n ≥ 1`,
is very ample relative to `S'` and carries a compatible descent datum `Φₙ`. Moreover `X'` and `L'`
come from `X` and `L` over `S`, and `(L'^{⊗ n}, Φₙ)` comes from `L^{⊗ n}`, which is very ample. -/
@[buffalo "vuys5SNs2eQ-18420"]
theorem rem_18420 [CompactSpace S'] (D : DescentDatum g) [LocallyOfFiniteType D.over.hom]
    (L' : D.over.left.Modules) [IsInvertibleModule D.over.left L']
    (hL' : Stacks.RelativeAmple.IsRelativelyAmple D.over.hom L') (Φ : ModuleDatum D L') :
    ∃ (n : ℕ) (Φₙ : ModuleDatum D (tensorPowModule D.over.left L' (n : ℤ))), 1 ≤ n ∧
      IsRelativelyVeryAmple D.over.hom (tensorPowModule D.over.left L' (n : ℤ)) ∧
      ∃ (Q : D.Descended) (L : Q.base.left.Modules) (_ : IsInvertibleModule Q.base.left L)
        (e : (Scheme.Modules.pullback Q.proj).obj L ≅ L')
        (eₙ : (Scheme.Modules.pullback Q.proj).obj (tensorPowModule Q.base.left L (n : ℤ)) ≅
          tensorPowModule D.over.left L' (n : ℤ)),
        IsCompatible Q.isPullback_legs.w Φ.iso e ∧ IsCompatible Q.isPullback_legs.w Φₙ.iso eₙ ∧
          IsRelativelyVeryAmple Q.base.hom (tensorPowModule Q.base.left L (n : ℤ)) := by
  have hqc : QuasiCompact D.over.hom := hL'.1
  obtain ⟨n, hn, hv⟩ := (Buffalo.AG.Part07.prop_26648 D.over.hom L').1.mp hL'
  obtain ⟨Q, L, hL, hpL, e, h, he⟩ := exists_descended_pair_of_isRelativelyAmple D L' hL' Φ
  have : QuasiCompact Q.base.hom := h.1
  obtain ⟨κ, eₙ, hκ, hκe⟩ := exists_isCocycle_tensorPow Q.isPullback_legs.w L L' e n
  exact ⟨n, ⟨κ, hκ⟩, hn, hv, Q, L, hL, e, eₙ, he, hκe,
    isRelativelyVeryAmple_of_iso_pullback Q.isPullback.flip _ _ eₙ hv⟩

end Buffalo.AG.Part09
