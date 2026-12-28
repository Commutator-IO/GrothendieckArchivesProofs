/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 1, pages 43–48: conjugate spaces and the Hilbert tensor product

Folder 1 of the Montpellier notes, pages 43–48 (edition transcription
`transcripts/1/batch-03.fr.tex`). The scalars `𝕜` are the real or the complex numbers. The
notes say of this whole section that it is classical.

* Page 43: the conjugate `Ē` of a vector space `E` has the same addition and the scalar
  multiplication `(λ, x) ↦ λ̄ x`. Here `Conj E`, with the identity `toConj : E → Conj E`.
* Page 44, (2): `Ē ⊗ F̄` is canonically the conjugate of `E ⊗ F`.
* Page 45, (3): the conjugate of a (pre-)Hilbert space is one, for `(x̄, ȳ) = (y, x)`.
* Page 47, (5): the scalar product `(x₁ ⊗ y₁, x₂ ⊗ y₂) = (x₁, x₂) (y₁, y₂)` on `E ⊗ F`, which is
  in Mathlib, and the Hilbert tensor product `E ⊗⁽²⁾ F`, the completion of `E ⊗ F`.
* Page 48, Prop. 1: if `(eᵢ)` and `(fⱼ)` are orthonormal bases of the Hilbert spaces `E` and `F`,
  then `(eᵢ ⊗ fⱼ)` is an orthonormal basis of `E ⊗⁽²⁾ F`; (7): `‖x ⊗ y‖ = ‖x‖ ‖y‖`; and (8): the
  conjugate of `E ⊗⁽²⁾ F` is canonically `Ē ⊗⁽²⁾ F̄`.

## Main results

* `hilbertBasisTensor`, `hilbertBasisTensor_apply`: Prop. 1, for index sets of any cardinality.
* `conjTensorEquiv`, `conjTensorEquiv_tmul`: (2), as an isometry of pre-Hilbert spaces.
* `conjHilbertTensorEquiv`, `conjHilbertTensorEquiv_coe_tmul`, `conjHilbertTensorEquiv_unique`:
  (8), its value on `x ⊗ y`, which determines it.
* `inner_coe_tmul`, `norm_coe_tmul`: (5) and (7) in the completion.

Mathlib has the scalar product on `E ⊗ F`, `Orthonormal.tmul`, and orthonormal bases of `E ⊗ F`
for finite index sets; the completion, infinite bases and conjugate spaces are done here.
Except in Prop. 1, whose bases are those of Hilbert spaces, `E` and `F` need not be complete.

Mathlib's scalar product is antilinear in the first variable, that of the notes in the second:
`inner 𝕜 x y` is `(y, x)`. The formulas (3), (5) and (8) are the same for both conventions.
-/

@[expose] public section

noncomputable section

namespace Grothendieck.Folder1HilbertTensor

open UniformSpace TensorProduct ComplexConjugate

variable (𝕜 : Type*) [RCLike 𝕜]

/-! ### The conjugate space, pages 43 and 45 -/

/-- Page 43: the conjugate space of `E`, that is `E` with the scalar multiplication
`(c, x) ↦ conj c • x`. -/
@[nolint unusedArguments]
def Conj (_𝕜 : Type*) (E : Type*) : Type _ := E

variable {E F : Type*}

/-- The identity map `x ↦ x̄` of `E` onto its conjugate. -/
def toConj : E ≃ Conj 𝕜 E := Equiv.refl E

instance [AddCommGroup E] : AddCommGroup (Conj 𝕜 E) := inferInstanceAs (AddCommGroup E)

instance [NormedAddCommGroup E] : NormedAddCommGroup (Conj 𝕜 E) :=
  inferInstanceAs (NormedAddCommGroup E)

instance [AddCommGroup E] [Module 𝕜 E] : Module 𝕜 (Conj 𝕜 E) :=
  Module.compHom E (starRingEnd 𝕜)

omit [RCLike 𝕜] in
@[simp] lemma toConj_add [AddCommGroup E] (x y : E) :
    toConj 𝕜 (x + y) = toConj 𝕜 x + toConj 𝕜 y := rfl

omit [RCLike 𝕜] in
@[simp] lemma toConj_zero [AddCommGroup E] : toConj 𝕜 (0 : E) = 0 := rfl

lemma smul_toConj [AddCommGroup E] [Module 𝕜 E] (c : 𝕜) (x : E) :
    c • toConj 𝕜 x = toConj 𝕜 (conj c • x) := rfl

/-- Page 43: `x ↦ x̄` is antilinear. -/
@[montpellier "1, 43"]
theorem toConj_smul [AddCommGroup E] [Module 𝕜 E] (c : 𝕜) (x : E) :
    toConj 𝕜 (c • x) = conj c • toConj 𝕜 x := by
  rw [smul_toConj, RCLike.conj_conj]

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Page 45, (3): the conjugate of a pre-Hilbert space, with `(x̄, ȳ) = (y, x)`. -/
instance : InnerProductSpace 𝕜 (Conj 𝕜 E) where
  inner x y := inner 𝕜 ((toConj 𝕜).symm y) ((toConj 𝕜).symm x)
  norm_smul_le c x := by
    obtain ⟨x, rfl⟩ := (toConj 𝕜).surjective x
    rw [smul_toConj]
    change ‖conj c • x‖ ≤ ‖c‖ * ‖x‖
    rw [norm_smul, RCLike.norm_conj]
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := 𝕜) ((toConj 𝕜).symm x)
  conj_inner_symm x y := inner_conj_symm ((toConj 𝕜).symm y) ((toConj 𝕜).symm x)
  add_left x y z := inner_add_right ((toConj 𝕜).symm z) ((toConj 𝕜).symm x) ((toConj 𝕜).symm y)
  smul_left x y c := inner_smul_right ((toConj 𝕜).symm y) ((toConj 𝕜).symm x) (conj c)

/-- Page 45, (3): `(x̄, ȳ) = (y, x)`. -/
@[montpellier "1, 45"]
theorem inner_toConj (x y : E) : inner 𝕜 (toConj 𝕜 x) (toConj 𝕜 y) = inner 𝕜 y x := rfl

omit [RCLike 𝕜] [InnerProductSpace 𝕜 E] in
/-- Page 45: `‖x̄‖ = ‖x‖`. -/
@[simp] lemma norm_toConj (x : E) : ‖toConj 𝕜 x‖ = ‖x‖ := rfl

/-- Page 45: the conjugate of a Hilbert space is a Hilbert space. -/
instance [CompleteSpace E] : CompleteSpace (Conj 𝕜 E) := inferInstanceAs (CompleteSpace E)

omit [RCLike 𝕜] [InnerProductSpace 𝕜 E] in
lemma continuous_toConj : Continuous (toConj 𝕜 : E → Conj 𝕜 E) := continuous_id

omit [RCLike 𝕜] [InnerProductSpace 𝕜 E] in
lemma continuous_toConj_symm : Continuous ((toConj 𝕜).symm : Conj 𝕜 E → E) := continuous_id

/-! ### The conjugate of a tensor product, page 44 -/

variable (E F)

/-- Page 44: the linear map `x̄ ⊗ ȳ ↦ (x ⊗ y)‾`. -/
def conjTensor : Conj 𝕜 E ⊗[𝕜] Conj 𝕜 F →ₗ[𝕜] Conj 𝕜 (E ⊗[𝕜] F) :=
  TensorProduct.lift <| LinearMap.mk₂ 𝕜
    (fun x y ↦ toConj 𝕜 ((toConj 𝕜).symm x ⊗ₜ[𝕜] (toConj 𝕜).symm y))
    (fun _ _ _ ↦ congrArg (toConj 𝕜) (TensorProduct.add_tmul _ _ _))
    (fun c _ _ ↦ congrArg (toConj 𝕜) (TensorProduct.smul_tmul' (conj c) _ _).symm)
    (fun _ _ _ ↦ congrArg (toConj 𝕜) (TensorProduct.tmul_add _ _ _))
    (fun c _ _ ↦ congrArg (toConj 𝕜) (TensorProduct.tmul_smul (conj c) _ _))

variable {E F}

lemma conjTensor_tmul (x : E) (y : F) :
    conjTensor 𝕜 E F (toConj 𝕜 x ⊗ₜ toConj 𝕜 y) = toConj 𝕜 (x ⊗ₜ y) := rfl

lemma inner_conjTensor (u v : Conj 𝕜 E ⊗[𝕜] Conj 𝕜 F) :
    inner 𝕜 (conjTensor 𝕜 E F u) (conjTensor 𝕜 E F v) = inner 𝕜 u v := by
  induction u with
  | add u₁ u₂ h₁ h₂ => rw [map_add, inner_add_left, inner_add_left, h₁, h₂]
  | tmul x y =>
    induction v with
    | add v₁ v₂ h₁ h₂ => rw [map_add, inner_add_right, inner_add_right, h₁, h₂]
    | tmul x' y' =>
      obtain ⟨x, rfl⟩ := (toConj 𝕜).surjective x
      obtain ⟨y, rfl⟩ := (toConj 𝕜).surjective y
      obtain ⟨x', rfl⟩ := (toConj 𝕜).surjective x'
      obtain ⟨y', rfl⟩ := (toConj 𝕜).surjective y'
      simp only [conjTensor_tmul, inner_toConj, inner_tmul]

lemma conjTensor_surjective : Function.Surjective (conjTensor 𝕜 E F) := by
  intro w
  obtain ⟨w, rfl⟩ := (toConj 𝕜).surjective w
  induction w with
  | tmul x y => exact ⟨toConj 𝕜 x ⊗ₜ toConj 𝕜 y, rfl⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨u₁, h₁⟩ := h₁
    obtain ⟨u₂, h₂⟩ := h₂
    exact ⟨u₁ + u₂, by rw [map_add, h₁, h₂, toConj_add]⟩

variable (E F) in
/-- Page 44, (2), and page 48: the canonical isomorphism of `Ē ⊗ F̄` onto the conjugate of
`E ⊗ F`, which preserves the scalar products. -/
def conjTensorEquiv : Conj 𝕜 E ⊗[𝕜] Conj 𝕜 F ≃ₗᵢ[𝕜] Conj 𝕜 (E ⊗[𝕜] F) :=
  LinearIsometryEquiv.ofSurjective
    ((conjTensor 𝕜 E F).isometryOfInner (inner_conjTensor 𝕜)) (conjTensor_surjective 𝕜)

/-- Page 44, (2): the isomorphism sends `x̄ ⊗ ȳ` to the conjugate of `x ⊗ y`. -/
@[montpellier "1, 44"]
theorem conjTensorEquiv_tmul (x : E) (y : F) :
    conjTensorEquiv 𝕜 E F (toConj 𝕜 x ⊗ₜ toConj 𝕜 y) = toConj 𝕜 (x ⊗ₜ y) := rfl

/-! ### The Hilbert tensor product, pages 47 and 48 -/

variable (E F) in
/-- Page 47: the Hilbert tensor product `E ⊗⁽²⁾ F`, the completion of `E ⊗ F`. -/
abbrev HilbertTensor : Type _ := Completion (E ⊗[𝕜] F)

/-- Page 47, (5): the scalar product of `E ⊗⁽²⁾ F` on the elements `x ⊗ y`. -/
@[montpellier "1, 47"]
theorem inner_coe_tmul (x₁ x₂ : E) (y₁ y₂ : F) :
    inner 𝕜 ((x₁ ⊗ₜ[𝕜] y₁ : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) ((x₂ ⊗ₜ[𝕜] y₂ : E ⊗[𝕜] F)) =
      inner 𝕜 x₁ x₂ * inner 𝕜 y₁ y₂ := by
  rw [Completion.inner_coe, inner_tmul]

/-- Page 48, (7): `‖x ⊗ y‖ = ‖x‖ ‖y‖`. -/
@[montpellier "1, 48"]
theorem norm_coe_tmul (x : E) (y : F) :
    ‖((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F)‖ = ‖x‖ * ‖y‖ := by
  rw [Completion.norm_coe, norm_tmul]

section Basis

variable {𝕜} {ι κ : Type*} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)

/-- The family `(eᵢ ⊗ fⱼ)` in the Hilbert tensor product. -/
def tensorFamily (p : ι × κ) : HilbertTensor 𝕜 E F := (b p.1 ⊗ₜ[𝕜] c p.2 : E ⊗[𝕜] F)

lemma orthonormal_tensorFamily : Orthonormal 𝕜 (tensorFamily b c) :=
  (b.orthonormal.tmul c.orthonormal).comp_linearIsometry Completion.toComplₗᵢ

/-- Page 48: every `x ⊗ y` is in the closed span of the `eᵢ ⊗ fⱼ`. -/
lemma coe_tmul_mem (x : E) (y : F) :
    ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) ∈
      (Submodule.span 𝕜 (Set.range (tensorFamily b c))).topologicalClosure := by
  set S := (Submodule.span 𝕜 (Set.range (tensorFamily b c))).topologicalClosure with hS
  have hcl : IsClosed (S : Set (HilbertTensor 𝕜 E F)) := Submodule.isClosed_topologicalClosure _
  -- The vectors `eᵢ ⊗ y`, for `eᵢ` fixed.
  have h₁ (i : ι) (y : F) : ((b i ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) ∈ S := by
    let L : F →L[𝕜] HilbertTensor 𝕜 E F := Completion.toComplL ∘L mkL 𝕜 E F (b i)
    have hle : (Submodule.span 𝕜 (Set.range c)).topologicalClosure ≤ S.comap L.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        (hcl.preimage L.continuous)
      rintro _ ⟨j, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    exact hle (c.dense_span ▸ Submodule.mem_top)
  let L : E →L[𝕜] HilbertTensor 𝕜 E F := Completion.toComplL ∘L (mkL 𝕜 E F).flip y
  have hle : (Submodule.span 𝕜 (Set.range b)).topologicalClosure ≤ S.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (hcl.preimage L.continuous)
    rintro _ ⟨i, rfl⟩
    exact h₁ i y
  exact hle (b.dense_span ▸ Submodule.mem_top)

lemma top_le_closure_span_tensorFamily :
    ⊤ ≤ (Submodule.span 𝕜 (Set.range (tensorFamily b c))).topologicalClosure := by
  suffices h : ∀ z, z ∈ (Submodule.span 𝕜 (Set.range (tensorFamily b c))).topologicalClosure from
    fun z _ ↦ h z
  intro z
  induction z using Completion.induction_on with
  | hp => exact (Submodule.span 𝕜 (Set.range (tensorFamily b c))).isClosed_topologicalClosure
  | ih u =>
    induction u with
    | tmul x y => exact coe_tmul_mem b c x y
    | add u v hu hv =>
      rw [Completion.coe_add]
      exact Submodule.add_mem _ hu hv

/-- Page 48, Prop. 1: the orthonormal basis `(eᵢ ⊗ fⱼ)` of `E ⊗⁽²⁾ F` attached to orthonormal
bases `(eᵢ)` of `E` and `(fⱼ)` of `F`, with no condition on the index sets. -/
def hilbertBasisTensor : HilbertBasis (ι × κ) 𝕜 (HilbertTensor 𝕜 E F) :=
  HilbertBasis.mk (orthonormal_tensorFamily b c) (top_le_closure_span_tensorFamily b c)

/-- Page 48, Prop. 1: the vectors of the basis `hilbertBasisTensor` are the `eᵢ ⊗ fⱼ`. -/
@[montpellier "1, 48"]
theorem hilbertBasisTensor_apply (i : ι) (j : κ) :
    hilbertBasisTensor b c (i, j) = ((b i ⊗ₜ[𝕜] c j : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) := by
  rw [hilbertBasisTensor, HilbertBasis.coe_mk]
  rfl

end Basis

/-! ### The conjugate of the Hilbert tensor product, page 48 -/

section Completion

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The map `z ↦ z̄` from the completion of the conjugate of `V` to the conjugate of the
completion of `V`. -/
def conjCompletionFun (z : Completion (Conj 𝕜 V)) : Conj 𝕜 (Completion V) :=
  toConj 𝕜 (Completion.map (toConj 𝕜).symm z)

variable {V}

omit [RCLike 𝕜] [InnerProductSpace 𝕜 V] in
lemma conjCompletionFun_coe (v : V) :
    conjCompletionFun 𝕜 V (toConj 𝕜 v : Conj 𝕜 V) = toConj 𝕜 (v : Completion V) :=
  congrArg (toConj 𝕜) (Completion.map_coe (uniformContinuous_id (α := V)) v)

omit [RCLike 𝕜] [InnerProductSpace 𝕜 V] in
lemma continuous_conjCompletionFun : Continuous (conjCompletionFun 𝕜 V) :=
  (continuous_toConj 𝕜).comp Completion.continuous_map

variable (V) in
/-- The completion of the conjugate of `V` is the conjugate of the completion of `V`. -/
def conjCompletionEquiv : Completion (Conj 𝕜 V) ≃ₗᵢ[𝕜] Conj 𝕜 (Completion V) where
  toFun := conjCompletionFun 𝕜 V
  invFun z := Completion.map (toConj 𝕜) ((toConj 𝕜).symm z)
  left_inv z := by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp
        ((continuous_toConj_symm 𝕜).comp (continuous_conjCompletionFun 𝕜))) continuous_id
    | ih v =>
      obtain ⟨v, rfl⟩ := (toConj 𝕜).surjective v
      change Completion.map (toConj 𝕜) ((toConj 𝕜).symm (conjCompletionFun 𝕜 V _)) = _
      rw [conjCompletionFun_coe, Equiv.symm_apply_apply]
      exact Completion.map_coe (uniformContinuous_id (α := V)) v
  right_inv z := by
    obtain ⟨z, rfl⟩ := (toConj 𝕜).surjective z
    change conjCompletionFun 𝕜 V (Completion.map (toConj 𝕜) z) = _
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq ((continuous_conjCompletionFun 𝕜).comp Completion.continuous_map)
        (continuous_toConj 𝕜)
    | ih v =>
      have h : Completion.map (toConj 𝕜) (v : Completion V) = (toConj 𝕜 v : Conj 𝕜 V) :=
        Completion.map_coe (uniformContinuous_id (α := V)) v
      rw [h, conjCompletionFun_coe]
  map_add' z w := by
    induction z, w using Completion.induction_on₂ with
    | hp =>
      have h := continuous_conjCompletionFun 𝕜 (V := V)
      exact isClosed_eq (h.comp (continuous_fst.add continuous_snd))
        ((h.comp continuous_fst).add (h.comp continuous_snd))
    | ih v w =>
      obtain ⟨v, rfl⟩ := (toConj 𝕜).surjective v
      obtain ⟨w, rfl⟩ := (toConj 𝕜).surjective w
      rw [← Completion.coe_add, ← toConj_add, conjCompletionFun_coe, conjCompletionFun_coe,
        conjCompletionFun_coe, Completion.coe_add, toConj_add]
  map_smul' c z := by
    induction z using Completion.induction_on with
    | hp =>
      have h := continuous_conjCompletionFun 𝕜 (V := V)
      exact isClosed_eq (h.comp (continuous_const_smul c)) (h.const_smul c)
    | ih v =>
      obtain ⟨v, rfl⟩ := (toConj 𝕜).surjective v
      rw [← Completion.coe_smul, smul_toConj, conjCompletionFun_coe, conjCompletionFun_coe,
        Completion.coe_smul, RingHom.id_apply, smul_toConj]
  norm_map' (z : Completion (Conj 𝕜 V)) := by
    change ‖conjCompletionFun 𝕜 V z‖ = ‖z‖
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_conjCompletionFun 𝕜).norm continuous_norm
    | ih v =>
      obtain ⟨v, rfl⟩ := (toConj 𝕜).surjective v
      rw [conjCompletionFun_coe, norm_toConj, Completion.norm_coe, Completion.norm_coe,
        norm_toConj]

lemma conjCompletionEquiv_coe (v : V) :
    conjCompletionEquiv 𝕜 V (toConj 𝕜 v : Conj 𝕜 V) = toConj 𝕜 (v : Completion V) :=
  conjCompletionFun_coe 𝕜 v

end Completion

section CompletionMap

variable {𝕜} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

/-- The isometry of completions extending an isometry `e` of pre-Hilbert spaces. -/
def completionCongr (e : V ≃ₗᵢ[𝕜] W) : Completion V ≃ₗᵢ[𝕜] Completion W where
  toFun := Completion.map e
  invFun := Completion.map e.symm
  left_inv z := by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih v =>
      rw [Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.symm.isometry.uniformContinuous, e.symm_apply_apply]
  right_inv z := by
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih v =>
      rw [Completion.map_coe e.symm.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous, e.apply_symm_apply]
  map_add' z w := by
    induction z, w using Completion.induction_on₂ with
    | hp =>
      have h : Continuous (Completion.map e) := Completion.continuous_map
      exact isClosed_eq (h.comp (continuous_fst.add continuous_snd))
        ((h.comp continuous_fst).add (h.comp continuous_snd))
    | ih v w =>
      rw [← Completion.coe_add, Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous, map_add, Completion.coe_add]
  map_smul' c z := by
    induction z using Completion.induction_on with
    | hp =>
      have h : Continuous (Completion.map e) := Completion.continuous_map
      exact isClosed_eq (h.comp (continuous_const_smul c)) (h.const_smul c)
    | ih v =>
      rw [← Completion.coe_smul, Completion.map_coe e.isometry.uniformContinuous,
        Completion.map_coe e.isometry.uniformContinuous, map_smul, Completion.coe_smul,
        RingHom.id_apply]
  norm_map' (z : Completion V) := by
    change ‖Completion.map e z‖ = ‖z‖
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq Completion.continuous_map.norm continuous_norm
    | ih v =>
      rw [Completion.map_coe e.isometry.uniformContinuous, Completion.norm_coe,
        Completion.norm_coe, e.norm_map]

lemma completionCongr_coe (e : V ≃ₗᵢ[𝕜] W) (v : V) :
    completionCongr e (v : Completion V) = (e v : Completion W) :=
  Completion.map_coe e.isometry.uniformContinuous v

end CompletionMap

variable (E F) in
/-- Page 48, (8): the canonical isomorphism of Hilbert spaces of `Ē ⊗⁽²⁾ F̄` onto the conjugate of
`E ⊗⁽²⁾ F`. -/
def conjHilbertTensorEquiv :
    HilbertTensor 𝕜 (Conj 𝕜 E) (Conj 𝕜 F) ≃ₗᵢ[𝕜] Conj 𝕜 (HilbertTensor 𝕜 E F) :=
  (completionCongr (conjTensorEquiv 𝕜 E F)).trans (conjCompletionEquiv 𝕜 (E ⊗[𝕜] F))

/-- Page 48, (8): the isomorphism sends `x̄ ⊗ ȳ` to the conjugate of `x ⊗ y`. -/
@[montpellier "1, 48"]
theorem conjHilbertTensorEquiv_coe_tmul (x : E) (y : F) :
    conjHilbertTensorEquiv 𝕜 E F
        ((toConj 𝕜 x ⊗ₜ[𝕜] toConj 𝕜 y : Conj 𝕜 E ⊗[𝕜] Conj 𝕜 F)) =
      toConj 𝕜 ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F) := by
  rw [conjHilbertTensorEquiv, LinearIsometryEquiv.trans_apply, completionCongr_coe,
    conjTensorEquiv_tmul, conjCompletionEquiv_coe]

/-- Page 48, (8): the isomorphism is the only continuous linear map with these values. -/
theorem conjHilbertTensorEquiv_unique
    (T : HilbertTensor 𝕜 (Conj 𝕜 E) (Conj 𝕜 F) →L[𝕜] Conj 𝕜 (HilbertTensor 𝕜 E F))
    (hT : ∀ (x : E) (y : F), T ((toConj 𝕜 x ⊗ₜ[𝕜] toConj 𝕜 y : Conj 𝕜 E ⊗[𝕜] Conj 𝕜 F)) =
      toConj 𝕜 ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : HilbertTensor 𝕜 E F))
    (z : HilbertTensor 𝕜 (Conj 𝕜 E) (Conj 𝕜 F)) :
    T z = conjHilbertTensorEquiv 𝕜 E F z := by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq T.continuous (conjHilbertTensorEquiv 𝕜 E F).continuous
  | ih u =>
    induction u with
    | tmul x y => exact (hT _ _).trans (conjHilbertTensorEquiv_coe_tmul 𝕜 _ _).symm
    | add u v hu hv => rw [Completion.coe_add, map_add, map_add, hu, hv]

end Grothendieck.Folder1HilbertTensor
