/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 84, pages 141 to 169: `F₁₁` as a morphism of extensions, for general `χ`, `γ`

Folder 84 of the Montpellier archive (« [Formes quadratiques] »; transcription
`transcripts/84/batch-08.fr.tex` and `batch-09.fr.tex`). Pages 141 to 169 compare the two
products `E₁ ∨ E₂` (push-out along `π`, « cocart. ») and `E₁ ∧ E₂` (pull-back along `ϖ`,
« cart. ») of two `χ`-split extensions `0 → Lᵢ → Eᵢ → Mᵢ → 0`, by an endomorphism `F₁₁` of
`E₁ ⊗ E₂`. `Folder84Coordinates.lean` has the case `χ = 2`, `γ = 1`; this file takes general
`χ`, `γ`. It is standalone.

## Setting

`ChiSplit χ L E M` (page 169): `α : L → E`, `ψ : E → M` exact with `ψ` onto, `π : E → L`,
`ϖ : M → E` with `απ + ϖψ = χ`, `πα = χ`, `ψϖ = χ`. The base is affine: modules over a
commutative ring `R`, not Modules over a ringed space or topos. Where the page assumes the `αᵢ`
« univ. injectifs » (page 169, the subject read with doubt) we assume `UnivInj αᵢ`, injective
after every `⊗ N`; a split injection is one (`UnivInj.of_retraction`).

`Vee` is `E₁ ∨ E₂`, the amalgamated sum of `E₁ ⊗ E₂` and `L₁ ⊗ L₂` under
`Σ = (E₁ ⊗ L₂) ⊕ (L₁ ⊗ E₂)` (page 165), and `Wedge` is `E₁ ∧ E₂`, the fibre product of
`E₁ ⊗ E₂` and `M₁ ⊗ M₂` over `Π = (E₁ ⊗ M₂) × (M₁ ⊗ E₂)` (page 165). Page 141 writes the second
condition into `E₁ ⊗° E₂ ⊂ Π`; we write it into `Π`, as page 165 does.

## Main results

* `veeExact`, `inclV_injective`, `wedgeExact`, `piS_eq_zero`: the two rows are short exact
  (pages 167, 169), `L₁ ⊗ L₂ → E₁ ∨ E₂` injective and `E₁ ∧ E₂ → M₁ ⊗ M₂` onto needing the
  universal injectivity.
* `IsF11` is what page 141 says is known of `F₁₁`: 1°) `F₁₁ ∘ μ = (α₁ ⊗ α₂) ∘ π` and 2°)
  `ν ∘ F₁₁ = ϖ ∘ (ψ₁ ⊗ ψ₂)`. `extHomEquiv` (page 165): morphisms of extensions
  `E₁ ∨ E₂ → E₁ ∧ E₂` (identity on `L₁ ⊗ L₂` and on `M₁ ⊗ M₂`) are exactly such `F₁₁`, with the
  three boxes `F₂₂ = 0`, `F₂₁ = α₁ ⊗ α₂`, `F₁₂ = ψ₁ ⊗ ψ₂` (`IsExtHom.isF11`; the page writes
  the third `φ₁ ⊗ ψ₂`, its next diagram `ψ₁ ⊗ ψ₂`). `IsExtHom.bijective` (page 141, « donc est
  un iso »): every such morphism is an isomorphism.
* `known_compatible`, `IsF11.indeterminacy` (page 153): the two conditions are compatible and
  leave one indeterminate, a map `M₁ ⊗ M₂ → L₁ ⊗ L₂`.
* `ansatz a b₁ b₂ d = a·id + b₁ π′₁ ⊗ id + b₂ id ⊗ π′₂ + d π′₁ ⊗ π′₂` (pages 151 to 163).
  `ansatz_one`, `ansatz_one_iff` (pages 157, 163): 1°) holds for all pairs iff
  `b₁ = b₂ = 1 − dχ`, `a = −χ(1 − dχ)` (his boxes `β + δχ = 1`, `α = −χβ`, and those of
  page 163); `ansatz_two`, `ansatz_two_test` (page 151): 2°) forces `a = χ`, `b₁ = b₂ = −1`;
  `ansatz_isF11_iff`: it is an `F₁₁` for all pairs iff `a = χ`, `b₁ = b₂ = −1`, `dχ = 2`.
  The necessity is read off one test pair (`testExt`), as page 157 reads it off « `∀ u₁ ∈ L₁`,
  `x₂ ∈ E₂` ».
* `F11`, `isF11_F11`, `F11_bijective` (pages 141, 151, 155): the box of page 141,
  `F₁₁ = χ id − (π′₁ + π′₂) + γ π′₁ ⊗ π′₂` with `γχ = 2`, is an `F₁₁` and the morphism of
  extensions it defines is an isomorphism.
* `retraction161` (page 161): `π′ = π − (χ − 1)` is the identity on `L` iff `π|_L = χ`.

Not formalised: the `χ`-trivialisations of `E₁ ∨ E₂` and `E₁ ∧ E₂` themselves and the
compatibility of the isomorphism with them; non-affine bases.

Proving these statements says only that they hold as stated; whether they stand in the
literature is another question.
-/

@[expose] public section

open TensorProduct

namespace Grothendieck.Folder84Morphism

universe u v

/-! ### Page 169: `χ`-split extensions, universally injective maps -/

/-- An extension `0 → L → E → M → 0` with its `χ`-trivialisation `(π, ϖ)`, with the relations of
page 169: `απ + ϖψ = χ`, `πα = χ`, `ψϖ = χ`. That `α` is injective is not a field: the page
assumes more, « univ. injectif », see `UnivInj`. -/
structure ChiSplit {R : Type u} [CommRing R] (χ : R) (L E M : Type v) [AddCommGroup L] [Module R L]
    [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M] where
  /-- The inclusion `α : L → E`. -/
  α : L →ₗ[R] E
  /-- The projection `ψ : E → M`. -/
  ψ : E →ₗ[R] M
  /-- The `χ`-retraction `π : E → L`. -/
  π : E →ₗ[R] L
  /-- The `χ`-section `ϖ : M → E`. -/
  ϖ : M →ₗ[R] E
  exact : Function.Exact α ψ
  surj : Function.Surjective ψ
  rel : ∀ x, α (π x) + ϖ (ψ x) = χ • x
  π_α : ∀ t, π (α t) = χ • t
  ψ_ϖ : ∀ m, ψ (ϖ m) = χ • m

variable {R : Type u} [CommRing R] {χ : R}

/-- `α` is universally injective (page 169, « univ. injectifs »): it stays injective after
tensoring with any module (of the universe at hand). -/
def UnivInj {L E : Type v} [AddCommGroup L] [Module R L] [AddCommGroup E] [Module R E]
    (α : L →ₗ[R] E) : Prop :=
  ∀ (N : Type v) [AddCommGroup N] [Module R N], Function.Injective (α.rTensor N)

lemma UnivInj.lTensor {L E : Type v} [AddCommGroup L] [Module R L] [AddCommGroup E] [Module R E]
    {α : L →ₗ[R] E} (h : UnivInj α) (N : Type v) [AddCommGroup N] [Module R N] :
    Function.Injective (α.lTensor N) :=
  (LinearMap.lTensor_inj_iff_rTensor_inj N α).2 (h N)

/-- A split injection is universally injective. -/
lemma UnivInj.of_retraction {L E : Type v} [AddCommGroup L] [Module R L] [AddCommGroup E]
    [Module R E] {α : L →ₗ[R] E} (p : E →ₗ[R] L) (h : p ∘ₗ α = LinearMap.id) : UnivInj α := by
  intro N _ _
  refine Function.LeftInverse.injective (g := p.rTensor N) fun x => ?_
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h, LinearMap.rTensor_id,
    LinearMap.id_apply]

variable {L₁ E₁ M₁ L₂ E₂ M₂ : Type v}
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup E₁] [Module R E₁] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup L₂] [Module R L₂] [AddCommGroup E₂] [Module R E₂] [AddCommGroup M₂] [Module R M₂]

namespace ChiSplit

variable (X : ChiSplit χ L₁ E₁ M₁)

@[simp] lemma ψ_α (t : L₁) : X.ψ (X.α t) = 0 := X.exact.apply_apply_eq_zero t

/-- `π′ = απ : E → E`, « the » `π` of the boxes. -/
def π' : E₁ →ₗ[R] E₁ := X.α ∘ₗ X.π

@[simp] lemma π'_apply (x : E₁) : X.π' x = X.α (X.π x) := rfl

lemma π'_eq (x : E₁) : X.α (X.π x) = χ • x - X.ϖ (X.ψ x) := eq_sub_of_add_eq (X.rel x)

/-- `π ϖ = 0` when `α` is injective. -/
theorem π_ϖ (h : Function.Injective X.α) (m : M₁) : X.π (X.ϖ m) = 0 := by
  apply h
  rw [X.π'_eq, X.ψ_ϖ, map_smul, sub_self, map_zero]

end ChiSplit

variable (X₁ : ChiSplit χ L₁ E₁ M₁) (X₂ : ChiSplit χ L₂ E₂ M₂)

/-! ### Pages 141, 165, 167: the extensions `E₁ ∨ E₂` and `E₁ ∧ E₂` -/

/-- `Σ = (E₁ ⊗ L₂) ⊕ (L₁ ⊗ E₂) → E₁ ⊗ E₂` (page 165), with image `E₁ ⊗₀ E₂`; `μ` of page 141. -/
noncomputable def jS : (E₁ ⊗[R] L₂) × (L₁ ⊗[R] E₂) →ₗ[R] E₁ ⊗[R] E₂ :=
  LinearMap.coprod (X₂.α.lTensor E₁) (X₁.α.rTensor E₂)

/-- `Σ → L₁ ⊗ L₂`, `(π₁ ⊗ id, id ⊗ π₂)` (page 165); `π` of page 141. -/
noncomputable def piS : (E₁ ⊗[R] L₂) × (L₁ ⊗[R] E₂) →ₗ[R] L₁ ⊗[R] L₂ :=
  LinearMap.coprod (X₁.π.rTensor L₂) (X₂.π.lTensor L₁)

/-- The relations of the amalgamated sum. -/
noncomputable def relV : (E₁ ⊗[R] L₂) × (L₁ ⊗[R] E₂) →ₗ[R] (E₁ ⊗[R] E₂) × (L₁ ⊗[R] L₂) :=
  LinearMap.prod (jS X₁ X₂) (-piS X₁ X₂)

/-- `E₁ ∨ E₂` (pages 165 to 169): the amalgamated sum of `E₁ ⊗ E₂` and `L₁ ⊗ L₂` under `Σ`. -/
abbrev Vee := ((E₁ ⊗[R] E₂) × (L₁ ⊗[R] L₂)) ⧸ LinearMap.range (relV X₁ X₂)

/-- `E₁ ⊗ E₂ → E₁ ∨ E₂`. -/
noncomputable def starV : E₁ ⊗[R] E₂ →ₗ[R] Vee X₁ X₂ :=
  (LinearMap.range (relV X₁ X₂)).mkQ ∘ₗ LinearMap.inl R _ _

/-- `L₁ ⊗ L₂ → E₁ ∨ E₂`. -/
noncomputable def inclV : L₁ ⊗[R] L₂ →ₗ[R] Vee X₁ X₂ :=
  (LinearMap.range (relV X₁ X₂)).mkQ ∘ₗ LinearMap.inr R _ _

theorem starV_comp_jS : starV X₁ X₂ ∘ₗ jS X₁ X₂ = inclV X₁ X₂ ∘ₗ piS X₁ X₂ :=
  LinearMap.ext fun k => (Submodule.Quotient.eq _).2 ⟨k, by simp [relV]⟩

lemma starV_add_inclV (v : Vee X₁ X₂) : ∃ x t, v = starV X₁ X₂ x + inclV X₁ X₂ t := by
  obtain ⟨⟨x, t⟩, rfl⟩ := Submodule.mkQ_surjective _ v
  exact ⟨x, t, by simp only [starV, inclV, LinearMap.comp_apply, ← map_add]; simp⟩

/-- Descent to the amalgamated sum. -/
noncomputable def descV {N : Type*} [AddCommGroup N] [Module R N] (g : E₁ ⊗[R] E₂ →ₗ[R] N)
    (h : L₁ ⊗[R] L₂ →ₗ[R] N) (w : g ∘ₗ jS X₁ X₂ = h ∘ₗ piS X₁ X₂) : Vee X₁ X₂ →ₗ[R] N :=
  (LinearMap.range (relV X₁ X₂)).liftQ (LinearMap.coprod g h) (by
    rintro _ ⟨k, rfl⟩
    simpa [relV, add_neg_eq_zero] using LinearMap.congr_fun w k)

section Desc

variable {N : Type*} [AddCommGroup N] [Module R N]

@[simp] lemma descV_starV (g : E₁ ⊗[R] E₂ →ₗ[R] N) (h : L₁ ⊗[R] L₂ →ₗ[R] N)
    (w : g ∘ₗ jS X₁ X₂ = h ∘ₗ piS X₁ X₂) (x : E₁ ⊗[R] E₂) :
    descV X₁ X₂ g h w (starV X₁ X₂ x) = g x := by simp [descV, starV]

@[simp] lemma descV_inclV (g : E₁ ⊗[R] E₂ →ₗ[R] N) (h : L₁ ⊗[R] L₂ →ₗ[R] N)
    (w : g ∘ₗ jS X₁ X₂ = h ∘ₗ piS X₁ X₂) (t : L₁ ⊗[R] L₂) :
    descV X₁ X₂ g h w (inclV X₁ X₂ t) = h t := by simp [descV, inclV]

theorem veeHom_ext {F G : Vee X₁ X₂ →ₗ[R] N} (h₁ : ∀ x, F (starV X₁ X₂ x) = G (starV X₁ X₂ x))
    (h₂ : ∀ t, F (inclV X₁ X₂ t) = G (inclV X₁ X₂ t)) : F = G :=
  Submodule.linearMap_qext _ (LinearMap.prod_ext (LinearMap.ext h₁) (LinearMap.ext h₂))

end Desc

lemma psi_jS : map X₁.ψ X₂.ψ ∘ₗ jS X₁ X₂ = 0 := by
  refine LinearMap.prod_ext (TensorProduct.ext' fun x t => ?_) (TensorProduct.ext' fun t x => ?_)
  <;> simp [jS]

/-- The projection `E₁ ∨ E₂ → M₁ ⊗ M₂`. -/
noncomputable def psiV : Vee X₁ X₂ →ₗ[R] M₁ ⊗[R] M₂ :=
  descV X₁ X₂ (map X₁.ψ X₂.ψ) 0 (by rw [psi_jS, LinearMap.zero_comp])

@[simp] lemma psiV_starV (x : E₁ ⊗[R] E₂) : psiV X₁ X₂ (starV X₁ X₂ x) = map X₁.ψ X₂.ψ x := by
  simp [psiV]

@[simp] lemma psiV_inclV (t : L₁ ⊗[R] L₂) : psiV X₁ X₂ (inclV X₁ X₂ t) = 0 := by simp [psiV]

/-- The kernel of `ψ₁ ⊗ ψ₂` is `E₁ ⊗₀ E₂`, the image of `Σ`. -/
lemma exists_jS {x : E₁ ⊗[R] E₂} (h : map X₁.ψ X₂.ψ x = 0) : ∃ k, jS X₁ X₂ k = x := by
  have hx : (X₁.ψ.rTensor M₂) ((X₂.ψ.lTensor E₁) x) = 0 := by
    rw [← h, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  obtain ⟨b, hb⟩ := (rTensor_exact M₂ X₁.exact X₁.surj _).1 hx
  obtain ⟨c, rfl⟩ := LinearMap.lTensor_surjective L₁ X₂.surj b
  have h0 : (X₂.ψ.lTensor E₁) (x - (X₁.α.rTensor E₂) c) = 0 := by
    rw [map_sub, ← hb, sub_eq_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  obtain ⟨a, ha⟩ := (lTensor_exact E₁ X₂.exact X₂.surj _).1 h0
  exact ⟨(a, c), by simp [jS, ha]⟩

/-- The row of `E₁ ∨ E₂` is right exact, with no hypothesis on `αᵢ` (pages 167, 169). -/
@[montpellier "84, 167, 169"]
theorem veeExact : Function.Exact (inclV X₁ X₂) (psiV X₁ X₂) ∧
    Function.Surjective (psiV X₁ X₂) := by
  refine ⟨fun v => ⟨fun h => ?_, ?_⟩, fun m => ?_⟩
  · obtain ⟨x, t, rfl⟩ := starV_add_inclV X₁ X₂ v
    have hx : map X₁.ψ X₂.ψ x = 0 := by simpa using h
    obtain ⟨k, rfl⟩ := exists_jS X₁ X₂ hx
    refine ⟨piS X₁ X₂ k + t, ?_⟩
    rw [map_add]
    exact congrArg (· + _) (LinearMap.congr_fun (starV_comp_jS X₁ X₂) k).symm
  · rintro ⟨t, rfl⟩
    simp
  · obtain ⟨x, rfl⟩ := TensorProduct.map_surjective X₁.surj X₂.surj m
    exact ⟨starV X₁ X₂ x, by simp⟩

lemma piS_anti (c : L₁ ⊗[R] L₂) :
    piS X₁ X₂ (-(X₁.α.rTensor L₂) c, (X₂.α.lTensor L₁) c) = 0 := by
  have h1 : (X₁.π.rTensor L₂) ((X₁.α.rTensor L₂) c) = χ • c := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show X₁.π ∘ₗ X₁.α = χ • LinearMap.id from LinearMap.ext X₁.π_α, LinearMap.rTensor_smul]
    simp
  have h2 : (X₂.π.lTensor L₁) ((X₂.α.lTensor L₁) c) = χ • c := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show X₂.π ∘ₗ X₂.α = χ • LinearMap.id from LinearMap.ext X₂.π_α, LinearMap.lTensor_smul]
    simp
  simp [piS, h1, h2]

/-- `Σ` and `E₁ ⊗₀ E₂` have the same push-out: `(π₁ ⊗ id, id ⊗ π₂)` kills the kernel of
`Σ → E₁ ⊗ E₂`, which is `L₁ ⊗ L₂` embedded antidiagonally (« cocart. », page 167). -/
@[montpellier "84, 167"]
theorem piS_eq_zero (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α) {k : (E₁ ⊗[R] L₂) × (L₁ ⊗[R] E₂)}
    (hk : jS X₁ X₂ k = 0) :
    (∃ c, k = (-(X₁.α.rTensor L₂) c, (X₂.α.lTensor L₁) c)) ∧ piS X₁ X₂ k = 0 := by
  obtain ⟨a, b⟩ := k
  have hk' : (X₂.α.lTensor E₁) a + (X₁.α.rTensor E₂) b = 0 := by simpa [jS] using hk
  have hb : (X₂.ψ.lTensor L₁) b = 0 := by
    apply h₁ M₂
    have h := congrArg (X₂.ψ.lTensor E₁) hk'
    rw [map_add, map_zero, (lTensor_exact E₁ X₂.exact X₂.surj).apply_apply_eq_zero, zero_add] at h
    rw [map_zero, ← h, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  obtain ⟨c, rfl⟩ := (lTensor_exact L₁ X₂.exact X₂.surj _).1 hb
  have ha : a = -(X₁.α.rTensor L₂) c := by
    apply h₂.lTensor E₁
    rw [map_neg, eq_neg_iff_add_eq_zero, ← hk', add_right_inj, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  subst ha
  exact ⟨⟨c, rfl⟩, piS_anti X₁ X₂ c⟩

/-- `0 → L₁ ⊗ L₂ → E₁ ∨ E₂` is exact when `α₁`, `α₂` are universally injective (page 169). -/
@[montpellier "84, 167, 169"]
theorem inclV_injective (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α) :
    Function.Injective (inclV X₁ X₂) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).1 ht
  have hk1 : jS X₁ X₂ k = 0 := congrArg Prod.fst hk
  have hk2 : -piS X₁ X₂ k = t := congrArg Prod.snd hk
  rw [← hk2, (piS_eq_zero X₁ X₂ h₁ h₂ hk1).2, neg_zero]

/-- `E₁ ⊗ E₂ → Π = (E₁ ⊗ M₂) × (M₁ ⊗ E₂)` (page 165), with image in `E₁ ⊗° E₂`; `ν` of
page 141. -/
noncomputable def nuP : E₁ ⊗[R] E₂ →ₗ[R] (E₁ ⊗[R] M₂) × (M₁ ⊗[R] E₂) :=
  LinearMap.prod (X₂.ψ.lTensor E₁) (X₁.ψ.rTensor E₂)

lemma nuP_apply (x : E₁ ⊗[R] E₂) :
    nuP X₁ X₂ x = (X₂.ψ.lTensor E₁ x, X₁.ψ.rTensor E₂ x) := rfl

/-- `M₁ ⊗ M₂ → Π`, `(ϖ₁ ⊗ id, id ⊗ ϖ₂)` (page 165); `ϖ` of page 141. -/
noncomputable def varpiP : M₁ ⊗[R] M₂ →ₗ[R] (E₁ ⊗[R] M₂) × (M₁ ⊗[R] E₂) :=
  LinearMap.prod (X₁.ϖ.rTensor M₂) (X₂.ϖ.lTensor M₁)

lemma varpiP_apply (m : M₁ ⊗[R] M₂) :
    varpiP X₁ X₂ m = (X₁.ϖ.rTensor M₂ m, X₂.ϖ.lTensor M₁ m) := rfl

/-- `E₁ ∧ E₂` (pages 165 to 169): the fibre product of `E₁ ⊗ E₂` and `M₁ ⊗ M₂` over `Π`. -/
noncomputable def Wedge : Submodule R ((E₁ ⊗[R] E₂) × (M₁ ⊗[R] M₂)) :=
  LinearMap.eqLocus (nuP X₁ X₂ ∘ₗ LinearMap.fst R _ _) (varpiP X₁ X₂ ∘ₗ LinearMap.snd R _ _)

lemma mem_wedge {p : (E₁ ⊗[R] E₂) × (M₁ ⊗[R] M₂)} :
    p ∈ Wedge X₁ X₂ ↔ nuP X₁ X₂ p.1 = varpiP X₁ X₂ p.2 := Iff.rfl

/-- The « composés nuls » of page 165: `ν ∘ (α₁ ⊗ α₂) = 0`. -/
lemma nu_alpha : nuP X₁ X₂ ∘ₗ map X₁.α X₂.α = 0 := by
  refine TensorProduct.ext' fun t t' => ?_
  simp [nuP]

/-- The projection `E₁ ∧ E₂ → M₁ ⊗ M₂`. -/
noncomputable def psiW : Wedge X₁ X₂ →ₗ[R] M₁ ⊗[R] M₂ :=
  LinearMap.snd R _ _ ∘ₗ (Wedge X₁ X₂).subtype

/-- `E₁ ∧ E₂ → E₁ ⊗ E₂`. -/
noncomputable def toTensor : Wedge X₁ X₂ →ₗ[R] E₁ ⊗[R] E₂ :=
  LinearMap.fst R _ _ ∘ₗ (Wedge X₁ X₂).subtype

/-- `L₁ ⊗ L₂ → E₁ ∧ E₂`, over `α₁ ⊗ α₂`. -/
noncomputable def inclW : L₁ ⊗[R] L₂ →ₗ[R] Wedge X₁ X₂ :=
  LinearMap.codRestrict _ (LinearMap.prod (map X₁.α X₂.α) 0) fun t => by
    rw [mem_wedge]
    simpa using LinearMap.congr_fun (nu_alpha X₁ X₂) t

@[simp] lemma psiW_inclW (t : L₁ ⊗[R] L₂) : psiW X₁ X₂ (inclW X₁ X₂ t) = 0 := rfl

@[simp] lemma toTensor_inclW (t : L₁ ⊗[R] L₂) :
    toTensor X₁ X₂ (inclW X₁ X₂ t) = map X₁.α X₂.α t := rfl

lemma wedge_ext {p q : Wedge X₁ X₂} (h₁ : toTensor X₁ X₂ p = toTensor X₁ X₂ q)
    (h₂ : psiW X₁ X₂ p = psiW X₁ X₂ q) : p = q := Subtype.ext (Prod.ext h₁ h₂)

lemma map_alpha_injective (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α) :
    Function.Injective (map X₁.α X₂.α) := by
  rw [← LinearMap.rTensor_comp_lTensor]
  exact (h₁ E₂).comp (h₂.lTensor L₁)

/-- **The row of `E₁ ∧ E₂` is exact** (pages 167, 169), `α₁`, `α₂` universally injective. -/
@[montpellier "84, 167, 169"]
theorem wedgeExact (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α) :
    Function.Injective (inclW X₁ X₂) ∧ Function.Exact (inclW X₁ X₂) (psiW X₁ X₂) ∧
      Function.Surjective (psiW X₁ X₂) := by
  refine ⟨fun s t h => ?_, fun w => ⟨fun h => ?_, ?_⟩, fun m => ?_⟩
  · exact map_alpha_injective X₁ X₂ h₁ h₂ (congrArg (toTensor X₁ X₂) h)
  · have hw : nuP X₁ X₂ (toTensor X₁ X₂ w) = varpiP X₁ X₂ (psiW X₁ X₂ w) := w.property
    rw [h, map_zero] at hw
    have hz1 : (X₂.ψ.lTensor E₁) (toTensor X₁ X₂ w) = 0 := congrArg Prod.fst hw
    have hz2 : (X₁.ψ.rTensor E₂) (toTensor X₁ X₂ w) = 0 := congrArg Prod.snd hw
    obtain ⟨b, hb⟩ := (lTensor_exact E₁ X₂.exact X₂.surj _).1 hz1
    have hb0 : (X₁.ψ.rTensor L₂) b = 0 := by
      apply h₂.lTensor M₁
      rw [map_zero, ← hz2, ← hb, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    obtain ⟨c, rfl⟩ := (rTensor_exact L₂ X₁.exact X₁.surj _).1 hb0
    refine ⟨c, wedge_ext X₁ X₂ ?_ (by rw [h, psiW_inclW])⟩
    rw [toTensor_inclW, ← hb, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]
  · rintro ⟨t, rfl⟩
    simp
  · induction m using TensorProduct.inductionOn with
    | add a b ha hb =>
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p + q, map_add _ _ _⟩
    | tmul m₁ m₂ =>
      obtain ⟨x₁, rfl⟩ := X₁.surj m₁
      obtain ⟨x₂, rfl⟩ := X₂.surj m₂
      refine ⟨⟨(X₁.ϖ (X₁.ψ x₁) ⊗ₜ x₂ + x₁ ⊗ₜ X₂.ϖ (X₂.ψ x₂) - χ • x₁ ⊗ₜ x₂,
        X₁.ψ x₁ ⊗ₜ X₂.ψ x₂), ?_⟩, rfl⟩
      rw [mem_wedge]
      refine Prod.ext ?_ ?_
      · simp [nuP, varpiP, X₂.ψ_ϖ]
      · simp [nuP, varpiP, X₁.ψ_ϖ, TensorProduct.smul_tmul']

/-! ### Page 165: morphisms of extensions `E₁ ∨ E₂ → E₁ ∧ E₂` and `F₁₁` -/

/-- What is known of `F₁₁`, page 141: 1°) `F₁₁ ∘ μ = (α₁ ⊗ α₂) ∘ π` on `E₁ ⊗₀ E₂` (that is on
`Σ`), and 2°) `ν ∘ F₁₁ = ϖ ∘ (ψ₁ ⊗ ψ₂)`. -/
structure IsF11 (F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂) : Prop where
  one : F ∘ₗ jS X₁ X₂ = map X₁.α X₂.α ∘ₗ piS X₁ X₂
  two : nuP X₁ X₂ ∘ₗ F = varpiP X₁ X₂ ∘ₗ map X₁.ψ X₂.ψ

/-- A morphism of extensions `E₁ ∨ E₂ → E₁ ∧ E₂`: the identity on `L₁ ⊗ L₂` and on
`M₁ ⊗ M₂`. -/
structure IsExtHom (F : Vee X₁ X₂ →ₗ[R] Wedge X₁ X₂) : Prop where
  incl : F ∘ₗ inclV X₁ X₂ = inclW X₁ X₂
  proj : psiW X₁ X₂ ∘ₗ F = psiV X₁ X₂

variable {X₁ X₂}

/-- The morphism of extensions with matrix `(F₁₁, ψ₁ ⊗ ψ₂; α₁ ⊗ α₂, 0)`. -/
noncomputable def IsF11.hom {F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂} (h : IsF11 X₁ X₂ F) :
    Vee X₁ X₂ →ₗ[R] Wedge X₁ X₂ :=
  descV X₁ X₂
    (LinearMap.codRestrict _ (LinearMap.prod F (map X₁.ψ X₂.ψ)) fun x => by
      rw [mem_wedge]
      exact LinearMap.congr_fun h.two x)
    (inclW X₁ X₂) (LinearMap.ext fun k => Subtype.ext (Prod.ext (LinearMap.congr_fun h.one k)
      (LinearMap.congr_fun (psi_jS X₁ X₂) k)))

lemma IsF11.toTensor_hom {F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂} (h : IsF11 X₁ X₂ F) (x : E₁ ⊗[R] E₂) :
    toTensor X₁ X₂ (h.hom (starV X₁ X₂ x)) = F x := by
  rw [IsF11.hom, descV_starV]
  rfl

lemma IsF11.psiW_hom {F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂} (h : IsF11 X₁ X₂ F) (x : E₁ ⊗[R] E₂) :
    psiW X₁ X₂ (h.hom (starV X₁ X₂ x)) = map X₁.ψ X₂.ψ x := by
  rw [IsF11.hom, descV_starV]
  rfl

/-- An `F₁₁` with 1°) and 2°) gives a morphism of extensions (page 165). -/
theorem IsF11.isExtHom {F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂} (h : IsF11 X₁ X₂ F) :
    IsExtHom X₁ X₂ h.hom where
  incl := LinearMap.ext fun t => by rw [LinearMap.comp_apply, IsF11.hom, descV_inclV]
  proj := veeHom_ext X₁ X₂ (fun x => by rw [LinearMap.comp_apply, h.psiW_hom, psiV_starV])
    fun t => by
      rw [LinearMap.comp_apply, IsF11.hom, descV_inclV, psiW_inclW, psiV_inclV]

/-- A morphism of extensions has an `F₁₁` with 1°) and 2°), and `F₂₂ = 0`, `F₂₁ = α₁ ⊗ α₂`,
`F₁₂ = ψ₁ ⊗ ψ₂` (the three boxes of page 165; the third is written `φ₁ ⊗ ψ₂`). -/
@[montpellier "84, 165"]
theorem IsExtHom.isF11 {F : Vee X₁ X₂ →ₗ[R] Wedge X₁ X₂} (h : IsExtHom X₁ X₂ F) :
    IsF11 X₁ X₂ (toTensor X₁ X₂ ∘ₗ F ∘ₗ starV X₁ X₂) ∧
      (∀ t, psiW X₁ X₂ (F (inclV X₁ X₂ t)) = 0) ∧
      (∀ t, toTensor X₁ X₂ (F (inclV X₁ X₂ t)) = map X₁.α X₂.α t) ∧
      ∀ x, psiW X₁ X₂ (F (starV X₁ X₂ x)) = map X₁.ψ X₂.ψ x := by
  have hi : ∀ t, F (inclV X₁ X₂ t) = inclW X₁ X₂ t := LinearMap.congr_fun h.incl
  have hp : ∀ v, psiW X₁ X₂ (F v) = psiV X₁ X₂ v := LinearMap.congr_fun h.proj
  refine ⟨⟨LinearMap.ext fun k => ?_, LinearMap.ext fun x => ?_⟩, fun t => by simp [hp],
    fun t => by simp [hi], fun x => by simp [hp]⟩
  · have hk : starV X₁ X₂ (jS X₁ X₂ k) = inclV X₁ X₂ (piS X₁ X₂ k) :=
      LinearMap.congr_fun (starV_comp_jS X₁ X₂) k
    simp only [LinearMap.comp_apply, hk, hi, toTensor_inclW]
  · have hx : nuP X₁ X₂ (toTensor X₁ X₂ (F (starV X₁ X₂ x)))
        = varpiP X₁ X₂ (psiW X₁ X₂ (F (starV X₁ X₂ x))) := (F (starV X₁ X₂ x)).property
    simpa only [LinearMap.comp_apply, hp, psiV_starV] using hx

variable (X₁ X₂) in
/-- **Page 165**: to give a morphism of extensions `E₁ ∨ E₂ → E₁ ∧ E₂` is to give an
endomorphism `F₁₁` of `E₁ ⊗ E₂` with 1°) and 2°) of page 141. -/
@[montpellier "84, 141, 165"]
noncomputable def extHomEquiv :
    {F : Vee X₁ X₂ →ₗ[R] Wedge X₁ X₂ // IsExtHom X₁ X₂ F} ≃
      {F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂ // IsF11 X₁ X₂ F} where
  toFun F := ⟨_, (F.property.isF11).1⟩
  invFun F := ⟨_, F.property.isExtHom⟩
  left_inv F := by
    refine Subtype.ext (veeHom_ext X₁ X₂ (fun x => wedge_ext X₁ X₂ ?_ ?_) fun t => ?_)
    · exact (F.property.isF11).1.toTensor_hom x
    · exact ((F.property.isF11).1.psiW_hom x).trans ((F.property.isF11).2.2.2 x).symm
    · exact (LinearMap.congr_fun (F.property.isF11).1.isExtHom.incl t).trans
        (LinearMap.congr_fun F.property.incl t).symm
  right_inv F := Subtype.ext (LinearMap.ext fun x => F.property.toTensor_hom x)

/-- **Page 141**: « donc est un iso ». A morphism of extensions `E₁ ∨ E₂ → E₁ ∧ E₂` is an
isomorphism, `α₁`, `α₂` being universally injective. -/
@[montpellier "84, 141"]
theorem IsExtHom.bijective (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α)
    {F : Vee X₁ X₂ →ₗ[R] Wedge X₁ X₂} (h : IsExtHom X₁ X₂ F) : Function.Bijective F := by
  have hi : ∀ t, F (inclV X₁ X₂ t) = inclW X₁ X₂ t := LinearMap.congr_fun h.incl
  have hp : ∀ v, psiW X₁ X₂ (F v) = psiV X₁ X₂ v := LinearMap.congr_fun h.proj
  obtain ⟨hinj, hex, -⟩ := wedgeExact X₁ X₂ h₁ h₂
  obtain ⟨hvex, hvs⟩ := veeExact X₁ X₂
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun w => ?_⟩
  · obtain ⟨t, rfl⟩ := (hvex v).1 (by rw [← hp, hv, map_zero])
    rw [hi] at hv
    rw [(injective_iff_map_eq_zero _).1 hinj t hv, map_zero]
  · obtain ⟨v, hv⟩ := hvs (psiW X₁ X₂ w)
    obtain ⟨t, ht⟩ := (hex (w - F v)).1 (by rw [map_sub, hp, hv, sub_self])
    exact ⟨v + inclV X₁ X₂ t, by rw [map_add, hi, ht, add_sub_cancel]⟩

/-! ### Page 153: the two conditions are compatible and leave `Hom(M₁ ⊗ M₂, L₁ ⊗ L₂)` -/

variable (X₁ X₂) in
/-- **Page 153**: the two things known of `F₁₁` are compatible. `ν ∘ F₁₁ ∘ μ` computed from
1°) and from 2°) is `0` both times. -/
@[montpellier "84, 153"]
theorem known_compatible : nuP X₁ X₂ ∘ₗ (map X₁.α X₂.α ∘ₗ piS X₁ X₂) = 0 ∧
    (varpiP X₁ X₂ ∘ₗ map X₁.ψ X₂.ψ) ∘ₗ jS X₁ X₂ = 0 := by
  constructor
  · rw [← LinearMap.comp_assoc, nu_alpha, LinearMap.zero_comp]
  · rw [LinearMap.comp_assoc, psi_jS, LinearMap.comp_zero]

/-- **Page 153**: « et laissent une indéterminée, qui est un hom de `M₁ ⊗ M₂` dans
`L₁ ⊗ L₂` ». If `F` satisfies 1°) and 2°), the others are the `F + (α₁ ⊗ α₂) h (ψ₁ ⊗ ψ₂)`, for a
unique `h : M₁ ⊗ M₂ → L₁ ⊗ L₂`. -/
@[montpellier "84, 153"]
theorem IsF11.indeterminacy (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α)
    {F : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂} (hF : IsF11 X₁ X₂ F) :
    (∀ h : M₁ ⊗[R] M₂ →ₗ[R] L₁ ⊗[R] L₂,
      IsF11 X₁ X₂ (F + map X₁.α X₂.α ∘ₗ h ∘ₗ map X₁.ψ X₂.ψ)) ∧
    ∀ G, IsF11 X₁ X₂ G → ∃! h : M₁ ⊗[R] M₂ →ₗ[R] L₁ ⊗[R] L₂,
      G = F + map X₁.α X₂.α ∘ₗ h ∘ₗ map X₁.ψ X₂.ψ := by
  obtain ⟨-, hex, -⟩ := wedgeExact X₁ X₂ h₁ h₂
  have hα := map_alpha_injective X₁ X₂ h₁ h₂
  have hψ : Function.Surjective (map X₁.ψ X₂.ψ) := TensorProduct.map_surjective X₁.surj X₂.surj
  refine ⟨fun h => ⟨?_, ?_⟩, fun G hG => ?_⟩
  · rw [LinearMap.add_comp, hF.one, LinearMap.comp_assoc, LinearMap.comp_assoc, psi_jS]
    simp
  · rw [LinearMap.comp_add, hF.two, ← LinearMap.comp_assoc, nu_alpha]
    simp
  · let D := G - F
    have hD1 : ∀ k, D (jS X₁ X₂ k) = 0 := fun k => by
      have a := LinearMap.congr_fun hG.one k
      have b := LinearMap.congr_fun hF.one k
      simp only [LinearMap.comp_apply] at a b
      simp only [D, LinearMap.sub_apply, a, b, sub_self]
    have hD2 : ∀ x, nuP X₁ X₂ (D x) = 0 := fun x => by
      have a := LinearMap.congr_fun hG.two x
      have b := LinearMap.congr_fun hF.two x
      simp only [LinearMap.comp_apply] at a b
      simp only [D, LinearMap.sub_apply, map_sub, a, b, sub_self]
    have hr : ∀ x, D x ∈ LinearMap.range (map X₁.α X₂.α) := fun x => by
      obtain ⟨t, ht⟩ := (hex ⟨(D x, 0), by rw [mem_wedge]; simpa using hD2 x⟩).1 rfl
      exact ⟨t, congrArg (toTensor X₁ X₂) ht⟩
    let eα := LinearEquiv.ofInjective _ hα
    let D' : E₁ ⊗[R] E₂ →ₗ[R] L₁ ⊗[R] L₂ := eα.symm.toLinearMap ∘ₗ D.codRestrict _ hr
    have hD' : ∀ x, map X₁.α X₂.α (D' x) = D x := fun x =>
      congrArg Subtype.val (eα.apply_symm_apply (D.codRestrict _ hr x))
    have hk : LinearMap.ker (map X₁.ψ X₂.ψ) ≤ LinearMap.ker D' := fun x hx => by
      obtain ⟨k, rfl⟩ := exists_jS X₁ X₂ hx
      exact hα (by rw [hD', hD1, map_zero])
    let h := (LinearMap.ker (map X₁.ψ X₂.ψ)).liftQ D' hk ∘ₗ
      ((map X₁.ψ X₂.ψ).quotKerEquivOfSurjective hψ).symm.toLinearMap
    have hh : ∀ x, h (map X₁.ψ X₂.ψ x) = D' x := fun x => by
      have : ((map X₁.ψ X₂.ψ).quotKerEquivOfSurjective hψ).symm (map X₁.ψ X₂.ψ x)
          = Submodule.Quotient.mk x := by
        rw [LinearEquiv.symm_apply_eq]
        rfl
      simp only [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, this]
      rfl
    refine ⟨h, LinearMap.ext fun x => ?_, fun h' hh' => LinearMap.ext fun m => ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, hh, hD', D, LinearMap.sub_apply]
      abel
    · obtain ⟨x, rfl⟩ := hψ m
      apply hα
      rw [hh, hD']
      simp [D, hh']

/-! ### Pages 151 to 163: the operator `F₁₁` for general `χ`, `γ` -/

variable (X₁ X₂) in
/-- The operator of pages 151 to 163, `a·id + b₁ π′₁ ⊗ id + b₂ id ⊗ π′₂ + d π′₁ ⊗ π′₂`
(`π′ᵢ = αᵢπᵢ`). Page 161 writes it `α x₁ ⊗ x₂ + β x₁ ⊗ π₂(x₂) + γ π₁(x₁) ⊗ x₂ +
δ π₁(x₁) ⊗ π₂(x₂)`, page 163 `α + β₁π′₁ + β₂π′₂ + γ π′₁ ⊗ π′₂`: `a`, `b₁`, `b₂`, `d` here. -/
noncomputable def ansatz (a b₁ b₂ d : R) : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂ :=
  a • LinearMap.id + b₁ • X₁.π'.rTensor E₂ + b₂ • X₂.π'.lTensor E₁ + d • map X₁.π' X₂.π'

lemma ChiSplit.π'_α (X : ChiSplit χ L₁ E₁ M₁) (t : L₁) : X.π' (X.α t) = χ • X.α t := by
  rw [ChiSplit.π'_apply, X.π_α, map_smul]

lemma ChiSplit.ψ_π' (X : ChiSplit χ L₁ E₁ M₁) (x : E₁) : X.ψ (X.π' x) = 0 := by
  rw [ChiSplit.π'_apply, X.ψ_α]

lemma ChiSplit.ϖ_ψ (X : ChiSplit χ L₁ E₁ M₁) (x : E₁) : X.ϖ (X.ψ x) = χ • x - X.π' x :=
  eq_sub_of_add_eq' (X.rel x)

lemma ansatz_left (a b₁ b₂ d : R) (t : L₁) (x : E₂) :
    ansatz X₁ X₂ a b₁ b₂ d (X₁.α t ⊗ₜ x) =
      (a + b₁ * χ) • (X₁.α t ⊗ₜ x) + (b₂ + d * χ) • (X₁.α t ⊗ₜ X₂.π' x) := by
  simp only [ansatz, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_tmul, X₁.π'_α, ← smul_tmul']
  module

lemma ansatz_right (a b₁ b₂ d : R) (x : E₁) (t : L₂) :
    ansatz X₁ X₂ a b₁ b₂ d (x ⊗ₜ X₂.α t) =
      (a + b₂ * χ) • (x ⊗ₜ X₂.α t) + (b₁ + d * χ) • (X₁.π' x ⊗ₜ X₂.α t) := by
  simp only [ansatz, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_tmul, X₂.π'_α, tmul_smul]
  module

variable (X₁ X₂) in
/-- 1°) of page 141 holds for `a + b₁χ = 0`, `b₂ + dχ = 1`, `a + b₂χ = 0`, `b₁ + dχ = 1` (the
boxes of page 163 and of page 157). -/
@[montpellier "84, 157, 163"]
theorem ansatz_one {a b₁ b₂ d : R} (h₁ : a + b₁ * χ = 0) (h₂ : b₂ + d * χ = 1)
    (h₃ : a + b₂ * χ = 0) (h₄ : b₁ + d * χ = 1) :
    ansatz X₁ X₂ a b₁ b₂ d ∘ₗ jS X₁ X₂ = map X₁.α X₂.α ∘ₗ piS X₁ X₂ := by
  refine LinearMap.prod_ext (TensorProduct.ext' fun x t => ?_) (TensorProduct.ext' fun t x => ?_)
  · simp only [LinearMap.comp_apply, LinearMap.inl_apply, jS, piS, LinearMap.coprod_apply,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, map_zero, add_zero, ansatz_right, h₃, h₄,
      zero_smul, one_smul, zero_add, map_tmul]
    rfl
  · simp only [LinearMap.comp_apply, LinearMap.inr_apply, jS, piS, LinearMap.coprod_apply,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, map_zero, zero_add, ansatz_left, h₁, h₂,
      zero_smul, one_smul, map_tmul]
    rfl

variable (X₁ X₂) in
/-- 2°) of page 141 holds for `a = χ`, `b₁ = b₂ = −1` (page 151: `−χ(1 − γχ) = χ`,
`1 − γχ = −1`). -/
@[montpellier "84, 151"]
theorem ansatz_two {a b₁ b₂ d : R} (h₁ : a = χ) (h₂ : b₁ = -1) (h₃ : b₂ = -1) :
    nuP X₁ X₂ ∘ₗ ansatz X₁ X₂ a b₁ b₂ d = varpiP X₁ X₂ ∘ₗ map X₁.ψ X₂.ψ := by
  rw [h₁, h₂, h₃]
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, nuP_apply, varpiP_apply, ansatz, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, map_tmul, X₁.ψ_π', X₂.ψ_π', tmul_zero, zero_tmul, smul_zero, add_zero,
    X₁.ϖ_ψ, X₂.ϖ_ψ, sub_tmul, tmul_sub, tmul_smul, ← smul_tmul', Prod.mk_add_mk, Prod.smul_mk,
    Prod.mk.injEq]
  constructor <;> module

variable (X₁ X₂) in
/-- **The operator `F₁₁` of the box of page 141**: `χ id − (π′₁ + π′₂) + γ π′₁ ⊗ π′₂`. -/
noncomputable def F11 (γ : R) : E₁ ⊗[R] E₂ →ₗ[R] E₁ ⊗[R] E₂ := ansatz X₁ X₂ χ (-1) (-1) γ

variable (X₁ X₂) in
/-- **Page 141, for general `χ`, `γ`**: if `γχ = 2`, `F₁₁ = χ id − (π′₁ + π′₂) + γ π′₁ ⊗ π′₂`
satisfies 1°) and 2°). -/
@[montpellier "84, 141, 151, 155"]
theorem isF11_F11 {γ : R} (hγ : γ * χ = 2) : IsF11 X₁ X₂ (F11 X₁ X₂ γ) where
  one := ansatz_one X₁ X₂ (by ring) (by linear_combination hγ) (by ring)
    (by linear_combination hγ)
  two := ansatz_two X₁ X₂ rfl rfl rfl

/-- **Page 141, « donc est un iso »**: for `γχ = 2` and `α₁`, `α₂` universally injective, the
morphism of extensions `E₁ ∨ E₂ → E₁ ∧ E₂` with `F₁₁ = χ id − (π′₁ + π′₂) + γ π′₁ ⊗ π′₂` is an
isomorphism. -/
@[montpellier "84, 141, 165, 169"]
theorem F11_bijective {γ : R} (hγ : γ * χ = 2) (h₁ : UnivInj X₁.α) (h₂ : UnivInj X₂.α) :
    Function.Bijective (isF11_F11 X₁ X₂ hγ).hom :=
  (isF11_F11 X₁ X₂ hγ).isExtHom.bijective h₁ h₂

/-! #### The test extension: the coefficients are forced (page 157) -/

/-- The extension used to read off the coefficients, as page 157 does with « `∀ u₁ ∈ L₁`,
`x₂ ∈ E₂` »: `E = 𝒪 × 𝒪` (`M × L`), `α = inr`, `ψ = fst`, `π(m, l) = χl + m`,
`ϖ(m) = (χm, −m)`; the image under `π` of the generator of `M` is a basis of `L`. -/
def testExt (χ : R) : ChiSplit χ R (R × R) R where
  α := LinearMap.inr R R R
  ψ := LinearMap.fst R R R
  π := χ • LinearMap.snd R R R + LinearMap.fst R R R
  ϖ := LinearMap.prod (χ • LinearMap.id) (-LinearMap.id)
  exact := fun x => ⟨fun h => ⟨x.2, Prod.ext h.symm rfl⟩, by rintro ⟨t, rfl⟩; rfl⟩
  surj := fun m => ⟨(m, 0), rfl⟩
  rel := fun x => Prod.ext (by simp) (by simp)
  π_α := fun t => by simp
  ψ_ϖ := fun m => by simp

/-- The coefficient functional `x ⊗ y ↦ f(x) g(y)`. -/
noncomputable def coef (f g : R × R →ₗ[R] R) : (R × R) ⊗[R] (R × R) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ map f g

@[simp] lemma coef_tmul (f g : R × R →ₗ[R] R) (x y : R × R) : coef f g (x ⊗ₜ y) = f x * g y :=
  rfl

/-- **Page 157**: 1°) for the test extensions forces `b₂ + dχ = 1` and `a = −χ b₁`… in full,
`b₁ = b₂ = 1 − dχ` and `a = −χ(1 − dχ)` (his box `β + δχ = 1`, `α = −χβ`). -/
@[montpellier "84, 157"]
theorem ansatz_one_test {a b₁ b₂ d : R}
    (h : ansatz (testExt χ) (testExt χ) a b₁ b₂ d ∘ₗ jS (testExt χ) (testExt χ) =
      map (testExt χ).α (testExt χ).α ∘ₗ piS (testExt χ) (testExt χ)) :
    b₁ = 1 - d * χ ∧ b₂ = 1 - d * χ ∧ a = -χ * (1 - d * χ) := by
  have hl := LinearMap.congr_fun h (0, (1 : R) ⊗ₜ ((1 : R), (0 : R)))
  have hr := LinearMap.congr_fun h (((1 : R), (0 : R)) ⊗ₜ (1 : R), 0)
  simp only [LinearMap.comp_apply, jS, piS, LinearMap.coprod_apply, map_zero, zero_add,
    add_zero, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, ansatz_left, ansatz_right,
    map_tmul] at hl hr
  have e1 := congrArg (coef (LinearMap.snd R R R) (LinearMap.fst R R R)) hl
  have e2 := congrArg (coef (LinearMap.snd R R R) (LinearMap.snd R R R)) hl
  have e3 := congrArg (coef (LinearMap.fst R R R) (LinearMap.snd R R R)) hr
  have e4 := congrArg (coef (LinearMap.snd R R R) (LinearMap.snd R R R)) hr
  simp only [testExt, LinearMap.coe_inr, ChiSplit.π', LinearMap.coe_comp, LinearMap.coe_add,
    LinearMap.coe_smul, LinearMap.coe_snd, LinearMap.coe_fst, Function.comp_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, map_add, map_smul, coef_tmul,
    LinearMap.snd_apply, LinearMap.fst_apply, mul_one, add_zero, LinearMap.add_apply,
    LinearMap.smul_apply] at e1 e2 e3 e4
  refine ⟨by linear_combination e4, by linear_combination e2, by linear_combination e1 - χ * e4⟩

/-- 2°) for the test extensions forces `a = χ`, `b₁ = b₂ = −1` (page 151). -/
@[montpellier "84, 151"]
theorem ansatz_two_test {a b₁ b₂ d : R}
    (h : nuP (testExt χ) (testExt χ) ∘ₗ ansatz (testExt χ) (testExt χ) a b₁ b₂ d =
      varpiP (testExt χ) (testExt χ) ∘ₗ map (testExt χ).ψ (testExt χ).ψ) :
    a = χ ∧ b₁ = -1 ∧ b₂ = -1 := by
  have h0 := LinearMap.congr_fun h (((1 : R), (0 : R)) ⊗ₜ ((1 : R), (0 : R)))
  have h1 := congrArg (fun z => LinearMap.mul' R R (map (LinearMap.fst R R R) LinearMap.id z.1)) h0
  have h2 := congrArg (fun z => LinearMap.mul' R R (map (LinearMap.snd R R R) LinearMap.id z.1)) h0
  have h3 := congrArg (fun z => LinearMap.mul' R R (map LinearMap.id (LinearMap.snd R R R) z.2)) h0
  simp only [nuP, testExt, ansatz, ChiSplit.π', LinearMap.coe_comp, LinearMap.coe_add,
    LinearMap.coe_smul, LinearMap.id_coe, Function.comp_apply, Pi.add_apply, Pi.smul_apply, id_eq,
    LinearMap.rTensor_tmul, LinearMap.coe_inr, LinearMap.coe_snd, LinearMap.coe_fst, smul_eq_mul,
    mul_zero, zero_add, LinearMap.lTensor_tmul, map_tmul, LinearMap.prod_apply, Function.prod_apply,
    map_add, map_smul, LinearMap.fst_apply, tmul_zero, smul_zero, add_zero, zero_tmul,
    LinearMap.mul'_apply, mul_one, varpiP, LinearMap.coe_neg, Pi.neg_apply, LinearMap.snd_apply,
    mul_neg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.mk_zero_zero] at h1 h2 h3
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

/-- **Page 157, the derivation**: 1°) holds for every pair of `χ`-split extensions (in the
universe of `R`) iff `β = 1 − δχ` for both `β`s and `α = −χβ`, his boxes `β + δχ = 1`,
`α = −χβ` (and the box of page 155). -/
@[montpellier "84, 155, 157"]
theorem ansatz_one_iff (a b₁ b₂ d : R) :
    (∀ (L₁ E₁ M₁ L₂ E₂ M₂ : Type u) [AddCommGroup L₁] [Module R L₁] [AddCommGroup E₁]
      [Module R E₁] [AddCommGroup M₁] [Module R M₁] [AddCommGroup L₂] [Module R L₂]
      [AddCommGroup E₂] [Module R E₂] [AddCommGroup M₂] [Module R M₂]
      (X₁ : ChiSplit χ L₁ E₁ M₁) (X₂ : ChiSplit χ L₂ E₂ M₂),
      ansatz X₁ X₂ a b₁ b₂ d ∘ₗ jS X₁ X₂ = map X₁.α X₂.α ∘ₗ piS X₁ X₂) ↔
    b₁ = 1 - d * χ ∧ b₂ = 1 - d * χ ∧ a = -χ * (1 - d * χ) := by
  refine ⟨fun h => ansatz_one_test (h R (R × R) R R (R × R) R _ _), ?_⟩
  rintro ⟨h₁, h₂, h₃⟩ L₁ E₁ M₁ L₂ E₂ M₂ _ _ _ _ _ _ _ _ _ _ _ _ X₁ X₂
  exact ansatz_one X₁ X₂ (by rw [h₁, h₃]; ring) (by rw [h₂]; ring) (by rw [h₂, h₃]; ring)
    (by rw [h₁]; ring)

/-- **Pages 151 to 157: `γχ = 2` for general `χ`.** The operator
`a·id + b₁ π′₁ ⊗ id + b₂ id ⊗ π′₂ + d π′₁ ⊗ π′₂` is an `F₁₁` (1°) and 2°) of page 141) for every
pair of `χ`-split extensions iff `a = χ`, `b₁ = b₂ = −1` and `dχ = 2`: the box of page 141, with
`d = γ`. -/
@[montpellier "84, 141, 151, 155, 157"]
theorem ansatz_isF11_iff (a b₁ b₂ d : R) :
    (∀ (L₁ E₁ M₁ L₂ E₂ M₂ : Type u) [AddCommGroup L₁] [Module R L₁] [AddCommGroup E₁]
      [Module R E₁] [AddCommGroup M₁] [Module R M₁] [AddCommGroup L₂] [Module R L₂]
      [AddCommGroup E₂] [Module R E₂] [AddCommGroup M₂] [Module R M₂]
      (X₁ : ChiSplit χ L₁ E₁ M₁) (X₂ : ChiSplit χ L₂ E₂ M₂),
      IsF11 X₁ X₂ (ansatz X₁ X₂ a b₁ b₂ d)) ↔
    a = χ ∧ b₁ = -1 ∧ b₂ = -1 ∧ d * χ = 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := h R (R × R) R R (R × R) R (testExt χ) (testExt χ)
    obtain ⟨e₁, -, -⟩ := ansatz_one_test h'.one
    obtain ⟨f₁, f₂, f₃⟩ := ansatz_two_test h'.two
    exact ⟨f₁, f₂, f₃, by linear_combination e₁ - f₂⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩ L₁ E₁ M₁ L₂ E₂ M₂ _ _ _ _ _ _ _ _ _ _ _ _ X₁ X₂
    rw [h₁, h₂, h₃]
    exact isF11_F11 X₁ X₂ h₄

/-! ### Page 161 -/

/-- **Page 161**: for `p : E → E` with image in `L`, `p′ = p − (χ − 1)` is the identity on `L`
iff `p` is `χ` on `L` (`p` a `χ`-retraction); `p′` is always `−(χ − 1)` on `E/L`. -/
@[montpellier "84, 161"]
theorem retraction161 {E : Type*} [AddCommGroup E] [Module R E] (L : Submodule R E)
    (p : E →ₗ[R] E) (hp : ∀ x, p x ∈ L) :
    ((∀ x ∈ L, p x - (χ - 1) • x = x) ↔ ∀ x ∈ L, p x = χ • x) ∧
      ∀ x, (p x - (χ - 1) • x) - (-(χ - 1)) • x ∈ L := by
  refine ⟨forall₂_congr fun x _ => ?_, fun x => ?_⟩
  · rw [sub_eq_iff_eq_add, sub_smul, one_smul, add_sub_cancel]
  · rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact hp x

end Grothendieck.Folder84Morphism

