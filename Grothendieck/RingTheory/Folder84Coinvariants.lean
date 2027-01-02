/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RingTheory.Folder84Morphism
import Grothendieck.Attr

/-!
# Folder 84, pages 80 to 86: `E₁ ⊗ E₂ / σ₁ ⊗ σ₂` and `E₁ * E₂`, for `L₁`, `L₂` of any rank

Folder 84 of the Montpellier archive (« [Formes quadratiques] »; transcription
`transcripts/84/batch-05.fr.tex`). `Folder84.lean` has these pages for `L₁ = L₂ = 𝒪`, in
coordinates. Here `Lᵢ` are modules of any rank over a commutative ring `R` (affine base) and
`0 → Lᵢ → Eᵢ → 𝒪 → 0` extensions with a `2`-trivialisation, no splitting chosen: `ChiSplit 2 L E R`
of `Folder84Morphism.lean`, whose `Vee X₁ X₂` is the product `E₁ * E₂` of page 68 and
`starV X₁ X₂` the map `x₁ ⊗ x₂ ↦ x₁ * x₂`. `σ = id − απ` is `x ↦ ψ(x)T − x` (`sigma_eq`).

The condition of the pages, « `T₁,₀` ou `T₂,₀` engendre » at each point of `X₀ = V(2)`, is stated
at the closed points, on `bᵢ = πᵢ(xᵢ)` with `ψᵢ(xᵢ) = 1` (`Tᵢ = 2xᵢ − bᵢ` is `−bᵢ` over `X₀`):
`bᵢ` generates the fibre `Lᵢ/𝔪Lᵢ` (`GenFibre`). By Nakayama it then holds near the point, so at
every point.

## Main results

* `range_pi`, `cokerEquiv` (page 82): `Im πᵢ = 𝒪bᵢ + 2Lᵢ`; the cokernel of
  `(E₁ ⊗ L₂) ⊕ (L₁ ⊗ E₂) → L₁ ⊗ L₂` is `Coker π₁ ⊗ Coker π₂`.
* `starV_surjective_iff_piS`, `starV_surjective_iff` (pages 82, 83): a), `E₁ ⊗ E₂ → E₁ * E₂`
  surjective, iff (a′), for `Lᵢ` of finite type (the page: of finite presentation).
* `coinvToStar_bijective_iff`: the **Proposition of page 85**, for `Lᵢ` projective of finite type
  and of rank `≥ 1` at each point. The page has no condition on the rank and his proof supposes
  `L₁` invertible; for `L₁ = 0` the statement fails, `prop85_rank_zero`. The page counts ranks;
  here the kernel is killed by explicit elements near each point, with the elements of page 84
  (`core`), so characteristic `2` need not be treated apart.
* `genFibre_iff_sup` (page 85, the parenthesis): for `L₁`, `L₂` invertible the condition is
  `2𝒪 + b₁L₁^∨ + b₂L₂^∨ = 𝒪`.
* The **Corollary of page 86**: `coinvToStar_bijective_iff_hom` (« pour tout Module `M` »),
  `dualIso_of_bijective` and `dualIso_iff_algebra` (`𝒜 ≃ (𝒜₁ ⊗ 𝒜₂)^σ`), `dualIso_baseChange_iff`
  (« et inversement si … reste vrai après changement de base »).

Not formalised: a base that is not affine.

Proving these statements says only that they hold as stated; whether they stand in the
literature is another question.
-/

@[expose] public section

open TensorProduct

namespace Grothendieck.Folder84Coinvariants

open Grothendieck.Folder84Morphism

universe u

variable {R : Type u} [CommRing R]

/-! ### Generation of a fibre by a section -/

section Fibre

variable {L : Type u} [AddCommGroup L] [Module R L]

/-- `b` generates the fibre `L/𝔪L` (page 82, « gén. de `L₀` »). -/
def GenFibre (b : L) (m : Ideal R) : Prop := (⊤ : Submodule R L) ≤ Submodule.span R {b} ⊔ m • ⊤

/-- `b` generates `L` near `𝔭` and some linear form does not vanish on it at `𝔭`. -/
def LocBasis (b : L) (p : Ideal R) : Prop :=
  ∃ s ∉ p, (∀ l : L, ∃ c : R, s • l = c • b) ∧ ∃ f : L →ₗ[R] R, f b ∉ p

lemma LocBasis.mono {b : L} {p q : Ideal R} (h : LocBasis b q) (hle : p ≤ q) : LocBasis b p := by
  obtain ⟨s, hs, hl, f, hf⟩ := h
  exact ⟨s, fun h => hs (hle h), hl, f, fun h => hf (hle h)⟩

lemma genFibre_of_quot (b : L) (m : Ideal R) [m.IsMaximal]
    (h : GenFibre ((1 : R ⧸ m) ⊗ₜ[R] b) (⊥ : Ideal (R ⧸ m))) : GenFibre b m := by
  intro l _
  have h' : (1 : R ⧸ m) ⊗ₜ[R] l ∈ Submodule.span (R ⧸ m) {(1 : R ⧸ m) ⊗ₜ[R] b} := by
    simpa using h (Submodule.mem_top (x := (1 : R ⧸ m) ⊗ₜ[R] l))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h'
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hc' := congrArg (TensorProduct.quotTensorEquivQuotSMul L m) hc
  rw [smul_tmul', smul_eq_mul, mul_one, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul] at hc'
  have hd := (Submodule.Quotient.eq _).1 hc'.symm
  exact Submodule.mem_sup.2 ⟨c • b, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b),
    l - c • b, hd, add_sub_cancel _ _⟩

lemma genFibre_of_smul {b : L} {m : Ideal R} [m.IsMaximal] {s : R} (hs : s ∉ m)
    (h : ∀ l : L, ∃ c : R, s • l = c • b) : GenFibre b m := by
  intro l _
  obtain ⟨t, u, hu, e⟩ := Ideal.IsMaximal.exists_inv (I := m) ‹_› hs
  obtain ⟨c, hc⟩ := h l
  refine Submodule.mem_sup.2 ⟨(t * c) • b,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b), u • l,
    Submodule.smul_mem_smul hu trivial, ?_⟩
  rw [mul_smul, ← hc, ← mul_smul, ← add_smul, e, one_smul]

/-- Nakayama: a generator of the fibre generates near the point. -/
lemma GenFibre.exists_smul [Module.Finite R L] {b : L} {m : Ideal R} [hm : m.IsMaximal]
    (h : GenFibre b m) : ∃ s ∉ m, ∀ l : L, ∃ c : R, s • l = c • b := by
  obtain ⟨r, hr, h'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (N := Submodule.span R {b}) (I := m) (Module.Finite.fg_top (R := R) (M := L)) le_rfl h
  refine ⟨r, fun h1 => hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_), fun l => ?_⟩
  · simpa using m.sub_mem h1 hr
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h' (Submodule.smul_mem_pointwise_smul l r ⊤ trivial))
    exact ⟨c, hc.symm⟩

/-- In a projective module, a vector outside `𝔪L` is outside `𝔪` for some linear form. -/
lemma exists_form [Module.Projective R L] {b : L} {m : Ideal R}
    (h : b ∉ m • (⊤ : Submodule R L)) : ∃ f : L →ₗ[R] R, f b ∉ m := by
  by_contra! hf
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective R L›
  apply h
  have hb : b = (s b).sum fun i a => a • i := by
    conv_lhs => rw [← LinearMap.id_apply (R := R) b, ← hs]
    rfl
  rw [hb]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem_smul (hf ((FunLike.evalLinearMap _ _ i) ∘ₗ s)) trivial

/-- For `L` projective of finite type with a non-zero fibre at `𝔪`, a generator of the fibre is a
basis of `L` near `𝔪`. -/
lemma GenFibre.locBasis [Module.Finite R L] [Module.Projective R L] {b : L} {m : Ideal R}
    [m.IsMaximal] (h0 : m • (⊤ : Submodule R L) ≠ ⊤) (h : GenFibre b m) : LocBasis b m := by
  obtain ⟨s, hs, hl⟩ := h.exists_smul
  refine ⟨s, hs, hl, exists_form fun hb => h0 (top_le_iff.1 (h.trans (sup_le ?_ le_rfl)))⟩
  exact (Submodule.span_singleton_le_iff_mem _ _).2 hb

end Fibre

/-! ### Extensions of `𝒪` by `L`, `χ = 2` -/

variable {χ : R} {L E L₁ E₁ L₂ E₂ : Type u}
  [AddCommGroup L] [Module R L] [AddCommGroup E] [Module R E]
  [AddCommGroup L₁] [Module R L₁] [AddCommGroup E₁] [Module R E₁]
  [AddCommGroup L₂] [Module R L₂] [AddCommGroup E₂] [Module R E₂]

/-- An extension of `𝒪` splits, so `α` is universally injective as soon as it is injective. -/
lemma univInj_of_injective (X : ChiSplit χ L E R) (h : Function.Injective X.α) :
    UnivInj X.α := by
  obtain ⟨x, hx⟩ := X.surj 1
  let q : E →ₗ[R] E := LinearMap.id - (LinearMap.toSpanSingleton R E x) ∘ₗ X.ψ
  have hq : ∀ e, q e ∈ LinearMap.range X.α := fun e => (X.exact _).1 (by simp [q, hx])
  let eα := LinearEquiv.ofInjective X.α h
  refine UnivInj.of_retraction (eα.symm.toLinearMap ∘ₗ q.codRestrict _ hq)
    (LinearMap.ext fun t => ?_)
  apply eα.injective
  refine Subtype.ext ?_
  simp [q, eα]

/-- `σ = id − απ`; for `χ = 2`, the `x ↦ ψ(x)T − x` of page 80 (`sigma_eq`). -/
def sigma (X : ChiSplit χ L E R) : E →ₗ[R] E := LinearMap.id - X.π'

lemma sigma_apply (X : ChiSplit χ L E R) (x : E) : sigma X x = x - X.α (X.π x) := rfl

/-- `σ(x) = ψ(x)T − x` with `T = ϖ(1)`, `ψ(T) = 2` (page 80). -/
lemma sigma_eq (X : ChiSplit (2 : R) L E R) (x : E) : sigma X x = X.ψ x • X.ϖ 1 - x := by
  rw [sigma_apply, X.π'_eq, ← map_smul, smul_eq_mul, mul_one, two_smul]
  abel

lemma sigma_α (X : ChiSplit (2 : R) L E R) (l : L) : sigma X (X.α l) = -X.α l := by
  rw [sigma_apply, X.π_α, map_smul, two_smul]
  abel

/-- **Page 82**: `Im(π : E → L) = 𝒪 b + 2L`, `b = π(x)`, `ψ(x) = 1`. -/
@[montpellier "84, 82"]
theorem range_pi (X : ChiSplit (2 : R) L E R) {x : E} (hx : X.ψ x = 1) :
    LinearMap.range X.π = Submodule.span R {X.π x} ⊔ (Ideal.span {(2 : R)}) • ⊤ := by
  apply le_antisymm
  · rintro _ ⟨e, rfl⟩
    obtain ⟨l, hl⟩ := (X.exact (e - X.ψ e • x)).1 (by simp [hx])
    refine Submodule.mem_sup.2 ⟨X.ψ e • X.π x,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), (2 : R) • l,
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial, ?_⟩
    rw [← X.π_α, hl, map_sub, map_smul, add_sub_cancel]
  · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨x, rfl⟩) (Submodule.smul_le.2 ?_)
    rintro r hr l -
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    exact ⟨X.α (a • l), by rw [X.π_α, ← mul_smul, mul_comm]⟩

lemma pi_mem (X : ChiSplit (2 : R) L E R) {x : E} (hx : X.ψ x = 1) {m : Ideal R}
    (hle : Ideal.span {(2 : R)} ≤ m) (e : E) :
    X.π e ∈ Submodule.span R {X.π x} ⊔ m • (⊤ : Submodule R L) := by
  have h : X.π e ∈ LinearMap.range X.π := ⟨e, rfl⟩
  rw [range_pi X hx] at h
  have h' : Ideal.span {(2 : R)} • (⊤ : Submodule R L) ≤ m • ⊤ := Submodule.smul_mono_left hle
  exact sup_le_sup le_rfl h' h

lemma range_rTensor_subtype (f : E →ₗ[R] L) (N : Type u) [AddCommGroup N] [Module R N] :
    LinearMap.range (map (LinearMap.range f).subtype (LinearMap.id (M := N))) =
      LinearMap.range (f.rTensor N) := by
  have h : f.rTensor N = map (LinearMap.range f).subtype LinearMap.id ∘ₗ
      f.rangeRestrict.rTensor N := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [h, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 (LinearMap.rTensor_surjective _ f.surjective_rangeRestrict)

lemma range_lTensor_subtype (f : E →ₗ[R] L) (N : Type u) [AddCommGroup N] [Module R N] :
    LinearMap.range (map (LinearMap.id (M := N)) (LinearMap.range f).subtype) =
      LinearMap.range (f.lTensor N) := by
  have h : f.lTensor N = map LinearMap.id (LinearMap.range f).subtype ∘ₗ
      f.rangeRestrict.lTensor N := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [h, LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective _ f.surjective_rangeRestrict)

/-- **Page 82**: the cokernel of `(E₁ ⊗ L₂) ⊕ (L₁ ⊗ E₂) → L₁ ⊗ L₂` is
`Coker π₁ ⊗ Coker π₂`. -/
@[montpellier "84, 82"]
noncomputable def cokerEquiv (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) :
    ((L₁ ⊗[R] L₂) ⧸ LinearMap.range (piS X₁ X₂)) ≃ₗ[R]
      (L₁ ⧸ LinearMap.range X₁.π) ⊗[R] (L₂ ⧸ LinearMap.range X₂.π) :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [piS, LinearMap.range_coprod, range_rTensor_subtype, range_lTensor_subtype])).trans
    (quotientTensorQuotientEquiv (LinearMap.range X₁.π) (LinearMap.range X₂.π)).symm

/-! ### Page 82, a): `E₁ ⊗ E₂ → E₁ * E₂` surjective -/

/-- **Page 82**: a) « équivaut à la surjectivité de » `(E₁ ⊗ L₂) ⊕ (L₁ ⊗ E₂) → L₁ ⊗ L₂`. -/
@[montpellier "84, 82"]
theorem starV_surjective_iff_piS (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R)
    (h₁ : Function.Injective X₁.α) (h₂ : Function.Injective X₂.α) :
    Function.Surjective (starV X₁ X₂) ↔ Function.Surjective (piS X₁ X₂) := by
  have hc : ∀ k, starV X₁ X₂ (jS X₁ X₂ k) = inclV X₁ X₂ (piS X₁ X₂ k) :=
    LinearMap.congr_fun (starV_comp_jS X₁ X₂)
  constructor
  · intro h t
    obtain ⟨z, hz⟩ := h (inclV X₁ X₂ t)
    have h0 : map X₁.ψ X₂.ψ z = 0 := by rw [← psiV_starV, hz, psiV_inclV]
    obtain ⟨k, rfl⟩ := exists_jS X₁ X₂ h0
    exact ⟨k, inclV_injective X₁ X₂ (univInj_of_injective X₁ h₁) (univInj_of_injective X₂ h₂)
      ((hc k).symm.trans hz)⟩
  · intro h v
    obtain ⟨x, t, rfl⟩ := starV_add_inclV X₁ X₂ v
    obtain ⟨k, rfl⟩ := h t
    exact ⟨x + jS X₁ X₂ k, by rw [map_add, hc]⟩

/-- A linear form to `R/𝔪` that vanishes on a proper submodule containing `𝔪L`. -/
lemma exists_form_quot (K : Submodule R L) (m : Ideal R) [hm : m.IsMaximal]
    (hK : m • (⊤ : Submodule R L) ≤ K) (h : K ≠ ⊤) :
    ∃ f : L →ₗ[R] R ⧸ m, (∀ x ∈ K, f x = 0) ∧ ∃ y, f y ≠ 0 := by
  have ht : Module.IsTorsionBySet R (L ⧸ K) (m : Set R) := by
    rintro x ⟨a, ha⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K x
    exact (Submodule.Quotient.mk_eq_zero K).2 (hK (Submodule.smul_mem_smul ha trivial))
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Module (R ⧸ m) (L ⧸ K) := ht.module
  have : IsScalarTower R (R ⧸ m) (L ⧸ K) := ht.isScalarTower
  obtain ⟨y, -, hy⟩ := SetLike.exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 h)
  have hy0 : K.mkQ y ≠ 0 := fun h0 => hy ((Submodule.Quotient.mk_eq_zero K).1 h0)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual (R ⧸ m) (L ⧸ K), g (K.mkQ y) ≠ 0 := by
    by_contra! hc
    exact hy0 ((Module.forall_dual_apply_eq_zero_iff (R ⧸ m) _).1 hc)
  refine ⟨(g.restrictScalars R) ∘ₗ K.mkQ, fun x hx => ?_, y, hg⟩
  have : K.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K).2 hx
  simp only [LinearMap.comp_apply, this, map_zero]

lemma piS_left (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) (l : L₁) (x : E₂) :
    piS X₁ X₂ (0, l ⊗ₜ x) = l ⊗ₜ X₂.π x := by simp [piS]

lemma piS_right (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) (x : E₁) (l : L₂) :
    piS X₁ X₂ (x ⊗ₜ l, 0) = X₁.π x ⊗ₜ l := by simp [piS]

/-- If `s L₁ ⊂ 𝒪 b₁`, then `s (L₁ ⊗ L₂) ⊂ b₁ ⊗ L₂`. -/
lemma smul_eq_tmul {b : L₁} {s : R} (hs : ∀ l : L₁, ∃ c : R, s • l = c • b) (t : L₁ ⊗[R] L₂) :
    ∃ w : L₂, s • t = b ⊗ₜ w := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨c, hc⟩ := hs x
    exact ⟨c • y, by rw [smul_tmul', hc, smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨w, hw⟩ := hy
    exact ⟨v + w, by rw [smul_add, hv, hw, tmul_add]⟩

/-- **Pages 82 and 83, a) `⟺` (a′), `L₁`, `L₂` of finite type, any rank**: `E₁ ⊗ E₂ → E₁ * E₂` is
surjective iff at each closed point of `X₀ = V(2)`, `T₁` generates the fibre of `L₁` or `T₂` that
of `L₂`. Over `X₀`, `Tᵢ = −bᵢ` with `bᵢ = πᵢ(xᵢ)`, for any `xᵢ` with `ψᵢ(xᵢ) = 1`. -/
@[montpellier "84, 82, 83"]
theorem starV_surjective_iff [Module.Finite R L₁] [Module.Finite R L₂]
    (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R)
    (h₁ : Function.Injective X₁.α) (h₂ : Function.Injective X₂.α)
    {x₁ : E₁} {x₂ : E₂} (hx₁ : X₁.ψ x₁ = 1) (hx₂ : X₂.ψ x₂ = 1) :
    Function.Surjective (starV X₁ X₂) ↔ ∀ m : Ideal R, m.IsMaximal → 2 ∈ m →
      GenFibre (X₁.π x₁) m ∨ GenFibre (X₂.π x₂) m := by
  rw [starV_surjective_iff_piS X₁ X₂ h₁ h₂]
  constructor
  · intro h m hm h2
    by_contra! hc
    have hle : Ideal.span {(2 : R)} ≤ m := (Ideal.span_singleton_le_iff_mem _).2 h2
    obtain ⟨f₁, hf₁, y₁, hy₁⟩ := exists_form_quot _ m le_sup_right (fun e => hc.1 e.ge)
    obtain ⟨f₂, hf₂, y₂, hy₂⟩ := exists_form_quot _ m le_sup_right (fun e => hc.2 e.ge)
    have hp₁ : ∀ e, f₁ (X₁.π e) = 0 := fun e => hf₁ _ (pi_mem X₁ hx₁ hle e)
    have hp₂ : ∀ e, f₂ (X₂.π e) = 0 := fun e => hf₂ _ (pi_mem X₂ hx₂ hle e)
    let φ : L₁ ⊗[R] L₂ →ₗ[R] R ⧸ m := LinearMap.mul' R (R ⧸ m) ∘ₗ map f₁ f₂
    have hφ : φ ∘ₗ piS X₁ X₂ = 0 :=
      LinearMap.prod_ext (TensorProduct.ext' fun x l => by simp [φ, piS_right, hp₁])
        (TensorProduct.ext' fun l x => by simp [φ, piS_left, hp₂])
    obtain ⟨k, hk⟩ := h (y₁ ⊗ₜ y₂)
    have h0 : f₁ y₁ * f₂ y₂ = 0 := by
      have := LinearMap.congr_fun hφ k
      rw [LinearMap.comp_apply, hk] at this
      exact this
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    exact (mul_eq_zero.1 h0).elim hy₁ hy₂
  · intro h t
    have hJ : (LinearMap.range (piS X₁ X₂)).comap (LinearMap.toSpanSingleton R _ t) = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      have h2 : (2 : R) ∈ m := hle (by
        change (2 : R) • t ∈ LinearMap.range (piS X₁ X₂)
        refine ⟨((X₁.α.rTensor L₂) t, 0), ?_⟩
        rw [piS, LinearMap.coprod_apply, map_zero, add_zero, ← LinearMap.comp_apply,
          ← LinearMap.rTensor_comp, show X₁.π ∘ₗ X₁.α = (2 : R) • LinearMap.id from
          LinearMap.ext X₁.π_α, LinearMap.rTensor_smul, LinearMap.smul_apply,
          LinearMap.rTensor_id, LinearMap.id_apply])
      rcases h m hm h2 with hg | hg
      · obtain ⟨s, hs, hl⟩ := hg.exists_smul
        obtain ⟨w, hw⟩ := smul_eq_tmul (L₂ := L₂) hl t
        exact hs (hle (show s • t ∈ LinearMap.range (piS X₁ X₂) from
          ⟨(x₁ ⊗ₜ w, 0), by rw [piS_right, hw]⟩))
      · obtain ⟨s, hs, hl⟩ := hg.exists_smul
        obtain ⟨w, hw⟩ := smul_eq_tmul (L₂ := L₁) hl (TensorProduct.comm R L₁ L₂ t)
        refine hs (hle (show s • t ∈ LinearMap.range (piS X₁ X₂) from ⟨(0, w ⊗ₜ x₂), ?_⟩))
        apply (TensorProduct.comm R L₁ L₂).injective
        rw [piS_left, map_smul, hw, TensorProduct.comm_tmul]
    have h1 : (1 : R) • t ∈ LinearMap.range (piS X₁ X₂) := (Ideal.eq_top_iff_one _).1 hJ
    rwa [one_smul] at h1

/-! ### Pages 83 to 85: the coinvariants -/

/-- `E₁ ⊗ E₂ / σ₁ ⊗ σ₂`: the quotient by `Im(σ₁ ⊗ σ₂ − id)`. -/
abbrev Coinv (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) :=
  (E₁ ⊗[R] E₂) ⧸ LinearMap.range (map (sigma X₁) (sigma X₂) - LinearMap.id)

lemma starV_left (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) (l : L₁) (x : E₂) :
    starV X₁ X₂ (X₁.α l ⊗ₜ x) = inclV X₁ X₂ (l ⊗ₜ X₂.π x) := by
  have h := LinearMap.congr_fun (starV_comp_jS X₁ X₂) (0, l ⊗ₜ x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, piS_left] at h
  rw [← h]
  simp [jS]

lemma starV_right (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) (x : E₁) (l : L₂) :
    starV X₁ X₂ (x ⊗ₜ X₂.α l) = inclV X₁ X₂ (X₁.π x ⊗ₜ l) := by
  have h := LinearMap.congr_fun (starV_comp_jS X₁ X₂) (x ⊗ₜ l, 0)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, piS_right] at h
  rw [← h]
  simp [jS]

/-- **Page 82**: the kernel contains the `x̄₁ ⊗ x̄₂ − x₁ ⊗ x₂`; that is `x̄₁ * x̄₂ = x₁ * x₂`
(page 81). -/
@[montpellier "84, 81, 82"]
theorem starV_sigma (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R)
    (z : E₁ ⊗[R] E₂) : starV X₁ X₂ (map (sigma X₁) (sigma X₂) z) = starV X₁ X₂ z := by
  revert z
  refine LinearMap.congr_fun (f := starV X₁ X₂ ∘ₗ map (sigma X₁) (sigma X₂))
    (TensorProduct.ext' fun x y => ?_)
  rw [LinearMap.comp_apply, map_tmul, sigma_apply, sigma_apply, sub_tmul, tmul_sub, tmul_sub,
    map_sub, map_sub, map_sub, starV_left, starV_left, starV_right, X₂.π_α, tmul_smul, map_smul,
    two_smul]
  abel

lemma psi_alpha (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) (t : L₁ ⊗[R] L₂) :
    map X₁.ψ X₂.ψ (map X₁.α X₂.α t) = 0 := by
  revert t
  refine LinearMap.congr_fun (f := map X₁.ψ X₂.ψ ∘ₗ map X₁.α X₂.α) (g := 0)
    (TensorProduct.ext' fun x y => ?_)
  simp

lemma starV_alpha (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) (t : L₁ ⊗[R] L₂) :
    starV X₁ X₂ (map X₁.α X₂.α t) = inclV X₁ X₂ (χ • t) := by
  revert t
  refine LinearMap.congr_fun (f := starV X₁ X₂ ∘ₗ map X₁.α X₂.α) (g := inclV X₁ X₂ ∘ₗ
    (χ • LinearMap.id)) (TensorProduct.ext' fun x y => ?_)
  rw [LinearMap.comp_apply, map_tmul, starV_left, X₂.π_α, tmul_smul]
  rfl

/-- The induced map `E₁ ⊗ E₂ / σ₁ ⊗ σ₂ → E₁ * E₂`. -/
noncomputable def coinvToStar (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R) :
    Coinv X₁ X₂ →ₗ[R] Vee X₁ X₂ :=
  Submodule.liftQ _ (starV X₁ X₂) (by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, starV_sigma, LinearMap.id_apply, sub_self])

/-- The computation of pages 84 and 85, for modules of any rank. `A`, `B`, `C` are
`u₁ ↦ u₁ ⊗ x₂`, `u₂ ↦ x₁ ⊗ u₂` and `L₁ ⊗ L₂ → E₁ ⊗ E₂`, modulo the three sorts of elements of
page 84; near a point where `b₁` is a basis of `L₁`, the kernel of `*` is killed. -/
lemma core {P : Type u} [AddCommGroup P] [Module R P] (A : L₁ →ₗ[R] P) (B : L₂ →ₗ[R] P)
    (C : L₁ ⊗[R] L₂ →ₗ[R] P) {b₁ : L₁} {b₂ : L₂}
    (hB : ∀ l, (2 : R) • B l = C (b₁ ⊗ₜ l)) (hAB : A b₁ + B b₂ = C (b₁ ⊗ₜ b₂))
    {l₁ : L₁} {l₂ : L₂} {t : L₁ ⊗[R] L₂} (h : l₁ ⊗ₜ b₂ + b₁ ⊗ₜ l₂ + (2 : R) • t = 0)
    {p : Ideal R} [hp : p.IsPrime] (hb : LocBasis b₁ p) :
    ∃ r ∉ p, r • (A l₁ + B l₂ + C t) = 0 := by
  obtain ⟨s, hs, hl, f, hf⟩ := hb
  set e := f b₁
  obtain ⟨c, hc⟩ := hl l₁
  let F : L₁ ⊗[R] L₂ →ₗ[R] L₂ := (TensorProduct.lid R L₂).toLinearMap ∘ₗ f.rTensor L₂
  have hF : ∀ x y, F (x ⊗ₜ y) = f x • y := fun x y => by simp [F]
  obtain ⟨l', hl'⟩ : ∃ l', l' = s • l₂ - c • b₂ := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t', t' = s • t + c • (b₁ ⊗ₜ[R] b₂) := ⟨_, rfl⟩
  have h1 : s • (A l₁ + B l₂ + C t) = B l' + C t' := by
    have hA' : s • A l₁ = c • C (b₁ ⊗ₜ b₂) - c • B b₂ := by
      rw [← map_smul, hc, map_smul, ← hAB, smul_add, add_sub_cancel_right]
    rw [hl', ht', smul_add, smul_add, hA', map_sub, map_add, map_smul, map_smul, map_smul,
      map_smul]
    abel
  have h2 : b₁ ⊗ₜ l' + (2 : R) • t' = 0 := by
    have h' := congrArg (s • ·) h
    simp only [smul_add, smul_zero, smul_tmul', hc] at h'
    rw [← h', hl', ht', tmul_sub, tmul_smul, tmul_smul, ← smul_tmul', ← smul_tmul']
    module
  obtain ⟨w, hw⟩ : ∃ w, w = F t' := ⟨_, rfl⟩
  have h3 : e • l' = -((2 : R) • w) := by
    have h' := congrArg F h2
    rw [map_add, map_zero, map_smul, hF, ← hw] at h'
    exact eq_neg_of_add_eq_zero_left h'
  obtain ⟨t'', ht''⟩ : ∃ t'', t'' = e • t' - b₁ ⊗ₜ[R] w := ⟨_, rfl⟩
  have h4 : e • (B l' + C t') = C t'' := by
    rw [smul_add, ← map_smul B, h3, map_neg, map_smul, hB, ht'', map_sub, map_smul]
    abel
  have h5 : (2 : R) • t'' = 0 := by
    have h' := congrArg (e • ·) h2
    simp only [smul_add, smul_zero, ← tmul_smul, h3, tmul_neg] at h'
    rw [← h', ht'', tmul_smul]
    module
  obtain ⟨w', hw'⟩ := smul_eq_tmul (L₂ := L₂) hl t''
  have h6 : (2 : R) • e • w' = 0 := by
    rw [← hF, ← map_smul, ← hw', smul_comm, h5, smul_zero, map_zero]
  have h7 : (e * s) • C t'' = 0 := by
    rw [mul_smul, ← map_smul, hw', ← map_smul, ← tmul_smul, ← hB, ← map_smul, h6, map_zero]
  refine ⟨(e * s) * (e * s), fun hm => ?_, ?_⟩
  · exact ((hp.mem_or_mem hm).elim id id |> hp.mem_or_mem).elim hf hs
  · have h8 : (e * s) • (A l₁ + B l₂ + C t) = C t'' := by rw [mul_smul, h1, h4]
    rw [mul_smul, h8, h7]

/-- In terms of `x₁`, `x₂`, `E₁ ⊗ E₂ = 𝒪·x₁ ⊗ x₂ + L₁ ⊗ x₂ + x₁ ⊗ L₂ + L₁ ⊗ L₂` (page 84). -/
lemma decomp (X₁ : ChiSplit χ L₁ E₁ R) (X₂ : ChiSplit χ L₂ E₂ R) {x₁ : E₁} {x₂ : E₂}
    (hx₁ : X₁.ψ x₁ = 1) (hx₂ : X₂.ψ x₂ = 1) (z : E₁ ⊗[R] E₂) :
    ∃ (r : R) (l₁ : L₁) (l₂ : L₂) (t : L₁ ⊗[R] L₂),
      z = r • (x₁ ⊗ₜ x₂) + X₁.α l₁ ⊗ₜ x₂ + x₁ ⊗ₜ X₂.α l₂ + map X₁.α X₂.α t := by
  induction z using TensorProduct.inductionOn with
  | tmul y₁ y₂ =>
    obtain ⟨l₁, hl₁⟩ := (X₁.exact (y₁ - X₁.ψ y₁ • x₁)).1 (by simp [hx₁])
    obtain ⟨l₂, hl₂⟩ := (X₂.exact (y₂ - X₂.ψ y₂ • x₂)).1 (by simp [hx₂])
    refine ⟨X₁.ψ y₁ * X₂.ψ y₂, X₂.ψ y₂ • l₁, X₁.ψ y₁ • l₂, l₁ ⊗ₜ l₂, ?_⟩
    rw [map_tmul, map_smul, map_smul, hl₁, hl₂]
    simp only [tmul_sub, sub_tmul, ← smul_tmul', tmul_smul]
    module
  | add z z' hz hz' =>
    obtain ⟨r, l₁, l₂, t, rfl⟩ := hz
    obtain ⟨r', l₁', l₂', t', rfl⟩ := hz'
    refine ⟨r + r', l₁ + l₁', l₂ + l₂', t + t', ?_⟩
    rw [map_add, map_add, map_add, add_tmul, tmul_add, add_smul]
    abel

/-- **Pages 83 to 85, b) follows from a)**, any rank: if at each point of `V(2)` `b₁` is a basis of
`L₁` or `b₂` a basis of `L₂` (near the point), the kernel of `E₁ ⊗ E₂ → E₁ * E₂` is
`Im(σ₁ ⊗ σ₂ − id)`. -/
theorem coinvToStar_injective (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R)
    (h₁ : Function.Injective X₁.α) (h₂ : Function.Injective X₂.α)
    {x₁ : E₁} {x₂ : E₂} (hx₁ : X₁.ψ x₁ = 1) (hx₂ : X₂.ψ x₂ = 1)
    (h : ∀ m : Ideal R, m.IsMaximal → 2 ∈ m →
      LocBasis (X₁.π x₁) m ∨ LocBasis (X₂.π x₂) m) :
    Function.Injective (coinvToStar X₁ X₂) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  let q : E₁ ⊗[R] E₂ →ₗ[R] Coinv X₁ X₂ := Submodule.mkQ _
  have hq : ∀ z, q (map (sigma X₁) (sigma X₂) z) = q z := fun z =>
    (Submodule.Quotient.eq _).2 ⟨z, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z, q z = v := Submodule.mkQ_surjective _ v
  have hz : starV X₁ X₂ z = 0 := hv
  set b₁ := X₁.π x₁ with hb₁
  set b₂ := X₂.π x₂ with hb₂
  obtain ⟨r, l₁, l₂, t, rfl⟩ := decomp X₁ X₂ hx₁ hx₂ z
  have hr : r = 0 := by
    have h' := congrArg (LinearMap.mul' R R ∘ₗ psiV X₁ X₂) hz
    simpa [hx₁, hx₂, psi_alpha] using h'
  subst hr
  rw [zero_smul, zero_add] at hz ⊢
  have hk : l₁ ⊗ₜ b₂ + b₁ ⊗ₜ l₂ + (2 : R) • t = 0 := by
    apply inclV_injective X₁ X₂ (univInj_of_injective X₁ h₁) (univInj_of_injective X₂ h₂)
    rw [map_zero, map_add, map_add, ← starV_left, ← starV_right, ← starV_alpha, ← map_add,
      ← map_add, hz]
  let A : L₁ →ₗ[R] Coinv X₁ X₂ := q ∘ₗ (TensorProduct.mk R E₁ E₂).flip x₂ ∘ₗ X₁.α
  let B : L₂ →ₗ[R] Coinv X₁ X₂ := q ∘ₗ TensorProduct.mk R E₁ E₂ x₁ ∘ₗ X₂.α
  let C : L₁ ⊗[R] L₂ →ₗ[R] Coinv X₁ X₂ := q ∘ₗ map X₁.α X₂.α
  have hz' : q (X₁.α l₁ ⊗ₜ x₂ + x₁ ⊗ₜ X₂.α l₂ + map X₁.α X₂.α t) = A l₁ + B l₂ + C t := by
    rw [map_add, map_add]
    rfl
  have hA : ∀ l, (2 : R) • A l = C (l ⊗ₜ b₂) := fun l => by
    have h' := hq (X₁.α l ⊗ₜ x₂)
    rw [map_tmul, sigma_α, sigma_apply, neg_tmul, tmul_sub, neg_sub, map_sub,
      sub_eq_iff_eq_add] at h'
    rw [two_smul]
    exact h'.symm
  have hB : ∀ l, (2 : R) • B l = C (b₁ ⊗ₜ l) := fun l => by
    have h' := hq (x₁ ⊗ₜ X₂.α l)
    rw [map_tmul, sigma_α, sigma_apply, tmul_neg, sub_tmul, neg_sub, map_sub,
      sub_eq_iff_eq_add] at h'
    rw [two_smul]
    exact h'.symm
  have hAB : A b₁ + B b₂ = C (b₁ ⊗ₜ b₂) := by
    have h' := hq (x₁ ⊗ₜ x₂)
    rw [map_tmul, sigma_apply, sigma_apply, sub_tmul, tmul_sub, tmul_sub, map_sub, map_sub,
      map_sub] at h'
    change q (X₁.α b₁ ⊗ₜ x₂) + q (x₁ ⊗ₜ X₂.α b₂) = q (X₁.α b₁ ⊗ₜ X₂.α b₂)
    rw [← sub_eq_zero] at h' ⊢
    rw [← neg_eq_zero, ← h']
    abel
  have hJ : LinearMap.ker (LinearMap.toSpanSingleton R _ (A l₁ + B l₂ + C t)) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have h2 : (2 : R) ∈ m := hle (by
      change (2 : R) • (A l₁ + B l₂ + C t) = 0
      rw [smul_add, smul_add, hA, hB, ← map_smul, ← map_add, ← map_add, hk, map_zero])
    rcases h m hm h2 with hb | hb
    · obtain ⟨r, hr, h0⟩ := core A B C hB hAB hk hb
      exact hr (hle h0)
    · obtain ⟨r, hr, h0⟩ := core B A (C ∘ₗ (TensorProduct.comm R L₂ L₁).toLinearMap)
        (b₁ := b₂) (b₂ := b₁) (l₁ := l₂) (l₂ := l₁) (t := TensorProduct.comm R L₁ L₂ t)
        (fun l => by simpa using hA l)
        (by rw [add_comm, hAB]; simp)
        (by
          have h' := congrArg (TensorProduct.comm R L₁ L₂) hk
          rw [map_add, map_add, map_smul, map_zero, comm_tmul, comm_tmul,
            add_comm (b₂ ⊗ₜ[R] l₁)] at h'
          exact h') hb
      refine hr (hle ?_)
      change r • (A l₁ + B l₂ + C t) = 0
      rw [← h0, add_comm (A l₁)]
      congr 2
      simp
  have h1 : (1 : R) • (A l₁ + B l₂ + C t) = 0 := (Ideal.eq_top_iff_one _).1 hJ
  rw [hz', ← one_smul R (A l₁ + B l₂ + C t), h1]

/-- **Proposition of page 85**, `L₁`, `L₂` projective of finite type and of rank `≥ 1` at each
point (`𝔪Lᵢ ≠ Lᵢ`): `E₁ ⊗ E₂ / σ₁ ⊗ σ₂ → E₁ * E₂` is an isomorphism iff at each closed point of
`X₀ = V(2)`, `T₁` generates the fibre of `L₁` or `T₂` that of `L₂` (over `X₀`, `Tᵢ = −bᵢ`,
`bᵢ = πᵢ(xᵢ)`). The page has « loc. libres de type fini » and no condition on the rank; his proof
supposes `L₁` invertible. Rank `0` must be excluded: `prop85_rank_zero`. -/
@[montpellier "84, 83, 84, 85"]
theorem coinvToStar_bijective_iff [Module.Finite R L₁] [Module.Finite R L₂]
    [Module.Projective R L₁] [Module.Projective R L₂]
    (hn₁ : ∀ m : Ideal R, m.IsMaximal → m • (⊤ : Submodule R L₁) ≠ ⊤)
    (hn₂ : ∀ m : Ideal R, m.IsMaximal → m • (⊤ : Submodule R L₂) ≠ ⊤)
    (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R)
    (h₁ : Function.Injective X₁.α) (h₂ : Function.Injective X₂.α)
    {x₁ : E₁} {x₂ : E₂} (hx₁ : X₁.ψ x₁ = 1) (hx₂ : X₂.ψ x₂ = 1) :
    Function.Bijective (coinvToStar X₁ X₂) ↔ ∀ m : Ideal R, m.IsMaximal → 2 ∈ m →
      GenFibre (X₁.π x₁) m ∨ GenFibre (X₂.π x₂) m := by
  have hs := starV_surjective_iff X₁ X₂ h₁ h₂ hx₁ hx₂
  constructor
  · refine fun h => hs.1 fun v => ?_
    obtain ⟨w, hw⟩ := h.2 v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
    exact ⟨z, hw⟩
  · intro h
    refine ⟨coinvToStar_injective X₁ X₂ h₁ h₂ hx₁ hx₂ fun m hm h2 => ?_, fun v => ?_⟩
    · exact (h m hm h2).imp (fun g => g.locBasis (hn₁ m hm)) fun g => g.locBasis (hn₂ m hm)
    · obtain ⟨z, hz⟩ := hs.2 h v
      exact ⟨Submodule.Quotient.mk z, hz⟩

/-- The extension with a splitting: `E = 𝒪 ⊕ L`, `π(r, l) = rb + χl`, `T = ϖ(1) = (χ, −b)`. -/
def splitExt (χ : R) (b : L) : ChiSplit χ L (R × L) R where
  α := LinearMap.inr R R L
  ψ := LinearMap.fst R R L
  π := LinearMap.coprod (LinearMap.toSpanSingleton R L b) (χ • LinearMap.id)
  ϖ := LinearMap.prod (χ • LinearMap.id) (-LinearMap.toSpanSingleton R L b)
  exact := fun x => ⟨fun h => ⟨x.2, Prod.ext h.symm rfl⟩, by rintro ⟨t, rfl⟩; rfl⟩
  surj := fun m => ⟨(m, 0), rfl⟩
  rel := fun x => Prod.ext (by simp) (by simp)
  π_α := fun t => by simp
  ψ_ϖ := fun m => by simp

/-- **The Proposition of page 85 needs rank `≥ 1`**: over `𝔽₂`, `L₁ = 0`, `L₂ = 𝔽₂`,
`T₁ = 0`, `T₂ = 0`. `L₁` is free of finite type and `T₁` generates it, but
`E₁ ⊗ E₂ / σ₁ ⊗ σ₂ → E₁ * E₂` is not injective. -/
@[montpellier "84, 85"]
theorem prop85_rank_zero :
    let X₁ := splitExt (2 : ZMod 2) (0 : PUnit.{1})
    let X₂ := splitExt (2 : ZMod 2) (0 : ZMod 2)
    (∀ m : Ideal (ZMod 2), GenFibre (X₁.π (1, 0)) m) ∧
      ¬ Function.Injective (coinvToStar X₁ X₂) := by
  intro X₁ X₂
  refine ⟨fun m l _ => by rw [Subsingleton.elim l 0]; exact Submodule.zero_mem _, fun h => ?_⟩
  have hs₁ : sigma X₁ = LinearMap.id := LinearMap.ext fun x => by
    rw [sigma_apply, Subsingleton.elim (X₁.π x) 0, map_zero, sub_zero, LinearMap.id_apply]
  have hs₂ : sigma X₂ = LinearMap.id := LinearMap.ext fun x => by
    have h0 : X₂.π x = 0 := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [X₂, splitExt, h2]
    rw [sigma_apply, h0, map_zero, sub_zero, LinearMap.id_apply]
  let z : (ZMod 2 × PUnit.{1}) ⊗[ZMod 2] (ZMod 2 × ZMod 2) := (1, 0) ⊗ₜ X₂.α 1
  have hz : starV X₁ X₂ z = 0 := by
    rw [starV_right, Subsingleton.elim (X₁.π _) 0, zero_tmul, map_zero]
  have hz0 : (Submodule.Quotient.mk z : Coinv X₁ X₂) = 0 := h (hz.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz0
  rw [hs₁, hs₂, map_id, sub_self, LinearMap.zero_apply] at hy
  have h1 := congrArg (LinearMap.mul' (ZMod 2) (ZMod 2) ∘ₗ
    map (LinearMap.fst _ _ _) (LinearMap.snd _ _ _)) hy
  rw [map_zero] at h1
  have h2 : (0 : ZMod 2) = 1 * 1 := h1
  exact absurd h2 (by decide)

/-! ### Page 85, the parenthesis: `L₁`, `L₂` invertible -/

/-- An invertible module has non-zero fibres. -/
lemma invertible_fibre [Module.Invertible R L] (m : Ideal R) (hm : m.IsMaximal) :
    m • (⊤ : Submodule R L) ≠ ⊤ := by
  intro h
  obtain ⟨r, hr, h'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (⊤ : Submodule R L) (Module.Finite.fg_top) h.ge
  have hr0 : r = 0 := eq_of_smul_eq_smul (α := L) fun l => by rw [h' l trivial, zero_smul]
  refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
  simpa [hr0] using m.neg_mem hr

/-- For `L` invertible, `b` generates the fibre at `𝔪` iff some linear form of `b` is outside
`𝔪`. -/
lemma genFibre_iff_form [Module.Invertible R L] (b : L) (m : Ideal R) [hm : m.IsMaximal] :
    GenFibre b m ↔ ∃ f : L →ₗ[R] R, f b ∉ m := by
  constructor
  · intro h
    obtain ⟨-, -, -, h'⟩ := h.locBasis (invertible_fibre m hm)
    exact h'
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective R L).2
      ((LinearMap.toSpanSingleton R L b) ∘ₗ f)
    have hc' : ∀ l, c • l = f l • b := LinearMap.congr_fun hc
    refine genFibre_of_smul (s := c) (fun hcm => hf ?_) fun l => ⟨f l, hc' l⟩
    have h1 := congrArg f (hc' b)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    exact (hm.isPrime.mem_or_mem (h1 ▸ m.mul_mem_right _ hcm : f b * f b ∈ m)).elim id id

/-- **Page 85, the parenthesis**: for `L₁`, `L₂` invertible the condition is
`2𝒪 + b₁L₁^∨ + b₂L₂^∨ = 𝒪`. -/
@[montpellier "84, 85"]
theorem genFibre_iff_sup [Module.Invertible R L₁] [Module.Invertible R L₂] (b₁ : L₁) (b₂ : L₂) :
    (∀ m : Ideal R, m.IsMaximal → 2 ∈ m → GenFibre b₁ m ∨ GenFibre b₂ m) ↔
      Ideal.span {(2 : R)} ⊔ LinearMap.range (Module.Dual.eval R L₁ b₁) ⊔
        LinearMap.range (Module.Dual.eval R L₂ b₂) = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨hle', h₂⟩ := sup_le_iff.1 hle
    obtain ⟨h0, h₁⟩ := sup_le_iff.1 hle'
    rcases h m hm ((Ideal.span_singleton_le_iff_mem _).1 h0) with hg | hg
    · obtain ⟨f, hf⟩ := (genFibre_iff_form b₁ m).1 hg
      exact hf (h₁ ⟨f, rfl⟩)
    · obtain ⟨f, hf⟩ := (genFibre_iff_form b₂ m).1 hg
      exact hf (h₂ ⟨f, rfl⟩)
  · intro h m hm h2
    by_contra! hc
    rw [genFibre_iff_form, genFibre_iff_form] at hc
    push Not at hc
    refine hm.ne_top (top_le_iff.1 (h.ge.trans (sup_le (sup_le ?_ ?_) ?_)))
    · exact (Ideal.span_singleton_le_iff_mem _).2 h2
    · rintro _ ⟨f, rfl⟩
      exact hc.1 f
    · rintro _ ⟨f, rfl⟩
      exact hc.2 f

/-! ### Page 86, the corollary -/

/-- **Corollary of page 86**: `E₁ ⊗ E₂ / σ₁ ⊗ σ₂ ≃ E₁ * E₂` iff, for every module `M`,
`Hom(E₁ * E₂, M) → Hom(E₁ ⊗ E₂, M)^σ` is bijective. With `coinvToStar_bijective_iff`, the
condition of page 85 is necessary and sufficient for this. -/
@[montpellier "84, 86"]
theorem coinvToStar_bijective_iff_hom (X₁ : ChiSplit (2 : R) L₁ E₁ R)
    (X₂ : ChiSplit (2 : R) L₂ E₂ R) :
    Function.Bijective (coinvToStar X₁ X₂) ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] (g : E₁ ⊗[R] E₂ →ₗ[R] M),
        g ∘ₗ map (sigma X₁) (sigma X₂) = g → ∃! h : Vee X₁ X₂ →ₗ[R] M, h ∘ₗ starV X₁ X₂ = g := by
  constructor
  · intro hb M _ _ g hg
    let e := LinearEquiv.ofBijective _ hb
    have hle : LinearMap.range (map (sigma X₁) (sigma X₂) - LinearMap.id) ≤ LinearMap.ker g := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply, sub_eq_zero]
      exact LinearMap.congr_fun hg z
    have he : ∀ z, e.symm (starV X₁ X₂ z) = Submodule.Quotient.mk z := fun z =>
      (LinearEquiv.symm_apply_eq e).2 rfl
    refine ⟨Submodule.liftQ _ g hle ∘ₗ e.symm.toLinearMap, LinearMap.ext fun z => ?_, ?_⟩
    · change Submodule.liftQ _ g hle (e.symm (starV X₁ X₂ z)) = g z
      rw [he]
      rfl
    · intro h hh
      refine LinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := e.surjective v
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
      change h (starV X₁ X₂ z) = Submodule.liftQ _ g hle (e.symm (e _))
      rw [e.symm_apply_apply]
      exact LinearMap.congr_fun hh z
  · intro h
    constructor
    · obtain ⟨k, hk, -⟩ := h (Coinv X₁ X₂) (Submodule.mkQ _) (LinearMap.ext fun z =>
        (Submodule.Quotient.eq _).2 ⟨z, rfl⟩)
      refine Function.LeftInverse.injective (g := k) fun w => ?_
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
      exact LinearMap.congr_fun hk z
    · have hu := (h (Vee X₁ X₂ ⧸ LinearMap.range (starV X₁ X₂)) 0 (LinearMap.zero_comp _)).unique
        (y₁ := Submodule.mkQ _) (y₂ := 0)
        (LinearMap.ext fun z => (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩)
        (LinearMap.zero_comp _)
      intro v
      obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hu v)
      exact ⟨Submodule.Quotient.mk z, hz⟩

/-- `𝒜 = (E₁ * E₂)^∨ → (E₁ ⊗ E₂)^∨` is injective with image the invariants of `σ₁ ⊗ σ₂`. -/
def DualIso (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R) : Prop :=
  Function.Injective (starV X₁ X₂).dualMap ∧ ∀ g : E₁ ⊗[R] E₂ →ₗ[R] R,
    g ∘ₗ map (sigma X₁) (sigma X₂) = g ↔ g ∈ LinearMap.range (starV X₁ X₂).dualMap

/-- The case `M = 𝒪` of the corollary. -/
lemma dualIso_of_bijective (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R)
    (h : Function.Bijective (coinvToStar X₁ X₂)) : DualIso X₁ X₂ := by
  have h' := (coinvToStar_bijective_iff_hom X₁ X₂).1 h R
  refine ⟨LinearMap.dualMap_injective_of_surjective fun v => ?_, fun g => ⟨fun hg => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := h.2 v
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
    exact ⟨z, hw⟩
  · obtain ⟨k, hk, -⟩ := h' g hg
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact LinearMap.ext fun z => congrArg k (starV_sigma X₁ X₂ z)

/-- `E ≃ 𝒪 ⊕ L`, so `E` is projective of finite type if `L` is. -/
lemma finite_projective [Module.Finite R L] [Module.Projective R L] (X : ChiSplit χ L E R)
    (h : Function.Injective X.α) : Module.Finite R E ∧ Module.Projective R E := by
  obtain ⟨x, hx⟩ := X.surj 1
  let e : (R × L) →ₗ[R] E := LinearMap.coprod (LinearMap.toSpanSingleton R E x) X.α
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨r, l⟩ h0 => ?_, fun y => ?_⟩
    · have h0' : r • x + X.α l = 0 := by simpa [e] using h0
      have hr : r = 0 := by simpa [hx] using congrArg X.ψ h0'
      subst hr
      rw [zero_smul, zero_add] at h0'
      exact Prod.ext rfl (h (h0'.trans (map_zero _).symm))
    · obtain ⟨l, hl⟩ := (X.exact (y - X.ψ y • x)).1 (by simp [hx])
      exact ⟨(X.ψ y, l), by simp [e, hl]⟩
  exact ⟨Module.Finite.equiv (LinearEquiv.ofBijective e he),
    Module.Projective.of_equiv (LinearEquiv.ofBijective e he)⟩

/-- **Page 86**, « `𝒜 ≃ (𝒜₁ ⊗ 𝒜₂)^{σ₁^∨ ⊗ σ₂^∨}` »: with `𝒜ᵢ = Eᵢ^∨`, `𝒜 = (E₁ * E₂)^∨` and
`𝒜 → 𝒜₁ ⊗ 𝒜₂` the dual of `E₁ ⊗ E₂ → E₁ * E₂`, `DualIso` says that it is injective with image
the invariants. -/
@[montpellier "84, 86"]
theorem dualIso_iff_algebra [Module.Finite R E₁] [Module.Finite R E₂]
    [Module.Projective R E₁] [Module.Projective R E₂]
    (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R) :
    DualIso X₁ X₂ ↔
      Function.Injective ((dualDistribEquiv R E₁ E₂).symm.toLinearMap ∘ₗ (starV X₁ X₂).dualMap) ∧
      ∀ a : Module.Dual R E₁ ⊗[R] Module.Dual R E₂,
        map (sigma X₁).dualMap (sigma X₂).dualMap a = a ↔
          a ∈ LinearMap.range
            ((dualDistribEquiv R E₁ E₂).symm.toLinearMap ∘ₗ (starV X₁ X₂).dualMap) := by
  have hd : ∀ a, dualDistribEquiv R E₁ E₂ (map (sigma X₁).dualMap (sigma X₂).dualMap a) =
      dualDistribEquiv R E₁ E₂ a ∘ₗ map (sigma X₁) (sigma X₂) := by
    intro a
    have h0 : ∀ b, dualDistribEquiv R E₁ E₂ b = dualDistrib R E₁ E₂ b :=
      LinearMap.congr_fun toLinearMap_dualDistribEquiv
    rw [h0, h0]
    induction a using TensorProduct.inductionOn with
    | tmul f g =>
      refine TensorProduct.ext' fun x y => ?_
      simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, LinearMap.add_comp]
  have hinj : Function.Injective (dualDistribEquiv R E₁ E₂).symm.toLinearMap :=
    (dualDistribEquiv R E₁ E₂).symm.injective
  have hr : ∀ a, a ∈ LinearMap.range
      ((dualDistribEquiv R E₁ E₂).symm.toLinearMap ∘ₗ (starV X₁ X₂).dualMap) ↔
      dualDistribEquiv R E₁ E₂ a ∈ LinearMap.range (starV X₁ X₂).dualMap := fun a =>
    exists_congr fun k => (dualDistribEquiv R E₁ E₂).symm_apply_eq
  refine and_congr ?_ ⟨fun h a => ?_, fun h g => ?_⟩
  · rw [LinearMap.coe_comp, hinj.of_comp_iff]
  · rw [hr, ← h, ← hd, (dualDistribEquiv R E₁ E₂).injective.eq_iff]
  · obtain ⟨a, rfl⟩ := (dualDistribEquiv R E₁ E₂).surjective g
    rw [← hd, (dualDistribEquiv R E₁ E₂).injective.eq_iff, h, hr]

/-! ### Page 86, « et inversement … après changement de base » -/

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The base change of an extension of `𝒪` with its `2`-trivialisation. -/
noncomputable def baseChange (X : ChiSplit (2 : R) L E R) :
    ChiSplit (2 : S) (S ⊗[R] L) (S ⊗[R] E) S where
  α := X.α.baseChange S
  ψ := (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ X.ψ.baseChange S
  π := X.π.baseChange S
  ϖ := X.ϖ.baseChange S ∘ₗ (AlgebraTensorModule.rid R S S).symm.toLinearMap
  exact := fun z => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff]
    exact lTensor_exact S X.exact X.surj z
  surj := (AlgebraTensorModule.rid R S S).surjective.comp (LinearMap.lTensor_surjective S X.surj)
  rel := fun z => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, ← tmul_add, X.rel, two_smul, two_smul, tmul_add]
    | add a b ha hb =>
      simp only [map_add, smul_add] at ha hb ⊢
      rw [← ha, ← hb]
      abel
  π_α := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, X.π_α, two_smul, two_smul,
        tmul_add]
    | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
  ψ_ϖ := fun a => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      AlgebraTensorModule.rid_symm_apply,
      LinearMap.baseChange_tmul, X.ψ_ϖ]
    rw [AlgebraTensorModule.rid_tmul, smul_assoc, one_smul, two_smul, two_smul]

variable {S} in
lemma LocBasis.baseChange {b : L} {p : Ideal S} (h : LocBasis b (p.comap (algebraMap R S))) :
    LocBasis ((1 : S) ⊗ₜ[R] b) p := by
  obtain ⟨s, hs, hl, f, hf⟩ := h
  refine ⟨algebraMap R S s, hs, fun z => ?_,
    (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ f.baseChange S, ?_⟩
  · induction z using TensorProduct.inductionOn with
    | tmul a l =>
      obtain ⟨c, hc⟩ := hl l
      refine ⟨c • a, ?_⟩
      rw [algebraMap_smul, ← tmul_smul, hc, tmul_smul, smul_tmul', smul_tmul', smul_eq_mul,
        mul_one]
    | add y z hy hz =>
      obtain ⟨c, hc⟩ := hy
      obtain ⟨d, hd⟩ := hz
      exact ⟨c + d, by rw [smul_add, hc, hd, add_smul]⟩
  · simpa [Algebra.algebraMap_eq_smul_one] using hf

/-- **Corollary of page 86, for `𝒜 → 𝒜₁ ⊗ 𝒜₂`**, `L₁`, `L₂` projective of finite type and of
rank `≥ 1`: `𝒜 ≃ (𝒜₁ ⊗ 𝒜₂)^σ` after every base change iff the condition of page 85 holds
(`DualIso`, see `dualIso_iff_algebra`). Base changes to the residue fields of the points of
`V(2)` are enough for « et inversement ». -/
@[montpellier "84, 86"]
theorem dualIso_baseChange_iff [Module.Finite R L₁] [Module.Finite R L₂]
    [Module.Projective R L₁] [Module.Projective R L₂]
    (hn₁ : ∀ m : Ideal R, m.IsMaximal → m • (⊤ : Submodule R L₁) ≠ ⊤)
    (hn₂ : ∀ m : Ideal R, m.IsMaximal → m • (⊤ : Submodule R L₂) ≠ ⊤)
    (X₁ : ChiSplit (2 : R) L₁ E₁ R) (X₂ : ChiSplit (2 : R) L₂ E₂ R)
    (h₁ : Function.Injective X₁.α) (h₂ : Function.Injective X₂.α)
    {x₁ : E₁} {x₂ : E₂} (hx₁ : X₁.ψ x₁ = 1) (hx₂ : X₂.ψ x₂ = 1) :
    (∀ (S : Type u) [CommRing S] [Algebra R S], DualIso (baseChange S X₁) (baseChange S X₂)) ↔
      ∀ m : Ideal R, m.IsMaximal → 2 ∈ m →
        GenFibre (X₁.π x₁) m ∨ GenFibre (X₂.π x₂) m := by
  have hinj : ∀ (S : Type u) [CommRing S] [Algebra R S],
      Function.Injective (baseChange S X₁).α ∧ Function.Injective (baseChange S X₂).α :=
    fun S _ _ => ⟨(univInj_of_injective X₁ h₁).lTensor S, (univInj_of_injective X₂ h₂).lTensor S⟩
  have hone : ∀ (S : Type u) [CommRing S] [Algebra R S],
      (baseChange S X₁).ψ (1 ⊗ₜ x₁) = 1 ∧ (baseChange S X₂).ψ (1 ⊗ₜ x₂) = 1 := fun S _ _ => by
    simp [baseChange, hx₁, hx₂]
  constructor
  · intro h m hm h2
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    have hs : Function.Surjective (starV (baseChange (R ⧸ m) X₁) (baseChange (R ⧸ m) X₂)) :=
      LinearMap.dualMap_injective_iff.1 (h (R ⧸ m)).1
    have h20 : (2 : R ⧸ m) = 0 := (Ideal.Quotient.eq_zero_iff_mem (I := m)).2 h2
    have h' := (starV_surjective_iff _ _ (hinj (R ⧸ m)).1 (hinj (R ⧸ m)).2
      (hone (R ⧸ m)).1 (hone (R ⧸ m)).2).1 hs ⊥ Ideal.bot_isMaximal (by rw [h20]; exact zero_mem _)
    exact h'.imp (genFibre_of_quot _ m) (genFibre_of_quot _ m)
  · intro h S _ _
    have hb : ∀ p : Ideal S, p.IsMaximal → 2 ∈ p →
        LocBasis ((1 : S) ⊗ₜ[R] X₁.π x₁) p ∨ LocBasis ((1 : S) ⊗ₜ[R] X₂.π x₂) p := by
      intro p hp h2
      have hpr := hp.isPrime
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (p.comap (algebraMap R S))
        (Ideal.IsPrime.ne_top inferInstance)
      have h2' : (2 : R) ∈ m := hle (by rw [Ideal.mem_comap, map_ofNat]; exact h2)
      exact (h m hm h2').imp
        (fun g => ((g.locBasis (hn₁ m hm)).mono hle).baseChange)
        (fun g => ((g.locBasis (hn₂ m hm)).mono hle).baseChange)
    apply dualIso_of_bijective
    refine ⟨coinvToStar_injective _ _ (hinj S).1 (hinj S).2 (hone S).1 (hone S).2 hb, fun v => ?_⟩
    obtain ⟨z, hz⟩ := (starV_surjective_iff _ _ (hinj S).1 (hinj S).2 (hone S).1 (hone S).2).2
      (fun p hp h2 => (hb p hp h2).imp
        (fun ⟨_, hs, hl, _⟩ => genFibre_of_smul hs hl)
        (fun ⟨_, hs, hl, _⟩ => genFibre_of_smul hs hl)) v
    exact ⟨Submodule.Quotient.mk z, hz⟩

end BaseChange

end Grothendieck.Folder84Coinvariants
