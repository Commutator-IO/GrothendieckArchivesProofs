/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import StacksFrontier.AlgebraicGeometry.Morphisms.CoproductImmersion

/-!
# Buffalo, algebraic geometry, part 07: gluing a subscheme along the zeros of a function

Two constructions of schemes, used for the counterexamples on projective morphisms.

Let `π : Q ⟶ T` be a morphism, `σ : D ⟶ Q` a closed immersion and `s` a function on `T`. The
scheme `Attached σ π s` is the closed subscheme of the affine line over `Q` which is the union of
`Q`, embedded by the function `0`, and of `D`, embedded by `σ` and the function `s`. It is finite
over `Q`; over the open set where `s` is invertible it is the disjoint union of `Q` and `D`, and
over the zeros of `s` the scheme `D` is glued to `Q` along `σ`.

The second construction is the gluing of two schemes over the two members of an open covering of
the base, along an identification of the parts over the intersection.

## Main results

* `Buffalo.AG.Part07.exists_glue`: gluing over a covering by two open sets.
* `Buffalo.AG.Part07.isPullback_toImage`: the scheme-theoretic image over an open set above which
  the morphism is a closed immersion.
* `Buffalo.AG.Part07.Attached.isFinite_toBase`, `isPullback_attached`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

section Glue

/-- The gluing of a relative gluing datum, with its properties. -/
theorem exists_glued {S : Scheme.{u}} {𝒰 : S.OpenCover} [Category 𝒰.I₀] [𝒰.LocallyDirected]
    [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀] (d : 𝒰.RelativeGluingData) :
    ∃ (X : Scheme.{u}) (f : X ⟶ S) (b : ∀ i, d.functor.obj i ⟶ X),
      (∀ (i j : 𝒰.I₀) (h : i ⟶ j), d.functor.map h ≫ b j = b i) ∧
      ∀ i, IsPullback (b i) (d.natTrans.app i) f (𝒰.f i) :=
  ⟨d.glued, d.toBase, fun i => colimit.ι d.functor i, fun _ _ h => colimit.w d.functor h,
    fun i => (d.isPullback_natTrans_ι_toBase i).flip⟩

variable {Y U₀ U₁ V : Scheme.{u}} (ι₀ : U₀ ⟶ Y) (ι₁ : U₁ ⟶ Y) (j₀ : V ⟶ U₀) (j₁ : V ⟶ U₁)
  [IsOpenImmersion ι₀] [IsOpenImmersion ι₁]

/-- The three members of a covering by two open sets and their intersection. -/
def chartMap : ∀ i : WalkingSpan, (span j₀ j₁).obj i ⟶ Y
  | none => j₀ ≫ ι₀
  | some WalkingPair.left => ι₀
  | some WalkingPair.right => ι₁

/-- The covering of `Y` by two open sets and their intersection. -/
def chartCover (hj : IsPullback j₀ j₁ ι₀ ι₁)
    (hc : ∀ y : Y, y ∈ Set.range ι₀ ∨ y ∈ Set.range ι₁) : Y.OpenCover where
  I₀ := WalkingSpan
  X i := (span j₀ j₁).obj i
  f i := chartMap ι₀ ι₁ j₀ j₁ i
  mem₀ := by
    have h₀ : IsOpenImmersion j₀ := MorphismProperty.of_isPullback hj.flip ‹_›
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun y => ?_, ?_⟩
    · rcases hc y with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact ⟨WalkingSpan.left, x, hx⟩
      · exact ⟨WalkingSpan.right, x, hx⟩
    · rintro (_ | _ | _)
      · exact inferInstanceAs (IsOpenImmersion (j₀ ≫ ι₀))
      · exact ‹IsOpenImmersion ι₀›
      · exact ‹IsOpenImmersion ι₁›

omit [IsOpenImmersion ι₀] [IsOpenImmersion ι₁] in
/-- The transition morphisms of the covering by two open sets and their intersection. -/
theorem map_chartMap (hj : j₀ ≫ ι₀ = j₁ ≫ ι₁) {i j : WalkingSpan} (f : i ⟶ j) :
    (span j₀ j₁).map f ≫ chartMap ι₀ ι₁ j₀ j₁ j = chartMap ι₀ ι₁ j₀ j₁ i := by
  cases f with
  | id i => exact (congrArg (· ≫ _) ((span j₀ j₁).map_id i)).trans (Category.id_comp _)
  | init j =>
    cases j
    · rfl
    · exact hj.symm

omit [IsOpenImmersion ι₀] [IsOpenImmersion ι₁] in
theorem exists_chart_point (hj : IsPullback j₀ j₁ ι₀ ι₁) (i j : WalkingSpan)
    (x : (span j₀ j₁).obj i) (y : (span j₀ j₁).obj j)
    (h : chartMap ι₀ ι₁ j₀ j₁ i x = chartMap ι₀ ι₁ j₀ j₁ j y) :
    ∃ (k : WalkingSpan) (_ : k ⟶ i) (_ : k ⟶ j) (z : (span j₀ j₁).obj k),
      chartMap ι₀ ι₁ j₀ j₁ k z = chartMap ι₀ ι₁ j₀ j₁ i x := by
  rcases i with _ | _ | _ <;> rcases j with _ | _ | _
  · exact ⟨_, 𝟙 _, 𝟙 _, x, rfl⟩
  · exact ⟨_, 𝟙 _, WalkingSpan.Hom.fst, x, rfl⟩
  · exact ⟨_, 𝟙 _, WalkingSpan.Hom.snd, x, rfl⟩
  · exact ⟨_, WalkingSpan.Hom.fst, 𝟙 _, y, h.symm⟩
  · exact ⟨_, 𝟙 _, 𝟙 _, x, rfl⟩
  · obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hj x y h
    refine ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, ?_⟩
    change (j₀ ≫ ι₀) z = ι₀ x
    rw [Scheme.Hom.comp_apply, hz]
  · exact ⟨_, WalkingSpan.Hom.snd, 𝟙 _, y, h.symm⟩
  · obtain ⟨z, hz, hz'⟩ := Scheme.exists_preimage_of_isPullback hj y x h.symm
    refine ⟨WalkingSpan.zero, WalkingSpan.Hom.snd, WalkingSpan.Hom.fst, z, ?_⟩
    change (j₀ ≫ ι₀) z = ι₁ x
    rw [hj.w, Scheme.Hom.comp_apply, hz']
  · exact ⟨_, 𝟙 _, 𝟙 _, x, rfl⟩

instance (hj : IsPullback j₀ j₁ ι₀ ι₁) (hc : ∀ y : Y, y ∈ Set.range ι₀ ∨ y ∈ Set.range ι₁) :
    Category (chartCover ι₀ ι₁ j₀ j₁ hj hc).I₀ :=
  inferInstanceAs (Category WalkingSpan)

instance (hj : IsPullback j₀ j₁ ι₀ ι₁) (hc : ∀ y : Y, y ∈ Set.range ι₀ ∨ y ∈ Set.range ι₁) :
    Quiver.IsThin (chartCover ι₀ ι₁ j₀ j₁ hj hc).I₀ :=
  inferInstanceAs (Quiver.IsThin (WidePushoutShape WalkingPair))

instance (hj : IsPullback j₀ j₁ ι₀ ι₁) (hc : ∀ y : Y, y ∈ Set.range ι₀ ∨ y ∈ Set.range ι₁) :
    Small.{u} (chartCover ι₀ ι₁ j₀ j₁ hj hc).I₀ :=
  inferInstanceAs (Small.{u} (Option WalkingPair))

/-- The covering by two open sets and their intersection is locally directed. -/
instance chartCoverDirected (hj : IsPullback j₀ j₁ ι₀ ι₁)
    (hc : ∀ y : Y, y ∈ Set.range ι₀ ∨ y ∈ Set.range ι₁) :
    (chartCover ι₀ ι₁ j₀ j₁ hj hc).LocallyDirected where
  trans {_ _} hij := (span j₀ j₁).map hij
  trans_id i := (span j₀ j₁).map_id i
  trans_comp hij hjk := (span j₀ j₁).map_comp hij hjk
  w hij := map_chartMap ι₀ ι₁ j₀ j₁ hj.w hij
  directed {i j} x := by
    let 𝒰 := chartCover ι₀ ι₁ j₀ j₁ hj hc
    have hx : 𝒰.f i (pullback.fst (𝒰.f i) (𝒰.f j) x) =
        𝒰.f j (pullback.snd (𝒰.f i) (𝒰.f j) x) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    obtain ⟨k, fi, fj, z, hz⟩ := exists_chart_point ι₀ ι₁ j₀ j₁ hj i j _ _ hx
    refine ⟨k, fi, fj, z, ?_⟩
    have hop : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    have hop' : IsOpenImmersion (𝒰.f j) := 𝒰.map_prop j
    apply (pullback.fst (𝒰.f i) (𝒰.f j)).injective
    apply (𝒰.f i).injective
    refine Eq.trans ?_ hz
    erw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
    exact congrArg (fun g : (span j₀ j₁).obj k ⟶ Y => g z) (map_chartMap ι₀ ι₁ j₀ j₁ hj.w fi)
  property_trans {i j} hij := by
    let 𝒰 := chartCover ι₀ ι₁ j₀ j₁ hj hc
    have hop : IsOpenImmersion (chartMap ι₀ ι₁ j₀ j₁ i) := 𝒰.map_prop i
    have hop' : IsOpenImmersion (chartMap ι₀ ι₁ j₀ j₁ j) := 𝒰.map_prop j
    have h : IsOpenImmersion ((span j₀ j₁).map hij ≫ chartMap ι₀ ι₁ j₀ j₁ j) := by
      rwa [map_chartMap ι₀ ι₁ j₀ j₁ hj.w hij]
    exact @IsOpenImmersion.of_comp _ _ _ _ _ hop' h

variable {X₀ X₁ W : Scheme.{u}} {ι₀ ι₁ j₀ j₁}

/-- Two schemes over the two members of an open covering, identified over the intersection, are
glued to a scheme over the base. -/
theorem exists_glue (hj : IsPullback j₀ j₁ ι₀ ι₁)
    (hc : ∀ y : Y, y ∈ Set.range ι₀ ∨ y ∈ Set.range ι₁)
    {p₀ : X₀ ⟶ U₀} {p₁ : X₁ ⟶ U₁} {p : W ⟶ V} {a₀ : W ⟶ X₀} {a₁ : W ⟶ X₁}
    (h₀ : IsPullback a₀ p p₀ j₀) (h₁ : IsPullback a₁ p p₁ j₁) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Y) (b₀ : X₀ ⟶ X) (b₁ : X₁ ⟶ X), a₀ ≫ b₀ = a₁ ≫ b₁ ∧
      IsPullback b₀ p₀ f ι₀ ∧ IsPullback b₁ p₁ f ι₁ := by
  let 𝒰 := chartCover ι₀ ι₁ j₀ j₁ hj hc
  let N : span a₀ a₁ ⟶ span j₀ j₁ :=
    spanHomMk p p₀ p₁ h₀.w h₁.w
  have hN : N.Equifibered := by
    intro i j f
    cases f with
    | id i =>
      have e₁ : (span a₀ a₁).map (WidePushoutShape.Hom.id i) = 𝟙 _ := (span a₀ a₁).map_id i
      have e₂ : (span j₀ j₁).map (WidePushoutShape.Hom.id i) = 𝟙 _ := (span j₀ j₁).map_id i
      rw [e₁, e₂]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    | init j =>
      cases j
      · exact h₀
      · exact h₁
  let d : 𝒰.RelativeGluingData := ⟨span a₀ a₁, N, hN⟩
  obtain ⟨X, f, b, hb, hf⟩ := exists_glued d
  exact ⟨X, f, b WalkingSpan.left, b WalkingSpan.right,
    (hb _ _ WalkingSpan.Hom.fst).trans (hb _ _ WalkingSpan.Hom.snd).symm,
    hf WalkingSpan.left, hf WalkingSpan.right⟩

end Glue

section Image

variable {W P T V W' P' : Scheme.{u}}

/-- A quasi-compact morphism is scheme-theoretically dominant onto its scheme-theoretic image. -/
theorem isSchemeTheoreticallyDominant_toImage (m : W ⟶ P) [QuasiCompact m] :
    IsSchemeTheoreticallyDominant m.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : P.affineOpens => ⟨m.imageι ⁻¹ᵁ U.val, U.property.preimage m.imageι⟩) ?_ fun U => ?_⟩
  · exact (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top P)).comap m.imageι.base.hom
  · rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply,
      ← RingHom.injective_iff_ker_eq_bot]
    exact m.toImage_app_injective U

/-- Let `m : W ⟶ P` be a quasi-compact morphism over `T` and `V ⟶ T` an open immersion such that
the restriction of `m` over `V` is a closed immersion. Then the scheme-theoretic image of `m`,
restricted over `V`, is the restriction of `W`. -/
theorem isPullback_toImage (m : W ⟶ P) [QuasiCompact m] (p : P ⟶ T) (j : V ⟶ T)
    [IsOpenImmersion j] {w : W' ⟶ W} {m' : W' ⟶ P'} {q : P' ⟶ P} {p' : P' ⟶ V}
    (h₁ : IsPullback w m' m q) (h₂ : IsPullback q p' p j) [IsClosedImmersion m'] :
    IsPullback (w ≫ m.toImage) (m' ≫ p') (m.imageι ≫ p) j := by
  have hq : IsOpenImmersion q := MorphismProperty.of_isPullback h₂.flip ‹_›
  have h₃ := IsPullback.of_hasPullback m.imageι q
  have hfst : IsOpenImmersion (pullback.fst m.imageι q) :=
    MorphismProperty.of_isPullback h₃.flip hq
  let v : W' ⟶ pullback m.imageι q := pullback.lift (w ≫ m.toImage) m'
    (by rw [Category.assoc, Scheme.Hom.toImage_imageι, h₁.w])
  have hv₁ : v ≫ pullback.fst m.imageι q = w ≫ m.toImage := pullback.lift_fst _ _ _
  have hv₂ : v ≫ pullback.snd m.imageι q = m' := pullback.lift_snd _ _ _
  have h₄ : IsPullback v w (pullback.fst m.imageι q) m.toImage := by
    refine (IsPullback.of_right (h₁₂ := pullback.snd m.imageι q) (h₂₂ := m.imageι)
      (v₁₃ := q) ?_ hv₁ h₃.flip)
    rw [hv₂, Scheme.Hom.toImage_imageι]
    exact h₁.flip
  have hd : IsSchemeTheoreticallyDominant m.toImage := isSchemeTheoreticallyDominant_toImage m
  have hv : IsSchemeTheoreticallyDominant v :=
    IsSchemeTheoreticallyDominant.of_isPullback h₄.flip
  have : IsClosedImmersion v := by
    have : IsClosedImmersion (v ≫ pullback.snd m.imageι q) := by rwa [hv₂]
    exact IsClosedImmersion.of_comp v (pullback.snd m.imageι q)
  have : IsIso v := IsClosedImmersion.isIso_iff_ker_eq_bot.2 hv.ker_eq_bot
  have h₅ : IsPullback (w ≫ m.toImage) m' m.imageι q :=
    IsPullback.of_iso h₃ (asIso v).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [← hv₁]) (by simp [← hv₂]) (by simp) (by simp)
  exact h₅.paste_vert h₂

end Image

section Coproduct

variable {A B A' B' T S : Scheme.{u}}

/-- Coproducts of schemes commute with base change. -/
theorem isPullback_coprodMap {f : A ⟶ S} {g : B ⟶ S} {t : T ⟶ S} {a : A' ⟶ A} {b : B' ⟶ B}
    {f' : A' ⟶ T} {g' : B' ⟶ T} (ha : IsPullback a f' f t) (hb : IsPullback b g' g t) :
    IsPullback (coprod.map a b) (coprod.desc f' g') (coprod.desc f g) t := by
  let p : pullback (coprod.desc f g) t ⟶ A ⨿ B := pullback.fst _ _
  let l : A' ⟶ pullback (coprod.desc f g) t :=
    pullback.lift (a ≫ coprod.inl) f' (by simp [ha.w])
  let r : B' ⟶ pullback (coprod.desc f g) t :=
    pullback.lift (b ≫ coprod.inr) g' (by simp [hb.w])
  have hp := IsPullback.of_hasPullback (coprod.desc f g) t
  have hl : IsPullback l a p coprod.inl := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (coprod.desc f g) t)
      (h₂₂ := coprod.desc f g) (v₁₃ := t) ?_ (pullback.lift_fst _ _ _) hp.flip
    rw [pullback.lift_snd, coprod.inl_desc]
    exact ha.flip
  have hr : IsPullback r b p coprod.inr := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (coprod.desc f g) t)
      (h₂₂ := coprod.desc f g) (v₁₃ := t) ?_ (pullback.lift_fst _ _ _) hp.flip
    rw [pullback.lift_snd, coprod.inr_desc]
    exact hb.flip
  obtain ⟨hc⟩ := ((BinaryCofan.isVanKampen_iff _).1
    (FinitaryExtensive.vanKampen _ (coprodIsCoprod A B)) (BinaryCofan.mk l r) a b p
      hl.w.symm hr.w.symm).2 ⟨hl, hr⟩
  let e : A' ⨿ B' ≅ pullback (coprod.desc f g) t :=
    (coprodIsCoprod A' B').coconePointUniqueUpToIso hc
  have hel : coprod.inl ≫ e.hom = l :=
    (coprodIsCoprod A' B').comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩
  have her : coprod.inr ≫ e.hom = r :=
    (coprodIsCoprod A' B').comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩
  refine IsPullback.of_iso hp e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp)
    (by simp)
  · rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
    ext1
    · rw [coprod.inl_map, reassoc_of% hel, pullback.lift_fst]
    · rw [coprod.inr_map, reassoc_of% her, pullback.lift_fst]
  · rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
    ext1
    · rw [coprod.inl_desc, reassoc_of% hel, pullback.lift_snd]
    · rw [coprod.inr_desc, reassoc_of% her, pullback.lift_snd]

end Coproduct

section Attached

variable {D Q T : Scheme.{u}} (σ : D ⟶ Q) (π : Q ⟶ T) (s : Γ(T, ⊤))

/-- The embedding of `Q` in the affine line over `Q` by the function `0`. -/
def zeroEmb (Q : Scheme.{u}) : Q ⟶ 𝔸(PUnit.{u + 1}; Q) :=
  AffineSpace.homOfVector (𝟙 Q) fun _ => 0

/-- The morphism from `D` to the affine line over `Q` given by `σ` and the function `s`. -/
def funEmb : D ⟶ 𝔸(PUnit.{u + 1}; Q) :=
  AffineSpace.homOfVector σ fun _ => (σ ≫ π).appTop s

/-- The two pieces of `Attached σ π s`, in the affine line over `Q`. -/
def attachedMap : Q ⨿ D ⟶ 𝔸(PUnit.{u + 1}; Q) :=
  coprod.desc (zeroEmb Q) (funEmb σ π s)

@[reassoc (attr := simp)]
theorem zeroEmb_over : zeroEmb Q ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q) = 𝟙 Q :=
  AffineSpace.homOfVector_over _ _

@[reassoc (attr := simp)]
theorem funEmb_over : funEmb σ π s ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q) = σ :=
  AffineSpace.homOfVector_over _ _

theorem attachedMap_over :
    attachedMap σ π s ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q) = coprod.desc (𝟙 Q) σ := by
  rw [attachedMap, coprod.desc_comp, zeroEmb_over, funEmb_over]

instance [IsClosedImmersion σ] : IsFinite (coprod.desc (𝟙 Q) σ) := inferInstance

instance [IsClosedImmersion σ] : QuasiCompact (attachedMap σ π s) := by
  have : QuasiCompact (attachedMap σ π s ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q)) := by
    rw [attachedMap_over]
    infer_instance
  exact QuasiCompact.of_comp _ (𝔸(PUnit.{u + 1}; Q) ↘ Q)

/-- The scheme obtained from `Q` and `D` by gluing `D` to `Q` along `σ` over the zeros of the
function `s` on `T`: the union, in the affine line over `Q`, of the graph of `0` over `Q` and of
the graph of `s` over `D`. -/
abbrev Attached : Scheme.{u} := (attachedMap σ π s).image

namespace Attached

/-- The projection of `Attached σ π s` to `Q`. -/
def toBase : Attached σ π s ⟶ Q :=
  (attachedMap σ π s).imageι ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q)

/-- The morphism from `Q` to `Attached σ π s`. -/
def inl : Q ⟶ Attached σ π s := coprod.inl ≫ (attachedMap σ π s).toImage

/-- The morphism from `D` to `Attached σ π s`. -/
def inr : D ⟶ Attached σ π s := coprod.inr ≫ (attachedMap σ π s).toImage

@[reassoc]
theorem inl_ι : inl σ π s ≫ (attachedMap σ π s).imageι = zeroEmb Q := by
  rw [inl, Category.assoc, Scheme.Hom.toImage_imageι, attachedMap, coprod.inl_desc]

@[reassoc]
theorem inr_ι : inr σ π s ≫ (attachedMap σ π s).imageι = funEmb σ π s := by
  rw [inr, Category.assoc, Scheme.Hom.toImage_imageι, attachedMap, coprod.inr_desc]

@[reassoc (attr := simp)]
theorem inl_toBase : inl σ π s ≫ toBase σ π s = 𝟙 Q := by
  rw [toBase, inl_ι_assoc, zeroEmb_over]

@[reassoc (attr := simp)]
theorem inr_toBase : inr σ π s ≫ toBase σ π s = σ := by
  rw [toBase, inr_ι_assoc, funEmb_over]

/-- `Attached σ π s` is finite over `Q`. -/
instance isFinite_toBase [IsClosedImmersion σ] : IsFinite (toBase σ π s) := by
  have h : (attachedMap σ π s).toImage ≫ toBase σ π s = coprod.desc (𝟙 Q) σ := by
    rw [toBase, Scheme.Hom.toImage_imageι_assoc, attachedMap_over]
  have haff : IsAffineHom (toBase σ π s) := by
    rw [toBase]
    infer_instance
  have hfin : IsFinite ((attachedMap σ π s).toImage ≫ toBase σ π s) := by
    rw [h]
    infer_instance
  have hcl : IsClosedMap (attachedMap σ π s).toImage := by
    have : UniversallyClosed (attachedMap σ π s).toImage :=
      UniversallyClosed.of_comp_of_isSeparated _ (toBase σ π s)
    exact (attachedMap σ π s).toImage.isClosedMap
  have hsurj : Surjective (attachedMap σ π s).toImage :=
    ⟨Set.range_eq_univ.1 (hcl.isClosed_range.closure_eq.symm.trans
      (attachedMap σ π s).toImage.denseRange.closure_eq)⟩
  have : UniversallyClosed (toBase σ π s) :=
    UniversallyClosed.of_comp_surjective (attachedMap σ π s).toImage _
  have : LocallyOfFiniteType (toBase σ π s) := by
    have : LocallyOfFiniteType (𝔸(PUnit.{u + 1}; Q) ↘ Q) := inferInstance
    rw [toBase]
    infer_instance
  have : IsProper (toBase σ π s) := ⟨⟩
  exact IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩

/-- Over a point where `s` vanishes, `D` is glued to `Q` along `σ`: a morphism to `D` on which `s`
vanishes and its composite with `σ` have the same image in `Attached σ π s`. -/
theorem comp_inr_eq {Z : Scheme.{u}} (z : Z ⟶ D) (hz : (z ≫ σ ≫ π).appTop s = 0) :
    z ≫ inr σ π s = z ≫ σ ≫ inl σ π s := by
  rw [← cancel_mono (attachedMap σ π s).imageι]
  simp only [Category.assoc, inr_ι, inl_ι]
  rw [funEmb, zeroEmb, AffineSpace.comp_homOfVector, AffineSpace.comp_homOfVector,
    AffineSpace.comp_homOfVector]
  congr 1
  funext i
  have h : z.appTop ((σ ≫ π).appTop s) = 0 := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    exact hz
  simp only [Function.comp_apply, map_zero]
  exact h

end Attached

/-- Where `s` is invertible the two pieces are disjoint. -/
theorem isClosedImmersion_attachedMap [IsClosedImmersion σ] (hs : IsUnit s) :
    IsClosedImmersion (attachedMap σ π s) := by
  have h₀ : IsClosedImmersion (zeroEmb Q) := by
    have : IsClosedImmersion (zeroEmb Q ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q)) := by
      rw [zeroEmb_over]
      infer_instance
    exact IsClosedImmersion.of_comp _ (𝔸(PUnit.{u + 1}; Q) ↘ Q)
  have h₁ : IsClosedImmersion (funEmb σ π s) := by
    have : IsClosedImmersion (funEmb σ π s ≫ (𝔸(PUnit.{u + 1}; Q) ↘ Q)) := by
      rwa [funEmb_over]
    exact IsClosedImmersion.of_comp _ (𝔸(PUnit.{u + 1}; Q) ↘ Q)
  refine isClosedImmersion_coprodDesc _ _ (Set.disjoint_left.2 ?_)
  rintro _ ⟨q, rfl⟩ ⟨d, hd⟩
  let O := (𝔸(PUnit.{u + 1}; Q)).basicOpen (AffineSpace.coord Q PUnit.unit)
  have hO₀ : zeroEmb Q ⁻¹ᵁ O = ⊥ := by
    rw [Scheme.preimage_basicOpen_top]
    erw [AffineSpace.homOfVector_appTop_coord]
    exact Scheme.basicOpen_zero _ _
  have hO₁ : funEmb σ π s ⁻¹ᵁ O = ⊤ := by
    rw [Scheme.preimage_basicOpen_top]
    erw [AffineSpace.homOfVector_appTop_coord]
    exact Scheme.basicOpen_of_isUnit _ (hs.map _)
  have h₂ : d ∈ funEmb σ π s ⁻¹ᵁ O := hO₁ ▸ trivial
  have h₃ : q ∈ zeroEmb Q ⁻¹ᵁ O := by
    change (zeroEmb Q).base q ∈ O
    exact hd ▸ h₂
  rw [hO₀] at h₃
  exact h₃

/-- Over an open set `V` of the base on which `s` is invertible, `Attached σ π s` is the disjoint
union of the restrictions of `Q` and of `D`. -/
theorem isPullback_attached [IsClosedImmersion σ] {V Q' D' : Scheme.{u}} (j : V ⟶ T)
    [IsOpenImmersion j] {π' : Q' ⟶ V} {σ' : D' ⟶ Q'} {q : Q' ⟶ Q} {d : D' ⟶ D}
    (hQ : IsPullback q π' π j) (hD : IsPullback d σ' σ q) (hs : IsUnit (j.appTop s)) :
    IsPullback (coprod.desc (q ≫ Attached.inl σ π s) (d ≫ Attached.inr σ π s))
      (coprod.desc π' (σ' ≫ π')) (Attached.toBase σ π s ≫ π) j := by
  have hσ' : IsClosedImmersion σ' := MorphismProperty.of_isPullback hD ‹_›
  have hc := isClosedImmersion_attachedMap σ' π' (j.appTop s) hs
  unfold attachedMap at hc
  have hA := AffineSpace.isPullback_map (n := PUnit.{u + 1}) q
  have h0 : IsPullback q (zeroEmb Q') (zeroEmb Q) (AffineSpace.map PUnit.{u + 1} q) := by
    refine IsPullback.of_bot (h₃₁ := q) (v₂₁ := 𝔸(PUnit.{u + 1}; Q') ↘ Q')
      (v₂₂ := 𝔸(PUnit.{u + 1}; Q) ↘ Q) ?_ ?_ hA
    · rw [zeroEmb_over, zeroEmb_over]
      exact IsPullback.of_vert_isIso ⟨by simp⟩
    · refine AffineSpace.hom_ext ?_ ?_
      · simp
      · intro i
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        simp [zeroEmb]
  have h1 : IsPullback d (funEmb σ' π' (j.appTop s)) (funEmb σ π s)
      (AffineSpace.map PUnit.{u + 1} q) := by
    refine IsPullback.of_bot (h₃₁ := q) (v₂₁ := 𝔸(PUnit.{u + 1}; Q') ↘ Q')
      (v₂₂ := 𝔸(PUnit.{u + 1}; Q) ↘ Q) ?_ ?_ hA
    · rw [funEmb_over, funEmb_over]
      exact hD
    · refine AffineSpace.hom_ext ?_ ?_
      · simp [hD.w]
      · intro i
        have e : d ≫ σ ≫ π = σ' ≫ π' ≫ j := by rw [reassoc_of% hD.w, hQ.w]
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.comp_apply, AffineSpace.map_appTop_coord, funEmb,
          AffineSpace.homOfVector_appTop_coord]
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, Category.assoc]
  have h := isPullback_toImage (attachedMap σ π s) ((𝔸(PUnit.{u + 1}; Q) ↘ Q) ≫ π) j
    (isPullback_coprodMap h0 h1) (hA.paste_vert hQ)
  convert h using 1
  · ext1
    · rw [coprod.inl_desc, coprod.inl_map_assoc]
      rfl
    · rw [coprod.inr_desc, coprod.inr_map_assoc]
      rfl
  · ext1
    · simp
    · simp
  · rw [Attached.toBase, Category.assoc]

end Attached

end Buffalo.AG.Part07

end
