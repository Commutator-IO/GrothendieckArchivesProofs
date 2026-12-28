/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.OppositeAlgebraic
public import Buffalo.CategoryTheory.SetNotAlgebraic
import Grothendieck.Attr

/-!
# Theories obtained in three steps

A map `i : I → R` is obtained in three steps if `R` is made from the envelope of `I` by one
adjunction of arrows, followed by one adjunction of axioms (equalities of arrows, then arrows to
invert). For all small limits we compare this with « basic », where the steps may be repeated.

* Every algebraic `R` is obtained in three steps from *some* small base, and conversely
  (`isDAlgebraic_limits_iff_isThreeStep`).
* The category of sets, which has a small strictly cogenerating family, is not obtained in three
  steps from any small base (`not_isThreeStep_type`).
* With the base fixed, three steps do not suffice: there are a category `R` and a basic object
  `U : R` such that `{U} → R` is not obtained in three steps
  (`exists_isDBasic_not_isThreeStep`). The theory is that of the sets with two points `a`, `b` and,
  if `a = b`, a third point `c`. The point `c` is an operation whose domain is defined by the
  operations `a` and `b`, and it has no trace on the free structures.

It is not proved here that a transfinite number of rounds may be necessary: in the example two
rounds suffice.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:22:37 and 3:41:54
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w t v u

open CategoryTheory Limits Opposite Functor
open Buffalo.Topos.Envelope

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Three steps -/

section Def

variable (D : ShapeClass.{w, t}) {I : Type w} {R : Type u} [Category.{v} R]

/-- `i : I → R` is obtained in three steps: the envelope of `I`, one adjunction of a small family of
arrows, one adjunction of a small family of axioms (some pairs of arrows are made equal, then some
arrows are inverted; each family may be empty). -/
def IsThreeStep (i : I → R) : Prop :=
  ∃ (R₀ R₁ R₂ R₃ : Type u) (_ : Category.{v} R₀) (_ : Category.{v} R₁) (_ : Category.{v} R₂)
    (_ : Category.{v} R₃) (j₀ : Discrete I ⥤ R₀) (F₁ : R₀ ⥤ R₁) (F₂ : R₁ ⥤ R₂) (F₃ : R₂ ⥤ R₃)
    (e : R₃ ≌ R),
    IsEnvelope D j₀ ∧
    (∃ (κ : Type w) (a b : κ → R₀) (γ : ∀ k, F₁.obj (a k) ⟶ F₁.obj (b k)),
      IsArrowAdjunction D a b F₁ γ) ∧
    (∃ (κ : Type w) (a b : κ → R₁) (f g : ∀ k, a k ⟶ b k), IsDEqualisation D f g F₂) ∧
    (∃ (κ : Type w) (s : κ → Arrow R₂), IsDLocalisation D s F₃) ∧
    Nonempty (j₀ ⋙ F₁ ⋙ F₂ ⋙ F₃ ⋙ e.functor ≅ Discrete.functor i)

variable {D}

/-- What is obtained in three steps is basic. -/
theorem IsThreeStep.isDBasic {i : I → R} (h : IsThreeStep D i) : IsDBasic D i := by
  obtain ⟨R₀, R₁, R₂, R₃, _, _, _, _, j₀, F₁, F₂, F₃, e, h₀, ⟨κ₁, a₁, b₁, γ, h₁⟩,
    ⟨κ₂, a₂, b₂, f, g, h₂⟩, ⟨κ₃, s, h₃⟩, ⟨c⟩⟩ := h
  have := h₁.hasDLimits
  have := h₂.hasDLimits
  have := h₃.hasDLimits
  exact isDBasic_of_steps h₀ h₁.isDFunctor h₂.isDFunctor h₃.isDFunctor
    (.inr (.inr ⟨_, _, _, γ, h₁⟩)) (.inr (.inl ⟨_, _, _, _, _, h₂⟩)) (.inl ⟨_, _, h₃⟩) e i c

/-- A category given by a small presentation is obtained in three steps, with the objects of the
presenting category `A` as base. -/
theorem IsPresentedBy.isThreeStep {Good : ∀ (R : Type u) [Category.{v} R], Prop}
    (hD : HasRules.{w, t, v, u} D Good) {A : Type w} [SmallCategory A]
    {S : Axioms.{w, t, w, w, w} D A} {j : A ⥤ R} (h : IsPresentedBy S j) :
    IsThreeStep D j.obj := by
  obtain ⟨R₀, _, j₀, g₀, hj⟩ := hD.envelope A
  obtain ⟨R₁, _, F₁, γ, g₁, hF₁⟩ := hD.arrowAdjunction R₀ (Arr A) (fun k => j₀.obj ⟨k.1.1⟩)
    (fun k => j₀.obj ⟨k.1.2⟩) g₀
  obtain ⟨R₂, _, F₂, g₂, hF₂⟩ := hD.equalisation R₁ (Eqs A) _ _ (eqLhs γ) (eqRhs γ) g₁
  have := hF₂.hasDLimits
  obtain ⟨R₃, _, F₃, g₃, hF₃⟩ := hD.localisation R₂ _
    (comparison S (stageFunctor γ hF₂.map_eq)) g₂
  have := hF₃.hasDLimits
  have := h.hasDLimits
  have h' := stage_isPresentedBy S γ hj hF₁ hF₂ hF₃
  obtain ⟨r, hr, ⟨e⟩⟩ := h'.exists_lift R j h.isModel
  obtain ⟨r', hr', ⟨e'⟩⟩ := h.exists_lift R₃ _ h'.isModel
  obtain ⟨i⟩ := (h'.bijective R₃).nonempty_iso D (hr.comp D hr') (isDFunctor_id D R₃)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor _).symm)
  obtain ⟨i'⟩ := (h.bijective R).nonempty_iso D (hr'.comp D hr) (isDFunctor_id D R)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e' r ≪≫ e ≪≫ (rightUnitor _).symm)
  exact ⟨R₀, R₁, R₂, R₃, _, _, _, _, j₀, F₁, F₂, F₃, CategoryTheory.Equivalence.mk r r' i.symm i',
    hj, ⟨_, _, _, γ, hF₁⟩, ⟨_, _, _, _, _, hF₂⟩, ⟨_, _, hF₃⟩,
    ⟨Discrete.natIso (fun x => e.app x.as)⟩⟩

end Def

/-- 4gynb9uTEE4-1357 (0:22:37) [prop, corrected] For small limits, `R` represents an algebraic
theory if and only if it is obtained in three steps from some small base: the envelope of a small
set, one adjunction of arrows, one adjunction of axioms. The base is not given in advance: see
`exists_isDBasic_not_isThreeStep`. -/
@[buffalo "4gynb9uTEE4-1357"]
theorem isDAlgebraic_limits_iff_isThreeStep (R : Type (v + 1)) [Category.{v} R] :
    IsDAlgebraic ShapeClass.limits.{v} R ↔
      ∃ (I : Type v) (i : I → R), IsThreeStep ShapeClass.limits.{v} i := by
  constructor
  · intro h
    obtain ⟨π, A, _, j, _, _, hj⟩ := (isDAlgebraic_limits_iff_envelope R).1 h
    exact ⟨A, j.obj, (hj.isPresentedBy π).isThreeStep hasRules_limits⟩
  · exact fun ⟨I, i, h⟩ => ⟨I, i, h.isDBasic⟩

/-- 4gynb9uTEE4-1357 (0:22:37) [prop, refuted as first stated] The category of sets has a
small strictly cogenerating family, for small limits, and it is not obtained in three steps,
whatever the small base. -/
@[buffalo "4gynb9uTEE4-1357"]
theorem not_isThreeStep_type : HasSmallCogenerating (Type v) ∧
    ¬ ∃ (I : Type v) (i : I → Type v), IsThreeStep ShapeClass.limits.{v} i :=
  ⟨hasSmallCogenerating_type, fun h => OpenProblems.Buffalo.setIsNotAlgebraic
    ((isDAlgebraic_limits_iff_isThreeStep _).2 h)⟩

/-! ## The envelope of a point -/

section Point

/-- In the category opposite to the functors from a point to sets, every object is a power of the
object `J₀` given by the point. -/
theorem exists_power (Y : (Discrete PUnit.{v + 1} ⥤ Type v)ᵒᵖ) :
    ∃ (S : Type v) (π : S → (Y ⟶ (coyonedaOp (Discrete PUnit.{v + 1})).obj ⟨⟨⟩⟩)),
      ∀ (Z : (Discrete PUnit.{v + 1} ⥤ Type v)ᵒᵖ)
        (t : S → (Z ⟶ (coyonedaOp (Discrete PUnit.{v + 1})).obj ⟨⟨⟩⟩)),
        ∃! k : Z ⟶ Y, ∀ s, k ≫ π s = t s := by
  refine ⟨Y.unop.obj ⟨⟨⟩⟩, fun s => (coyonedaEquiv.symm s).op, fun Z t => ?_⟩
  refine ⟨Quiver.Hom.op { app := fun ⟨⟨⟩⟩ => ↾fun s => coyonedaEquiv (t s).unop,
                          naturality := ?_ }, fun s => ?_, fun k hk => ?_⟩
  · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp
  · refine Quiver.Hom.unop_inj (coyonedaEquiv.injective ?_)
    simp [coyonedaEquiv]
  · refine Quiver.Hom.unop_inj ?_
    ext ⟨⟨⟩⟩ s
    have := congrArg (fun m => coyonedaEquiv m.unop) (hk s)
    simpa [coyonedaEquiv] using this

variable {Q : Type (v + 1)} [Category.{v} Q] {j : Discrete PUnit.{v + 1} ⥤ Q}

/-- In the envelope of a point, for small limits, every object is a power of the point. -/
theorem IsEnvelope.exists_power (hj : IsEnvelope ShapeClass.limits.{v} j) (X : Q) :
    ∃ (S : Type v) (π : S → (X ⟶ j.obj ⟨⟨⟩⟩)), Nonempty (IsLimit (Fan.mk X π)) := by
  have h₀ := coyonedaOp_isEnvelope (Discrete PUnit.{v + 1})
  have := hj.hasDLimits
  have := h₀.hasDLimits
  obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift _ (coyonedaOp (Discrete PUnit.{v + 1}))
  obtain ⟨r', hr', ⟨e'⟩⟩ := h₀.exists_lift _ j
  obtain ⟨i⟩ := (hj.bijective Q).nonempty_iso _ (hr.comp _ hr') (isDFunctor_id _ Q)
    ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e r' ≪≫ e' ≪≫ (rightUnitor _).symm)
  obtain ⟨S, π, h⟩ := RelativeLimits.exists_power (r.obj X)
  have hπ : IsLimit (Fan.mk (r.obj X) π) := Fan.IsLimit.mk _
    (fun s => (h s.pt fun x => s.proj x).choose)
    (fun s x => (h s.pt fun x => s.proj x).choose_spec.1 x)
    (fun s m hm => (h s.pt fun x => s.proj x).choose_spec.2 m hm)
  have : PreservesLimitsOfShape (Discrete S) r' := hr'.1 ⟨Discrete S, inferInstance⟩
  have hπ' := isLimitFanMkObjOfIsLimit r' _ _ hπ
  let θ := e'.app ⟨⟨⟩⟩
  let α := i.app X
  refine ⟨S, fun s => α.inv ≫ r'.map (π s) ≫ θ.hom, ⟨Fan.IsLimit.mk _
    (fun s => Fan.IsLimit.lift hπ' (fun x => s.proj x ≫ θ.inv) ≫ α.hom)
    (fun s x => ?_) (fun s m hm => ?_)⟩⟩
  · have h₁ := Fan.IsLimit.fac hπ' (fun x => s.proj x ≫ θ.inv) x
    change _ ≫ r'.map (π x) = _ at h₁
    change (_ ≫ α.hom) ≫ α.inv ≫ r'.map (π x) ≫ θ.hom = _
    rw [Category.assoc, α.hom_inv_id_assoc, reassoc_of% h₁, θ.inv_hom_id, Category.comp_id]
  · rw [← Iso.comp_inv_eq]
    refine Fan.IsLimit.hom_ext hπ' _ _ fun x => ?_
    rw [Fan.IsLimit.fac]
    have h₁ : m ≫ α.inv ≫ r'.map (π x) ≫ θ.hom = s.proj x := hm x
    change (m ≫ α.inv) ≫ r'.map (π x) = _
    rw [← h₁]
    simp

end Point

/-! ## The natural transformations over the first round -/

section Round

variable {Q R₁ R : Type (v + 1)} [Category.{v} Q] [Category.{v} R₁] [Category.{v} R]

/-- The values of a functor to sets which commutes with small limits, at a power: an element is a
family of elements. -/
theorem exists_element {H : Q ⥤ Type v} (hH : IsDFunctor ShapeClass.limits.{v} H) {S : Type v}
    {X Y : Q} {π : S → (X ⟶ Y)} (h : IsLimit (Fan.mk X π)) (y : S → H.obj Y) :
    ∃ x : H.obj X, ∀ s, H.map (π s) x = y s := by
  have : PreservesLimitsOfShape (Discrete S) H := hH.1 ⟨Discrete S, inferInstance⟩
  let t := isLimitFanMkObjOfIsLimit H _ _ h
  refine ⟨Fan.IsLimit.lift t (fun s => (↾fun _ : PUnit.{v + 1} => y s)) ⟨⟩, fun s => ?_⟩
  exact congrArg (fun m => m ⟨⟩) (Fan.IsLimit.fac t (fun s => (↾fun _ : PUnit.{v + 1} => y s)) s)

theorem element_ext {H : Q ⥤ Type v} (hH : IsDFunctor ShapeClass.limits.{v} H) {S : Type v}
    {X Y : Q} {π : S → (X ⟶ Y)} (h : IsLimit (Fan.mk X π)) {x x' : H.obj X}
    (e : ∀ s, H.map (π s) x = H.map (π s) x') : x = x' := by
  have : PreservesLimitsOfShape (Discrete S) H := hH.1 ⟨Discrete S, inferInstance⟩
  let t := isLimitFanMkObjOfIsLimit H _ _ h
  have : (↾fun _ : PUnit.{v + 1} => x) = ↾fun _ => x' :=
    Fan.IsLimit.hom_ext t _ _ fun s => by
      ext
      exact e s
  exact congrArg (fun m => m ⟨⟩) this

/-- `f` commutes with all the operations which are defined on the objects of `Q`: for `G : Q ⥤ R`, a
transformation `τ` of the functors `M, N : R ⥤ Set` restricted to `Q` commutes with the arrows
`G X ⟶ G Y` of `R`. -/
def Commutes (G : Q ⥤ R) (M N : R ⥤ Type v) (τ : G ⋙ M ⟶ G ⋙ N) (Y : Q) : Prop :=
  ∀ (X : Q) (g : G.obj X ⟶ G.obj Y), M.map g ≫ τ.app Y = τ.app X ≫ N.map g

/-- It is enough to consider the operations with values in a base. -/
theorem commutes_of_conditionG {G : Q ⥤ R} (hG : IsDFunctor ShapeClass.limits.{v} G)
    {M N : R ⥤ Type v} (hN : IsDFunctor ShapeClass.limits.{v} N) (τ : G ⋙ M ⟶ G ⋙ N)
    {I : Type v} {i : I → Q} (hi : ConditionG ShapeClass.limits.{v} i)
    (h : ∀ x, Commutes G M N τ (i x)) (Y : Q) : Commutes G M N τ Y := by
  refine hi (Commutes G M N τ) ⟨fun {Y Y'} e hY X g => ?_⟩ h (fun K => ⟨fun Y ⟨p⟩ X g => ?_⟩)
    (fun k => k.elim) Y
  · have h₁ := hY X (g ≫ G.map e.inv)
    have h₂ := τ.naturality e.hom
    have h₃ : M.map g ≫ τ.app Y' = M.map (g ≫ G.map e.inv) ≫ (G ⋙ M).map e.hom ≫ τ.app Y' := by
      simp [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp_assoc]
    rw [h₃, h₂, reassoc_of% h₁]
    simp [← CategoryTheory.Functor.map_comp]
  · have := (hG.comp _ hN).1 K
    let t := isLimitOfPreserves (G ⋙ N) p.isLimit
    refine t.hom_ext fun k => ?_
    have h₁ := p.prop_diag_obj k X (g ≫ G.map (p.π.app k))
    have h₂ := τ.naturality (p.π.app k)
    change (M.map g ≫ τ.app Y) ≫ (G ⋙ N).map (p.π.app k) =
      (τ.app X ≫ N.map g) ≫ (G ⋙ N).map (p.π.app k)
    refine (Category.assoc _ _ _).trans ((congrArg (M.map g ≫ ·) h₂.symm).trans ?_)
    simpa using h₁

end Round

/-! ## A constant defined under a condition -/

/-- The theory of the sets with two points `a`, `b` and, if `a = b`, a third point `c`,
represented by `R`: `U` is the underlying set, `T` a final object, `α`, `β : T ⟶ U` the points
`a` and `b`, `ι : K ⟶ T` the equaliser of `α` and `β` (the condition `a = b`), and `δ : K ⟶ U` the
point `c`. The last two fields give the realisations in sets and their morphisms. -/
structure IsPartialConstant {R : Type (v + 1)} [Category.{v} R] {U T K : R} (α β : T ⟶ U)
    (ι : K ⟶ T) (δ : K ⟶ U) : Prop where
  isTerminal : Nonempty (IsTerminal T)
  w : ι ≫ α = ι ≫ β
  isLimit : Nonempty (IsLimit (Fork.ofι ι w))
  exists_model (A : Type v) (a b : A) (c : a = b → A) :
    ∃ (M : R ⥤ Type v) (e : M.obj U ≅ A), IsDFunctor ShapeClass.limits.{v} M ∧
      (∀ t, e.hom (M.map α t) = a) ∧ (∀ t, e.hom (M.map β t) = b) ∧
        ∀ k h, e.hom (M.map δ k) = c h
  exists_hom (M N : R ⥤ Type v) (f : M.obj U ⟶ N.obj U) : IsDFunctor ShapeClass.limits.{v} M →
    IsDFunctor ShapeClass.limits.{v} N → (∀ t t', f (M.map α t) = N.map α t') →
      (∀ t t', f (M.map β t) = N.map β t') → (∀ k k', f (M.map δ k) = N.map δ k') →
        ∃ τ : M ⟶ N, τ.app U = f

section PartialConstant

variable {R : Type (v + 1)} [Category.{v} R]

theorem map_comp_apply (M : R ⥤ Type v) {X Y Z : R} (f : X ⟶ Y) (g : Y ⟶ Z) (x : M.obj X) :
    M.map (f ≫ g) x = M.map g (M.map f x) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

theorem naturality_apply {M N : R ⥤ Type v} (φ : M ⟶ N) {X Y : R} (f : X ⟶ Y) (x : M.obj X) :
    φ.app Y (M.map f x) = N.map f (φ.app X x) :=
  congrArg (fun m => m x) (φ.naturality f)

theorem map_hom_inv_apply (M : R ⥤ Type v) {X Y : R} (e : X ≅ Y) (x : M.obj Y) :
    M.map e.hom (M.map e.inv x) = x := by
  rw [← map_comp_apply, e.inv_hom_id, CategoryTheory.Functor.map_id]
  rfl

theorem map_inv_hom_apply (M : R ⥤ Type v) {X Y : R} (e : X ≅ Y) (x : M.obj X) :
    M.map e.inv (M.map e.hom x) = x := map_hom_inv_apply M e.symm x

theorem exists_unique_element {M : R ⥤ Type v} (hM : IsDFunctor ShapeClass.limits.{v} M) {T : R}
    (hT : IsTerminal T) : ∃ t : M.obj T, ∀ t', t' = t := by
  have : PreservesLimitsOfSize.{v, v} M := (isDFunctor_limits_iff M).1 hM
  have : PreservesLimitsOfSize.{0, 0} M := preservesLimitsOfSize_shrink M
  let h := hT.isTerminalObj M
  refine ⟨h.from PUnit ⟨⟩, fun t' => ?_⟩
  exact congrArg (fun m => m ⟨⟩) (h.hom_ext (↾fun _ : PUnit.{v + 1} => t') (h.from PUnit))

namespace IsPartialConstant

variable {U T K : R} {α β : T ⟶ U} {ι : K ⟶ T} {δ : K ⟶ U}

/-- Every operation of the theory which is defined on a power of the base, that is on a free
structure, is a projection or one of the points `a`, `b`. So a map which respects `a` and `b`
respects all these operations, whether it respects `c` or not. -/
theorem commutes (h : IsPartialConstant α β ι δ) {Q : Type (v + 1)} [Category.{v} Q]
    {j : Discrete PUnit.{v + 1} ⥤ Q} (hj : IsEnvelope ShapeClass.limits.{v} j) {G : Q ⥤ R}
    (hG : IsDFunctor ShapeClass.limits.{v} G) (θ : G.obj (j.obj ⟨⟨⟩⟩) ≅ U) {M N : R ⥤ Type v}
    (hM : IsDFunctor ShapeClass.limits.{v} M) (hN : IsDFunctor ShapeClass.limits.{v} N)
    (f : M.obj U ⟶ N.obj U) (hα : ∀ t t', f (M.map α t) = N.map α t')
    (hβ : ∀ t t', f (M.map β t) = N.map β t') (τ : G ⋙ M ⟶ G ⋙ N)
    (hτ : ∀ x, N.map θ.hom (τ.app (j.obj ⟨⟨⟩⟩) x) = f (M.map θ.hom x)) :
    Commutes G M N τ (j.obj ⟨⟨⟩⟩) := by
  obtain ⟨hT⟩ := h.isTerminal
  intro X g
  ext x
  obtain ⟨S, π, ⟨hπ⟩⟩ := hj.exists_power X
  obtain ⟨P, e, hP, h₁, h₂, -⟩ := h.exists_model (S ⊕ ULift.{v} Bool) (.inr ⟨true⟩) (.inr ⟨false⟩)
    (fun h => by simp at h)
  have hK (k : P.obj K) : False := by
    have h₃ : P.map α (P.map ι k) = P.map β (P.map ι k) := by
      rw [← map_comp_apply, ← map_comp_apply, h.w]
    have h₄ := h₁ (P.map ι k)
    rw [h₃, h₂] at h₄
    simp at h₄
  obtain ⟨y, hy⟩ := exists_element (hG.comp _ hP) hπ (fun s => P.map θ.inv (e.inv (.inl s)))
  have key {L : R ⥤ Type v} (hL : IsDFunctor ShapeClass.limits.{v} L) (z : L.obj (G.obj X)) :
      ∃ φ : P ⟶ L, φ.app (G.obj X) y = z ∧
        (∀ s, φ.app U (e.inv (.inl s)) = L.map θ.hom (L.map (G.map (π s)) z)) ∧
        ∀ t, φ.app U (e.inv (.inr ⟨true⟩)) = L.map α t ∧
          φ.app U (e.inv (.inr ⟨false⟩)) = L.map β t := by
    obtain ⟨t₀, ht₀⟩ := exists_unique_element hL hT
    obtain ⟨φ, hφ⟩ := h.exists_hom P L (e.hom ≫ ↾Sum.elim
      (fun s => L.map θ.hom (L.map (G.map (π s)) z))
      (fun b => bif b.down then L.map α t₀ else L.map β t₀)) hP hL
      (fun t t' => by simp [h₁, ht₀ t']) (fun t t' => by simp [h₂, ht₀ t'])
      (fun k => (hK k).elim)
    refine ⟨φ, element_ext (hG.comp _ hL) hπ fun s => ?_, fun s => ?_, fun t => ⟨?_, ?_⟩⟩
    · have h₃ := (naturality_apply φ (G.map (π s)) y).symm
      refine h₃.trans ((congrArg (φ.app _) (hy s)).trans ?_)
      rw [naturality_apply]
      simp only [hφ]
      refine Eq.trans ?_ (map_inv_hom_apply L θ _)
      simp
    · simp [hφ]
    · simp [hφ, ht₀ t]
    · simp [hφ, ht₀ t]
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := key hM x
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := key hN (τ.app X x)
  have h₃ (p : P.obj U) : f (φ.app U p) = ψ.app U p := by
    obtain ⟨a, rfl⟩ := e.toEquiv.symm.surjective p
    obtain ⟨t, -⟩ := exists_unique_element hM hT
    obtain ⟨t', -⟩ := exists_unique_element hN hT
    rcases a with s | ⟨_ | _⟩
    · refine (congrArg f (hφ₁ s)).trans (Eq.trans ?_ (hψ₁ s).symm)
      rw [← hτ]
      exact congrArg (N.map θ.hom) (naturality_apply τ (π s) x)
    · exact (congrArg f (hφ₂ t).2).trans ((hβ t t').trans (hψ₂ t').2.symm)
    · exact (congrArg f (hφ₂ t).1).trans ((hα t t').trans (hψ₂ t').1.symm)
  change τ.app (j.obj ⟨⟨⟩⟩) (M.map g x) = N.map g (τ.app X x)
  rw [← map_inv_hom_apply N θ (τ.app (j.obj ⟨⟨⟩⟩) (M.map g x)), hτ, ← hψ, ← hφ,
    ← naturality_apply φ, ← naturality_apply φ, ← naturality_apply ψ, h₃, naturality_apply ψ,
    map_inv_hom_apply]

/-- **The category `R` is not obtained in three steps from `U`.** -/
theorem not_isThreeStep (h : IsPartialConstant α β ι δ) :
    ¬ IsThreeStep ShapeClass.limits.{v} (fun _ : PUnit.{v + 1} => U) := by
  rintro ⟨R₀, R₁, R₂, R₃, _, _, _, _, j₀, F₁, F₂, F₃, e, h₀, ⟨κ₁, a₁, b₁, γ, h₁⟩,
    ⟨κ₂, a₂, b₂, f₂, g₂, h₂⟩, ⟨κ₃, s, h₃⟩, ⟨c⟩⟩
  obtain ⟨hT⟩ := h.isTerminal
  obtain ⟨M, eM, hM, m₁, m₂, m₃⟩ := h.exists_model (ULift.{v} Bool) ⟨true⟩ ⟨true⟩ fun _ => ⟨true⟩
  obtain ⟨N, eN, hN, n₁, n₂, n₃⟩ := h.exists_model (ULift.{v} Bool) ⟨true⟩ ⟨true⟩ fun _ => ⟨false⟩
  let θ : (F₁ ⋙ F₂ ⋙ F₃ ⋙ e.functor).obj (j₀.obj ⟨⟨⟩⟩) ≅ U := c.app ⟨⟨⟩⟩
  let f : M.obj U ⟶ N.obj U := eM.hom ≫ eN.inv
  have hα (t t') : f (M.map α t) = N.map α t' := by
    refine eN.toEquiv.injective ?_
    simp [f, m₁, n₁]
  have hβ (t t') : f (M.map β t) = N.map β t' := by
    refine eN.toEquiv.injective ?_
    simp [f, m₂, n₂]
  have ce : IsDFunctor ShapeClass.limits.{v} e.functor := isDFunctor_of_isEquivalence _
  have cM₃ := ce.comp _ hM
  have cN₃ := ce.comp _ hN
  have cM₂ := h₃.isDFunctor.comp _ cM₃
  have cN₂ := h₃.isDFunctor.comp _ cN₃
  have cM₁ := h₂.isDFunctor.comp _ cM₂
  have cN₁ := h₂.isDFunctor.comp _ cN₂
  have cG := h₁.isDFunctor.comp _ (h₂.isDFunctor.comp _ (h₃.isDFunctor.comp _ ce))
  have : HasDLimits ShapeClass.limits.{v} (Type v) := (hasDLimits_limits_iff _).2 inferInstance
  obtain ⟨τ₀, hτ₀⟩ := (h₀.bijective (Type v) (F₁ ⋙ F₂ ⋙ F₃ ⋙ e.functor ⋙ M)
    (F₁ ⋙ F₂ ⋙ F₃ ⋙ e.functor ⋙ N) (h₁.isDFunctor.comp _ cM₁) (h₁.isDFunctor.comp _ cN₁)).2
      (Discrete.natTrans fun ⟨⟨⟩⟩ => M.map θ.hom ≫ f ≫ N.map θ.inv)
  have h₄ : τ₀.app (j₀.obj ⟨⟨⟩⟩) = M.map θ.hom ≫ f ≫ N.map θ.inv :=
    congrArg (fun t => NatTrans.app t ⟨⟨⟩⟩) hτ₀
  have h₅ := commutes_of_conditionG (G := F₁ ⋙ F₂ ⋙ F₃ ⋙ e.functor) cG hN τ₀
    (h₀.conditionG _) (fun _ => h.commutes h₀ cG θ hM hN f hα hβ τ₀ fun x => by
      rw [h₄]
      exact map_hom_inv_apply N θ _)
  obtain ⟨τ₁, hτ₁⟩ := h₁.surjective (Type v) _ _ τ₀ cM₁ cN₁ (fun k => h₅ (b₁ k) (a₁ k)
    ((F₂ ⋙ F₃ ⋙ e.functor).map (γ k)))
  obtain ⟨τ₂, hτ₂⟩ := (h₂.bijective (Type v) _ _ cM₂ cN₂).2 τ₁
  obtain ⟨τ₃, hτ₃⟩ := (h₃.bijective (Type v) _ _ cM₃ cN₃).2 τ₂
  obtain ⟨τ, hτ⟩ := ((whiskeringLeft _ _ (Type v)).obj e.functor).map_surjective τ₃
  have h₆ : τ.app _ = M.map θ.hom ≫ f ≫ N.map θ.inv := by
    rw [← h₄, ← hτ₁, ← hτ₂, ← hτ₃, ← hτ]
    rfl
  have h₇ (x : M.obj U) : τ.app U x = f x := by
    have := naturality_apply τ θ.hom (M.map θ.inv x)
    rw [map_hom_inv_apply] at this
    rw [this, h₆]
    refine (map_hom_inv_apply N θ _).trans ?_
    exact congrArg f (map_hom_inv_apply M θ x)
  obtain ⟨k⟩ : Nonempty (M.obj K) := by
    obtain ⟨hK⟩ := h.isLimit
    obtain ⟨t, -⟩ := exists_unique_element hM hT
    have : PreservesLimitsOfSize.{v, v} M := (isDFunctor_limits_iff M).1 hM
    have : PreservesLimitsOfSize.{0, 0} M := preservesLimitsOfSize_shrink M
    have h₈ : (↾fun _ : PUnit.{v + 1} => t) ≫ M.map α = (↾fun _ => t) ≫ M.map β := by
      ext
      exact eM.toEquiv.injective ((m₁ t).trans (m₂ t).symm)
    exact ⟨(Fork.IsLimit.lift (isLimitForkMapOfIsLimit M h.w hK) _ h₈) ⟨⟩⟩
  have h₈ := h₇ (M.map δ k)
  rw [naturality_apply] at h₈
  have h₉ := congrArg eN.hom h₈
  simp [f, m₃, n₃] at h₉

end IsPartialConstant

/-- The identity is a localisation, at the empty family. -/
theorem isDLocalisation_id (D : ShapeClass.{w, t}) (R : Type u) [Category.{v} R] [HasDLimits D R] :
    IsDLocalisation D (fun k : PEmpty.{w + 1} => k.elim) (𝟭 R) where
  hasDLimits := inferInstance
  isDFunctor := isDFunctor_id D R
  isIso_map k := k.elim
  exists_lift _ _ _ ψ hψ _ := ⟨ψ, hψ, ⟨leftUnitor ψ⟩⟩
  bijective _ _ _ r r' _ _ :=
    ⟨fun τ τ' h => by ext X; exact congrArg (fun σ => NatTrans.app σ X) h, fun σ => ⟨σ, rfl⟩⟩

/-- The theory of a constant defined under a condition is algebraic, with the underlying set as
base: it is obtained in two rounds, first `a` and `b`, then `c`. -/
theorem exists_isPartialConstant : ∃ (R : Type (v + 1)) (_ : Category.{v} R) (U T K : R)
    (α β : T ⟶ U) (ι : K ⟶ T) (δ : K ⟶ U), IsPartialConstant α β ι δ ∧
      IsDBasic ShapeClass.limits.{v} (fun _ : PUnit.{v + 1} => U) := by
  obtain ⟨R₀, _, j₀, g₀, h₀⟩ := hasRules_limits.{v}.envelope PUnit
  have := h₀.hasDLimits
  have : HasLimitsOfSize.{v, v} R₀ := (hasDLimits_limits_iff R₀).1 inferInstance
  have : HasLimitsOfSize.{0, 0} R₀ := hasLimitsOfSizeShrink R₀
  let J := j₀.obj ⟨⟨⟩⟩
  obtain ⟨R₁, _, F₁, γ, g₁, h₁⟩ := hasRules_limits.{v}.arrowAdjunction R₀ (ULift.{v} Bool)
    (fun _ => ⊤_ R₀) (fun _ => J) g₀
  have := h₁.hasDLimits
  have : HasLimitsOfSize.{v, v} R₁ := (hasDLimits_limits_iff R₁).1 inferInstance
  have : HasLimitsOfSize.{0, 0} R₁ := hasLimitsOfSizeShrink R₁
  obtain ⟨R₂, _, F₂, ε, g₂, h₂⟩ := hasRules_limits.{v}.arrowAdjunction R₁ PUnit
    (fun _ => equalizer (γ ⟨true⟩) (γ ⟨false⟩)) (fun _ => F₁.obj J) g₁
  have := h₂.hasDLimits
  have : PreservesLimitsOfSize.{v, v} F₁ := (isDFunctor_limits_iff _).1 h₁.isDFunctor
  have : PreservesLimitsOfSize.{0, 0} F₁ := preservesLimitsOfSize_shrink F₁
  have : PreservesLimitsOfSize.{v, v} F₂ := (isDFunctor_limits_iff _).1 h₂.isDFunctor
  have : PreservesLimitsOfSize.{0, 0} F₂ := preservesLimitsOfSize_shrink F₂
  have : HasDLimits ShapeClass.limits.{v} (Type v) := (hasDLimits_limits_iff _).2 inferInstance
  have hw : F₂.map (equalizer.ι (γ ⟨true⟩) (γ ⟨false⟩)) ≫ F₂.map (γ ⟨true⟩) =
      F₂.map (equalizer.ι (γ ⟨true⟩) (γ ⟨false⟩)) ≫ F₂.map (γ ⟨false⟩) := by
    rw [← CategoryTheory.Functor.map_comp, equalizer.condition, CategoryTheory.Functor.map_comp]
  refine ⟨R₂, _, F₂.obj (F₁.obj J), F₂.obj (F₁.obj (⊤_ R₀)), _, F₂.map (γ ⟨true⟩),
    F₂.map (γ ⟨false⟩), F₂.map (equalizer.ι (γ ⟨true⟩) (γ ⟨false⟩)), ε ⟨⟩, ⟨?_, hw, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨(terminalIsTerminal.isTerminalObj F₁).isTerminalObj F₂⟩
  · exact ⟨isLimitForkMapOfIsLimit F₂ _ (equalizerIsEqualizer _ _)⟩
  · intro A a b c
    obtain ⟨M₀, k₀, ⟨e₀⟩⟩ := h₀.exists_lift (Type v) (Discrete.functor fun _ => A)
    let θ : M₀.obj J ≅ A := e₀.app ⟨⟨⟩⟩
    obtain ⟨M₁, e₁, k₁, l₁⟩ := h₁.exists_lift (Type v) M₀
      (fun b' => ↾fun _ => θ.inv (bif b'.down then a else b)) k₀
    classical
    let c₀ : A := if h : a = b then c h else a
    let c' : M₁.obj (equalizer (γ ⟨true⟩) (γ ⟨false⟩)) ⟶ M₁.obj (F₁.obj J) :=
      ↾fun _ => e₁.inv.app J (θ.inv c₀)
    obtain ⟨M₂, e₂, k₂, l₂⟩ := h₂.exists_lift (Type v) M₁ (fun _ => c') k₁
    have l₃ (b' : Bool) (t : M₂.obj (F₂.obj (F₁.obj (⊤_ R₀)))) :
        θ.hom (e₁.hom.app J (e₂.hom.app _ (M₂.map (F₂.map (γ ⟨b'⟩)) t))) =
          bif b' then a else b := by
      have l₄ := congrArg (fun m => m t) (e₂.hom.naturality (γ ⟨b'⟩))
      have l₅ := congrArg (fun m => m (e₂.hom.app _ t)) (l₁ ⟨b'⟩)
      refine (congrArg (fun z => θ.hom (e₁.hom.app J z)) l₄).trans
        ((congrArg θ.hom l₅).trans ?_)
      exact congrArg (fun m => m (bif b' then a else b)) θ.inv_hom_id
    refine ⟨M₂, e₂.app _ ≪≫ e₁.app J ≪≫ θ, k₂, l₃ true, l₃ false, fun k h => ?_⟩
    refine (congrArg (fun m => θ.hom (e₁.hom.app J (m k))) (l₂ ⟨⟩)).trans ?_
    refine (congrArg (fun m => θ.hom (m (θ.inv c₀))) (e₁.inv_hom_id_app J)).trans ?_
    refine (congrArg (fun m => m c₀) θ.inv_hom_id).trans ?_
    exact dite_eq_left h
  · intro M N f hM hN hα hβ hδ
    have cM := h₂.isDFunctor.comp _ hM
    have cN := h₂.isDFunctor.comp _ hN
    obtain ⟨τ₀, hτ₀⟩ := (h₀.bijective (Type v) (F₁ ⋙ F₂ ⋙ M) (F₁ ⋙ F₂ ⋙ N)
      (h₁.isDFunctor.comp _ cM) (h₁.isDFunctor.comp _ cN)).2 (Discrete.natTrans fun ⟨⟨⟩⟩ => f)
    have h₄ : τ₀.app J = f := congrArg (fun t => NatTrans.app t ⟨⟨⟩⟩) hτ₀
    obtain ⟨τ₁, hτ₁⟩ := h₁.surjective (Type v) _ _ τ₀ cM cN (fun ⟨b⟩ => by
      ext t
      change τ₀.app J (M.map (F₂.map (γ ⟨b⟩)) t) = _
      rw [h₄]
      cases b
      · exact hβ t _
      · exact hα t _)
    have h₅ : τ₁.app (F₁.obj J) = f := (congrArg (fun t => NatTrans.app t J) hτ₁).trans h₄
    obtain ⟨τ, hτ⟩ := h₂.surjective (Type v) _ _ τ₁ hM hN (fun _ => by
      ext t
      change τ₁.app (F₁.obj J) (M.map (ε ⟨⟩) t) = _
      rw [h₅]
      exact hδ t _)
    exact ⟨τ, (congrArg (fun t => NatTrans.app t (F₁.obj J)) hτ).trans h₅⟩
  · exact isDBasic_of_steps h₀ h₁.isDFunctor h₂.isDFunctor (isDFunctor_id _ R₂)
      (.inr (.inr ⟨_, _, _, γ, h₁⟩)) (.inr (.inr ⟨_, _, _, ε, h₂⟩))
      (.inl ⟨_, _, isDLocalisation_id _ R₂⟩) CategoryTheory.Equivalence.refl _
      (Discrete.natIso fun _ => Iso.refl _)

/-- 4gynb9uTEE4-13314 (3:41:54) [cex] and 4gynb9uTEE4-1357 (0:22:37) [prop, refuted for a given
base] An algebraic theory relative to small limits is not always obtained from its base in two steps
(arrows, then axioms): there are a category `R` with small limits and an object `U` of `R` such that
`{U} → R` is basic and is not obtained from the envelope of the point by one adjunction of arrows
followed by one adjunction of axioms. A second round is needed; that a transfinite number of rounds
may be needed is not proved here. -/
@[buffalo "4gynb9uTEE4-13314", buffalo "4gynb9uTEE4-1357"]
theorem exists_isDBasic_not_isThreeStep : ∃ (R : Type (v + 1)) (_ : Category.{v} R) (U : R),
    IsDBasic ShapeClass.limits.{v} (fun _ : PUnit.{v + 1} => U) ∧
      ¬ IsThreeStep ShapeClass.limits.{v} (fun _ : PUnit.{v + 1} => U) := by
  obtain ⟨R, _, U, _, _, _, _, _, _, h, h'⟩ := exists_isPartialConstant.{v}
  exact ⟨R, _, U, h', h.not_isThreeStep⟩

end PartialConstant

end

end Buffalo.RelativeLimits
