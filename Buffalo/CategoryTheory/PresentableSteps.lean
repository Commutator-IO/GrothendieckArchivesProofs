/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RelativeLimits
public import Buffalo.CategoryTheory.SectionsAccessible

/-!
# Buffalo, topos theory: the elementary steps for locally presentable categories

The steps of a basic sequence (`Buffalo/CategoryTheory/RelativeLimits.lean`) for the class `D` of
all small colimits: localisation at a small set of arrows, equalisation of a small set of pairs of
arrows, adjunction of a small set of arrows. Each has a solution, for every locally presentable
category `S`, which is again locally presentable:

* `localisation`: the full subcategory of the objects orthogonal to the given arrows;
* `equalisation`: the localisation at the arrows `b ⟶ Coker(f, g)`;
* `arrowAdjunction`: the category of the pairs of an object `x` of `S` and of maps
  `Hom(b k, x) ⟶ Hom(a k, x)`.

The universal properties are proved against every category `C` with small colimits. The proof uses
the right adjoints: a functor `S ⥤ C` that commutes with small colimits has a right adjoint.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:06:26, 2:00:40
* Kelly's book on enriched categories, ch. 6
-/

@[expose] public section

universe w v u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor Cardinal
open Buffalo.Topos.Envelope Buffalo.Topos.Envelope.FunctorAccessible

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Small colimits as a class `D` -/

/-- For `D''` all small categories, the objects of `Cat_D` are the cocomplete categories. -/
theorem hasDLimits_colimits_iff (C : Type u) [Category.{v} C] :
    HasDLimits ShapeClass.colimits.{w} C ↔ HasColimitsOfSize.{w, w} C := by
  constructor
  · intro h
    exact ⟨fun J _ => h.hasColimitsOfShape ⟨J, _⟩⟩
  · intro _
    exact ⟨fun i => i.elim, fun ⟨J, _⟩ => inferInstanceAs (HasColimitsOfShape J C)⟩

/-- For `D''` all small categories, the `D`-functors are the cocontinuous functors. -/
theorem isDFunctor_colimits_iff {C : Type u₁} [Category.{v} C] {E : Type u₂} [Category.{w} E]
    (F : C ⥤ E) : IsDFunctor ShapeClass.colimits.{u} F ↔ PreservesColimitsOfSize.{u, u} F := by
  constructor
  · intro h
    exact ⟨fun {J} _ => h.2 ⟨J, _⟩⟩
  · intro _
    exact ⟨fun i => i.elim, fun ⟨J, _⟩ => inferInstanceAs (PreservesColimitsOfShape J F)⟩

theorem isLocallyPresentable_of {S : Type u} [Category.{v} S] [IsAccessibleCategory.{w} S]
    [HasColimitsOfSize.{w, w} S] : IsLocallyPresentable.{w} S := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} S
  exact ⟨κ, inferInstance, { }⟩

section

variable {S : Type u} [Category.{v} S]

/-- A cocontinuous functor from a locally presentable category is a left adjoint. -/
theorem IsDFunctor.isLeftAdjoint [IsLocallyPresentable.{v} S] {C : Type u₁} [Category.{v} C]
    [HasColimitsOfSize.{v, v} C] {ψ : S ⥤ C} (h : IsDFunctor ShapeClass.colimits.{v} ψ) :
    ψ.IsLeftAdjoint :=
  (isLeftAdjoint_iff ψ).2 ((isDFunctor_colimits_iff ψ).1 h)

theorem isDFunctor_of_isLeftAdjoint {C : Type u₁} [Category.{v} C] {ψ : S ⥤ C}
    [ψ.IsLeftAdjoint] : IsDFunctor ShapeClass.colimits.{v} ψ :=
  (isDFunctor_colimits_iff ψ).2 inferInstance

/-- Restriction along a localisation functor is fully faithful. -/
theorem whiskerLeft_bijective_of_isLocalization {Q : Type u₁} [Category.{w} Q] (l : Q ⥤ S)
    (W : MorphismProperty Q) [hl : l.IsLocalization W] {C : Type u₂} [Category.{u₃} C]
    (r r' : S ⥤ C) :
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft l τ) :=
  ⟨fun _ _ h => (Localization.whiskeringLeftFunctor' l W C).map_injective h,
    fun σ => ⟨(Localization.whiskeringLeftFunctor' l W C).preimage σ,
      (Localization.whiskeringLeftFunctor' l W C).map_preimage σ⟩⟩

/-- For `L` left adjoint to `R`, composition with `L f` is bijective on arrows to `c` if and only if
composition with `f` is bijective on arrows to `R c`. -/
theorem precomp_bijective_iff {C : Type u₂} [Category.{w} C] {L : S ⥤ C} {R : C ⥤ S} (adj : L ⊣ R)
    {x y : S} (f : x ⟶ y) (c : C) : Function.Bijective (fun g : L.obj y ⟶ c => L.map f ≫ g) ↔
      Function.Bijective (fun g : y ⟶ R.obj c => f ≫ g) := by
  rw [← Function.Bijective.of_comp_iff' (adj.homEquiv x c).bijective,
    ← Function.Bijective.of_comp_iff _ (adj.homEquiv y c).bijective]
  have e : (adj.homEquiv x c) ∘ (fun g : L.obj y ⟶ c => L.map f ≫ g) =
      (fun g : y ⟶ R.obj c => f ≫ g) ∘ (adj.homEquiv y c) :=
    funext (fun g => adj.homEquiv_naturality_left f g)
  rw [e]

/-- Restriction along a dense functor is fully faithful on left adjoint functors. -/
theorem whiskerLeft_bijective_of_isDense {Q : Type u₁} [Category.{w} Q] (l : Q ⥤ S) [l.IsDense]
    {C : Type u₂} [Category.{v} C] (r r' : S ⥤ C) [r.IsLeftAdjoint] :
    Function.Bijective (fun τ : r ⟶ r' => whiskerLeft l τ) := by
  have : (𝟭 S ⋙ r).IsLeftKanExtension
      (whiskerRight (rightUnitor l).inv r ≫ (Functor.associator _ _ _).hom) :=
    PreservesLeftKanExtension.preserves _ _
  have h := ((𝟭 S ⋙ r).homEquivOfIsLeftKanExtension
    (whiskerRight (rightUnitor l).inv r ≫ (Functor.associator _ _ _).hom) r').bijective
  have e : (fun τ : r ⟶ r' => whiskerLeft l τ) = ((𝟭 S ⋙ r).homEquivOfIsLeftKanExtension
      (whiskerRight (rightUnitor l).inv r ≫ (Functor.associator _ _ _).hom) r') := by
    funext τ
    ext X
    simp [homEquivOfIsLeftKanExtension]
  rw [e]
  exact h

end

/-! ## Localisation -/

section Localisation

variable {S : Type u} [Category.{v} S] [IsLocallyPresentable.{v} S] {κ : Type v}
  (s : κ → Arrow S)

/-- The full subcategory of the objects `x` such that `Hom(-, x)` inverts the arrows `s k`. -/
abbrev LocalObjects := (MorphismProperty.ofHoms fun k => (s k).hom).isLocal.FullSubcategory

instance : MorphismProperty.IsSmall.{v} (MorphismProperty.ofHoms fun k => (s k).hom) := by
  infer_instance

instance : IsLocallyPresentable.{v} (LocalObjects s) := isLocallyPresentable_isLocal' _

instance : (ObjectProperty.ι (MorphismProperty.ofHoms fun k => (s k).hom).isLocal).IsRightAdjoint :=
  isRightAdjoint_ι_isLocal' _

/-- The localisation functor: the left adjoint of the inclusion. -/
def localisation : S ⥤ LocalObjects s := (ObjectProperty.ι _).leftAdjoint

/-- `localisation s` is left adjoint to the inclusion. -/
def localisationAdj : localisation s ⊣ ObjectProperty.ι _ := Adjunction.ofIsRightAdjoint _

theorem isIso_of_forall_bijective {S : Type u} [Category.{v} S] {X Y : S} (f : X ⟶ Y)
    (h : ∀ Z, Function.Bijective (fun g : Y ⟶ Z => f ≫ g)) : IsIso f := by
  obtain ⟨g, hg⟩ := (h X).2 (𝟙 X)
  exact ⟨g, hg, (h Y).1 (by
    dsimp only at hg ⊢
    rw [← Category.assoc, hg, Category.id_comp, Category.comp_id])⟩

/-- A small set of arrows of a locally presentable category can be inverted, in the 2-category of
the cocomplete categories, by the localisation onto the orthogonal objects, which is locally
presentable. -/
theorem localisation_isDLocalisation :
    IsDLocalisation ShapeClass.colimits.{v} s (localisation s) where
  hasDLimits := (hasDLimits_colimits_iff _).2 inferInstance
  isDFunctor := (isDFunctor_colimits_iff _).2
    (localisationAdj s).leftAdjoint_preservesColimits
  isIso_map k := by
    exact isIso_of_forall_bijective _ (fun Z => (precomp_bijective_iff (localisationAdj s) _ Z).2
      (Z.property _ (MorphismProperty.ofHoms.mk k)))
  exists_lift C _ _ ψ hψ hs := by
    have := (hasDLimits_colimits_iff C).1 inferInstance
    have := hψ.isLeftAdjoint
    let adj := Adjunction.ofIsLeftAdjoint ψ
    let G' : C ⥤ LocalObjects s := ObjectProperty.lift _ ψ.rightAdjoint (by
      rintro c _ _ _ ⟨k⟩
      have := hs k
      exact (precomp_bijective_iff adj _ c).1
        ((asIso (ψ.map (s k).hom)).homFromEquiv.symm.bijective))
    let adj' : ObjectProperty.ι _ ⋙ ψ ⊣ G' := adj.restrictFullyFaithful
      (ObjectProperty.fullyFaithfulι _) (FullyFaithful.id C) (Iso.refl _) (Iso.refl _)
    have := adj'.isLeftAdjoint
    exact ⟨_, isDFunctor_of_isLeftAdjoint, ⟨((localisationAdj s).comp adj').leftAdjointUniq adj⟩⟩
  bijective C _ _ r r' _ _ := by
    exact whiskerLeft_bijective_of_isLocalization (localisation s) _
      (hl := (localisationAdj s).isLocalization) r r'

end Localisation

/-! ## Equalisation -/

section Equalisation

variable {S : Type u} [Category.{v} S] [IsLocallyPresentable.{v} S] {κ : Type v}
  {a b : κ → S} (f g : ∀ k, a k ⟶ b k)

/-- The arrows `b k ⟶ Coker(f k, g k)`. -/
def cokerArrows (k : κ) : Arrow S := Arrow.mk (coequalizer.π (f k) (g k))

/-- A small set of pairs of arrows of a locally presentable category can be made equal, in the
2-category of the cocomplete categories, by a localisation, which is locally presentable. -/
theorem localisation_isDEqualisation : IsDEqualisation ShapeClass.colimits.{v} f g
    (localisation (cokerArrows f g)) where
  hasDLimits := (localisation_isDLocalisation _).hasDLimits
  isDFunctor := (localisation_isDLocalisation _).isDFunctor
  map_eq k := by
    have : IsIso ((localisation (cokerArrows f g)).map (coequalizer.π (f k) (g k))) :=
      (localisation_isDLocalisation (cokerArrows f g)).isIso_map k
    rw [← cancel_mono ((localisation (cokerArrows f g)).map (coequalizer.π (f k) (g k))),
      ← Functor.map_comp, coequalizer.condition, Functor.map_comp]
  exists_lift C _ _ ψ hψ h := by
    refine (localisation_isDLocalisation (cokerArrows f g)).exists_lift C ψ hψ (fun k => ?_)
    have := (hasDLimits_colimits_iff C).1 inferInstance
    have := hψ.isLeftAdjoint
    let adj := Adjunction.ofIsLeftAdjoint ψ
    refine isIso_of_forall_bijective _ (fun c => (precomp_bijective_iff adj _ c).2
      ⟨fun _ _ h => (cancel_epi (coequalizer.π (f k) (g k))).1 h, fun (m : b k ⟶ _) => ?_⟩)
    refine ⟨coequalizer.desc m ?_, coequalizer.π_desc _ _⟩
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm, h k]
  bijective := (localisation_isDLocalisation _).bijective

end Equalisation

/-! ## Adjunction of arrows -/

section ArrowAdjunction

variable {S : Type (v + 1)} [Category.{v} S] {κ : Type v} (a b : κ → S)

/-- `x ↦ (Hom(a k, x))_k`. -/
abbrev homs (a : κ → S) : S ⥤ ∀ _ : κ, Type v := Functor.pi' (fun k => coyoneda.obj (op (a k)))

/-- The objects `x` of `S` with maps `Hom(b k, x) ⟶ Hom(a k, x)`. -/
abbrev WithArrows := Inserter (homs b) (homs a)

/-- The functor forgetting the maps `Hom(b k, x) ⟶ Hom(a k, x)`. -/
abbrev forgetArrows : WithArrows a b ⥤ S := Inserter.proj _ _

variable {a b}

/-- The structure map `Hom(b k, x) ⟶ Hom(a k, x)`. -/
def WithArrows.act (x : WithArrows a b) {k : κ} (h : b k ⟶ x.obj) : a k ⟶ x.obj := x.hom k h

theorem WithArrows.act_comp {x y : WithArrows a b} (f : x ⟶ y) {k : κ} (h : b k ⟶ x.obj) :
    y.act (h ≫ f.hom) = x.act h ≫ f.hom :=
  congrArg (fun t => t h) (congrFun f.comm k)

variable [IsLocallyPresentable.{v} S]

instance (c : κ → S) (k : κ) : (coyoneda.obj (op (c k))).IsAccessible.{v} :=
  inferInstanceAs (IsPresentable.{v} (c k))

instance (c : κ → S) : (homs c).IsAccessible.{v} := pi'_isAccessible _

instance (c : κ → S) (K : Type v) [SmallCategory K] : PreservesLimitsOfShape K (homs c) :=
  pi'_preservesLimitsOfShape _ K

instance : IsAccessibleCategory.{v} (WithArrows a b) :=
  (inserter_isAccessibleCategory (homs b) (homs a)).1

instance : HasLimitsOfSize.{v, v} S := hasLimits_of_isAccessibleCategory S

instance : IsLocallyPresentable.{v} (WithArrows a b) := by
  have : HasLimitsOfSize.{v, v} (WithArrows a b) := ⟨fun _ _ => inferInstance⟩
  have := hasColimits_of_isAccessibleCategory (A := WithArrows a b)
  exact isLocallyPresentable_of

variable (a b) in
theorem forgetArrows_isRightAdjoint : (forgetArrows a b).IsRightAdjoint :=
  (isRightAdjoint_iff _).2 ⟨⟨fun {_} _ => inferInstance⟩,
    (inserter_isAccessibleCategory (homs b) (homs a)).2⟩

variable (a b) in
/-- The free object on an object of `S`: the left adjoint of the forgetful functor. -/
def freeArrows : S ⥤ WithArrows a b :=
  have := forgetArrows_isRightAdjoint a b
  (forgetArrows a b).leftAdjoint

variable (a b) in
/-- `freeArrows` is left adjoint to `forgetArrows`. -/
def freeArrowsAdj : freeArrows a b ⊣ forgetArrows a b :=
  have := forgetArrows_isRightAdjoint a b
  Adjunction.ofIsRightAdjoint _

variable (a b) in
/-- The adjoined arrow `F (a k) ⟶ F (b k)`. -/
def newArrow (k : κ) : (freeArrows a b).obj (a k) ⟶ (freeArrows a b).obj (b k) :=
  ((freeArrowsAdj a b).homEquiv _ _).symm
    (WithArrows.act _ ((freeArrowsAdj a b).unit.app (b k)))

theorem homEquiv_newArrow {x : WithArrows a b} {k : κ} (t : (freeArrows a b).obj (b k) ⟶ x) :
    (freeArrowsAdj a b).homEquiv _ _ (newArrow a b k ≫ t) =
      x.act ((freeArrowsAdj a b).homEquiv _ _ t) := by
  rw [Adjunction.homEquiv_naturality_right, newArrow, Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit]
  exact (WithArrows.act_comp t _).symm

/-- A natural transformation of left adjoints and its conjugate, on arrows. -/
theorem homEquiv_conjugate {A : Type u₁} [Category.{w} A] {C : Type u₂} [Category.{u₃} C]
    {L L' : A ⥤ C} {R R' : C ⥤ A} (adj : L ⊣ R) (adj' : L' ⊣ R') (σ : L ⟶ L') {x : A} {c : C}
    (m : L'.obj x ⟶ c) : adj.homEquiv _ _ (σ.app x ≫ m) =
      adj'.homEquiv _ _ m ≫ (conjugateEquiv adj' adj σ).app c := by
  have h := unit_conjugateEquiv adj' adj σ x
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← h,
    Category.assoc, Category.assoc, (conjugateEquiv adj' adj σ).naturality]

section Lift

variable {C : Type u} [Category.{v} C] {ψ : S ⥤ C} {R : C ⥤ S} (adj : ψ ⊣ R)
  (β : ∀ k, ψ.obj (a k) ⟶ ψ.obj (b k))

/-- For `h : b k ⟶ R c`, that is, `ψ (b k) ⟶ c`, the composite with `β`. -/
def res {c : C} {k : κ} (h : b k ⟶ R.obj c) : a k ⟶ R.obj c :=
  adj.homEquiv _ _ (β k ≫ (adj.homEquiv _ _).symm h)

omit [IsLocallyPresentable.{v} S] in
theorem res_homEquiv {c : C} {k : κ} (h : ψ.obj (b k) ⟶ c) :
    res adj β (adj.homEquiv _ _ h) = adj.homEquiv _ _ (β k ≫ h) := by
  rw [res, Equiv.symm_apply_apply]

omit [IsLocallyPresentable.{v} S] in
theorem res_comp {c c' : C} {k : κ} (h : b k ⟶ R.obj c) (m : c ⟶ c') :
    res adj β (h ≫ R.map m) = res adj β h ≫ R.map m := by
  obtain ⟨h, rfl⟩ := (adj.homEquiv _ _).surjective h
  rw [← adj.homEquiv_naturality_right, res_homEquiv, res_homEquiv, ← adj.homEquiv_naturality_right,
    Category.assoc]

/-- The functor `c ↦ (R c, h ↦ h ∘ β)`. -/
@[reducible]
def arrowsOf : C ⥤ WithArrows a b where
  obj c := { obj := R.obj c, hom := fun _ => ↾fun h => res adj β h }
  map {c c'} m :=
    { hom := R.map m
      comm := funext (fun k => by
        ext h
        exact res_comp adj β h m) }
  map_id c := Inserter.hom_ext (R.map_id c)
  map_comp f g := Inserter.hom_ext (R.map_comp f g)

omit [IsLocallyPresentable.{v} S] in
theorem arrowsOf_isRightAdjoint [HasColimitsOfSize.{v, v} C] :
    (arrowsOf adj β).IsRightAdjoint := by
  refine isRightAdjoint_of_leftAdjointObjIsDefined_eq_top ?_
  ext x
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  let p₁ : (∐ fun i : Σ k, (b k ⟶ x.obj) => ψ.obj (a i.1)) ⟶ ψ.obj x.obj :=
    Sigma.desc (fun i => ψ.map (x.act i.2))
  let p₂ : (∐ fun i : Σ k, (b k ⟶ x.obj) => ψ.obj (a i.1)) ⟶ ψ.obj x.obj :=
    Sigma.desc (fun i => β i.1 ≫ ψ.map i.2)
  have key {c : C} (n : ψ.obj x.obj ⟶ c) : p₁ ≫ n = p₂ ≫ n ↔ ∀ (k : κ) (h : b k ⟶ x.obj),
      res adj β (h ≫ adj.homEquiv _ _ n) = x.act h ≫ adj.homEquiv _ _ n := by
    have e {k : κ} (h : b k ⟶ x.obj) :
        (res adj β (h ≫ adj.homEquiv _ _ n) = x.act h ≫ adj.homEquiv _ _ n) ↔
          ψ.map (x.act h) ≫ n = β k ≫ ψ.map h ≫ n := by
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, res_homEquiv,
        (adj.homEquiv _ _).apply_eq_iff_eq]
      exact eq_comm
    constructor
    · intro h k m
      rw [e]
      simpa [p₁, p₂] using congrArg (Sigma.ι (fun i : Σ k, (b k ⟶ x.obj) => ψ.obj (a i.1))
        ⟨k, m⟩ ≫ ·) h
    · intro h
      refine Sigma.hom_ext _ _ (fun i => ?_)
      simpa [p₁, p₂] using (e i.2).1 (h i.1 i.2)
  let E (c : C) : (coequalizer p₁ p₂ ⟶ c) ≃ (x ⟶ (arrowsOf adj β).obj c) :=
    { toFun := fun m =>
        { hom := adj.homEquiv _ _ (coequalizer.π p₁ p₂ ≫ m)
          comm := funext (fun k => by
            ext h
            exact (key _).1 (coequalizer.condition_assoc _ _ m) k h) }
      invFun := fun t => coequalizer.desc ((adj.homEquiv _ _).symm t.hom)
        ((key _).2 (fun k h => by
          rw [Equiv.apply_symm_apply]
          exact WithArrows.act_comp t h))
      left_inv := fun m => by
        apply coequalizer.hom_ext
        rw [coequalizer.π_desc, Equiv.symm_apply_apply]
      right_inv := fun t => Inserter.hom_ext (by
        dsimp only
        rw [coequalizer.π_desc, Equiv.apply_symm_apply]) }
  exact ⟨coequalizer p₁ p₂, ⟨
    { homEquiv := fun {c} => E c
      homEquiv_comp := fun {c c'} g f => Inserter.hom_ext (by
        change adj.homEquiv _ _ (coequalizer.π p₁ p₂ ≫ f ≫ g) =
          adj.homEquiv _ _ (coequalizer.π p₁ p₂ ≫ f) ≫ R.map g
        rw [← adj.homEquiv_naturality_right, Category.assoc]) }⟩⟩

end Lift

section Transfer

variable {C : Type u} [Category.{v} C]

theorem homEquiv_map_newArrow {r : WithArrows a b ⥤ C} {T : C ⥤ WithArrows a b} (adj : r ⊣ T)
    {k : κ} {c : C} (m : r.obj ((freeArrows a b).obj (b k)) ⟶ c) :
    ((freeArrowsAdj a b).comp adj).homEquiv _ _ (r.map (newArrow a b k) ≫ m) =
      (T.obj c).act (((freeArrowsAdj a b).comp adj).homEquiv _ _ m) := by
  rw [Adjunction.comp_homEquiv]
  change (freeArrowsAdj a b).homEquiv _ _ (adj.homEquiv _ _ _) =
    (T.obj c).act ((freeArrowsAdj a b).homEquiv _ _ (adj.homEquiv _ _ m))
  rw [adj.homEquiv_naturality_left, homEquiv_newArrow]

variable {r r' : WithArrows a b ⥤ C} [r.IsLeftAdjoint] [r'.IsLeftAdjoint]

omit [r'.IsLeftAdjoint] in
theorem whiskerLeft_freeArrows_injective :
    Function.Injective (fun τ : r ⟶ r' => whiskerLeft (freeArrows a b) τ) := by
  intro τ τ' h
  ext x
  rw [← cancel_epi (r.map ((freeArrowsAdj a b).counit.app x))]
  refine ((τ.naturality ((freeArrowsAdj a b).counit.app x)).trans ?_).trans
    (τ'.naturality ((freeArrowsAdj a b).counit.app x)).symm
  exact congrArg (· ≫ _) (congrArg (fun t => NatTrans.app t x.obj) h)

theorem whiskerLeft_freeArrows_surjective (σ : freeArrows a b ⋙ r ⟶ freeArrows a b ⋙ r')
    (h : ∀ k, r.map (newArrow a b k) ≫ σ.app (b k) = σ.app (a k) ≫ r'.map (newArrow a b k)) :
    ∃ τ : r ⟶ r', whiskerLeft (freeArrows a b) τ = σ := by
  let adj := Adjunction.ofIsLeftAdjoint r
  let adj' := Adjunction.ofIsLeftAdjoint r'
  let t := conjugateEquiv ((freeArrowsAdj a b).comp adj') ((freeArrowsAdj a b).comp adj) σ
  have ht (c : C) (k : κ) (m : b k ⟶ (r'.rightAdjoint.obj c).obj) :
      (r.rightAdjoint.obj c).act (m ≫ t.app c) = (r'.rightAdjoint.obj c).act m ≫ t.app c := by
    obtain ⟨m, rfl⟩ := (((freeArrowsAdj a b).comp adj').homEquiv _ _).surjective m
    rw [← homEquiv_map_newArrow]
    refine (congrArg _ (homEquiv_conjugate _ _ σ m).symm).trans ?_
    refine (homEquiv_map_newArrow adj _).symm.trans ?_
    refine Eq.trans ?_ (homEquiv_conjugate _ _ σ _)
    rw [← Category.assoc, h k, Category.assoc]
  let t' : r'.rightAdjoint ⟶ r.rightAdjoint :=
    { app := fun c =>
        { hom := t.app c
          comm := funext (fun k => by
            ext m
            exact ht c k m) }
      naturality := fun _ _ f => Inserter.hom_ext (t.naturality f) }
  refine ⟨(conjugateEquiv adj' adj).symm t', ?_⟩
  apply (conjugateEquiv ((freeArrowsAdj a b).comp adj') ((freeArrowsAdj a b).comp adj)).injective
  rw [conjugateEquiv_whiskerLeft, Equiv.apply_symm_apply]
  rfl

end Transfer

variable (a b) in
/-- A small set of arrows can be adjoined to a locally presentable category in the 2-category of
the cocomplete categories: the solution is the functor `freeArrows`, from `S` to the category of the
objects `x` of `S` with maps `Hom(b k, x) ⟶ Hom(a k, x)`, which is locally presentable. -/
theorem freeArrows_isArrowAdjunction :
    IsArrowAdjunction ShapeClass.colimits.{v} a b (freeArrows a b) (newArrow a b) where
  hasDLimits := (hasDLimits_colimits_iff _).2 inferInstance
  isDFunctor := (isDFunctor_colimits_iff _).2 (freeArrowsAdj a b).leftAdjoint_preservesColimits
  exists_lift C _ _ ψ β hψ := by
    have := (hasDLimits_colimits_iff C).1 inferInstance
    have := hψ.isLeftAdjoint
    let adj := Adjunction.ofIsLeftAdjoint ψ
    have := arrowsOf_isRightAdjoint adj β
    let adj' := Adjunction.ofIsRightAdjoint (arrowsOf adj β)
    let e : freeArrows a b ⋙ (arrowsOf adj β).leftAdjoint ≅ ψ :=
      ((freeArrowsAdj a b).comp adj').leftAdjointUniq adj
    have he (x : S) : ((freeArrowsAdj a b).comp adj').homEquiv _ _ (e.hom.app x) =
      adj.unit.app x := Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ x
    refine ⟨_, e, isDFunctor_of_isLeftAdjoint, fun k => ?_⟩
    apply (((freeArrowsAdj a b).comp adj').homEquiv _ _).injective
    refine (homEquiv_map_newArrow adj' _).trans ?_
    rw [Adjunction.homEquiv_naturality_right, he, he]
    change res adj β (adj.unit.app (b k)) = _
    rw [← adj.homEquiv_id, res_homEquiv, Category.comp_id, adj.homEquiv_unit]
    rfl
  injective C _ _ r r' hr hr' := by
    have := (hasDLimits_colimits_iff C).1 inferInstance
    have := hr.isLeftAdjoint
    have := hr'.isLeftAdjoint
    exact whiskerLeft_freeArrows_injective
  surjective C _ _ r r' σ hr hr' h := by
    have := (hasDLimits_colimits_iff C).1 inferInstance
    have := hr.isLeftAdjoint
    have := hr'.isLeftAdjoint
    exact whiskerLeft_freeArrows_surjective σ h

end ArrowAdjunction

end

end Buffalo.RelativeLimits
