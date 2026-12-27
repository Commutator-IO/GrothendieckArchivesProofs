/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Birkhoff's theorem

A theory defined by finite products is a small category `R` with finite products; its models are the
functors `R ⥤ Set` commuting with finite products (`IsModel`). An equation is a pair of arrows
`f, g : r ⟶ s` of `R`, satisfied by the models `M` such that `M(f) = M(g)`.

* `birkhoff_reflection`: a class of models stable under products and submodels is reflective, the
  reflection of `M` being its largest quotient in the class (4gynb9uTEE4-24671);
* `birkhoff`: if every object of `R` is a finite power of a single object, a class of models stable
  under products, submodels and quotients is defined by equations (4gynb9uTEE4-24608);
* `quotient_models_isEquivalence`: a class of models defined by equations is the category of
  models of a quotient `R ⥤ R'`, bijective on objects and surjective on arrows
  (4gynb9uTEE4-24866).

The hypothesis of a single base object cannot be omitted: see
`Buffalo.CategoryTheory.BirkhoffSorts`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:50:08–6:54:26
* G. Birkhoff, *On the structure of abstract algebras*, Proc. Cambridge Philos. Soc. 31 (1935)
-/

@[expose] public section

universe w v u u₁

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## Models of a theory defined by finite products -/

section Models

variable {R : Type u₁} [Category.{v} R]

/-- The models in sets of the theory `R`: the functors commuting with finite products. -/
def IsModel : ObjectProperty (R ⥤ Type u) := fun M => PreservesFiniteProducts M

variable {ι : Type w} {X : ι → R} {r : R} {p : ∀ i, r ⟶ X i}

theorem IsModel.exists_elem [Finite ι] {M : R ⥤ Type u} (hM : IsModel M)
    (hr : IsLimit (Fan.mk r p)) (y : ∀ i, M.obj (X i)) :
    ∃ a : M.obj r, ∀ i, M.map (p i) a = y i := by
  have : PreservesFiniteProducts M := hM
  have h := isLimitFanMkObjOfIsLimit M X p hr
  let s : (Discrete.functor (fun i => M.obj (X i))).sections :=
    ⟨fun i => y i.as, by rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩; rfl⟩
  exact ⟨(Types.isLimitEquivSections h).symm s, fun i =>
    Types.isLimitEquivSections_symm_apply h s ⟨i⟩⟩

theorem IsModel.ext_elem [Finite ι] {M : R ⥤ Type u} (hM : IsModel M)
    (hr : IsLimit (Fan.mk r p)) {a b : M.obj r} (h : ∀ i, M.map (p i) a = M.map (p i) b) :
    a = b := by
  have : PreservesFiniteProducts M := hM
  have h' := isLimitFanMkObjOfIsLimit M X p hr
  apply (Types.isLimitEquivSections h').injective
  refine Subtype.ext (funext ?_)
  rintro ⟨i⟩
  exact h i

/-- A functor `R ⥤ Set` is a model if it transforms the products of finite families into
products. -/
theorem isModel_of_bijective [HasFiniteProducts R] {M : R ⥤ Type u}
    (h₁ : ∀ (n : ℕ) (X : Fin n → R) (y : ∀ i, M.obj (X i)),
      ∃ a : M.obj (∏ᶜ X), ∀ i, M.map (Pi.π X i) a = y i)
    (h₂ : ∀ (n : ℕ) (X : Fin n → R) (a b : M.obj (∏ᶜ X)),
      (∀ i, M.map (Pi.π X i) a = M.map (Pi.π X i) b) → a = b) : IsModel M := by
  refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
  have (X : Fin n → R) : PreservesLimit (Discrete.functor X) M := by
    refine preservesLimit_of_preserves_limit_cone (productIsProduct X)
      ((isLimitMapConeFanMkEquiv M X (Pi.π X)).symm ?_)
    refine ((Types.isLimit_iff_bijective_sectionOfCone _).2 ⟨fun a b hab => ?_, fun s => ?_⟩).some
    · exact h₂ n X a b (fun i => congrFun (congrArg Subtype.val hab) ⟨i⟩)
    · obtain ⟨a, ha⟩ := h₁ n X (fun i => s.val ⟨i⟩)
      exact ⟨a, Subtype.ext (funext fun i => ha i.as)⟩
  exact preservesLimit_of_iso_diagram M Discrete.natIsoFunctor.symm

/-- The product of a family of functors, computed argumentwise. -/
@[simps]
def piFunctor {J : Type u} (N : J → R ⥤ Type u) : R ⥤ Type u where
  obj r := ∀ j, (N j).obj r
  map f := ↾fun y j => (N j).map f (y j)

/-- The projections of the product. -/
def piFunctorProj {J : Type u} (N : J → R ⥤ Type u) (j : J) : piFunctor N ⟶ N j where
  app r := ↾fun y => y j

/-- `piFunctor N` is the product of the `N j`. -/
def piFunctorIsLimit {J : Type u} (N : J → R ⥤ Type u) :
    IsLimit (Fan.mk (piFunctor N) (piFunctorProj N)) :=
  Fan.IsLimit.mk _
    (fun s => { app := fun r => ↾fun z j => (s.proj j).app r z
                naturality := fun r r' f => by
                  ext z
                  funext j
                  exact ConcreteCategory.congr_hom ((s.proj j).naturality f) z })
    (fun s j => rfl)
    (fun s m hm => by
      ext r z
      funext j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm j) r) z)

/-- The image of a natural transformation. -/
@[simps]
def imageFunctor {M N : R ⥤ Type u} (φ : M ⟶ N) : R ⥤ Type u where
  obj r := Set.range (φ.app r)
  map {r s} f := ↾fun y => ⟨N.map f y.val, by
    obtain ⟨a, ha⟩ := y.property
    exact ⟨M.map f a, by rw [← ha]; exact NatTrans.naturality_apply φ f a⟩⟩

/-- The surjection of `M` onto the image. -/
def toImageFunctor {M N : R ⥤ Type u} (φ : M ⟶ N) : M ⟶ imageFunctor φ where
  app r := ↾fun a => ⟨φ.app r a, a, rfl⟩
  naturality r s f := by
    ext a
    refine Subtype.ext ?_
    exact NatTrans.naturality_apply φ f a

/-- The inclusion of the image. -/
def imageFunctorι {M N : R ⥤ Type u} (φ : M ⟶ N) : imageFunctor φ ⟶ N where
  app r := ↾fun a => a.val

theorem isModel_imageFunctor [HasFiniteProducts R] {M N : R ⥤ Type u} (φ : M ⟶ N)
    (hM : IsModel M) (hN : IsModel N) : IsModel (imageFunctor φ) := by
  refine isModel_of_bijective (fun n X y => ?_) (fun n X a b h => ?_)
  · choose z hz using fun i => (y i).property
    obtain ⟨a, ha⟩ := hM.exists_elem (productIsProduct X) z
    refine ⟨⟨φ.app _ a, a, rfl⟩, fun i => Subtype.ext ?_⟩
    refine (NatTrans.naturality_apply φ (Pi.π X i) a).symm.trans ?_
    exact (congrArg _ (ha i)).trans (hz i)
  · exact Subtype.ext (hN.ext_elem (productIsProduct X) (fun i => congrArg Subtype.val (h i)))

end Models

/-! ## Classes of models stable under products and submodels -/

section Classes

variable {R : Type u} [SmallCategory R] [HasFiniteProducts R] (P : ObjectProperty (R ⥤ Type u))

/-- `P` is a class of models of `R` stable under small products and under submodels (in
particular, under isomorphisms). -/
structure IsStableClass : Prop where
  isModel : P ≤ IsModel
  pi : ∀ {J : Type u} (N : J → R ⥤ Type u), (∀ j, P (N j)) → P (piFunctor N)
  sub : ∀ {M N : R ⥤ Type u} (φ : M ⟶ N), IsModel M → P N →
    (∀ r, Function.Injective (φ.app r)) → P M

/-- `P` is a class of models of `R` stable under small products, submodels and quotients. -/
structure IsBirkhoffClass : Prop extends IsStableClass P where
  quot : ∀ {M N : R ⥤ Type u} (φ : M ⟶ N), IsModel N → P M →
    (∀ r, Function.Surjective (φ.app r)) → P N

variable {P}

/-- 4gynb9uTEE4-24671 (6:51:11) [prop] Let `P` be a class of models of a theory defined by finite
products, stable under products and submodels. Every model `M` has a largest quotient `Q` in `P`,
which is its reflection in `P`: the arrows from `M` to an object of `P` factor uniquely
through `Q` ... -/
@[buffalo "4gynb9uTEE4-24671"]
theorem birkhoff_reflection (hP : IsStableClass P) (M : R ⥤ Type u) (hM : IsModel M) :
    ∃ (Q : R ⥤ Type u) (π : M ⟶ Q), P Q ∧ (∀ r, Function.Surjective (π.app r)) ∧
      ∀ (N : R ⥤ Type u) (φ : M ⟶ N), P N → ∃! ψ : Q ⟶ N, π ≫ ψ = φ := by
  let J : Type u := {t : Σ r : R, M.obj r × M.obj r //
    ∃ (N : R ⥤ Type u) (φ : M ⟶ N), P N ∧ φ.app t.1 t.2.1 ≠ φ.app t.1 t.2.2}
  choose N φ hN hφ using fun t : J => t.property
  let Φ : M ⟶ piFunctor N :=
    { app := fun r => ↾fun a t => (φ t).app r a
      naturality := fun r s f => by
        ext a
        funext t
        exact NatTrans.naturality_apply (φ t) f a }
  have hQ : P (imageFunctor Φ) := hP.sub (imageFunctorι Φ)
    (isModel_imageFunctor Φ hM (hP.isModel _ (hP.pi N hN))) (hP.pi N hN)
    (fun r => Subtype.val_injective)
  have hsurj (r : R) : Function.Surjective ((toImageFunctor Φ).app r) := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨imageFunctor Φ, toImageFunctor Φ, hQ, hsurj, fun N' ψ hN' => ?_⟩
  have key (r : R) (a b : M.obj r) (h : Φ.app r a = Φ.app r b) : ψ.app r a = ψ.app r b := by
    by_contra hne
    exact hφ ⟨⟨r, a, b⟩, N', ψ, hN', hne⟩ (congrFun h _)
  have hc (r : R) (a : M.obj r) :
      ψ.app r (((toImageFunctor Φ).app r a).property.choose) = ψ.app r a :=
    key r _ _ ((toImageFunctor Φ).app r a).property.choose_spec
  refine ⟨{ app := fun r => ↾fun y => ψ.app r y.property.choose
            naturality := fun r s f => ?_ }, ?_, fun χ hχ => ?_⟩
  · ext y
    obtain ⟨a, rfl⟩ := hsurj r y
    refine Eq.trans ?_ (congrArg (N'.map f) (hc r a)).symm
    refine Eq.trans ?_ (NatTrans.naturality_apply ψ f a)
    have := NatTrans.naturality_apply (toImageFunctor Φ) f a
    exact (congrArg (fun z : (imageFunctor Φ).obj s => ψ.app s z.property.choose) this.symm).trans
      (hc s _)
  · ext r a
    exact hc r a
  · ext r y
    obtain ⟨a, rfl⟩ := hsurj r y
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hχ r) a).trans (hc r a).symm

/-- ... so that the inclusion of the full subcategory `P` in the category of models has a left
adjoint. -/
@[buffalo "4gynb9uTEE4-24671"]
theorem birkhoff_isRightAdjoint (hP : IsStableClass P) :
    (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint := by
  have (M : (IsModel (R := R)).FullSubcategory) :
      HasInitial (StructuredArrow M (ObjectProperty.ιOfLE hP.isModel)) := by
    obtain ⟨Q, π, hQ, _, h⟩ := birkhoff_reflection hP M.obj M.property
    let X : StructuredArrow M (ObjectProperty.ιOfLE hP.isModel) :=
      StructuredArrow.mk (Y := (⟨Q, hQ⟩ : P.FullSubcategory)) (ObjectProperty.homMk π)
    refine IsInitial.hasInitial (X := X) (IsInitial.ofUniqueHom (fun Y => ?_) (fun Y m => ?_))
    · let hY := h Y.right.obj Y.hom.hom Y.right.property
      exact StructuredArrow.homMk (ObjectProperty.homMk hY.choose)
        (ObjectProperty.hom_ext _ hY.choose_spec.1)
    · let hY := h Y.right.obj Y.hom.hom Y.right.property
      refine StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_)
      exact hY.choose_spec.2 _ (congrArg (fun t => t.hom) (StructuredArrow.w m))
  exact isRightAdjointOfStructuredArrowInitials _

/-! ## Birkhoff's theorem -/

variable (P) in
/-- The pair `(f, g)` is an equation satisfied by the members of `P`. -/
def IsEquation : HomRel R := fun _ _ f g => ∀ N, P N → N.map f = N.map g

section Powers

variable {x : R} {M : R ⥤ Type u}

/-- The element of `M(x ^ ι) = M(x) ^ ι` defined by a family of elements of `M(x)`. -/
def powElem (hM : IsModel M) {ι : Type u} [Finite ι] (y : ι → M.obj x) :
    M.obj (∏ᶜ fun _ : ι => x) :=
  (hM.exists_elem (productIsProduct _) y).choose

theorem powElem_spec (hM : IsModel M) {ι : Type u} [Finite ι] (y : ι → M.obj x) (i : ι) :
    M.map (Pi.π (fun _ : ι => x) i) (powElem hM y) = y i :=
  (hM.exists_elem (productIsProduct _) y).choose_spec i

variable (x) in
/-- The arrow `x ^ ι ⟶ x ^ κ` defined by a map `κ → ι`. -/
def powMap {ι κ : Type u} [Finite ι] [Finite κ] (σ : κ → ι) :
    (∏ᶜ fun _ : ι => x) ⟶ ∏ᶜ fun _ : κ => x :=
  Pi.lift (fun k => Pi.π (fun _ : ι => x) (σ k))

theorem map_powMap (hM : IsModel M) {ι κ : Type u} [Finite ι] [Finite κ] (σ : κ → ι)
    (y : ι → M.obj x) : M.map (powMap x σ) (powElem hM y) = powElem hM (fun k => y (σ k)) := by
  refine hM.ext_elem (productIsProduct _) (fun k => ?_)
  have h : powMap x σ ≫ Pi.π (fun _ : κ => x) k = Pi.π (fun _ : ι => x) (σ k) := by
    simp [powMap]
  have h' := ConcreteCategory.congr_hom (congrArg M.map h) (powElem hM y)
  rw [M.map_comp] at h'
  exact (h'.trans (powElem_spec hM y (σ k))).trans (powElem_spec hM (fun k => y (σ k)) k).symm

end Powers

/-- 4gynb9uTEE4-24608 (6:50:08) [thm] **Birkhoff's theorem.** Let `R` be a theory defined by finite
products with one base object `x`: every object of `R` is a finite power of `x`. A class of models
of `R` stable under products, submodels and quotients is defined by equations. -/
@[buffalo "4gynb9uTEE4-24608"]
theorem birkhoff (hP : IsBirkhoffClass P) (x : R)
    (hx : ∀ r : R, ∃ (n : ℕ) (p : Fin n → (r ⟶ x)), Nonempty (IsLimit (Fan.mk r p)))
    (M : R ⥤ Type u) :
    P M ↔ IsModel M ∧ ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g := by
  refine ⟨fun h => ⟨hP.isModel _ h, fun f g hfg => hfg M h⟩, fun ⟨hM, hE⟩ => ?_⟩
  -- the pairs which are not equations, and models which witness it
  let J : Type u := {t : Σ (r : R) (s : R), (r ⟶ s) × (r ⟶ s) // ¬ IsEquation P t.2.2.1 t.2.2.2}
  have hJ (t : J) : ∃ (N : R ⥤ Type u) (z : N.obj t.val.1), P N ∧
      N.map t.val.2.2.1 z ≠ N.map t.val.2.2.2 z := by
    obtain ⟨t, ht⟩ := t
    simp only [IsEquation, not_forall] at ht
    obtain ⟨N, hN, h⟩ := ht
    by_contra hcon
    refine h (ConcreteCategory.hom_ext _ _ (fun z => ?_))
    by_contra hz
    exact hcon ⟨N, z, hN, hz⟩
  choose N z hN hz using hJ
  have hN' (t : J) : IsModel (N t) := hP.isModel _ (hN t)
  let J' : Type u := Σ t : J, (M.obj x → (N t).obj x)
  let T := piFunctor (fun j : J' => N j.1)
  have hT : P T := hP.pi _ (fun j => hN j.1)
  -- first claim
  have key {ι : Type u} [Finite ι] (a : ι → M.obj x) {s : R} (f g : (∏ᶜ fun _ : ι => x) ⟶ s)
      (h : ∀ j : J', (N j.1).map f (powElem (hN' j.1) (fun i => j.2 (a i))) =
        (N j.1).map g (powElem (hN' j.1) (fun i => j.2 (a i)))) :
      M.map f (powElem hM a) = M.map g (powElem hM a) := by
    have : Finite (Set.range a) := Finite.of_surjective _ Set.rangeFactorization_surjective
    let σ : ι → Set.range a := Set.rangeFactorization a
    have hσ : powElem hM a = M.map (powMap x σ) (powElem hM (fun k : Set.range a => k.val)) :=
      (map_powMap hM σ (fun k : Set.range a => k.val)).symm
    have heq : IsEquation P (powMap x σ ≫ f) (powMap x σ ≫ g) := by
      by_contra hne
      let t : J := ⟨⟨_, _, _, _⟩, hne⟩
      have hzt : (N t).map (powMap x σ ≫ f) (z t) ≠ (N t).map (powMap x σ ≫ g) (z t) := hz t
      have hinh : Nonempty ((N t).obj x) := by
        by_contra hem
        obtain ⟨n, p, ⟨hp⟩⟩ := hx s
        exact hzt ((hN' t).ext_elem hp (fun i => (hem ⟨(N t).map (p i) ((N t).map
          (powMap x σ ≫ f) (z t))⟩).elim))
      classical
      let φ : M.obj x → (N t).obj x := fun m =>
        if h : m ∈ Set.range a then (N t).map (Pi.π (fun _ : Set.range a => x) ⟨m, h⟩) (z t)
        else hinh.some
      have hφ : powElem (hN' t) (fun k : Set.range a => φ k.val) = z t := by
        refine (hN' t).ext_elem (productIsProduct _) (fun k => ?_)
        refine (powElem_spec _ _ k).trans ?_
        exact dite_eq_left_of_eq_true (eq_true k.property)
      have hφ' : (N t).map (powMap x σ) (z t) = powElem (hN' t) (fun i => φ (a i)) := by
        rw [← hφ]
        exact map_powMap (hN' t) σ _
      apply hzt
      rw [(N t).map_comp, (N t).map_comp]
      change (N t).map f ((N t).map (powMap x σ) (z t)) =
        (N t).map g ((N t).map (powMap x σ) (z t))
      rw [hφ']
      exact h ⟨t, φ⟩
    have := ConcreteCategory.congr_hom (hE _ _ heq) (powElem hM (fun k : Set.range a => k.val))
    rw [M.map_comp, M.map_comp] at this
    rw [hσ]
    exact this
  -- the same with different families
  have key' {ι κ : Type u} [Finite ι] [Finite κ] (a : ι → M.obj x) (b : κ → M.obj x) {s : R}
      (f : (∏ᶜ fun _ : ι => x) ⟶ s) (g : (∏ᶜ fun _ : κ => x) ⟶ s)
      (h : ∀ j : J', (N j.1).map f (powElem (hN' j.1) (fun i => j.2 (a i))) =
        (N j.1).map g (powElem (hN' j.1) (fun i => j.2 (b i)))) :
      M.map f (powElem hM a) = M.map g (powElem hM b) := by
    have hk := key (Sum.elim a b) (powMap x Sum.inl ≫ f) (powMap x Sum.inr ≫ g) (fun j => by
      rw [(N j.1).map_comp, (N j.1).map_comp]
      change (N j.1).map f ((N j.1).map (powMap x Sum.inl) _) =
        (N j.1).map g ((N j.1).map (powMap x Sum.inr) _)
      rw [map_powMap, map_powMap]
      exact h j)
    rw [M.map_comp, M.map_comp] at hk
    change M.map f (M.map (powMap x Sum.inl) _) = M.map g (M.map (powMap x Sum.inr) _) at hk
    rw [map_powMap, map_powMap] at hk
    exact hk
  -- the submodel of `T` generated by the family of the elements of `M(x)`
  let mem (s : R) (w : T.obj s) (ι : Type u) (_ : Finite ι) (a : ι → M.obj x)
      (f : (∏ᶜ fun _ : ι => x) ⟶ s) : Prop :=
    ∀ j : J', w j = (N j.1).map f (powElem (hN' j.1) (fun i => j.2 (a i)))
  let Q : R ⥤ Type u :=
    { obj := fun s => {w : T.obj s // ∃ ι hι a f, mem s w ι hι a f}
      map := fun {s s'} u => ↾fun w => ⟨T.map u w.val, by
        obtain ⟨w, ι, hι, a, f, hw⟩ := w
        refine ⟨ι, hι, a, f ≫ u, fun j => ?_⟩
        rw [(N j.1).map_comp]
        exact congrArg ((N j.1).map u) (hw j)⟩
      map_id := fun s => by
        ext w
        exact ConcreteCategory.congr_hom (T.map_id s) w.val
      map_comp := fun u v => by
        ext w
        exact ConcreteCategory.congr_hom (T.map_comp u v) w.val }
  have hQm : IsModel Q := by
    refine isModel_of_bijective (fun n X y => ?_) (fun n X a b h => ?_)
    · choose ι hι a f hf using fun i => (y i).property
      let c : (Σ i, ι i) → M.obj x := fun k => a k.1 k.2
      let F : (∏ᶜ fun _ : Σ i, ι i => x) ⟶ ∏ᶜ X :=
        Pi.lift (fun i => powMap x (fun k : ι i => (⟨i, k⟩ : Σ i, ι i)) ≫ f i)
      refine ⟨⟨fun j => (N j.1).map F (powElem (hN' j.1) (fun i => j.2 (c i))),
        _, inferInstance, c, F, fun j => rfl⟩, fun i => Subtype.ext (funext fun j => ?_)⟩
      refine Eq.trans ?_ (hf i j).symm
      have hF : F ≫ Pi.π X i = powMap x (fun k : ι i => (⟨i, k⟩ : Σ i, ι i)) ≫ f i := by
        simp [F]
      have := ConcreteCategory.congr_hom (congrArg (N j.1).map hF)
        (powElem (hN' j.1) (fun i => j.2 (c i)))
      rw [(N j.1).map_comp, (N j.1).map_comp] at this
      refine this.trans ?_
      exact congrArg ((N j.1).map (f i)) (map_powMap (hN' j.1) _ _)
    · exact Subtype.ext ((hP.isModel _ hT).ext_elem (productIsProduct X)
        (fun i => congrArg Subtype.val (h i)))
  have hQ : P Q := hP.sub (N := T) { app := fun s => ↾fun w => w.val } hQm hT
    (fun s => Subtype.val_injective)
  choose ι hι a f hf using fun (s : R) (w : Q.obj s) => w.property
  let θ : Q ⟶ M :=
    { app := fun s => ↾fun w => M.map (f s w) (powElem hM (a s w))
      naturality := fun s s' u => by
        ext w
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (M.map_comp (f s w) u) _)
        refine key' _ _ _ _ (fun j => ?_)
        rw [(N j.1).map_comp]
        exact (hf s' (Q.map u w) j).symm.trans (congrArg ((N j.1).map u) (hf s w j)) }
  refine hP.quot θ hM hQ (fun s m => ?_)
  obtain ⟨n, p, ⟨hp⟩⟩ := hx s
  let b : ULift.{u} (Fin n) → M.obj x := fun i => M.map (p i.down) m
  let q : (∏ᶜ fun _ : ULift.{u} (Fin n) => x) ⟶ s :=
    hp.lift (Fan.mk _ (fun i => Pi.π (fun _ : ULift.{u} (Fin n) => x) ⟨i⟩))
  have hq (i : Fin n) : q ≫ p i = Pi.π (fun _ : ULift.{u} (Fin n) => x) ⟨i⟩ := hp.fac _ ⟨i⟩
  let w : Q.obj s := ⟨fun j => (N j.1).map q (powElem (hN' j.1) (fun i => j.2 (b i))),
    _, inferInstance, b, q, fun j => rfl⟩
  refine ⟨w, (key' _ b _ q (fun j => (hf s w j).symm)).trans ?_⟩
  refine hM.ext_elem hp (fun i => ?_)
  have := ConcreteCategory.congr_hom (congrArg M.map (hq i)) (powElem hM b)
  rw [M.map_comp] at this
  exact this.trans (powElem_spec hM b ⟨i⟩)

/-! ## The quotient theory -/

instance : Congruence (IsEquation P) where
  equivalence :=
    { refl := fun _ _ _ => rfl
      symm := fun h N hN => (h N hN).symm
      trans := fun h h' N hN => (h N hN).trans (h' N hN) }
  comp_left f _ _ h N hN := by rw [N.map_comp, N.map_comp, h N hN]
  comp_right g h N hN := by rw [N.map_comp, N.map_comp, h N hN]

variable (P) in
/-- The theory `R'` obtained from `R` by equalizing the pairs of arrows which are equations of
`P`. -/
abbrev QuotientTheory : Type u := Quotient (IsEquation P)

omit [HasFiniteProducts R] in
/-- `R ⥤ R'` commutes with finite products. -/
theorem quotientTheory_isLimit (hP : P ≤ IsModel) {ι : Type w} [Finite ι] {X : ι → R} {r : R}
    {p : ∀ i, r ⟶ X i} (hr : IsLimit (Fan.mk r p)) :
    Nonempty (IsLimit (Fan.mk ((Quotient.functor (IsEquation P)).obj r)
      (fun i => (Quotient.functor (IsEquation P)).map (p i)))) := by
  let π := Quotient.functor (IsEquation P)
  have hex (s : Fan fun i => π.obj (X i)) (i : ι) : ∃ f : s.pt.as ⟶ X i, π.map f = s.proj i :=
    π.map_surjective (X := s.pt.as) (s.proj i)
  choose f hf using hex
  let l (s : Fan fun i => π.obj (X i)) : s.pt.as ⟶ r := hr.lift (Fan.mk _ (f s))
  have hl (s) (i : ι) : l s ≫ p i = f s i := hr.fac _ ⟨i⟩
  refine ⟨Fan.IsLimit.mk _ (fun s => π.map (l s)) (fun s i => ?_) (fun s m hm => ?_)⟩
  · refine (π.map_comp _ _).symm.trans ?_
    rw [hl, hf]
  · obtain ⟨m', rfl⟩ := π.map_surjective (X := s.pt.as) (Y := r) m
    refine CategoryTheory.Quotient.sound _ (fun N hN => ConcreteCategory.hom_ext _ _ (fun z => ?_))
    refine (hP N hN).ext_elem hr (fun i => ?_)
    have h₁ : π.map (m' ≫ p i) = π.map (l s ≫ p i) := by
      rw [π.map_comp, hl, hf]
      exact hm i
    have h₂ := ConcreteCategory.congr_hom
      ((Quotient.functor_map_eq_iff (IsEquation P) _ _).1 h₁ N hN) z
    rw [N.map_comp, N.map_comp] at h₂
    exact h₂

theorem quotientTheory_finiteProducts (hP : P ≤ IsModel) :
    HasFiniteProducts (QuotientTheory P) ∧
      PreservesFiniteProducts (Quotient.functor (IsEquation P)) := by
  let π := Quotient.functor (IsEquation P)
  refine ⟨⟨fun n => ⟨fun K => ?_⟩⟩, ⟨fun n => ⟨fun {K} => ?_⟩⟩⟩
  · obtain ⟨h⟩ := quotientTheory_isLimit hP
      (productIsProduct (fun i : Fin n => (K.obj ⟨i⟩).as))
    have : HasLimit (Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as)) := ⟨⟨_, h⟩⟩
    exact hasLimit_of_iso (F := Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as))
      (Discrete.natIso (fun _ => Iso.refl _))
  · have : PreservesLimit (Discrete.functor (fun i : Fin n => K.obj ⟨i⟩)) π := by
      obtain ⟨h⟩ := quotientTheory_isLimit hP (productIsProduct (fun i : Fin n => K.obj ⟨i⟩))
      exact preservesLimit_of_preserves_limit_cone (productIsProduct _)
        ((isLimitMapConeFanMkEquiv π _ _).symm h)
    exact preservesLimit_of_iso_diagram π
      (Discrete.natIso (fun _ => Iso.refl _) : Discrete.functor (fun i : Fin n => K.obj ⟨i⟩) ≅ K)

/-- 4gynb9uTEE4-24866 (6:54:26) [prop] Let `P` be a class of models of `R` defined by equations
(for instance a Birkhoff class, if `R` has one base object, by `birkhoff`). The category `R'`
obtained by equalizing the equations of `P` has finite products, `R ⥤ R'` commutes with them, is
bijective on objects and surjective on arrows, and the restriction along `R ⥤ R'` is an equivalence
of the category of models of `R'` with the full subcategory `P` of that of the models of `R`. -/
@[buffalo "4gynb9uTEE4-24866"]
theorem quotient_models_isEquivalence
    (hP : ∀ M, P M ↔ IsModel M ∧ ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g) :
    HasFiniteProducts (QuotientTheory P) ∧
    PreservesFiniteProducts (Quotient.functor (IsEquation P)) ∧
    Function.Bijective (Quotient.functor (IsEquation P)).obj ∧
    (Quotient.functor (IsEquation P)).Full ∧
    ∃ h, (P.lift ((IsModel (R := QuotientTheory P)).ι ⋙
      (whiskeringLeft R (QuotientTheory P) (Type u)).obj (Quotient.functor (IsEquation P)))
        h).IsEquivalence := by
  let π := Quotient.functor (IsEquation P)
  have hle : P ≤ IsModel := fun M h => ((hP M).1 h).1
  obtain ⟨h₁, h₂⟩ := quotientTheory_finiteProducts hle
  refine ⟨h₁, h₂, (Quotient.equiv (IsEquation P)).symm.bijective, inferInstance,
    fun G => (hP _).2 ⟨?_, fun f g hfg => ?_⟩, ?_⟩
  · have : PreservesFiniteProducts G.obj := G.property
    exact ⟨fun n => comp_preservesLimitsOfShape π G.obj⟩
  · exact congrArg G.obj.map (CategoryTheory.Quotient.sound _ hfg)
  · have hF := (inferInstance : ((whiskeringLeft R _ (Type u)).obj π).Full)
    have hf := (inferInstance : ((whiskeringLeft R _ (Type u)).obj π).Faithful)
    exact
      { faithful := ⟨fun h => ObjectProperty.hom_ext _
          (hf.map_injective (congrArg (fun t => t.hom) h))⟩
        full := ⟨fun f => by
          obtain ⟨g, hg⟩ := hF.map_surjective f.hom
          exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩
        essSurj := ⟨fun M => by
          obtain ⟨hM, hE⟩ := (hP _).1 M.property
          let G : QuotientTheory P ⥤ Type u :=
            CategoryTheory.Quotient.lift _ M.obj (fun _ _ f g h => hE f g h)
          have hG : IsModel G := ⟨fun n => ⟨fun {K} => by
            have : PreservesLimit
                (Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as)) G := by
              have : PreservesFiniteProducts M.obj := hM
              obtain ⟨h⟩ := quotientTheory_isLimit hle
                (productIsProduct (fun i : Fin n => (K.obj ⟨i⟩).as))
              refine preservesLimit_of_preserves_limit_cone h
                ((isLimitMapConeFanMkEquiv G _ _).symm ?_)
              exact isLimitFanMkObjOfIsLimit M.obj _ _
                (productIsProduct (fun i : Fin n => (K.obj ⟨i⟩).as))
            exact preservesLimit_of_iso_diagram G (Discrete.natIso (fun _ => Iso.refl _) :
              Discrete.functor (fun i : Fin n => π.obj (K.obj ⟨i⟩).as) ≅ K)⟩⟩
          exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _
            (CategoryTheory.Quotient.lift.isLift _ _ (fun _ _ f g h => hE f g h))⟩⟩⟩ }

end Classes

end

end Buffalo.Topos.Envelope
