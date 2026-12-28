/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08DescentRankStacks
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonBraided
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonComp
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Quasicoherent
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionComplexLevel
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of quasi-coherent algebras

An algebra on a scheme `S` is a monoid object of the category of modules on `S`, for the tensor
product. If `g : S' ⟶ S` is of descent of rank `1` (resp. `2`) for the quasi-coherent modules, it is
so for the quasi-coherent algebras: the product and the unit descend as morphisms of modules, and
the identities of associativity, unit and commutativity hold because they hold on `S'`.

## Main definitions

* `Buffalo.AG.Part08.IsDescentRankTwo`: the functor from quasi-coherent modules on `S` to
  quasi-coherent modules on `S'` with descent data is an equivalence.
* `Buffalo.AG.Part08.IsAlgebraDatum`: the transition morphisms of a descent datum are morphisms of
  algebras.

## Main results

* `Buffalo.AG.Part08.isAlgebraDatum_canonical`: the canonical descent datum of an algebra.
* `Buffalo.AG.Part08.prop_14416_rankOne`: the morphisms of algebras.
* `Buffalo.AG.Part08.prop_14416_rankTwo`: the algebras, and the commutative ones.

## Implementation notes

The formal part is written for three monoidal categories, a monoidal functor `G : C ⥤ D`, two
monoidal functors `P₁ P₂ : D ⥤ E` and a monoidal transformation `G ⋙ P₁ ⟶ G ⋙ P₂`. For modules on
schemes, the compatibility of the tensor product with inverse images and their composites is taken
from the Stacks library.

## References

* Buffalo lectures, algebraic geometry (1973)
* SGA 1, VIII, 1
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Obj

universe u

namespace Buffalo.AG.Part08

section Generic

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] (G : C ⥤ D) [G.Monoidal] {P₁ P₂ : D ⥤ E}
  [P₁.Monoidal] [P₂.Monoidal]

/-- A morphism between inverse images which corresponds to a morphism of monoids under an
isomorphism of monoids is a morphism of monoids. -/
theorem isMonHom_of_comm {X X' : D} [MonObj X] [MonObj X'] (e : X ≅ X') [IsMonHom e.hom]
    (φ : P₁.obj X' ⟶ P₂.obj X') [IsMonHom φ] (t : P₁.obj X ⟶ P₂.obj X)
    (h : P₁.map e.hom ≫ φ = t ≫ P₂.map e.hom) : IsMonHom t := by
  have ht : t = P₁.map e.hom ≫ φ ≫ P₂.map e.inv := by
    rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [ht]
  infer_instance

omit [MonoidalCategory E] in
/-- A monoid structure, transported along an isomorphism; it is commutative if the given one is. -/
theorem exists_monObj_of_iso [BraidedCategory D] {X X' : D} [MonObj X'] (e : X ≅ X') :
    ∃ _ : MonObj X, IsMonHom e.hom ∧ (IsCommMonObj X' → IsCommMonObj X) := by
  let m : MonObj X := MonObj.ofIso e.symm
  have h : IsMonHom e.hom :=
    { one_hom := by simp [m, MonObj.ofIso_one]
      mul_hom := by simp [m, MonObj.ofIso_mul] }
  refine ⟨m, h, fun hc => ⟨?_⟩⟩
  rw [← cancel_mono e.hom, Category.assoc, IsMonHom.mul_hom,
    ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

/-- The product of `G(M)`, as a morphism from `G(M ⊗ M)`, is compatible with the transition
morphisms if the latter are morphisms of monoids. -/
theorem mul_compat (t : G ⋙ P₁ ⟶ G ⋙ P₂) [NatTrans.IsMonoidal t] (M : C) [MonObj (G.obj M)]
    (s : P₁.obj (G.obj M) ⟶ P₂.obj (G.obj M)) (hs : t.app M = s) [IsMonHom s] :
    P₁.map (δ G M M ≫ μ[G.obj M]) ≫ s = t.app (M ⊗ M) ≫ P₂.map (δ G M M ≫ μ[G.obj M]) := by
  have h₁ : (t.app M ⊗ₘ t.app M) = (s ⊗ₘ s) := by rw [hs]
  have h₂ := NatTrans.IsMonoidal.tensor (τ := t) M M
  have h₃ := IsMonHom.mul_hom s
  rw [Functor.obj.μ_def, Functor.obj.μ_def] at h₃
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, h₁] at h₂
  rw [← cancel_epi (P₁.map (Functor.LaxMonoidal.μ G M M)),
    ← cancel_epi (Functor.LaxMonoidal.μ P₁ (G.obj M) (G.obj M))]
  calc Functor.LaxMonoidal.μ P₁ (G.obj M) (G.obj M) ≫
        P₁.map (Functor.LaxMonoidal.μ G M M) ≫ P₁.map (δ G M M ≫ μ[G.obj M]) ≫ s
      = (Functor.LaxMonoidal.μ P₁ (G.obj M) (G.obj M) ≫ P₁.map μ[G.obj M]) ≫ s := by
        rw [← Functor.map_comp_assoc, Functor.Monoidal.μ_δ_assoc, Category.assoc]
    _ = (s ⊗ₘ s) ≫ Functor.LaxMonoidal.μ P₂ (G.obj M) (G.obj M) ≫ P₂.map μ[G.obj M] := h₃
    _ = ((s ⊗ₘ s) ≫ Functor.LaxMonoidal.μ P₂ (G.obj M) (G.obj M) ≫
        P₂.map (Functor.LaxMonoidal.μ G M M)) ≫
        P₂.map (δ G M M ≫ μ[G.obj M]) := by
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, Functor.Monoidal.μ_δ_assoc]
    _ = _ := by rw [← h₂]; simp only [Category.assoc]

/-- The unit of `G(M)`, as a morphism from `G(𝟙_)`, is compatible with the transition morphisms if
the latter are morphisms of monoids. -/
theorem one_compat (t : G ⋙ P₁ ⟶ G ⋙ P₂) [NatTrans.IsMonoidal t] (M : C) [MonObj (G.obj M)]
    (s : P₁.obj (G.obj M) ⟶ P₂.obj (G.obj M)) [IsMonHom s] :
    P₁.map (Functor.OplaxMonoidal.η G ≫ η[G.obj M]) ≫ s =
      t.app (𝟙_ C) ≫ P₂.map (Functor.OplaxMonoidal.η G ≫ η[G.obj M]) := by
  have h₂ := NatTrans.IsMonoidal.unit (τ := t)
  have h₃ := IsMonHom.one_hom s
  rw [Functor.obj.η_def, Functor.obj.η_def] at h₃
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε] at h₂
  rw [← cancel_epi (P₁.map (ε G)), ← cancel_epi (ε P₁)]
  calc ε P₁ ≫ P₁.map (ε G) ≫ P₁.map (Functor.OplaxMonoidal.η G ≫ η[G.obj M]) ≫ s
      = (ε P₁ ≫ P₁.map η[G.obj M]) ≫ s := by
        rw [← Functor.map_comp_assoc, Functor.Monoidal.ε_η_assoc, Category.assoc]
    _ = ε P₂ ≫ P₂.map η[G.obj M] := h₃
    _ = (ε P₂ ≫ P₂.map (ε G)) ≫ P₂.map (Functor.OplaxMonoidal.η G ≫ η[G.obj M]) := by
        rw [Category.assoc, ← Functor.map_comp, Functor.Monoidal.ε_η_assoc]
    _ = _ := by rw [← h₂]; simp only [Category.assoc]

/-- A monoidal transformation is a morphism of monoids at a monoid. -/
theorem isMonHom_app (t : G ⋙ P₁ ⟶ G ⋙ P₂) [NatTrans.IsMonoidal t] (M : C) [MonObj M]
    (s : P₁.obj (G.obj M) ⟶ P₂.obj (G.obj M)) (hs : t.app M = s) : IsMonHom s := by
  subst hs
  have h₁ := NatTrans.IsMonoidal.unit (τ := t)
  have h₂ := NatTrans.IsMonoidal.tensor (τ := t) M M
  have n₁ := t.naturality η[M]
  have n₂ := t.naturality μ[M]
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε] at h₁
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at h₂
  rw [Functor.comp_map, Functor.comp_map] at n₁ n₂
  constructor
  · rw [Functor.obj.η_def, Functor.obj.η_def, Functor.obj.η_def, Functor.obj.η_def,
      Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, n₁, ← Category.assoc, ← Category.assoc, h₁, Category.assoc]
  · rw [Functor.obj.μ_def, Functor.obj.μ_def, Functor.obj.μ_def, Functor.obj.μ_def,
      Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc, n₂, ← Category.assoc, ← Category.assoc, h₂]
    simp only [Category.assoc]

variable (Q : ObjectProperty C) (hQ₁ : Q (𝟙_ C)) (hQ₂ : ∀ X Y : C, Q X → Q Y → Q (X ⊗ Y))

include hQ₁ hQ₂ in
/-- If `G` is faithful on a class of objects stable under tensor products, a monoid structure on
`G(M)` whose product and unit come from `C` defines a monoid structure on `M`. -/
theorem exists_monObj (M : C) (hM : Q M) [MonObj (G.obj M)]
    (hG : ∀ X : C, Q X → ∀ a b : X ⟶ M, G.map a = G.map b → a = b) (m : M ⊗ M ⟶ M) (e : 𝟙_ C ⟶ M)
    (hm : G.map m = δ G M M ≫ μ[G.obj M]) (he : G.map e = Functor.OplaxMonoidal.η G ≫ η[G.obj M]) :
    ∃ _ : MonObj M, μ[M] = m ∧ η[M] = e :=
  ⟨{  one := e
      mul := m
      one_mul := hG _ (hQ₂ _ _ hQ₁ hM) _ _ (by simp [hm, he, ← δ_natural_left_assoc])
      mul_one := hG _ (hQ₂ _ _ hM hQ₁) _ _ (by simp [hm, he, ← δ_natural_right_assoc])
      mul_assoc := hG _ (hQ₂ _ _ (hQ₂ _ _ hM hM) hM) _ _ (by
        simp [hm, ← δ_natural_left_assoc, ← δ_natural_right_assoc]) }, rfl, rfl⟩

include hQ₁ hQ₂ in
/-- If `G` is faithful on a class of objects stable under tensor products, a morphism of monoids is
detected after `G`. -/
theorem isMonHom_of_map {M N : C} [MonObj M] [MonObj N] (hM : Q M)
    (hG : ∀ X : C, Q X → ∀ a b : X ⟶ N, G.map a = G.map b → a = b) (u : M ⟶ N)
    [IsMonHom (G.map u)] : IsMonHom u where
  one_hom := hG _ hQ₁ _ _ (by
    simpa [Functor.obj.η_def, cancel_epi] using IsMonHom.one_hom (G.map u))
  mul_hom := hG _ (hQ₂ _ _ hM hM) _ _ (by
    simpa [Functor.obj.μ_def, cancel_epi] using IsMonHom.mul_hom (G.map u))

end Generic

/-- The tensor product of modules on a scheme, at the spelling `X.Modules`. -/
@[instance_reducible]
def modulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.PullbackGradedAlgebra.monoidalCategory X.toRingedSpace

attribute [local instance] modulesMonoidal

/-- The symmetry of the tensor product of modules on a scheme. -/
@[instance_reducible]
def modulesBraided (X : Scheme.{u}) : BraidedCategory X.Modules :=
  Stacks.PullbackTensorCoherence.braidedCategory X.toRingedSpace

attribute [local instance] modulesBraided

/-- The inverse image of modules is a monoidal functor. -/
@[instance_reducible]
def pullbackMonoidal {X Y : Scheme.{u}} (f : X ⟶ Y) : (Scheme.Modules.pullback f).Monoidal :=
  Stacks.PullbackTensorCoherence.pullbackComparisonMonoidal f.toLRSHom.toShHom

attribute [local instance] pullbackMonoidal

/-- The composition law of inverse images. -/
def compIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : X ⟶ Z) (h : f ≫ g = q) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f ≅ Scheme.Modules.pullback q :=
  Scheme.Modules.pullbackComp f g ≪≫ Scheme.Modules.pullbackCongr h

/-- The composition law of inverse images is monoidal. -/
instance isMonoidal_compIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : X ⟶ Z)
    (h : f ≫ g = q) : NatTrans.IsMonoidal (compIso f g q h).hom := by
  subst h
  have h₁ : (compIso f g (f ≫ g) rfl).hom = (Scheme.Modules.pullbackComp f g).hom :=
    Category.comp_id _
  rw [h₁, Stacks.Scheme.Modules.pullbackComp_eq_modulePullbackComp]
  exact Stacks.PullbackTensorCoherence.isMonoidal_pullbackCompIso_hom f.toLRSHom.toShHom
    g.toLRSHom.toShHom

/-- The braiding commutes with inverse images. -/
theorem map_braiding_comp_δ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullback f).map (β_ M M).hom ≫ δ (Scheme.Modules.pullback f) M M =
      δ (Scheme.Modules.pullback f) M M ≫ (β_ _ _).hom :=
  Stacks.PullbackTensorCoherence.pullbackTensorComparison_braiding f.toLRSHom.toShHom M M

/-- The tensor product of two quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_tensor {X : Scheme.{u}} (M N : X.Modules) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) : (M ⊗ N).IsQuasicoherent :=
  @Stacks.SheafOfModules.TensorProduct.isQuasicoherent_tensorSheaf' _ _ _
    X.toRingedSpace.presheaf X.ringCatSheaf.property _ _ _ _ _ M N hM hN

/-- The structure sheaf is quasi-coherent. -/
theorem isQuasicoherent_unit (X : Scheme.{u}) : (𝟙_ X.Modules).IsQuasicoherent :=
  inferInstanceAs (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- The canonical descent datum of a module, by the composition law of inverse images. -/
def transition {Y : Scheme.{u}} (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q)
    (h₂ : f₂ ≫ g = q) : Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f₁ ⟶
      Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f₂ :=
  (compIso f₁ g q h₁).hom ≫ (compIso f₂ g q h₂).inv

instance {Y : Scheme.{u}} (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q) :
    NatTrans.IsMonoidal (transition q f₁ f₂ h₁ h₂) :=
  inferInstanceAs (NatTrans.IsMonoidal ((compIso f₁ g q h₁).hom ≫ (compIso f₂ g q h₂).inv))

/-- The canonical descent datum of the module `A`. -/
def transitionApp {Y : Scheme.{u}} (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q)
    (h₂ : f₂ ≫ g = q) (A : S.Modules) :
    (Scheme.Modules.pullback f₁).obj ((Scheme.Modules.pullback g).obj A) ⟶
      (Scheme.Modules.pullback f₂).obj ((Scheme.Modules.pullback g).obj A) :=
  (transition q f₁ f₂ h₁ h₂).app A

theorem mapComp'_inv_eq_compIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : X ⟶ Z)
    (h : f ≫ g = q) : (modulePullbackPseudofunctor.mapComp' g.op.toLoc f.op.toLoc q.op.toLoc
      (by rw [← h]; rfl)).inv.toNatTrans = (compIso f g q h).hom := by
  subst h
  change (modulePullbackPseudofunctor.mapComp' g.op.toLoc f.op.toLoc
    (g.op.toLoc ≫ f.op.toLoc) rfl).inv.toNatTrans = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (Category.comp_id _).symm

theorem mapComp'_hom_eq_compIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (q : X ⟶ Z)
    (h : f ≫ g = q) : (modulePullbackPseudofunctor.mapComp' g.op.toLoc f.op.toLoc q.op.toLoc
      (by rw [← h]; rfl)).hom.toNatTrans = (compIso f g q h).inv := by
  subst h
  change (modulePullbackPseudofunctor.mapComp' g.op.toLoc f.op.toLoc
    (g.op.toLoc ≫ f.op.toLoc) rfl).hom.toNatTrans = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (Category.id_comp _).symm

/-- The quasi-coherent modules on a scheme. -/
abbrev QCoh (X : Scheme.{u}) := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

/-- The quasi-coherent modules on `S'` with a descent datum relative to `g`. -/
abbrev QCohDatum (g : S' ⟶ S) := QuasicoherentDescentData fun _ : Unit => g

/-- The transition morphisms of a descent datum. -/
def QCohDatum.trans (D : QCohDatum g) {Y : Scheme.{u}} (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S')
    (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q) :
    (Scheme.Modules.pullback f₁).obj (D.component ()) ⟶
      (Scheme.Modules.pullback f₂).obj (D.component ()) :=
  D.obj.hom q f₁ f₂ h₁ h₂

/-- The component of a morphism of descent data. -/
def QCohDatum.app {D D' : QCohDatum g} (k : D ⟶ D') : D.component () ⟶ D'.component () :=
  k.hom.hom ()

/-- A morphism of modules compatible with the transition morphisms is a morphism of descent data. -/
theorem QCohDatum.exists_app_eq {D D' : QCohDatum g} (k : D.component () ⟶ D'.component ())
    (hk : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q),
      (Scheme.Modules.pullback f₁).map k ≫ D'.trans q f₁ f₂ h₁ h₂ =
        D.trans q f₁ f₂ h₁ h₂ ≫ (Scheme.Modules.pullback f₂).map k) :
    ∃ K : D ⟶ D', QCohDatum.app K = k :=
  ⟨ObjectProperty.homMk
    { hom := fun _ => k
      comm := fun _ q _ _ f₁ f₂ h₁ h₂ => hk q f₁ f₂ h₁ h₂ }, rfl⟩

/-- A morphism of descent data is compatible with the transition morphisms. -/
theorem QCohDatum.app_comm {D D' : QCohDatum g} (k : D ⟶ D') {Y : Scheme.{u}} (q : Y ⟶ S)
    (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q) :
    (Scheme.Modules.pullback f₁).map (QCohDatum.app k) ≫ D'.trans q f₁ f₂ h₁ h₂ =
      D.trans q f₁ f₂ h₁ h₂ ≫ (Scheme.Modules.pullback f₂).map (QCohDatum.app k) :=
  k.hom.comm q f₁ f₂ h₁ h₂

/-- The transition morphisms of the canonical descent datum. -/
theorem trans_canonical (M : QCoh S) {Y : Scheme.{u}} (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S')
    (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q) :
    QCohDatum.trans ((canonicalDescentFunctor fun _ : Unit => g).obj M) q f₁ f₂ h₁ h₂ =
      (transition q f₁ f₂ h₁ h₂).app M.obj :=
  congrArg₂ (· ≫ ·) (NatTrans.congr_app (mapComp'_inv_eq_compIso f₁ g q h₁) M.obj)
    (NatTrans.congr_app (mapComp'_hom_eq_compIso f₂ g q h₂) M.obj)

/-- The transition morphisms of a descent datum on an algebra are morphisms of algebras. -/
def IsAlgebraDatum (D : QCohDatum g) [MonObj (D.component ())] : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q),
    IsMonHom (D.trans q f₁ f₂ h₁ h₂)

/-- The morphism `g` is of descent of rank `2` (for the quasi-coherent modules) if the functor from
quasi-coherent modules on `S` to quasi-coherent modules on `S'` with descent data is an
equivalence. -/
def IsDescentRankTwo (g : S' ⟶ S) : Prop :=
  (canonicalDescentFunctor fun _ : Unit => g).IsEquivalence

/-- The quasi-coherent module defined by a module on `S`. -/
abbrev ofQC (A : S.Modules) (hA : A.IsQuasicoherent) : QCoh S := ⟨A, hA⟩

/-- The canonical descent datum on the inverse image of `A`. -/
abbrev canonicalDatum (g : S' ⟶ S) (A : S.Modules) (hA : A.IsQuasicoherent) : QCohDatum g :=
  (canonicalDescentFunctor fun _ : Unit => g).obj (ofQC A hA)

/-- The inverse image of an algebra is an algebra. -/
instance (A : S.Modules) (hA : A.IsQuasicoherent) [MonObj A] :
    MonObj ((canonicalDatum g A hA).component ()) :=
  inferInstanceAs (MonObj ((Scheme.Modules.pullback g).obj A))

/-- The canonical descent datum on the inverse image of an algebra is compatible with the product
and the unit. -/
theorem isAlgebraDatum_canonical (A : S.Modules) (hA : A.IsQuasicoherent) [MonObj A] :
    IsAlgebraDatum (canonicalDatum g A hA) := by
  intro Y q f₁ f₂ h₁ h₂
  exact isMonHom_app (Scheme.Modules.pullback g) (transition q f₁ f₂ h₁ h₂) A _
    (trans_canonical (ofQC A hA) q f₁ f₂ h₁ h₂).symm

/-- If `g` is of descent of rank `0`, two morphisms from a quasi-coherent module which have the same
inverse image are equal. -/
theorem eq_of_pullback_map_eq (h : IsDescentRankZero g) {A B : S.Modules}
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) (a b : A ⟶ B)
    (hab : (Scheme.Modules.pullback g).map a = (Scheme.Modules.pullback g).map b) : a = b := by
  have : (canonicalDescentFunctor fun _ : Unit => g).Faithful := h
  have h' : (ObjectProperty.homMk a : ofQC A hA ⟶ ofQC B hB) = ObjectProperty.homMk b :=
    (canonicalDescentFunctor fun _ : Unit => g).map_injective
      (ObjectProperty.hom_ext _ (Pseudofunctor.DescentData.Hom.ext (funext fun _ => hab)))
  exact congrArg (fun x : ofQC A hA ⟶ ofQC B hB => x.hom) h'

/-- If `g` is of descent of rank `1`, a morphism between inverse images of quasi-coherent modules
which is compatible with the canonical descent data comes from `S`. -/
theorem exists_pullback_map_eq (h : IsDescentRankOne g) {A B : S.Modules}
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent)
    (k : (Scheme.Modules.pullback g).obj A ⟶ (Scheme.Modules.pullback g).obj B)
    (hk : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q),
      (Scheme.Modules.pullback f₁).map k ≫ (transition q f₁ f₂ h₁ h₂).app B =
        (transition q f₁ f₂ h₁ h₂).app A ≫ (Scheme.Modules.pullback f₂).map k) :
    ∃ a : A ⟶ B, (Scheme.Modules.pullback g).map a = k := by
  have : (canonicalDescentFunctor fun _ : Unit => g).Full := h.1
  obtain ⟨K, hK⟩ := QCohDatum.exists_app_eq (D := canonicalDatum g A hA)
    (D' := canonicalDatum g B hB) k (fun Y q f₁ f₂ h₁ h₂ =>
      ((congrArg (_ ≫ ·) (trans_canonical (ofQC B hB) q f₁ f₂ h₁ h₂)).trans
        (hk q f₁ f₂ h₁ h₂)).trans
          (congrArg (· ≫ _) (trans_canonical (ofQC A hA) q f₁ f₂ h₁ h₂).symm))
  obtain ⟨a, ha⟩ := (canonicalDescentFunctor fun _ : Unit => g).map_surjective K
  exact ⟨a.hom, (congrArg QCohDatum.app ha).trans hK⟩

/-- vuys5SNs2eQ-14416 (4:00:16) [prop] If `g` is of descent of rank `1` for the quasi-coherent
modules, it is so for the quasi-coherent algebras: a morphism `g^*A ⟶ g^*B` of algebras which is
compatible with the canonical descent data comes from a unique morphism of algebras `A ⟶ B`. -/
@[buffalo "vuys5SNs2eQ-14416"]
theorem prop_14416_rankOne (h : IsDescentRankOne g) {A B : S.Modules} (hA : A.IsQuasicoherent)
    (hB : B.IsQuasicoherent) [MonObj A] [MonObj B]
    (k : canonicalDatum g A hA ⟶ canonicalDatum g B hB) (hk : IsMonHom (QCohDatum.app k)) :
    ∃! a : ofQC A hA ⟶ ofQC B hB, IsMonHom (M := A) (N := B) a.hom ∧
      (canonicalDescentFunctor fun _ : Unit => g).map a = k := by
  have h₁ : (canonicalDescentFunctor fun _ : Unit => g).Full := h.1
  have h₂ : (canonicalDescentFunctor fun _ : Unit => g).Faithful := h.2
  obtain ⟨a, ha⟩ := (canonicalDescentFunctor fun _ : Unit => g).map_surjective k
  refine ⟨a, ⟨?_, ha⟩, fun b hb => Functor.map_injective _ (hb.2.trans ha.symm)⟩
  have h₃ : IsMonHom ((Scheme.Modules.pullback g).map a.hom) := by
    subst ha
    exact hk
  exact isMonHom_of_map (C := S.Modules) (Scheme.Modules.pullback g)
    (fun M : S.Modules => M.IsQuasicoherent) (isQuasicoherent_unit S)
    (fun M N hM hN => isQuasicoherent_tensor M N hM hN) hA
    (fun X hX => eq_of_pullback_map_eq h.2 hX hB) a.hom

/-- An algebra structure on `g^*A` for which the canonical descent datum is compatible with the
product and the unit comes from an algebra structure on `A`, which is commutative if that of `g^*A`
is. -/
theorem exists_monObj_of_canonical (h : IsDescentRankOne g) (A : S.Modules)
    (hA : A.IsQuasicoherent) (m : MonObj ((Scheme.Modules.pullback g).obj A))
    (hm : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ S) (f₁ f₂ : Y ⟶ S') (h₁ : f₁ ≫ g = q) (h₂ : f₂ ≫ g = q),
      IsMonHom (transitionApp q f₁ f₂ h₁ h₂ A)) :
    ∃ _ : MonObj A, Functor.monObjObj (F := Scheme.Modules.pullback g) A = m ∧
      (IsCommMonObj ((Scheme.Modules.pullback g).obj A) → IsCommMonObj A) := by
  have h₀ : IsDescentRankZero g := h.2
  obtain ⟨a, ha⟩ := exists_pullback_map_eq h (isQuasicoherent_tensor A A hA hA) hA _
    (fun Y q f₁ f₂ h₁ h₂ => by
      have := hm q f₁ f₂ h₁ h₂
      exact mul_compat (Scheme.Modules.pullback g) (transition q f₁ f₂ h₁ h₂) A
        (transitionApp q f₁ f₂ h₁ h₂ A) rfl)
  obtain ⟨b, hb⟩ := exists_pullback_map_eq h (isQuasicoherent_unit S) hA _
    (fun Y q f₁ f₂ h₁ h₂ => by
      have := hm q f₁ f₂ h₁ h₂
      exact one_compat (Scheme.Modules.pullback g) (transition q f₁ f₂ h₁ h₂) A
        (transitionApp q f₁ f₂ h₁ h₂ A))
  obtain ⟨m', h₁, h₂⟩ := exists_monObj (C := S.Modules) (Scheme.Modules.pullback g)
    (fun M : S.Modules => M.IsQuasicoherent) (isQuasicoherent_unit S)
    (fun M N hM hN => isQuasicoherent_tensor M N hM hN) A hA
    (fun X hX => eq_of_pullback_map_eq h₀ hX hA) a b ha hb
  refine ⟨m', ?_, fun hc => ⟨eq_of_pullback_map_eq h₀ (isQuasicoherent_tensor A A hA hA) hA _ _ ?_⟩⟩
  · refine MonObj.ext (C := S'.Modules) _ m ?_
    rw [Functor.obj.μ_def, h₁, ha, Functor.Monoidal.μ_δ_assoc]
  · rw [Functor.map_comp, h₁, ha, ← Category.assoc, map_braiding_comp_δ, Category.assoc,
      IsCommMonObj.mul_comm]

/-- vuys5SNs2eQ-14416 (4:00:16) [prop] If `g` is of descent of rank `2` for the quasi-coherent
modules, it is so for the quasi-coherent algebras: an algebra on `S'` with a descent datum
compatible with the product and the unit is the inverse image of an algebra on `S`, commutative if
the given one is. With `prop_14416_rankOne` this algebra is unique up to a unique isomorphism. -/
@[buffalo "vuys5SNs2eQ-14416"]
theorem prop_14416_rankTwo (h : IsDescentRankTwo g) (D : QCohDatum g) [MonObj (D.component ())]
    (hD : IsAlgebraDatum D) :
    ∃ (A : S.Modules) (hA : A.IsQuasicoherent) (_ : MonObj A) (e : canonicalDatum g A hA ≅ D),
      IsMonHom (QCohDatum.app e.hom) ∧ (IsCommMonObj (D.component ()) → IsCommMonObj A) := by
  have h₁ : (canonicalDescentFunctor fun _ : Unit => g).IsEquivalence := h
  have h' : IsDescentRankOne g := ⟨h₁.full, h₁.faithful⟩
  obtain ⟨⟨A, hA⟩, ⟨e⟩⟩ := h₁.essSurj.mem_essImage D
  let E : (Scheme.Modules.pullback g).obj A ≅ D.component () :=
    ⟨QCohDatum.app e.hom, QCohDatum.app e.inv, congrArg QCohDatum.app e.hom_inv_id,
      congrArg QCohDatum.app e.inv_hom_id⟩
  obtain ⟨m, hE, hc⟩ := exists_monObj_of_iso E
  obtain ⟨m', hm', hc'⟩ := exists_monObj_of_canonical h' A hA m fun Y q f₁ f₂ q₁ q₂ => by
    have := hD q f₁ f₂ q₁ q₂
    exact isMonHom_of_comm E (D.trans q f₁ f₂ q₁ q₂) (transitionApp q f₁ f₂ q₁ q₂ A)
      ((QCohDatum.app_comm e.hom q f₁ f₂ q₁ q₂).trans
        (congrArg (· ≫ _) (trans_canonical (ofQC A hA) q f₁ f₂ q₁ q₂)))
  subst hm'
  exact ⟨A, hA, m', e, hE, fun h₂ => hc' (hc h₂)⟩

end Buffalo.AG.Part08
