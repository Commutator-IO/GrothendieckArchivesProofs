/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.GroupoidOfEquivalenceRelation
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteFlatQuotientCharts
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupActionRelation
public import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.FiniteCoproduct
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: quotients by finite equivalence relations

Let `t, s : R ⟶ X` be an equivalence relation of `S`-schemes whose projections are finite locally
free. The class of a point `x` of `X` is the finite set `t (s⁻¹ x)`.

## Main results

* `Buffalo.AG.Part09.thm_24539`: the quotient sheaf for the fppf topology is a scheme `Y`, with
  `X ⟶ Y` finite locally free surjective and `R = X ×_Y X`, if and only if `X` is a union of stable
  affine open sets.
* `Buffalo.AG.Part09.prop_24670`: this holds if and only if every class is contained in an affine
  open set.
* `Buffalo.AG.Part09.hasFiniteQuotient_tfae`: the same for a relation which is not given as a
  groupoid scheme.
* `Buffalo.AG.Part09.prop_24799`: the case of schemes with an ample sheaf.
* `Buffalo.AG.Part09.prop_24862`: free actions of finite groups.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:48:59 to 6:54:22)
* SGA 3, V, théorème 4.1
* Stacks Project, tags 07S6, 07S7, 02Z2 and 01ZY
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids Stacks.Morphisms

universe u v

namespace Buffalo.AG.Part09

variable {S : Scheme.{u}}

/-- The class `t (s⁻¹ x)` of a point `x` for the relation `t, s : R ⟶ X`. -/
def orbit {R X : Over S} (t s : R ⟶ X) (x : X.left) : Set X.left :=
  t.left '' (s.left ⁻¹' {x})

/-- An open set `V` of `X` is stable under the relation `t, s : R ⟶ X`. -/
def IsStable {R X : Over S} (t s : R ⟶ X) (V : X.left.Opens) : Prop :=
  ∀ x ∈ V, orbit t s x ⊆ V

/-- The equivalence relation `t, s : R ⟶ X` has a quotient `Y` which is a scheme, with `X ⟶ Y`
finite locally free and surjective and `R = X ×_Y X`. -/
def HasFiniteQuotient {R X : Over S} (t s : R ⟶ X) : Prop :=
  ∃ (Y : Over S) (π : X ⟶ Y), IsFiniteLocallyFree π.left ∧ Surjective π.left ∧ IsPullback t s π π

/-- The classes of a relation whose second projection is finite are finite sets. -/
theorem finite_orbit {R X : Over S} (t s : R ⟶ X) [IsFinite s.left] (x : X.left) :
    (orbit t s x).Finite :=
  (s.left.finite_preimage_singleton x).image _

/-- If `π : X ⟶ Y` is affine and invariant, `X` is a union of stable affine open sets. -/
theorem exists_stable_affine {R X Y : Over S} {t s : R ⟶ X} {π : X ⟶ Y}
    [IsAffineHom π.left] (h : t ≫ π = s ≫ π) (x : X.left) :
    ∃ V : X.left.Opens, IsAffineOpen V ∧ IsStable t s V ∧ x ∈ V := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (π.left x)) isOpen_univ
  refine ⟨π.left ⁻¹ᵁ W, IsAffineOpen.preimage hW π.left, ?_, hx⟩
  rintro y hy _ ⟨r, rfl, rfl⟩
  have h' : t.left ≫ π.left = s.left ≫ π.left := congrArg CommaMorphism.left h
  change π.left (t.left r) ∈ W
  rw [← Scheme.Hom.comp_apply, h', Scheme.Hom.comp_apply]
  exact hy

/-- 3ULFIl_2Wis-24539 (6:48:59) [thm] Let `G = (R ⇉ X)` be a groupoid scheme whose projections are
finite locally free and which is an equivalence relation. Then the quotient sheaf `X/R` is
representable by a scheme `Y`, with `X ⟶ Y` finite locally free surjective and `R = X ×_Y X`, if and
only if `X` is a union of affine open sets stable under `R`. -/
@[buffalo "3ULFIl_2Wis-24539"]
theorem thm_24539 (G : GroupoidScheme S) [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    Nonempty (FiniteFlatQuotient G) ↔
      ∀ x : G.objects.left, ∃ V : G.objects.left.Opens,
        IsAffineOpen V ∧ IsStable G.target G.source V ∧ x ∈ V := by
  refine ⟨fun ⟨Q⟩ x => ?_, fun h => ?_⟩
  · have := Q.isAffineHom_quotientMap
    exact exists_stable_affine Q.target_comp_quotientMap x
  · refine Space.nonempty_finiteFlatQuotient_of_affineOrbits G fun Z _ ⟨x, hx⟩ => ?_
    obtain ⟨V, hV, hst, hxV⟩ := h x
    exact ⟨x, hx, V, hV, hst x hxV⟩

/-- 3ULFIl_2Wis-24670 (6:51:10) [prop] In the situation of `thm_24539`, `X` is a union of stable
affine open sets if and only if every equivalence class, which is a finite set, is contained in an
affine open set. -/
@[buffalo "3ULFIl_2Wis-24670"]
theorem prop_24670 (G : GroupoidScheme S) [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsEquivalenceRelation G.target G.source] :
    (∀ x, (orbit G.target G.source x).Finite) ∧
    ((∀ x : G.objects.left, ∃ V : G.objects.left.Opens,
        IsAffineOpen V ∧ IsStable G.target G.source V ∧ x ∈ V) ↔
      ∀ x : G.objects.left, ∃ V : G.objects.left.Opens,
        IsAffineOpen V ∧ orbit G.target G.source x ⊆ V) := by
  have := ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
    G.source.left).1 inferInstance).1
  refine ⟨finite_orbit _ _, fun h x => ?_, fun h => ?_⟩
  · obtain ⟨V, hV, hst, hxV⟩ := h x
    exact ⟨V, hV, hst x hxV⟩
  · refine (thm_24539 G).1 (Space.nonempty_finiteFlatQuotient_of_affineOrbits G
      fun Z _ ⟨x, hx⟩ => ?_)
    obtain ⟨V, hV, hst⟩ := h x
    exact ⟨x, hx, V, hV, hst⟩

/-- The existence half of `hasFiniteQuotient_tfae`, for a relation extended by a groupoid. -/
theorem hasFiniteQuotient_of_extends {R X : Over S} (t s : R ⟶ X) (G : GroupoidScheme S)
    (hX : G.objects = X) (hR : G.arrows = R)
    (hs : eqToHom hR.symm ≫ G.source ≫ eqToHom hX = s)
    (ht : eqToHom hR.symm ≫ G.target ≫ eqToHom hX = t) [IsFiniteLocallyFree s.left]
    [IsFiniteLocallyFree t.left] [IsEquivalenceRelation t s]
    (h : ∀ x : X.left, ∃ V : X.left.Opens, IsAffineOpen V ∧ orbit t s x ⊆ V) :
    HasFiniteQuotient t s := by
  subst hX hR
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hs ht
  subst hs ht
  obtain ⟨Q⟩ := (thm_24539 G).2 ((prop_24670 G).2.2 h)
  exact ⟨Q.space, Q.quotientMap, Q.finiteLocallyFree, Q.surjective, Q.kernelPair⟩

/-- For an equivalence relation `t, s : R ⟶ X` of `S`-schemes with finite locally free projections,
the finite quotient exists if and only if `X` is a union of stable affine open sets, if and only if
every class is contained in an affine open set. -/
theorem hasFiniteQuotient_tfae {R X : Over S} (t s : R ⟶ X) [IsFiniteLocallyFree s.left]
    [IsFiniteLocallyFree t.left] [hrel : IsEquivalenceRelation t s] :
    [HasFiniteQuotient t s,
      ∀ x : X.left, ∃ V : X.left.Opens, IsAffineOpen V ∧ IsStable t s V ∧ x ∈ V,
      ∀ x : X.left, ∃ V : X.left.Opens, IsAffineOpen V ∧ orbit t s x ⊆ V].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨Y, π, hπ, -, hpb⟩ x
    have := hπ.toIsAffineHom
    exact exists_stable_affine hpb.w x
  tfae_have 2 → 3 := fun h x => by
    obtain ⟨V, hV, hst, hxV⟩ := h x
    exact ⟨V, hV, hst x hxV⟩
  tfae_have 3 → 1 := fun h => by
    have h₁ : (prod.lift t s : R ⟶ X ⨯ X) ≫ prod.fst = t := prod.lift_fst _ _
    have h₂ : (prod.lift t s : R ⟶ X ⨯ X) ≫ prod.snd = s := prod.lift_snd _ _
    let j : PreRelation R X := prod.lift t s
    have hj : IsEquivalenceRelation j.target j.source := by
      change IsEquivalenceRelation (prod.lift t s ≫ prod.fst) (prod.lift t s ≫ prod.snd)
      rwa [h₁, h₂]
    have hG := groupoidSchemeOfIsEquivalenceRelation_extendsRelation j
    exact hasFiniteQuotient_of_extends t s _ hG.objects_eq hG.arrows_eq
      (hG.source_eq.trans h₂) (hG.target_eq.trans h₁) h
  tfae_finish

/-- 3ULFIl_2Wis-24799 (6:53:19) [prop] If `X` carries an ample invertible sheaf, or if `X` is
quasi-projective over an affine scheme, every finite subset of `X` is contained in an affine open
set; so the conditions of `thm_24539` hold for every finite locally free equivalence relation. -/
@[buffalo "3ULFIl_2Wis-24799"]
theorem prop_24799 (X : Scheme.{u})
    (hX : (∃ (L : X.Modules) (_ : Stacks.Ample.IsInvertibleModule X L), Stacks.Ample.IsAmple X L) ∨
      ∃ (B : Scheme.{u}) (_ : IsAffine B) (f : X ⟶ B), IsQuasiProjective f) :
    (∀ E : Set X, E.Finite → ∃ V : X.Opens, IsAffineOpen V ∧ E ⊆ V) ∧
      ∀ (h : X ⟶ S) (R : Over S) (t s : R ⟶ Over.mk h) [IsFiniteLocallyFree s.left]
        [IsFiniteLocallyFree t.left] [IsEquivalenceRelation t s], HasFiniteQuotient t s := by
  have key : ∀ E : Set X, E.Finite → ∃ V : X.Opens, IsAffineOpen V ∧ E ⊆ V := by
    intro E hE
    rcases hX with ⟨L, hL, hample⟩ | ⟨B, hB, f, -, L, hL, hrel⟩
    · exact Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample L hample hE
    · obtain ⟨V, hV, hEV⟩ :=
        Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample _
          (hrel.isAmple_preimage _ _ ⊤ (isAffineOpen_top B))
          (hE.preimage ((f ⁻¹ᵁ ⊤).ι.isOpenEmbedding.injective.injOn))
      refine ⟨(f ⁻¹ᵁ ⊤).ι ''ᵁ V, hV.image_of_isOpenImmersion _, fun x hx => ?_⟩
      exact ⟨⟨x, trivial⟩, hEV hx, rfl⟩
  refine ⟨key, fun h R t s _ _ _ => ((hasFiniteQuotient_tfae t s).out 1 3).2 fun x => ?_⟩
  have := ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s.left).1
    inferInstance).1
  exact key _ (finite_orbit t s x)

section Group

variable (X : Over S) (Γ : Type u) [Group Γ] [Finite Γ] (a : Γ →* Aut X)

omit [Group Γ] in
/-- A morphism from a finite sum of copies of `X` which is an isomorphism on each copy is finite. -/
theorem isFinite_actionRelation_left (f : Space.actionRelationScheme X Γ ⟶ X)
    (hf : ∀ g : Γ, IsIso (Sigma.ι (fun _ : Γ => X) g ≫ f)) : IsFinite f.left := by
  have h (g : Γ) : IsFinite (Sigma.ι (fun _ : Γ => X) g ≫ f).left := by
    have := hf g
    infer_instance
  have hfin : IsFinite (Sigma.desc fun g : Γ => (Sigma.ι (fun _ : Γ => X) g ≫ f).left) :=
    isFinite_sigmaDesc
  have he : f.left = (Space.actionRelationUnderlyingIso X Γ).hom ≫
      Sigma.desc fun g : Γ => (Sigma.ι (fun _ : Γ => X) g ≫ f).left := by
    rw [← Iso.inv_comp_eq]
    refine Sigma.hom_ext _ _ fun g => ?_
    rw [Sigma.ι_comp_desc, ← Category.assoc, Space.actionRelationUnderlyingIso_inv_ι]
    rfl
  rw [he]
  infer_instance

omit [Finite Γ] in
/-- The orbit of a point under the relation of a group action is its orbit under the group. -/
theorem orbit_actionRelation (x : X.left) :
    orbit (Space.actionRelationTarget X Γ a) (Space.actionRelationSource X Γ) x =
      Set.range fun g : Γ => (a g).asIso.hom.left x := by
  have hs (g : Γ) : (Sigma.ι (fun _ : Γ => X) g).left ≫ (Space.actionRelationSource X Γ).left =
      𝟙 X.left := by
    rw [← Over.comp_left, Space.actionRelationSource, Sigma.ι_comp_desc, Over.id_left]
  have ht (g : Γ) : (Sigma.ι (fun _ : Γ => X) g).left ≫ (Space.actionRelationTarget X Γ a).left =
      (a g).asIso.hom.left := by
    rw [← Over.comp_left, Space.actionRelationTarget, Sigma.ι_comp_desc]
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨⟨g, z⟩, hz⟩ := (sigmaMk fun _ : Γ => X.left).surjective
      ((Space.actionRelationUnderlyingIso X Γ).hom r)
    rw [sigmaMk_mk] at hz
    have hr' : (Sigma.ι (fun _ : Γ => X) g).left z = r := by
      have h := congrArg (Space.actionRelationUnderlyingIso X Γ).inv hz
      rw [← Scheme.Hom.comp_apply, Space.actionRelationUnderlyingIso_inv_ι,
        ← Scheme.Hom.comp_apply, Iso.hom_inv_id] at h
      exact h
    subst hr'
    have hx : (Space.actionRelationSource X Γ).left ((Sigma.ι (fun _ : Γ => X) g).left z) = x := hr
    rw [← Scheme.Hom.comp_apply, hs] at hx
    refine ⟨g, ?_⟩
    rw [← Scheme.Hom.comp_apply, ht, ← hx]
    rfl
  · rintro ⟨g, rfl⟩
    refine ⟨(Sigma.ι (fun _ : Γ => X) g).left x, ?_, ?_⟩
    · change (Space.actionRelationSource X Γ).left ((Sigma.ι (fun _ : Γ => X) g).left x) = x
      rw [← Scheme.Hom.comp_apply, hs]
      rfl
    · rw [← Scheme.Hom.comp_apply, ht]

/-- 3ULFIl_2Wis-24862 (6:54:22) [prop] Let a finite group `Γ` act freely on the `S`-scheme `X`, that
is with trivial inertia: an element `g ≠ 1` which fixes a point acts non-trivially on its residue
field. Then the quotient `X/Γ` exists as a scheme, with `X ⟶ X/Γ` finite locally free surjective and
`Γ × X = X ×_{X/Γ} X`, if and only if every orbit is contained in an affine open set. -/
@[buffalo "3ULFIl_2Wis-24862"]
theorem prop_24862 (ha : Space.ActsNontriviallyOnFixedResidueFields X Γ a) :
    HasFiniteQuotient (Space.actionRelationTarget X Γ a) (Space.actionRelationSource X Γ) ↔
      ∀ x : X.left, ∃ V : X.left.Opens,
        IsAffineOpen V ∧ Set.range (fun g : Γ => (a g).asIso.hom.left x) ⊆ V := by
  have hrel := Space.actionRelation_isEtaleEquivalenceRelation X Γ a ha
  have h₁ : (Space.actionRelation X Γ a).target = Space.actionRelationTarget X Γ a :=
    prod.lift_fst _ _
  have h₂ : (Space.actionRelation X Γ a).source = Space.actionRelationSource X Γ :=
    prod.lift_snd _ _
  have he := hrel.isEquivalenceRelation
  have hes := hrel.etale_source
  have het := hrel.etale_target
  rw [h₁, h₂] at he
  rw [h₂] at hes
  rw [h₁] at het
  have hfs : IsFinite (Space.actionRelationSource X Γ).left :=
    isFinite_actionRelation_left X Γ _ fun g => by
      rw [Space.actionRelationSource, Sigma.ι_comp_desc]
      infer_instance
  have hft : IsFinite (Space.actionRelationTarget X Γ a).left :=
    isFinite_actionRelation_left X Γ _ fun g => by
      rw [Space.actionRelationTarget, Sigma.ι_comp_desc]
      infer_instance
  have hs : IsFiniteLocallyFree (Space.actionRelationSource X Γ).left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      ⟨hfs, inferInstance, inferInstance⟩
  have ht : IsFiniteLocallyFree (Space.actionRelationTarget X Γ a).left :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
      ⟨hft, inferInstance, inferInstance⟩
  refine ((hasFiniteQuotient_tfae (Space.actionRelationTarget X Γ a)
    (Space.actionRelationSource X Γ)).out 1 3).trans (forall_congr' fun x => ?_)
  rw [orbit_actionRelation]

end Group

end Buffalo.AG.Part09
