/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: the identity component of a group scheme

For a group scheme `G` of finite type over an algebraically closed field, the connected component
`G⁰` of the unit is an open and closed subgroup scheme, and `G` has finitely many connected
components. The essential point is that the product of two connected schemes locally of finite type
over an algebraically closed field is connected.

## References

* the Buffalo lectures on algebraic geometry (1973), 22 June 1973, video `Oqhr-Gt66es`, 1:40:32
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

universe u

namespace Buffalo.AG.Part06

/-! ### Connected components of noetherian spaces -/

section Topology

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X]

/-- The connected components of a noetherian space are open. -/
theorem isOpen_connectedComponent_of_noetherian (x : X) : IsOpen (connectedComponent x) := by
  have h : (connectedComponent x)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents X | Disjoint Z (connectedComponent x)}, Z := by
    ext y
    constructor
    · intro hy
      refine Set.mem_biUnion (x := irreducibleComponent y)
        ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩ mem_irreducibleComponent
      rw [Set.disjoint_left]
      intro z hz hz'
      have h2 : connectedComponent y = connectedComponent z :=
        connectedComponent_eq (irreducibleComponent_subset_connectedComponent hz)
      have h3 : connectedComponent x = connectedComponent z := connectedComponent_eq hz'
      refine hy ?_
      rw [h3, ← h2]
      exact mem_connectedComponent
    · intro hy hy'
      obtain ⟨Z, ⟨-, hZ⟩, hyZ⟩ := Set.mem_iUnion₂.1 hy
      exact Set.disjoint_left.1 hZ hyZ hy'
  rw [← isClosed_compl_iff, h]
  exact Set.Finite.isClosed_biUnion
    (NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1)
    fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

/-- A noetherian space has finitely many connected components. -/
theorem finite_connectedComponents_of_noetherian : Finite (ConnectedComponents X) := by
  have : Finite (irreducibleComponents X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  have hne : ∀ Z : irreducibleComponents X, (Z : Set X).Nonempty := fun Z =>
    Z.property.1.nonempty
  refine Finite.of_surjective
    (fun Z : irreducibleComponents X => ConnectedComponents.mk (hne Z).some) fun y => ?_
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
  refine ⟨⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩, ?_⟩
  refine ConnectedComponents.coe_eq_coe.2 ?_
  exact (connectedComponent_eq (irreducibleComponent_subset_connectedComponent
    (hne ⟨irreducibleComponent y, _⟩).some_mem)).symm

end Topology

/-! ### Products of connected schemes -/

section Product

variable {K : Type u} [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}

theorem mem_of_clopen {Z W : Scheme.{u}} [PreconnectedSpace Z] (s : Z ⟶ W) {U : Set W}
    (hU : IsClopen U) {a b : Z} (h : s a ∈ U) : s b ∈ U := by
  rcases isClopen_iff.1 (hU.preimage s.continuous) with h1 | h1
  · exact absurd (h1 ▸ (show a ∈ s ⁻¹' U from h)) (Set.notMem_empty a)
  · exact (Set.ext_iff.1 h1 b).2 (Set.mem_univ b)

/-- The product of two connected schemes locally of finite type over an algebraically closed field
is connected. -/
theorem preconnectedSpace_pullback (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g] [PreconnectedSpace X] [PreconnectedSpace Y] :
    PreconnectedSpace ↥(pullback f g) := by
  let P := pullback f g
  let π : P ⟶ Spec (.of K) := pullback.fst f g ≫ f
  have hπ : LocallyOfFiniteType π := inferInstance
  have hJ : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace π
  let z₀ : Spec (.of K) := IsLocalRing.closedPoint K
  -- a clopen set that contains a rational point contains all of them
  have key : ∀ (U : Set P), IsClopen U → ∀ p q : Spec (.of K) ⟶ P, p ≫ π = 𝟙 _ → q ≫ π = 𝟙 _ →
      p z₀ ∈ U → q z₀ ∈ U := by
    intro U hU p q hp hq hpU
    have hp1 : (p ≫ pullback.fst f g) ≫ f = 𝟙 _ := (Category.assoc _ _ _).trans hp
    have hq1 : (q ≫ pullback.fst f g) ≫ f = 𝟙 _ := (Category.assoc _ _ _).trans hq
    have hp2 : (p ≫ pullback.snd f g) ≫ g = 𝟙 _ := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hp1]
    have hq2 : (q ≫ pullback.snd f g) ≫ g = 𝟙 _ := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, hq1]
    let s : Y ⟶ P := pullback.lift (g ≫ p ≫ pullback.fst f g) (𝟙 _) (by
      rw [Category.assoc, hp1, Category.comp_id, Category.id_comp])
    let t : X ⟶ P := pullback.lift (𝟙 _) (f ≫ q ≫ pullback.snd f g) (by
      rw [Category.assoc, hq2, Category.comp_id, Category.id_comp])
    have hs : (p ≫ pullback.snd f g) ≫ s = p := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hp2, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
    have ht : (q ≫ pullback.fst f g) ≫ t = q := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hq1, Category.id_comp]
    have hst : (q ≫ pullback.snd f g) ≫ s = (p ≫ pullback.fst f g) ≫ t := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hq2, Category.id_comp,
          Category.assoc (p ≫ _), pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.assoc (p ≫ _),
          pullback.lift_snd, ← Category.assoc (p ≫ _), hp1, Category.id_comp]
    have e : ∀ {Z : Scheme.{u}} (a : Spec (.of K) ⟶ Z) (b : Z ⟶ P) (c : Spec (.of K) ⟶ P),
        a ≫ b = c → b (a z₀) = c z₀ := fun a b c h =>
      (Scheme.Hom.comp_apply a b z₀).symm.trans (congrArg (fun r : _ ⟶ P => r z₀) h)
    have h1 : s ((p ≫ pullback.snd f g) z₀) ∈ U := by rwa [e _ _ _ hs]
    have h2 : s ((q ≫ pullback.snd f g) z₀) ∈ U := mem_of_clopen s hU h1
    have h3 : t ((p ≫ pullback.fst f g) z₀) ∈ U := by
      rw [e _ _ _ rfl, ← hst, ← e _ _ _ rfl]
      exact h2
    have h4 : t ((q ≫ pullback.fst f g) z₀) ∈ U := mem_of_clopen t hU h3
    rwa [e _ _ _ ht] at h4
  -- a non-empty clopen set contains a rational point
  have hpt : ∀ U : Set P, IsClopen U → U.Nonempty →
      ∃ p : Spec (.of K) ⟶ P, p ≫ π = 𝟙 _ ∧ p z₀ ∈ U := by
    intro U hU hne
    obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hne hU.isOpen.isLocallyClosed
    refine ⟨((pointEquivClosedPoint π).symm ⟨x, hxc⟩).val,
      ((pointEquivClosedPoint π).symm ⟨x, hxc⟩).property, ?_⟩
    have h1 := congrArg Subtype.val ((pointEquivClosedPoint π).apply_symm_apply ⟨x, hxc⟩)
    exact (congrArg (· ∈ U) h1).mpr hx
  refine preconnectedSpace_iff_clopen.2 fun U hU => ?_
  by_contra! h
  obtain ⟨p, hp, hpU⟩ := hpt U hU h.1
  obtain ⟨q, hq, hqU⟩ := hpt Uᶜ hU.compl (Set.nonempty_compl.2 h.2)
  exact hqU (key U hU p q hp hq hpU)

end Product

/-! ### Subgroup objects -/

section Subgroup

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G H : C} [GrpObj G]
  (j : H ⟶ G)

/-- The morphisms to `G` that factor through `j`, if `j` is compatible with the group law. -/
def factorSubgroup (h1 : ∃ e, e ≫ j = η[G]) (h2 : ∃ m, m ≫ j = (j ⊗ₘ j) ≫ μ[G])
    (h3 : ∃ i, i ≫ j = j ≫ GrpObj.inv) (T : C) : Subgroup (T ⟶ G) where
  carrier := {a | ∃ a', a' ≫ j = a}
  one_mem' := by
    obtain ⟨e, he⟩ := h1
    exact ⟨toUnit T ≫ e, by rw [Category.assoc, he, Hom.one_def]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    obtain ⟨m, hm⟩ := h2
    exact ⟨lift a b ≫ m, by rw [Category.assoc, hm, ← Category.assoc, lift_map, Hom.mul_def]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨i, hi⟩ := h3
    exact ⟨a ≫ i, by rw [Category.assoc, hi, ← Category.assoc, Hom.inv_def]⟩

/-- A monomorphism to a group object, compatible with the unit, the product and the inverse, defines
a subgroup object. -/
theorem exists_grpObj_of_mono [Mono j] (h1 : ∃ e, e ≫ j = η[G])
    (h2 : ∃ m, m ≫ j = (j ⊗ₘ j) ≫ μ[G]) (h3 : ∃ i, i ≫ j = j ≫ GrpObj.inv) :
    ∃ _ : GrpObj H, IsMonHom j := by
  let S := factorSubgroup j h1 h2 h3
  let F : Cᵒᵖ ⥤ GrpCat :=
    { obj := fun T => GrpCat.of (S T.unop)
      map := fun {T T'} φ => GrpCat.ofHom
        { toFun := fun a => ⟨φ.unop ≫ a.val, by
            obtain ⟨a', ha'⟩ := a.property
            exact ⟨φ.unop ≫ a', by rw [Category.assoc, ha']⟩⟩
          map_one' := Subtype.ext (comp_one φ.unop)
          map_mul' := fun a b => Subtype.ext (comp_mul φ.unop a.val b.val) }
      map_id := fun T => by
        refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
        exact Category.id_comp a.val
      map_comp := fun φ ψ => by
        refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_
        exact Category.assoc _ _ a.val }
  let α : (F ⋙ forget _).RepresentableBy H :=
    { homEquiv := fun {T} =>
        { toFun := fun a => ⟨a ≫ j, a, rfl⟩
          invFun := fun s => s.property.choose
          left_inv := fun a => (cancel_mono j).1
            (Exists.choose_spec (⟨a, rfl⟩ : ∃ a', a' ≫ j = a ≫ j))
          right_inv := fun s => Subtype.ext s.property.choose_spec }
      homEquiv_comp := fun φ a => Subtype.ext (Category.assoc φ a j) }
  have k : ∀ {T : C} (s : S T), α.homEquiv'.symm s ≫ j = s.val := fun s => s.property.choose_spec
  let I : GrpObj H := GrpObj.ofRepresentableBy H F α
  refine ⟨I, ⟨?_, ?_⟩⟩
  · refine (k (1 : S (𝟙_ C))).trans ?_
    change (1 : 𝟙_ C ⟶ G) = _
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp]
  · let a : S (H ⊗ H) := ⟨fst H H ≫ j, fst H H, rfl⟩
    let b : S (H ⊗ H) := ⟨snd H H ≫ j, snd H H, rfl⟩
    refine (k (a * b)).trans ?_
    change (fst H H ≫ j) * (snd H H ≫ j) = _
    rw [Hom.mul_def]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, tensorHom_fst]
    · rw [lift_snd, tensorHom_snd]

end Subgroup

/-! ### The identity component -/

section IdentityComponent

variable {K : Type u} [Field K] [IsAlgClosed K] {G : Scheme.{u}} (f : G ⟶ Spec (.of K))
  [LocallyOfFiniteType f] [QuasiCompact f] [GrpObj (Over.mk f)]

/-- The unit of `G`, as a point. -/
noncomputable def unitPoint : G :=
  (η[Over.mk f]).left (IsLocalRing.closedPoint K)

/-- Oqhr-Gt66es-6032 (1:40:32) [prop] For a group scheme `G` of finite type over an algebraically
closed field, the connected component `G⁰` of the unit is an open and closed subscheme `U`, which is
a subgroup scheme, and `G` has only finitely many connected components. Partial: the base field is
algebraically closed, and the quotient `G/G⁰` is not constructed. -/
@[buffalo "Oqhr-Gt66es-6032"]
theorem prop_6032_algClosed :
    Finite (ConnectedComponents G) ∧
    ∃ U : G.Opens, (U : Set G) = connectedComponent (unitPoint f) ∧ IsClosed (U : Set G) ∧
      ∃ _ : GrpObj (Over.mk (U.ι ≫ f)),
        IsMonHom (Over.homMk U.ι : Over.mk (U.ι ≫ f) ⟶ Over.mk f) := by
  have hG1 : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have hG2 : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have hG3 : IsNoetherian G := { }
  refine ⟨finite_connectedComponents_of_noetherian, ?_⟩
  let e := unitPoint f
  let U : G.Opens := ⟨connectedComponent e, isOpen_connectedComponent_of_noetherian e⟩
  refine ⟨U, rfl, isClosed_connectedComponent, ?_⟩
  let H : Over (Spec (.of K)) := Over.mk (U.ι ≫ f)
  let j : H ⟶ Over.mk f := Over.homMk U.ι
  have hj : Mono j := inferInstanceAs
    (Mono (Over.homMk U.ι : Over.mk (U.ι ≫ f) ⟶ Over.mk f))
  have hUc : ConnectedSpace U.toScheme :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := e))
  let eU : U.toScheme := ⟨e, mem_connectedComponent⟩
  -- the morphisms to `G` with values in `U` factor through `H`
  have hfac : ∀ {T : Over (Spec (.of K))} (t : T ⟶ Over.mk f),
      (∀ z, t.left z ∈ U) → ∃ t', t' ≫ j = t := by
    intro T t ht
    have hr : Set.range t.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact ht z
    let l : T.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι t.left hr
    have hl : l ≫ U.ι = t.left := IsOpenImmersion.lift_fac _ _ _
    have hw : l ≫ (U.ι ≫ f) = T.hom := by
      rw [← Category.assoc, hl]
      exact Over.w t
    exact ⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩
  -- a morphism from a connected scheme that takes a value in `U` has all its values in `U`
  have hconn : ∀ {T : Scheme.{u}} [PreconnectedSpace T] (t : T ⟶ G) (z₀ : T), t z₀ = e →
      ∀ z, t z ∈ U := by
    intro T _ t z₀ hz₀ z
    have h1 : _root_.IsPreconnected (Set.range t) := isPreconnected_range t.continuous
    exact h1.subset_connectedComponent ⟨z₀, hz₀⟩ ⟨z, rfl⟩
  let z₀ : Spec (.of K) := IsLocalRing.closedPoint K
  have hsub : ∀ z : Spec (.of K), z = z₀ := fun z =>
    Subsingleton.elim (α := PrimeSpectrum K) z z₀
  have h1 : ∃ u, u ≫ j = η[Over.mk f] := by
    refine hfac _ fun z => ?_
    rw [show z = z₀ from hsub z]
    exact mem_connectedComponent
  obtain ⟨u, hu⟩ := h1
  have hue : ∀ {T : Over (Spec (.of K))} (a b : 𝟙_ (Over (Spec (.of K))) ⟶ T), a = b →
      a.left z₀ = b.left z₀ := fun a b h => by rw [h]
  have hcomp : ∀ {A B : Over (Spec (.of K))} (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) (b : A ⟶ B),
      b.left (a.left z₀) = (a ≫ b).left z₀ := fun a b =>
    (Scheme.Hom.comp_apply a.left b.left z₀).symm
  refine exists_grpObj_of_mono j ⟨u, hu⟩ (hfac _ ?_) (hfac _ ?_)
  · have hP : PreconnectedSpace ↥((H ⊗ H).left) :=
      have : PreconnectedSpace U.toScheme := hUc.toPreconnectedSpace
      preconnectedSpace_pullback (U.ι ≫ f) (U.ι ≫ f)
    refine hconn ((j ⊗ₘ j) ≫ μ[Over.mk f]).left ((lift u u).left z₀) ?_
    refine (hcomp _ _).trans (hue _ _ ?_)
    rw [← Category.assoc, lift_map, hu]
    have h2 := lift_comp_one_left (B := Over.mk f) (𝟙 (𝟙_ (Over (Spec (.of K))))) η[Over.mk f]
    rwa [Category.id_comp] at h2
  · have hP : PreconnectedSpace ↥H.left := hUc.toPreconnectedSpace
    refine hconn (j ≫ GrpObj.inv).left (u.left z₀) ?_
    refine (hcomp _ _).trans (hue _ _ ?_)
    rw [← Category.assoc, hu]
    have h2 : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f) = η[Over.mk f] := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have h3 := inv_one (G := 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f)
    rw [Hom.inv_def, h2] at h3
    exact h3

end IdentityComponent

end Buffalo.AG.Part06
