/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02k
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02: the equivalence between étale schemes and Galois sets

Entries `3ULFIl_2Wis-3644`, `3ULFIl_2Wis-3706`, `3ULFIl_2Wis-3836` of
`docs/buffalo-groupes/index.tex`, and the first consequences (`3ULFIl_2Wis-6157`,
`3ULFIl_2Wis-6289`, `3ULFIl_2Wis-6489`).

## Main results

* `EtalePi.etaleEquiv`: étale `k`-schemes are equivalent to discrete `π`-sets.
* `EtalePi.etale_limits`, `EtalePi.etale_colimits`: finite limits and arbitrary colimits of étale
  `k`-schemes exist, are computed in all schemes, and correspond to those of the `π`-sets.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02.EtalePi

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

section PiSet

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The sets with an action of `G` whose stabilizers are open. -/
def IsDisc : ObjectProperty (Action (Type u) G) :=
  fun E ↦ ∀ a : E.V, IsOpen {g : G | E.ρ g a = a}

/-- The category of discrete `G`-sets with continuous action. -/
abbrev PiSet := (IsDisc G).FullSubcategory

instance [IsTopologicalGroup G] (J : Type u) [SmallCategory J] :
    (IsDisc G).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro E ⟨h⟩ a
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective _
      (isColimitOfPreserves (Action.forget (Type u) G) h.isColimit) a
    have hj := h.prop_diag_obj j y
    let c := (h.ι.app j).hom
    have hc : ∀ g : G, E.ρ g (c y) = c ((h.diag.obj j).ρ g y) := fun g ↦
      (congr($((h.ι.app j).comm g) y)).symm
    have h1 : (1 : G) ∈ {g : G | (h.diag.obj j).ρ g y = y} := by simp
    let H : Subgroup G :=
      { carrier := {g : G | E.ρ g (c y) = c y}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          have ha' : E.ρ a (c y) = c y := ha
          have hb' : E.ρ b (c y) = c y := hb
          change E.ρ (a * b) (c y) = c y
          rw [map_mul]
          change E.ρ a (E.ρ b (c y)) = c y
          rw [hb', ha']
        inv_mem' := fun {a} ha ↦ by
          have ha' : E.ρ a (c y) = c y := ha
          change E.ρ a⁻¹ (c y) = c y
          nth_rw 1 [← ha']
          change (E.ρ a⁻¹ * E.ρ a) (c y) = c y
          rw [← map_mul, inv_mul_cancel, map_one]
          rfl }
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) (Filter.mem_of_superset (hj.mem_nhds h1) ?_)
    intro g hg
    change E.ρ g (c y) = c y
    rw [hc, show (h.diag.obj j).ρ g y = y from hg]

end PiSet

section Functor

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]

/-- `X ↦ X(Ω)`, from `k`-schemes to sets with an action of `π = Gal(Ω/k)`. -/
noncomputable def points : Over (Spec (.of k)) ⥤ Action (Type u) Gal(Ω/k) where
  obj X := Action.ofMulAction Gal(Ω/k) (sp k Ω ⟶ X)
  map f :=
    { hom := TypeCat.ofHom fun p ↦ p ≫ f
      comm := fun σ ↦ by
        ext p
        exact smul_comp σ p f }
  map_id X := by
    ext p
    exact Category.comp_id p
  map_comp f g := by
    ext p
    exact (Category.assoc p f g).symm

variable [IsSepClosed Ω] [IsGalois k Ω]

/-- For `X` étale over `k` and *every* `k`-scheme `Y`, the morphisms `X → Y` are the equivariant
maps `X(Ω) → Y(Ω)`. -/
theorem points_map_bijective (X Y : Over (Spec (.of k))) [Etale X.hom] :
    Function.Bijective ((points k Ω).map : (X ⟶ Y) → _) := by
  constructor
  · intro f g h
    exact hom_ext_points (Ω := Ω) fun p ↦ congr($(congrArg Action.Hom.hom h) p)
  · intro φ
    obtain ⟨f, hf⟩ := exists_hom_of_equivariant (Ω := Ω) (X := X) (Y := Y) (fun p ↦ φ.hom p)
      fun σ p ↦ congr($(φ.comm σ) p)
    refine ⟨f, ?_⟩
    ext p
    exact hf p

instance (X : (Spec (.of k)).Etale) : Etale ((Scheme.Etale.forget _).obj X).hom := X.prop

/-- `X ↦ X(Ω)`, from étale `k`-schemes to discrete `π`-sets. -/
noncomputable def etalePoints : (Spec (.of k)).Etale ⥤ PiSet Gal(Ω/k) :=
  (IsDisc Gal(Ω/k)).lift (Scheme.Etale.forget _ ⋙ points k Ω) fun X p ↦
    isOpen_stabilizer (k := k) (Ω := Ω) ((Scheme.Etale.forget _).obj X) p

instance : (etalePoints k Ω).Faithful where
  map_injective {X _} _ _ h := (Scheme.Etale.forget _).map_injective
    ((points_map_bijective k Ω ((Scheme.Etale.forget _).obj X) _).1
      (congrArg (fun F ↦ (IsDisc Gal(Ω/k)).ι.map F) h))

instance : (etalePoints k Ω).Full where
  map_surjective {X Y} φ := by
    obtain ⟨f, hf⟩ := (points_map_bijective k Ω ((Scheme.Etale.forget _).obj X)
      ((Scheme.Etale.forget _).obj Y)).2 φ.hom
    obtain ⟨g, rfl⟩ := (Scheme.Etale.forget _).map_surjective f
    exact ⟨g, InducedCategory.hom_ext hf⟩

instance : (etalePoints k Ω).EssSurj where
  mem_essImage E := by
    let _ : MulAction Gal(Ω/k) E.obj.V :=
      { smul := fun σ a ↦ E.obj.ρ σ a
        one_smul := fun a ↦ by
          change E.obj.ρ 1 a = a
          rw [map_one]
          rfl
        mul_smul := fun σ τ a ↦ by
          change E.obj.ρ (σ * τ) a = _
          rw [map_mul]
          rfl }
    obtain ⟨X, hX, e, he⟩ := exists_scheme_of_action (k := k) (Ω := Ω) E.obj.V E.property
    have key : ∀ (σ : Gal(Ω/k)) (p : sp k Ω ⟶ X), e.symm (σ • p) = σ • e.symm p := by
      intro σ p
      rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
    refine ⟨Scheme.Etale.mk X.hom, ⟨InducedCategory.isoMk (Action.mkIso e.symm.toIso ?_)⟩⟩
    intro σ
    ext p
    exact key σ p

instance : (etalePoints k Ω).IsEquivalence where

/-- _3ULFIl_2Wis-3644 (1:00:44) [thm] **The functor `X ↦ X(Ω)` is an equivalence from the category
of étale `k`-schemes to that of discrete sets with a continuous action of `π = Gal(Ω/k)`**, for
`Ω` a separable closure of `k`. No finiteness is assumed. -/
@[buffalo "3ULFIl_2Wis-3644"]
noncomputable def etaleEquiv : (Spec (.of k)).Etale ≌ PiSet Gal(Ω/k) :=
  (etalePoints k Ω).asEquivalence

/-- _3ULFIl_2Wis-3706 (1:01:46) [prop] Finite limits of étale `k`-schemes exist, are computed in
the category of all `k`-schemes, and correspond to the finite limits of the `π`-sets. -/
@[buffalo "3ULFIl_2Wis-3706"]
theorem etale_limits : HasFiniteLimits (Spec (.of k)).Etale ∧
    PreservesFiniteLimits (Scheme.Etale.forget (Spec (.of k))) ∧
    PreservesFiniteLimits (etalePoints k Ω) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- _3ULFIl_2Wis-3836 (1:03:56) [prop] **Arbitrary colimits of étale `k`-schemes exist, are computed
in the category of all schemes, and correspond to the colimits of the discrete `π`-sets**, which
are those of the underlying sets with action. -/
@[buffalo "3ULFIl_2Wis-3836"]
theorem etale_colimits (J : Type u) [SmallCategory J] :
    HasColimitsOfShape J (Spec (.of k)).Etale ∧
    PreservesColimitsOfShape J (Scheme.Etale.forget (Spec (.of k)) ⋙ Over.forget _) ∧
    PreservesColimitsOfShape J (etalePoints k Ω ⋙ (IsDisc Gal(Ω/k)).ι) := by
  have h1 : HasColimitsOfShape J (Spec (.of k)).Etale :=
    Adjunction.hasColimitsOfShape_of_equivalence (etalePoints k Ω)
  have h2 : PreservesColimitsOfShape J (etalePoints k Ω ⋙ (IsDisc Gal(Ω/k)).ι) := inferInstance
  refine ⟨h1, ?_, h2⟩
  suffices h3 : PreservesColimitsOfShape J (Scheme.Etale.forget (Spec (.of k))) from inferInstance
  refine ⟨fun {F} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  let P := points k Ω
  have hc' : IsColimit ((etalePoints k Ω ⋙ (IsDisc Gal(Ω/k)).ι).mapCocone c) :=
    isColimitOfPreserves _ hc
  have hb := fun (X : (Spec (.of k)).Etale) (Y : Over (Spec (.of k))) ↦
    points_map_bijective k Ω ((Scheme.Etale.forget _).obj X) Y
  have hex : ∀ s : Cocone (F ⋙ Scheme.Etale.forget (Spec (.of k))),
      ∃ f : (Scheme.Etale.forget _).obj c.pt ⟶ s.pt,
        ∀ j, (Scheme.Etale.forget _).map (c.ι.app j) ≫ f = s.ι.app j := by
    intro s
    let t : Cocone (F ⋙ etalePoints k Ω ⋙ (IsDisc Gal(Ω/k)).ι) :=
      { pt := P.obj s.pt
        ι := (Functor.whiskerRight s.ι P :
          (F ⋙ Scheme.Etale.forget (Spec (.of k))) ⋙ P ⟶ _) }
    obtain ⟨f, hf⟩ := (hb c.pt s.pt).2 (hc'.desc t)
    refine ⟨f, fun j ↦ (hb (F.obj j) s.pt).1 ?_⟩
    rw [Functor.map_comp, hf]
    exact hc'.fac t j
  choose d hd using hex
  exact
    { desc := d
      fac := hd
      uniq := fun s m hm ↦ (hb c.pt s.pt).1 (hc'.hom_ext fun j ↦ by
        change P.map ((Scheme.Etale.forget _).map (c.ι.app j)) ≫ P.map m =
          P.map ((Scheme.Etale.forget _).map (c.ι.app j)) ≫ P.map (d s)
        rw [← Functor.map_comp, ← Functor.map_comp, hd]
        exact congrArg P.map (hm j)) }

end Functor

end Buffalo.Groupes.Part02.EtalePi
