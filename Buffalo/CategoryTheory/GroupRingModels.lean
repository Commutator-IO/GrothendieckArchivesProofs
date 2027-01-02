/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.LieSheafification
public import Mathlib.Algebra.Category.Ring.Limits
import Grothendieck.Attr

/-!
# A group and a ring with the same Lie ring, in a topos

Let `(C, J)` be a site. The groups, the rings and the Lie rings of the topos `Sh(C, J)` are the
sheaves of groups, of rings and of Lie rings. For a sheaf of groups `G`, the terms of the lower
central series of `G` in the topos are the subsheaves `γSh J G n` of the sections which belong
locally to `γₙ(G(U))`: `γSh J G (n + 1)` is the smallest subsheaf of groups which contains the
commutators of `γSh J G n` and `G`. The Lie ring of `G` in the topos is the
sheaf associated with `U ↦ ⨁ₙ γₙ(G(U))/γₙ₊₁(G(U))`.

The models of the 2-fibre product of the theory of groups and of the theory of rings over the
theory of Lie rings are then the triples formed of a sheaf of groups, a sheaf of rings and an
isomorphism of their Lie rings.

## Main definitions

* `γSh`: the lower central series of a sheaf of groups;
* `lieOfGroupSh`, `lieOfRingSh`: the two functors to the sheaves of Lie rings;
* `groupRingEquivSh`: the models in the topos.

## Main results

* `γSh_zero`, `commutator_mem_γSh`, `γSh_succ_le`: the characterisation of `γSh`;
* `clSh_mul`, `clSh_eq_zero_iff`, `lie_clSh`: the classes in the Lie ring of the sections of `γSh`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:19:11
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite Limits
open scoped commutatorElement

namespace Buffalo.Topos.LieSeries

variable {C : Type u} [Category.{v} C]

section Series

variable (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- The restriction in a presheaf of groups. -/
abbrev rG {U V : C} (f : V ⟶ U) : G.obj (op U) →* G.obj (op V) := (G.map f.op).hom

lemma rG_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : G.obj (op U)) :
    rG G (g ≫ f) x = rG G g (rG G f x) := by
  rw [rG, op_comp, G.map_comp]
  rfl

/-- A family of subgroups is a subsheaf of groups of `G`. -/
structure IsSubsheaf (K : ∀ U : C, Subgroup (G.obj (op U))) : Prop where
  res {U V : C} (f : V ⟶ U) {x : G.obj (op U)} (hx : x ∈ K U) : rG G f x ∈ K V
  loc {U : C} (x : G.obj (op U)) (R : Sieve U) (hR : R ∈ J U)
    (h : ∀ (V : C) (f : V ⟶ U), R f → rG G f x ∈ K V) : x ∈ K U

/-- The lower central series in the topos: the sections which are locally in `γₙ`. -/
def γSh (n : ℕ) (U : C) : Subgroup (G.obj (op U)) where
  carrier := {x | ∃ R ∈ J U, ∀ (V : C) (f : V ⟶ U), R f → rG G f x ∈ γ (G.obj (op V)) n}
  mul_mem' := by
    rintro x y ⟨R, hR, h⟩ ⟨R', hR', h'⟩
    refine ⟨R ⊓ R', J.intersection_covering hR hR', fun V f hf => ?_⟩
    rw [map_mul]
    exact mul_mem (h V f hf.1) (h' V f hf.2)
  one_mem' := ⟨⊤, J.top_mem _, fun V f _ => by rw [map_one]; exact one_mem _⟩
  inv_mem' := by
    rintro x ⟨R, hR, h⟩
    refine ⟨R, hR, fun V f hf => ?_⟩
    rw [map_inv]
    exact inv_mem (h V f hf)

lemma γSh_isSubsheaf (n : ℕ) : IsSubsheaf J G (γSh J G n) where
  res {U V} f x := by
    rintro ⟨R, hR, h⟩
    exact ⟨R.pullback f, J.pullback_stable f hR, fun W g hg => rG_comp G f g x ▸ h W (g ≫ f) hg⟩
  loc {U} x R hR h := by
    refine ⟨⟨fun V f => rG G f x ∈ γ (G.obj (op V)) n, fun {V W f} hf g => ?_⟩,
      J.transitive hR _ fun V f hf => ?_, fun V f hf => hf⟩
    · rw [rG_comp]
      exact map_mem_γ (rG G g) hf
    · obtain ⟨R', hR', h'⟩ := h V f hf
      refine J.superset_covering (fun W g hg => ?_) hR'
      change rG G (g ≫ f) x ∈ _
      rw [rG_comp]
      exact h' W g hg

/-- The first term is `G`. -/
theorem γSh_zero (U : C) : γSh J G 0 U = ⊤ :=
  top_unique fun _ _ => ⟨⊤, J.top_mem _, fun _ _ _ => Subgroup.mem_top _⟩

/-- The commutators of `γₙ` and of `G` are in `γₙ₊₁`. -/
theorem commutator_mem_γSh {n : ℕ} {U : C} {x : G.obj (op U)} (hx : x ∈ γSh J G n U)
    (y : G.obj (op U)) : ⁅x, y⁆ ∈ γSh J G (n + 1) U := by
  obtain ⟨R, hR, h⟩ := hx
  refine ⟨R, hR, fun V f hf => ?_⟩
  rw [map_commutatorElement]
  exact comm_mem (j := 0) le_rfl (h V f hf) (Subgroup.mem_top _)

/-- The term `γₙ₊₁` is the smallest subsheaf of groups which contains the commutators of `γₙ` and
of `G`. -/
theorem γSh_succ_le {n : ℕ} {K : ∀ U : C, Subgroup (G.obj (op U))} (hK : IsSubsheaf J G K)
    (h : ∀ (U : C) (x y : G.obj (op U)), x ∈ γSh J G n U → ⁅x, y⁆ ∈ K U) (U : C) :
    γSh J G (n + 1) U ≤ K U := by
  rintro x ⟨R, hR, hx⟩
  refine hK.loc x R hR fun V f hf => ?_
  have h₁ : γ (G.obj (op V)) (n + 1) ≤ K V := by
    refine Subgroup.commutator_le.2 fun a ha b _ => h V a b ?_
    exact ⟨⊤, J.top_mem _, fun W g _ => map_mem_γ (rG G g) ha⟩
  exact h₁ (hx V f hf)

end Series

section Models

variable (J : GrothendieckTopology C)

/-- The Lie ring of a group of the topos. -/
noncomputable def lieOfGroupSh : Sheaf J GrpCat.{max u v} ⥤ LieSh.{max u v} J :=
  sheafToPresheaf J _ ⋙ (Functor.whiskeringRight _ _ _).obj lieOfGroup ⋙ lieSheafify J

/-- The Lie ring of a ring of the topos, for the bracket `x y - y x`. -/
def lieOfRingSh : Sheaf J RingCat.{max u v} ⥤ LieSh.{max u v} J :=
  (isLieSheaf J).lift (sheafToPresheaf J _ ⋙ (Functor.whiskeringRight _ _ _).obj lieOfRing)
    fun A => (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J A.obj (CategoryTheory.forget _)).1 A.property)

/-- The morphisms from the Lie ring of `G` to a sheaf of Lie rings `M` are the morphisms of
presheaves of Lie rings from `U ↦ ⨁ₙ γₙ(G(U))/γₙ₊₁(G(U))` to `M`. -/
noncomputable def lieOfGroupShHom (G : Sheaf J GrpCat.{max u v}) (M : LieSh.{max u v} J) :
    ((lieOfGroupSh J).obj G ⟶ M) ≃ (G.obj ⋙ lieOfGroup ⟶ M.obj) :=
  (lieAdjunction J).homEquiv _ _

/-! ### The classes of the sections of `γSh` -/

section Classes

variable {J} (G : Sheaf J GrpCat.{max u v})

/-- The presheaf of the Lie rings of the groups of sections. -/
noncomputable abbrev grP : Cᵒᵖ ⥤ LieRng.{max u v} := G.obj ⋙ lieOfGroup

lemma rP_cl {U V : C} (f : V ⟶ U) {n : ℕ} {x : G.obj.obj (op U)} (hx : x ∈ γ _ n) :
    rP (grP G) f (cl n x hx) = cl n (rG G.obj f x) (map_mem_γ (rG G.obj f) hx) :=
  lieMap_cl _ hx

/-- The sections over `U` of the Lie ring of `G`. -/
abbrev LSh (U : C) : Type (max u v) := (((lieOfGroupSh J).obj G).obj.obj (op U)).carrier

/-- The restriction of the sections of the Lie ring of `G`. -/
noncomputable abbrev rL {U V : C} (f : V ⟶ U) : LSh G U →ₗ⁅ℤ⁆ LSh G V :=
  rP ((lieOfGroupSh J).obj G).obj f

/-- The morphism from the Lie ring of the group of sections to the sections of the Lie ring. -/
noncomputable abbrev uL (U : C) : LieGr (G.obj.obj (op U)) →ₗ⁅ℤ⁆ LSh G U :=
  LieRng.ap ((toLieSheafify J (grP G)).app (op U))

lemma uL_res {U V : C} (f : V ⟶ U) (x : LieGr (G.obj.obj (op U))) :
    uL G V (rP (grP G) f x) = rL G f (uL G U x) :=
  ι_res (toSheafify J (grP G ⋙ toAb)) f x

lemma LSh_ext {U : C} {R : Sieve U} (hR : R ∈ J U) {s t : LSh G U}
    (h : ∀ (V : C) (f : V ⟶ U), R f → rL G f s = rL G f t) : s = t :=
  sheaf_ext (isAssociated_toSheafify J (grP G)).sheaf hR h

lemma existsUnique_clSh {n : ℕ} {U : C} {x : G.obj.obj (op U)} (hx : x ∈ γSh J G.obj n U) :
    ∃! s : LSh G U, ∀ (V : C) (f : V ⟶ U) (hf : rG G.obj f x ∈ γ _ n),
      rL G f s = uL G V (cl n (rG G.obj f x) hf) := by
  obtain ⟨R, hR, h⟩ := hx
  obtain ⟨s, hs⟩ := sheaf_glue (isAssociated_toSheafify J (grP G)).sheaf hR
    (fun V f hf => uL G V (cl n (rG G.obj f x) (h V f hf))) fun V W f g hf => by
      refine (uL_res G g _).symm.trans (congrArg (uL G W) ((rP_cl G g _).trans ?_))
      congr 1
      exact (rG_comp G.obj f g x).symm
  refine ⟨s, fun V f hf => LSh_ext G (J.pullback_stable f hR) fun W g hg => ?_, fun t ht =>
    LSh_ext G hR fun V f hf => (ht V f (h V f hf)).trans (hs V f hf).symm⟩
  rw [← uL_res, rP_cl]
  refine (rQ_comp f g _).trans ((hs W (g ≫ f) hg).trans (congrArg (uL G W) ?_))
  congr 1
  exact rG_comp G.obj f g x

/-- The class of degree `n` of a section of `γSh J G n`, in the Lie ring of `G`. -/
noncomputable def clSh (n : ℕ) {U : C} (x : G.obj.obj (op U)) (hx : x ∈ γSh J G.obj n U) :
    LSh G U := (existsUnique_clSh G hx).choose

lemma res_clSh {n : ℕ} {U V : C} {x : G.obj.obj (op U)} (hx : x ∈ γSh J G.obj n U) (f : V ⟶ U)
    (hf : rG G.obj f x ∈ γ _ n) :
    rL G f (clSh G n x hx) = uL G V (cl n (rG G.obj f x) hf) :=
  (existsUnique_clSh G hx).choose_spec.1 V f hf

/-- The class is additive. -/
theorem clSh_mul {n : ℕ} {U : C} {x y : G.obj.obj (op U)} (hx : x ∈ γSh J G.obj n U)
    (hy : y ∈ γSh J G.obj n U) :
    clSh G n (x * y) (mul_mem hx hy) = clSh G n x hx + clSh G n y hy := by
  obtain ⟨R, hR, h⟩ := id hx
  obtain ⟨R', hR', h'⟩ := id hy
  refine LSh_ext G (J.intersection_covering hR hR') fun V f hf => ?_
  have h₁ := h V f hf.1
  have h₂ := h' V f hf.2
  rw [map_add, res_clSh G _ f h₁, res_clSh G _ f h₂,
    res_clSh G _ f (by rw [map_mul]; exact mul_mem h₁ h₂), ← map_add, ← cl_mul]
  congr 2
  exact map_mul _ _ _

lemma mem_of_cl_eq_zero {H : Type*} [Group H] {n : ℕ} {x : H} (hx : x ∈ γ H n)
    (h : cl n x hx = 0) : x ∈ γ H (n + 1) := by
  have h₁ : (Additive.ofMul (QuotientGroup.mk ⟨x, hx⟩) : Additive (Gr H n)) = 0 :=
    DirectSum.of_injective (β := fun n => Additive (Gr H n)) n (h.trans (map_zero _).symm)
  exact (QuotientGroup.eq_one_iff (⟨x, hx⟩ : γ H n)).1 h₁

/-- The class of degree `n` of a section is zero if and only if the section is in the next term of
the lower central series of the topos. -/
theorem clSh_eq_zero_iff {n : ℕ} {U : C} {x : G.obj.obj (op U)} (hx : x ∈ γSh J G.obj n U) :
    clSh G n x hx = 0 ↔ x ∈ γSh J G.obj (n + 1) U := by
  constructor
  · intro h₀
    obtain ⟨R, hR, h⟩ := id hx
    refine (γSh_isSubsheaf J G.obj (n + 1)).loc x R hR fun V f hf => ?_
    have h₁ := res_clSh G hx f (h V f hf)
    rw [h₀, map_zero] at h₁
    obtain ⟨R', hR', h₂⟩ := (isAssociated_toSheafify J (grP G)).inj
      (cl n (rG G.obj f x) (h V f hf)) 0 (h₁.symm.trans (map_zero (uL G V)).symm)
    refine ⟨R', hR', fun W g hg => mem_of_cl_eq_zero (map_mem_γ (rG G.obj g) (h V f hf)) ?_⟩
    exact (rP_cl G g _).symm.trans ((h₂ W g hg).trans (map_zero _))
  · rintro ⟨R, hR, h⟩
    refine LSh_ext G hR fun V f hf => ?_
    rw [res_clSh G hx f (γ_succ_le (h V f hf)), cl_zero (h V f hf), map_zero, map_zero]

/-- The bracket of two classes is the class of the commutator. -/
theorem lie_clSh {i j : ℕ} {U : C} {x y : G.obj.obj (op U)} (hx : x ∈ γSh J G.obj i U)
    (hy : y ∈ γSh J G.obj j U) :
    ∃ h : ⁅x, y⁆ ∈ γSh J G.obj (i + j + 1) U,
      ⁅clSh G i x hx, clSh G j y hy⁆ = clSh G (i + j + 1) ⁅x, y⁆ h := by
  obtain ⟨R, hR, h⟩ := id hx
  obtain ⟨R', hR', h'⟩ := id hy
  have h₀ (V : C) (f : V ⟶ U) (hf : (R ⊓ R') f) : rG G.obj f ⁅x, y⁆ ∈ γ _ (i + j + 1) := by
    rw [map_commutatorElement]
    exact comm_mem le_rfl (h V f hf.1) (h' V f hf.2)
  have hm : ⁅x, y⁆ ∈ γSh J G.obj (i + j + 1) U := ⟨_, J.intersection_covering hR hR', h₀⟩
  refine ⟨hm, LSh_ext G (J.intersection_covering hR hR') fun V f hf => ?_⟩
  have h₁ := h V f hf.1
  have h₂ := h' V f hf.2
  rw [LieHom.map_lie, res_clSh G hx f h₁, res_clSh G hy f h₂, res_clSh G hm f (h₀ V f hf),
    ← LieHom.map_lie, lie_cl]
  congr 2
  exact (map_commutatorElement _ _ _).symm

/-- A section of the Lie ring of `G` is locally the image of an element of the direct sum
of the `γₙ/γₙ₊₁` of the group of sections. -/
theorem exists_local_uL {U : C} (s : LSh G U) :
    ∃ R ∈ J U, ∀ (V : C) (f : V ⟶ U), R f → ∃ x, uL G V x = rL G f s :=
  (isAssociated_toSheafify J (grP G)).surj s

end Classes

/-! ### The models -/

/-- PqCQM3Pcl6Q-33551 (9:19:11) [ex] In the topos of the sheaves on a site, the objects of the
2-fibre product of the category of groups and of the category of rings over the category of
Lie rings are the triples formed of a sheaf of groups, a sheaf of rings and an isomorphism between
their sheaves of Lie rings. -/
@[buffalo "PqCQM3Pcl6Q-33551"]
noncomputable def groupRingEquivSh :
    CategoricalPullback (lieOfGroupSh.{v, u} J) (lieOfRingSh.{v, u} J) ≃
      Σ (G : Sheaf J GrpCat.{max u v}) (A : Sheaf J RingCat.{max u v}),
        (lieOfGroupSh J).obj G ≅ (lieOfRingSh J).obj A where
  toFun x := ⟨x.fst, x.snd, x.iso⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- PqCQM3Pcl6Q-33551 (9:19:11) [ex] The universal property of the 2-fibre product, in the topos
of the sheaves on a site. -/
@[buffalo "PqCQM3Pcl6Q-33551"]
noncomputable def groupRingFunctorsSh (X : Type*) [Category* X] :
    (X ⥤ CategoricalPullback (lieOfGroupSh.{v, u} J) (lieOfRingSh.{v, u} J)) ≌
      CategoricalPullback.CatCommSqOver (lieOfGroupSh.{v, u} J) (lieOfRingSh.{v, u} J) X :=
  CategoricalPullback.functorEquiv _ _ X

end Models

end Buffalo.Topos.LieSeries
