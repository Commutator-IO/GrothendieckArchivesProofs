/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: the quotient of a sheaf of groups by a subgroup

Let `G` be a presheaf of groups on a site and `H ⊆ G` a subgroup which is defined locally. The
quotient sheaf `G/H` is a sheaf of sets `Q` with a locally surjective morphism `π : G ⟶ Q` such
that `π(x) = π(y)` if and only if `x⁻¹y` is a section of `H`.

## Main results

* `Buffalo.AG.Part09.exists_isQuotientSheaf`: the quotient sheaf exists.
* `Buffalo.AG.Part09.IsQuotientSheaf.exists_unique_desc`: its universal property.
* `Buffalo.AG.Part09.IsQuotientSheaf.exists_action`: `G` acts on `G/H` by left translations.
* `Buffalo.AG.Part09.IsQuotientSheaf.exists_group`: if `H` is normal, `G/H` is a sheaf of groups
  and `π` is a homomorphism.
* `Buffalo.AG.Part09.prop_22719`: the entry of the index.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:18:39)
-/

@[expose] public section

open CategoryTheory Opposite

universe w v u

namespace Buffalo.AG.Part09

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Sheaf

variable {A B Q T : Cᵒᵖ ⥤ Type w}

theorem map_op_comp (F : Cᵒᵖ ⥤ Type w) {U V W : C} (g : W ⟶ V) (f : V ⟶ U) (x : F.obj (op U)) :
    F.map (g ≫ f).op x = F.map g.op (F.map f.op x) := by
  rw [op_comp, F.map_comp]
  rfl

/-- Two sections of a sheaf are equal if they are equal on the members of a covering sieve. -/
theorem eq_of_forall_map_eq (hT : Presieve.IsSheaf J T) {U : C} {S : Sieve U} (hS : S ∈ J U)
    {x y : T.obj (op U)} (h : ∀ ⦃V : C⦄ (f : V ⟶ U), S f → T.map f.op x = T.map f.op y) : x = y :=
  (hT S hS).isSeparatedFor.ext h

/-- A morphism from `A` to a sheaf which is constant on the fibres of a locally surjective morphism
`A ⟶ Q` factors through `Q`. -/
theorem exists_desc (π : A ⟶ Q) [Presheaf.IsLocallySurjective J π] (hT : Presieve.IsSheaf J T)
    (φ : A ⟶ T) (h : ∀ (U : Cᵒᵖ) (x y : A.obj U), π.app U x = π.app U y →
      φ.app U x = φ.app U y) :
    ∃ ψ : Q ⟶ T, ∀ (U : Cᵒᵖ) (x : A.obj U), ψ.app U (π.app U x) = φ.app U x := by
  have key (U : Cᵒᵖ) (q : Q.obj U) : ∃ t : T.obj U, ∀ (V : C) (f : V ⟶ U.unop) (x : A.obj (op V)),
      π.app _ x = Q.map f.op q → T.map f.op t = φ.app _ x := by
    let S := Presheaf.imageSieve π (U := U.unop) q
    have hS : S ∈ J U.unop := Presheaf.imageSieve_mem J π q
    let ξ : Presieve.FamilyOfElements T S.arrows := fun V f hf => φ.app _ hf.choose
    have hξ : ξ.Compatible := by
      intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e
      change T.map g₁.op (φ.app _ h₁.choose) = T.map g₂.op (φ.app _ h₂.choose)
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      apply h
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h₁.choose_spec, h₂.choose_spec,
        ← map_op_comp, ← map_op_comp, e]
    obtain ⟨t, ht, -⟩ := hT S hS ξ hξ
    refine ⟨t, fun V f x hx => ?_⟩
    have hf : S f := ⟨x, hx⟩
    exact (ht f hf).trans (h _ _ _ (hf.choose_spec.trans hx.symm))
  choose ψ hψ using key
  refine ⟨{ app := fun U => ↾(ψ U), naturality := fun U V f => ?_ }, fun U x => ?_⟩
  · ext q
    change ψ V (Q.map f q) = T.map f (ψ U q)
    refine eq_of_forall_map_eq hT (Presheaf.imageSieve_mem J π (Q.map f q)) ?_
    rintro W g ⟨x, hx⟩
    have hx : π.app _ x = Q.map g.op (Q.map f q) := hx
    rw [hψ V _ W g x hx]
    have h₁ := hψ U q W (g ≫ f.unop) x (by rw [hx, map_op_comp]; rfl)
    rw [← h₁, map_op_comp]
    rfl
  · change ψ U (π.app U x) = φ.app U x
    have h₁ := hψ U (π.app U x) U.unop (𝟙 _) x (by rw [op_id, Q.map_id]; rfl)
    rw [op_id, T.map_id] at h₁
    exact h₁

/-- Two morphisms to a sheaf which coincide after a locally surjective morphism are equal. -/
theorem desc_unique (π : A ⟶ Q) [Presheaf.IsLocallySurjective J π] (hT : Presieve.IsSheaf J T)
    (ψ ψ' : Q ⟶ T) (h : ∀ (U : Cᵒᵖ) (x : A.obj U), ψ.app U (π.app U x) = ψ'.app U (π.app U x)) :
    ψ = ψ' := by
  ext U q
  refine eq_of_forall_map_eq hT (Presheaf.imageSieve_mem J π q) ?_
  rintro W g ⟨x, hx⟩
  have hx : π.app _ x = Q.map g.op q := hx
  have h₁ := h _ x
  rw [hx, NatTrans.naturality_apply, NatTrans.naturality_apply] at h₁
  exact h₁

/-- The product of two morphisms of presheaves of sets. -/
def prodHom {A' B' : Cᵒᵖ ⥤ Type w} (α : A ⟶ A') (β : B ⟶ B') :
    FunctorToTypes.prod A B ⟶ FunctorToTypes.prod A' B' where
  app U := ↾fun x => (α.app U x.1, β.app U x.2)
  naturality U V f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg₂ Prod.mk (NatTrans.naturality_apply α f x.1)
      (NatTrans.naturality_apply β f x.2)

theorem isLocallySurjective_prodHom {A' B' : Cᵒᵖ ⥤ Type w} (α : A ⟶ A') (β : B ⟶ B')
    [Presheaf.IsLocallySurjective J α] [Presheaf.IsLocallySurjective J β] :
    Presheaf.IsLocallySurjective J (prodHom α β) where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (J.intersection_covering
      (Presheaf.imageSieve_mem J α (U := op U) s.1) (Presheaf.imageSieve_mem J β (U := op U) s.2))
    rintro V f ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- A natural family of maps `A(U) × B(U) ⟶ T(U)` with values in a sheaf, which is constant on the
fibres of the locally surjective morphisms `A ⟶ P` and `B ⟶ Q`, factors through `P × Q`. -/
theorem exists_desc₂ {P : Cᵒᵖ ⥤ Type w} (α : A ⟶ P) (β : B ⟶ Q)
    [Presheaf.IsLocallySurjective J α] [Presheaf.IsLocallySurjective J β]
    (hT : Presieve.IsSheaf J T) (φ : ∀ U : Cᵒᵖ, A.obj U → B.obj U → T.obj U)
    (hφ : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (x : A.obj U) (y : B.obj U),
      φ V (A.map f x) (B.map f y) = T.map f (φ U x y))
    (h : ∀ (U : Cᵒᵖ) (x x' : A.obj U) (y y' : B.obj U), α.app U x = α.app U x' →
      β.app U y = β.app U y' → φ U x y = φ U x' y') :
    ∃ ψ : ∀ U : Cᵒᵖ, P.obj U → Q.obj U → T.obj U,
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.obj U) (q : Q.obj U),
        T.map f (ψ U p q) = ψ V (P.map f p) (Q.map f q)) ∧
      ∀ (U : Cᵒᵖ) (x : A.obj U) (y : B.obj U), ψ U (α.app U x) (β.app U y) = φ U x y := by
  have := isLocallySurjective_prodHom (J := J) α β
  let μ : FunctorToTypes.prod A B ⟶ T :=
    { app := fun U => ↾fun x : A.obj U × B.obj U => φ U x.1 x.2
      naturality := fun U V f => ConcreteCategory.hom_ext _ _ fun x => hφ f x.1 x.2 }
  obtain ⟨ρ, hρ⟩ := exists_desc (prodHom α β) hT μ fun U x y e =>
    h U _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact ⟨fun U p q => ρ.app U ((p, q) : P.obj U × Q.obj U),
    fun {U V} f p q => (NatTrans.naturality_apply ρ f ((p, q) : P.obj U × Q.obj U)).symm,
    fun U x y => hρ U ((x, y) : A.obj U × B.obj U)⟩

end Sheaf

variable {G : Cᵒᵖ ⥤ GrpCat.{w}}

variable (J G) in
/-- A subsheaf of groups `H ⊆ G`: subgroups `H(U) ⊆ G(U)`, stable under restriction, such that a
section of `G` which is locally in `H` is in `H`. -/
structure SubgroupSheaf where
  /-- The subgroup `H(U)`. -/
  obj : ∀ U : Cᵒᵖ, Subgroup (G.obj U)
  map_mem : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (x : G.obj U), x ∈ obj U → (G.map f).hom x ∈ obj V
  mem_of_local : ∀ {U : C} (S : Sieve U), S ∈ J U → ∀ x : G.obj (op U),
    (∀ ⦃V : C⦄ (f : V ⟶ U), S f → (G.map f.op).hom x ∈ obj (op V)) → x ∈ obj (op U)

/-- The morphism `π : G ⟶ Q` makes the sheaf of sets `Q` the quotient of the group `G` by the
relation of right translations by `H`: it is an epimorphism of sheaves, and `π(x) = π(y)` if and
only if `y = xh` for a section `h` of `H`. -/
structure IsQuotientSheaf (H : SubgroupSheaf J G) {Q : Cᵒᵖ ⥤ Type w}
    (π : G ⋙ forget GrpCat ⟶ Q) : Prop where
  isSheaf : Presieve.IsSheaf J Q
  isLocallySurjective : Presheaf.IsLocallySurjective J π
  eq_iff : ∀ (U : Cᵒᵖ) (x y : G.obj U), π.app U x = π.app U y ↔ x⁻¹ * y ∈ H.obj U

/-- The presheaf `U ↦ G(U)/H(U)`. -/
def quotientPresheaf (H : SubgroupSheaf J G) : Cᵒᵖ ⥤ Type w where
  obj U := G.obj U ⧸ H.obj U
  map {U V} f := ↾(Quotient.map' (G.map f).hom fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← MonoidHom.map_inv, ← MonoidHom.map_mul]
    exact H.map_mem f _ h)
  map_id U := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change ((G.map (𝟙 U)).hom x : G.obj U ⧸ H.obj U) = x
    rw [G.map_id]
    rfl
  map_comp {U V W} f g := by
    ext x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    change ((G.map (f ≫ g)).hom x : G.obj W ⧸ H.obj W) = ((G.map g).hom ((G.map f).hom x))
    rw [G.map_comp]
    rfl

/-- The projection of `G` onto the presheaf `U ↦ G(U)/H(U)`. -/
def quotientPresheafπ (H : SubgroupSheaf J G) : G ⋙ forget GrpCat ⟶ quotientPresheaf H where
  app U := ↾fun x : G.obj U => (x : G.obj U ⧸ H.obj U)
  naturality _ _ _ := rfl

/-- The quotient sheaf `G/H` exists: it is the sheaf associated with `U ↦ G(U)/H(U)`. -/
theorem exists_isQuotientSheaf [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    (H : SubgroupSheaf J G) :
    ∃ (Q : Cᵒᵖ ⥤ Type w) (π : G ⋙ forget GrpCat ⟶ Q), IsQuotientSheaf H π := by
  refine ⟨sheafify J (quotientPresheaf H), quotientPresheafπ H ≫ toSheafify J _,
    (isSheaf_iff_isSheaf_of_type _ _).1 ((presheafToSheaf J _).obj _).property, ?_, fun U x y => ?_⟩
  · have : Presheaf.IsLocallySurjective J (quotientPresheafπ H) :=
      Presheaf.isLocallySurjective_of_surjective _ _ fun U q => by
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (α := G.obj U) (s := H.obj U) q
        exact ⟨x, hx⟩
    exact Presheaf.isLocallySurjective_comp J _ _
  · constructor
    · intro h
      have h₁ := Presheaf.equalizerSieve_mem J (toSheafify J (quotientPresheaf H))
        ((quotientPresheafπ H).app U x) ((quotientPresheafπ H).app U y) h
      refine H.mem_of_local _ h₁ _ fun V f hf => ?_
      have hf : ((G.map f.op).hom x : G.obj (op V) ⧸ H.obj (op V)) = (G.map f.op).hom y := hf
      rw [QuotientGroup.eq] at hf
      rwa [MonoidHom.map_mul, MonoidHom.map_inv]
    · intro h
      have h₁ : (quotientPresheafπ H).app U x = (quotientPresheafπ H).app U y :=
        QuotientGroup.eq.2 h
      exact congrArg ((toSheafify J (quotientPresheaf H)).app U) h₁

namespace IsQuotientSheaf

variable {H : SubgroupSheaf J G} {Q : Cᵒᵖ ⥤ Type w} {π : G ⋙ forget GrpCat ⟶ Q}

theorem map_app (_ : IsQuotientSheaf H π) {U V : Cᵒᵖ} (f : U ⟶ V) (x : G.obj U) :
    Q.map f (π.app U x) = π.app V ((G.map f).hom x) :=
  (NatTrans.naturality_apply π f x).symm

/-- Every section of `G/H` comes from `G` on the members of a covering sieve. -/
theorem exists_cover (h : IsQuotientSheaf H π) {U : Cᵒᵖ} (q : Q.obj U) :
    ∃ S ∈ J U.unop, ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f →
      ∃ x : G.obj (op V), Q.map f.op q = π.app (op V) x := by
  have := h.isLocallySurjective
  exact ⟨_, Presheaf.imageSieve_mem J π q, fun V f ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩

/-- The universal property of the quotient sheaf: the morphisms from `G/H` to a sheaf of sets are
the morphisms from `G` which are invariant under the right translations by `H`. -/
theorem exists_unique_desc (h : IsQuotientSheaf H π) {T : Cᵒᵖ ⥤ Type w}
    (hT : Presieve.IsSheaf J T) (φ : G ⋙ forget GrpCat ⟶ T)
    (hφ : ∀ (U : Cᵒᵖ) (x c : G.obj U), c ∈ H.obj U → φ.app U (x * c : G.obj U) = φ.app U x) :
    ∃! ψ : Q ⟶ T, π ≫ ψ = φ := by
  have := h.isLocallySurjective
  obtain ⟨ψ, hψ⟩ := exists_desc π hT φ fun U x y e => by
    have h₁ := hφ U x _ ((h.eq_iff U x y).1 e)
    rw [mul_inv_cancel_left] at h₁
    exact h₁.symm
  have hψ' : π ≫ ψ = φ := by
    ext U x
    exact hψ U x
  refine ⟨ψ, hψ', fun ψ' h' => desc_unique π hT _ _ fun U x => ?_⟩
  rw [← hψ'] at h'
  exact congrArg (fun α : G ⋙ forget GrpCat ⟶ T => α.app U x) h'

/-- The left translations of `G` on `G/H`, as a natural family of maps. -/
theorem exists_smul (h : IsQuotientSheaf H π) :
    ∃ ρ : ∀ U : Cᵒᵖ, G.obj U → Q.obj U → Q.obj U,
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (q : Q.obj U),
        Q.map f (ρ U g q) = ρ V ((G.map f).hom g) (Q.map f q)) ∧
      ∀ (U : Cᵒᵖ) (g x : G.obj U), ρ U g (π.app U x) = π.app U (g * x : G.obj U) := by
  have := h.isLocallySurjective
  exact exists_desc₂ (𝟙 (G ⋙ forget GrpCat)) π h.isSheaf
    (fun U (g x : G.obj U) => π.app U (g * x : G.obj U))
    (fun {U V} f (x y : G.obj U) => (congrArg (π.app V)
      (MonoidHom.map_mul (G.map f).hom x y).symm).trans (h.map_app f (x * y : G.obj U)).symm)
    (fun U (x x' y y' : G.obj U) e₁ e₂ => by
      have e₁ : x = x' := e₁
      subst e₁
      change π.app U (x * y : G.obj U) = π.app U (x * y' : G.obj U)
      rw [h.eq_iff] at e₂ ⊢
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left])

/-- The group `G` acts on the quotient sheaf `G/H` by left translations: there is one and only one
family of actions of the groups `G(U)` on the sets `(G/H)(U)`, compatible with the restrictions,
such that `g · π(x) = π(gx)`. -/
theorem exists_action (h : IsQuotientSheaf H π) :
    ∃ a : ∀ U : Cᵒᵖ, MulAction (G.obj U) (Q.obj U),
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (q : Q.obj U),
        Q.map f ((a U).smul g q) = (a V).smul ((G.map f).hom g) (Q.map f q)) ∧
      ∀ (U : Cᵒᵖ) (g x : G.obj U), (a U).smul g (π.app U x) = π.app U (g * x : G.obj U) := by
  obtain ⟨ρ, hnat, hρ⟩ := h.exists_smul
  let a (U : Cᵒᵖ) : MulAction (G.obj U) (Q.obj U) :=
    { smul := fun g q => ρ U g q
      one_smul := fun q => by
        change ρ U 1 q = q
        obtain ⟨S, hS, hq⟩ := h.exists_cover q
        refine eq_of_forall_map_eq h.isSheaf hS fun V f hf => ?_
        obtain ⟨x, hx⟩ := hq f hf
        rw [hnat, hx, hρ, MonoidHom.map_one, one_mul]
      mul_smul := fun g g' q => by
        change ρ U (g * g') q = ρ U g (ρ U g' q)
        obtain ⟨S, hS, hq⟩ := h.exists_cover q
        refine eq_of_forall_map_eq h.isSheaf hS fun V f hf => ?_
        obtain ⟨x, hx⟩ := hq f hf
        rw [hnat, hnat, hnat, hx, hρ, hρ, hρ, MonoidHom.map_mul, mul_assoc] }
  exact ⟨a, hnat, hρ⟩

/-- If `H` is normal, the quotient sheaf `G/H` is a sheaf of groups, and `π` a homomorphism. -/
theorem exists_group (h : IsQuotientSheaf H π) (hH : ∀ U, (H.obj U).Normal) :
    ∃ (K : Cᵒᵖ ⥤ GrpCat.{w}) (p : G ⟶ K) (e : K ⋙ forget GrpCat ≅ Q),
      Functor.whiskerRight p (forget GrpCat) ≫ e.hom = π := by
  have := h.isLocallySurjective
  obtain ⟨m, hmn, hm⟩ := exists_desc₂ π π h.isSheaf
    (fun U (g x : G.obj U) => π.app U (g * x : G.obj U))
    (fun {U V} f (x y : G.obj U) => (congrArg (π.app V)
      (MonoidHom.map_mul (G.map f).hom x y).symm).trans (h.map_app f (x * y : G.obj U)).symm)
    (fun U (x x' y y' : G.obj U) e₁ e₂ => by
      change π.app U (x * y : G.obj U) = π.app U (x' * y' : G.obj U)
      rw [h.eq_iff] at e₁ e₂ ⊢
      have h₄ := (hH U).conj_mem _ e₁ y⁻¹
      have h₅ := (H.obj U).mul_mem h₄ e₂
      have h₆ : y⁻¹ * (x⁻¹ * x') * y⁻¹⁻¹ * (y⁻¹ * y') = (x * y)⁻¹ * (x' * y') := by
        simp only [inv_inv, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      rwa [h₆] at h₅)
  have hm' (U : Cᵒᵖ) (x y : G.obj U) :
      m U (π.app U x) (π.app U y) = π.app U (x * y : G.obj U) := hm U x y
  let ν : G ⋙ forget GrpCat ⟶ Q :=
    { app := fun U => ↾fun x : G.obj U => π.app U (x⁻¹ : G.obj U)
      naturality := fun U V f => by
        ext x
        change G.obj U at x
        change π.app V (((G.map f).hom x)⁻¹ : G.obj V) = Q.map f (π.app U (x⁻¹ : G.obj U))
        rw [h.map_app, MonoidHom.map_inv] }
  obtain ⟨i, hi⟩ := exists_desc π h.isSheaf ν (by
    intro U x y e
    change G.obj U at x y
    change π.app U (x⁻¹ : G.obj U) = π.app U (y⁻¹ : G.obj U)
    rw [h.eq_iff] at e ⊢
    have h₄ := (hH U).conj_mem _ ((H.obj U).inv_mem e) x
    rw [inv_inv]
    rw [mul_inv_rev, inv_inv] at h₄
    have h₅ : x * (y⁻¹ * x) * x⁻¹ = x * y⁻¹ := by
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    rwa [h₅] at h₄)
  have hi' (U : Cᵒᵖ) (x : G.obj U) : i.app U (π.app U x) = π.app U (x⁻¹ : G.obj U) := hi U x
  have hin {U V : Cᵒᵖ} (f : U ⟶ V) (q : Q.obj U) : Q.map f (i.app U q) = i.app V (Q.map f q) :=
    (NatTrans.naturality_apply i f q).symm
  let inst (U : Cᵒᵖ) : Group (Q.obj U) :=
    { mul := fun q r => m U q r
      one := π.app U (1 : G.obj U)
      inv := fun q => i.app U q
      mul_assoc := fun q r s => by
        change m U (m U q r) s = m U q (m U r s)
        obtain ⟨S₁, hS₁, h₁⟩ := h.exists_cover q
        obtain ⟨S₂, hS₂, h₂⟩ := h.exists_cover r
        obtain ⟨S₃, hS₃, h₃⟩ := h.exists_cover s
        refine eq_of_forall_map_eq h.isSheaf (J.intersection_covering hS₁
          (J.intersection_covering hS₂ hS₃)) fun V f hf => ?_
        obtain ⟨x, hx⟩ := h₁ f hf.1
        obtain ⟨y, hy⟩ := h₂ f hf.2.1
        obtain ⟨z, hz⟩ := h₃ f hf.2.2
        rw [hmn, hmn, hmn, hmn, hx, hy, hz, hm', hm', hm', hm', mul_assoc]
      one_mul := fun q => by
        change m U (π.app U (1 : G.obj U)) q = q
        obtain ⟨S₁, hS₁, h₁⟩ := h.exists_cover q
        refine eq_of_forall_map_eq h.isSheaf hS₁ fun V f hf => ?_
        obtain ⟨x, hx⟩ := h₁ f hf
        rw [hmn, hx, h.map_app, hm', MonoidHom.map_one, one_mul]
      mul_one := fun q => by
        change m U q (π.app U (1 : G.obj U)) = q
        obtain ⟨S₁, hS₁, h₁⟩ := h.exists_cover q
        refine eq_of_forall_map_eq h.isSheaf hS₁ fun V f hf => ?_
        obtain ⟨x, hx⟩ := h₁ f hf
        rw [hmn, hx, h.map_app, hm', MonoidHom.map_one, mul_one]
      inv_mul_cancel := fun q => by
        change m U (i.app U q) q = π.app U (1 : G.obj U)
        obtain ⟨S₁, hS₁, h₁⟩ := h.exists_cover q
        refine eq_of_forall_map_eq h.isSheaf hS₁ fun V f hf => ?_
        obtain ⟨x, hx⟩ := h₁ f hf
        rw [hmn, hin, hx, h.map_app, hi', hm', MonoidHom.map_one, inv_mul_cancel] }
  let K : Cᵒᵖ ⥤ GrpCat.{w} :=
    { obj := fun U => GrpCat.of (Q.obj U)
      map := fun {U V} f => GrpCat.ofHom (MonoidHom.mk' (Q.map f) fun q r => hmn f q r)
      map_id := fun U => by
        ext q
        change Q.map (𝟙 U) q = q
        rw [Q.map_id]
        rfl
      map_comp := fun f g => by
        ext q
        change Q.map (f ≫ g) q = Q.map g (Q.map f q)
        rw [Q.map_comp]
        rfl }
  let p : G ⟶ K :=
    { app := fun U => GrpCat.ofHom (MonoidHom.mk' (fun x : G.obj U => π.app U x)
        fun x y => (hm' U x y).symm)
      naturality := fun U V f => by
        ext x
        exact (h.map_app f x).symm }
  exact ⟨K, p, NatIso.ofComponents (fun U => Iso.refl _) (fun f => rfl), rfl⟩

end IsQuotientSheaf

/-- 3ULFIl_2Wis-22719 (6:18:39) [prop] Let `H` be a subsheaf of groups of `G`. The quotient sheaf
`G/H` by the relation of right translations exists, and `G` acts on it by left translations; if `H`
is normal, `G/H` is a sheaf of groups and `G ⟶ G/H` a homomorphism. -/
@[buffalo "3ULFIl_2Wis-22719"]
theorem prop_22719 [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    (H : SubgroupSheaf J G) :
    ∃ (Q : Cᵒᵖ ⥤ Type w) (π : G ⋙ forget GrpCat ⟶ Q), IsQuotientSheaf H π ∧
      (∃ a : ∀ U : Cᵒᵖ, MulAction (G.obj U) (Q.obj U),
        (∀ {U V : Cᵒᵖ} (f : U ⟶ V) (g : G.obj U) (q : Q.obj U),
          Q.map f ((a U).smul g q) = (a V).smul ((G.map f).hom g) (Q.map f q)) ∧
        ∀ (U : Cᵒᵖ) (g x : G.obj U), (a U).smul g (π.app U x) = π.app U (g * x : G.obj U)) ∧
      ((∀ U, (H.obj U).Normal) → ∃ (K : Cᵒᵖ ⥤ GrpCat.{w}) (p : G ⟶ K)
        (e : K ⋙ forget GrpCat ≅ Q), Functor.whiskerRight p (forget GrpCat) ≫ e.hom = π) := by
  obtain ⟨Q, π, h⟩ := exists_isQuotientSheaf H
  exact ⟨Q, π, h, h.exists_action, h.exists_group⟩

end Buffalo.AG.Part09
