/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.CoveringMonodromy
import Grothendieck.Attr

/-!
# Buffalo, topos theory: principal coverings and homomorphisms from the fundamental group

Let `X` be path-connected, locally path-connected and semilocally simply connected, and `G` a
discrete group. The isomorphism classes of principal coverings of `X` with group `G`, that is of
torsors under the constant sheaf `G_X` (`Torsor.torsor_iff_galois`), are the homomorphisms from
`π₁(X, x₀)` to `G` modulo conjugation, and `X` is simply connected if and only if these sets are
all trivial.

## Main results

* `holonomy`, `holonomy_iff`, `exists_principal`: the holonomy of a principal covering.
* `h1Equiv`: the classes of principal coverings are `Hom(π₁(X, x₀), G)` modulo conjugation.
* `simplyConnected_iff`: `X` is simply connected if and only if all these sets are trivial.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Topology TauCeti

noncomputable section

universe u

namespace Buffalo.Topos.Monodromy

/-- A principal covering of `X` with group `G`. -/
structure Principal (X : TopCat.{u}) (G : Type u) [Group G] where
  /-- The total space. -/
  E : Type u
  /-- The topology of the total space. -/
  [top : TopologicalSpace E]
  /-- The action of `G`. -/
  [act : MulAction G E]
  /-- The projection. -/
  p : E → X
  isQuotientCoveringMap : IsQuotientCoveringMap p G

attribute [instance] Principal.top Principal.act

namespace Principal

variable {X : TopCat.{u}} {G : Type u} [Group G]

/-- Two principal coverings are isomorphic if there is an equivariant homeomorphism over `X`. -/
def Iso (P Q : Principal X G) : Prop :=
  ∃ h : P.E ≃ₜ Q.E, (∀ (g : G) (e : P.E), h (g • e) = g • h e) ∧ ∀ e, Q.p (h e) = P.p e

lemma cov (P : Principal X G) : IsCoveringMap P.p := P.isQuotientCoveringMap.isCoveringMap

lemma p_smul (P : Principal X G) (g : G) (e : P.E) : P.p (g • e) = P.p e :=
  P.isQuotientCoveringMap.map_smul g

lemma smul_right_cancel (P : Principal X G) {g g' : G} {e : P.E} (h : g • e = g' • e) : g = g' :=
  have := P.isQuotientCoveringMap.isCancelSMul
  IsCancelSMul.right_cancel _ _ _ h

lemma exists_smul (P : Principal X G) {e e' : P.E} (h : P.p e' = P.p e) : ∃ g : G, g • e = e' :=
  P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h

/-- The translate of a point of a fibre. -/
def tr (P : Principal X G) {x : X} (g : G) (e : (P.p ⁻¹' {x} : Set P.E)) :
    (P.p ⁻¹' {x} : Set P.E) := ⟨g • e.val, (P.p_smul g _).trans e.property⟩

/-- Monodromy commutes with the action of `G`. -/
lemma monodromy_tr (P : Principal X G) {x y : X} (γ : Path.Homotopic.Quotient x y) (g : G)
    (e : (P.p ⁻¹' {x} : Set P.E)) :
    P.cov.monodromy γ (P.tr g e) = P.tr g (P.cov.monodromy γ e) := by
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  have key := IsCoveringMap.fiberMap_monodromy P.cov P.cov ⟨(g • ·), continuous_const_smul g⟩
    (funext fun e => P.p_smul g e) γ e
  have h1 : ∀ (z : X) (e : (P.p ⁻¹' {z} : Set P.E)), Function.fiberMap (p := P.p) (q := P.p)
      (⟨(g • ·), continuous_const_smul g⟩ : C(P.E, P.E))
      (funext fun e => P.p_smul g e) z e = P.tr g e := fun z e =>
    Subtype.ext (Function.fiberMap_apply_coe _ _ _ _)
  rw [h1, h1] at key
  exact key.symm

variable {x₀ : X}

/-- The homomorphism `ρ : π₁(X, x₀) → G` is the holonomy of the principal covering `P` at the point
`e` over `x₀` if the loop `γ` sends `e` to `ρ(γ)⁻¹ e`. -/
def IsHolonomy (P : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E))
    (ρ : FundamentalGroup X x₀ →* G) : Prop :=
  ∀ γ : FundamentalGroup X x₀, P.cov.monodromy γ.toPath e = P.tr (ρ γ)⁻¹ e

lemma exists_translate (P : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E))
    (γ : FundamentalGroup X x₀) : ∃ g : G, P.cov.monodromy γ.toPath e = P.tr g e := by
  obtain ⟨g, hg⟩ := P.exists_smul
    ((P.cov.monodromy γ.toPath e).property.trans (e.property : P.p e.val = x₀).symm)
  exact ⟨g, Subtype.ext hg.symm⟩

lemma mul_smul_monodromy (P : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E))
    (γ δ : FundamentalGroup X x₀) : P.cov.monodromy (γ * δ).toPath e =
      P.cov.monodromy γ.toPath (P.cov.monodromy δ.toPath e) :=
  letI := P.cov.fundamentalGroupMulAction x₀
  mul_smul γ δ e

/-- The holonomy of a principal covering at a point over `x₀`. -/
def holonomy (P : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E)) : FundamentalGroup X x₀ →* G :=
  MonoidHom.mk' (fun γ => (P.exists_translate e γ).choose⁻¹) fun γ δ => by
    have h1 := (P.exists_translate e γ).choose_spec
    have h2 := (P.exists_translate e δ).choose_spec
    have h3 := (P.exists_translate e (γ * δ)).choose_spec
    have h5 := h3.symm.trans ((P.mul_smul_monodromy e γ δ).trans
      ((congrArg (P.cov.monodromy γ.toPath) h2).trans ((P.monodromy_tr _ _ _).trans
        (congrArg (P.tr _) h1))))
    have h4 := P.smul_right_cancel
      ((congrArg Subtype.val h5).trans (mul_smul _ _ e.val).symm)
    exact (congrArg (·⁻¹) h4).trans (mul_inv_rev _ _)

lemma isHolonomy (P : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E)) :
    P.IsHolonomy e (P.holonomy e) := fun γ => by
  change _ = P.tr (P.exists_translate e γ).choose⁻¹⁻¹ e
  exact (P.exists_translate e γ).choose_spec.trans
    (congrArg (fun g => P.tr g e) (inv_inv _).symm)

lemma IsHolonomy.unique {P : Principal X G} {e : (P.p ⁻¹' {x₀} : Set P.E)}
    {ρ ρ' : FundamentalGroup X x₀ →* G} (h : P.IsHolonomy e ρ) (h' : P.IsHolonomy e ρ') :
    ρ = ρ' :=
  MonoidHom.ext fun γ => inv_injective
    (P.smul_right_cancel (congrArg Subtype.val ((h γ).symm.trans (h' γ))))

/-- Change of the point over `x₀`: the holonomy is conjugated. -/
lemma IsHolonomy.translate {P : Principal X G} {e : (P.p ⁻¹' {x₀} : Set P.E)}
    {ρ : FundamentalGroup X x₀ →* G} (h : P.IsHolonomy e ρ) (g : G) :
    P.IsHolonomy (P.tr g e) ((MulAut.conj g).toMonoidHom.comp ρ) := fun γ => by
  rw [monodromy_tr, h γ]
  refine Subtype.ext ?_
  change g • (ρ γ)⁻¹ • e.val = (g * ρ γ * g⁻¹)⁻¹ • g • e.val
  rw [smul_smul, smul_smul]
  congr 1
  group

/-! ### Isomorphisms -/

/-- A principal covering, as a covering. -/
def toCov (P : Principal X G) : CoveringSpace X :=
  CoveringSpace.mk (E := TopCat.of P.E) (TopCat.ofHom ⟨P.p, P.cov.continuous⟩) P.cov

/-- The action of an element of `G`, as an endomorphism of the covering. -/
def deck (P : Principal X G) (g : G) : P.toCov ⟶ P.toCov :=
  have := P.isQuotientCoveringMap.toContinuousConstSMul
  ObjectProperty.homMk (Over.homMk (U := P.toCov.obj) (V := P.toCov.obj)
    (TopCat.ofHom ⟨fun e : P.E => g • e, continuous_const_smul g⟩)
    (by ext e; exact P.p_smul g e))

lemma fibreFunctor_map_val {p q : CoveringSpace X} (f : p ⟶ q) (e : ((fibreFunctor x₀).obj p).V) :
    (((fibreFunctor x₀).map f).hom e : (q.proj ⁻¹' {x₀} : Set _)).val =
      f.hom.left.hom (e : (p.proj ⁻¹' {x₀} : Set _)).val := by
  have h := IsCoveringMap.monodromyNatTrans_app p.isCoveringMap_proj q.isCoveringMap_proj
    f.hom.left.hom (CoveringSpace.proj_hom_comp_hom_left_hom f) x₀
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom h e)).trans
    (Function.fiberMap_apply_coe _ _ _ _)

/-- The bijection between the fibres of two principal coverings which sends `g e` to `g f`. -/
def fibreEquiv (P Q : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E))
    (f : (Q.p ⁻¹' {x₀} : Set Q.E)) : (P.p ⁻¹' {x₀} : Set P.E) ≃ (Q.p ⁻¹' {x₀} : Set Q.E) :=
  (P.isQuotientCoveringMap.fiberEquivGroup e).trans
    (Q.isQuotientCoveringMap.fiberEquivGroup f).symm

lemma fibreEquiv_tr (P Q : Principal X G) (e : (P.p ⁻¹' {x₀} : Set P.E))
    (f : (Q.p ⁻¹' {x₀} : Set Q.E)) (g : G) : P.fibreEquiv Q e f (P.tr g e) = Q.tr g f := by
  have h1 : P.isQuotientCoveringMap.fiberEquivGroup e (P.tr g e) = g :=
    (Equiv.eq_symm_apply _).mp rfl
  exact (congrArg (Q.isQuotientCoveringMap.fiberEquivGroup f).symm h1).trans rfl

lemma exists_tr (P : Principal X G) (e e' : (P.p ⁻¹' {x₀} : Set P.E)) :
    ∃ g : G, P.tr g e = e' := by
  obtain ⟨g, hg⟩ := P.exists_smul (e'.property.trans (e.property : P.p e.val = x₀).symm)
  exact ⟨g, Subtype.ext hg⟩

lemma tr_tr (P : Principal X G) (g g' : G) (e : (P.p ⁻¹' {x₀} : Set P.E)) :
    P.tr g (P.tr g' e) = P.tr (g * g') e := Subtype.ext (mul_smul _ _ _).symm

lemma Iso.refl (P : Principal X G) : P.Iso P :=
  ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl⟩

lemma Iso.symm {P Q : Principal X G} : P.Iso Q → Q.Iso P := fun ⟨h, h₁, h₂⟩ =>
  ⟨h.symm, fun g e => h.injective (by rw [h₁, h.apply_symm_apply, h.apply_symm_apply]),
    fun e => by rw [← h₂, h.apply_symm_apply]⟩

lemma Iso.trans {P Q R : Principal X G} : P.Iso Q → Q.Iso R → P.Iso R :=
  fun ⟨h, h₁, h₂⟩ ⟨k, k₁, k₂⟩ => ⟨h.trans k, fun g e => by simp [h₁, k₁], fun e => by simp [h₂, k₂]⟩

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

/-- Two principal coverings with the same holonomy are isomorphic. -/
lemma iso_of_holonomy {P Q : Principal X G} {e : (P.p ⁻¹' {x₀} : Set P.E)}
    {f : (Q.p ⁻¹' {x₀} : Set Q.E)} {ρ : FundamentalGroup X x₀ →* G} (hP : P.IsHolonomy e ρ)
    (hQ : Q.IsHolonomy f ρ) : P.Iso Q := by
  let k := P.fibreEquiv Q e f
  have hk : ∀ (g : G) (a : (P.p ⁻¹' {x₀} : Set P.E)), k (P.tr g a) = Q.tr g (k a) := by
    intro g a
    obtain ⟨g', rfl⟩ := P.exists_tr e a
    rw [tr_tr]
    exact (P.fibreEquiv_tr Q e f _).trans ((Q.tr_tr _ _ _).symm.trans
      (congrArg (Q.tr g) (P.fibreEquiv_tr Q e f g').symm))
  have hγ : ∀ (γ : FundamentalGroup X x₀) (a : (P.p ⁻¹' {x₀} : Set P.E)),
      k (P.cov.monodromy γ.toPath a) = Q.cov.monodromy γ.toPath (k a) := by
    intro γ a
    obtain ⟨g, rfl⟩ := P.exists_tr e a
    rw [monodromy_tr, hP γ, hk, hk, hk, monodromy_tr]
    have h1 : k e = f := by
      have := P.fibreEquiv_tr Q e f 1
      rwa [show P.tr 1 e = e from Subtype.ext (one_smul _ _),
        show Q.tr 1 f = f from Subtype.ext (one_smul _ _)] at this
    rw [h1, hQ γ]
  let i : (fibreFunctor x₀).obj P.toCov ≅ (fibreFunctor x₀).obj Q.toCov :=
    Action.mkIso (M := (fibreFunctor x₀).obj P.toCov) (N := (fibreFunctor x₀).obj Q.toCov)
      k.toIso fun γ => by
        ext a
        exact hγ γ a
  let j : P.toCov ≅ Q.toCov := (fibreFunctor x₀).preimageIso i
  have hj : ∀ a : (P.p ⁻¹' {x₀} : Set P.E), j.hom.hom.left.hom a.val = (k a).val := fun a => by
    rw [← fibreFunctor_map_val j.hom a]
    exact congrArg (fun m : (fibreFunctor x₀).obj P.toCov ⟶ (fibreFunctor x₀).obj Q.toCov =>
      (m.hom a : (Q.p ⁻¹' {x₀} : Set Q.E)).val) ((fibreFunctor x₀).map_preimage i.hom)
  refine ⟨TopCat.homeoOfIso ((CoveringSpace.totalSpace X).mapIso j), fun g a => ?_, fun a =>
    ConcreteCategory.congr_hom (CoveringSpace.w j.hom) a⟩
  have h2 : P.deck g ≫ j.hom = j.hom ≫ Q.deck g := by
    apply (fibreFunctor x₀).map_injective
    ext b
    refine Subtype.ext ?_
    refine (fibreFunctor_map_val _ _).trans (Eq.trans ?_ (fibreFunctor_map_val _ _).symm)
    exact (hj (P.tr g b)).trans ((congrArg Subtype.val (hk g b)).trans
      (congrArg (fun z : Q.E => g • z) (hj b).symm))
  exact congrArg (fun m : P.toCov ⟶ Q.toCov => m.hom.left.hom a) h2

/-- The holonomies of two principal coverings are conjugate if and only if the coverings are
isomorphic. -/
theorem iso_iff {P Q : Principal X G} {e : (P.p ⁻¹' {x₀} : Set P.E)}
    {f : (Q.p ⁻¹' {x₀} : Set Q.E)} {ρ ρ' : FundamentalGroup X x₀ →* G} (hP : P.IsHolonomy e ρ)
    (hQ : Q.IsHolonomy f ρ') :
    P.Iso Q ↔ ∃ g : G, ρ' = (MulAut.conj g).toMonoidHom.comp ρ := by
  constructor
  · rintro ⟨h, h₁, h₂⟩
    let e' : (Q.p ⁻¹' {x₀} : Set Q.E) := ⟨h e.val, (h₂ _).trans e.property⟩
    have he' : Q.IsHolonomy e' ρ := fun γ => by
      have key := IsCoveringMap.fiberMap_monodromy P.cov Q.cov ⟨h, h.continuous⟩
        (funext h₂) γ.toPath e
      have h3 : ∀ a : (P.p ⁻¹' {x₀} : Set P.E), (Function.fiberMap (p := P.p) (q := Q.p)
          (⟨h, h.continuous⟩ : C(P.E, Q.E)) (funext h₂) x₀ a).val = h a.val := fun a =>
        Function.fiberMap_apply_coe _ _ _ _
      have h4 : Function.fiberMap (p := P.p) (q := Q.p)
          (⟨h, h.continuous⟩ : C(P.E, Q.E)) (funext h₂) x₀ e = e' := Subtype.ext (h3 e)
      rw [h4, hP γ] at key
      rw [← key]
      exact Subtype.ext ((h3 _).trans (h₁ _ _))
    obtain ⟨g, rfl⟩ := Q.exists_tr e' f
    exact ⟨g, hQ.unique (he'.translate g)⟩
  · rintro ⟨g, rfl⟩
    have h1 := hQ.translate g⁻¹
    have h2 : (MulAut.conj g⁻¹).toMonoidHom.comp ((MulAut.conj g).toMonoidHom.comp ρ) = ρ := by
      ext γ; simp [mul_assoc]
    rw [h2] at h1
    exact iso_of_holonomy hP h1

end Principal

/-! ### The principal covering defined by a homomorphism -/

section Existence

variable {X : TopCat.{u}} {G : Type u} [Group G] {x₀ : X}

/-- The set `G` where `γ ∈ π₁(X, x₀)` acts by `a ↦ a ρ(γ)⁻¹`. -/
def rightSet (ρ : FundamentalGroup X x₀ →* G) : Action (Type u) (FundamentalGroup X x₀) where
  V := G
  ρ :=
    { toFun γ := .of (↾fun a : G => a * (ρ γ)⁻¹)
      map_one' := by ext a; simp
      map_mul' γ δ := by ext a; simp [mul_assoc] }

lemma smul_rightSet (ρ : FundamentalGroup X x₀ →* G) (γ : FundamentalGroup X x₀)
    (a : (rightSet ρ).V) : γ • a = (show G from a) * (ρ γ)⁻¹ := rfl

/-- Left multiplication by `g` on `G`. -/
def leftMul (ρ : FundamentalGroup X x₀ →* G) (g : G) (a : (rightSet ρ).V) : (rightSet ρ).V :=
  g * (show G from a)

lemma eq_one_of_leftMul (ρ : FundamentalGroup X x₀ →* G) (g : G) (a : (rightSet ρ).V)
    (h : leftMul ρ g a = a) : g = 1 :=
  have key : ∀ b : G, g * b = b → g = 1 := fun _ hb => mul_eq_right.1 hb
  key a h

lemma leftMul_smul (ρ : FundamentalGroup X x₀ →* G) (g : G) (γ : FundamentalGroup X x₀)
    (a : (rightSet ρ).V) : leftMul ρ g (γ • a) = γ • leftMul ρ g a :=
  (mul_assoc g (show G from a) _).symm

/-- The action of `G` on `P ×^{π₁} G`. -/
instance assocAction (ρ : FundamentalGroup X x₀ →* G) : MulAction G (AssocTot x₀ (rightSet ρ)) where
  smul g := BalancedProduct.mapRight (leftMul ρ g) (leftMul_smul ρ g)
  one_smul z := Quotient.inductionOn z fun ⟨e, a⟩ =>
    (BalancedProduct.mapRight_mk _ _ e a).trans
      (congrArg (fun b : (rightSet ρ).V => BalancedProduct.mk (FundamentalGroup X x₀) e b)
        (one_mul (show G from a)))
  mul_smul g g' z := Quotient.inductionOn z fun ⟨e, a⟩ =>
    ((BalancedProduct.mapRight_mk _ _ e a).trans
      (congrArg (fun b : (rightSet ρ).V => BalancedProduct.mk (FundamentalGroup X x₀) e b)
        (mul_assoc g g' (show G from a)))).trans
      ((congrArg (BalancedProduct.mapRight _ (leftMul_smul ρ g))
        (BalancedProduct.mapRight_mk _ (leftMul_smul ρ g') e a)).trans
        (BalancedProduct.mapRight_mk _ _ e _)).symm

lemma smul_mk (ρ : FundamentalGroup X x₀ →* G) (g : G) (e : UniversalCover x₀)
    (a : (rightSet ρ).V) : g • (BalancedProduct.mk (FundamentalGroup X x₀) e a) =
      BalancedProduct.mk (FundamentalGroup X x₀) e (leftMul ρ g a) :=
  BalancedProduct.mapRight_mk _ _ e a

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [SemilocallySimplyConnectedSpace X]

/-- `P ×^{π₁} G → X` is a principal covering with group `G`. -/
lemma isQuotientCoveringMap_assoc (ρ : FundamentalGroup X x₀ →* G) :
    IsQuotientCoveringMap (assocProj x₀ (rightSet ρ)) G := by
  have hc := isCoveringMap_assocProj x₀ (rightSet ρ)
  have hs : Function.Surjective (assocProj x₀ (rightSet ρ)) := fun x => by
    obtain ⟨e, he⟩ := UniversalCover.proj_surjective (x₀ := x₀) x
    exact ⟨BalancedProduct.mk _ e (show (rightSet ρ).V from (1 : G)),
      (BalancedProduct.proj_mk _ _ _ _).trans he⟩
  have hp : ∀ (g : G) z, assocProj x₀ (rightSet ρ) (g • z) = assocProj x₀ (rightSet ρ) z :=
    fun g z => BalancedProduct.proj_mapRight _ _ (leftMul_smul ρ g) z
  have hfree : ∀ (g : G) (z : AssocTot x₀ (rightSet ρ)), g • z = z → g = 1 := by
    intro g z
    refine Quotient.inductionOn z fun ⟨e, a⟩ hz => ?_
    obtain ⟨γ, h1, h2⟩ := BalancedProduct.mk_eq_mk_iff.1 ((smul_mk ρ g e a).symm.trans hz)
    obtain rfl : γ = 1 := IsCancelSMul.eq_one_of_smul h1
    rw [one_smul] at h2
    exact eq_one_of_leftMul ρ g a h2.symm
  refine { toIsQuotientMap := hc.isQuotientMap hs
           continuous_const_smul := fun g => by
             let _ := discreteTop x₀ (rightSet ρ)
             have : DiscreteTopology (rightSet ρ).V := ⟨rfl⟩
             exact BalancedProduct.continuous_mapRight _ (leftMul_smul ρ g)
               continuous_of_discreteTopology
           apply_eq_iff_mem_orbit := fun {z z'} => ⟨?_, ?_⟩
           disjoint := fun z => ?_ }
  · refine Quotient.inductionOn₂ z z' fun ⟨e, a⟩ ⟨e', a'⟩ h => ?_
    have h1 : UniversalCover.proj e = UniversalCover.proj e' :=
      (BalancedProduct.proj_mk _ _ e a).symm.trans (h.trans (BalancedProduct.proj_mk _ _ e' a'))
    obtain ⟨γ, rfl⟩ := UniversalCover.proj_eq_iff_mem_orbit.1 h1
    refine ⟨(show G from γ⁻¹ • a) * (show G from a')⁻¹, ?_⟩
    refine (smul_mk ρ _ e' a').trans (Eq.trans ?_ (BalancedProduct.mk_smul_left γ e' a).symm)
    exact congrArg (fun b : (rightSet ρ).V => BalancedProduct.mk (FundamentalGroup X x₀) e' b)
      (inv_mul_cancel_right (show G from γ⁻¹ • a) (show G from a'))
  · rintro ⟨g, rfl⟩
    exact hp g z'
  · obtain ⟨φ, he, hφ⟩ := hc.isLocalHomeomorph z
    refine ⟨φ.source, φ.open_source.mem_nhds he, ?_⟩
    rintro g ⟨_, ⟨a, ha, rfl⟩, hb⟩
    refine hfree g a (φ.injOn hb ha ?_)
    rw [← hφ]
    exact hp g a

/-- The principal covering `P ×^{π₁} G` defined by a homomorphism `ρ : π₁(X, x₀) → G`. -/
def ofHom (ρ : FundamentalGroup X x₀ →* G) : Principal X G where
  E := AssocTot x₀ (rightSet ρ)
  p := assocProj x₀ (rightSet ρ)
  isQuotientCoveringMap := isQuotientCoveringMap_assoc ρ

/-- The base point of `P ×^{π₁} G`. -/
def ofHomPt (ρ : FundamentalGroup X x₀ →* G) : ((ofHom ρ).p ⁻¹' {x₀} : Set (ofHom ρ).E) :=
  assocFibre x₀ (rightSet ρ) (show G from 1)

/-- The holonomy of `P ×^{π₁} G` is `ρ`. -/
lemma ofHom_isHolonomy (ρ : FundamentalGroup X x₀ →* G) :
    (ofHom ρ).IsHolonomy (ofHomPt ρ) ρ := fun γ => by
  refine (monodromy_assocFibre x₀ (rightSet ρ) γ (show G from 1)).trans (Subtype.ext ?_)
  refine (assocFibre_coe x₀ (rightSet ρ) _).trans ?_
  refine Eq.trans ?_ (congrArg ((ρ γ)⁻¹ • ·) (assocFibre_coe x₀ (rightSet ρ)
    (show G from 1))).symm
  refine Eq.trans ?_ (smul_mk ρ _ _ _).symm
  exact congrArg (fun b : (rightSet ρ).V => BalancedProduct.mk (FundamentalGroup X x₀)
    (UniversalCover.basepointLift x₀ : UniversalCover x₀) b)
    ((one_mul (ρ γ)⁻¹).trans (mul_one (ρ γ)⁻¹).symm)

end Existence

/-! ### The set of classes -/

section Classes

variable (X : TopCat.{u}) (G : Type u) [Group G]

/-- The isomorphism classes of principal coverings of `X` with group `G`. -/
def principalSetoid : Setoid (Principal X G) where
  r := Principal.Iso
  iseqv := ⟨Principal.Iso.refl, Principal.Iso.symm, Principal.Iso.trans⟩

/-- The set `H¹(X, G)` of the isomorphism classes of `G_X`-torsors, that is of principal coverings
of `X` with group `G`. -/
def H1 : Type (u + 1) := Quotient (principalSetoid X G)

variable {X} in
/-- The homomorphisms `π₁(X, x₀) → G` modulo conjugation by the elements of `G`. -/
def conjSetoid (x₀ : X) : Setoid (FundamentalGroup X x₀ →* G) where
  r ρ ρ' := ∃ g : G, ρ' = (MulAut.conj g).toMonoidHom.comp ρ
  iseqv := by
    refine ⟨fun ρ => ⟨1, by ext; simp⟩, ?_, ?_⟩
    · rintro ρ _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by ext; simp [mul_assoc]⟩
    · rintro ρ _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
      exact ⟨g' * g, by ext; simp [mul_assoc]⟩

variable {X} [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [SemilocallySimplyConnectedSpace X]

/-- URU5jgTvjhU-27040 (7:30:40) [prop] For `X` path-connected, locally path-connected and
semilocally simply connected, `H¹(X, G)`, the set of classes of `G_X`-torsors, is identified with
`Hom(π₁(X, x₀), G)` modulo conjugation. -/
@[buffalo "URU5jgTvjhU-27040"]
def h1Equiv (x₀ : X) : Quotient (conjSetoid G x₀) ≃ H1 X G :=
  Equiv.ofBijective
    (Quotient.map' (s₁ := conjSetoid G x₀) (s₂ := principalSetoid X G) ofHom fun ρ ρ' h =>
      (Principal.iso_iff (ofHom_isHolonomy ρ) (ofHom_isHolonomy ρ')).2 h) <| by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun ρ ρ' h => Quotient.sound ?_
      exact (Principal.iso_iff (ofHom_isHolonomy ρ) (ofHom_isHolonomy ρ')).1 (Quotient.exact h)
    · intro c
      refine Quotient.inductionOn c fun P => ?_
      obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective x₀
      exact ⟨Quotient.mk _ (P.holonomy ⟨e, he⟩), Quotient.sound
        (Principal.iso_of_holonomy (ofHom_isHolonomy _) (P.isHolonomy ⟨e, he⟩))⟩

omit G [Group G] in
/-- URU5jgTvjhU-27040 (7:30:40) [prop] The space `X`, path-connected, locally path-connected and
semilocally simply connected, is simply connected if and only if all the sets `H¹(X, G)` are
trivial. -/
@[buffalo "URU5jgTvjhU-27040"]
theorem simplyConnected_iff :
    SimplyConnectedSpace X ↔ ∀ (G : Type u) [Group G], Subsingleton (H1 X G) := by
  constructor
  · intro _ G _
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    refine (h1Equiv G x₀).subsingleton_congr.1 ⟨fun a b => Quotient.inductionOn₂ a b fun ρ ρ' => ?_⟩
    refine congrArg _ (MonoidHom.ext fun γ => ?_)
    rw [Subsingleton.elim γ 1, map_one, map_one]
  · intro h
    refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x₀ δ => ?_⟩
    have h1 := (h1Equiv (FundamentalGroup X x₀) x₀).subsingleton_congr.2 (h _)
    obtain ⟨g, hg⟩ := Quotient.exact (Subsingleton.elim
      (Quotient.mk (conjSetoid (FundamentalGroup X x₀) x₀) 1)
      (Quotient.mk (conjSetoid (FundamentalGroup X x₀) x₀) (MonoidHom.id _)))
    have h2 : ∀ γ : FundamentalGroup X x₀, γ = 1 := fun γ => by
      simpa using DFunLike.congr_fun hg γ
    exact Path.Homotopic.Quotient.exact
      (congrArg FundamentalGroup.toPath (h2 (.fromPath (Path.Homotopic.Quotient.mk δ))))

end Classes

end Buffalo.Topos.Monodromy
