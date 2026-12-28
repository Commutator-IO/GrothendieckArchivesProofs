/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05l
public import Mathlib.LinearAlgebra.TensorProduct.Prod
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: flag bundles over an arbitrary base

For a quasi-coherent module `𝓜` on a scheme `S`, the functor of the flags `𝓜_T → L₀ → L₁ → ⋯` of
locally free quotients of given ranks is representable by a closed subscheme of the product of the
Grassmannian bundles. (`AGPart05j` treats the case of an affine base.)

## Implementation notes

`Ker (𝓜_T → L) ⊂ Ker (𝓜_T → L')` if and only if the quotient `L × L'` of `𝓜_T × 𝓜_T` is invariant
under `(a, b) ↦ (a, a + b)`: the flag bundle is an equalizer.

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  10:19:44 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable {S : Scheme.{u}}

/-! ### Products of modules -/

/-- The product of two quasi-coherent modules. -/
abbrev QCoh.prod (𝓜 𝓝 : QCoh S) : QCoh S where
  obj A _ a := 𝓜.obj A a × 𝓝.obj A a
  addCommGroup A _ a := Prod.instAddCommGroup
  module A _ a := Prod.instModule
  res f _ _ h :=
    { toFun := fun x => (𝓜.res f h x.1, 𝓝.res f h x.2)
      map_add' := fun x y => Prod.ext (map_add (𝓜.res f h) x.1 y.1) (map_add (𝓝.res f h) x.2 y.2)
      map_smul' := fun a x => Prod.ext ((𝓜.res f h).map_smulₛₗ a x.1)
        ((𝓝.res f h).map_smulₛₗ a x.2) }
  res_id h x := Prod.ext (𝓜.res_id h x.1) (𝓝.res_id h x.2)
  res_comp f g _ _ _ h h' h'' x :=
    Prod.ext (𝓜.res_comp f g h h' h'' x.1) (𝓝.res_comp f g h h' h'' x.2)
  exists_equiv {A B} _ _ _ a b h := by
    obtain ⟨e, he⟩ := 𝓜.exists_equiv h
    obtain ⟨e', he'⟩ := 𝓝.exists_equiv h
    exact ⟨(TensorProduct.prodRight A B B (𝓜.obj A a) (𝓝.obj A a)).trans (e.prodCongr e'),
      fun x => Prod.ext (he x.1) (he' x.2)⟩

/-- The automorphism `(a, b) ↦ (a, a + b)` of `𝓜 × 𝓜`. -/
def QCoh.shear (𝓜 : QCoh S) : (𝓜.prod 𝓜).Hom (𝓜.prod 𝓜) where
  app A _ a := (LinearMap.fst A (𝓜.obj A a) (𝓜.obj A a)).prod
    (LinearMap.fst A (𝓜.obj A a) (𝓜.obj A a) + LinearMap.snd A (𝓜.obj A a) (𝓜.obj A a))
  app_res f _ _ h x := Prod.ext rfl (map_add (𝓜.res f h) x.1 x.2).symm

theorem QCoh.shear_app (𝓜 : QCoh S) {A : Type u} [CommRing A] (a : Spec (.of A) ⟶ S)
    (x : 𝓜.obj A a × 𝓜.obj A a) : 𝓜.shear.app A a x = (x.1, x.1 + x.2) :=
  rfl

theorem QCoh.shear_surjective (𝓜 : QCoh S) (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) :
    Function.Surjective (𝓜.shear.app A a) := fun z =>
  ⟨(z.1, z.2 - z.1), Prod.ext rfl (add_sub_cancel z.1 z.2)⟩

section ProdPt

variable {A : Type u} [CommRing A] {V W : Type u} [AddCommGroup V] [Module A V] [AddCommGroup W]
  [Module A W] {k l : ℕ}

/-- The quotient `L × L'` of `V × W` defined by a quotient `L` of `V` and a quotient `L'` of
`W`. -/
def prodPt (N : Module.Grassmannian A V k) (N' : Module.Grassmannian A W l) :
    Module.Grassmannian A (V × W) (k + l) :=
  ofSurjective (N.toSubmodule.mkQ.prodMap N'.toSubmodule.mkQ)
    (Prod.map_surjective.2 ⟨Submodule.mkQ_surjective _, Submodule.mkQ_surjective _⟩) fun p => by
    rw [Module.rankAtStalk_prod, Pi.add_apply, N.rankAtStalk_eq, N'.rankAtStalk_eq]

theorem mem_prodPt {N : Module.Grassmannian A V k} {N' : Module.Grassmannian A W l} {z : V × W} :
    z ∈ (prodPt N N').toSubmodule ↔ z.1 ∈ N.toSubmodule ∧ z.2 ∈ N'.toSubmodule := by
  have h1 : (prodPt N N').toSubmodule =
      LinearMap.ker (N.toSubmodule.mkQ.prodMap N'.toSubmodule.mkQ) :=
    toSubmodule_ofSurjective _ _ _
  rw [h1, LinearMap.mem_ker, Prod.ext_iff]
  exact and_congr (Submodule.Quotient.mk_eq_zero _) (Submodule.Quotient.mk_eq_zero _)

end ProdPt

variable {𝓜 𝓝 : QCoh S} {k l : ℕ} {T T' : Scheme.{u}} {t : T ⟶ S} {t' : T' ⟶ S}

/-- The quotient `L × L'` of `(𝓜 × 𝓝)_T`. -/
def QFam.prod (y : QFam 𝓜 k t) (z : QFam 𝓝 l t) : QFam (𝓜.prod 𝓝) (k + l) t where
  pt A _ b s h := prodPt (y.pt A b s h) (z.pt A b s h)
  map_pt {A B} _ _ f b c hc s s' h h' hs := by
    obtain ⟨N', hN'⟩ := exists_map_pt (𝓜 := 𝓜.prod 𝓝) f hs
      (prodPt (y.pt A b s h) (z.pt A b s h))
    rw [← hN']
    refine congrArg _ (grassmannian_eq_of_le ?_).symm
    refine (le_of_eq hN').trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_prodPt.1 hx
    refine mem_prodPt.2 ⟨?_, ?_⟩
    · rw [y.map_pt f hc h h' hs]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · rw [z.map_pt f hc h h' hs]
      exact Submodule.subset_span ⟨_, h2, rfl⟩

theorem QCoh.sup_range_shear (𝓜 : QCoh S) {A : Type u} [CommRing A] (s : Spec (.of A) ⟶ S)
    (N : Submodule A ((𝓜.prod 𝓜).obj A s)) : N ⊔ LinearMap.range (𝓜.shear.app A s) = ⊤ := by
  rw [LinearMap.range_eq_top.2 (𝓜.shear_surjective A s), sup_top_eq]

/-- The transform of a quotient of `(𝓜 × 𝓜)_T` by `(a, b) ↦ (a, a + b)`. -/
def QFam.shear (y : QFam (𝓜.prod 𝓜) k t) : QFam (𝓜.prod 𝓜) k t :=
  comapQFam 𝓜.shear y fun _ _ _ s _ => 𝓜.sup_range_shear s _

theorem QFam.mem_shear (y : QFam (𝓜.prod 𝓜) k t) {A : Type u} [CommRing A] (b : Spec (.of A) ⟶ T)
    (s : Spec (.of A) ⟶ S) (h : b ≫ t = s) (x : 𝓜.obj A s × 𝓜.obj A s) :
    x ∈ (y.shear.pt A b s h).toSubmodule ↔ (x.1, x.1 + x.2) ∈ (y.pt A b s h).toSubmodule :=
  mem_comapPt (𝓜.shear.app A s) (N := y.pt A b s h) (h := 𝓜.sup_range_shear s _)

/-- The relation `𝓜_T → L → L'` between two quotients `L`, `L'` of `𝓜_T`: the kernel of the first
is contained in the kernel of the second, on every affine scheme over `T`. -/
def QFam.Dominates (y : QFam 𝓜 k t) (z : QFam 𝓜 l t) : Prop :=
  ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (h : b ≫ t = s),
    (y.pt A b s h).toSubmodule ≤ (z.pt A b s h).toSubmodule

theorem QFam.dominates_iff (y : QFam 𝓜 k t) (z : QFam 𝓜 l t) :
    y.Dominates z ↔ y.prod z = (y.prod z).shear := by
  constructor
  · intro hle
    refine QFam.ext fun A _ b s h => grassmannian_eq_of_le fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_prodPt.1 hx
    exact ((y.prod z).mem_shear b s h x).2 (mem_prodPt.2 ⟨h1, add_mem (hle A b s h h1) h2⟩)
  · intro heq A _ b s h x hx
    have h1 : ((x, 0) : 𝓜.obj A s × 𝓜.obj A s) ∈ ((y.prod z).pt A b s h).toSubmodule :=
      mem_prodPt.2 ⟨hx, zero_mem _⟩
    rw [heq] at h1
    have h2 : x + 0 ∈ (z.pt A b s h).toSubmodule :=
      (mem_prodPt.1 (((y.prod z).mem_shear b s h (x, 0)).1 h1)).2
    rwa [add_zero] at h2

/-! ### Morphisms to the Grassmannian bundles, in the category of schemes over `S` -/

/-- The quotient defined by a morphism to the Grassmannian bundle. -/
def homFam {Z : Over S} (h : Z ⟶ bundle 𝓜 k) : QFam 𝓜 k Z.hom :=
  bundleEquiv 𝓜 k Z.hom ⟨h.left, Over.w h⟩

/-- The morphism to the Grassmannian bundle defined by a quotient. -/
def famHom {Z : Over S} (y : QFam 𝓜 k Z.hom) : Z ⟶ bundle 𝓜 k :=
  Over.homMk ((bundleEquiv 𝓜 k Z.hom).symm y).val ((bundleEquiv 𝓜 k Z.hom).symm y).property

theorem homFam_famHom {Z : Over S} (y : QFam 𝓜 k Z.hom) : homFam (famHom y) = y :=
  (bundleEquiv 𝓜 k Z.hom).apply_symm_apply y

theorem homFam_injective {Z : Over S} : Function.Injective (homFam (𝓜 := 𝓜) (k := k) (Z := Z)) :=
  fun _ _ e => Over.OverMorphism.ext (congrArg Subtype.val ((bundleEquiv 𝓜 k Z.hom).injective e))

theorem homFam_comp {Z Z' : Over S} (g : Z' ⟶ Z) (h : Z ⟶ bundle 𝓜 k) :
    homFam (g ≫ h) = (homFam h).comap g.left (Over.w g) :=
  bundleEquiv_comp Z.hom g.left Z'.hom (Over.w g) h.left (Over.w h) (Over.w (g ≫ h))

/-! ### Flags -/

variable (𝓜) in
/-- The flags of locally free quotients of `𝓜_T`, of ranks `n 0, n 1, …`:
`𝓜_T → L₀ → L₁ → ⋯ → L_{r-1}`. -/
def Flag {r : ℕ} (n : Fin r → ℕ) (t : T ⟶ S) : Type _ :=
  {y : ∀ i, QFam 𝓜 (n i) t // ∀ i j, i ≤ j → (y i).Dominates (y j)}

/-- The inverse image of a flag. -/
def Flag.comap {r : ℕ} {n : Fin r → ℕ} (y : Flag 𝓜 n t) (g : T' ⟶ T) (hg : g ≫ t = t') :
    Flag 𝓜 n t' :=
  ⟨fun i => (y.val i).comap g hg, fun i j h A _ b s hb =>
    y.property i j h A (b ≫ g) s (by rw [Category.assoc, hg, hb])⟩

section Construction

variable (𝓜) {r : ℕ} (n : Fin r → ℕ)

/-- The product of the Grassmannian bundles of `𝓜` for the ranks `n i`. -/
abbrev grassProd : Over S := ∏ᶜ fun i => bundle 𝓜 (n i)

/-- The projections of the product. -/
abbrev grassProj (i : Fin r) : grassProd 𝓜 n ⟶ bundle 𝓜 (n i) :=
  Pi.π (fun i => bundle 𝓜 (n i)) i

/-- The product of the Grassmannian bundles of `𝓜 × 𝓜` for the ranks `n i + n j`. -/
abbrev grassPairProd : Over S :=
  ∏ᶜ fun p : {p : Fin r × Fin r // p.1 ≤ p.2} => bundle (𝓜.prod 𝓜) (n p.val.1 + n p.val.2)

/-- The quotient `L_i × L_j` on the product of the Grassmannian bundles. -/
def pairFam (p : {p : Fin r × Fin r // p.1 ≤ p.2}) :
    QFam (𝓜.prod 𝓜) (n p.val.1 + n p.val.2) (grassProd 𝓜 n).hom :=
  (homFam (grassProj 𝓜 n p.val.1)).prod (homFam (grassProj 𝓜 n p.val.2))

/-- The morphism defined by the quotients `L_i × L_j`, `i ≤ j`. -/
def flagPair : grassProd 𝓜 n ⟶ grassPairProd 𝓜 n :=
  Pi.lift fun p => famHom (pairFam 𝓜 n p)

/-- The morphism defined by the transforms of the quotients `L_i × L_j`, `i ≤ j`, by
`(a, b) ↦ (a, a + b)`. -/
def flagPairShear : grassProd 𝓜 n ⟶ grassPairProd 𝓜 n :=
  Pi.lift fun p => famHom (pairFam 𝓜 n p).shear

/-- The flag bundle of `𝓜` for the ranks `n i`. -/
def flagScheme : Over S := equalizer (flagPair 𝓜 n) (flagPairShear 𝓜 n)

/-- The morphism of the flag bundle to the product of the Grassmannian bundles. -/
def flagIncl : flagScheme 𝓜 n ⟶ grassProd 𝓜 n := equalizer.ι _ _

variable {𝓜 n}

/-- A morphism to the product factors through the flag bundle if and only if the quotients that it
defines form a flag. -/
theorem comp_flagPair_iff {Z : Over S} (h : Z ⟶ grassProd 𝓜 n) :
    h ≫ flagPair 𝓜 n = h ≫ flagPairShear 𝓜 n ↔
      ∀ i j, i ≤ j → (homFam (h ≫ grassProj 𝓜 n i)).Dominates (homFam (h ≫ grassProj 𝓜 n j)) := by
  have h1 : ∀ p : {p : Fin r × Fin r // p.1 ≤ p.2},
      (h ≫ flagPair 𝓜 n) ≫ Pi.π _ p = (h ≫ flagPairShear 𝓜 n) ≫ Pi.π _ p ↔
        (homFam (h ≫ grassProj 𝓜 n p.val.1)).Dominates (homFam (h ≫ grassProj 𝓜 n p.val.2)) := by
    intro p
    have e1 : (h ≫ flagPair 𝓜 n) ≫ Pi.π _ p = h ≫ famHom (pairFam 𝓜 n p) :=
      (Category.assoc _ _ _).trans (congrArg (h ≫ ·) (Pi.lift_comp_π _ p))
    have e2 : (h ≫ flagPairShear 𝓜 n) ≫ Pi.π _ p = h ≫ famHom (pairFam 𝓜 n p).shear :=
      (Category.assoc _ _ _).trans (congrArg (h ≫ ·) (Pi.lift_comp_π _ p))
    have e3 : homFam (h ≫ famHom (pairFam 𝓜 n p)) =
        (homFam (h ≫ grassProj 𝓜 n p.val.1)).prod (homFam (h ≫ grassProj 𝓜 n p.val.2)) := by
      rw [homFam_comp, homFam_famHom, homFam_comp h (grassProj 𝓜 n p.val.1),
        homFam_comp h (grassProj 𝓜 n p.val.2)]
      rfl
    have e4 : homFam (h ≫ famHom (pairFam 𝓜 n p).shear) =
        ((homFam (h ≫ grassProj 𝓜 n p.val.1)).prod
          (homFam (h ≫ grassProj 𝓜 n p.val.2))).shear := by
      rw [homFam_comp, homFam_famHom, homFam_comp h (grassProj 𝓜 n p.val.1),
        homFam_comp h (grassProj 𝓜 n p.val.2)]
      rfl
    refine Iff.trans ?_ (QFam.dominates_iff _ _).symm
    rw [e1, e2, ← e4, ← e3]
    exact homFam_injective.eq_iff.symm
  constructor
  · intro e i j hij
    exact (h1 ⟨(i, j), hij⟩).1 (congrArg (· ≫ Pi.π _ _) e)
  · intro e
    exact Pi.hom_ext _ _ fun p => (h1 p).2 (e _ _ p.property)

variable (𝓜 n) in
/-- The universal flag. -/
def flagUniversal : Flag 𝓜 n (flagScheme 𝓜 n).hom :=
  ⟨fun i => homFam (flagIncl 𝓜 n ≫ grassProj 𝓜 n i),
    (comp_flagPair_iff (flagIncl 𝓜 n)).1 (equalizer.condition _ _)⟩

/-- Every flag is the inverse image of the universal flag by a unique morphism. -/
theorem bijective_flagUniversal {Z : Over S} : Function.Bijective
    fun h : Z ⟶ flagScheme 𝓜 n => (flagUniversal 𝓜 n).comap h.left (Over.w h) := by
  have key : ∀ (h : Z ⟶ flagScheme 𝓜 n) (i : Fin r),
      ((flagUniversal 𝓜 n).comap h.left (Over.w h)).val i =
        homFam ((h ≫ flagIncl 𝓜 n) ≫ grassProj 𝓜 n i) := fun h i =>
    (homFam_comp h (flagIncl 𝓜 n ≫ grassProj 𝓜 n i)).symm.trans
      (congrArg homFam (Category.assoc _ _ _).symm)
  constructor
  · intro h h' e
    refine equalizer.hom_ext (Pi.hom_ext _ _ fun i => homFam_injective ?_)
    exact (key h i).symm.trans ((congrFun (congrArg Subtype.val e) i).trans (key h' i))
  · intro y
    let c : Z ⟶ grassProd 𝓜 n := Pi.lift fun i => famHom (y.val i)
    have hc : ∀ i, homFam (c ≫ grassProj 𝓜 n i) = y.val i := fun i =>
      (congrArg homFam (Pi.lift_comp_π _ i)).trans (homFam_famHom _)
    have hle : c ≫ flagPair 𝓜 n = c ≫ flagPairShear 𝓜 n := by
      refine (comp_flagPair_iff c).2 fun i j hij => ?_
      rw [hc, hc]
      exact y.property i j hij
    refine ⟨equalizer.lift c hle, Subtype.ext (funext fun i => ?_)⟩
    refine (key _ i).trans (Eq.trans ?_ (hc i))
    exact congrArg (fun q => homFam (q ≫ grassProj 𝓜 n i)) (equalizer.lift_ι _ _)

end Construction

/-- thSz9ZHDK9o-37184 (10:19:44) [prop] For `𝓜` quasi-coherent on an arbitrary scheme `S` and given
ranks `n₀, …, n_{r-1}`, the functor of the flags `𝓜_T → L₀ → L₁ → ⋯` of locally free quotients of
these ranks is representable by a scheme over `S`, naturally in the scheme `T` over `S`: the flag
bundle. -/
@[buffalo "thSz9ZHDK9o-37184"]
theorem prop_37184_scheme (𝓜 : QCoh S) {r : ℕ} (n : Fin r → ℕ) :
    ∃ (P : Scheme.{u}) (p : P ⟶ S)
      (e : ∀ {T : Scheme.{u}} (t : T ⟶ S), {h : T ⟶ P // h ≫ p = t} ≃ Flag 𝓜 n t),
      ∀ {T T' : Scheme.{u}} (t : T ⟶ S) (g : T' ⟶ T) (h : {h : T ⟶ P // h ≫ p = t}),
        e (g ≫ t) ⟨g ≫ h.val, by rw [Category.assoc, h.property]⟩ = (e t h).comap g rfl := by
  refine ⟨(flagScheme 𝓜 n).left, (flagScheme 𝓜 n).hom, fun t =>
    (Equiv.mk (fun h => Over.homMk h.val h.property) (fun g => ⟨g.left, Over.w g⟩)
      (fun _ => rfl) (fun _ => rfl) :
        {h : _ ⟶ (flagScheme 𝓜 n).left // h ≫ (flagScheme 𝓜 n).hom = t} ≃
          (Over.mk t ⟶ flagScheme 𝓜 n)).trans
      (Equiv.ofBijective _ bijective_flagUniversal), ?_⟩
  rintro T T' t g ⟨h, rfl⟩
  refine Subtype.ext (funext fun i => QFam.ext fun A _ b s hb => ?_)
  exact ((flagUniversal 𝓜 n).val i).pt_congr (Category.assoc _ _ _).symm s _ _

end

end Buffalo.AG.Part05
