/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group

/-!
# hexagon:2612.06495, Theorem 2.1: groups and conjugacy classes of homomorphisms

Hexagon preprint 2612.06495, version 1 (23 December 2026, https://hexagonmath.org/2612.06495v1),
*Every self-equivalence of the homotopy category of spaces is isomorphic to the identity:
Grothendieck's “inspiring assumption”* (AI-produced, coordinated by Alderliefste; its § 1.8
says that no human has checked it), proves the assumption made by Grothendieck in *Pursuing
Stacks* (1983) that every self-equivalence of the homotopy category of spaces is isomorphic to
the identity. The step on groups is its Theorem 2.1, on the category with the groups of a class as
objects and the homomorphisms `G → H` up to conjugation in `H` as arrows. The paper takes any
class of groups closed under isomorphism that contains `1` and `ℤ`, and contains `G × ℤ` and
`G ∗ ℤ` with `G`. This file proves the two statements of the theorem for the class of **all the
groups of a universe** only.

## The proof

The proof is not the one of the paper, which adds a free generator to a free group and uses
Kurosh's theorem and reduced words. It is ours, and uses groups that the classes of the paper
need not contain: the group ring `ℤ[G]`, the semidirect product `ℤ[G] ⋊ G`, and subgroups.

* *Endomorphisms of the identity.* Such an endomorphism `z` is the multiplication by an integer
  `n` on `ℤ`, hence on `ℤ[G]`. On `ℤ[G] ⋊ G`, a homomorphism of its class extends the
  multiplication by `n` on `ℤ[G]`; applied to the relation `g · δ₁ · g⁻¹ = δ_g`, it shows, if
  `n ≠ 0`, that `g` and its image have the same component in `G`. So `z = 1`, and `z = 0` if
  `n = 0`.
* *Existence.* Let `F` be a self-equivalence. It preserves the arrow 0, the commutative groups, and
  the exact sequence `1 → ℤ[G] → ℤ[G] ⋊ G → G → 1`. The translations of `ℤ[G]` by the elements of
  `G` are the endomorphisms `α` of `ℤ[G]` for which `α` followed by the inclusion in `ℤ[G] ⋊ G` is
  conjugate to the inclusion. This property is preserved, so that the group `F(G)`, which acts
  faithfully on `F(ℤ[G])`, has the same image as `G` in the automorphisms of `F(ℤ[G])`. This gives
  an isomorphism `G → F(G)`, natural up to conjugation.

## Main results

* `GrpConj`: the category of the groups of a universe and of the conjugacy classes of
  homomorphisms;
* `eq_zeroEnd_or_eq_id`, `zeroEnd_ne_id`: the identity functor has exactly two endomorphisms, 1
  and 0;
* `subsingleton_iso`: there is at most one isomorphism from the identity functor to a functor;
* `isoOfIsEquivalence`: a self-equivalence is isomorphic to the identity functor;
* `nonempty_unique_iso`: the first statement of Theorem 2.1 for all the groups of a universe.

## Not formalised

Theorem 2.1 for the other classes of groups; the lemmas of the paper's own proof (Lemmas 2.2 to
2.5, Proposition 2.6); Theorem A of the paper, on the homotopy category of spaces, and the passage
from groups to spaces (the characterisation of the circle, the Kan–Thurston theorem).

## References

* hexagon:2612.06495 (v1), § 2, Theorem 2.1
* A. Grothendieck, *Pursuing Stacks* (1983), the « inspiring assumption »
-/

@[expose] public section

universe u

open CategoryTheory

namespace Literature.Alderliefste2612_06495

/-- The groups of the universe `u`, as the objects of the category whose arrows are the conjugacy
classes of homomorphisms. -/
structure GrpConj : Type (u + 1) where
  /-- The object given by a group. -/
  of ::
  /-- The underlying type of the group. -/
  carrier : Type u
  [group : Group carrier]

namespace GrpConj

instance : CoeSort GrpConj.{u} (Type u) := ⟨carrier⟩

instance (X : GrpConj.{u}) : Group X := X.group

section Conjugacy

/-- Two homomorphisms `G →* H` are equivalent when they are conjugate by an element of `H`. -/
def conjSetoid (G H : Type*) [Group G] [Group H] : Setoid (G →* H) where
  r f g := ∃ c : H, ∀ x, g x = c * f x * c⁻¹
  iseqv :=
    { refl := fun f => ⟨1, fun x => by simp⟩
      symm := by
        rintro f g ⟨c, hc⟩
        exact ⟨c⁻¹, fun x => by rw [hc]; group⟩
      trans := by
        rintro f g h ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨d * c, fun x => by rw [hd, hc]; group⟩ }

end Conjugacy

instance : Category GrpConj.{u} where
  Hom X Y := Quotient (conjSetoid X Y)
  id X := Quotient.mk _ (MonoidHom.id X)
  comp := Quotient.map₂ (fun f g => g.comp f) (by
    rintro f f' ⟨c, hc⟩ g g' ⟨d, hd⟩
    exact ⟨d * g c, fun x => by simp [hc, hd, mul_assoc]⟩)
  id_comp := by rintro X Y ⟨f⟩; rfl
  comp_id := by rintro X Y ⟨f⟩; rfl
  assoc := by rintro X Y Z W ⟨f⟩ ⟨g⟩ ⟨h⟩; rfl

/-- The conjugacy class of a homomorphism, as an arrow. -/
def cls {X Y : GrpConj.{u}} (f : X →* Y) : X ⟶ Y := Quotient.mk (conjSetoid X Y) f

theorem cls_eq_iff {X Y : GrpConj.{u}} {f g : X →* Y} :
    cls f = cls g ↔ ∃ c : Y, ∀ x, g x = c * f x * c⁻¹ :=
  Quotient.eq (r := conjSetoid X Y)

theorem cls_comp {X Y Z : GrpConj.{u}} (f : X →* Y) (g : Y →* Z) :
    cls f ≫ cls g = cls (g.comp f) := rfl

theorem cls_id (X : GrpConj.{u}) : cls (MonoidHom.id X) = 𝟙 X := rfl

/-- A homomorphism in a class. -/
noncomputable def rep {X Y : GrpConj.{u}} (φ : X ⟶ Y) : X →* Y :=
  Quotient.out (s := conjSetoid X Y) φ

@[simp]
theorem cls_rep {X Y : GrpConj.{u}} (φ : X ⟶ Y) : cls (rep φ) = φ :=
  Quotient.out_eq (s := conjSetoid X Y) φ

theorem cls_eq_cls_one_iff {X Y : GrpConj.{u}} {f : X →* Y} :
    cls f = cls 1 ↔ ∀ x, f x = 1 := by
  rw [eq_comm, cls_eq_iff]
  refine ⟨fun ⟨c, hc⟩ x => by simp [hc], fun h => ⟨1, fun x => by simp [h]⟩⟩

theorem cls_injective {X Y : GrpConj.{u}} (hY : ∀ a b : Y, a * b = b * a) {f g : X →* Y}
    (h : cls f = cls g) : f = g := by
  obtain ⟨c, hc⟩ := cls_eq_iff.1 h
  ext x
  rw [hc, hY c, mul_inv_cancel_right]

theorem cls_one_comp {X Y Z : GrpConj.{u}} (φ : Y ⟶ Z) :
    (cls 1 : X ⟶ Y) ≫ φ = cls 1 := by
  rw [← cls_rep φ, cls_comp, MonoidHom.comp_one]

theorem comp_cls_one {X Y Z : GrpConj.{u}} (φ : X ⟶ Y) :
    φ ≫ (cls 1 : Y ⟶ Z) = cls 1 := by
  rw [← cls_rep φ, cls_comp, MonoidHom.one_comp]

instance : Limits.HasZeroMorphisms GrpConj.{u} where
  zero _ _ := ⟨cls 1⟩
  comp_zero φ _ := comp_cls_one φ
  zero_comp _ _ _ φ := cls_one_comp φ

theorem zero_def (X Y : GrpConj.{u}) : (0 : X ⟶ Y) = cls 1 := rfl

theorem isZero_punit : Limits.IsZero (of PUnit.{u + 1}) :=
  (Limits.IsZero.iff_id_eq_zero _).2 (cls_eq_iff.2 ⟨1, fun _ => rfl⟩)

instance : Limits.HasZeroObject GrpConj.{u} := ⟨_, isZero_punit⟩

theorem cls_eq_zero_iff {X Y : GrpConj.{u}} {f : X →* Y} : cls f = 0 ↔ ∀ x, f x = 1 :=
  cls_eq_cls_one_iff

theorem eq_zero_iff {X Y : GrpConj.{u}} {φ : X ⟶ Y} : φ = 0 ↔ ∀ x, rep φ x = 1 := by
  rw [← cls_eq_zero_iff, cls_rep]

/-- An object isomorphic to a commutative group is a commutative group. -/
theorem comm_of_iso {X Y : GrpConj.{u}} (e : X ≅ Y) (hY : ∀ a b : Y, a * b = b * a) (a b : X) :
    a * b = b * a := by
  have h := e.hom_inv_id
  rw [← cls_rep e.hom, ← cls_rep e.inv, cls_comp, ← cls_id, eq_comm, cls_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  have hinj : Function.Injective (rep e.hom) := fun x y hxy => by
    have h₁ := hc x
    rw [MonoidHom.comp_apply, hxy, ← MonoidHom.comp_apply, hc y] at h₁
    simpa using h₁.symm
  exact hinj (by rw [map_mul, map_mul, hY])

end GrpConj

open GrpConj

section Regular

variable (G : Type u) [Group G]

/-- The additive group of the group ring `ℤ[G]`, written multiplicatively. -/
abbrev Reg : Type u := Multiplicative (G →₀ ℤ)

variable {G}

/-- The basis element of `ℤ[G]` given by `x : G`. -/
noncomputable def delta (x : G) : Reg G := Multiplicative.ofAdd (Finsupp.single x 1)

omit [Group G] in
theorem reg_hom_ext {A : Type*} [CommGroup A] {f g : Reg G →* A}
    (h : ∀ x, f (delta x) = g (delta x)) : f = g := by
  apply MonoidHom.toAdditiveRight.injective
  refine Finsupp.addHom_ext' fun x => AddMonoidHom.ext_int ?_
  exact h x

omit [Group G] in
theorem delta_zpow_injective {n : ℤ} (hn : n ≠ 0) {x y : G}
    (h : delta x ^ n = delta y ^ n) : x = y := by
  have h' : Finsupp.single x n = Finsupp.single y n := by
    have := congr_arg Multiplicative.toAdd h
    simpa only [delta, toAdd_zpow, toAdd_ofAdd, Finsupp.smul_single, smul_eq_mul, mul_one]
      using this
  exact Finsupp.single_left_injective hn h'

/-- The action of `G` on `ℤ[G]` by the translations. -/
noncomputable def regAction (G : Type u) [Group G] : G →* MulAut (Reg G) where
  toFun g := AddEquiv.toMultiplicative (Finsupp.domCongr (Equiv.mulLeft g))
  map_one' := by
    ext x : 1
    apply Multiplicative.toAdd.injective
    ext y
    change (Multiplicative.toAdd x) (1⁻¹ * y) = _
    rw [inv_one, one_mul]
    rfl
  map_mul' g h := by
    ext x : 1
    apply Multiplicative.toAdd.injective
    ext y
    change (Multiplicative.toAdd x) ((g * h)⁻¹ * y) = (Multiplicative.toAdd x) (h⁻¹ * (g⁻¹ * y))
    rw [mul_inv_rev, mul_assoc]

@[simp]
theorem regAction_delta (g x : G) : regAction G g (delta x) = delta (g * x) := by
  apply Multiplicative.toAdd.injective
  exact Finsupp.equivMapDomain_single _ _ _

variable (G) in
/-- The semidirect product `ℤ[G] ⋊ G`. -/
abbrev Wr : Type u := Reg G ⋊[regAction G] G

/-- Only the elements of `ℤ[G]` commute with `ℤ[G]` in `ℤ[G] ⋊ G`. -/
theorem right_eq_one_of_commute {e : Wr G}
    (h : ∀ x : Reg G, e * SemidirectProduct.inl x = SemidirectProduct.inl x * e) :
    e.right = 1 := by
  have h₁ := congr_arg SemidirectProduct.left (h (delta 1))
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    regAction_delta, mul_one, map_one, MulAut.one_apply] at h₁
  rw [mul_comm] at h₁
  have h₂ := mul_right_cancel h₁
  exact delta_zpow_injective one_ne_zero (by rw [h₂])

theorem conj_inl (e : Wr G) (x : Reg G) :
    e * SemidirectProduct.inl x * e⁻¹ = SemidirectProduct.inl (regAction G e.right x) := by
  ext <;> simp [mul_comm]

variable {H : Type u} [Group H]

/-- The homomorphism `ℤ[G] → ℤ[H]` given by a homomorphism `G → H`. -/
noncomputable def regMap (f : G →* H) : Reg G →* Reg H :=
  AddMonoidHom.toMultiplicative (Finsupp.mapDomain.addMonoidHom f)

@[simp]
theorem regMap_delta (f : G →* H) (x : G) : regMap f (delta x) = delta (f x) := by
  apply Multiplicative.toAdd.injective
  exact Finsupp.mapDomain_single

theorem regMap_regAction (f : G →* H) (g : G) (x : Reg G) :
    regMap f (regAction G g x) = regAction H (f g) (regMap f x) := by
  have : (regMap f).comp (regAction G g).toMonoidHom =
      (regAction H (f g)).toMonoidHom.comp (regMap f) := reg_hom_ext fun x => by simp
  exact DFunLike.congr_fun this x

/-- The homomorphism `ℤ[G] ⋊ G → ℤ[H] ⋊ H` given by a homomorphism `G → H`. -/
noncomputable def wrMap (f : G →* H) : Wr G →* Wr H :=
  SemidirectProduct.map (regMap f) f fun g => by
    refine reg_hom_ext fun x => ?_
    exact regMap_regAction f g (delta x)

theorem wrMap_inl (f : G →* H) (x : Reg G) :
    wrMap f (SemidirectProduct.inl x) = SemidirectProduct.inl (regMap f x) :=
  SemidirectProduct.map_inl ..

end Regular

section Endomorphisms

/-- The endomorphism 0 of the identity functor. -/
def zeroEnd : 𝟭 GrpConj.{u} ⟶ 𝟭 GrpConj.{u} where
  app _ := 0
  naturality _ _ φ := by simp

/-- The infinite cyclic group, in the universe `u`. -/
abbrev Cyc : Type u := ULift.{u} (Multiplicative ℤ)

/-- The homomorphism from the infinite cyclic group given by an element. -/
def gen {G : Type*} [Group G] (g : G) : Cyc.{u} →* G :=
  (zpowersHom G g).comp MulEquiv.ulift.toMonoidHom

@[simp]
theorem gen_apply {G : Type*} [Group G] (g : G) (n : Cyc.{u}) :
    gen g n = g ^ (Multiplicative.toAdd n.down) := rfl

/-- **Theorem 2.1, second statement**, for the groups of a universe: an endomorphism of the
identity functor is 0 or 1. -/
theorem eq_zeroEnd_or_eq_id (z : 𝟭 GrpConj.{u} ⟶ 𝟭 GrpConj.{u}) : z = zeroEnd ∨ z = 𝟙 _ := by
  have nat : ∀ {X Y : GrpConj.{u}} (f : X →* Y), cls f ≫ z.app Y = z.app X ≫ cls f :=
    fun f => z.naturality (cls f)
  let n : ℤ := Multiplicative.toAdd (rep (z.app (of Cyc.{u})) ⟨Multiplicative.ofAdd 1⟩).down
  have pow : ∀ (X : GrpConj.{u}) (g : X), ∃ c : X, rep (z.app X) g = c * g ^ n * c⁻¹ := by
    intro X g
    have h := nat (X := of Cyc.{u}) (Y := X) (gen g)
    rw [← cls_rep (z.app X), ← cls_rep (z.app (of Cyc)), cls_comp, cls_comp, eq_comm,
      cls_eq_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    have h₁ := hc ⟨Multiplicative.ofAdd 1⟩
    simpa using h₁
  by_cases hn : n = 0
  · left
    ext X
    refine eq_zero_iff.2 fun g => ?_
    obtain ⟨c, hc⟩ := pow X g
    rw [hc, hn]
    simp
  right
  ext X
  let G : Type u := X
  let E : GrpConj.{u} := of (Wr G)
  let i : (of (Reg G) : GrpConj.{u}) →* E := SemidirectProduct.inl
  let s : X →* E := SemidirectProduct.inr
  let p : E →* X := SemidirectProduct.rightHom
  have hR : ∀ x : Reg G, rep (z.app (of (Reg G))) x = x ^ n := by
    intro x
    obtain ⟨c, hc⟩ := pow (of (Reg G)) x
    rw [hc]
    exact mul_inv_cancel_comm (G := Reg G) c _
  have h := nat i
  rw [← cls_rep (z.app E), ← cls_rep (z.app (of (Reg G))), cls_comp, cls_comp, cls_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  let ζ : E →* E := (MulAut.conj c).toMonoidHom.comp (rep (z.app E))
  have hζ : cls ζ = z.app E := by
    rw [← cls_rep (z.app E), eq_comm, cls_eq_iff]
    exact ⟨c, fun x => by simp [ζ]⟩
  have hζi : ∀ x : Reg G, ζ (i x) = i (x ^ n) := fun x => by
    rw [← hR x]
    exact (hc x).symm
  have hps : p.comp (ζ.comp s) = MonoidHom.id X := by
    ext g
    have h₁ : s g * i (delta 1) * (s g)⁻¹ = i (delta g) := by
      have := conj_inl (s g) (delta (1 : G))
      rw [regAction_delta] at this
      refine this.trans ?_
      change i (delta (g * 1)) = _
      rw [mul_one]
    have h₂ : ζ (s g) * i (delta 1 ^ n) * (ζ (s g))⁻¹ = i (delta g ^ n) := by
      rw [← hζi, ← hζi, ← map_mul, ← map_inv, ← map_mul, h₁]
    have h₃ : regAction G (ζ (s g)).right (delta 1 ^ n) = delta g ^ n :=
      SemidirectProduct.inl_injective ((conj_inl (ζ (s g)) (delta (1 : G) ^ n)).symm.trans h₂)
    rw [map_zpow, regAction_delta, mul_one] at h₃
    exact delta_zpow_injective hn h₃
  have hs : cls s ≫ cls p = 𝟙 X := by
    rw [cls_comp, ← cls_id]
    exact congr_arg cls (SemidirectProduct.rightHom_comp_inr)
  calc z.app X = z.app X ≫ cls s ≫ cls p := by rw [hs]; exact (Category.comp_id _).symm
    _ = cls s ≫ z.app E ≫ cls p := by rw [← Category.assoc, ← Category.assoc, nat s]
    _ = 𝟙 X := by rw [← hζ, cls_comp, cls_comp, MonoidHom.comp_assoc, hps, cls_id]

theorem zeroEnd_ne_id : zeroEnd ≠ 𝟙 (𝟭 GrpConj.{u}) := by
  intro h
  have h₁ : (0 : (of Cyc.{u} : GrpConj.{u}) ⟶ of Cyc.{u}) = 𝟙 _ := congr_app h (of Cyc.{u})
  rw [eq_comm, ← cls_id, cls_eq_zero_iff] at h₁
  have h₂ := congr_arg (fun x : Cyc.{u} => Multiplicative.toAdd x.down)
    (h₁ ⟨Multiplicative.ofAdd (1 : ℤ)⟩)
  exact one_ne_zero h₂

/-- **Theorem 2.1, uniqueness**, for the groups of a universe: there is at most one isomorphism
from the identity functor to a given functor. -/
theorem subsingleton_iso (F : GrpConj.{u} ⥤ GrpConj.{u}) : Subsingleton (𝟭 GrpConj.{u} ≅ F) := by
  refine ⟨fun a b => ?_⟩
  have h : a.hom ≫ b.inv = 𝟙 _ := by
    refine (eq_zeroEnd_or_eq_id _).resolve_left fun h => zeroEnd_ne_id ?_
    have h₁ : 𝟙 (𝟭 GrpConj.{u}) = (a.hom ≫ b.inv) ≫ b.hom ≫ a.inv := by simp
    rw [h] at h₁
    rw [h₁]
    ext X
    exact (Limits.zero_comp).symm
  ext1
  rw [← cancel_mono b.inv, h, b.hom_inv_id]

end Endomorphisms

section Equivalences

variable (F : GrpConj.{u} ⥤ GrpConj.{u}) [F.IsEquivalence]

theorem map_eq_zero_iff {X Y : GrpConj.{u}} {φ : X ⟶ Y} : F.map φ = 0 ↔ φ = 0 := by
  have : F.PreservesZeroMorphisms := inferInstance
  exact F.map_eq_zero_iff

/-- Up to isomorphism, a homomorphism from any group to `F X` comes from an arrow to `X`. -/
theorem exists_fac {X K : GrpConj.{u}} (k : K ⟶ F.obj X) :
    ∃ (L : GrpConj.{u}) (ψ : L ⟶ X) (ε : K ≅ F.obj L), k = ε.hom ≫ F.map ψ := by
  let ε := F.objObjPreimageIso K
  exact ⟨F.objPreimage K, F.preimage (ε.hom ≫ k), ε.symm, by simp⟩

/-- If the arrows `φ j` from `X` are jointly cancellable against 0, the only element of `F X` that
is trivial under all the `F (φ j)` is 1. -/
theorem eq_one_of_forall {X : GrpConj.{u}} {ι : Type*} {Y : ι → GrpConj.{u}} (φ : ∀ j, X ⟶ Y j)
    (hφ : ∀ (L : GrpConj.{u}) (ψ : L ⟶ X), (∀ j, ψ ≫ φ j = 0) → ψ = 0)
    (t : F.obj X) (ht : ∀ j, rep (F.map (φ j)) t = 1) : t = 1 := by
  let K : GrpConj.{u} := of (Subgroup.zpowers t)
  let k : K →* F.obj X := (Subgroup.zpowers t).subtype
  have hk : ∀ j, cls k ≫ F.map (φ j) = 0 := by
    intro j
    rw [← cls_rep (F.map (φ j)), cls_comp, cls_eq_zero_iff]
    rintro ⟨_, m, rfl⟩
    change rep (F.map (φ j)) (t ^ m) = 1
    rw [map_zpow, ht, one_zpow]
  obtain ⟨L, ψ, ε, h⟩ := exists_fac F (cls k)
  have hψ : ψ = 0 := hφ L ψ fun j => (map_eq_zero_iff F).1 (by
    have := hk j
    rw [h, Category.assoc, ← F.map_comp] at this
    rw [← cancel_epi ε.hom, this, Limits.comp_zero])
  rw [hψ, F.map_zero, Limits.comp_zero, cls_eq_zero_iff] at h
  exact h ⟨t, Subgroup.mem_zpowers t⟩

/-- `F` sends the commutative groups to commutative groups. -/
theorem map_comm {X : GrpConj.{u}} (hX : ∀ a b : X, a * b = b * a) (a b : F.obj X) :
    a * b = b * a := by
  let XX : GrpConj.{u} := of (X × X)
  let l : X →* XX := MonoidHom.inl X X
  let r : X →* XX := MonoidHom.inr X X
  let q₁ : XX →* X := MonoidHom.fst X X
  let q₂ : XX →* X := MonoidHom.snd X X
  let m : XX →* X :=
    { toFun := fun x => x.1 * x.2
      map_one' := mul_one 1
      map_mul' := fun x y => by
        change x.1 * y.1 * (x.2 * y.2) = x.1 * x.2 * (y.1 * y.2)
        rw [mul_assoc, mul_assoc, ← mul_assoc y.1, hX y.1, mul_assoc] }
  let q : ∀ j : Bool, XX ⟶ X := fun j => if j then cls q₁ else cls q₂
  have hq : ∀ (L : GrpConj.{u}) (ψ : L ⟶ XX), (∀ j, ψ ≫ q j = 0) → ψ = 0 := by
    intro L ψ h
    have h₁ : ψ ≫ cls q₁ = 0 := h true
    have h₂ : ψ ≫ cls q₂ = 0 := h false
    rw [← cls_rep ψ, cls_comp, cls_eq_zero_iff] at h₁ h₂
    exact eq_zero_iff.2 fun x => Prod.ext (h₁ x) (h₂ x)
  let L := rep (F.map (cls l))
  let R := rep (F.map (cls r))
  -- the image of `X × 1` commutes with the image of `1 × X`
  have hLR : ∀ a b, L a * R b = R b * L a := by
    intro a b
    rw [← mul_inv_eq_one, mul_inv_rev, ← mul_assoc]
    have hz₁ : ∀ x, rep (F.map (cls q₁)) (R x) = 1 := by
      have : F.map (cls r) ≫ F.map (cls q₁) = 0 := by
        rw [← F.map_comp, map_eq_zero_iff, cls_comp, cls_eq_zero_iff]
        exact fun _ => rfl
      rw [← cls_rep (F.map (cls r)), ← cls_rep (F.map (cls q₁)), cls_comp, cls_eq_zero_iff] at this
      exact this
    have hz₂ : ∀ x, rep (F.map (cls q₂)) (L x) = 1 := by
      have : F.map (cls l) ≫ F.map (cls q₂) = 0 := by
        rw [← F.map_comp, map_eq_zero_iff, cls_comp, cls_eq_zero_iff]
        exact fun _ => rfl
      rw [← cls_rep (F.map (cls l)), ← cls_rep (F.map (cls q₂)), cls_comp, cls_eq_zero_iff] at this
      exact this
    refine eq_one_of_forall F q hq _ fun j => ?_
    cases j
    · change rep (F.map (cls q₂)) _ = 1
      simp [hz₂]
    · change rep (F.map (cls q₁)) _ = 1
      simp [hz₁]
  let M := rep (F.map (cls m))
  have hML : ∃ c, ∀ x, x = c * M (L x) * c⁻¹ := by
    have : F.map (cls l) ≫ F.map (cls m) = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_id, cls_comp, ← cls_id]
      congr 2
      ext x
      exact mul_one x
    rw [← cls_rep (F.map (cls l)), ← cls_rep (F.map (cls m)), cls_comp, ← cls_id,
      cls_eq_iff] at this
    exact this
  have hMR : ∃ c, ∀ x, x = c * M (R x) * c⁻¹ := by
    have : F.map (cls r) ≫ F.map (cls m) = 𝟙 _ := by
      rw [← F.map_comp, ← F.map_id, cls_comp, ← cls_id]
      congr 2
      ext x
      exact one_mul x
    rw [← cls_rep (F.map (cls r)), ← cls_rep (F.map (cls m)), cls_comp, ← cls_id,
      cls_eq_iff] at this
    exact this
  obtain ⟨c, hc⟩ := hML
  obtain ⟨d, hd⟩ := hMR
  have hc' : ∀ y, M (L (c * y * c⁻¹)) = y := fun y => by
    have := hc (c * y * c⁻¹)
    simpa using this.symm
  have hd' : ∀ y, M (R (d * y * d⁻¹)) = y := fun y => by
    have := hd (d * y * d⁻¹)
    simpa using this.symm
  rw [← hc' a, ← hd' b, ← map_mul, hLR, map_mul]

section Extension

variable (G : GrpConj.{u})

/-- `ℤ[G]`, as an object. -/
noncomputable abbrev regObj : GrpConj.{u} := of (Reg G)

/-- `ℤ[G] ⋊ G`, as an object. -/
noncomputable abbrev wrObj : GrpConj.{u} := of (Wr G)

/-- The inclusion of `ℤ[G]` in `ℤ[G] ⋊ G`. -/
noncomputable abbrev incl : regObj G →* wrObj G := SemidirectProduct.inl

/-- The projection of `ℤ[G] ⋊ G` to `G`. -/
noncomputable abbrev proj : wrObj G →* G := SemidirectProduct.rightHom

/-- The translation of `ℤ[G]` by `g`. -/
noncomputable abbrev trans (g : G) : regObj G →* regObj G := (regAction G g).toMonoidHom

theorem incl_proj : cls (incl G) ≫ cls (proj G) = 0 := by
  rw [cls_comp, cls_eq_zero_iff]
  exact fun _ => rfl

/-- The homomorphism `F(ℤ[G]) → F(ℤ[G] ⋊ G)`, chosen in its class. -/
noncomputable abbrev fIncl : F.obj (regObj G) →* F.obj (wrObj G) := rep (F.map (cls (incl G)))

/-- The homomorphism `F(ℤ[G] ⋊ G) → F(G)`, chosen in its class. -/
noncomputable abbrev fProj : F.obj (wrObj G) →* F.obj G := rep (F.map (cls (proj G)))

/-- The automorphism of `F(ℤ[G])` given by the translation by `g`. -/
noncomputable abbrev fTrans (g : G) : F.obj (regObj G) →* F.obj (regObj G) :=
  rep (F.map (cls (trans G g)))

theorem regObj_comm (a b : F.obj (regObj G)) : a * b = b * a :=
  map_comm F (fun a b => mul_comm (G := Reg G) a b) a b

theorem fProj_fIncl (x : F.obj (regObj G)) : fProj F G (fIncl F G x) = 1 := by
  have h : F.map (cls (incl G)) ≫ F.map (cls (proj G)) = 0 := by
    rw [← F.map_comp, incl_proj, F.map_zero]
  rw [← cls_rep (F.map (cls (incl G))), ← cls_rep (F.map (cls (proj G))), cls_comp,
    cls_eq_zero_iff] at h
  exact h x

theorem fIncl_injective : Function.Injective (fIncl F G) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine eq_one_of_forall F (fun _ : Unit => cls (incl G)) (fun L ψ h => ?_) x fun _ => hx
  have h₁ := h ()
  rw [← cls_rep ψ, cls_comp, cls_eq_zero_iff] at h₁
  exact eq_zero_iff.2 fun t => SemidirectProduct.inl_injective (h₁ t)

omit [F.IsEquivalence] in
theorem fProj_surjective : Function.Surjective (fProj F G) := by
  let s : G →* wrObj G := SemidirectProduct.inr
  have h : F.map (cls s) ≫ F.map (cls (proj G)) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id, cls_comp, ← cls_id]
    exact congr_arg (fun f => F.map (cls f)) SemidirectProduct.rightHom_comp_inr
  rw [← cls_rep (F.map (cls s)), ← cls_rep (F.map (cls (proj G))), cls_comp, ← cls_id,
    cls_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  intro y
  refine ⟨rep (F.map (cls s)) (c * y * c⁻¹), ?_⟩
  have := hc (c * y * c⁻¹)
  simpa using this.symm

theorem exists_of_fProj_eq_one {e : F.obj (wrObj G)} (he : fProj F G e = 1) :
    ∃ x, fIncl F G x = e := by
  let K : GrpConj.{u} := of (fProj F G).ker
  let k : K →* F.obj (wrObj G) := (fProj F G).ker.subtype
  obtain ⟨L, ψ, ε, h⟩ := exists_fac F (cls k)
  have hψ : ψ ≫ cls (proj G) = 0 := (map_eq_zero_iff F).1 (by
    rw [← cancel_epi ε.hom, F.map_comp, ← Category.assoc, ← h, Limits.comp_zero,
      ← cls_rep (F.map (cls (proj G))), cls_comp, cls_eq_zero_iff]
    exact fun t => t.property)
  rw [← cls_rep ψ, cls_comp, cls_eq_zero_iff] at hψ
  let l : L →* regObj G :=
    { toFun := fun t => (rep ψ t).left
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by
        have ha : (rep ψ a).right = 1 := hψ a
        rw [map_mul, SemidirectProduct.mul_left, ha, map_one, MulAut.one_apply] }
  have hl : ψ = cls l ≫ cls (incl G) := by
    rw [cls_comp]
    nth_rw 1 [← cls_rep ψ]
    congr 1
    refine MonoidHom.ext fun t => ?_
    exact SemidirectProduct.ext (x := (rep ψ t : Wr G)) (y := SemidirectProduct.inl (rep ψ t).left)
      rfl (hψ t)
  rw [hl, F.map_comp, ← Category.assoc, ← cls_rep (ε.hom ≫ F.map (cls l)),
    ← cls_rep (F.map (cls (incl G))), cls_comp, eq_comm, cls_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  let t : K := ⟨c * e * c⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, he, mul_one, ← map_mul, mul_inv_cancel, map_one]⟩
  refine ⟨rep (ε.hom ≫ F.map (cls l)) t, ?_⟩
  have h₁ : c * e * c⁻¹ = c * fIncl F G (rep (ε.hom ≫ F.map (cls l)) t) * c⁻¹ := hc t
  simpa using h₁.symm

theorem fProj_eq_one_of_commute {c : F.obj (wrObj G)}
    (hc : ∀ x, c * fIncl F G x = fIncl F G x * c) : fProj F G c = 1 := by
  let Z := Subgroup.zpowers c
  let K : GrpConj.{u} := of (F.obj (regObj G) × Z)
  have hcomm : ∀ x (t : Z), Commute (fIncl F G x) (Z.subtype t) := by
    rintro x ⟨_, m, rfl⟩
    exact ((show Commute c (fIncl F G x) from hc x).symm).zpow_right m
  let k : K →* F.obj (wrObj G) := MonoidHom.noncommCoprod (fIncl F G) Z.subtype hcomm
  have hK : ∀ a b : K, a * b = b * a := by
    rintro ⟨a, s, m, rfl⟩ ⟨b, t, n, rfl⟩
    refine Prod.ext (regObj_comm F G a b) (Subtype.ext ?_)
    exact (Commute.refl c).zpow_zpow m n
  let j : F.obj (regObj G) →* K := MonoidHom.inl _ _
  have hjk : cls j ≫ cls k = F.map (cls (incl G)) := by
    rw [cls_comp, ← cls_rep (F.map (cls (incl G)))]
    congr 1
    ext x
    exact (congr_arg (fIncl F G x * ·) (map_one Z.subtype)).trans (mul_one _)
  obtain ⟨L, ψ, ε, h⟩ := exists_fac F (cls k)
  have hL : ∀ a b : L, a * b = b * a :=
    comm_of_iso (F.asEquivalence.unitIso.app L ≪≫ F.inv.mapIso ε.symm) (map_comm F.inv hK)
  let l := F.preimage (cls j ≫ ε.hom)
  have hl : l ≫ ψ = cls (incl G) := F.map_injective (by
    rw [F.map_comp, F.map_preimage, Category.assoc, ← h, hjk])
  rw [← cls_rep l, ← cls_rep ψ, cls_comp, eq_comm, cls_eq_iff] at hl
  obtain ⟨d, hd⟩ := hl
  have hψ : ψ ≫ cls (proj G) = 0 := by
    rw [← cls_rep ψ, cls_comp, cls_eq_zero_iff]
    intro t
    have h₁ : (d⁻¹ * rep ψ t * d : Wr G).right = 1 := right_eq_one_of_commute fun x => by
      have h₂ : rep ψ t * (d * incl G x * d⁻¹) = (d * incl G x * d⁻¹) * rep ψ t := by
        rw [← hd x, MonoidHom.comp_apply, ← map_mul, hL, map_mul]
      calc d⁻¹ * rep ψ t * d * incl G x
          = d⁻¹ * (rep ψ t * (d * incl G x * d⁻¹)) * d := by group
        _ = incl G x * (d⁻¹ * rep ψ t * d) := by rw [h₂]; group
    have h₃ : proj G (d⁻¹ * rep ψ t * d) = 1 := h₁
    rw [map_mul, map_mul, map_inv] at h₃
    have h₄ := congr_arg (fun y => proj G d * y * (proj G d)⁻¹) h₃
    simpa [mul_assoc] using h₄
  have hz : cls k ≫ F.map (cls (proj G)) = 0 := by
    rw [h, Category.assoc, ← F.map_comp, hψ, F.map_zero, Limits.comp_zero]
  rw [← cls_rep (F.map (cls (proj G))), cls_comp, cls_eq_zero_iff] at hz
  have h₄ := hz (1, ⟨c, Subgroup.mem_zpowers c⟩)
  have h₅ : k (1, ⟨c, Subgroup.mem_zpowers c⟩) = c :=
    (congr_arg (· * c) (map_one (fIncl F G))).trans (one_mul c)
  rw [MonoidHom.comp_apply, h₅] at h₄
  exact h₄

omit [F.IsEquivalence] in
/-- For `g : G`, an element of `F(ℤ[G] ⋊ G)` that acts on `F(ℤ[G])` as the translation by `g`. -/
theorem exists_lift (g : G) :
    ∃ e : F.obj (wrObj G), ∀ x, fIncl F G (fTrans F G g x) = e * fIncl F G x * e⁻¹ := by
  have h : F.map (cls (incl G)) = F.map (cls (trans G g)) ≫ F.map (cls (incl G)) := by
    rw [← F.map_comp, cls_comp]
    congr 1
    exact cls_eq_iff.2
      ⟨SemidirectProduct.inr g, fun x => (conj_inl (SemidirectProduct.inr g) x).symm⟩
  rw [← cls_rep (F.map (cls (incl G))), ← cls_rep (F.map (cls (trans G g))), cls_comp,
    cls_eq_iff] at h
  exact h

/-- Two elements of `F(ℤ[G] ⋊ G)` with the same action on `F(ℤ[G])` have the same image in
`F(G)`. -/
theorem fProj_eq_of_conj_eq {e e' : F.obj (wrObj G)}
    (h : ∀ x, e * fIncl F G x * e⁻¹ = e' * fIncl F G x * e'⁻¹) :
    fProj F G e = fProj F G e' := by
  have h₁ : fProj F G (e'⁻¹ * e) = 1 := fProj_eq_one_of_commute F G fun x => by
    calc e'⁻¹ * e * fIncl F G x = e'⁻¹ * (e * fIncl F G x * e⁻¹) * e := by group
      _ = fIncl F G x * (e'⁻¹ * e) := by rw [h]; group
  rw [map_mul, map_inv, inv_mul_eq_one] at h₁
  exact h₁.symm

theorem fTrans_mul (g h : G) (x : F.obj (regObj G)) :
    fTrans F G (g * h) x = fTrans F G g (fTrans F G h x) := by
  have h₁ : F.map (cls (trans G (g * h))) =
      F.map (cls (trans G h)) ≫ F.map (cls (trans G g)) := by
    rw [← F.map_comp, cls_comp]
    congr 2
    refine MonoidHom.ext fun x => ?_
    exact DFunLike.congr_fun (map_mul (regAction G) g h) x
  rw [← cls_rep (F.map (cls (trans G (g * h)))), ← cls_rep (F.map (cls (trans G g))),
    ← cls_rep (F.map (cls (trans G h))), cls_comp] at h₁
  exact DFunLike.congr_fun (cls_injective (regObj_comm F G) h₁) x

/-- The homomorphism `G → F(G)`: the image of `g` is the image of the elements of
`F(ℤ[G] ⋊ G)` that act on `F(ℤ[G])` as the translation by `g`. -/
noncomputable def theta : G →* F.obj G :=
  MonoidHom.mk' (fun g => fProj F G (exists_lift F G g).choose) fun g h => by
    rw [← map_mul]
    refine fProj_eq_of_conj_eq F G fun x => ?_
    rw [← (exists_lift F G (g * h)).choose_spec, fTrans_mul, (exists_lift F G g).choose_spec,
      (exists_lift F G h).choose_spec]
    group

theorem theta_eq {g : G} {e : F.obj (wrObj G)}
    (h : ∀ x, fIncl F G (fTrans F G g x) = e * fIncl F G x * e⁻¹) :
    theta F G g = fProj F G e :=
  fProj_eq_of_conj_eq F G fun x => by rw [← h, ← (exists_lift F G g).choose_spec]

theorem fTrans_injective {g h : G} (H : ∀ x, fTrans F G g x = fTrans F G h x) : g = h := by
  have h₁ : F.map (cls (trans G g)) = F.map (cls (trans G h)) := by
    rw [← cls_rep (F.map (cls (trans G g))), ← cls_rep (F.map (cls (trans G h)))]
    exact congr_arg cls (MonoidHom.ext H)
  have h₂ := cls_injective (Y := regObj G) (fun a b => mul_comm (G := Reg G) a b)
    (F.map_injective h₁)
  have h₃ : regAction G g (delta 1) = regAction G h (delta 1) := DFunLike.congr_fun h₂ (delta 1)
  rw [regAction_delta, regAction_delta, mul_one, mul_one] at h₃
  exact delta_zpow_injective one_ne_zero (by rw [h₃])

theorem theta_injective : Function.Injective (theta F G) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨e, he⟩ := exists_lift F G g
  rw [theta_eq F G he] at hg
  obtain ⟨y, rfl⟩ := exists_of_fProj_eq_one F G hg
  refine fTrans_injective F G fun x => fIncl_injective F G ?_
  obtain ⟨d, hd⟩ := exists_lift F G 1
  have h₁ : ∀ x, fTrans F G 1 x = x := by
    have h : F.map (cls (trans G 1)) = 𝟙 _ := by
      rw [← F.map_id, ← cls_id]
      congr 2
      refine MonoidHom.ext fun x => ?_
      exact DFunLike.congr_fun (map_one (regAction G)) x
    rw [← cls_rep (F.map (cls (trans G 1))), ← cls_id] at h
    exact DFunLike.congr_fun (cls_injective (regObj_comm F G) h)
  rw [he, h₁, ← map_mul, regObj_comm F G y x, map_mul, mul_inv_cancel_right]

/-- Every element of `F(ℤ[G] ⋊ G)` acts on `F(ℤ[G])` as the translation by some `g : G`. -/
theorem exists_trans (e : F.obj (wrObj G)) :
    ∃ g, ∀ x, fIncl F G (fTrans F G g x) = e * fIncl F G x * e⁻¹ := by
  have hex : ∀ x, ∃ y, fIncl F G y = e * fIncl F G x * e⁻¹ := fun x =>
    exists_of_fProj_eq_one F G (by
      rw [map_mul, map_mul, fProj_fIncl, mul_one, ← map_mul, mul_inv_cancel, map_one])
  choose b hb using hex
  let B : F.obj (regObj G) →* F.obj (regObj G) := MonoidHom.mk' b fun x y =>
    fIncl_injective F G (by rw [map_mul, hb, hb, hb, map_mul]; group)
  let β := F.preimage (cls B)
  have h : cls (incl G) = β ≫ cls (incl G) := F.map_injective (by
    rw [F.map_comp, F.map_preimage, ← cls_rep (F.map (cls (incl G))), cls_comp]
    exact cls_eq_iff.2 ⟨e, hb⟩)
  rw [← cls_rep β, cls_comp, cls_eq_iff] at h
  obtain ⟨d, hd⟩ := h
  refine ⟨SemidirectProduct.right d, fun x => ?_⟩
  have h₁ : rep β = trans G (SemidirectProduct.right d) := by
    refine MonoidHom.ext fun x => ?_
    exact SemidirectProduct.inl_injective ((hd x).trans (conj_inl d x))
  have h₂ : fTrans F G (SemidirectProduct.right d) = B := by
    apply cls_injective (regObj_comm F G)
    rw [cls_rep, ← h₁, cls_rep, F.map_preimage]
  rw [h₂]
  exact hb x

theorem theta_surjective : Function.Surjective (theta F G) := by
  intro y
  obtain ⟨e, rfl⟩ := fProj_surjective F G y
  obtain ⟨g, hg⟩ := exists_trans F G e
  exact ⟨g, theta_eq F G hg⟩

end Extension

theorem theta_naturality {G H : GrpConj.{u}} (f : G →* H) :
    cls f ≫ cls (theta F H) = cls (theta F G) ≫ F.map (cls f) := by
  let f₁ : regObj G →* regObj H := regMap f
  let f₂ : wrObj G →* wrObj H := wrMap f
  let T₁ := rep (F.map (cls f₁))
  let T₂ := rep (F.map (cls f₂))
  have h₁ : ∃ u, ∀ x, T₂ (fIncl F G x) = u * fIncl F H (T₁ x) * u⁻¹ := by
    have : F.map (cls f₁) ≫ F.map (cls (incl H)) = F.map (cls (incl G)) ≫ F.map (cls f₂) := by
      rw [← F.map_comp, ← F.map_comp, cls_comp, cls_comp]
      congr 2
      refine MonoidHom.ext fun x => ?_
      exact (wrMap_inl f x).symm
    rw [← cls_rep (F.map (cls f₁)), ← cls_rep (F.map (cls (incl H))),
      ← cls_rep (F.map (cls (incl G))), ← cls_rep (F.map (cls f₂)), cls_comp, cls_comp,
      cls_eq_iff] at this
    exact this
  have h₂ : ∃ v, ∀ e, rep (F.map (cls f)) (fProj F G e) = v * fProj F H (T₂ e) * v⁻¹ := by
    have : F.map (cls f₂) ≫ F.map (cls (proj H)) = F.map (cls (proj G)) ≫ F.map (cls f) := by
      rw [← F.map_comp, ← F.map_comp, cls_comp, cls_comp]
      rfl
    rw [← cls_rep (F.map (cls f₂)), ← cls_rep (F.map (cls (proj H))),
      ← cls_rep (F.map (cls (proj G))), ← cls_rep (F.map (cls f)), cls_comp, cls_comp,
      cls_eq_iff] at this
    exact this
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  have h₃ : ∀ (g : G) x, T₁ (fTrans F G g x) = fTrans F H (f g) (T₁ x) := by
    intro g
    have : F.map (cls (trans G g)) ≫ F.map (cls f₁) =
        F.map (cls f₁) ≫ F.map (cls (trans H (f g))) := by
      rw [← F.map_comp, ← F.map_comp, cls_comp, cls_comp]
      congr 2
      refine MonoidHom.ext fun x => ?_
      exact regMap_regAction f g x
    rw [← cls_rep (F.map (cls (trans G g))), ← cls_rep (F.map (cls f₁)),
      ← cls_rep (F.map (cls (trans H (f g)))), cls_comp, cls_comp] at this
    exact DFunLike.congr_fun (cls_injective (regObj_comm F H) this)
  -- `u⁻¹ T₂(e) u` acts on `F(ℤ[H])` as the translation by `f g`
  have h₄ : ∀ (g : G) (e : F.obj (wrObj G)),
      (∀ x, fIncl F G (fTrans F G g x) = e * fIncl F G x * e⁻¹) →
        theta F H (f g) = fProj F H (u⁻¹ * T₂ e * u) := by
    intro g e he
    obtain ⟨k, hk⟩ := exists_trans F H (u⁻¹ * T₂ e * u)
    have h₅ : ∀ x, fTrans F H k (T₁ x) = fTrans F H (f g) (T₁ x) := fun x => by
      apply fIncl_injective F H
      rw [hk, ← h₃]
      calc u⁻¹ * T₂ e * u * fIncl F H (T₁ x) * (u⁻¹ * T₂ e * u)⁻¹
          = u⁻¹ * (T₂ e * (u * fIncl F H (T₁ x) * u⁻¹) * (T₂ e)⁻¹) * u := by group
        _ = fIncl F H (T₁ (fTrans F G g x)) := by
          rw [← hu, ← map_inv, ← map_mul, ← map_mul, ← he, hu]
          group
    have h₆ : k = f g := by
      have h : F.map (cls f₁) ≫ F.map (cls (trans H k)) =
          F.map (cls f₁) ≫ F.map (cls (trans H (f g))) := by
        rw [← cls_rep (F.map (cls f₁)), ← cls_rep (F.map (cls (trans H k))),
          ← cls_rep (F.map (cls (trans H (f g)))), cls_comp, cls_comp]
        exact congr_arg cls (MonoidHom.ext h₅)
      rw [← F.map_comp, ← F.map_comp] at h
      have h₇ := cls_injective (Y := regObj H) (fun a b => mul_comm (G := Reg H) a b)
        (F.map_injective h)
      have h₈ : regAction H k (regMap f (delta 1)) = regAction H (f g) (regMap f (delta 1)) :=
        DFunLike.congr_fun h₇ (delta 1)
      rw [regMap_delta, regAction_delta, regAction_delta, map_one, mul_one, mul_one] at h₈
      exact delta_zpow_injective one_ne_zero (by rw [h₈])
    rw [← h₆]
    exact theta_eq F H hk
  rw [← cls_rep (F.map (cls f)), cls_comp, cls_comp, cls_eq_iff]
  refine ⟨v * fProj F H u, fun g => ?_⟩
  obtain ⟨e, he⟩ := exists_lift F G g
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, theta_eq F G he, hv, h₄ g e he, map_mul, map_mul,
    map_inv]
  group

/-- A bijective homomorphism gives an isomorphism. -/
noncomputable def isoOfBijective {X Y : GrpConj.{u}} (f : X →* Y) (hf : Function.Bijective f) :
    X ≅ Y where
  hom := cls f
  inv := cls (MulEquiv.ofBijective f hf).symm.toMonoidHom
  hom_inv_id := congr_arg cls (MonoidHom.ext (MulEquiv.ofBijective f hf).symm_apply_apply)
  inv_hom_id := congr_arg cls (MonoidHom.ext (MulEquiv.ofBijective f hf).apply_symm_apply)

/-- **Theorem 2.1, existence**, for the groups of a universe: a self-equivalence of the category
of groups and conjugacy classes of homomorphisms is isomorphic to the identity. -/
noncomputable def isoOfIsEquivalence : 𝟭 GrpConj.{u} ≅ F :=
  NatIso.ofComponents
    (fun G => isoOfBijective (theta F G) ⟨theta_injective F G, theta_surjective F G⟩) (by
      intro G H φ
      have := theta_naturality F (rep φ)
      rw [cls_rep] at this
      exact this)

/-- **Theorem 2.1, first statement**, for the groups of a universe: every self-equivalence of the
category of groups and conjugacy classes of homomorphisms is isomorphic to the identity functor,
by exactly one isomorphism. -/
theorem nonempty_unique_iso : Nonempty (Unique (𝟭 GrpConj.{u} ≅ F)) :=
  have := subsingleton_iso F
  ⟨uniqueOfSubsingleton (isoOfIsEquivalence F)⟩

end Equivalences

end Literature.Alderliefste2612_06495
