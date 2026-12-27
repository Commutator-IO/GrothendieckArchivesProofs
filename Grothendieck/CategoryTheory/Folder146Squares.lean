/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Presentations
public import Grothendieck.CategoryTheory.Folder146TorsorGroupoid
import Grothendieck.Attr

/-!
# Folder 146, pages 115 and 116: generators and relations for the groupoid of the twists

For a graph `G` with a finite set `A` of edges, the pages describe a groupoid whose objects are the
elements of a product `ε` of sets with two elements, one for each edge. On page 12 it was the
groupoid `𝓔(ε)` of the extension `0 → ℤ^A → ℤ^A → (ℤ/2)^A → 0`, the first map being the
multiplication by `2`. Page 115 gives generators `u_{α,ξ}`, one for each family of signs `α`, and
their relations, with a cocycle `n(α, β)`. Then, in order not to use the operation of `ℤ^A`, it
takes only the generators `u_{a,ξ} : ξ → σ_a ξ`, one for each edge, with the relations (1), that the
squares commute, and (2), that the loops `v^a_ξ = u_{a,σ_a ξ} u_{a,ξ}` at `ξ` commute. Page 116 says
that the groupoid obtained is the one wanted. This is proved here.

The groupoid is taken in the algebraic form of page 12, which is `TorsorGroupoid`. The paths
`u_{α,ξ}(t)` by which page 115 defines the generators in a space are not treated. The set `ε` is any
torsor under `(ℤ/2)^A`, and `σ_a` is the operation of the element that is `1` at `a` and `0`
elsewhere.

The relation (2) is a consequence of (1): see `loops_comm`.

## Main results

* `TorsorGroupoid.uSign`, `uSign_comp`: page 115, the generators `u_{α,ξ}` and the cocycle;
* `SquareGroupoid`: the groupoid with the generators `u_{a,ξ}` and the relations (1), (2);
* `loops_comm`: in any groupoid, (1) implies (2);
* `pushSum_origin`: page 14, the map `ℤ^S → ℤ^I × ℤ` of the graph with one inner edge;
* `SquareGroupoid.toTorsor`, `toTorsor_obj_bijective`, `isEquivalence_toTorsor`: page 116.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Grothendieck.Folder146

open Folder142 TorsorGroupoid

variable {A : Type u}

/-! ### The generators `u_{α,ξ}` -/

namespace TorsorGroupoid

variable {X : Type v} [AddTorsor (A → ZMod 2) X]

/-- The family of the integers `0` and `1` of given classes modulo `2`. -/
def signLift (α : A → ZMod 2) : A → ℤ := fun a => ((α a).val : ℤ)

theorem modTwo_signLift (α : A → ZMod 2) : modTwo A (signLift α) = α := by
  funext a
  change (((α a).val : ℤ) : ZMod 2) = α a
  rw [Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]

/-- **146, page 115.** The arrow `u_{α,ξ} : ξ → α ξ`. The family of signs is written additively. -/
@[montpellier "146, 115"]
def uSign (α : A → ZMod 2) (ξ : X) :
    (⟨ξ⟩ : TorsorGroupoid (modTwo A) X) ⟶ ⟨α +ᵥ ξ⟩ :=
  mkHom (signLift α) (by rw [modTwo_signLift, vadd_vsub])

/-- **146, page 115.** The cocycle: `n(α, β)_a` is `1` if `α_a` and `β_a` are both `-1`, and `0`
otherwise. -/
@[montpellier "146, 115"]
def signCocycle (α β : A → ZMod 2) : A → ℤ := fun a => if α a = 1 ∧ β a = 1 then 1 else 0

/-- The loop at `ξ` given by an element `n` of `ℤ^A`, embedded in `ℤ^A` by the multiplication by
`2`. -/
@[montpellier "146, 115"]
def twist (n : A → ℤ) (x : TorsorGroupoid (modTwo A) X) : x ⟶ x :=
  mkHom (2 • n) (by
    rw [vsub_self]
    funext a
    change ((2 • n a : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_eq_zero_iff_even, two_nsmul]
    exact ⟨_, rfl⟩)

/-- **146, page 115.** The relations between the `u_{α,ξ}`: following `u_{α,ξ}` by `u_{β,αξ}` is
following the twist `n(α, β)` by `u_{αβ,ξ}`. -/
@[montpellier "146, 115"]
theorem uSign_comp (α β : A → ZMod 2) (ξ : X) :
    val (uSign α ξ ≫ uSign β (α +ᵥ ξ)) =
      val (twist (signCocycle α β) ⟨ξ⟩ ≫ uSign (β + α) ξ) := by
  funext a
  have h : ∀ x y : ZMod 2, ((x.val : ℤ) + (y.val : ℤ)) =
      2 • (if x = 1 ∧ y = 1 then (1 : ℤ) else 0) + ((y + x).val : ℤ) := by decide
  exact h (α a) (β a)

end TorsorGroupoid

/-! ### The generators `u_{a,ξ}` -/

section Presentation

variable (A) [DecidableEq A] (X : Type u) [AddTorsor (A → ZMod 2) X]

/-- **146, page 115.** The operation `σ_a` on the set `ε`. -/
@[montpellier "146, 115"]
def sigma {A : Type u} [DecidableEq A] {X : Type u} [AddTorsor (A → ZMod 2) X] (a : A) (ξ : X) :
    X := (Pi.single a 1 : A → ZMod 2) +ᵥ ξ

/-- The elements of `ε`, as vertices. -/
@[nolint unusedArguments]
structure SquareVertex (A : Type u) (X : Type u) where
  /-- the element of `ε` -/
  pt : X

/-- The generators `u_{a,ξ} : ξ → σ_a ξ`. The end is written `ξ'`, with `ξ' = σ_a ξ`. -/
@[montpellier "146, 115"]
inductive SquareArc : SquareVertex A X → SquareVertex A X → Type u
  | u (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ) : SquareArc ⟨ξ⟩ ⟨ξ'⟩

instance : Quiver (SquareVertex A X) := ⟨SquareArc A X⟩

variable {A X} in
/-- The generator `u_{a,ξ}` in the free groupoid. -/
def freeU (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ) :
    (Quiver.FreeGroupoid.of (SquareVertex A X)).obj ⟨ξ⟩ ⟶
      (Quiver.FreeGroupoid.of (SquareVertex A X)).obj ⟨ξ'⟩ :=
  (Quiver.FreeGroupoid.of (SquareVertex A X)).map
    (SquareArc.u a ξ ξ' h : SquareVertex.mk (A := A) ξ ⟶ ⟨ξ'⟩)

/-- The relations (1), the squares, and (2), the commutation of the loops. -/
@[montpellier "146, 115–116"]
inductive SquareRel : HomRel (Quiver.FreeGroupoid (SquareVertex A X))
  | square (a b : A) (ξ ξa ξb ξab : X) (ha : ξa = sigma a ξ) (hab : ξab = sigma b ξa)
      (hb : ξb = sigma b ξ) (hba : ξab = sigma a ξb) :
      SquareRel (freeU a ξ ξa ha ≫ freeU b ξa ξab hab) (freeU b ξ ξb hb ≫ freeU a ξb ξab hba)
  | loops (a b : A) (ξ ξa ξb : X) (ha : ξa = sigma a ξ) (ha' : ξ = sigma a ξa)
      (hb : ξb = sigma b ξ) (hb' : ξ = sigma b ξb) :
      SquareRel ((freeU a ξ ξa ha ≫ freeU a ξa ξ ha') ≫ freeU b ξ ξb hb ≫ freeU b ξb ξ hb')
        ((freeU b ξ ξb hb ≫ freeU b ξb ξ hb') ≫ freeU a ξ ξa ha ≫ freeU a ξa ξ ha')

/-- **146, page 116.** The groupoid with the set of objects `ε`, the generators `u_{a,ξ}` and the
relations (1) and (2). -/
@[montpellier "146, 116"]
abbrev SquareGroupoid := PresentedGroupoid (SquareRel A X)

end Presentation

section Loops

variable [DecidableEq A] {X : Type u} [AddTorsor (A → ZMod 2) X]

theorem sigma_comm (a b : A) (ξ : X) : sigma a (sigma b ξ) = sigma b (sigma a ξ) :=
  vadd_comm _ _ _

theorem sigma_sigma (a : A) (ξ : X) : sigma a (sigma a ξ) = ξ := by
  rw [sigma, sigma, vadd_vadd, ← Pi.single_add]
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, Pi.single_zero, zero_vadd]

/-- In a groupoid, the relation (1) alone implies the relation (2). -/
theorem loops_comm {C : Type w} [Groupoid.{v} C] (o : X → C)
    (U : ∀ (a : A) (ξ ξ' : X), ξ' = sigma a ξ → (o ξ ⟶ o ξ'))
    (H : ∀ (a b : A) (ξ ξa ξb ξab : X) (ha : ξa = sigma a ξ) (hab : ξab = sigma b ξa)
      (hb : ξb = sigma b ξ) (hba : ξab = sigma a ξb),
      U a ξ ξa ha ≫ U b ξa ξab hab = U b ξ ξb hb ≫ U a ξb ξab hba)
    (a b : A) (ξ ξa ξb : X) (ha : ξa = sigma a ξ) (ha' : ξ = sigma a ξa) (hb : ξb = sigma b ξ)
    (hb' : ξ = sigma b ξb) :
    (U a ξ ξa ha ≫ U a ξa ξ ha') ≫ U b ξ ξb hb ≫ U b ξb ξ hb' =
      (U b ξ ξb hb ≫ U b ξb ξ hb') ≫ U a ξ ξa ha ≫ U a ξa ξ ha' := by
  have e₁ : sigma b ξa = sigma a ξb := by rw [ha, hb, sigma_comm]
  have e₂ : ξa = sigma b (sigma b ξa) := (sigma_sigma _ _).symm
  have h₁ := H a b ξa ξ (sigma b ξa) ξb ha' hb rfl (by rw [e₁, sigma_sigma])
  have h₂ := H a b (sigma b ξa) ξb ξa ξ (by rw [e₁, sigma_sigma]) hb' e₂ ha'
  have h₃ := H a b ξ ξa ξb (sigma b ξa) ha rfl hb e₁
  have h₄ := H a b ξb (sigma b ξa) ξ ξa e₁ e₂ hb' ha
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, reassoc_of% h₄]

end Loops

/-! ### The comparison -/

namespace SquareGroupoid

open PresentedGroupoid

variable [DecidableEq A] {X : Type u} [AddTorsor (A → ZMod 2) X]

/-- The generator `u_{a,ξ}`. -/
def u (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ) :
    ob (SquareRel A X) ⟨ξ⟩ ⟶ ob (SquareRel A X) ⟨ξ'⟩ :=
  gen (SquareRel A X) (SquareArc.u a ξ ξ' h : SquareVertex.mk (A := A) ξ ⟶ ⟨ξ'⟩)

/-- The relation (1). -/
theorem square (a b : A) (ξ ξa ξb ξab : X) (ha : ξa = sigma a ξ) (hab : ξab = sigma b ξa)
    (hb : ξb = sigma b ξ) (hba : ξab = sigma a ξb) :
    u a ξ ξa ha ≫ u b ξa ξab hab = u b ξ ξb hb ≫ u a ξb ξab hba := by
  have := CategoryTheory.Quotient.sound (SquareRel A X)
    (SquareRel.square a b ξ ξa ξb ξab ha hab hb hba)
  simpa only [Functor.map_comp] using! this

theorem modTwo_single (a : A) : modTwo A (Pi.single a 1) = Pi.single a 1 := by
  funext b
  change (((Pi.single a 1 : A → ℤ) b : ℤ) : ZMod 2) = _
  by_cases h : b = a
  · subst h
    simp
  · simp [h]

/-- The arrow of `𝓔(ε)` that corresponds to `u_{a,ξ}`. -/
def uT (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ) :
    (⟨ξ⟩ : TorsorGroupoid (modTwo A) X) ⟶ ⟨ξ'⟩ :=
  mkHom (Pi.single a 1) (by rw [modTwo_single, h, sigma, vadd_vsub])

theorem uT_square (a b : A) (ξ ξa ξb ξab : X) (ha : ξa = sigma a ξ) (hab : ξab = sigma b ξa)
    (hb : ξb = sigma b ξ) (hba : ξab = sigma a ξb) :
    uT a ξ ξa ha ≫ uT b ξa ξab hab = uT b ξ ξb hb ≫ uT a ξb ξab hba :=
  hom_ext (add_comm _ _)

variable (A X) in
/-- The images of the vertices and of the generators. -/
def preTorsor : SquareVertex A X ⥤q TorsorGroupoid (modTwo A) X where
  obj ξ := ⟨ξ.pt⟩
  map
    | .u a ξ ξ' h => uT a ξ ξ' h

variable (A X) in
/-- **146, page 116.** The functor from the groupoid given by generators and relations to the
groupoid `𝓔(ε)`. -/
@[montpellier "146, 116"]
def toTorsor : SquareGroupoid A X ⥤ TorsorGroupoid (modTwo A) X :=
  lift (SquareRel A X) (preTorsor A X) (by
    have key : ∀ a ξ ξ' h, (Quiver.FreeGroupoid.lift (preTorsor A X)).map (freeU a ξ ξ' h) =
        uT a ξ ξ' h := fun a ξ ξ' h => free_lift_map _ _
    rintro _ _ _ _ (⟨a, b, ξ, ξa, ξb, ξab, ha, hab, hb, hba⟩ | ⟨a, b, ξ, ξa, ξb, ha, ha', hb, hb'⟩)
    · simp only [Functor.map_comp, key]
      exact uT_square a b ξ ξa ξb ξab ha hab hb hba
    · simp only [Functor.map_comp, key]
      exact hom_ext (add_comm _ _))

theorem toTorsor_u (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ) :
    (toTorsor A X).map (u a ξ ξ' h) = uT a ξ ξ' h :=
  free_lift_map _ _

/-- The two groupoids have the same objects. -/
@[montpellier "146, 116"]
theorem toTorsor_obj_bijective : Function.Bijective (toTorsor A X).obj := by
  constructor
  · rintro ⟨⟨⟨ξ⟩⟩⟩ ⟨⟨⟨ξ'⟩⟩⟩ h
    obtain rfl : ξ = ξ' := congrArg TorsorGroupoid.pt h
    rfl
  · rintro ⟨ξ⟩
    exact ⟨ob (SquareRel A X) ⟨ξ⟩, rfl⟩

/-- The arrows with a given origin. -/
abbrev Star (x : SquareGroupoid A X) : Type u :=
  Σ ξ : X, (x ⟶ ob (SquareRel A X) ⟨ξ⟩)

variable {x : SquareGroupoid A X}

/-- The operation of the generator of index `a` on the arrows with a given origin. -/
noncomputable def step (a : A) : Equiv.Perm (Star x) where
  toFun s := ⟨sigma a s.1, s.2 ≫ u a s.1 _ rfl⟩
  invFun s := ⟨sigma a s.1, s.2 ≫ inv (u a (sigma a s.1) s.1 (sigma_sigma a s.1).symm)⟩
  left_inv := by
    rintro ⟨ξ, f⟩
    have key : ∀ ξ' (h : ξ' = ξ) (h' : sigma a ξ = sigma a ξ'),
        (⟨ξ', (f ≫ u a ξ _ rfl) ≫ inv (u a ξ' (sigma a ξ) h')⟩ : Star x) = ⟨ξ, f⟩ := by
      rintro ξ' rfl h'
      simp
    exact key _ (sigma_sigma a ξ) _
  right_inv := by
    rintro ⟨ξ, f⟩
    have key : ∀ ξ' (h : ξ' = ξ) (h' : ξ = sigma a (sigma a ξ)),
        (⟨ξ', (f ≫ inv (u a (sigma a ξ) ξ h')) ≫ u a (sigma a ξ) ξ' (h.trans h')⟩ : Star x) =
          ⟨ξ, f⟩ := by
      rintro ξ' rfl h'
      simp
    exact key _ (sigma_sigma a ξ) _

theorem step_apply (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ)
    (f : x ⟶ ob (SquareRel A X) ⟨ξ⟩) : step a ⟨ξ, f⟩ = ⟨ξ', f ≫ u a ξ ξ' h⟩ := by
  subst h
  rfl

theorem step_comm (a b : A) : Commute (step (x := x) a) (step b) := by
  refine Equiv.ext ?_
  rintro ⟨ξ, f⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, step_apply b ξ _ rfl,
    step_apply a _ (sigma a (sigma b ξ)) rfl, step_apply a ξ _ rfl,
    step_apply b _ (sigma a (sigma b ξ)) (sigma_comm a b ξ), Category.assoc, Category.assoc,
    square b a ξ _ _ _ rfl rfl rfl (sigma_comm a b ξ)]

/-- The element of `ℤ^A` underlying the image of an arrow, written multiplicatively. -/
def cls {y z : SquareGroupoid A X} (g : y ⟶ z) : A → Multiplicative ℤ :=
  fun a => .ofAdd (val ((toTorsor A X).map g) a)

theorem cls_comp {y z t : SquareGroupoid A X} (g : y ⟶ z) (h : z ⟶ t) :
    cls (g ≫ h) = cls g * cls h := by
  funext a
  change Multiplicative.ofAdd (val ((toTorsor A X).map (g ≫ h)) a) = _
  rw [Functor.map_comp]
  rfl

theorem cls_id (y : SquareGroupoid A X) : cls (𝟙 y) = 1 := by
  funext a
  exact congrArg Multiplicative.ofAdd (congrFun (congrArg val ((toTorsor A X).map_id y)) a)

theorem cls_inv {y z : SquareGroupoid A X} (g : y ⟶ z) : cls (inv g) = (cls g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← cls_comp, IsIso.inv_hom_id, cls_id]

theorem cls_u (a : A) (ξ ξ' : X) (h : ξ' = sigma a ξ) :
    cls (u a ξ ξ' h) = Pi.mulSingle a (.ofAdd 1) := by
  funext b
  change Multiplicative.ofAdd (val ((toTorsor A X).map (u a ξ ξ' h)) b) = _
  rw [toTorsor_u]
  change Multiplicative.ofAdd ((Pi.single a 1 : A → ℤ) b) = _
  by_cases e : b = a
  · subst e
    simp
  · simp [e]
section Finite

variable [Fintype A]

variable (x) in
/-- The operation of the group `ℤ^A`, written multiplicatively. -/
noncomputable def act : (A → Multiplicative ℤ) →* Equiv.Perm (Star x) :=
  MonoidHom.noncommPiCoprod (fun a => zpowersHom _ (step a)) (fun a b _ m n => by
    simp only [zpowersHom_apply]
    exact ((step_comm a b).zpow_zpow _ _))

theorem act_single (a : A) : act x (Pi.mulSingle a (.ofAdd 1)) = step a := by
  refine (MonoidHom.noncommPiCoprod_mulSingle _ _ _).trans ?_
  rw [zpowersHom_apply]
  exact zpow_one _

/-- An arrow, as an element of the set of the arrows with a given origin. -/
def star {y : SquareGroupoid A X} (p : x ⟶ y) : Star x := ⟨y.as.as.pt, p⟩

/-- An arrow is found again by the operation of its class. -/
theorem act_cls {y z : SquareGroupoid A X} (g : y ⟶ z) (p : x ⟶ y) :
    act x (cls g) (star p) = star (p ≫ g) := by
  induction g using hom_induction with
  | of_gen f =>
    obtain ⟨a, ξ, ξ', h⟩ := f
    rw [show cls (gen (SquareRel A X) (SquareArc.u a ξ ξ' h :
      SquareVertex.mk (A := A) ξ ⟶ ⟨ξ'⟩)) = Pi.mulSingle a (.ofAdd 1) from cls_u a ξ ξ' h,
      act_single]
    exact step_apply a ξ ξ' h p
  | inv_gen f =>
    obtain ⟨a, ξ, ξ', h⟩ := f
    change act x (cls (inv (u a ξ ξ' h))) ⟨ξ', p⟩ = (⟨ξ, p ≫ inv (u a ξ ξ' h)⟩ : Star x)
    rw [cls_inv, cls_u, map_inv, act_single, Equiv.Perm.inv_eq_iff_eq, step_apply a ξ ξ' h]
    simp
  | id v =>
    rw [cls_id, map_one]
    exact congrArg star (Category.comp_id p).symm
  | comp f g hf hg =>
    rw [cls_comp, mul_comm, map_mul, Equiv.Perm.mul_apply, hf, hg, Category.assoc]

theorem cls_act (n : A → Multiplicative ℤ) (s : Star x) :
    cls ((act x n s).2) = cls s.2 * n := by
  let H : Subgroup (A → Multiplicative ℤ) :=
    { carrier := {n | ∀ s : Star x, cls ((act x n s).2) = cls s.2 * n}
      one_mem' := fun s => by
        rw [map_one, mul_one]
        rfl
      mul_mem' := fun {m n} hm hn s => by
        rw [map_mul, Equiv.Perm.mul_apply, hm, hn, mul_assoc, mul_comm n m]
      inv_mem' := fun {n} hn s => by
        have h := hn (act x n⁻¹ s)
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
        rw [eq_mul_inv_iff_mul_eq, ← h]
        rfl }
  have h1 : ∀ a, Pi.mulSingle a (.ofAdd 1) ∈ H := fun a s => by
    rw [act_single]
    exact (cls_comp _ _).trans (congrArg _ (cls_u _ _ _ _))
  have h2 : ∀ a (k : Multiplicative ℤ), Pi.mulSingle a k ∈ H := fun a k => by
    have : (Pi.mulSingle a k : A → Multiplicative ℤ) =
        (Pi.mulSingle a (.ofAdd 1)) ^ (k.toAdd) := by
      rw [← Pi.mulSingle_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [this]
    exact H.zpow_mem (h1 a) _
  have h3 : n ∈ H := by
    rw [← Finset.univ_prod_mulSingle n]
    exact H.prod_mem fun a _ => h2 a _
  exact h3 s

end Finite

variable [Finite A]

theorem cls_injective {y z : SquareGroupoid A X} {g g' : y ⟶ z} (h : cls g = cls g') :
    g = g' := by
  have := Fintype.ofFinite A
  have h₁ := act_cls g (𝟙 y)
  have h₂ := act_cls g' (𝟙 y)
  rw [h, h₂] at h₁
  have h₃ := eq_of_heq (Sigma.mk.inj h₁).2
  exact ((Category.id_comp g).symm.trans h₃.symm).trans (Category.id_comp g')

theorem exists_cls {y z : SquareGroupoid A X} (t : (toTorsor A X).obj y ⟶ (toTorsor A X).obj z) :
    ∃ g : y ⟶ z, (toTorsor A X).map g = t := by
  have := Fintype.ofFinite A
  have hs := (cls_act (fun a => .ofAdd (val t a)) (star (𝟙 y))).trans
    ((congrArg (· * _) (cls_id y)).trans (one_mul _))
  revert hs
  generalize act y (fun a => .ofAdd (val t a)) (star (𝟙 y)) = s
  obtain ⟨ζ, g⟩ := s
  intro hs
  have hv : val ((toTorsor A X).map g) = val t :=
    funext fun a => congrArg Multiplicative.toAdd (congrFun hs a)
  have e : ζ = z.as.as.pt := by
    have h₁ := q_val ((toTorsor A X).map g)
    rw [hv, q_val] at h₁
    exact (vsub_left_injective _ h₁).symm
  subst e
  exact ⟨g, hom_ext hv⟩

variable (A X) in
/-- **146, page 116.** The groupoid with the set of objects `ε`, the generators `u_{a,ξ}` and the
relations (1) and (2) is the groupoid `𝓔(ε)`: the functor `toTorsor` is bijective on the objects by
`toTorsor_obj_bijective`, and it is an equivalence. -/
@[montpellier "146, 116"]
theorem isEquivalence_toTorsor : (toTorsor A X).IsEquivalence where
  faithful := ⟨fun {_ _ g g'} h => cls_injective (by
    funext a
    exact congrArg Multiplicative.ofAdd (congrFun (congrArg val h) a))⟩
  full := ⟨fun t => exists_cls t⟩
  essSurj := ⟨fun y => by
    obtain ⟨x, hx⟩ := toTorsor_obj_bijective.2 y
    exact ⟨x, ⟨eqToIso hx⟩⟩⟩

end SquareGroupoid

/-! ### Page 14: the map from `ℤ^S` to the twists of the edges -/

section Edges

/-- The covariant map `ℤ^B → ℤ^C` of a map `p : B → C`: the sum over the fibres. -/
def pushSum {B C : Type*} [Fintype B] [DecidableEq C] (p : B → C) : (B → ℤ) →+ (C → ℤ) :=
  AddMonoidHom.pi fun c => ∑ b with p b = c, Pi.evalAddMonoidHom (fun _ => ℤ) b

theorem pushSum_apply {B C : Type*} [Fintype B] [DecidableEq C] (p : B → C) (f : B → ℤ) (c : C) :
    pushSum p f c = ∑ b with p b = c, f b := by
  simp [pushSum]

variable {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]

/-- **146, page 14.** The graph has two vertices, the elements of `S`, joined by one edge, and free
edges, the elements of `I`; `s i` is the vertex of the free edge `i`. The oriented edges that count
are the elements of `I` and, for each vertex, the common edge with this origin. The map
`ℤ^S → ℤ^I × ℤ`, contravariant for the origin of an oriented edge and then covariant for the
underlying edge, has two components: the first is contravariant for `s`, the second is the sum. The
statement holds for any finite `S`. -/
@[montpellier "146, 14"]
theorem pushSum_origin (s : I → S) (f : S → ℤ) :
    pushSum (Sum.map id fun _ : S => ()) (f ∘ Sum.elim s id) =
      Sum.elim (f ∘ s) fun _ : Unit => ∑ t, f t := by
  funext c
  rw [pushSum_apply, Finset.sum_filter, Fintype.sum_sum_type]
  cases c <;> simp

end Edges

end Grothendieck.Folder146
