/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder142Cocycles
import Grothendieck.Attr

/-!
# Folder 142, pages 78 to 83: the classes of the cocycles `f_l` and `g_l`

In the setting of `Folder142Cocycles`, a group `Γ` acts on a groupoid `C` and fixes the objects.
For an arrow `l : x → y` the cocycle `f_l` has a class in `H¹(Γ, π₁(x))` that does not depend on
`l`, and `g_l⁻¹` has one in `H¹(Γ, π₁(y))`. They are the classes of `Hom(x, y)`, a torsor under
`π₁(x)` and under `π₁(y)` with an action of `Γ`.

Mathlib has the non-abelian `H¹` of a presheaf of groups relatively to a family of objects, not that
of a group; `H1` below is the quotient of the `1`-cocycles by the relation written on page 78.

The arithmetical statement of pages 79 to 81, that a rational point is determined by its class when
`X` is embedded in an extension of an abelian variety by a torus, is not formalised. What is proved
is its algebraic part (`fClass_eq_iff`): two objects have the same class if and only if they are
linked by an arrow invariant by `Γ`. This statement is ours.

## Main results

* `H1`, `H1.map`: the pointed set of classes of `1`-cocycles;
* `existsUnique_comp`, `map_comp_right`: `Hom(x, y)` is a torsor under `π₁(x)`, with a compatible
  action of `Γ`;
* `fClass_eq`, `gClass_eq`: (31) and (32), independence of `l`;
* `gClass_eq_fClass`: `g_{y,x} = f_{x,y}`, from `g_{l⁻¹} = f_l⁻¹`;
* `fClass_eq_iff`, `fClass_eq_one_iff`: what the class determines;
* `functor_f`, `functor_g`: page 83, (40).
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

/-! ### The set `H¹` of a group with operators -/

section Cohomology

variable {Γ A B : Type*} [Group Γ] [Group A] [Group B]

/-- The `1`-cocycles of `Γ` in a group `A` with an action of `Γ`: the maps `c` such that
`c(uv) = c(u) · ᵘc(v)`, as in (30). -/
@[montpellier "142, 77"]
def OneCocycle (φ : Γ →* MulAut A) : Type _ :=
  {c : Γ → A // ∀ u v, c (u * v) = c u * φ u (c v)}

/-- P. 78, (31): the cocycles `c` and `u ↦ a⁻¹ · c(u) · ᵘa` are homologous. -/
@[montpellier "142, 78"]
def homologous (φ : Γ →* MulAut A) : Setoid (OneCocycle φ) where
  r c c' := ∃ a : A, ∀ u, c'.val u = a⁻¹ * c.val u * φ u a
  iseqv :=
    { refl := fun c => ⟨1, fun u => by simp⟩
      symm := fun {c c'} ⟨a, h⟩ => ⟨a⁻¹, fun u => by simp [h, mul_assoc]⟩
      trans := fun {c c' c''} ⟨a, h⟩ ⟨b, h'⟩ => ⟨a * b, fun u => by simp [h, h', mul_assoc]⟩ }

/-- P. 78, (32): the set `H¹(Γ, A)` of the classes of `1`-cocycles. -/
@[montpellier "142, 78"]
def H1 (φ : Γ →* MulAut A) : Type _ := Quotient (homologous φ)

/-- The class of the cocycle `1`. -/
instance (φ : Γ →* MulAut A) : One (H1 φ) := ⟨Quotient.mk _ ⟨fun _ => 1, fun _ _ => by simp⟩⟩

/-- The class of a cocycle. -/
def H1.mk {φ : Γ →* MulAut A} (c : OneCocycle φ) : H1 φ := Quotient.mk _ c

theorem H1.mk_eq_mk_iff {φ : Γ →* MulAut A} {c c' : OneCocycle φ} :
    H1.mk c = H1.mk c' ↔ ∃ a : A, ∀ u, c'.val u = a⁻¹ * c.val u * φ u a := Quotient.eq

/-- The map `H¹(Γ, A) → H¹(Γ, B)` defined by a homomorphism compatible with the actions. -/
def H1.map {φ : Γ →* MulAut A} {φ' : Γ →* MulAut B} (ψ : A →* B)
    (h : ∀ u a, ψ (φ u a) = φ' u (ψ a)) : H1 φ → H1 φ' :=
  Quotient.map
    (fun c => ⟨fun u => ψ (c.val u), fun u v =>
      (congrArg ψ (c.property u v)).trans ((map_mul ψ _ _).trans (congrArg _ (h u _)))⟩)
    fun c c' ⟨a, ha⟩ => ⟨ψ a, fun u => by
      change ψ (c'.val u) = (ψ a)⁻¹ * ψ (c.val u) * φ' u (ψ a)
      rw [ha, map_mul, map_mul, map_inv, h]⟩

/-- The action of `Γ` on the abelianisation of `A`. -/
def abAction (φ : Γ →* MulAut A) : Γ →* MulAut (Group.Abelianization A) where
  toFun u := (φ u).abelianizationCongr
  map_one' := by
    ext a
    induction a using QuotientGroup.induction_on
    simp only [map_one]
    rfl
  map_mul' u v := by
    ext a
    induction a using QuotientGroup.induction_on
    simp only [map_mul]
    rfl

end Cohomology

variable {C Γ : Type*} [Groupoid C] [Group Γ] (ρ : Γ →* ObjAut C)

/-! ### The torsor `Hom(x, y)` -/

/-- P. 79: `Hom(x, y)` is a torsor under `π₁(x)`, by composition on the right. -/
@[montpellier "142, 79"]
theorem existsUnique_comp {x y : C} (l l' : x ⟶ y) : ∃! a : End x, l' = a.asHom ≫ l :=
  ⟨.of (l' ≫ inv l), by simp, fun a h => End.ext (by simp [h])⟩

/-- P. 79: the action of `Γ` on `Hom(x, y)` is compatible with that on `π₁(x)`:
`ᵘ(la) = ᵘl · ᵘa`. -/
@[montpellier "142, 79"]
theorem map_comp_right {x y : C} (l : x ⟶ y) (a : End x) (u : Γ) :
    (ρ u).map (a.asHom ≫ l) = (act ρ x u a).asHom ≫ (ρ u).map l := (ρ u).map_comp _ _

/-! ### The classes -/

/-- The cocycle `f_l`. -/
noncomputable def fCocycle {x y : C} (l : x ⟶ y) : OneCocycle (act ρ x) := ⟨f ρ l, f_mul ρ l⟩

/-- The cocycle `g_l⁻¹`. -/
noncomputable def gCocycle {x y : C} (l : x ⟶ y) : OneCocycle (act ρ y) :=
  ⟨fun u => (g ρ l u)⁻¹, g_inv_mul ρ l⟩

/-- P. 78, (32): the class of `f_l` in `H¹(Γ, π₁(x))`. -/
@[montpellier "142, 78"]
noncomputable def fClass {x y : C} (l : x ⟶ y) : H1 (act ρ x) := H1.mk (fCocycle ρ l)

/-- P. 78, (32): the class of `g_l⁻¹` in `H¹(Γ, π₁(y))`. -/
@[montpellier "142, 78"]
noncomputable def gClass {x y : C} (l : x ⟶ y) : H1 (act ρ y) := H1.mk (gCocycle ρ l)

/-- P. 79, margin: `g_{l⁻¹}(u) = f_l(u)⁻¹`. -/
@[montpellier "142, 79"]
theorem g_inv {x y : C} (l : x ⟶ y) (u : Γ) : g ρ (inv l) u = (f ρ l u)⁻¹ :=
  End.ext (by simp [ObjAut.map_inv, inv_asHom])

/-- P. 79, margin: `f_{l⁻¹}(u) = g_l(u)⁻¹`. -/
@[montpellier "142, 79"]
theorem f_inv {x y : C} (l : x ⟶ y) (u : Γ) : f ρ (inv l) u = (g ρ l u)⁻¹ :=
  End.ext (by simp [ObjAut.map_inv, inv_asHom])

/-- P. 78, (31), (32): the class `f_{y,x}` of `f_l` does not depend on the choice of `l : x → y`. -/
@[montpellier "142, 78"]
theorem fClass_eq {x y : C} (l l' : x ⟶ y) : fClass ρ l = fClass ρ l' := by
  obtain ⟨a, rfl, -⟩ := existsUnique_comp l l'
  exact H1.mk_eq_mk_iff.2 ⟨a, fun u => f_comp_right ρ l a u⟩

/-- P. 79: the classes `g_{y,x}` and `f_{x,y}` are the same. -/
@[montpellier "142, 79"]
theorem gClass_eq_fClass {x y : C} (l : x ⟶ y) (l' : y ⟶ x) : gClass ρ l = fClass ρ l' := by
  rw [fClass_eq ρ l' (inv l)]
  exact congrArg H1.mk (Subtype.ext (funext fun u => (f_inv ρ l u).symm))

/-- P. 78, (31), (32): the class `g_{y,x}` of `g_l⁻¹` does not depend on the choice of
`l : x → y`. -/
@[montpellier "142, 78"]
theorem gClass_eq {x y : C} (l l' : x ⟶ y) : gClass ρ l = gClass ρ l' :=
  (gClass_eq_fClass ρ l (inv l)).trans (gClass_eq_fClass ρ l' (inv l)).symm

/-- P. 81, (34): the class of `f_l` in the `H¹` of the abelianised group. -/
@[montpellier "142, 81"]
noncomputable def fClassAb {x y : C} (l : x ⟶ y) : H1 (abAction (act ρ x)) :=
  (fClass ρ l).map Group.Abelianization.of fun _ _ => rfl

/-- What the class of the torsor `Hom(x, y)` determines, for `x` fixed: the objects `y` and `y'`
have the same class if and only if there is an isomorphism `Hom(x, y) ≃ Hom(x, y')` compatible with
the actions of `π₁(x)` and `Γ`, or again if and only if there is an arrow `m : y → y'` with `ᵘm = m`
for all `u`. -/
theorem fClass_tfae {x y y' : C} (l : x ⟶ y) (l' : x ⟶ y') :
    [fClass ρ l = fClass ρ l',
      ∃ β : (x ⟶ y) ≃ (x ⟶ y'), (∀ (a : End x) k, β (a.asHom ≫ k) = a.asHom ≫ β k) ∧
        ∀ u k, β ((ρ u).map k) = (ρ u).map (β k),
      ∃ m : y ⟶ y', ∀ u, (ρ u).map m = m].TFAE := by
  tfae_have 1 → 3 := by
    intro h
    obtain ⟨a, ha⟩ := H1.mk_eq_mk_iff.1 h
    have h1 : ∀ u, f ρ l' u = f ρ (a.asHom ≫ l) u := fun u =>
      (ha u).trans (f_comp_right ρ l a u).symm
    refine ⟨inv (a.asHom ≫ l) ≫ l', fun u => ?_⟩
    rw [ObjAut.map_comp, ObjAut.map_inv, map_eq_f ρ (a.asHom ≫ l), map_eq_f ρ l', h1,
      IsIso.inv_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  tfae_have 3 → 2 := by
    rintro ⟨m, hm⟩
    refine ⟨⟨fun k => k ≫ m, fun k => k ≫ inv m, fun k => by simp, fun k => by simp⟩,
      fun a k => Category.assoc _ _ _, fun u k => ?_⟩
    change (ρ u).map k ≫ m = (ρ u).map (k ≫ m)
    rw [ObjAut.map_comp, hm]
  tfae_have 2 → 1 := by
    rintro ⟨β, h1, h2⟩
    rw [fClass_eq ρ l' (β l)]
    refine congrArg H1.mk (Subtype.ext (funext fun u => End.ext ?_))
    change (f ρ l u).asHom = (f ρ (β l) u).asHom
    rw [← cancel_mono (β l), ← map_eq_f, ← h2, map_eq_f, h1]
  tfae_finish

/-- Two objects `y`, `y'` have the same class in `H¹(Γ, π₁(x))` if and only if they are linked by an
arrow invariant by `Γ`. -/
theorem fClass_eq_iff {x y y' : C} (l : x ⟶ y) (l' : x ⟶ y') :
    fClass ρ l = fClass ρ l' ↔ ∃ m : y ⟶ y', ∀ u, (ρ u).map m = m := 
  (fClass_tfae ρ l l').out 1 3

/-- The class `f_{y,x}` is trivial if and only if there is an arrow `x → y` invariant by `Γ`. -/
theorem fClass_eq_one_iff {x y : C} (l : x ⟶ y) :
    fClass ρ l = 1 ↔ ∃ m : x ⟶ y, ∀ u, (ρ u).map m = m := by
  have h : fClass ρ (𝟙 x) = 1 :=
    congrArg H1.mk (Subtype.ext (funext fun u => End.ext (by simp [fCocycle])))
  rw [← h, eq_comm, fClass_eq_iff]

/-! ### Change of groupoid -/

section Functor

variable {C' : Type*} [Groupoid C'] (ρ' : Γ →* ObjAut C') (q : C ⥤ C')
  (hq : ∀ (u : Γ) {x y : C} (l : x ⟶ y), q.map ((ρ u).map l) = (ρ' u).map (q.map l))

include hq

/-- P. 83, (40): for a functor `q` that commutes with the actions of `Γ`, (39),
`q(f_l(u)) = f_{q(l)}(u)`. -/
@[montpellier "142, 83"]
theorem functor_f {x y : C} (l : x ⟶ y) (u : Γ) : q.mapEnd x (f ρ l u) = f ρ' (q.map l) u :=
  End.ext (by simp [hq])

/-- P. 83, (40): `q(g_l(u)) = g_{q(l)}(u)`. -/
@[montpellier "142, 83"]
theorem functor_g {x y : C} (l : x ⟶ y) (u : Γ) : q.mapEnd y (g ρ l u) = g ρ' (q.map l) u :=
  End.ext (by simp [hq])

end Functor

end Grothendieck.Folder142
