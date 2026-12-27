/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder138Groupoids
import Grothendieck.Attr

/-!
# Folder 142, pages 69 to 78: the cocycles of a group acting on a groupoid

On these pages `Γ` is the group of automorphisms of `ℂ` over a subfield `K`. It acts on the
profinite fundamental groupoid `Π̂₁(X)` of a `K`-scheme `X`, and fixes the `K`-rational points. For
a path `l : x → y` between rational points one writes `ᵘl = g_l(u) l = l f_l(u)`.

The formulas (10), (11), (12), (18), (19), (23), (29), (30), (31) only use that a group acts on a
groupoid by automorphisms that fix the objects. This is the setting here: `Γ →* ObjAut C`, for any
groupoid `C`. Neither the profinite fundamental groupoid nor the action of the Galois group is
constructed. A product `gh` in `End x` is, as on the page, `h` followed by `g`.

The second formula (11) of page 71 is transcribed with a doubt on an apostrophe, between `l⁻¹` and
`l'⁻¹`; `f_comp` holds with `l'⁻¹`, and with the other reading the right-hand side has no meaning.

## Main results

* `g_comp`, `f_comp`: (10), (11), the behaviour in `l`; `g_sequence`: (12);
* `gT_mul`, `gT_sequence`: (18), (19), the same after trivialisation by a `1`-connected groupoid `T`
  over `C`; `gT_comp`: (23), change of `T`;
* `g_mul`, `f_mul`, `g_inv_mul`: (29), (30), the cocycle relations in `u`;
* `f_comp_right`, `g_comp_left`: (31), change of the path `l`.
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

variable {C Γ : Type*} [Groupoid C] [Group Γ] (ρ : Γ →* ObjAut C)

/-- The isomorphism `l(·) : π₁(x) ≃ π₁(y)`, `h ↦ l h l⁻¹`, defined by an arrow `l : x → y`. -/
@[simps]
noncomputable def transport {x y : C} (l : x ⟶ y) : End x ≃* End y where
  toFun h := .of (inv l ≫ h.asHom ≫ l)
  invFun h := .of (l ≫ h.asHom ≫ inv l)
  left_inv h := End.ext (by simp)
  right_inv h := End.ext (by simp)
  map_mul' h k := End.ext (by simp)

theorem transport_comp {x y z : C} (l' : x ⟶ y) (l : y ⟶ z) (h : End x) :
    transport (l' ≫ l) h = transport l (transport l' h) := End.ext (by simp)

theorem inv_asHom {x : C} (h : End x) : h⁻¹.asHom = inv h.asHom :=
  Groupoid.inv_eq_inv h.asHom

/-- The action `h ↦ ᵘh` of `Γ` on the group of automorphisms of an object. -/
def act (x : C) : Γ →* MulAut (End x) := (ObjAut.vertex x).comp ρ

@[simp] theorem act_asHom {x : C} (u : Γ) (h : End x) :
    (act ρ x u h).asHom = (ρ u).map h.asHom := rfl

/-- P. 69, (8) and (9): `g_l(u) = ᵘl · l⁻¹`. -/
@[montpellier "142, 69"]
noncomputable def g {x y : C} (l : x ⟶ y) (u : Γ) : End y := .of (inv l ≫ (ρ u).map l)

/-- P. 69, (8) and (9): `f_l(u) = l⁻¹ · ᵘl`. -/
@[montpellier "142, 69"]
noncomputable def f {x y : C} (l : x ⟶ y) (u : Γ) : End x := .of ((ρ u).map l ≫ inv l)

@[simp] theorem g_asHom {x y : C} (l : x ⟶ y) (u : Γ) :
    (g ρ l u).asHom = inv l ≫ (ρ u).map l := rfl

@[simp] theorem f_asHom {x y : C} (l : x ⟶ y) (u : Γ) :
    (f ρ l u).asHom = (ρ u).map l ≫ inv l := rfl

/-- P. 69, (8): `ᵘl = g_l(u) ∘ l`. -/
@[montpellier "142, 69"]
theorem map_eq_g {x y : C} (l : x ⟶ y) (u : Γ) : (ρ u).map l = l ≫ (g ρ l u).asHom := by simp

/-- P. 69, (8): `ᵘl = l ∘ f_l(u)`. -/
@[montpellier "142, 69"]
theorem map_eq_f {x y : C} (l : x ⟶ y) (u : Γ) : (ρ u).map l = (f ρ l u).asHom ≫ l := by simp

/-- P. 69, (9): `g_l(u) = l(f_l(u))`. -/
@[montpellier "142, 69"]
theorem transport_f {x y : C} (l : x ⟶ y) (u : Γ) : transport l (f ρ l u) = g ρ l u :=
  End.ext (by simp)

/-! ### The behaviour in `l` -/

/-- P. 70, (10): `g_{ll'}(u) = g_l(u) · l(g_{l'}(u))` for `x → y → z` given by `l'` and `l`. -/
@[montpellier "142, 70"]
theorem g_comp {x y z : C} (l' : x ⟶ y) (l : y ⟶ z) (u : Γ) :
    g ρ (l' ≫ l) u = g ρ l u * transport l (g ρ l' u) :=
  End.ext (by simp [ObjAut.map_comp])

/-- P. 71, (11): `f_{ll'}(u) = l'⁻¹(f_l(u)) · f_{l'}(u)`. -/
@[montpellier "142, 71"]
theorem f_comp {x y z : C} (l' : x ⟶ y) (l : y ⟶ z) (u : Γ) :
    f ρ (l' ≫ l) u = (transport l').symm (f ρ l u) * f ρ l' u :=
  End.ext (by simp [ObjAut.map_comp])

theorem g_id (x : C) (u : Γ) : g ρ (𝟙 x) u = 1 := End.ext (by simp)

/-- P. 71, (12): for composable arrows `l₁, …, l_n`, the element `g_{l_n ⋯ l₁}(u)` is the product
of the `(l_n ⋯ l_{i+1})(g_{l_i}(u))`, for `i` going from `n` down to `1`. The composable sequence is
a functor `x : ℕ → C`, with `l_i : x_{i-1} → x_i`. -/
@[montpellier "142, 71"]
theorem g_sequence (x : ℕ ⥤ C) (u : Γ) (n : ℕ) :
    g ρ (x.map (homOfLE n.zero_le)) u =
      ((List.finRange n).reverse.map fun i => transport (x.map (homOfLE i.isLt))
        (g ρ (x.map (homOfLE i.val.le_succ)) u)).prod := by
  induction n with
  | zero =>
    have h : x.map (homOfLE (Nat.zero_le 0)) = 𝟙 _ := x.map_id 0
    rw [h, g_id]
    rfl
  | succ n ih =>
    have h : x.map (homOfLE (n + 1).zero_le) =
        x.map (homOfLE n.zero_le) ≫ x.map (homOfLE n.le_succ) := by
      rw [← x.map_comp]
      rfl
    have h1 : ∀ k : End (x.obj (n + 1)), transport (x.map (homOfLE (le_refl (n + 1)))) k = k := by
      intro k
      have h2 : x.map (homOfLE (le_refl (n + 1))) = 𝟙 _ := x.map_id _
      rw [h2]
      exact End.ext (by simp)
    rw [h, g_comp, ih, List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map,
      map_list_prod, List.map_map]
    congr 1
    · exact (h1 _).symm
    · congr 1
      refine List.map_congr_left fun i _ => ?_
      change transport _ (transport _ _) = _
      rw [← transport_comp, ← x.map_comp]
      rfl

/-! ### Trivialisation by a `1`-connected groupoid -/

section Trivialisation

variable {T : Type*} [Groupoid T] (p : T ⥤ C)

/-- P. 72, (15): the homomorphism `φ_x : π₁(C; T) → π₁(C, p(x))`. The group `π₁(C; T)` attached to
`p : T → C` is here the group of automorphisms of the functor `p`, that is the families of elements
of the `π₁(C, p(x))` compatible with the arrows `l_{y,x} : p(x) → p(y)`. -/
@[montpellier "142, 72"]
def eval (x : T) : Aut p →* End (p.obj x) where
  toFun a := .of (a.asIso.hom.app x)
  map_one' := rfl
  map_mul' _ _ := rfl

variable {p} in
theorem transport_eval {x y : T} (h : x ⟶ y) (a : Aut p) :
    transport (p.map h) (eval p x a) = eval p y a := by
  refine End.ext ?_
  change inv (p.map h) ≫ a.asIso.hom.app x ≫ p.map h = a.asIso.hom.app y
  rw [← a.asIso.hom.naturality, IsIso.inv_hom_id_assoc]

variable [∀ x y : T, Unique (x ⟶ y)]

/-- P. 72, (15): for `T` `1`-connected, i.e. with a single arrow from `x` to `y` for all `x`, `y`,
the `φ_x` are isomorphisms. -/
@[montpellier "142, 72"]
theorem eval_bijective (x : T) : Function.Bijective (eval p x) := by
  constructor
  · intro a b hab
    refine Aut.ext (Iso.ext (NatTrans.ext (funext fun y => ?_)))
    have h := transport_eval (p := p) (default : x ⟶ y) a
    rw [hab, transport_eval] at h
    exact congrArg End.asHom h.symm
  · intro k
    refine ⟨.of (NatIso.ofComponents
      (fun y => asIso (transport (p.map (default : x ⟶ y)) k).asHom) ?_), ?_⟩
    · intro y z h
      have h1 : (default : x ⟶ z) = default ≫ h := Subsingleton.elim _ _
      simp [h1]
    · refine End.ext ?_
      have h1 : (default : x ⟶ x) = 𝟙 x := Subsingleton.elim _ _
      change (transport (p.map (default : x ⟶ x)) k).asHom = k.asHom
      simp [h1]

/-- P. 72, (15): the isomorphism `φ_x : π₁(C; T) ≃ π₁(C, p(x))`. -/
@[montpellier "142, 72"]
noncomputable def phi (x : T) : Aut p ≃* End (p.obj x) :=
  MulEquiv.ofBijective _ (eval_bijective p x)

/-- P. 72, (16): the arrow `l_{y,x} : p(x) → p(y)`. -/
@[montpellier "142, 72"]
def path (y x : T) : p.obj x ⟶ p.obj y := p.map default

theorem transport_phi (x y : T) (a : Aut p) : transport (path p y x) (phi p x a) = phi p y a :=
  transport_eval _ a

/-- P. 72, (17): the element `g^{T}_{y,x}(u) = φ_y⁻¹(g_l(u))` of `π₁(C; T)`, for `l = l_{y,x}`. -/
@[montpellier "142, 72"]
noncomputable def gT (y x : T) (u : Γ) : Aut p := (phi p y).symm (g ρ (path p y x) u)

theorem phi_gT (y x : T) (u : Γ) : phi p y (gT ρ p y x u) = g ρ (path p y x) u :=
  (phi p y).apply_symm_apply _

/-- P. 72, (17): `φ_y⁻¹(g_l(u)) = φ_x⁻¹(f_l(u))` for `l = l_{y,x}`. -/
@[montpellier "142, 72"]
theorem gT_eq_f (y x : T) (u : Γ) : gT ρ p y x u = (phi p x).symm (f ρ (path p y x) u) := by
  rw [MulEquiv.eq_symm_apply]
  apply (transport (path p y x)).injective
  rw [transport_phi, phi_gT, transport_f]

/-- P. 73, (18): `g_{zy}(u) g_{yx}(u) = g_{zx}(u)`. -/
@[montpellier "142, 73"]
theorem gT_mul (x y z : T) (u : Γ) : gT ρ p z y u * gT ρ p y x u = gT ρ p z x u := by
  apply (phi p z).injective
  have h : path p z x = path p y x ≫ path p z y := by
    rw [path, path, path, ← p.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [map_mul, phi_gT ρ p z x, h, g_comp, ← phi_gT, ← phi_gT, transport_phi]

theorem gT_self (x : T) (u : Γ) : gT ρ p x x u = 1 :=
  mul_eq_left.1 (gT_mul ρ p x x x u)

/-- P. 73, (19): `g_{x_n,x_0} = g_{x_n,x_{n-1}} ⋯ g_{x_1,x_0}`. -/
@[montpellier "142, 73"]
theorem gT_sequence (x : ℕ → T) (u : Γ) (n : ℕ) :
    gT ρ p (x n) (x 0) u =
      ((List.range n).reverse.map fun i => gT ρ p (x (i + 1)) (x i) u).prod := by
  induction n with
  | zero => exact gT_self ρ p _ u
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ← ih, gT_mul]

/-- P. 74, (23): for a functor `q : S → T` between `1`-connected groupoids over `C`, the elements
`g^{S}_{y,x}(u)` and `g^{T}_{q(y),q(x)}(u)` correspond: they have the same image in the
`π₁(C, p(q(t)))`, for all `t`. The isomorphism `ψ : π₁(C; S) → π₁(C; T)` of the page is the one
compatible with these evaluations. -/
@[montpellier "142, 74"]
theorem gT_comp {S : Type*} [Groupoid S] [∀ x y : S, Unique (x ⟶ y)] (q : S ⥤ T) (y x t : S)
    (u : Γ) :
    phi (q ⋙ p) t (gT ρ (q ⋙ p) y x u) = phi p (q.obj t) (gT ρ p (q.obj y) (q.obj x) u) := by
  have h : ∀ y x : S, path (q ⋙ p) y x = path p (q.obj y) (q.obj x) := fun y x =>
    congrArg p.map (Subsingleton.elim _ _)
  rw [← transport_phi (q ⋙ p) y t, ← transport_phi p (q.obj y) (q.obj t), phi_gT, phi_gT, h, h]

end Trivialisation

/-! ### The behaviour in `u` -/

/-- P. 77, (29): `g_l(uv) = ᵘg_l(v) · g_l(u)`. -/
@[montpellier "142, 77"]
theorem g_mul {x y : C} (l : x ⟶ y) (u v : Γ) :
    g ρ l (u * v) = act ρ y u (g ρ l v) * g ρ l u :=
  End.ext (by simp [ObjAut.map_comp, ObjAut.map_inv])

/-- P. 77, (29), second form: `g_l⁻¹(uv) = g_l⁻¹(u) · ᵘg_l⁻¹(v)`; `g_l⁻¹` is a `1`-cocycle. -/
@[montpellier "142, 77"]
theorem g_inv_mul {x y : C} (l : x ⟶ y) (u v : Γ) :
    (g ρ l (u * v))⁻¹ = (g ρ l u)⁻¹ * act ρ y u (g ρ l v)⁻¹ := by
  rw [g_mul, mul_inv_rev, map_inv]

/-- P. 77, (30): `f_l(uv) = f_l(u) · ᵘf_l(v)`; `f_l` is a `1`-cocycle. -/
@[montpellier "142, 77"]
theorem f_mul {x y : C} (l : x ⟶ y) (u v : Γ) :
    f ρ l (u * v) = f ρ l u * act ρ x u (f ρ l v) :=
  End.ext (by simp [ObjAut.map_comp, ObjAut.map_inv])

/-! ### Change of the arrow -/

/-- P. 78, (31): for `l' = la`, `f_{l'}(u) = a⁻¹ · f_l(u) · ᵘa`. -/
@[montpellier "142, 78"]
theorem f_comp_right {x y : C} (l : x ⟶ y) (a : End x) (u : Γ) :
    f ρ (a.asHom ≫ l) u = a⁻¹ * f ρ l u * act ρ x u a :=
  End.ext (by simp [ObjAut.map_comp, inv_asHom])

/-- P. 78, (31): for `l' = bl`, `g_{l'}(u) = ᵘb · g_l(u) · b⁻¹`. -/
@[montpellier "142, 78"]
theorem g_comp_left {x y : C} (l : x ⟶ y) (b : End y) (u : Γ) :
    g ρ (l ≫ b.asHom) u = act ρ y u b * g ρ l u * b⁻¹ :=
  End.ext (by simp [ObjAut.map_comp, inv_asHom])

end Grothendieck.Folder142
