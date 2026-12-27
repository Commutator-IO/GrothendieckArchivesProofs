/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 146, pages 8, 93 and 94: a groupoid with a group of operators

A group `μ` operates on a groupoid `Φ`, strictly: on the objects and on the arrows, by functors that
compose exactly. Page 8 attaches to an object `x` the group (17) of the pairs `(α, l)`, with
`α ∈ μ` and `l` an arrow from `α x` to `x`, and the law (18). It is an extension of the subgroup of
the `α` for which `α x` and `x` are joined, by the group of loops at `x`.

Pages 93 and 94 take the case where the objects of `Φ` form a torsor under `μ`, and `Φ` is
connected. They find an extension `1 → π → 𝓔_Φ → μ → 1`, from which `Φ` can be built again, and
conclude with an equivalence of categories (17) between these groupoids and the extensions of `μ` by
`π`. The page builds the extension without a base point, by identifying to one another the sets
`Hom(x, y)` that correspond by `μ`. Here a base point is chosen, and the extension is the group of
page 8. What is proved is the correspondence between the objects: every `Φ` is described by its
extension, every extension comes from a groupoid. The arrows of the two categories of (17) are not
treated.

## Main results

* `StrictAction`, `MixedGroup`: the operators, and the group (17) of page 8 with the law (18);
* `MixedGroup.proj`, `MixedGroup.loop`, `MixedGroup.range_loop`, `MixedGroup.proj_surjective`: the
  exact sequence;
* `MixedGroup.commute_loop`: the extension is central under the hypotheses of page 93;
* `MixedGroup.homEquiv`, `homEquiv_comp`, `homEquiv_map`: pages 93 and 94, the arrows of `Φ` between
  `u x` and `v x` are the elements of the extension over `v⁻¹ u`;
* `ExtGroupoid`, `ExtGroupoid.mixedEquiv`: the groupoid of an extension of `μ`, with the operation
  of `μ`, and the extension found again.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Grothendieck.Folder146

/-- An operation of a group `μ` on a groupoid `C` by functors that compose strictly. The operation
on the objects is given beforehand. -/
@[montpellier "146, 93"]
structure StrictAction (μ : Type w) (C : Type u) [Group μ] [Groupoid.{v} C] [MulAction μ C] where
  /-- the operation on the arrows -/
  map : ∀ (α : μ) {x y : C}, (x ⟶ y) → (α • x ⟶ α • y)
  map_id : ∀ (α : μ) (x : C), map α (𝟙 x) = 𝟙 (α • x)
  map_comp : ∀ (α : μ) {x y z : C} (f : x ⟶ y) (g : y ⟶ z), map α (f ≫ g) = map α f ≫ map α g
  map_one : ∀ {x y : C} (f : x ⟶ y),
    map 1 f = eqToHom (one_smul μ x) ≫ f ≫ eqToHom (one_smul μ y).symm
  map_mul : ∀ (α β : μ) {x y : C} (f : x ⟶ y),
    map (α * β) f = eqToHom (mul_smul α β x) ≫ map α (map β f) ≫ eqToHom (mul_smul α β y).symm

namespace StrictAction

variable {μ : Type w} {C : Type u} [Group μ] [Groupoid.{v} C] [MulAction μ C] (T : StrictAction μ C)

theorem map_eqToHom (α : μ) {x y : C} (h : x = y) :
    T.map α (eqToHom h) = eqToHom (congrArg (α • ·) h) := by
  subst h
  exact T.map_id α x

theorem map_congr {α β : μ} (h : α = β) {x y : C} (f : x ⟶ y) :
    T.map α f = eqToHom (by rw [h]) ≫ T.map β f ≫ eqToHom (by rw [h]) := by
  subst h
  simp

theorem map_map_inv (α : μ) {x y : C} (f : x ⟶ y) :
    T.map α (T.map α⁻¹ f) = eqToHom (smul_inv_smul α x) ≫ f ≫ eqToHom (smul_inv_smul α y).symm := by
  have h := T.map_mul α α⁻¹ f
  rw [T.map_congr (mul_inv_cancel α), T.map_one] at h
  have h' := congrArg (fun k => eqToHom (mul_smul α α⁻¹ x).symm ≫ k ≫ eqToHom (mul_smul α α⁻¹ y)) h
  simpa using h'.symm

theorem map_inv_map (α : μ) {x y : C} (f : x ⟶ y) :
    T.map α⁻¹ (T.map α f) = eqToHom (inv_smul_smul α x) ≫ f ≫ eqToHom (inv_smul_smul α y).symm := by
  have h := T.map_mul α⁻¹ α f
  rw [T.map_congr (inv_mul_cancel α), T.map_one] at h
  have h' := congrArg (fun k => eqToHom (mul_smul α⁻¹ α x).symm ≫ k ≫ eqToHom (mul_smul α⁻¹ α y)) h
  simpa using h'.symm

end StrictAction

variable {μ : Type w} {C : Type u} [Group μ] [Groupoid.{v} C] [MulAction μ C]

/-- **146, page 8, (17).** The pairs `(α, l)` with `l` an arrow from `α x` to `x`. -/
@[montpellier "146, 8", ext (iff := false)]
structure MixedGroup (T : StrictAction μ C) (x : C) where
  /-- the operator -/
  op : μ
  /-- the arrow -/
  arr : op • x ⟶ x

namespace MixedGroup

variable {T : StrictAction μ C} {x : C}

theorem ext' {m n : MixedGroup T x} (h : m.op = n.op)
    (h' : m.arr = eqToHom (by rw [h]) ≫ n.arr) : m = n := by
  obtain ⟨α, l⟩ := m
  obtain ⟨β, k⟩ := n
  obtain rfl : α = β := h
  simpa using h'

/-- **146, page 8, (18).** The law `(l, α) (l', α') = (l ∘ α(l'), α α')`. -/
@[montpellier "146, 8"]
instance : Mul (MixedGroup T x) where
  mul m n := ⟨m.op * n.op, eqToHom (mul_smul _ _ _) ≫ T.map m.op n.arr ≫ m.arr⟩

theorem mul_op (m n : MixedGroup T x) : (m * n).op = m.op * n.op := rfl

theorem mul_arr (m n : MixedGroup T x) :
    (m * n).arr = eqToHom (mul_smul _ _ _) ≫ T.map m.op n.arr ≫ m.arr := rfl

instance : One (MixedGroup T x) := ⟨⟨1, eqToHom (one_smul _ _)⟩⟩

theorem one_op : (1 : MixedGroup T x).op = 1 := rfl

theorem one_arr : (1 : MixedGroup T x).arr = eqToHom (one_smul _ _) := rfl

noncomputable instance : Inv (MixedGroup T x) :=
  ⟨fun m => ⟨m.op⁻¹, T.map m.op⁻¹ (inv m.arr) ≫ eqToHom (inv_smul_smul _ _)⟩⟩

theorem inv_op (m : MixedGroup T x) : m⁻¹.op = m.op⁻¹ := rfl

theorem inv_arr (m : MixedGroup T x) :
    m⁻¹.arr = T.map m.op⁻¹ (inv m.arr) ≫ eqToHom (inv_smul_smul _ _) := rfl

noncomputable instance : Group (MixedGroup T x) where
  mul_assoc m n p := by
    refine ext' (mul_assoc _ _ _) ?_
    simp [mul_arr, mul_op, T.map_mul, T.map_comp, T.map_eqToHom]
  one_mul m := by
    refine ext' (one_mul _) ?_
    simp [mul_arr, one_op, one_arr, T.map_one]
  mul_one m := by
    refine ext' (mul_one _) ?_
    simp [mul_arr, one_arr, T.map_eqToHom]
  inv_mul_cancel m := by
    refine ext' (inv_mul_cancel _) ?_
    change eqToHom _ ≫ T.map m.op⁻¹ m.arr ≫ T.map m.op⁻¹ (inv m.arr) ≫ eqToHom _ = _
    rw [← Category.assoc (T.map _ _), ← T.map_comp, IsIso.hom_inv_id, T.map_id]
    simp [one_arr]

variable (T x) in
/-- The projection of the extension on the group of operators. -/
@[montpellier "146, 8"]
def proj : MixedGroup T x →* μ where
  toFun := op
  map_one' := rfl
  map_mul' _ _ := rfl

variable (T x) in
/-- The loops at `x`, as elements of the group (17). -/
@[montpellier "146, 8"]
def loop : End x →* MixedGroup T x where
  toFun k := ⟨1, eqToHom (one_smul _ _) ≫ k.asHom⟩
  map_one' := ext' rfl (by simp [one_arr])
  map_mul' k l := by
    refine ext' (one_mul 1).symm ?_
    simp [mul_arr, T.map_one]

theorem loop_injective : Function.Injective (loop T x) := by
  intro k l h
  have h' : eqToHom (one_smul μ x) ≫ k.asHom = eqToHom (one_smul μ x) ≫ l.asHom := by
    have := congrArg (fun m : MixedGroup T x => (⟨m.op, m.arr⟩ : Σ α : μ, (α • x ⟶ x))) h
    exact eq_of_heq (Sigma.mk.inj this).2
  exact End.ext ((cancel_epi _).1 h')

/-- The extension is exact in the middle. -/
@[montpellier "146, 8"]
theorem range_loop : (loop T x).range = (proj T x).ker := by
  ext m
  constructor
  · rintro ⟨k, rfl⟩
    rfl
  · intro h
    have h : m.op = 1 := h
    refine ⟨.of (eqToHom (by rw [h, one_smul]) ≫ m.arr), ext' h.symm ?_⟩
    simp [loop]

/-- An operator is in the image if and only if it sends `x` to an object joined to `x`. -/
theorem mem_range_proj {α : μ} : α ∈ (proj T x).range ↔ Nonempty (α • x ⟶ x) :=
  ⟨fun ⟨m, hm⟩ => ⟨eqToHom (by rw [← hm]; rfl) ≫ m.arr⟩, fun ⟨l⟩ => ⟨⟨α, l⟩, rfl⟩⟩

/-- When the groupoid is connected, the projection is surjective. -/
@[montpellier "146, 94"]
theorem proj_surjective (hC : ∀ y z : C, Nonempty (y ⟶ z)) : Function.Surjective (proj T x) :=
  fun _ => mem_range_proj.2 (hC _ _)

/-- The conjugate of a loop `k` by `(α, l)` is the loop `l ∘ α(k) ∘ l⁻¹`. -/
theorem conj_loop (m : MixedGroup T x) (k : End x) :
    m * loop T x k * m⁻¹ = loop T x (.of (inv m.arr ≫ T.map m.op k.asHom ≫ m.arr)) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine ext' (by simp [mul_op, loop]) ?_
  simp only [mul_arr, loop, MonoidHom.coe_mk, OneHom.coe_mk, T.map_comp, T.map_eqToHom, T.map_one]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    IsIso.hom_inv_id_assoc]
  exact (eqToHom_trans_assoc _ _ _).symm

/-- **146, page 94, in the margin.** The extension is central under the hypotheses of the page: here
`θ` is the operation of one element of `π`, a loop at each object, which commutes with the arrows of
`C` and is respected by the operators. -/
@[montpellier "146, 94"]
theorem commute_loop (θ : ∀ y : C, y ⟶ y) (hθ : ∀ {y z : C} (f : y ⟶ z), θ y ≫ f = f ≫ θ z)
    (hT : ∀ (α : μ) (y : C), T.map α (θ y) = θ (α • y)) (m : MixedGroup T x) :
    Commute m (loop T x (.of (θ x))) := by
  refine mul_inv_eq_iff_eq_mul.1 ((conj_loop m _).trans (congrArg _ (End.ext ?_)))
  change inv m.arr ≫ T.map m.op (θ x) ≫ m.arr = θ x
  rw [hT, hθ, IsIso.inv_hom_id_assoc]

/-! ### Pages 93 and 94: the case of a torsor of objects -/

variable (T x) in
/-- **146, page 93.** The arrows from `u x` to `v x` correspond to the elements of the extension
over `v⁻¹ u`: the arrow is moved by `v⁻¹`. -/
@[montpellier "146, 93"]
def homEquiv (u v : μ) : (u • x ⟶ v • x) ≃ {m : MixedGroup T x // proj T x m = v⁻¹ * u} where
  toFun f := ⟨⟨v⁻¹ * u, eqToHom (mul_smul _ _ _) ≫ T.map v⁻¹ f ≫ eqToHom (inv_smul_smul _ _)⟩, rfl⟩
  invFun m := eqToHom (by
      have h : m.val.op = v⁻¹ * u := m.property
      rw [h, ← mul_smul, mul_inv_cancel_left]) ≫ T.map v m.val.arr
  left_inv f := by
    simp [T.map_comp, T.map_eqToHom, T.map_map_inv]
  right_inv m := by
    refine Subtype.ext (ext' m.property.symm ?_)
    simp [T.map_comp, T.map_eqToHom, T.map_inv_map]

theorem eqToHom_comp_three {a b c d z : C} (h : a = d) (h₁ : a = b) (h₂ : b = c) (h₃ : c = d)
    (f : d ⟶ z) : eqToHom h ≫ f = eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃ ≫ f := by
  simp

/-- **146, page 93.** The composition of arrows is the multiplication of the extension. -/
@[montpellier "146, 93"]
theorem homEquiv_comp {u v w : μ} (f : u • x ⟶ v • x) (g : v • x ⟶ w • x) :
    (homEquiv T x u w (f ≫ g)).val =
      (homEquiv T x v w g).val * (homEquiv T x u v f).val := by
  refine ext' ?_ ?_
  · change w⁻¹ * u = w⁻¹ * v * (v⁻¹ * u)
    group
  · rw [mul_arr]
    simp only [homEquiv, Equiv.coe_fn_mk, T.map_comp, T.map_eqToHom]
    have h : T.map (w⁻¹ * v) (T.map v⁻¹ f) =
        eqToHom (by simp [mul_smul]) ≫ T.map w⁻¹ f ≫ eqToHom (by simp [mul_smul]) := by
      rw [T.map_mul, T.map_map_inv]
      simp [T.map_comp, T.map_eqToHom]
    rw [h]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact eqToHom_comp_three (C := C) _ _ _ _ _

/-- **146, page 93.** The identification is stable by the operators: the arrows `f` and `γ f` have
the same image. The two groups `v⁻¹ u` and `(γ v)⁻¹ (γ u)` are equal. -/
@[montpellier "146, 93"]
theorem homEquiv_map (γ u v : μ) (f : u • x ⟶ v • x) :
    (homEquiv T x (γ * u) (γ * v)
      (eqToHom (mul_smul _ _ _) ≫ T.map γ f ≫ eqToHom (mul_smul _ _ _).symm)).val =
      (homEquiv T x u v f).val := by
  refine ext' ?_ ?_
  · change (γ * v)⁻¹ * (γ * u) = v⁻¹ * u
    group
  · simp only [homEquiv, Equiv.coe_fn_mk, T.map_comp, T.map_eqToHom]
    have h : T.map (γ * v)⁻¹ (T.map γ f) =
        eqToHom (by simp [mul_smul]) ≫ T.map v⁻¹ f ≫ eqToHom (by simp [mul_smul]) := by
      rw [T.map_congr (mul_inv_rev γ v), T.map_mul, T.map_inv_map]
      simp [T.map_comp, T.map_eqToHom]
    rw [h]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact (eqToHom_trans_assoc _ _ _).symm

end MixedGroup

/-! ### The groupoid of an extension -/

/-- **146, page 94.** The groupoid that an extension `p : 𝓔 → μ` gives. The objects are the elements
of `μ`, which is the torsor with a base point. -/
@[montpellier "146, 94"]
structure ExtGroupoid {𝓔 : Type v} [Group 𝓔] (p : 𝓔 →* μ) where
  /-- the element of the torsor -/
  pt : μ

namespace ExtGroupoid

variable {𝓔 : Type v} [Group 𝓔] {p : 𝓔 →* μ}

/-- The arrows from `u` to `v` are the elements of `𝓔` over `v⁻¹ u`. -/
@[montpellier "146, 94"]
instance : Groupoid.{v} (ExtGroupoid p) where
  Hom u v := {e : 𝓔 // p e = v.pt⁻¹ * u.pt}
  id u := ⟨1, by simp⟩
  comp {u v w} e f := ⟨f.val * e.val, by rw [map_mul, e.property, f.property]; group⟩
  inv {u v} e := ⟨e.val⁻¹, by rw [map_inv, e.property]; group⟩
  id_comp e := Subtype.ext (mul_one _)
  comp_id e := Subtype.ext (one_mul _)
  assoc e f g := Subtype.ext (mul_assoc _ _ _).symm
  inv_comp e := Subtype.ext (mul_inv_cancel _)
  comp_inv e := Subtype.ext (inv_mul_cancel _)

/-- The element of `𝓔` underlying an arrow. -/
def val {u v : ExtGroupoid p} (f : u ⟶ v) : 𝓔 := Subtype.val f

theorem p_val {u v : ExtGroupoid p} (f : u ⟶ v) : p (val f) = v.pt⁻¹ * u.pt := Subtype.property f

theorem hom_ext {u v : ExtGroupoid p} {f g : u ⟶ v} (h : val f = val g) : f = g := Subtype.ext h

theorem val_comp {u v w : ExtGroupoid p} (f : u ⟶ v) (g : v ⟶ w) :
    val (f ≫ g) = val g * val f := rfl

theorem val_eqToHom {u v : ExtGroupoid p} (h : u = v) : val (eqToHom h) = 1 := by
  subst h
  rfl

/-- The operation of `μ` on the objects, by translation. -/
instance : MulAction μ (ExtGroupoid p) where
  smul α u := ⟨α * u.pt⟩
  one_smul _ := congrArg mk (one_mul _)
  mul_smul _ _ _ := congrArg mk (mul_assoc _ _ _)

theorem smul_pt (α : μ) (u : ExtGroupoid p) : (α • u).pt = α * u.pt := rfl

variable (p) in
/-- **146, page 94.** The operation of `μ` on the groupoid of an extension. It does not change the
underlying element of `𝓔`. -/
@[montpellier "146, 94"]
def action : StrictAction μ (ExtGroupoid p) where
  map α u v f := ⟨val f, by rw [p_val, smul_pt, smul_pt]; group⟩
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl
  map_one f := hom_ext (by simp only [val_comp, val_eqToHom, mul_one, one_mul]; rfl)
  map_mul α β _ _ f := hom_ext (by simp only [val_comp, val_eqToHom, mul_one, one_mul]; rfl)

/-- The operation on the objects is simply transitive. -/
theorem existsUnique_smul (u v : ExtGroupoid p) : ∃! α : μ, α • u = v :=
  ⟨v.pt * u.pt⁻¹, congrArg mk (inv_mul_cancel_right _ _), fun α h => by
    rw [← h, smul_pt, mul_inv_cancel_right]⟩

/-- When the extension is surjective on `μ`, the groupoid is connected. -/
theorem nonempty_hom (hp : Function.Surjective p) (u v : ExtGroupoid p) : Nonempty (u ⟶ v) := by
  obtain ⟨e, he⟩ := hp (v.pt⁻¹ * u.pt)
  exact ⟨⟨e, he⟩⟩

variable (p) in
/-- **146, page 94.** The extension attached to the groupoid of an extension is this extension. -/
@[montpellier "146, 94"]
def mixedEquiv : MixedGroup (action p) (⟨1⟩ : ExtGroupoid p) ≃* 𝓔 where
  toFun m := val m.arr
  invFun e := ⟨p e, ⟨e, by rw [smul_pt]; group⟩⟩
  left_inv m := by
    have h : p (val m.arr) = m.op := by rw [p_val, smul_pt]; group
    refine MixedGroup.ext' h (hom_ext ?_)
    rw [val_comp, val_eqToHom, mul_one]
    rfl
  right_inv _ := rfl
  map_mul' m n := by
    rw [MixedGroup.mul_arr, val_comp, val_comp, val_eqToHom, mul_one]
    rfl

/-- The isomorphism is compatible with the projections on `μ`. -/
@[montpellier "146, 94"]
theorem p_mixedEquiv (m : MixedGroup (action p) (⟨1⟩ : ExtGroupoid p)) :
    p (mixedEquiv p m) = MixedGroup.proj _ _ m := by
  refine (p_val m.arr).trans ?_
  rw [smul_pt]
  simp [MixedGroup.proj]

end ExtGroupoid

end Grothendieck.Folder146
