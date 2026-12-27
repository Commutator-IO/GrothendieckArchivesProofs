/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 145, pages 24 and 32 to 37: automorphisms with their rectifiers

Let `π` be a group with a family of elements `lᵢ`. An automorphism `u` that permutes the conjugacy
classes of the `lᵢ`, up to a multiplier `p`, is written `u(lᵢ) = gᵢ l_{σ(i)}ᵖ gᵢ⁻¹`. The pages call
the `gᵢ` « rectificateurs » and form the group of the systems `(p, σ, g₀, g₁, g_∞)`.

On the pages `π` is the profinite completion of the group `⟨l₀, l₁, l_∞ ∣ l_∞ l₁ l₀ = 1⟩`, with
`p ∈ ℤ̂*`, and `u` is determined by the system. Here `π` is any group with any family `l`, `p = ±1`,
and `u` is part of the data: this is the discrete case, the `S𝓔` of the pages.

## Main results

* `Rectified`, its group law `mul_g` (page 32, (8)) and `cocycle` (page 24, (24)), `pow_mul`
  (page 24, (23));
* `incl`, `incl_mul`, `conj_incl`: pages 32 and 33, (6), (9), (10);
* `ker_toAut_iff`: page 32, the systems over the identity;
* `conj_g`, `commute_iff`: pages 36 and 37, (15), (16), (17) and the condition b);
* `rel13_iff`: page 35, the systems with trivial rectifiers for `π_{0,3}`.
-/

@[expose] public section

namespace Grothendieck.Folder145

variable {π ι : Type*} [Group π]

/-- P. 32, (1) and (3): the systems `(p, σ, (gᵢ))` with the automorphism `u` that they define,
`u(lᵢ) = int(gᵢ)(l_{σ(i)}ᵖ)`. Here `p = ±1`. -/
@[montpellier "145, 32", ext]
structure Rectified (l : ι → π) where
  /-- The automorphism. -/
  u : MulAut π
  /-- The multiplier. -/
  p : ℤˣ
  /-- The permutation. -/
  σ : Equiv.Perm ι
  /-- The rectifiers. -/
  g : ι → π
  /-- The action of `u` on the `lᵢ`. -/
  apply_l : ∀ i, u (l i) = g i * l (σ i) ^ (p : ℤ) * (g i)⁻¹

namespace Rectified

variable {l : ι → π}

theorem apply_l_zpow (x : Rectified l) (i : ι) (n : ℤ) :
    x.u (l i ^ n) = x.g i * l (x.σ i) ^ ((x.p : ℤ) * n) * (x.g i)⁻¹ := by
  rw [map_zpow, x.apply_l, conj_zpow, ← zpow_mul]

instance : Mul (Rectified l) where
  mul x y :=
    { u := x.u * y.u
      p := x.p * y.p
      σ := x.σ * y.σ
      g := fun i => x.u (y.g i) * x.g (y.σ i)
      apply_l := fun i => by
        rw [MulAut.mul_apply, y.apply_l, map_mul, map_mul, map_inv, x.apply_l_zpow, Units.val_mul,
          Equiv.Perm.mul_apply]
        group }

instance : One (Rectified l) where
  one := { u := 1, p := 1, σ := 1, g := fun _ => 1, apply_l := fun i => by simp }

instance : Inv (Rectified l) where
  inv x :=
    { u := x.u⁻¹
      p := x.p⁻¹
      σ := x.σ⁻¹
      g := fun i => x.u⁻¹ (x.g (x.σ⁻¹ i))⁻¹
      apply_l := fun i => by
        have h := x.apply_l_zpow (x.σ⁻¹ i) (x.p⁻¹ : ℤˣ)
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, zpow_one,
          show x.σ (x.σ⁻¹ i) = i from x.σ.apply_symm_apply i] at h
        apply x.u.injective
        rw [map_mul, map_mul, h]
        simp only [map_inv, MulAut.apply_inv_self]
        group }

@[simp] theorem mul_u (x y : Rectified l) : (x * y).u = x.u * y.u := rfl
@[simp] theorem mul_p (x y : Rectified l) : (x * y).p = x.p * y.p := rfl
@[simp] theorem mul_σ (x y : Rectified l) : (x * y).σ = x.σ * y.σ := rfl

/-- P. 32, (8): the rectifiers of a product. -/
@[montpellier "145, 32", simp]
theorem mul_g (x y : Rectified l) (i : ι) : (x * y).g i = x.u (y.g i) * x.g (y.σ i) := rfl

@[simp] theorem one_u : (1 : Rectified l).u = 1 := rfl
@[simp] theorem one_p : (1 : Rectified l).p = 1 := rfl
@[simp] theorem one_σ : (1 : Rectified l).σ = 1 := rfl
@[simp] theorem one_g (i : ι) : (1 : Rectified l).g i = 1 := rfl
@[simp] theorem inv_u (x : Rectified l) : x⁻¹.u = x.u⁻¹ := rfl
@[simp] theorem inv_p (x : Rectified l) : x⁻¹.p = x.p⁻¹ := rfl
@[simp] theorem inv_σ (x : Rectified l) : x⁻¹.σ = x.σ⁻¹ := rfl
@[simp] theorem inv_g (x : Rectified l) (i : ι) : x⁻¹.g i = x.u⁻¹ (x.g (x.σ⁻¹ i))⁻¹ := rfl

/-- P. 32: the systems form a group for the law (8). -/
@[montpellier "145, 32"]
instance : Group (Rectified l) where
  mul_assoc x y z := Rectified.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _) <| by
    funext i
    simp [mul_assoc]
  one_mul x := Rectified.ext (one_mul _) (one_mul _) (one_mul _) <| by
    funext i
    simp
  mul_one x := Rectified.ext (mul_one _) (mul_one _) (mul_one _) <| by
    funext i
    simp
  inv_mul_cancel x := Rectified.ext (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _) <| by
    funext i
    simp

/-- P. 32, (4): the projection to the automorphisms. -/
@[montpellier "145, 32"]
def toAut : Rectified l →* MulAut π where
  toFun := u
  map_one' := rfl
  map_mul' _ _ := rfl

/-- P. 24, (23), written with the `gᵢ` of page 32, which are the inverses of those of page 24:
`vu(lᵢ) = int(v(gᵢ) hᵢ)(lᵢ^{pq})` when `u` and `v` have the trivial permutation. -/
@[montpellier "145, 24"]
theorem pow_mul (v u : Rectified l) (hu : u.σ = 1) (hv : v.σ = 1) (i : ι) :
    (v * u).u (l i) = v.u (u.g i) * v.g i * l i ^ ((v.p * u.p : ℤˣ) : ℤ) *
      (v.u (u.g i) * v.g i)⁻¹ := by
  have h := (v * u).apply_l i
  rwa [mul_σ, hu, hv, mul_g, hu, mul_p] at h

/-- P. 24, (24): on the systems with trivial permutation, `gᵢ(vu) = v(gᵢ(u)) gᵢ(v)`. This is for the
`gᵢ` of page 32. On the facsimile the exponents `-1` of (21) and (23) are in a darker ink, as if
added later; the inverses `gᵢ⁻¹` satisfy the formula with the two factors exchanged. -/
@[montpellier "145, 24"]
theorem cocycle (v u : Rectified l) (hu : u.σ = 1) (i : ι) :
    (v * u).g i = v.u (u.g i) * v.g i := by
  rw [mul_g, hu, Equiv.Perm.one_apply]

/-! ### The systems over the inner automorphisms -/

variable (l) in
/-- P. 32, (6): the system `i(g; α) = (1, 1, (g lᵢ^{αᵢ}))`, over `int(g)` (formula (7)). -/
@[montpellier "145, 32"]
def incl (g : π) (α : ι → ℤ) : Rectified l where
  u := MulAut.conj g
  p := 1
  σ := 1
  g i := g * l i ^ α i
  apply_l i := by
    rw [MulAut.conj_apply, Units.val_one, zpow_one, Equiv.Perm.one_apply]
    group

/-- P. 32, (5): `i` is a homomorphism `π × ℤ^ι → S`. -/
@[montpellier "145, 32"]
theorem incl_mul_incl (g h : π) (α β : ι → ℤ) :
    incl l g α * incl l h β = incl l (g * h) (α + β) := by
  refine Rectified.ext (map_mul _ _ _).symm (one_mul _) (one_mul _) ?_
  funext i
  change g * (h * l i ^ β i) * g⁻¹ * (g * l i ^ α i) = g * h * l i ^ (α i + β i)
  rw [add_comm, zpow_add]
  group

/-- P. 33, (9): `i(g; α)(p, σ, (gᵢ)) = (p, σ, (g gᵢ l_{σ(i)}^{α_{σ(i)}}))`. -/
@[montpellier "145, 33"]
theorem incl_mul (g : π) (α : ι → ℤ) (x : Rectified l) :
    (incl l g α * x).p = x.p ∧ (incl l g α * x).σ = x.σ ∧
      ∀ i, (incl l g α * x).g i = g * x.g i * l (x.σ i) ^ α (x.σ i) := by
  refine ⟨one_mul _, one_mul _, fun i => ?_⟩
  change g * x.g i * g⁻¹ * (g * l (x.σ i) ^ α (x.σ i)) = _
  group

/-- P. 33, (10): `ũ i(g; α) ũ⁻¹ = i(u(g); (p α_{σ⁻¹(i)}))`. -/
@[montpellier "145, 33"]
theorem conj_incl (x : Rectified l) (g : π) (α : ι → ℤ) :
    x * incl l g α * x⁻¹ = incl l (x.u g) fun i => x.p * α (x.σ⁻¹ i) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Rectified.ext ?_ (mul_comm _ _) ?_ ?_
  · refine MulEquiv.ext fun k => ?_
    change x.u (g * k * g⁻¹) = x.u g * x.u k * (x.u g)⁻¹
    rw [map_mul, map_mul, map_inv]
  · change x.σ * 1 = 1 * x.σ
    rw [mul_one, one_mul]
  · funext i
    rw [(incl_mul _ _ _).2.2, mul_g]
    change x.u (g * l i ^ α i) * x.g i = _
    rw [map_mul, x.apply_l_zpow, show x.σ⁻¹ (x.σ i) = i from x.σ.symm_apply_apply i]
    group

/-- P. 32, margin, in the present setting: a system with `p = 1` and `σ = 1` lies over the identity
of `π` if and only if every `gᵢ` commutes with `lᵢ`. When the centraliser of `lᵢ` is `⟨lᵢ⟩`, as in
a free group for an element of a basis, these are the systems `i(1; α)`. The page writes `i(π̂)` for
the kernel; by (7) it is the image of the second factor. -/
@[montpellier "145, 32"]
theorem ker_toAut_iff (hl : ∀ i, Subgroup.centralizer {l i} = Subgroup.zpowers (l i))
    (x : Rectified l) : x.u = 1 ∧ x.p = 1 ∧ x.σ = 1 ↔ ∃ α, x = incl l 1 α := by
  constructor
  · rintro ⟨hu, hp, hσ⟩
    have h : ∀ i, x.g i ∈ Subgroup.zpowers (l i) := fun i => by
      rw [← hl, Subgroup.mem_centralizer_singleton_iff]
      have h1 := x.apply_l i
      rw [hu, hp, hσ, MulAut.one_apply, Units.val_one, zpow_one, Equiv.Perm.one_apply] at h1
      exact mul_inv_eq_iff_eq_mul.1 h1.symm
    choose α hα using h
    refine ⟨α, Rectified.ext (hu.trans (map_one _).symm) hp hσ (funext fun i => ?_)⟩
    exact (hα i).symm.trans (one_mul _).symm
  · rintro ⟨α, rfl⟩
    exact ⟨map_one _, rfl, rfl⟩

/-! ### Conjugation by a system with trivial rectifiers -/

/-- P. 34: the systems with `gᵢ = 1` for every `i` form a subgroup. -/
@[montpellier "145, 34"]
def trivialRectifiers (l : ι → π) : Subgroup (Rectified l) where
  carrier := {x | ∀ i, x.g i = 1}
  one_mem' _ := rfl
  mul_mem' := fun {x y} hx hy i => by rw [mul_g, hx, hy, map_one, one_mul]
  inv_mem' := fun {x} hx i => by rw [inv_g, hx, inv_one, map_one]

/-- P. 36, (15) and (16): for `r = (p', τ, 1, 1, 1)`,
`int(r)(p, σ, (gᵢ)) = (p, τ σ τ⁻¹, (r(g_{τ⁻¹(i)})))`. Formula (15) is the case of the `ρ̃` of page
34. We read (16) as the case of the `σ̃₀' = (-1, σ₀, 1, 1, 1)` of the same page, whose automorphism
is `σ₀τ₀`. -/
@[montpellier "145, 36"]
theorem conj_g {r : Rectified l} (hr : r ∈ trivialRectifiers l) (x : Rectified l) :
    (r * x * r⁻¹).p = x.p ∧ (r * x * r⁻¹).σ = r.σ * x.σ * r.σ⁻¹ ∧
      ∀ i, (r * x * r⁻¹).g i = r.u (x.g (r.σ⁻¹ i)) := by
  refine ⟨mul_inv_cancel_comm _ _, rfl, fun i => ?_⟩
  have h : ∀ i, r.g i = 1 := hr
  have h' : ∀ i, r⁻¹.g i = 1 := (trivialRectifiers l).inv_mem hr
  rw [mul_g, h', map_one, one_mul, mul_g, h, mul_one, inv_σ]

/-- Pp. 36 and 37, (17) and b): when the `lᵢ` generate `π`, the system `x` commutes with
`r = (p', τ, 1, 1, 1)` if and only if `σ` commutes with `τ` and `g_{τ(i)} = r(gᵢ)` for every `i`.
For `ρ̃` this is (17), and for the `σ̃₀` of (16), read as in `conj_g`, it is b). -/
@[montpellier "145, 36"]
theorem commute_iff (hl : Subgroup.closure (Set.range l) = ⊤) {r : Rectified l}
    (hr : r ∈ trivialRectifiers l) (x : Rectified l) :
    Commute r x ↔ Commute r.σ x.σ ∧ ∀ i, x.g (r.σ i) = r.u (x.g i) := by
  have h : ∀ i, r.g i = 1 := hr
  constructor
  · intro hc
    have hc : r * x = x * r := hc
    refine ⟨congrArg σ hc, fun i => ?_⟩
    have h1 := congrFun (congrArg g hc) i
    rwa [mul_g, mul_g, h, h, mul_one, map_one, one_mul, eq_comm] at h1
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i, (r * x).g i = (x * r).g i := fun i => by
      rw [mul_g, mul_g, h, h, mul_one, map_one, one_mul, h2]
    refine Rectified.ext ?_ (mul_comm _ _) h1 (funext h3)
    refine MulEquiv.toMonoidHom_injective (MonoidHom.eq_of_eqOn_dense hl ?_)
    rintro _ ⟨i, rfl⟩
    change (r * x).u (l i) = (x * r).u (l i)
    have h4 : (r * x).σ i = (x * r).σ i := Equiv.congr_fun h1 i
    rw [apply_l, apply_l, h3, h4, mul_p, mul_p, mul_comm r.p]

end Rectified

/-! ### Trivial rectifiers for `π_{0,3}` -/

/-- The three generators `l₀, l₁, l_∞` of page 26, with `l_∞ l₁ l₀ = 1`, in the free group on
`l₀, l₁`; the index `2` stands for `∞`. -/
@[montpellier "145, 26"]
def gen03 : Fin 3 → FreeGroup (Fin 2) := ![.of 0, .of 1, (.of 1 * .of 0)⁻¹]

theorem gen03_rel : gen03 2 * gen03 1 * gen03 0 = 1 := by decide

/-- P. 35, for `p = ±1`: the couples `(p, σ)` such that `l_{σ(∞)}ᵖ l_{σ(1)}ᵖ l_{σ(0)}ᵖ = 1`, that is
the condition (2) of page 32 for trivial rectifiers, are those with `p = sg(σ)`, the group `Γ_P` of
page 34. -/
@[montpellier "145, 35"]
theorem rel13_iff : ∀ (p : ℤˣ) (σ : Equiv.Perm (Fin 3)),
    gen03 (σ 2) ^ (p : ℤ) * gen03 (σ 1) ^ (p : ℤ) * gen03 (σ 0) ^ (p : ℤ) = 1 ↔ p = σ.sign := by
  decide

/-- Formula (13) of page 35, read on the facsimile, has the three factors in the order `0, 1, ∞`,
opposite to that of (2) and (14). With the relation `l_∞ l₁ l₀ = 1` of page 26 the condition is then
`p = -sg(σ)`, which excludes the neutral element. So we read (13) in the order of (2), as in
`rel13_iff`. -/
theorem rel13_opposite_iff : ∀ (p : ℤˣ) (σ : Equiv.Perm (Fin 3)),
    gen03 (σ 0) ^ (p : ℤ) * gen03 (σ 1) ^ (p : ℤ) * gen03 (σ 2) ^ (p : ℤ) = 1 ↔ p = -σ.sign := by
  decide

end Grothendieck.Folder145
