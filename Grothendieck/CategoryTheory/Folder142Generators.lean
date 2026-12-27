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
# Folder 142, pages 69, 70 and 74 to 76: the action on generators of the groupoid

The action of an element `u` of `Γ` on the groupoid is known when the `g_l(u)` are known for the
arrows `l` of a system of generators (pages 69 and 70). Pages 74 to 76 apply this to a covering of
the space `X` by `1`-connected parts `T_α`: the `g^α_{y,x}(u)`, for `x`, `y` in `T_α`, determine all
the `g_l(u)`.

The proof of the page has two parts. The first is topological: the arrows `l^α_{y,x}` generate the
fundamental groupoid, by cutting a path into pieces contained in the `T_α`, or by descent when the
`T_α` are closed. It is **not** formalised, and is the hypothesis `hT` of `eq_of_gT_eq`. The second,
proved here, is that generators suffice. The remark of page 76, where one only takes the `x`, `y` in
a part `I_α` of `T_α`, is the same statement for the full subgroupoids on the `I_α`, which are again
`1`-connected.

## Main results

* `eq_of_g_eq`: the `g_l(u)`, for `l` in a system of generators, determine the action of `u`;
* `generated_star`: page 70, the generators given by arrows `l_x : x₀ → x`, for `x ≠ x₀`, and
  generators of `π₁(x₀)`;
* `eq_of_gT_eq`: page 75, for a family of `1`-connected groupoids.
-/

@[expose] public section

open CategoryTheory Grothendieck.Folder138

namespace Grothendieck.Folder142

variable {C Γ : Type*} [Groupoid C] [Group Γ]

/-- P. 69: the arrows of `X` form a system of generators of the groupoid: every arrow is obtained
from them and the identities by composition and inverses, that is, the only subgroupoid that
contains `X` and all the identities is the whole groupoid. -/
@[montpellier "142, 69"]
def Generates (X : ∀ x y : C, Set (x ⟶ y)) : Prop :=
  ∀ S : Subgroupoid C, S.IsWide → (∀ x y, X x y ⊆ S.arrows x y) → S = ⊤

/-- Two automorphisms of `C` that fix the objects and agree on a system of generators are equal. -/
theorem ext_of_generates {X : ∀ x y : C, Set (x ⟶ y)} (hX : Generates X)
    {θ ψ : ObjAut C} (h : ∀ x y, ∀ l ∈ X x y, θ.map l = ψ.map l) : θ = ψ := by
  let S : Subgroupoid C :=
    { arrows := fun x y => {l | θ.map l = ψ.map l}
      inv := fun {x y l} hl => by
        change θ.map _ = ψ.map _
        have hl : θ.map l = ψ.map l := hl
        rw [Groupoid.inv_eq_inv, ObjAut.map_inv, ObjAut.map_inv, hl]
      mul := fun {x y z l} hl {l'} hl' => by
        change θ.map _ = ψ.map _
        have hl : θ.map l = ψ.map l := hl
        have hl' : θ.map l' = ψ.map l' := hl'
        rw [ObjAut.map_comp, ObjAut.map_comp, hl, hl'] }
  have hS : S = ⊤ := hX S ⟨fun x => (θ.map_id x).trans (ψ.map_id x).symm⟩ h
  refine ObjAut.ext_map fun {x y} l => ?_
  have hl : l ∈ S.arrows x y := by
    rw [hS]
    trivial
  exact hl

variable (ρ ρ' : Γ →* ObjAut C)

/-- Pp. 69–70: the action of `u` is determined by the `g_l(u)`, for `l` in a system of generators of
the groupoid. The statement compares two actions, which may be the same, and two elements. -/
@[montpellier "142, 69–70"]
theorem eq_of_g_eq {X : ∀ x y : C, Set (x ⟶ y)} (hX : Generates X) {u u' : Γ}
    (h : ∀ x y, ∀ l ∈ X x y, g ρ l u = g ρ' l u') : ρ u = ρ' u' :=
  ext_of_generates hX fun x y l hl => by rw [map_eq_g, map_eq_g, h x y l hl]

/-- P. 70: the arrows `l_x : x₀ → x`, for `x ≠ x₀`, and the elements of a part `L` of `π₁(x₀)`. -/
@[montpellier "142, 70"]
inductive StarGenerator {x₀ : C} (l : ∀ x, x ≠ x₀ → (x₀ ⟶ x)) (L : Set (End x₀)) :
    ∀ x y : C, (x ⟶ y) → Prop
  | path (x : C) (hx : x ≠ x₀) : StarGenerator l L x₀ x (l x hx)
  | loop (a : End x₀) (ha : a ∈ L) : StarGenerator l L x₀ x₀ a.asHom

/-- P. 70: when `L` generates `π₁(x₀)`, these arrows generate the groupoid. -/
@[montpellier "142, 70"]
theorem generated_star {x₀ : C} (l : ∀ x, x ≠ x₀ → (x₀ ⟶ x)) (L : Set (End x₀))
    (hL : Subgroup.closure L = ⊤) :
    Generates fun x y => {k | StarGenerator l L x y k} := by
  intro S hw hS
  have hinv : ∀ {x y : C} {k : x ⟶ y}, k ∈ S.arrows x y → inv k ∈ S.arrows y x := fun hk => by
    rw [← Groupoid.inv_eq_inv]
    exact S.inv hk
  have hloop : ∀ a : End x₀, a.asHom ∈ S.arrows x₀ x₀ := by
    intro a
    have ha : a ∈ Subgroup.closure L := hL ▸ Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem a ha => exact hS _ _ (.loop a ha)
    | one => exact hw.wide x₀
    | mul a b _ _ ha hb => exact S.mul hb ha
    | inv a _ ha => exact S.inv ha
  have hpath : ∀ x, ∃ k : x₀ ⟶ x, k ∈ S.arrows x₀ x := by
    intro x
    by_cases hx : x = x₀
    · subst hx
      exact ⟨𝟙 _, hw.wide _⟩
    · exact ⟨l x hx, hS _ _ (.path x hx)⟩
  refine eq_top_iff.2 ?_
  rintro ⟨x, y, k⟩ -
  obtain ⟨a, ha⟩ := hpath x
  obtain ⟨b, hb⟩ := hpath y
  have h := S.mul (hinv ha) (S.mul (hloop (.of (a ≫ k ≫ inv b))) hb)
  have hk : inv a ≫ (a ≫ k ≫ inv b) ≫ b = k := by simp
  exact hk ▸ h

/-- P. 75: the arrows `l^α_{y,x}`, for `x`, `y` in `T_α`, of a family of functors
`p_α : T_α → C`. -/
@[montpellier "142, 75"]
inductive DirectArrow {A : Type*} {T : A → Type*} [∀ α, Groupoid (T α)]
    [∀ α, ∀ x y : T α, Unique (x ⟶ y)] (p : ∀ α, T α ⥤ C) : ∀ x y : C, (x ⟶ y) → Prop
  | mk (α : A) (y x : T α) : DirectArrow p _ _ (path (p α) y x)

/-- P. 75: when the arrows `l^α_{y,x}` generate the groupoid, the `g^α_{y,x}(u)` determine the
action of `u`, hence all the `g_l(u)`. On the page `C` is the profinite fundamental groupoid of `X`
on the rational points, and the `T_α` are `1`-connected parts that cover `X`; there it is for
topological reasons that the arrows generate, which is a hypothesis here. -/
@[montpellier "142, 75"]
theorem eq_of_gT_eq {A : Type*} {T : A → Type*} [∀ α, Groupoid (T α)]
    [∀ α, ∀ x y : T α, Unique (x ⟶ y)] (p : ∀ α, T α ⥤ C)
    (hT : Generates fun x y => {k | DirectArrow p x y k}) {u u' : Γ}
    (h : ∀ α (y x : T α), gT ρ (p α) y x u = gT ρ' (p α) y x u') : ρ u = ρ' u' := by
  refine eq_of_g_eq ρ ρ' hT ?_
  rintro _ _ _ ⟨α, y, x⟩
  rw [← phi_gT, ← phi_gT, h]

end Grothendieck.Folder142
