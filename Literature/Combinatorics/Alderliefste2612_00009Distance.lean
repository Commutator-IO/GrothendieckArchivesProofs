/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Grothendieck.Combinatorics.Folder79
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00009: the twist has a triangle iff the displacement is `≤ 3`

*Noncongruence towers of simultaneous triangulations, after Grothendieck*, by Alderliefste
(AI-produced research programme; not checked by a human), hexagon:2612.00009, version 2
(3 December 2026), Theorem 8.2.

Folder 79, pages 187–188, (30)–(32): for a homothety `λ` of a regular triangulated
2-polyhedron, condition a) of (30) (every edge of `A_λ` lies in a star) is reduced to the
existence of one triangle of `A_λ`, and this to a″) of (32): `λ⁻¹ s` is at distance `≤ 3` from
`s`, « pour un `s ∈ S`, ou tout `s ∈ S`, c'est kif-kif ». Finding
`79-homothety-distance-three` of `src/content/findings.ts`, whose Lean note lists « the bound
`≤ 3` itself (condition a)) » as not formalised.

## Main results

In the setting of `Folder79.homothety_dist_le_two` (the coset graph `H/U₀`, `σ² ∈ U₀`,
connected, its stars polygons of one order `n ≥ 3`, `H` acting on it, transitively on arcs), for
an `H`-equivariant permutation `λ` with the homothety condition (H1)
`A(s, t) ⟺ A(λs, λ⁻¹t)`, and the twisted graph `A_λ(u, t) ⟺ A(λ⁻¹u, t)` of `Folder79.twistGraph`:

* `twist_triangle_iff`: `A_λ` has a triangle (three distinct mutually adjacent vertices) iff
  `λ⁻¹ x` is at distance `≤ 3` from `x`, for any one vertex `x`;
* `dist_le_three_iff`: the distance is `≤ 3` at one vertex iff at every vertex (« kif-kif »);
* `twist_symm`, `twist_irrefl`: `A_λ` is a simple graph;
* `edgesInStars_iff` (condition (1) ⟺ (2)): every edge of `A_λ` has both ends in one star of
  `A` iff `A_λ` has a triangle;
* `strict_conditions`: a strict homothety (`A_λ ≅ A`, `IsStrict`) satisfies (1)–(3);
* `dist_eq_three`: when `λ ≠ 1` and the stars are not squares, the distance is exactly `3`
  whenever it is `≤ 3`.

The proof is Grothendieck's (and the paper's): a triangle `{λt, t', x}` of `A_λ` is the path
`x — t — t' — λ⁻¹x`, and conversely; at distance `≤ 2` with `λ ≠ 1` the polyhedron is the
octahedron and `λ` its antipody (`Folder79.homothety_dist_le_two`, the double cone of page 275),
which preserves every star, so `A_λ = A`.

## References

* A. Grothendieck, folder 79, pp. 187–188, (30)–(32) (finding `79-homothety-distance-three`)
* Alderliefste, hexagon:2612.00009, version 2, Definition 8.1 and Theorem 8.2
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00009

open Folder79

variable {n : ℕ} {H : Type*} [Group H] {U₀ : Subgroup H} {σ : H}

/-- Three distinct, mutually adjacent vertices. -/
def HasTriangle {S : Type*} (B : S → S → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ B a b ∧ B b c ∧ B a c

/-- `y` is at distance at most three from `x`. -/
def DistLeThree {S : Type*} (A : S → S → Prop) (x y : S) : Prop :=
  x = y ∨ A x y ∨ (∃ t, A x t ∧ A t y) ∨ ∃ t t', A x t ∧ A t t' ∧ A t' y

/-- A graph whose stars are polygons of order `n ≥ 3` has a triangle at every vertex. -/
theorem hasTriangle_of_pol {S : Type*} {A : S → S → Prop} (hn : 2 < n)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (s : S) : HasTriangle A := by
  obtain ⟨φ, hφ⟩ := hpol s
  have h01 : (0 : ZMod n) ≠ 1 := fun h01 => two_ne_zero_of_lt hn (by
    rw [show (2 : ZMod n) = 1 + 1 by norm_num, ← h01, add_zero])
  refine ⟨s, φ 0, φ 1, fun h => not_adj_self hn hpol s ?_, fun h => h01 (φ.injective
    (Subtype.ext h)), fun h => not_adj_self hn hpol s ?_, (φ 0).property,
    (adj_iff_of_pol hφ 0 1).2 (Or.inl (by ring)), (φ 1).property⟩
  · have := (φ 0).property; rwa [← h] at this
  · have := (φ 1).property; rwa [← h] at this

variable {l : Equiv.Perm (H ⧸ U₀)}

local notation "A" => IsArc (U₀ := U₀) (σ := σ)

/-- `H` is transitive on `H/U₀`. -/
theorem exists_smul_eq (x y : H ⧸ U₀) : ∃ g : H, g • y = x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b => exact ⟨a * b⁻¹, by rw [← smul_s₀ a, ← smul_s₀ b, smul_smul, inv_mul_cancel_right]⟩

/-- The distance from `x` to `λ⁻¹ x` does not depend on `x`. -/
theorem distLeThree_smul (hl : ∀ (h : H) x, l (h • x) = h • l x) (g : H) {x : H ⧸ U₀}
    (h : DistLeThree A x (l⁻¹ x)) : DistLeThree A (g • x) (l⁻¹ (g • x)) := by
  rw [inv_commute hl]
  rcases h with h | h | ⟨t, h1, h2⟩ | ⟨t, t', h1, h2, h3⟩
  · exact Or.inl (by rw [← h])
  · exact Or.inr (Or.inl (h.smul g))
  · exact Or.inr (Or.inr (Or.inl ⟨g • t, h1.smul g, h2.smul g⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨g • t, g • t', h1.smul g, h2.smul g, h3.smul g⟩))

/-- **Page 188, « pour un `s ∈ S`, ou tout `s ∈ S`, c'est kif-kif ».** -/
@[montpellier "79, 188"]
theorem dist_le_three_iff (hl : ∀ (h : H) x, l (h • x) = h • l x) (x : H ⧸ U₀) :
    DistLeThree A x (l⁻¹ x) ↔ ∀ y, DistLeThree A y (l⁻¹ y) := by
  refine ⟨fun h y => ?_, fun h => h x⟩
  obtain ⟨g, rfl⟩ := exists_smul_eq y x
  exact distLeThree_smul hl g h

/-- **Pages 187–188, (30)–(32); Theorem 8.2, (2) ⟺ (3), of hexagon:2612.00009.** In a connected
coset graph `H/U₀` (`σ² ∈ U₀`) whose stars are polygons of one order `n ≥ 3`, let `λ` be an
`H`-equivariant permutation with the homothety condition (H1). Then the twisted graph
`A_λ` has a triangle iff `λ⁻¹ x` is at distance at most `3` from `x` (for one, equivalently
every, vertex `x`). -/
@[montpellier "79, 187–188"]
theorem twist_triangle_iff (hσ : σ * σ ∈ U₀) (hl : ∀ (h : H) x, l (h • x) = h • l x)
    (hH1 : ∀ s t, A s t ↔ A (l s) (l⁻¹ t)) (hn : 2 < n)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (hconn : ∀ a b, Relation.ReflTransGen A a b)
    (x : H ⧸ U₀) : HasTriangle (twistGraph A l) ↔ DistLeThree A x (l⁻¹ x) := by
  have symm : ∀ a b, A a b → A b a := fun a b h => h.symm hσ
  -- `A(λ⁻¹ u, t) ⟺ A(u, λ⁻¹ t)`
  have H1' : ∀ u t, A (l⁻¹ u) t ↔ A u (l⁻¹ t) := fun u t => by
    simpa using hH1 (l⁻¹ u) t
  constructor
  · -- a triangle `{a, b, c}` gives the path `c — λ⁻¹a — b — λ⁻¹c`
    rintro ⟨a, b, c, -, -, -, hab, hbc, hac⟩
    have hc : DistLeThree A c (l⁻¹ c) :=
      Or.inr (Or.inr (Or.inr ⟨l⁻¹ a, b, symm _ _ hac, hab, (H1' b c).1 hbc⟩))
    exact (dist_le_three_iff hl c).1 hc x
  · intro hx
    by_cases hl1 : l = 1
    · subst hl1
      have : twistGraph A (1 : Equiv.Perm (H ⧸ U₀)) = A := by
        funext u t; simp [twistGraph]
      rw [this]
      exact hasTriangle_of_pol hn hpol x
    have hl1' : l⁻¹ ≠ 1 := fun h => hl1 (inv_eq_one.1 h)
    have hl' : ∀ (h : H) x, l⁻¹ (h • x) = h • l⁻¹ x := inv_commute hl
    by_cases h2 : l⁻¹ x = x ∨ A x (l⁻¹ x) ∨ ∃ t, A x t ∧ A t (l⁻¹ x)
    · -- the octahedron: `λ⁻¹`, hence `λ`, preserves every star, and `A_λ = A`
      obtain ⟨-, -, hy⟩ := homothety_dist_le_two hσ hl' hl1' hn hpol hconn h2
      have hstar : ∀ u, star A (l u) = star A u := fun u => by
        have := (hy (l u)).2
        rwa [show l⁻¹ (l u) = u by simp, eq_comm] at this
      rw [twistGraph_eq_self hstar]
      exact hasTriangle_of_pol hn hpol x
    · -- distance exactly three: the path `x — t — t' — λ⁻¹ x` gives `{λ t, t', x}`
      push Not at h2
      obtain ⟨hne, hnadj, hncn⟩ := h2
      rcases hx with hx | hx | hx | ⟨t, t', h1, h2, h3⟩
      · exact absurd hx.symm hne
      · exact absurd hx hnadj
      · obtain ⟨t, h1, h2⟩ := hx; exact absurd h2 (hncn t h1)
      -- `λ⁻¹` moves no vertex to a neighbour
      have noadj : ∀ y, ¬ A y (l⁻¹ y) := by
        intro y hy
        obtain ⟨g, hg⟩ := exists_smul_eq x y
        have := hy.smul g
        rw [← hl', hg] at this
        exact hnadj this
      refine ⟨l t, t', x, fun h => ?_, fun h => ?_, fun h => ?_, ?_, ?_, ?_⟩
      · subst h
        exact noadj (l t) (symm _ _ (by simpa using h2))
      · subst h; exact hnadj h3
      · subst h; exact hnadj (by simpa using h1)
      · simpa [twistGraph] using h2
      · exact (H1' t' x).2 h3
      · simpa [twistGraph] using symm _ _ h1

/-! ## Condition (1) and strict homotheties -/

/-- Condition (1) of Theorem 8.2: every edge of `B` has both ends in one star of `A`. -/
def EdgesInStars {S : Type*} (E B : S → S → Prop) : Prop :=
  ∀ u t, B u t → ∃ p, E p u ∧ E p t

/-- `λ` is a *strict* homothety: the twisted graph `A_λ` is isomorphic to `A`. -/
def IsStrict {S : Type*} (E : S → S → Prop) (l : Equiv.Perm S) : Prop :=
  ∃ f : S ≃ S, ∀ u t, twistGraph E l u t ↔ E (f u) (f t)

/-- The base arc `s₀ → t₀`. -/
theorem isArc_base : A (s₀ U₀) (t₀ U₀ σ) := ⟨1, one_smul _ _, one_smul _ _⟩

/-- Under (H1), `A_λ` is symmetric. -/
theorem twist_symm (hσ : σ * σ ∈ U₀) (hH1 : ∀ s t, A s t ↔ A (l s) (l⁻¹ t)) {u t : H ⧸ U₀}
    (h : twistGraph A l u t) : twistGraph A l t u := by
  have := (hH1 (l⁻¹ u) t).1 h
  rw [show l (l⁻¹ u) = u from l.apply_symm_apply u] at this
  exact this.symm hσ

/-- A homothety `λ` moves no vertex to a neighbour (the stars have two distinct vertices). -/
theorem not_adj_apply (hl : ∀ (h : H) x, l (h • x) = h • l x) (hn : 2 < n)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (x : H ⧸ U₀) : ¬ A x (l x) := by
  intro h
  obtain ⟨φ, -⟩ := hpol x
  have h01 : (0 : ZMod n) ≠ 1 := fun h01 => two_ne_zero_of_lt hn (by
    rw [show (2 : ZMod n) = 1 + 1 by norm_num, ← h01, add_zero])
  exact h01 (φ.injective (Subtype.ext ((homothety_adj hl h (φ 0).property).trans
    (homothety_adj hl h (φ 1).property).symm)))

/-- **Theorem 8.2: `A_λ` is a simple graph**: symmetric (above) and without loops. -/
theorem twist_irrefl (hl : ∀ (h : H) x, l (h • x) = h • l x) (hn : 2 < n)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (u : H ⧸ U₀) : ¬ twistGraph A l u u := by
  intro h
  have := not_adj_apply hl hn hpol (l⁻¹ u)
  rw [show l (l⁻¹ u) = u from l.apply_symm_apply u] at this
  exact this h

/-- **Theorem 8.2, (1) ⟺ (2), of hexagon:2612.00009 (pages 187–188, (30)).** In the setting of
`twist_triangle_iff`, every edge of `A_λ` has both ends in one star of `A` iff `A_λ` has a
triangle. -/
@[montpellier "79, 187–188"]
theorem edgesInStars_iff (hσ : σ * σ ∈ U₀) (hl : ∀ (h : H) x, l (h • x) = h • l x)
    (hH1 : ∀ s t, A s t ↔ A (l s) (l⁻¹ t)) (hn : 2 < n)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (hconn : ∀ a b, Relation.ReflTransGen A a b) :
    EdgesInStars A (twistGraph A l) ↔ HasTriangle (twistGraph A l) := by
  have H1' : ∀ u t, A (l⁻¹ u) t ↔ A u (l⁻¹ t) := fun u t => by
    simpa using hH1 (l⁻¹ u) t
  constructor
  · -- the edge `λ s₀ — t₀` gives the path `λ s₀ — p — t₀ — s₀`
    intro h
    obtain ⟨p, hp1, hp2⟩ := h (l (s₀ U₀)) (t₀ U₀ σ) (by simpa [twistGraph] using isArc_base)
    refine (twist_triangle_iff hσ hl hH1 hn hpol hconn (l (s₀ U₀))).2 ?_
    refine Or.inr (Or.inr (Or.inr ⟨p, t₀ U₀ σ, hp1.symm hσ, hp2, ?_⟩))
    simpa using isArc_base.symm hσ
  · -- a triangle `{a, b, c}` puts its edge `a — b` in the star of `λ⁻¹ c`; `H` is transitive
    -- on the edges of `A_λ`
    rintro ⟨a, b, c, -, -, -, hab, hbc, hac⟩ u t hut
    have hca : A (l⁻¹ c) a := ((H1' a c).1 hac).symm hσ
    have hcb : A (l⁻¹ c) b := ((H1' b c).1 hbc).symm hσ
    obtain ⟨h₁, e₁, e₂⟩ := hab
    obtain ⟨h₂, e₃, e₄⟩ := hut
    set g := h₂ * h₁⁻¹
    have ga : g • a = u := by
      have : g • l⁻¹ a = l⁻¹ u := by rw [← e₁, ← e₃, smul_smul, inv_mul_cancel_right]
      apply l⁻¹.injective
      rw [inv_commute hl, this]
    have gb : g • b = t := by rw [← e₂, ← e₄, smul_smul, inv_mul_cancel_right]
    exact ⟨g • l⁻¹ c, ga ▸ hca.smul g, gb ▸ hcb.smul g⟩

/-- **Theorem 8.2, last clause: a strict homothety satisfies (1)–(3).** If `A_λ ≅ A`, then
`A_λ` has a triangle, every edge of `A_λ` lies in a star of `A`, and `λ⁻¹ x` is at distance
`≤ 3` from `x`. -/
@[montpellier "79, 187–188"]
theorem strict_conditions (hσ : σ * σ ∈ U₀) (hl : ∀ (h : H) x, l (h • x) = h • l x)
    (hH1 : ∀ s t, A s t ↔ A (l s) (l⁻¹ t)) (hn : 2 < n)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (hconn : ∀ a b, Relation.ReflTransGen A a b)
    (hs : IsStrict A l) (x : H ⧸ U₀) :
    HasTriangle (twistGraph A l) ∧ EdgesInStars A (twistGraph A l) ∧
      DistLeThree A x (l⁻¹ x) := by
  obtain ⟨f, hf⟩ := hs
  have ht : HasTriangle (twistGraph A l) := by
    obtain ⟨a, b, c, hab, hbc, hac, h1, h2, h3⟩ := hasTriangle_of_pol hn hpol (s₀ U₀)
    refine ⟨f.symm a, f.symm b, f.symm c, fun h => hab (f.symm.injective h),
      fun h => hbc (f.symm.injective h), fun h => hac (f.symm.injective h), ?_, ?_, ?_⟩ <;>
      simpa [hf]
  exact ⟨ht, (edgesInStars_iff hσ hl hH1 hn hpol hconn).2 ht,
    (twist_triangle_iff hσ hl hH1 hn hpol hconn x).1 ht⟩

/-- **Theorem 8.2: when (1)–(3) hold and `λ ≠ 1`, the distance is exactly `3` unless the
stars are squares** (`n = 4`: the octahedron, `Folder79.homothety_dist_le_two`). -/
@[montpellier "79, 187–188"]
theorem dist_eq_three (hσ : σ * σ ∈ U₀) (hl : ∀ (h : H) x, l (h • x) = h • l x)
    (hl1 : l ≠ 1) (hn : 2 < n) (hn4 : n ≠ 4)
    (hpol : ∀ s, IsPolygon n (onStar A A s)) (hconn : ∀ a b, Relation.ReflTransGen A a b)
    (x : H ⧸ U₀) :
    l⁻¹ x ≠ x ∧ ¬ A x (l⁻¹ x) ∧ ¬ ∃ t, A x t ∧ A t (l⁻¹ x) := by
  have hl1' : l⁻¹ ≠ 1 := fun h => hl1 (inv_eq_one.1 h)
  by_contra hx
  rw [not_and_or, not_and_or, not_not, not_not, not_not] at hx
  exact hn4 (homothety_dist_le_two hσ (inv_commute hl) hl1' hn hpol hconn hx).1

end Grothendieck.Alderliefste2612_00009
