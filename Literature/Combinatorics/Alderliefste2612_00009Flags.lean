/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Combinatorics.Alderliefste2612_00009PSL13
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00009: flags, automorphisms and orientation of the genus-fourteen
surface

*Noncongruence towers of simultaneous triangulations, after Grothendieck*, by Alderliefste
(AI-produced research programme; not checked by a human), hexagon:2612.00009, version 2
(3 December 2026), Lemma 4.2 and Proposition 8.4 (its last paragraph), for the surface
`G/C`, `G = PSL(2, 𝔽₁₃)`, of `Alderliefste2612_00009PSL13`.

Folder 79, pages 187–188, (30)–(32), finding `79-homothety-distance-three`: the example shows that
condition a) of (30) is a genuine hypothesis. Here are the remaining claims of Proposition 8.4
about it: the full automorphism group, its regularity on flags, the orientation, and the
behaviour of `η`; and conditions (1) and the strictness of Theorem 8.2 on the example.

## Main results

General rigidity (the paper's Lemma 4.2), for a connected graph whose links are polygons of one
order `n ≥ 3`:

* `eq_of_fix_triangle`: an automorphism fixing a triangle pointwise (a flag) is the identity.

For the surface (the automorphisms of the graph `surf` are those of the simplicial surface, its
faces being its triangles, `faces_eq`):

* `act`: the map `v ↦ g • ηᵇ v` of `(g, b) ∈ G × ⟨η⟩`; `η_not_smul`: `η` is not in `G`;
  `smul_trivial_iff`: `g ∈ SL(2, 𝔽₁₃)` acts trivially iff `g = ± 1`; `act_eq_act_iff`: `(g, b)`
  is determined by `act g b` up to the sign of `g`. So `G × ⟨η⟩` (`G = SL/±1`) acts faithfully.
* `aut_eq`: **every automorphism is `act g b`** for some `g`, `b`: `G × ⟨η⟩` is the full
  automorphism group.
* `flag_regular`: **it acts regularly on flags**: for two flags (ordered triangles) there is
  exactly one automorphism carrying one to the other; `card_flags`, `card_aut`: there are
  `2184 = 6 · 364` flags and `2184` automorphisms.
* `isOrientation_O`: the `G`-orbit `O` of the oriented face `(C, yC, y²C)` is **a coherent
  orientation**: every face gets exactly one of its two cyclic orders, and the two faces on an
  edge induce opposite directions on it; `orientable`.
* `O_smul`, `η_reverses`, `preserves_iff`: `G` preserves the orientation, **`η` reverses it**,
  and the orientation-preserving automorphisms are exactly `G`.
* `genus_eq`: the genus `(2 − χ)/2` of the orientable surface is `14`.
* `not_edgesInStars`, `not_strict`: condition (1) of Theorem 8.2 fails for `η` (an edge of the
  twist lies in no old star), and `η` is not a strict homothety.

## Implementation notes

Everything is reduced to the form model of `Alderliefste2612_00009PSL13` (`Φ`) and to a few
finite checks on the seven powers of `w` (`decide +kernel`); the rigidity is the paper's
propagation argument, along the link polygons instead of across faces.

## Not formalised

The closed surface as a topological space (a geometric realisation homeomorphic to the closed
orientable surface of genus `14`): Mathlib has neither geometric realisations of simplicial
complexes as manifolds nor the classification of surfaces. The genus is the combinatorial one,
`(2 − χ)/2` for a coherently oriented closed combinatorial surface.

## References

* A. Grothendieck, folder 79, pp. 187–188, (30)–(32) (finding `79-homothety-distance-three`)
* Alderliefste, hexagon:2612.00009, version 2, Lemma 4.2, Theorem 8.2, Proposition 8.4
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00009

open Folder79

/-! ## Rigidity (Lemma 4.2) -/

section Rigidity

variable {V : Type*} {E : V → V → Prop} {n : ℕ}

/-- A permutation of the polygon `ℤ/n` (`n ≥ 3`) preserving adjacency and fixing an edge
`i — i + d` (`d = ± 1`) is the identity. -/
theorem cyc_rigid (hn : 2 < n) (ψ : ZMod n → ZMod n) (hψ : Function.Injective ψ)
    (hadj : ∀ a b, (b - a = 1 ∨ b - a = -1) → (ψ b - ψ a = 1 ∨ ψ b - ψ a = -1))
    {i d : ZMod n} (hd : d = 1 ∨ d = -1) (h0 : ψ i = i) (h1 : ψ (i + d) = i + d) (m : ZMod n) :
    ψ m = m := by
  have : NeZero n := ⟨by omega⟩
  have h2 := two_ne_zero_of_lt hn
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> ring
  have key : ∀ k : ℕ, ψ (i + k * d) = i + k * d ∧ ψ (i + (k + 1) * d) = i + (k + 1) * d := by
    intro k
    induction k with
    | zero => simpa using ⟨h0, h1⟩
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      push_cast
      refine ⟨ih1, ?_⟩
      have ha := hadj (i + (k + 1) * d) (i + (k + 1 + 1) * d) (by
        rw [show i + (k + 1 + 1) * d - (i + (k + 1) * d) = d by ring]; exact hd)
      rw [ih1] at ha
      have hz : ψ (i + (k + 1 + 1) * d) - (i + (k + 1) * d) = d ∨
          ψ (i + (k + 1 + 1) * d) - (i + (k + 1) * d) = -d := by
        rcases hd with rfl | rfl <;> rcases ha with h | h
        exacts [Or.inl h, Or.inr h, Or.inr (by rw [h, neg_neg]), Or.inl h]
      rcases hz with h | h
      · linear_combination h
      · exfalso
        have := hψ (show ψ (i + (k + 1 + 1) * d) = ψ (i + k * d) by
          rw [ih0]; linear_combination h)
        exact h2 (by linear_combination d * this - 2 * hdd)
  have := (key ((m - i) * d).val).1
  rwa [ZMod.natCast_zmod_val, show i + (m - i) * d * d = m by
    linear_combination (m - i) * hdd] at this

/-- An automorphism fixing a vertex `u` and two adjacent neighbours `v`, `w` of `u` fixes every
neighbour of `u`. -/
theorem fix_star (hn : 2 < n) (hpol : ∀ s, IsPolygon n (onStar E E s)) (f : V ≃ V)
    (hf : ∀ a b, E (f a) (f b) ↔ E a b) {u v w : V} (hu : f u = u) (hv : f v = v)
    (hw : f w = w) (huv : E u v) (huw : E u w) (hvw : E v w) {t : V} (ht : E u t) :
    f t = t := by
  obtain ⟨φ, hφ⟩ := hpol u
  have mem : ∀ s : star E u, E u (f s) := fun s => by
    have := (hf u s).2 s.property; rwa [hu] at this
  let ψ : ZMod n → ZMod n := fun a => φ.symm ⟨f (φ a), mem (φ a)⟩
  have hψ : ∀ a, (φ (ψ a) : V) = f (φ a) := fun a => by simp [ψ]
  have adj := adj_iff_of_pol hφ
  have hinj : Function.Injective ψ := fun a b h => by
    have := congrArg (fun a => (φ a : V)) h
    simp only [hψ] at this
    exact φ.injective (Subtype.ext (f.injective this))
  have hadj : ∀ a b, (b - a = 1 ∨ b - a = -1) → (ψ b - ψ a = 1 ∨ ψ b - ψ a = -1) := by
    intro a b hab
    rw [← adj, hψ, hψ, hf, adj]; exact hab
  have hfix : ∀ a, f (φ a) = (φ a : V) → ψ a = a := fun a h =>
    φ.injective (Subtype.ext (by rw [hψ]; exact h))
  have hvi : (φ (φ.symm ⟨v, huv⟩) : V) = v := by simp
  have hwj : (φ (φ.symm ⟨w, huw⟩) : V) = w := by simp
  have hd : φ.symm ⟨w, huw⟩ - φ.symm ⟨v, huv⟩ = 1 ∨ φ.symm ⟨w, huw⟩ - φ.symm ⟨v, huv⟩ = -1 := by
    rw [← adj, hvi, hwj]; exact hvw
  have key := cyc_rigid hn ψ hinj hadj hd (hfix _ (by rw [hvi, hv]))
    (by rw [add_sub_cancel]; exact hfix _ (by rw [hwj, hw]))
  have := hψ (φ.symm ⟨t, ht⟩)
  rw [key] at this
  simpa using this.symm

/-- **Lemma 4.2 of hexagon:2612.00009**: in a connected graph whose links are polygons of one
order `n ≥ 3`, an automorphism fixing a triangle pointwise is the identity. -/
theorem eq_of_fix_triangle (hn : 2 < n) (hpol : ∀ s, IsPolygon n (onStar E E s))
    (hsymm : ∀ a b, E a b → E b a) (hconn : ∀ a b, Relation.ReflTransGen E a b) (f : V ≃ V)
    (hf : ∀ a b, E (f a) (f b) ↔ E a b) {u v w : V} (hu : f u = u) (hv : f v = v)
    (hw : f w = w) (huv : E u v) (huw : E u w) (hvw : E v w) (t : V) : f t = t := by
  let Good : V → Prop := fun x => f x = x ∧ ∀ y, E x y → f y = y
  have h0 : Good u := ⟨hu, fun y hy => fix_star hn hpol f hf hu hv hw huv huw hvw hy⟩
  have step : ∀ x y, Good x → E x y → Good y := by
    rintro x y ⟨hx, hxs⟩ hxy
    obtain ⟨φ, hφ⟩ := hpol x
    obtain ⟨i, rfl⟩ : ∃ i, (φ i : V) = y := ⟨φ.symm ⟨y, hxy⟩, by simp⟩
    have hw' : E x (φ (i + 1)) := (φ _).property
    have hyw' : E (φ i) (φ (i + 1)) := (adj_iff_of_pol hφ i (i + 1)).2 (Or.inl (by ring))
    exact ⟨hxs _ hxy, fun z hz => fix_star hn hpol f hf (hxs _ hxy) hx (hxs _ hw')
      (hsymm _ _ hxy) hyw' hw' hz⟩
  have : Good t := by
    induction hconn u t with
    | refl => exact h0
    | tail _ hab ih => exact step _ _ ih hab
  exact this.1

/-- Two automorphisms agreeing on a triangle are equal. -/
theorem eq_of_agree_triangle (hn : 2 < n) (hpol : ∀ s, IsPolygon n (onStar E E s))
    (hsymm : ∀ a b, E a b → E b a) (hconn : ∀ a b, Relation.ReflTransGen E a b) (f g : V ≃ V)
    (hf : ∀ a b, E (f a) (f b) ↔ E a b) (hg : ∀ a b, E (g a) (g b) ↔ E a b) {u v w : V}
    (hu : f u = g u) (hv : f v = g v) (hw : f w = g w) (huv : E u v) (huw : E u w)
    (hvw : E v w) (t : V) : f t = g t := by
  have hh : ∀ a b, E ((g.symm.trans f) a) ((g.symm.trans f) b) ↔ E a b := fun a b => by
    simp only [Equiv.trans_apply, hf]
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have key := eq_of_fix_triangle hn hpol hsymm hconn (g.symm.trans f) hh
    (u := g u) (v := g v) (w := g w) (by simp [hu]) (by simp [hv]) (by simp [hw])
    ((hg _ _).2 huv) ((hg _ _).2 huw) ((hg _ _).2 hvw) (g t)
  simpa using congrArg g key

end Rigidity

/-- A coherent orientation of a graph whose faces are its triangles: `O u v w` says that the
face `{u, v, w}` is oriented `u → v → w`. Every face gets exactly one of its two cyclic orders,
and the two faces `{u, v, w}`, `{u, v, w'}` on an edge induce opposite directions on it. -/
structure IsOrientation {V : Type*} (E : V → V → Prop) (O : V → V → V → Prop) : Prop where
  flag : ∀ u v w, O u v w → E u v ∧ E v w ∧ E u w
  rot : ∀ u v w, O u v w → O v w u
  one : ∀ u v w, E u v → E v w → E u w → (O u v w ↔ ¬ O u w v)
  coherent : ∀ u v w w', w ≠ w' → E u v → E v w → E u w → E v w' → E u w' →
    (O u v w ↔ O v u w')

/-! ## The surface -/

local notation "A" => IsArc (U₀ := C) (σ := x)

theorem A_symm {u v : S} (h : A u v) : A v u := h.symm x_mul_x_mem

theorem smul_adj_iff (g : SL) (u v : S) : A (g • u) (g • v) ↔ A u v :=
  ⟨fun h => by simpa using h.smul g⁻¹, fun h => h.smul g⟩

theorem η_adj_iff (u v : S) : A (η u) (η v) ↔ A u v :=
  ⟨fun h => by simpa [η_η] using η_adj h, η_adj⟩

/-- `y³ = 1`. -/
theorem y_cube : y * (y * y) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem adj_01 : A (s₀ C) (y • s₀ C) := by
  rw [← one_smul SL (s₀ C)]
  refine (isArc_iff _ _).2 ?_
  simp only [one_smul, Φ_smul_s₀]
  exact (by decide +kernel : ∃ j < 7, y • Q₀ = nbrs.getD j Q₀)

theorem adj_02 : A (s₀ C) ((y * y) • s₀ C) := by
  rw [← one_smul SL (s₀ C)]
  refine (isArc_iff _ _).2 ?_
  simp only [one_smul, mul_smul]
  exact (by decide +kernel : ∃ j < 7, y • y • Q₀ = nbrs.getD j Q₀)

theorem adj_12 : A (y • s₀ C) ((y * y) • s₀ C) := by
  rw [mul_smul]; exact adj_01.smul y

theorem rigid (f g : S ≃ S) (hf : ∀ a b, A (f a) (f b) ↔ A a b)
    (hg : ∀ a b, A (g a) (g b) ↔ A a b) {u v w : S} (hu : f u = g u) (hv : f v = g v)
    (hw : f w = g w) (huv : A u v) (huw : A u w) (hvw : A v w) (t : S) : f t = g t :=
  eq_of_agree_triangle (by norm_num : 2 < 7) isPolygon (fun _ _ => A_symm) connected f g hf hg
    hu hv hw huv huw hvw t

/-! ### The stabiliser of a directed edge -/

theorem w_pow_smul_S (k : ℕ) (v : S) : w ^ k • v = w ^ (k % 7) • v :=
  Φ_injective (by rw [Φ_smul, Φ_smul, w_pow_mod_smul])

/-- An element fixing `C` is a power `wᵏ`, `k < 7`, on `G/C`. -/
theorem fix_s₀ {h : SL} (hh : h • s₀ C = s₀ C) : ∃ k < 7, ∀ v : S, h • v = w ^ k • v := by
  obtain ⟨k, rfl⟩ := fix_imp_pow ((smul_s₀_eq_iff _).1 hh)
  exact ⟨k % 7, Nat.mod_lt _ (by norm_num), w_pow_smul_S k⟩

theorem w_pow_y (k : ℕ) : Φ ((w ^ k * y) • s₀ C) = (fun Q => w • Q)^[k] (y • Q₀) := by
  rw [Φ_smul_s₀, mul_smul, w_pow_smul]

theorem w_pow_yy (k : ℕ) : Φ ((w ^ k * (y * y)) • s₀ C) = (fun Q => w • Q)^[k] (y • y • Q₀) := by
  rw [Φ_smul_s₀, mul_smul, w_pow_smul, mul_smul]

/-- `G` acts freely on directed edges: an element fixing `C` and `yC` acts trivially. -/
theorem free {h : SL} (h0 : h • s₀ C = s₀ C) (h1 : h • (y • s₀ C) = y • s₀ C) (v : S) :
    h • v = v := by
  obtain ⟨k, hk, hkv⟩ := fix_s₀ h0
  have e : (fun Q => w • Q)^[k] (y • Q₀) = y • Q₀ := by
    rw [← w_pow_y, mul_smul, ← hkv, h1, Φ_smul_s₀]
  have fin : ∀ k < 7, (fun Q => w • Q)^[k] (y • Q₀) = y • Q₀ → k = 0 := by decide +kernel
  rw [hkv, fin k hk e, pow_zero, one_smul]

/-! ## Orientation -/

/-- The orientation: `(u, v, w)` is in the `G`-orbit of the oriented face `(C, yC, y²C)`. -/
def O (u v w : S) : Prop :=
  ∃ g : SL, g • s₀ C = u ∧ (g * y) • s₀ C = v ∧ (g * y * y) • s₀ C = w

theorem O_base : O (s₀ C) (y • s₀ C) ((y * y) • s₀ C) :=
  ⟨1, one_smul _ _, by rw [one_mul], by rw [one_mul]⟩

/-- `G` preserves the orientation. -/
@[montpellier "79, 187–188"]
theorem O_smul (g : SL) {u v w : S} (h : O u v w) : O (g • u) (g • v) (g • w) := by
  obtain ⟨k, rfl, rfl, rfl⟩ := h
  exact ⟨g * k, mul_smul _ _ _, by rw [mul_assoc, mul_smul], by rw [mul_assoc, mul_assoc,
    mul_smul, ← mul_assoc]⟩

theorem O_rot {u v w : S} (h : O u v w) : O v w u := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  refine ⟨g * y, rfl, rfl, ?_⟩
  rw [show g * y * y * y = g by rw [mul_assoc, mul_assoc, y_cube, mul_one]]

theorem O_flag {u v w : S} (h : O u v w) : A u v ∧ A v w ∧ A u w := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have := adj_01.smul g; rwa [← mul_smul] at this
  · have := adj_12.smul g; rwa [← mul_smul, ← mul_smul, ← mul_assoc] at this
  · have := adj_02.smul g; rwa [← mul_smul, ← mul_assoc] at this

theorem O_unique {u v w w' : S} (h : O u v w) (h' : O u v w') : w = w' := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  obtain ⟨g', e0, e1, rfl⟩ := h'
  have hf := free (h := g'⁻¹ * g) (by rw [mul_smul, ← e0, inv_smul_smul])
    (by rw [mul_smul, ← mul_smul g, ← e1, ← mul_smul, inv_mul_cancel_left])
  have := hf ((y * y) • s₀ C)
  rw [mul_smul, inv_smul_eq_iff, ← mul_smul, ← mul_smul] at this
  simpa [mul_assoc] using this

theorem O_not_swap {u v w : S} (h : O u v w) (h' : O u w v) : False := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  obtain ⟨g', e0, e1, e2⟩ := h'
  obtain ⟨k, hk, hkv⟩ := fix_s₀ (h := g'⁻¹ * g) (by rw [mul_smul, ← e0, inv_smul_smul])
  -- `g'⁻¹ g` fixes `C` and exchanges `yC` and `y²C`
  have ey : (g'⁻¹ * g) • (y • s₀ C) = (y * y) • s₀ C := by
    rw [mul_smul, ← mul_smul g, ← e2, ← mul_smul]; congr 1; group
  have eyy : (g'⁻¹ * g) • ((y * y) • s₀ C) = y • s₀ C := by
    rw [mul_smul, ← mul_smul g, ← mul_assoc, ← e1, ← mul_smul]; congr 1; group
  have e1' : (fun Q => w • Q)^[k] (y • Q₀) = y • y • Q₀ := by
    rw [← w_pow_y, mul_smul, ← hkv, ey, Φ_smul_s₀, mul_smul]
  have e2' : (fun Q => w • Q)^[k] (y • y • Q₀) = y • Q₀ := by
    rw [← w_pow_yy, mul_smul, ← hkv, eyy, Φ_smul_s₀]
  have fin : ∀ k < 7, ¬ ((fun Q => w • Q)^[k] (y • Q₀) = y • y • Q₀ ∧
      (fun Q => w • Q)^[k] (y • y • Q₀) = y • Q₀) := by decide +kernel
  exact fin k hk ⟨e1', e2'⟩

/-- Every face gets one of its two cyclic orders: a flag `(u, v, w)` is in the orbit of
`(C, yC, y²C)` or of `(C, y²C, yC)`. -/
theorem flag_cases {u v w : S} (huv : A u v) (hvw : A v w) (huw : A u w) :
    O u v w ∨ O u w v := by
  obtain ⟨g, rfl⟩ := exists_smul_eq u (s₀ C)
  obtain ⟨i, rfl⟩ := exists_nb g huv
  obtain ⟨k, rfl⟩ := exists_nb g huw
  obtain ⟨m, hm⟩ := face_iff i k ((adj_nb_nb g i k).1 hvw)
  have e0 : (g * w ^ m.val) • s₀ C = g • s₀ C := by
    rw [mul_smul, (smul_s₀_eq_iff _).2 (pow_mem_C _)]
  have e1 : ∀ j : ZMod 7, nbrs.getD j.val Q₀ = (fun Q => w • Q)^[m.val] (y • Q₀) →
      (g * w ^ m.val * y) • s₀ C = nb g j := fun j hj => Φ_injective (by
    rw [Φ_smul_s₀, Φ_nb, hj, mul_smul, mul_smul, w_pow_smul])
  have e2 : ∀ j : ZMod 7, nbrs.getD j.val Q₀ = (fun Q => w • Q)^[m.val] (y • y • Q₀) →
      (g * w ^ m.val * y * y) • s₀ C = nb g j := fun j hj => Φ_injective (by
    rw [Φ_smul_s₀, Φ_nb, hj, mul_smul, mul_smul, mul_smul, w_pow_smul])
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨g * w ^ m.val, e0, e1 i h1, e2 k h2⟩
  · exact Or.inr ⟨g * w ^ m.val, e0, e1 k h1, e2 i h2⟩

/-- **The surface is orientable**: `O` is a coherent orientation. -/
@[montpellier "79, 187–188"]
theorem isOrientation_O : IsOrientation A O where
  flag _ _ _ h := O_flag h
  rot _ _ _ h := O_rot h
  one u v w huv hvw huw :=
    ⟨fun h h' => O_not_swap h h', fun h => (flag_cases huv hvw huw).resolve_right h⟩
  coherent u v w w' hne huv hvw huw hvw' huw' := by
    constructor
    · intro h
      rcases flag_cases (A_symm huv) huw' hvw' with h' | h'
      · exact h'
      · exact absurd (O_unique h (O_rot (O_rot h'))) hne
    · intro h'
      rcases flag_cases huv hvw huw with h | h
      · exact h
      · exact absurd (O_unique (O_rot (O_rot h)) h') hne

/-- **Orientability.** -/
theorem orientable : ∃ O' : S → S → S → Prop, IsOrientation A O' := ⟨O, isOrientation_O⟩

/-- **`η` reverses the orientation.** -/
@[montpellier "79, 187–188"]
theorem η_reverses {u v w : S} (h : O u v w) : ¬ O (η u) (η v) (η w) := by
  obtain ⟨g, rfl, rfl, rfl⟩ := h
  intro h'
  simp only [mul_smul, η_smul] at h'
  have h'' := O_smul g⁻¹ h'
  simp only [inv_smul_smul] at h''
  obtain ⟨k, e0, e1, e2⟩ := h''
  -- `k C = aC`, so `k = a wʲ`
  obtain ⟨j, hj, hjv⟩ := fix_s₀ (h := a⁻¹ * k) (Φ_injective (by
    rw [Φ_smul_s₀, mul_smul, ← Φ_smul_s₀, e0, Φ_η, Φ_s₀, inv_smul_eq_iff, a_smul_Q₀]))
  have e : a • (fun Q => w • Q)^[j] (y • Q₀) = -(y • Q₀) := by
    rw [← w_pow_y, ← Φ_smul, mul_smul, ← hjv, ← mul_smul, ← mul_smul, mul_inv_cancel_left,
      e1, Φ_smul, Φ_η, Φ_s₀, smul_neg]
  have e' : a • (fun Q => w • Q)^[j] (y • y • Q₀) = -(y • y • Q₀) := by
    rw [← w_pow_yy, ← Φ_smul, mul_smul, ← hjv, ← mul_smul, ← mul_smul, mul_inv_cancel_left,
      ← mul_assoc, e2, Φ_smul, Φ_smul, Φ_η, Φ_s₀, smul_neg, smul_neg]
  have fin : ∀ j < 7, ¬ (a • (fun Q => w • Q)^[j] (y • Q₀) = -(y • Q₀) ∧
      a • (fun Q => w • Q)^[j] (y • y • Q₀) = -(y • y • Q₀)) := by decide +kernel
  exact fin j hj ⟨e, e'⟩

/-- `η` is not in the image of `G`: `G × ⟨η⟩` is a direct product of order `2 · |G|`. -/
theorem η_not_smul : ¬ ∃ h : SL, ∀ v, η v = h • v := by
  rintro ⟨h, hh⟩
  apply η_reverses O_base
  rw [hh, hh, hh]
  exact O_smul h O_base

/-- The kernel of the action of `SL(2, 𝔽₁₃)` on `G/C` is `± 1`: `G = PSL(2, 𝔽₁₃)` acts
faithfully. -/
theorem smul_trivial_iff (g : SL) :
    (∀ v : S, g • v = v) ↔ (g : Matrix (Fin 2) (Fin 2) F) = 1 ∨
      (g : Matrix (Fin 2) (Fin 2) F) = -1 := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := fix_imp_pow ((smul_s₀_eq_iff _).1 (hg _))
    have e : (fun Q => w • Q)^[k % 7] (y • Q₀) = y • Q₀ := by
      rw [← w_pow_y, mul_smul, ← w_pow_smul_S, hg, Φ_smul_s₀]
    have fin : ∀ k < 7, (fun Q => w • Q)^[k] (y • Q₀) = y • Q₀ → k = 0 := by decide +kernel
    have hk := fin _ (Nat.mod_lt _ (by norm_num)) e
    have h7 : ((w ^ 7 : SL) : Matrix (Fin 2) (Fin 2) F) = -1 := by
      rw [w_pow]; decide
    rw [← Nat.div_add_mod k 7, hk, add_zero, pow_mul, Matrix.SpecialLinearGroup.coe_pow, h7]
    exact neg_one_pow_eq_or _ _
  · intro hg v
    apply Φ_injective
    rw [Φ_smul, smul_def]
    rcases hg with hg | hg <;>
    · simp only [hg, Matrix.one_apply, Matrix.neg_apply]
      simp [actM]

/-! ## The automorphism group -/

/-- The map `v ↦ g • ηᵇ v` of `(g, b) ∈ G × ⟨η⟩`. -/
def act (g : SL) (b : Bool) : Equiv.Perm S :=
  MulAction.toPerm g * (if b then η else 1)

theorem act_apply (g : SL) (b : Bool) (v : S) :
    act g b v = g • (if b then η v else v) := by
  cases b <;> rfl

theorem act_adj (g : SL) (b : Bool) (u v : S) : A (act g b u) (act g b v) ↔ A u v := by
  cases b <;> simp only [act_apply, smul_adj_iff, η_adj_iff, Bool.false_eq_true, ↓reduceIte]

/-- `(g, b)` is determined by `act g b`, up to the sign of `g`. -/
theorem act_eq_act_iff (g g' : SL) (b b' : Bool) :
    (∀ v, act g b v = act g' b' v) ↔ b = b' ∧ ∀ v : S, g • v = g' • v := by
  constructor
  · intro h
    simp only [act_apply] at h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · exact ⟨rfl, h⟩
    · exact absurd ⟨g'⁻¹ * g, fun v => by rw [mul_smul, h, inv_smul_smul]⟩ η_not_smul
    · exact absurd ⟨g⁻¹ * g', fun v => by rw [mul_smul, ← h, inv_smul_smul]⟩ η_not_smul
    · refine ⟨rfl, fun v => ?_⟩
      have := h (η v)
      simpa [η_η] using this
  · rintro ⟨rfl, h⟩ v
    rw [act_apply, act_apply, h]

/-- The base flag `(C, yC, y²C)` is carried to every flag by some `act g b`. -/
theorem exists_act {u v w : S} (huv : A u v) (hvw : A v w) (huw : A u w) :
    ∃ g b, act g b (s₀ C) = u ∧ act g b (y • s₀ C) = v ∧ act g b ((y * y) • s₀ C) = w := by
  rcases flag_cases huv hvw huw with ⟨g, e0, e1, e2⟩ | ⟨g, e0, e1, e2⟩
  · exact ⟨g, false, by simpa [act_apply] using e0, by simpa [act_apply, mul_smul] using e1,
      by simpa [act_apply, mul_smul] using e2⟩
  · -- `η` carries the base flag to a flag of the other orientation
    have hη : O (η (s₀ C)) (η ((y * y) • s₀ C)) (η (y • s₀ C)) := by
      obtain ⟨h01, h12, h02⟩ := O_flag O_base
      exact (flag_cases ((η_adj_iff _ _).2 h01) ((η_adj_iff _ _).2 h12)
        ((η_adj_iff _ _).2 h02)).resolve_left (η_reverses O_base)
    obtain ⟨k, f0, f1, f2⟩ := hη
    refine ⟨g * k⁻¹, true, ?_, ?_, ?_⟩ <;> simp only [act_apply, ↓reduceIte]
    · rw [← f0, ← e0, ← mul_smul, inv_mul_cancel_right]
    · rw [← f2, ← e2, ← mul_smul]; simp only [mul_assoc, inv_mul_cancel_left]
    · rw [← f1, ← e1, ← mul_smul]; simp only [mul_assoc, inv_mul_cancel_left]

/-- The automorphisms of the surface: those of its graph, the faces being its triangles
(`faces_eq`). -/
abbrev Aut := surf ≃g surf

/-- The automorphism `act g b`. -/
def actAut (g : SL) (b : Bool) : Aut where
  toEquiv := act g b
  map_rel_iff' {u v} := act_adj g b u v

/-- **Every automorphism is `v ↦ g • ηᵇ v`: `G × ⟨η⟩` is the full automorphism group.** -/
@[montpellier "79, 187–188"]
theorem aut_eq (φ : Aut) : ∃ g b, ∀ v, φ v = act g b v := by
  have hφ : ∀ a b, A (φ a) (φ b) ↔ A a b := fun a b => φ.map_adj_iff
  obtain ⟨h01, h12, h02⟩ := O_flag O_base
  obtain ⟨g, b, e0, e1, e2⟩ := exists_act ((hφ _ _).2 h01) ((hφ _ _).2 h12) ((hφ _ _).2 h02)
  exact ⟨g, b, rigid φ.toEquiv (act g b) hφ (act_adj g b) e0.symm e1.symm e2.symm h01 h02 h12⟩

/-- A flag: an ordered triangle `(u, v, w)` (vertex `u`, edge `{u, v}`, face `{u, v, w}`). -/
abbrev Flag := {t : S × S × S // A t.1 t.2.1 ∧ A t.2.1 t.2.2 ∧ A t.1 t.2.2}

/-- The flag `(u, v, w)`. -/
def Flag.mk' {u v w : S} (h1 : A u v) (h2 : A v w) (h3 : A u w) : Flag := ⟨(u, v, w), h1, h2, h3⟩

/-- **`G × ⟨η⟩` acts regularly on flags**: exactly one automorphism carries a flag to another. -/
@[montpellier "79, 187–188"]
theorem flag_regular (F₁ F₂ : Flag) : ∃! φ : Aut, φ F₁.val.1 = F₂.val.1 ∧
    φ F₁.val.2.1 = F₂.val.2.1 ∧ φ F₁.val.2.2 = F₂.val.2.2 := by
  obtain ⟨⟨u₁, v₁, w₁⟩, a₁, b₁, c₁⟩ := F₁
  obtain ⟨⟨u₂, v₂, w₂⟩, a₂, b₂, c₂⟩ := F₂
  dsimp only at a₁ b₁ c₁ a₂ b₂ c₂ ⊢
  obtain ⟨g₁, β₁, e₁, f₁, h₁⟩ := exists_act a₁ b₁ c₁
  obtain ⟨g₂, β₂, e₂, f₂, h₂⟩ := exists_act a₂ b₂ c₂
  refine ⟨(actAut g₁ β₁).symm.trans (actAut g₂ β₂), ⟨?_, ?_, ?_⟩, ?_⟩
  · change act g₂ β₂ ((act g₁ β₁).symm u₁) = u₂
    rw [← e₁, Equiv.symm_apply_apply, e₂]
  · change act g₂ β₂ ((act g₁ β₁).symm v₁) = v₂
    rw [← f₁, Equiv.symm_apply_apply, f₂]
  · change act g₂ β₂ ((act g₁ β₁).symm w₁) = w₂
    rw [← h₁, Equiv.symm_apply_apply, h₂]
  · rintro ψ ⟨k₁, k₂, k₃⟩
    apply RelIso.ext
    intro t
    refine rigid ψ.toEquiv ((actAut g₁ β₁).symm.trans (actAut g₂ β₂)).toEquiv
      (fun a b => ψ.map_adj_iff)
      (fun a b => ((actAut g₁ β₁).symm.trans (actAut g₂ β₂)).map_rel_iff) (u := u₁) (v := v₁)
      (w := w₁) ?_ ?_ ?_ a₁ c₁ b₁ t
    · change ψ u₁ = act g₂ β₂ ((act g₁ β₁).symm u₁)
      rw [k₁, ← e₁, Equiv.symm_apply_apply, e₂]
    · change ψ v₁ = act g₂ β₂ ((act g₁ β₁).symm v₁)
      rw [k₂, ← f₁, Equiv.symm_apply_apply, f₂]
    · change ψ w₁ = act g₂ β₂ ((act g₁ β₁).symm w₁)
      rw [k₃, ← h₁, Equiv.symm_apply_apply, h₂]

/-- The orientation-preserving automorphisms are exactly the elements of `G`. -/
@[montpellier "79, 187–188"]
theorem preserves_iff (φ : Aut) :
    (∀ u v w, O u v w → O (φ u) (φ v) (φ w)) ↔ ∃ g : SL, ∀ v, φ v = g • v := by
  constructor
  · intro h
    obtain ⟨g, b, hg⟩ := aut_eq φ
    cases b
    · exact ⟨g, fun v => by rw [hg, act_apply]; rfl⟩
    · exfalso
      have := O_smul g⁻¹ (h _ _ _ O_base)
      simp only [hg, act_apply, ↓reduceIte, inv_smul_smul] at this
      exact η_reverses O_base this
  · rintro ⟨g, hg⟩ u v w h
    rw [hg, hg, hg]
    exact O_smul g h

/-! ### Counting flags -/

/-- The flags at `u`. -/
abbrev FlagsAt (u : S) := {p : S × S // A u p.1 ∧ A p.1 p.2 ∧ A u p.2}

/-- The ordered edges of the heptagon `ℤ/7`. -/
abbrev HeptEdge := {p : ZMod 7 × ZMod 7 // p.2 - p.1 = 1 ∨ p.2 - p.1 = -1}

theorem card_heptEdge : Nat.card HeptEdge = 14 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_flagsAt (u : S) : Nat.card (FlagsAt u) = 14 := by
  obtain ⟨g, rfl⟩ := exists_smul_eq u (s₀ C)
  rw [← card_heptEdge]
  refine (Nat.card_eq_of_bijective (fun p : HeptEdge => (⟨(nb g p.val.1, nb g p.val.2),
    adj_nb g _, (adj_nb_nb g _ _).2 p.property, adj_nb g _⟩ : FlagsAt (g • s₀ C)))
    ⟨?_, ?_⟩).symm
  · intro p q hpq
    have h' := congrArg Subtype.val hpq
    simp only [Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext (nb_injective g h'.1) (nb_injective g h'.2))
  · rintro ⟨⟨v, w⟩, hv, hvw, hw⟩
    obtain ⟨i, rfl⟩ := exists_nb g hv
    obtain ⟨k, rfl⟩ := exists_nb g hw
    exact ⟨⟨(i, k), (adj_nb_nb g i k).1 hvw⟩, rfl⟩

/-- **`2184 = 6 · 364` flags.** -/
theorem card_flags : Nat.card Flag = 2184 := by
  have e : Flag ≃ Σ u : S, FlagsAt u :=
    { toFun t := ⟨t.val.1, ⟨t.val.2, t.property⟩⟩
      invFun s := ⟨(s.1, s.2.val), s.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [card_flagsAt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_congr vertexEquiv, Fintype.card_fin]

/-- **`2184` automorphisms**, as many as flags. -/
@[montpellier "79, 187–188"]
theorem card_aut : Nat.card Aut = 2184 := by
  obtain ⟨h01, h12, h02⟩ := O_flag O_base
  let base : Flag := Flag.mk' h01 h12 h02
  rw [← card_flags]
  refine Nat.card_eq_of_bijective (fun φ : Aut => Flag.mk' (u := φ (s₀ C)) (v := φ (y • s₀ C))
    (w := φ ((y * y) • s₀ C)) (φ.map_adj_iff.2 h01) (φ.map_adj_iff.2 h12)
    (φ.map_adj_iff.2 h02)) ⟨fun φ ψ h => ?_, fun F => ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [Flag.mk', Prod.mk.injEq] at h'
    exact (flag_regular base (Flag.mk' (u := φ (s₀ C)) (v := φ (y • s₀ C))
      (w := φ ((y * y) • s₀ C)) (φ.map_adj_iff.2 h01) (φ.map_adj_iff.2 h12)
      (φ.map_adj_iff.2 h02))).unique ⟨rfl, rfl, rfl⟩ ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩
  · obtain ⟨φ, ⟨h1, h2, h3⟩, -⟩ := flag_regular base F
    exact ⟨φ, Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))⟩

/-- **Genus `14`**: the genus `(2 − χ)/2` of the closed orientable combinatorial surface. -/
@[montpellier "79, 187–188"]
theorem genus_eq : (2 - ((Nat.card S : ℤ) - Nat.card surf.edgeSet + Nat.card faces)) / 2 = 14 := by
  rw [euler_char]; norm_num

/-! ## Theorem 8.2 on the example -/

/-- **Condition (1) of Theorem 8.2 fails for `η`**: some edge of the twist `A_η` lies in no
star of the surface. -/
@[montpellier "79, 187–188"]
theorem not_edgesInStars : ¬ EdgesInStars A (twistGraph A η) := by
  rw [edgesInStars_iff x_mul_x_mem η_smul η_H1 (by norm_num : 2 < 7) isPolygon connected]
  exact twist_no_triangle

/-- **`η` is not a strict homothety**: the twist `A_η` is not isomorphic to the surface. -/
@[montpellier "79, 187–188"]
theorem not_strict : ¬ IsStrict A η := fun h =>
  twist_no_triangle (strict_conditions x_mul_x_mem η_smul η_H1 (by norm_num : 2 < 7) isPolygon
    connected h (s₀ C)).1

end Grothendieck.Alderliefste2612_00009
