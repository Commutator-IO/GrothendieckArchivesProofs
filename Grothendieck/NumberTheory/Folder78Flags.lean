/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 78, page 10: the automorphisms of a combinatorial polygon act simply on its flags

Page 2 of folder 78 (transcription `transcripts/78/batch-01.fr.tex`) gives a polygon on a finite
set `S` of vertices by « une partie à deux éléments `ω = {u, u⁻¹}` de `𝔖_S` formée de
permutations circulaires inverses l'une de l'autre »; its combinatorial automorphisms are the
normaliser of `ω` in `𝔖_S`. Page 10 calls *repère* (flag) a pair `(s₀, u)` of a vertex and an
element of `ω` (« d'un sommet et d'une orientation »), and states:

> **Prop 1.** `Γ = Aut(S, ω)` est simplement transitif sur l'ensemble des repères.
>
> **Cor 1.** Soient `Π`, `Π'` deux polygones combinatoires isomorphes et `r₀` un repère de `Π`.
> Alors `Isom(Π, Π') → Rep(Π')`, `θ ↦ θ(r₀)`, est bijective.

Here a circular permutation is a cycle moving every point (`IsCircular`), `ω = omega u`, an
automorphism is a permutation `g` with `g u g⁻¹ ∈ ω`, an isomorphism `θ : S ≃ S'` one with
`θ u θ⁻¹ ∈ ω'` (`Equiv.permCongr`), and `θ` sends the flag `(s, v)` to `(θ s, θ v θ⁻¹)`.

## Main results

* `prop1` (p. 10, Prop 1): for flags `(s, v)`, `(s', v')` there is a unique automorphism `g`
  with `g s = s'` and `g v g⁻¹ = v'`. Existence: `v` and `v'` have the same cycle type, so they
  are conjugate (`Equiv.Perm.isConj_iff_cycleType_eq`), and a power of `v'` corrects the vertex;
  uniqueness: an automorphism fixing a flag commutes with `v` and fixes `s`, hence every
  `v^i s`, which is every vertex.
* `cor1` (p. 10, Cor 1), formal from `prop1`.

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 2 and 10.
-/

@[expose] public section

namespace Grothendieck.Folder78Flags

open Equiv

variable {S S' : Type*}

/-- A circular permutation of `S`: a cycle moving every point. -/
def IsCircular (u : Perm S) : Prop := u.IsCycle ∧ ∀ x, u x ≠ x

/-- The combinatorial polygon structure `ω = {u, u⁻¹}`. -/
def omega (u : Perm S) : Set (Perm S) := {u, u⁻¹}

theorem mem_omega {u v : Perm S} : v ∈ omega u ↔ v = u ∨ v = u⁻¹ := Iff.rfl

theorem inv_mem_omega {u v : Perm S} (hv : v ∈ omega u) : v⁻¹ ∈ omega u := by
  rcases mem_omega.1 hv with h | h
  · exact mem_omega.2 (Or.inr (by rw [h]))
  · exact mem_omega.2 (Or.inl (by rw [h, inv_inv]))

theorem IsCircular.of_mem_omega {u v : Perm S} (hu : IsCircular u) (hv : v ∈ omega u) :
    IsCircular v := by
  rcases mem_omega.1 hv with rfl | rfl
  · exact hu
  · exact ⟨hu.1.inv, fun x h => hu.2 x (by simpa using (congrArg u h).symm)⟩

theorem cycleType_of_mem_omega [Fintype S] [DecidableEq S] {u v : Perm S} (hv : v ∈ omega u) :
    v.cycleType = u.cycleType := by
  rcases mem_omega.1 hv with rfl | rfl
  · rfl
  · exact Perm.cycleType_inv u

/-- `θ v⁻¹ θ⁻¹ = (θ v θ⁻¹)⁻¹`. -/
theorem permCongr_inv (θ : S ≃ S') (v : Perm S) : θ.permCongr v⁻¹ = (θ.permCongr v)⁻¹ := by
  rw [eq_comm, inv_eq_iff_mul_eq_one]
  ext x
  simp [Perm.mul_apply]

/-- An isomorphism carrying `u` into `ω'` carries all of `ω` into `ω'`. -/
theorem permCongr_mem_omega {θ : S ≃ S'} {u : Perm S} {u' : Perm S'}
    (h : θ.permCongr u ∈ omega u') {v : Perm S} (hv : v ∈ omega u) :
    θ.permCongr v ∈ omega u' := by
  rcases mem_omega.1 hv with rfl | rfl
  · exact h
  · rw [permCongr_inv]
    exact inv_mem_omega h

/-- The inverse of an isomorphism is an isomorphism. -/
theorem symm_permCongr_mem_omega {θ : S ≃ S'} {u : Perm S} {u' : Perm S'}
    (h : θ.permCongr u ∈ omega u') : θ.symm.permCongr u' ∈ omega u := by
  have e : θ.symm.permCongr (θ.permCongr u) = u := by ext x; simp
  rcases mem_omega.1 h with h | h
  · exact mem_omega.2 (Or.inl (by rw [← h, e]))
  · refine mem_omega.2 (Or.inr ?_)
    rw [← inv_inv u', ← h, permCongr_inv, e]

/-- A permutation commuting with a circular permutation `v` and fixing one point is the
identity. -/
theorem eq_one_of_commute {v k : Perm S} (hv : IsCircular v) {s : S} (hs : k s = s)
    (hc : k * v = v * k) : k = 1 := by
  ext t
  obtain ⟨i, hi⟩ := hv.1.exists_zpow_eq (hv.2 s) (hv.2 t)
  have hc' : Commute k v := hc
  rw [← hi, Perm.one_apply, ← Perm.mul_apply, (hc'.zpow_right i).eq, Perm.mul_apply, hs]

/-- **Page 10, Prop 1.** `Aut(S, ω)` acts simply transitively on the flags: for `v, v' ∈ ω` and
vertices `s, s'` there is a unique automorphism `g` (`g u g⁻¹ ∈ ω`) with `g s = s'` and
`g v g⁻¹ = v'`. -/
@[montpellier "78, 10"]
theorem prop1 [Finite S] {u : Perm S} (hu : IsCircular u) {s s' : S}
    {v v' : Perm S} (hv : v ∈ omega u) (hv' : v' ∈ omega u) :
    ∃! g : Perm S, g * u * g⁻¹ ∈ omega u ∧ g s = s' ∧ g * v * g⁻¹ = v' := by
  classical
  have := Fintype.ofFinite S
  have cv := hu.of_mem_omega hv
  have cv' := hu.of_mem_omega hv'
  obtain ⟨h, hh⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2
    ((cycleType_of_mem_omega hv).trans (cycleType_of_mem_omega hv').symm))
  obtain ⟨i, hi⟩ := cv'.1.exists_zpow_eq (cv'.2 (h s)) (cv'.2 s')
  set a := v' ^ i * h with ha
  have hgv : a * v * a⁻¹ = v' := by
    rw [ha, mul_inv_rev, show v' ^ i * h * v * (h⁻¹ * (v' ^ i)⁻¹) =
      v' ^ i * (h * v * h⁻¹) * (v' ^ i)⁻¹ by group, hh]
    group
  refine ⟨a, ⟨?_, by rw [ha, Perm.mul_apply, hi], hgv⟩, ?_⟩
  · rcases mem_omega.1 hv with rfl | rfl
    · rw [hgv]; exact hv'
    · rw [show a * u * a⁻¹ = (a * u⁻¹ * a⁻¹)⁻¹ by group, hgv]
      exact inv_mem_omega hv'
  · rintro g ⟨-, hgs, hg⟩
    have e1 : g * v = v' * g := by rw [← hg]; group
    have e2 : a⁻¹ * v' = v * a⁻¹ := by rw [← hgv]; group
    have hk : a⁻¹ * g = 1 := by
      apply eq_one_of_commute cv (s := s)
      · rw [Perm.mul_apply, hgs, ← hi, ← Perm.mul_apply (v' ^ i) h s, ← ha,
          ← Perm.mul_apply a⁻¹ a s, inv_mul_cancel, Perm.one_apply]
      · rw [mul_assoc, e1, ← mul_assoc, e2, mul_assoc]
    rw [← inv_mul_eq_one.1 hk]

/-- **Page 10, Cor 1.** If `θ₀ : Π ≅ Π'` is an isomorphism of combinatorial polygons and
`(s₀, v₀)` a flag of `Π`, then `θ ↦ θ(s₀, v₀) = (θ s₀, θ v₀ θ⁻¹)` is a bijection from the
isomorphisms `Π ≅ Π'` onto the flags of `Π'`. -/
@[montpellier "78, 10"]
theorem cor1 [Finite S] {u : Perm S} {u' : Perm S'} (hu : IsCircular u)
    (θ₀ : S ≃ S') (hθ₀ : θ₀.permCongr u ∈ omega u') {s₀ : S} {v₀ : Perm S}
    (hv₀ : v₀ ∈ omega u) :
    Function.Bijective (fun θ : {θ : S ≃ S' // θ.permCongr u ∈ omega u'} =>
      (⟨(θ.val s₀, θ.val.permCongr v₀), permCongr_mem_omega θ.property hv₀⟩ :
        {r : S' × Perm S' // r.2 ∈ omega u'})) := by
  constructor
  · rintro ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨hs, hv⟩ := h
    let k : Perm S := θ₁.trans θ₂.symm
    have hk : k = 1 := by
      apply eq_one_of_commute (hu.of_mem_omega hv₀) (s := s₀)
      · simp [k, hs]
      · ext x
        have := congrArg (fun p : Perm S' => p (θ₁ x)) hv
        simp only [permCongr_apply, symm_apply_apply] at this
        simp [k, Perm.mul_apply, this]
    refine Subtype.ext (Equiv.ext fun x => ?_)
    have := congrArg (fun p : Perm S => p x) hk
    simp only [k, trans_apply, Perm.one_apply] at this
    exact (symm_apply_eq θ₂).1 this
  · rintro ⟨⟨s', v'⟩, hv'⟩
    change v' ∈ omega u' at hv'
    have hw : θ₀.symm.permCongr v' ∈ omega u :=
      permCongr_mem_omega (symm_permCongr_mem_omega hθ₀) hv'
    obtain ⟨g, ⟨hgu, hgs, hgv⟩, -⟩ := prop1 hu (s := s₀) (s' := θ₀.symm s') hv₀ hw
    have e : ∀ w : Perm S, (g.trans θ₀).permCongr w = θ₀.permCongr (g * w * g⁻¹) := by
      intro w; ext x; simp [Perm.mul_apply]
    refine ⟨⟨g.trans θ₀, by rw [e]; exact permCongr_mem_omega hθ₀ hgu⟩, ?_⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp [hgs]
    · change (g.trans θ₀).permCongr v₀ = v'
      rw [e, hgv]
      ext x
      simp

end Grothendieck.Folder78Flags
