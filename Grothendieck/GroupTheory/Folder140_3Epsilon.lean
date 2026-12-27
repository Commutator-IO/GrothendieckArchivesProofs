/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pages 590–609: the group `ℰ` of order 8

Grothendieck considers the triples `(u, a, b)`, where `u` lies in a group `Z^!_{ρ,σ}`, `a` in the
normaliser `N_ρ^*` and `b` in the normaliser `N_σ^*`, with `u ≡ b` modulo `Π̂₀` and `u ≡ ε₃(u)[σ] a`
modulo `Π̂ = Π̂₀ × {±1}`, (62). The quotient `ℰ` of the group of these triples by the subgroup (81)
is an extension of `μ × μ` by `μ = {±1}`, (84), and he determines it: it is the dihedral group of
order 8.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').

## The hypotheses

On the pages the ambient group is `𝓜`, an extension built from the profinite group `𝔊̂⁺` and from
its automorphisms, and `Z^!_{ρ,σ}` is defined in it. Neither is constructed here. `LacetFrame` is
a group `M` with subgroups and signs having the properties which the pages use to define `ℰ` and to
study it:

* (35 bis) of page 580, `[u, σ] ≡ ε₂(u)` modulo `Π̂₀`: field `bracket`;
* (51), (52) of page 586, the existence of `a` and `b` over each `u`: field `lift`;
* `(ε₃, ε₂)` maps `Z^!_{ρ,σ}` onto `{±1} × {±1}`: field `surj`. The order 8 depends on it. On the
  pages it comes from the action of the Galois group of `ℚ` on roots of unity.

The theorems below are therefore theorems on every `LacetFrame`; that the group `𝓜` of the pages
gives one is not proved. `Folder140_3EpsilonGL` gives an example, with `M = GL(2, ℤ/12)`.

## Main results

* `LacetFrame.triples` (62), `exists_triple`, `fst_eq_one_iff`: the Proposition of page 590;
* `index_triples`, `not_normal`, `triples₀_normal` (page 599): the indices 4, 4, 8, and which of
  the subgroups are invariant;
* `Eps`, `signs_surjective`, `ker_signs`, `card_eps` (84): `ℰ`, of order 8, a central extension
  of `μ × μ` by `μ`;
* `sq_eq_one_iff`: the Proposition of page 601; `ncard_orderOf_eq_four`, `eq_or_eq_inv`,
  `zpowers_eq`, `isCyclic_iff`: Corollaire 1 of page 602; `not_split`: Corollaire 2;
* `not_commutative`: the Corollaire of page 607;
* `epsEquiv` (111), `conj_eq_inv` (110), (113), `commutator_eq` (115), pages 608 and 609: `ℰ` is
  the dihedral group of order 8.

The proofs go through the homomorphism `toDihedral` onto `DihedralGroup 4`, with coordinates
`ε₃(u)`, `ε₂(u)` and the sign `s` such that `u ≡ s ε₃(u)[σ] a` modulo `Π̂₀`. This order is ours: on
the pages the corollaries come first, and the structure of `ℰ` last.
-/

@[expose] public section

namespace Grothendieck.Folder140_3

/-- `s ↦ g ^ ν` for `s = (−1) ^ ν`, `ν ∈ {0, 1}`: `1` if `s = 1` and `g` if `s = −1`. This is the
notation `ε[σ]`, `ε[τ']` of page 600 (margin). -/
@[montpellier "140-3, 600"]
def signPow {G : Type*} [Group G] (s : ℤˣ) (g : G) : G := if s = 1 then 1 else g

/-- `−1` if `s = t = −1`, and `1` otherwise. -/
def signPair (s t : ℤˣ) : ℤˣ := if s = 1 then 1 else t

section signPow

variable {G : Type*} [Group G]

@[simp] lemma signPow_one (g : G) : signPow 1 g = 1 := ite_eq_left rfl

@[simp] lemma signPow_neg_one (g : G) : signPow (-1) g = g := ite_eq_right (by decide)

lemma map_signPow {H : Type*} [Group H] (f : G →* H) (s : ℤˣ) (g : G) :
    f (signPow s g) = signPow s (f g) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- If `z² = 1`, then `s ↦ z ^ ν` is a homomorphism. -/
lemma signPow_mul {z : G} (hz : z * z = 1) (s t : ℤˣ) :
    signPow (s * t) z = signPow s z * signPow t z := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [hz]

lemma signPow_injective {z : G} (hz : z ≠ 1) {s t : ℤˣ} (h : signPow s z = signPow t z) :
    s = t := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp_all [eq_comm]

/-- If `σ² = z`, then `σ^ν σ^ν' = z^(ν ν') σ^(ν + ν')`, with `ν + ν'` taken modulo 2. -/
lemma signPow_mul_signPow {z σ : G} (hσ : σ * σ = z) (s t : ℤˣ) :
    signPow s σ * signPow t σ = signPow (signPair s t) z * signPow (s * t) σ := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [hσ, signPair]

end signPow

/-- The data from which `ℰ` is made, with the properties that are used. On the pages, `M` is the
group `𝓜 ⊃ 𝔊̂⁺` of page 581, `N = Π̂₀`, `z = −1`, so that `Π̂ = Π̂₀ × {±1}`; `ε₂`, `ε₃` are the
classes modulo 4 and modulo 3 of the multiplier; `Z = Z^!_{ρ,σ} = 𝓜^![0]`; `A = N_ρ^*`,
`B = N_σ^*` are the normalisers of `L_ρ` and `L_σ`. -/
@[montpellier "140-3, 590"]
structure LacetFrame (M : Type*) [Group M] where
  /-- `Π̂₀`. -/
  N : Subgroup M
  /-- `Π̂₀` is invariant. -/
  normal : N.Normal
  /-- The element `−1`. -/
  z : M
  /-- The element `σ`, with `σ² = −1`. -/
  σ : M
  /-- `−1` is central. -/
  z_comm : ∀ g, z * g = g * z
  /-- `(−1)² = 1`. -/
  z_mul_self : z * z = 1
  /-- `−1 ∉ Π̂₀`. -/
  z_notMem : z ∉ N
  /-- `σ² = −1`. -/
  σ_mul_self : σ * σ = z
  /-- The sign `ε₂`. -/
  ε₂ : M →* ℤˣ
  /-- The sign `ε₃`. -/
  ε₃ : M →* ℤˣ
  /-- `Z^!_{ρ,σ}`. -/
  Z : Subgroup M
  /-- `N_ρ^*`. -/
  A : Subgroup M
  /-- `N_σ^*`. -/
  B : Subgroup M
  /-- `−1 ∈ N_ρ^*`. -/
  z_mem : z ∈ A
  /-- (35 bis) of page 580: `[u, σ] ≡ ε₂(u)` modulo `Π̂₀`. -/
  bracket : ∀ u ∈ Z, (u : M ⧸ N) * (σ : M ⧸ N) =
    ((signPow (ε₂ u) z : M) : M ⧸ N) * (σ : M ⧸ N) * (u : M ⧸ N)
  /-- (51), (52) of page 586: over each `u` there is a triple `(u, a, b)` with `u ≡ b ≡ ε₃[σ] a`
  modulo `Π̂₀`. -/
  lift : ∀ u ∈ Z, ∃ a ∈ A, ∃ b ∈ B, (u : M ⧸ N) = b ∧
    (u : M ⧸ N) = ((signPow (ε₃ u) σ : M) : M ⧸ N) * a
  /-- `(ε₃, ε₂)` maps `Z` onto `{±1} × {±1}` (pages 599 and 600). -/
  surj : ∀ s t : ℤˣ, ∃ u ∈ Z, ε₃ u = s ∧ ε₂ u = t

namespace LacetFrame

variable {M : Type*} [Group M] (F : LacetFrame M)

instance : F.N.Normal := F.normal

/-- The reduction modulo `Π̂₀`. -/
def q : M →* M ⧸ F.N := QuotientGroup.mk' F.N

lemma q_z_comm (x : M ⧸ F.N) : F.q F.z * x = x * F.q F.z := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective F.N x
  exact (map_mul F.q _ _).symm.trans ((congrArg F.q (F.z_comm g)).trans (map_mul F.q _ _))

lemma q_z_mul_self : F.q F.z * F.q F.z = 1 := by rw [← map_mul, F.z_mul_self, map_one]

lemma q_z_ne_one : F.q F.z ≠ 1 := fun h => F.z_notMem ((QuotientGroup.eq_one_iff _).1 h)

lemma q_σ_mul_self : F.q F.σ * F.q F.σ = F.q F.z := by rw [← map_mul, F.σ_mul_self]

lemma sign_comm (s : ℤˣ) (x : M ⧸ F.N) :
    signPow s (F.q F.z) * x = x * signPow s (F.q F.z) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [F.q_z_comm]

/-- (35 bis) of page 580, for `ε[σ]`. -/
lemma bracket' {u : M} (hu : u ∈ F.Z) (t : ℤˣ) : F.q u * signPow t (F.q F.σ) =
    signPow (signPair (F.ε₂ u) t) (F.q F.z) * signPow t (F.q F.σ) * F.q u := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · have : signPair (F.ε₂ u) 1 = 1 := by unfold signPair; split_ifs <;> rfl
    simp [this]
  · have : signPair (F.ε₂ u) (-1) = F.ε₂ u := by
      rcases Int.units_eq_one_or (F.ε₂ u) with h | h <;> simp [h, signPair]
    have h := F.bracket u hu
    rw [this, signPow_neg_one, ← map_signPow]
    exact h

/-- The relation `u ≡ s · ε₃(u)[σ] a` modulo `Π̂₀`, with a sign `s`. For some `s` it says that
`u ≡ ε₃(u)[σ] a` modulo `Π̂`. -/
def Rel (s : ℤˣ) (u a : M) : Prop :=
  F.q u = signPow s (F.q F.z) * signPow (F.ε₃ u) (F.q F.σ) * F.q a

variable {F}

lemma Rel.unique {s t : ℤˣ} {u a : M} (h : F.Rel s u a) (h' : F.Rel t u a) : s = t := by
  unfold Rel at h h'
  rw [h, mul_left_inj, mul_left_inj] at h'
  exact signPow_injective F.q_z_ne_one h'

lemma Rel.one : F.Rel 1 1 1 := by simp [Rel]

/-- The computation of page 587: how the signs multiply. -/
lemma Rel.mul {s s' : ℤˣ} {u a u' a' : M} (hu : u ∈ F.Z) (h : F.Rel s u a) (h' : F.Rel s' u' a') :
    F.Rel (s * s' * signPair (F.ε₂ u * F.ε₃ u) (F.ε₃ u')) (u * u') (a * a') := by
  have hz := F.q_z_mul_self
  have hb := F.bracket' hu (F.ε₃ u')
  have hσ := signPow_mul_signPow F.q_σ_mul_self (F.ε₃ u') (F.ε₃ u)
  have hc : signPair (F.ε₂ u * F.ε₃ u) (F.ε₃ u') =
      signPair (F.ε₂ u) (F.ε₃ u') * signPair (F.ε₃ u') (F.ε₃ u) := by
    generalize F.ε₂ u = x, F.ε₃ u = y, F.ε₃ u' = t
    revert x y t
    decide
  unfold Rel at h h' ⊢
  rw [map_mul, h', map_mul, map_mul, hc, signPow_mul hz, signPow_mul hz, signPow_mul hz,
    mul_comm (F.ε₃ u)]
  set S := signPow s (F.q F.z)
  set S' := signPow s' (F.q F.z)
  set C := signPow (signPair (F.ε₂ u) (F.ε₃ u')) (F.q F.z)
  set D := signPow (signPair (F.ε₃ u') (F.ε₃ u)) (F.q F.z)
  calc F.q u * (S' * signPow (F.ε₃ u') (F.q F.σ) * F.q a')
      = S' * (F.q u * signPow (F.ε₃ u') (F.q F.σ)) * F.q a' := by
        rw [← mul_assoc, ← mul_assoc, ← F.sign_comm s', mul_assoc S']
    _ = S' * (C * (S * (signPow (F.ε₃ u') (F.q F.σ) * signPow (F.ε₃ u) (F.q F.σ)))) *
          (F.q a * F.q a') := by
        rw [hb, h, mul_assoc C, ← mul_assoc _ (S * _), ← mul_assoc _ S, ← F.sign_comm s]
        simp only [mul_assoc, S]
    _ = _ := by
        rw [hσ, ← mul_assoc S, ← mul_assoc C, ← mul_assoc S', ← mul_assoc C S,
          F.sign_comm _ S, ← mul_assoc S', ← mul_assoc S', F.sign_comm s' S]
        simp only [mul_assoc, S', C, D]

lemma Rel.inv {s : ℤˣ} {u a : M} (hu : u ∈ F.Z) (h : F.Rel s u a) : ∃ t, F.Rel t u⁻¹ a⁻¹ := by
  have hz := F.q_z_mul_self
  have hi : F.ε₃ u⁻¹ = F.ε₃ u := by rw [map_inv, Int.units_inv_eq_self]
  have hσ' : signPow (F.ε₃ u) (F.q F.σ) * signPow (F.ε₃ u) (F.q F.σ) =
      signPow (F.ε₃ u) (F.q F.z) := by
    rcases Int.units_eq_one_or (F.ε₃ u) with h | h <;> simp [h, F.q_σ_mul_self]
  have hb := F.bracket' (F.Z.inv_mem hu) (F.ε₃ u)
  refine ⟨F.ε₃ u * signPair (F.ε₂ u⁻¹) (F.ε₃ u) * s, ?_⟩
  unfold Rel at h ⊢
  have ha : F.q a⁻¹ = signPow (signPair (F.ε₂ u⁻¹) (F.ε₃ u) * s) (F.q F.z) *
      signPow (F.ε₃ u) (F.q F.σ) * F.q u⁻¹ := by
    have h1 : F.q a = (signPow s (F.q F.z) * signPow (F.ε₃ u) (F.q F.σ))⁻¹ * F.q u := by
      rw [h, inv_mul_cancel_left]
    rw [map_inv, h1, mul_inv_rev, inv_inv, ← map_inv, ← mul_assoc, ← F.sign_comm s, mul_assoc,
      hb, signPow_mul hz, F.sign_comm _ (signPow s _)]
    simp only [mul_assoc]
  have hs (x y t : ℤˣ) : x * y * t * (y * t) * x = 1 := by
    revert x y t
    decide
  rw [hi, ha, ← mul_assoc, ← mul_assoc, mul_assoc (signPow (_ * _) (F.q F.z)), ← F.sign_comm,
    ← mul_assoc, ← signPow_mul hz, mul_assoc (signPow _ (F.q F.z)), hσ', ← signPow_mul hz, hs,
    signPow_one, one_mul]

/-! ## The group `S₀^Π Γ^!` and its map to the dihedral group -/

variable (F)

/-- `S₀^Π Γ^!`, (62) of page 590: the triples `(u, a, b) ∈ Z × N_ρ^* × N_σ^*` with `u ≡ b` modulo
`Π̂₀` and `u ≡ ε₃[σ] a` modulo `Π̂ = Π̂₀ × {±1}`. That it is a subgroup is part a) of the
Proposition of page 590. -/
@[montpellier "140-3, 590"]
def triples : Subgroup (M × M × M) where
  carrier := {x | (x.1 ∈ F.Z ∧ x.2.1 ∈ F.A ∧ x.2.2 ∈ F.B) ∧ F.q x.1 = F.q x.2.2 ∧
    ∃ s, F.Rel s x.1 x.2.1}
  one_mem' := ⟨⟨F.Z.one_mem, F.A.one_mem, F.B.one_mem⟩, rfl, 1, Rel.one⟩
  mul_mem' := by
    rintro x y ⟨⟨h1, h2, h3⟩, h4, s, h5⟩ ⟨⟨k1, k2, k3⟩, k4, t, k5⟩
    exact ⟨⟨F.Z.mul_mem h1 k1, F.A.mul_mem h2 k2, F.B.mul_mem h3 k3⟩,
      by rw [Prod.fst_mul, map_mul, h4, k4, ← map_mul]; rfl, _, h5.mul h1 k5⟩
  inv_mem' := by
    rintro x ⟨⟨h1, h2, h3⟩, h4, s, h5⟩
    exact ⟨⟨F.Z.inv_mem h1, F.A.inv_mem h2, F.B.inv_mem h3⟩,
      by rw [Prod.fst_inv, map_inv, h4, ← map_inv]; rfl, h5.inv h1⟩

/-- The sign `s` with `u ≡ s ε₃[σ] a` modulo `Π̂₀`. -/
noncomputable def sgn (x : F.triples) : ℤˣ := x.property.2.2.choose

lemma rel_sgn (x : F.triples) : F.Rel (F.sgn x) (x : M × M × M).1 (x : M × M × M).2.1 :=
  x.property.2.2.choose_spec

/-- The element of `𝔻₄` of coordinates `ε₃`, `ε₂` and the sign. -/
def code (e₃ e₂ s : ℤˣ) : DihedralGroup 4 :=
  if e₂ = 1 then .r ((if e₃ = 1 then 0 else 1) + if s = 1 then 0 else 2)
  else .sr ((if e₃ = 1 then 1 else 0) + if s = 1 then 0 else 2)

lemma code_mul : ∀ e₃ e₂ s e₃' e₂' s' : ℤˣ,
    code (e₃ * e₃') (e₂ * e₂') (s * s' * signPair (e₂ * e₃) e₃') =
      code e₃ e₂ s * code e₃' e₂' s' := by decide

lemma code_bijective : Function.Bijective fun p : ℤˣ × ℤˣ × ℤˣ => code p.1 p.2.1 p.2.2 := by
  decide

/-- The homomorphism `S₀^Π Γ^! → 𝔻₄` with coordinates `ε₃(u)`, `ε₂(u)` and the sign. -/
noncomputable def toDihedral : F.triples →* DihedralGroup 4 :=
  MonoidHom.mk' (fun x => code (F.ε₃ (x : M × M × M).1) (F.ε₂ (x : M × M × M).1) (F.sgn x))
    fun x y => by
      have h : F.sgn (x * y) = F.sgn x * F.sgn y *
          signPair (F.ε₂ (x : M × M × M).1 * F.ε₃ (x : M × M × M).1) (F.ε₃ (y : M × M × M).1) :=
        (F.rel_sgn (x * y)).unique ((F.rel_sgn x).mul x.property.1.1 (F.rel_sgn y))
      rw [h, Subgroup.coe_mul, Prod.fst_mul, map_mul, map_mul]
      exact code_mul _ _ _ _ _ _

lemma toDihedral_apply (x : F.triples) : F.toDihedral x =
    code (F.ε₃ (x : M × M × M).1) (F.ε₂ (x : M × M × M).1) (F.sgn x) := rfl

lemma sgn_eq {x : F.triples} {s : ℤˣ} (h : F.Rel s (x : M × M × M).1 (x : M × M × M).2.1) :
    F.sgn x = s := (F.rel_sgn x).unique h

/-- Page 591: the triples `(1, ε, 1)`, `ε = ±1`, are in `S₀^Π Γ^!`. -/
lemma mem_mu : ((1, F.z, 1) : M × M × M) ∈ F.triples ∧
    F.Rel (-1) 1 F.z :=
  have h : F.Rel (-1) 1 F.z := by simp [Rel, F.q_z_mul_self]
  ⟨⟨⟨F.Z.one_mem, F.z_mem, F.B.one_mem⟩, rfl, _, h⟩, h⟩

/-- Part b) of the Proposition of page 590: `(u, a, b) ↦ u` maps `S₀^Π Γ^!` onto `Z`. -/
@[montpellier "140-3, 590"]
theorem exists_triple {u : M} (hu : u ∈ F.Z) (s : ℤˣ) :
    ∃ x : F.triples, (x : M × M × M).1 = u ∧ F.sgn x = s := by
  obtain ⟨a, ha, b, hb, h1, h2⟩ := F.lift u hu
  have h3 : F.Rel s u (signPow s F.z * a) := by
    unfold Rel
    have h4 : F.q u = signPow (F.ε₃ u) (F.q F.σ) * F.q a := by
      rw [← map_signPow]
      exact h2
    rw [map_mul, map_signPow, ← mul_assoc, mul_assoc (signPow s _), ← F.sign_comm, ← mul_assoc,
      ← signPow_mul F.q_z_mul_self, Int.units_mul_self, signPow_one, one_mul, h4]
  have h5 : signPow s F.z * a ∈ F.A := by
    refine F.A.mul_mem ?_ ha
    unfold signPow
    split_ifs
    exacts [F.A.one_mem, F.z_mem]
  exact ⟨⟨(u, signPow s F.z * a, b), ⟨hu, h5, hb⟩, h1, s, h3⟩, rfl, F.sgn_eq h3⟩

/-- Part b) of the Proposition of page 590: the kernel of `(u, a, b) ↦ u` is formed of the
`(1, ±1, 1)`, if `N_ρ^* ∩ Π̂ ⊂ {±1}` and `N_σ^* ∩ Π̂₀ = 1`, which is (57) of page 591. -/
@[montpellier "140-3, 590"]
theorem fst_eq_one_iff (hA : ∀ a ∈ F.A, (∃ s, F.q a = signPow s (F.q F.z)) → a = 1 ∨ a = F.z)
    (hB : ∀ b ∈ F.B, b ∈ F.N → b = 1) (x : F.triples) : (x : M × M × M).1 = 1 ↔
      (x : M × M × M) = 1 ∨ (x : M × M × M) = (1, F.z, 1) := by
  constructor
  · obtain ⟨⟨u, a, b⟩, ⟨h1, h2, h3⟩, h4, s, h5⟩ := x
    rintro rfl
    have hb : b = 1 := hB b h3 ((QuotientGroup.eq_one_iff b).1 (h4.symm.trans (map_one F.q)))
    have ha : F.q a = signPow s (F.q F.z) := by
      unfold Rel at h5
      rw [map_one, map_one, signPow_one, mul_one] at h5
      rw [← one_mul (F.q a), ← signPow_one (F.q F.z), ← Int.units_mul_self s,
        signPow_mul F.q_z_mul_self, mul_assoc, ← h5, mul_one]
    rcases hA a h2 ⟨s, ha⟩ with rfl | rfl
    · exact Or.inl (Prod.ext rfl (Prod.ext rfl hb))
    · exact Or.inr (Prod.ext rfl (Prod.ext rfl hb))
  · rintro (h | h) <;> simp [h]

lemma toDihedral_surjective : Function.Surjective F.toDihedral := by
  intro d
  obtain ⟨⟨s, t, r⟩, rfl⟩ := code_bijective.surjective d
  obtain ⟨u, hu, h3, h2⟩ := F.surj s t
  obtain ⟨x, hx, hs⟩ := F.exists_triple hu r
  exact ⟨x, by rw [toDihedral_apply, hx, h3, h2, hs]⟩

/-- `S₀^{Π₀} Γ^{!0}`, (81) of page 598: the triples of `S₀^Π Γ^!` with `ε₂(u) = ε₃(u) = 1` and
`u ≡ a` modulo `Π̂₀`, as a subgroup of `S₀^Π Γ^!`. -/
@[montpellier "140-3, 598"]
def triples₀ : Subgroup F.triples where
  carrier := {x | (F.ε₂ (x : M × M × M).1 = 1 ∧ F.ε₃ (x : M × M × M).1 = 1) ∧
    F.q (x : M × M × M).1 = F.q (x : M × M × M).2.1}
  one_mem' := ⟨⟨map_one _, map_one _⟩, rfl⟩
  mul_mem' := by
    rintro x y ⟨⟨h1, h2⟩, h3⟩ ⟨⟨k1, k2⟩, k3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Subgroup.coe_mul, Prod.fst_mul, map_mul, h1, k1, mul_one]
    · rw [Subgroup.coe_mul, Prod.fst_mul, map_mul, h2, k2, mul_one]
    · rw [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_mul, map_mul, map_mul, h3, k3]
  inv_mem' := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Subgroup.coe_inv, Prod.fst_inv, map_inv, h1, inv_one]
    · rw [Subgroup.coe_inv, Prod.fst_inv, map_inv, h2, inv_one]
    · rw [Subgroup.coe_inv, Prod.fst_inv, Prod.snd_inv, Prod.fst_inv, map_inv, map_inv, h3]

lemma code_eq_iff {s t r s' t' r' : ℤˣ} : code s t r = code s' t' r' ↔ s = s' ∧ t = t' ∧ r = r' :=
  (code_bijective.injective.eq_iff (a := (s, t, r)) (b := (s', t', r'))).trans (by simp)

/-- `S₀^{Π₀} Γ^{!0}` is the kernel of the homomorphism to `𝔻₄`. -/
lemma triples₀_eq_ker : F.triples₀ = F.toDihedral.ker := by
  ext x
  have h1 : (1 : DihedralGroup 4) = code 1 1 1 := by decide
  rw [MonoidHom.mem_ker, toDihedral_apply, h1, code_eq_iff]
  constructor
  · rintro ⟨⟨h2, h3⟩, h⟩
    exact ⟨h3, h2, F.sgn_eq (by simp [Rel, h3, h])⟩
  · rintro ⟨h3, h2, hs⟩
    have h := F.rel_sgn x
    unfold Rel at h
    rw [hs, h3, signPow_one, signPow_one, one_mul, one_mul] at h
    exact ⟨⟨h2, h3⟩, h⟩

/-- Page 599, b): `S₀^{Π₀} Γ^{!0}` is invariant in `S₀^Π Γ^!`. -/
@[montpellier "140-3, 599"]
instance triples₀_normal : F.triples₀.Normal := by
  rw [triples₀_eq_ker]
  infer_instance

/-! ## The group `ℰ` -/

/-- The group `ℰ = S₀^Π Γ^!/S₀^{Π₀} Γ^{!0}`, (84) of page 600. -/
@[montpellier "140-3, 600"]
abbrev Eps := F.triples ⧸ F.triples₀

/-- (111) of page 608: `ℰ ≃ 𝔻₄`, the dihedral group of order 8. -/
@[montpellier "140-3, 608"]
noncomputable def epsEquiv : F.Eps ≃* DihedralGroup 4 :=
  (QuotientGroup.quotientMulEquivOfEq F.triples₀_eq_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ F.toDihedral_surjective)

lemma epsEquiv_mk (x : F.triples) : F.epsEquiv x = F.toDihedral x := rfl

/-- `ε₃ : ℰ → {±1}`. -/
@[montpellier "140-3, 600"]
def eps₃ : F.Eps →* ℤˣ :=
  QuotientGroup.lift F.triples₀ ((F.ε₃.comp (MonoidHom.fst M (M × M))).comp F.triples.subtype)
    fun _ h => h.1.2

/-- `ε₂ : ℰ → {±1}`. -/
@[montpellier "140-3, 600"]
def eps₂ : F.Eps →* ℤˣ :=
  QuotientGroup.lift F.triples₀ ((F.ε₂.comp (MonoidHom.fst M (M × M))).comp F.triples.subtype)
    fun _ h => h.1.1

/-- The image of `(1, −1, 1)` in `ℰ`, the generator of the subgroup `μ`. -/
@[montpellier "140-3, 600"]
def mu : F.Eps := (⟨_, F.mem_mu.1⟩ : F.triples)

/-- `ε₃` in `𝔻₄`. -/
def d₃ : DihedralGroup 4 → ℤˣ
  | .r i => (-1) ^ i.val
  | .sr i => -(-1) ^ i.val

/-- `ε₂` in `𝔻₄`. -/
def d₂ : DihedralGroup 4 → ℤˣ
  | .r _ => 1
  | .sr _ => -1

lemma d_code : ∀ s t r : ℤˣ, d₃ (code s t r) = s ∧ d₂ (code s t r) = t := by decide

lemma eps₃_eq (x : F.Eps) : F.eps₃ x = d₃ (F.epsEquiv x) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact (d_code _ _ (F.sgn x)).1.symm

lemma eps₂_eq (x : F.Eps) : F.eps₂ x = d₂ (F.epsEquiv x) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact (d_code _ _ (F.sgn x)).2.symm

lemma epsEquiv_mu : F.epsEquiv F.mu = .r 2 := by
  rw [mu, epsEquiv_mk, toDihedral_apply, F.sgn_eq F.mem_mu.2, map_one, map_one]
  decide

/-- Page 599: `S₀^{Π₀} Γ^{!0}` has index 8, that is, `ℰ` has order 8. -/
@[montpellier "140-3, 599"]
theorem card_eps : Nat.card F.Eps = 8 := by
  rw [Nat.card_congr F.epsEquiv.toEquiv, DihedralGroup.nat_card]

/-- (84) of page 600: `(ε₃, ε₂) : ℰ → μ × μ` is onto. -/
@[montpellier "140-3, 600"]
theorem signs_surjective (s t : ℤˣ) : ∃ x : F.Eps, F.eps₃ x = s ∧ F.eps₂ x = t := by
  refine ⟨F.epsEquiv.symm (code s t 1), ?_⟩
  rw [eps₃_eq, eps₂_eq, MulEquiv.apply_symm_apply]
  exact d_code s t 1

/-- (84) of page 600: the kernel of `(ε₃, ε₂)` is `μ`, of order 2 and central. -/
@[montpellier "140-3, 600"]
theorem ker_signs : (∀ x : F.Eps, F.eps₃ x = 1 ∧ F.eps₂ x = 1 ↔ x = 1 ∨ x = F.mu) ∧
    F.mu ≠ 1 ∧ ∀ x, x * F.mu = F.mu * x := by
  have h : ∀ d : DihedralGroup 4, (d₃ d = 1 ∧ d₂ d = 1 ↔ d = 1 ∨ d = .r 2) ∧
      d * .r 2 = .r 2 * d := by decide
  refine ⟨fun x => ?_, fun h1 => ?_, fun x => F.epsEquiv.injective ?_⟩
  · rw [eps₃_eq, eps₂_eq, (h _).1, ← F.epsEquiv_mu, F.epsEquiv.injective.eq_iff,
      map_eq_one_iff _ F.epsEquiv.injective]
  · have := F.epsEquiv_mu
    rw [h1, map_one] at this
    revert this
    decide
  · rw [map_mul, map_mul, epsEquiv_mu, (h _).2]

/-- **Proposition of page 601**: `x² = 1` in `ℰ` if and only if `ε₃(x) = 1` or
`ε₂(x) ε₃(x) = 1`. -/
@[montpellier "140-3, 601"]
theorem sq_eq_one_iff (x : F.Eps) : x ^ 2 = 1 ↔ F.eps₃ x = 1 ∨ F.eps₂ x * F.eps₃ x = 1 := by
  have h : ∀ d : DihedralGroup 4, d ^ 2 = 1 ↔ d₃ d = 1 ∨ d₂ d * d₃ d = 1 := by decide
  rw [eps₃_eq, eps₂_eq, ← h, ← map_pow, map_eq_one_iff _ F.epsEquiv.injective]

/-- Corollaire 1 of page 602: the elements of order 4 of `ℰ` are those above `(−1, 1)`. -/
@[montpellier "140-3, 602"]
theorem orderOf_eq_four_iff (x : F.Eps) :
    orderOf x = 4 ↔ F.eps₃ x = -1 ∧ F.eps₂ x = 1 := by
  have h : ∀ d : DihedralGroup 4, d ^ 4 = 1 ∧ (¬ d ^ 2 = 1 ↔ d₃ d = -1 ∧ d₂ d = 1) := by decide
  have h4 : x ^ 4 = 1 := by
    rw [← map_eq_one_iff _ F.epsEquiv.injective, map_pow, (h _).1]
  rw [eps₃_eq, eps₂_eq, ← (h _).2, ← map_pow, map_eq_one_iff _ F.epsEquiv.injective]
  constructor
  · intro ho h2
    have := orderOf_dvd_of_pow_eq_one h2
    rw [ho] at this
    revert this
    decide
  · intro h2
    exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4

/-- Corollaire 1 of page 602: `ℰ` has exactly two elements of order 4. -/
@[montpellier "140-3, 602"]
theorem ncard_orderOf_eq_four : {x : F.Eps | orderOf x = 4}.ncard = 2 := by
  have h : {x : F.Eps | orderOf x = 4} = F.epsEquiv.symm '' {.r 1, .r 3} := by
    ext x
    have h1 : ∀ d : DihedralGroup 4, d₃ d = -1 ∧ d₂ d = 1 ↔ d = .r 1 ∨ d = .r 3 := by decide
    rw [Set.mem_ofPred_eq, orderOf_eq_four_iff, eps₃_eq, eps₂_eq, h1]
    constructor
    · intro h
      exact ⟨_, h, F.epsEquiv.symm_apply_apply x⟩
    · rintro ⟨d, h, rfl⟩
      rwa [MulEquiv.apply_symm_apply]
  rw [h, Set.ncard_image_of_injective _ F.epsEquiv.symm.injective, Set.ncard_pair (by decide)]

/-- Corollaire 1 of page 602: the two elements of order 4 are inverse to each other. -/
@[montpellier "140-3, 602"]
theorem eq_or_eq_inv {x y : F.Eps} (hx : orderOf x = 4) (hy : orderOf y = 4) :
    y = x ∨ y = x⁻¹ := by
  have h : ∀ d e : DihedralGroup 4, d₃ d = -1 ∧ d₂ d = 1 → d₃ e = -1 ∧ d₂ e = 1 →
      e = d ∨ e = d⁻¹ := by decide
  rw [orderOf_eq_four_iff, eps₃_eq, eps₂_eq] at hx hy
  refine (h _ _ hx hy).imp (fun h => F.epsEquiv.injective h) fun h => F.epsEquiv.injective ?_
  rw [h, map_inv]

/-- Corollaire 1 of page 602, (92): the subgroup generated by an element of order 4 is
`ℰ'' = {x ∣ ε₂(x) = 1}`; it is therefore the only cyclic subgroup of order 4. -/
@[montpellier "140-3, 602"]
theorem zpowers_eq {x : F.Eps} (hx : orderOf x = 4) : Subgroup.zpowers x = F.eps₂.ker := by
  have h : ∀ d e : DihedralGroup 4, d₃ d = -1 ∧ d₂ d = 1 →
      (d₂ e = 1 ↔ ∃ k : Fin 4, d ^ (k : ℕ) = e) := by decide
  rw [orderOf_eq_four_iff] at hx
  have h2 := hx.2
  rw [eps₃_eq, eps₂_eq] at hx
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    exact h2
  · intro y hy
    rw [MonoidHom.mem_ker, eps₂_eq, h _ _ hx] at hy
    obtain ⟨k, hk⟩ := hy
    rw [← map_pow] at hk
    exact ⟨k, by simpa using F.epsEquiv.injective hk⟩

/-- Corollaire 1 of page 602: `ℰ'' = {x ∣ ε₂(x) = 1}` is the only cyclic subgroup of order 4. -/
@[montpellier "140-3, 602"]
theorem isCyclic_iff (K : Subgroup F.Eps) :
    IsCyclic K ∧ Nat.card K = 4 ↔ K = F.eps₂.ker := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨g, hg⟩ := h1.exists_generator
    have h3 : Subgroup.zpowers (g : F.Eps) = K := by
      apply le_antisymm
      · exact (Subgroup.zpowers_le).2 g.property
      · intro x hx
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨x, hx⟩)
        exact ⟨k, congrArg Subtype.val hk⟩
    rw [← h3, Nat.card_zpowers] at h2
    rw [← h3, F.zpowers_eq h2]
  · rintro rfl
    obtain ⟨x, h3, h2⟩ := F.signs_surjective (-1) 1
    have hx := (F.orderOf_eq_four_iff x).2 ⟨h3, h2⟩
    rw [← F.zpowers_eq hx, Nat.card_zpowers]
    exact ⟨inferInstance, hx⟩

/-- **Corollaire 2 of page 602**: the extension `ℰ` of `μ × μ` by `μ` is not split. -/
@[montpellier "140-3, 602"]
theorem not_split : ¬ ∃ s : ℤˣ × ℤˣ →* F.Eps, ∀ p, F.eps₃ (s p) = p.1 ∧ F.eps₂ (s p) = p.2 := by
  rintro ⟨s, hs⟩
  have h := hs (-1, 1)
  have h2 : s (-1, 1) ^ 2 = 1 := by
    rw [← map_pow, show ((-1, 1) : ℤˣ × ℤˣ) ^ 2 = 1 by decide, map_one]
  rw [sq_eq_one_iff, h.1, h.2] at h2
  revert h2
  decide

/-- **Corollaire of page 607**: `ℰ` is not commutative. -/
@[montpellier "140-3, 607"]
theorem not_commutative : ¬ ∀ x y : F.Eps, x * y = y * x := by
  intro h
  have h1 := h (F.epsEquiv.symm (.r 1)) (F.epsEquiv.symm (.sr 0))
  rw [← map_mul, ← map_mul, F.epsEquiv.symm.injective.eq_iff] at h1
  revert h1
  decide

/-- (110), (113) of page 608: an element `x` of `ℰ` outside `ℰ''` is of order 2 and acts on `ℰ''`
by `u ↦ u⁻¹`. On the page `x = τ_ℰ`, the class of `(τ, τ', τ)`. -/
@[montpellier "140-3, 608"]
theorem conj_eq_inv {x u : F.Eps} (hx : F.eps₂ x ≠ 1) (hu : F.eps₂ u = 1) :
    orderOf x = 2 ∧ x * u * x⁻¹ = u⁻¹ := by
  have h : ∀ d e : DihedralGroup 4, d₂ d ≠ 1 → d₂ e = 1 →
      (d ^ 2 = 1 ∧ d ≠ 1) ∧ d * e * d⁻¹ = e⁻¹ := by decide
  rw [eps₂_eq] at hx hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := h _ _ hx hu
  refine ⟨orderOf_eq_prime ?_ ?_, F.epsEquiv.injective ?_⟩
  · rwa [← map_pow, map_eq_one_iff _ F.epsEquiv.injective] at h1
  · rwa [Ne, map_eq_one_iff _ F.epsEquiv.injective] at h2
  · rw [map_mul, map_mul, map_inv, map_inv, h3]

/-- (115) of page 609: `ℰ_ab ≃ μ × μ`, that is, the subgroup `μ` is the commutator subgroup of
`ℰ`. -/
@[montpellier "140-3, 609"]
theorem commutator_eq : commutator F.Eps = Subgroup.zpowers F.mu := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    have h := F.ker_signs.1 (x * y * x⁻¹ * y⁻¹)
    have h1 (f : F.Eps →* ℤˣ) : f (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f x), mul_inv_cancel_right,
        mul_inv_cancel]
    rcases h.1 ⟨h1 _, h1 _⟩ with h2 | h2
    · rw [commutatorElement_def, h2]
      exact one_mem _
    · rw [commutatorElement_def, h2]
      exact Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le]
    have h : F.mu = F.epsEquiv.symm (.r 1) * F.epsEquiv.symm (.sr 0) *
        (F.epsEquiv.symm (.r 1))⁻¹ * (F.epsEquiv.symm (.sr 0))⁻¹ := by
      apply F.epsEquiv.injective
      rw [epsEquiv_mu, map_mul, map_mul, map_mul, map_inv, map_inv, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]
      decide
    rw [h, commutator_def, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-! ## The subgroups `S₀^{Π₀} Γ^{!'}` and `S₀^{Π₀} Γ^{!'''}` -/

/-- `S₀^{Π₀} Γ^{!'}`: the triples with `ε₃(u) = 1` and `u ≡ a` modulo `Π̂₀`; see
`mem_triples₁`. -/
@[montpellier "140-3, 599"]
noncomputable def triples₁ : Subgroup F.triples :=
  (Subgroup.zpowers (.sr 1 : DihedralGroup 4)).comap F.toDihedral

/-- `S₀^{Π₀} Γ^{!'''}`: the triples with `ε₂(u) = ε₃(u)` and `u ≡ ε₃[σ] a` modulo `Π̂₀`; see
`mem_triples₃`. -/
@[montpellier "140-3, 599"]
noncomputable def triples₃ : Subgroup F.triples :=
  (Subgroup.zpowers (.sr 0 : DihedralGroup 4)).comap F.toDihedral

lemma mem_zpowers_sr (i : ZMod 4) (d : DihedralGroup 4) :
    d ∈ Subgroup.zpowers (.sr i : DihedralGroup 4) ↔ d = 1 ∨ d = .sr i := by
  constructor
  · rintro ⟨k, rfl⟩
    have h : (.sr i : DihedralGroup 4) ^ (2 : ℤ) = 1 := by
      rw [zpow_ofNat, sq, DihedralGroup.sr_mul_self]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      change (.sr i : DihedralGroup 4) ^ (2 * m) = 1
      rw [zpow_mul, h, one_zpow]
    · right
      change (.sr i : DihedralGroup 4) ^ (2 * m + 1) = _
      rw [zpow_add_one, zpow_mul, h, one_zpow, one_mul]
  · rintro (rfl | rfl)
    exacts [one_mem _, Subgroup.mem_zpowers _]

lemma sgn_eq_one_iff (x : F.triples) : F.sgn x = 1 ↔ F.q (x : M × M × M).1 =
    signPow (F.ε₃ (x : M × M × M).1) (F.q F.σ) * F.q (x : M × M × M).2.1 := by
  constructor
  · intro h
    have h1 := F.rel_sgn x
    rw [h] at h1
    unfold Rel at h1
    rwa [signPow_one, one_mul] at h1
  · intro h
    refine F.sgn_eq ?_
    unfold Rel
    rwa [signPow_one, one_mul]

/-- (61) of page 590: the elements of `S₀^{Π₀} Γ^{!'}` are the triples with `ε₃(u) = 1` and
`u ≡ b ≡ a` modulo `Π̂₀` (`u ≡ b` holds in `S₀^Π Γ^!`). -/
@[montpellier "140-3, 590"]
theorem mem_triples₁ (x : F.triples) : x ∈ F.triples₁ ↔ F.ε₃ (x : M × M × M).1 = 1 ∧
    F.q (x : M × M × M).1 = F.q (x : M × M × M).2.1 := by
  have h : ∀ s t r : ℤˣ, code s t r = 1 ∨ code s t r = .sr 1 ↔ s = 1 ∧ r = 1 := by decide
  rw [triples₁, Subgroup.mem_comap, mem_zpowers_sr, toDihedral_apply, h, sgn_eq_one_iff]
  refine and_congr_right fun h3 => ?_
  rw [h3, signPow_one, one_mul]

/-- (76) of page 598: the elements of `S₀^{Π₀} Γ^{!'''}` are the triples with
`ε₂(u) ε₃(u) = 1` and `u ≡ b ≡ ε₃[σ] a` modulo `Π̂₀` (`u ≡ b` holds in `S₀^Π Γ^!`). -/
@[montpellier "140-3, 598"]
theorem mem_triples₃ (x : F.triples) : x ∈ F.triples₃ ↔
    F.ε₂ (x : M × M × M).1 * F.ε₃ (x : M × M × M).1 = 1 ∧ F.q (x : M × M × M).1 =
      signPow (F.ε₃ (x : M × M × M).1) (F.q F.σ) * F.q (x : M × M × M).2.1 := by
  have h : ∀ s t r : ℤˣ, code s t r = 1 ∨ code s t r = .sr 0 ↔ t * s = 1 ∧ r = 1 := by decide
  rw [triples₃, Subgroup.mem_comap, mem_zpowers_sr, toDihedral_apply, h, sgn_eq_one_iff]

lemma not_normal_comap (i : ZMod 4) :
    ¬ ((Subgroup.zpowers (.sr i : DihedralGroup 4)).comap F.toDihedral).Normal := by
  intro h
  have h1 := h.map F.toDihedral F.toDihedral_surjective
  rw [Subgroup.map_comap_eq_self_of_surjective F.toDihedral_surjective] at h1
  have h2 := h1.conj_mem _ (Subgroup.mem_zpowers _) (.r 1)
  rw [mem_zpowers_sr] at h2
  have h3 : ∀ i : ZMod 4, ¬ (.r 1 * .sr i * (.r 1)⁻¹ = (1 : DihedralGroup 4) ∨
      .r 1 * .sr i * (.r 1)⁻¹ = (.sr i : DihedralGroup 4)) := by decide
  exact h3 i h2

/-- **Page 599, a)**: `S₀^{Π₀} Γ^{!'}` and `S₀^{Π₀} Γ^{!'''}` are not invariant in
`S₀^Π Γ^!`. -/
@[montpellier "140-3, 599"]
theorem not_normal : ¬ F.triples₁.Normal ∧ ¬ F.triples₃.Normal :=
  ⟨F.not_normal_comap 1, F.not_normal_comap 0⟩

/-- Page 599: `S₀^{Π₀} Γ^{!'}` and `S₀^{Π₀} Γ^{!'''}` are of index 4 in `S₀^Π Γ^!`, and
`S₀^{Π₀} Γ^{!0}` is of index 8. -/
@[montpellier "140-3, 599"]
theorem index_triples : F.triples₁.index = 4 ∧ F.triples₃.index = 4 ∧ F.triples₀.index = 8 := by
  have h (i : ZMod 4) :
      ((Subgroup.zpowers (.sr i : DihedralGroup 4)).comap F.toDihedral).index = 4 := by
    rw [Subgroup.index_comap_of_surjective _ F.toDihedral_surjective]
    have h1 := (Subgroup.zpowers (.sr i : DihedralGroup 4)).card_mul_index
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, DihedralGroup.nat_card] at h1
    omega
  exact ⟨h 1, h 0, F.card_eps⟩

end LacetFrame

end Grothendieck.Folder140_3
