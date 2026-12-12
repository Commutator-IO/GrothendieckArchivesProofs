/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Planat, arXiv:2612.15142: the abelianisations of Section 6 (Proposition 9)

M. Planat, *Picard groups of marked and unordered configurations on the projective line in
arbitrary characteristic, after a table of Grothendieck*, arXiv:2612.15142v1 (9 December 2026).

Section 6 identifies, over `ℂ`, `Pic(X_n)` and `Pic(Y_n)` with the character groups of the
mapping class groups `Γ•_n = B_{n−1}/⟨Δ²⟩` (one puncture distinguished) and `Γ_n` (the
sphere braid group on `n` strands modulo its full twist), whose abelianisations are
`ℤ/((n − 1)(n − 2))` and `ℤ/((n − 1) gcd(2, n))`. This file takes the presentations as
definitions (`PresentedGroup` on the Artin generators) and computes the abelianisations: every
standard generator goes to `1`, the full twist of `B_k` to `k(k − 1)`, the sphere relation
`σ₁ ⋯ σ_{n−1} σ_{n−1} ⋯ σ₁` to `2(n − 1)`.

## Main results

* `braidRels`, `fullTwist`, `sphereRel`, `MarkedMCG`, `SphereMCG`: the presentations of § 6;
  `MarkedMCG j` is `B_{j+1}/⟨Δ²⟩` (`n = j + 2` points), `SphereMCG j` is the sphere braid group on
  `j + 1` strands modulo its full twist (`n = j + 1` points).
* `lift_const_fullTwist`, `lift_const_sphereRel`: the exponents `j(j + 1)` and `2j`.
* `ab_marked` (§ 6): `(Γ•_n)^{ab} ≃ ℤ/((n − 1)(n − 2))`, `n = j + 2 ≥ 3`.
* `ab_sphere` (§ 6): `Γ_n^{ab} ≃ ℤ/((n − 1) gcd(2, n))`, `n = j + 1 ≥ 2`, through
  `gcd(2(n − 1), n(n − 1)) = (n − 1) gcd(2, n)` (`gcd_sphere`).

## Not formalised

That these presented groups are the mapping class groups (the paper cites Farb–Margalit), the
orbifold fundamental groups of `X_n`, `Y_n` over `ℂ`, the Kummer sequence and Riemann existence
of Proposition 9, `Γ•₄ ≃ PSL₂(ℤ) ≃ C₂ ∗ C₃`, and the `GT̂` action of § 6.1.
-/

@[expose] public section

namespace Grothendieck.Planat2612

open FreeGroup (of lift)

/-! ## The presentations -/

/-- The braid relations on the generators `σ_i`, `i : Fin j` (the braid group on `j + 1`
strands): `σ_i σ_{i+1} σ_i = σ_{i+1} σ_i σ_{i+1}` and `σ_i σ_k = σ_k σ_i` for `k ≥ i + 2`. -/
def braidRels (j : ℕ) : Set (FreeGroup (Fin j)) :=
  {r | ∃ i k : Fin j, (i : ℕ) + 1 = k ∧ r = of i * of k * of i * (of k * of i * of k)⁻¹} ∪
  {r | ∃ i k : Fin j, (i : ℕ) + 2 ≤ k ∧ r = of i * of k * (of k * of i)⁻¹}

/-- `σ₁ σ₂ ⋯ σ_j`. -/
def sigmaProd (j : ℕ) : FreeGroup (Fin j) := (List.ofFn fun i => of i).prod

/-- `σ_j ⋯ σ₂ σ₁`. -/
def sigmaProdRev (j : ℕ) : FreeGroup (Fin j) := (List.ofFn fun i => of (Fin.rev i)).prod

/-- The full twist `Δ² = (σ₁ ⋯ σ_j)^{j+1}` of the braid group on `j + 1` strands. -/
def fullTwist (j : ℕ) : FreeGroup (Fin j) := sigmaProd j ^ (j + 1)

/-- The sphere relation `σ₁ ⋯ σ_j σ_j ⋯ σ₁`. -/
def sphereRel (j : ℕ) : FreeGroup (Fin j) := sigmaProd j * sigmaProdRev j

/-- `Γ•_n = B_{n−1}/⟨Δ²⟩` with `n = j + 2`. -/
abbrev MarkedMCG (j : ℕ) := PresentedGroup (braidRels j ∪ {fullTwist j})

/-- `Γ_n`, the sphere braid group on `n = j + 1` strands modulo its full twist. -/
abbrev SphereMCG (j : ℕ) := PresentedGroup (braidRels j ∪ {sphereRel j, fullTwist j})

/-! ## Words sent to a constant -/

section Const

variable {A : Type*} [CommGroup A] (x : A)

lemma lift_const_sigmaProd (j : ℕ) : lift (fun _ : Fin j => x) (sigmaProd j) = x ^ j := by
  simp [sigmaProd, map_list_prod, List.prod_ofFn]

lemma lift_const_sigmaProdRev (j : ℕ) : lift (fun _ : Fin j => x) (sigmaProdRev j) = x ^ j := by
  simp [sigmaProdRev, map_list_prod, List.prod_ofFn]

/-- The full twist has exponent `j(j + 1)`, that is `k(k − 1)` on `k = j + 1` strands. -/
theorem lift_const_fullTwist (j : ℕ) :
    lift (fun _ : Fin j => x) (fullTwist j) = x ^ (j * (j + 1)) := by
  rw [fullTwist, map_pow, lift_const_sigmaProd, ← pow_mul]

/-- The sphere relation has exponent `2j`, that is `2(n − 1)` on `n = j + 1` strands. -/
theorem lift_const_sphereRel (j : ℕ) : lift (fun _ : Fin j => x) (sphereRel j) = x ^ (2 * j) := by
  rw [sphereRel, map_mul, lift_const_sigmaProd, lift_const_sigmaProdRev, ← pow_add, two_mul]

lemma lift_const_braidRels {j : ℕ} {r : FreeGroup (Fin j)} (hr : r ∈ braidRels j) :
    lift (fun _ : Fin j => x) r = 1 := by
  rcases hr with ⟨i, k, -, rfl⟩ | ⟨i, k, -, rfl⟩ <;> simp

end Const

/-! ## In a commutative group all generators are equal -/

lemma eq_of_braid {A : Type*} [CommGroup A] {a b : A} (h : a * b * a = b * a * b) : a = b := by
  have : a * (a * b) = b * (a * b) := by rw [← mul_assoc, ← mul_assoc]; simpa [mul_comm] using h
  exact mul_right_cancel this

/-- Any morphism to a commutative group takes the same value on all the generators. -/
theorem gen_eq {j : ℕ} {S : Set (FreeGroup (Fin j))} {A : Type*} [CommGroup A]
    (φ : PresentedGroup (braidRels j ∪ S) →* A) (hj : 0 < j) (i : Fin j) :
    φ (PresentedGroup.of i) = φ (PresentedGroup.of ⟨0, hj⟩) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    have hr : of (⟨k, by omega⟩ : Fin j) * of ⟨k + 1, hi⟩ * of ⟨k, by omega⟩ *
        (of ⟨k + 1, hi⟩ * of ⟨k, by omega⟩ * of ⟨k + 1, hi⟩)⁻¹ ∈ braidRels j ∪ S :=
      .inl (.inl ⟨_, _, rfl, rfl⟩)
    have h := congrArg φ (PresentedGroup.one_of_mem hr)
    simp only [map_mul, map_inv, map_one] at h
    exact (eq_of_braid (mul_inv_eq_one.1 h)).symm

/-! ## The abelianisation of a presented group with all generators conjugate -/

section Ab

variable {α : Type*} {rels : Set (FreeGroup α)}

/-- On a presented group, a morphism to a commutative group that is `y` on every generator is
`lift (const y)` on words. -/
lemma comp_mk_eq {A : Type*} [CommGroup A] (φ : PresentedGroup rels →* A) (y : A)
    (h : ∀ a, φ (PresentedGroup.of a) = y) (w : FreeGroup α) :
    φ (PresentedGroup.mk rels w) = lift (fun _ => y) w := by
  have : φ.comp (PresentedGroup.mk rels) = lift (fun _ => y) :=
    FreeGroup.ext_hom _ _ fun a => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; exact h a
  exact DFunLike.congr_fun this w

/-- If every relation has exponent sum `≡ 0 mod r`, all generators have the same image in
the abelianisation, and the `r`-th power of that image is `1`, the abelianisation is `ℤ/r`. -/
noncomputable def abEquiv (a₀ : α) (r : ℕ)
    (hrel : ∀ w ∈ rels, lift (fun _ => Multiplicative.ofAdd (1 : ZMod r)) w = 1)
    (heq : ∀ a, Group.Abelianization.of (PresentedGroup.of a : PresentedGroup rels) =
      Group.Abelianization.of (PresentedGroup.of a₀))
    (hpow : Group.Abelianization.of (PresentedGroup.of a₀ : PresentedGroup rels) ^ r = 1) :
    Group.Abelianization (PresentedGroup rels) ≃* Multiplicative (ZMod r) := by
  let y := Group.Abelianization.of (PresentedGroup.of a₀ : PresentedGroup rels)
  let φ : Group.Abelianization (PresentedGroup rels) →* Multiplicative (ZMod r) :=
    Group.Abelianization.lift (PresentedGroup.toGroup hrel)
  let ψ0 : ZMod r →+ Additive (Group.Abelianization (PresentedGroup rels)) :=
    ZMod.lift r ⟨zmultiplesHom _ (Additive.ofMul y), by
      change ((r : ℕ) : ℤ) • Additive.ofMul y = 0
      rw [natCast_zsmul, ← ofMul_pow, hpow, ofMul_one]⟩
  let ψ : Multiplicative (ZMod r) →* Group.Abelianization (PresentedGroup rels) :=
    AddMonoidHom.toMultiplicativeLeft ψ0
  have hφ : ∀ a, φ (Group.Abelianization.of (PresentedGroup.of a)) = Multiplicative.ofAdd 1 :=
    fun a => by simp [φ]
  have hψ : ∀ k : ℤ, ψ (Multiplicative.ofAdd (k : ZMod r)) = y ^ k := fun k => by
    simp [ψ, ψ0, ZMod.lift_coe]
  refine MonoidHom.toMulEquiv φ ψ ?_ ?_
  · refine Group.Abelianization.hom_ext _ _ (PresentedGroup.ext fun a => ?_)
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [hφ, heq a, ← Int.cast_one, hψ, zpow_one]
  · refine MonoidHom.ext fun z => ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    obtain rfl : z = Multiplicative.ofAdd (k : ZMod r) := by rw [hk]; rfl
    rw [MonoidHom.comp_apply, hψ, map_zpow, hφ, MonoidHom.id_apply, ← ofAdd_zsmul, zsmul_one]

end Ab

/-! ## The two mapping class groups (§ 6) -/

/-- `gcd(2(n − 1), n(n − 1)) = (n − 1) gcd(2, n)`, with `n = j + 1`. -/
theorem gcd_sphere (j : ℕ) : Nat.gcd (2 * j) (j * (j + 1)) = j * Nat.gcd 2 (j + 1) := by
  rw [mul_comm 2 j, Nat.gcd_mul_left]

/-- § 6: the abelianisation of `Γ•_n = B_{n−1}/⟨Δ²⟩` is `ℤ/((n − 1)(n − 2))`, `n = j + 2 ≥ 3`:
every standard generator goes to `1`, the full twist to `(n − 1)(n − 2)`. -/
noncomputable def ab_marked (j : ℕ) (hj : 0 < j) :
    Group.Abelianization (MarkedMCG j) ≃* Multiplicative (ZMod ((j + 1) * j)) :=
  abEquiv ⟨0, hj⟩ _
    (by
      rintro w (hw | rfl)
      · exact lift_const_braidRels _ hw
      · rw [lift_const_fullTwist, ← ofAdd_nsmul, nsmul_one, mul_comm, ZMod.natCast_self,
          ofAdd_zero])
    (gen_eq (Group.Abelianization.of) hj)
    (by
      have h := congrArg Group.Abelianization.of
        (PresentedGroup.one_of_mem (rels := braidRels j ∪ {fullTwist j}) (.inr rfl))
      rw [map_one, comp_mk_eq Group.Abelianization.of _ (gen_eq _ hj), lift_const_fullTwist,
        mul_comm] at h
      exact h)

/-- § 6: the abelianisation of `Γ_n` is `ℤ/((n − 1) gcd(2, n))`, `n = j + 1 ≥ 2`: the sphere
relation has exponent `2(n − 1)`, the full twist `n(n − 1)`. -/
noncomputable def ab_sphere (j : ℕ) (hj : 0 < j) :
    Group.Abelianization (SphereMCG j) ≃* Multiplicative (ZMod (j * Nat.gcd 2 (j + 1))) :=
  abEquiv ⟨0, hj⟩ _
    (by
      have hz : ∀ e : ℕ, j * Nat.gcd 2 (j + 1) ∣ e →
          Multiplicative.ofAdd ((e : ℕ) : ZMod (j * Nat.gcd 2 (j + 1))) = 1 := fun e he => by
        rw [(ZMod.natCast_eq_zero_iff _ _).2 he, ofAdd_zero]
      rintro w (hw | hw | rfl)
      · exact lift_const_braidRels _ hw
      · rw [hw, lift_const_sphereRel, ← ofAdd_nsmul, nsmul_one]
        exact hz _ (gcd_sphere j ▸ Nat.gcd_dvd_left _ _)
      · rw [lift_const_fullTwist, ← ofAdd_nsmul, nsmul_one]
        exact hz _ (gcd_sphere j ▸ Nat.gcd_dvd_right _ _))
    (gen_eq (Group.Abelianization.of) hj)
    (by
      have key : ∀ w ∈ ({sphereRel j, fullTwist j} : Set (FreeGroup (Fin j))),
          lift (fun _ => Group.Abelianization.of
            (PresentedGroup.of (⟨0, hj⟩ : Fin j) : SphereMCG j)) w = 1 := fun w hw => by
        have h := congrArg Group.Abelianization.of
          (PresentedGroup.one_of_mem (rels := braidRels j ∪ {sphereRel j, fullTwist j})
            (.inr hw))
        rwa [map_one, comp_mk_eq Group.Abelianization.of _ (gen_eq _ hj)] at h
      rw [← gcd_sphere, pow_gcd_eq_one]
      refine ⟨?_, ?_⟩
      · rw [← lift_const_sphereRel]; exact key _ (.inl rfl)
      · rw [← lift_const_fullTwist]; exact key _ (.inr rfl))

end Grothendieck.Planat2612
