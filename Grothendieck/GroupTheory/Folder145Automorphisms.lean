/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 145, pages 4 to 6, 12 to 14 and 36: automorphisms of the free group `π_{0,3}`

`π_{0,3}` is presented by `l₀, l₁, l_∞` with `l₀ l₁ l_∞ = 1` (page 4); it is free on `l₀, l₁`. The
pages introduce the automorphism `ρ` of the circular permutation, the « transpositions »
`σ₀, σ₁, σ_∞`, the « complex conjugation » `τ`, and square roots `ε₀, ε₁, ε_∞` of
`int(l₀), int(l₁), int(l_∞)`.

Everything is for the discrete free group. The pages also have its profinite completion in view.

The `εᵢ` are those of the display that ends page 12, `ε_∞ = int(l₀) σ_∞ int(l_∞)`. The map with
`ε_∞(l₀) = l₀ l₁ l₀⁻¹` written at the top of the same page is the inverse (`eInf_inv_apply`).

On page 14, `ε₀ ε₁ ε_∞ = 1` is boxed, then struck with the lines that follow from it, and replaced
by « sans doute » another value. The value is `σ₁`, clear on the facsimile, and the equality holds
(`e0_mul_e1_mul_eInf`).

## Main results

* `rho_pow_three`, `s0_mul_s1`: pages 4 and 5;
* `t_conj_rho`, `t_conj_s0`: page 6, `τ` commutes with `ρ` and the `σᵢ` up to inner automorphisms;
* `e0_sq`, `s0_eq`, `rho_eq`, `e0_mul_e1_mul_eInf`: pages 12 to 14;
* `rho_eq_notMem_normalClosure`: the equality of the first two expressions of `ρ` on page 13 is not
  a consequence of the four relations of the brace (ours);
* `lift_sq`, `lift_sq_ne_one`: page 36, no lift of the class of `σ₀` that normalises
  `L₀ = ⟨l₀⟩` has square `1`.
-/

@[expose] public section

namespace Grothendieck.Folder145

/-- P. 4: the group `π_{0,3}`, free on `l₀` and `l₁`. -/
@[montpellier "145, 4"]
abbrev Pi03 : Type := FreeGroup (Fin 2)

/-- The generator `l₀`. -/
def l0 : Pi03 := .of 0

/-- The generator `l₁`. -/
def l1 : Pi03 := .of 1

/-- P. 4: the generator `l_∞`, defined by `l₀ l₁ l_∞ = 1`. -/
@[montpellier "145, 4"]
def lInf : Pi03 := (l0 * l1)⁻¹

/-- The relation of page 4. -/
theorem l0_mul_l1_mul_lInf : l0 * l1 * lInf = 1 := mul_inv_cancel _

/-- The endomorphism with given values at `l₀` and `l₁`. -/
def endo (a b : Pi03) : Pi03 →* Pi03 := FreeGroup.lift ![a, b]

@[simp] theorem endo_l0 (a b : Pi03) : endo a b l0 = a := by simp [endo, l0]

@[simp] theorem endo_l1 (a b : Pi03) : endo a b l1 = b := by simp [endo, l1]

@[simp] theorem endo_lInf (a b : Pi03) : endo a b lInf = (a * b)⁻¹ := by simp [lInf]

/-- Two homomorphisms from `π_{0,3}` with the same values at `l₀` and `l₁` are equal. -/
theorem hom_ext {G : Type*} [Group G] {f g : Pi03 →* G} (h0 : f l0 = g l0) (h1 : f l1 = g l1) :
    f = g :=
  FreeGroup.ext_hom f g (Fin.forall_fin_two.2 ⟨h0, h1⟩)

/-- Two automorphisms of `π_{0,3}` with the same values at `l₀` and `l₁` are equal. -/
theorem aut_ext {u v : MulAut Pi03} (h0 : u l0 = v l0) (h1 : u l1 = v l1) : u = v :=
  MulEquiv.toMonoidHom_injective (hom_ext h0 h1)

/-- The automorphism with given values and with an inverse of given values. -/
def aut (a b c d : Pi03) (h0 : endo c d a = l0) (h1 : endo c d b = l1) (h2 : endo a b c = l0)
    (h3 : endo a b d = l1) : MulAut Pi03 :=
  MonoidHom.toMulEquiv (endo a b) (endo c d) (hom_ext (by simpa using h0) (by simpa using h1))
    (hom_ext (by simpa using h2) (by simpa using h3))

/-- P. 4: the automorphism `ρ`, `l₀ ↦ l₁ ↦ l_∞ ↦ l₀`. -/
@[montpellier "145, 4"]
def rho : MulAut Pi03 := aut l1 lInf lInf l0 (by decide) (by decide) (by decide) (by decide)

/-- P. 4: the automorphism `σ_∞`, which exchanges `l₀` and `l₁`. -/
@[montpellier "145, 4"]
def sInf : MulAut Pi03 := aut l1 l0 l1 l0 (by decide) (by decide) (by decide) (by decide)

/-- P. 4: the automorphism `σ₀`, which exchanges `l₁` and `l_∞`. -/
@[montpellier "145, 4"]
def s0 : MulAut Pi03 := aut (lInf * l1)⁻¹ lInf (lInf * l1)⁻¹ lInf
  (by decide) (by decide) (by decide) (by decide)

/-- P. 4: the automorphism `σ₁`, which exchanges `l_∞` and `l₀`. -/
@[montpellier "145, 4"]
def s1 : MulAut Pi03 := aut lInf (l0 * lInf)⁻¹ lInf (l0 * lInf)⁻¹
  (by decide) (by decide) (by decide) (by decide)

/-- P. 6: the automorphism `τ`, `l₀ ↦ l₀⁻¹`, `l₁ ↦ l₁⁻¹`. -/
@[montpellier "145, 6"]
def t : MulAut Pi03 := aut l0⁻¹ l1⁻¹ l0⁻¹ l1⁻¹ (by decide) (by decide) (by decide) (by decide)

/-- The inner automorphism `int(g)`. -/
abbrev inn (g : Pi03) : MulAut Pi03 := MulAut.conj g

/-- P. 4: `ρ³ = 1`, and the values of `ρ`. -/
@[montpellier "145, 4"]
theorem rho_pow_three : rho ^ 3 = 1 ∧ rho l0 = l1 ∧ rho l1 = lInf ∧ rho lInf = l0 :=
  ⟨aut_ext (by decide) (by decide), by decide, by decide, by decide⟩

/-- P. 4: the `σᵢ` are involutions and exchange two of the `lⱼ`; the value of `σ_∞` at `l_∞` is
`int(l₀⁻¹)(l_∞)`. -/
@[montpellier "145, 4"]
theorem s_values : s0 ^ 2 = 1 ∧ s1 ^ 2 = 1 ∧ sInf ^ 2 = 1 ∧ s0 l1 = lInf ∧ s0 lInf = l1 ∧
    s1 lInf = l0 ∧ s1 l0 = lInf ∧ sInf l0 = l1 ∧ sInf l1 = l0 ∧ sInf lInf = inn l0⁻¹ lInf :=
  ⟨aut_ext (by decide) (by decide), aut_ext (by decide) (by decide),
    aut_ext (by decide) (by decide), by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- P. 4: `ρ σᵢ ρ⁻¹ = σ_{ρ(i)}`. -/
@[montpellier "145, 4"]
theorem rho_conj_s : rho * s0 * rho⁻¹ = s1 ∧ rho * s1 * rho⁻¹ = sInf ∧ rho * sInf * rho⁻¹ = s0 :=
  ⟨aut_ext (by decide) (by decide), aut_ext (by decide) (by decide),
    aut_ext (by decide) (by decide)⟩

/-- P. 5: `σ₀σ₁ = int(l₁⁻¹) ρ`, `σ₁σ_∞ = int(l_∞⁻¹) ρ`, `σ_∞σ₀ = int(l₀⁻¹) ρ`. -/
@[montpellier "145, 5"]
theorem s0_mul_s1 : s0 * s1 = inn l1⁻¹ * rho ∧ s1 * sInf = inn lInf⁻¹ * rho ∧
    sInf * s0 = inn l0⁻¹ * rho :=
  ⟨aut_ext (by decide) (by decide), aut_ext (by decide) (by decide),
    aut_ext (by decide) (by decide)⟩

/-- P. 6: `τ² = 1` and `τ(l_∞) = l₁ l₀ = int(l₁)(l_∞⁻¹)`. -/
@[montpellier "145, 6"]
theorem t_sq : t ^ 2 = 1 ∧ t lInf = l1 * l0 ∧ t lInf = inn l1 lInf⁻¹ :=
  ⟨aut_ext (by decide) (by decide), by decide, by decide⟩

/-- P. 6: `τ` commutes with `ρ` up to an inner automorphism, which we make explicit. -/
@[montpellier "145, 6"]
theorem t_conj_rho : t * rho * t⁻¹ = inn l1 * rho := aut_ext (by decide) (by decide)

/-- P. 6: `τ` commutes with the `σᵢ` up to inner automorphisms, which we make explicit. -/
@[montpellier "145, 6"]
theorem t_conj_s0 : t * s0 * t⁻¹ = inn (l1 * l0 * l1) * s0 ∧
    t * s1 * t⁻¹ = inn (l0 * l1 * l0)⁻¹ * s1 ∧ t * sInf * t⁻¹ = sInf :=
  ⟨aut_ext (by decide) (by decide), aut_ext (by decide) (by decide),
    aut_ext (by decide) (by decide)⟩

/-- P. 12: `ε₀ = int(l₁) σ₀ int(l₀)`. -/
@[montpellier "145, 12"]
def e0 : MulAut Pi03 := inn l1 * s0 * inn l0

/-- P. 12: `ε₁ = int(l_∞) σ₁ int(l₁)`. -/
@[montpellier "145, 12"]
def e1 : MulAut Pi03 := inn lInf * s1 * inn l1

/-- P. 12: `ε_∞ = int(l₀) σ_∞ int(l_∞)`. -/
@[montpellier "145, 12"]
def eInf : MulAut Pi03 := inn l0 * sInf * inn lInf

/-- P. 12: the map of the first display of the page, `int(l₀) σ_∞`, is the inverse of `ε_∞`. -/
@[montpellier "145, 12"]
theorem eInf_inv_apply : eInf⁻¹ = inn l0 * sInf ∧ eInf⁻¹ l0 = l0 * l1 * l0⁻¹ ∧
    eInf⁻¹ l1 = l0 ∧ eInf⁻¹ lInf = lInf :=
  ⟨aut_ext (by decide) (by decide), by decide, by decide, by decide⟩

/-- P. 13: `εᵢ² = int(lᵢ)`. -/
@[montpellier "145, 13"]
theorem e0_sq : e0 ^ 2 = inn l0 ∧ e1 ^ 2 = inn l1 ∧ eInf ^ 2 = inn lInf :=
  ⟨aut_ext (by decide) (by decide), aut_ext (by decide) (by decide),
    aut_ext (by decide) (by decide)⟩

/-- P. 13: `σ₀ = ε₀ε₁²`, `σ₁ = ε₁ε_∞²`, `σ_∞ = ε_∞ε₀²`. -/
@[montpellier "145, 13"]
theorem s0_eq : s0 = e0 * e1 ^ 2 ∧ s1 = e1 * eInf ^ 2 ∧ sInf = eInf * e0 ^ 2 :=
  ⟨aut_ext (by decide) (by decide), aut_ext (by decide) (by decide),
    aut_ext (by decide) (by decide)⟩

/-- P. 13: `ε₀² ε₁² ε_∞² = 1` and `(ε₀ε₁²)² = (ε₁ε_∞²)² = (ε_∞ε₀²)² = 1`. -/
@[montpellier "145, 13"]
theorem e_relations : e0 ^ 2 * e1 ^ 2 * eInf ^ 2 = 1 ∧ (e0 * e1 ^ 2) ^ 2 = 1 ∧
    (e1 * eInf ^ 2) ^ 2 = 1 ∧ (eInf * e0 ^ 2) ^ 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := s0_eq
  rw [← h0, ← h1, ← h2]
  refine ⟨?_, s_values.1, s_values.2.1, s_values.2.2.1⟩
  rw [e0_sq.1, e0_sq.2.1, e0_sq.2.2, ← map_mul, ← map_mul, l0_mul_l1_mul_lInf, map_one]

/-- P. 13: the three expressions of `ρ` by the `εᵢ`. The margin says that these relations do not
seem to be consequences of the others; see `rho_eq_notMem_normalClosure`. -/
@[montpellier "145, 13"]
theorem rho_eq : rho = e1 ^ 2 * e0 * e1 * (e0 ^ 2)⁻¹ ∧ rho = eInf ^ 2 * e1 * eInf * (e1 ^ 2)⁻¹ ∧
    rho = e0 ^ 2 * eInf * e0 * (eInf ^ 2)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := e0_sq
  rw [h0, h1, h2]
  exact ⟨eq_mul_inv_of_mul_eq (aut_ext (by decide) (by decide)),
    eq_mul_inv_of_mul_eq (aut_ext (by decide) (by decide)),
    eq_mul_inv_of_mul_eq (aut_ext (by decide) (by decide))⟩

/-- The left-hand sides of the four relations of the brace of page 13, `ε₀²ε₁²ε_∞² = 1`,
`(ε₀ε₁²)² = 1`, `(ε₁ε_∞²)² = 1`, `(ε_∞ε₀²)² = 1`, in the free group on three letters `ε₀`, `ε₁`,
`ε_∞`. -/
@[montpellier "145, 13"]
def braceRels : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 2 * .of 1 ^ 2 * .of 2 ^ 2, (.of 0 * .of 1 ^ 2) ^ 2, (.of 1 * .of 2 ^ 2) ^ 2,
    (.of 2 * .of 0 ^ 2) ^ 2}

/-- The margin of page 13 says that the relations between the expressions of `ρ` do not seem to be
consequences of the others. This is so for the equality of the first two: it is not a consequence of
the four relations of the brace. In the abelianised group the exponents of these four are even,
while the equality is `4ε₁ − ε₀ − 3ε_∞ = 0`. The statement and the proof are ours. -/
theorem rho_eq_notMem_normalClosure :
    (.of 1 ^ 2 * .of 0 * .of 1 * (.of 0 ^ 2)⁻¹ : FreeGroup (Fin 3)) *
      (.of 2 ^ 2 * .of 1 * .of 2 * (.of 1 ^ 2)⁻¹)⁻¹ ∉ Subgroup.normalClosure braceRels := by
  -- the exponent of `ε₀` modulo 2
  let f : FreeGroup (Fin 3) →* Multiplicative (ZMod 2) := FreeGroup.lift ![.ofAdd 1, 1, 1]
  have h0 : f (.of 0) = .ofAdd 1 := by simp [f]
  have h1 : f (.of 1) = 1 := by simp [f]
  have h2 : f (.of 2) = 1 := by simp [f]
  intro h
  have h3 : Subgroup.normalClosure braceRels ≤ f.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_pow, h0, h1, h2] <;> decide
  have h4 := h3 h
  simp only [MonoidHom.mem_ker, map_mul, map_pow, map_inv, h0, h1, h2] at h4
  exact absurd h4 (by decide)

/-- P. 14: `ε₀ε₁ε_∞ = σ₁`, whence `(ε₀ε₁ε_∞)² = 1` (page 13), and the three relations
`ε₀ = ε₁ε_∞ε₁⁻¹`, `ε₁ = ε_∞ε₀ε_∞⁻¹`, `ε_∞ = ε₀ε₁ε₀⁻¹` that end the computation. -/
@[montpellier "145, 14"]
theorem e0_mul_e1_mul_eInf : e0 * e1 * eInf = s1 ∧ (e0 * e1 * eInf) ^ 2 = 1 ∧
    e0 = e1 * eInf * e1⁻¹ ∧ e1 = eInf * e0 * eInf⁻¹ ∧ eInf = e0 * e1 * e0⁻¹ := by
  have h : e0 * e1 * eInf = s1 := aut_ext (by decide) (by decide)
  have h1 : e0 * e1 = e1 * eInf := aut_ext (by decide) (by decide)
  have h2 : e1 * eInf = eInf * e0 := aut_ext (by decide) (by decide)
  exact ⟨h, by rw [h]; exact s_values.2.1, eq_mul_inv_of_mul_eq h1, eq_mul_inv_of_mul_eq h2,
    eq_mul_inv_of_mul_eq (h1.trans h2).symm⟩

/-! ### Page 36 -/

/-- The exponent sum of `l₀`. -/
def deg : Pi03 →* Multiplicative ℤ := FreeGroup.lift ![.ofAdd 1, 1]

theorem deg_l0_zpow (n : ℤ) : deg (l0 ^ n) = .ofAdd n := by
  rw [map_zpow, show deg l0 = .ofAdd 1 by simp [deg, l0], ← ofAdd_zsmul, smul_eq_mul, mul_one]

theorem deg_l1_zpow (n : ℤ) : deg (l1 ^ n) = 1 := by
  rw [map_zpow, show deg l1 = 1 by simp [deg, l1], one_zpow]

/-- `int(l₀ⁿ) = 1` only for `n = 0`. -/
theorem inn_l0_zpow_eq_one {n : ℤ} (h : inn (l0 ^ n) = 1) : n = 0 := by
  have h1 : l0 ^ n * l1 * (l0 ^ n)⁻¹ = l1 := DFunLike.congr_fun h l1
  have h2 : l0 ^ n ∈ Subgroup.centralizer {l1} :=
    Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 h1)
  rw [show l1 = FreeGroup.of 1 from rfl, FreeGroup.centralizer_of] at h2
  obtain ⟨m, hm⟩ := h2
  have hm : l1 ^ m = l0 ^ n := hm
  have h3 := congrArg deg hm
  rw [deg_l0_zpow, deg_l1_zpow] at h3
  exact (Multiplicative.ofAdd.injective h3).symm

/-- P. 36, where the convention is `l_∞ l₁ l₀ = 1`: let `u` be a lift of the outer class of `σ₀`.
If `u` normalises `L₀ = ⟨l₀⟩`, then `u` fixes `l₀` (« ou ce qui revient au même »), and
`u² = int(l₀ⁿ)` with `n` odd. -/
@[montpellier "145, 36"]
theorem lift_sq {g : Pi03} (h : (inn g * s0) l0 ∈ Subgroup.zpowers l0) :
    (inn g * s0) l0 = l0 ∧ ∃ k : ℤ, (inn g * s0) ^ 2 = inn (l0 ^ (2 * k + 1)) := by
  -- write `u = int(a) ε₀`
  obtain ⟨a, ha⟩ : ∃ a, inn g * s0 = inn a * e0 := by
    refine ⟨g * (l1 * s0 l0)⁻¹, ?_⟩
    have h1 : e0 = inn (l1 * s0 l0) * s0 := aut_ext (by decide) (by decide)
    rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  have he : e0 l0 = l0 := by decide
  rw [ha] at h ⊢
  have h2 : (inn a * e0) l0 = a * l0 * a⁻¹ := by
    rw [MulAut.mul_apply, he, MulAut.conj_apply]
  rw [h2] at h ⊢
  obtain ⟨m, hm⟩ := h
  have hm : l0 ^ m = a * l0 * a⁻¹ := hm
  have h3 : m = 1 := by
    have h4 := congrArg deg hm
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← zpow_one l0, deg_l0_zpow, zpow_one,
      deg_l0_zpow] at h4
    exact Multiplicative.ofAdd.injective h4
  rw [h3, zpow_one] at hm
  refine ⟨hm.symm, ?_⟩
  have h5 : a ∈ Subgroup.centralizer {l0} :=
    Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 hm.symm)
  rw [show l0 = FreeGroup.of 0 from rfl, FreeGroup.centralizer_of] at h5
  obtain ⟨k, hk⟩ := h5
  have hk : l0 ^ k = a := hk
  refine ⟨k, ?_⟩
  have h6 : e0 * inn a = inn a * e0 := by
    refine MulEquiv.ext fun x => ?_
    change e0 (a * x * a⁻¹) = a * e0 x * a⁻¹
    have h7 : e0 a = a := by rw [← hk, map_zpow, he]
    rw [map_mul, map_mul, map_inv, h7]
  have h8 : (inn a * e0) ^ 2 = inn a * inn a * e0 ^ 2 := by
    rw [sq, sq, mul_assoc, ← mul_assoc e0, h6]
    simp only [mul_assoc]
  rw [h8, e0_sq.1, ← map_mul, ← map_mul, ← hk]
  congr 1
  rw [← zpow_add, ← zpow_add_one]
  congr 1
  ring

/-- P. 36: no lift of the outer class of `σ₀` that normalises `L₀` has square `1`. So the subgroup
generated by the classes of `σ₀` and `τ` has no lift in which `σ₀` normalises `L₀`. -/
@[montpellier "145, 36"]
theorem lift_sq_ne_one {g : Pi03} (h : (inn g * s0) l0 ∈ Subgroup.zpowers l0) :
    (inn g * s0) ^ 2 ≠ 1 := by
  obtain ⟨-, k, hk⟩ := lift_sq h
  intro h1
  have h2 := inn_l0_zpow_eq_one (hk.symm.trans h1)
  omega

end Grothendieck.Folder145
