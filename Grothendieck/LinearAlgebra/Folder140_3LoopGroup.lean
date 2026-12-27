/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3LoopParam
import Grothendieck.Attr

/-!
# Folder 140-3, pages 370–377: the groups `𝒢*_{ρ,σ}` and `S𝒢*_{ρ,σ}`

The solutions `(α, β, μ, ε)` of `[α, ρ] = ε [β, σ] ε₁(μ − 1)`, (9), form a group `𝒢*_{ρ,σ}` by
transport of structure from `B'₀ × T_ρ × N'_σ`, by (10). These pages decompose it, and its subgroup
`S𝒢*_{ρ,σ}` given by `(det α)² = 1`, `det β = 1`.

## Setting

As in `Folder140_3LoopParam`: `ρ = (0 u; v w)`, `σ = (0 −u; −v u−w)` over a commutative ring `R`.
The pages have group schemes; here are the groups of points with values in `R`. All the groups are
subgroups of `P = GL(2, R) × GL(2, R) × GL(2, R) × Rˣ`, whose elements are written `(u, a, b, ε)`:
they are the groups on the side of `B'₀ × T_ρ × N'_σ`, and `param` is the bijection (10).

## Results

* `param_bijOn` (page 370): (10) is a bijection of `B'₀ × T_ρ × N'_σ` onto the solutions of (9);
* `mem_T0_iff`, `B0_inf_conj` (page 371): (13) and (14);
* `isSemidirect` (pages 372, 373): (16) and (22), `Λ₀` being invariant, by one statement on the
  subgroups between `Λ₀` and `B'₀ × G × G × 𝔾_m`;
* `mem_SGstar_iff`, `mem_SGstar_iff'` (page 372): (18) and (20);
* `SGstar0_map`, `SGstar0_injOn` (page 374): the projection to `T_ρ × N'_σ`;
* `range_signs`, `signs_surjective`, `ker_signs` (pages 374, 375): the sequence (23);
* `range_detA`, `detA_surjective`, `ker_detA` (page 375): the sequence (25);
* `conj_Lam0` (page 376): (27);
* `theta_spec`, `theta_unique` (page 377): (29) and the Proposition.

## Two points on the pages

* (13) reads `T₀ = B'₀ ∩ B'₁`. With `B'₁ = ρ(B'₀)` (page 368) this intersection is `{1}`
  (`B0_inf_conj`); the group (14) is the intersection of `B'₀` with the Borel subgroup `ρ(B₀)`
  (`mem_T0_iff`). The primes are clear on the page. Page 369 writes `B₁ = ρ(B₀)`, without a prime,
  in (8): so (13) should read `T₀ = B'₀ ∩ B₁`, and it is a slip of the author, not of the reading.
  (12) and (15) write `T'₀` for the same group.
* The homomorphisms to `μ₂ × μ₂` and `𝔾_m` in (23) and (25) are epimorphisms of group schemes. On
  the points with values in `R` they need not be surjective: `range_signs` and `range_detA` give the
  images, and there is surjectivity if the units that occur are squares in `R`, which is so after
  the adjunction of square roots.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3.LoopGroup

open Matrix LoopParam
open scoped commutatorElement

variable {R : Type*} [CommRing R]

/-- `GL(2, R)`. -/
abbrev G (R : Type*) [CommRing R] : Type _ := GL (Fin 2) R

/-- The ambient group of the quadruples `(u, a, b, ε)`. -/
abbrev P (R : Type*) [CommRing R] : Type _ := G R × G R × G R × Rˣ

/-! ## The groups -/

/-- `L₀`, the group of the matrices `(1 l; 0 1)`. -/
@[montpellier "140-3, 372"]
def L0 : Subgroup (G R) where
  carrier := {g | ∃ l, g = bor 1 l}
  one_mem' := ⟨0, Units.ext (by simp [bor, one_fin_two])⟩
  mul_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
    exact ⟨l' + l, Units.ext (by simp [bor])⟩
  inv_mem' := by
    rintro _ ⟨l, rfl⟩
    exact ⟨-l, Units.ext (by simp [bor])⟩

/-- (14): `T₀`, the group of the matrices `(μ 0; 0 1)`. -/
@[montpellier "140-3, 371"]
def T0 : Subgroup (G R) where
  carrier := {g | ∃ m, g = bor m 0}
  one_mem' := ⟨1, Units.ext (by simp [bor, one_fin_two])⟩
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
    exact ⟨m * m', Units.ext (by simp [bor])⟩
  inv_mem' := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m⁻¹, Units.ext (by simp [bor])⟩

lemma L0_le : (L0 : Subgroup (G R)) ≤ B0 := by
  rintro _ ⟨l, rfl⟩
  exact ⟨1, l, rfl⟩

lemma T0_le : (T0 : Subgroup (G R)) ≤ B0 := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m, 0, rfl⟩

/-- (13): `T₀` is the set of the elements of `B'₀` that are in the Borel subgroup `ρ(B₀)`, that is
of the `g` such that `ρ⁻¹gρ` is upper triangular. -/
@[montpellier "140-3, 371"]
theorem mem_T0_iff (u v : Rˣ) (w : R) (g : G R) :
    g ∈ T0 ↔ g ∈ B0 ∧ ((rho u v w)⁻¹ * g * rho u v w).val 1 0 = 0 := by
  have key (m : Rˣ) (l : R) : ((rho u v w)⁻¹ * bor m l * rho u v w).val 1 0 = ↑u⁻¹ * l * v := by
    change (!![-(w * (↑u⁻¹ * ↑v⁻¹)), (↑v⁻¹ : R); ↑u⁻¹, 0] * !![(m : R), l; 0, 1] *
      !![0, (u : R); v, w]) 1 0 = _
    simp [Matrix.mul_apply]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m, 0, rfl⟩, by rw [key, mul_zero, zero_mul]⟩
  · rintro ⟨⟨m, l, rfl⟩, h⟩
    rw [key] at h
    have : l = 0 := by
      linear_combination (u * ↑v⁻¹ : R) * h - l * u.mul_inv - (u * ↑u⁻¹ * l) * v.mul_inv
    exact ⟨m, by rw [this]⟩

/-- `B'₀ ∩ ρ(B'₀) = {1}`, see the header on (13). -/
theorem B0_inf_conj (u v : Rˣ) (w : R) {g h : G R} (hg : g ∈ B0) (hh : h ∈ B0)
    (e : g = rho u v w * h * (rho u v w)⁻¹) : g = 1 := by
  obtain ⟨m, l, rfl⟩ := hg
  obtain ⟨m', l', rfl⟩ := hh
  have e1 : (bor m l * rho u v w).val = (rho u v w * bor m' l').val := by
    rw [e, inv_mul_cancel_right]
  change !![(m : R), l; 0, 1] * !![0, (u : R); v, w] =
    !![0, (u : R); v, w] * !![(m' : R), l'; 0, 1] at e1
  have h0 := congrFun (congrFun e1 0) 0
  have h1 := congrFun (congrFun e1 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_zero, zero_mul, zero_add, add_zero, mul_one] at h0 h1
  have hl : l = 0 := v.isUnit.mul_right_cancel (by rw [h0, zero_mul])
  have hm : m = 1 := Units.ext (u.isUnit.mul_right_cancel (by
    rw [Units.val_one]
    linear_combination h1 - w * hl))
  rw [hl, hm]
  exact Units.ext (by simp [bor, one_fin_two])

/-- `B'₀ × T_ρ × N'_σ`, the group `𝒢*_{ρ,σ}`. -/
@[montpellier "140-3, 370", montpellier "140-3, 371"]
def Gstar (r s : G R) : Subgroup (P R) := B0.prod ((T r).prod (N s))

/-- `𝒢_{ρ,σ}`, the subgroup `B'₀ × T_ρ × T_σ` of `𝒢*_{ρ,σ}`, given by `ε = 1`. -/
@[montpellier "140-3, 371"]
def G₁ (r s : G R) : Subgroup (P R) := B0.prod ((T r).prod ((T s).prod ⊥))

/-- The passage from a subgroup of `𝒢*_{ρ,σ}` to its part (0), (12), (15), (23) of page 373: the
intersection with `T₀ × G × G × 𝔾_m`. -/
@[montpellier "140-3, 371", montpellier "140-3, 373"]
def part0 (K : Subgroup (P R)) : Subgroup (P R) := K ⊓ T0.prod ⊤

/-- `Λ₀ = L₀ × {1} × {1}`, (17). -/
@[montpellier "140-3, 372"]
def Lam0 : Subgroup (P R) := L0.prod ⊥

/-- (12) and (15): the parts (0) are `T₀ × T_ρ × N'_σ` and `T₀ × T_ρ × T_σ`. -/
@[montpellier "140-3, 371"]
theorem part0_eq (r s : G R) : part0 (Gstar r s) = T0.prod ((T r).prod (N s)) ∧
    part0 (G₁ r s) = T0.prod ((T r).prod ((T s).prod ⊥)) := by
  constructor <;> ext x <;> constructor
  · exact fun h => ⟨h.2.1, h.1.2⟩
  · exact fun h => ⟨⟨T0_le h.1, h.2⟩, h.1, trivial⟩
  · exact fun h => ⟨h.2.1, h.1.2⟩
  · exact fun h => ⟨⟨T0_le h.1, h.2⟩, h.1, trivial⟩

lemma G₁_eq (r s : G R) (x : P R) : x ∈ G₁ r s ↔ x ∈ Gstar r s ∧ x.2.2.2 = 1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h4 : x.2.2.2 = 1 := h4
    refine ⟨⟨h1, h2, ?_⟩, h4⟩
    rw [show x.2.2 = (x.2.2.1, 1) from Prod.ext rfl h4]
    exact mem_N_one.2 h3
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    rw [show x.2.2 = (x.2.2.1, 1) from Prod.ext rfl h4] at h3
    exact mem_N_one.1 h3

/-! ## The bijection (10) -/

/-- (10): `(u, a, b, ε) ↦ (ua⁻¹, ub⁻¹, det u, ε)`. -/
@[montpellier "140-3, 370"]
def param (x : P R) : G R × G R × Rˣ × Rˣ :=
  (x.1 * x.2.1⁻¹, x.1 * x.2.2.1⁻¹, x.1.det, x.2.2.2)

/-- (10) is a bijection of `B'₀ × T_ρ × N'_σ` onto the set of the solutions `(α, β, μ, ε)` of (9),
if `Tr σ = 0`. -/
@[montpellier "140-3, 370", montpellier "140-3, 371"]
theorem param_bijOn (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) :
    Set.BijOn param (Gstar (rho u v w) (sigma u v w) : Set (P R))
      {y | y.2.2.2 ^ 2 = 1 ∧ ⁅y.1, rho u v w⁆ =
        scal y.2.2.2 * ⁅y.2.1, sigma u v w⁆ * eps1 ((y.2.2.1 : R) - 1)} := by
  refine ⟨fun x hx => ⟨hx.2.2.1, comm_param u v w hx.1 hx.2.1 hx.2.2⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : x.1 * x.2.1⁻¹ = y.1 * y.2.1⁻¹ := congrArg Prod.fst hxy
    have h2 : x.1 * x.2.2.1⁻¹ = y.1 * y.2.2.1⁻¹ := congrArg (fun z => z.2.1) hxy
    have h3 : x.1.det = y.1.det := congrArg (fun z => z.2.2.1) hxy
    have h4 : x.2.2.2 = y.2.2.2 := congrArg (fun z => z.2.2.2) hxy
    have hu := (solutionsStar_iff u v w ((x.1.det : R) - 1) hs (x.1 * x.2.1⁻¹)
      (x.1 * x.2.2.1⁻¹) hx.2.2.1).1 (comm_param u v w hx.1 hx.2.1 hx.2.2)
    have e := hu.unique (y₁ := (x.1, x.2.1, x.2.2.1)) (y₂ := (y.1, y.2.1, y.2.2.1))
      ⟨⟨hx.1, hx.2.1, hx.2.2⟩, rfl, rfl, rfl⟩
      ⟨⟨hy.1, hy.2.1, by rw [h4]; exact hy.2.2⟩, h1, h2, by rw [h3]⟩
    obtain ⟨e1, e'⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e'
    exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 h4))
  · rintro ⟨α, β, m, e⟩ ⟨he, h⟩
    obtain ⟨⟨g, a, b⟩, ⟨⟨hg, ha, hb⟩, h1, h2, h3⟩, -⟩ :=
      (solutionsStar_iff u v w _ hs α β he).1 h
    refine ⟨(g, a, b, e), ⟨hg, ha, hb⟩, ?_⟩
    have : g.det = m := Units.ext (sub_left_inj.1 h3).symm
    exact Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext this rfl))

/-! ## The semidirect products (16), (22) -/

/-- `K` is the semidirect product of its subgroup `H` by its invariant subgroup `L`. -/
structure IsSemidirect {A : Type*} [Group A] (K H L : Subgroup A) : Prop where
  normal : ∀ x ∈ K, ∀ y ∈ L, x * y * x⁻¹ ∈ L
  inf_eq : H ⊓ L = ⊥
  sup_eq : H ⊔ L = K

/-- `(m l; 0 1) = (m 0; 0 1)(1 m⁻¹l; 0 1)`. -/
lemma bor_eq (m : Rˣ) (l : R) : bor m l = bor m 0 * bor 1 (↑m⁻¹ * l) :=
  Units.ext (by simp [bor])

/-- (27): `u ε₀(λ) u⁻¹ = ε₀(det(u) λ)` for `u` in `B'₀`. -/
@[montpellier "140-3, 376"]
theorem conj_bor {g : G R} (hg : g ∈ B0) (l : R) :
    g * bor 1 l * g⁻¹ = bor 1 ((g.det : R) * l) := by
  obtain ⟨m, l', rfl⟩ := hg
  rw [mul_inv_eq_iff_eq_mul, det_bor]
  exact Units.ext (by simp [bor, add_comm])

/-- (16) and (22): a subgroup `K` of `B'₀ × G × G × 𝔾_m` that contains `Λ₀` is the semidirect
product of its part (0) by `Λ₀`. -/
@[montpellier "140-3, 372", montpellier "140-3, 373"]
theorem isSemidirect {K : Subgroup (P R)} (h1 : Lam0 ≤ K) (h2 : K ≤ B0.prod ⊤) :
    IsSemidirect K (part0 K) Lam0 where
  normal := by
    rintro x hx y ⟨⟨l, hl⟩, hy⟩
    refine ⟨⟨(x.1.det : R) * l, ?_⟩, ?_⟩
    · rw [← conj_bor (h2 hx).1, ← hl]
      rfl
    · have hy : y.2 = 1 := hy
      change x.2 * y.2 * x.2⁻¹ = 1
      rw [hy, mul_one, mul_inv_cancel]
  inf_eq := by
    rw [eq_bot_iff]
    rintro x ⟨⟨-, ⟨m, hm⟩, -⟩, ⟨l, hl⟩, h⟩
    have e := congrArg (fun g : G R => g.val 0 1) (hm.symm.trans hl)
    have e : 0 = l := by simpa [bor] using e
    refine Prod.ext (hl.trans ?_) h
    rw [← e]
    exact Units.ext (by simp [bor, one_fin_two])
  sup_eq := by
    refine le_antisymm (sup_le inf_le_left h1) fun x hx => ?_
    obtain ⟨m, l, hm⟩ := (h2 hx).1
    have hL : ((bor 1 (↑m⁻¹ * l), 1) : P R) ∈ Lam0 := ⟨⟨_, rfl⟩, rfl⟩
    have e : x = (bor m 0, x.2) * (bor 1 (↑m⁻¹ * l), 1) :=
      Prod.ext (hm.trans (bor_eq m l)) (mul_one _).symm
    have h3 : ((bor m 0, x.2) : P R) ∈ K := by
      rw [e] at hx
      exact (Subgroup.mul_mem_cancel_right _ (h1 hL)).1 hx
    rw [e]
    exact mul_mem (Subgroup.mem_sup_left ⟨h3, ⟨m, rfl⟩, trivial⟩) (Subgroup.mem_sup_right hL)

lemma Lam0_le_G₁ (r s : G R) : Lam0 ≤ G₁ r s := by
  rintro x ⟨hx, h⟩
  have h : x.2 = 1 := h
  refine ⟨L0_le hx, ?_⟩
  change x.2 ∈ _
  rw [h]
  exact one_mem _

lemma G₁_le (r s : G R) : G₁ r s ≤ Gstar r s := fun x hx => ((G₁_eq r s x).1 hx).1

lemma Gstar_le (r s : G R) : Gstar r s ≤ B0.prod ⊤ := fun _ h => ⟨h.1, trivial⟩

/-- (16): `𝒢_{ρ,σ}` and `𝒢*_{ρ,σ}` are the semidirect products of their parts (0) by `Λ₀`. -/
@[montpellier "140-3, 372"]
theorem eq_16 (r s : G R) : IsSemidirect (G₁ r s) (part0 (G₁ r s)) Lam0 ∧
    IsSemidirect (Gstar r s) (part0 (Gstar r s)) Lam0 :=
  ⟨isSemidirect (Lam0_le_G₁ r s) ((G₁_le r s).trans (Gstar_le r s)),
    isSemidirect ((Lam0_le_G₁ r s).trans (G₁_le r s)) (Gstar_le r s)⟩

/-! ## The group `S𝒢*_{ρ,σ}` -/

/-- `det u`. -/
def dU : P R →* Rˣ := GeneralLinearGroup.det.comp (MonoidHom.fst _ _)

/-- `det a`. -/
def dA : P R →* Rˣ :=
  GeneralLinearGroup.det.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))

/-- `det b`. -/
def dB : P R →* Rˣ := GeneralLinearGroup.det.comp
  ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))

/-- `ε`. -/
def eE : P R →* Rˣ := (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))

/-- `S𝒢*_{ρ,σ}`, defined in `B'₀ × T_ρ × N'_σ` by `det u = det b`, `(det b)² = (det a)²`. -/
@[montpellier "140-3, 372", montpellier "140-3, 374"]
def SGstar (r s : G R) : Subgroup (P R) :=
  Gstar r s ⊓ (dU.eqLocus dB ⊓ (dB ^ 2).eqLocus (dA ^ 2))

/-- (18): `S𝒢*_{ρ,σ}` is given in `𝒢*_{ρ,σ}` by `(det α)² = 1`, `det β = 1`. -/
@[montpellier "140-3, 372"]
theorem mem_SGstar_iff (r s : G R) (x : P R) : x ∈ SGstar r s ↔
    x ∈ Gstar r s ∧ (param x).1.det ^ 2 = 1 ∧ (param x).2.1.det = 1 := by
  refine and_congr_right fun _ => ?_
  change (x.1.det = x.2.2.1.det ∧ x.2.2.1.det ^ 2 = x.2.1.det ^ 2) ↔
    (x.1 * x.2.1⁻¹).det ^ 2 = 1 ∧ (x.1 * x.2.2.1⁻¹).det = 1
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_pow, inv_pow, mul_inv_eq_one]
  exact ⟨fun h => ⟨h.1 ▸ h.2, h.1⟩, fun h => ⟨h.2, h.2 ▸ h.1⟩⟩

/-- (20): the equations `det u = det b = ε' det a`, `ε'² = 1`, with `ε' = det α`. -/
@[montpellier "140-3, 372"]
theorem mem_SGstar_iff' (r s : G R) (x : P R) (e : Rˣ) :
    x ∈ SGstar r s ∧ (param x).1.det = e ↔
      x ∈ Gstar r s ∧ dU x = dB x ∧ dB x = e * dA x ∧ e ^ 2 = 1 := by
  rw [mem_SGstar_iff, and_assoc]
  refine and_congr_right fun _ => ?_
  change ((x.1 * x.2.1⁻¹).det ^ 2 = 1 ∧ (x.1 * x.2.2.1⁻¹).det = 1) ∧ (x.1 * x.2.1⁻¹).det = e ↔
    x.1.det = x.2.2.1.det ∧ x.2.2.1.det = e * x.2.1.det ∧ e ^ 2 = 1
  rw [map_mul _ x.1 x.2.2.1⁻¹, map_inv, mul_inv_eq_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨h2, by rw [map_mul, map_inv, inv_mul_cancel_right, h2], h1⟩
  · rintro ⟨h1, h2, h3⟩
    have : (x.1 * x.2.1⁻¹).det = e := by rw [map_mul, map_inv, h1, h2, mul_inv_cancel_right]
    exact ⟨⟨by rw [this, h3], h1⟩, this⟩

/-- `Λ₀` is contained in `S𝒢*_{ρ,σ}`. -/
@[montpellier "140-3, 373"]
theorem Lam0_le_SGstar (r s : G R) : Lam0 ≤ SGstar r s := by
  rintro x hx
  refine ⟨G₁_le r s (Lam0_le_G₁ r s hx), ?_⟩
  obtain ⟨⟨l, hl⟩, h⟩ := hx
  obtain ⟨g, y⟩ := x
  obtain rfl : y = 1 := h
  obtain rfl : g = bor 1 l := hl
  exact ⟨(det_bor 1 l).trans (map_one dB).symm, rfl⟩

/-- (22) of page 373: `S𝒢*_{ρ,σ}` is the semidirect product of its part (0) by `Λ₀`; and (24), the
same without `*`. -/
@[montpellier "140-3, 373"]
theorem eq_22 (r s : G R) : IsSemidirect (SGstar r s) (part0 (SGstar r s)) Lam0 ∧
    IsSemidirect (SGstar r s ⊓ G₁ r s) (part0 (SGstar r s ⊓ G₁ r s)) Lam0 :=
  ⟨isSemidirect (Lam0_le_SGstar r s) (inf_le_left.trans (Gstar_le r s)),
    isSemidirect (le_inf (Lam0_le_SGstar r s) (Lam0_le_G₁ r s))
      (inf_le_left.trans (inf_le_left.trans (Gstar_le r s)))⟩

/-- (27): an element of `S𝒢*_{ρ,σ}` acts on `Λ₀ ≃ 𝔾_a` by the multiplication by `det b`. -/
@[montpellier "140-3, 376"]
theorem conj_Lam0 {r s : G R} {x : P R} (hx : x ∈ SGstar r s) (l : R) :
    x * (bor 1 l, 1) * x⁻¹ = (bor 1 ((dB x : R) * l), 1) := by
  have h : x.1.det = dB x := hx.2.1
  rw [← h, ← conj_bor hx.1.1]
  exact Prod.ext rfl (by simp)

/-! ## The group `S𝒢*_{ρ,σ}(0)` and the sequences (23), (25) -/

/-- An element of `T₀` is determined by its determinant. -/
lemma T0_ext {g h : G R} (hg : g ∈ T0) (hh : h ∈ T0) (e : g.det = h.det) : g = h := by
  obtain ⟨m, rfl⟩ := hg
  obtain ⟨m', rfl⟩ := hh
  rw [det_bor, det_bor] at e
  rw [e]

/-- Page 374: the projection of `S𝒢*_{ρ,σ}(0)` to `T_ρ × N'_σ` is a monomorphism. -/
@[montpellier "140-3, 374"]
theorem SGstar0_injOn (r s : G R) :
    Set.InjOn (MonoidHom.snd (G R) (G R × G R × Rˣ)) (part0 (SGstar r s) : Set (P R)) := by
  intro x hx y hy h
  have h : x.2 = y.2 := h
  have h1 : x.1.det = x.2.2.1.det := hx.1.2.1
  have h2 : y.1.det = y.2.2.1.det := hy.1.2.1
  exact Prod.ext (T0_ext hx.2.1 hy.2.1 (by rw [h1, h2, h])) h

/-- Page 374: the image of `S𝒢*_{ρ,σ}(0)` in `T_ρ × N'_σ` is the subgroup of the `(a, b)` such that
`(det b)² = (det a)²`, (21). -/
@[montpellier "140-3, 374"]
theorem SGstar0_map (r s : G R) (a b : G R) (e : Rˣ) :
    (a, b, e) ∈ (part0 (SGstar r s)).map (MonoidHom.snd (G R) (G R × G R × Rˣ)) ↔
      a ∈ T r ∧ (b, e) ∈ N s ∧ b.det ^ 2 = a.det ^ 2 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h : x.2 = (a, b, e) := h
    obtain ⟨g, y⟩ := x
    obtain rfl : y = (a, b, e) := h
    exact ⟨hx.1.1.2.1, hx.1.1.2.2, hx.1.2.2⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨(bor b.det 0, a, b, e), ⟨⟨⟨⟨b.det, 0, rfl⟩, ha, hb⟩, det_bor _ _, h⟩, ⟨b.det, rfl⟩,
      trivial⟩, rfl⟩

/-- (22) of page 374: the homomorphism `(u, a, b) ↦ (ε(b), det b/det a)`. -/
@[montpellier "140-3, 374"]
def signs : P R →* Rˣ × Rˣ := eE.prod (dB / dA)

/-- The kernel in (23): it corresponds to the `(a, b)` in `T_ρ × T_σ` such that `det a = det b`,
(24). -/
@[montpellier "140-3, 375"]
theorem ker_signs (r s : G R) (a b : G R) (e : Rˣ) :
    (a, b, e) ∈ (part0 (SGstar r s) ⊓ signs.ker).map (MonoidHom.snd (G R) (G R × G R × Rˣ)) ↔
      a ∈ T r ∧ b ∈ T s ∧ e = 1 ∧ a.det = b.det := by
  constructor
  · rintro ⟨x, ⟨hx, h1⟩, h⟩
    obtain ⟨ha, hb, -⟩ := (SGstar0_map r s a b e).1 ⟨x, hx, h⟩
    obtain ⟨g, y⟩ := x
    obtain rfl : y = (a, b, e) := h
    obtain rfl : e = 1 := congrArg Prod.fst (MonoidHom.mem_ker.1 h1)
    have h2 : b.det / a.det = 1 := congrArg Prod.snd (MonoidHom.mem_ker.1 h1)
    exact ⟨ha, mem_N_one.1 hb, rfl, (div_eq_one.1 h2).symm⟩
  · rintro ⟨ha, hb, rfl, h⟩
    obtain ⟨x, hx, h'⟩ := (SGstar0_map r s a b 1).2 ⟨ha, mem_N_one.2 hb, by rw [h]⟩
    refine ⟨x, ⟨hx, ?_⟩, h'⟩
    obtain ⟨g, y⟩ := x
    obtain rfl : y = (a, b, 1) := h'
    exact Prod.ext rfl (div_eq_one.2 h.symm)

/-- The matrix `diag(ε, 1)` is in `N'_σ`, over `ε`, if `Tr σ = 0`. -/
lemma bor_mem_N (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) {e : Rˣ} (he : e ^ 2 = 1) :
    (bor e 0, e) ∈ N (sigma u v w) := by
  rw [sigma, trace_rho] at hs
  refine ⟨he, Units.ext ?_⟩
  have h1 : (e : R) * e = 1 := by rw [← sq, ← Units.val_pow_eq_pow_val, he, Units.val_one]
  have h2 : ((e⁻¹ : Rˣ) : R) = e := by rw [inv_eq_of_mul_eq_one_left (by rw [← sq, he])]
  change (bor e 0 * sigma u v w * (bor e 0)⁻¹).val = _
  rw [scal_val, sigma, conj_rho, hs, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho, mul_comm]

/-- (23): the image of `S𝒢*_{ρ,σ}(0) → μ₂ × μ₂`, on the points with values in `R`: the pairs
`(ε, ε')` such that `εε'` is of the form `det b/det a`, with `a` in `T_ρ` and `b` in `T_σ`. -/
@[montpellier "140-3, 374"]
theorem range_signs (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) (e e' : Rˣ) :
    (e, e') ∈ (part0 (SGstar (rho u v w) (sigma u v w))).map signs ↔
      e ^ 2 = 1 ∧ e' ^ 2 = 1 ∧ ∃ a ∈ T (rho u v w), ∃ b ∈ T (sigma u v w),
        e * e' = b.det / a.det := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain rfl : x.2.2.2 = e := congrArg Prod.fst h
    have h2 : x.2.2.1.det / x.2.1.det = e' := congrArg Prod.snd h
    have hq : x.2.2.1.det ^ 2 = x.2.1.det ^ 2 := hx.1.2.2
    have he := hx.1.1.2.2.1
    refine ⟨he, by rw [← h2, div_pow, hq, div_self'], x.2.1, hx.1.1.2.1,
      (bor x.2.2.2 0)⁻¹ * x.2.2.1, ?_, ?_⟩
    · have := mul_mem (inv_mem (bor_mem_N u v w hs he)) hx.1.1.2.2
      rw [show (bor x.2.2.2 0, x.2.2.2)⁻¹ * x.2.2 =
        ((bor x.2.2.2 0)⁻¹ * x.2.2.1, 1) from Prod.ext rfl (inv_mul_cancel _)] at this
      exact mem_N_one.1 this
    · rw [map_mul, map_inv, det_bor, inv_eq_of_mul_eq_one_left (by rw [← sq, he]), ← h2,
        mul_div_assoc]
  · rintro ⟨he, he', a, ha, b, hb, h⟩
    have hd : (bor e 0 * b).det / a.det = e' := by
      rw [map_mul, det_bor, mul_div_assoc, ← h, ← mul_assoc, ← sq, he, one_mul]
    have hN : (bor e 0 * b, e) ∈ N (sigma u v w) := by
      have := mul_mem (bor_mem_N u v w hs he) (mem_N_one.2 hb)
      rwa [show (bor e 0, e) * (b, (1 : Rˣ)) = (bor e 0 * b, e) from
        Prod.ext rfl (mul_one _)] at this
    obtain ⟨x, hx, h'⟩ := (SGstar0_map _ _ a (bor e 0 * b) e).2 ⟨ha, hN, by
      rw [← div_eq_one, ← div_pow, hd, he']⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨g, y⟩ := x
    obtain rfl : y = (a, bor e 0 * b, e) := h'
    exact Prod.ext rfl hd

/-- A scalar matrix is in every centraliser. -/
lemma scal_mem (r : G R) (c : Rˣ) : scal c ∈ T r :=
  Subgroup.mem_centralizer_singleton_iff.2 (scal_comm c r)

lemma det_scal (c : Rˣ) : (scal c : G R).det = c ^ 2 :=
  Units.ext (by simp [scal, Matrix.algebraMap_eq_diagonal, sq])

/-- (23): `S𝒢*_{ρ,σ}(0) → μ₂ × μ₂` is surjective if the square roots of 1 in `R` are squares. -/
@[montpellier "140-3, 374"]
theorem signs_surjective (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0)
    (hR : ∀ c : Rˣ, c ^ 2 = 1 → IsSquare c) {e e' : Rˣ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) :
    (e, e') ∈ (part0 (SGstar (rho u v w) (sigma u v w))).map signs := by
  obtain ⟨c, hc⟩ := hR (e * e') (by rw [mul_pow, he, he', one_mul])
  refine (range_signs u v w hs e e').2 ⟨he, he', 1, one_mem _, scal c, scal_mem _ c, ?_⟩
  rw [det_scal, map_one, div_one, sq, hc]

/-- (25): the image of `(a, b) ↦ det a = det b` on the kernel of (23), on the points with values in
`R`. -/
@[montpellier "140-3, 375"]
theorem range_detA (r s : G R) (m : Rˣ) :
    m ∈ (part0 (SGstar r s) ⊓ signs.ker).map dA ↔
      (∃ a ∈ T r, a.det = m) ∧ ∃ b ∈ T s, b.det = m := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ha, hb, -, h⟩ := (ker_signs r s x.2.1 x.2.2.1 x.2.2.2).1 ⟨x, hx, rfl⟩
    exact ⟨⟨_, ha, rfl⟩, _, hb, h.symm⟩
  · rintro ⟨⟨a, ha, rfl⟩, b, hb, h⟩
    obtain ⟨x, hx, h'⟩ := (ker_signs r s a b 1).2 ⟨ha, hb, rfl, h.symm⟩
    have h' : x.2 = (a, b, 1) := h'
    exact ⟨x, hx, congrArg (fun y : G R × G R × Rˣ => y.1.det) h'⟩

/-- (25): `(a, b) ↦ det a` is surjective onto `Rˣ` if the units of `R` are squares. -/
@[montpellier "140-3, 375"]
theorem detA_surjective (r s : G R) (hR : ∀ c : Rˣ, IsSquare c) (m : Rˣ) :
    m ∈ (part0 (SGstar r s) ⊓ signs.ker).map dA := by
  obtain ⟨c, hc⟩ := hR m
  have h : (scal c : G R).det = m := by rw [det_scal, sq, hc]
  exact (range_detA r s m).2 ⟨⟨_, scal_mem r c, h⟩, _, scal_mem s c, h⟩

/-- (25) and (26): the kernel of `(a, b) ↦ det a` is `ST_ρ × ST_σ`, the product of the groups of the
elements of determinant 1 of `T_ρ` and `T_σ`. -/
@[montpellier "140-3, 375"]
theorem ker_detA (r s : G R) (a b : G R) (e : Rˣ) :
    (a, b, e) ∈ (part0 (SGstar r s) ⊓ signs.ker ⊓ dA.ker).map
        (MonoidHom.snd (G R) (G R × G R × Rˣ)) ↔
      (a ∈ T r ∧ a.det = 1) ∧ (b ∈ T s ∧ b.det = 1) ∧ e = 1 := by
  constructor
  · rintro ⟨x, ⟨hx, h1⟩, h⟩
    obtain ⟨ha, hb, he, hd⟩ := (ker_signs r s a b e).1 ⟨x, hx, h⟩
    have h : x.2 = (a, b, e) := h
    have h1 : x.2.1.det = 1 := h1
    rw [h] at h1
    exact ⟨⟨ha, h1⟩, ⟨hb, hd ▸ h1⟩, he⟩
  · rintro ⟨⟨ha, h1⟩, ⟨hb, h2⟩, he⟩
    obtain ⟨x, hx, h⟩ := (ker_signs r s a b e).2 ⟨ha, hb, he, h1.trans h2.symm⟩
    refine ⟨x, ⟨hx, ?_⟩, h⟩
    have h : x.2 = (a, b, e) := h
    change x.2.1.det = 1
    rw [h]
    exact h1

/-! ## The homomorphism `Θ` -/

/-- (28): `Θ`, the first projection `(u, a, b) ↦ u`. -/
@[montpellier "140-3, 376"]
def theta : P R →* G R := MonoidHom.fst _ _

/-- (29): `Θ(x)ρΘ(x)⁻¹ = αρα⁻¹`, `Θ(x)σΘ(x)⁻¹ = ε βσβ⁻¹` and `det Θ(x) = μ`. -/
@[montpellier "140-3, 377"]
theorem theta_spec {r s : G R} {x : P R} (hx : x ∈ Gstar r s) :
    theta x * r * (theta x)⁻¹ = (param x).1 * r * (param x).1⁻¹ ∧
    theta x * s * (theta x)⁻¹ =
      scal (param x).2.2.2 * ((param x).2.1 * s * (param x).2.1⁻¹) ∧
    (theta x).det = (param x).2.2.1 := by
  have ha : x.2.1 * r = r * x.2.1 := Subgroup.mem_centralizer_singleton_iff.1 hx.2.1
  have hb : x.2.2.1 * s * x.2.2.1⁻¹ = scal x.2.2.2 * s := hx.2.2.2
  refine ⟨?_, ?_, rfl⟩
  · change x.1 * r * x.1⁻¹ = x.1 * x.2.1⁻¹ * r * (x.1 * x.2.1⁻¹)⁻¹
    have : x.2.1⁻¹ * r * x.2.1 = r := by rw [mul_assoc, ← ha, inv_mul_cancel_left]
    calc _ = x.1 * (x.2.1⁻¹ * r * x.2.1) * x.1⁻¹ := by rw [this]
      _ = _ := by group
  · change x.1 * s * x.1⁻¹ =
      scal x.2.2.2 * (x.1 * x.2.2.1⁻¹ * s * (x.1 * x.2.2.1⁻¹)⁻¹)
    calc _ = x.1 * x.2.2.1⁻¹ * (x.2.2.1 * s * x.2.2.1⁻¹) * x.2.2.1 * x.1⁻¹ := by group
      _ = x.1 * x.2.2.1⁻¹ * scal x.2.2.2 * s * x.2.2.1 * x.1⁻¹ := by
        rw [hb]
        simp only [mul_assoc]
      _ = _ := by
        rw [← scal_comm]
        group

/-- Page 377: `T_ρ ∩ T_σ = 𝔾_m`, the group of the scalar matrices. -/
@[montpellier "140-3, 377"]
theorem mem_T_inf_iff (u v : Rˣ) (w : R) (g : G R) :
    g ∈ T (rho u v w) ⊓ T (sigma u v w) ↔ ∃ c : Rˣ, g = scal c := by
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 h1)
    have e2 := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 h2)
    change g.val * !![0, (u : R); v, w] = !![0, (u : R); v, w] * g.val at e1
    change g.val * !![0, ((-u : Rˣ) : R); ((-v : Rˣ) : R), u - w] =
      !![0, ((-u : Rˣ) : R); ((-v : Rˣ) : R), u - w] * g.val at e2
    have a0 := congrFun (congrFun e1 0) 0
    have a1 := congrFun (congrFun e1 0) 1
    have b1 := congrFun (congrFun e2 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, mul_zero, zero_mul, zero_add, Units.val_neg] at a0 a1 b1
    have hb : g.val 0 1 = 0 :=
      u.isUnit.mul_right_cancel (by linear_combination a1 + b1)
    have hc : g.val 1 0 = 0 :=
      u.isUnit.mul_left_cancel (by linear_combination -a0 + (v : R) * hb)
    have hd : g.val 0 0 = g.val 1 1 :=
      u.isUnit.mul_left_cancel (by linear_combination a1 - w * hb)
    have hu : IsUnit (g.val 0 0) := by
      have h := g.det.isUnit
      rw [GeneralLinearGroup.val_det_apply, det_fin_two, hb, zero_mul, sub_zero] at h
      exact isUnit_of_mul_isUnit_left h
    refine ⟨hu.unit, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scal, algebraMap_matrix_apply, hb, hc, hd]
  · rintro ⟨c, rfl⟩
    exact ⟨scal_mem _ c, scal_mem _ c⟩

/-- The Proposition of page 377, at the level of points: two elements that satisfy the formulas (29)
for the same `(α, β, μ, ε)` differ by a scalar of square 1. Hence `Θ` is characterised by (29), up
to a map with values in `μ₂`. -/
@[montpellier "140-3, 377"]
theorem theta_unique (u v : Rˣ) (w : R) {g g' : G R}
    (h1 : g * rho u v w * g⁻¹ = g' * rho u v w * g'⁻¹)
    (h2 : g * sigma u v w * g⁻¹ = g' * sigma u v w * g'⁻¹) (h3 : g.det = g'.det) :
    ∃ c : Rˣ, c ^ 2 = 1 ∧ g' = scal c * g := by
  have key {r : G R} (h : g * r * g⁻¹ = g' * r * g'⁻¹) : g⁻¹ * g' ∈ T r := by
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    calc g⁻¹ * g' * r = g⁻¹ * (g' * r * g'⁻¹) * g' := by group
      _ = r * (g⁻¹ * g') := by rw [← h]; group
  obtain ⟨c, hc⟩ := (mem_T_inf_iff u v w _).1 ⟨key h1, key h2⟩
  refine ⟨c, ?_, ?_⟩
  · rw [← det_scal, ← hc, map_mul, map_inv, h3, inv_mul_cancel]
  · rw [scal_comm, ← hc, mul_inv_cancel_left]

end Grothendieck.Folder140_3.LoopGroup
