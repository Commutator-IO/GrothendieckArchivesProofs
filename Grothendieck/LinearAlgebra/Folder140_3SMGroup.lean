/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.LinearAlgebra.Folder140_3MGroup
import Grothendieck.Attr

/-!
# Folder 140-3, pages 454–474: the group `Sℳ_{ρ,σ}` and the relation of the loops

The end of section XI describes by a group the triples `(α, β, f)` of matrices with
`(det α)² = det β = det f = 1` that satisfy the « relation des lacets »
`[α, ρ] = ε [β, σ] ε₁(μ − 1)` for some `ε` in `μ₂` and `μ` in `𝔾_m`. The group is
`Sℳ_{ρ,σ} = ℳ_{ρ,σ} ×_{𝔾_m} B'₀`, (34) of page 472, and `(x, u)` in it corresponds to
`(ua⁻¹, ub⁻¹, uU⁻¹)` if `x = (U, a, b)`.

## Setting

As in `Folder140_3MGroup`: the normal form `ρ = (0 u; v w)`, `σ = (0 −u; −v u−w)`, and the points
with values in a commutative ring `R`, where the pages have group schemes.

## Results

* `lacets_of_datum` (pages 456, 457): the formula (157) from the data (162), (163), in any group;
* `SM_projections`, `SM_isSemidirect` (pages 472, 473): the extensions (35) and (36), and (38);
* `phi_bijOn` (pages 470, 471, 473, 474): the Théorème, (39) and (40), if `Tr σ = 0`;
* `eps_mu_unique` (page 470): `ε` and `μ` are determined by `(α, β)`;
* `phi_mul` (pages 384, 388): the law of composition in terms of the `(α, β, f)`;
* `phi_L0` (page 474): (41), the translations by `L₀`;
* `phi_bijOn_f_one` (pages 470, 471): the part `f = 1`, which is `ℳ[0]`;
* `phi_bijOn_trace` (ours), `phi_bijOn_one`: what remains of the Théorème without `Tr σ = 0`, and
  `sig_not_subset` (ours): it does not remain as it stands.

The condition `Tr σ = 0` is in force on the pages from page 378 on; the page adds that one can do
without it with `𝒢` in the place of `𝒢*`, that is with `ε = 1` (`phi_bijOn_one`).

## One point on the pages

* Page 470, (28): the page writes `β₀ = f⁻¹εβ`, where page 456 has `β₀ = f⁻¹β`. With `ε = ±1` the
  two differ by a sign, and (160) of page 455, `U(σ) = ε int(β₀)(σ)`, is true for both; so it is a
  difference of notation, of no effect on the results.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page
numbers are ours (the archivists').
-/

@[expose] public section

namespace Grothendieck.Folder140_3.SMGroup

open Matrix LoopParam LoopGroup MGroup
open scoped commutatorElement

/-! ## The relation of the loops from the data (162), (163) -/

/-- The Proposition of page 457 for the formulas (161) of page 456 and (157) of page 454, in any
group `G`. The data are `ρ`, `σ`, a one parameter group `ε₀`, the multiplier `δ`, a commutative
subgroup `T₀`; the hypotheses are (163) c), that `T₀` acts on the `ε₀(λ)` by `δ`, and d), that
`z σ⁻¹ρ = ε₀(1) u₀` with `u₀` in `T₀` and `z` central. If `u` is in `T₀`, `a` commutes with `ρ` and
`b σ b⁻¹ = ε σ` with `ε` central, then `α = ua⁻¹` and `β = ub⁻¹` satisfy `uρu⁻¹ = αρα⁻¹`,
`uσu⁻¹ = ε βσβ⁻¹` and `[α, ρ] = ε [β, σ] ε₁(δ(u) − 1)`, where `ε₁ = σε₀σ⁻¹`. The page has `ε = ±1`,
and `T₀` commutative because it is isomorphic to `𝔾_m`. -/
@[montpellier "140-3, 456", montpellier "140-3, 457"]
theorem lacets_of_datum {G R : Type*} [Group G] [CommRing R] (r s z : G)
    (e0 : Multiplicative R →* G) (δ : G →* Rˣ) (T₀ : Subgroup G)
    (hT : ∀ x ∈ T₀, ∀ y ∈ T₀, x * y = y * x)
    (hc : ∀ x ∈ T₀, ∀ l : R, x * e0 (.ofAdd l) * x⁻¹ = e0 (.ofAdd ((δ x : R) * l)))
    (hz : z ∈ Subgroup.center G) {u₀ : G} (hu₀ : u₀ ∈ T₀)
    (hd : z * s⁻¹ * r = e0 (.ofAdd 1) * u₀)
    {u a b e : G} (hu : u ∈ T₀) (ha : a * r = r * a) (he : e ∈ Subgroup.center G)
    (hb : b * s * b⁻¹ = e * s) :
    u * r * u⁻¹ = (u * a⁻¹) * r * (u * a⁻¹)⁻¹ ∧
    u * s * u⁻¹ = e * ((u * b⁻¹) * s * (u * b⁻¹)⁻¹) ∧
    ⁅u * a⁻¹, r⁆ = e * ⁅u * b⁻¹, s⁆ * (s * e0 (.ofAdd ((δ u : R) - 1)) * s⁻¹) := by
  have h1 : u * r * u⁻¹ = (u * a⁻¹) * r * (u * a⁻¹)⁻¹ := by
    have : a⁻¹ * r * a = r := by rw [mul_assoc, ← ha, inv_mul_cancel_left]
    calc _ = u * (a⁻¹ * r * a) * u⁻¹ := by rw [this]
      _ = _ := by group
  have h2 : u * s * u⁻¹ = e * ((u * b⁻¹) * s * (u * b⁻¹)⁻¹) := by
    have he' (g : G) : g * e = e * g := Subgroup.mem_center_iff.1 he g
    calc _ = u * b⁻¹ * (b * s * b⁻¹) * b * u⁻¹ := by group
      _ = u * b⁻¹ * e * s * b * u⁻¹ := by rw [hb]; simp only [mul_assoc]
      _ = _ := by rw [he']; group
  refine ⟨h1, h2, ?_⟩
  have hz' (g : G) : g * z = z * g := Subgroup.mem_center_iff.1 hz g
  have hzi (g : G) : g * z⁻¹ = z⁻¹ * g := Subgroup.mem_center_iff.1 (inv_mem hz) g
  have hr : r = z⁻¹ * (s * (e0 (.ofAdd 1) * u₀)) := by
    rw [← hd, ← mul_assoc s, ← mul_assoc s, hz' s]
    group
  have e1 : e0 (.ofAdd ((δ u : R) - 1)) = e0 (.ofAdd (δ u : R)) * (e0 (.ofAdd 1))⁻¹ := by
    rw [ofAdd_sub, map_div, div_eq_mul_inv]
  have e2 : u * e0 (.ofAdd 1) = e0 (.ofAdd (δ u : R)) * u := by
    have := hc u hu 1
    rw [mul_one] at this
    exact mul_inv_eq_iff_eq_mul.1 this
  have h3 : u * r * u⁻¹ = u * s * u⁻¹ * e0 (.ofAdd ((δ u : R) - 1)) * s⁻¹ * r := by
    calc u * r * u⁻¹ = u * (z⁻¹ * (s * (e0 (.ofAdd 1) * u₀))) * u⁻¹ := by rw [← hr]
      _ = z⁻¹ * (u * s * (e0 (.ofAdd 1) * (u₀ * u⁻¹))) := by
        rw [← mul_assoc u, hzi u]
        simp only [mul_assoc]
      _ = z⁻¹ * (u * s * u⁻¹ * (u * e0 (.ofAdd 1)) * u₀ * u⁻¹) := by group
      _ = z⁻¹ * (u * s * u⁻¹ * e0 (.ofAdd (δ u : R)) * (u * u₀) * u⁻¹) := by
        rw [e2]
        simp only [mul_assoc]
      _ = z⁻¹ * (u * s * u⁻¹ * e0 (.ofAdd (δ u : R)) * u₀) := by
        rw [hT u hu u₀ hu₀]
        group
      _ = z⁻¹ * (u * s * u⁻¹ * e0 (.ofAdd ((δ u : R) - 1)) * (e0 (.ofAdd 1) * u₀)) := by
        rw [e1]
        group
      _ = z⁻¹ * (u * s * u⁻¹ * e0 (.ofAdd ((δ u : R) - 1)) * z) * s⁻¹ * r := by
        rw [← hd]
        simp only [mul_assoc]
      _ = _ := by rw [hz', inv_mul_cancel_left]
  rw [commutatorElement_def, commutatorElement_def, ← h1, h3, h2]
  group

variable {R : Type*} [CommRing R]

/-! ## The group -/

/-- (34) of page 472: `Sℳ_{ρ,σ}` is the fibre product of `ℳ_{ρ,σ}` and `B'₀` over `𝔾_m`, the group
of the `(x, u)` such that `χ(x) = det u`. -/
@[montpellier "140-3, 471", montpellier "140-3, 472"]
def SM (r s : G R) : Subgroup (P R × G R) :=
  (M r s).prod B0 ⊓ (dU.comp (MonoidHom.fst _ _)).eqLocus
    (GeneralLinearGroup.det.comp (MonoidHom.snd _ _))

lemma mem_SM {r s : G R} {y : P R × G R} :
    y ∈ SM r s ↔ y.1 ∈ M r s ∧ y.2 ∈ B0 ∧ y.1.1.det = y.2.det := and_assoc

/-- (35) and (36) of page 472: the projection `Sℳ_{ρ,σ} → ℳ_{ρ,σ}` is surjective with the kernel
`L₀`, formed of the `(1, l)`; the projection `Sℳ_{ρ,σ} → B'₀` has the kernel `ℳ⁺_{ρ,σ} = ker χ`, and
its image is the set of the `u` whose determinant is a value of `χ`. -/
@[montpellier "140-3, 472"]
theorem SM_projections (r s : G R) :
    (SM r s).map (MonoidHom.fst _ _) = M r s ∧
    (∀ y, y ∈ SM r s ⊓ (MonoidHom.fst (P R) (G R)).ker ↔ y.1 = 1 ∧ y.2 ∈ L0) ∧
    (∀ y, y ∈ SM r s ⊓ (MonoidHom.snd (P R) (G R)).ker ↔ y.1 ∈ M r s ⊓ dU.ker ∧ y.2 = 1) ∧
    ∀ g, g ∈ (SM r s).map (MonoidHom.snd _ _) ↔ g ∈ B0 ∧ g.det ∈ (M r s).map dU := by
  refine ⟨?_, fun y => ?_, fun y => ?_, fun g => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_SM.1 hy).1
    · exact fun hx => ⟨(x, bor x.1.det 0), mem_SM.2 ⟨hx, ⟨_, _, rfl⟩, (det_bor _ _).symm⟩, rfl⟩
  · constructor
    · rintro ⟨hy, h⟩
      have h : y.1 = 1 := h
      obtain ⟨-, ⟨m, l, hl⟩, hd⟩ := mem_SM.1 hy
      rw [h, hl, det_bor] at hd
      have hd : m = 1 := hd.symm.trans (map_one GeneralLinearGroup.det)
      exact ⟨h, l, by rw [hl, hd]⟩
    · rintro ⟨h, l, hl⟩
      refine ⟨mem_SM.2 ⟨h ▸ one_mem _, L0_le ⟨l, hl⟩, ?_⟩, h⟩
      rw [h, hl, det_bor]
      exact map_one GeneralLinearGroup.det
  · constructor
    · rintro ⟨hy, h⟩
      have h : y.2 = 1 := h
      obtain ⟨hM, -, hd⟩ := mem_SM.1 hy
      rw [h, map_one] at hd
      exact ⟨⟨hM, hd⟩, h⟩
    · rintro ⟨⟨hM, hd⟩, h⟩
      have hd : y.1.1.det = 1 := hd
      exact ⟨mem_SM.2 ⟨hM, h ▸ one_mem _, by rw [hd, h, map_one]⟩, h⟩
  · constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hM, hB, hd⟩ := mem_SM.1 hy
      exact ⟨hB, y.1, hM, hd⟩
    · rintro ⟨hB, x, hx, hd⟩
      exact ⟨(x, g), mem_SM.2 ⟨hx, hB, hd⟩, rfl⟩

/-- `m ↦ (m 0; 0 1)`, the section of the determinant given by `T₀`. -/
def jT : Rˣ →* G R where
  toFun m := bor m 0
  map_one' := Units.ext (by simp [bor, one_fin_two])
  map_mul' m m' := Units.ext (by simp [bor])

/-- (38) of page 473: `Sℳ_{ρ,σ}` is the semidirect product of `ℳ_{ρ,σ}`, embedded by means of `T₀`
as the set of the `(x, (χ(x) 0; 0 1))`, by its invariant subgroup `L₀`. -/
@[montpellier "140-3, 473"]
theorem SM_isSemidirect (r s : G R) : IsSemidirect (SM r s)
    ((M r s).map ((MonoidHom.id _).prod (jT.comp dU))) ((⊥ : Subgroup (P R)).prod L0) where
  normal := by
    rintro x hx y ⟨hy, l, hl⟩
    have hy : y.1 = 1 := hy
    refine ⟨?_, (x.2.det : R) * l, ?_⟩
    · change x.1 * y.1 * x.1⁻¹ = 1
      rw [hy, mul_one, mul_inv_cancel]
    · rw [← conj_bor (mem_SM.1 hx).2.1, ← hl]
      rfl
  inf_eq := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, hx, rfl⟩, h, -⟩
    have h : x = 1 := h
    rw [h]
    exact map_one _
  sup_eq := by
    refine le_antisymm (sup_le ?_ ?_) fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_SM.2 ⟨hx, ⟨_, _, rfl⟩, (det_bor _ _).symm⟩
    · rintro y ⟨hy, l, hl⟩
      have hy : y.1 = 1 := hy
      refine mem_SM.2 ⟨hy ▸ one_mem _, L0_le ⟨l, hl⟩, ?_⟩
      rw [hy, hl, det_bor]
      exact map_one GeneralLinearGroup.det
    · obtain ⟨hM, ⟨m, l, hl⟩, hd⟩ := mem_SM.1 hx
      rw [hl, det_bor] at hd
      have e : x = ((MonoidHom.id _).prod (jT.comp dU)) x.1 * (1, bor 1 (↑m⁻¹ * l)) := by
        refine Prod.ext (mul_one _).symm ?_
        change x.2 = bor x.1.1.det 0 * _
        rw [hd, ← bor_eq, hl]
      rw [e]
      exact mul_mem (Subgroup.mem_sup_left ⟨_, hM, rfl⟩)
        (Subgroup.mem_sup_right ⟨rfl, _, rfl⟩)

/-! ## The Théorème of page 473 -/

/-- (40) of page 474: `(x, u) ↦ (ua⁻¹, ub⁻¹, uU⁻¹)`, for `x = (U, a, b)`. -/
@[montpellier "140-3, 474"]
def phi (y : P R × G R) : G R × G R × G R :=
  (y.2 * y.1.2.1⁻¹, y.2 * y.1.2.2.1⁻¹, y.2 * y.1.1⁻¹)

/-- `S∑*_{ρ,σ}`, the set of the triples `(α, β, f)` that satisfy (27) and (31) of page 470:
`(det α)² = det β = det f = 1`, and `[α, ρ] = ε [β, σ] ε₁(μ − 1)` for some `ε` in `μ₂` and `μ` in
`𝔾_m`. -/
@[montpellier "140-3, 470", montpellier "140-3, 473"]
def Sig (r s : G R) : Set (G R × G R × G R) :=
  {y | (y.1.det ^ 2 = 1 ∧ y.2.1.det = 1 ∧ y.2.2.det = 1) ∧
    ∃ e m : Rˣ, e ^ 2 = 1 ∧ ⁅y.1, r⁆ = scal e * ⁅y.2.1, s⁆ * eps1 ((m : R) - 1)}

/-- `B'₀ ∩ T_ρ = {1}`. -/
lemma B0_inf_T (u v : Rˣ) (w : R) {g : G R} (hg : g ∈ B0) (h : g ∈ T (rho u v w)) : g = 1 := by
  obtain ⟨m, l, rfl⟩ := hg
  have e1 := congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.1 h)
  change !![(m : R), l; 0, 1] * !![0, (u : R); v, w] =
    !![0, (u : R); v, w] * !![(m : R), l; 0, 1] at e1
  have h0 := congrFun (congrFun e1 0) 0
  have h1 := congrFun (congrFun e1 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one, mul_zero, zero_mul, zero_add, mul_one] at h0 h1
  have hl : l = 0 := v.isUnit.mul_right_cancel (by rw [h0, zero_mul])
  have hm : m = 1 := Units.ext (u.isUnit.mul_right_cancel (by
    rw [Units.val_one]
    linear_combination h1 - w * hl))
  rw [hl, hm]
  exact Units.ext (by simp [bor, one_fin_two])

/-- Page 470: `ε` and `μ` in (31) are determined by `(α, β)`. -/
@[montpellier "140-3, 470"]
theorem eps_mu_unique (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) {α β : G R}
    {e e' m m' : Rˣ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1)
    (h : ⁅α, rho u v w⁆ = scal e * ⁅β, sigma u v w⁆ * eps1 ((m : R) - 1))
    (h' : ⁅α, rho u v w⁆ = scal e' * ⁅β, sigma u v w⁆ * eps1 ((m' : R) - 1)) :
    e = e' ∧ m = m' := by
  obtain ⟨⟨g, a, b⟩, ⟨⟨hg, ha, -⟩, h1, -, h3⟩, -⟩ := (solutionsStar_iff u v w _ hs α β he).1 h
  obtain ⟨⟨g', a', b'⟩, ⟨⟨hg', ha', -⟩, h1', -, h3'⟩, -⟩ :=
    (solutionsStar_iff u v w _ hs α β he').1 h'
  have h1 : α = g * a⁻¹ := h1
  have h1' : α = g' * a'⁻¹ := h1'
  have hT : g⁻¹ * g' ∈ T (rho u v w) := by
    rw [show g⁻¹ * g' = a⁻¹ * a' by rw [eq_mul_inv_iff_mul_eq.1 h1 |>.symm,
      eq_mul_inv_iff_mul_eq.1 h1' |>.symm]; group]
    exact mul_mem (inv_mem ha) ha'
  obtain rfl : g = g' := inv_mul_eq_one.1 (B0_inf_T u v w (mul_mem (inv_mem hg) hg') hT)
  obtain rfl : m = m' := Units.ext (sub_left_inj.1 (h3.trans h3'.symm))
  exact ⟨scal_injective (mul_right_cancel (mul_right_cancel (h.symm.trans h'))), rfl⟩

/-- The Théorème of pages 473 and 474, (39) and (40): if `Tr σ = 0`, then `(x, u) ↦ (α, β, f)` is a
bijection of `Sℳ_{ρ,σ}` onto the set of the triples that satisfy (27) and (31). The group structure
on the triples, by transport of structure, is given by `phi_mul`. -/
@[montpellier "140-3, 470", montpellier "140-3, 473", montpellier "140-3, 474"]
theorem phi_bijOn (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) :
    Set.BijOn phi (SM (rho u v w) (sigma u v w) : Set (P R × G R))
      (Sig (rho u v w) (sigma u v w)) := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, ?_⟩
  · obtain ⟨hM, hB, hd⟩ := mem_SM.1 hy
    obtain ⟨⟨ha, hb⟩, h1, h2⟩ := mem_M.1 hM
    refine ⟨⟨?_, ?_, ?_⟩, y.1.2.2.2, y.2.det, hb.1, comm_param u v w hB ha hb⟩
    · change (y.2 * y.1.2.1⁻¹).det ^ 2 = 1
      rw [map_mul, map_inv, mul_pow, inv_pow, ← h2, ← h1, hd, mul_inv_cancel]
    · change (y.2 * y.1.2.2.1⁻¹).det = 1
      rw [map_mul, map_inv, ← h1, hd, mul_inv_cancel]
    · change (y.2 * y.1.1⁻¹).det = 1
      rw [map_mul, map_inv, hd, mul_inv_cancel]
  · obtain ⟨hM, hB, hd⟩ := mem_SM.1 hy
    obtain ⟨hM', hB', hd'⟩ := mem_SM.1 hy'
    obtain ⟨h1, h⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    have ha := (mem_M.1 hM).1.1
    have ha' := (mem_M.1 hM').1.1
    have hT : y.2⁻¹ * y'.2 ∈ T (rho u v w) := by
      rw [show y.2⁻¹ * y'.2 = y.1.2.1⁻¹ * y'.1.2.1 by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, inv_mul_cancel_right]]
      exact mul_mem (inv_mem ha) ha'
    have hu : y.2 = y'.2 := inv_mul_eq_one.1 (B0_inf_T u v w (mul_mem (inv_mem hB) hB') hT)
    rw [hu] at h1 h2 h3
    refine Prod.ext (M_injOn _ _ hM hM' ?_) hu
    exact Prod.ext (inv_injective (mul_left_cancel h3))
      (Prod.ext (inv_injective (mul_left_cancel h1)) (inv_injective (mul_left_cancel h2)))
  · rintro ⟨α, β, f⟩ ⟨⟨h1, h2, h3⟩, e, m, he, h⟩
    obtain ⟨⟨g, a, b⟩, ⟨⟨hg, ha, hb⟩, hα, hβ, -⟩, -⟩ :=
      (solutionsStar_iff u v w _ hs α β he).1 h
    have hα : α = g * a⁻¹ := hα
    have hβ : β = g * b⁻¹ := hβ
    have h1 : α.det ^ 2 = 1 := h1
    have h2 : β.det = 1 := h2
    have h3 : f.det = 1 := h3
    rw [hα, map_mul, map_inv, mul_pow, inv_pow, mul_inv_eq_one] at h1
    rw [hβ, map_mul, map_inv, mul_inv_eq_one] at h2
    have hf : (f⁻¹ * g).det = g.det := by rw [map_mul, map_inv, h3, inv_one, one_mul]
    refine ⟨((f⁻¹ * g, a, b, e), g), mem_SM.2 ⟨mem_M.2 ⟨⟨ha, hb⟩, hf.trans h2, ?_⟩, hg, hf⟩, ?_⟩
    · change b.det ^ 2 = a.det ^ 2
      rw [← h1, h2]
    · refine Prod.ext hα.symm (Prod.ext hβ.symm ?_)
      change g * (f⁻¹ * g)⁻¹ = f
      group

/-- Pages 470 and 471: for `f = 1`, that is `u = U`, the correspondence is between `ℳ[0]` and the
pairs `(α, β)` that satisfy `(det α)² = det β = 1` and the relation of the loops (31). -/
@[montpellier "140-3, 470", montpellier "140-3, 471"]
theorem phi_bijOn_f_one (u v : Rˣ) (w : R) (hs : (sigma u v w).val.trace = 0) :
    Set.BijOn (fun x : P R => (x.1 * x.2.1⁻¹, x.1 * x.2.2.1⁻¹))
      (M (rho u v w) (sigma u v w) ⊓ B0.prod ⊤ : Subgroup (P R))
      {y | (y.1, y.2, 1) ∈ Sig (rho u v w) (sigma u v w)} := by
  have hb := phi_bijOn u v w hs
  have hx {x : P R} (h : x ∈ M (rho u v w) (sigma u v w) ⊓ B0.prod ⊤) :
      (x, x.1) ∈ SM (rho u v w) (sigma u v w) := mem_SM.2 ⟨h.1, h.2.1, rfl⟩
  have hp (x : P R) : phi (x, x.1) = (x.1 * x.2.1⁻¹, x.1 * x.2.2.1⁻¹, 1) :=
    Prod.ext rfl (Prod.ext rfl (mul_inv_cancel _))
  refine ⟨fun x h => (congrArg (· ∈ Sig _ _) (hp x)).mp (hb.mapsTo (hx h)),
    fun x h x' h' e => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := hb.injOn (hx h) (hx h') (by rw [hp, hp, e1, e2])
    exact congrArg Prod.fst this
  · rintro ⟨α, β⟩ h
    obtain ⟨⟨x, g⟩, hy, e⟩ := hb.surjOn h
    obtain ⟨hM, hB, -⟩ := mem_SM.1 hy
    obtain ⟨e1, e⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e
    have hg : g = x.1 := mul_inv_eq_one.1 e3
    subst hg
    exact ⟨x, ⟨hM, hB, trivial⟩, Prod.ext e1 e2⟩

/-! ## Without the condition `Tr σ = 0` -/

/-- `ε Tr σ = Tr σ` for the `ε` of an element of `N'_σ`. -/
lemma trace_of_mem_N {s b : G R} {e : Rˣ} (h : (b, e) ∈ N s) :
    (e : R) * s.val.trace = s.val.trace := by
  have h1 := congrArg (fun g : G R => g.val.trace) h.2
  simp only [scal_val, trace_smul, (coe_conj _ _).1, smul_eq_mul] at h1
  exact h1.symm

/-- Ours: the Théorème of page 473 without hypothesis on `Tr σ`. The image of `Sℳ_{ρ,σ}` is the set
of the triples that satisfy (27), and (31) with an `ε` such that `ε Tr σ = Tr σ`. -/
theorem phi_bijOn_trace (u v : Rˣ) (w : R) :
    Set.BijOn phi (SM (rho u v w) (sigma u v w) : Set (P R × G R))
      {y | (y.1.det ^ 2 = 1 ∧ y.2.1.det = 1 ∧ y.2.2.det = 1) ∧ ∃ e m : Rˣ, e ^ 2 = 1 ∧
        (e : R) * (sigma u v w).val.trace = (sigma u v w).val.trace ∧
        ⁅y.1, rho u v w⁆ = scal e * ⁅y.2.1, sigma u v w⁆ * eps1 ((m : R) - 1)} := by
  refine ⟨fun y hy => ?_, fun y hy y' hy' h => ?_, ?_⟩
  · obtain ⟨hM, hB, hd⟩ := mem_SM.1 hy
    obtain ⟨⟨ha, hb⟩, h1, h2⟩ := mem_M.1 hM
    refine ⟨⟨?_, ?_, ?_⟩, y.1.2.2.2, y.2.det, hb.1, trace_of_mem_N hb,
      comm_param u v w hB ha hb⟩
    · change (y.2 * y.1.2.1⁻¹).det ^ 2 = 1
      rw [map_mul, map_inv, mul_pow, inv_pow, ← h2, ← h1, hd, mul_inv_cancel]
    · change (y.2 * y.1.2.2.1⁻¹).det = 1
      rw [map_mul, map_inv, ← h1, hd, mul_inv_cancel]
    · change (y.2 * y.1.1⁻¹).det = 1
      rw [map_mul, map_inv, hd, mul_inv_cancel]
  · obtain ⟨hM, hB, hd⟩ := mem_SM.1 hy
    obtain ⟨hM', hB', hd'⟩ := mem_SM.1 hy'
    obtain ⟨h1, h⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    have hT : y.2⁻¹ * y'.2 ∈ T (rho u v w) := by
      rw [show y.2⁻¹ * y'.2 = y.1.2.1⁻¹ * y'.1.2.1 by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, inv_mul_cancel_right]]
      exact mul_mem (inv_mem (mem_M.1 hM).1.1) (mem_M.1 hM').1.1
    have hu : y.2 = y'.2 := inv_mul_eq_one.1 (B0_inf_T u v w (mul_mem (inv_mem hB) hB') hT)
    rw [hu] at h1 h2 h3
    refine Prod.ext (M_injOn _ _ hM hM' ?_) hu
    exact Prod.ext (inv_injective (mul_left_cancel h3))
      (Prod.ext (inv_injective (mul_left_cancel h1)) (inv_injective (mul_left_cancel h2)))
  · rintro ⟨α, β, f⟩ ⟨⟨h1, h2, h3⟩, e, m, he, ht, h⟩
    rw [sigma, trace_rho] at ht
    obtain ⟨⟨g, a, b⟩, ⟨⟨hg, ha, hb⟩, hα, hβ, -⟩, -⟩ :=
      (solutions_iff_aux u v w _ α β he ht).1 h
    have hα : α = g * a⁻¹ := hα
    have hβ : β = g * b⁻¹ := hβ
    have h1 : α.det ^ 2 = 1 := h1
    have h2 : β.det = 1 := h2
    have h3 : f.det = 1 := h3
    rw [hα, map_mul, map_inv, mul_pow, inv_pow, mul_inv_eq_one] at h1
    rw [hβ, map_mul, map_inv, mul_inv_eq_one] at h2
    have hf : (f⁻¹ * g).det = g.det := by rw [map_mul, map_inv, h3, inv_one, one_mul]
    refine ⟨((f⁻¹ * g, a, b, e), g), mem_SM.2 ⟨mem_M.2 ⟨⟨ha, hb⟩, hf.trans h2, ?_⟩, hg, hf⟩, ?_⟩
    · change b.det ^ 2 = a.det ^ 2
      rw [← h1, h2]
    · refine Prod.ext hα.symm (Prod.ext hβ.symm ?_)
      change g * (f⁻¹ * g)⁻¹ = f
      group

/-- Page 378 says that the construction can be made without `Tr σ = 0`, with `𝒢_{ρ,σ}` in the place
of `𝒢*_{ρ,σ}`. The Théorème of page 473 for this variant: the part `ε = 1` of `Sℳ_{ρ,σ}` is in
bijection with the triples that satisfy (27) and the relation of the loops with `ε = 1`. -/
@[montpellier "140-3, 378", montpellier "140-3, 473"]
theorem phi_bijOn_one (u v : Rˣ) (w : R) :
    Set.BijOn phi {y | y ∈ SM (rho u v w) (sigma u v w) ∧ y.1.2.2.2 = 1}
      {y | (y.1.det ^ 2 = 1 ∧ y.2.1.det = 1 ∧ y.2.2.det = 1) ∧ ∃ m : Rˣ,
        ⁅y.1, rho u v w⁆ = ⁅y.2.1, sigma u v w⁆ * eps1 ((m : R) - 1)} := by
  have hb := phi_bijOn_trace u v w
  refine ⟨fun y hy => ⟨(hb.mapsTo hy.1).1, y.2.det, ?_⟩,
    fun y hy y' hy' h => hb.injOn hy.1 hy'.1 h, ?_⟩
  · obtain ⟨hM, hB, hd⟩ := mem_SM.1 hy.1
    have h := comm_param u v w hB (mem_M.1 hM).1.1 (mem_M.1 hM).1.2
    rwa [hy.2, map_one, one_mul] at h
  · rintro ⟨α, β, f⟩ ⟨⟨h1, h2, h3⟩, m, h⟩
    obtain ⟨⟨g, a, b⟩, ⟨⟨hg, ha, hb⟩, hα, hβ, -⟩, -⟩ := (solutions_iff u v w _ α β).1 h
    have hα : α = g * a⁻¹ := hα
    have hβ : β = g * b⁻¹ := hβ
    have h1 : α.det ^ 2 = 1 := h1
    have h2 : β.det = 1 := h2
    have h3 : f.det = 1 := h3
    rw [hα, map_mul, map_inv, mul_pow, inv_pow, mul_inv_eq_one] at h1
    rw [hβ, map_mul, map_inv, mul_inv_eq_one] at h2
    have hf : (f⁻¹ * g).det = g.det := by rw [map_mul, map_inv, h3, inv_one, one_mul]
    refine ⟨((f⁻¹ * g, a, b, 1), g),
      ⟨mem_SM.2 ⟨mem_M.2 ⟨⟨ha, mem_N_one.2 hb⟩, hf.trans h2, ?_⟩, hg, hf⟩, rfl⟩, ?_⟩
    · change b.det ^ 2 = a.det ^ 2
      rw [← h1, h2]
    · refine Prod.ext hα.symm (Prod.ext hβ.symm ?_)
      change g * (f⁻¹ * g)⁻¹ = f
      group

/-- Ours: `α = (0 1; 1 0)`. -/
def alphaEx : G R := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [one_fin_two],
  by simp [one_fin_two]⟩

/-- Ours: without the condition `Tr σ = 0`, a solution of (27) and (31) need not come from
`Sℳ_{ρ,σ}`. For `ρ = (0 1; −1 0)`, `σ = (0 −1; 1 1)`, with `Tr σ = 1`, over any commutative ring in
which `2 ≠ 0`, the triple `(α, 1, 1)`, `α = (0 1; 1 0)`, satisfies `[α, ρ] = −1`, which is (31) with
`ε = −1`, `μ = 1`. -/
theorem sig_not_subset (h2 : (2 : R) ≠ 0) :
    ((alphaEx, 1, 1) : G R × G R × G R) ∈ Sig (rho 1 (-1) (0 : R)) (sigma 1 (-1) 0) ∧
      ((alphaEx, 1, 1) : G R × G R × G R) ∉
        phi '' (SM (rho 1 (-1) (0 : R)) (sigma 1 (-1) 0) : Set (P R × G R)) := by
  have hc : ⁅(alphaEx : G R), (rho 1 (-1) 0 : G R)⁆ = scal (-1) := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    simp [alphaEx, rho, scal]
  have hd : (alphaEx : G R).det = -1 := Units.ext (by simp [alphaEx])
  refine ⟨⟨⟨?_, map_one _, map_one _⟩, -1, 1, by simp, ?_⟩, fun hy => ?_⟩
  · change (alphaEx : G R).det ^ 2 = 1
    rw [hd]
    simp
  · change ⁅(alphaEx : G R), (rho 1 (-1) 0 : G R)⁆ = scal (-1) *
      ⁅(1 : G R), (sigma 1 (-1) 0 : G R)⁆ * _
    rw [hc, commutatorElement_one_left, mul_one, Units.val_one, sub_self,
      show (eps1 0 : G R) = 1 from Units.ext (by simp [eps1, one_fin_two]), mul_one]
  · rw [(phi_bijOn_trace 1 (-1) 0).image_eq] at hy
    obtain ⟨-, e, m, -, ht, h⟩ := hy
    have ht : (e : R) * (sigma 1 (-1) (0 : R)).val.trace = (sigma 1 (-1) (0 : R)).val.trace := ht
    rw [sigma, trace_rho, Units.val_one, sub_zero, mul_one] at ht
    obtain rfl : e = 1 := Units.ext ht
    have h : ⁅(alphaEx : G R), (rho 1 (-1) 0 : G R)⁆ =
      scal 1 * ⁅(1 : G R), (sigma 1 (-1) 0 : G R)⁆ * eps1 _ := h
    rw [hc, map_one, commutatorElement_one_left, one_mul, one_mul] at h
    have h0 : (-1 : R) = 1 := by simpa [scal, eps1] using congrArg (fun g : G R => g.val 0 0) h
    exact h2 (by linear_combination -h0)

/-- (25) and (28) of page 384, (34) of page 388: the law of composition. If `(x', u')` and `(x, u)`
give `(α', β', f')` and `(α, β, f)`, their product gives `(u'(α)α', u'(β)β', u'(f)f')`, where
`u'(α) = u'αu'⁻¹`. The multipliers `μ` and the signs `ε` are multiplied. -/
@[montpellier "140-3, 384", montpellier "140-3, 388"]
theorem phi_mul (y' y : P R × G R) :
    phi (y' * y) = (y'.2 * (phi y).1 * y'.2⁻¹ * (phi y').1,
      y'.2 * (phi y).2.1 * y'.2⁻¹ * (phi y').2.1, y'.2 * (phi y).2.2 * y'.2⁻¹ * (phi y').2.2) := by
  have key (g' g a' a : G R) : g' * g * (a' * a)⁻¹ = g' * (g * a⁻¹) * g'⁻¹ * (g' * a'⁻¹) := by
    group
  exact Prod.ext (key _ _ _ _) (Prod.ext (key _ _ _ _) (key _ _ _ _))

/-- (41) of page 474: the translation to the left by the element `(1, l)` of `L₀` corresponds to
`(α, β, f) ↦ (lα, lβ, lf)`. -/
@[montpellier "140-3, 474"]
theorem phi_L0 (l : G R) (y : P R × G R) :
    phi ((1, l) * y) = (l * (phi y).1, l * (phi y).2.1, l * (phi y).2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change l * y.2 * (1 * y.1.2.1)⁻¹ = l * (y.2 * y.1.2.1⁻¹)
    rw [one_mul, mul_assoc]
  · change l * y.2 * (1 * y.1.2.2.1)⁻¹ = l * (y.2 * y.1.2.2.1⁻¹)
    rw [one_mul, mul_assoc]
  · change l * y.2 * (1 * y.1.1)⁻¹ = l * (y.2 * y.1.1⁻¹)
    rw [one_mul, mul_assoc]

end Grothendieck.Folder140_3.SMGroup
