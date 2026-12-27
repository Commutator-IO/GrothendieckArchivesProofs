/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.NumberTheory.Folder78Psi
public import Grothendieck.NumberTheory.Folder78Polygons
import Grothendieck.Attr

/-!
# Folder 78, pages 2, 67–68, 86, 96: generators, the invariant forms, the linear part of `σ₀`

Statements of the « Cours Polygones réguliers » of folder 78 (transcriptions
`transcripts/78/batch-01.fr.tex` to `batch-05.fr.tex`, reading `transcripts/78/78.modern.tex`)
that complete earlier files. Page numbers are those of the archive (our transcription).

## Main results

* `IsRegular.of_generators`, `page2_generators` (p. 2): for the regularity of a polygon
  (`Folder78Flags.IsRegular`) « il suffit de le demander pour des générateurs »: if two
  generators of `Aut(S, ω)` extend to affinities, one of them uniquely, every automorphism
  extends uniquely; and any two of `σ_s`, `σ_a`, `u = σ_a σ_s` generate `Aut(S, ω) ≅ D_n`.
* `page96` (pp. 96–97, § 6): in the universal coordinates, over any commutative ring, the
  polynomials of degree `≤ 2` invariant under `u_α` and `σ₁` are the `a f_α + b`,
  `f_α = x² − x + y² − y − αxy`; `page96_char`: `f_α` is the one vanishing at `s₀` whose
  quadratic part is `1` on the side `s₁ − s₀`.
* `page67` (pp. 67–68, `q₀`): for `α ≠ 2` (`c` the centre), the unique invariant polynomial of
  degree `≤ 2` equal to `1` at `s₀` and `0` at `c` is `q₀(x − c)`, `q₀(v) = (2 − α)(v₁² − αv₁v₂ +
  v₂²)`; it is `1` on every vertex, the side length is `q₀(s₁ − s₀) = 2 − α`, and `q₀` is
  non-degenerate when `α² ≠ 4`.
* `page86` (pp. 86–87, (iv‴), (iv⁗), NB): the linear part `σ₀ᵥ = [[−1, α], [0, 1 + β]]` of `σ₀`
  is, in the proper case `β = 0`, an involution whose fixed vectors form a line (a reflection
  `≠ id`) unless `2 = 0` and `α = 0` (then `σ₀ᵥ = id` and `σ₀` is a translation); in the improper
  case `β ≠ 0`, `σ₀ᵥ = −id` (`σ₀` a point symmetry).

## References

* A. Grothendieck, folder 78 (Montpellier), pp. 2, 67–68, 86–87, 96–97.
-/

@[expose] public section

namespace Grothendieck.Folder78Complements

open Equiv Grothendieck.Folder78Flags Grothendieck.Folder78Psi

/-! ### Page 2: it suffices to ask for generators -/

section Generators

variable {k V P S : Type*} [Field k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  {φ : S → P} {u : Perm S}

/-- The permutations of `S` that extend to an affinity form a subgroup. -/
def extendable (φ : S → P) : Subgroup (Perm S) where
  carrier := {g | ∃ a : P ≃ᵃ[k] P, ∀ s, a (φ s) = φ (g s)}
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun s => by rw [Folder78Programme.aff_mul_apply, hb, ha]; rfl⟩
  one_mem' := ⟨1, fun s => rfl⟩
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, fun s => ?_⟩
    have := ha (g⁻¹ s)
    rw [show g (g⁻¹ s) = s from g.apply_symm_apply s] at this
    rw [← this]
    exact a.symm_apply_apply _

/-- **Page 2.** « Il suffit de le demander pour des générateurs »: if `g₁`, `g₂` generate
`Aut(S, ω)` and extend to affinities, `g₁` uniquely, then every automorphism extends uniquely. -/
@[montpellier "78, 2"]
theorem IsRegular.of_generators (hplane : Module.finrank k V = 2) (hinj : Function.Injective φ)
    (hcirc : IsCircular u) (htwo : u⁻¹ ≠ u) {g₁ g₂ : Perm S}
    (hgen : Subgroup.closure {g₁, g₂} = autSub u)
    (h₁ : ∃! a : P ≃ᵃ[k] P, ∀ s, a (φ s) = φ (g₁ s))
    (h₂ : ∃ a : P ≃ᵃ[k] P, ∀ s, a (φ s) = φ (g₂ s)) : IsRegular k φ u := by
  refine ⟨hplane, hinj, hcirc, htwo, fun g hg => ?_⟩
  have hle : autSub u ≤ extendable (k := k) φ := by
    rw [← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact h₁.exists
    · exact h₂
  obtain ⟨a, ha⟩ := hle (mem_autSub.2 hg)
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨a₁, ha₁, hu₁⟩ := h₁
  have hc : ∀ s, (b⁻¹ * a) (φ s) = φ s := fun s => by
    rw [Folder78Programme.aff_mul_apply, ha, ← hb]
    exact b.symm_apply_apply _
  have : b⁻¹ * a * a₁ = a₁ := hu₁ _ fun s => by
    rw [Folder78Programme.aff_mul_apply, ha₁, hc]
  exact inv_mul_eq_one.1 (mul_eq_right.1 this)

open DihedralGroup in
/-- A subgroup of `D_n` containing `r 1` and `sr 0` is everything. -/
theorem eq_top_of_mem {n : ℕ} {H : Subgroup (DihedralGroup n)} (hr : r 1 ∈ H) (hs : sr 0 ∈ H) :
    H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hri : ∀ i : ZMod n, r i ∈ H := fun i => by
    rw [← ZMod.intCast_zmod_cast i, ← r_one_zpow]
    exact H.zpow_mem hr _
  rcases g with i | i
  · exact hri i
  · have := H.mul_mem hs (hri i)
    rwa [sr_mul_r, zero_add] at this

open DihedralGroup in
/-- **Page 2.** Any two of `σ_s = sr 0`, `σ_a = sr (−1)` and `u = σ_a σ_s = r 1` generate `D_n`. -/
theorem dihedral_generators (n : ℕ) :
    sr (-1) * sr 0 = (r 1 : DihedralGroup n) ∧
      Subgroup.closure {r 1, sr 0} = (⊤ : Subgroup (DihedralGroup n)) ∧
      Subgroup.closure {sr 0, sr (-1)} = (⊤ : Subgroup (DihedralGroup n)) ∧
      Subgroup.closure {sr (-1), r 1} = (⊤ : Subgroup (DihedralGroup n)) := by
  have e : sr (-1) * sr 0 = (r 1 : DihedralGroup n) := by rw [sr_mul_sr, sub_neg_eq_add, zero_add]
  have m1 : ∀ a b : DihedralGroup n, a ∈ Subgroup.closure {a, b} := fun a b =>
    Subgroup.subset_closure (Set.mem_insert _ _)
  have m2 : ∀ a b : DihedralGroup n, b ∈ Subgroup.closure {a, b} := fun a b =>
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  refine ⟨e, eq_top_of_mem (m1 _ _) (m2 _ _), eq_top_of_mem ?_ (m1 _ _), eq_top_of_mem (m2 _ _) ?_⟩
  · rw [← e]
    exact Subgroup.mul_mem _ (m2 _ _) (m1 _ _)
  · have : sr (-1) * r 1 = (sr 0 : DihedralGroup n) := by rw [sr_mul_r, neg_add_cancel]
    rw [← this]
    exact Subgroup.mul_mem _ (m1 _ _) (m2 _ _)

variable [Finite S] {σ : Perm S}

/-- **Page 2.** For a polygon `(S, ω)` with a vertex `s`, `σ_s` the symmetry fixing `s` and
`σ_a = u σ_s` the symmetry in the side `{s, u s}`, any two of `σ_s`, `σ_a`, `u` generate
`Aut(S, ω)`. -/
@[montpellier "78, 2"]
theorem page2_generators (hu : IsCircular u) (h2 : u⁻¹ ≠ u) {s : S} (hσs : σ s = s)
    (hσu : σ * u = u⁻¹ * σ) (hσσ : σ * σ = 1) :
    Subgroup.closure {u, σ} = autSub u ∧ Subgroup.closure {σ, u * σ} = autSub u ∧
      Subgroup.closure {u * σ, u} = autSub u := by
  set f : DihedralGroup (Nat.card S) →* Perm S :=
    (autSub u).subtype.comp (autEquiv hu h2 hσs hσu hσσ).toMonoidHom
  have hr : f (DihedralGroup.r 1) = u := by
    have := autEquiv_r hu h2 hσs hσu hσσ 1
    rwa [Int.cast_one, zpow_one] at this
  have hs : f (DihedralGroup.sr 0) = σ := by
    have := autEquiv_sr hu h2 hσs hσu hσσ 0
    rwa [Int.cast_zero, zpow_zero, mul_one] at this
  have hsa : f (DihedralGroup.sr (-1)) = u * σ := by
    rw [show (DihedralGroup.sr (-1) : DihedralGroup (Nat.card S)) =
      DihedralGroup.r 1 * DihedralGroup.sr 0 by rw [DihedralGroup.r_mul_sr, zero_sub], map_mul,
      hr, hs]
  have hrange : (⊤ : Subgroup (DihedralGroup (Nat.card S))).map f = autSub u := by
    ext x
    refine ⟨fun ⟨d, _, hd⟩ => by rw [← hd]; exact (autEquiv hu h2 hσs hσu hσσ d).property,
      fun hx => ?_⟩
    exact ⟨(autEquiv hu h2 hσs hσu hσσ).symm ⟨x, hx⟩, trivial, by
      simp only [f, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, Subgroup.coe_subtype]⟩
  have key : ∀ a b, Subgroup.closure {a, b} = (⊤ : Subgroup (DihedralGroup (Nat.card S))) →
      Subgroup.closure {f a, f b} = autSub u := fun a b h => by
    rw [← hrange, ← h, MonoidHom.map_closure, Set.image_pair]
  obtain ⟨-, g1, g2, g3⟩ := dihedral_generators (Nat.card S)
  refine ⟨?_, ?_, ?_⟩
  · have := key _ _ g1
    rwa [hr, hs] at this
  · have := key _ _ g2
    rwa [hs, hsa] at this
  · have := key _ _ g3
    rwa [hsa, hr] at this

end Generators

/-! ### Pages 96–97 and 67–68: the invariant polynomials of degree `≤ 2` -/

section Invariants

open MvPolynomial Grothendieck.Folder78

variable {k : Type*} [CommRing k]

/-- `F ↦ F ∘ u_α`, `u_α (x, y) = (1 − y + αx, x)`. -/
noncomputable def pullU (α : k) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![1 - X 1 + C α * X 0, X 0]

/-- `F ↦ F ∘ σ₁`, `σ₁ (x, y) = (y, x)`. -/
noncomputable def pullS : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval ![X 1, X 0]

/-- The polynomial `a x² + b xy + c y² + d x + e y + g` of degree `≤ 2`. -/
noncomputable def quad (a b c d e g : k) : MvPolynomial (Fin 2) k :=
  C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C g

/-- `f_α = x² − x + y² − y − αxy`, as a polynomial. -/
noncomputable def fP (α : k) : MvPolynomial (Fin 2) k :=
  X 0 ^ 2 - X 0 + X 1 ^ 2 - X 1 - C α * X 0 * X 1

theorem eval_fP (α : k) (q : k × k) : eval ![q.1, q.2] (fP α) = fα α q := by
  simp only [fP, fα, map_sub, map_add, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem quad_eq_zero {a b c d e g : k} (h : quad a b c d e g = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ g = 0 := by
  have h1 := congrArg (fun F : MvPolynomial (Fin 2) k => F.coeff (Finsupp.single 0 2)) h
  have h2 := congrArg (fun F : MvPolynomial (Fin 2) k =>
    F.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
  have h3 := congrArg (fun F : MvPolynomial (Fin 2) k => F.coeff (Finsupp.single 1 2)) h
  have h4 := congrArg (fun F : MvPolynomial (Fin 2) k => F.coeff (Finsupp.single 0 1)) h
  have h5 := congrArg (fun F : MvPolynomial (Fin 2) k => F.coeff (Finsupp.single 1 1)) h
  have h6 := congrArg (fun F : MvPolynomial (Fin 2) k => F.coeff 0) h
  simp only [quad, Fin.isValue, X_pow_eq_monomial, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
    Pi.add_apply, coeff_C_mul, coeff_monomial, ↓reduceIte, mul_one, coeff_X_mul', ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, Finsupp.support_single, Finset.mem_singleton, coeff_X,
    Finsupp.ext_iff, Finsupp.coe_tsub, Pi.sub_apply, Fin.forall_fin_two, zero_ne_one,
    Finsupp.single_eq_of_ne, Finsupp.single_eq_same, Nat.add_one_sub_one, one_ne_zero, tsub_self,
    and_self, mul_zero, add_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, and_true, coeff_C,
    Finsupp.coe_zero, Pi.zero_apply, AddMonoidAlgebra.coeff_zero, OfNat.ofNat_ne_one, zero_add,
    coeff_mul_X, left_eq_add, and_false, Finsupp.support_zero, Finset.notMem_empty]
    at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem pullS_quad (a b c d e g : k) :
    pullS (quad a b c d e g) - quad a b c d e g = quad (c - a) 0 (a - c) (e - d) (d - e) 0 := by
  simp only [pullS, quad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
  ring

theorem pullU_quad (α a b c d e g : k) :
    pullU α (quad a b c d e g) - quad a b c d e g =
      quad (a * α ^ 2 + b * α + c - a) (-2 * a * α - 2 * b) (a - c)
        (2 * a * α + b + d * α + e - d) (-2 * a - d - e) (a + d) := by
  simp only [pullU, quad, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, aeval_X,
    aeval_C, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem pullU_C (α l : k) : pullU α (C l) = C l := by
  rw [pullU, aeval_C, algebraMap_eq]

theorem pullS_C (l : k) : pullS (C l : MvPolynomial (Fin 2) k) = C l := by
  rw [pullS, aeval_C, algebraMap_eq]

theorem pullU_fP (α : k) : pullU α (fP α) = fP α := by
  simp only [pullU, fP, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem pullS_fP (α : k) : pullS (fP α) = fP α := by
  simp only [pullS, fP, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Pages 96–97, § 6.** Over any commutative ring, a polynomial of degree `≤ 2` is invariant
under `u_α` and `σ₁` (so under `G = ⟨u_α, σ₁⟩`) iff it is `a f_α + b`. -/
@[montpellier "78, 96"]
theorem page96 (α a b c d e g : k) :
    (pullU α (quad a b c d e g) = quad a b c d e g ∧ pullS (quad a b c d e g) = quad a b c d e g)
      ↔ ∃ l m : k, quad a b c d e g = C l * fP α + C m := by
  constructor
  · rintro ⟨hU, hS⟩
    have eS := pullS_quad a b c d e g
    have eU := pullU_quad α a b c d e g
    rw [hS, sub_self] at eS
    rw [hU, sub_self] at eU
    obtain ⟨h1, -, -, h4, -, -⟩ := quad_eq_zero eS.symm
    obtain ⟨-, -, -, h4', -, h6'⟩ := quad_eq_zero eU.symm
    have hc : c = a := by linear_combination h1
    have hd : d = -a := by linear_combination h6'
    have he : e = -a := by linear_combination h4 + h6'
    have hb : b = -(a * α) := by linear_combination h4' - α * h6' - h4
    refine ⟨a, g, ?_⟩
    rw [hb, hc, hd, he]
    simp only [quad, fP, map_neg, map_mul]
    ring
  · rintro ⟨l, m, h⟩
    rw [h]
    simp only [map_add, map_mul, pullU_fP, pullS_fP, pullU_C, pullS_C, and_self]

/-- **Pages 96–97, § 6.** `f_α` is characterised among the invariant polynomials of degree
`≤ 2` by a) vanishing on `S` (at `s₀` suffices) and b) `f₀(s₁ − s₀) = 1`, `f₀` its quadratic part
(here the coefficient of `x²`). -/
@[montpellier "78, 96"]
theorem page96_char (α a b c d e g : k) (hU : pullU α (quad a b c d e g) = quad a b c d e g)
    (hS : pullS (quad a b c d e g) = quad a b c d e g)
    (h0 : eval ![0, 0] (quad a b c d e g) = 0) (h1 : a = 1) : quad a b c d e g = fP α := by
  obtain ⟨l, m, h⟩ := (page96 α a b c d e g).1 ⟨hU, hS⟩
  have hx := quad_eq_zero (show quad (a - l) (b + l * α) (c - l) (d + l) (e + l) (g - m) = 0 by
    rw [show quad (a - l) (b + l * α) (c - l) (d + l) (e + l) (g - m) =
      quad a b c d e g - (C l * fP α + C m) by
        simp only [quad, fP, map_sub, map_add, map_mul]; ring, h, sub_self])
  have hg : g = 0 := by simpa [quad] using h0
  rw [h, show l = 1 by linear_combination h1 - hx.1, show m = 0 by
    linear_combination hg - hx.2.2.2.2.2, map_one, one_mul, map_zero, add_zero]

/-- **Pages 67–68, `q₀`.** For `α ≠ 2`, with `c = (2 − α)⁻¹` the centre, let
`Q = (2 − α) f_α + 1`. Then `Q(c + v) = q₀(v) = (2 − α)(v₁² − αv₁v₂ + v₂²)`; `Q = 1` on every
vertex, so the side length is `q₀(s₁ − s₀) = 2 − α`; `Q` is the only invariant polynomial of
degree `≤ 2` with `Q(s₀) = 1` and `Q(c) = 0`; and `q₀` is non-degenerate when `α² ≠ 4`. -/
@[montpellier "78, 67"]
theorem page67 {K : Type*} [Field K] {α : K} (hα : α ≠ 2) :
    (∀ v : K × K, eval ![(2 - α)⁻¹ + v.1, (2 - α)⁻¹ + v.2] (C (2 - α) * fP α + 1) =
      (2 - α) * (v.1 ^ 2 - α * v.1 * v.2 + v.2 ^ 2)) ∧
    (∀ n : ℤ, eval ![(s α n).1, (s α n).2] (C (2 - α) * fP α + 1) = 1) ∧
    (∀ a b c d e g : K, pullU α (quad a b c d e g) = quad a b c d e g →
      pullS (quad a b c d e g) = quad a b c d e g → eval ![0, 0] (quad a b c d e g) = 1 →
      eval ![(2 - α)⁻¹, (2 - α)⁻¹] (quad a b c d e g) = 0 →
      quad a b c d e g = C (2 - α) * fP α + 1) ∧
    (α ^ 2 ≠ 4 → ∀ v : K × K, (∀ w : K × K,
      2 * v.1 * w.1 - α * (v.1 * w.2 + v.2 * w.1) + 2 * v.2 * w.2 = 0) → v = 0) := by
  have h2 : (2 : K) - α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  have hz : (2 - α) * (2 - α)⁻¹ = 1 := mul_inv_cancel₀ h2
  refine ⟨fun v => ?_, fun n => ?_, fun a b c d e g hU hS h0 hc => ?_, fun h4 v hv => ?_⟩
  · simp only [fP, map_add, map_sub, map_mul, map_pow, map_one, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((2 - α) * (v.1 + v.2) + ((2 - α) * (2 - α)⁻¹ - 1)) * hz
  · rw [map_add, map_mul, eval_C, eval_fP, (conic_invariant α).2 n, mul_zero, zero_add, map_one]
  · obtain ⟨l, m, h⟩ := (page96 α a b c d e g).1 ⟨hU, hS⟩
    rw [h] at h0 hc ⊢
    simp only [fP, map_add, map_sub, map_mul, map_pow, eval_X, eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 hc
    have hm : m = 1 := by linear_combination h0
    subst hm
    have hl : l = 2 - α := by
      linear_combination -(2 - α) * hc + l * ((2 - α) * (2 - α)⁻¹ - 1) * hz
    rw [hl, map_one]
  · have e1 := hv (1, 0)
    have e2 := hv (0, 1)
    simp only [mul_one, mul_zero, add_zero, zero_add] at e1 e2
    have hd : (4 - α ^ 2) ≠ 0 := fun h => h4 (by linear_combination -h)
    have x1 : v.1 = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination 2 * e1 + α * e2
    have x2 : v.2 = 0 := by
      apply mul_left_cancel₀ hd
      linear_combination α * e1 + 2 * e2
    exact Prod.ext x1 x2

end Invariants

/-! ### Pages 86–87: the linear part of `σ₀` -/

section Linear

open Grothendieck.Folder78Polygons

variable {K : Type*} [Field K]

/-- The linear part `σ₀ᵥ (x, y) = (−x + αy, (1 + β)y)` of `σ₀`. -/
def lin0 (α β : K) (v : K × K) : K × K := (-v.1 + α * v.2, (1 + β) * v.2)

theorem σ0_add (α β : K) (q v : K × K) : σ0 α β (q + v) = σ0 α β q + lin0 α β v := by
  simp only [σ0, lin0, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> ring

/-- **Pages 86–87, (iv‴), (iv⁗), NB.** Under (22) (`αβ = 0`, `β(β + 2) = 0`): in the proper case
`β = 0`, `σ₀ᵥ` is an involution, and its fixed vectors form a line (a reflection `≠ id`) unless
`2 = 0` and `α = 0`, where `σ₀ᵥ = id` (`σ₀` is then a translation, `σ₀_translation`); in the
improper case `β ≠ 0`, `σ₀ᵥ = −id`, `σ₀` is a point symmetry. -/
@[montpellier "78, 86"]
theorem page86 {α β : K} (h22 : α * β = 0 ∧ β * (β + 2) = 0) :
    (β = 0 → (∀ v, lin0 α β (lin0 α β v) = v) ∧
      ((∃ w : K × K, w ≠ 0 ∧ ∀ v, lin0 α β v = v ↔ ∃ t : K, v = t • w) ↔
        ¬ ((2 : K) = 0 ∧ α = 0)) ∧
      ((2 : K) = 0 ∧ α = 0 → ∀ v, lin0 α β v = v)) ∧
    (β ≠ 0 → ∀ v, lin0 α β v = -v) := by
  refine ⟨fun hβ => ?_, fun hβ v => ?_⟩
  · subst hβ
    have fix : ∀ v : K × K, lin0 α 0 v = v ↔ 2 * v.1 = α * v.2 := fun v => by
      simp only [lin0, add_zero, one_mul, Prod.ext_iff, and_true]
      constructor <;> intro h <;> linear_combination -h
    refine ⟨fun v => Prod.ext (by simp only [lin0]; ring) (by simp only [lin0]; ring), ⟨?_, ?_⟩,
      fun ⟨h2, hα⟩ v => (fix v).2 (by rw [h2, hα]; ring)⟩
    · rintro ⟨w, hw, h⟩ ⟨h2, hα⟩
      have a1 := (h (1, 0)).1 ((fix _).2 (by simp [h2, hα]))
      have a2 := (h (0, 1)).1 ((fix _).2 (by simp [h2, hα]))
      obtain ⟨t, ht⟩ := a1
      obtain ⟨t', ht'⟩ := a2
      simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht ht'
      by_cases ht0 : t = 0
      · rw [ht0, zero_mul] at ht
        exact one_ne_zero ht.1
      · have hw2 : w.2 = 0 := by
          have := ht.2
          rw [eq_comm, mul_eq_zero] at this
          exact this.resolve_left ht0
        rw [hw2, mul_zero] at ht'
        exact one_ne_zero ht'.2
    · intro hn
      by_cases h2 : (2 : K) = 0
      · have hα : α ≠ 0 := fun h => hn ⟨h2, h⟩
        refine ⟨(1, 0), by simp, fun v => ?_⟩
        rw [fix, h2, zero_mul, eq_comm, mul_eq_zero, or_iff_right hα]
        constructor
        · intro h
          exact ⟨v.1, Prod.ext (by simp) (by simp [h])⟩
        · rintro ⟨t, rfl⟩
          simp
      · refine ⟨(α, 2), fun h => h2 (congrArg Prod.snd h), fun v => ?_⟩
        rw [fix]
        constructor
        · intro h
          refine ⟨v.2 / 2, Prod.ext ?_ ?_⟩
          · simp only [Prod.smul_fst, smul_eq_mul]
            field_simp
            linear_combination h
          · simp only [Prod.smul_snd, smul_eq_mul]
            field_simp
        · rintro ⟨t, rfl⟩
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
  · have hβ2 : β = -2 := by
      have := h22.2
      rw [mul_eq_zero, or_iff_right hβ] at this
      linear_combination this
    have h2 : (2 : K) ≠ 0 := fun h => hβ (by rw [hβ2, h, neg_zero])
    have hα : α = 0 := by
      have := h22.1
      rw [hβ2, mul_neg, neg_eq_zero, mul_eq_zero, or_iff_left h2] at this
      exact this
    simp only [lin0, hα, hβ2, zero_mul, add_zero]
    refine Prod.ext rfl ?_
    simp only [Prod.snd_neg]
    ring

end Linear

end Grothendieck.Folder78Complements
