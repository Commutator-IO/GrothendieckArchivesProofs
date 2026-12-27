/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16HodgeAlgebras
public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
import Grothendieck.Attr

/-!
# Folder 16, page 28: the example `χ = φ²`, `α = id`, `W̃ = Λ²V`

Issue #353, A5. Page 28: « Ex. Prenons `χ'` non dégénérée, `α = id`, i.e. `W̃ = Λ²V`. Alors un
choix convenable de `ξ ∈ W̃ = Λ²V` donne n'importe quelle `φ` voulue, à un facteur scalaire »,
after « `φ : Λ²V → k` non dégénérée … `χ = φ²` ». The issue makes it explicit: `V` symplectic of
dimension `2g` with form `ω₀` and symplectic basis `(eᵢ, fᵢ)`, `g(g-1)` invertible,
`W̃ = Λ²V` (Mathlib's `⋀[k]^2 V`), `α(x, y) = x ∧ y`, `ξ = ∑ eᵢ ∧ fᵢ` and
`χ(x,y,z,t) = (ω₀(x,y)ω₀(z,t) - ω₀(x,z)ω₀(y,t) + ω₀(x,t)ω₀(y,z)) / (g(g-1))`.

Here `ω₀` is the form for which a given basis `(eᵢ, fᵢ)` is symplectic
(`ω₀(x, y) = ∑ᵢ eᵢ*(x) fᵢ*(y) - fᵢ*(x) eᵢ*(y)`); every symplectic space has such a basis. `Q̃` is
`(K ⊗ K - B₂) / (g(g-1))`, where `B₂` is the form induced by `ω₀` on `Λ²V` (Mathlib's
`LinearMap.BilinForm.exteriorPower`, `B₂(x∧y, z∧t) = ω₀(x,z)ω₀(y,t) - ω₀(y,z)ω₀(x,t)`) and
`K = B₂(ξ, -)`, so that `K(x∧y) = ω₀(x,y)` (`K_α`) and `Q̃(x∧y, z∧t) = χ(x,y,z,t)` (`Q_α`).

## Main results

* `exemple_page_28`: these are Hodge data; the algebra is associative (`χ` is alternating),
  satisfies Poincaré duality (`Q̃` is non-degenerate), `ω = ω₀/g`, and `ξ` is Lefschetz.
* `Q_bloc`: the block of the `eᵢ ∧ fᵢ` is `(J - I)/(g(g-1))`; `Q_ξ_ξ`: `Q̃(ξ, ξ) = 1`.

## Where the Lean differs from the page and from the issue

The page gives no constants; the normalisation `1/(g(g-1))` (which makes `Q̃(ξ,ξ) = 1`, as page 26
asks) and the choice `ξ = ∑ eᵢ ∧ fᵢ` are the issue's. `χ` is `φ²` up to a scalar:
`(ω₀ ∧ ω₀)(x,y,z,t) = 2(ω₀(x,y)ω₀(z,t) - ω₀(x,z)ω₀(y,t) + ω₀(x,t)ω₀(y,z))`. Non-degeneracy of
`Q̃` is proved without the block computation: if `Q̃(u, -) = 0` then `u = K(u)ξ` (`B₂` is
non-degenerate) and `K(u) = gK(u)`, so `u = 0`. Every constant of the issue was checked against
these computations; none needed a correction.

## Not formalised

The endomorphism `u` of `Λ²V` defined by `φ̌^{(2)}` and the question of page 28 on its orbits
(an interrupted sketch); the statement « any `φ` » (only `ω₀` itself is reached, by one `ξ`).

## References

* A. Grothendieck, Folder 16, p. 28 (transcription `transcripts/16/batch-02.fr.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder16.ExempleHodge

open exteriorPower

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {g : ℕ}
  (b : Module.Basis (Fin g ⊕ Fin g) k V)

/-- `eᵢ`. -/
noncomputable def e (i : Fin g) : V := b (Sum.inl i)

/-- `fᵢ`. -/
noncomputable def f (i : Fin g) : V := b (Sum.inr i)

/-- The symplectic form `ω₀` for which `(eᵢ, fᵢ)` is a symplectic basis. -/
noncomputable def ω₀ : LinearMap.BilinForm k V :=
  ∑ i, ((b.coord (Sum.inl i)).smulRight (b.coord (Sum.inr i)) -
    (b.coord (Sum.inr i)).smulRight (b.coord (Sum.inl i)))

theorem ω₀_apply (x y : V) : ω₀ b x y = ∑ i, (b.coord (Sum.inl i) x * b.coord (Sum.inr i) y -
    b.coord (Sum.inr i) x * b.coord (Sum.inl i) y) := by
  simp [ω₀, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem ω₀_e (i : Fin g) (y : V) : ω₀ b (e b i) y = b.coord (Sum.inr i) y := by
  simp [ω₀_apply, e, Finsupp.single_apply]

theorem ω₀_f (i : Fin g) (y : V) : ω₀ b (f b i) y = -b.coord (Sum.inl i) y := by
  simp [ω₀_apply, f, Finsupp.single_apply]

theorem ω₀_e_right (i : Fin g) (x : V) : ω₀ b x (e b i) = -b.coord (Sum.inr i) x := by
  simp [ω₀_apply, e, Finsupp.single_apply]

theorem ω₀_f_right (i : Fin g) (x : V) : ω₀ b x (f b i) = b.coord (Sum.inl i) x := by
  simp [ω₀_apply, f, Finsupp.single_apply]

theorem ω₀_anti (x y : V) : ω₀ b y x = -ω₀ b x y := by
  rw [ω₀_apply, ω₀_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ω₀_self (x : V) : ω₀ b x x = 0 := by
  rw [ω₀_apply]
  exact Finset.sum_eq_zero fun _ _ => by ring

theorem ω₀_separating (x : V) (hx : ∀ y, ω₀ b x y = 0) : x = 0 := by
  refine (b.forall_coord_eq_zero_iff).1 fun p => ?_
  rcases p with i | i
  · rw [← ω₀_f_right]; exact hx _
  · rw [← neg_eq_zero, ← ω₀_e_right]; exact hx _

/-- The completeness of the symplectic basis:
`∑ᵢ ω₀(eᵢ,z)ω₀(fᵢ,t) - ω₀(fᵢ,z)ω₀(eᵢ,t) = ω₀(z,t)`. -/
theorem somme_symplectique (z t : V) :
    ∑ i, (ω₀ b (e b i) z * ω₀ b (f b i) t - ω₀ b (f b i) z * ω₀ b (e b i) t) = ω₀ b z t := by
  rw [ω₀_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [ω₀_e, ω₀_f, ω₀_f, ω₀_e]; ring

theorem coe_ιMulti_two (x y : V) : ((ιMulti k 2 ![x, y] : ⋀[k]^2 V) : ExteriorAlgebra k V) =
    ExteriorAlgebra.ι k x * ExteriorAlgebra.ι k y := by
  simp [ExteriorAlgebra.ιMulti_apply]

/-- `α(x, y) = x ∧ y ∈ Λ²V` (« `α = id` »). -/
noncomputable def α : V →ₗ[k] V →ₗ[k] ⋀[k]^2 V :=
  LinearMap.mk₂ k (fun x y => ιMulti k 2 ![x, y])
    (fun x x' y => Subtype.ext (by simp only [Submodule.coe_add, coe_ιMulti_two, map_add, add_mul]))
    (fun c x y => Subtype.ext (by
      simp only [Submodule.coe_smul, coe_ιMulti_two, map_smul, smul_mul_assoc]))
    (fun x y y' => Subtype.ext (by simp only [Submodule.coe_add, coe_ιMulti_two, map_add, mul_add]))
    (fun c x y => Subtype.ext (by
      simp only [Submodule.coe_smul, coe_ιMulti_two, map_smul, mul_smul_comm]))

theorem α_apply (x y : V) : α x y = ιMulti k 2 ![x, y] := rfl

theorem α_self (x : V) : (α x x : ⋀[k]^2 V) = 0 :=
  (ιMulti k 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

/-- The form `B₂` induced by `ω₀` on `Λ²V`. -/
noncomputable def B₂ : LinearMap.BilinForm k (⋀[k]^2 V) := (ω₀ b).exteriorPower 2

theorem B₂_α (x y z t : V) :
    B₂ b (α x y) (α z t) = ω₀ b x z * ω₀ b y t - ω₀ b y z * ω₀ b x t := by
  simp [B₂, α_apply, Matrix.det_fin_two]

theorem B₂_symm (u w : ⋀[k]^2 V) : B₂ b u w = B₂ b w u := by
  have h : B₂ b = LinearMap.flip (B₂ b) := by
    ext v w
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.flip_apply, B₂,
      LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply]
    rw [ω₀_anti b (w 0) (v 0), ω₀_anti b (w 1) (v 1), ω₀_anti b (w 0) (v 1),
      ω₀_anti b (w 1) (v 0)]
    ring
  exact LinearMap.congr_fun₂ h u w

/-- `ξ = ∑ eᵢ ∧ fᵢ`. -/
noncomputable def ξ : ⋀[k]^2 V := ∑ i, α (e b i) (f b i)

/-- `K = B₂(ξ, -)`, the contraction with `ω₀`. -/
noncomputable def K : Module.Dual k (⋀[k]^2 V) := B₂ b (ξ b)

theorem K_α (z t : V) : K b (α z t) = ω₀ b z t := by
  simp only [K, ξ, map_sum, LinearMap.sum_apply, B₂_α]
  exact somme_symplectique b z t

theorem ω₀_e_f (i : Fin g) : ω₀ b (e b i) (f b i) = 1 := by
  simp [ω₀_e, f]

theorem K_ξ : K b (ξ b) = g := by
  simp only [ξ, map_sum, K_α, ω₀_e_f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, _root_.mul_one]

variable (hg : (g : k) * (g - 1) ≠ 0)

/-- `Q̃ = (K ⊗ K - B₂)/(g(g-1))`. -/
noncomputable def Q : LinearMap.BilinForm k (⋀[k]^2 V) :=
  ((g : k) * (g - 1))⁻¹ • (LinearMap.smulRight (K b) (K b) - B₂ b)

theorem Q_apply (u w : ⋀[k]^2 V) :
    Q b u w = ((g : k) * (g - 1))⁻¹ * (K b u * K b w - B₂ b u w) := by
  simp [Q, LinearMap.smulRight_apply]

/-- The form `χ` of the issue. -/
noncomputable def chi (x y z t : V) : k :=
  ((g : k) * (g - 1))⁻¹ *
    (ω₀ b x y * ω₀ b z t - ω₀ b x z * ω₀ b y t + ω₀ b x t * ω₀ b y z)

/-- **`Q̃(x∧y, z∧t) = χ(x,y,z,t)`**: `Q̃` is the form `χ'` defined by `χ`. -/
theorem Q_α (x y z t : V) : Q b (α x y) (α z t) = chi b x y z t := by
  rw [Q_apply, K_α, K_α, B₂_α, chi]
  ring

theorem Q_symm (u w : ⋀[k]^2 V) : Q b u w = Q b w u := by
  rw [Q_apply, Q_apply, B₂_symm b u w, mul_comm (K b u)]

include hg in
theorem g_ne_zero : (g : k) ≠ 0 := left_ne_zero_of_mul hg

include hg in
theorem g_sub_one_ne_zero : (g : k) - 1 ≠ 0 := right_ne_zero_of_mul hg

include hg in
/-- **`Q̃(ξ, ξ) = 1`.** -/
theorem Q_ξ_ξ : Q b (ξ b) (ξ b) = 1 := by
  have hB : B₂ b (ξ b) (ξ b) = g := K_ξ b
  rw [Q_apply, K_ξ, hB, show (g : k) * g - g = g * (g - 1) by ring, inv_mul_cancel₀ hg]

/-- **The block of the `eᵢ ∧ fᵢ` is `(J - I)/(g(g-1))`.** -/
theorem Q_bloc (i j : Fin g) :
    Q b (α (e b i) (f b i)) (α (e b j) (f b j)) =
      (if i = j then 0 else 1) / ((g : k) * (g - 1)) := by
  rw [Q_α, chi]
  simp only [ω₀_e, ω₀_f]
  by_cases h : i = j
  · subst h; simp [e, f]
  · simp [e, f, h, div_eq_inv_mul]

/-- The Hodge data of page 28 (issue A5). -/
noncomputable def donnees : DonneesHodgeTilde k V (⋀[k]^2 V) where
  Q := Q b
  α := α
  ξ := ξ b
  Q_symm := Q_symm b
  α_alt := α_self
  Q_ξ := Q_ξ_ξ b hg

theorem donnees_chi (x y z t : V) : (donnees b hg).chi x y z t = chi b x y z t := Q_α b x y z t

theorem chiAlterne : (donnees b hg).ChiAlterne := by
  intro x y z t
  simp only [donnees_chi, chi]
  have a := ω₀_anti b
  have s := ω₀_self b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s]; ring
  · rw [s]; ring
  · rw [s]; ring
  · rw [s, a x y]; ring
  · rw [s, a x z, a x y]; ring
  · rw [s, a y z]; ring

include hg in
theorem ω_eq (x y : V) : (donnees b hg).ω x y = ω₀ b x y / g := by
  rw [DonneesHodgeTilde.ω_apply]
  change Q b (α x y) (ξ b) = _
  rw [Q_apply, K_α, K_ξ, B₂_symm, show B₂ b (ξ b) (α x y) = K b (α x y) from rfl, K_α]
  have := g_ne_zero hg
  have := g_sub_one_ne_zero hg
  field_simp

include hg in
theorem Q_nondegenerate : (Q b).Nondegenerate := by
  have : FiniteDimensional k V := Module.Finite.of_basis b
  rw [nondegenerate_iff_of_symm _ (Q_symm b)]
  intro u hu
  have hω : Function.Bijective (ω₀ b) := by
    have inj : Function.Injective (ω₀ b) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun x hx => ω₀_separating b x fun y => by rw [hx]; rfl
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 inj⟩
  have hB := LinearMap.BilinForm.bijective_exteriorPower (ω₀ b) 2 hω
  have hc : ((g : k) * (g - 1))⁻¹ ≠ 0 := inv_ne_zero hg
  have key : ∀ w, B₂ b u w = K b u * K b w := fun w => by
    have := hu w
    rw [Q_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h hc
    · linear_combination -h
  have hu' : u = K b u • ξ b := by
    have : B₂ b (u - K b u • ξ b) = 0 := by
      refine LinearMap.ext fun w => ?_
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, key, smul_eq_mul]
      change K b u * K b w - K b u * K b w = 0
      ring
    exact sub_eq_zero.1 (hB.1 (show B₂ b _ = B₂ b 0 by rw [this, map_zero]))
  have hK : K b u = 0 := by
    have h1 : K b u = K b u * g := by
      conv_lhs => rw [hu']
      rw [map_smul, K_ξ, smul_eq_mul]
    have h2 : K b u * ((g : k) - 1) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h2).resolve_right (g_sub_one_ne_zero hg)
  rw [hu', hK, zero_smul]

include hg in
/-- **Page 28, the example `χ = φ²`, `α = id`, `W̃ = Λ²V`.** With `χ`, `ξ` normalised as in the
issue: the data are Hodge data (`donnees`), the algebra is associative (`χ` alternating), all the
pairings are non-degenerate (`Q̃` non-degenerate), the choice `ξ = ∑ eᵢ ∧ fᵢ` gives `ω = ω₀/g`,
and multiplication by `ξ` is Lefschetz. -/
@[montpellier "16, 28"]
theorem exemple_page_28 :
    (∀ a c d : AlgHodgeTilde k V (⋀[k]^2 V), (donnees b hg).mul ((donnees b hg).mul a c) d =
      (donnees b hg).mul a ((donnees b hg).mul c d)) ∧
      (donnees b hg).Poincare ∧ (∀ x y, (donnees b hg).ω x y = ω₀ b x y / g) ∧
      (donnees b hg).Lefschetz := by
  have : FiniteDimensional k V := Module.Finite.of_basis b
  refine ⟨(DonneesHodgeTilde.assoc_iff_chiAlterne _).2 (chiAlterne b hg),
    (DonneesHodgeTilde.poincare_iff _).2 (Q_nondegenerate b hg), ω_eq b hg,
    (DonneesHodgeTilde.lefschetz_iff _).2 ?_⟩
  have hsep : ∀ x, (∀ y, (donnees b hg).ω x y = 0) → x = 0 := fun x hx =>
    ω₀_separating b x fun y => by
      have := hx y
      rw [ω_eq, div_eq_zero_iff] at this
      exact this.resolve_right (g_ne_zero hg)
  refine ⟨hsep, fun y hy => hsep y fun x => ?_⟩
  have := hy x
  rw [ω_eq] at this ⊢
  rw [ω₀_anti, neg_div, this, neg_zero]

end Grothendieck.Folder16.ExempleHodge
