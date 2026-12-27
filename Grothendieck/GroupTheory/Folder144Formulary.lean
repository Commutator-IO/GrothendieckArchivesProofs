/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4Covering
import Grothendieck.Attr

/-!
# Folder 144, pages 29, 30 and 34: the formulary of `GL(2, ℤ)`

Pages 29 and 30 are the second version (1982) of a formulary for `GL(2, ℤ)`; the first one (1981) is
on p. 33. As on the page, `g(h)` stands for `ghg⁻¹`, and the indices `0, 1, ∞` are in cyclic order;
they are written here `0, 1, 2 : Fin 3`.

* Page 29: the matrices `rho`, `omega`, `sig i`, `eps i`, `vrho i` (the page's `ϱ_i`), `vrho' i`,
  `tau i`, `tau' i`, and all the relations of the page. One of them does not hold as written:
  `eps_eq_sig_same_index_fails`; the right index is in `eps_eq_sig`.
* Page 30: the formulas of conjugation, `lam i` and `Gam i` (written `Γ_i`; the facsimile could also
  be read `r_i`). One of them has kept the convention of 1981 for `σ`: `Gam_infty_sigma_fails`; the
  right one is in `Gam_eq`.
* Page 30: `presSL`, `presGL`, `presGam`: the presentations of `SL(2, ℤ)` and `GL(2, ℤ)`; `phi`,
  `phi_surjective`, `closure_lam`: the homomorphisms from the group `π^τ_{0,3}` and from its
  subgroup `π_{0,3}`; `amalgGL`: `GL(2, ℤ) = 𝔻₆ *_{𝔻₂} 𝔻₄`. The presentation of `SL(2, ℤ)` comes
  from `Folder140_1Modular`; the method for `GL(2, ℤ)` is that of `Folder140_4Covering`.
* Page 34: `page34`, `page34_iff`: the commutators `[ℓ₀, ℓ₁]` and `[σ_∞, ℓ_∞]`.

Not treated: the sum `ℤ/6 *_{ℤ/2} ℤ/4` for `SL(2, ℤ)` (p. 30), and the profinite groups of p. 33.

## References

* A. Grothendieck, folder 144, pp. 29, 30, 33, 34, transcription `transcripts/144/batch-02.fr.tex`.
  The facsimile was read for pp. 29, 30 and 34.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder144

open Folder140_1Modular Folder140_1Extensions
open Matrix (SpecialLinearGroup)
open scoped MatrixGroups

/-! ### Page 29 -/

/-- `ρ`, of order `6`. -/
def rho : GL (Fin 2) ℤ := ⟨!![0, 1; -1, 1], !![1, -1; 1, 0], by decide, by decide⟩

/-- `ω = -1`. -/
def omega : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, -1], !![-1, 0; 0, -1], by decide, by decide⟩

/-- `σ₀, σ₁, σ_∞`; the index `∞` is written `2`, so that `i ↦ i + 1` is the cyclic order
`0, 1, ∞` of the page. -/
def sig : Fin 3 → GL (Fin 2) ℤ :=
  ![⟨!![-1, 1; -2, 1], !![1, -1; 2, -1], by decide, by decide⟩,
    ⟨!![-1, 2; -1, 1], !![1, -2; 1, -1], by decide, by decide⟩,
    ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by decide, by decide⟩]

/-- `ε₀, ε₁, ε_∞`. -/
def eps : Fin 3 → GL (Fin 2) ℤ :=
  ![⟨!![1, -1; 0, 1], !![1, 1; 0, 1], by decide, by decide⟩,
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩,
    ⟨!![2, -1; 1, 0], !![0, 1; -1, 2], by decide, by decide⟩]

/-- `ϱ_i = ε_i²`. -/
def vrho (i : Fin 3) : GL (Fin 2) ℤ := eps i ^ 2

/-- `ϱ'_i = ωϱ_i`. -/
def vrho' (i : Fin 3) : GL (Fin 2) ℤ := omega * vrho i

/-- `τ₀, τ₁, τ_∞`. -/
def tau : Fin 3 → GL (Fin 2) ℤ :=
  ![⟨!![1, 0; 2, -1], !![1, 0; 2, -1], by decide, by decide⟩,
    ⟨!![1, -2; 0, -1], !![1, -2; 0, -1], by decide, by decide⟩,
    ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩]

/-- `τ'₀, τ'₁, τ'_∞`. -/
def tau' : Fin 3 → GL (Fin 2) ℤ :=
  ![⟨!![1, -1; 0, -1], !![1, -1; 0, -1], by decide, by decide⟩,
    ⟨!![-1, 0; -1, 1], !![-1, 0; -1, 1], by decide, by decide⟩,
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩]

/-- P. 29: `ρ³ = ρ⁻³ = ω`, `ρ² = ωρ⁻¹`, `ρ⁶ = 1`, `ω² = 1`. -/
@[montpellier "144, 29"]
theorem rho_relations : rho ^ 3 = omega ∧ rho⁻¹ ^ 3 = omega ∧ rho ^ 2 = omega * rho⁻¹ ∧
    rho ^ 6 = 1 ∧ omega ^ 2 = 1 := by
  decide +kernel

/-- P. 29: `ωg = -g`. -/
@[montpellier "144, 29"]
theorem omega_mul (g : GL (Fin 2) ℤ) : omega * g = -g := by
  have h : omega = -1 := by decide +kernel
  rw [h, neg_one_mul]

/-- P. 29: `ρ(σ_i) = σ_{i+1}`, `σ_i² = ω`, `σ_i⁻¹ = ωσ_i`. As on the page, `g(h)` is `ghg⁻¹`. -/
@[montpellier "144, 29"]
theorem sig_relations (i : Fin 3) : rho * sig i * rho⁻¹ = sig (i + 1) ∧ sig i ^ 2 = omega ∧
    (sig i)⁻¹ = omega * sig i := by
  decide +kernel +revert

/-- P. 29: `ε₀ = σ_∞⁻¹ρ`, `ε₁ = ρσ_∞⁻¹`, `ε_∞ = ρ²σ_∞⁻¹ρ⁻¹`. -/
@[montpellier "144, 29"]
theorem eps_eq : eps 0 = (sig 2)⁻¹ * rho ∧ eps 1 = rho * (sig 2)⁻¹ ∧
    eps 2 = rho ^ 2 * (sig 2)⁻¹ * rho⁻¹ := by
  decide +kernel

/-- P. 29, in the margin: `ε_i = 1 + N_i`, with `N_i² = 0`. -/
@[montpellier "144, 29"]
theorem eps_unipotent (i : Fin 3) : ((eps i).val - 1) ^ 2 = 0 ∧ (eps i).val - 1 =
    ![!![0, -1; 0, 0], !![0, 0; 1, 0], !![1, -1; 1, -1]] i := by
  decide +kernel +revert

/-- P. 29: `ϱ₀, ϱ₁, ϱ_∞` as matrices. -/
@[montpellier "144, 29"]
theorem vrho_val (i : Fin 3) : (vrho i).val =
    ![!![1, -2; 0, 1], !![1, 0; 2, 1], !![3, -2; 2, -1]] i := by
  decide +kernel +revert

/-- P. 29: `ρ(ε_i) = ε_{i+1}`, `ρ(ϱ_i) = ϱ_{i+1}`. -/
@[montpellier "144, 29"]
theorem rho_conj (i : Fin 3) : rho * eps i * rho⁻¹ = eps (i + 1) ∧
    rho * vrho i * rho⁻¹ = vrho (i + 1) := by
  decide +kernel +revert

/-- The general form of the first formulas for the `ε_i`: `ε_i = σ_{i-1}⁻¹ρ = ρσ_{i+1}⁻¹`, in
accordance with the formulary of 1981, p. 33. -/
@[montpellier "144, 33"]
theorem eps_eq_sig (i : Fin 3) : eps i = (sig (i - 1))⁻¹ * rho ∧ eps i = rho * (sig (i + 1))⁻¹ := by
  decide +kernel +revert

/-- P. 29 writes `ε_i = σ_i⁻¹ρ`, which holds for no `i`; the first box of the page, `ε₀ = σ_∞⁻¹ρ`,
has the index `i - 1`, as in `eps_eq_sig`. -/
@[montpellier "144, 29"]
theorem eps_eq_sig_same_index_fails (i : Fin 3) : eps i ≠ (sig i)⁻¹ * rho := by
  decide +kernel +revert

/-- P. 29: `ϱ_∞ϱ₁ϱ₀ = ω` and `ϱ'_∞ϱ'₁ϱ'₀ = 1`. -/
@[montpellier "144, 29"]
theorem vrho_prod : vrho 2 * vrho 1 * vrho 0 = omega ∧ vrho' 2 * vrho' 1 * vrho' 0 = 1 := by
  decide +kernel

/-- P. 29: `σ_iσ_{i+1} = ωρϱ_i = ωϱ_{i+1}ρ`, `σ_{i+1} = ωϱ_{i-1}ε_{i+1}`, `σ_i(ρ) = ρ⁻¹ϱ'_{i-1}`. -/
@[montpellier "144, 29"]
theorem sig_mul (i : Fin 3) : sig i * sig (i + 1) = omega * rho * vrho i ∧
    sig i * sig (i + 1) = omega * vrho (i + 1) * rho ∧
    sig (i + 1) = omega * vrho (i - 1) * eps (i + 1) ∧
    sig i * rho * (sig i)⁻¹ = rho⁻¹ * vrho' (i - 1) := by
  decide +kernel +revert

/-- P. 29: `τ_i² = 1`, `ρ(τ_i) = τ_{i+1}`, `τ_iτ_{i-1} = ϱ'_{i+1}`. -/
@[montpellier "144, 29"]
theorem tau_relations (i : Fin 3) : tau i ^ 2 = 1 ∧ rho * tau i * rho⁻¹ = tau (i + 1) ∧
    tau i * tau (i - 1) = vrho' (i + 1) := by
  decide +kernel +revert

/-- P. 29: `τ'_i² = 1`, `ρ(τ'_i) = τ'_{i+1}`, `τ'_iτ'_{i+1} = ωρ`, `τ'_{i+1}τ'_i = ωρ⁻¹`. -/
@[montpellier "144, 29"]
theorem tau'_relations (i : Fin 3) : tau' i ^ 2 = 1 ∧ rho * tau' i * rho⁻¹ = tau' (i + 1) ∧
    tau' i * tau' (i + 1) = omega * rho ∧ tau' (i + 1) * tau' i = omega * rho⁻¹ := by
  decide +kernel +revert

/-- P. 29: `τ'_i = σ_iτ_i = ωτ_iσ_i = τ_iσ_i⁻¹`, `τ_i = τ'_iσ_i = ωσ_iτ'_i = σ_i⁻¹τ'_i`,
`σ_i = τ'_iτ_i = ωτ_iτ'_i`. -/
@[montpellier "144, 29"]
theorem tau'_eq (i : Fin 3) :
    (tau' i = sig i * tau i ∧ tau' i = omega * tau i * sig i ∧ tau' i = tau i * (sig i)⁻¹) ∧
    (tau i = tau' i * sig i ∧ tau i = omega * sig i * tau' i ∧ tau i = (sig i)⁻¹ * tau' i) ∧
    sig i = tau' i * tau i ∧ sig i = omega * tau i * tau' i := by
  decide +kernel +revert

/-! ### Page 30: the formulas -/

/-- P. 30: for `i ≠ j`, `τ_i` transforms `ε_j`, `ϱ_j`, `ϱ'_j` into their inverses. -/
@[montpellier "144, 30"]
theorem tau_conj (i j : Fin 3) (h : i ≠ j) : tau i * eps j * (tau i)⁻¹ = (eps j)⁻¹ ∧
    tau i * vrho j * (tau i)⁻¹ = (vrho j)⁻¹ ∧ tau i * vrho' j * (tau i)⁻¹ = (vrho' j)⁻¹ := by
  decide +kernel +revert

/-- P. 30: `τ_i(σ_i) = τ'_i(σ_i) = σ_i⁻¹`, `τ'_i(ρ) = ρ⁻¹`, `τ_i(ρ) = ϱ'_{i-1}⁻¹ρ = σ_i(ρ⁻¹)`. -/
@[montpellier "144, 30"]
theorem tau_conj_rho (i : Fin 3) : tau i * sig i * (tau i)⁻¹ = (sig i)⁻¹ ∧
    tau' i * sig i * (tau' i)⁻¹ = (sig i)⁻¹ ∧ tau' i * rho * (tau' i)⁻¹ = rho⁻¹ ∧
    tau i * rho * (tau i)⁻¹ = (vrho' (i - 1))⁻¹ * rho ∧
    tau i * rho * (tau i)⁻¹ = sig i * rho⁻¹ * (sig i)⁻¹ := by
  decide +kernel +revert

/-- P. 30: `τ_∞(ε_∞) = ϱ₀(ε_∞⁻¹) = ϱ₁⁻¹(ε_∞⁻¹)` and
`τ_∞(ϱ_∞) = ϱ₀ϱ₁ω = ϱ₁⁻¹(ϱ_∞⁻¹) = ϱ₀(ϱ_∞⁻¹)`. Over the last `ϱ₀` the page has an unfinished sign
which may be an exponent; the formula holds without one, and not with the exponent `-1`. -/
@[montpellier "144, 30"]
theorem tau_infty_conj :
    (tau 2 * eps 2 * (tau 2)⁻¹ = vrho 0 * (eps 2)⁻¹ * (vrho 0)⁻¹ ∧
      tau 2 * eps 2 * (tau 2)⁻¹ = (vrho 1)⁻¹ * (eps 2)⁻¹ * vrho 1) ∧
    tau 2 * vrho 2 * (tau 2)⁻¹ = vrho 0 * vrho 1 * omega ∧
    tau 2 * vrho 2 * (tau 2)⁻¹ = (vrho 1)⁻¹ * (vrho 2)⁻¹ * vrho 1 ∧
    tau 2 * vrho 2 * (tau 2)⁻¹ = vrho 0 * (vrho 2)⁻¹ * (vrho 0)⁻¹ ∧
    tau 2 * vrho 2 * (tau 2)⁻¹ ≠ (vrho 0)⁻¹ * (vrho 2)⁻¹ * vrho 0 := by
  decide +kernel

/-- P. 30: `σ_i` exchanges `ϱ_{i+1}` and `ϱ_{i+2}`, and `ε_{i+1}` and `ε_{i+2}`; moreover
`σ_i(ϱ_i) = ω(ϱ_{i+1}ϱ_{i+2})⁻¹ = ϱ_{i+1}(ϱ_i) = ϱ_{i+2}⁻¹(ϱ_i)`. -/
@[montpellier "144, 30"]
theorem sig_conj (i : Fin 3) :
    (sig i * vrho (i + 1) * (sig i)⁻¹ = vrho (i + 2) ∧
      sig i * vrho (i + 2) * (sig i)⁻¹ = vrho (i + 1)) ∧
    (sig i * eps (i + 1) * (sig i)⁻¹ = eps (i + 2) ∧
      sig i * eps (i + 2) * (sig i)⁻¹ = eps (i + 1)) ∧
    sig i * vrho i * (sig i)⁻¹ = omega * (vrho (i + 1) * vrho (i + 2))⁻¹ ∧
    sig i * vrho i * (sig i)⁻¹ = vrho (i + 1) * vrho i * (vrho (i + 1))⁻¹ ∧
    sig i * vrho i * (sig i)⁻¹ = (vrho (i + 2))⁻¹ * vrho i * vrho (i + 2) := by
  decide +kernel +revert

/-- `λ₀ = ε₀`, `λ₁ = σ_∞`, `λ_∞ = ρ⁻¹`. -/
def lam : Fin 3 → GL (Fin 2) ℤ := ![eps 0, sig 2, rho⁻¹]

/-- `Γ₀ = τ'_∞`, `Γ₁ = -τ'₀`, `Γ_∞ = τ_∞`. -/
def Gam : Fin 3 → GL (Fin 2) ℤ := ![tau' 2, -tau' 0, tau 2]

/-- P. 30: `λ_∞λ₁λ₀ = 1`, `λ₁⁴ = λ_∞⁶ = 1`. -/
@[montpellier "144, 30"]
theorem lam_relations : lam 2 * lam 1 * lam 0 = 1 ∧ lam 1 ^ 4 = 1 ∧ lam 2 ^ 6 = 1 := by
  decide +kernel

/-- P. 30: the matrices of the `Γ_i`; `Γ_i² = 1`; `Γ_∞Γ₁ = λ₀`, `Γ₀Γ_∞ = λ₁`, `Γ₁Γ₀ = λ_∞`. -/
@[montpellier "144, 30"]
theorem Gam_relations :
    (∀ i, (Gam i).val = ![!![0, 1; 1, 0], !![-1, 1; 0, 1], !![-1, 0; 0, 1]] i) ∧
    (∀ i, Gam i ^ 2 = 1) ∧ Gam 2 * Gam 1 = lam 0 ∧ Gam 0 * Gam 2 = lam 1 ∧
    Gam 1 * Gam 0 = lam 2 := by
  decide +kernel

/-- P. 30: `Γ₀(ρ) = ρ⁻¹`, `Γ₀(σ) = σ⁻¹`, `Γ₁ = ρ⁻¹Γ₀ = Γ₀ρ`, and `Γ_∞ = σ⁻¹Γ₀ = Γ₀σ`, where
`σ = σ_∞`. -/
@[montpellier "144, 30"]
theorem Gam_eq : Gam 0 * rho * (Gam 0)⁻¹ = rho⁻¹ ∧ Gam 0 * sig 2 * (Gam 0)⁻¹ = (sig 2)⁻¹ ∧
    (Gam 1 = rho⁻¹ * Gam 0 ∧ Gam 1 = Gam 0 * rho) ∧
    Gam 2 = (sig 2)⁻¹ * Gam 0 ∧ Gam 2 = Gam 0 * sig 2 := by
  decide +kernel

/-- P. 30 writes `Γ_∞ = σΓ₀ = Γ₀σ⁻¹`. This is the formula of 1981 (p. 33), where `σ` is the inverse
of the matrix `σ_∞` of p. 29; with the matrices of 1982 the right formula is that of `Gam_eq`. -/
@[montpellier "144, 30"]
theorem Gam_infty_sigma_fails : Gam 2 ≠ sig 2 * Gam 0 ∧ Gam 2 ≠ Gam 0 * (sig 2)⁻¹ := by
  decide +kernel

/-! ### Page 30: the presentations -/

/-- The relators of `ρ³ = ρ⁻³ = σ²`; the generators `false` and `true` are `ρ` and `σ`. -/
def relsSL : Set (FreeGroup Bool) :=
  {.of false ^ 3 * .of false ^ 3, .of false ^ 3 * (.of true ^ 2)⁻¹}

/-- The relators of `ρ³ = ρ⁻³ = σ²`, `τ'(ρ) = ρ⁻¹`, `τ'(σ) = σ⁻¹`, `τ'² = 1`; the generators `0`,
`1`, `2` are `ρ`, `σ`, `τ'`. -/
def relsGL : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 3 * .of 0 ^ 3, .of 0 ^ 3 * (.of 1 ^ 2)⁻¹, .of 2 * .of 0 * (.of 2)⁻¹ * .of 0,
    .of 2 * .of 1 * (.of 2)⁻¹ * .of 1, .of 2 ^ 2}

/-- The relators `Γ_i²` and those of `(Γ₀Γ_∞)² = (Γ₁Γ₀)³ = (Γ₁Γ₀)⁻³`; the generators `0`, `1`, `2`
are `Γ₀`, `Γ₁`, `Γ_∞`. -/
def relsGam : Set (FreeGroup (Fin 3)) :=
  {.of 0 ^ 2, .of 1 ^ 2, .of 2 ^ 2, (.of 0 * .of 2) ^ 2 * ((.of 1 * .of 0) ^ 3)⁻¹,
    (.of 1 * .of 0) ^ 3 * (.of 1 * .of 0) ^ 3}

section Pres

variable {G : Type*} [Group G] (x y z : G)

lemma relsSL_lift (h1 : x ^ 3 * x ^ 3 = 1) (h2 : x ^ 3 = y ^ 2) :
    ∀ g ∈ relsSL, FreeGroup.lift (fun b => cond b y x) g = 1 := by
  rintro g (rfl | rfl)
  · simpa using h1
  · simp [h2]

/-- The homomorphism to a group given by `ρ ↦ x`, `σ ↦ y`, `τ' ↦ z`. -/
def homGL (h1 : x ^ 3 * x ^ 3 = 1) (h2 : x ^ 3 = y ^ 2) (h3 : z * x * z⁻¹ = x⁻¹)
    (h4 : z * y * z⁻¹ = y⁻¹) (h5 : z ^ 2 = 1) : PresentedGroup relsGL →* G :=
  PresentedGroup.toGroup (f := ![x, y, z]) (by
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · simpa using h1
    · simp [h2]
    · simp [h3]
    · simp [h4]
    · simpa using h5)

variable {x y z} (h1 : x ^ 3 * x ^ 3 = 1) (h2 : x ^ 3 = y ^ 2) (h3 : z * x * z⁻¹ = x⁻¹)
    (h4 : z * y * z⁻¹ = y⁻¹) (h5 : z ^ 2 = 1)

@[simp] lemma homGL_0 : homGL x y z h1 h2 h3 h4 h5 (PresentedGroup.of 0) = x :=
  PresentedGroup.toGroup.of ..

@[simp] lemma homGL_1 : homGL x y z h1 h2 h3 h4 h5 (PresentedGroup.of 1) = y :=
  PresentedGroup.toGroup.of ..

@[simp] lemma homGL_2 : homGL x y z h1 h2 h3 h4 h5 (PresentedGroup.of 2) = z :=
  PresentedGroup.toGroup.of ..

end Pres

lemma relGL : (PresentedGroup.of 0 : PresentedGroup relsGL) ^ 3 * PresentedGroup.of 0 ^ 3 = 1 ∧
    (PresentedGroup.of 0 : PresentedGroup relsGL) ^ 3 = PresentedGroup.of 1 ^ 2 ∧
    (PresentedGroup.of 2 : PresentedGroup relsGL) * PresentedGroup.of 0 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 0)⁻¹ ∧
    (PresentedGroup.of 2 : PresentedGroup relsGL) * PresentedGroup.of 1 *
      (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 1)⁻¹ ∧
    (PresentedGroup.of 2 : PresentedGroup relsGL) ^ 2 = 1 := by
  have k : ∀ x ∈ relsGL, PresentedGroup.mk relsGL x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  refine ⟨k (.of 0 ^ 3 * .of 0 ^ 3) (by simp [relsGL]), mul_inv_eq_one.1 ?_,
    eq_inv_of_mul_eq_one_left ?_, eq_inv_of_mul_eq_one_left ?_, k (.of 2 ^ 2) (by simp [relsGL])⟩
  · exact k (.of 0 ^ 3 * (.of 1 ^ 2)⁻¹) (by simp [relsGL])
  · exact k (.of 2 * .of 0 * (.of 2)⁻¹ * .of 0) (by simp [relsGL])
  · exact k (.of 2 * .of 1 * (.of 2)⁻¹ * .of 1) (by simp [relsGL])

/-- The homomorphism from the presented group to `GL(2, ℤ)`. -/
def toGL : PresentedGroup relsGL →* GL (Fin 2) ℤ :=
  homGL rho (sig 2) (tau' 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `SL(2, ℤ)` in the presented group; the generators `rhoZ`, `sigmaZ` of `Folder140_1Modular` are
`ρ⁻¹` and `σ`. -/
def ofSL : SL(2, ℤ) →* PresentedGroup relsGL :=
  slLift (PresentedGroup.of 0)⁻¹ (PresentedGroup.of 1)
    (by rw [inv_pow, inv_eq_of_mul_eq_one_left relGL.1, relGL.2.1])
    (by rw [inv_pow, inv_eq_one, show 6 = 3 + 3 from rfl, pow_add, relGL.1])

lemma slLift_rhoZ {G : Type*} [Group G] (r s : G) (h : r ^ 3 = s ^ 2) (h' : r ^ 6 = 1) :
    slLift r s h h' rhoZ = r ∧ slLift r s h h' sigmaZ = s := by
  have e1 : slPresentation (PresentedGroup.of false) = rhoZ :=
    presHom_false _ _ _ slHom_aux
  have e2 : slPresentation (PresentedGroup.of true) = sigmaZ := presHom_true _ _ _ slHom_aux
  constructor
  · change presHom slRels r s (slRels_lift r s h h') (slPresentation.symm rhoZ) = r
    rw [← e1, MulEquiv.symm_apply_apply, presHom_false]
  · change presHom slRels r s (slRels_lift r s h h') (slPresentation.symm sigmaZ) = s
    rw [← e2, MulEquiv.symm_apply_apply, presHom_true]

lemma toGL_ofSL (g : SL(2, ℤ)) : toGL (ofSL g) = g := by
  have h : toGL.comp ofSL = SpecialLinearGroup.toGL := by
    refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
    · rw [MonoidHom.comp_apply, ofSL, (slLift_rhoZ ..).1, map_inv, toGL, homGL_0]
      decide +kernel
    · rw [MonoidHom.comp_apply, ofSL, (slLift_rhoZ ..).2, toGL, homGL_1]
      decide +kernel
  exact DFunLike.congr_fun h g

/-- The automorphism of `SL(2, ℤ)` induced by `τ'`. -/
def invSL : SL(2, ℤ) →* SL(2, ℤ) :=
  slLift rhoZ⁻¹ sigmaZ⁻¹ (by decide +kernel) (by decide +kernel)

lemma t_mul_ofSL (g : SL(2, ℤ)) :
    PresentedGroup.of 2 * ofSL g = ofSL (invSL g) * PresentedGroup.of 2 := by
  have h : (MulAut.conj (PresentedGroup.of 2 : PresentedGroup relsGL)).toMonoidHom.comp ofSL =
      ofSL.comp invSL := by
    refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, invSL, (slLift_rhoZ ..).1, map_inv, ofSL,
        (slLift_rhoZ ..).1]
      exact (conj_inv (a := PresentedGroup.of 0)).symm.trans (congrArg _ relGL.2.2.1)
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, invSL, (slLift_rhoZ ..).2, map_inv, ofSL,
        (slLift_rhoZ ..).2]
      exact relGL.2.2.2.1
  have := DFunLike.congr_fun h g
  change PresentedGroup.of 2 * ofSL g * (PresentedGroup.of 2)⁻¹ = ofSL (invSL g) at this
  rw [← this, inv_mul_cancel_right]

lemma exists_ofSL (x : PresentedGroup relsGL) :
    ∃ g, x = ofSL g ∨ x = ofSL g * PresentedGroup.of 2 := by
  have ht : (PresentedGroup.of 2 : PresentedGroup relsGL) * PresentedGroup.of 2 = 1 := by
    rw [← sq, relGL.2.2.2.2]
  let P : PresentedGroup relsGL → Prop := fun x =>
    ∃ g, x = ofSL g ∨ x = ofSL g * PresentedGroup.of 2
  have hj : ∀ a x, P x → P (ofSL a * x) := by
    rintro a x ⟨y, rfl | rfl⟩
    · exact ⟨a * y, .inl (map_mul _ _ _).symm⟩
    · exact ⟨a * y, .inr (by rw [map_mul, mul_assoc])⟩
  have h2 : ∀ x, P x → P (PresentedGroup.of 2 * x) := by
    rintro x ⟨y, rfl | rfl⟩
    · exact ⟨invSL y, .inr (t_mul_ofSL y)⟩
    · exact ⟨invSL y, .inl (by rw [← mul_assoc, t_mul_ofSL, mul_assoc, ht, mul_one])⟩
  have e0 : (PresentedGroup.of 0 : PresentedGroup relsGL) = ofSL rhoZ⁻¹ := by
    rw [map_inv, ofSL, (slLift_rhoZ ..).1, inv_inv]
  have e1 : (PresentedGroup.of 1 : PresentedGroup relsGL) = ofSL sigmaZ :=
    (slLift_rhoZ ..).2.symm
  have hx : x ∈ Subgroup.closure (Set.range PresentedGroup.of) :=
    PresentedGroup.closure_range_of relsGL ▸ trivial
  change P x
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨1, .inl (map_one _).symm⟩
  | mul_left g hg z _ ih =>
    obtain ⟨i, rfl⟩ := hg
    fin_cases i
    · exact e0 ▸ hj _ _ ih
    · exact e1 ▸ hj _ _ ih
    · exact h2 _ ih
  | inv_mul_cancel g hg z _ ih =>
    obtain ⟨i, rfl⟩ := hg
    fin_cases i
    · change P ((PresentedGroup.of 0)⁻¹ * z)
      rw [e0, ← map_inv]
      exact hj _ _ ih
    · change P ((PresentedGroup.of 1)⁻¹ * z)
      rw [e1, ← map_inv]
      exact hj _ _ ih
    · change P ((PresentedGroup.of 2)⁻¹ * z)
      rw [inv_eq_of_mul_eq_one_left ht]
      exact h2 _ ih

lemma toGL_two : toGL (PresentedGroup.of 2) = tau' 2 := homGL_2 ..

lemma toGL_bijective : Function.Bijective toGL := by
  have hd : Matrix.GeneralLinearGroup.det (tau' 2) = -1 := by decide +kernel
  have hs : ∀ g : SL(2, ℤ), Matrix.GeneralLinearGroup.det (g : GL (Fin 2) ℤ) = 1 := fun g =>
    Units.ext g.property
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl | rfl⟩ := exists_ofSL x
    · rw [toGL_ofSL] at hx
      have h : g = 1 := Subtype.ext (congrArg Units.val hx)
      rw [h, map_one]
    · rw [map_mul, toGL_ofSL, toGL_two] at hx
      have h := congrArg Matrix.GeneralLinearGroup.det hx
      rw [map_mul, hs, hd, map_one] at h
      exact absurd h (by decide)
  · have hr : ∀ u : GL (Fin 2) ℤ, Matrix.GeneralLinearGroup.det u = 1 → ∃ x, toGL x = u := by
      intro u hu
      refine ⟨ofSL ⟨u.val, congrArg Units.val hu⟩, ?_⟩
      exact (toGL_ofSL _).trans (Units.ext rfl)
    intro u
    rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det u) with h | h
    · exact hr u h
    · obtain ⟨x, hx⟩ := hr (u * tau' 2) (by rw [map_mul, h, hd]; decide)
      refine ⟨x * PresentedGroup.of 2, ?_⟩
      rw [map_mul, hx, toGL_two, mul_assoc, ← sq, (tau'_relations 2).1, mul_one]

/-- P. 30: `GL(2, ℤ) = ⟨ρ, σ, τ' ∣ ρ³ = ρ⁻³ = σ², τ'(ρ) = ρ⁻¹, τ'(σ) = σ⁻¹, τ'² = 1⟩`, with
`σ = σ_∞`, `τ' = τ'_∞`. The relation `τ'² = 1`, given on p. 29, is not repeated in the list of
p. 30; it does not follow from the others (`relsGL_tau_sq_needed`). -/
@[montpellier "144, 30"]
def presGL : PresentedGroup relsGL ≃* GL (Fin 2) ℤ :=
  MulEquiv.ofBijective toGL toGL_bijective

/-- The generators of `presGL`. -/
theorem presGL_apply : presGL (PresentedGroup.of 0) = rho ∧
    presGL (PresentedGroup.of 1) = sig 2 ∧ presGL (PresentedGroup.of 2) = tau' 2 :=
  have h1 : rho ^ 3 * rho ^ 3 = 1 := by decide +kernel
  have h2 : rho ^ 3 = sig 2 ^ 2 := by decide +kernel
  have h3 := tau_conj_rho 2
  ⟨homGL_0 h1 h2 h3.2.2.1 h3.2.1 (tau'_relations 2).1,
    homGL_1 h1 h2 h3.2.2.1 h3.2.1 (tau'_relations 2).1,
    homGL_2 h1 h2 h3.2.2.1 h3.2.1 (tau'_relations 2).1⟩

/-- The relation `τ'² = 1` does not follow from the four others of p. 30: they hold in `ℤ` for
`ρ, σ ↦ 0`, `τ' ↦ 1`. This remark is ours. -/
theorem relsGL_tau_sq_needed : ∃ x y z : Multiplicative ℤ, x ^ 3 = x⁻¹ ^ 3 ∧ x ^ 3 = y ^ 2 ∧
    z * x * z⁻¹ = x⁻¹ ∧ z * y * z⁻¹ = y⁻¹ ∧ z ^ 2 ≠ 1 :=
  ⟨1, 1, .ofAdd 1, by decide, by decide, by decide, by decide, by decide⟩

lemma relSL_aux : (PresentedGroup.of false : PresentedGroup relsSL)⁻¹ ^ 3 =
    PresentedGroup.of true ^ 2 ∧ (PresentedGroup.of false : PresentedGroup relsSL)⁻¹ ^ 6 = 1 := by
  have k : ∀ x ∈ relsSL, PresentedGroup.mk relsSL x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  have h1 : (PresentedGroup.of false : PresentedGroup relsSL) ^ 3 * PresentedGroup.of false ^ 3 =
      1 := k (.of false ^ 3 * .of false ^ 3) (by simp [relsSL])
  have h2 : (PresentedGroup.of false : PresentedGroup relsSL) ^ 3 = PresentedGroup.of true ^ 2 :=
    mul_inv_eq_one.1 (k (.of false ^ 3 * (.of true ^ 2)⁻¹) (by simp [relsSL]))
  constructor
  · rw [inv_pow, inv_eq_of_mul_eq_one_left h1, h2]
  · rw [inv_pow, inv_eq_one, show 6 = 3 + 3 from rfl, pow_add, h1]

/-- P. 30: `SL(2, ℤ) = ⟨ρ, σ ∣ ρ³ = ρ⁻³ = σ²⟩`. -/
@[montpellier "144, 30"]
def presSL : PresentedGroup relsSL ≃* SL(2, ℤ) :=
  MonoidHom.toMulEquiv
    (presHom relsSL rhoZ⁻¹ sigmaZ (relsSL_lift _ _ (by decide +kernel) (by decide +kernel)))
    (slLift (PresentedGroup.of false)⁻¹ (PresentedGroup.of true) (relSL_aux).1 (relSL_aux).2)
    (by
      refine PresentedGroup.ext fun b => ?_
      cases b
      · rw [MonoidHom.comp_apply, presHom_false, map_inv, (slLift_rhoZ ..).1, inv_inv]
        rfl
      · rw [MonoidHom.comp_apply, presHom_true, (slLift_rhoZ ..).2]
        rfl)
    (by
      refine hom_ext_of_closure closure_rhoZ_sigmaZ ?_ ?_
      · rw [MonoidHom.comp_apply, (slLift_rhoZ ..).1, map_inv, presHom_false, inv_inv]
        rfl
      · rw [MonoidHom.comp_apply, (slLift_rhoZ ..).2, presHom_true]
        rfl)

/-- The generators of `presSL` are the matrices of p. 29. -/
theorem presSL_apply : (presSL (PresentedGroup.of false) : GL (Fin 2) ℤ) = rho ∧
    (presSL (PresentedGroup.of true) : GL (Fin 2) ℤ) = sig 2 := by
  have h := relsSL_lift rhoZ⁻¹ sigmaZ (by decide +kernel) (by decide +kernel)
  have h1 : presSL (PresentedGroup.of false) = rhoZ⁻¹ := presHom_false _ _ _ h
  have h2 : presSL (PresentedGroup.of true) = sigmaZ := presHom_true _ _ _ h
  rw [h1, h2]
  decide +kernel

lemma relGam : (∀ i, (PresentedGroup.of i : PresentedGroup relsGam) ^ 2 = 1) ∧
    ((PresentedGroup.of 0 : PresentedGroup relsGam) * PresentedGroup.of 2) ^ 2 =
      (PresentedGroup.of 1 * PresentedGroup.of 0) ^ 3 ∧
    ((PresentedGroup.of 1 : PresentedGroup relsGam) * PresentedGroup.of 0) ^ 3 *
      (PresentedGroup.of 1 * PresentedGroup.of 0) ^ 3 = 1 := by
  have k : ∀ x ∈ relsGam, PresentedGroup.mk relsGam x = 1 := fun x hx =>
    PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure hx)
  refine ⟨fun i => ?_, mul_inv_eq_one.1 ?_, ?_⟩
  · fin_cases i
    · exact k (.of 0 ^ 2) (by simp [relsGam])
    · exact k (.of 1 ^ 2) (by simp [relsGam])
    · exact k (.of 2 ^ 2) (by simp [relsGam])
  · exact k ((.of 0 * .of 2) ^ 2 * ((.of 1 * .of 0) ^ 3)⁻¹) (by simp [relsGam])
  · exact k ((.of 1 * .of 0) ^ 3 * (.of 1 * .of 0) ^ 3) (by simp [relsGam])

lemma mul_self_Gam (i : Fin 3) :
    (PresentedGroup.of i : PresentedGroup relsGam) * PresentedGroup.of i = 1 := by
  rw [← sq, relGam.1]

lemma inv_Gam (i : Fin 3) :
    (PresentedGroup.of i : PresentedGroup relsGam)⁻¹ = PresentedGroup.of i :=
  inv_eq_of_mul_eq_one_left (mul_self_Gam i)

lemma tau_inv_GL : (PresentedGroup.of 2 : PresentedGroup relsGL)⁻¹ = PresentedGroup.of 2 :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, relGL.2.2.2.2])

/-- `Γ₀ = τ'`, `Γ₁ = Γ₀ρ`, `Γ_∞ = Γ₀σ` in the first presentation. -/
def ofGam : PresentedGroup relsGam →* PresentedGroup relsGL :=
  PresentedGroup.toGroup (f := ![PresentedGroup.of 2, PresentedGroup.of 2 * PresentedGroup.of 0,
    PresentedGroup.of 2 * PresentedGroup.of 1]) (by
      obtain ⟨h1, h2, h3, h4, h5⟩ := relGL
      have hr : PresentedGroup.of 2 * PresentedGroup.of 0 * PresentedGroup.of 2 =
          (PresentedGroup.of 0 : PresentedGroup relsGL)⁻¹ := by
        rw [← h3, tau_inv_GL]
      have hs : PresentedGroup.of 2 * PresentedGroup.of 1 * PresentedGroup.of 2 =
          (PresentedGroup.of 1 : PresentedGroup relsGL)⁻¹ := by
        rw [← h4, tau_inv_GL]
      have ht : (PresentedGroup.of 2 : PresentedGroup relsGL) * PresentedGroup.of 2 = 1 := by
        rw [← sq, h5]
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · simpa using h5
      · change (FreeGroup.lift _ (FreeGroup.of 1 ^ 2) : PresentedGroup relsGL) = 1
        rw [map_pow, FreeGroup.lift_apply_of, sq]
        change PresentedGroup.of 2 * PresentedGroup.of 0 *
          (PresentedGroup.of 2 * PresentedGroup.of 0) = (1 : PresentedGroup relsGL)
        rw [← mul_assoc, hr, inv_mul_cancel]
      · change (FreeGroup.lift _ (FreeGroup.of 2 ^ 2) : PresentedGroup relsGL) = 1
        rw [map_pow, FreeGroup.lift_apply_of, sq]
        change PresentedGroup.of 2 * PresentedGroup.of 1 *
          (PresentedGroup.of 2 * PresentedGroup.of 1) = (1 : PresentedGroup relsGL)
        rw [← mul_assoc, hs, inv_mul_cancel]
      · rw [map_mul, map_inv, map_pow, map_pow, map_mul, map_mul, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        change (PresentedGroup.of 2 * (PresentedGroup.of 2 * PresentedGroup.of 1)) ^ 2 *
          ((PresentedGroup.of 2 * PresentedGroup.of 0 * PresentedGroup.of 2) ^ 3)⁻¹ =
            (1 : PresentedGroup relsGL)
        rw [← mul_assoc, ht, one_mul, hr, inv_pow, inv_inv, ← h2, h1]
      · rw [map_mul, map_pow, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        change (PresentedGroup.of 2 * PresentedGroup.of 0 * PresentedGroup.of 2) ^ 3 *
          (PresentedGroup.of 2 * PresentedGroup.of 0 * PresentedGroup.of 2) ^ 3 =
            (1 : PresentedGroup relsGL)
        rw [hr, inv_pow, ← mul_inv_rev, h1, inv_one])

lemma ofGam_apply : ofGam (PresentedGroup.of 0) = PresentedGroup.of 2 ∧
    ofGam (PresentedGroup.of 1) = PresentedGroup.of 2 * PresentedGroup.of 0 ∧
    ofGam (PresentedGroup.of 2) = PresentedGroup.of 2 * PresentedGroup.of 1 :=
  ⟨PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of .., PresentedGroup.toGroup.of ..⟩

lemma inv_Gam_mul : ((PresentedGroup.of 0 : PresentedGroup relsGam) * PresentedGroup.of 1) ^ 3 =
    ((PresentedGroup.of 1 * PresentedGroup.of 0) ^ 3)⁻¹ := by
  rw [← inv_pow, mul_inv_rev, inv_Gam, inv_Gam]

/-- `ρ = Γ₀Γ₁`, `σ = Γ₀Γ_∞`, `τ' = Γ₀` in the second presentation. -/
def toGam : PresentedGroup relsGL →* PresentedGroup relsGam :=
  homGL (PresentedGroup.of 0 * PresentedGroup.of 1) (PresentedGroup.of 0 * PresentedGroup.of 2)
    (PresentedGroup.of 0)
    (by
      rw [inv_Gam_mul, ← mul_inv_rev, relGam.2.2, inv_one])
    (by rw [inv_Gam_mul, relGam.2.1, inv_eq_of_mul_eq_one_left relGam.2.2])
    (by rw [mul_inv_rev, inv_Gam, inv_Gam, ← mul_assoc, mul_self_Gam, one_mul])
    (by rw [mul_inv_rev, inv_Gam, inv_Gam, ← mul_assoc, mul_self_Gam, one_mul])
    (relGam.1 0)

lemma toGam_apply : toGam (PresentedGroup.of 0) = PresentedGroup.of 0 * PresentedGroup.of 1 ∧
    toGam (PresentedGroup.of 1) = PresentedGroup.of 0 * PresentedGroup.of 2 ∧
    toGam (PresentedGroup.of 2) = PresentedGroup.of 0 := by
  unfold toGam
  exact ⟨homGL_0 .., homGL_1 .., homGL_2 ..⟩

/-- The equivalence of the two presentations of p. 30. -/
def equivGam : PresentedGroup relsGam ≃* PresentedGroup relsGL :=
  MonoidHom.toMulEquiv ofGam toGam
    (by
      obtain ⟨h0, h1, h2⟩ := ofGam_apply
      obtain ⟨k0, k1, k2⟩ := toGam_apply
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · change toGam (ofGam (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [h0, k2]
      · change toGam (ofGam (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [h1, map_mul, k2, k0, ← mul_assoc, mul_self_Gam, one_mul]
      · change toGam (ofGam (PresentedGroup.of 2)) = PresentedGroup.of 2
        rw [h2, map_mul, k2, k1, ← mul_assoc, mul_self_Gam, one_mul])
    (by
      obtain ⟨h0, h1, h2⟩ := ofGam_apply
      obtain ⟨k0, k1, k2⟩ := toGam_apply
      have ht : (PresentedGroup.of 2 : PresentedGroup relsGL) * PresentedGroup.of 2 = 1 := by
        rw [← sq, relGL.2.2.2.2]
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · change ofGam (toGam (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [k0, map_mul, h0, h1, ← mul_assoc, ht, one_mul]
      · change ofGam (toGam (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [k1, map_mul, h0, h2, ← mul_assoc, ht, one_mul]
      · change ofGam (toGam (PresentedGroup.of 2)) = PresentedGroup.of 2
        rw [k2, h0])

/-- P. 30: `GL(2, ℤ) = ⟨Γ₀, Γ₁, Γ_∞ ∣ Γ₀² = Γ₁² = Γ_∞² = 1, (Γ₀Γ_∞)² = (Γ₁Γ₀)³ = (Γ₁Γ₀)⁻³⟩`. -/
@[montpellier "144, 30"]
def presGam : PresentedGroup relsGam ≃* GL (Fin 2) ℤ := equivGam.trans presGL

/-- The generators of `presGam` are the matrices `Γ_i`. -/
theorem presGam_apply (i : Fin 3) : presGam (PresentedGroup.of i) = Gam i := by
  obtain ⟨h0, h1, h2⟩ := ofGam_apply
  obtain ⟨k0, k1, k2⟩ := presGL_apply
  fin_cases i
  · change presGL (ofGam (PresentedGroup.of 0)) = Gam 0
    rw [h0, k2]
    decide +kernel
  · change presGL (ofGam (PresentedGroup.of 1)) = Gam 1
    rw [h1, map_mul, k2, k0]
    decide +kernel
  · change presGL (ofGam (PresentedGroup.of 2)) = Gam 2
    rw [h2, map_mul, k2, k1]
    decide +kernel

/-- The relators `τ_i²` of `π^τ_{0,3}`, the sum of three groups of order `2`. -/
def relsTau : Set (FreeGroup (Fin 3)) := Set.range fun i => .of i ^ 2

/-- P. 30: the homomorphism `φ : π^τ_{0,3} → GL(2, ℤ)`, `τ_i ↦ Γ_i`. -/
@[montpellier "144, 30"]
def phi : PresentedGroup relsTau →* GL (Fin 2) ℤ :=
  PresentedGroup.toGroup (f := Gam) (by
    rintro _ ⟨i, rfl⟩
    simpa using Gam_relations.2.1 i)

theorem phi_of (i : Fin 3) : phi (PresentedGroup.of i) = Gam i := PresentedGroup.toGroup.of ..

/-- P. 30: `φ(ϱ_i) = λ_i`, where `ϱ₀ = τ_∞τ₁`, `ϱ₁ = τ₀τ_∞`, `ϱ_∞ = τ₁τ₀`. -/
@[montpellier "144, 30"]
theorem phi_rho : phi (PresentedGroup.of 2 * PresentedGroup.of 1) = lam 0 ∧
    phi (PresentedGroup.of 0 * PresentedGroup.of 2) = lam 1 ∧
    phi (PresentedGroup.of 1 * PresentedGroup.of 0) = lam 2 := by
  simp only [map_mul, phi_of]
  exact Gam_relations.2.2

/-- P. 30: `φ` is surjective. -/
@[montpellier "144, 30"]
theorem phi_surjective : Function.Surjective phi := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  have h : (⊤ : Subgroup (GL (Fin 2) ℤ)) = (presGam.toMonoidHom).range :=
    (MonoidHom.range_eq_top.2 presGam.surjective).symm
  rw [h, MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨PresentedGroup.of i, (phi_of i).trans (presGam_apply i).symm⟩

/-- P. 30: `φ⁰ : π_{0,3} → SL(2, ℤ)` is surjective: `SL(2, ℤ)` is generated by the `λ_i`. -/
@[montpellier "144, 30"]
theorem closure_lam : Subgroup.closure (Set.range lam) =
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℤ)).ker := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change Matrix.GeneralLinearGroup.det (lam i) = 1
    revert i
    decide +kernel
  · rw [← SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.range_eq_map,
      ← closure_rhoZ_sigmaZ, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩
    · exact Subgroup.subset_closure ⟨2, by decide +kernel⟩
    · exact Subgroup.subset_closure ⟨1, by decide +kernel⟩

/-! ### Page 30: the amalgamated sum -/

/-- The inclusions `𝔻₂ → 𝔻₆` and `𝔻₂ → 𝔻₄`: the rotation of `𝔻₂`, which is `ω`, goes to `ρ³` and to
`σ²`, and the reflection `τ'` to `τ'`. -/
def inclD (i : Bool) : DihedralGroup 2 →* DihedralGroup (cond i 4 6) :=
  match i with
  | false => dihHom 2 (.r 3) (.sr 0) (by decide) (by decide) (by decide)
  | true => dihHom 2 (.r 2) (.sr 0) (by decide) (by decide) (by decide)

theorem inclD_injective (i : Bool) : Function.Injective (inclD i) := by
  cases i <;> decide

/-- The amalgamated sum `𝔻₆ *_{𝔻₂} 𝔻₄`. -/
abbrev AmalgGL : Type := Monoid.PushoutI (G := fun i : Bool => DihedralGroup (cond i 4 6)) inclD

lemma dih_hom_ext {n : ℕ} {G : Type*} [Group G] {f g : DihedralGroup n →* G}
    (hr : f (.r 1) = g (.r 1)) (hs : f (.sr 0) = g (.sr 0)) : f = g := by
  have h : ∀ k : ZMod n, f (.r k) = g (.r k) := by
    intro k
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
    rw [← DihedralGroup.r_one_zpow, map_zpow, map_zpow, hr]
  refine MonoidHom.ext fun x => ?_
  rcases x with k | k
  · exact h k
  · have e : (DihedralGroup.sr k : DihedralGroup n) = .sr 0 * .r k := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [e, map_mul, map_mul, hs, h k]

lemma pow_six_GL : (PresentedGroup.of 0 : PresentedGroup relsGL) ^ 6 = 1 := by
  rw [show 6 = 3 + 3 from rfl, pow_add, relGL.1]

lemma pow_four_GL : (PresentedGroup.of 1 : PresentedGroup relsGL) ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, ← relGL.2.1, sq, relGL.1]

/-- The homomorphisms from `𝔻₆` and `𝔻₄` to the presented group. -/
def dToGL (i : Bool) : DihedralGroup (cond i 4 6) →* PresentedGroup relsGL :=
  match i with
  | false => dihHom 6 (PresentedGroup.of 0) (PresentedGroup.of 2) pow_six_GL relGL.2.2.2.2
      relGL.2.2.1
  | true => dihHom 4 (PresentedGroup.of 1) (PresentedGroup.of 2) pow_four_GL relGL.2.2.2.2
      relGL.2.2.2.1

lemma dToGL_apply : (dToGL false (.r 1) = PresentedGroup.of 0 ∧
    dToGL true (.r 1) = PresentedGroup.of 1) ∧
    dToGL false (.sr 0) = PresentedGroup.of 2 ∧ dToGL true (.sr 0) = PresentedGroup.of 2 :=
  ⟨⟨dihHom_r 6 _ _ pow_six_GL relGL.2.2.2.2 relGL.2.2.1,
    dihHom_r 4 _ _ pow_four_GL relGL.2.2.2.2 relGL.2.2.2.1⟩,
    dihHom_sr 6 _ _ pow_six_GL relGL.2.2.2.2 relGL.2.2.1,
    dihHom_sr 4 _ _ pow_four_GL relGL.2.2.2.2 relGL.2.2.2.1⟩

lemma dToGL_comp : (dToGL false).comp (inclD false) = (dToGL true).comp (inclD true) := by
  refine dih_hom_ext ?_ ?_
  · have e1 : inclD false (.r 1) = .r 1 ^ 3 := by decide
    have e2 : inclD true (.r 1) = .r 1 ^ 2 := by decide
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1, e2, map_pow, map_pow]
    exact (congrArg (· ^ 3) dToGL_apply.1.1).trans
      (relGL.2.1.trans (congrArg (· ^ 2) dToGL_apply.1.2).symm)
  · have e1 : inclD false (.sr 0) = .sr 0 := by decide
    have e2 : inclD true (.sr 0) = .sr 0 := by decide
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, e1, e2]
    exact dToGL_apply.2.1.trans dToGL_apply.2.2.symm

/-- The homomorphism from the amalgamated sum to the presented group. -/
def amalgToGL : AmalgGL →* PresentedGroup relsGL :=
  Monoid.PushoutI.lift (φ := inclD) dToGL ((dToGL true).comp (inclD true)) (by
    rintro (_ | _)
    · exact dToGL_comp
    · rfl)

/-- The class of an element of `𝔻₆` (`false`) or `𝔻₄` (`true`) in the sum. -/
def inD (i : Bool) : DihedralGroup (cond i 4 6) →* AmalgGL := Monoid.PushoutI.of (φ := inclD) i

lemma inD_incl (x : DihedralGroup 2) : inD false (inclD false x) = inD true (inclD true x) :=
  (Monoid.PushoutI.of_apply_eq_base (G := fun i : Bool => DihedralGroup (cond i 4 6)) inclD false
    x).trans (Monoid.PushoutI.of_apply_eq_base (G := fun i : Bool => DihedralGroup (cond i 4 6))
      inclD true x).symm

/-- The homomorphism from the presented group to the amalgamated sum. -/
def amalgOfGL : PresentedGroup relsGL →* AmalgGL :=
  homGL (inD false (.r 1)) (inD true (.r 1)) (inD false (.sr 0))
    (by
      rw [← map_pow, ← map_mul, ← map_one (inD false)]
      exact congrArg _ (by decide))
    (by
      rw [← map_pow, ← map_pow]
      exact inD_incl (.r 1))
    (by
      rw [← map_mul, ← map_inv, ← map_mul, ← map_inv]
      exact congrArg _ (by decide))
    (by
      have h : inD false (.sr 0) = inD true (.sr 0) := inD_incl (.sr 0)
      rw [h, ← map_mul, ← map_inv, ← map_mul, ← map_inv]
      exact congrArg _ (by decide))
    (by
      rw [← map_pow, ← map_one (inD false)]
      exact congrArg _ (by decide))

lemma amalgOfGL_apply : amalgOfGL (PresentedGroup.of 0) = inD false (.r 1) ∧
    amalgOfGL (PresentedGroup.of 1) = inD true (.r 1) ∧
    amalgOfGL (PresentedGroup.of 2) = inD false (.sr 0) := by
  unfold amalgOfGL
  exact ⟨homGL_0 .., homGL_1 .., homGL_2 ..⟩

lemma amalgToGL_in (i : Bool) (x) : amalgToGL (inD i x) = dToGL i x :=
  Monoid.PushoutI.lift_of ..

/-- P. 30: `GL(2, ℤ) = 𝔻₆ *_{𝔻₂} 𝔻₄`, where `𝔻₆` is generated by `ρ` and `τ'`, `𝔻₄` by `σ` and `τ'`,
and `𝔻₂` by `ω` and `τ'`. -/
@[montpellier "144, 30"]
def amalgGL : AmalgGL ≃* GL (Fin 2) ℤ :=
  (MonoidHom.toMulEquiv amalgToGL amalgOfGL
    (by
      obtain ⟨h0, h1, h2⟩ := amalgOfGL_apply
      refine Monoid.PushoutI.hom_ext_nonempty fun i => ?_
      cases i
      · refine dih_hom_ext ?_ ?_
        · change amalgOfGL (amalgToGL (inD false (.r 1))) = inD false (.r 1)
          rw [amalgToGL_in, ← h0]
          exact congrArg _ dToGL_apply.1.1
        · change amalgOfGL (amalgToGL (inD false (.sr 0))) = inD false (.sr 0)
          rw [amalgToGL_in, ← h2]
          exact congrArg _ dToGL_apply.2.1
      · refine dih_hom_ext ?_ ?_
        · change amalgOfGL (amalgToGL (inD true (.r 1))) = inD true (.r 1)
          rw [amalgToGL_in, ← h1]
          exact congrArg _ dToGL_apply.1.2
        · change amalgOfGL (amalgToGL (inD true (.sr 0))) = inD true (.sr 0)
          rw [amalgToGL_in]
          exact (congrArg _ dToGL_apply.2.2).trans (h2.trans (inD_incl (.sr 0))))
    (by
      obtain ⟨h0, h1, h2⟩ := amalgOfGL_apply
      refine PresentedGroup.ext fun i => ?_
      fin_cases i
      · change amalgToGL (amalgOfGL (PresentedGroup.of 0)) = PresentedGroup.of 0
        rw [h0, amalgToGL_in]
        exact dToGL_apply.1.1
      · change amalgToGL (amalgOfGL (PresentedGroup.of 1)) = PresentedGroup.of 1
        rw [h1, amalgToGL_in]
        exact dToGL_apply.1.2
      · change amalgToGL (amalgOfGL (PresentedGroup.of 2)) = PresentedGroup.of 2
        rw [h2, amalgToGL_in]
        exact dToGL_apply.2.1)).trans presGL

/-! ### Page 34 -/

section Page34

open scoped commutatorElement

variable {G : Type*} [Group G] {r s : G}

/-- P. 34, in any group with elements `ρ`, `σ` such that `ρ³ = σ²`, `ρ⁶ = 1`, and not only in
`SL(2, ℤ)`: put `ℓ₀ = (σ⁻¹ρ)²`, `ℓ₁ = ρ(ℓ₀)`, `ℓ_∞ = ρ(ℓ₁)`. Then `σ(ρ)ρ⁻¹ = ℓ₀ρ = ρℓ_∞`,
`[ℓ₀, ℓ₁] = (σ(ρ)ρ⁻¹)³`, and `[σ, ℓ_∞] = (σ(ρ⁻¹)ρ)³` is the conjugate of `[ℓ₀, ℓ₁]` by `σρ⁻¹`. -/
@[montpellier "144, 34"]
theorem page34 (h : r ^ 3 = s ^ 2) (h' : r ^ 6 = 1) {l₀ l₁ l₂ : G} (h₀ : l₀ = (s⁻¹ * r) ^ 2)
    (h₁ : l₁ = r * l₀ * r⁻¹) (h₂ : l₂ = r * l₁ * r⁻¹) :
    (s * r * s⁻¹ * r⁻¹ = l₀ * r ∧ s * r * s⁻¹ * r⁻¹ = r * l₂) ∧
    ⁅l₀, l₁⁆ = (s * r * s⁻¹ * r⁻¹) ^ 3 ∧ ⁅s, l₂⁆ = (s * r⁻¹ * s⁻¹ * r) ^ 3 ∧
    ⁅s, l₂⁆ = (s * r⁻¹) * ⁅l₀, l₁⁆ * (s * r⁻¹)⁻¹ := by
  subst h₀ h₁ h₂
  have h3 : r⁻¹ ^ 3 = s ^ 2 := by
    rw [inv_pow, ← h, inv_eq_iff_mul_eq_one, ← pow_add, h']
  let f := slLift r⁻¹ s h3 (by rw [inv_pow, h', inv_one])
  have hr : f rhoZ⁻¹ = r := by rw [map_inv, (slLift_rhoZ ..).1, inv_inv]
  have hs : f sigmaZ = s := (slLift_rhoZ ..).2
  have key : ∀ (R S : SL(2, ℤ)), R = rhoZ⁻¹ → S = sigmaZ →
      (S * R * S⁻¹ * R⁻¹ = (S⁻¹ * R) ^ 2 * R ∧
        S * R * S⁻¹ * R⁻¹ = R * (R * (R * (S⁻¹ * R) ^ 2 * R⁻¹) * R⁻¹)) ∧
      ⁅(S⁻¹ * R) ^ 2, R * (S⁻¹ * R) ^ 2 * R⁻¹⁆ = (S * R * S⁻¹ * R⁻¹) ^ 3 ∧
      ⁅S, R * (R * (S⁻¹ * R) ^ 2 * R⁻¹) * R⁻¹⁆ = (S * R⁻¹ * S⁻¹ * R) ^ 3 ∧
      ⁅S, R * (R * (S⁻¹ * R) ^ 2 * R⁻¹) * R⁻¹⁆ =
        (S * R⁻¹) * ⁅(S⁻¹ * R) ^ 2, R * (S⁻¹ * R) ^ 2 * R⁻¹⁆ * (S * R⁻¹)⁻¹ := by
    rintro _ _ rfl rfl
    decide +kernel
  obtain ⟨⟨k1, k2⟩, k3, k4, k5⟩ := key _ _ rfl rfl
  have t : ∀ {a b : SL(2, ℤ)}, a = b → f a = f b := fun h => congrArg f h
  have k1 := t k1
  have k2 := t k2
  have k3 := t k3
  have k4 := t k4
  have k5 := t k5
  simp only [commutatorElement_def, map_mul, map_pow, map_inv f sigmaZ, map_inv f (_ * _),
    map_inv f (_ ^ _), map_inv f rhoZ⁻¹, hr, hs] at k1 k2 k3 k4 k5
  exact ⟨⟨k1, k2⟩, k3, k4, k5⟩

/-- P. 34: `[ℓ₀, ℓ₁] = 1`, `[σ, ℓ_∞] = 1` and `(σ(ρ)ρ⁻¹)³ = 1` are equivalent. None holds in
`SL(2, ℤ)`; the statement concerns its quotients, or any group as in `page34`. -/
@[montpellier "144, 34"]
theorem page34_iff (h : r ^ 3 = s ^ 2) (h' : r ^ 6 = 1) {l₀ l₁ l₂ : G} (h₀ : l₀ = (s⁻¹ * r) ^ 2)
    (h₁ : l₁ = r * l₀ * r⁻¹) (h₂ : l₂ = r * l₁ * r⁻¹) :
    (⁅l₀, l₁⁆ = 1 ↔ ⁅s, l₂⁆ = 1) ∧ (⁅s, l₂⁆ = 1 ↔ (s * r * s⁻¹ * r⁻¹) ^ 3 = 1) := by
  obtain ⟨-, h3, -, h5⟩ := page34 h h' h₀ h₁ h₂
  have h6 : ⁅l₀, l₁⁆ = 1 ↔ ⁅s, l₂⁆ = 1 := by rw [h5, conj_eq_one_iff]
  exact ⟨h6, by rw [← h6, h3]⟩

/-- P. 34: `[ℓ₀, ℓ₁] = [λ₀, λ₁]` and `[σ, ℓ_∞] = [σ, λ_∞]`, where `λ_i = ωℓ_i` and `ω` is central.
-/ @[montpellier "144, 34"]
theorem commutator_central {w : G} (hw : w ∈ Subgroup.center G) (a b : G) :
    ⁅w * a, w * b⁆ = ⁅a, b⁆ ∧ ⁅a, w * b⁆ = ⁅a, b⁆ := by
  have hc := Subgroup.mem_center_iff.1 hw
  have h1 : ∀ a b : G, ⁅a, w * b⁆ = ⁅a, b⁆ := fun a b => by
    rw [commutatorElement_def, commutatorElement_def, ← mul_assoc, hc a, mul_inv_rev,
      ← mul_assoc, mul_assoc w, mul_assoc w, mul_assoc w, ← hc, mul_inv_cancel_right]
  refine ⟨?_, h1 a b⟩
  rw [h1, ← commutatorElement_inv, h1, commutatorElement_inv]

/-- For the matrices of p. 29 the `ℓ_i` of p. 34 are the `ϱ_i`. -/
@[montpellier "144, 34"]
theorem page34_vrho : vrho 0 = ((sig 2)⁻¹ * rho) ^ 2 ∧ vrho 1 = rho * vrho 0 * rho⁻¹ ∧
    vrho 2 = rho * vrho 1 * rho⁻¹ ∧ rho ^ 3 = sig 2 ^ 2 ∧ rho ^ 6 = 1 ∧
    ⁅vrho 0, vrho 1⁆ ≠ 1 := by
  decide +kernel

end Page34

end Grothendieck.Folder144
