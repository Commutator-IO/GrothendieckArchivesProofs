/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 91, pages 15–24: `Hom_S(X, Y; φ) → Hom_S(Z, Y)` is unramified

Finding `91-hom-unramified-rigidification` of `src/content/findings.ts`. For `φ : Z → X`
between proper flat `S`-schemes and `Y` separated of finite type, page 15 cuts out the open
subfunctor `Hom_S(X, Y; φ)` of the `u` at which composition with `φ` is unramified
(`M_v → M_u` surjective, EGA III 7.7.6), and page 16 states that
`φ^♯ : Hom_S(X, Y; φ) → Hom_S(Z, Y)`, `u ↦ u φ`, is representable by unramified morphisms.
We prove the infinitesimal and module-theoretic content of the pages on the affine (algebraic)
core.

## Main results

* `eq_of_comp_eq_of_rigid` (formal unramifiedness of `φ^♯`, the rigidity form of page 21):
  `u, u' : B → C'` are `R`-algebra maps (points of `Hom(X, Y)` with values in a first-order
  thickening `C' → C'/I`, `I² = 0`) that agree modulo `I` and have the same composite with
  `ψ = φ^♯ : C' → D'`. If every `u`-derivation `B → I` killed by `ψ` is zero (the injectivity of
  `Hom(u₀^* Ω¹, 𝒪_{X₀} ⊗ J) → Hom(v₀^* Ω¹, 𝒪_{Z₀} ⊗ J)`, i.e. `M_v → M_u` surjective), then
  `u = u'`: liftings along `φ^♯` are unique.
* `exists_unique_lift_of_surjective` (the cartesian square of page 19): for `f : M_v → M_u`
  surjective and `ι : J → J_η` injective (`J` torsion-free over a domain, the reading's
  addition), a compatible pair `(a : Hom(M_v, J), b : Hom(M_u, J_η))` comes from a unique
  `c : Hom(M_u, J)`.
* `injective_of_associatedPrimes`, `page18_cartesian` (the cartesian square of page 18 without
  the added hypothesis): page 17 takes `S` local noetherian « irrédondant » of dimension 1, with
  generic point `η`; read as « no embedded associated point », i.e. every associated prime of
  `A = 𝒪(S)` is the prime `𝔭` of `η`, this makes `J → J_η = J_𝔭` injective for every ideal `J`
  of `A`, so that (2) is cartesian exactly as the page says. Without that reading the square
  can fail to be cartesian (`M_u = 0` and `J → J_η` not injective).
* `obstruction_vanishes_of_admitted` (condition 7°, pages 19–20): the two steps the page
  « admet » are taken as the hypotheses `hadmis₁` (`η''` is the image of `ξ''`) and `hadmis₂`
  (`η' = ξ'''`). Under them the obstruction `ξ''` to extending `u₀` vanishes.

## Implementation notes

The functor `Mor_S(X, Y)` as an algebraic space (Stacks 0D1C, 0DPN) has an
import closure of some 18,000 modules, so it is not imported; we work on the affine
(algebraic) core.

## Not formalised

The word « irrédondant » of page 17 is still doubtful in the edition; `page18_cartesian` takes
it in the sense « no embedded associated point ». The two steps of condition 7° that the page
« admet » (`hadmis₁`, `hadmis₂`) are not proved,
as on the page. The functor `Mor_S(X, Y)` itself, as an algebraic space, is not used.

## References

* A. Grothendieck, Folder 91, pages 15–24 (finding `91-hom-unramified-rigidification`)
* [EGA III] 7.7.6
* Stacks Project, tags 0D1C, 0DPN
-/

@[expose] public section

namespace Grothendieck.Folder91HomUnramified

/-- Formal unramifiedness of composition with `φ` under the rigidity hypothesis of page 21:
two first-order deformations of `u` with the same composite with `φ` coincide. -/
@[montpellier "91, 21"]
theorem eq_of_comp_eq_of_rigid {R B C' D' : Type*} [CommRing R] [CommRing B] [CommRing C']
    [CommRing D'] [Algebra R B] [Algebra R C'] [Algebra R D'] (I : Ideal C') (hI : I * I = ⊥)
    (ψ : C' →ₐ[R] D') (u u' : B →ₐ[R] C') (hmod : ∀ b, u b - u' b ∈ I)
    (hcomp : ψ.comp u = ψ.comp u')
    (hrigid : ∀ δ : B →ₗ[R] C', (∀ b, δ b ∈ I) →
      (∀ x y, δ (x * y) = u x * δ y + u y * δ x) → (∀ b, ψ (δ b) = 0) → δ = 0) :
    u = u' := by
  have hsq : ∀ x y, (u x - u' x) * (u y - u' y) = 0 := fun x y => by
    have h := Ideal.mul_mem_mul (hmod x) (hmod y)
    rw [hI] at h
    exact (Submodule.mem_bot _).1 h
  have h := hrigid (u.toLinearMap - u'.toLinearMap) hmod
    (fun x y => by
      simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_mul]
      linear_combination -(hsq x y))
    (fun b => by
      have := congrArg (fun g => g b) hcomp
      simp only [AlgHom.comp_apply] at this
      simp [this])
  ext b
  exact sub_eq_zero.1 (congrArg (fun g => g b) h)

/-- The cartesian square of page 19: `Hom(M_u, J)` is the fibre product of `Hom(M_v, J)` and
`Hom(M_u, J_η)` over `Hom(M_v, J_η)` when `M_v → M_u` is onto and `J → J_η` is injective. -/
@[montpellier "91, 19"]
theorem exists_unique_lift_of_surjective {A Mu Mv J Jη : Type*} [CommRing A]
    [AddCommGroup Mu] [AddCommGroup Mv] [AddCommGroup J] [AddCommGroup Jη] [Module A Mu]
    [Module A Mv] [Module A J] [Module A Jη] (f : Mv →ₗ[A] Mu) (hf : Function.Surjective f)
    (ι : J →ₗ[A] Jη) (hι : Function.Injective ι) (a : Mv →ₗ[A] J) (b : Mu →ₗ[A] Jη)
    (hab : ι.comp a = b.comp f) :
    ∃! c : Mu →ₗ[A] J, c.comp f = a ∧ ι.comp c = b := by
  have hker : LinearMap.ker f ≤ LinearMap.ker a := fun x hx => by
    have := congrArg (fun g => g x) hab
    simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero] at this
    exact LinearMap.mem_ker.2 (hι (by rw [this, map_zero]))
  let c := ((LinearMap.ker f).liftQ a hker).comp
    (f.quotKerEquivOfSurjective hf).symm.toLinearMap
  have hc : c.comp f = a := by
    ext x
    have : (f.quotKerEquivOfSurjective hf).symm (f x) = Submodule.Quotient.mk x :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp [c, this]
  refine ⟨c, ⟨hc, ?_⟩, fun c' ⟨h1, _⟩ => ?_⟩
  · ext y
    obtain ⟨x, rfl⟩ := hf y
    have := congrArg (fun g => g x) hab
    simp only [LinearMap.comp_apply] at this ⊢
    rw [← this, ← LinearMap.comp_apply c f, hc]
  · ext y
    obtain ⟨x, rfl⟩ := hf y
    rw [← LinearMap.comp_apply c' f, ← LinearMap.comp_apply c f, h1, hc]

/-- If every associated prime of the noetherian ring `A` is `𝔭` (`Spec A` « irrédondant »,
irreducible with generic point `𝔭`), then `J → J_𝔭` is injective for every ideal `J`: elements
outside `𝔭` are not zero divisors. -/
theorem injective_of_associatedPrimes {A : Type*} [CommRing A] [IsNoetherianRing A]
    (𝔭 : Ideal A) [𝔭.IsPrime] (h : associatedPrimes A A ⊆ {𝔭}) (J : Ideal A) :
    Function.Injective (LocalizedModule.mkLinearMap 𝔭.primeCompl J) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff 𝔭.primeCompl
    (LocalizedModule.mkLinearMap 𝔭.primeCompl J)).1 hx
  by_contra hx0
  have hx0' : (x : A) ≠ 0 := fun h0 => hx0 (Subtype.ext h0)
  have hcx : (c : A) • (x : A) = 0 := congrArg Subtype.val hc
  have hmem : (c : A) ∈ ⋃ p ∈ associatedPrimes A A, (p : Set A) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨x, hx0', hcx⟩
  obtain ⟨p, hp, hcp⟩ := Set.mem_iUnion₂.1 hmem
  rw [h hp] at hcp
  exact c.property hcp

/-- **Page 18**, « (2) est cartésien », without the added hypothesis: `A` local noetherian
with all associated primes equal to `𝔭` (the generic point `η`, `S` « irrédondant »), `J` an
ideal of `A`, `J_η = J_𝔭`, and `M_v → M_u` surjective. A compatible pair
`(a : Hom(M_v, J), b : Hom(M_u, J_η))` comes from a unique `c : Hom(M_u, J)`. -/
@[montpellier "91, 18"]
theorem page18_cartesian {A Mu Mv : Type*} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup Mu] [AddCommGroup Mv] [Module A Mu] [Module A Mv] (𝔭 : Ideal A) [𝔭.IsPrime]
    (h : associatedPrimes A A ⊆ {𝔭}) (J : Ideal A) (f : Mv →ₗ[A] Mu)
    (hf : Function.Surjective f) (a : Mv →ₗ[A] J)
    (b : Mu →ₗ[A] LocalizedModule 𝔭.primeCompl J)
    (hab : (LocalizedModule.mkLinearMap 𝔭.primeCompl J).comp a = b.comp f) :
    ∃! c : Mu →ₗ[A] J,
      c.comp f = a ∧ (LocalizedModule.mkLinearMap 𝔭.primeCompl J).comp c = b :=
  exists_unique_lift_of_surjective f hf _ (injective_of_associatedPrimes 𝔭 h J) a b hab

/-- Why `page18_cartesian` needs `J → J_η` injective: for `ι : J → J_η` not injective, with
`M_v = A → M_u = 0` (surjective), some `a : Hom(A, J)` is compatible with `b = 0` and does not
factor through `M_u`. -/
theorem exists_not_lift_of_not_injective {A J Jη : Type*} [CommRing A] [AddCommGroup J]
    [AddCommGroup Jη] [Module A J] [Module A Jη] (ι : J →ₗ[A] Jη)
    (hι : ¬ Function.Injective ι) :
    ∃ a : A →ₗ[A] J, ι.comp a = (0 : PUnit →ₗ[A] Jη).comp (0 : A →ₗ[A] PUnit) ∧
      ¬ ∃ c : PUnit →ₗ[A] J, c.comp (0 : A →ₗ[A] PUnit) = a := by
  rw [injective_iff_map_eq_zero] at hι
  push Not at hι
  obtain ⟨x, hx, hx0⟩ := hι
  refine ⟨LinearMap.toSpanSingleton A J x, ?_, fun ⟨c, hc⟩ => hx0 ?_⟩
  · ext
    simp [hx]
  · have := congrArg (fun g => g 1) hc
    simpa using this.symm

/-- Condition 7° of the representability criterion (pages 19–20), with the two « admis » steps
as hypotheses. `δ : Hom(N, J)/Im → Ext¹(M_{u₀}, J)` carries `ξ'''` to `ξ''`, `ρ` carries `ξ''`
to the obstruction `η''` of `v₀`, which vanishes since `v` exists; `η'` is the class given by
the generic extensions, zero by hypothesis. The conclusion: the obstruction to extending `u₀`
vanishes. -/
@[montpellier "91, 19–20"]
theorem obstruction_vanishes_of_admitted {Q E F : Type*} [AddCommGroup Q] [AddCommGroup E]
    [AddCommGroup F] (δ : Q →+ E) (ρ : E →+ F) (ξ''' η' : Q) (ξ'' : E) (η'' : F)
    (hξ : ξ'' = δ ξ''') (hη'' : η'' = 0) (hη' : η' = 0)
    (hadmis₁ : η'' = ρ ξ'') (hadmis₂ : η' = ξ''') : ξ'' = 0 ∧ ρ ξ'' = 0 := by
  subst hξ hadmis₂ hη'
  exact ⟨map_zero δ, hadmis₁ ▸ hη''⟩

end Grothendieck.Folder91HomUnramified
