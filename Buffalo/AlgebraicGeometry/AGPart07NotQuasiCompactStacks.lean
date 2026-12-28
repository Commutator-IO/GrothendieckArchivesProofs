/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07FiniteTypeBundleStacks
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-!
# Buffalo, algebraic geometry, part 07: immersions into `ℙ(E)` which are not quasi-compact

Entries `Oqhr-Gt66es-26255` and `Oqhr-Gt66es-27481` of `docs/buffalo-ag/index.tex`. An open
immersion `X ⟶ Y`, with `Y` affine, is an immersion over `Y` into the projective bundle `ℙ(E)` of a
module `E` of finite type (`Y` itself is one). If `X` is not quasi-compact, the morphism is not of
finite type, hence not quasi-projective. This is why `prop_26255_quasiCompact` and
`prop_27481_quasiProjective` contain the hypothesis that `f` is quasi-compact.

## Main results

* `not_isCompact_opensProd`: in the spectrum of a product of fields indexed by `ℕ`, the union of the
  open and closed points of the factors is not quasi-compact.
* `cex_26255`, `cex_27481`: the counterexamples.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:17:35, 7:38:01)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

/-- An immersion into a scheme `Y` is an immersion over `Y` into a bundle `ℙ(E)`, with `E` of finite
type. -/
theorem hasFiniteTypeBundleImmersion_of_isImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsImmersion f] : HasFiniteTypeBundleImmersion f := by
  obtain ⟨E, hE, hft, hqc, i, hi, hip⟩ := IsProjectiveMorphism.isProjective
    (f := 𝟙 Y) ⟨0, (projectiveSpaceOver.zeroIsoBase Y).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over Y⟩
  exact ⟨E, hE, hft, hqc, f ≫ i, inferInstance, by rw [Category.assoc, hip, Category.comp_id]⟩

section Prod

variable (k : Type u) [Field k]

/-- The spectrum of the ring `k^ℕ`. -/
noncomputable abbrev specProd : Scheme.{u} := Spec (.of (ℕ → k))

/-- The union of the open subsets `D(e_n)`, `e_n` the idempotent of the `n`-th factor. -/
noncomputable def opensProd : (specProd k).Opens :=
  ⨆ n : ℕ, PrimeSpectrum.basicOpen (Pi.single n 1 : ℕ → k)

theorem not_isCompact_opensProd : ¬ IsCompact (opensProd k : Set (specProd k)) := by
  intro h
  obtain ⟨t, ht⟩ := h.elim_finite_subcover
    (fun n : ℕ ↦ (PrimeSpectrum.basicOpen (Pi.single n 1 : ℕ → k) : Set (PrimeSpectrum (ℕ → k))))
    (fun n ↦ (PrimeSpectrum.basicOpen _).isOpen) fun x hx ↦ by
      obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset t
  let p : PrimeSpectrum (ℕ → k) := PrimeSpectrum.comap (Pi.evalRingHom (fun _ ↦ k) m) ⊥
  have hp (n : ℕ) : p ∈ PrimeSpectrum.basicOpen (Pi.single n 1 : ℕ → k) ↔ n = m := by
    change ¬ ((Pi.single n 1 : ℕ → k) m = 0) ↔ _
    rw [Pi.single_apply]
    split_ifs with h
    · simp [h]
    · simp [Ne.symm h]
  have h1 : p ∈ (opensProd k : Set (specProd k)) :=
    TopologicalSpace.Opens.mem_iSup.2 ⟨m, (hp m).2 rfl⟩
  obtain ⟨n, hn, h2⟩ := Set.mem_iUnion₂.1 (ht h1)
  exact hm ((hp n).1 h2 ▸ hn)

theorem not_quasiCompact_opensProd : ¬ QuasiCompact (opensProd k).ι := fun h ↦ by
  have h1 := h.isCompact_preimage (U := ⊤) isOpen_univ isCompact_univ
  have : CompactSpace (opensProd k) := ⟨h1⟩
  exact not_isCompact_opensProd k (isCompact_iff_compactSpace.2 this)

/-- Oqhr-Gt66es-26255 (7:17:35) [cex] **Without quasi-compactness**: over an affine `Y`, an open
immersion `f : X ⟶ Y` which is not quasi-compact is an immersion over `Y` into a bundle `ℙ(E)`,
with `E` quasi-coherent of finite type, and `f` is not of finite type (it is locally of finite type,
and not quasi-compact). -/
@[buffalo "Oqhr-Gt66es-26255"]
theorem cex_26255 : ∃ (X Y : Scheme.{u}) (f : X ⟶ Y), IsAffine Y ∧ HasFiniteTypeBundleImmersion f ∧
    LocallyOfFiniteType f ∧ ¬ QuasiCompact f :=
  let k := ULift.{u} ℚ
  ⟨(opensProd k).toScheme, specProd k, (opensProd k).ι, inferInstance,
    hasFiniteTypeBundleImmersion_of_isImmersion _, inferInstance, not_quasiCompact_opensProd k⟩

/-- Oqhr-Gt66es-27481 (7:38:01) [cex] **Without quasi-compactness**: over an affine `Y`, a
morphism with an immersion over `Y` into a bundle `ℙ(E)`, with `E` quasi-coherent of finite type,
need not be quasi-projective. -/
@[buffalo "Oqhr-Gt66es-27481"]
theorem cex_27481 : ∃ (X Y : Scheme.{u}) (f : X ⟶ Y), IsAffine Y ∧ HasFiniteTypeBundleImmersion f ∧
    ¬ IsQuasiProjective f :=
  let ⟨X, Y, f, h, h', _, h''⟩ := cex_26255
  ⟨X, Y, f, h, h', fun hq ↦ h'' hq.quasiCompact⟩

end Prod

end Buffalo.AG.Part07
