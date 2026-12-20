/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Alderliefste, hexagon:2612.04459: split exactness over a local ring from the special fibre

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04459,
version 2 (19 December 2026, https://hexagonmath.org/2612.04459v2), *A locally
realizable Picard symmetry on the projective line in characteristic two has a nonzero global
obstruction*. The file follows the machine note HUA-Q04 behind it (KokunoYumeto/
grothendieck-montpellier-archive, `research/hua_open_problems/HUA-Q04`), whose numbering it keeps;
in version 2 its Lemma 2.2 is the paragraph « Here is why arbitrary `L` is allowed » of the proof
of Theorem `van` (affine vanishing of `Extⁱ(G, W(P))` for `1 < i < 2p − 2`).

Let `(R, 𝔪, k)` be a local ring and `P₁ →f P₂ →g P₃` a complex of `R`-modules (`g ∘ f = 0`)
with `P₂` and `P₃` finite free. If the reduced sequence `k ⊗ P₁ → k ⊗ P₂ → k ⊗ P₃` is exact at
`k ⊗ P₂`, then the complex splits at `P₂`: `P₂ = I ⊕ J` with `I = f(P₁)` free, `f : P₁ → I` a
split surjection, `g = 0` on `I` and `g|_J : J → P₃` a split injection. Hence it stays exact at
`M ⊗ P₂` after tensoring with any `R`-module `M`. No Noetherian hypothesis is needed, `P₁` need
not even be finite, and for the exactness after `M ⊗ -` it is enough that `P₂` be finite (its
freeness serves only to make `I = f(P₁)` free).

This is Lemma 2.2 (`lem:split-exact`) of the machine note HUA-Q04, published as
hexagon:2612.04459 (AI-produced, checked by no person). It is not on Grothendieck's pages: it is
the edition's complement to problem `p:ext2` of the edition's article on the open problems of
the Montpellier fonds (from cote 129, p. 95: `Ext²_ℤ(G, M) = 0` if `2` is invertible, for every
finite locally free `G`). It enters the note's argument as follows. Over an affine base
`Spec R`, the note identifies `Extⁱ(G, W(M))` with `Hⁱ(C•(G) ⊗_R M)` for a bounded complex
`C•(G)` of finite projective `R`-modules commuting with base change. To show this vanishes for
`1 < i < 2p - 2` one localises at a prime `𝔭`: the three terms `C^{i-1} → C^i → C^{i+1}` become
finite free over the local ring `R_𝔭`, the fibre at `κ(𝔭)` is exact at `C^i` by the computation
over an algebraically closed field (Breen), and the lemma below transports exactness from the
residue field to the arbitrary module `M_𝔭`. In the edition's sketch of `p:ext2` this step went
through a decomposition of the localised complex into a contractible complex plus a minimal one;
the lemma replaces that step, and it is degreewise, so no induction on the length of the complex
is needed (`exact_lTensor_of_cochain`).

The proof here does not lift bases as the note does. It passes to `Q = P₂ / f(P₁)`, which is
finitely presented: the map `Q → P₃` induced by `g` becomes injective after `k ⊗ -` by right
exactness of the tensor product, so it is a split injection by Mathlib's
`IsLocalRing.split_injective_iff_lTensor_residueField_injective` (Nakayama in disguise), and `Q`
is free. Tensor products are taken on the left (`M ⊗ P`), as in Mathlib.

## Main results

* `injective_lTensor_gbar`: `k ⊗ Q → k ⊗ P₃` is injective, where `gbar : Q → P₃` is induced by
  `g`;
* `exists_retraction_gbar`, `free_quotient_range`: `Q → P₃` is a split injection and `Q` is free;
* `exact_lTensor_of_exact_lTensor_residueField`: the complex stays exact at `M ⊗ P₂` for every
  `R`-module `M` (the « in particular » of the note's lemma);
* `exists_isCompl_split`: the decomposition `P₂ = I ⊕ J` of the note, with `I = f(P₁)` and `J`
  free, `f : P₁ → I` split surjective and `g|_J` split injective;
* `split_injective_of_injective_lTensor_residueField`: the two-term case (the note's lemma for
  `0 → P₁ → P₂`): a map from a finite module to a finite free one, injective on the special
  fibre, is a split injection with free cokernel and stays injective after any `M ⊗ -`;
* `exact_lTensor_of_cochain`: the version for a cochain complex `(P n, d n)` indexed by `ℤ`,
  degree by degree.

## Not formalised

* The rest of hexagon:2612.04459: the cochain complex `C•(G)`, its identification with
  `Ext(G, W(M))` on the fppf site, the computation over algebraically closed fields, and the
  passage from the localisations to the global group.
* The cochain-complex version is stated for a family of linear maps, not for Mathlib's
  `HomologicalComplex (ModuleCat R) _`; the content is the same, degree by degree.

## References

* Alderliefste, hexagon:2612.04459v2 (AI-produced, checked by no person), proof of Theorem
  `van`; machine note HUA-Q04, Lemma 2.2 `lem:split-exact` and the proof of Theorem
  `thm:main-local` (a)
* Stacks Project, Tag 00NZ
-/

@[expose] public section

namespace Literature.Alderliefste2612_04459

open TensorProduct IsLocalRing

variable {R : Type*} [CommRing R]
  {P₁ P₂ P₃ : Type*} [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
  [AddCommGroup P₃] [Module R P₃]
  (f : P₁ →ₗ[R] P₂) (g : P₂ →ₗ[R] P₃)

/-- `f(P₁) ⊆ ker g`. -/
lemma range_le_ker (hgf : g ∘ₗ f = 0) : LinearMap.range f ≤ LinearMap.ker g := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hgf, LinearMap.zero_apply]

/-- The map `P₂ / f(P₁) → P₃` induced by `g`. -/
noncomputable abbrev gbar (hgf : g ∘ₗ f = 0) : (P₂ ⧸ LinearMap.range f) →ₗ[R] P₃ :=
  (LinearMap.range f).liftQ g (range_le_ker f g hgf)

lemma gbar_comp_mkQ (hgf : g ∘ₗ f = 0) : gbar f g hgf ∘ₗ (LinearMap.range f).mkQ = g :=
  Submodule.liftQ_mkQ _ _ _

/-- If `N ⊗ P₁ → N ⊗ P₂ → N ⊗ P₃` is exact, then `N ⊗ (P₂ / f(P₁)) → N ⊗ P₃` is injective
(right exactness of `N ⊗ -`). -/
lemma injective_lTensor_gbar (hgf : g ∘ₗ f = 0) (N : Type*) [AddCommGroup N] [Module R N]
    (hex : Function.Exact (f.lTensor N) (g.lTensor N)) :
    Function.Injective ((gbar f g hgf).lTensor N) := by
  have hq := lTensor_exact N f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective N (Submodule.mkQ_surjective _) y
  have hx : g.lTensor N x = 0 := by
    rw [← gbar_comp_mkQ f g hgf, LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact hy
  obtain ⟨z, rfl⟩ := (hex x).mp hx
  exact (hq _).mpr ⟨z, rfl⟩

variable [IsLocalRing R] [Module.Finite R P₂] [Module.Finite R P₃] [Module.Free R P₃]

/-- Over a local ring, with `P₂` finite and `P₃` finite free, exactness of the special fibre at
`k ⊗ P₂` makes `P₂ / f(P₁) → P₃` a split injection. -/
theorem exists_retraction_gbar (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    ∃ r : P₃ →ₗ[R] P₂ ⧸ LinearMap.range f, r ∘ₗ gbar f g hgf = LinearMap.id :=
  (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr
    (injective_lTensor_gbar f g hgf _ hex)

/-- Under the same hypotheses the cokernel `P₂ / f(P₁)` is free. -/
theorem free_quotient_range (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    Module.Free R (P₂ ⧸ LinearMap.range f) := by
  obtain ⟨r, hr⟩ := exists_retraction_gbar f g hgf hex
  have : Module.Projective R (P₂ ⧸ LinearMap.range f) := Module.Projective.of_split _ r hr
  exact Module.free_of_flat_of_isLocalRing

/-- **Lemma 2.2 of HUA-Q04, « in particular »**: over a local ring `(R, 𝔪, k)`, for a complex
`P₁ → P₂ → P₃` with `P₂` finite and `P₃` finite free, exactness at `k ⊗ P₂` implies exactness
at `M ⊗ P₂` for every `R`-module `M`. -/
theorem exact_lTensor_of_exact_lTensor_residueField (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R)))
    (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact (f.lTensor M) (g.lTensor M) := by
  obtain ⟨r, hr⟩ := exists_retraction_gbar f g hgf hex
  have hinj : Function.Injective ((gbar f g hgf).lTensor M) := by
    refine Function.HasLeftInverse.injective ⟨r.lTensor M, fun y ↦ ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
      LinearMap.id_apply]
  have hq := lTensor_exact M f.exact_map_mkQ_range (Submodule.mkQ_surjective _)
  intro x
  rw [← hq x, ← gbar_comp_mkQ f g hgf, LinearMap.lTensor_comp, LinearMap.comp_apply,
    ← map_zero ((gbar f g hgf).lTensor M)]
  exact hinj.eq_iff

/-- **Lemma 2.2 of HUA-Q04, the decomposition**: over a local ring, for a complex
`P₁ → P₂ → P₃` with `P₂`, `P₃` finite free whose special fibre is exact at `k ⊗ P₂`, there is a
decomposition `P₂ = I ⊕ J` with `I = f(P₁)`, `I` and `J` free, `f : P₁ → I` a split surjection
and `g|_J : J → P₃` a split injection (`g` vanishes on `I` by `range_le_ker`). -/
theorem exists_isCompl_split [Module.Free R P₂] (hgf : g ∘ₗ f = 0)
    (hex : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    ∃ J : Submodule R P₂, IsCompl (LinearMap.range f) J ∧
      Module.Free R (LinearMap.range f) ∧ Module.Free R J ∧
      (∃ s : LinearMap.range f →ₗ[R] P₁, f.rangeRestrict ∘ₗ s = LinearMap.id) ∧
      ∃ r : P₃ →ₗ[R] J, r ∘ₗ g.domRestrict J = LinearMap.id := by
  have := free_quotient_range f g hgf hex
  obtain ⟨rQ, hrQ⟩ := exists_retraction_gbar f g hgf hex
  set q := (LinearMap.range f).mkQ
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id
    (Submodule.mkQ_surjective _)
  have hqσ (y : P₂ ⧸ LinearMap.range f) : q (σ y) = y := LinearMap.congr_fun hσ y
  have hσinj : Function.Injective σ :=
    Function.HasLeftInverse.injective ⟨q, hqσ⟩
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.range σ) := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨y, rfl⟩
      have hy : y = 0 := by
        rw [← hqσ y]
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
      rw [hy, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x - σ (q x)) + σ (q x) := (sub_add_cancel _ _).symm
      rw [hx]
      refine Submodule.add_mem_sup ?_ ⟨q x, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mp ?_
      change q (x - σ (q x)) = 0
      rw [map_sub, hqσ, sub_self]
  let e := LinearEquiv.ofInjective σ hσinj
  have hproj : Module.Projective R (LinearMap.range f) :=
    Module.Projective.of_split (LinearMap.range f).subtype
      (Submodule.projectionOnto _ _ hcompl)
      (LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left hcompl x)
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.of_surjective (Submodule.projectionOnto _ _ hcompl)
      (Submodule.projectionOnto_surjective hcompl)
  refine ⟨LinearMap.range σ, hcompl, Module.free_of_flat_of_isLocalRing,
    Module.Free.of_equiv e, ?_, ⟨e.toLinearMap ∘ₗ rQ, ?_⟩⟩
  · exact Module.projective_lifting_property f.rangeRestrict LinearMap.id
      (LinearMap.surjective_rangeRestrict f)
  · ext ⟨x, y, rfl⟩
    have hg : g (σ y) = gbar f g hgf y :=
      (congrArg (gbar f g hgf) (hqσ y) : gbar f g hgf (q (σ y)) = _)
    simp only [LinearMap.comp_apply, LinearMap.domRestrict_apply, hg, LinearMap.id_apply]
    rw [← LinearMap.comp_apply rQ, hrQ, LinearMap.id_apply]
    rfl

omit [Module.Finite R P₂] in
/-- **The two-term case** (the note's lemma for the complex `0 → P₁ → P₂`): over a local ring,
a linear map `f : P₁ → P₂` from a finite module to a finite free one that is injective on the
special fibre is a split injection with free cokernel, and stays injective after `M ⊗ -` for
every `M`.
-/
theorem split_injective_of_injective_lTensor_residueField [Module.Finite R P₁]
    [Module.Finite R P₂] [Module.Free R P₂]
    (hf : Function.Injective (f.lTensor (ResidueField R))) :
    (∃ r : P₂ →ₗ[R] P₁, r ∘ₗ f = LinearMap.id) ∧ Module.Free R (P₂ ⧸ LinearMap.range f) ∧
      ∀ (M : Type*) [AddCommGroup M] [Module R M], Function.Injective (f.lTensor M) := by
  obtain ⟨r, hr⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective f).mpr hf
  refine ⟨⟨r, hr⟩, Module.free_of_lTensor_residueField_injective f _
    (Submodule.mkQ_surjective _) f.exact_map_mkQ_range hf, fun M _ _ ↦ ?_⟩
  refine Function.HasLeftInverse.injective ⟨r.lTensor M, fun y ↦ ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
    LinearMap.id_apply]

omit [Module.Finite R P₂] [Module.Finite R P₃] [Module.Free R P₃] in
/-- **The cochain-complex form**, as the note uses it: for a cochain complex `(P n, d n)` of
finite free modules over a local ring, exactness of the special fibre in degree `n + 1`
implies exactness of `M ⊗ P•` in degree `n + 1`, for every `M`. The statement is degreewise, so
« exact in a range of degrees » follows degree by degree, with no induction on the length. -/
theorem exact_lTensor_of_cochain {P : ℤ → Type*} [∀ n, AddCommGroup (P n)]
    [∀ n, Module R (P n)] [∀ n, Module.Finite R (P n)] [∀ n, Module.Free R (P n)]
    (d : ∀ n, P n →ₗ[R] P (n + 1)) (hd : ∀ n, d (n + 1) ∘ₗ d n = 0) (n : ℤ)
    (hex : Function.Exact ((d n).lTensor (ResidueField R))
      ((d (n + 1)).lTensor (ResidueField R)))
    (M : Type*) [AddCommGroup M] [Module R M] :
    Function.Exact ((d n).lTensor M) ((d (n + 1)).lTensor M) :=
  exact_lTensor_of_exact_lTensor_residueField (d n) (d (n + 1)) (hd n) hex M

end Literature.Alderliefste2612_04459
