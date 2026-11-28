/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder32PullbackKernelIndex
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZeroBaseChange.ModuleTraceDegreeSmallEtale
import Grothendieck.Attr

/-!
# Folder 32, pages 10–11: the trace of a finite étale component, on étale cohomology

Finding `32-pullback-kernel-index`. The page writes `(Σ d_i f_{i*} u_i^*) f^* = N` from the
identities `f_{i*} f_i^* = n_i` for the closures `f_i : Z_i → Y` of closed points of `X_η`.
`Folder32PullbackKernelIndex.lean` proves the step from the `n_i` to `N = gcd n_i`, with every
`f_{i*} f_i^* = n_i` a hypothesis. This file discharges that hypothesis for the components
`f_i` that are **finite étale of constant degree `n_i`**, with Stacks Tag 03SH.

## Main results

* `etalePullback`: for `f : T ⟶ S` finite étale, the map `H^n(S, G) → H^n(S, f_* f⁻¹ G)`
  induced by the unit `G → f_* f⁻¹ G`; through `H^n(S, f_* −) = H^n(T, −)` (Tag 03QP) it is the
  pullback `H^n(S, G) → H^n(T, f⁻¹ G)` of 03SH.
* `exists_etalePullback_comp_eq_nsmul`: for `f` finite étale of degree `d`, there is
  `t : H^n(S, f_* f⁻¹ G) → H^n(S, G)` with `t ∘ f^* = d` (the trace, Tag 03SH), for every sheaf
  `G` of `Λ`-modules, with no hypothesis on `d`.
* `exists_comp_eq_gcd_zsmul_id_of_finiteEtale` (main theorem): with `p = f^* : H^n(Y, G) → A`
  and maps `q_i : A → H^n(Y, f_{i*} f_i⁻¹ G)` with `q_i ∘ p = f_i^*` for finitely many finite étale
  `f_i` of degrees `n_i`, and further maps `t'_k : A → H^n(Y, G)` with `t'_k ∘ p = m_k` (the
  other components), some `v` has `v ∘ p = N`, `N` the gcd of the `n_i` and the `m_k`.
* `gcd_smul_eq_zero_of_finiteEtale`: then `N` kills `Ker p`.
* `injectiveResolutions_additive`, `rightDerived_additive`: the right derived functors of an
  additive functor are additive, which Mathlib does not record.

## Hypotheses

* `A`, `p` and the `q_i` (the page's `H^n(X, G_X)`, `f^*` and `u_i^*`) and the compatibility
  `q_i ∘ p = f_i^*`: there is no pullback on étale cohomology along a general proper `f` here.
* For the components that are not finite étale, the maps `t'_k` and `t'_k ∘ p = m_k` (the
  Gysin maps of § 4 for possibly singular `Z_k`).

## Implementation notes

`Stacks.EtaleCohomology.exists_etaleModule_unit_comp_eq_nsmul_of_finiteEtale` gives, on sheaves,
`r : f_* f⁻¹ G → G` with `r ∘ unit = d`; the derived functors of global sections are additive,
so `H^n(r) ∘ H^n(unit) = d`. The cohomology of `Z_i` enters through `H^n(Y, f_{i*} −)`: the
identification `H^n(Y, f_{i*} −) ≅ H^n(Z_i, −)` (Tag 03QP) is in
`ExtensionByZeroBaseChange/ModuleTraceCohomology.lean`, whose import closure contains
`StacksFrontier.RingTheory.MilnorPatching.Relative`, a module that does not compile within
15 GB of memory; it is not used here.
The step to the gcd is `Grothendieck.Folder32.exists_comp_eq_gcd_zsmul_id`, over the index
`ι ⊕ κ`. The trace obtained this way is not shown to be natural in `G`.

## Not formalised

* The closures `Z_i`, the pullbacks along `f` and `u_i`, the non-étale Gysin maps, and the
  functoriality in `G` of the combined map.

## References

* A. Grothendieck, folder 32, pp. 10–11 (finding `32-pullback-kernel-index`)
* Stacks Project, tags 03SH, 03SE
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u r

namespace Grothendieck.Folder32

section Additive

variable {C : Type*} [Category* C] [Abelian C] [HasInjectiveResolutions C] {D : Type*}
  [Category* D] [Abelian D]

/-- Taking injective resolutions, `C ⥤ K⁺(C)`, is additive: the descents of `f + g` and of
`f`, `g` summed are homotopic (`InjectiveResolution.descHomotopy`). -/
theorem injectiveResolutions_additive : (injectiveResolutions C).Additive where
  map_add {_ _ f g} := by
    exact (HomotopyCategory.eq_of_homotopy _ _ (InjectiveResolution.descHomotopy (f + g) _ _
      (by simp) (by simp [Preadditive.comp_add, Preadditive.add_comp]))).trans
      ((HomotopyCategory.quotient _ _).map_add)

attribute [local instance] injectiveResolutions_additive in
/-- The right derived functors of an additive functor are additive (Mathlib has no such
instance). -/
theorem rightDerived_additive (F : C ⥤ D) [F.Additive] (n : ℕ) : (F.rightDerived n).Additive :=
  inferInstanceAs (injectiveResolutions C ⋙ F.mapHomotopyCategory _ ⋙
    HomotopyCategory.homologyFunctor D _ n).Additive

end Additive

attribute [local instance] rightDerived_additive

variable (Λ : Type r) [Ring Λ]

/-- The pullback along a finite étale `f : T ⟶ S`, as the map `H^n(S, G) → H^n(S, f_* f⁻¹ G)`
induced by the unit `G → f_* f⁻¹ G` (Tag 03SH). -/
noncomputable def etalePullback {S T : Scheme.{u}} (f : T ⟶ S) [IsFinite f] [Etale f] (n : ℕ)
    (G : EtaleModules.{u, r} Λ S) :
    ((etaleModuleGlobalSections.{u, r} Λ S).rightDerived n).obj G ⟶
      ((etaleModuleGlobalSections.{u, r} Λ S).rightDerived n).obj
        ((etaleModuleDirectImage.{u, r} Λ f).obj ((etaleModuleInverseImage.{u, r} Λ f).obj G)) :=
  ((etaleModuleGlobalSections.{u, r} Λ S).rightDerived n).map
    ((etaleModuleInverseImageAdj.{u, r} Λ f).unit.app G)

/-- **The trace of a finite étale map on cohomology (Tag 03SH).** For `f : T ⟶ S` finite étale
of degree `d` and every sheaf `G` of `Λ`-modules on `S_ét`, some
`t : H^n(S, f_* f⁻¹ G) → H^n(S, G)` has `t ∘ f^* = d`: the page's `f_{i*} f_i^* = n_i` for a
finite étale component. -/
@[montpellier "32, 10"]
theorem exists_etalePullback_comp_eq_nsmul {S T : Scheme.{u}} (f : T ⟶ S) [IsFinite f]
    [Etale f] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (n : ℕ)
    (G : EtaleModules.{u, r} Λ S) :
    ∃ t, etalePullback Λ f n G ≫ t = d • 𝟙 _ := by
  obtain ⟨ρ, hρ⟩ := exists_etaleModule_unit_comp_eq_nsmul_of_finiteEtale Λ f d G
  refine ⟨((etaleModuleGlobalSections.{u, r} Λ S).rightDerived n).map ρ, ?_⟩
  rw [etalePullback, ← CategoryTheory.Functor.map_comp, hρ, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id]

/-- **Folder 32, p. 10, with the finite étale components discharged (Tag 03SH).** Let
`p : H^n(Y, G) → A` (the page's `f^*`). Suppose given finitely many finite étale `f_i : Z_i → Y`
of degrees `n_i` with maps `q_i : A → H^n(Y, f_{i*} f_i⁻¹ G)` such that `q_i ∘ p = f_i^*` (the
page's `u_i^*`, a hypothesis), and finitely many `t'_k : A → H^n(Y, G)` with `t'_k ∘ p = m_k`
(the other components, a hypothesis). Then `v ∘ p = N` for some `v`, `N` the gcd of the `n_i`
and the `m_k`. -/
@[montpellier "32, 10"]
theorem exists_comp_eq_gcd_zsmul_id_of_finiteEtale {Y : Scheme.{u}} (n : ℕ)
    (G : EtaleModules.{u, r} Λ Y) {A : ModuleCat.{max (u + 1) r} Λ}
    (p : ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj G ⟶ A)
    {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ Y)
    [∀ i, IsFinite (f i)] [∀ i, Etale (f i)] (deg : ι → ℕ)
    [∀ i, Stacks.Morphisms.IsFiniteLocallyFreeOfRank (f i) (deg i)]
    (q : ∀ i, A ⟶ ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj
      ((etaleModuleDirectImage.{u, r} Λ (f i)).obj
        ((etaleModuleInverseImage.{u, r} Λ (f i)).obj G)))
    (hq : ∀ i ∈ s, p ≫ q i = etalePullback Λ (f i) n G)
    (t' : κ → (A ⟶ ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj G)) (m : κ → ℤ)
    (ht' : ∀ k ∈ s', p ≫ t' k = m k • 𝟙 _) :
    ∃ v, p ≫ v = (s.disjSum s').gcd (Sum.elim (fun i => (deg i : ℤ)) m) • 𝟙 _ := by
  choose tr htr using fun i => exists_etalePullback_comp_eq_nsmul Λ (f i) (deg i) n G
  obtain ⟨d, hd⟩ := exists_comp_eq_gcd_zsmul_id (s.disjSum s') p
    (Sum.elim (fun i => q i ≫ tr i) t') (Sum.elim (fun i => (deg i : ℤ)) m) <| by
      rintro (i | k) h
      · rw [Finset.inl_mem_disjSum] at h
        simp [← Category.assoc, hq i h, htr]
      · rw [Finset.inr_mem_disjSum] at h
        exact ht' k h
  exact ⟨_, hd⟩

/-- **Folder 32, p. 11, with the finite étale components discharged.** Under the hypotheses of
`exists_comp_eq_gcd_zsmul_id_of_finiteEtale`, the gcd of the `n_i` and the `m_k` kills
`Ker p`. -/
@[montpellier "32, 11"]
theorem gcd_smul_eq_zero_of_finiteEtale {Y : Scheme.{u}} (n : ℕ)
    (G : EtaleModules.{u, r} Λ Y) {A : ModuleCat.{max (u + 1) r} Λ}
    (p : ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj G ⟶ A)
    {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (Z : ι → Scheme.{u}) (f : ∀ i, Z i ⟶ Y)
    [∀ i, IsFinite (f i)] [∀ i, Etale (f i)] (deg : ι → ℕ)
    [∀ i, Stacks.Morphisms.IsFiniteLocallyFreeOfRank (f i) (deg i)]
    (q : ∀ i, A ⟶ ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj
      ((etaleModuleDirectImage.{u, r} Λ (f i)).obj
        ((etaleModuleInverseImage.{u, r} Λ (f i)).obj G)))
    (hq : ∀ i ∈ s, p ≫ q i = etalePullback Λ (f i) n G)
    (t' : κ → (A ⟶ ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj G)) (m : κ → ℤ)
    (ht' : ∀ k ∈ s', p ≫ t' k = m k • 𝟙 _)
    {x : ((etaleModuleGlobalSections.{u, r} Λ Y).rightDerived n).obj G} (hx : p x = 0) :
    (s.disjSum s').gcd (Sum.elim (fun i => (deg i : ℤ)) m) • x = 0 := by
  obtain ⟨v, hv⟩ :=
    exists_comp_eq_gcd_zsmul_id_of_finiteEtale Λ n G p s s' Z f deg q hq t' m ht'
  have := congrArg (fun φ => φ.hom x) hv
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero, ModuleCat.hom_zsmul,
    ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply] at this
  exact this.symm

end Grothendieck.Folder32
