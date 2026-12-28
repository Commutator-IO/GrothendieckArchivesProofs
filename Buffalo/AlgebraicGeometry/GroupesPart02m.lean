/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02l
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Parts 02 and 03: étale groups, components, torsors as Galois sets

Consequences of the equivalence of `GroupesPart02l` between étale `k`-schemes `X` and sets `X(Ω)`
with a continuous action of `π = Gal(Ω/k)`: entries `3ULFIl_2Wis-3771`, `-6157`,
`-6289`, `-6489`, `-6553`, `-6815`, `-17820` of `docs/buffalo-groupes/index.tex`.

## Main results

* `EtalePi.exists_grp_of_action`, `EtalePi.existsUnique_monHom`: étale groups over `k` are the
  groups with a continuous action of `π`.
* `EtalePi.connected_tfae`, `EtalePi.orbitEquiv`, `EtalePi.compact_iff_finite`.
* `EtalePi.mono_tfae`, `EtalePi.epi_tfae`: monomorphisms and epimorphisms.
* `EtalePi.torsor_iff`, `EtalePi.torsor_hom_existsUnique`: torsors under a constant group.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02.EtalePi

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-! ## Points and orbits -/

section Orbits

variable [IsSepClosed Ω] [IsGalois k Ω]

/-- The point of `X` under a geometric point. -/
noncomputable def under {X : Over (Spec (.of k))} (p : sp k Ω ⟶ X) : X.left :=
  p.left (default : PrimeSpectrum Ω)

omit [IsSepClosed Ω] [IsGalois k Ω] in
theorem under_comp {X Y : Over (Spec (.of k))} (p : sp k Ω ⟶ X) (f : X ⟶ Y) :
    under (p ≫ f) = f.left (under p) := rfl

omit [IsSepClosed Ω] [IsGalois k Ω] in
theorem under_smul {X : Over (Spec (.of k))} (σ : Gal(Ω/k)) (p : sp k Ω ⟶ X) :
    under (σ • p) = under p :=
  congrArg p.left (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)

omit [IsGalois k Ω] in
theorem under_chart (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) :
    under (spMap (chartField Ω X x).val ≫ chart Ω X x) = x := by
  have h : under (spMap (chartField Ω X x).val ≫ chart Ω X x) ∈
      Set.range (chart Ω X x).left := ⟨_, rfl⟩
  rwa [range_chart] at h

variable (Ω) in
omit [IsGalois k Ω] in
theorem under_surjective (X : Over (Spec (.of k))) [Etale X.hom] :
    Function.Surjective (under : (sp k Ω ⟶ X) → X.left) :=
  fun x ↦ ⟨_, under_chart X x⟩

theorem exists_smul_eq_chart (X : Over (Spec (.of k))) [Etale X.hom] (p : sp k Ω ⟶ X) :
    ∃ σ : Gal(Ω/k),
      p = σ • (spMap (chartField Ω X (under p)).val ≫ chart Ω X (under p)) := by
  obtain ⟨x, σ, rfl⟩ := exists_eq_chart X p
  rw [under_smul, under_chart]
  exact ⟨σ, rfl⟩

/-- Two geometric points of an étale scheme lie over the same point iff `π` exchanges them. -/
theorem under_eq_iff (X : Over (Spec (.of k))) [Etale X.hom] (p q : sp k Ω ⟶ X) :
    under p = under q ↔ ∃ σ : Gal(Ω/k), σ • q = p := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_smul_eq_chart X p
    obtain ⟨τ, hτ⟩ := exists_smul_eq_chart X q
    rw [← h] at hτ
    refine ⟨σ * τ⁻¹, ?_⟩
    rw [mul_smul, inv_smul_eq_iff.mpr hτ, ← hσ]
  · rintro ⟨σ, rfl⟩
    exact under_smul σ q

variable (Ω) in
/-- The points of an étale `k`-scheme are the orbits of `π` on the geometric points. -/
noncomputable def pointEquiv (X : Over (Spec (.of k))) [Etale X.hom] :
    MulAction.orbitRel.Quotient Gal(Ω/k) (sp k Ω ⟶ X) ≃ X.left :=
  Equiv.ofBijective
    (Quotient.lift under fun p q (h : p ∈ MulAction.orbit Gal(Ω/k) q) ↦
      (under_eq_iff X p q).mpr h) (by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      exact Quotient.sound ((under_eq_iff X p q).mp h)
    · intro x
      obtain ⟨p, hp⟩ := under_surjective Ω X x
      exact ⟨Quotient.mk _ p, hp⟩)

theorem discrete_of_etale (X : Over (Spec (.of k))) [Etale X.hom] : DiscreteTopology X.left :=
  have := (discreteTopology_of_etale X).1
  inferInstance

variable (Ω) in
/-- 3ULFIl_2Wis-6289 (1:44:49) [prop] The connected components of an étale `k`-scheme `X`
correspond to the orbits of `π` on `X(Ω)`. -/
@[buffalo "3ULFIl_2Wis-6289"]
noncomputable def orbitEquiv (X : Over (Spec (.of k))) [Etale X.hom] :
    MulAction.orbitRel.Quotient Gal(Ω/k) (sp k Ω ⟶ X) ≃ ConnectedComponents X.left :=
  have := discrete_of_etale X
  (pointEquiv Ω X).trans (Equiv.ofBijective ((↑) : X.left → ConnectedComponents X.left)
    ⟨fun x y h ↦ by
      have h1 := ConnectedComponents.coe_eq_coe'.mp h
      rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at h1,
     ConnectedComponents.surjective_coe⟩)

variable (Ω) in
/-- 3ULFIl_2Wis-6289 (1:44:49) [prop] An étale `k`-scheme `X` is quasi-compact iff `X(Ω)` is
finite. -/
@[buffalo "3ULFIl_2Wis-6289"]
theorem compact_iff_finite (X : Over (Spec (.of k))) [Etale X.hom] :
    CompactSpace X.left ↔ Finite (sp k Ω ⟶ X) := by
  have := discrete_of_etale X
  constructor
  · intro _
    have : Finite X.left := finite_of_compact_of_discrete
    refine Set.finite_univ_iff.mp (Set.Finite.of_finite_fibers
      (under : (sp k Ω ⟶ X) → X.left) (Set.toFinite _) fun x _ ↦ ?_)
    let p := spMap (chartField Ω X x).val ≫ chart Ω X x
    have hs : (under : (sp k Ω ⟶ X) → X.left) ⁻¹' {x} ⊆ MulAction.orbit Gal(Ω/k) p := by
      intro q hq
      exact (under_eq_iff X q p).mp ((show under q = x from hq).trans (under_chart X x).symm)
    refine Set.Finite.subset ?_ (Set.inter_subset_right.trans hs)
    have : Finite (Gal(Ω/k) ⧸ MulAction.stabilizer Gal(Ω/k) p) :=
      Subgroup.quotient_finite_of_isOpen _ (isOpen_stabilizer X p)
    have : Finite (MulAction.orbit Gal(Ω/k) p) := Finite.of_equiv _
      (MulAction.orbitEquivQuotientStabilizer Gal(Ω/k) p).symm
    exact Set.toFinite _
  · intro _
    have : Finite X.left := Finite.of_surjective _ (under_surjective Ω X)
    infer_instance

variable (Ω) in
/-- 3ULFIl_2Wis-6157 (1:42:37) [prop] For an étale `k`-scheme `X`, the following are equivalent:
`X` is connected and non-empty; `X` is the spectrum of a finite separable extension of `k`; `X(Ω)`
is non-empty and `π` acts transitively on it. -/
@[buffalo "3ULFIl_2Wis-6157"]
theorem connected_tfae (X : Over (Spec (.of k))) [Etale X.hom] : List.TFAE [
    ConnectedSpace X.left,
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), FiniteDimensional k K ∧
      Algebra.IsSeparable k K ∧ Nonempty (X ≅ sp k K),
    Nonempty (sp k Ω ⟶ X) ∧ MulAction.IsPretransitive Gal(Ω/k) (sp k Ω ⟶ X)] := by
  have := discrete_of_etale X
  tfae_have 1 → 2 := by
    intro _
    have hsub : Subsingleton X.left := subsingleton_of_preconnected_totallyDisconnected
    obtain ⟨x⟩ : Nonempty X.left := inferInstance
    have h1 : IsIso (chart Ω X x).left := by
      apply isIso_of_isOpenImmersion_of_opensRange_eq_top
      ext y
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      change y ∈ Set.range (chart Ω X x).left
      rw [range_chart]
      exact Subsingleton.elim _ _
    have h1' : IsIso ((Over.forget _).map (chart Ω X x)) := h1
    have h2 : IsIso (chart Ω X x) := isIso_of_reflects_iso _ (Over.forget _)
    exact ⟨chartField Ω X x, inferInstance, inferInstance, inferInstance,
      Algebra.isSeparable_tower_bot_of_isSeparable k _ Ω, ⟨(asIso (chart Ω X x)).symm⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨K, _, _, -, -, ⟨e⟩⟩
    have h1 : (Spec (.of K) : Scheme.{u}) ≃ₜ X.left :=
      ((Over.forget _).mapIso e.symm).hom.homeomorph
    have : ConnectedSpace (Spec (.of K)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum K))
    exact h1.surjective.connectedSpace h1.continuous
  tfae_have 1 → 3 := by
    intro _
    have hsub : Subsingleton X.left := subsingleton_of_preconnected_totallyDisconnected
    obtain ⟨x⟩ : Nonempty X.left := inferInstance
    obtain ⟨p, -⟩ := under_surjective Ω X x
    exact ⟨⟨p⟩, ⟨fun p q ↦ (under_eq_iff X q p).mp (Subsingleton.elim _ _)⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨⟨p⟩, h⟩
    have : Subsingleton X.left := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨p, rfl⟩ := under_surjective Ω X x
      obtain ⟨q, rfl⟩ := under_surjective Ω X y
      exact (under_eq_iff X p q).mpr (h.exists_smul_eq q p)
    have : Nonempty X.left := ⟨under p⟩
    exact { toPreconnectedSpace := inferInstance, toNonempty := this }
  tfae_finish

end Orbits

/-! ## Monomorphisms, epimorphisms, isomorphisms -/

section Morphisms

variable [IsSepClosed Ω] [IsGalois k Ω]

variable (Ω) in
/-- A morphism of étale `k`-schemes is an isomorphism iff it is bijective on geometric points. -/
theorem isIso_iff_bijective {X Y : Over (Spec (.of k))} [Etale X.hom] [Etale Y.hom] (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective fun p : sp k Ω ⟶ X ↦ p ≫ f := by
  constructor
  · intro _
    exact ⟨fun p q h ↦ (cancel_mono f).mp h, fun q ↦ ⟨q ≫ inv f, by simp⟩⟩
  · intro h
    let e := Equiv.ofBijective _ h
    have he : ∀ p, e p = p ≫ f := fun _ ↦ rfl
    obtain ⟨g, hg⟩ := exists_hom_of_equivariant (X := Y) (Y := X) (fun q ↦ e.symm q) fun σ q ↦ by
      rw [Equiv.symm_apply_eq, he, smul_comp, ← he, Equiv.apply_symm_apply]
    refine ⟨g, hom_ext_points (Ω := Ω) fun p ↦ ?_, hom_ext_points (Ω := Ω) fun q ↦ ?_⟩
    · rw [← Category.assoc, hg, Category.comp_id, Equiv.symm_apply_eq]
      exact (he p).symm
    · rw [← Category.assoc, hg, Category.comp_id, ← he, Equiv.apply_symm_apply]

variable (Ω) in
omit [IsGalois k Ω] in
/-- 3ULFIl_2Wis-6489 (1:48:09) [prop] A morphism of étale `k`-schemes is a monomorphism (among
étale `k`-schemes) iff it is injective on geometric points, iff it is a monomorphism in the category
of all schemes. -/
@[buffalo "3ULFIl_2Wis-6489"]
theorem mono_tfae {X Y : (Spec (.of k)).Etale} (f : X ⟶ Y) : List.TFAE [
    Mono f,
    Function.Injective fun p : sp k Ω ⟶ (Scheme.Etale.forget _).obj X ↦
      p ≫ (Scheme.Etale.forget _).map f,
    Mono ((Scheme.Etale.forget _).map f).left] := by
  tfae_have 1 → 3 := by
    intro _
    have : Mono ((Scheme.Etale.forget _).map f) := inferInstance
    infer_instance
  tfae_have 3 → 2 := by
    intro _ p q h
    have : Mono ((Scheme.Etale.forget _).map f) := Over.mono_of_mono_left _
    exact (cancel_mono ((Scheme.Etale.forget _).map f)).mp h
  tfae_have 2 → 1 := by
    intro h
    refine ⟨fun {Z} g g' hg ↦ (Scheme.Etale.forget _).map_injective ?_⟩
    have : Etale ((Scheme.Etale.forget _).obj Z).hom := Z.prop
    refine hom_ext_points (Ω := Ω) fun p ↦ h ?_
    change (p ≫ _) ≫ _ = (p ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hg]
  tfae_finish

variable (Ω) in
/-- 3ULFIl_2Wis-6489 (1:48:09) [prop] A morphism of étale `k`-schemes is an epimorphism (among
étale `k`-schemes) iff it is surjective on geometric points, iff it is surjective, iff it is an
epimorphism in the category of all schemes. -/
@[buffalo "3ULFIl_2Wis-6489"]
theorem epi_tfae {X Y : (Spec (.of k)).Etale} (f : X ⟶ Y) : List.TFAE [
    Epi f,
    Function.Surjective fun p : sp k Ω ⟶ (Scheme.Etale.forget _).obj X ↦
      p ≫ (Scheme.Etale.forget _).map f,
    Surjective ((Scheme.Etale.forget _).map f).left,
    Epi ((Scheme.Etale.forget _).map f).left] := by
  let F := Scheme.Etale.forget (Spec (.of k))
  have hX : Etale (F.obj X).hom := X.prop
  have hY : Etale (F.obj Y).hom := Y.prop
  tfae_have 1 → 2 := by
    intro _
    let _ : MulAction Gal(Ω/k) (ULift.{u} Prop) :=
      { smul := fun _ a ↦ a, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    obtain ⟨T, hT, e, he⟩ := exists_scheme_of_action (k := k) (Ω := Ω) (ULift.{u} Prop) fun a ↦ by
      convert isOpen_univ
      ext σ
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_univ, iff_true]
      rfl
    have he' : ∀ (σ : Gal(Ω/k)) a, σ • e a = e a := fun σ a ↦ (he σ a).symm
    let S : Set (sp k Ω ⟶ F.obj Y) := Set.range fun p : sp k Ω ⟶ F.obj X ↦ p ≫ F.map f
    have hS : ∀ (σ : Gal(Ω/k)) q, σ • q ∈ S ↔ q ∈ S := by
      have key : ∀ (σ : Gal(Ω/k)) q, q ∈ S → σ • q ∈ S := by
        rintro σ _ ⟨p, rfl⟩
        exact ⟨σ • p, smul_comp σ p _⟩
      refine fun σ q ↦ ⟨fun h ↦ ?_, key σ q⟩
      have := key σ⁻¹ _ h
      rwa [inv_smul_smul] at this
    obtain ⟨g₁, hg₁⟩ := exists_hom_of_equivariant (Ω := Ω) (X := F.obj Y) (Y := T)
      (fun q ↦ e ⟨q ∈ S⟩) fun σ q ↦ by rw [he', propext (hS σ q)]
    obtain ⟨g₂, hg₂⟩ := exists_hom_of_equivariant (Ω := Ω) (X := F.obj Y) (Y := T)
      (fun q ↦ e ⟨True⟩) fun σ q ↦ by rw [he']
    let T' : (Spec (.of k)).Etale := Scheme.Etale.mk T.hom
    obtain ⟨h₁, hh₁⟩ := F.map_surjective (X := Y) (Y := T') g₁
    obtain ⟨h₂, hh₂⟩ := F.map_surjective (X := Y) (Y := T') g₂
    have h12 : f ≫ h₁ = f ≫ h₂ := by
      apply F.map_injective
      refine hom_ext_points (Ω := Ω) fun p ↦ ?_
      rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, hh₁, hh₂]
      refine (hg₁ _).trans (Eq.trans ?_ (hg₂ _).symm)
      congr 2
      exact propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨p, rfl⟩⟩
    have h3 : g₁ = g₂ := by rw [← hh₁, ← hh₂, (cancel_epi f).mp h12]
    intro q
    have h4 : e ⟨q ∈ S⟩ = e ⟨True⟩ := by rw [← hg₁, ← hg₂ q, h3]
    exact of_eq_true (congrArg ULift.down (e.injective h4))
  tfae_have 2 → 3 := by
    intro h
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨q, rfl⟩ := under_surjective Ω (F.obj Y) y
    obtain ⟨p, rfl⟩ := h q
    exact ⟨under p, rfl⟩
  tfae_have 3 → 4 := by
    intro _
    have : Etale (F.map f).left := (inferInstance : Etale f.left)
    exact Flat.epi_of_flat_of_surjective _
  tfae_have 4 → 1 := by
    intro _
    have : Epi (F.map f) := Over.epi_of_epi_left _
    exact F.epi_of_epi_map this
  tfae_finish

end Morphisms

/-! ## Étale groups -/

section Groups

open MonoidalCategory CartesianMonoidalCategory MonObj

instance {X Y : Over (Spec (.of k))} [Etale X.hom] [Etale Y.hom] : Etale (X ⊗ Y).hom :=
  (inferInstance : Etale (pullback.fst X.hom Y.hom ≫ X.hom))

instance : Etale (𝟙_ (Over (Spec (.of k)))).hom := (inferInstance : Etale (𝟙 (Spec (.of k))))

/-- `π` acts on the group `G(Ω)` by automorphisms. -/
noncomputable instance {G : Over (Spec (.of k))} [GrpObj G] :
    MulDistribMulAction Gal(Ω/k) (sp k Ω ⟶ G) where
  smul_mul σ p q := comp_mul (spMap σ.toAlgHom) p q
  smul_one σ := comp_one (spMap σ.toAlgHom)

variable [IsSepClosed Ω] [IsGalois k Ω]

/-- 3ULFIl_2Wis-3771 (1:02:51) [prop] For `G` an étale `k`-group and `H` any `k`-group, the
homomorphisms `G → H` are the `π`-equivariant homomorphisms `G(Ω) → H(Ω)`. -/
@[buffalo "3ULFIl_2Wis-3771"]
theorem existsUnique_monHom {G H : Over (Spec (.of k))} [Etale G.hom] [GrpObj G] [GrpObj H]
    (φ : (sp k Ω ⟶ G) →* (sp k Ω ⟶ H)) (hφ : ∀ (σ : Gal(Ω/k)) p, φ (σ • p) = σ • φ p) :
    ∃! f : G ⟶ H, IsMonHom f ∧ ∀ p : sp k Ω ⟶ G, p ≫ f = φ p := by
  obtain ⟨f, hf⟩ := exists_hom_of_equivariant (fun p ↦ φ p) hφ
  refine ⟨f, ⟨⟨?_, ?_⟩, hf⟩, fun g hg ↦ hom_ext_points (Ω := Ω) fun p ↦ (hg.2 p).trans (hf p).symm⟩
  · refine hom_ext_points (Ω := Ω) fun p ↦ ?_
    have h1 : ∀ {K : Over (Spec (.of k))} [GrpObj K], p ≫ η[K] = 1 := fun {K} _ ↦ by
      rw [Hom.one_def, toUnit_unique p (toUnit _)]
    rw [← Category.assoc, h1, h1, hf, map_one]
  · refine hom_ext_points (Ω := Ω) fun p ↦ ?_
    have h1 : p ≫ μ[G] = (p ≫ fst G G) * (p ≫ snd G G) := by
      rw [← comp_mul, ← mul_eq_mul]
    have h2 : p ≫ (f ⊗ₘ f) ≫ μ[H] = (p ≫ fst G G ≫ f) * (p ≫ snd G G ≫ f) := by
      rw [mul_eq_mul, comp_mul, comp_mul, tensorHom_fst, tensorHom_snd]
    rw [← Category.assoc, h1, h2, hf, map_mul, ← hf, ← hf, Category.assoc, Category.assoc]

/-- 3ULFIl_2Wis-3771 (1:02:51) [prop] **Every group `Γ` with an action of `π` by automorphisms and
open stabilizers is `G(Ω)` for an étale `k`-group scheme `G`.** With `existsUnique_monHom` and
`isOpen_stabilizer`, this is the correspondence between étale `k`-groups and groups with a
continuous action of `π`. -/
@[buffalo "3ULFIl_2Wis-3771"]
theorem exists_grp_of_action (Γ : Type u) [Group Γ] [MulDistribMulAction Gal(Ω/k) Γ]
    (hΓ : ∀ a : Γ, IsOpen (MulAction.stabilizer Gal(Ω/k) a : Set Gal(Ω/k))) :
    ∃ (G : Over (Spec (.of k))) (_ : Etale G.hom) (_ : GrpObj G) (e : Γ ≃* (sp k Ω ⟶ G)),
      ∀ (σ : Gal(Ω/k)) a, e (σ • a) = σ • e a := by
  obtain ⟨X, hX, e, he⟩ := exists_scheme_of_action (k := k) (Ω := Ω) Γ hΓ
  have he' : ∀ (σ : Gal(Ω/k)) p, e.symm (σ • p) = σ • e.symm p := fun σ p ↦ by
    rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  obtain ⟨m, hm⟩ := exists_hom_of_equivariant (X := X ⊗ X) (Y := X)
    (fun p : sp k Ω ⟶ X ⊗ X ↦ e (e.symm (p ≫ fst X X) * e.symm (p ≫ snd X X))) fun σ p ↦ by
      rw [smul_comp, smul_comp, he', he', ← smul_mul', he]
  obtain ⟨o, ho⟩ := exists_hom_of_equivariant (X := 𝟙_ (Over (Spec (.of k)))) (Y := X)
    (fun _ : sp k Ω ⟶ 𝟙_ _ ↦ e 1) fun σ p ↦ by rw [← he, smul_one]
  obtain ⟨i, hi⟩ := exists_hom_of_equivariant (X := X) (Y := X)
    (fun p : sp k Ω ⟶ X ↦ e (e.symm p)⁻¹) fun σ p ↦ by rw [he', ← smul_inv', he]
  have hm' : ∀ {Z : Over (Spec (.of k))} (p : sp k Ω ⟶ Z) (f : Z ⟶ X ⊗ X),
      p ≫ f ≫ m = e (e.symm (p ≫ f ≫ fst X X) * e.symm (p ≫ f ≫ snd X X)) := fun p f ↦ by
    rw [← Category.assoc, hm, Category.assoc, Category.assoc]
  have ho' : ∀ {Z : Over (Spec (.of k))} (p : sp k Ω ⟶ Z) (f : Z ⟶ 𝟙_ _),
      p ≫ f ≫ o = e 1 := fun p f ↦ by rw [← Category.assoc, ho]
  let _ : GrpObj X :=
    { one := o
      mul := m
      inv := i
      one_mul := hom_ext_points (Ω := Ω) fun p ↦ by
        rw [hm', whiskerRight_fst, whiskerRight_snd, ho', e.symm_apply_apply, _root_.one_mul,
          e.apply_symm_apply, leftUnitor_hom]
      mul_one := hom_ext_points (Ω := Ω) fun p ↦ by
        rw [hm', whiskerLeft_fst, whiskerLeft_snd, ho', e.symm_apply_apply, _root_.mul_one,
          e.apply_symm_apply, rightUnitor_hom]
      mul_assoc := hom_ext_points (Ω := Ω) fun p ↦ by
        have h1 : p ≫ m ▷ X ≫ m = e (e.symm (p ≫ fst (X ⊗ X) X ≫ fst X X) *
            e.symm (p ≫ fst (X ⊗ X) X ≫ snd X X) * e.symm (p ≫ snd (X ⊗ X) X)) := by
          rw [hm', whiskerRight_fst, whiskerRight_snd, hm', e.symm_apply_apply]
        have h2 : p ≫ (α_ X X X).hom ≫ X ◁ m ≫ m = e (e.symm (p ≫ fst (X ⊗ X) X ≫ fst X X) *
            (e.symm (p ≫ fst (X ⊗ X) X ≫ snd X X) * e.symm (p ≫ snd (X ⊗ X) X))) := by
          rw [← Category.assoc (α_ X X X).hom, hm', Category.assoc, Category.assoc,
            whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst, ← Category.assoc (α_ X X X).hom,
            hm', e.symm_apply_apply, Category.assoc, Category.assoc, associator_hom_snd_fst,
            associator_hom_snd_snd]
        exact h1.trans ((congrArg e (_root_.mul_assoc _ _ _)).trans h2.symm)
      left_inv := hom_ext_points (Ω := Ω) fun p ↦ by
        rw [hm', lift_fst, lift_snd, ho', hi, Category.comp_id, e.symm_apply_apply,
          inv_mul_cancel]
      right_inv := hom_ext_points (Ω := Ω) fun p ↦ by
        rw [hm', lift_fst, lift_snd, ho', hi, Category.comp_id, e.symm_apply_apply,
          mul_inv_cancel] }
  refine ⟨X, hX, ‹_›, { e with map_mul' := fun a b ↦ ?_ }, he⟩
  change e (a * b) = e a * e b
  have h1 : e a * e b = lift (e a) (e b) ≫ m := Hom.mul_def _ _
  rw [h1, hm, lift_fst, lift_snd, e.symm_apply_apply, e.symm_apply_apply]

/-- 3ULFIl_2Wis-17820 (4:57:00) [prop] Étale groups over `k` correspond to abstract groups `Γ`
with a continuous action of `π`, continuous meaning that the stabilizer of each element is open:
for `G` étale, the stabilizers of `G(Ω)` are open and `π` acts by automorphisms; every `Γ` arises;
an isomorphism `G(Ω) ≃* H(Ω)` commuting with `π` comes from a unique isomorphism of groups. -/
@[buffalo "3ULFIl_2Wis-17820"]
theorem etale_groups :
    (∀ (G : Over (Spec (.of k))) [Etale G.hom] [GrpObj G],
      (∀ p : sp k Ω ⟶ G, IsOpen (MulAction.stabilizer Gal(Ω/k) p : Set Gal(Ω/k))) ∧
      ∀ (σ : Gal(Ω/k)) (p q : sp k Ω ⟶ G), σ • (p * q) = σ • p * σ • q) ∧
    (∀ (Γ : Type u) [Group Γ] [MulDistribMulAction Gal(Ω/k) Γ],
      (∀ a : Γ, IsOpen (MulAction.stabilizer Gal(Ω/k) a : Set Gal(Ω/k))) →
      ∃ (G : Over (Spec (.of k))) (_ : Etale G.hom) (_ : GrpObj G) (e : Γ ≃* (sp k Ω ⟶ G)),
        ∀ (σ : Gal(Ω/k)) a, e (σ • a) = σ • e a) ∧
    (∀ (G H : Over (Spec (.of k))) [Etale G.hom] [Etale H.hom] [GrpObj G] [GrpObj H]
      (φ : (sp k Ω ⟶ G) ≃* (sp k Ω ⟶ H)), (∀ (σ : Gal(Ω/k)) p, φ (σ • p) = σ • φ p) →
      ∃! f : G ⟶ H, IsMonHom f ∧ IsIso f ∧ ∀ p : sp k Ω ⟶ G, p ≫ f = φ p) := by
  refine ⟨fun G _ _ ↦ ⟨isOpen_stabilizer G, smul_mul'⟩, fun Γ _ _ h ↦ exists_grp_of_action Γ h,
    fun G H _ _ _ _ φ hφ ↦ ?_⟩
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := existsUnique_monHom φ.toMonoidHom hφ
  refine ⟨f, ⟨hf, (isIso_iff_bijective Ω f).mpr ?_, hf'⟩, fun g hg ↦ hu g ⟨hg.1, hg.2.2⟩⟩
  convert φ.bijective using 1
  exact funext hf'

end Groups

/-! ## Torsors under a constant group -/

section Torsors

variable [IsSepClosed Ω] [IsGalois k Ω]
variable {G : Type u} [Group G] {X : Over (Spec (.of k))}

/-- The map `G_k × X → X × X`, `(g, x) ↦ (g x, x)`, for an abstract group `G` acting on `X`. The
source is the sum of copies of `X` indexed by `G`. -/
noncomputable def shearConst (a : G →* Aut X) :
    Over.mk (Sigma.desc fun _ : G ↦ X.hom) ⟶ Over.mk (pullback.fst X.hom X.hom ≫ X.hom) :=
  Over.homMk (Sigma.desc fun g ↦ pullback.lift (a g).asIso.hom.left (𝟙 _) (by
    rw [Over.w, Category.id_comp])) (by
    refine Sigma.hom_ext _ _ fun g ↦ ?_
    dsimp only [Over.mk_hom]
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, pullback.lift_fst_assoc, Over.w])

/-- The action of `G` on the geometric points. -/
noncomputable abbrev ptAct (Ω : Type u) [Field Ω] [Algebra k Ω] (a : G →* Aut X) (g : G)
    (p : sp k Ω ⟶ X) : sp k Ω ⟶ X := p ≫ (a g).asIso.hom

/-- 3ULFIl_2Wis-6553 (1:49:13) [prop] Let `G` be a discrete group acting on an étale `k`-scheme
`X`. Then `X` is a torsor under the constant group `G_k` (`X ≠ ∅` and `G_k × X → X × X`,
`(g, x) ↦ (g x, x)`, is an isomorphism) iff `X(Ω)` is a `G`-torsor of sets: non-empty, with `G`
acting simply transitively. -/
@[buffalo "3ULFIl_2Wis-6553"]
theorem torsor_iff [Etale X.hom] (a : G →* Aut X) :
    (Nonempty X.left ∧ IsIso (shearConst a)) ↔
      Nonempty (sp k Ω ⟶ X) ∧ ∀ p q : sp k Ω ⟶ X, ∃! g : G, ptAct Ω a g p = q := by
  have hne : Nonempty X.left ↔ Nonempty (sp k Ω ⟶ X) :=
    ⟨fun ⟨x⟩ ↦ ⟨(under_surjective Ω X x).choose⟩, fun ⟨p⟩ ↦ ⟨under p⟩⟩
  have := isZariskiLocalAtSource_etale.{u}
  have h1 : Etale (Over.mk (Sigma.desc fun _ : G ↦ X.hom)).hom :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun _ ↦ (inferInstance : Etale X.hom)
  have h2 : Etale (Over.mk (pullback.fst X.hom X.hom ≫ X.hom)).hom :=
    (inferInstance : Etale (pullback.fst X.hom X.hom ≫ X.hom))
  let ι : G → (X ⟶ Over.mk (Sigma.desc fun _ : G ↦ X.hom)) := fun g ↦
    Over.homMk (Sigma.ι (fun _ : G ↦ X.left) g) (Sigma.ι_comp_desc _ _)
  have hι : ∀ g, IsOpenImmersion (ι g).left := fun g ↦
    (inferInstance : IsOpenImmersion (Sigma.ι (fun _ : G ↦ X.left) g))
  have hιm : ∀ g, Mono (ι g) := fun g ↦ Over.mono_of_mono_left _
  let pr₁ : Over.mk (pullback.fst X.hom X.hom ≫ X.hom) ⟶ X := Over.homMk (pullback.fst _ _) rfl
  let pr₂ : Over.mk (pullback.fst X.hom X.hom ≫ X.hom) ⟶ X :=
    Over.homMk (pullback.snd _ _) pullback.condition.symm
  have hs₁ : ∀ g, ι g ≫ shearConst a ≫ pr₁ = (a g).asIso.hom := fun g ↦ by
    ext : 1
    change Sigma.ι _ g ≫ Sigma.desc _ ≫ pullback.fst _ _ = _
    rw [Sigma.ι_comp_desc_assoc, pullback.lift_fst]
  have hs₂ : ∀ g, ι g ≫ shearConst a ≫ pr₂ = 𝟙 X := fun g ↦ by
    ext : 1
    change Sigma.ι _ g ≫ Sigma.desc _ ≫ pullback.snd _ _ = _
    rw [Sigma.ι_comp_desc_assoc, pullback.lift_snd]
    rfl
  have hprod : ∀ r r' : sp k Ω ⟶ Over.mk (pullback.fst X.hom X.hom ≫ X.hom),
      r = r' ↔ r ≫ pr₁ = r' ≫ pr₁ ∧ r ≫ pr₂ = r' ≫ pr₂ := by
    refine fun r r' ↦ ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h ↦ ?_⟩
    ext : 1
    exact pullback.hom_ext (congrArg CommaMorphism.left h.1) (congrArg CommaMorphism.left h.2)
  have hpt : ∀ s : sp k Ω ⟶ Over.mk (Sigma.desc fun _ : G ↦ X.hom), ∃ g p, s = p ≫ ι g := by
    intro s
    have hq : ∃ (g : G) (y : X.left), Sigma.ι (fun _ : G ↦ X.left) g y = under s :=
      (sigmaOpenCover fun _ : G ↦ X.left).exists_eq _
    obtain ⟨g, y, hy⟩ := hq
    have hr : Set.range s.left ⊆ Set.range (ι g).left := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum Ω) z default]
      exact ⟨y, hy⟩
    refine ⟨g, Over.homMk (IsOpenImmersion.lift (ι g).left s.left hr) ?_, ?_⟩
    · exact (congrArg (IsOpenImmersion.lift (ι g).left s.left hr ≫ ·) (Over.w (ι g)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (IsOpenImmersion.lift_fac (ι g).left s.left hr)).trans (Over.w s)))
    · ext : 1
      exact (IsOpenImmersion.lift_fac _ _ _).symm
  have hinj : ∀ g g' (p p' : sp k Ω ⟶ X), p ≫ ι g = p' ≫ ι g' → g = g' := by
    intro g g' p p' h
    by_contra hne
    have h3 := disjoint_iff.mp (disjoint_opensRange_sigmaι (fun _ : G ↦ X.left) g g' hne)
    have h4 : under (p ≫ ι g) ∈ ((Sigma.ι (fun _ : G ↦ X.left) g).opensRange ⊓
        (Sigma.ι (fun _ : G ↦ X.left) g').opensRange : (∐ fun _ : G ↦ X.left).Opens) :=
      ⟨⟨under p, rfl⟩, ⟨under p', (congrArg under h).symm⟩⟩
    rw [h3] at h4
    exact h4.elim
  rw [hne, isIso_iff_bijective Ω]
  refine and_congr_right fun _ ↦ ⟨fun h p q ↦ ?_, fun h ↦ ⟨fun s s' hss ↦ ?_, fun r ↦ ?_⟩⟩
  · let r : sp k Ω ⟶ Over.mk (pullback.fst X.hom X.hom ≫ X.hom) :=
      Over.homMk (pullback.lift q.left p.left ((Over.w q).trans (Over.w p).symm)) (by
        dsimp only [Over.mk_hom]
        rw [pullback.lift_fst_assoc]
        exact Over.w q)
    have hr₁ : r ≫ pr₁ = q := by
      ext : 1
      exact pullback.lift_fst _ _ _
    have hr₂ : r ≫ pr₂ = p := by
      ext : 1
      exact pullback.lift_snd _ _ _
    obtain ⟨s, hs⟩ := h.2 r
    obtain ⟨g, p', rfl⟩ := hpt s
    have h5 := (hprod _ _).mp hs
    simp only [Category.assoc, hs₁, hs₂, hr₁, hr₂, Category.comp_id] at h5
    obtain ⟨h5, rfl⟩ := h5
    refine ⟨g, h5, fun g' hg' ↦ hinj g' g p' p' (h.1 ((hprod _ _).mpr ?_))⟩
    simp only [Category.assoc, hs₁, hs₂]
    exact ⟨(show p' ≫ (a g').asIso.hom = q from hg').trans h5.symm, trivial⟩
  · obtain ⟨g, p, rfl⟩ := hpt s
    obtain ⟨g', p', rfl⟩ := hpt s'
    have h5 := (hprod _ _).mp hss
    simp only [Category.assoc, hs₁, hs₂, Category.comp_id] at h5
    obtain ⟨h5, rfl⟩ := h5
    rw [(h p (p ≫ (a g').asIso.hom)).unique h5 rfl]
  · obtain ⟨g, hg, -⟩ := h (r ≫ pr₂) (r ≫ pr₁)
    refine ⟨(r ≫ pr₂) ≫ ι g, (hprod _ _).mpr ?_⟩
    simp only [Category.assoc, hs₁, hs₂, Category.comp_id]
    exact ⟨by simpa only [Category.assoc] using hg, trivial⟩

/-- 3ULFIl_2Wis-6815 (1:53:35) [prop] An étale `G_k`-torsor `X` with a geometric point `x` gives a
homomorphism `c : π → G`, unique such that `σ x = c(σ)⁻¹ x` for all `σ`; its kernel is open, and
`X` is connected iff `c` is surjective. -/
@[buffalo "3ULFIl_2Wis-6815"]
theorem torsor_hom_existsUnique [Etale X.hom] (a : G →* Aut X)
    (h : ∀ p q : sp k Ω ⟶ X, ∃! g : G, ptAct Ω a g p = q) (x : sp k Ω ⟶ X) :
    ∃! c : Gal(Ω/k) →* G, (∀ σ : Gal(Ω/k), σ • x = ptAct Ω a (c σ)⁻¹ x) ∧
      IsOpen (c.ker : Set Gal(Ω/k)) ∧ (ConnectedSpace X.left ↔ Function.Surjective c) := by
  have hmul : ∀ (g g' : G) (p : sp k Ω ⟶ X), ptAct Ω a (g * g') p = ptAct Ω a g (ptAct Ω a g' p) :=
    fun g g' p ↦ by
      rw [ptAct, map_mul]
      exact (Category.assoc _ _ _).symm
  have hone : ∀ p : sp k Ω ⟶ X, ptAct Ω a 1 p = p := fun p ↦ by
    rw [ptAct, map_one]
    exact Category.comp_id p
  have hsm : ∀ (σ : Gal(Ω/k)) g (p : sp k Ω ⟶ X), σ • ptAct Ω a g p = ptAct Ω a g (σ • p) :=
    fun σ g p ↦ (smul_comp σ p _).symm
  have hd : ∀ σ : Gal(Ω/k), ∃ g : G, σ • x = ptAct Ω a g⁻¹ x := fun σ ↦ by
    obtain ⟨g, hg, -⟩ := h x (σ • x)
    exact ⟨g⁻¹, by rw [inv_inv]; exact hg.symm⟩
  choose d hd using hd
  have hinj : ∀ g g' : G, ptAct Ω a g⁻¹ x = ptAct Ω a g'⁻¹ x → g = g' := fun g g' hg ↦
    inv_injective ((h x _).unique hg rfl)
  let c : Gal(Ω/k) →* G :=
    { toFun := d
      map_one' := hinj (d 1) 1 (by rw [← hd, one_smul, inv_one, hone])
      map_mul' := fun σ τ ↦ hinj (d (σ * τ)) (d σ * d τ) (by
        rw [← hd, mul_smul, hd τ, hsm, hd σ, mul_inv_rev, hmul]) }
  have hker : (c.ker : Set Gal(Ω/k)) = MulAction.stabilizer Gal(Ω/k) x := by
    ext σ
    refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
    · have h1 : d σ = 1 := hσ
      change σ • x = x
      rw [hd, h1, inv_one, hone]
    · have h1 : σ • x = x := hσ
      change d σ = 1
      exact hinj (d σ) 1 (by rw [← hd, h1, inv_one, hone])
  refine ⟨c, ⟨hd, hker ▸ isOpen_stabilizer X x, ?_⟩, fun c' hc' ↦ ?_⟩
  · have hconn : ConnectedSpace X.left ↔ Nonempty (sp k Ω ⟶ X) ∧
        MulAction.IsPretransitive Gal(Ω/k) (sp k Ω ⟶ X) := (connected_tfae Ω X).out 1 3
    rw [hconn]
    refine ⟨fun hc g ↦ ?_, fun hc ↦ ⟨⟨x⟩, ⟨fun p q ↦ ?_⟩⟩⟩
    · obtain ⟨σ, hσ⟩ := hc.2.exists_smul_eq x (ptAct Ω a g⁻¹ x)
      exact ⟨σ, hinj _ _ ((hd σ).symm.trans hσ)⟩
    · have key : ∀ q : sp k Ω ⟶ X, ∃ σ : Gal(Ω/k), σ • x = q := fun q ↦ by
        obtain ⟨g, hg, -⟩ := h x q
        obtain ⟨σ, hσ⟩ := hc g⁻¹
        have hσ' : d σ = g⁻¹ := hσ
        exact ⟨σ, by rw [hd, hσ', inv_inv]; exact hg⟩
      obtain ⟨σ, rfl⟩ := key p
      obtain ⟨τ, rfl⟩ := key q
      exact ⟨τ * σ⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  · ext σ
    exact hinj _ _ ((hc'.1 σ).symm.trans (hd σ))

/-- 3ULFIl_2Wis-6815 (1:53:35) [prop] Every homomorphism `c : π → G` with open kernel comes from an
étale `G_k`-torsor with a geometric point. -/
@[buffalo "3ULFIl_2Wis-6815"]
theorem exists_torsor_of_hom (c : Gal(Ω/k) →* G) (hc : IsOpen (c.ker : Set Gal(Ω/k))) :
    ∃ (X : Over (Spec (.of k))) (_ : Etale X.hom) (a : G →* Aut X) (x : sp k Ω ⟶ X),
      (∀ p q : sp k Ω ⟶ X, ∃! g : G, ptAct Ω a g p = q) ∧
      ∀ σ : Gal(Ω/k), σ • x = ptAct Ω a (c σ)⁻¹ x := by
  let _ : MulAction Gal(Ω/k) G :=
    { smul := fun σ g ↦ g * (c σ)⁻¹
      one_smul := fun g ↦ by change g * (c 1)⁻¹ = g; simp
      mul_smul := fun σ τ g ↦ by
        change g * (c (σ * τ))⁻¹ = g * (c τ)⁻¹ * (c σ)⁻¹
        rw [map_mul, mul_inv_rev, _root_.mul_assoc] }
  have hsm : ∀ (σ : Gal(Ω/k)) (g : G), σ • g = g * (c σ)⁻¹ := fun _ _ ↦ rfl
  obtain ⟨X, hX, e, he⟩ := exists_scheme_of_action (k := k) (Ω := Ω) G fun g ↦ by
    convert hc using 1
    ext σ
    change g * (c σ)⁻¹ = g ↔ c σ = 1
    simp
  have hf : ∀ g : G, ∃ f : X ⟶ X, ∀ p : sp k Ω ⟶ X, p ≫ f = e (g * e.symm p) := fun g ↦
    exists_hom_of_equivariant (fun p ↦ e (g * e.symm p)) fun σ p ↦ by
      rw [← he, hsm, _root_.mul_assoc, ← hsm]
      congr 2
      rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  choose f hf using hf
  have hf1 : f 1 = 𝟙 X := hom_ext_points (Ω := Ω) fun p ↦ by simp [hf]
  have hfm : ∀ g g', f (g * g') = f g' ≫ f g := fun g g' ↦ hom_ext_points (Ω := Ω) fun p ↦ by
    rw [← Category.assoc, hf, hf, hf, e.symm_apply_apply, _root_.mul_assoc]
  let a : G →* Aut X :=
    { toFun := fun g ↦ .of
        { hom := f g
          inv := f g⁻¹
          hom_inv_id := by rw [← hfm, inv_mul_cancel, hf1]
          inv_hom_id := by rw [← hfm, mul_inv_cancel, hf1] }
      map_one' := by
        ext : 2
        exact hf1
      map_mul' := fun g g' ↦ by
        ext : 2
        exact hfm g g' }
  have ha : ∀ g (p : sp k Ω ⟶ X), ptAct Ω a g p = e (g * e.symm p) := hf
  refine ⟨X, hX, a, e 1, fun p q ↦ ⟨e.symm q * (e.symm p)⁻¹, ?_, fun g hg ↦ ?_⟩, fun σ ↦ ?_⟩
  · simp [ha]
  · rw [← show _ = q from hg, ha, e.symm_apply_apply, mul_inv_cancel_right]
  · rw [ha, e.symm_apply_apply, ← he, hsm, _root_.one_mul, _root_.mul_one]

end Torsors

end Buffalo.Groupes.Part02.EtalePi
