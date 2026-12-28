/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05c
public import Buffalo.AlgebraicGeometry.AGPart06c
public import Buffalo.AlgebraicGeometry.AGPart06d
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 05 and 06: statements on schemes

Scheme versions of statements proved for rings in the previous files: local schemes, ideals of a
closed subscheme, integral and normal schemes, birational morphisms and Zariski's main theorem,
surjective endomorphisms of algebras of finite type, epimorphisms of schemes, diagonals.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`,
  0:06:28–4:44:08 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology TensorProduct Polynomial

universe u

namespace Buffalo.AG.Part05

theorem isClosed_singleton_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {x : X} (hx : IsClosed ({x} : Set X)) : IsClosed ({h x} : Set Y) := by
  have h1 := h.isClosedMap _ hx
  rwa [Set.image_singleton] at h1

/-- Oqhr-Gt66es-388 (0:06:28) [prop] A scheme is local (isomorphic to the spectrum of a local
ring) iff it is quasi-compact and has a unique closed point. -/
@[buffalo "Oqhr-Gt66es-388"]
theorem prop_388_iff (X : Scheme.{u}) :
    (∃ R : CommRingCat.{u}, IsLocalRing R ∧ Nonempty (X ≅ Spec R)) ↔
      CompactSpace X ∧ ∃! x : X, IsClosed ({x} : Set X) := by
  constructor
  · rintro ⟨R, hR, ⟨e⟩⟩
    let h : X ≃ₜ Spec R := Scheme.homeoOfIso e
    obtain ⟨x, hx, hu⟩ := (prop_388 R).1 hR
    exact ⟨h.symm.compactSpace, h.symm x, isClosed_singleton_homeo h.symm hx, fun y hy =>
      (h.symm_apply_apply y).symm.trans (congrArg h.symm (hu _ (isClosed_singleton_homeo h hy)))⟩
  · rintro ⟨_, x, hx, hu⟩
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    have hx' : ∀ y : X, IsClosed ({y} : Set X) ↔ y = x := fun y => ⟨hu y, fun h => h ▸ hx⟩
    obtain rfl : U = ⊤ := prop_388_reduction X x hx' U hxU
    have h1 : IsAffine (⊤ : X.Opens).toScheme := hU
    have hX : IsAffine X := .of_isIso X.topIso.inv
    let h : X ≃ₜ Spec Γ(X, ⊤) := Scheme.homeoOfIso X.isoSpec
    have : Nontrivial Γ(X, ⊤) := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨h x⟩
    exact ⟨Γ(X, ⊤), (prop_388 _).2 ⟨h x, isClosed_singleton_homeo h hx, fun y hy =>
      (h.apply_symm_apply y).symm.trans
        (congrArg h (hu _ (isClosed_singleton_homeo h.symm hy)))⟩, ⟨X.isoSpec⟩⟩

end Buffalo.AG.Part05

namespace Buffalo.AG.Part06

noncomputable section

/-! ### Ideals of a closed subscheme -/

section Ideals

variable {Y : Scheme.{u}} (J : Y.IdealSheafData)

theorem le_map_subschemeι (I : J.subscheme.IdealSheafData) : J ≤ I.map J.subschemeι := by
  rw [Scheme.IdealSheafData.map]
  exact J.ker_subschemeι.symm.le.trans (Scheme.Hom.le_ker_comp _ _)

theorem le_of_map_subschemeι_le {I₁ I₂ : J.subscheme.IdealSheafData}
    (h : I₁.map J.subschemeι ≤ I₂.map J.subschemeι) : I₁ ≤ I₂ := by
  let l := IsClosedImmersion.lift (I₁.subschemeι ≫ J.subschemeι) (I₂.subschemeι ≫ J.subschemeι) h
  have hl : l ≫ I₁.subschemeι = I₂.subschemeι := by
    rw [← cancel_mono J.subschemeι, Category.assoc]
    exact IsClosedImmersion.lift_fac _ _ h
  rw [← I₁.ker_subschemeι, ← I₂.ker_subschemeι, ← hl]
  exact Scheme.Hom.le_ker_comp _ _

theorem exists_map_subschemeι_eq {K : Y.IdealSheafData} (hK : J ≤ K) :
    ∃ I : J.subscheme.IdealSheafData, I.map J.subschemeι = K := by
  have h : J.subschemeι.ker ≤ K.subschemeι.ker := by rwa [J.ker_subschemeι, K.ker_subschemeι]
  let l := IsClosedImmersion.lift J.subschemeι K.subschemeι h
  refine ⟨l.ker, ?_⟩
  rw [Scheme.IdealSheafData.map_ker, IsClosedImmersion.lift_fac, K.ker_subschemeι]

/-- Oqhr-Gt66es-4265 (1:11:05) [prop] For `X = V(J)`, the quasi-coherent ideals of `𝒪_X`
correspond to the quasi-coherent ideals `K ⊃ J` of `𝒪_Y`: to `I ⊂ 𝒪_X` corresponds its inverse
image `K` in `𝒪_Y`, and to `K` corresponds `K/J`. -/
@[buffalo "Oqhr-Gt66es-4265"]
def prop_4265_orderIso : J.subscheme.IdealSheafData ≃o {K : Y.IdealSheafData // J ≤ K} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun I => (⟨I.map J.subschemeι, le_map_subschemeι J I⟩ : {K : Y.IdealSheafData // J ≤ K}))
      fun I₁ I₂ => ⟨fun h => le_of_map_subschemeι_le J h,
        fun h => Scheme.IdealSheafData.map_mono J.subschemeι h⟩)
    fun ⟨K, hK⟩ => by
      obtain ⟨I, hI⟩ := exists_map_subschemeι_eq J hK
      exact ⟨I, Subtype.ext hI⟩

/-- Oqhr-Gt66es-4265 (1:11:05) [prop] On an affine open set `U`, the ideal `K` corresponding to
`I` is the inverse image of `I` by the surjection `Γ(U, 𝒪_Y) → Γ(U, 𝒪_X)`, so that `I = K/J`;
and `V(K/J) = V(K)` as schemes over `Y`. -/
@[buffalo "Oqhr-Gt66es-4265"]
theorem prop_4265_ideal (I : J.subscheme.IdealSheafData) :
    (∀ U : Y.affineOpens, (prop_4265_orderIso J I).val.ideal U =
      (I.ideal ⟨J.subschemeι ⁻¹ᵁ U, U.property.preimage J.subschemeι⟩).comap
        (J.subschemeι.app U).hom) ∧
    ∃ e : I.subscheme ≅ (prop_4265_orderIso J I).val.subscheme,
      e.hom ≫ (prop_4265_orderIso J I).val.subschemeι = I.subschemeι ≫ J.subschemeι := by
  refine ⟨fun U => Scheme.IdealSheafData.ideal_map_of_isAffineHom _ _ _, ?_⟩
  let K := I.map J.subschemeι
  have h : (I.subschemeι ≫ J.subschemeι).ker = K.subschemeι.ker := K.ker_subschemeι.symm
  let a := IsClosedImmersion.lift K.subschemeι (I.subschemeι ≫ J.subschemeι) h.ge
  let b := IsClosedImmersion.lift (I.subschemeι ≫ J.subschemeι) K.subschemeι h.le
  have ha : a ≫ K.subschemeι = I.subschemeι ≫ J.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have hb : b ≫ I.subschemeι ≫ J.subschemeι = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have hab : a ≫ b = 𝟙 _ := by
    rw [← cancel_mono (I.subschemeι ≫ J.subschemeι), Category.assoc, hb, ha, Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    rw [← cancel_mono K.subschemeι, Category.assoc, ha, hb, Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

end Ideals

/-! ### Integral schemes and normal schemes -/

section Integral

/-- Oqhr-Gt66es-6355 (1:45:55) [prop] If a scheme `X` is covered by nonempty open sets `X_i`
(a nonempty family), `X` is integral iff the `X_i` are integral and pairwise meet. -/
@[buffalo "Oqhr-Gt66es-6355"]
theorem prop_6355_scheme (X : Scheme.{u}) {ι : Type*} [Nonempty ι] (U : ι → X.Opens)
    (hcov : ⨆ i, U i = ⊤) (hne : ∀ i, (U i : Set X).Nonempty) :
    AlgebraicGeometry.IsIntegral X ↔ (∀ i, AlgebraicGeometry.IsIntegral (U i).toScheme) ∧
      ∀ i j, ((U i : Set X) ∩ U j).Nonempty := by
  have htop := prop_6355 (T := X) (fun i => (U i : Set X)) (fun i => (U i).isOpen)
    (by rw [← Opens.coe_iSup, hcov, Opens.coe_top]) hne
  have hi : ∀ i, IrreducibleSpace (U i).toScheme ↔ IsIrreducible (U i : Set X) := fun i =>
    isIrreducible_iff_irreducibleSpace.symm
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := htop.1 inferInstance
    refine ⟨fun i => ?_, h2⟩
    have := (hi i).2 (h1 i)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · rintro ⟨h1, h2⟩
    have := htop.2 ⟨fun i => (hi i).1 inferInstance, h2⟩
    have hred : IsReduced X := by
      have h3 : ∀ i, IsReduced ((X.openCoverOfIsOpenCover U hcov).X i) := fun i =>
        have := h1 i
        isReduced_of_isIntegral (U i).toScheme
      exact IsReduced.of_openCover X (X.openCoverOfIsOpenCover U hcov)
    exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- In a noetherian ring, a prime `p` such that `R_p` is a domain has an irreducible basic open
neighbourhood. -/
theorem exists_isIrreducible_basicOpen {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : PrimeSpectrum R) [IsDomain (Localization.AtPrime p.asIdeal)] :
    ∃ s : R, p ∈ PrimeSpectrum.basicOpen s ∧
      IsIrreducible (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) := by
  classical
  let K := RingHom.ker (algebraMap R (Localization.AtPrime p.asIdeal))
  have hK : K.IsPrime := RingHom.ker_isPrime _
  have hloc : ∀ a : K, ∃ s ∉ p.asIdeal, s * a.val = 0 := by
    intro a
    obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
      (Localization.AtPrime p.asIdeal) a.val).1 a.property
    exact ⟨s, hs, hsa⟩
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian K : K.FG)
  have hFK : ∀ a ∈ F, a ∈ K := fun a ha => hF ▸ Ideal.subset_span ha
  choose! s hs hsa using fun (a : R) (ha : a ∈ K) => hloc ⟨a, ha⟩
  let t := ∏ a ∈ F, s a
  have ht : t ∉ p.asIdeal := by
    intro h
    obtain ⟨a, ha, h1⟩ := (p.isPrime.prod_mem_iff).1 h
    exact hs a (hFK a ha) h1
  have htK : ∀ a ∈ K, t * a = 0 := by
    have h1 : K ≤ (Submodule.span R {t}).annihilator := by
      rw [← hF]
      refine Submodule.span_le.2 fun a ha => ?_
      rw [SetLike.mem_coe, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
      change (∏ a ∈ F, s a) * a = 0
      rw [← Finset.prod_erase_mul F s ha, mul_assoc, hsa a (hFK a ha), mul_zero]
    intro a ha
    have := (Submodule.mem_annihilator_span_singleton _ _).1 (h1 ha)
    rwa [smul_eq_mul, mul_comm] at this
  refine ⟨t, ht, ?_⟩
  have hKt : t ∉ K := by
    intro h
    obtain ⟨s', hs', h1⟩ := hloc ⟨t, h⟩
    exact (p.isPrime.mem_or_mem (h1 ▸ p.asIdeal.zero_mem : s' * t ∈ p.asIdeal)).elim hs' ht
  have hsub : (PrimeSpectrum.basicOpen t : Set (PrimeSpectrum R)) ⊆
      PrimeSpectrum.zeroLocus (K : Set R) := by
    intro q hq a ha
    exact (q.isPrime.mem_or_mem (htK a ha ▸ q.asIdeal.zero_mem)).resolve_left hq
  have hirr : IsIrreducible (PrimeSpectrum.zeroLocus (K : Set R)) := by
    rw [PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical _ hK.isRadical]
    exact hK
  refine ⟨⟨p, ht⟩, ?_⟩
  exact hirr.2.open_subset (PrimeSpectrum.basicOpen t).isOpen hsub

/-- A point of a locally noetherian scheme whose local ring is a domain has an irreducible open
neighbourhood. -/
theorem exists_isIrreducible_nhd (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X)
    [IsDomain (X.presheaf.stalk x)] : ∃ V : X.Opens, x ∈ V ∧ IsIrreducible (V : Set X) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let p := hU.primeIdealOf ⟨x, hxU⟩
  have : IsDomain (Localization.AtPrime p.asIdeal) := by
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
    have h1 := hU.isLocalization_stalk ⟨x, hxU⟩
    exact (IsLocalization.algEquiv p.asIdeal.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime p.asIdeal)).toMulEquiv.symm.isDomain _
  obtain ⟨s, hps, hs⟩ := exists_isIrreducible_basicOpen p
  have h1 : (X.basicOpen s : Set X) =
      hU.fromSpec '' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(X, U))) := by
    rw [← hU.fromSpec_image_basicOpen s]
    rfl
  refine ⟨X.basicOpen s, ?_, ?_⟩
  · have h2 : x ∈ (X.basicOpen s : Set X) := by
      rw [h1]
      exact ⟨p, hps, hU.fromSpec_primeIdealOf ⟨x, hxU⟩⟩
    exact h2
  · rw [h1]
    exact hs.image _ hU.fromSpec.continuous.continuousOn

/-- Oqhr-Gt66es-6634 (1:50:34) [prop] A locally noetherian normal scheme is a disjoint sum of
integral schemes (its irreducible components, which are open). -/
@[buffalo "Oqhr-Gt66es-6634"]
theorem prop_6634_scheme (X : Scheme.{u}) [IsLocallyNoetherian X] (hX : IsNormalScheme X) :
    ∃ (ι : Type u) (Y : ι → Scheme.{u}), (∀ i, AlgebraicGeometry.IsIntegral (Y i)) ∧
      Nonempty (X ≅ ∐ Y) := by
  have hdom : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => (hX x).1
  have hred : IsReduced X := isReduced_of_isReduced_stalk X
  choose V hxV hV using fun x => exists_isIrreducible_nhd X x
  have hZ : ∀ Z ∈ irreducibleComponents X, ∀ x ∈ Z, Z = closure (V x) := by
    intro Z hZ x hx
    have h1 : Z ⊆ closure (V x) :=
      (subset_closure_inter_of_isPreirreducible_of_isOpen hZ.1.2 (V x).isOpen
        ⟨x, hx, hxV x⟩).trans (closure_mono Set.inter_subset_right)
    exact h1.antisymm (hZ.2 (hV x).closure h1)
  have hopen : ∀ Z ∈ irreducibleComponents X, IsOpen Z := by
    intro Z hZ'
    refine isOpen_iff_forall_mem_open.2 fun x hx => ⟨V x, ?_, (V x).isOpen, hxV x⟩
    rw [hZ Z hZ' x hx]
    exact subset_closure
  let U : irreducibleComponents X → X.Opens := fun Z => ⟨Z.val, hopen _ Z.property⟩
  have hdisj : Pairwise fun Z Z' => Disjoint (U Z) (U Z') := by
    intro Z Z' h
    rw [disjoint_iff]
    refine le_antisymm (fun x hx => ?_) bot_le
    exact (h (Subtype.ext ((hZ _ Z.property x hx.1).trans
      (hZ _ Z'.property x hx.2).symm))).elim
  have hcov : ⨆ Z, U Z = ⊤ := by
    refine eq_top_iff.2 fun x _ => Opens.mem_iSup.2
      ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
    exact mem_irreducibleComponent
  refine ⟨irreducibleComponents X, fun Z => (U Z).toScheme, fun Z => ?_, ?_⟩
  · have : IrreducibleSpace (U Z).toScheme :=
      isIrreducible_iff_irreducibleSpace.1 Z.property.1
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · obtain ⟨hc⟩ := nonempty_isColimit_cofanMk_of (fun Z => (U Z).ι)
      (by simpa only [Scheme.Opens.opensRange_ι] using hcov)
      (by simpa only [Scheme.Opens.opensRange_ι] using hdisj)
    exact ⟨hc.coconePointUniqueUpToIso (coproductIsCoproduct _)⟩

end Integral

end

end Buffalo.AG.Part06
