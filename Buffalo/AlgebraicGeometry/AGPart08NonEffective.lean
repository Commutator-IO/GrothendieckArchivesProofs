/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07MultipleOrigin
public import Buffalo.AlgebraicGeometry.SchemeConstantGroupAction
public import StacksFrontier.AlgebraicGeometry.Descent.DescentDatumCocycleDiagram
public import StacksFrontier.AlgebraicGeometry.Descent.Scheme.DescendedScheme
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: a descent datum which is not effective

Let `K/k` be a finite Galois extension with group `Γ ≠ 1`. We glue copies of the affine line over
`K`, indexed by `Γ`, along the complement of the origin, and we let `Γ` act on the coefficients and
permute the copies by translation. This is a descent datum relative to `K/k`. It is not effective:
the origins form an orbit of `Γ`, which would lie in an affine open subset if the scheme came
from `k`, and an affine open subset contains at most one of the origins.

## Main results

* `Buffalo.AG.Part08.not_isAffineOpen_of_mem`: an open subset of the glued scheme which contains two
  copies of a point outside `U` is not affine.
* `Buffalo.AG.Part08.cex_14220`: the descent datum, and its non-effectivity.
* `Buffalo.AG.Part08.cex_14220_functor`: the functor to schemes with descent data is fully faithful
  and is not essentially surjective.

## Implementation notes

The scheme is not separated. The lecture has in mind harder examples, where the scheme is proper and
smooth (entry 18219); they are not treated here.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (3:57:00)
* Stacks Project, tags 023V, 08KE
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MonObj TopologicalSpace
open scoped CategoryTheory.Obj Polynomial

universe u

namespace Buffalo.AG.Part08

open Part07

/-! ### Morphisms from the glued scheme -/

section Glued

variable {J : Type u} {S Y : Scheme.{u}} (U : S.Opens)

theorem multi_hom_ext {f g : multiScheme J U ⟶ Y}
    (h : ∀ i, multiChart U i ≫ f = multiChart U i ≫ g) : f = g :=
  Multicoequalizer.hom_ext (multiGlueData J U).toGlueData.diagram f g h

/-- A family of morphisms `S ⟶ Y` which coincide on `U` defines a morphism from the glued scheme
to `Y`. -/
noncomputable def multiDescData (φ : J → (S ⟶ Y)) (hφ : ∀ i j, U.ι ≫ φ i = U.ι ≫ φ j) :
    {f : multiScheme J U ⟶ Y // ∀ i : J, multiChart U i ≫ f = φ i} := by
  classical
  let D := multiGlueData J U
  have hcompat : ∀ a : D.toGlueData.J × D.toGlueData.J,
      D.toGlueData.diagram.fst a ≫ φ a.1 = D.toGlueData.diagram.snd a ≫ φ a.2 := by
    rintro ⟨i, j⟩
    change D.f i j ≫ φ i = D.t i j ≫ D.f j i ≫ φ j
    by_cases h : i = j
    · subst h
      rw [D.t_id, Category.id_comp]
    · obtain ⟨e, h₁, h₂⟩ := multiGlueData_f U h
      refine (congrArg (· ≫ φ i) h₁).trans ((Category.assoc _ _ _).trans ?_)
      refine Eq.trans ?_ ((congrArg (· ≫ φ j) h₂.symm).trans (Category.assoc _ _ _))
      exact (congrArg (e.hom ≫ ·) (hφ i j)).trans (Category.assoc _ _ _).symm
  exact ⟨Multicoequalizer.desc D.toGlueData.diagram _ φ hcompat, fun i =>
    Multicoequalizer.π_desc D.toGlueData.diagram _ φ hcompat i⟩

/-- Let `S` be integral and `U` not empty. An open subset of the glued scheme which contains two
copies of the same point outside `U` is not affine. -/
theorem not_isAffineOpen_of_mem [IsIntegral S] (hU : (U : Set S).Nonempty) {s : S} (hs : s ∉ U)
    {i j : J} (hij : i ≠ j) (O : (multiScheme J U).Opens) (hi : multiChart U i s ∈ O)
    (hj : multiChart U j s ∈ O) : ¬ IsAffineOpen O := by
  intro hO
  have hO' : IsAffine O.toScheme := hO
  let N : S.Opens := (multiChart U i ⁻¹ᵁ O) ⊓ (multiChart U j ⁻¹ᵁ O)
  have hsN : s ∈ N := ⟨hi, hj⟩
  have hNe : Nonempty N.toScheme := ⟨⟨s, hsN⟩⟩
  have hr (l : J) (h : N ≤ multiChart U l ⁻¹ᵁ O) :
      Set.range (N.ι ≫ multiChart U l) ⊆ Set.range O.ι := by
    rintro _ ⟨x, rfl⟩
    rw [O.range_ι]
    exact h x.property
  let a : N.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι _ (hr i inf_le_left)
  let b : N.toScheme ⟶ O.toScheme := IsOpenImmersion.lift O.ι _ (hr j inf_le_right)
  have ha : a ≫ O.ι = N.ι ≫ multiChart U i := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ O.ι = N.ι ≫ multiChart U j := IsOpenImmersion.lift_fac _ _ _
  have hd : IsDominant (N.ι ⁻¹ᵁ U).ι := by
    rw [isDominant_iff, DenseRange, Scheme.Opens.range_ι]
    refine (N.ι ⁻¹ᵁ U).isOpen.dense ?_
    obtain ⟨y, hyN, hyU⟩ := (N.isOpen.dense ⟨s, hsN⟩).inter_open_nonempty U U.isOpen hU
    exact ⟨⟨y, hyU⟩, hyN⟩
  have hab : a = b := by
    refine ext_of_isDominant (N.ι ⁻¹ᵁ U).ι ?_
    rw [← cancel_mono O.ι, Category.assoc, Category.assoc, ha, hb, ← morphismRestrict_ι_assoc,
      ← morphismRestrict_ι_assoc, ι_multiChart U i j]
  have h : N.ι ≫ multiChart U i = N.ι ≫ multiChart U j := by rw [← ha, ← hb, hab]
  exact hs (mem_of_multiChart_eq U hij (congrArg (fun f : N.toScheme ⟶ _ => f ⟨s, hsN⟩) h))

end Glued

/-! ### The invariance of the projection -/

/-- If a descent datum on `X'` comes from an `S`-scheme `X`, two points of `X'` which are glued have
the same image in `X`. -/
theorem act_comp_proj {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g) (Q : D.Descended)
    {T : Over S} (v : T ⟶ (Over.map g).obj D.over) (x : T ⟶ Over.mk g) :
    (D.act v x).left ≫ Q.proj = v.left ≫ Q.proj := by
  have h : v.left ≫ (D.over.hom ≫ g) = x.left ≫ g := (Over.w v).trans (Over.w x).symm
  rw [D.act_left_eq_pullbackLift v x rfl rfl h, Category.assoc, Category.assoc, Q.proj_invariant,
    pullback.lift_fst_assoc]

/-! ### The example -/

section Example

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- The affine line over `K`. -/
noncomputable abbrev line : Scheme.{u} := Spec (.of K[X])

/-- The complement of the origin in the affine line. -/
noncomputable def punctured : (line K).Opens := PrimeSpectrum.basicOpen (Polynomial.X : K[X])

/-- The origin of the affine line. -/
noncomputable def origin : line K :=
  ⟨RingHom.ker (Polynomial.constantCoeff : K[X] →+* K), RingHom.ker_isPrime _⟩

theorem origin_notMem : origin K ∉ punctured K := by
  change ¬ (Polynomial.X ∉ RingHom.ker (Polynomial.constantCoeff : K[X] →+* K))
  rw [not_not, RingHom.mem_ker]
  simp

theorem punctured_nonempty : (punctured K : Set (line K)).Nonempty :=
  ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K[X]), fun h => Polynomial.X_ne_zero (Ideal.mem_bot.1 h)⟩

variable {k K}

/-- The action of `σ` on the coefficients of the polynomials. -/
noncomputable def coeffMap (σ : K ≃ₐ[k] K) : K[X] →+* K[X] :=
  Polynomial.mapRingHom σ.toRingEquiv.toRingHom

/-- The automorphism of the affine line defined by the action of `σ` on the coefficients. -/
noncomputable def lineMap (σ : K ≃ₐ[k] K) : line K ⟶ line K :=
  Spec.map (CommRingCat.ofHom (coeffMap σ))

theorem lineMap_comp (σ τ : K ≃ₐ[k] K) : lineMap σ ≫ lineMap τ = lineMap (σ * τ) := by
  rw [lineMap, lineMap, ← Spec.map_comp, lineMap]
  congr 1
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · change coeffMap σ (coeffMap τ (Polynomial.C a)) = coeffMap (σ * τ) (Polynomial.C a)
    simp [coeffMap]
  · change coeffMap σ (coeffMap τ Polynomial.X) = coeffMap (σ * τ) Polynomial.X
    simp [coeffMap]

theorem lineMap_one : lineMap (1 : K ≃ₐ[k] K) = 𝟙 _ := by
  refine Eq.trans (congrArg Spec.map ?_) (Spec.map_id _)
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · change coeffMap (1 : K ≃ₐ[k] K) (Polynomial.C a) = Polynomial.C a
    simp [coeffMap]
  · change coeffMap (1 : K ≃ₐ[k] K) Polynomial.X = Polynomial.X
    simp [coeffMap]

variable (K) in
/-- The structure morphism of the affine line. -/
noncomputable def lineHom : line K ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

theorem lineMap_lineHom (σ : K ≃ₐ[k] K) :
    lineMap σ ≫ lineHom K = lineHom K ≫ (specAut k K σ).left := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change coeffMap σ (Polynomial.C a) = Polynomial.C (σ a)
  simp [coeffMap]

theorem punctured_le (σ : K ≃ₐ[k] K) : punctured K ≤ lineMap σ ⁻¹ᵁ punctured K := by
  intro x hx
  have h : coeffMap σ Polynomial.X = Polynomial.X := by simp [coeffMap]
  change coeffMap σ Polynomial.X ∉ (show PrimeSpectrum K[X] from x).asIdeal
  rw [h]
  exact hx

theorem lineMap_origin (σ : K ≃ₐ[k] K) : lineMap σ (origin K) = origin K := by
  refine PrimeSpectrum.ext (Ideal.ext fun p => ?_)
  change Polynomial.constantCoeff (coeffMap σ p) = 0 ↔ Polynomial.constantCoeff p = 0
  simp [coeffMap]

variable (k K)

/-- The affine line over `K` with the origin repeated, the copies of the origin being indexed by the
group of `K/k`. -/
noncomputable abbrev orbitLine : Scheme.{u} := multiScheme (K ≃ₐ[k] K) (punctured K)

/-- The scheme `orbitLine` over `K`. -/
noncomputable def orbitOver : Over (Spec (.of K)) :=
  Over.mk (multiMap (J := K ≃ₐ[k] K) (punctured K) ≫ lineHom K)

variable {k K}

/-- The automorphism of `orbitLine` defined by `c`, which acts on the coefficients and sends the
copy of index `i` to the copy of index `c i`. -/
noncomputable def orbitMap (c : K ≃ₐ[k] K) : orbitLine k K ⟶ orbitLine k K :=
  (multiDescData (punctured K) (fun i => lineMap c⁻¹ ≫ multiChart (punctured K) (c * i))
    fun i j => by
      rw [← Scheme.Hom.resLE_comp_ι_assoc (lineMap c⁻¹) (punctured_le c⁻¹),
        ← Scheme.Hom.resLE_comp_ι_assoc (lineMap c⁻¹) (punctured_le c⁻¹),
        ι_multiChart (punctured K) (c * i) (c * j)]).val

theorem multiChart_orbitMap (c i : K ≃ₐ[k] K) :
    multiChart (punctured K) i ≫ orbitMap c = lineMap c⁻¹ ≫ multiChart (punctured K) (c * i) :=
  (multiDescData (punctured K) _ _).property i

theorem orbitMap_comp (c d : K ≃ₐ[k] K) : orbitMap d ≫ orbitMap c = orbitMap (c * d) := by
  refine multi_hom_ext _ fun i => ?_
  rw [reassoc_of% multiChart_orbitMap d i, multiChart_orbitMap, multiChart_orbitMap,
    ← Category.assoc, lineMap_comp, mul_inv_rev, _root_.mul_assoc]

theorem orbitMap_one : orbitMap (1 : K ≃ₐ[k] K) = 𝟙 _ := by
  refine multi_hom_ext _ fun i => ?_
  rw [multiChart_orbitMap, inv_one, lineMap_one, _root_.one_mul, Category.id_comp]
  exact (Category.comp_id _).symm

theorem orbitMap_hom (c : K ≃ₐ[k] K) :
    orbitMap c ≫ (orbitOver k K).hom = (orbitOver k K).hom ≫ (specAut k K c⁻¹).left := by
  refine multi_hom_ext _ fun i => ?_
  change multiChart (punctured K) i ≫ orbitMap c ≫ multiMap (punctured K) ≫ lineHom K =
    multiChart (punctured K) i ≫ (multiMap (punctured K) ≫ lineHom K) ≫ _
  rw [reassoc_of% multiChart_orbitMap c i, multiChart_multiMap_assoc, Category.assoc,
    multiChart_multiMap_assoc, lineMap_lineHom]

variable (k K)

/-- The automorphism of `orbitLine` over `k` defined by `c`. -/
noncomputable def orbitOverMap (c : K ≃ₐ[k] K) :
    (Over.map (specOver k K).hom).obj (orbitOver k K) ⟶
      (Over.map (specOver k K).hom).obj (orbitOver k K) :=
  Over.homMk (orbitMap c) (by
    change orbitMap c ≫ (orbitOver k K).hom ≫ (specOver k K).hom =
      (orbitOver k K).hom ≫ (specOver k K).hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (specOver k K).hom)
      (orbitMap_hom c)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg _ (Over.w (specAut k K c⁻¹)))

/-- The action of the group of `K/k` on `orbitLine`, over `k`. -/
noncomputable def orbitAut :
    (K ≃ₐ[k] K) →* Aut ((Over.map (specOver k K).hom).obj (orbitOver k K)) where
  toFun c := ⟨{ hom := orbitOverMap k K c
                inv := orbitOverMap k K c⁻¹
                hom_inv_id := Over.OverMorphism.ext (by
                  refine (orbitMap_comp c⁻¹ c).trans ?_
                  rw [inv_mul_cancel, orbitMap_one]
                  rfl)
                inv_hom_id := Over.OverMorphism.ext (by
                  refine (orbitMap_comp c c⁻¹).trans ?_
                  rw [mul_inv_cancel, orbitMap_one]
                  rfl) }⟩
  map_one' := Aut.ext <| Iso.ext <| Over.OverMorphism.ext orbitMap_one
  map_mul' c d := Aut.ext <| Iso.ext <| Over.OverMorphism.ext (orbitMap_comp c d).symm

/-- The action of the group of `K/k` on `orbitLine` is compatible with the action on `Spec K`. -/
noncomputable def orbitCompat : CompatAut (galoisAut k K) (orbitOver k K) :=
  ⟨orbitAut k K, fun c => Over.OverMorphism.ext (orbitMap_hom c)⟩

variable [FiniteDimensional k K] [IsGalois k K]

/-- The descent datum on `orbitLine` relative to `K/k`. -/
noncomputable def orbitDatum :
    DescentStructure (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) (orbitOver k K) :=
  (galoisDescentStructureEquiv k K (orbitOver k K)).symm (orbitCompat k K)

theorem orbitMap_comp_proj (Q : (orbitDatum k K).datum.Descended) (c : K ≃ₐ[k] K) :
    orbitMap c ≫ Q.proj = Q.proj := by
  let D := orbitDatum k K
  let v := 𝟙 ((Over.map (specOver k K).hom).obj (orbitOver k K))
  have h₁ : descentStructureEquiv (isPseudoTorsor_spec_galois k K) D =
      compatActionEquivAut.symm (orbitCompat k K) := by
    have h := (galoisDescentStructureEquiv k K (orbitOver k K)).apply_symm_apply (orbitCompat k K)
    exact (Equiv.eq_symm_apply _).2 h
  have h₂ : D.act v ((pointActionOfAut (galoisAut k K)).smul (v ≫ structureMap _ (orbitOver k K))
      (constPoint _ c⁻¹ _)) = v ≫ ((orbitAut k K) c⁻¹⁻¹).asIso.hom :=
    (congrArg (fun b : CompatAction (pointActionOfAut (galoisAut k K)) (orbitOver k K) =>
      b.smul v (constPoint _ c⁻¹ _)) h₁).trans (pointActionOfAut_constPoint _ _ _)
  rw [inv_inv] at h₂
  have h₃ := act_comp_proj D.datum Q v ((pointActionOfAut (galoisAut k K)).smul
    (v ≫ structureMap _ (orbitOver k K)) (constPoint _ c⁻¹ _))
  have h₄ : (D.act v ((pointActionOfAut (galoisAut k K)).smul (v ≫ structureMap _ (orbitOver k K))
      (constPoint _ c⁻¹ _))).left = orbitMap c :=
    (congrArg Over.Hom.left h₂).trans (Category.id_comp _)
  exact ((congrArg (· ≫ Q.proj) h₄).symm.trans h₃).trans (Category.id_comp _)

/-- vuys5SNs2eQ-14220 (3:57:00) [cex] Let `K/k` be a finite Galois extension, `K ≠ k`. The descent
datum on the affine line over `K` with the origin repeated, defined by the action of the Galois
group on the coefficients and on the copies of the origin, is not effective. -/
@[buffalo "vuys5SNs2eQ-14220"]
theorem cex_14220 [Nontrivial (K ≃ₐ[k] K)] : ¬ (orbitDatum k K).datum.IsEffective := by
  rw [DescentDatum.isEffective_iff_nonempty_descended]
  rintro ⟨Q⟩
  let p : orbitLine k K ⟶ Q.base.left := Q.proj
  have hp : ∀ c : K ≃ₐ[k] K, p (multiChart (punctured K) c (origin K)) =
      p (multiChart (punctured K) 1 (origin K)) := fun c => by
    have h : multiChart (punctured K) 1 ≫ orbitMap c ≫ p = multiChart (punctured K) 1 ≫ p :=
      congrArg _ (orbitMap_comp_proj k K Q c)
    rw [reassoc_of% multiChart_orbitMap c 1, _root_.mul_one] at h
    have h' := congrArg (fun f : line K ⟶ _ => f (origin K)) h
    simp only [Scheme.Hom.comp_apply, lineMap_origin] at h'
    exact h'
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := p (multiChart (punctured K) 1 (origin K))) (U := ⊤) trivial
  have : IsAffineHom p := MorphismProperty.of_isPullback (P := @IsAffineHom) Q.isPullback
    (inferInstanceAs (IsAffineHom (Spec.map _)))
  obtain ⟨c, hc⟩ := exists_ne (1 : K ≃ₐ[k] K)
  refine not_isAffineOpen_of_mem (punctured K) (punctured_nonempty K) (origin_notMem K) hc
    (p ⁻¹ᵁ W) ?_ hxW (hW.preimage p)
  change p _ ∈ W
  rw [hp c]
  exact hxW

/-- vuys5SNs2eQ-14220 (3:57:00) [cex] For a finite Galois extension `K/k`, `K ≠ k`, the functor
which sends a `k`-scheme to the `K`-scheme obtained by extension of scalars, with its descent datum,
is fully faithful, and it is not an equivalence. -/
@[buffalo "vuys5SNs2eQ-14220"]
theorem cex_14220_functor [Nontrivial (K ≃ₐ[k] K)] :
    let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    Nonempty (DescentDatum.canonical g).FullyFaithful ∧
      ¬ (DescentDatum.canonical g).IsEquivalence := by
  intro g
  have : Flat g := Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have : Surjective g :=
    ⟨fun y => ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum k) _ y⟩⟩
  exact ⟨canonical_fullyFaithful g, fun h =>
    cex_14220 k K (h.essSurj.mem_essImage (orbitDatum k K).datum)⟩

end Example

end Buffalo.AG.Part08
