/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02i
public import Buffalo.AlgebraicGeometry.GroupesPart02zw
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02 (zx): the bidual of a constant group

Entries `_lTf_L0yvrU-30047` and `_lTf_L0yvrU-30490` of `docs/buffalo-groupes/index.tex`, over an
arbitrary base scheme `S`.

## Main definitions

* `DualHom`: the homomorphisms of functors in groups `D(M)_S → 𝔾_{m,S}`, where the points of `D(M)`
  over an `S`-scheme `X` are the homomorphisms `M → Γ(X, 𝒪_X)ˣ`.
* `glueUnit`: the unit equal to `χ m` on the piece of index `m` of a decomposition of `X`.

## Main results

* `bidual_bijective`: `M_S → D(D(M))` is an isomorphism.
* `dualMap_bijective`: the homomorphisms `D(M)_S → D(N)_S` are the transposes of the homomorphisms
  `N_S → M_S`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

/-! ## Units of a scheme -/

/-- The group of units of the ring of functions on `X`, i.e. the points of `𝔾_m`. -/
abbrev Un (X : Scheme.{u}) : Type u := Γ(X, ⊤)ˣ

/-- The inverse image of units. -/
def pb {X Y : Scheme.{u}} (f : X ⟶ Y) : Un Y →* Un X := Units.map f.appTop.hom.toMonoidHom

theorem pb_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Un Z) :
    pb (f ≫ g) a = pb f (pb g a) :=
  Units.ext (by simp only [pb, Units.coe_map, Scheme.Hom.comp_appTop]; rfl)

/-- The units of `X` are the morphisms from `X` to `𝔾_m` (Stacks project). -/
noncomputable def unEquiv (X : Scheme.{u}) : (X ⟶ multiplicativeGroupULift) ≃ Un X :=
  unitsOfGlobalSectionsCanonicalRepresentation.homEquiv

theorem unEquiv_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ multiplicativeGroupULift) :
    unEquiv X (f ≫ g) = pb f (unEquiv Y g) :=
  unitsOfGlobalSectionsCanonicalRepresentation.homEquiv_comp f g

variable {M : Type u}

theorem un_ext_pieces {X : Scheme.{u}} (c : LocallyConstant X M) {a b : Un X}
    (h : ∀ m, pb (pieceOpen c m).ι a = pb (pieceOpen c m).ι b) : a = b := by
  obtain ⟨f, rfl⟩ := (unEquiv X).surjective a
  obtain ⟨g, rfl⟩ := (unEquiv X).surjective b
  refine congrArg _ (hom_ext_pieces c fun m ↦ (unEquiv _).injective ?_)
  rw [unEquiv_comp, unEquiv_comp, h]

theorem exists_glueUnit {X : Scheme.{u}} (c : LocallyConstant X M) (χ : M → Un X) :
    ∃ a : Un X, ∀ m, pb (pieceOpen c m).ι a = pb (pieceOpen c m).ι (χ m) := by
  obtain ⟨φ, hφ⟩ := exists_glue c fun m ↦ (unEquiv _).symm (pb (pieceOpen c m).ι (χ m))
  refine ⟨unEquiv X φ, fun m ↦ ?_⟩
  rw [← unEquiv_comp, hφ, Equiv.apply_symm_apply]

/-- The unit of `X` equal to `χ m` on the piece of index `m`. -/
noncomputable def glueUnit {X : Scheme.{u}} (c : LocallyConstant X M) (χ : M → Un X) : Un X :=
  (exists_glueUnit c χ).choose

theorem pb_glueUnit_piece {X : Scheme.{u}} (c : LocallyConstant X M) (χ : M → Un X) (m : M) :
    pb (pieceOpen c m).ι (glueUnit c χ) = pb (pieceOpen c m).ι (χ m) :=
  (exists_glueUnit c χ).choose_spec m

theorem pb_glueUnit {X Z : Scheme.{u}} (c : LocallyConstant X M) (χ : M → Un X) (g : Z ⟶ X)
    (m : M) (h : ∀ z, c (g z) = m) : pb g (glueUnit c χ) = pb g (χ m) := by
  have h1 : Set.range g ⊆ Set.range (pieceOpen c m).ι := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨g z, h z⟩, rfl⟩
  rw [← IsOpenImmersion.lift_fac (pieceOpen c m).ι g h1, pb_comp, pb_comp,
    pb_glueUnit_piece]

theorem eq_glueUnit {X : Scheme.{u}} (c : LocallyConstant X M) (χ : M → Un X) {a : Un X}
    (h : ∀ m, pb (pieceOpen c m).ι a = pb (pieceOpen c m).ι (χ m)) : a = glueUnit c χ :=
  un_ext_pieces c fun m ↦ (h m).trans (pb_glueUnit_piece c χ m).symm

/-! ## Homomorphisms `D(M) → 𝔾_m` -/

variable [CommGroup M] (M) (S : Scheme.{u})

/-- A homomorphism of functors in groups `D(M)_S → 𝔾_{m,S}`: for every `S`-scheme `X`, a
homomorphism `Hom(M, Γ(X, 𝒪_X)ˣ) → Γ(X, 𝒪_X)ˣ`, functorial in `X`. -/
@[ext]
structure DualHom where
  /-- The homomorphism on the points with values in `X`. -/
  app (X : Scheme.{u}) (x : X ⟶ S) : (M →* Un X) →* Un X
  naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y ⟶ S) (χ : M →* Un Y) :
    app X (f ≫ y) ((pb f).comp χ) = pb f (app Y y χ)

variable {M S}

/-- The homomorphism `D(M) → 𝔾_m` defined by a section `c` of `M_S`, i.e. by a partition of `S`
into open and closed sets: `χ` is sent to the unit equal to `χ m` where `c` is equal to `m`. -/
noncomputable def toDualHom (c : LocallyConstant S M) : DualHom M S where
  app X x := MonoidHom.mk' (fun χ ↦ glueUnit (c.comap ⟨x, x.continuous⟩) χ) fun χ ψ ↦
    (eq_glueUnit _ _ fun m ↦ by
      rw [map_mul, pb_glueUnit_piece, pb_glueUnit_piece, ← map_mul]
      rfl).symm
  naturality f y χ := by
    refine (eq_glueUnit _ _ fun m ↦ ?_).symm
    rw [← pb_comp]
    refine (pb_glueUnit _ _ _ m fun z ↦ ?_).trans (pb_comp _ _ _)
    exact z.property

theorem toDualHom_app (c : LocallyConstant S M) {X : Scheme.{u}} (x : X ⟶ S) (χ : M →* Un X)
    (m : M) (h : ∀ z, c (x z) = m) : (toDualHom c).app X x χ = χ m := by
  refine un_ext_pieces (c.comap ⟨x, x.continuous⟩) fun n ↦ ?_
  exact (pb_glueUnit (c.comap ⟨x, x.continuous⟩) χ _ m fun z ↦ h _)

/-! ## Affine test schemes -/

/-- The units of a ring are those of its spectrum. -/
noncomputable def unSpec (A : Type u) [CommRing A] : Aˣ ≃* Un (Spec (.of A)) :=
  Units.mapEquiv (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv.toMulEquiv

theorem unSpec_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : Aˣ) :
    unSpec B (Units.map φ.toMonoidHom a) = pb (Spec.map (CommRingCat.ofHom φ)) (unSpec A a) :=
  Units.ext (congrArg (fun f ↦ f.hom a.val)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)))

namespace DualHom

variable (θ : DualHom M S)

/-- The values of a homomorphism on the points of `D(M)` with values in a ring. -/
noncomputable def aff (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : (M →* Aˣ) →* Aˣ :=
  (unSpec A).symm.toMonoidHom.comp ((θ.app _ a).comp
    (MonoidHom.compHom (unSpec A).toMonoidHom))

theorem unSpec_aff (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) (χ : M →* Aˣ) :
    unSpec A (θ.aff A a χ) = θ.app _ a ((unSpec A).toMonoidHom.comp χ) :=
  (unSpec A).apply_symm_apply _

theorem aff_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : Spec (.of A) ⟶ S)
    (χ : M →* Aˣ) : θ.aff B (Spec.map (CommRingCat.ofHom φ) ≫ a)
      ((Units.map φ.toMonoidHom).comp χ) = Units.map φ.toMonoidHom (θ.aff A a χ) := by
  apply (unSpec B).injective
  rw [unSpec_aff, unSpec_map, unSpec_aff, ← θ.naturality]
  congr 1
  ext1 m
  exact unSpec_map φ (χ m)

/-- The universal point of `D(M)`, with values in the group algebra. -/
noncomputable def univ (M : Type u) [CommGroup M] (A : Type u) [CommRing A] :
    M →* (AddMonoidAlgebra A (Additive M))ˣ :=
  MonoidHom.toHomUnits
    { toFun m := AddMonoidAlgebra.single (.ofMul m) 1
      map_one' := rfl
      map_mul' m n := by rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl }

theorem univ_val (A : Type u) [CommRing A] (m : M) :
    (univ M A m : AddMonoidAlgebra A (Additive M)) = AddMonoidAlgebra.single (.ofMul m) 1 := rfl

/-- The value of `θ` at the universal point. -/
noncomputable def elt (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) :
    (AddMonoidAlgebra A (Additive M))ˣ :=
  θ.aff _ (Spec.map (CommRingCat.ofHom (algebraMap A (AddMonoidAlgebra A (Additive M)))) ≫ a)
    (univ M A)

/-- `θ` is determined by its value at the universal point. -/
theorem aff_eq {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : Spec (.of A) ⟶ S)
    (χ : M →* Bˣ) (ψ : AddMonoidAlgebra A (Additive M) →+* B)
    (h1 : ψ.comp (algebraMap A _) = φ) (h2 : ∀ m, ψ (AddMonoidAlgebra.single (.ofMul m) 1) = χ m) :
    θ.aff B (Spec.map (CommRingCat.ofHom φ) ≫ a) χ = Units.map ψ.toMonoidHom (θ.elt A a) := by
  rw [elt, ← aff_map, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h1]
  congr 1
  ext m
  exact (h2 m).symm

theorem isGroupLikeElem_elt (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) :
    IsGroupLikeElem A (θ.elt A a : AddMonoidAlgebra A (Additive M)) := by
  let Q := AddMonoidAlgebra A (Additive M)
  constructor
  · have h1 := θ.aff_eq (.id A) a 1 (Bialgebra.counitAlgHom A Q).toRingHom
      (RingHom.ext fun x ↦ AlgHom.commutes (Bialgebra.counitAlgHom A Q) x)
      (fun m ↦ (AddMonoidAlgebra.isGroupLikeElem_single_one _).counit_eq_one)
    rw [map_one] at h1
    exact (congrArg Units.val h1).symm
  · let i₁ : Q →ₐ[A] TensorProduct A Q Q := Algebra.TensorProduct.includeLeft
    let i₂ : Q →ₐ[A] TensorProduct A Q Q := Algebra.TensorProduct.includeRight
    let Δ := Bialgebra.comulAlgHom A Q
    have h (f : Q →ₐ[A] TensorProduct A Q Q) := θ.aff_eq (algebraMap A (TensorProduct A Q Q)) a
      ((Units.map f.toMonoidHom).comp (univ M A)) f.toRingHom (RingHom.ext f.commutes)
      fun m ↦ rfl
    have hχ : (Units.map Δ.toMonoidHom).comp (univ M A) =
        (Units.map i₁.toMonoidHom).comp (univ M A) *
          (Units.map i₂.toMonoidHom).comp (univ M A) := by
      ext m
      change Coalgebra.comul (AddMonoidAlgebra.single (.ofMul m) (1 : A)) =
        (AddMonoidAlgebra.single (.ofMul m) (1 : A) : Q) ⊗ₜ[A] 1 *
          1 ⊗ₜ[A] (AddMonoidAlgebra.single (.ofMul m) (1 : A) : Q)
      rw [(AddMonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have h3 := h Δ
    rw [hχ, map_mul, h i₁, h i₂] at h3
    refine (congrArg Units.val h3).symm.trans ?_
    change (θ.elt A a : Q) ⊗ₜ[A] 1 * 1 ⊗ₜ[A] (θ.elt A a : Q) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The function `e_m` on an affine `S`-scheme: the coefficient of index `m` of `θ`. -/
noncomputable def coef (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) (m : M) : A :=
  (θ.elt A a : AddMonoidAlgebra A (Additive M)).coeff (.ofMul m)

theorem coef_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : Spec (.of A) ⟶ S)
    (m : M) : θ.coef B (Spec.map (CommRingCat.ofHom φ) ≫ a) m = φ (θ.coef A a m) := by
  let ψ : AddMonoidAlgebra A (Additive M) →+* AddMonoidAlgebra B (Additive M) :=
    AddMonoidAlgebra.mapRingHom (Additive M) φ
  have h := θ.aff_eq ((algebraMap B (AddMonoidAlgebra B (Additive M))).comp φ) a (univ M B) ψ
    (by ext x; simp [ψ]) (fun m ↦ by simp [ψ, univ_val])
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] at h
  rw [coef, elt, h]
  simp [ψ, coef]

/-- If `e_m = 1`, then `θ` is the evaluation at `m`. -/
theorem aff_of_coef {A : Type u} [CommRing A] {a : Spec (.of A) ⟶ S} {m : M}
    (h : θ.coef A a m = 1) (χ : M →* Aˣ) : θ.aff A a χ = χ m := by
  classical
  obtain ⟨-, h2, -⟩ := grouplike_partition (θ.isGroupLikeElem_elt A a)
  have h3 : (θ.elt A a : AddMonoidAlgebra A (Additive M)) =
      AddMonoidAlgebra.single (.ofMul m) 1 := by
    ext n
    rcases eq_or_ne n (.ofMul m) with rfl | hn
    · exact h.trans Finsupp.single_eq_same.symm
    · have h4 := h2 n (.ofMul m) hn
      change _ * θ.coef A a m = 0 at h4
      rw [h, mul_one] at h4
      rw [h4]
      simp [hn.symm]
  let ψ : AddMonoidAlgebra A (Additive M) →ₐ[A] A :=
    AddMonoidAlgebra.lift A A (Additive M) ((Units.coeHom A).comp χ)
  have h5 (n : M) : ψ (AddMonoidAlgebra.single (.ofMul n) 1) = χ n := by
    simp only [ψ, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  have h6 := θ.aff_eq (.id A) a χ ψ.toRingHom (RingHom.ext ψ.commutes) h5
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at h6
  rw [h6]
  exact Units.ext ((congrArg ψ h3).trans (h5 m))

theorem coef_field {K : Type u} [Field K] (a : Spec (.of K) ⟶ S) :
    ∃ m, ∀ n, θ.coef K a n = 1 ↔ n = m := by
  classical
  obtain ⟨m, hm, -⟩ := grouplike_connected
    (fun e he ↦ IsIdempotentElem.iff_eq_zero_or_one.1 he) (θ.isGroupLikeElem_elt K a)
  refine ⟨m.toMul, fun n ↦ ?_⟩
  rw [coef, hm]
  change (Finsupp.single m (1 : K)) (.ofMul n) = 1 ↔ _
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · simp only [zero_ne_one, false_iff]
    rintro rfl
    exact h rfl

theorem mem_basicOpen_map {A K : Type u} [CommRing A] [Field K] (φ : A →+* K)
    (w : Spec (.of K)) (e : A) :
    Spec.map (CommRingCat.ofHom φ) w ∈ PrimeSpectrum.basicOpen e ↔ φ e ≠ 0 := by
  change ¬ φ e ∈ (show PrimeSpectrum K from w).asIdeal ↔ _
  rw [(Ideal.eq_bot_or_top _).resolve_right (show PrimeSpectrum K from w).isPrime.ne_top,
    Ideal.mem_bot]

/-- The section of `M_S` defined by `θ`, as a function on `S`. -/
noncomputable def index (s : S) : M :=
  (θ.coef_field (S.fromSpecResidueField s)).choose

theorem index_eq_iff_mem_basicOpen {A : Type u} [CommRing A] (a : Spec (.of A) ⟶ S) (m : M)
    (z : Spec (.of A)) :
    θ.index (a z) = m ↔ z ∈ PrimeSpectrum.basicOpen (θ.coef A a m) := by
  let L := (Spec (.of A)).residueField z
  have h1 : θ.coef (S.residueField (a z)) (S.fromSpecResidueField (a z)) m = 1 ↔
      m = θ.index (a z) :=
    (θ.coef_field (S.fromSpecResidueField (a z))).choose_spec m
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((Spec (.of A)).fromSpecResidueField z)
  have h2 := θ.coef_map (a.residueFieldMap z).hom (S.fromSpecResidueField (a z)) m
  have h3 := θ.coef_map φ.hom a m
  have h4 : Spec.map (CommRingCat.ofHom (a.residueFieldMap z).hom) ≫
      S.fromSpecResidueField (a z) = Spec.map (CommRingCat.ofHom φ.hom) ≫ a := by
    rw [CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, hφ,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [h4, h3] at h2
  have hidem : θ.coef (S.residueField (a z)) (S.fromSpecResidueField (a z)) m = 0 ∨
      θ.coef (S.residueField (a z)) (S.fromSpecResidueField (a z)) m = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.1
      ((grouplike_partition (θ.isGroupLikeElem_elt _ (S.fromSpecResidueField (a z)))).1 _)
  have h5 : z ∈ PrimeSpectrum.basicOpen (θ.coef A a m) ↔ φ.hom (θ.coef A a m) ≠ 0 := by
    have h6 := mem_basicOpen_map φ.hom (IsLocalRing.closedPoint L) (θ.coef A a m)
    have h7 : Spec.map (CommRingCat.ofHom φ.hom) (IsLocalRing.closedPoint L) = z := by
      rw [CommRingCat.ofHom_hom, hφ]
      exact Scheme.fromSpecResidueField_apply _ _
    exact (iff_of_eq (congrArg (· ∈ PrimeSpectrum.basicOpen (θ.coef A a m)) h7.symm)).trans h6
  rw [h5, h2, eq_comm, ← h1]
  rcases hidem with h | h
  · refine iff_of_false (fun e ↦ zero_ne_one (h.symm.trans e)) (not_not_intro ?_)
    exact (congrArg _ h).trans (map_zero _)
  · refine iff_of_true h fun e ↦ one_ne_zero (?_ : (1 : (Spec (.of A)).residueField z) = 0)
    exact (map_one _).symm.trans ((congrArg _ h).symm.trans e)

theorem isLocallyConstant_index : IsLocallyConstant θ.index := by
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun m ↦ isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤) (x := s) trivial
  let a : Spec (.of Γ(S, U)) ⟶ S := hU.fromSpec
  obtain ⟨z, rfl⟩ : s ∈ Set.range a := by rwa [hU.range_fromSpec]
  refine Filter.mem_of_superset ((a.isOpenEmbedding.isOpenMap _
    (PrimeSpectrum.basicOpen (θ.coef _ a m)).isOpen).mem_nhds
      ⟨z, (θ.index_eq_iff_mem_basicOpen a m z).1 hs, rfl⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (θ.index_eq_iff_mem_basicOpen a m y).2 hy

/-- On an affine `S`-scheme on which the index is `m`, `θ` is the evaluation at `m`. -/
theorem aff_of_index {A : Type u} [CommRing A] (a : Spec (.of A) ⟶ S) (m : M)
    (h : ∀ z, θ.index (a z) = m) (χ : M →* Aˣ) : θ.aff A a χ = χ m := by
  refine θ.aff_of_coef ?_ χ
  have h1 : IsUnit (θ.coef A a m) := by
    by_contra hu
    obtain ⟨p, hp, hm⟩ := exists_max_ideal_of_mem_nonunits hu
    exact (θ.index_eq_iff_mem_basicOpen a m ⟨p, hp.isPrime⟩).1 (h _) hm
  exact (IsIdempotentElem.iff_eq_one_of_isUnit h1).1
    ((grouplike_partition (θ.isGroupLikeElem_elt A a)).1 _)

end DualHom

theorem un_ext_affine {X : Scheme.{u}} {a b : Un X}
    (h : ∀ (A : Type u) [CommRing A] (f : Spec (.of A) ⟶ X), pb f a = pb f b) : a = b := by
  obtain ⟨f, rfl⟩ := (unEquiv X).surjective a
  obtain ⟨g, rfl⟩ := (unEquiv X).surjective b
  refine congrArg _ (X.affineCover.hom_ext _ _ fun i ↦ (unEquiv _).injective ?_)
  rw [unEquiv_comp, unEquiv_comp]
  exact h _ _

theorem exists_unSpec_comp (A : Type u) [CommRing A] (χ : M →* Un (Spec (.of A))) :
    ∃ χ' : M →* Aˣ, (unSpec A).toMonoidHom.comp χ' = χ :=
  ⟨(unSpec A).symm.toMonoidHom.comp χ, MonoidHom.ext fun n ↦ (unSpec A).apply_symm_apply (χ n)⟩

theorem DualHom.app_spec (θ : DualHom M S) {A : Type u} [CommRing A] (a : Spec (.of A) ⟶ S)
    (m : M) (h : ∀ z, θ.index (a z) = m) (χ : M →* Un (Spec (.of A))) : θ.app _ a χ = χ m := by
  obtain ⟨χ', rfl⟩ := exists_unSpec_comp A χ
  rw [← θ.unSpec_aff, θ.aff_of_index a m h χ']
  rfl

/-- On an `S`-scheme on which the index is `m`, `θ` is the evaluation at `m`. -/
theorem DualHom.app_of_index (θ : DualHom M S) {X : Scheme.{u}} (x : X ⟶ S) (m : M)
    (h : ∀ z, θ.index (x z) = m) (χ : M →* Un X) : θ.app X x χ = χ m := by
  refine un_ext_affine ?_
  intro A _ f
  have h1 := θ.naturality f x χ
  exact h1.symm.trans (θ.app_spec (f ≫ x) m (fun z ↦ h (f z)) ((pb f).comp χ))

theorem toDualHom_index (θ : DualHom M S) :
    toDualHom ⟨θ.index, θ.isLocallyConstant_index⟩ = θ := by
  let c : LocallyConstant S M := ⟨θ.index, θ.isLocallyConstant_index⟩
  refine DualHom.ext (funext fun X ↦ funext fun x ↦ MonoidHom.ext fun χ ↦ ?_)
  refine un_ext_pieces (c.comap ⟨x, x.continuous⟩) fun m ↦ ?_
  have h (z : (pieceOpen (c.comap ⟨x, x.continuous⟩) m : Scheme.{u})) :
      θ.index (((pieceOpen (c.comap ⟨x, x.continuous⟩) m).ι ≫ x) z) = m := z.property
  rw [← θ.naturality, θ.app_of_index _ m h, ← DualHom.naturality]
  exact toDualHom_app c _ _ m h

theorem toDualHom_injective :
    Function.Injective (toDualHom : LocallyConstant S M → DualHom M S) := by
  intro c c' h
  ext s
  let K := S.residueField s
  let Q := AddMonoidAlgebra K (Additive M)
  let x : Spec (.of Q) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap K Q)) ≫ S.fromSpecResidueField s
  have hx (z : Spec (.of Q)) : x z = s := by
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  let χ := (unSpec Q).toMonoidHom.comp (DualHom.univ M K)
  have h1 := toDualHom_app c x χ (c s) fun z ↦ by rw [hx]
  have h2 := toDualHom_app c' x χ (c' s) fun z ↦ by rw [hx]
  rw [h, h2] at h1
  have h3 := congrArg Units.val ((unSpec Q).injective h1)
  rw [DualHom.univ_val, DualHom.univ_val] at h3
  exact (Finsupp.single_left_injective (one_ne_zero (α := K))
    (congrArg AddMonoidAlgebra.coeff h3)).symm

/-- `M_S → D(D(M))` is compatible with the multiplications. -/
theorem toDualHom_mul (c c' : LocallyConstant S M) {X : Scheme.{u}} (x : X ⟶ S)
    (χ : M →* Un X) : (toDualHom (c * c')).app X x χ =
      (toDualHom c).app X x χ * (toDualHom c').app X x χ := by
  let d : LocallyConstant S (M × M) :=
    ⟨fun s ↦ (c s, c' s), c.isLocallyConstant.prodMk c'.isLocallyConstant⟩
  refine un_ext_pieces (d.comap ⟨x, x.continuous⟩) fun m ↦ ?_
  have h (z : (pieceOpen (d.comap ⟨x, x.continuous⟩) m : Scheme.{u})) :
      d (((pieceOpen (d.comap ⟨x, x.continuous⟩) m).ι ≫ x) z) = m := z.property
  rw [map_mul, ← DualHom.naturality, ← DualHom.naturality, ← DualHom.naturality,
    toDualHom_app c _ _ m.1 fun z ↦ congrArg Prod.fst (h z),
    toDualHom_app c' _ _ m.2 fun z ↦ congrArg Prod.snd (h z),
    toDualHom_app (c * c') _ _ (m.1 * m.2) fun z ↦ congrArg (fun p ↦ p.1 * p.2) (h z), map_mul]

/-- _lTf_L0yvrU-30047 (8:20:47) [thm] For an abelian group `M` and any scheme `S`,
`M_S → D(D(M))` is an isomorphism: the homomorphisms `D(M)_S → 𝔾_{m,S}` are the sections of `M_S`
over `S`, i.e. the partitions of `S` into open sets indexed by `M`. -/
@[buffalo "_lTf_L0yvrU-30047"]
theorem bidual_bijective :
    Function.Bijective (toDualHom : LocallyConstant S M → DualHom M S) :=
  ⟨toDualHom_injective, fun θ ↦ ⟨_, toDualHom_index θ⟩⟩

/-! ## Homomorphisms between diagonalizable groups -/

variable (N : Type u) [CommGroup N]

variable (M S) in
/-- A homomorphism of functors in groups `D(M)_S → D(N)_S`. -/
@[ext]
structure DiagHom where
  /-- The homomorphism on the points with values in `X`. -/
  app (X : Scheme.{u}) (x : X ⟶ S) : (M →* Un X) →* (N →* Un X)
  naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y ⟶ S) (χ : M →* Un Y) :
    app X (f ≫ y) ((pb f).comp χ) = (pb f).comp (app Y y χ)

variable {N}

/-- The transpose `D(f) : D(M)_S → D(N)_S` of a homomorphism `f : N_S → M_S`, i.e. of a
homomorphism from `N` to the group of sections of `M_S`: `χ` is sent to `χ ∘ f`. -/
noncomputable def dualMap (f : N →* LocallyConstant S M) : DiagHom M S N where
  app X x := MonoidHom.mk' (fun χ ↦ MonoidHom.mk' (fun n ↦ (toDualHom (f n)).app X x χ)
    fun n n' ↦ by rw [map_mul, toDualHom_mul])
    fun χ ψ ↦ MonoidHom.ext fun n ↦ map_mul ((toDualHom (f n)).app X x) χ ψ
  naturality g y χ := MonoidHom.ext fun n ↦ (toDualHom (f n)).naturality g y χ

/-- _lTf_L0yvrU-30490 (8:28:10) [thm] The functor `D` is fully faithful from constant abelian
groups over `S` to diagonalizable groups: every homomorphism `D(M)_S → D(N)_S` is the transpose of
a unique homomorphism `N_S → M_S`. Essential surjectivity is the definition of diagonalizable
groups. -/
@[buffalo "_lTf_L0yvrU-30490"]
theorem dualMap_bijective :
    Function.Bijective (dualMap : (N →* LocallyConstant S M) → DiagHom M S N) := by
  constructor
  · intro f g h
    refine MonoidHom.ext fun n ↦ toDualHom_injective (DualHom.ext (funext fun X ↦ funext fun x ↦
      MonoidHom.ext fun χ ↦ ?_))
    exact congrArg (fun e : DiagHom M S N ↦ e.app X x χ n) h
  · intro η
    let θ (n : N) : DualHom M S :=
      { app X x := (MonoidHom.eval n).comp (η.app X x)
        naturality g y χ := DFunLike.congr_fun (η.naturality g y χ) n }
    choose c hc using fun n ↦ bidual_bijective.2 (θ n)
    refine ⟨MonoidHom.mk' c fun n n' ↦ toDualHom_injective (DualHom.ext (funext fun X ↦
      funext fun x ↦ MonoidHom.ext fun χ ↦ ?_)), DiagHom.ext (funext fun X ↦ funext fun x ↦
        MonoidHom.ext fun χ ↦ MonoidHom.ext fun n ↦ ?_)⟩
    · rw [toDualHom_mul, hc, hc, hc]
      exact map_mul (η.app X x χ) n n'
    · change (toDualHom (c n)).app X x χ = _
      rw [hc]
      rfl

end Buffalo.Groupes.Part02
