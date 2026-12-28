/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart01e
public import Buffalo.AlgebraicGeometry.FlatQuotientKernel
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The group schemes `GL_m` and `B` over a field

Over a field `k`, the spectrum of `k[T_ij][1/det]` is a group scheme `GL_m`: its points with values
in a scheme `T` over `k` are the invertible matrices over the global functions of `T`. The closed
subscheme `B` defined by the vanishing of the entries under the diagonal is a subgroup scheme, the
Borel subgroup of the upper triangular matrices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Matrix Opposite

universe u

namespace Buffalo.FlagVariety

open AG.Part01

/-! ## Morphisms to an affine scheme -/

section Affine

variable {R : Type u} [CommRing R] {X X' : Scheme.{u}}

/-- The homomorphism from `R` to the global functions of `X` given by a morphism to `Spec R`. -/
noncomputable def ringOf (f : X ⟶ Spec (.of R)) : R →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

/-- The morphism to `Spec R` given by a homomorphism from `R` to the global functions. -/
noncomputable def ofRing (φ : R →+* Γ(X, ⊤)) : X ⟶ Spec (.of R) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

theorem ofRing_ringOf (f : X ⟶ Spec (.of R)) : ofRing (ringOf f) = f := by
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id]

theorem ringOf_ofRing (φ : R →+* Γ(X, ⊤)) : ringOf (ofRing φ) = φ := by
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id, Category.comp_id]
  exact congrArg CommRingCat.Hom.hom h

theorem ringOf_comp (g : X' ⟶ X) (f : X ⟶ Spec (.of R)) :
    ringOf (g ≫ f) = g.appTop.hom.comp (ringOf f) := by
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ (g ≫ f).appTop =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) ≫ g.appTop := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
  exact congrArg CommRingCat.Hom.hom h

theorem ringOf_specMap {R' : Type u} [CommRing R'] (f : X ⟶ Spec (.of R')) (ψ : R →+* R') :
    ringOf (f ≫ Spec.map (CommRingCat.ofHom ψ)) = (ringOf f).comp ψ := by
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom ψ)).appTop =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of R')).inv ≫ f.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  exact congrArg CommRingCat.Hom.hom h

end Affine

variable (k : Type u) [Field k] (m : ℕ)

/-! ## The group scheme `GL_m` -/

/-- The scheme `GL_m` over the field `k`. -/
noncomputable def GLk : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (GLRing k m))))

variable {k m}

/-- The matrix over the global functions of `T` given by a point of `GL_m` with values in `T`. -/
noncomputable def matrixOf {T : Over (Spec (.of k))} (f : T ⟶ GLk k m) : GL (Fin m) Γ(T.left, ⊤) :=
  GeneralLinearGroup.map (ringOf (R := GLRing k m) f.left) (genGL k m)

theorem ringOf_left {T : Over (Spec (.of k))} (f : T ⟶ GLk k m) :
    (ringOf (R := GLRing k m) f.left).comp (algebraMap k (GLRing k m)) = ringOf T.hom :=
  (ringOf_specMap (R := k) (R' := GLRing k m) f.left _).symm.trans (congrArg ringOf (Over.w f))

theorem matrixOf_comp {T T' : Over (Spec (.of k))} (g : T' ⟶ T) (f : T ⟶ GLk k m) :
    matrixOf (g ≫ f) = GeneralLinearGroup.map g.left.appTop.hom (matrixOf f) := by
  have h := ringOf_comp (R := GLRing k m) g.left f.left
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  exact DFunLike.congr_fun h (genGL k m i j)

/-- The points of `GL_m` with values in `T` are the invertible matrices over the global functions
of `T`. -/
noncomputable def matrixEquiv (T : Over (Spec (.of k))) :
    (T ⟶ GLk k m) ≃ GL (Fin m) Γ(T.left, ⊤) where
  toFun := matrixOf
  invFun g :=
    letI := (ringOf T.hom).toAlgebra
    Over.homMk (ofRing (evalGL k m g).toRingHom) (by
      change ofRing _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (GLRing k m))) = T.hom
      rw [← ofRing_ringOf (ofRing _ ≫ _), ringOf_specMap, ringOf_ofRing, ← ofRing_ringOf T.hom]
      exact congrArg ofRing (RingHom.ext fun x ↦ (evalGL k m g).commutes x))
  left_inv f := by
    let _ := (ringOf T.hom).toAlgebra
    let φ : GLRing k m →ₐ[k] Γ(T.left, ⊤) :=
      { ringOf (R := GLRing k m) f.left with
        commutes' := fun x ↦ DFunLike.congr_fun (ringOf_left f) x }
    have h : evalGL k m (matrixOf f) = φ := glRing_hom_ext fun a b ↦ evalGL_genGL k m _ a b
    refine Over.OverMorphism.ext ?_
    change ofRing (evalGL k m (matrixOf f)).toRingHom = f.left
    rw [h]
    exact ofRing_ringOf (R := GLRing k m) f.left
  right_inv g := by
    let _ := (ringOf T.hom).toAlgebra
    change GeneralLinearGroup.map (ringOf (ofRing (evalGL k m g).toRingHom)) (genGL k m) = g
    rw [ringOf_ofRing]
    exact map_evalGL k m g

variable (k m) in
/-- The functor of the invertible matrices over the global functions. -/
noncomputable def matrixFunctor : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (GL (Fin m) Γ(T.unop.left, ⊤))
  map f := GrpCat.ofHom (GeneralLinearGroup.map f.unop.left.appTop.hom)
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun g ↦ Units.ext (Matrix.ext fun i j ↦ ?_)
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Units.ext (Matrix.ext fun i j ↦ ?_)
    rfl

variable (k m) in
/-- `GL_m` represents the functor of the invertible matrices. -/
noncomputable def matrixRepr : (matrixFunctor k m ⋙ forget _).RepresentableBy (GLk k m) where
  homEquiv := matrixEquiv _
  homEquiv_comp g f := matrixOf_comp g f

noncomputable instance : GrpObj (GLk k m) := GrpObj.ofRepresentableBy _ _ (matrixRepr k m)

theorem matrixOf_mul {T : Over (Spec (.of k))} (f g : T ⟶ GLk k m) :
    matrixOf (f * g) = matrixOf f * matrixOf g := by
  have h : matrixOf (μ[GLk k m]) = matrixOf (fst _ _) * matrixOf (snd _ _) :=
    (matrixEquiv _).apply_symm_apply _
  rw [Hom.mul_def, matrixOf_comp, h, map_mul, ← matrixOf_comp, ← matrixOf_comp, lift_fst,
    lift_snd]

/-- The points of `GL_m` with values in `T`, as a group. -/
noncomputable def matrixHom (T : Over (Spec (.of k))) : (T ⟶ GLk k m) →* GL (Fin m) Γ(T.left, ⊤) :=
  MonoidHom.mk' matrixOf matrixOf_mul

theorem matrixOf_injective {T : Over (Spec (.of k))} :
    Function.Injective (matrixOf : (T ⟶ GLk k m) → _) := (matrixEquiv T).injective

/-! ## The Borel subgroup -/

section Borel

variable {Z : Type*} [CommRing Z]

theorem borel_mul {g h : GL (Fin m) Z} (hg : g ∈ borel m Z) (hh : h ∈ borel m Z) :
    g * h ∈ borel m Z := by
  intro i j hij
  exact BlockTriangular.mul (b := id) (fun i j h ↦ hg i j h) (fun i j h ↦ hh i j h) hij

theorem borel_one : (1 : GL (Fin m) Z) ∈ borel m Z :=
  fun _ _ hij ↦ blockTriangular_one (b := id) hij

theorem borel_inv {g : GL (Fin m) Z} (hg : g ∈ borel m Z) : g⁻¹ ∈ borel m Z := by
  intro i j hij
  let _ : Invertible (g : Matrix (Fin m) (Fin m) Z) := g.invertible
  rw [coe_units_inv]
  exact blockTriangular_inv_of_blockTriangular (b := id) (fun i j h ↦ hg i j h) hij

end Borel

variable (k m)

/-- The ideal of the entries under the diagonal. -/
noncomputable def borelIdeal : Ideal (GLRing k m) :=
  Ideal.span {x | ∃ i j : Fin m, j < i ∧ x = genGL k m i j}

/-- The scheme `B` of the invertible upper triangular matrices. -/
noncomputable def Bk : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (GLRing k m ⧸ borelIdeal k m))))

/-- The inclusion of `B` in `GL_m`. -/
noncomputable def borelι : Bk k m ⟶ GLk k m :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (borelIdeal k m)))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)

instance : IsClosedImmersion (borelι k m).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

instance : Mono (borelι k m) := Over.mono_of_mono_left _

variable {k m}

/-- A point of `GL_m` is in `B` when its matrix is upper triangular. -/
theorem exists_borel_iff {T : Over (Spec (.of k))} (x : T ⟶ GLk k m) :
    (∃ b : T ⟶ Bk k m, b ≫ borelι k m = x) ↔ matrixOf x ∈ borel m Γ(T.left, ⊤) := by
  constructor
  · rintro ⟨b, rfl⟩ i j hij
    have h : ringOf (R := GLRing k m) (b ≫ borelι k m).left =
        (ringOf (R := GLRing k m ⧸ borelIdeal k m) b.left).comp (Ideal.Quotient.mk _) :=
      ringOf_specMap b.left _
    refine (DFunLike.congr_fun h (genGL k m i j)).trans ?_
    have h0 : (genGL k m i j : GLRing k m) ∈ borelIdeal k m :=
      Ideal.subset_span ⟨i, j, hij, rfl⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h0, map_zero]
  · intro hx
    let φ : GLRing k m ⧸ borelIdeal k m →+* Γ(T.left, ⊤) :=
      Ideal.Quotient.lift _ (ringOf (R := GLRing k m) x.left) fun a ha ↦ by
        have : borelIdeal k m ≤ RingHom.ker (ringOf (R := GLRing k m) x.left) := by
          refine Ideal.span_le.2 ?_
          rintro _ ⟨i, j, hij, rfl⟩
          exact hx i j hij
        exact this ha
    let ψ : T.left ⟶ (Bk k m).left := ofRing φ
    have hφ : ψ ≫ (borelι k m).left = x.left := by
      change ofRing φ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (borelIdeal k m))) = _
      rw [← ofRing_ringOf (ofRing φ ≫ _), ringOf_specMap, ringOf_ofRing,
        ← ofRing_ringOf (R := GLRing k m) x.left]
      rfl
    refine ⟨Over.homMk ψ ?_, Over.OverMorphism.ext hφ⟩
    rw [← Over.w (borelι k m), reassoc_of% hφ, Over.w]

theorem exists_grpObj_borel : ∃ _ : GrpObj (Bk k m), IsMonHom (borelι k m) := by
  obtain ⟨e, he⟩ := (exists_borel_iff (1 : 𝟙_ _ ⟶ GLk k m)).2 (by
    rw [show matrixOf (1 : 𝟙_ _ ⟶ GLk k m) = 1 from map_one (matrixHom _)]
    exact borel_one)
  obtain ⟨p, hp⟩ := (exists_borel_iff
      ((fst (Bk k m) (Bk k m) ≫ borelι k m) * (snd (Bk k m) (Bk k m) ≫ borelι k m))).2 (by
    rw [matrixOf_mul]
    exact borel_mul ((exists_borel_iff _).1 ⟨_, rfl⟩) ((exists_borel_iff _).1 ⟨_, rfl⟩))
  obtain ⟨v, hv⟩ := (exists_borel_iff (borelι k m)⁻¹).2 (by
    rw [show matrixOf (borelι k m)⁻¹ = (matrixOf (borelι k m))⁻¹ from map_inv (matrixHom _) _]
    exact borel_inv ((exists_borel_iff _).1 ⟨𝟙 _, Category.id_comp _⟩))
  exact exists_grpObj_of_mono (borelι k m) e p v he hp hv

/-- The group structure of `B`. -/
noncomputable instance : GrpObj (Bk k m) := exists_grpObj_borel.choose

instance : IsMonHom (borelι k m) := exists_grpObj_borel.choose_spec

/-! ## Finiteness -/

instance : LocallyOfFiniteType (GLk k m).hom := by
  have : Algebra.FiniteType k (GLRing k m) :=
    .trans (S := MvPolynomial (Fin m × Fin m) k) inferInstance
      inferInstance
  change LocallyOfFiniteType (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 this

instance : QuasiCompact (GLk k m).hom := inferInstanceAs (QuasiCompact (Spec.map _))

end Buffalo.FlagVariety
