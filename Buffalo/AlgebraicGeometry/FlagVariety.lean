/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.FlagVarietyGroup
public import Buffalo.AlgebraicGeometry.FlatQuotientSubgroup
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Buffalo.AlgebraicGeometry.FlagVarietyIwasawa
import Mathlib.AlgebraicGeometry.AffineSpace
import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.ValuativeCriterionRefinedNecessity
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 01: the flag variety `GL_m / B`

Let `k` be a field and `B` the subgroup scheme of the upper triangular matrices in `GL_m`. The
quotient `GL_m / B` exists as a scheme over `k`: there is a flat, surjective morphism
`q : GL_m ⟶ Y`, locally of finite presentation, whose fibres are the cosets `x B`, so that `Y` is
the quotient in the sense of sheaves for the fppf topology. The scheme `Y` is a complete variety,
that is, it is proper and geometrically integral over `k`, and its global functions are the
constants (`Buffalo.AG.Part01.thm_17536_flag`).

* Properness: `Y` is separated because `B` is closed. By the valuative criterion, it is enough to
  extend to `Spec R`, where `R` is a valuation ring with fraction field `K`, the points of `Y` which
  come from a point of `GL_m` with values in `K`. This results from `GL_m(K) = GL_m(R) B(K)`.
* Integrality: `GL_m` is geometrically integral, being an open subscheme of an affine space, and
  integrality descends along flat surjective morphisms.
* Global functions: a function on `Y` gives a function on `GL_m` invariant under `B`, which is
  constant.

## References

* the Buffalo lectures on algebraic geometry (1973), 4 June 1973, video `51wmmpHand0`,
  4:52:16 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Matrix Opposite

universe u

namespace Buffalo.FlagVariety

open AG.Part01

/-! ## Integrality -/

/-- Integrality descends along a flat surjective morphism. -/
theorem isIntegral_of_flat_of_surjective {X Y : Scheme.{u}} (q : X ⟶ Y) [Flat q] [Surjective q]
    [IsIntegral X] : IsIntegral Y := by
  have : IrreducibleSpace Y := q.surjective.irreducibleSpace q.continuous
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := by
    intro y
    obtain ⟨x, rfl⟩ := q.surjective y
    algebraize [(q.stalkMap x).hom]
    have : Module.FaithfullyFlat (Y.presheaf.stalk (q x)) (X.presheaf.stalk x) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap q x) (q.toLRSHom.prop x)
    exact isReduced_of_injective (q.stalkMap x).hom (‹RingHom.FaithfullyFlat _›.injective)
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Geometric integrality descends along a flat surjective morphism. -/
theorem geometricallyIntegral_of_flat {X Y S : Scheme.{u}} (q : X ⟶ Y) (f : Y ⟶ S) [Flat q]
    [Surjective q] [GeometricallyIntegral (q ≫ f)] : GeometricallyIntegral f := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have h' : IsPullback (pullback.fst q fst) (pullback.snd q fst ≫ snd) (q ≫ f) y :=
    (IsPullback.of_hasPullback q fst).paste_vert h
  have := GeometricallyIntegral.geometrically_isIntegral (f := q ≫ f) y _ _ h'
  exact isIntegral_of_flat_of_surjective (pullback.snd q fst)

/-- An open subscheme of a geometrically integral scheme over `S` is geometrically integral when
it is mapped onto `S`. -/
theorem geometricallyIntegral_of_isOpenImmersion {U X S : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ S)
    [IsOpenImmersion i] [GeometricallyIntegral f] [Surjective (i ≫ f)] :
    GeometricallyIntegral (i ≫ f) := by
  refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
  have h₁ : IsPullback (pullback.fst f y) (pullback.snd f y) f y := .of_hasPullback f y
  have := GeometricallyIntegral.geometrically_isIntegral (f := f) y _ _ h₁
  let l : Z ⟶ pullback f y := h₁.lift (fst ≫ i) snd (by rw [Category.assoc, h.w])
  have hl : IsPullback fst l i (pullback.fst f y) :=
    IsPullback.of_bot (by rw [h₁.lift_snd]; exact h) (h₁.lift_fst _ _ _).symm h₁
  have : IsOpenImmersion l := MorphismProperty.of_isPullback hl ‹_›
  have : Surjective snd := MorphismProperty.of_isPullback h ‹_›
  obtain ⟨z, -⟩ := snd.surjective (IsLocalRing.closedPoint K)
  have : Nonempty Z := ⟨z⟩
  exact isIntegral_of_isOpenImmersion l

variable (k : Type u) [Field k] (m : ℕ)

instance : GeometricallyIntegral (GLk k m).hom := by
  let P := MvPolynomial (Fin m × Fin m) k
  let i : Spec (.of (GLRing k m)) ⟶ Spec (.of P) :=
    Spec.map (CommRingCat.ofHom (algebraMap P (GLRing k m)))
  let f : Spec (.of P) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k P))
  have hi : IsOpenImmersion i :=
    IsOpenImmersion.of_isLocalization (mvPolynomialX (Fin m) (Fin m) k).det
  have hf : GeometricallyIntegral f := by
    let e : P ≃ₐ[k] MvPolynomial (ULift.{u} (Fin m × Fin m)) k :=
      MvPolynomial.renameEquiv k Equiv.ulift.symm
    let θ : Spec (.of P) ⟶ 𝔸(ULift.{u} (Fin m × Fin m); Spec (.of k)) :=
      Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m × Fin m)) (.of k)).inv
    have : IsIso (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) :=
      e.symm.toRingEquiv.toCommRingCatIso.isIso_hom
    have h : f = θ ≫ (𝔸(ULift.{u} (Fin m × Fin m); Spec (.of k)) ↘ Spec (.of k)) := by
      rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun x ↦ (e.symm.commutes x).symm)
    have : MorphismProperty.RespectsIso @GeometricallyIntegral.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [h, MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    infer_instance
  have e : (GLk k m).hom = i ≫ f := by
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    rfl
  have : Surjective (i ≫ f) := by
    refine ⟨fun y ↦ ⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ GLk k m).left y, ?_⟩⟩
    exact Subsingleton.elim _ _
  rw [e]
  exact geometricallyIntegral_of_isOpenImmersion i f

/-! ## Properness and global functions -/

variable {k m} {Y : Over (Spec (.of k))} {q : GLk k m ⟶ Y}

/-- A point of `Y = GL_m / B` with values in the fraction field `K` of a valuation ring `R`, which
comes from a point of `GL_m`, extends to a point with values in `R`. -/
theorem exists_extension {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (hq : ∀ (T : Over (Spec (.of k))) (x y : T ⟶ GLk k m),
      (∃ h : T ⟶ Bk k m, y = x * (h ≫ borelι k m)) → x ≫ q = y ≫ q)
    (s : Spec (.of R) ⟶ Spec (.of k))
    (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ GLk k m) :
    ∃ y : Over.mk s ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ y.left =
      x.left ≫ q.left := by
  let φ : (.of R : CommRingCat.{u}) ⟶ .of K := CommRingCat.ofHom (algebraMap R K)
  let c : Over.mk (Spec.map φ ≫ s) ⟶ Over.mk s := Over.homMk (Spec.map φ)
  let g : GL (Fin m) K := GeneralLinearGroup.map (Scheme.ΓSpecIso (.of K)).hom.hom (matrixOf x)
  obtain ⟨u, hu⟩ := exists_triangular (R := R) (g : Matrix (Fin m) (Fin m) K)
  let v : Over.mk s ⟶ GLk k m := (matrixEquiv _).symm
    (GeneralLinearGroup.map (Scheme.ΓSpecIso (.of R)).inv.hom u)
  have hv : matrixOf v = GeneralLinearGroup.map (Scheme.ΓSpecIso (.of R)).inv.hom u :=
    (matrixEquiv _).apply_symm_apply _
  have hcv : matrixOf (c ≫ v) = GeneralLinearGroup.map (Scheme.ΓSpecIso (.of K)).inv.hom
      (GeneralLinearGroup.map (algebraMap R K) u) := by
    rw [matrixOf_comp, hv]
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality φ))
      (u i j)).symm
  have hg : matrixOf x = GeneralLinearGroup.map (Scheme.ΓSpecIso (.of K)).inv.hom g := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of K)).hom_inv_id)
      (matrixOf x i j)).symm
  have hb : matrixOf ((c ≫ v) * x) ∈ borel m Γ(Spec (.of K), ⊤) := by
    rw [matrixOf_mul, hcv, hg, ← map_mul]
    intro i j hij
    exact (congrArg (Scheme.ΓSpecIso (.of K)).inv.hom (hu i j hij)).trans (map_zero _)
  obtain ⟨b, hb⟩ := (exists_borel_iff _).2 hb
  let w : Over.mk s ⟶ GLk k m := v⁻¹
  have hw : c ≫ w = (c ≫ v)⁻¹ := GrpObj.comp_inv c v
  refine ⟨w ≫ q, ?_⟩
  have h := hq _ (c ≫ w) x ⟨b, by rw [hb, hw, inv_mul_cancel_left]⟩
  rw [Category.assoc] at h
  exact congrArg CommaMorphism.left h

/-- The quotient `GL_m / B` is proper over `k`. -/
theorem isProper_quotient [Surjective q.left] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom]
    (hq : ∀ (T : Over (Spec (.of k))) (x y : T ⟶ GLk k m),
      (∃ h : T ⟶ Bk k m, y = x * (h ≫ borelι k m)) → x ≫ q = y ≫ q) : IsProper Y.hom := by
  have : QuasiCompact q.left := by
    have : QuasiCompact (q.left ≫ Y.hom) := by rw [Over.w]; infer_instance
    exact .of_comp q.left Y.hom
  have : UniversallyClosed Y.hom := by
    refine universallyClosed_of_hasLift_of_denseRange_of_isSeparated q.left Y.hom
      q.left.surjective.denseRange fun D g hg ↦ ?_
    obtain ⟨y, hy⟩ := exists_extension hq D.i₂ (Over.homMk g (by
      change g ≫ (GLk k m).hom = _
      rw [← Over.w q, reassoc_of% hg]
      exact D.commSq.w))
    exact ⟨⟨y.left, hy.trans hg, Over.w y⟩⟩
  exact {}

/-- The global functions on `GL_m / B` are the constants. -/
theorem existsUnique_constant [Flat q.left] [Surjective q.left]
    (hq : ∀ (T : Over (Spec (.of k))) (x y : T ⟶ GLk k m),
      (∃ h : T ⟶ Bk k m, y = x * (h ≫ borelι k m)) → x ≫ q = y ≫ q) (s : Γ(Y.left, ⊤)) :
    ∃! c : k, ringOf Y.hom c = s := by
  have hY : Nonempty Y.left :=
    ⟨((1 : 𝟙_ (Over (Spec (.of k))) ⟶ GLk k m) ≫ q).left (IsLocalRing.closedPoint k)⟩
  have : Nontrivial Γ(Y.left, ⊤) := by
    have : Nonempty (⊤ : Y.left.Opens) := ⟨⟨hY.some, trivial⟩⟩
    infer_instance
  refine existsUnique_of_exists_of_unique ?_ fun c c' h h' ↦
    (ringOf Y.hom).injective (h.trans h'.symm)
  let a : GLRing k m := (Scheme.ΓSpecIso (.of (GLRing k m))).hom.hom (q.left.appTop.hom s)
  -- the value of the function at a matrix
  let pt (Z : CommAlgCat.{u} k) (g : GL (Fin m) Z) :
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Z))) ⟶ GLk k m :=
    Over.homMk (Spec.map (CommRingCat.ofHom (evalGL k m g).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
        (RingHom.ext fun x ↦ (evalGL k m g).commutes x))
  have hpt : ∀ (Z : CommAlgCat.{u} k) (g : GL (Fin m) Z),
      matrixOf (pt Z g) = GeneralLinearGroup.map (Scheme.ΓSpecIso (.of Z)).inv.hom g := by
    intro Z g
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (evalGL k m g).toRingHom))) (genGL k m i j)).symm.trans ?_
    exact congrArg (Scheme.ΓSpecIso (.of Z)).inv.hom (evalGL_genGL k m g i j)
  have hval : ∀ (Z : CommAlgCat.{u} k) (g : GL (Fin m) Z),
      evalGL k m g a = (Scheme.ΓSpecIso (.of Z)).hom.hom ((pt Z g ≫ q).left.appTop.hom s) := by
    intro Z g
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (evalGL k m g).toRingHom))) (q.left.appTop.hom s)).symm
  let F : GLF k m ⟶ forget (CommAlgCat.{u} k) :=
    { app Z := ↾fun g ↦ evalGL k m g a
      naturality Z Z' f := by
        ext g
        have h : evalGL k m (GeneralLinearGroup.map f.hom.toRingHom g) =
            f.hom.comp (evalGL k m g) := glRing_hom_ext fun i j ↦ by
          refine (evalGL_genGL k m _ i j).trans ?_
          exact (congrArg f.hom (evalGL_genGL k m g i j)).symm
        exact DFunLike.congr_fun h a }
  have hF : BorelInvariant F := by
    intro Z _ _ g b hb
    refine (hval (.of k Z) (g * b)).trans (Eq.trans ?_ (hval (.of k Z) g).symm)
    obtain ⟨β, hβ⟩ := (exists_borel_iff (pt (.of k Z) b)).2 (by
      rw [hpt]
      intro i j hij
      exact (congrArg (Scheme.ΓSpecIso (.of Z)).inv.hom (hb i j hij)).trans (map_zero _))
    have h : pt (.of k Z) (g * b) = pt (.of k Z) g * (β ≫ borelι k m) := by
      rw [hβ]
      refine matrixOf_injective ?_
      rw [matrixOf_mul, hpt, hpt, hpt, map_mul]
    rw [← hq _ _ _ ⟨β, h⟩]
  obtain ⟨c, hc⟩ := prop_17536_functions k m F hF
  refine ⟨c, ?_⟩
  have hac : a = algebraMap k (GLRing k m) c := by
    have h : evalGL k m (genGL k m) = AlgHom.id k _ :=
      glRing_hom_ext fun i j ↦ evalGL_genGL k m _ i j
    exact (DFunLike.congr_fun h a).symm.trans (hc (GLRing k m) (genGL k m))
  have hs : q.left.appTop.hom s = ringOf (GLk k m).hom c := by
    have h₁ : q.left.appTop.hom s = (Scheme.ΓSpecIso (.of (GLRing k m))).inv.hom a :=
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Scheme.ΓSpecIso (.of (GLRing k m))).hom_inv_id) (q.left.appTop.hom s)).symm
    rw [h₁, hac]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap k (GLRing k m))))) c
  -- the function is determined by its inverse image on `GL_m`
  have := Flat.epi_of_flat_of_surjective q.left
  let ψ (t : Γ(Y.left, ⊤)) : Y.left ⟶ Spec (.of (Polynomial k)) :=
    ofRing (Polynomial.eval₂RingHom (ringOf Y.hom) t)
  have hψ : ψ (ringOf Y.hom c) = ψ s := by
    refine (cancel_epi q.left).1 ?_
    rw [← ofRing_ringOf (q.left ≫ ψ _), ← ofRing_ringOf (q.left ≫ ψ s), ringOf_comp, ringOf_comp,
      ringOf_ofRing, ringOf_ofRing]
    refine congrArg ofRing (Polynomial.ringHom_ext (fun x ↦ by simp) ?_)
    have h : q.left.appTop.hom (ringOf Y.hom c) = ringOf (GLk k m).hom c := by
      rw [← Over.w q]
      exact (DFunLike.congr_fun (ringOf_comp q.left Y.hom) c).symm
    simp [hs, h]
  have h := congrArg (fun f ↦ ringOf f Polynomial.X) hψ
  simpa [ψ, ringOf_ofRing] using h

end Buffalo.FlagVariety

namespace Buffalo.AG.Part01

open FlagVariety

/-- 51wmmpHand0-17536 (4:52:16) [prop] Let `k` be a field, `GL_m` the group scheme of the
invertible matrices and `B` its closed subgroup scheme of the upper triangular matrices. There is a
scheme `Y` over `k` and a flat, surjective morphism `q : GL_m ⟶ Y`, locally of finite presentation,
such that two points `x`, `y` of `GL_m` with values in `T` have the same image if and only if
`y = x h` with `h` a point of `B`: so `Y = GL_m / B`, the quotient by the right translations, in the
sense of sheaves for the fppf topology, hence also in the category of schemes (every morphism from
`GL_m` invariant under `B` factors uniquely through `q`). The group `GL_m` acts on `Y` on the left.
The scheme `Y` is a complete variety: it is proper and geometrically integral over `k`. Every global
function on `Y` is constant, equal to a unique element of `k`. -/
@[buffalo "51wmmpHand0-17536"]
theorem thm_17536_flag (k : Type u) [Field k] (m : ℕ) :
    ∃ (Y : Over (Spec (.of k))) (q : GLk k m ⟶ Y) (a : GLk k m ⊗ Y ⟶ Y),
      IsFlatQuotient (fst (GLk k m) (Bk k m)) (cosetMap (borelι k m)) q ∧
      (∀ (T : Over (Spec (.of k))) (x y : T ⟶ GLk k m),
        x ≫ q = y ≫ q ↔ ∃ h : T ⟶ Bk k m, y = x * (h ≫ borelι k m)) ∧
      (∀ (Z : Over (Spec (.of k))) (f : GLk k m ⟶ Z),
        (∀ (T : Over (Spec (.of k))) (x : T ⟶ GLk k m) (h : T ⟶ Bk k m),
          (x * (h ≫ borelι k m)) ≫ f = x ≫ f) → ∃! g : Y ⟶ Z, q ≫ g = f) ∧
      (∀ (T : Over (Spec (.of k))) (g x : T ⟶ GLk k m), lift g (x ≫ q) ≫ a = (g * x) ≫ q) ∧
      IsProper Y.hom ∧ GeometricallyIntegral Y.hom ∧ IsIntegral Y.left ∧
      ∀ s : Γ(Y.left, ⊤), ∃! c : k, ringOf Y.hom c = s := by
  have hB : (borelι k m).left ≫ (GLk k m).hom = (Bk k m).hom := Over.w _
  have : LocallyOfFiniteType (Bk k m).hom := by rw [← hB]; infer_instance
  have : QuasiCompact (Bk k m).hom := by rw [← hB]; infer_instance
  obtain ⟨Y, q, a, h₁, h₂, h₃, hq, h₄, ha, -⟩ := exists_quotient_subgroup (borelι k m)
  have := h₃ inferInstance
  have := hq.flat
  have := hq.surj
  have hq' := fun T x y ↦ (h₄ T x y).2
  have : QuasiCompact q.left := by
    have : QuasiCompact (q.left ≫ Y.hom) := by rw [Over.w]; infer_instance
    exact .of_comp q.left Y.hom
  have : GeometricallyIntegral (q.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have hY : GeometricallyIntegral Y.hom := geometricallyIntegral_of_flat q.left Y.hom
  refine ⟨Y, q, a, hq, h₄, fun Z f hf ↦ hq.exists_desc f ?_, ha, isProper_quotient hq', hY,
    GeometricallyIntegral.isIntegral_of_subsingleton Y.hom, existsUnique_constant hq'⟩
  exact (hf _ (fst _ _) (snd _ _)).symm

end Buffalo.AG.Part01
