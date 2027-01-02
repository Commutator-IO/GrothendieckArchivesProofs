/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01h
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Types.Filtered
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (x): the automorphisms of the additive group, an ind-scheme

Entry `_lTf_L0yvrU-2510` of `docs/buffalo-groupes/index.tex`.

The functor `Aut(𝔾_a)` (`AutGa`, in `GroupesPart01h`) is the union of the subfunctors of the
automorphisms `P` such that `P` and its inverse are of degree at most `n`. Each of them is
represented by an affine scheme of finite type `Spec (AutGaAlg k n)`: its coordinates are the
coefficients of `P` and of the inverse, and its equations say that the two polynomials are additive
and inverse to each other. The transition morphisms are closed immersions.

## Main results

* `AutGaAlg.pointsEquiv`: the points of `Spec (AutGaAlg k n)`.
* `AutGaAlg.isClosedImmersion_trans`: the transition morphisms are closed immersions.
* `autGa_isColimit`: `Aut(𝔾_a)` is the inductive limit of the functors represented by the
  `AutGaAlg k n`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part01

open Polynomial CategoryTheory AlgebraicGeometry

universe u

theorem poly_ext {R : Type*} [CommRing R] {f g : R[X]} (h : ∀ i, f.coeff i = g.coeff i) :
    f = g := by
  ext i
  exact h i

/-- The default of additivity of a polynomial. -/
noncomputable def addDefect {R : Type*} [CommRing R] (f : R[X]) : R[X][X] :=
  taylor (X : R[X]) (f.map C) - (f.map C + C f)

theorem isAdditivePoly_iff_addDefect {R : Type*} [CommRing R] (f : R[X]) :
    IsAdditivePoly R f ↔ ∀ i j, ((addDefect f).coeff i).coeff j = 0 := by
  rw [IsAdditivePoly, ← sub_eq_zero]
  refine ⟨fun h i j => ?_, fun h => ?_⟩
  · rw [addDefect, h]
    simp
  · exact poly_ext fun i => poly_ext fun j => (h i j).trans (by simp)

theorem addDefect_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X]) :
    addDefect (f.map φ) = (addDefect f).map (mapRingHom φ) := by
  have h2 : (mapRingHom φ).comp C = (C : S →+* S[X]).comp φ := by ext x : 1; simp
  simp only [addDefect, taylor_apply, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_map, map_C, map_X, h2, coe_mapRingHom]

theorem AutGa.ext' {R : Type*} [CommRing R] {P Q : AutGa R} (h : ∀ i, P.hom.coeff i = Q.hom.coeff i)
    (h' : ∀ i, P.inv.coeff i = Q.inv.coeff i) : P = Q :=
  AutGa.ext (poly_ext h) (poly_ext h')

/-- The automorphisms of `𝔾_a` of degree at most `n`, with inverse of degree at most `n`. -/
def AutGa.LE {R : Type*} [CommRing R] (n : ℕ) (P : AutGa R) : Prop :=
  P.hom.natDegree ≤ n ∧ P.inv.natDegree ≤ n

theorem AutGa.LE.map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} {P : AutGa R}
    (h : P.LE n) : (P.map φ).LE n :=
  ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2⟩

namespace AutGaAlg

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The coordinates: the coefficients of the polynomial (`false`) and of its inverse (`true`). -/
abbrev Coord : Type u := MvPolynomial (Bool × Fin (n + 1)) k

/-- The generic polynomials of degree at most `n`. -/
noncomputable def gen (b : Bool) : (Coord k n)[X] :=
  ∑ i : Fin (n + 1), C (MvPolynomial.X (b, i)) * X ^ (i : ℕ)

/-- The equations: the generic polynomials are additive and inverse to each other. -/
def relations : Set (Coord k n) :=
  {r | ∃ b i j, r = ((addDefect (gen k n b)).coeff i).coeff j} ∪
    {r | ∃ b i, r = ((gen k n b).comp (gen k n !b) - X).coeff i}

variable {k n} {R : Type*} [CommRing R]

theorem coeff_gen_map (φ : Coord k n →+* R) (b : Bool) (i : Fin (n + 1)) :
    ((gen k n b).map φ).coeff i = φ (MvPolynomial.X (b, i)) := by
  rw [coeff_map, gen, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_of_eq_false, mul_zero]
    exact eq_false fun h => hj (Fin.ext h.symm)
  · simp

theorem natDegree_gen_le (b : Bool) : (gen k n b).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

/-- The equations hold after `φ` if and only if the image of the generic pair is an
automorphism. -/
theorem relations_iff (φ : Coord k n →+* R) : (∀ r ∈ relations k n, φ r = 0) ↔
    (∀ b, IsAdditivePoly R ((gen k n b).map φ)) ∧
      ∀ b, ((gen k n b).map φ).comp ((gen k n !b).map φ) = X := by
  have h₁ : ∀ b i j, φ (((addDefect (gen k n b)).coeff i).coeff j) =
      ((addDefect ((gen k n b).map φ)).coeff i).coeff j := fun b i j => by
    rw [addDefect_map, coeff_map, coe_mapRingHom, coeff_map]
  have h₂ : ∀ b i, φ (((gen k n b).comp (gen k n !b) - X).coeff i) =
      (((gen k n b).map φ).comp ((gen k n !b).map φ) - X).coeff i := fun b i => by
    rw [← coeff_map, Polynomial.map_sub, Polynomial.map_comp, map_X]
  constructor
  · intro h
    refine ⟨fun b => (isAdditivePoly_iff_addDefect _).2 fun i j => ?_, fun b => ?_⟩
    · rw [← h₁]
      exact h _ (Or.inl ⟨b, i, j, rfl⟩)
    · refine sub_eq_zero.1 (poly_ext fun i => ?_)
      rw [← h₂, coeff_zero]
      exact h _ (Or.inr ⟨b, i, rfl⟩)
  · rintro ⟨h, h'⟩ r (⟨b, i, j, rfl⟩ | ⟨b, i, rfl⟩)
    · rw [h₁]
      exact (isAdditivePoly_iff_addDefect _).1 (h b) i j
    · rw [h₂, h', sub_self, coeff_zero]

end AutGaAlg

/-- The algebra of the affine scheme of the automorphisms of `𝔾_a` of degree at most `n`, with
inverse of degree at most `n`. -/
def AutGaAlg (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  AutGaAlg.Coord k n ⧸ Ideal.span (AutGaAlg.relations k n)

namespace AutGaAlg

variable (k : Type u) [CommRing k] (n : ℕ)

noncomputable instance : CommRing (AutGaAlg k n) := inferInstanceAs (CommRing (_ ⧸ _))
noncomputable instance : Algebra k (AutGaAlg k n) := inferInstanceAs (Algebra k (_ ⧸ _))

/-- The coordinates of the scheme. -/
noncomputable def mk : Coord k n →ₐ[k] AutGaAlg k n := Ideal.Quotient.mkₐ k _

theorem mk_surjective : Function.Surjective (mk k n) := Ideal.Quotient.mk_surjective

instance : Algebra.FiniteType k (AutGaAlg k n) :=
  Algebra.FiniteType.of_surjective (mk k n) (mk_surjective k n)

variable {k n} {R : Type*} [CommRing R] [Algebra k R]

/-- The automorphism defined by a point. -/
noncomputable def toAut (f : AutGaAlg k n →ₐ[k] R) : AutGa R :=
  have h := (relations_iff (f.comp (mk k n)).toRingHom).1 fun r hr => by
    have : mk k n r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hr)
    change f (mk k n r) = 0
    rw [this, map_zero]
  { hom := (gen k n false).map (f.comp (mk k n)).toRingHom
    inv := (gen k n true).map (f.comp (mk k n)).toRingHom
    hom_add := h.1 false
    inv_add := h.1 true
    hom_inv := h.2 false
    inv_hom := h.2 true }

theorem toAut_le (f : AutGaAlg k n →ₐ[k] R) : (toAut f).LE n :=
  ⟨natDegree_map_le.trans (natDegree_gen_le _), natDegree_map_le.trans (natDegree_gen_le _)⟩

theorem toAut_comp {R' : Type*} [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R')
    (f : AutGaAlg k n →ₐ[k] R) : toAut (g.comp f) = (toAut f).map g.toRingHom := by
  refine AutGa.ext' (fun i => ?_) fun i => ?_
  · change ((gen k n false).map _).coeff i = (((gen k n false).map _).map _).coeff i
    rw [Polynomial.map_map]
    rfl
  · change ((gen k n true).map _).coeff i = (((gen k n true).map _).map _).coeff i
    rw [Polynomial.map_map]
    rfl

/-- The coefficients of a pair of polynomials. -/
def coeffs (P : AutGa R) : Bool × Fin (n + 1) → R
  | (false, i) => P.hom.coeff i
  | (true, i) => P.inv.coeff i

omit [Algebra k R] in
theorem gen_map_eq (φ : Coord k n →+* R) (b : Bool) (Q : R[X]) (hQ : Q.natDegree ≤ n)
    (h : ∀ i : Fin (n + 1), φ (MvPolynomial.X (b, i)) = Q.coeff i) : (gen k n b).map φ = Q := by
  ext i
  by_cases hi : i < n + 1
  · exact (coeff_gen_map φ b ⟨i, hi⟩).trans (h ⟨i, hi⟩)
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
    · omega
    · exact (natDegree_map_le.trans (natDegree_gen_le b)).trans_lt (by omega)

/-- The point defined by an automorphism of degree at most `n`. -/
noncomputable def ofAut (P : AutGa R) (hP : P.LE n) : AutGaAlg k n →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (coeffs P)) (by
    have h₁ : (gen k n false).map (MvPolynomial.aeval (coeffs P)).toRingHom = P.hom :=
      gen_map_eq _ _ _ hP.1 fun i => MvPolynomial.aeval_X _ _
    have h₂ : (gen k n true).map (MvPolynomial.aeval (coeffs P)).toRingHom = P.inv :=
      gen_map_eq _ _ _ hP.2 fun i => MvPolynomial.aeval_X _ _
    have h := (relations_iff (MvPolynomial.aeval (R := k) (coeffs (n := n) P)).toRingHom).2 (by
      constructor
      · rintro (_ | _)
        · rw [h₁]; exact P.hom_add
        · rw [h₂]; exact P.inv_add
      · rintro (_ | _)
        · rw [Bool.not_false, h₁, h₂]; exact P.hom_inv
        · rw [Bool.not_true, h₁, h₂]; exact P.inv_hom)
    intro a ha
    have h₃ : Ideal.span (relations k n) ≤
        RingHom.ker (MvPolynomial.aeval (R := k) (coeffs (n := n) P)).toRingHom :=
      Ideal.span_le.2 fun r hr => h r hr
    exact h₃ ha)

theorem ofAut_mk (P : AutGa R) (hP : P.LE n) (x : Bool × Fin (n + 1)) :
    ofAut (k := k) P hP (mk k n (MvPolynomial.X x)) = coeffs P x :=
  MvPolynomial.aeval_X _ _

theorem hom_ext {f g : AutGaAlg k n →ₐ[k] R}
    (h : ∀ x, f (mk k n (MvPolynomial.X x)) = g (mk k n (MvPolynomial.X x))) : f = g := by
  have h₁ : f.comp (mk k n) = g.comp (mk k n) := MvPolynomial.algHom_ext h
  refine AlgHom.ext fun a => ?_
  obtain ⟨a, rfl⟩ := mk_surjective k n a
  exact congrArg (fun φ => φ a) h₁

/-- _lTf_L0yvrU-2510 (0:41:50) [cex] The scheme `Spec (AutGaAlg k n)` represents the functor of the
automorphisms of `𝔾_a` of degree at most `n`, with inverse of degree at most `n`. -/
@[buffalo "_lTf_L0yvrU-2510"]
noncomputable def pointsEquiv : (AutGaAlg k n →ₐ[k] R) ≃ {P : AutGa R // P.LE n} where
  toFun f := ⟨toAut f, toAut_le f⟩
  invFun P := ofAut P.val P.property
  left_inv f := hom_ext fun x => by
    rw [ofAut_mk]
    rcases x with ⟨_ | _, i⟩ <;> exact coeff_gen_map _ _ i
  right_inv P := Subtype.ext (AutGa.ext
    (gen_map_eq _ _ _ P.property.1 fun i => ofAut_mk (k := k) P.val P.property (false, i))
    (gen_map_eq _ _ _ P.property.2 fun i => ofAut_mk (k := k) P.val P.property (true, i)))

variable (k) in
/-- The transition morphism, for `m ≤ n`: the automorphisms of degree at most `m` are of degree at
most `n`. -/
noncomputable def trans {m n : ℕ} (h : m ≤ n) : AutGaAlg k n →ₐ[k] AutGaAlg k m :=
  ofAut (toAut (AlgHom.id k _)) ⟨(toAut_le _).1.trans h, (toAut_le _).2.trans h⟩

theorem toAut_comp_trans {m n : ℕ} (h : m ≤ n) (f : AutGaAlg k m →ₐ[k] R) :
    toAut (f.comp (trans k h)) = toAut f := by
  have h₁ : toAut (trans k h) = toAut (AlgHom.id k _) :=
    congrArg Subtype.val ((pointsEquiv (k := k) (n := n)).apply_symm_apply
      ⟨toAut (AlgHom.id k (AutGaAlg k m)), (toAut_le _).1.trans h, (toAut_le _).2.trans h⟩)
  rw [toAut_comp, h₁, ← toAut_comp]
  rfl

theorem trans_surjective {m n : ℕ} (h : m ≤ n) : Function.Surjective (trans k h) := by
  rw [← AlgHom.range_eq_top, eq_top_iff]
  have h₁ : (⊤ : Subalgebra k (AutGaAlg k m)) = (mk k m).range :=
    ((AlgHom.range_eq_top _).2 (mk_surjective k m)).symm
  rw [h₁, ← Algebra.map_top, ← MvPolynomial.adjoin_range_X, AlgHom.map_adjoin,
    Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨⟨b, i⟩, rfl⟩, rfl⟩
  refine ⟨mk k n (MvPolynomial.X (b, ⟨i, by omega⟩)), ?_⟩
  refine (ofAut_mk _ _ _).trans ?_
  cases b <;> exact coeff_gen_map _ _ i

/-- The transition morphisms are closed immersions. -/
theorem isClosedImmersion_trans {m n : ℕ} (h : m ≤ n) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (trans k h).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (trans_surjective h)

theorem trans_refl (n : ℕ) : trans k (le_refl n) = AlgHom.id k _ :=
  pointsEquiv.injective (Subtype.ext ((toAut_comp_trans (le_refl n) (AlgHom.id k _))))

theorem trans_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    (trans k h).comp (trans k h') = trans k (h.trans h') := by
  refine pointsEquiv.injective (Subtype.ext ?_)
  change toAut ((trans k h).comp (trans k h')) = toAut (trans k (h.trans h'))
  rw [toAut_comp_trans]
  exact (toAut_comp_trans h (AlgHom.id k _)).trans
    (toAut_comp_trans (h.trans h') (AlgHom.id k _)).symm

end AutGaAlg

section Colimit

open Opposite Limits

variable (k : Type u) [CommRing k]

/-- The functor `Aut(𝔾_a)` on the `k`-algebras. -/
noncomputable def autGaFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := AutGa R
  map f := ↾fun P => P.map f.hom.toRingHom
  map_id R := by
    refine ConcreteCategory.hom_ext _ _ fun P => ?_
    exact AutGa.ext Polynomial.map_id Polynomial.map_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun P => ?_
    exact AutGa.ext (Polynomial.map_map _ _ _).symm (Polynomial.map_map _ _ _).symm

/-- The inductive system of the functors represented by the schemes `Spec (AutGaAlg k n)`. -/
noncomputable def autGaSystem : ℕ ⥤ CommAlgCat.{u} k ⥤ Type u where
  obj n := coyoneda.obj (op (CommAlgCat.of k (AutGaAlg k n)))
  map h := coyoneda.map (CommAlgCat.ofHom (AutGaAlg.trans k (leOfHom h))).op
  map_id n := by
    rw [show AutGaAlg.trans k (leOfHom (𝟙 n)) = AlgHom.id k _ from AutGaAlg.trans_refl n]
    exact coyoneda.map_id _
  map_comp h h' := by
    rw [← coyoneda.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
    congr 3
    exact (AutGaAlg.trans_trans (leOfHom h) (leOfHom h')).symm

/-- The morphisms from the inductive system to `Aut(𝔾_a)`. -/
noncomputable def autGaCocone : Cocone (autGaSystem k) where
  pt := autGaFunctor k
  ι :=
    { app := fun n =>
        { app := fun R => ↾fun f => AutGaAlg.toAut f.hom
          naturality := fun R R' g => by
            refine ConcreteCategory.hom_ext _ _ fun f => ?_
            exact AutGaAlg.toAut_comp g.hom f.hom }
      naturality := fun m n h => by
        ext R : 2
        refine ConcreteCategory.hom_ext _ _ fun f => ?_
        exact AutGaAlg.toAut_comp_trans (leOfHom h) f.hom }

/-- _lTf_L0yvrU-2510 (0:41:50) [cex] **`Aut(𝔾_a)` is an ind-scheme**: the functor on the
`k`-algebras is the filtered inductive limit of the functors represented by the affine schemes `Spec
(AutGaAlg k n)`, whose transition morphisms are closed immersions
(`AutGaAlg.isClosedImmersion_trans`). -/
@[buffalo "_lTf_L0yvrU-2510"]
theorem autGa_isColimit : Nonempty (IsColimit (autGaCocone k)) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun R => ?_⟩
  refine Types.FilteredColimit.isColimitOf _ _ (fun P => ?_) (fun m n f g h => ?_)
  · let P' : AutGa R := P
    let n := max P'.hom.natDegree P'.inv.natDegree
    have hP : P'.LE n := ⟨le_max_left _ _, le_max_right _ _⟩
    exact ⟨n, CommAlgCat.ofHom (AutGaAlg.ofAut P' hP),
      (congrArg Subtype.val (AutGaAlg.pointsEquiv.apply_symm_apply ⟨P', hP⟩)).symm⟩
  · refine ⟨max m n, homOfLE (le_max_left m n), homOfLE (le_max_right m n), ?_⟩
    let f' : AutGaAlg k m →ₐ[k] R := CommAlgCat.Hom.hom f
    let g' : AutGaAlg k n →ₐ[k] R := CommAlgCat.Hom.hom g
    have h' : AutGaAlg.toAut f' = AutGaAlg.toAut g' := h
    have h₁ : f'.comp (AutGaAlg.trans k (le_max_left m n)) =
        g'.comp (AutGaAlg.trans k (le_max_right m n)) :=
      AutGaAlg.pointsEquiv.injective (Subtype.ext (by
        change AutGaAlg.toAut _ = AutGaAlg.toAut _
        rw [AutGaAlg.toAut_comp_trans, AutGaAlg.toAut_comp_trans, h']))
    exact congrArg CommAlgCat.ofHom h₁

end Colimit

end Buffalo.Groupes.Part01
