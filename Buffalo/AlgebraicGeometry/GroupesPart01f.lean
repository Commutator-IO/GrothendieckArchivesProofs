/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01a
public import Buffalo.AlgebraicGeometry.GroupesPart01e
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (f): actions, invertible elements, stabilizers

Entries of `docs/buffalo-groupes/index.tex` (video `_lTf_L0yvrU`): 135 (transport of structure),
1061 (orthogonal group), 5749 and 5940 (invertible elements of a ring object, `Aut(N)`), 8234
(`μ_n` and finitely generated `M`), 11141, 11270, 13362, 18372 (actions on affine schemes) and
11541 (actions as homomorphisms to automorphisms).

## Main results

* `mapModel`: a left exact functor transports the models of every finite limit theory.
* `unitsObj_representable`: the invertible elements of a monoid object form a group object.
* `aut_corep`: `Aut(N)` is representable for `N` finitely generated projective.
* `orthogonal_corep`: the stabilizer in `GL_n` of a polynomial (e.g. a quadratic form).
* `leftActEquiv`, `rightActEquiv`: actions of `Spec A` on `Spec B` as coactions.
* `actionEquivHom`: actions of `G` on `X` as homomorphisms `G → Aut(X)`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part01

open TensorProduct

universe u v w

/-! ## Transport of structure -/

section Transport

open CategoryTheory Limits

variable (T : Type w) [Category.{w} T] [HasFiniteLimits T] {C : Type u} [Category.{v} C]
  {D : Type u} [Category.{v} D]

/-- _lTf_L0yvrU-135 (0:02:15) [prop] An algebraic structure whose axioms are written with finite
projective limits is a small category `T` with finite limits (its theory); the objects of `C` with
this structure are the left exact functors `T → C`. A functor `C → D` commuting with finite
projective limits carries `T`-structures to `T`-structures, functorially. (That rings, modules,
actions are of this kind is classical and not proved here.) -/
@[buffalo "_lTf_L0yvrU-135"]
def mapModel (F : C ⥤ₗ D) : (T ⥤ₗ C) ⥤ (T ⥤ₗ D) := (LeftExactFunctor.whiskeringRight T C D).obj F

example (F : C ⥤ₗ D) (S : T ⥤ₗ C) : ((mapModel T F).obj S).obj = S.obj ⋙ F.obj := rfl

end Transport

/-! ## Invertible elements of a monoid object -/

section UnitsObj

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasEqualizers C]

/-- The object of pairs `(x, y)` of elements of `R` with `xy = 1` and `yx = 1`. -/
noncomputable def unitsObj (R : C) [MonObj R] : C :=
  equalizer (lift (fst R R * snd R R) (snd R R * fst R R)) (lift (1 : R ⊗ R ⟶ R) (1 : R ⊗ R ⟶ R))

omit [HasEqualizers C] in
/-- The equation defining `unitsObj`, on points. -/
theorem lift_pair_iff (R : C) [MonObj R] {T : C} (x y : T ⟶ R) :
    lift x y ≫ lift (fst R R * snd R R) (snd R R * fst R R) =
      lift x y ≫ lift (1 : R ⊗ R ⟶ R) (1 : R ⊗ R ⟶ R) ↔ x * y = 1 ∧ y * x = 1 := by
  rw [comp_lift, comp_lift, MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_one, lift_fst, lift_snd]
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· ≫ fst R R) h, by simpa using congrArg (· ≫ snd R R) h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- The inclusion of the invertible elements in the pairs `(x, y)`. -/
noncomputable def unitsι (R : C) [MonObj R] : unitsObj R ⟶ R ⊗ R := equalizer.ι _ _

theorem unitsι_pair {R : C} [MonObj R] {T : C} (f : T ⟶ unitsObj R) :
    (f ≫ unitsι R ≫ fst R R) * (f ≫ unitsι R ≫ snd R R) = 1 ∧
      (f ≫ unitsι R ≫ snd R R) * (f ≫ unitsι R ≫ fst R R) = 1 := by
  rw [← lift_pair_iff]
  have h1 : lift (f ≫ unitsι R ≫ fst R R) (f ≫ unitsι R ≫ snd R R) = f ≫ unitsι R := by
    ext <;> simp
  have h2 : unitsι R ≫ lift (fst R R * snd R R) (snd R R * fst R R) =
      unitsι R ≫ lift (1 : R ⊗ R ⟶ R) (1 : R ⊗ R ⟶ R) := equalizer.condition _ _
  rw [h1, Category.assoc, Category.assoc, h2]

/-- _lTf_L0yvrU-5749 (1:35:49) [prop] In a category with finite projective limits, the functor
`T ↦ R(T)ˣ` of invertible elements of a monoid object `R` (in particular of the multiplicative
monoid of a ring object, commutative or not) is represented by the equalizer `unitsObj R` of pairs
`(x, y)`, `xy = yx = 1`. -/
@[buffalo "_lTf_L0yvrU-5749"]
noncomputable def unitsObj_equiv (R : C) [MonObj R] (T : C) : (T ⟶ unitsObj R) ≃ (T ⟶ R)ˣ where
  toFun f := ⟨f ≫ unitsι R ≫ fst R R, f ≫ unitsι R ≫ snd R R, (unitsι_pair f).left,
    (unitsι_pair f).right⟩
  invFun u := equalizer.lift (lift u.val u.inv) ((lift_pair_iff R _ _).mpr ⟨u.val_inv, u.inv_val⟩)
  left_inv f := by
    apply equalizer.hom_ext
    rw [equalizer.lift_ι]
    change lift (f ≫ unitsι R ≫ fst R R) (f ≫ unitsι R ≫ snd R R) = f ≫ unitsι R
    ext <;> simp
  right_inv u := by
    apply Units.ext
    change equalizer.lift (lift u.val u.inv) _ ≫ equalizer.ι _ _ ≫ fst R R = u.val
    rw [equalizer.lift_ι_assoc, lift_fst]

/-- _lTf_L0yvrU-5749 (1:35:49) [prop] The same as a representation of the presheaf of groups
`T ↦ R(T)ˣ`; so `unitsObj R` is a group object. -/
@[buffalo "_lTf_L0yvrU-5749"]
noncomputable def unitsObj_representable (R : C) [MonObj R] :
    ((yonedaMonObj R ⋙ MonCat.units) ⋙ forget GrpCat).RepresentableBy (unitsObj R) where
  homEquiv {T} := unitsObj_equiv R T
  homEquiv_comp {T T'} f g := by
    apply Units.ext
    change (f ≫ g) ≫ unitsι R ≫ fst R R = f ≫ g ≫ unitsι R ≫ fst R R
    exact Category.assoc _ _ _

/-- The group structure of `unitsObj R`. -/
@[instance_reducible]
noncomputable def unitsObj_grp (R : C) [MonObj R] : GrpObj (unitsObj R) :=
  GrpObj.ofRepresentableBy _ _ (unitsObj_representable R)

end UnitsObj

/-! ## `Aut(N)` for `N` finitely generated projective -/

section AutCorep

open CategoryTheory

variable {k : Type u} [CommRing k]

/-- If a functor `S` in monoids on `k`-algebras is an affine scheme `Spec R`, so is the functor of
its invertible elements (pairs `(x, y)` with `xy = 1` and `yx = 1`, closed in `Spec (R ⊗ R)`). -/
theorem units_corep (S : CommAlgCat.{u} k ⥤ MonCat.{u}) (R : CommAlgCat.{u} k)
    (e : (S ⋙ forget MonCat).CorepresentableBy R) :
    ((S ⋙ MonCat.units) ⋙ forget GrpCat).IsCorepresentable := by
  have hS : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (g : R ⟶ A),
      e.homEquiv (g ≫ f) = S.map f (e.homEquiv g) := fun f g ↦ e.homEquiv_comp f g
  let P : CommAlgCat.{u} k := CommAlgCat.of k (R ⊗[k] R)
  let i₁ : R ⟶ P := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let i₂ : R ⟶ P := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let x : S.obj P := e.homEquiv i₁
  let y : S.obj P := e.homEquiv i₂
  let a : R ⟶ P := e.homEquiv.symm (x * y)
  let a' : R ⟶ P := e.homEquiv.symm (y * x)
  let b : R ⟶ P := e.homEquiv.symm (1 : S.obj P)
  let I : Ideal (R ⊗[k] R) :=
    Ideal.span (Set.range (fun r ↦ a.hom r - b.hom r) ∪ Set.range (fun r ↦ a'.hom r - b.hom r))
  let Q : CommAlgCat.{u} k := CommAlgCat.of k ((R ⊗[k] R) ⧸ I)
  let q : P ⟶ Q := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  have hI : ∀ {A : CommAlgCat.{u} k} (f : P ⟶ A), (∀ z ∈ I, f.hom z = 0) ↔
      S.map f x * S.map f y = 1 ∧ S.map f y * S.map f x = 1 := by
    intro A f
    have e1 : ∀ s : S.obj P, S.map f s = 1 ↔ ∀ r : R, f.hom ((e.homEquiv.symm s).hom r) =
        f.hom (b.hom r) := by
      intro s
      have h1 : S.map f s = e.homEquiv (e.homEquiv.symm s ≫ f) := by
        rw [hS, Equiv.apply_symm_apply]
      have h2 : (1 : S.obj A) = e.homEquiv (b ≫ f) := by
        rw [hS, Equiv.apply_symm_apply, map_one]
      rw [h1, h2, e.homEquiv.apply_eq_iff_eq]
      constructor
      · intro h r
        exact congrArg (fun g : R ⟶ A ↦ g.hom r) h
      · intro h
        ext r
        exact h r
    have m1 : S.map f x * S.map f y = S.map f (x * y) := (map_mul (S.map f).hom x y).symm
    have m2 : S.map f y * S.map f x = S.map f (y * x) := (map_mul (S.map f).hom y x).symm
    rw [m1, m2, e1, e1]
    constructor
    · intro h
      refine ⟨fun r ↦ sub_eq_zero.mp ?_, fun r ↦ sub_eq_zero.mp ?_⟩
      · rw [← map_sub]
        exact h _ (Ideal.subset_span (Or.inl ⟨r, rfl⟩))
      · rw [← map_sub]
        exact h _ (Ideal.subset_span (Or.inr ⟨r, rfl⟩))
    · rintro ⟨h1, h2⟩ z hz
      have : I ≤ RingHom.ker f.hom.toRingHom := by
        refine Ideal.span_le.mpr ?_
        rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
        · exact (map_sub f.hom _ _).trans (sub_eq_zero.mpr (h1 r))
        · exact (map_sub f.hom _ _).trans (sub_eq_zero.mpr (h2 r))
      exact this hz
  have hq := (hI q).mp fun z hz ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hz
  let U : (S.obj Q)ˣ := ⟨S.map q x, S.map q y, hq.1, hq.2⟩
  have key : ∀ (A : CommAlgCat.{u} k), Function.Bijective fun f : Q ⟶ A ↦
      Units.map (S.map f).hom U := by
    intro A
    constructor
    · intro f g h
      have h1 := congrArg Units.val h
      have h2 := congrArg Units.inv h
      have h1' : S.map (q ≫ f) x = S.map (q ≫ g) x := by
        rw [S.map_comp, S.map_comp]
        exact h1
      have h2' : S.map (q ≫ f) y = S.map (q ≫ g) y := by
        rw [S.map_comp, S.map_comp]
        exact h2
      rw [← hS, ← hS, e.homEquiv.apply_eq_iff_eq] at h1' h2'
      have h3 : q ≫ f = q ≫ g := by
        apply CommAlgCat.hom_ext
        apply Algebra.TensorProduct.ext'
        intro r s
        have h4 := congrArg (fun g : R ⟶ A ↦ g.hom r) h1'
        have h5 := congrArg (fun g : R ⟶ A ↦ g.hom s) h2'
        have : r ⊗ₜ[k] s = (r ⊗ₜ[k] (1 : R)) * ((1 : R) ⊗ₜ[k] s) := by simp
        rw [this, map_mul, map_mul]
        exact congrArg₂ _ h4 h5
      ext z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact congrArg (fun g : P ⟶ A ↦ g.hom z) h3
    · intro u
      let f₁ : R ⟶ A := e.homEquiv.symm u.val
      let f₂ : R ⟶ A := e.homEquiv.symm u.inv
      let f : P ⟶ A := CommAlgCat.ofHom
        (Algebra.TensorProduct.lift f₁.hom f₂.hom fun _ _ ↦ Commute.all _ _)
      have hx : S.map f x = u.val := by
        rw [← hS]
        have : i₁ ≫ f = f₁ := by
          refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
          change Algebra.TensorProduct.lift f₁.hom f₂.hom (fun _ _ ↦ Commute.all _ _)
            (r ⊗ₜ[k] (1 : R)) = f₁.hom r
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rw [this, Equiv.apply_symm_apply]
      have hy : S.map f y = u.inv := by
        rw [← hS]
        have : i₂ ≫ f = f₂ := by
          refine CommAlgCat.hom_ext (AlgHom.ext fun r ↦ ?_)
          change Algebra.TensorProduct.lift f₁.hom f₂.hom (fun _ _ ↦ Commute.all _ _)
            ((1 : R) ⊗ₜ[k] r) = f₂.hom r
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rw [this, Equiv.apply_symm_apply]
      have hf := (hI f).mpr (by rw [hx, hy]; exact ⟨u.val_inv, u.inv_val⟩)
      refine ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ I f.hom hf), Units.ext ?_⟩
      have hc : q ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ I f.hom hf) = f := by
        exact CommAlgCat.hom_ext (AlgHom.ext fun z ↦ rfl)
      change S.map _ (S.map q x) = _
      rw [← ConcreteCategory.comp_apply, ← S.map_comp, hc, hx]
  exact ⟨Q, ⟨{
    homEquiv {A} := Equiv.ofBijective _ (key A)
    homEquiv_comp {A B} f g := by
      apply Units.ext
      change S.map (g ≫ f) _ = S.map f (S.map g _)
      rw [S.map_comp]
      rfl }⟩⟩

variable (N : Type u) [AddCommGroup N] [Module k N]

/-- Extension of scalars `End(N_A) → End(N_B)` along `f : A → B`. -/
noncomputable def endPush {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (φ : Module.End A (A ⊗[k] N)) : Module.End B (B ⊗[k] N) :=
  LinearMap.liftBaseChange B (f.toLinearMap.rTensor N ∘ₗ φ.restrictScalars k ∘ₗ
    TensorProduct.mk k A N 1)

theorem endPush_rTensor {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (φ : Module.End A (A ⊗[k] N)) (z : A ⊗[k] N) :
    endPush N f φ (f.toLinearMap.rTensor N z) = f.toLinearMap.rTensor N (φ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a n =>
    have h1 : a ⊗ₜ[k] n = a • ((1 : A) ⊗ₜ[k] n) := by simp [TensorProduct.smul_tmul']
    have h2 : ∀ (w : A ⊗[k] N), f.toLinearMap.rTensor N (a • w) =
        f a • f.toLinearMap.rTensor N w := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul c n => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    rw [h1, h2, LinearMap.map_smul, LinearMap.map_smul φ, h2]
    congr 1
    simp [endPush]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem end_ext {B : Type u} [CommRing B] [Algebra k B] {φ ψ : Module.End B (B ⊗[k] N)}
    (h : ∀ n, φ (1 ⊗ₜ n) = ψ (1 ⊗ₜ n)) : φ = ψ := by
  ext n
  exact h n

/-- The functor `End(N)`, `A ↦ End_A(A ⊗ N)`, in monoids. -/
noncomputable def endFunctor : CommAlgCat.{u} k ⥤ MonCat.{u} where
  obj A := MonCat.of (Module.End A (A ⊗[k] N))
  map {A B} f := MonCat.ofHom
    { toFun := endPush N f.hom
      map_one' := end_ext N fun n ↦ by simp [endPush]
      map_mul' φ ψ := end_ext N fun n ↦ by
        have h : (1 : B) ⊗ₜ[k] n = f.hom.toLinearMap.rTensor N ((1 : A) ⊗ₜ[k] n) := by simp
        rw [mul_apply_eq_comp, h, endPush_rTensor, endPush_rTensor, endPush_rTensor]
        rfl }
  map_id A := by
    refine MonCat.hom_ext (MonoidHom.ext fun φ ↦ end_ext N fun n ↦ ?_)
    change endPush N (AlgHom.id k A) φ _ = φ _
    simp [endPush]
  map_comp {A B C} f g := by
    refine MonCat.hom_ext (MonoidHom.ext fun φ ↦ end_ext N fun n ↦ ?_)
    change endPush N (g.hom.comp f.hom) φ _ = endPush N g.hom (endPush N f.hom φ) _
    have h : (1 : C) ⊗ₜ[k] n = g.hom.toLinearMap.rTensor N
      (f.hom.toLinearMap.rTensor N ((1 : A) ⊗ₜ[k] n)) := by simp
    have h' : (1 : C) ⊗ₜ[k] n = (g.hom.comp f.hom).toLinearMap.rTensor N ((1 : A) ⊗ₜ[k] n) := by
      simp
    conv_lhs => rw [h', endPush_rTensor]
    rw [h, endPush_rTensor, endPush_rTensor, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp]
    rfl

theorem homW_eq_V_apply {A : Type u} [CommRing A] [Algebra k A] [Module.Finite k N]
    [Module.Projective k N] (φ : Module.End A (A ⊗[k] N)) (n : N) (ν : Module.Dual k N) :
    homW_eq_V k N N A φ (n ⊗ₜ ν) = TensorProduct.rid k A (ν.lTensor A (φ (1 ⊗ₜ n))) := by
  change W_eq_V_dual k N A (φ (1 ⊗ₜ n)) ν = _
  generalize φ (1 ⊗ₜ n) = z
  induction z using TensorProduct.inductionOn with
  | tmul a m => simp [W_eq_V_dual, Algebra.smul_def, mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- `End(N)` is represented by `S_k(N ⊗ N^∨)`, naturally. -/
noncomputable def endFunctor_corep [Module.Finite k N] [Module.Projective k N] :
    (endFunctor N ⋙ forget MonCat).CorepresentableBy
      (CommAlgCat.of k (SymmetricAlgebra k (N ⊗[k] Module.Dual k N))) where
  homEquiv {A} := ⟨fun f ↦ end_repr k N A f.hom, fun φ ↦ CommAlgCat.ofHom ((end_repr k N A).symm φ),
    fun f ↦ by simp, fun φ ↦ (end_repr k N A).apply_symm_apply φ⟩
  homEquiv_comp {A B} f g := by
    change end_repr k N B (f.hom.comp g.hom) = endPush N f.hom (end_repr k N A g.hom)
    apply (homW_eq_V k N N B).injective
    apply TensorProduct.ext'
    intro n ν
    have h : (1 : B) ⊗ₜ[k] n = f.hom.toLinearMap.rTensor N ((1 : A) ⊗ₜ[k] n) := by simp
    have h2 : ∀ z : A ⊗[k] N, TensorProduct.rid k B (ν.lTensor B (f.hom.toLinearMap.rTensor N z)) =
        f.hom (TensorProduct.rid k A (ν.lTensor A z)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a m => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    have h3 : ∀ (R : Type u) [CommRing R] [Algebra k R]
        (φ : SymmetricAlgebra k (N ⊗[k] Module.Dual k N) →ₐ[k] R),
        homW_eq_V k N N R (end_repr k N R φ) = V_repr k (N ⊗[k] Module.Dual k N) R φ :=
      fun R _ _ φ ↦ (homW_eq_V k N N R).apply_symm_apply (V_repr k (N ⊗[k] Module.Dual k N) R φ)
    conv_rhs => rw [homW_eq_V_apply, h, endPush_rTensor, h2, ← homW_eq_V_apply, h3]
    exact LinearMap.congr_fun (h3 B (f.hom.comp g.hom)) (n ⊗ₜ[k] ν)

/-- _lTf_L0yvrU-5940 (1:39:00) [prop] For `N` finitely generated projective, the functor
`Aut(N) = End(N)^*`, `A ↦ End_A(A ⊗ N)ˣ` is representable (see `aut_eq_units` for the
identification of these units with the automorphisms of `A ⊗ N`). -/
@[buffalo "_lTf_L0yvrU-5940"]
theorem aut_corep [Module.Finite k N] [Module.Projective k N] :
    ((endFunctor (k := k) N ⋙ MonCat.units) ⋙ forget GrpCat).IsCorepresentable :=
  units_corep (endFunctor (k := k) N) _ (endFunctor_corep N)

end AutCorep

/-! ## Stabilizers of polynomials in `GL_n` -/

section Orthogonal

variable {k : Type u} [CommRing k] {n : Type} [Fintype n]

/-- The polynomial `Q ∘ g`, for `Q` in the variables `x_i` and `g` a matrix over a `k`-algebra. -/
noncomputable def polyComp {A : Type u} [CommRing A] [Algebra k A] (Q : MvPolynomial n k)
    (g : Matrix n n A) : MvPolynomial n A :=
  MvPolynomial.aeval (fun i ↦ ∑ j, MvPolynomial.C (g i j) * MvPolynomial.X j) Q

theorem polyComp_map {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (Q : MvPolynomial n k) (g : Matrix n n A) (f : A →ₐ[k] B) :
    MvPolynomial.map f.toRingHom (polyComp Q g) = polyComp Q (g.map f) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [polyComp, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply k A (MvPolynomial n A),
      IsScalarTower.algebraMap_apply k B (MvPolynomial n B), MvPolynomial.map_C]
    exact congrArg _ (f.commutes a)
  | add p q hp hq => simp only [polyComp, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyComp, map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    simp [Matrix.map_apply]

/-- _lTf_L0yvrU-1061 (0:17:41) [ex] The functor
`A ↦ {g ∈ GL_n(A) : Q ∘ g = Q}` is represented by a quotient of the ring of `GL_n`, for every
polynomial `Q` with coefficients in `k`, in particular a quadratic form: the orthogonal group is a
closed subgroup scheme, of finite type, of `GL_n`. (`Q ∘ g = Q` is an equality of polynomials,
that is an equality of functions after every extension of scalars.) -/
@[buffalo "_lTf_L0yvrU-1061"]
theorem orthogonal_corep [DecidableEq n] (Q : MvPolynomial n k) :
    ∃ I : Ideal (Localization.Away (genDet k n)),
      ∀ (A : Type u) [CommRing A] [Algebra k A] (φ : Localization.Away (genDet k n) →ₐ[k] A),
        (∀ x ∈ I, φ x = 0) ↔
          polyComp Q (glHomEquiv k n A φ).val = MvPolynomial.map (algebraMap k A) Q := by
  let O := Localization.Away (genDet k n)
  let g : Matrix n n O := (glHomEquiv k n O (AlgHom.id k O)).val
  let d : MvPolynomial n O := polyComp Q g - MvPolynomial.map (algebraMap k O) Q
  refine ⟨Ideal.span (Set.range d.coeff), fun A _ _ φ ↦ ?_⟩
  have h1 : (glHomEquiv k n A φ).val = g.map φ := by
    ext i j
    rfl
  have h2 : MvPolynomial.map φ.toRingHom d = polyComp Q (glHomEquiv k n A φ).val -
      MvPolynomial.map (algebraMap k A) Q := by
    rw [map_sub, polyComp_map, h1, MvPolynomial.map_map]
    exact congrArg (fun h : k →+* A ↦ polyComp Q (g.map φ) - MvPolynomial.map h Q)
      φ.comp_algebraMap
  rw [← sub_eq_zero, ← h2]
  constructor
  · intro h
    ext m
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero]
    exact h _ (Ideal.subset_span ⟨m, rfl⟩)
  · intro h x hx
    have : Ideal.span (Set.range d.coeff) ≤ RingHom.ker φ.toRingHom := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨m, rfl⟩
      have h3 := congrArg (fun p : MvPolynomial n A ↦ p.coeff m) h
      simp only [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h3
      exact h3
    exact this hx

/-- `Q ∘ (g h) = (Q ∘ g) ∘ h`. -/
theorem polyComp_mul {A : Type u} [CommRing A] [Algebra k A] (Q : MvPolynomial n k)
    (g h : Matrix n n A) : polyComp Q (g * h) =
      MvPolynomial.aeval (fun i ↦ ∑ j, MvPolynomial.C (h i j) * MvPolynomial.X j)
        (polyComp Q g) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [polyComp, MvPolynomial.algHom_C, IsScalarTower.algebraMap_apply k A
      (MvPolynomial n A), AlgHom.commutes]
  | add p q hp hq => simp only [polyComp, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyComp, map_mul, MvPolynomial.aeval_X] at hp ⊢
    rw [hp]
    congr 1
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum, MvPolynomial.algebraMap_eq]
    rw [Finset.sum_comm]
    simp only [mul_assoc]

theorem polyComp_one [DecidableEq n] (A : Type u) [CommRing A] [Algebra k A]
    (Q : MvPolynomial n k) :
    polyComp Q (1 : Matrix n n A) = MvPolynomial.map (algebraMap k A) Q := by
  have : (fun i ↦ ∑ j, MvPolynomial.C ((1 : Matrix n n A) i j) * MvPolynomial.X j) =
      fun i : n ↦ (MvPolynomial.X i : MvPolynomial n A) := by
    ext1 i
    simp [Matrix.one_apply, apply_ite MvPolynomial.C, ite_mul]
  rw [polyComp, this]
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, MvPolynomial.map_C,
      IsScalarTower.algebraMap_apply k A (MvPolynomial n A)]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]

/-- _lTf_L0yvrU-1061 (0:17:41) [ex] The stabilizer of `Q` in `GL_n(A)`. -/
@[buffalo "_lTf_L0yvrU-1061"]
def polyStab [DecidableEq n] (A : Type u) [CommRing A] [Algebra k A] (Q : MvPolynomial n k) :
    Subgroup (Matrix.GeneralLinearGroup n A) where
  carrier := {g | polyComp Q g.val = MvPolynomial.map (algebraMap k A) Q}
  one_mem' := polyComp_one A Q
  mul_mem' {g h} hg hh := by
    change polyComp Q (g.val * h.val) = _
    rw [polyComp_mul, show polyComp Q g.val = _ from hg, MvPolynomial.aeval_map_algebraMap]
    exact hh
  inv_mem' {g} hg := by
    change polyComp Q (g⁻¹).val = _
    have h1 : polyComp Q (g.val * (g⁻¹).val) = polyComp Q (1 : Matrix n n A) := by
      rw [← Units.val_mul, mul_inv_cancel]
      rfl
    rw [polyComp_mul, show polyComp Q g.val = _ from hg, MvPolynomial.aeval_map_algebraMap] at h1
    exact h1.trans (polyComp_one A Q)

end Orthogonal

end Buffalo.Groupes.Part01
