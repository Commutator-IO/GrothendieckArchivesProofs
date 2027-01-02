/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart01c
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 01 (d): sums of algebras, base change, affine groups

Complements to the entries of part 01 that were only partly formalised:

* the sum of a finite family of `k`-algebras is its tensor product, and the sum of an arbitrary
  family is the filtered colimit of the tensor products of its finite subfamilies;
* over an arbitrary base ring `k`: `𝒞/V_A` is the opposite of the category of `A`-algebras, and
  the fibre product `V_B ×_{V_A} V_C` is represented by `B ⊗_A C`;
* affine groups, as functors from `k`-algebras to groups whose underlying functor is
  corepresentable: kernels and stabilizers are closed affine subgroups, as are intersections;
* the intersection of an arbitrary family of subobjects is representable.

## Main definitions

* `IsAffineGroup`: a functor to groups whose underlying functor is an affine space;
* `IsClosedSub`: a subfunctor of `V_A` cut out by an ideal of `A`;
* `kerGroup`, `stabGroup`: the kernel of a homomorphism and the stabilizer of a `k`-point.

## References

* the Buffalo lectures on algebraic geometry (1973), video `51wmmpHand0`, 3:01:07–4:30:07
  (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

namespace Buffalo.AG.Part01

noncomputable section

/-! ### Sums of families of algebras -/

section Sums

variable (k : Type u) [CommRing k]

/-- 51wmmpHand0-10867 (3:01:07) [prop] For a finite family, the homomorphisms out of the tensor
product `⨂_i A_i` are the families of homomorphisms out of the `A_i`, by restriction along the
injections `a ↦ 1 ⊗ ⋯ ⊗ a ⊗ ⋯ ⊗ 1` (mathlib: `PiTensorProduct.singleAlgHom`): the tensor product
is the sum of the `A_i`. -/
@[buffalo "51wmmpHand0-10867"]
def prop_10867_family {ι : Type*} [Finite ι] [DecidableEq ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] (C : Type*) [CommRing C] [Algebra k C] :
    ((⨂[k] i, A i) →ₐ[k] C) ≃ ∀ i, A i →ₐ[k] C :=
  Equiv.ofBijective (fun φ i => φ.comp (PiTensorProduct.singleAlgHom i))
    ⟨fun _ _ h => PiTensorProduct.algHom_ext fun i => congrFun h i, fun f => by
      have := Fintype.ofFinite ι
      refine ⟨PiTensorProduct.liftAlgHom
        ((MultilinearMap.mkPiAlgebra k ι C).compLinearMap fun i => (f i).toLinearMap)
        (by simp) (fun x y => by simp [Finset.prod_mul_distrib]), ?_⟩
      funext i
      ext a
      change PiTensorProduct.lift _ (PiTensorProduct.tprod k (Pi.mulSingle i a)) = _
      rw [PiTensorProduct.lift.tprod]
      have h : ∀ j, f j (Pi.mulSingle i a j) = Pi.mulSingle (M := fun _ => C) i (f i a) j := by
        intro j
        obtain rfl | hj := eq_or_ne j i
        · simp
        · simp [hj]
      simp [h]⟩

variable {k} in
theorem prop_10867_family_symm_comp {ι : Type*} [Finite ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] {C : Type*} [CommRing C] [Algebra k C]
    (f : ∀ i, A i →ₐ[k] C) (i : ι) :
    ((prop_10867_family k A C).symm f).comp (PiTensorProduct.singleAlgHom i) = f i :=
  congrFun ((prop_10867_family k A C).apply_symm_apply f) i

variable {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]

open Classical in
/-- The homomorphism `⨂_{i ∈ S} A_i → ⨂_{i ∈ T} A_i` for finite sets `S ⊆ T`: insert `1` at the
places of `T` outside `S`. -/
def finTensorMap {S T : Finset ι} (h : S ≤ T) :
    (⨂[k] i : S, A i) →ₐ[k] ⨂[k] i : T, A i :=
  (prop_10867_family k (fun i : S => A i) _).symm fun i =>
    PiTensorProduct.singleAlgHom (A := fun i : T => A i) ⟨i, h i.property⟩

open Classical in
theorem finTensorMap_comp_single {S T : Finset ι} (h : S ≤ T) (i : S) :
    (finTensorMap k A h).comp (PiTensorProduct.singleAlgHom (A := fun i : S => A i) i) =
      PiTensorProduct.singleAlgHom (A := fun i : T => A i) ⟨i, h i.property⟩ :=
  prop_10867_family_symm_comp _ i

/-- The functor `I' ↦ ⨂_{i ∈ I'} A_i` on the finite subsets of the index set. -/
def finTensor : Finset ι ⥤ CommAlgCat.{u} k where
  obj S := CommAlgCat.of k (⨂[k] i : S, A i)
  map f := hm k (finTensorMap k A (leOfHom f))
  map_id S := by
    classical
    exact CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i =>
      finTensorMap_comp_single k A le_rfl i)
  map_comp {S T U} f g := by
    classical
    refine CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i => ?_)
    refine (finTensorMap_comp_single k A ((leOfHom f).trans (leOfHom g)) i).trans ?_
    refine Eq.trans ?_ (AlgHom.comp_assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (AlgHom.comp (finTensorMap k A (leOfHom g)))
      (finTensorMap_comp_single k A (leOfHom f) i).symm)
    exact (finTensorMap_comp_single k A (leOfHom g) ⟨i, leOfHom f i.property⟩).symm

open Classical in
/-- The injection `A_i → ⨂_{j ∈ I'} A_j` for `i ∈ I'`. -/
def finTensorInj {S : Finset ι} (i : ι) (hi : i ∈ S) :
    CommAlgCat.of k (A i) ⟶ (finTensor k A).obj S :=
  hm k (PiTensorProduct.singleAlgHom (A := fun i : S => A i) ⟨i, hi⟩)

variable {k A} in
theorem finTensorInj_map {S T : Finset ι} (i : ι) (hi : i ∈ S) (f : S ⟶ T) :
    finTensorInj k A i hi ≫ (finTensor k A).map f = finTensorInj k A i (leOfHom f hi) :=
  CommAlgCat.hom_ext (finTensorMap_comp_single k A _ ⟨i, hi⟩)

variable {k A} in
theorem finTensor_hom_ext {S : Finset ι} {C : CommAlgCat.{u} k}
    {f g : (finTensor k A).obj S ⟶ C}
    (h : ∀ i hi, finTensorInj k A i hi ≫ f = finTensorInj k A i hi ≫ g) : f = g := by
  classical
  refine CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i => ?_)
  exact congrArg CommAlgCat.Hom.hom (h i i.property)

open Classical in
/-- The cocone of the finite tensor products over a sum of the `A_i`. -/
def tensorCocone (c : Limits.Cofan fun i => CommAlgCat.of k (A i)) :
    Limits.Cocone (finTensor k A) where
  pt := c.pt
  ι :=
    { app S := hm k ((prop_10867_family k (fun i : S => A i) _).symm fun i => (c.inj i).hom)
      naturality {S T} f := finTensor_hom_ext fun i hi => by
        rw [← Category.assoc, finTensorInj_map]
        exact (CommAlgCat.hom_ext (prop_10867_family_symm_comp _ (⟨i, _⟩ : T))).trans
          (CommAlgCat.hom_ext (prop_10867_family_symm_comp _ (⟨i, hi⟩ : S))).symm }

variable {k A} in
theorem finTensorInj_tensorCocone (c : Limits.Cofan fun i => CommAlgCat.of k (A i))
    {S : Finset ι} (i : ι) (hi : i ∈ S) :
    finTensorInj k A i hi ≫ (tensorCocone k A c).ι.app S = c.inj i := by
  classical
  exact CommAlgCat.hom_ext (prop_10867_family_symm_comp _ (⟨i, hi⟩ : S))

/-- 51wmmpHand0-11119 (3:05:19) [prop] The sum of an arbitrary family `(A_i)` of `k`-algebras is
the filtered inductive limit of the tensor products `⨂_{i ∈ I'} A_i`, `I'` ranging over the finite
subsets of the index set.

thSz9ZHDK9o-36210 (10:03:30) [rem] The same statement: the sum of a family of commutative algebras
is a possibly infinite tensor product, the filtered inductive limit of the finite ones. -/
@[buffalo "51wmmpHand0-11119", buffalo "thSz9ZHDK9o-36210"]
def prop_11119 {c : Limits.Cofan fun i => CommAlgCat.of k (A i)} (hc : Limits.IsColimit c) :
    Limits.IsColimit (tensorCocone k A c) where
  desc s := Limits.Cofan.IsColimit.desc hc fun i =>
    finTensorInj k A i (Finset.mem_singleton_self i) ≫ s.ι.app {i}
  fac s S := finTensor_hom_ext fun i hi => by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (finTensorInj_tensorCocone c i hi)).trans ?_
    refine (Limits.Cofan.IsColimit.fac hc _ i).trans ?_
    rw [← s.w (homOfLE (Finset.singleton_subset_iff.2 hi))]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ _) (finTensorInj_map i _ _)
  uniq s m hm := Limits.Cofan.IsColimit.hom_ext hc _ _ fun i => by
    refine Eq.trans ?_ (Limits.Cofan.IsColimit.fac hc _ i).symm
    rw [← hm]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ m) (finTensorInj_tensorCocone c i _).symm

/-- The product functor `Z ↦ ∏_i X_i(Z)` of a family of functors. -/
def piFunctor (X : ι → CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u where
  obj Z := ∀ i, (X i).obj Z
  map f := ↾fun x i => (X i).map f (x i)

/-- 51wmmpHand0-11506 (3:11:46) [prop] The functor `Z ↦ ∏_i X_i(Z)` is the product of the `X_i`. -/
@[buffalo "51wmmpHand0-11506"]
def prop_11506_isLimit (X : ι → CommAlgCat.{u} k ⥤ Type u) :
    Limits.IsLimit (Limits.Fan.mk (piFunctor k X) fun i =>
      ({ app Z := ↾fun x => x i } : piFunctor k X ⟶ X i)) :=
  Limits.Fan.IsLimit.mk _
    (fun s => { app Z := ↾fun x i => (s.proj i).app Z x
                naturality Z Z' f := by
                  ext x
                  funext i
                  exact ConcreteCategory.congr_hom ((s.proj i).naturality f) x })
    (fun _ _ => rfl)
    (fun s m hm => by
      ext Z x
      funext i
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) Z) x)

/-- 51wmmpHand0-11506 (3:11:46) [prop] If `X_i = V_{A_i}`, the product `∏_i X_i` is represented by
the sum of the `A_i`, that is (`prop_11119`) by the possibly infinite tensor product
`⨂_i A_i`, the filtered inductive limit of the finite ones. -/
@[buffalo "51wmmpHand0-11506"]
def prop_11506 {c : Limits.Cofan fun i => CommAlgCat.of k (A i)} (hc : Limits.IsColimit c) :
    (piFunctor k fun i => V k (A i)).CorepresentableBy c.pt where
  homEquiv {Z} :=
    { toFun f i := (c.inj i ≫ f).hom
      invFun x := Limits.Cofan.IsColimit.desc hc fun i => hm k (x i)
      left_inv f := Limits.Cofan.IsColimit.hom_ext hc _ _ fun i => by
        rw [Limits.Cofan.IsColimit.fac]
        rfl
      right_inv x := funext fun i =>
        congrArg CommAlgCat.Hom.hom (Limits.Cofan.IsColimit.fac hc _ i) }
  homEquiv_comp _ _ := rfl

end Sums

/-! ### Base change over an arbitrary ring `k` -/

section BaseChange

variable (k : Type u) [CommRing k]

/-- 51wmmpHand0-12039 (3:20:39) [prop] For `S = V_A`, `𝒞/S` is equivalent to the opposite of the
category of `A`-algebras, that is, to the category of affine spaces over `A`; here over an
arbitrary base ring `k`. -/
@[buffalo "51wmmpHand0-12039"]
def prop_12039_algebra (A : CommAlgCat.{u} k) : Over (Opposite.op A) ≌ (CommAlgCat.{u} A)ᵒᵖ :=
  (Over.postEquiv (Opposite.op A)
    ((commAlgCatEquivUnder (CommRingCat.of k)).op.trans
      (Over.opEquivOpUnder (CommRingCat.of k)).symm)).trans
    ((Over.iteratedSliceEquiv _).trans (prop_12039 (CommRingCat.of A)))

/-- The functor `X ×_S Y` of `𝒞`, for `X = V_B`, `Y = V_C`, `S = V_A`. -/
def VFib (A B C : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] (u : A →ₐ[k] B) (v : A →ₐ[k] C) : CommAlgCat.{u} k ⥤ Type u where
  obj Z := {p : (B →ₐ[k] Z) × (C →ₐ[k] Z) // p.1.comp u = p.2.comp v}
  map f := ↾fun p => ⟨(f.hom.comp p.val.1, f.hom.comp p.val.2), by
    simp only [AlgHom.comp_assoc, p.property]⟩

/-- 51wmmpHand0-12165 (3:22:45) [prop] If `S`, `X`, `Y` are represented by the `k`-algebras `A`,
`B`, `C`, the fibre product `X ×_S Y` is represented by `B ⊗_A C`.

51wmmpHand0-19491 (5:24:51) [prop] The fibre products of affine spaces correspond to the tensor
products `B ⊗_A C` (products over the base: `prop_10867`; projective limits: `prop_11436`). -/
@[buffalo "51wmmpHand0-12165", buffalo "51wmmpHand0-19491"]
def prop_12165_algebra (A B C : Type u) [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [CommRing C] [Algebra k C] [Algebra A B] [Algebra A C] [IsScalarTower k A B]
    [IsScalarTower k A C] :
    (VFib k A B C (IsScalarTower.toAlgHom k A B) (IsScalarTower.toAlgHom k A C)).CorepresentableBy
      (CommAlgCat.of k (B ⊗[A] C)) where
  homEquiv {Z} :=
    { toFun f := ⟨(f.hom.comp (Algebra.TensorProduct.includeLeft (S := k)),
          f.hom.comp ((Algebra.TensorProduct.includeRight (R := A)).restrictScalars k)), by
        ext a
        change f.hom (algebraMap A B a ⊗ₜ[A] (1 : C)) = f.hom ((1 : B) ⊗ₜ[A] algebraMap A C a)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]⟩
      invFun p :=
        letI : Algebra A Z := (p.val.1.comp (IsScalarTower.toAlgHom k A B)).toRingHom.toAlgebra
        haveI : IsScalarTower k A Z := IsScalarTower.of_algHom
          (p.val.1.comp (IsScalarTower.toAlgHom k A B))
        hm k ((Algebra.TensorProduct.productMap (R := A)
          { p.val.1.toRingHom with commutes' := fun _ => rfl }
          { p.val.2.toRingHom with commutes' := fun a => (DFunLike.congr_fun p.property a).symm
            }).restrictScalars k)
      left_inv f := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        induction x using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul b c =>
          change f.hom (b ⊗ₜ[A] 1) * f.hom (1 ⊗ₜ[A] c) = f.hom (b ⊗ₜ[A] c)
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      right_inv p := by
        refine Subtype.ext (Prod.ext (AlgHom.ext fun b => ?_) (AlgHom.ext fun c => ?_))
        · change p.val.1 b * p.val.2 1 = p.val.1 b
          rw [map_one, mul_one]
        · change p.val.1 1 * p.val.2 c = p.val.2 c
          rw [map_one, one_mul] }
  homEquiv_comp _ _ := rfl

end BaseChange

/-! ### Closed subspaces, affine groups, kernels and stabilizers -/

section Groups

variable {k : Type u} [CommRing k]

/-- A subfunctor of a corepresentable functor `X ≅ V_A` is closed if it is cut out by an ideal
`J` of `A`: a point `A → Z` belongs to it iff it kills `J`. -/
def IsClosedSub {X : CommAlgCat.{u} k ⥤ Type u} {A : CommAlgCat.{u} k}
    (hX : X.CorepresentableBy A) (S : Subfunctor X) : Prop :=
  ∃ J : Ideal A, ∀ (Z : CommAlgCat.{u} k) (x : X.obj Z),
    x ∈ S.obj Z ↔ J ≤ RingHom.ker (hX.homEquiv.symm x).hom.toRingHom

/-- A closed subspace of `V_A`, of ideal `J`, is represented by `A/J`. -/
theorem IsClosedSub.exists_corepresentableBy {X : CommAlgCat.{u} k ⥤ Type u}
    {A : CommAlgCat.{u} k} {hX : X.CorepresentableBy A} {S : Subfunctor X}
    (h : IsClosedSub hX S) :
    ∃ J : Ideal A, Nonempty (S.toFunctor.CorepresentableBy (CommAlgCat.of k (A ⧸ J))) := by
  obtain ⟨J, hJ⟩ := h
  refine ⟨J, ⟨⟨fun {Z} =>
    { toFun := fun w => ⟨hX.homEquiv (hm k (Ideal.Quotient.mkₐ k J) ≫ w), (hJ _ _).2 ?_⟩
      invFun := fun x => hm k (Ideal.Quotient.liftₐ J (hX.homEquiv.symm x.val).hom
        fun a ha => (hJ _ _).1 x.property ha)
      left_inv := fun w => ?_
      right_inv := fun x => ?_ }, fun {Z Z'} g f => ?_⟩⟩⟩
  · rw [Equiv.symm_apply_apply]
    intro a ha
    change w.hom (Ideal.Quotient.mk J a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  · refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a => ?_))
    change (hX.homEquiv.symm (hX.homEquiv (hm k (Ideal.Quotient.mkₐ k J) ≫ w))).hom a = _
    rw [Equiv.symm_apply_apply]
    rfl
  · refine Subtype.ext ((Equiv.eq_symm_apply _).1 ?_)
    exact CommAlgCat.hom_ext (AlgHom.ext fun a => rfl)
  · exact Subtype.ext ((congrArg hX.homEquiv (Category.assoc _ f g).symm).trans
      (hX.homEquiv_comp g _))

/-- A closed subspace of an affine space is an affine space. -/
theorem IsClosedSub.isCorepresentable {X : CommAlgCat.{u} k ⥤ Type u} {A : CommAlgCat.{u} k}
    {hX : X.CorepresentableBy A} {S : Subfunctor X} (h : IsClosedSub hX S) :
    S.toFunctor.IsCorepresentable := by
  obtain ⟨J, hJ⟩ := h.exists_corepresentableBy
  exact ⟨_, hJ⟩

/-- An arbitrary intersection of closed subspaces is closed. -/
theorem IsClosedSub.iInf {X : CommAlgCat.{u} k ⥤ Type u} {A : CommAlgCat.{u} k}
    {hX : X.CorepresentableBy A} {ι : Type*} {S : ι → Subfunctor X}
    (h : ∀ i, IsClosedSub hX (S i)) : IsClosedSub hX (⨅ i, S i) := by
  choose J hJ using h
  refine ⟨⨆ i, J i, fun Z x => ?_⟩
  rw [Subfunctor.iInf_obj, Set.mem_iInter, iSup_le_iff]
  exact forall_congr' fun i => hJ i Z x

/-- The locus where two morphisms of affine spaces agree is closed. -/
theorem isClosedSub_eqKer {X Y : CommAlgCat.{u} k ⥤ Type u} {A B : CommAlgCat.{u} k}
    (hX : X.CorepresentableBy A) (hY : Y.CorepresentableBy B) (u v : X ⟶ Y) :
    IsClosedSub hX (eqKer k u v) := by
  have key : ∀ (w : X ⟶ Y) (Z : CommAlgCat.{u} k) (x : X.obj Z), hY.homEquiv.symm (w.app Z x) =
      hY.homEquiv.symm (w.app A (hX.homEquiv (𝟙 A))) ≫ hX.homEquiv.symm x := by
    intro w Z x
    rw [hY.homEquiv_symm_comp]
    congr 1
    have h1 := ConcreteCategory.congr_hom (w.naturality (hX.homEquiv.symm x)) (hX.homEquiv (𝟙 A))
    refine Eq.trans ?_ h1
    change _ = w.app Z (X.map _ _)
    rw [← hX.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  refine ⟨Ideal.span (Set.range fun b : B =>
    (hY.homEquiv.symm (u.app A (hX.homEquiv (𝟙 A)))).hom b -
      (hY.homEquiv.symm (v.app A (hX.homEquiv (𝟙 A)))).hom b), fun Z x => ?_⟩
  change u.app Z x = v.app Z x ↔ _
  rw [← hY.homEquiv.symm.apply_eq_iff_eq, key u, key v, Ideal.span_le]
  constructor
  · rintro h _ ⟨b, rfl⟩
    have := ConcreteCategory.congr_hom h b
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact this
  · intro h
    refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    have := h ⟨b, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this

/-- An affine group over `k`: a functor from `k`-algebras to groups whose underlying functor to
sets is corepresentable (an affine space). -/
def IsAffineGroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  (G ⋙ forget GrpCat).IsCorepresentable

/-- A subgroup functor of a functor to groups. -/
structure SubgroupFunctor (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  /-- The subgroup of `G(Z)`. -/
  obj : ∀ Z, Subgroup (G.obj Z)
  /-- It is stable under functoriality. -/
  map_mem : ∀ {Z Z' : CommAlgCat.{u} k} (f : Z ⟶ Z') {g : G.obj Z}, g ∈ obj Z →
    (G.map f).hom g ∈ obj Z'

namespace SubgroupFunctor

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- A subgroup functor, as a functor to groups. -/
def toGrp (K : SubgroupFunctor G) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj Z := GrpCat.of (K.obj Z)
  map f := GrpCat.ofHom (((G.map f).hom.comp (K.obj _).subtype).codRestrict (K.obj _)
    fun g => K.map_mem f g.property)
  map_id Z := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (ConcreteCategory.congr_hom (G.map_id Z) g.val))
  map_comp f f' := GrpCat.hom_ext (MonoidHom.ext fun g => Subtype.ext
    (ConcreteCategory.congr_hom (G.map_comp f f') g.val))

/-- The inclusion of a subgroup functor. -/
def incl (K : SubgroupFunctor G) : K.toGrp ⟶ G where
  app Z := GrpCat.ofHom (K.obj Z).subtype

/-- The underlying subfunctor. -/
def toSubfunctor (K : SubgroupFunctor G) : Subfunctor (G ⋙ forget GrpCat) where
  obj Z := {g | g ∈ K.obj Z}
  map f _ hg := K.map_mem f hg

/-- The intersection of a family of subgroup functors. -/
def iInf {ι : Type*} (K : ι → SubgroupFunctor G) : SubgroupFunctor G where
  obj Z := ⨅ i, (K i).obj Z
  map_mem f _ hg := Subgroup.mem_iInf.2 fun i => (K i).map_mem f (Subgroup.mem_iInf.1 hg i)

/-- A closed subgroup functor of an affine group is an affine group. -/
theorem isAffineGroup {K : SubgroupFunctor G} {A : CommAlgCat.{u} k}
    {hG : (G ⋙ forget GrpCat).CorepresentableBy A} (h : IsClosedSub hG K.toSubfunctor) :
    IsAffineGroup K.toGrp := by
  obtain ⟨B, ⟨e⟩⟩ := h.isCorepresentable
  exact ⟨B, ⟨⟨e.homEquiv, e.homEquiv_comp⟩⟩⟩

theorem isClosedSub_iInf {ι : Type*} {K : ι → SubgroupFunctor G} {A : CommAlgCat.{u} k}
    {hG : (G ⋙ forget GrpCat).CorepresentableBy A}
    (h : ∀ i, IsClosedSub hG (K i).toSubfunctor) :
    IsClosedSub hG (SubgroupFunctor.iInf K).toSubfunctor := by
  convert IsClosedSub.iInf h
  ext Z g
  rw [Subfunctor.iInf_obj, Set.mem_iInter]
  exact Subgroup.mem_iInf

end SubgroupFunctor

/-- The kernel of a homomorphism `φ : G → H` of functors to groups:
`K(Z) = ker (G(Z) → H(Z))`. -/
def kerGroup {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ H) : SubgroupFunctor G where
  obj Z := (φ.app Z).hom.ker
  map_mem {Z Z'} f g hg := by
    rw [MonoidHom.mem_ker] at hg ⊢
    refine (ConcreteCategory.congr_hom (φ.naturality f) g).trans ?_
    exact (congrArg (H.map f).hom hg).trans (map_one _)

/-- The unit section, as the constant morphism `g ↦ 1` from `G` to `H`. -/
def oneHom (G H : CommAlgCat.{u} k ⥤ GrpCat.{u}) : G ⋙ forget GrpCat ⟶ H ⋙ forget GrpCat where
  app Z := ↾fun _ => (1 : H.obj Z)
  naturality Z Z' f := by
    ext g
    exact (map_one (H.map f).hom).symm

theorem kerGroup_isClosedSub {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ H)
    {A : CommAlgCat.{u} k} (hG : (G ⋙ forget GrpCat).CorepresentableBy A) (hH : IsAffineGroup H) :
    IsClosedSub hG (kerGroup φ).toSubfunctor := by
  obtain ⟨B, ⟨hB⟩⟩ := hH
  exact isClosedSub_eqKer hG hB (Functor.whiskerRight φ (forget GrpCat)) (oneHom G H)

/-- 51wmmpHand0-15347 (4:15:47) [prop] The kernel `K(Z) = ker (G(Z) → H(Z))` of a homomorphism of
affine groups is an affine group, and `K` is the fibre product of `G` and of the final object over
`H`, along the unit section (stated in each `Z`). -/
@[buffalo "51wmmpHand0-15347"]
theorem prop_15347 {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} (φ : G ⟶ H) (hG : IsAffineGroup G)
    (hH : IsAffineGroup H) :
    IsAffineGroup (kerGroup φ).toGrp ∧ ∀ Z, IsPullback
      ((forget GrpCat).map ((kerGroup φ).incl.app Z)) (↾fun _ => PUnit.unit)
      ((forget GrpCat).map (φ.app Z)) (↾fun _ : PUnit.{u + 1} => (1 : H.obj Z)) := by
  obtain ⟨A, ⟨hA⟩⟩ := id hG
  refine ⟨SubgroupFunctor.isAffineGroup (kerGroup_isClosedSub φ hA hH), fun Z => ?_⟩
  rw [Limits.Types.isPullback_iff]
  exact ⟨by ext g; exact g.property, fun x y h => Subtype.ext h.1, fun g _ h => ⟨⟨g, h⟩, rfl, rfl⟩⟩

/-- An action of a functor to groups `G` on a functor `X`: compatible actions of the `G(Z)` on the
`X(Z)`. -/
structure GroupAction (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (X : CommAlgCat.{u} k ⥤ Type u) where
  /-- The action of `G(Z)` on `X(Z)`. -/
  act : ∀ Z, MulAction (G.obj Z) (X.obj Z)
  /-- The actions are compatible with functoriality. -/
  map_smul : ∀ {Z Z' : CommAlgCat.{u} k} (f : Z ⟶ Z') (g : G.obj Z) (x : X.obj Z),
    X.map f ((act Z).smul g x) = (act Z').smul ((G.map f).hom g) (X.map f x)

/-- The structure morphism `k → Z`. -/
def toAlg (Z : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ Z := hm k (Algebra.ofId k Z)

theorem toAlg_comp {Z Z' : CommAlgCat.{u} k} (f : Z ⟶ Z') : toAlg Z ≫ f = toAlg Z' :=
  CommAlgCat.hom_ext (Subsingleton.elim _ _)

namespace GroupAction

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X : CommAlgCat.{u} k ⥤ Type u}

/-- The value `x(Z)` of a `k`-point `x` in a `k`-algebra `Z`. -/
def pt (X : CommAlgCat.{u} k ⥤ Type u) (x : X.obj (CommAlgCat.of k k)) (Z : CommAlgCat.{u} k) :
    X.obj Z :=
  X.map (toAlg Z) x

theorem map_pt (x : X.obj (CommAlgCat.of k k)) {Z Z' : CommAlgCat.{u} k} (f : Z ⟶ Z') :
    X.map f (pt X x Z) = pt X x Z' := by
  change X.map f (X.map (toAlg Z) x) = X.map (toAlg Z') x
  rw [← toAlg_comp f, X.map_comp]
  rfl

/-- The stabilizer of a `k`-point `x`: `G_x(Z) = {g ∈ G(Z) : g · x(Z) = x(Z)}`. -/
def stabGroup (a : GroupAction G X) (x : X.obj (CommAlgCat.of k k)) : SubgroupFunctor G where
  obj Z := letI := a.act Z; MulAction.stabilizer (G.obj Z) (pt X x Z)
  map_mem {Z Z'} f g hg := by
    let := a.act Z
    let := a.act Z'
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    rw [← map_pt x f]
    exact (a.map_smul f g _).symm.trans (congrArg (X.map f) hg)

/-- The orbit morphism `g ↦ g · x`. -/
def orbitHom (a : GroupAction G X) (x : X.obj (CommAlgCat.of k k)) : G ⋙ forget GrpCat ⟶ X where
  app Z := ↾fun g => (a.act Z).smul g (pt X x Z)
  naturality Z Z' f := by
    ext g
    exact (congrArg _ (map_pt x f).symm).trans (a.map_smul f g _).symm

/-- The constant morphism of value `x`. -/
def constHom (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (x : X.obj (CommAlgCat.of k k)) :
    G ⋙ forget GrpCat ⟶ X where
  app Z := ↾fun _ => pt X x Z
  naturality Z Z' f := by
    ext g
    exact (map_pt x f).symm

theorem stabGroup_isClosedSub (a : GroupAction G X) (x : X.obj (CommAlgCat.of k k))
    {A : CommAlgCat.{u} k} (hG : (G ⋙ forget GrpCat).CorepresentableBy A)
    (hX : X.IsCorepresentable) : IsClosedSub hG (a.stabGroup x).toSubfunctor := by
  obtain ⟨B, ⟨hB⟩⟩ := hX
  exact isClosedSub_eqKer hG hB (a.orbitHom x) (constHom G x)

end GroupAction

/-- 51wmmpHand0-15814 (4:23:34) [prop] If an affine group `G` acts on an affine space `X` and
`x ∈ X(k)`, the stabilizer `G_x` is representable; it is the inverse image of `x` under
`g ↦ g · x`, by definition of `GroupAction.stabGroup`. -/
@[buffalo "51wmmpHand0-15814"]
theorem prop_15814 {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {X : CommAlgCat.{u} k ⥤ Type u}
    (hG : IsAffineGroup G) (hX : X.IsCorepresentable) (a : GroupAction G X)
    (x : X.obj (CommAlgCat.of k k)) :
    (a.stabGroup x).toSubfunctor.toFunctor.IsCorepresentable ∧
      ∀ Z (g : G.obj Z), g ∈ (a.stabGroup x).obj Z ↔
        (a.orbitHom x).app Z g = GroupAction.pt X x Z := by
  obtain ⟨A, ⟨hA⟩⟩ := hG
  exact ⟨(a.stabGroup_isClosedSub x hA hX).isCorepresentable, fun _ _ => Iff.rfl⟩

/-- 51wmmpHand0-15944 (4:25:44) [prop] The stabilizer of a `k`-rational point is an affine
subgroup, closed in `G`; the intersection of a family of such stabilizers `G_{x_i}` (the `X_i`
affine spaces on which `G` acts), in particular of finitely many, is again one. -/
@[buffalo "51wmmpHand0-15944"]
theorem prop_15944_group {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : CommAlgCat.{u} k}
    (hG : (G ⋙ forget GrpCat).CorepresentableBy A) {ι : Type*}
    {X : ι → CommAlgCat.{u} k ⥤ Type u} (hX : ∀ i, (X i).IsCorepresentable)
    (a : ∀ i, GroupAction G (X i)) (x : ∀ i, (X i).obj (CommAlgCat.of k k)) :
    (∀ i, IsClosedSub hG ((a i).stabGroup (x i)).toSubfunctor ∧
      IsAffineGroup ((a i).stabGroup (x i)).toGrp) ∧
    IsClosedSub hG (SubgroupFunctor.iInf fun i => (a i).stabGroup (x i)).toSubfunctor ∧
      IsAffineGroup (SubgroupFunctor.iInf fun i => (a i).stabGroup (x i)).toGrp := by
  have h i := (a i).stabGroup_isClosedSub (x i) hG (hX i)
  have h' := SubgroupFunctor.isClosedSub_iInf h
  exact ⟨fun i => ⟨h i, SubgroupFunctor.isAffineGroup (h i)⟩, h',
    SubgroupFunctor.isAffineGroup h'⟩

/-- 51wmmpHand0-19557 (5:25:57) [prop] The kernel of a homomorphism of affine algebraic groups and
the stabilizer of a rational point of an affine space on which `G` acts are closed algebraic
subgroups of `G`: they are subgroup functors, cut out in `G ≅ V_A` by an ideal `J` of `A`, and
represented by an algebra of finite type when `A` is one. -/
@[buffalo "51wmmpHand0-19557"]
theorem prop_19557 {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} {A : CommAlgCat.{u} k}
    (hG : (G ⋙ forget GrpCat).CorepresentableBy A) [Algebra.FiniteType k A]
    (hH : IsAffineGroup H) (φ : G ⟶ H) {X : CommAlgCat.{u} k ⥤ Type u}
    (hX : X.IsCorepresentable) (a : GroupAction G X) (x : X.obj (CommAlgCat.of k k)) :
    ∀ K ∈ ({kerGroup φ, a.stabGroup x} : Set (SubgroupFunctor G)),
      IsClosedSub hG K.toSubfunctor ∧ ∃ B : CommAlgCat.{u} k, Algebra.FiniteType k B ∧
        Nonempty ((K.toGrp ⋙ forget GrpCat).CorepresentableBy B) := by
  have key : ∀ K : SubgroupFunctor G, IsClosedSub hG K.toSubfunctor →
      IsClosedSub hG K.toSubfunctor ∧ ∃ B : CommAlgCat.{u} k, Algebra.FiniteType k B ∧
        Nonempty ((K.toGrp ⋙ forget GrpCat).CorepresentableBy B) := by
    intro K hK
    obtain ⟨J, ⟨e⟩⟩ := hK.exists_corepresentableBy
    exact ⟨hK, _, .of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective,
      ⟨⟨e.homEquiv, e.homEquiv_comp⟩⟩⟩
  rintro K (rfl | rfl)
  · exact key _ (kerGroup_isClosedSub φ hG hH)
  · exact key _ (a.stabGroup_isClosedSub x hG hX)

end Groups

/-! ### Intersections of subobjects -/

section Subobjects

variable {k : Type u} [CommRing k]

/-- 51wmmpHand0-16207 (4:30:07) [prop] For monomorphisms `X_i → X` of affine spaces, the
intersection of the images is a representable subfunctor, even for an infinite family: it is
represented by the fibre product of the `X_i` over `X`, the wide pushout of the algebras. -/
@[buffalo "51wmmpHand0-16207"]
theorem prop_16207 {ι : Type u} {X : CommAlgCat.{u} k ⥤ Type u} (hX : X.IsCorepresentable)
    {Y : ι → CommAlgCat.{u} k ⥤ Type u} (hY : ∀ i, (Y i).IsCorepresentable) (j : ∀ i, Y i ⟶ X)
    [∀ i, Mono (j i)] :
    (⨅ i, Subfunctor.range (j i)).toFunctor.IsCorepresentable := by
  obtain ⟨A, ⟨hA⟩⟩ := hX
  choose B hB using fun i => (hY i).has_corepresentation
  replace hB i := (hB i).some
  let φ (i : ι) : A ⟶ B i := hA.homEquiv.symm ((j i).app (B i) ((hB i).homEquiv (𝟙 _)))
  have key : ∀ (i : ι) (Z : CommAlgCat.{u} k) (g : B i ⟶ Z),
      hA.homEquiv (φ i ≫ g) = (j i).app Z ((hB i).homEquiv g) := by
    intro i Z g
    rw [hA.homEquiv_comp, Equiv.apply_symm_apply, ← Category.id_comp g, (hB i).homEquiv_comp,
      Category.id_comp]
    exact (ConcreteCategory.congr_hom ((j i).naturality g) _).symm
  have hinj : ∀ (i : ι) (Z : CommAlgCat.{u} k), Function.Injective ((j i).app Z) := fun i Z =>
    (mono_iff_injective _).1 inferInstance
  let P := Limits.widePushout A B φ
  have hmem : ∀ (Z : CommAlgCat.{u} k) (w : P ⟶ Z),
      hA.homEquiv (Limits.WidePushout.head φ ≫ w) ∈
        (⨅ i, Subfunctor.range (j i)).obj Z := by
    intro Z w
    rw [Subfunctor.iInf_obj, Set.mem_iInter]
    intro i
    refine ⟨(hB i).homEquiv (Limits.WidePushout.ι φ i ≫ w), ?_⟩
    rw [← key, ← Category.assoc, Limits.WidePushout.arrow_ι]
  refine ⟨P, ⟨⟨fun {Z} => Equiv.ofBijective (fun w => ⟨_, hmem Z w⟩) ⟨fun w w' h => ?_,
    fun x => ?_⟩, fun {Z Z'} g f => ?_⟩⟩⟩
  · have h1 := hA.homEquiv.injective (Subtype.ext_iff.1 h)
    refine Limits.WidePushout.hom_ext _ _ _ (fun i => ?_) h1
    refine (hB i).homEquiv.injective (hinj i Z ?_)
    rw [← key, ← key, ← Category.assoc, ← Category.assoc, Limits.WidePushout.arrow_ι]
    exact congrArg _ h1
  · obtain ⟨x, hx⟩ := x
    rw [Subfunctor.iInf_obj, Set.mem_iInter] at hx
    choose y hy using hx
    refine ⟨Limits.WidePushout.desc (hA.homEquiv.symm x) (fun i => (hB i).homEquiv.symm (y i))
      (fun i => ?_), Subtype.ext ?_⟩
    · refine hA.homEquiv.injective ?_
      rw [key, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hy i
    · change hA.homEquiv (_ ≫ _) = x
      rw [Limits.WidePushout.head_desc, Equiv.apply_symm_apply]
  · refine Subtype.ext ?_
    change hA.homEquiv (_ ≫ f ≫ g) = _
    rw [← Category.assoc, hA.homEquiv_comp]
    rfl

end Subobjects

end

end Buffalo.AG.Part01
