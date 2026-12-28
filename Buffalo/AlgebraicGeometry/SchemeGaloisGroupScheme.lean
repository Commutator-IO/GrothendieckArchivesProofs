/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeConstantGroupAction
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantFiniteLocallyFree
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent along an infinite Galois extension

Let `K/k` be a Galois extension, finite or not, with group `Γ`. The finite Galois subextensions
`L/k` have groups `Γ_L`, and the constant group schemes `(Γ_L)_k` form a projective system. Its
limit `Γ_k` is an affine group scheme over `k`, and `Spec K` is a torsor under `Γ_k`. So the descent
data relative to `K/k` are the actions of `Γ_k`.

## Main definitions

* `Buffalo.AG.LimitGroup.grpObj`: the group structure on the limit of a projective system of group
  schemes.
* `Buffalo.AG.LimitGroup.action`: the action of the limit group on the limit of a projective system
  of schemes.
* `Buffalo.AG.galoisGroupScheme`: the group scheme `Γ_k`.

## Main results

* `Buffalo.AG.LimitGroup.isPseudoTorsor_action`: a limit of torsors is a torsor.
* `Buffalo.AG.Part09.prop_20102_scheme`: `Γ_k` is affine and `Spec K` is a torsor under `Γ_k`.
* `Buffalo.AG.Part09.prop_20167_points`: `Γ_k(k) = Γ`.
* `Buffalo.AG.Part09.prop_20167_descent`: the descent data relative to `K/k` are the actions of
  `Γ_k` compatible with the action on `Spec K`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (5:35:02, 5:36:07)
* Stacks Project, tag 03YW
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MonObj Opposite
open scoped CategoryTheory.Obj
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

universe u

namespace Buffalo.AG

/-! ### Limits of affine schemes over an affine scheme -/

section AffineLimit

variable {J : Type u} [SmallCategory J] [IsCofiltered J] {S : Scheme.{u}}

/-- A projective system of affine schemes is the spectrum of an inductive system of rings. -/
noncomputable def isoSpecOfIsAffine (F : J ⥤ Scheme.{u}) [∀ j, IsAffine (F.obj j)] :
    F ≅ (F ⋙ Scheme.Γ.rightOp) ⋙ Scheme.Spec :=
  have : ∀ j, IsIso (ΓSpec.adjunction.unit.app (F.obj j)) := fun j =>
    inferInstanceAs (IsIso (F.obj j).toSpecΓ)
  NatIso.ofComponents (fun j => asIso (ΓSpec.adjunction.unit.app (F.obj j)))
    fun f => ΓSpec.adjunction.unit.naturality (F.map f)

theorem exists_isLimit_isAffine (F : J ⥤ Scheme.{u}) [∀ j, IsAffine (F.obj j)] :
    ∃ c : Cone F, Nonempty (IsLimit c) ∧ IsAffine c.pt := by
  let G := F ⋙ Scheme.Γ.rightOp
  have : PreservesLimits Scheme.Spec.{u} := ΓSpec.adjunction.rightAdjoint_preservesLimits
  let c := (Cone.postcompose (isoSpecOfIsAffine F).inv).obj (Scheme.Spec.mapCone (limit.cone G))
  refine ⟨c, ⟨(IsLimit.postcomposeInvEquiv _ _).symm
    (isLimitOfPreserves Scheme.Spec (limit.isLimit G))⟩, ?_⟩
  exact inferInstanceAs (IsAffine (Spec _))

/-- A projective system of schemes over `S` which are affine has a limit over `S`, which is
affine. -/
theorem hasLimit_over_of_isAffine (D : J ⥤ Over S) [∀ j, IsAffine (D.obj j).left] :
    ∃ _ : HasLimit D, IsAffine (limit D).left := by
  have : IsConnected J := IsCofiltered.isConnected J
  have : ∀ j, IsAffine ((D ⋙ Over.forget S).obj j) := fun j => ‹∀ j, IsAffine (D.obj j).left› j
  obtain ⟨c, ⟨hc⟩, hca⟩ := exists_isLimit_isAffine (D ⋙ Over.forget S)
  have h₁ : HasLimit (D ⋙ Over.forget S) := ⟨⟨c, hc⟩⟩
  have h₂ : HasLimit D := hasLimit_of_created D (Over.forget S)
  refine ⟨h₂, ?_⟩
  let e : (limit D).left ≅ c.pt :=
    (isLimitOfPreserves (Over.forget S) (limit.isLimit D)).conePointUniqueUpToIso hc
  exact IsAffine.of_isIso e.hom

end AffineLimit

/-! ### Limits of group schemes and of torsors -/

namespace LimitGroup

variable {J : Type u} [SmallCategory J] {S : Scheme.{u}} (D : J ⥤ Over S) [HasLimit D]
  [∀ j, GrpObj (D.obj j)]
  (hD : ∀ {i j : J} (f : i ⟶ j) {T : Over S} (m n : T ⟶ D.obj i),
    (m * n) ≫ D.map f = m ≫ D.map f * n ≫ D.map f)

/-- The homomorphism `D_i(T) → D_j(T)`. -/
noncomputable def mapHom {i j : J} (f : i ⟶ j) (T : Over S) : (T ⟶ D.obj i) →* (T ⟶ D.obj j) :=
  MonoidHom.mk' (fun m => m ≫ D.map f) fun m n => hD f m n

/-- The cone defined by a compatible family of morphisms. -/
def familyCone {C : Type*} [Category* C] (F : J ⥤ C) {T : C} (m : ∀ j, T ⟶ F.obj j)
    (hm : ∀ {i j : J} (f : i ⟶ j), m i ≫ F.map f = m j) : Cone F :=
  ⟨T, { app := m
        naturality := fun _ _ f => (Category.id_comp _).trans (hm f).symm }⟩

/-- The group of the compatible families of points `m_j ∈ D_j(T)`. -/
noncomputable def family (T : Over S) : Subgroup (∀ j, T ⟶ D.obj j) where
  carrier := {m | ∀ ⦃i j : J⦄ (f : i ⟶ j), m i ≫ D.map f = m j}
  mul_mem' {m n} hm hn i j f := by
    change (m i * n i) ≫ D.map f = m j * n j
    rw [hD, hm f, hn f]
  one_mem' i j f := (mapHom D hD f T).map_one
  inv_mem' {m} hm i j f := ((mapHom D hD f T).map_inv (m i)).trans (congrArg _ (hm f))

/-- The functor of the compatible families of points. -/
noncomputable def familyFunctor : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (family D hD T.unop)
  map h := GrpCat.ofHom (MonoidHom.mk'
    (fun m => ⟨fun j => h.unop ≫ m.val j, fun i j f => by
      rw [Category.assoc, m.property f]⟩)
    fun m n => Subtype.ext (funext fun j => comp_mul _ _ _))
  map_id T := GrpCat.hom_ext (MonoidHom.ext fun m =>
    Subtype.ext (funext fun j => Category.id_comp (m.val j)))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun m =>
    Subtype.ext (funext fun j => Category.assoc g.unop f.unop (m.val j)))

/-- The points of the limit are the compatible families of points. -/
noncomputable def representableBy : (familyFunctor D hD ⋙ forget _).RepresentableBy (limit D) where
  homEquiv {T} :=
    { toFun := fun h => ⟨fun j => h ≫ limit.π D j, fun i j f => by
        rw [Category.assoc, limit.w]⟩
      invFun := fun m => limit.lift D (familyCone D m.val fun f => m.property f)
      left_inv := fun h => limit.hom_ext fun j => limit.lift_π _ _
      right_inv := fun m => Subtype.ext (funext fun j => limit.lift_π _ _) }
  homEquiv_comp f g := Subtype.ext (funext fun j => Category.assoc _ _ _)

/-- The group structure on the limit of a projective system of group schemes. -/
@[instance_reducible]
noncomputable def grpObj : GrpObj (limit D) :=
  .ofRepresentableBy _ (familyFunctor D hD) (representableBy D hD)

theorem mul_π {T : Over S} (m n : T ⟶ limit D) (j : J) :
    letI := grpObj D hD
    (m * n) ≫ limit.π D j = m ≫ limit.π D j * n ≫ limit.π D j := by
  let := grpObj D hD
  have h := ((yonedaMonObjIsoOfRepresentableBy (limit D)
    (familyFunctor D hD ⋙ forget₂ GrpCat MonCat) (representableBy D hD)).hom.app (op T)).hom.map_mul
      m n
  exact congrFun (congrArg Subtype.val h) j

/-- The projection of the limit on a component, a homomorphism on the points. -/
noncomputable def πHom (T : Over S) (j : J) :
    letI := grpObj D hD
    (T ⟶ limit D) →* (T ⟶ D.obj j) :=
  letI := grpObj D hD
  MonoidHom.mk' (fun m => m ≫ limit.π D j) fun m n => mul_π D hD m n j

theorem one_π {T : Over S} (j : J) :
    letI := grpObj D hD
    (1 : T ⟶ limit D) ≫ limit.π D j = 1 :=
  letI := grpObj D hD
  (πHom D hD T j).map_one

variable {Z : J ⥤ Over S} {c : Cone Z} (hc : IsLimit c) (a : ∀ j, PointAction (D.obj j) (Z.obj j))
  (ha : ∀ {i j : J} (f : i ⟶ j) {T : Over S} (v : T ⟶ Z.obj i) (m : T ⟶ D.obj i),
    (a i).smul v m ≫ Z.map f = (a j).smul (v ≫ Z.map f) (m ≫ D.map f))

/-- The point `(v_j m_j)_j` of the limit of the `Z_j`. -/
noncomputable def smul {T : Over S} (v : T ⟶ c.pt) (m : T ⟶ limit D) : T ⟶ c.pt :=
  hc.lift (familyCone Z (fun j => (a j).smul (v ≫ c.π.app j) (m ≫ limit.π D j))
    fun f => by rw [ha, Category.assoc, Category.assoc, c.w, limit.w])

theorem smul_π {T : Over S} (v : T ⟶ c.pt) (m : T ⟶ limit D) (j : J) :
    smul D hc a ha v m ≫ c.π.app j = (a j).smul (v ≫ c.π.app j) (m ≫ limit.π D j) :=
  hc.fac _ j

/-- The action of the limit of the groups `D_j` on the limit of the `Z_j`, if `D_j` acts on `Z_j`
in a compatible manner. -/
noncomputable def action :
    letI := grpObj D hD
    PointAction (limit D) c.pt :=
  letI := grpObj D hD
  { smul := fun v m => smul D hc a ha v m
    comp_smul := fun k v m => hc.hom_ext fun j => by
      rw [Category.assoc, smul_π, smul_π, (a j).comp_smul, Category.assoc, Category.assoc]
    smul_one := fun v => hc.hom_ext fun j => by
      rw [smul_π, one_π D hD, (a j).smul_one]
    smul_mul := fun v m n => hc.hom_ext fun j => by
      rw [smul_π, smul_π, smul_π, mul_π D hD, (a j).smul_mul] }

/-- A limit of torsors is a torsor. -/
theorem isPseudoTorsor_action (h : ∀ j, (a j).IsPseudoTorsor) :
    letI := grpObj D hD
    (action D hD hc a ha).IsPseudoTorsor := by
  let := grpObj D hD
  intro T z z'
  let m (j : J) : T ⟶ D.obj j :=
    PointAction.IsPseudoTorsor.div (h j) (z ≫ c.π.app j) (z' ≫ c.π.app j)
  have hm : ∀ {i j : J} (f : i ⟶ j), m i ≫ D.map f = m j := fun {i j} f => by
    refine PointAction.IsPseudoTorsor.eq_div (h j) ?_
    have h₁ := ha f (z ≫ c.π.app i) (m i)
    rw [PointAction.IsPseudoTorsor.smul_div (h i), Category.assoc, Category.assoc, c.w] at h₁
    exact h₁.symm
  let g : T ⟶ limit D := limit.lift D (familyCone D m hm)
  have hg : ∀ j, g ≫ limit.π D j = m j := fun j => limit.lift_π _ _
  refine ⟨g, hc.hom_ext fun j => ?_, fun g' hg' => limit.hom_ext fun j => ?_⟩
  · refine (smul_π D hc a ha z g j).trans ?_
    rw [hg, PointAction.IsPseudoTorsor.smul_div (h j)]
  · rw [hg]
    refine PointAction.IsPseudoTorsor.eq_div (h j) ?_
    rw [← smul_π D hc a ha z g' j]
    exact congrArg (· ≫ c.π.app j) hg'

end LimitGroup

/-! ### Constant group schemes -/

section ConstantMap

variable {S : Scheme.{u}} {A B C : Type u} [Group A] [Group B] [Group C]

/-- The morphism `A_S ⟶ B_S` defined by a homomorphism `A → B`. -/
noncomputable def constMap (S : Scheme.{u}) (φ : A →* B) :
    constantGroupSchemeObj A S ⟶ constantGroupSchemeObj B S :=
  Cofan.IsColimit.desc (isColimit_constantGroupSchemeCofan A S)
    fun a => constantGroupSchemePoint B S (φ a)

theorem constPoint_constMap (φ : A →* B) (a : A) (T : Over S) :
    constPoint S a T ≫ constMap S φ = constPoint S (φ a) T := by
  have h : constantGroupSchemePoint A S a ≫ constMap S φ = constantGroupSchemePoint B S (φ a) :=
    Cofan.IsColimit.fac (isColimit_constantGroupSchemeCofan A S) _ a
  rw [constPoint, Category.assoc, h, constPoint]

theorem constMap_mul (φ : A →* B) {T : Over S} (m n : T ⟶ constantGroupSchemeObj A S) :
    (m * n) ≫ constMap S φ = m ≫ constMap S φ * n ≫ constMap S φ := by
  refine hom_ext_constPoint m fun p a ha => hom_ext_constPoint (p ≫ n) fun q b hb => ?_
  have h₁ : q ≫ p ≫ m = constPoint S a _ := by rw [ha, comp_constPoint]
  have h₂ : q ≫ p ≫ (m * n) = constPoint S (a * b) _ := by
    rw [comp_mul, comp_mul, h₁, hb, constPoint_mul]
  have h₃ : q ≫ p ≫ (m * n) ≫ constMap S φ = constPoint S (φ (a * b)) _ := by
    rw [← constPoint_constMap, ← h₂, Category.assoc, Category.assoc]
  have h₄ : q ≫ p ≫ m ≫ constMap S φ = constPoint S (φ a) _ := by
    rw [← constPoint_constMap, ← h₁, Category.assoc, Category.assoc]
  have h₅ : q ≫ p ≫ n ≫ constMap S φ = constPoint S (φ b) _ := by
    rw [← constPoint_constMap, ← hb, Category.assoc, Category.assoc]
  rw [h₃, comp_mul, comp_mul, h₄, h₅, map_mul, constPoint_mul]

theorem constMap_id : constMap S (MonoidHom.id A) = 𝟙 _ :=
  hom_ext_constPoint (𝟙 _) fun p a ha => by
    rw [Category.comp_id] at ha
    rw [ha, constPoint_constMap, Category.comp_id]
    rfl

theorem constMap_comp (φ : A →* B) (ψ : B →* C) :
    constMap S (ψ.comp φ) = constMap S φ ≫ constMap S ψ :=
  hom_ext_constPoint (𝟙 _) fun p a ha => by
    rw [Category.comp_id] at ha
    rw [ha, constPoint_constMap, ← Category.assoc, constPoint_constMap, constPoint_constMap]
    rfl

/-- The constant group schemes of a system of finite groups. -/
noncomputable def constFunctor {J : Type u} [SmallCategory J] (F : J ⥤ FiniteGrp.{u})
    (S : Scheme.{u}) : J ⥤ Over S where
  obj j := constantGroupSchemeObj (F.obj j) S
  map f := constMap S (F.map f).hom.hom
  map_id j := by
    rw [F.map_id]
    exact constMap_id
  map_comp f g := by
    rw [F.map_comp]
    exact constMap_comp _ _

noncomputable instance {J : Type u} [SmallCategory J] (F : J ⥤ FiniteGrp.{u}) (j : J) :
    GrpObj ((constFunctor F S).obj j) :=
  inferInstanceAs (GrpObj (constantGroupSchemeObj (F.obj j) S))

theorem isAffine_constFunctor {J : Type u} [SmallCategory J] (F : J ⥤ FiniteGrp.{u}) [IsAffine S]
    (j : J) : IsAffine ((constFunctor F S).obj j).left := by
  have h : Stacks.Morphisms.IsFiniteLocallyFree (constantGroupSchemeObj (F.obj j) S).hom :=
    isFiniteLocallyFree_constantGroupScheme (F.obj j) S
  have h' : IsFinite (constantGroupSchemeObj (F.obj j) S).hom :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).1 h).1
  have h₂ : IsAffineHom (constantGroupSchemeObj (F.obj j) S).hom := h'.toIsAffineHom
  exact @isAffine_of_isAffineHom _ _ _ h₂ (inferInstanceAs (IsAffine S))

/-- If `S` is reduced to a point and `A` is finite, the sections of `A_S` over `S` are the elements
of `A`. -/
theorem constPoint_bijective [Finite A] [Subsingleton S] [Nonempty S] :
    Function.Bijective fun a : A => constPoint S a (𝟙_ (Over S)) := by
  let e₁ : ULift.{u} (𝟙_ (Over S) ⟶ constantGroupSchemeObj A S) ≃ LocallyConstant S A :=
    ((constantGroupSchemePointsIsoLocallyConstantMaps A S).app
      (op (𝟙_ (Over S)))).groupIsoToMulEquiv.toEquiv
  let s₀ : S := Classical.arbitrary S
  let e₂ : LocallyConstant S A ≃ A :=
    { toFun := fun f => f s₀
      invFun := fun a => LocallyConstant.const S a
      left_inv := fun f => LocallyConstant.ext fun s => congrArg f (Subsingleton.elim s₀ s)
      right_inv := fun _ => rfl }
  let e : A ≃ (𝟙_ (Over S) ⟶ constantGroupSchemeObj A S) :=
    (Equiv.ulift.symm.trans (e₁.trans e₂)).symm
  have hinj : Function.Injective fun a : A => constPoint S a (𝟙_ (Over S)) := by
    intro a b hab
    by_contra hne
    classical
    let χ : constantGroupSchemeObj A S ⟶ constantGroupSchemeObj A S :=
      Cofan.IsColimit.desc (isColimit_constantGroupSchemeCofan A S)
        fun x => if x = a then e a else e b
    have hχ : ∀ x, constPoint S x (𝟙_ (Over S)) ≫ χ = if x = a then e a else e b := fun x => by
      have h : constantGroupSchemePoint A S x ≫ χ = if x = a then e a else e b :=
        Cofan.IsColimit.fac (isColimit_constantGroupSchemeCofan A S) _ x
      rw [constPoint, Category.assoc, h, toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _),
        Category.id_comp]
    have h₁ := hχ a
    have hab' : constPoint S a (𝟙_ (Over S)) = constPoint S b (𝟙_ (Over S)) := hab
    rw [hab', hχ b, ite_eq_right (Ne.symm hne), ite_eq_left rfl] at h₁
    exact hne (e.injective h₁.symm)
  have h : Function.Bijective fun a : A => e.symm (constPoint S a (𝟙_ (Over S))) :=
    Finite.injective_iff_bijective.1 (e.symm.injective.comp hinj)
  exact ⟨hinj, fun m => (h.2 (e.symm m)).imp fun _ ha => e.symm.injective ha⟩

end ConstantMap

/-! ### Galois extensions -/

section Galois

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

open FiniteGaloisIntermediateField InfiniteGalois

/-- The rings `L`, for `L/k` a finite Galois subextension of `K/k`. -/
def subRing : FiniteGaloisIntermediateField k K ⥤ CommRingCat.{u} where
  obj L := .of L
  map f := CommRingCat.ofHom (Subsemiring.inclusion (leOfHom f))

/-- The ring `K` as a cocone over the finite Galois subextensions. -/
def subCocone : Cocone (subRing k K) :=
  ⟨.of K, { app := fun L => CommRingCat.ofHom (algebraMap L K), naturality := fun _ _ _ => rfl }⟩

/-- A Galois extension is the inductive limit of its finite Galois subextensions. -/
theorem nonempty_isColimit_subCocone [IsGalois k K] : Nonempty (IsColimit (subCocone k K)) := by
  have hmem (x : K) : x ∈ (adjoin k {x} : FiniteGaloisIntermediateField k K).toIntermediateField :=
    subset_adjoin _ _ (Set.mem_singleton x)
  have hcomp (s : Cocone (subRing k K)) {L L' : FiniteGaloisIntermediateField k K} (h : L ≤ L')
      (x : K) (hx : x ∈ L.toIntermediateField) :
      (s.ι.app L).hom ⟨x, hx⟩ = (s.ι.app L').hom ⟨x, h hx⟩ :=
    (congrArg (fun φ : (subRing k K).obj L ⟶ s.pt => φ.hom ⟨x, hx⟩) (s.w (homOfLE h))).symm
  let d (s : Cocone (subRing k K)) (x : K) : s.pt := (s.ι.app (adjoin k {x})).hom ⟨x, hmem x⟩
  have hd (s : Cocone (subRing k K)) (L : FiniteGaloisIntermediateField k K) (x : K)
      (hx : x ∈ L.toIntermediateField) : d s x = (s.ι.app L).hom ⟨x, hx⟩ :=
    hcomp s (adjoin_simple_le_iff.2 hx) x (hmem x)
  have hsup (x y : K) : ∃ L : FiniteGaloisIntermediateField k K,
      x ∈ L.toIntermediateField ∧ y ∈ L.toIntermediateField :=
    ⟨adjoin k {x} ⊔ adjoin k {y},
      (le_sup_left : adjoin k {x} ≤ adjoin k {x} ⊔ adjoin k {y}) (hmem x),
      (le_sup_right : adjoin k {y} ≤ adjoin k {x} ⊔ adjoin k {y}) (hmem y)⟩
  let D (s : Cocone (subRing k K)) : K →+* s.pt :=
    { toFun := d s
      map_one' := (hd s ⊥ 1 (one_mem _)).trans (map_one (s.ι.app ⊥).hom)
      map_zero' := (hd s ⊥ 0 (zero_mem _)).trans (map_zero (s.ι.app ⊥).hom)
      map_mul' := fun x y => by
        obtain ⟨L, hx, hy⟩ := hsup x y
        rw [hd s L x hx, hd s L y hy, hd s L _ (mul_mem hx hy)]
        exact map_mul (s.ι.app L).hom ⟨x, hx⟩ ⟨y, hy⟩
      map_add' := fun x y => by
        obtain ⟨L, hx, hy⟩ := hsup x y
        rw [hd s L x hx, hd s L y hy, hd s L _ (add_mem hx hy)]
        exact map_add (s.ι.app L).hom ⟨x, hx⟩ ⟨y, hy⟩ }
  exact ⟨{ desc := fun s => CommRingCat.ofHom (D s)
           fac := fun s L => CommRingCat.hom_ext (RingHom.ext
             fun x : L.toIntermediateField => hd s L x.val x.property)
           uniq := fun s m hm => CommRingCat.hom_ext (RingHom.ext fun x : K =>
             congrArg (fun φ : (subRing k K).obj (adjoin k {x}) ⟶ s.pt => φ.hom ⟨x, hmem x⟩)
               (hm (adjoin k {x}))) }⟩

/-- The schemes `Spec L`, for `L/k` a finite Galois subextension of `K/k`. -/
noncomputable def subSpec : (FiniteGaloisIntermediateField k K)ᵒᵖ ⥤ Over (Spec (.of k)) where
  obj L := specOver k L.unop
  map f := Over.homMk (Spec.map ((subRing k K).map f.unop))
    (Spec.map_comp (CommRingCat.ofHom (algebraMap k _)) ((subRing k K).map f.unop)).symm
  map_id L := by
    ext1
    exact Spec.map_id _
  map_comp f g := by
    ext1
    exact (congrArg Spec.map ((subRing k K).map_comp g.unop f.unop)).trans (Spec.map_comp _ _)

/-- The scheme `Spec K` over the schemes `Spec L`. -/
noncomputable def subSpecCone : Cone (subSpec k K) where
  pt := specOver k K
  π :=
    { app := fun L => Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L.unop K))) (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp]
        rfl)
      naturality := fun L L' f => by
        ext1
        exact (Category.id_comp _).trans (Spec.map_comp ((subRing k K).map f.unop)
          (CommRingCat.ofHom (algebraMap L.unop K))) }

/-- `Spec K` is the projective limit of the `Spec L`. -/
theorem nonempty_isLimit_subSpecCone [IsGalois k K] : Nonempty (IsLimit (subSpecCone k K)) := by
  obtain ⟨h⟩ := nonempty_isColimit_subCocone k K
  have : PreservesLimits Scheme.Spec.{u} := ΓSpec.adjunction.rightAdjoint_preservesLimits
  have : IsConnected (FiniteGaloisIntermediateField k K)ᵒᵖ := IsCofiltered.isConnected _
  have h' : IsLimit ((Over.forget _).mapCone (subSpecCone k K)) :=
    isLimitOfPreserves Scheme.Spec h.op
  exact ⟨isLimitOfReflects (Over.forget _) h'⟩

/-- The constant group schemes `(Γ_L)_k`, where `Γ_L` is the group of the finite Galois subextension
`L/k` of `K/k`. -/
noncomputable abbrev galoisConst : (FiniteGaloisIntermediateField k K)ᵒᵖ ⥤ Over (Spec (.of k)) :=
  constFunctor (finGaloisGroupFunctor k K) (Spec (.of k))

theorem galoisConst_mul {L L' : (FiniteGaloisIntermediateField k K)ᵒᵖ} (f : L ⟶ L')
    {T : Over (Spec (.of k))} (m n : T ⟶ (galoisConst k K).obj L) :
    (m * n) ≫ (galoisConst k K).map f = m ≫ (galoisConst k K).map f * n ≫ (galoisConst k K).map f :=
  constMap_mul _ m n

instance hasLimit_galoisConst : HasLimit (galoisConst k K) :=
  have := isAffine_constFunctor (S := Spec (.of k)) (finGaloisGroupFunctor k K)
  (hasLimit_over_of_isAffine (galoisConst k K)).choose

/-- The group scheme `Γ_k` over `k` attached to a Galois extension `K/k`: the limit of the constant
group schemes of the groups of the finite Galois subextensions. -/
noncomputable def galoisGroupScheme : Over (Spec (.of k)) := limit (galoisConst k K)

noncomputable instance : GrpObj (galoisGroupScheme k K) :=
  LimitGroup.grpObj (galoisConst k K) (galoisConst_mul k K)

/-- The action of `Γ_L` on `Spec L`. -/
noncomputable def levelAction (L : (FiniteGaloisIntermediateField k K)ᵒᵖ) :
    PointAction ((galoisConst k K).obj L) ((subSpec k K).obj L) :=
  pointActionOfAut (galoisAut k L.unop)

theorem levelAction_isPseudoTorsor (L : (FiniteGaloisIntermediateField k K)ᵒᵖ) :
    (levelAction k K L).IsPseudoTorsor :=
  isPseudoTorsor_spec_galois k L.unop

theorem levelAction_comp {L L' : (FiniteGaloisIntermediateField k K)ᵒᵖ} (f : L ⟶ L')
    {T : Over (Spec (.of k))} (v : T ⟶ (subSpec k K).obj L) (m : T ⟶ (galoisConst k K).obj L) :
    (levelAction k K L).smul v m ≫ (subSpec k K).map f =
      (levelAction k K L').smul (v ≫ (subSpec k K).map f) (m ≫ (galoisConst k K).map f) := by
  let ρ := ((finGaloisGroupFunctor k K).map f).hom.hom
  refine hom_ext_constPoint m fun {U} p σ hσ => ?_
  have h₁ : p ≫ (levelAction k K L).smul v m =
      (p ≫ v) ≫ (galoisAut k L.unop (σ : Gal(L.unop/k))⁻¹).asIso.hom := by
    refine (PointAction.comp_smul _ p v m).trans ?_
    refine (congrArg (fun x => (levelAction k K L).smul (p ≫ v) x) hσ).trans ?_
    exact pointActionOfAut_constPoint _ _ _
  have h₂ : p ≫ (levelAction k K L').smul (v ≫ (subSpec k K).map f) (m ≫ (galoisConst k K).map f) =
      (p ≫ v ≫ (subSpec k K).map f) ≫
        (galoisAut k L'.unop (ρ σ : Gal(L'.unop/k))⁻¹).asIso.hom := by
    have h₃ : p ≫ m ≫ (galoisConst k K).map f = constPoint _ (ρ σ) U :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (galoisConst k K).map f) hσ).trans (constPoint_constMap _ _ _))
    refine (PointAction.comp_smul _ p _ _).trans ?_
    refine (congrArg (fun x => (levelAction k K L').smul (p ≫ v ≫ (subSpec k K).map f) x)
      h₃).trans ?_
    exact pointActionOfAut_constPoint _ _ _
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (subSpec k K).map f) h₁).trans (Eq.trans ?_ h₂.symm))
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ (congrArg (p ≫ ·) (Category.assoc _ _ _).symm)
  refine congrArg (fun z => p ≫ v ≫ z) ?_
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  algebraize [Subsemiring.inclusion (leOfHom f.unop)]
  have : IsScalarTower k L'.unop L.unop := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  have : Normal k L'.unop := IsGalois.to_normal
  let τ : Gal(L.unop/k) := σ
  let τ' : Gal(L'.unop/k) := ρ σ
  have h₅ : algebraMap L'.unop L.unop (τ' x) = τ (algebraMap L'.unop L.unop x) :=
    AlgEquiv.restrictNormal_commutes τ L'.unop x
  have h₆ : τ⁻¹⁻¹ = τ := inv_inv τ
  have h₇ : τ'⁻¹⁻¹ = τ' := inv_inv τ'
  change τ⁻¹⁻¹ (algebraMap L'.unop L.unop x) = algebraMap L'.unop L.unop (τ'⁻¹⁻¹ x)
  rw [h₆, h₇]
  exact h₅.symm

/-- The action of `Γ_k` on `Spec K`. -/
noncomputable def galoisLimitAction [IsGalois k K] :
    PointAction (galoisGroupScheme k K) (specOver k K) :=
  LimitGroup.action (galoisConst k K) (galoisConst_mul k K)
    (nonempty_isLimit_subSpecCone k K).some (levelAction k K) (levelAction_comp k K)

theorem isPseudoTorsor_galoisLimitAction [IsGalois k K] :
    (galoisLimitAction k K).IsPseudoTorsor :=
  LimitGroup.isPseudoTorsor_action (galoisConst k K) (galoisConst_mul k K)
    (nonempty_isLimit_subSpecCone k K).some (levelAction k K) (levelAction_comp k K)
    (levelAction_isPseudoTorsor k K)

namespace Part09

/-- 3ULFIl_2Wis-20102 (5:35:02) [prop] Let `K/k` be a Galois extension, finite or not. The limit
`Γ_k` of the constant group schemes attached to the groups of the finite Galois subextensions is an
affine group scheme over `k`, and `Spec K` is a torsor under `Γ_k`: the morphism `Spec K ⟶ Spec k`
is faithfully flat and quasi-compact, and two points of `Spec K` with values in a `k`-scheme are
conjugate by a unique point of `Γ_k`. -/
@[buffalo "3ULFIl_2Wis-20102"]
theorem prop_20102_scheme [IsGalois k K] :
    IsAffine (galoisGroupScheme k K).left ∧ (galoisLimitAction k K).IsPseudoTorsor ∧
      Flat (specOver k K).hom ∧ Surjective (specOver k K).hom ∧
        QuasiCompact (specOver k K).hom := by
  have := isAffine_constFunctor (S := Spec (.of k)) (finGaloisGroupFunctor k K)
  refine ⟨(hasLimit_over_of_isAffine (galoisConst k K)).choose_spec,
    isPseudoTorsor_galoisLimitAction k K,
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance),
    ⟨fun y => ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim (α := PrimeSpectrum k) _ y⟩⟩, ?_⟩
  change QuasiCompact (Spec.map _)
  infer_instance

/-- The point of `Γ_k` with values in `k` defined by an element of the Galois group. -/
noncomputable def galoisPoint (σ : Gal(K/k)) :
    𝟙_ (Over (Spec (.of k))) ⟶ galoisGroupScheme k K :=
  (LimitGroup.representableBy (galoisConst k K) (galoisConst_mul k K)).homEquiv.symm
    ⟨fun L => constPoint _ ((algEquivToLimit k K σ).val L) _, fun L L' f => by
      refine (constPoint_constMap _ _ _).trans ?_
      exact congrArg (fun x => constPoint _ x _) ((algEquivToLimit k K σ).property f)⟩

theorem galoisPoint_π (σ : Gal(K/k)) (L : (FiniteGaloisIntermediateField k K)ᵒᵖ) :
    galoisPoint k K σ ≫ limit.π (galoisConst k K) L =
      constPoint _ ((algEquivToLimit k K σ).val L) _ :=
  limit.lift_π _ _

theorem algEquivToLimit_symm [IsGalois k K]
    (y : ProfiniteGrp.limit (asProfiniteGaloisGroupFunctor k K)) :
    algEquivToLimit k K ((mulEquivToLimit k K).symm y) = y :=
  (mulEquivToLimit k K).apply_symm_apply y

/-- 3ULFIl_2Wis-20167 (5:36:07) [prop] (points) The group `Γ_k(k)` is the Galois group `Γ` of
`K/k`. -/
@[buffalo "3ULFIl_2Wis-20167"]
theorem prop_20167_points [IsGalois k K] :
    Function.Bijective (galoisPoint k K) ∧
      ∀ σ τ : Gal(K/k), galoisPoint k K (σ * τ) = galoisPoint k K σ * galoisPoint k K τ := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  have hb (L : (FiniteGaloisIntermediateField k K)ᵒᵖ) :=
    constPoint_bijective (S := Spec (.of k)) (A := (finGaloisGroupFunctor k K).obj L)
  refine ⟨⟨fun σ τ h => ?_, fun m => ?_⟩, fun σ τ => limit.hom_ext fun L => ?_⟩
  · refine (mulEquivToLimit k K).injective (Subtype.ext (funext fun L => (hb L).1 ?_))
    exact (galoisPoint_π k K σ L).symm.trans
      ((congrArg (· ≫ limit.π (galoisConst k K) L) h).trans (galoisPoint_π k K τ L))
  · choose x hx using fun L => (hb L).2 (m ≫ limit.π (galoisConst k K) L)
    have hx : ∀ L, constPoint _ (x L) _ = m ≫ limit.π (galoisConst k K) L := hx
    obtain ⟨y, hy⟩ : ∃ y : ProfiniteGrp.limit (asProfiniteGaloisGroupFunctor k K),
        ∀ L, y.val L = x L := ⟨⟨x, fun L L' f => (hb L').1 (by
        refine (constPoint_constMap ((finGaloisGroupFunctor k K).map f).hom.hom (x L)
          _).symm.trans ?_
        exact (congrArg (· ≫ (galoisConst k K).map f) (hx L)).trans ((Category.assoc _ _ _).trans
          ((congrArg _ (limit.w (galoisConst k K) f)).trans (hx L').symm)))⟩, fun _ => rfl⟩
    refine ⟨(mulEquivToLimit k K).symm y, limit.hom_ext fun L => ?_⟩
    refine (galoisPoint_π k K _ L).trans (Eq.trans ?_ (hx L))
    rw [algEquivToLimit_symm k K y, hy]
    rfl
  · refine Eq.trans ?_ (LimitGroup.mul_π (galoisConst k K) (galoisConst_mul k K) _ _ L).symm
    refine (galoisPoint_π k K _ L).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (galoisPoint_π k K σ L) (galoisPoint_π k K τ L)).symm)
    refine Eq.trans ?_ (constPoint_mul _ _ _)
    rw [map_mul]
    rfl

/-- 3ULFIl_2Wis-20167 (5:36:07) [prop] (descent data) Let `K/k` be a Galois extension, finite or
not. The descent data relative to `K/k` on a `K`-scheme `V` are the actions of the group scheme
`Γ_k` on `V`, over `k`, compatible with the action of `Γ_k` on `Spec K`. -/
@[buffalo "3ULFIl_2Wis-20167"]
noncomputable def prop_20167_descent [IsGalois k K] (V : Over (Spec (.of K))) :
    DescentStructure (g := Spec.map (CommRingCat.ofHom (algebraMap k K))) V ≃
      CompatAction (galoisLimitAction k K) V :=
  descentStructureEquiv (isPseudoTorsor_galoisLimitAction k K)

end Part09

end Galois

end Buffalo.AG
