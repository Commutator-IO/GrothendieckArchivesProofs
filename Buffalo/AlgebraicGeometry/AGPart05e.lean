/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import Mathlib.RingTheory.Flat.LocallyFree
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 04 and 05: projective bundles over an affine base

For a module `M` over a commutative ring `R` and `S = Spec R`, the functor of locally free
quotients of rank `k` of `M_T` on the schemes `T` over `S` is representable; for `k = 1` this is
the projective bundle `𝐏(M)`. The standard charts `P_e` are open immersions and cover it, it
commutes with base change, it is proper for `M` finitely generated, an epimorphism `M → N` gives a
closed immersion `𝐏(N) → 𝐏(M)`, and an arbitrary homomorphism a morphism defined on an open subset
of `𝐏(N)`.

## Implementation notes

The scheme is `Module.Grassmannian.scheme R M k` (Tau Ceti), which represents
`A ↦ G(k, A ⊗ M; A)` on the affine schemes over `S`. A quotient of `M_T` for an arbitrary `T` over
`S` is given here (`QuotientFamily`) by its restrictions to all affine schemes over `T`: for each
`Spec A → T` a submodule of `A ⊗ M` whose quotient is projective of rank `k`, compatible with base
change. The base is affine: gluing along an arbitrary scheme `S` is not done here.

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  6:43:53–10:18:38 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

/-- The morphism `Spec A ⟶ Spec R` of an `R`-algebra `A`. -/
abbrev specStr (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :
    Spec (.of A) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- The morphism `Spec B ⟶ Spec A` of a homomorphism of algebras. -/
abbrev specHom {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (f : A →+* B))

theorem specHom_str {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) : specHom f ≫ specStr R A = specStr R B := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) f.comp_algebraMap

variable (M k) in
/-- A locally free quotient of rank `k` of the inverse image of `M` on a scheme `t : T ⟶ Spec R`,
given by its restrictions to the affine schemes over `T`. -/
@[ext]
structure QuotientFamily {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) where
  /-- The quotient of `A ⊗ M` on `Spec A ⟶ T`. -/
  pt : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T),
    a ≫ t = specStr R A → Module.Grassmannian A (A ⊗[R] M) k
  /-- Compatibility with base change. -/
  map_pt : ∀ (A B : Type u) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (a : Spec (.of A) ⟶ T) (ha : a ≫ t = specStr R A) (hb : (specHom f ≫ a) ≫ t = specStr R B),
    pt B (specHom f ≫ a) hb = map f (pt A a ha)

namespace QuotientFamily

variable {T T' : Scheme.{u}} {t : T ⟶ Spec (.of R)} {t' : T' ⟶ Spec (.of R)}

/-- The inverse image of a quotient along a morphism `T' ⟶ T` over `Spec R`. -/
def comap (y : QuotientFamily M k t) (g : T' ⟶ T) (hg : g ≫ t = t') : QuotientFamily M k t' where
  pt A _ _ a ha := y.pt A (a ≫ g) (by rw [Category.assoc, hg, ha])
  map_pt A B _ _ _ _ f a ha hb := by
    have hb' : (specHom f ≫ a ≫ g) ≫ t = specStr R B := by
      rw [← hb, ← hg]
      simp only [Category.assoc]
    refine Eq.trans ?_ (y.map_pt A B f (a ≫ g) _ hb')
    congr 1

/-- The quotient of `A ⊗ M` attached to a morphism `Spec A ⟶ P`. -/
def ptOf (h : T ⟶ scheme R M k) (hh : h ≫ toSpec R M k = t) (A : Type u) [CommRing A] [Algebra R A]
    (a : Spec (.of A) ⟶ T) (ha : a ≫ t = specStr R A) : Module.Grassmannian A (A ⊗[R] M) k :=
  (schemeHomEquiv R M k A).symm ⟨a ≫ h, by rw [Category.assoc, hh, ha]⟩

theorem toSchemeHom_ptOf (h : T ⟶ scheme R M k) (hh : h ≫ toSpec R M k = t) (A : Type u)
    [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T) (ha : a ≫ t = specStr R A) :
    toSchemeHom (ptOf h hh A a ha) = a ≫ h :=
  toSchemeHom_schemeHomEquiv_symm_apply _

/-- The quotient attached to a morphism `T ⟶ P`: the inverse image of the universal quotient. -/
def ofHom (h : T ⟶ scheme R M k) (hh : h ≫ toSpec R M k = t) : QuotientFamily M k t where
  pt A _ _ a ha := ptOf h hh A a ha
  map_pt A B _ _ _ _ f a ha hb := by
    apply toSchemeHom_injective
    rw [toSchemeHom_map, toSchemeHom_ptOf, toSchemeHom_ptOf, Category.assoc]

theorem ofHom_congr {h h' : T ⟶ scheme R M k} (e : h = h') (hh : h ≫ toSpec R M k = t)
    (hh' : h' ≫ toSpec R M k = t) : ofHom h hh = ofHom h' hh' := by
  subst e
  rfl

theorem ofHom_comap (h : T ⟶ scheme R M k) (hh : h ≫ toSpec R M k = t) (g : T' ⟶ T)
    (hg : g ≫ t = t') :
    (ofHom h hh).comap g hg = ofHom (g ≫ h) (by rw [Category.assoc, hh, hg]) := by
  ext A _ _ a ha : 6
  apply toSchemeHom_injective
  have h1 : toSchemeHom (((ofHom h hh).comap g hg).pt A a ha) = (a ≫ g) ≫ h :=
    toSchemeHom_ptOf h hh A (a ≫ g) (by rw [Category.assoc, hg, ha])
  have hh' : (g ≫ h) ≫ toSpec R M k = t' := by rw [Category.assoc, hh, hg]
  have h2 : toSchemeHom ((ofHom (g ≫ h) hh').pt A a ha) = a ≫ g ≫ h :=
    toSchemeHom_ptOf (g ≫ h) hh' A a ha
  exact h1.trans ((Category.assoc _ _ _).trans h2.symm)

variable (y : QuotientFamily M k t)

/-- The morphism to `P` on an affine scheme over `T`. -/
def homOn {A : CommRingCat.{u}} (a : Spec A ⟶ T) : Spec A ⟶ scheme R M k :=
  letI : Algebra R A := (Spec.preimage (a ≫ t)).hom.toAlgebra
  toSchemeHom (y.pt A a (Spec.map_preimage _).symm)

theorem homOn_eq (A : Type u) [CommRing A] [i : Algebra R A] (a : Spec (.of A) ⟶ T)
    (ha : a ≫ t = specStr R A) : y.homOn a = toSchemeHom (y.pt A a ha) := by
  have h : i = (Spec.preimage (a ≫ t)).hom.toAlgebra := by
    refine Algebra.algebra_ext _ _ fun r => ?_
    have h1 : Spec.preimage (a ≫ t) = CommRingCat.ofHom (algebraMap R A) := by
      rw [ha, Spec.preimage_map]
    exact (ConcreteCategory.congr_hom h1 r).symm
  subst h
  rfl

theorem homOn_comp {A B : CommRingCat.{u}} (φ : Spec B ⟶ Spec A) (a : Spec A ⟶ T) :
    y.homOn (φ ≫ a) = φ ≫ y.homOn a := by
  obtain ⟨χ, rfl⟩ := Spec.map_surjective φ
  let _ : Algebra R A := (Spec.preimage (a ≫ t)).hom.toAlgebra
  let _ : Algebra R B := (χ.hom.comp (algebraMap R A)).toAlgebra
  let f : A →ₐ[R] B := { χ.hom with commutes' := fun _ => rfl }
  have ha : a ≫ t = specStr R A := (Spec.map_preimage _).symm
  have hb : (specHom f ≫ a) ≫ t = specStr R B := by
    rw [Category.assoc, ha, specHom_str]
  refine (y.homOn_eq B (specHom f ≫ a) hb).trans ?_
  rw [y.map_pt A B f a ha hb, toSchemeHom_map]
  exact congrArg (specHom f ≫ ·) (y.homOn_eq A a ha).symm

/-- The morphism `T ⟶ P` classifying a quotient of `M_T`. -/
def toHom : T ⟶ scheme R M k :=
  Scheme.homOfAffinePoints y.homOn y.homOn_comp

theorem comp_toHom (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T)
    (ha : a ≫ t = specStr R A) : a ≫ y.toHom = toSchemeHom (y.pt A a ha) :=
  (Scheme.comp_homOfAffinePoints _ _ _).trans (y.homOn_eq A a ha)

/-- Two morphisms of schemes over `Spec R` are equal if they agree on the spectra of
`R`-algebras. -/
theorem hom_ext_over {X : Scheme.{u}} (t : T ⟶ Spec (.of R)) {f g : T ⟶ X}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T),
      a ≫ t = specStr R A → a ≫ f = a ≫ g) : f = g := by
  refine Scheme.hom_ext_of_forall_spec fun A a => ?_
  let _ : Algebra R A := (Spec.preimage (a ≫ t)).hom.toAlgebra
  exact h A a (Spec.map_preimage _).symm

theorem toHom_toSpec : y.toHom ≫ toSpec R M k = t := by
  refine hom_ext_over t fun A _ _ a ha => ?_
  rw [← Category.assoc, y.comp_toHom A a ha, toSchemeHom_toSpec, ha]

theorem ofHom_toHom : ofHom y.toHom y.toHom_toSpec = y := by
  ext A _ _ a ha : 6
  apply toSchemeHom_injective
  exact (toSchemeHom_ptOf y.toHom y.toHom_toSpec A a ha).trans (y.comp_toHom A a ha)

theorem toHom_ofHom (h : T ⟶ scheme R M k) (hh : h ≫ toSpec R M k = t) :
    (ofHom h hh).toHom = h := by
  refine hom_ext_over t fun A _ _ a ha => ?_
  exact (comp_toHom _ A a ha).trans (toSchemeHom_ptOf h hh A a ha)

variable (M k t) in
/-- The morphisms `T ⟶ P` over `Spec R` are the locally free quotients of rank `k` of `M_T`. -/
def homEquiv : {h : T ⟶ scheme R M k // h ≫ toSpec R M k = t} ≃ QuotientFamily M k t where
  toFun h := ofHom h.val h.property
  invFun y := ⟨y.toHom, y.toHom_toSpec⟩
  left_inv h := Subtype.ext (toHom_ofHom h.val h.property)
  right_inv y := y.ofHom_toHom

theorem toHom_comap (g : T' ⟶ T) (hg : g ≫ t = t') : (y.comap g hg).toHom = g ≫ y.toHom := by
  conv_lhs => rw [← y.ofHom_toHom, ofHom_comap, toHom_ofHom]

variable (M k) in
/-- On an affine scheme `Spec A` over `Spec R`, the locally free quotients of rank `k` in the
sense of `QuotientFamily` are the projective quotients of rank `k` of the `A`-module `A ⊗ M`. -/
def affineEquiv (A : Type u) [CommRing A] [Algebra R A] :
    QuotientFamily M k (specStr R A) ≃ Module.Grassmannian A (A ⊗[R] M) k where
  toFun y := y.pt A (𝟙 _) (Category.id_comp _)
  invFun N := ofHom (toSchemeHom N) (toSchemeHom_toSpec N)
  left_inv y := by
    have h : toSchemeHom (y.pt A (𝟙 _) (Category.id_comp _)) = y.toHom := by
      rw [← y.comp_toHom, Category.id_comp]
    exact (ofHom_congr h _ _).trans y.ofHom_toHom
  right_inv N := by
    apply toSchemeHom_injective
    exact (toSchemeHom_ptOf (toSchemeHom N) (toSchemeHom_toSpec N) A (𝟙 _)
      (Category.id_comp _)).trans (Category.id_comp _)

end QuotientFamily

open QuotientFamily

/-! ### Representability -/

/-- thSz9ZHDK9o-37118 (10:18:38) [prop] Over an affine base `S = Spec R`: the functor of locally
free quotients of rank `k` of `M_T`, for `T` over `S`, is representable, by a separated scheme (the
Grassmannian bundle of `M`), naturally in `T`. Partial: the base is affine. -/
@[buffalo "thSz9ZHDK9o-37118"]
theorem prop_37118_affine (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    (k : ℕ) :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of R)) (_ : IsSeparated p)
      (e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)),
        {h : T ⟶ P // h ≫ p = t} ≃ QuotientFamily M k t),
      ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (g : T' ⟶ T) (h : {h : T ⟶ P // h ≫ p = t}),
        e (g ≫ t) ⟨g ≫ h.val, by rw [Category.assoc, h.property]⟩ = (e t h).comap g rfl :=
  ⟨scheme R M k, toSpec R M k, inferInstance, fun t => homEquiv M k t,
    fun _ g h => (ofHom_comap h.val h.property g rfl).symm⟩

/-- thSz9ZHDK9o-28112 (7:48:32) [thm] Over an affine base `S = Spec R`: the functor `𝐏(M)` of
invertible quotients is representable by an `S`-scheme. Partial: the reduction of the case of an
arbitrary base to this one is not formalised. -/
@[buffalo "thSz9ZHDK9o-28112"]
theorem thm_28112_affine (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of R)) (_ : IsSeparated p)
      (e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)),
        {h : T ⟶ P // h ≫ p = t} ≃ QuotientFamily M 1 t),
      ∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (g : T' ⟶ T) (h : {h : T ⟶ P // h ≫ p = t}),
        e (g ≫ t) ⟨g ≫ h.val, by rw [Category.assoc, h.property]⟩ = (e t h).comap g rfl :=
  prop_37118_affine R M 1

/-- thSz9ZHDK9o-24233 (6:43:53) [thm] For every vector space `V` over a field `K`, without
finiteness hypothesis, the functor `𝐏(V)` of invertible quotients is representable by a scheme
over `K`, naturally in the scheme `T` over `K`; it is of finite type if `V` is finitely
generated. (On `T = Spec A`, the invertible quotients are those of the `A`-module `A ⊗ V`:
`QuotientFamily.affineEquiv`.) -/
@[buffalo "thSz9ZHDK9o-24233"]
theorem thm_24233 (K V : Type u) [Field K] [AddCommGroup V] [Module K V] :
    ∃ (P : Scheme.{u}) (p : P ⟶ Spec (.of K))
      (e : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of K)),
        {h : T ⟶ P // h ≫ p = t} ≃ QuotientFamily V 1 t),
      (∀ {T T' : Scheme.{u}} (t : T ⟶ Spec (.of K)) (g : T' ⟶ T) (h : {h : T ⟶ P // h ≫ p = t}),
        e (g ≫ t) ⟨g ≫ h.val, by rw [Category.assoc, h.property]⟩ = (e t h).comap g rfl) ∧
      (Module.Finite K V → LocallyOfFiniteType p ∧ QuasiCompact p) :=
  ⟨scheme K V 1, toSpec K V 1, fun t => homEquiv V 1 t,
    fun _ g h => (ofHom_comap h.val h.property g rfl).symm, fun _ => ⟨inferInstance, inferInstance⟩⟩

/-- Descent of locally free quotients along Zariski open covers. -/
theorem existsUnique_quotientFamily {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (𝒰 : T.OpenCover)
    (x : ∀ i, QuotientFamily M k (𝒰.f i ≫ t))
    (hx : ∀ i j, (x i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) rfl =
      (x j).comap (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc])) :
    ∃! y : QuotientFamily M k t, ∀ i, y.comap (𝒰.f i) rfl = x i := by
  have hinj : ∀ {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} {y z : QuotientFamily M k t},
      y.toHom = z.toHom → y = z := fun h => (homEquiv M k _).symm.injective (Subtype.ext h)
  let h : T ⟶ scheme R M k := 𝒰.glueMorphisms (fun i => (x i).toHom) fun i j => by
    rw [← toHom_comap _ _ rfl, hx, toHom_comap]
  have hι : ∀ i, 𝒰.f i ≫ h = (x i).toHom := 𝒰.ι_glueMorphisms _ _
  have hh : h ≫ toSpec R M k = t := by
    refine 𝒰.hom_ext _ _ fun i => ?_
    rw [← Category.assoc, hι, toHom_toSpec]
  refine ⟨ofHom h hh, fun i => hinj ?_, fun z hz => hinj ?_⟩
  · rw [toHom_comap, toHom_ofHom, hι]
  · rw [toHom_ofHom]
    refine 𝒰.hom_ext _ _ fun i => ?_
    rw [hι, ← toHom_comap _ _ rfl, hz]

/-- thSz9ZHDK9o-24492 (6:48:12) [prop] For a vector space `V`, `𝐏(V)` is the functor of invertible
quotients of the inverse image of `V` (on an affine scheme `Spec A`, those of `A ⊗ V`), and it is a
Zariski sheaf: invertible quotients given on an open cover of `T`, which agree on the
intersections, come from a unique invertible quotient on `T`. -/
@[buffalo "thSz9ZHDK9o-24492"]
theorem prop_24492 {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {T : Scheme.{u}}
    (t : T ⟶ Spec (.of K)) (𝒰 : T.OpenCover) (x : ∀ i, QuotientFamily V 1 (𝒰.f i ≫ t))
    (hx : ∀ i j, (x i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) rfl =
      (x j).comap (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc])) :
    ∃! y : QuotientFamily V 1 t, ∀ i, y.comap (𝒰.f i) rfl = x i :=
  existsUnique_quotientFamily t 𝒰 x hx

/-- thSz9ZHDK9o-28043 (7:47:23) [prop] For a module `M` over `R`, `𝐏(M)` is a Zariski sheaf on the
schemes over `Spec R`. Partial: the base is affine. -/
@[buffalo "thSz9ZHDK9o-28043"]
theorem prop_28043_affine {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (𝒰 : T.OpenCover)
    (x : ∀ i, QuotientFamily M 1 (𝒰.f i ≫ t))
    (hx : ∀ i j, (x i).comap (pullback.fst (𝒰.f i) (𝒰.f j)) rfl =
      (x j).comap (pullback.snd (𝒰.f i) (𝒰.f j)) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc])) :
    ∃! y : QuotientFamily M 1 t, ∀ i, y.comap (𝒰.f i) rfl = x i :=
  existsUnique_quotientFamily t 𝒰 x hx

variable (R M k) in
/-- thSz9ZHDK9o-29283 (8:08:03) [prop] The universal quotient on the Grassmannian bundle (for
`k = 1`, the universal invertible quotient `M_P → 𝒪_P(1)` on `P = 𝐏(M)`), corresponding to the
identity of `P`. Partial: the base is affine. -/
@[buffalo "thSz9ZHDK9o-29283"]
def universalQuotient : QuotientFamily M k (toSpec R M k) :=
  ofHom (𝟙 _) (Category.id_comp _)

/-- thSz9ZHDK9o-29412 (8:10:12) [prop] Every invertible quotient of `M_T` is the inverse image of
the universal quotient by a unique morphism `T ⟶ 𝐏(M)` over the base. Partial: the base is
affine. -/
@[buffalo "thSz9ZHDK9o-29412"]
theorem prop_29412_affine {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (y : QuotientFamily M k t) :
    ∃! h : T ⟶ scheme R M k, ∃ hh : h ≫ toSpec R M k = t,
      (universalQuotient R M k).comap h hh = y := by
  have key : ∀ (h : T ⟶ scheme R M k) (hh : h ≫ toSpec R M k = t),
      (universalQuotient R M k).comap h hh = ofHom h hh := by
    intro h hh
    rw [universalQuotient, ofHom_comap]
    congr 1
  refine ⟨y.toHom, ⟨y.toHom_toSpec, (key _ _).trans y.ofHom_toHom⟩, ?_⟩
  rintro h ⟨hh, rfl⟩
  rw [key, toHom_ofHom]

/-! ### The charts -/

/-- The morphism classifying `N` factors through the chart at `x` exactly when the images of the
`x i` form a basis of the quotient. -/
theorem factors_chartι_iff {A : Type u} [CommRing A] [Algebra R A] (x : Fin k → M)
    (N : Module.Grassmannian A (A ⊗[R] M) k) :
    Set.range (toSchemeHom N) ⊆ Set.range (chartι R x) ↔
      N ∈ chart A (fun i => (1 : A) ⊗ₜ[R] x i) := by
  constructor
  · intro h
    let c := IsOpenImmersion.lift (chartι R x) (toSchemeHom N) h
    have hc : c ≫ chartι R x = toSchemeHom N := IsOpenImmersion.lift_fac _ _ _
    obtain ⟨φ, hφ⟩ := Spec.map_surjective c
    have hφ' : ∀ r, φ.hom (algebraMap R _ r) = algebraMap R A r := by
      intro r
      have h1 : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R x))) =
          specStr R A := by
        rw [hφ, ← chartι_toSpec, reassoc_of% hc, toSchemeHom_toSpec]
      rw [← Spec.map_comp] at h1
      exact ConcreteCategory.congr_hom (Spec.map_injective h1) r
    let g : ChartAlgebra R x →ₐ[R] A := { φ.hom with commutes' := hφ' }
    have h2 : toSchemeHom N = toSchemeHom (chartHomEquiv R x A g).val := by
      rw [toSchemeHom_chartHomEquiv, ← hc, ← hφ]
      rfl
    rw [toSchemeHom_injective h2]
    exact (chartHomEquiv R x A g).property
  · intro h
    obtain ⟨g, hg⟩ := (chartHomEquiv R x A).surjective ⟨N, h⟩
    have h1 : N = (chartHomEquiv R x A g).val := by rw [hg]
    rw [h1, toSchemeHom_chartHomEquiv]
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩

theorem mem_range_chartι_iff {A : Type u} [CommRing A] [Algebra R A] (x : Fin k → M)
    (N : Module.Grassmannian A (A ⊗[R] M) k) (p : Spec (.of A)) :
    toSchemeHom N p ∈ Set.range (chartι R x) ↔
      ¬ chartLocus N (fun i => (1 : A) ⊗ₜ[R] x i) ≤ p.asIdeal := by
  have : p.asIdeal.IsPrime := p.isPrime
  let K := p.asIdeal.ResidueField
  let f : A →ₐ[R] K := IsScalarTower.toAlgHom R A K
  have hp : ∀ q : Spec (.of K), specHom f q = p := by
    intro q
    apply PrimeSpectrum.ext
    have h1 : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
    change Ideal.comap (algebraMap A K) q.asIdeal = _
    rw [h1]
    exact Ideal.ker_algebraMap_residueField p.asIdeal
  have h1 : Set.range (toSchemeHom (map f N)) = {toSchemeHom N p} := by
    rw [toSchemeHom_map]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact congrArg (toSchemeHom N) (hp q)
    · rintro rfl
      exact ⟨(⊥ : PrimeSpectrum K), congrArg (toSchemeHom N) (hp _)⟩
  rw [← Set.singleton_subset_iff, ← h1, factors_chartι_iff, map_mem_chart_iff]
  have h2 : ∀ I : Ideal A, I.map f.toRingHom = ⊤ ↔ ¬ I ≤ p.asIdeal := by
    intro I
    have hk := Ideal.ker_algebraMap_residueField p.asIdeal
    constructor
    · intro h h3
      have h4 : I.map f.toRingHom = ⊥ :=
        (Ideal.map_eq_bot_iff_le_ker (f := (f : A →+* K))).2 (h3.trans hk.ge)
      exact bot_ne_top (h4.symm.trans h)
    · intro h
      refine (Ideal.eq_bot_or_top _).resolve_left fun h4 => h ?_
      exact (Ideal.map_eq_bot_iff_le_ker (f := (f : A →+* K))).1 h4 |>.trans hk.le
  exact h2 _

/-- A morphism to the Grassmannian bundle factors through the chart at `x` exactly when, on every
affine scheme over the source, the images of the `x i` form a basis of the quotient. -/
theorem factors_chartι_iff_family {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (y : QuotientFamily M k t) (x : Fin k → M) :
    (∃ g, g ≫ chartι R x = y.toHom) ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T) (ha : a ≫ t = specStr R A),
        y.pt A a ha ∈ chart A (fun i => (1 : A) ⊗ₜ[R] x i) := by
  constructor
  · rintro ⟨g, hg⟩ A _ _ a ha
    rw [← factors_chartι_iff, ← y.comp_toHom, ← hg, ← Category.assoc]
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩
  · intro h
    refine ⟨IsOpenImmersion.lift (chartι R x) y.toHom ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨z, rfl⟩
    have aux : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T),
        a ≫ t = specStr R A → ∀ w, y.toHom (a w) ∈ Set.range (chartι R x) := by
      intro A _ _ a ha w
      have h1 := (factors_chartι_iff x _).2 (h A a ha)
      rw [← y.comp_toHom] at h1
      exact h1 ⟨w, Scheme.Hom.comp_apply _ _ w⟩
    obtain ⟨i, w, rfl⟩ := T.affineOpenCover.openCover.exists_eq z
    let a : Spec (T.affineOpenCover.X i) ⟶ T := T.affineOpenCover.f i
    exact @aux (T.affineOpenCover.X i) _ (Spec.preimage (a ≫ t)).hom.toAlgebra a
      (Spec.map_preimage _).symm w

/-- thSz9ZHDK9o-24821 (6:53:41) [prop] For every `e ∈ V`, `𝐏_e → 𝐏(V)` is an open immersion; `𝐏_e`
is the functor of the invertible quotients on which the image of `e` is a basis. -/
@[buffalo "thSz9ZHDK9o-24821"]
theorem prop_24821_scheme {K V : Type u} [Field K] [AddCommGroup V] [Module K V] (e : V) :
    IsOpenImmersion (chartι K fun _ : Fin 1 => e) ∧
      ∀ {T : Scheme.{u}} {t : T ⟶ Spec (.of K)} (y : QuotientFamily V 1 t),
        (∃ g, g ≫ chartι K (fun _ : Fin 1 => e) = y.toHom) ↔
          ∀ (A : Type u) [CommRing A] [Algebra K A] (a : Spec (.of A) ⟶ T)
            (ha : a ≫ t = specStr K A), Function.Bijective
              ((y.pt A a ha).toSubmodule.mkQ ∘ₗ Fintype.linearCombination A
                fun _ : Fin 1 => (1 : A) ⊗ₜ[K] e) :=
  ⟨inferInstance, fun y => (factors_chartι_iff_family y (fun _ : Fin 1 => e)).trans
    (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => mem_chart_iff)⟩

/-- thSz9ZHDK9o-25011 (6:56:51) [prop] If the `e_i` generate `V`, the open subschemes `𝐏_{e_i}`
cover `𝐏(V)`. -/
@[buffalo "thSz9ZHDK9o-25011"]
theorem prop_25011_scheme {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {ι : Type*}
    (e : ι → V) (he : Submodule.span K (Set.range e) = ⊤) (z : scheme K V 1) :
    ∃ i, z ∈ Set.range (chartι K fun _ : Fin 1 => e i) := by
  obtain ⟨y, hy⟩ := exists_mem_range_chartι_comp e he z
  refine ⟨y 0, ?_⟩
  have : (fun _ : Fin 1 => e (y 0)) = e ∘ y := by
    funext j
    rw [Subsingleton.elim j 0, Function.comp_apply]
  rw [this]
  exact hy

/-- thSz9ZHDK9o-28307 (7:51:47) [prop] and thSz9ZHDK9o-28503 (7:55:03) [prop] `P_e ⊂ 𝐏(M)`, the
functor of the invertible quotients of which the image of `e ∈ M` is a basis, is representable by
an open immersion; if the `e_i` generate `M`, the `P_{e_i}` cover `𝐏(M)`. Partial: the base is
affine. -/
@[buffalo "thSz9ZHDK9o-28307", buffalo "thSz9ZHDK9o-28503"]
theorem prop_28503_affine {ι : Type*} (e : ι → M) :
    (∀ i, IsOpenImmersion (chartι R fun _ : Fin 1 => e i)) ∧
    (∀ (i) {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (y : QuotientFamily M 1 t),
      (∃ g, g ≫ chartι R (fun _ : Fin 1 => e i) = y.toHom) ↔
        ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T)
          (ha : a ≫ t = specStr R A), Function.Bijective
            ((y.pt A a ha).toSubmodule.mkQ ∘ₗ Fintype.linearCombination A
              fun _ : Fin 1 => (1 : A) ⊗ₜ[R] e i)) ∧
    (Submodule.span R (Set.range e) = ⊤ →
      ∀ z : scheme R M 1, ∃ i, z ∈ Set.range (chartι R fun _ : Fin 1 => e i)) := by
  refine ⟨fun _ => inferInstance, fun i _ _ y =>
    (factors_chartι_iff_family y (fun _ : Fin 1 => e i)).trans (forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        mem_chart_iff), fun he z => ?_⟩
  obtain ⟨y, hy⟩ := exists_mem_range_chartι_comp e he z
  refine ⟨y 0, ?_⟩
  have : (fun _ : Fin 1 => e (y 0)) = e ∘ y := by
    funext j
    rw [Subsingleton.elim j 0, Function.comp_apply]
  rw [this]
  exact hy

/-! ### Base change, fibres, properness -/

/-- thSz9ZHDK9o-32186 (8:56:26) [prop] For an `R`-algebra `R'`, `𝐏(M) ×_S S' = 𝐏(M_{S'})`,
`S = Spec R`, `S' = Spec R'` (and the same for the Grassmannian bundles). Partial: the schemes `S`
and `S'` are affine. -/
@[buffalo "thSz9ZHDK9o-32186"]
theorem prop_32186_affine (R R' M : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup M] [Module R M] (k : ℕ) :
    IsPullback (baseChangeHom R R' M k) (toSpec R' (R' ⊗[R] M) k) (toSpec R M k)
      (specStr R R') :=
  isPullback_baseChangeHom R R' M k

/-- thSz9ZHDK9o-32506 (9:01:46) [prop] The fibre of `𝐏(M)` at a point `s` of `Spec R` is the
projective space of the `κ(s)`-vector space `κ(s) ⊗ M`. Partial: the base is affine. (`κ(s) ⊗ M`
is `M_s / 𝔪_s M_s`: `prop_32506`.) -/
@[buffalo "thSz9ZHDK9o-32506"]
theorem prop_32506_affine (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    (s : PrimeSpectrum R) :
    IsPullback (baseChangeHom R s.asIdeal.ResidueField M 1)
      (toSpec s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[R] M) 1) (toSpec R M 1)
      (specStr R s.asIdeal.ResidueField) :=
  isPullback_baseChangeHom R s.asIdeal.ResidueField M 1

/-- thSz9ZHDK9o-32636 (9:03:56) [prop] If `M` is finitely generated and `X` separated over
`S = Spec R`, every `S`-morphism `𝐏(M) ⟶ X` has a closed image: `𝐏(M)` is proper over `S`.
Partial: the base is affine. -/
@[buffalo "thSz9ZHDK9o-32636"]
theorem prop_32636_affine [Module.Finite R M] {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    [IsSeparated p] (h : scheme R M 1 ⟶ X) (hh : h ≫ p = toSpec R M 1) :
    IsProper (toSpec R M 1) ∧ IsClosed (Set.range h) := by
  refine ⟨inferInstance, ?_⟩
  have h1 : IsProper (h ≫ p) := hh ▸ inferInstance
  have : IsProper h := IsProper.of_comp h p
  exact h.isClosedMap.isClosed_range

/-! ### Functoriality in the module -/

/-- Two points of the Grassmannian, one contained in the other, are equal. -/
theorem grassmannian_eq_of_le {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    {N N' : Module.Grassmannian A P k} (h : N.toSubmodule ≤ N'.toSubmodule) : N = N' := by
  refine Module.Grassmannian.ext (h.antisymm fun x hx => ?_)
  let φ : P ⧸ N.toSubmodule →ₗ[A] P ⧸ N'.toSubmodule := Submodule.factor h
  have hφ : Function.Bijective φ := by
    refine Module.bijective_of_surjective_of_rankAtStalk_eq (Submodule.factor_surjective h) ?_
    intro m _
    rw [N.rankAtStalk_eq, N'.rankAtStalk_eq]
  refine (Submodule.Quotient.mk_eq_zero _).1 (hφ.1 ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 hx

variable {N : Type u} [AddCommGroup N] [Module R N] (v : M →ₗ[R] N)

/-- The composite `M_A → N_A → L` with a quotient `L` of `N_A` is surjective. -/
def IsGeneratedBy {A : Type u} [CommRing A] [Algebra R A]
    (L : Module.Grassmannian A (A ⊗[R] N) k) : Prop :=
  L.toSubmodule ⊔ LinearMap.range (v.baseChange A) = ⊤

theorem isGeneratedBy_iff {A : Type u} [CommRing A] [Algebra R A]
    (L : Module.Grassmannian A (A ⊗[R] N) k) :
    IsGeneratedBy v L ↔ Function.Surjective (L.toSubmodule.mkQ ∘ₗ v.baseChange A) := by
  rw [IsGeneratedBy, ← Submodule.map_mkQ_eq_top, ← LinearMap.range_comp, LinearMap.range_eq_top]

variable {v} in
theorem IsGeneratedBy.map {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    {L : Module.Grassmannian A (A ⊗[R] N) k} (hL : IsGeneratedBy v L) (f : A →ₐ[R] B) :
    IsGeneratedBy v (map f L) := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul b n =>
    have h1 : (1 : A) ⊗ₜ[R] n ∈ L.toSubmodule ⊔ LinearMap.range (v.baseChange A) := by
      rw [hL]
      trivial
    obtain ⟨l, hl, _, ⟨m, rfl⟩, h2⟩ := Submodule.mem_sup.1 h1
    have h3 : (b ⊗ₜ[R] n : B ⊗[R] N) = b • f.toLinearMap.rTensor N ((1 : A) ⊗ₜ[R] n) := by
      simp [TensorProduct.smul_tmul']
    have h4 : f.toLinearMap.rTensor N (v.baseChange A m) =
        v.baseChange B (f.toLinearMap.rTensor M m) := by
      clear h2
      induction m using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a m => simp
    rw [h3, ← h2, map_add, h4, smul_add]
    exact add_mem
      ((le_sup_left : (Module.Grassmannian.map f L).toSubmodule ≤ _)
        (Submodule.smul_mem _ _ (rTensor_mem_map f hl)))
      ((le_sup_right : LinearMap.range (v.baseChange B) ≤ _)
        (Submodule.smul_mem _ _ ⟨_, rfl⟩))

/-- The quotient `M_A → N_A → L` of `M_A` defined by a quotient `L` of `N_A` generated by `M`. -/
def comapPoint {A : Type u} [CommRing A] [Algebra R A] (L : Module.Grassmannian A (A ⊗[R] N) k)
    (hL : IsGeneratedBy v L) : Module.Grassmannian A (A ⊗[R] M) k :=
  ofSurjective (L.toSubmodule.mkQ ∘ₗ v.baseChange A) ((isGeneratedBy_iff v L).1 hL)
    L.rankAtStalk_eq

theorem mem_comapPoint {A : Type u} [CommRing A] [Algebra R A]
    {L : Module.Grassmannian A (A ⊗[R] N) k} {hL : IsGeneratedBy v L} {z : A ⊗[R] M} :
    z ∈ (comapPoint v L hL).toSubmodule ↔ v.baseChange A z ∈ L.toSubmodule := by
  rw [comapPoint, toSubmodule_ofSurjective, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem map_comapPoint {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (L : Module.Grassmannian A (A ⊗[R] N) k) (hL : IsGeneratedBy v L) (f : A →ₐ[R] B) :
    map f (comapPoint v L hL) = comapPoint v (map f L) (hL.map f) := by
  refine grassmannian_eq_of_le ?_
  rw [map_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := rTensor_mem_map f ((mem_comapPoint v).1 hz)
  refine (mem_comapPoint v).2 ?_
  have h4 : f.toLinearMap.rTensor N (v.baseChange A z) =
      v.baseChange B (f.toLinearMap.rTensor M z) := by
    clear hz h1
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a m => simp
  rw [← h4]
  exact h1

variable (k) in
/-- The open subset of the Grassmannian bundle of `N` over which the quotient is generated by
`M`: the union of the charts at the families `v (x i)`. -/
def generatedLocus : (scheme R N k).Opens :=
  ⨆ x : Fin k → M, (chartι R (v ∘ x)).opensRange

theorem range_subset_generatedLocus_iff {A : Type u} [CommRing A] [Algebra R A]
    (L : Module.Grassmannian A (A ⊗[R] N) k) :
    Set.range (toSchemeHom L) ⊆ (generatedLocus k v : Set (scheme R N k)) ↔
      IsGeneratedBy v L := by
  have h1 : ∀ p : Spec (.of A), toSchemeHom L p ∈ generatedLocus k v ↔
      ∃ x : Fin k → M, ¬ chartLocus L (fun i => (1 : A) ⊗ₜ[R] v (x i)) ≤ p.asIdeal := by
    intro p
    rw [generatedLocus, TopologicalSpace.Opens.mem_iSup]
    exact exists_congr fun x => mem_range_chartι_iff (v ∘ x) L p
  have h2 : Submodule.span A (Set.range fun m : M => (1 : A) ⊗ₜ[R] v m) =
      LinearMap.range (v.baseChange A) := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨m, rfl⟩
      exact ⟨1 ⊗ₜ m, by simp⟩
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add x y hx hy =>
        rw [map_add]
        exact add_mem hx hy
      | tmul a m =>
        have : v.baseChange A (a ⊗ₜ m) = a • (1 : A) ⊗ₜ[R] v m := by
          simp [TensorProduct.smul_tmul']
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  constructor
  · intro h
    have hsup : ⨆ x : Fin k → M, chartLocus L (fun i => (1 : A) ⊗ₜ[R] v (x i)) = ⊤ := by
      by_contra hne
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
      obtain ⟨x, hx⟩ := (h1 ⟨m, hm.isPrime⟩).1 (h ⟨_, rfl⟩)
      exact hx ((le_iSup (fun x : Fin k → M =>
        chartLocus L (fun i => (1 : A) ⊗ₜ[R] v (x i))) x).trans hle)
    -- the chart loci annihilate the cokernel
    let I := L.toSubmodule ⊔ LinearMap.range (v.baseChange A)
    have hann : ∀ x : Fin k → M, chartLocus L (fun i => (1 : A) ⊗ₜ[R] v (x i)) ≤
        Module.annihilator A ((A ⊗[R] N) ⧸ I) := by
      intro x a ha
      have h3 := TauCeti.fittingIdeal_zero_le_annihilator ((chartLocus_def _ _).le ha)
      rw [Module.mem_annihilator] at h3 ⊢
      intro z
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have h4 := h3 (Submodule.Quotient.mk (Submodule.Quotient.mk n))
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        ← Submodule.Quotient.mk_smul, Set.range_comp, ← Submodule.map_span] at h4
      obtain ⟨w, hw, hwn⟩ := h4
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have h5 : a • n - w ∈ L.toSubmodule := (Submodule.Quotient.eq _).1 hwn.symm
      have h6 : w ∈ LinearMap.range (v.baseChange A) := by
        rw [← h2]
        refine Submodule.span_mono ?_ hw
        rintro _ ⟨i, rfl⟩
        exact ⟨x i, rfl⟩
      have h7 : a • n = (a • n - w) + w := (sub_add_cancel _ _).symm
      rw [h7]
      exact add_mem (le_sup_left (α := Submodule A (A ⊗[R] N)) h5)
        (le_sup_right (α := Submodule A (A ⊗[R] N)) h6)
    have h8 : Module.annihilator A ((A ⊗[R] N) ⧸ I) = ⊤ :=
      eq_top_iff.2 (hsup.ge.trans (iSup_le hann))
    rw [Module.annihilator_eq_top_iff] at h8
    exact Submodule.Quotient.subsingleton_iff.1 h8
  · rintro h _ ⟨p, rfl⟩
    refine (h1 p).2 ?_
    by_contra hne
    push Not at hne
    refine p.isPrime.ne_top (eq_top_iff.2 ?_)
    rw [← iSup_chartLocus_eq_top L (fun m : M => (1 : A) ⊗ₜ[R] v m) (by rw [h2]; exact h)]
    exact iSup_le hne

/-- The locally free quotients of `M_T` defined by the quotients of `N_T` generated by `M`. -/
def comapFamily {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (y : QuotientFamily N k t)
    (hy : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ T)
      (ha : a ≫ t = specStr R A), IsGeneratedBy v (y.pt A a ha)) : QuotientFamily M k t where
  pt A _ _ a ha := comapPoint v (y.pt A a ha) (hy A a ha)
  map_pt A B _ _ _ _ f a ha hb := by
    rw [map_comapPoint]
    congr 1
    exact y.map_pt A B f a ha hb

/-- thSz9ZHDK9o-33023 (9:10:23) [prop] For an arbitrary homomorphism `v : M → N` there are an open
set `U ⊂ 𝐏(N)`, such that a morphism `T ⟶ 𝐏(N)` factors through `U` if and only if `M_T → L` is
surjective for the invertible quotient `L` of `N_T` that it defines, and a morphism `U ⟶ 𝐏(M)`,
given by `L ↦ (M_T → L)`. Partial: the base is affine. -/
@[buffalo "thSz9ZHDK9o-33023"]
theorem prop_33023_affine :
    ∃ (U : (scheme R N k).Opens) (g : U.toScheme ⟶ scheme R M k),
      g ≫ toSpec R M k = U.ι ≫ toSpec R N k ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (L : Module.Grassmannian A (A ⊗[R] N) k),
        (Set.range (toSchemeHom L) ⊆ (U : Set (scheme R N k)) ↔
          Function.Surjective (L.toSubmodule.mkQ ∘ₗ v.baseChange A)) ∧
        ∀ (hL : IsGeneratedBy v L) (a : Spec (.of A) ⟶ U.toScheme), a ≫ U.ι = toSchemeHom L →
          a ≫ g = toSchemeHom (comapPoint v L hL) := by
  let U := generatedLocus k v
  let y : QuotientFamily N k (U.ι ≫ toSpec R N k) := ofHom U.ι rfl
  have hy : ∀ (A : Type u) [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ U.toScheme)
      (ha : a ≫ U.ι ≫ toSpec R N k = specStr R A), IsGeneratedBy v (y.pt A a ha) := by
    intro A _ _ a ha
    rw [← range_subset_generatedLocus_iff]
    have h1 : toSchemeHom (y.pt A a ha) = a ≫ U.ι := toSchemeHom_ptOf U.ι rfl A a ha
    rw [h1]
    rintro _ ⟨z, rfl⟩
    exact (congrArg (· ∈ U) (Scheme.Hom.comp_apply a U.ι z)).mpr (a z).property
  refine ⟨U, (comapFamily v y hy).toHom, toHom_toSpec _, fun A _ _ L => ⟨?_, ?_⟩⟩
  · rw [range_subset_generatedLocus_iff, isGeneratedBy_iff]
  · intro hL a ha
    have h1 : a ≫ U.ι ≫ toSpec R N k = specStr R A := by
      rw [← Category.assoc, ha, toSchemeHom_toSpec]
    rw [comp_toHom _ A a h1]
    have h2 : y.pt A a h1 = L :=
      toSchemeHom_injective ((toSchemeHom_ptOf U.ι rfl A a h1).trans ha)
    change toSchemeHom (comapPoint v (y.pt A a h1) (hy A a h1)) = _
    congr 1
    refine Module.Grassmannian.ext (Submodule.ext fun z => ?_)
    rw [mem_comapPoint, mem_comapPoint, h2]

section Surjective

variable {v} (hv : Function.Surjective v)

include hv in
theorem isGeneratedBy_of_surjective {A : Type u} [CommRing A] [Algebra R A]
    (L : Module.Grassmannian A (A ⊗[R] N) k) : IsGeneratedBy v L := by
  rw [IsGeneratedBy, LinearMap.range_eq_top.2 (LinearMap.baseChange_surjective A hv), sup_top_eq]

variable (k) in
/-- The morphism `𝐏(N) ⟶ 𝐏(M)` defined by an epimorphism `M → N` (and the same for the
Grassmannian bundles). -/
def bundleMap : scheme R N k ⟶ scheme R M k :=
  (comapFamily v (universalQuotient R N k) fun _ _ _ _ _ => isGeneratedBy_of_surjective hv _).toHom

theorem toSchemeHom_bundleMap {A : Type u} [CommRing A] [Algebra R A]
    (L : Module.Grassmannian A (A ⊗[R] N) k) :
    toSchemeHom L ≫ bundleMap k hv =
      toSchemeHom (comapPoint v L (isGeneratedBy_of_surjective hv L)) := by
  rw [bundleMap, comp_toHom _ A _ (toSchemeHom_toSpec L)]
  have h2 : (universalQuotient R N k).pt A (toSchemeHom L) (toSchemeHom_toSpec L) = L :=
    toSchemeHom_injective ((toSchemeHom_ptOf (𝟙 _) (Category.id_comp (toSpec R N k)) A
      (toSchemeHom L) (toSchemeHom_toSpec L)).trans (Category.comp_id _))
  change toSchemeHom (comapPoint v
    ((universalQuotient R N k).pt A (toSchemeHom L) (toSchemeHom_toSpec L))
      (isGeneratedBy_of_surjective hv _)) = _
  congr 1
  refine Module.Grassmannian.ext (Submodule.ext fun z => ?_)
  rw [mem_comapPoint, mem_comapPoint, h2]

variable (v) in
/-- The homomorphism of the coordinate rings of the charts at `x` and `v ∘ x`. -/
def chartMap (x : Fin k → M) : ChartAlgebra R x →ₐ[R] ChartAlgebra R (v ∘ x) :=
  (ChartAlgebra.homEquiv R x).symm ⟨ChartAlgebra.universalLinearMap R (v ∘ x) ∘ₗ v, fun i => by
    rw [LinearMap.comp_apply]
    exact ChartAlgebra.universalLinearMap_apply_self R (v ∘ x) i⟩

theorem chartMap_universal (x : Fin k → M) (m : M) (j : Fin k) :
    chartMap v x (ChartAlgebra.universalLinearMap R x m j) =
      ChartAlgebra.universalLinearMap R (v ∘ x) (v m) j :=
  ChartAlgebra.homEquiv_symm_apply_universalLinearMap _ _ _ _ _

include hv in
theorem chartMap_surjective (x : Fin k → M) : Function.Surjective (chartMap (R := R) v x) := by
  let C := ChartAlgebra R (v ∘ x)
  let S : Subalgebra R C := (chartMap (R := R) v x).range
  have hS : ∀ n j, ChartAlgebra.universalLinearMap R (v ∘ x) n j ∈ S := by
    intro n j
    obtain ⟨m, rfl⟩ := hv n
    exact ⟨ChartAlgebra.universalLinearMap R x m j, chartMap_universal x m j⟩
  let ψ : N →ₗ[R] Fin k → S := LinearMap.pi fun j =>
    (LinearMap.proj j ∘ₗ ChartAlgebra.universalLinearMap R (v ∘ x)).codRestrict
      (Subalgebra.toSubmodule S) fun n => hS n j
  have hψ : ∀ i, ψ ((v ∘ x) i) = Pi.single i 1 := by
    intro i
    funext j
    refine Subtype.ext ?_
    refine (congrFun (ChartAlgebra.universalLinearMap_apply_self R (v ∘ x) i) j).trans ?_
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      rfl
  let g : C →ₐ[R] S := (ChartAlgebra.homEquiv R (v ∘ x)).symm ⟨ψ, hψ⟩
  have hg : S.val.comp g = AlgHom.id R C := ChartAlgebra.hom_ext R (v ∘ x) fun n j =>
    congrArg Subtype.val
      (ChartAlgebra.homEquiv_symm_apply_universalLinearMap R (v ∘ x) ⟨ψ, hψ⟩ n j)
  intro a
  obtain ⟨b, hb⟩ := (g a).property
  exact ⟨b, hb.trans (DFunLike.congr_fun hg a)⟩

theorem chartι_bundleMap (x : Fin k → M) :
    chartι R (v ∘ x) ≫ bundleMap k hv = specHom (chartMap (R := R) v x) ≫ chartι R x := by
  let L := (chartHomEquiv R (v ∘ x) _ (AlgHom.id R (ChartAlgebra R (v ∘ x)))).val
  have hL : toSchemeHom L = chartι R (v ∘ x) := by
    refine (toSchemeHom_chartHomEquiv _ _).trans ?_
    refine Eq.trans ?_ (Category.id_comp _)
    congr 1
    exact Spec.map_id _
  rw [← hL, toSchemeHom_bundleMap]
  refine Eq.trans (congrArg toSchemeHom ?_) (toSchemeHom_chartHomEquiv x (chartMap (R := R) v x))
  refine Module.Grassmannian.ext (Submodule.ext fun z => ?_)
  rw [mem_comapPoint, toSubmodule_chartHomEquiv_apply, toSubmodule_chartHomEquiv_apply,
    LinearMap.mem_ker, LinearMap.mem_ker]
  refine Eq.congr_left ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    ext j
    simp [chartMap_universal]

/-- Over the chart at `x`, the morphism `𝐏(N) ⟶ 𝐏(M)` is the morphism of the charts. -/
theorem isPullback_bundleMap (x : Fin k → M) :
    IsPullback (chartι R (v ∘ x)) (specHom (chartMap (R := R) v x)) (bundleMap k hv)
      (chartι R x) := by
  refine Scheme.isPullback_of_forall_spec (chartι_bundleMap hv x) fun A a b hab => ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (a ≫ toSpec R N k)
  let _ : Algebra R A := φ.hom.toAlgebra
  obtain ⟨L, hL⟩ := exists_toSchemeHom_eq (A := A) a hφ.symm
  have h1 : comapPoint v L (isGeneratedBy_of_surjective hv L) ∈
      chart A (fun i => (1 : A) ⊗ₜ[R] x i) := by
    rw [← factors_chartι_iff, ← toSchemeHom_bundleMap, hL]
    refine (congrArg (fun f : Spec A ⟶ scheme R M k => Set.range f) hab).trans_subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ z).symm⟩
  have h2 : L ∈ chart A (fun i => (1 : A) ⊗ₜ[R] (v ∘ x) i) := by
    rw [mem_chart_iff_sup_eq_top] at h1 ⊢
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, rfl⟩ := LinearMap.baseChange_surjective A hv z
    have h3 : w ∈ (comapPoint v L (isGeneratedBy_of_surjective hv L)).toSubmodule ⊔
        Submodule.span A (Set.range fun i => (1 : A) ⊗ₜ[R] x i) := h1 ▸ Submodule.mem_top
    obtain ⟨l, hl, s, hs, rfl⟩ := Submodule.mem_sup.1 h3
    rw [map_add]
    refine add_mem (le_sup_left (α := Submodule A (A ⊗[R] N)) ((mem_comapPoint v).1 hl))
      (le_sup_right (α := Submodule A (A ⊗[R] N)) ?_)
    have h4 := Submodule.mem_map_of_mem (f := v.baseChange A) hs
    rw [Submodule.map_span, ← Set.range_comp] at h4
    exact h4
  have h3 := (factors_chartι_iff (v ∘ x) L).2 h2
  rw [hL] at h3
  let c := IsOpenImmersion.lift (chartι R (v ∘ x)) a h3
  have hc : c ≫ chartι R (v ∘ x) = a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨c, ⟨hc, ?_⟩, fun d hd => ?_⟩
  · rw [← cancel_mono (chartι R x), Category.assoc, ← chartι_bundleMap hv, ← Category.assoc, hc,
      hab]
  · rw [← cancel_mono (chartι R (v ∘ x)), hc, hd.1]

/-- thSz9ZHDK9o-32959 (9:09:19) [prop] An epimorphism `M → N` defines a closed immersion
`𝐏(N) ⟶ 𝐏(M)` over the base, sending a quotient `L` of `N_T` to the quotient `M_T → N_T → L` (and
the same for the Grassmannian bundles). Partial: the base is affine. -/
@[buffalo "thSz9ZHDK9o-32959"]
theorem prop_32959_affine :
    IsClosedImmersion (bundleMap k hv) ∧ bundleMap k hv ≫ toSpec R M k = toSpec R N k ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (L : Module.Grassmannian A (A ⊗[R] N) k),
        toSchemeHom L ≫ bundleMap k hv =
          toSchemeHom (comapPoint v L (isGeneratedBy_of_surjective hv L)) := by
  refine ⟨?_, toHom_toSpec _, fun A _ _ L => toSchemeHom_bundleMap hv L⟩
  let 𝒰 : (scheme R M k).OpenCover := Scheme.Cover.mkOfCovers (Fin k → M) _
    (fun x => chartι R x) fun z => chartι_jointly_surjective z
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒰 fun x => ?_
  have h1 := isPullback_bundleMap (R := R) hv (x : Fin k → M)
  have h2 : IsClosedImmersion (specHom (chartMap (R := R) v (x : Fin k → M))) :=
    IsClosedImmersion.spec_of_surjective _ (chartMap_surjective hv x)
  have h3 : h1.isoPullback.inv ≫ specHom (chartMap (R := R) v (x : Fin k → M)) =
      pullback.snd (bundleMap k hv) (chartι R (x : Fin k → M)) := h1.isoPullback_inv_snd
  change IsClosedImmersion (pullback.snd (bundleMap k hv) (chartι R (x : Fin k → M)))
  rw [← h3]
  infer_instance

end Surjective

/-- thSz9ZHDK9o-33086 (9:11:26) [ex] `𝐏(0) = ∅` and `𝐏(𝒪_S) = S`, for `S = Spec R`. Partial: the
base is affine, and the identification of `𝐏(𝒪_S²)` with the projective line is not
formalised. -/
@[buffalo "thSz9ZHDK9o-33086"]
theorem ex_33086_scheme (R : Type u) [CommRing R] :
    IsEmpty (scheme R PUnit.{u + 1} 1) ∧ IsIso (toSpec R R 1) := by
  constructor
  · refine ⟨fun z => ?_⟩
    obtain ⟨x, p, -⟩ := chartι_jointly_surjective z
    have h1 := ChartAlgebra.universalLinearMap_apply_self R x 0
    rw [show x 0 = 0 from Subsingleton.elim _ _, map_zero] at h1
    have h2 : (0 : ChartAlgebra R x) = 1 := by
      have := congrFun h1 0
      rwa [Pi.single_eq_same] at this
    refine p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h3 : (1 : ChartAlgebra R x) ∈ p.asIdeal := h2 ▸ p.asIdeal.zero_mem
    exact h3
  · have hbot : ∀ (A : Type u) [CommRing A] [Algebra R A]
        (N N' : Module.Grassmannian A (A ⊗[R] R) 1), N = N' := by
      have key : ∀ (A : Type u) [CommRing A] [Algebra R A]
          (N : Module.Grassmannian A (A ⊗[R] R) 1), N.toSubmodule = ⊥ := by
        intro A _ _ N
        have h1 : Function.Bijective N.toSubmodule.mkQ := by
          have : Module.Projective A (A ⊗[R] R) :=
            Module.Projective.of_equiv (AlgebraTensorModule.rid R A A).symm
          refine Module.bijective_of_surjective_of_rankAtStalk_eq
            (Submodule.mkQ_surjective _) fun m _ => ?_
          rw [N.rankAtStalk_eq, Module.rankAtStalk_eq_of_equiv (AlgebraTensorModule.rid R A A)]
          have : Nontrivial A := nontrivial_of_ne 0 1 fun h =>
            Ideal.IsMaximal.ne_top ‹m.IsMaximal› ((Ideal.eq_top_iff_one _).2 (h ▸ m.zero_mem))
          rw [Module.rankAtStalk_self]
          rfl
        rw [← Submodule.ker_mkQ N.toSubmodule]
        exact LinearMap.ker_eq_bot.2 h1.1
      exact fun A _ _ N N' => Module.Grassmannian.ext ((key A N).trans (key A N').symm)
    let L : Module.Grassmannian R (R ⊗[R] R) 1 :=
      ofSurjective ((TensorProduct.lid R R).trans
        (LinearEquiv.funUnique (Fin 1) R R).symm).toLinearMap (LinearEquiv.surjective _)
        (Module.rankAtStalk_fin_fun 1)
    refine ⟨toSchemeHom L, ?_, ?_⟩
    · refine hom_ext_over (toSpec R R 1) fun A _ _ a ha => ?_
      obtain ⟨N, rfl⟩ := exists_toSchemeHom_eq a ha
      obtain ⟨N', hN'⟩ := exists_toSchemeHom_eq
        (toSchemeHom N ≫ toSpec R R 1 ≫ toSchemeHom L) (by
          have h3 : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _ := Spec.map_id _
          rw [Category.assoc, Category.assoc, toSchemeHom_toSpec, h3, Category.comp_id, ha])
      rw [← hN', hbot A N' N, Category.comp_id]
    · rw [toSchemeHom_toSpec]
      exact Spec.map_id _

end

end Buffalo.AG.Part05
