/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart05k
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: properties of projective bundles over an arbitrary base

For a quasi-coherent module `𝓜` on a scheme `S`: the projective bundle `𝐏(𝓜)` commutes with base
change; its fibre at a point is the projective space of the fibre of `𝓜`; it is proper for `𝓜` of
finite type; global sections `e` of `𝓜` define open subschemes `P_e`, which cover `𝐏(𝓜)` if the
sections generate `𝓜`; an epimorphism `𝓜 → 𝓝` defines a closed immersion `𝐏(𝓝) ⟶ 𝐏(𝓜)`, and an
arbitrary homomorphism a morphism defined on an open subset of `𝐏(𝓝)`.

## Implementation notes

Quasi-coherent modules and their locally free quotients are described by their sections on the
affine schemes over the base (`QCoh`, `QFam`, `AGPart05k`). The statements are deduced from the
affine case (`AGPart05e`).

## References

* the Buffalo lectures on algebraic geometry (1973), 21 June 1973, video `thSz9ZHDK9o`,
  7:51:47–9:11:26 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian

universe u

namespace Buffalo.AG.Part05

noncomputable section

variable {S : Scheme.{u}} {𝓜 : QCoh S} {k : ℕ}

/-! ### Base change -/

/-- A scheme `P'` over `S'` whose points are, functorially, the quotients of the inverse images of
`𝓜` is the base change of the Grassmannian bundle. -/
theorem exists_isPullback_bundle {S' P' : Scheme.{u}} (g : S' ⟶ S) (p' : P' ⟶ S')
    (e : ∀ {T : Scheme.{u}} (t : T ⟶ S'), {h : T ⟶ P' // h ≫ p' = t} ≃ QFam 𝓜 k (t ≫ g))
    (he : ∀ {T T' : Scheme.{u}} (t : T ⟶ S') (t' : T' ⟶ S') (q : T' ⟶ T) (hq : q ≫ t = t')
      (h : T ⟶ P') (hh : h ≫ p' = t) (hh' : (q ≫ h) ≫ p' = t'),
        e t' ⟨q ≫ h, hh'⟩ = (e t ⟨h, hh⟩).comap q (by rw [← Category.assoc, hq])) :
    ∃ c : P' ⟶ (bundle 𝓜 k).left, IsPullback c p' (bundle 𝓜 k).hom g ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ S') (h : T ⟶ P') (hh : h ≫ p' = t)
        (hc : (h ≫ c) ≫ (bundle 𝓜 k).hom = t ≫ g),
          bundleEquiv 𝓜 k (t ≫ g) ⟨h ≫ c, hc⟩ = e t ⟨h, hh⟩ := by
  let c₀ := (bundleEquiv 𝓜 k (p' ≫ g)).symm (e p' ⟨𝟙 P', Category.id_comp _⟩)
  let c : P' ⟶ (bundle 𝓜 k).left := c₀.val
  have hc₀ : c ≫ (bundle 𝓜 k).hom = p' ≫ g := c₀.property
  have key : ∀ {T : Scheme.{u}} (t : T ⟶ S') (h : T ⟶ P') (hh : h ≫ p' = t)
      (hc : (h ≫ c) ≫ (bundle 𝓜 k).hom = t ≫ g),
        bundleEquiv 𝓜 k (t ≫ g) ⟨h ≫ c, hc⟩ = e t ⟨h, hh⟩ := by
    intro T t h hh hc
    have h1 : h ≫ p' ≫ g = t ≫ g := by rw [← Category.assoc, hh]
    rw [bundleEquiv_comp (p' ≫ g) h (t ≫ g) h1 c hc₀ hc]
    have h2 : bundleEquiv 𝓜 k (p' ≫ g) ⟨c, hc₀⟩ = e p' ⟨𝟙 P', Category.id_comp _⟩ :=
      (bundleEquiv 𝓜 k (p' ≫ g)).apply_symm_apply _
    have h3 : (h ≫ 𝟙 P') ≫ p' = t := by rw [Category.comp_id, hh]
    rw [h2, ← he p' t h hh (𝟙 P') (Category.id_comp _) h3]
    exact congrArg (e t) (Subtype.ext (Category.comp_id h))
  refine ⟨c, Scheme.isPullback_of_forall_spec hc₀ fun A a b hab => ?_, key⟩
  obtain ⟨⟨d, hd⟩, hd'⟩ := (e b).surjective (bundleEquiv 𝓜 k (b ≫ g) ⟨a, hab⟩)
  have hdc : (d ≫ c) ≫ (bundle 𝓜 k).hom = b ≫ g := by
    rw [Category.assoc, hc₀, ← Category.assoc, hd]
  refine ⟨d, ⟨?_, hd⟩, ?_⟩
  · have h1 := (key b d hd hdc).trans hd'
    exact congrArg Subtype.val ((bundleEquiv 𝓜 k (b ≫ g)).injective h1)
  · rintro d' ⟨rfl, hd''⟩
    have h1 := key b d' hd'' hab
    exact congrArg Subtype.val ((e b).injective (h1.symm.trans hd'.symm))

/-- The functor of points of the Grassmannian bundle over an affine scheme over `S`. -/
def affinePointsEquiv {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) {T : Scheme.{u}}
    (t : T ⟶ Spec (.of R)) :
    {h : T ⟶ scheme R (𝓜.obj R f) k // h ≫ toSpec R (𝓜.obj R f) k = t} ≃ QFam 𝓜 k (t ≫ f) :=
  (QuotientFamily.homEquiv (𝓜.obj R f) k t).trans (familyEquiv (t := t ≫ f) f t rfl).symm

theorem affinePointsEquiv_comp {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S)
    {T T' : Scheme.{u}} (t : T ⟶ Spec (.of R)) (t' : T' ⟶ Spec (.of R)) (q : T' ⟶ T)
    (hq : q ≫ t = t') (h : T ⟶ scheme R (𝓜.obj R f) k) (hh : h ≫ toSpec R (𝓜.obj R f) k = t)
    (hh' : (q ≫ h) ≫ toSpec R (𝓜.obj R f) k = t') :
    affinePointsEquiv f t' ⟨q ≫ h, hh'⟩ =
      (affinePointsEquiv f t ⟨h, hh⟩).comap q (by rw [← Category.assoc, hq]) := by
  refine (familyEquiv (t := t' ≫ f) f t' rfl).injective ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine Eq.trans ?_ (familyEquiv_comap (t := t ≫ f) f t rfl _ q (by
    rw [← Category.assoc, hq]) t' rfl hq).symm
  refine Eq.trans ?_ (congrArg (fun w => QuotientFamily.comap w q hq)
    (Equiv.apply_symm_apply _ _)).symm
  exact (QuotientFamily.ofHom_comap h hh q hq).symm

variable (𝓜 k) in
/-- Over an affine scheme `Spec R ⟶ S`, the Grassmannian bundle of `𝓜` is that of the `R`-module
`𝓜(Spec R)`. -/
theorem exists_chart {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) :
    ∃ c : scheme R (𝓜.obj R f) k ⟶ (bundle 𝓜 k).left,
      IsPullback c (toSpec R (𝓜.obj R f) k) (bundle 𝓜 k).hom f ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (h : T ⟶ scheme R (𝓜.obj R f) k)
        (hh : h ≫ toSpec R (𝓜.obj R f) k = t) (hc : (h ≫ c) ≫ (bundle 𝓜 k).hom = t ≫ f),
          bundleEquiv 𝓜 k (t ≫ f) ⟨h ≫ c, hc⟩ = affinePointsEquiv f t ⟨h, hh⟩ :=
  exists_isPullback_bundle f _ (fun t => affinePointsEquiv f t)
    fun t t' q hq h hh hh' => affinePointsEquiv_comp f t t' q hq h hh hh'

section Pull

variable {S' T T' : Scheme.{u}} (g : S' ⟶ S)

variable (𝓜) in
/-- The sections on two equal morphisms `Spec A ⟶ S`. -/
def objCongr {A : Type u} [CommRing A] {s s' : Spec (.of A) ⟶ S} (h : s = s') :
    𝓜.obj A s ≃ₗ[A] 𝓜.obj A s' := by
  subst h
  exact LinearEquiv.refl A _

theorem objCongr_rfl {A : Type u} [CommRing A] {s : Spec (.of A) ⟶ S}
    (N : Module.Grassmannian A (𝓜.obj A s) k) :
    (objCongr 𝓜 (rfl : s = s)).grassmannianCongr N = N :=
  Module.Grassmannian.ext ((LinearEquiv.toSubmodule_grassmannianCongr_apply _ _).trans
    (Submodule.map_id _))

/-- A quotient of the inverse image of `𝓜` on `T ⟶ S' ⟶ S` is a quotient of that of `𝓜_{S'}`. -/
def toPull {t : T ⟶ S'} (y : QFam 𝓜 k (t ≫ g)) : QFam (𝓜.pull g) k t where
  pt A _ b s h := y.pt A b (s ≫ g) (by rw [← h, Category.assoc])
  map_pt f b c hc s s' h h' hs := y.map_pt f hc (by rw [← h, Category.assoc])
    (by rw [← h', Category.assoc]) (by rw [← hs, Category.assoc])

theorem toPull_bijective (t : T ⟶ S') :
    Function.Bijective (toPull (𝓜 := 𝓜) (k := k) g (t := t)) := by
  constructor
  · intro y z e
    refine QFam.ext fun A _ b s h => ?_
    obtain rfl : (b ≫ t) ≫ g = s := (Category.assoc _ _ _).trans h
    exact congrArg (fun w : QFam (𝓜.pull g) k t => w.pt A b (b ≫ t) rfl) e
  · intro z
    refine ⟨⟨fun A _ b s h => (objCongr 𝓜 ((Category.assoc b t g).trans h)).grassmannianCongr
      (z.pt A b (b ≫ t) rfl), ?_⟩, ?_⟩
    · intro A B _ _ f b c hc s s' h h' hs
      obtain rfl : (b ≫ t) ≫ g = s := (Category.assoc _ _ _).trans h
      obtain rfl : (c ≫ t) ≫ g = s' := (Category.assoc _ _ _).trans h'
      have e1 := objCongr_rfl (𝓜 := 𝓜) (s := (c ≫ t) ≫ g) (z.pt B c (c ≫ t) rfl)
      have e2 := objCongr_rfl (𝓜 := 𝓜) (s := (b ≫ t) ≫ g) (z.pt A b (b ≫ t) rfl)
      refine (congrArg Module.Grassmannian.toSubmodule e1).trans ?_
      refine Eq.trans ?_ (congrArg (fun N : Module.Grassmannian A (𝓜.obj A ((b ≫ t) ≫ g)) k =>
        Submodule.span B (𝓜.res f hs '' N.toSubmodule)) e2).symm
      exact z.map_pt f hc rfl rfl (by rw [← Category.assoc, hc])
    · refine QFam.ext fun A _ b s h => ?_
      subst h
      exact objCongr_rfl (𝓜 := 𝓜) (z.pt A b (b ≫ t) rfl)

/-- The functor of points of the Grassmannian bundle of `𝓜_{S'}`. -/
def pullPointsEquiv (t : T ⟶ S') :
    {h : T ⟶ (bundle (𝓜.pull g) k).left // h ≫ (bundle (𝓜.pull g) k).hom = t} ≃
      QFam 𝓜 k (t ≫ g) :=
  (bundleEquiv (𝓜.pull g) k t).trans (Equiv.ofBijective _ (toPull_bijective g t)).symm

theorem pullPointsEquiv_comp (t : T ⟶ S') (t' : T' ⟶ S') (q : T' ⟶ T) (hq : q ≫ t = t')
    (h : T ⟶ (bundle (𝓜.pull g) k).left) (hh : h ≫ (bundle (𝓜.pull g) k).hom = t)
    (hh' : (q ≫ h) ≫ (bundle (𝓜.pull g) k).hom = t') :
    pullPointsEquiv g t' ⟨q ≫ h, hh'⟩ =
      (pullPointsEquiv g t ⟨h, hh⟩).comap q (by rw [← Category.assoc, hq]) := by
  refine (Equiv.ofBijective _ (toPull_bijective g t')).injective ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine (bundleEquiv_comp t q t' hq h hh hh').trans ?_
  have h1 : toPull g (pullPointsEquiv g t ⟨h, hh⟩) = bundleEquiv (𝓜.pull g) k t ⟨h, hh⟩ :=
    (Equiv.ofBijective _ (toPull_bijective g t)).apply_symm_apply _
  rw [← h1]
  rfl

/-- thSz9ZHDK9o-32186 (8:56:26) [prop] Base change commutes with the projective bundle: for every
morphism `g : S' ⟶ S`, `𝐏(𝓜) ×_S S' = 𝐏(𝓜_{S'})`; on the functors of points this is the
identification of the quotients of `𝓜_{S'}` on `T ⟶ S'` with the quotients of `𝓜` on `T ⟶ S' ⟶ S`.
(The same for the Grassmannian bundles.) -/
@[buffalo "thSz9ZHDK9o-32186"]
theorem prop_32186_scheme (𝓜 : QCoh S) (k : ℕ) (g : S' ⟶ S) :
    ∃ c : (bundle (𝓜.pull g) k).left ⟶ (bundle 𝓜 k).left,
      IsPullback c (bundle (𝓜.pull g) k).hom (bundle 𝓜 k).hom g ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ S') (h : T ⟶ (bundle (𝓜.pull g) k).left)
        (hh : h ≫ (bundle (𝓜.pull g) k).hom = t)
        (hc : (h ≫ c) ≫ (bundle 𝓜 k).hom = t ≫ g),
          toPull g (bundleEquiv 𝓜 k (t ≫ g) ⟨h ≫ c, hc⟩) =
            bundleEquiv (𝓜.pull g) k t ⟨h, hh⟩ := by
  obtain ⟨c, hc, hc'⟩ := exists_isPullback_bundle g _
    (fun t => pullPointsEquiv (𝓜 := 𝓜) (k := k) g t)
    fun t t' q hq h hh hh' => pullPointsEquiv_comp g t t' q hq h hh hh'
  refine ⟨c, hc, fun t h hh hcc => ?_⟩
  rw [hc' t h hh hcc]
  exact (Equiv.ofBijective _ (toPull_bijective g t)).apply_symm_apply _

end Pull

/-- The morphism `Spec κ(s) ⟶ S`. -/
def residuePt (S : Scheme.{u}) (s : S) : Spec (.of (S.residueField s)) ⟶ S :=
  S.fromSpecResidueField s

/-- The morphism `Spec 𝒪_{S,s} ⟶ S`. -/
def stalkPt (S : Scheme.{u}) (s : S) : Spec (.of (S.presheaf.stalk s)) ⟶ S :=
  S.fromSpecStalk s

/-- The fibre `𝓜(s)` of `𝓜` at a point `s` of `S`, a vector space over `κ(s)`. -/
abbrev QCoh.fibre (𝓜 : QCoh S) (s : S) : Type u :=
  𝓜.obj (S.residueField s) (residuePt S s)

/-- The stalk `𝓜_s` of `𝓜` at a point `s` of `S`, a module over `𝒪_{S,s}`. -/
abbrev QCoh.stalk (𝓜 : QCoh S) (s : S) : Type u :=
  𝓜.obj (S.presheaf.stalk s) (stalkPt S s)

/-- thSz9ZHDK9o-32506 (9:01:46) [prop] The fibre of `𝐏(𝓜) ⟶ S` at a point `s` of `S` is the
projective space of the `κ(s)`-vector space `𝓜(s)`, and `𝓜(s) = κ(s) ⊗ 𝓜_s`. (The equality with
`𝓜_s / 𝔪_s 𝓜_s` is `prop_32506`.) -/
@[buffalo "thSz9ZHDK9o-32506"]
theorem prop_32506_scheme (𝓜 : QCoh S) (s : S) :
    (∃ c : scheme (S.residueField s) (𝓜.fibre s) 1 ⟶ (bundle 𝓜 1).left,
      IsPullback c (toSpec (S.residueField s) (𝓜.fibre s) 1) (bundle 𝓜 1).hom
        (residuePt S s)) ∧
    letI : Algebra (S.presheaf.stalk s) (S.residueField s) := (S.residue s).hom.toAlgebra
    Nonempty (S.residueField s ⊗[S.presheaf.stalk s] 𝓜.stalk s ≃ₗ[S.residueField s]
      𝓜.fibre s) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, -⟩ := exists_chart 𝓜 1 (R := S.residueField s) (residuePt S s)
    exact ⟨c, hc⟩
  · let _ : Algebra (S.presheaf.stalk s) (S.residueField s) := (S.residue s).hom.toAlgebra
    obtain ⟨e, -⟩ := 𝓜.exists_equiv (A := S.presheaf.stalk s) (B := S.residueField s)
      (a := stalkPt S s) (b := residuePt S s) rfl
    exact ⟨e⟩

/-! ### Local properties of the structure morphism -/

/-- A property of the structure morphisms of the Grassmannian bundles over the affine schemes, local
on the base, holds for the Grassmannian bundles over `S`. -/
theorem bundle_hom_of_affine (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (H : ∀ (R : Type u) [CommRing R] (f : Spec (.of R) ⟶ S), P (toSpec R (𝓜.obj R f) k)) :
    P (bundle 𝓜 k).hom := by
  refine IsZariskiLocalAtTarget.of_openCover (P := P) S.affineOpenCover.openCover fun i => ?_
  let f : Spec (.of (S.affineOpenCover.X i)) ⟶ S := S.affineOpenCover.f i
  obtain ⟨c, hc, -⟩ := exists_chart 𝓜 k (R := S.affineOpenCover.X i) f
  have h1 : hc.isoPullback.inv ≫ toSpec (S.affineOpenCover.X i)
      (𝓜.obj (S.affineOpenCover.X i) f) k =
        pullback.snd (bundle 𝓜 k).hom f := hc.isoPullback_inv_snd
  change P (pullback.snd (bundle 𝓜 k).hom f)
  rw [← h1, P.cancel_left_of_respectsIso]
  exact H _ _

/-- A quasi-coherent module is of finite type if its modules of sections on the affine schemes over
`S` are finitely generated. -/
def QCoh.IsFinite (𝓜 : QCoh S) : Prop :=
  ∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S), Module.Finite A (𝓜.obj A a)

/-- thSz9ZHDK9o-32636 (9:03:56) [prop] If `𝓜` is of finite type and `X` is separated over `S`, every
`S`-morphism `𝐏(𝓜) ⟶ X` has a closed image; indeed `𝐏(𝓜)` is proper over `S`. -/
@[buffalo "thSz9ZHDK9o-32636"]
theorem prop_32636_scheme (𝓜 : QCoh S) (h𝓜 : 𝓜.IsFinite) {X : Scheme.{u}} (q : X ⟶ S)
    [IsSeparated q] (h : (bundle 𝓜 1).left ⟶ X) (hh : h ≫ q = (bundle 𝓜 1).hom) :
    IsProper (bundle 𝓜 1).hom ∧ IsClosed (Set.range h) := by
  have h0 : IsProper (bundle 𝓜 1).hom :=
    bundle_hom_of_affine (P := @IsProper) fun R _ f => by
      have := h𝓜 R f
      exact inferInstanceAs (IsProper (toSpec R (𝓜.obj R f) 1))
  refine ⟨h0, ?_⟩
  have h1 : IsProper (h ≫ q) := hh ▸ h0
  have : IsProper h := IsProper.of_comp h q
  exact h.isClosedMap.isClosed_range

/-- The structure sheaf, as a quasi-coherent module. -/
def QCoh.unit (S : Scheme.{u}) : QCoh S where
  obj A _ _ := A
  addCommGroup A _ _ := inferInstanceAs (AddCommGroup A)
  module A _ _ := inferInstanceAs (Module A A)
  res f _ _ _ := { f with map_smul' := fun a x => map_mul f a x }
  res_id _ _ := rfl
  res_comp _ _ _ _ _ _ _ _ _ := rfl
  exists_equiv {A B} _ _ _ _ _ _ := ⟨AlgebraTensorModule.rid A B B, fun x => by
    refine (AlgebraTensorModule.rid_tmul (R := A) (A := B) x (1 : B)).trans ?_
    exact (Algebra.algebraMap_eq_smul_one x).symm⟩

/-- thSz9ZHDK9o-33086 (9:11:26) [ex] For an arbitrary base `S`, `𝐏(0) = ∅` and `𝐏(𝒪_S) = S`.
Partial: the identification of `𝐏(𝒪_S²)` with the projective line is not formalised. -/
@[buffalo "thSz9ZHDK9o-33086"]
theorem ex_33086_bundle (S : Scheme.{u}) :
    (∀ 𝓜 : QCoh S, (∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S),
      Subsingleton (𝓜.obj A a)) → IsEmpty (bundle 𝓜 1).left) ∧
    IsIso (bundle (QCoh.unit S) 1).hom := by
  refine ⟨fun 𝓜 h => ⟨fun z => ?_⟩, ?_⟩
  · let P := (bundle 𝓜 1).left
    let K := P.residueField z
    let b : Spec (.of K) ⟶ P := P.fromSpecResidueField z
    let a : Spec (.of K) ⟶ S := b ≫ (bundle 𝓜 1).hom
    let N := (univ 𝓜 1).pt K b a rfl
    have := h K a
    have h1 := N.rankAtStalk_eq (⊥ : PrimeSpectrum K)
    have : Subsingleton (𝓜.obj K a ⧸
      N.toSubmodule) := (Submodule.mkQ_surjective _).subsingleton
    rw [Module.rankAtStalk_eq_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  · exact bundle_hom_of_affine (P := MorphismProperty.isomorphisms Scheme.{u}) fun R _ _ =>
      (ex_33086_scheme R).2

/-! ### Open conditions on the quotients -/

section OpenCondition

variable (C : ∀ (A : Type u) [CommRing A] (s : Spec (.of A) ⟶ S),
  Module.Grassmannian A (𝓜.obj A s) k → Prop)

/-- The value of the quotient defined by a morphism on an affine scheme. -/
def ptOfHom {A : Type u} [CommRing A] (a : Spec (.of A) ⟶ (bundle 𝓜 k).left) :
    Module.Grassmannian A (𝓜.obj A (a ≫ (bundle 𝓜 k).hom)) k :=
  (univ 𝓜 k).pt A a _ rfl

/-- A morphism from an affine scheme over `Spec R ⟶ S` to the bundle comes from the Grassmannian
bundle over `Spec R`. -/
theorem exists_affine_point {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S)
    {c : scheme R (𝓜.obj R f) k ⟶ (bundle 𝓜 k).left}
    (hc : IsPullback c (toSpec R (𝓜.obj R f) k) (bundle 𝓜 k).hom f)
    (hc' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (h : T ⟶ scheme R (𝓜.obj R f) k)
      (hh : h ≫ toSpec R (𝓜.obj R f) k = t) (hc : (h ≫ c) ≫ (bundle 𝓜 k).hom = t ≫ f),
        bundleEquiv 𝓜 k (t ≫ f) ⟨h ≫ c, hc⟩ = affinePointsEquiv f t ⟨h, hh⟩)
    {A : Type u} [CommRing A] [Algebra R A] (a : Spec (.of A) ⟶ (bundle 𝓜 k).left)
    (ha : a ≫ (bundle 𝓜 k).hom = specStr R A ≫ f) :
    ∃ N : Module.Grassmannian A (A ⊗[R] 𝓜.obj R f) k, toSchemeHom N ≫ c = a ∧
      (𝓜.compEquiv f A (specStr R A ≫ f) rfl).grassmannianCongr N =
        (univ 𝓜 k).pt A a (specStr R A ≫ f) ha := by
  let l := hc.lift a (specStr R A) ha
  have hl : l ≫ c = a := hc.lift_fst _ _ _
  have hl' : l ≫ toSpec R (𝓜.obj R f) k = specStr R A := hc.lift_snd _ _ _
  obtain ⟨N, hN⟩ := exists_toSchemeHom_eq l hl'
  refine ⟨N, by rw [hN, hl], ?_⟩
  have h1 := hc' (specStr R A) l hl' (by rw [hl, ha])
  have h2 : bundleEquiv 𝓜 k (specStr R A ≫ f) ⟨l ≫ c, by rw [hl, ha]⟩ =
      (univ 𝓜 k).comap a ha := by
    rw [← bundleEquiv_eq]
    exact congrArg _ (Subtype.ext hl)
  have h3 := congrArg (familyEquiv (t := specStr R A ≫ f) f (specStr R A) rfl)
    (h2.symm.trans h1)
  have h4 : familyEquiv (t := specStr R A ≫ f) f (specStr R A) rfl
      (affinePointsEquiv f (specStr R A) ⟨l, hl'⟩) = QuotientFamily.ofHom l hl' :=
    Equiv.apply_symm_apply _ _
  have h5 := congrArg (fun w : QuotientFamily (𝓜.obj R f) k (specStr R A) =>
    w.pt A (𝟙 _) (Category.id_comp _)) (h3.trans h4)
  have h6 : (QuotientFamily.ofHom l hl').pt A (𝟙 _) (Category.id_comp _) = N := by
    apply toSchemeHom_injective
    exact (QuotientFamily.toSchemeHom_ptOf l hl' A (𝟙 _) (Category.id_comp _)).trans
      ((Category.id_comp _).trans hN.symm)
  rw [← h5.trans h6]
  change (𝓜.compEquiv f A (specStr R A ≫ f) rfl).grassmannianCongr
    ((𝓜.compEquiv f A (specStr R A ≫ f) rfl).symm.grassmannianCongr
      ((univ 𝓜 k).pt A (𝟙 _ ≫ a) (specStr R A ≫ f) _)) = _
  rw [← LinearEquiv.grassmannianCongr_symm, Equiv.apply_symm_apply]
  exact (univ 𝓜 k).pt_congr (Category.id_comp a) _ _ _

variable {C} in
/-- Let `C` be a condition on the locally free quotients of the modules `𝓜(Spec A)` which, over each
affine scheme over `S`, defines an open subset of the Grassmannian bundle. Then it defines an open
subset of the Grassmannian bundle over `S`. -/
theorem exists_open_condition
    (H : ∀ (R : Type u) [CommRing R] (f : Spec (.of R) ⟶ S),
      ∃ V : (scheme R (𝓜.obj R f) k).Opens, ∀ (A : Type u) [CommRing A] [Algebra R A]
        (N : Module.Grassmannian A (A ⊗[R] 𝓜.obj R f) k),
          Set.range (toSchemeHom N) ⊆ (V : Set (scheme R (𝓜.obj R f) k)) ↔
            C A (specStr R A ≫ f)
              ((𝓜.compEquiv f A (specStr R A ≫ f) rfl).grassmannianCongr N)) :
    ∃ U : (bundle 𝓜 k).left.Opens,
      (∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ (bundle 𝓜 k).left) (s : Spec (.of A) ⟶ S)
        (ha : a ≫ (bundle 𝓜 k).hom = s),
          C A s ((univ 𝓜 k).pt A a s ha) ↔ ∀ z, a z ∈ U) ∧
      ∀ {T : Scheme.{u}} {t : T ⟶ S} (y : QFam 𝓜 k t)
      (h : T ⟶ (bundle 𝓜 k).left) (hh : h ≫ (bundle 𝓜 k).hom = t),
        bundleEquiv 𝓜 k t ⟨h, hh⟩ = y →
        (Set.range h ⊆ (U : Set (bundle 𝓜 k).left) ↔
          ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
            (hb : b ≫ t = s), C A s (y.pt A b s hb)) := by
  choose V hV using H
  choose c hc hc' using fun (R : Type u) [CommRing R] (f : Spec (.of R) ⟶ S) => exists_chart 𝓜 k f
  -- the condition for a point which comes from the Grassmannian bundle over `Spec R`
  have key : ∀ (R : Type u) [CommRing R] (f : Spec (.of R) ⟶ S) (A : Type u) [CommRing A]
      [Algebra R A] (a : Spec (.of A) ⟶ (bundle 𝓜 k).left)
      (ha : a ≫ (bundle 𝓜 k).hom = specStr R A ≫ f)
      (l : Spec (.of A) ⟶ scheme R (𝓜.obj R f) k), l ≫ c R f = a →
      l ≫ toSpec R (𝓜.obj R f) k = specStr R A →
      ((∀ z, l z ∈ V R f) ↔ C A (specStr R A ≫ f) ((univ 𝓜 k).pt A a _ ha)) := by
    intro R _ f A _ _ a ha l hl hl'
    obtain ⟨N, hN, hN'⟩ := exists_affine_point f (hc R f) (hc' R f) a ha
    have h1 : toSchemeHom N = l :=
      (hc R f).hom_ext (hN.trans hl.symm) ((toSchemeHom_toSpec N).trans hl'.symm)
    rw [← hN', ← hV R f A N, h1]
    exact ⟨fun h => by rintro _ ⟨z, rfl⟩; exact h z, fun h z => h ⟨z, rfl⟩⟩
  let 𝒰 := S.affineOpenCover
  let φ : ∀ i, Spec (.of (𝒰.X i)) ⟶ S := fun i => 𝒰.f i
  have hopen : ∀ i, IsOpenImmersion (c (𝒰.X i) (φ i)) := fun i =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hc (𝒰.X i) (φ i)).flip
      (inferInstanceAs (IsOpenImmersion (𝒰.f i)))
  let U : (bundle 𝓜 k).left.Opens := ⨆ i, c (𝒰.X i) (φ i) ''ᵁ V (𝒰.X i) (φ i)
  have hU : ∀ z, z ∈ U ↔ ∃ i, ∃ w ∈ V (𝒰.X i) (φ i), c (𝒰.X i) (φ i) w = z := fun z =>
    TopologicalSpace.Opens.mem_iSup
  -- the points with values in a field
  have hK : ∀ (K : Type u) [Field K] (a : Spec (.of K) ⟶ (bundle 𝓜 k).left)
      (s : Spec (.of K) ⟶ S) (ha : a ≫ (bundle 𝓜 k).hom = s),
      C K s ((univ 𝓜 k).pt K a s ha) ↔ ∀ z, a z ∈ U := by
    intro K _ a s ha
    have hsub : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have hloc : ∀ i, (∀ z, (bundle 𝓜 k).hom (a z) ∈ Set.range (𝒰.f i)) →
        ∃ l : Spec (.of K) ⟶ scheme (𝒰.X i) (𝓜.obj (𝒰.X i) (φ i)) k,
          l ≫ c (𝒰.X i) (φ i) = a ∧
          ((∀ z, l z ∈ V (𝒰.X i) (φ i)) ↔ C K s ((univ 𝓜 k).pt K a s ha)) := by
      intro i hi
      have hr : Set.range (a ≫ (bundle 𝓜 k).hom) ⊆ Set.range (𝒰.f i) := by
        rintro _ ⟨z, rfl⟩
        exact (congrArg (· ∈ Set.range (𝒰.f i)) (Scheme.Hom.comp_apply _ _ z)).mpr (hi z)
      let m := IsOpenImmersion.lift (𝒰.f i) (a ≫ (bundle 𝓜 k).hom) hr
      have hm : m ≫ 𝒰.f i = a ≫ (bundle 𝓜 k).hom := IsOpenImmersion.lift_fac _ _ _
      let _ : Algebra (𝒰.X i) K := (Spec.preimage m).hom.toAlgebra
      have hm' : m = specStr (𝒰.X i) K := (Spec.map_preimage m).symm
      have ha' : a ≫ (bundle 𝓜 k).hom = specStr (𝒰.X i) K ≫ 𝒰.f i := by rw [← hm, hm']
      obtain rfl : specStr (𝒰.X i) K ≫ 𝒰.f i = s := ha'.symm.trans ha
      let l := (hc (𝒰.X i) (φ i)).lift a (specStr (𝒰.X i) K) ha'
      exact ⟨l, (hc _ _).lift_fst _ _ _, key (𝒰.X i) (φ i) K a ha' l ((hc _ _).lift_fst _ _ _)
        ((hc _ _).lift_snd _ _ _)⟩
    constructor
    · intro h z
      obtain ⟨i, x, hx⟩ := 𝒰.openCover.exists_eq ((bundle 𝓜 k).hom (a z))
      obtain ⟨l, hl, hl'⟩ := hloc i fun z' => ⟨x, by rw [Subsingleton.elim z' z]; exact hx⟩
      refine (hU _).2 ⟨i, l z, hl'.2 h z, ?_⟩
      exact (Scheme.Hom.comp_apply _ _ z).symm.trans (congrArg
        (fun q : Spec (.of K) ⟶ (bundle 𝓜 k).left => q z) hl)
    · intro h
      let z₀ : Spec (.of K) := (⊥ : PrimeSpectrum K)
      obtain ⟨i, w, hw, hwz⟩ := (hU _).1 (h z₀)
      have hi : ∀ z, (bundle 𝓜 k).hom (a z) ∈ Set.range (𝒰.f i) := by
        intro z
        rw [Subsingleton.elim z z₀, ← hwz]
        refine ⟨toSpec (𝒰.X i) (𝓜.obj (𝒰.X i) (φ i)) k w, ?_⟩
        refine (Scheme.Hom.comp_apply _ _ w).symm.trans
          (Eq.trans ?_ (Scheme.Hom.comp_apply _ _ w))
        exact congrArg (fun q : scheme (𝒰.X i) (𝓜.obj (𝒰.X i) (φ i)) k ⟶ S => q w)
          (hc (𝒰.X i) (φ i)).w.symm
      obtain ⟨l, hl, hl'⟩ := hloc i hi
      refine hl'.1 fun z => ?_
      have h1 : c (𝒰.X i) (φ i) (l z) = c (𝒰.X i) (φ i) w := by
        refine (Scheme.Hom.comp_apply _ _ z).symm.trans ?_
        rw [hwz, Subsingleton.elim z z₀]
        exact congrArg (fun q : Spec (.of K) ⟶ (bundle 𝓜 k).left => q z₀) hl
      rw [(c (𝒰.X i) (φ i)).isOpenEmbedding.injective h1]
      exact hw
  -- the points with values in a ring
  have hA : ∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ (bundle 𝓜 k).left)
      (s : Spec (.of A) ⟶ S) (ha : a ≫ (bundle 𝓜 k).hom = s),
      C A s ((univ 𝓜 k).pt A a s ha) ↔ ∀ z, a z ∈ U := by
    intro A _ a s ha
    have hid : specStr A A = 𝟙 _ := Spec.map_id _
    have ha' : a ≫ (bundle 𝓜 k).hom = specStr A A ≫ s := by rw [ha, hid, Category.id_comp]
    let l := (hc A s).lift a (specStr A A) ha'
    have hl : l ≫ c A s = a := (hc A s).lift_fst _ _ _
    have hl' : l ≫ toSpec A (𝓜.obj A s) k = specStr A A := (hc A s).lift_snd _ _ _
    have h1 := key A s A a ha' l hl hl'
    have h2 : C A (specStr A A ≫ s) ((univ 𝓜 k).pt A a _ ha') ↔
        C A s ((univ 𝓜 k).pt A a s ha) := by
      have gen : ∀ (s' : Spec (.of A) ⟶ S) (_ : s' = s) (h' : a ≫ (bundle 𝓜 k).hom = s'),
          C A s' ((univ 𝓜 k).pt A a s' h') ↔ C A s ((univ 𝓜 k).pt A a s ha) := by
        rintro _ rfl _
        exact Iff.rfl
      exact gen _ (by rw [hid, Category.id_comp]) ha'
    rw [← h2, ← h1]
    refine forall_congr' fun z => ?_
    have : z.asIdeal.IsPrime := z.isPrime
    let K := z.asIdeal.ResidueField
    have hz : ∀ q : Spec (.of K), specStr A K q = z := by
      intro q
      apply PrimeSpectrum.ext
      have h1 : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
      change Ideal.comap (algebraMap A K) q.asIdeal = _
      rw [h1]
      exact Ideal.ker_algebraMap_residueField z.asIdeal
    have hb : (specStr A K ≫ a) ≫ (bundle 𝓜 k).hom = specStr A K ≫ s := by
      rw [Category.assoc, ha]
    have h3 := key A s K (specStr A K ≫ a) hb (specStr A K ≫ l) (by rw [Category.assoc, hl])
      (by rw [Category.assoc, hl', hid, Category.comp_id])
    have h4 := h3.trans (hK K _ _ hb)
    have h5 : ∀ {X : Scheme.{u}} (g : Spec (.of A) ⟶ X) (q : Spec (.of K)),
        (specStr A K ≫ g) q = g z := fun g q =>
      (Scheme.Hom.comp_apply _ _ q).trans (congrArg g (hz q))
    let q₀ : Spec (.of K) := (⊥ : PrimeSpectrum K)
    constructor
    · intro h
      have h6 := h4.1 (fun q => by rw [h5]; exact h) q₀
      rwa [h5] at h6
    · intro h
      have h6 := h4.2 (fun q => by rw [h5]; exact h) q₀
      rwa [h5] at h6
  refine ⟨U, hA, fun {T t} y h hh hy => ?_⟩
  have hy' : y = (univ 𝓜 k).comap h hh := by rw [← hy, bundleEquiv_eq]
  subst hy'
  constructor
  · intro hr A _ b s hb
    refine (hA A (b ≫ h) s (by rw [Category.assoc, hh, hb])).2 fun z => ?_
    exact (congrArg (· ∈ U) (Scheme.Hom.comp_apply b h z)).mpr (hr ⟨b z, rfl⟩)
  · rintro H _ ⟨z, rfl⟩
    obtain ⟨i, w, rfl⟩ := T.affineOpenCover.openCover.exists_eq z
    let b : Spec (.of (T.affineOpenCover.X i)) ⟶ T := T.affineOpenCover.f i
    have h1 := (hA (T.affineOpenCover.X i) (b ≫ h) _ (by rw [Category.assoc, hh])).1
      (H (T.affineOpenCover.X i) b _ rfl) w
    exact (congrArg (· ∈ U) (Scheme.Hom.comp_apply b h w)).mp h1

end OpenCondition

/-! ### The open subschemes defined by sections -/

theorem factors_ι_iff {X T : Scheme.{u}} (U : X.Opens) (h : T ⟶ X) :
    (∃ g : T ⟶ U.toScheme, g ≫ U.ι = h) ↔ Set.range h ⊆ (U : Set X) := by
  constructor
  · rintro ⟨g, rfl⟩ _ ⟨z, rfl⟩
    exact (congrArg (· ∈ U) (Scheme.Hom.comp_apply g U.ι z)).mpr (g z).property
  · intro hr
    exact ⟨IsOpenImmersion.lift U.ι h (by rwa [Scheme.Opens.range_ι]),
      IsOpenImmersion.lift_fac _ _ _⟩

/-- A global section of `𝓜`: compatible sections on all affine schemes over `S`. -/
structure QCoh.Sections (𝓜 : QCoh S) where
  /-- The section on `a : Spec A ⟶ S`. -/
  val (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : 𝓜.obj A a
  /-- Compatibility with base change. -/
  res_val {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {a : Spec (.of A) ⟶ S}
    {b : Spec (.of B) ⟶ S} (h : specRing f ≫ a = b) : 𝓜.res f h (val A a) = val B b

/-- The image of `e` is a basis of the invertible quotient. -/
def IsBasisAt (e : 𝓜.Sections) (A : Type u) [CommRing A] (s : Spec (.of A) ⟶ S)
    (N : Module.Grassmannian A (𝓜.obj A s) 1) : Prop :=
  Function.Bijective (N.toSubmodule.mkQ ∘ₗ Fintype.linearCombination A
    fun _ : Fin 1 => e.val A s)

theorem mem_chart_grassmannianCongr {A P Q : Type u} [CommRing A] [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] (e : P ≃ₗ[A] Q) (N : Module.Grassmannian A P k)
    (x : Fin k → P) : e.grassmannianCongr N ∈ chart A (e ∘ x) ↔ N ∈ chart A x := by
  rw [mem_chart_iff_sup_eq_top, mem_chart_iff_sup_eq_top,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Set.range_comp,
    show Submodule.span A (e '' Set.range x) = (Submodule.span A (Set.range x)).map e.toLinearMap
      from (Submodule.map_span _ _).symm, ← Submodule.map_sup]
  constructor
  · intro h
    refine Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective ?_
    rw [h, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective]
  · intro h
    rw [h, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective]

theorem isBasisAt_iff {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) (e : 𝓜.Sections)
    (A : Type u) [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] 𝓜.obj R f) 1) :
    IsBasisAt e A (specStr R A ≫ f)
        ((𝓜.compEquiv f A (specStr R A ≫ f) rfl).grassmannianCongr N) ↔
      N ∈ chart A (fun _ : Fin 1 => (1 : A) ⊗ₜ[R] e.val R f) := by
  rw [← mem_chart_grassmannianCongr (𝓜.compEquiv f A (specStr R A ≫ f) rfl), mem_chart_iff]
  have h1 : (𝓜.compEquiv f A (specStr R A ≫ f) rfl) ∘
      (fun _ : Fin 1 => (1 : A) ⊗ₜ[R] e.val R f) = fun _ => e.val A (specStr R A ≫ f) := by
    funext i
    rw [Function.comp_apply, QCoh.compEquiv_tmul, one_smul, e.res_val]
  rw [h1, IsBasisAt]

/-- thSz9ZHDK9o-28307 (7:51:47) [prop] and thSz9ZHDK9o-28503 (7:55:03) [prop] For global sections
`e_i` of `𝓜`, let `P_i(T) ⊂ 𝐏(𝓜)(T)` be the set of the invertible quotients `L` of `𝓜_T` for which
the image of `e_i` is a basis of `L`. Then `P_i ⟶ 𝐏(𝓜)` is (represented by) an open immersion: `P_i`
is an open subscheme `U i` of `𝐏(𝓜)`. If the `e_i` generate `𝓜`, the `P_i` cover `𝐏(𝓜)`. -/
@[buffalo "thSz9ZHDK9o-28307", buffalo "thSz9ZHDK9o-28503"]
theorem prop_28503_scheme (𝓜 : QCoh S) {ι : Type*} (e : ι → 𝓜.Sections) :
    ∃ U : ι → (bundle 𝓜 1).left.Opens,
      (∀ (i) {T : Scheme.{u}} {t : T ⟶ S} (h : T ⟶ (bundle 𝓜 1).left)
        (hh : h ≫ (bundle 𝓜 1).hom = t),
          (∃ g : T ⟶ (U i).toScheme, g ≫ (U i).ι = h) ↔
            ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
              (hb : b ≫ t = s),
                IsBasisAt (e i) A s ((bundleEquiv 𝓜 1 t ⟨h, hh⟩).pt A b s hb)) ∧
      ((∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S),
        Submodule.span A (Set.range fun i => (e i).val A a) = ⊤) → ⨆ i, U i = ⊤) := by
  have H : ∀ i, ∃ U : (bundle 𝓜 1).left.Opens,
      (∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ (bundle 𝓜 1).left) (s : Spec (.of A) ⟶ S)
        (ha : a ≫ (bundle 𝓜 1).hom = s),
          IsBasisAt (e i) A s ((univ 𝓜 1).pt A a s ha) ↔ ∀ z, a z ∈ U) ∧
      ∀ {T : Scheme.{u}} {t : T ⟶ S} (y : QFam 𝓜 1 t)
        (h : T ⟶ (bundle 𝓜 1).left) (hh : h ≫ (bundle 𝓜 1).hom = t),
          bundleEquiv 𝓜 1 t ⟨h, hh⟩ = y →
          (Set.range h ⊆ (U : Set (bundle 𝓜 1).left) ↔
            ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
              (hb : b ≫ t = s), IsBasisAt (e i) A s (y.pt A b s hb)) := by
    intro i
    refine exists_open_condition (C := fun A _ s N => IsBasisAt (e i) A s N) fun R _ f =>
      ⟨(chartι R fun _ : Fin 1 => (e i).val R f).opensRange, fun A _ _ N => ?_⟩
    exact (factors_chartι_iff _ N).trans (isBasisAt_iff f (e i) A N).symm
  choose U hU using H
  have hlift := fun (i : ι) {T : Scheme.{u}} (h : T ⟶ (bundle 𝓜 1).left) => factors_ι_iff (U i) h
  refine ⟨U, fun i {T t} h hh => (hlift i h).trans ((hU i).2 _ h hh rfl), fun he => ?_⟩
  refine eq_top_iff.2 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ?_
  -- the point `z` with values in its residue field
  let P := (bundle 𝓜 1).left
  let K := P.residueField z
  let a : Spec (.of K) ⟶ P := P.fromSpecResidueField z
  let s : Spec (.of K) ⟶ S := a ≫ (bundle 𝓜 1).hom
  let N := (univ 𝓜 1).pt K a s rfl
  have hN : ∃ i, (e i).val K s ∉ N.toSubmodule := by
    by_contra! h
    have h1 : N.toSubmodule = ⊤ := by
      rw [← top_le_iff, ← he K s, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h i
    have h2 := N.rankAtStalk_eq (⊥ : PrimeSpectrum K)
    have : Subsingleton (𝓜.obj K s ⧸ N.toSubmodule) := Submodule.Quotient.subsingleton_iff.2 h1
    rw [Module.rankAtStalk_eq_zero_of_subsingleton] at h2
    exact zero_ne_one h2
  obtain ⟨i, hi⟩ := hN
  refine ⟨i, ?_⟩
  have hbasis : IsBasisAt (e i) K s N := by
    have hfr : Module.finrank K (𝓜.obj K s ⧸ N.toSubmodule) = 1 := by
      have h2 := N.rankAtStalk_eq (⊥ : PrimeSpectrum K)
      rwa [Module.rankAtStalk_eq_finrank_of_free] at h2
    have hne : N.toSubmodule.mkQ ((e i).val K s) ≠ 0 := fun h =>
      hi ((Submodule.Quotient.mk_eq_zero _).1 h)
    have h3 : ∀ x : Fin 1 → K, (N.toSubmodule.mkQ ∘ₗ Fintype.linearCombination K
        fun _ : Fin 1 => (e i).val K s) x = x 0 • N.toSubmodule.mkQ ((e i).val K s) := by
      intro x
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply, Fin.sum_univ_one, map_smul]
    constructor
    · intro x x' hx
      rw [h3, h3] at hx
      funext j
      rw [Subsingleton.elim j 0]
      exact smul_left_injective K hne hx
    · intro w
      obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hfr hne w
      exact ⟨fun _ => r, (h3 _).trans hr⟩
  have h5 := ((hU i).1 K a s rfl).1 hbasis (⊥ : PrimeSpectrum K)
  have h6 : a (⊥ : PrimeSpectrum K) = z := Scheme.fromSpecResidueField_apply _ _
  rwa [h6] at h5

/-! ### Functoriality -/

/-- A homomorphism of quasi-coherent modules. -/
structure QCoh.Hom (𝓜 𝓝 : QCoh S) where
  /-- The homomorphism of the sections on `a : Spec A ⟶ S`. -/
  app (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S) : 𝓜.obj A a →ₗ[A] 𝓝.obj A a
  /-- Compatibility with base change. -/
  app_res {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {a : Spec (.of A) ⟶ S}
    {b : Spec (.of B) ⟶ S} (h : specRing f ≫ a = b) (x : 𝓜.obj A a) :
    app B b (𝓜.res f h x) = 𝓝.res f h (app A a x)

variable {𝓝 : QCoh S} (v : 𝓜.Hom 𝓝)

theorem app_compEquiv {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) (A : Type u) [CommRing A]
    [Algebra R A] (s : Spec (.of A) ⟶ S) (hs : specStr R A ≫ f = s) (z : A ⊗[R] 𝓜.obj R f) :
    v.app A s (𝓜.compEquiv f A s hs z) = 𝓝.compEquiv f A s hs ((v.app R f).baseChange A z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x m =>
    rw [QCoh.compEquiv_tmul, map_smul, v.app_res, LinearMap.baseChange_tmul,
      QCoh.compEquiv_tmul]

/-- The base change of a locally free quotient. -/
theorem exists_map_pt {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {s : Spec (.of A) ⟶ S} {s' : Spec (.of B) ⟶ S} (h : specRing f ≫ s = s')
    (N : Module.Grassmannian A (𝓜.obj A s) k) :
    ∃ N' : Module.Grassmannian B (𝓜.obj B s') k,
      N'.toSubmodule = Submodule.span B (𝓜.res f h '' (N.toSubmodule : Set (𝓜.obj A s))) := by
  let _ : Algebra A B := f.toAlgebra
  have hsA : specStr A A ≫ s = s := by
    have hid : specStr A A = 𝟙 _ := Spec.map_id _
    rw [hid, Category.id_comp]
  let eA := 𝓜.compEquiv s A s hsA
  let eB := 𝓜.compEquiv s B s' h
  let φ : A →ₐ[A] B := Algebra.ofId A B
  refine ⟨eB.grassmannianCongr (map φ (eA.symm.grassmannianCongr N)), ?_⟩
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, map_toSubmodule_eq_span, Submodule.map_span,
    LinearEquiv.toSubmodule_grassmannianCongr_apply]
  congr 1
  have key : ∀ z, 𝓜.res f h (eA z) = eB (φ.toLinearMap.rTensor _ z) := fun z =>
    𝓜.res_compEquiv s φ hsA h h z
  ext w
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    refine Eq.trans ?_ (key (eA.symm x))
    rw [LinearEquiv.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    refine (key (eA.symm x)).symm.trans ?_
    rw [LinearEquiv.apply_symm_apply]

section ComapPt

variable {A P Q : Type u} [CommRing A] [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
  (φ : P →ₗ[A] Q)

theorem sup_range_eq_top_iff (N : Submodule A Q) :
    N ⊔ LinearMap.range φ = ⊤ ↔ Function.Surjective (N.mkQ ∘ₗ φ) := by
  rw [← Submodule.map_mkQ_eq_top, ← LinearMap.range_comp, LinearMap.range_eq_top]

/-- The quotient `P → Q → L` defined by a quotient `L` of `Q` generated by `P`. -/
def comapPt (N : Module.Grassmannian A Q k) (h : N.toSubmodule ⊔ LinearMap.range φ = ⊤) :
    Module.Grassmannian A P k :=
  ofSurjective (N.toSubmodule.mkQ ∘ₗ φ) ((sup_range_eq_top_iff φ _).1 h) N.rankAtStalk_eq

theorem mem_comapPt {N : Module.Grassmannian A Q k} {h : N.toSubmodule ⊔ LinearMap.range φ = ⊤}
    {z : P} : z ∈ (comapPt φ N h).toSubmodule ↔ φ z ∈ N.toSubmodule := by
  rw [comapPt, toSubmodule_ofSurjective, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

end ComapPt

/-- The quotients of `𝓜_T` defined by the quotients of `𝓝_T` which are generated by `𝓜`. -/
def comapQFam {T : Scheme.{u}} {t : T ⟶ S} (y : QFam 𝓝 k t)
    (hy : ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
      (hb : b ≫ t = s), (y.pt A b s hb).toSubmodule ⊔ LinearMap.range (v.app A s) = ⊤) :
    QFam 𝓜 k t where
  pt A _ b s h := comapPt (v.app A s) (y.pt A b s h) (hy A b s h)
  map_pt {A B} _ _ f b c hc s s' h h' hs := by
    obtain ⟨N', hN'⟩ := exists_map_pt f hs (comapPt (v.app A s) (y.pt A b s h) (hy A b s h))
    rw [← hN']
    refine congrArg _ (grassmannian_eq_of_le ?_).symm
    rw [hN', Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine (mem_comapPt _).2 ?_
    rw [v.app_res, y.map_pt f hc h h' hs]
    exact Submodule.subset_span ⟨_, (mem_comapPt _).1 hx, rfl⟩

theorem sup_range_compEquiv_iff {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S)
    (A : Type u) [CommRing A] [Algebra R A] (N : Module.Grassmannian A (A ⊗[R] 𝓝.obj R f) k) :
    ((𝓝.compEquiv f A (specStr R A ≫ f) rfl).grassmannianCongr N).toSubmodule ⊔
        LinearMap.range (v.app A (specStr R A ≫ f)) = ⊤ ↔ IsGeneratedBy (v.app R f) N := by
  let e := 𝓝.compEquiv f A (specStr R A ≫ f) rfl
  have h1 : LinearMap.range (v.app A (specStr R A ≫ f)) =
      (LinearMap.range ((v.app R f).baseChange A)).map e.toLinearMap := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := (𝓜.compEquiv f A (specStr R A ≫ f) rfl).surjective x
      exact ⟨_, ⟨z, rfl⟩, (app_compEquiv v f A _ rfl z).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, app_compEquiv v f A _ rfl z⟩
  rw [h1, LinearEquiv.toSubmodule_grassmannianCongr_apply, ← Submodule.map_sup, IsGeneratedBy]
  constructor
  · intro h
    refine Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective ?_
    rw [Submodule.map_top, LinearMap.range_eq_top.2 e.surjective]
    exact h
  · intro h
    rw [h, Submodule.map_top]
    exact LinearMap.range_eq_top.2 e.surjective

/-- thSz9ZHDK9o-33023 (9:10:23) [prop] For an arbitrary homomorphism `v : 𝓜 → 𝓝` of quasi-coherent
modules on `S`, there are an open set `U ⊂ 𝐏(𝓝)`, such that a morphism `T ⟶ 𝐏(𝓝)` factors through
`U` if and only if `𝓜_T → L` is surjective for the invertible quotient `L` of `𝓝_T` that it defines,
and a morphism `U ⟶ 𝐏(𝓜)` over `S`, given by `L ↦ (𝓜_T → L)`. -/
@[buffalo "thSz9ZHDK9o-33023"]
theorem prop_33023_scheme (v : 𝓜.Hom 𝓝) :
    ∃ (U : (bundle 𝓝 k).left.Opens) (g : U.toScheme ⟶ (bundle 𝓜 k).left),
      g ≫ (bundle 𝓜 k).hom = U.ι ≫ (bundle 𝓝 k).hom ∧
      (∀ {T : Scheme.{u}} {t : T ⟶ S} (h : T ⟶ (bundle 𝓝 k).left)
        (hh : h ≫ (bundle 𝓝 k).hom = t),
          (∃ q : T ⟶ U.toScheme, q ≫ U.ι = h) ↔
            ∀ (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S)
              (hb : b ≫ t = s), Function.Surjective
                (((bundleEquiv 𝓝 k t ⟨h, hh⟩).pt A b s hb).toSubmodule.mkQ ∘ₗ v.app A s)) ∧
      ∀ {T : Scheme.{u}} {t : T ⟶ S} (q : T ⟶ U.toScheme)
        (hq : (q ≫ U.ι) ≫ (bundle 𝓝 k).hom = t) (hq' : (q ≫ g) ≫ (bundle 𝓜 k).hom = t)
        (A : Type u) [CommRing A] (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s)
        (x : 𝓜.obj A s), x ∈ ((bundleEquiv 𝓜 k t ⟨q ≫ g, hq'⟩).pt A b s hb).toSubmodule ↔
          v.app A s x ∈ ((bundleEquiv 𝓝 k t ⟨q ≫ U.ι, hq⟩).pt A b s hb).toSubmodule := by
  obtain ⟨U, -, hU⟩ := exists_open_condition (𝓜 := 𝓝) (k := k)
    (C := fun A _ s N => N.toSubmodule ⊔ LinearMap.range (v.app A s) = ⊤) fun R _ f =>
      ⟨generatedLocus k (v.app R f), fun A _ _ N =>
        (range_subset_generatedLocus_iff (v.app R f) N).trans
          (sup_range_compEquiv_iff v f A N).symm⟩
  let y : QFam 𝓝 k (U.ι ≫ (bundle 𝓝 k).hom) := bundleEquiv 𝓝 k _ ⟨U.ι, rfl⟩
  have hy := (hU y U.ι rfl rfl).1 (by rw [Scheme.Opens.range_ι])
  let g₀ := (bundleEquiv 𝓜 k (U.ι ≫ (bundle 𝓝 k).hom)).symm (comapQFam v y hy)
  refine ⟨U, g₀.val, g₀.property, fun h hh => ?_, fun {T t} q hq hq' A _ b s hb x => ?_⟩
  · refine (factors_ι_iff U h).trans ((hU _ h hh rfl).trans ?_)
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => sup_range_eq_top_iff _ _
  · have hqt : q ≫ U.ι ≫ (bundle 𝓝 k).hom = t := by rw [← Category.assoc, hq]
    rw [bundleEquiv_comp _ q t hqt U.ι rfl hq, bundleEquiv_comp _ q t hqt g₀.val g₀.property hq']
    have h1 : bundleEquiv 𝓜 k (U.ι ≫ (bundle 𝓝 k).hom) ⟨g₀.val, g₀.property⟩ = comapQFam v y hy :=
      (bundleEquiv 𝓜 k _).apply_symm_apply _
    rw [h1]
    exact mem_comapPt (v.app A s) (h := hy _ _ _ _)

section Epi

variable {v} (hv : ∀ (A : Type u) [CommRing A] (a : Spec (.of A) ⟶ S),
  Function.Surjective (v.app A a))

include hv in
theorem sup_range_of_epi {T : Scheme.{u}} {t : T ⟶ S} (y : QFam 𝓝 k t) (A : Type u) [CommRing A]
    (b : Spec (.of A) ⟶ T) (s : Spec (.of A) ⟶ S) (hb : b ≫ t = s) :
    (y.pt A b s hb).toSubmodule ⊔ LinearMap.range (v.app A s) = ⊤ := by
  rw [LinearMap.range_eq_top.2 (hv A s), sup_top_eq]

/-- The morphism `𝐏(𝓝) ⟶ 𝐏(𝓜)` defined by an epimorphism `𝓜 → 𝓝`. -/
def epiHom : {g : (bundle 𝓝 k).left ⟶ (bundle 𝓜 k).left //
    g ≫ (bundle 𝓜 k).hom = (bundle 𝓝 k).hom} :=
  (bundleEquiv 𝓜 k _).symm (comapQFam v (univ 𝓝 k) (sup_range_of_epi hv _))

theorem bundleEquiv_epiHom {T : Scheme.{u}} {t : T ⟶ S} (h : T ⟶ (bundle 𝓝 k).left)
    (hh : h ≫ (bundle 𝓝 k).hom = t) (hh' : (h ≫ (epiHom (k := k) hv).val) ≫ (bundle 𝓜 k).hom = t) :
    bundleEquiv 𝓜 k t ⟨h ≫ (epiHom hv).val, hh'⟩ =
      comapQFam v (bundleEquiv 𝓝 k t ⟨h, hh⟩) (sup_range_of_epi hv _) := by
  rw [bundleEquiv_comp _ h t hh (epiHom hv).val (epiHom hv).property hh']
  have h1 : bundleEquiv 𝓜 k _ ⟨(epiHom (k := k) hv).val, (epiHom hv).property⟩ =
      comapQFam v (univ 𝓝 k) (sup_range_of_epi hv _) := (bundleEquiv 𝓜 k _).apply_symm_apply _
  rw [h1]
  refine QFam.ext fun A _ b s hb => Module.Grassmannian.ext (Submodule.ext fun x => ?_)
  refine (mem_comapPt (v.app A s) (h := sup_range_of_epi hv _ _ _ _ _)).trans
    (Iff.trans ?_ (mem_comapPt (v.app A s) (h := sup_range_of_epi hv _ _ _ _ _)).symm)
  rw [bundleEquiv_eq]
  exact Iff.rfl

/-- Over an affine scheme over `S`, the morphism `𝐏(𝓝) ⟶ 𝐏(𝓜)` is that of the affine case. -/
theorem affinePointsEquiv_bundleMap {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S)
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (h : T ⟶ scheme R (𝓝.obj R f) k)
    (hh : h ≫ toSpec R (𝓝.obj R f) k = t)
    (hh' : (h ≫ bundleMap k (hv R f)) ≫ toSpec R (𝓜.obj R f) k = t) :
    affinePointsEquiv f t ⟨h ≫ bundleMap k (hv R f), hh'⟩ =
      comapQFam v (affinePointsEquiv f t ⟨h, hh⟩) (sup_range_of_epi hv _) := by
  refine (familyEquiv (t := t ≫ f) f t rfl).injective ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  have h0 : toFamily f t rfl (affinePointsEquiv f t ⟨h, hh⟩) = QuotientFamily.ofHom h hh :=
    Equiv.apply_symm_apply (familyEquiv (t := t ≫ f) f t rfl) _
  ext A _ _ a ha : 6
  obtain ⟨N, hN⟩ := exists_toSchemeHom_eq (a ≫ h) (by rw [Category.assoc, hh, ha])
  have h1 : (QuotientFamily.ofHom h hh).pt A a ha = N :=
    toSchemeHom_injective ((QuotientFamily.toSchemeHom_ptOf h hh A a ha).trans hN.symm)
  have h2 : (QuotientFamily.ofHom (h ≫ bundleMap k (hv R f)) hh').pt A a ha =
      comapPoint (v.app R f) N (isGeneratedBy_of_surjective (hv R f) N) := by
    apply toSchemeHom_injective
    refine (QuotientFamily.toSchemeHom_ptOf _ hh' A a ha).trans ?_
    rw [← Category.assoc, ← hN, toSchemeHom_bundleMap]
  refine h2.trans ?_
  have h3 := (congrArg (fun w : QuotientFamily (𝓝.obj R f) k t => w.pt A a ha) h0).trans h1
  rw [← h3]
  refine Module.Grassmannian.ext (Submodule.ext fun z => ?_)
  rw [mem_comapPoint]
  change (v.app R f).baseChange A z ∈ ((𝓝.compEquiv f A _ rfl).symm.grassmannianCongr
    ((affinePointsEquiv f t ⟨h, hh⟩).pt A a (specStr R A ≫ f) _)).toSubmodule ↔
      z ∈ ((𝓜.compEquiv f A _ rfl).symm.grassmannianCongr (comapPt (v.app A (specStr R A ≫ f))
        ((affinePointsEquiv f t ⟨h, hh⟩).pt A a (specStr R A ≫ f) _)
        (sup_range_of_epi hv _ _ _ _ _))).toSubmodule
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply,
    LinearEquiv.toSubmodule_grassmannianCongr_apply]
  constructor
  · rintro ⟨w, hw, hwz⟩
    refine ⟨𝓜.compEquiv f A _ rfl z, (mem_comapPt _).2 ?_, LinearEquiv.symm_apply_apply _ _⟩
    rw [app_compEquiv, ← hwz]
    exact (congrArg (· ∈ _) (LinearEquiv.apply_symm_apply _ w)).mpr hw
  · rintro ⟨w, hw, rfl⟩
    refine ⟨v.app A _ w, (mem_comapPt _).1 hw, ?_⟩
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (app_compEquiv v f A _ rfl _)
    exact congrArg _ (LinearEquiv.apply_symm_apply _ w).symm

/-- thSz9ZHDK9o-32959 (9:09:19) [prop] An epimorphism `𝓜 → 𝓝` of quasi-coherent modules on `S`
defines a morphism `𝐏(𝓝) ⟶ 𝐏(𝓜)` over `S`, sending a quotient `L` of `𝓝_T` to `𝓜_T → 𝓝_T → L`; it is
a closed immersion. (The same for the Grassmannian bundles.) -/
@[buffalo "thSz9ZHDK9o-32959"]
theorem prop_32959_scheme :
    IsClosedImmersion (epiHom (k := k) hv).val ∧
      ∀ {T : Scheme.{u}} {t : T ⟶ S} (h : T ⟶ (bundle 𝓝 k).left) (hh : h ≫ (bundle 𝓝 k).hom = t)
        (hh' : (h ≫ (epiHom (k := k) hv).val) ≫ (bundle 𝓜 k).hom = t),
          bundleEquiv 𝓜 k t ⟨h ≫ (epiHom hv).val, hh'⟩ =
            comapQFam v (bundleEquiv 𝓝 k t ⟨h, hh⟩) (sup_range_of_epi hv _) := by
  refine ⟨?_, fun h hh hh' => bundleEquiv_epiHom hv h hh hh'⟩
  let 𝒰 := S.affineOpenCover
  let φ : ∀ i, Spec (.of (𝒰.X i)) ⟶ S := fun i => 𝒰.f i
  choose c hc hc' using fun i => exists_chart 𝓜 k (R := 𝒰.X i) (φ i)
  choose d hd hd' using fun i => exists_chart 𝓝 k (R := 𝒰.X i) (φ i)
  have hopen : ∀ i, IsOpenImmersion (c i) := fun i =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hc i).flip
      (inferInstanceAs (IsOpenImmersion (𝒰.f i)))
  have hcov : ∀ z : (bundle 𝓜 k).left, ∃ i, ∃ w, c i w = z := by
    intro z
    obtain ⟨i, x, hx⟩ := 𝒰.openCover.exists_eq ((bundle 𝓜 k).hom z)
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (bundle 𝓜 k).hom)
      (g := 𝒰.f i) z x hx.symm
    refine ⟨i, (hc i).isoPullback.inv w, ?_⟩
    refine (Scheme.Hom.comp_apply _ _ w).symm.trans (Eq.trans ?_ hw)
    exact congrArg (fun q : pullback (bundle 𝓜 k).hom (φ i) ⟶ (bundle 𝓜 k).left => q w)
      (hc i).isoPullback_inv_fst
  let 𝒱 : (bundle 𝓜 k).left.OpenCover := Scheme.Cover.mkOfCovers 𝒰.I₀ _ (fun i => c i) hcov
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒱 fun i => ?_
  let β : scheme (𝒰.X i) (𝓝.obj (𝒰.X i) (φ i)) k ⟶ scheme (𝒰.X i) (𝓜.obj (𝒰.X i) (φ i)) k :=
    bundleMap k (hv (𝒰.X i) (φ i))
  have hβ : IsClosedImmersion β := (prop_32959_affine (k := k) (hv (𝒰.X i) (φ i))).1
  have hβ' : β ≫ toSpec (𝒰.X i) (𝓜.obj (𝒰.X i) (φ i)) k =
      toSpec (𝒰.X i) (𝓝.obj (𝒰.X i) (φ i)) k :=
    (prop_32959_affine (k := k) (hv (𝒰.X i) (φ i))).2.1
  have hcomm : d i ≫ (epiHom (k := k) hv).val = β ≫ c i := by
    let t := toSpec (𝒰.X i) (𝓝.obj (𝒰.X i) (φ i)) k
    have e1 : (d i ≫ (epiHom (k := k) hv).val) ≫ (bundle 𝓜 k).hom = t ≫ φ i := by
      rw [Category.assoc, (epiHom hv).property]
      exact (hd i).w
    have e2 : (β ≫ c i) ≫ (bundle 𝓜 k).hom = t ≫ φ i := by
      rw [Category.assoc, (hc i).w, ← Category.assoc, hβ']
    suffices h : (⟨_, e1⟩ : {h : _ ⟶ (bundle 𝓜 k).left // h ≫ (bundle 𝓜 k).hom = t ≫ φ i}) =
        ⟨_, e2⟩ from congrArg Subtype.val h
    refine (bundleEquiv 𝓜 k (t ≫ φ i)).injective ?_
    have e3 : d i ≫ (bundle 𝓝 k).hom = t ≫ φ i := (hd i).w
    rw [bundleEquiv_epiHom hv (d i) e3 e1, hc' i t β hβ' e2]
    have e4 : (𝟙 _ ≫ β) ≫ toSpec (𝒰.X i) (𝓜.obj (𝒰.X i) (φ i)) k = t := by
      rw [Category.id_comp, hβ']
    have e5 := affinePointsEquiv_bundleMap hv (φ i) t (𝟙 _) (Category.id_comp _) e4
    have e6 := hd' i t (𝟙 _) (Category.id_comp _) (by rw [Category.id_comp, e3])
    have e7 : bundleEquiv 𝓝 k (t ≫ φ i) ⟨d i, e3⟩ =
        affinePointsEquiv (φ i) t ⟨𝟙 _, Category.id_comp _⟩ :=
      (congrArg _ (Subtype.ext (Category.id_comp (d i)).symm)).trans e6
    rw [e7, ← e5]
    exact congrArg _ (Subtype.ext (Category.id_comp β))
  have hpb : IsPullback (d i) β (epiHom (k := k) hv).val (c i) := by
    refine IsPullback.of_bot ?_ hcomm (hc i)
    rw [hβ', (epiHom hv).property]
    exact hd i
  have h3 : hpb.isoPullback.inv ≫ β = pullback.snd (epiHom (k := k) hv).val (c i) :=
    hpb.isoPullback_inv_snd
  change IsClosedImmersion (pullback.snd (epiHom (k := k) hv).val (c i))
  rw [← h3]
  infer_instance

end Epi

end

end Buffalo.AG.Part05
