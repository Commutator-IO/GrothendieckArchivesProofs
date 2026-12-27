/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 04 (e): the comparison lemma for Zariski sheaves

Let `S` be a scheme. The category of affine schemes over `S` (rings `R` with a morphism
`Spec R ⟶ S`; for `S = Spec k` these are the `k`-algebras) carries the Zariski topology induced
from schemes over `S`. This file proves that a sieve of an affine object is covering iff it
contains the localizations `R_{f₁}, …, R_{fₙ}` for some `fᵢ` generating the unit ideal, that a
functor on affine schemes over `S` is a sheaf iff it is exact on those families, and that
restriction from Zariski sheaves (of `u`-small sets) on all schemes over `S` to affine ones is an
equivalence of categories. No limit indexed by a large category is needed, since every scheme has
a small affine open covering whose intersections are again covered by small affine families.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`,
  4:32:19–5:45:37 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

universe w u

namespace Buffalo.AG.Part04

noncomputable section

variable {S : Scheme.{u}}

/-! ### The affine Zariski site over `S` -/

/-- The category of affine schemes over `S`: rings `R` with a morphism `Spec R ⟶ S`
(contravariantly in `R`). -/
abbrev AffineOver (S : Scheme.{u}) := CostructuredArrow Scheme.Spec.{u} S

/-- The inclusion of affine schemes over `S` in schemes over `S`. -/
abbrev affineToOver (S : Scheme.{u}) : AffineOver S ⥤ Over S :=
  CostructuredArrow.toOver Scheme.Spec.{u} S

/-- The Zariski topology on schemes over `S`. -/
abbrev zariskiOver (S : Scheme.{u}) : GrothendieckTopology (Over S) :=
  Scheme.zariskiTopology.{u}.over S

/-- The members of an open covering of the source of `X`, as schemes over `S`. -/
def coverObj (X : Over S) (𝒰 : X.left.OpenCover) (i : 𝒰.I₀) : Over S :=
  Over.mk (𝒰.f i ≫ X.hom)

/-- The morphisms of an open covering of the source of `X`, as morphisms over `S`. -/
def coverMap (X : Over S) (𝒰 : X.left.OpenCover) (i : 𝒰.I₀) : coverObj X 𝒰 i ⟶ X :=
  Over.homMk (𝒰.f i)

/-- An open covering of the source gives a covering sieve over `S`. -/
theorem coverMap_mem (X : Over S) (𝒰 : X.left.OpenCover) :
    Sieve.ofArrows (coverObj X 𝒰) (coverMap X 𝒰) ∈ zariskiOver S X := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact 𝒰.mem_grothendieckTopology

/-- A covering sieve over `S` contains an open covering. -/
theorem exists_cover_of_mem_zariskiOver {X : Over S} {R : Sieve X} (hR : R ∈ zariskiOver S X) :
    ∃ 𝒰 : Scheme.OpenCover.{u} X.left, ∀ i, R (coverMap X 𝒰 i) := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  refine ⟨𝒰, fun i => ?_⟩
  exact (Sieve.overEquiv_iff R (𝒰.f i)).1 (h𝒰 _ _ ⟨i⟩)

/-- An affine scheme `Spec R ⟶ X ⟶ S` over `S`. -/
def affineObj {R : CommRingCat.{u}} (f : Spec R ⟶ S) : AffineOver S :=
  CostructuredArrow.mk (S := Scheme.Spec) (Y := op R) f

/-- Every scheme over `S` is covered by a small family of affine schemes over `S`. -/
theorem exists_affine_cover (X : Over S) :
    ∃ (ι : Type u) (U : ι → AffineOver S) (f : ∀ i, (affineToOver S).obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ zariskiOver S X :=
  ⟨X.left.affineOpenCover.I₀, fun i => affineObj (X.left.affineOpenCover.f i ≫ X.hom),
    fun i => Over.homMk (X.left.affineOpenCover.f i), by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      exact X.left.affineOpenCover.openCover.mem_grothendieckTopology⟩

instance : (affineToOver S).IsCoverDense (zariskiOver S) where
  is_cover X := by
    obtain ⟨ι, U, f, hf⟩ := exists_affine_cover X
    refine GrothendieckTopology.superset_covering _ ?_ hf
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact Presieve.in_coverByImage _ (f i)

/-- The Zariski topology on affine schemes over `S`, induced from schemes over `S`. -/
def zariskiAffine (S : Scheme.{u}) : GrothendieckTopology (AffineOver S) :=
  (affineToOver S).inducedTopology (zariskiOver S)

instance : (affineToOver S).IsDenseSubsite (zariskiAffine S) (zariskiOver S) := by
  dsimp [zariskiAffine]
  infer_instance

instance : Functor.IsOneHypercoverDense.{u} (affineToOver S) (zariskiAffine S) (zariskiOver S) :=
  Functor.IsOneHypercoverDense.of_hasPullbacks exists_affine_cover

/-- Restriction of Zariski sheaves of `u`-small sets on schemes over `S` to affine schemes over
`S` is an equivalence. -/
instance restrictAffine_isEquivalence :
    ((affineToOver S).sheafPushforwardContinuous (Type u) (zariskiAffine S)
      (zariskiOver S)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _

/-- thSz9ZHDK9o-17450 (4:50:50) [prop] The comparison lemma: restriction of Zariski sheaves on
schemes over `S` (`S = Spec k`: on `k`-schemes) to affine schemes over `S` is an equivalence of
categories (sheaves of `u`-small sets, `u` being the universe of the schemes). -/
@[buffalo "thSz9ZHDK9o-17450"]
def prop_17450_equivalence (S : Scheme.{u}) :
    Sheaf (zariskiOver S) (Type u) ≌ Sheaf (zariskiAffine S) (Type u) :=
  ((affineToOver S).sheafPushforwardContinuous (Type u) (zariskiAffine S)
    (zariskiOver S)).asEquivalence

/-- The equivalence of the comparison lemma is restriction. -/
theorem prop_17450_functor (F : Sheaf (zariskiOver S) (Type u)) :
    ((prop_17450_equivalence S).functor.obj F).obj = (affineToOver S).op ⋙ F.obj :=
  rfl

/-! ### Coverings of affine objects -/

/-- The ring of an affine object. -/
abbrev AffineOver.ring (X : AffineOver S) : CommRingCat.{u} := X.left.unop

/-- The ring homomorphism of a morphism of affine objects. -/
abbrev ringMap {X Y : AffineOver S} (g : Y ⟶ X) : X.ring →+* Y.ring := g.left.unop.hom

theorem ringMap_comp {X Y Z : AffineOver S} (h : Z ⟶ Y) (g : Y ⟶ X) (x : X.ring) :
    ringMap (h ≫ g) x = ringMap h (ringMap g x) :=
  rfl

/-- The sieve of the morphisms `Y ⟶ X` making one of the `aᵢ` invertible. -/
def stdSieve (X : AffineOver S) {ι : Type*} (a : ι → X.ring) : Sieve X where
  arrows _ g := ∃ i, IsUnit (ringMap g (a i))
  downward_closed := by
    rintro Y Z g ⟨i, hi⟩ h
    exact ⟨i, by rw [ringMap_comp]; exact hi.map (ringMap h)⟩

theorem stdSieve_pullback {X Y : AffineOver S} {ι : Type*} (a : ι → X.ring) (g : Y ⟶ X) :
    (stdSieve X a).pullback g = stdSieve Y (fun i => ringMap g (a i)) := by
  ext Z h
  exact Iff.rfl

/-- The localization `X_a = Spec R_a` of an affine object `X = Spec R`. -/
def loc (X : AffineOver S) (a : X.ring) : AffineOver S :=
  affineObj (R := .of (Localization.Away a))
    (Spec.map (CommRingCat.ofHom (algebraMap X.ring (Localization.Away a))) ≫ X.hom)

/-- The morphism `Spec R_a ⟶ Spec R`. -/
def locMap (X : AffineOver S) (a : X.ring) : loc X a ⟶ X :=
  CostructuredArrow.homMk (Quiver.Hom.op (CommRingCat.ofHom
    (algebraMap X.ring (Localization.Away a)))) rfl

theorem ringMap_locMap (X : AffineOver S) (a : X.ring) :
    ringMap (locMap X a) = algebraMap X.ring (Localization.Away a) :=
  rfl

/-- A morphism making `a` invertible factors through `Spec R_a`. -/
theorem exists_fac_loc {X Y : AffineOver S} (a : X.ring) (g : Y ⟶ X)
    (h : IsUnit (ringMap g a)) : ∃ l : Y ⟶ loc X a, l ≫ locMap X a = g := by
  let φ : Localization.Away a →+* Y.ring := IsLocalization.Away.lift a h
  have hφ : CommRingCat.ofHom (algebraMap X.ring (Localization.Away a)) ≫ CommRingCat.ofHom φ =
      g.left.unop := by
    ext x
    exact IsLocalization.Away.lift_eq a h x
  have e : Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap X.ring (Localization.Away a))) =
        Spec.map g.left.unop := by
    rw [← Spec.map_comp, hφ]
  refine ⟨CostructuredArrow.homMk (Quiver.Hom.op (CommRingCat.ofHom φ)) ?_, ?_⟩
  · have hw : Spec.map g.left.unop ≫ X.hom = Y.hom := CostructuredArrow.w g
    change Spec.map (CommRingCat.ofHom φ) ≫ (Spec.map _ ≫ X.hom) = Y.hom
    rw [← Category.assoc, e, hw]
  · apply CostructuredArrow.hom_ext
    exact Quiver.Hom.unop_inj hφ

theorem stdSieve_locMap (X : AffineOver S) {ι : Type*} (a : ι → X.ring) (i : ι) :
    stdSieve X a (locMap X (a i)) :=
  ⟨i, show IsUnit (algebraMap X.ring (Localization.Away (a i)) (a i)) from
    IsLocalization.Away.algebraMap_isUnit (a i)⟩

/-- The sieve `stdSieve X a` is generated by the `Spec R_{aᵢ} ⟶ Spec R`. -/
theorem stdSieve_eq (X : AffineOver S) {ι : Type*} (a : ι → X.ring) :
    stdSieve X a = Sieve.ofArrows (fun i => loc X (a i)) (fun i => locMap X (a i)) := by
  apply le_antisymm
  · rintro Y g ⟨i, hi⟩
    obtain ⟨l, rfl⟩ := exists_fac_loc (a i) g hi
    exact ⟨_, l, _, ⟨i⟩, rfl⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact stdSieve_locMap X a i

/-- A morphism is in the image of a sieve under the inclusion iff it is in the sieve. -/
theorem functorPushforward_map_iff {X Y : AffineOver S} (T : Sieve X) (g : Y ⟶ X) :
    T.functorPushforward (affineToOver S) ((affineToOver S).map g) ↔ T g := by
  constructor
  · rintro ⟨Z, g', h, hg', e⟩
    have : g = (affineToOver S).preimage h ≫ g' := by
      apply (affineToOver S).map_injective
      rw [Functor.map_comp, Functor.map_preimage, e]
    rw [this]
    exact T.downward_closed hg' _
  · exact Sieve.image_mem_functorPushforward _ _

/-- The localizations at elements generating the unit ideal form a covering. -/
theorem stdSieve_mem (X : AffineOver S) {ι : Type u} (a : ι → X.ring)
    (ha : Ideal.span (Set.range a) = ⊤) : stdSieve X a ∈ zariskiAffine S X := by
  rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff (J := zariskiAffine S)
    (K := zariskiOver S) (G := affineToOver S), stdSieve_eq, Sieve.functorPushforward_ofArrows,
    GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact (Scheme.affineOpenCoverOfSpanRangeEqTop (R := X.ring) a
    ha).openCover.mem_grothendieckTopology

/-- A sieve of an affine object `Spec R` is a Zariski covering iff it contains the
`Spec R_{a₁}, …, Spec R_{aₙ}` for some `a₁, …, aₙ` generating the unit ideal. -/
theorem mem_zariskiAffine_iff {X : AffineOver S} {T : Sieve X} :
    T ∈ zariskiAffine S X ↔ ∃ (n : ℕ) (a : Fin n → X.ring),
      Ideal.span (Set.range a) = ⊤ ∧ ∀ i, T (locMap X (a i)) := by
  constructor
  · intro hT
    rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff (J := zariskiAffine S)
      (K := zariskiOver S) (G := affineToOver S)] at hT
    obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_zariskiOver hT
    let Y : Scheme.{u} := Spec X.ring
    let 𝒱 : Y.OpenCover := 𝒰
    have key : ∀ x : Y, ∃ b : X.ring, x ∈ PrimeSpectrum.basicOpen b ∧ T (locMap X b) := by
      intro x
      obtain ⟨y, hy⟩ := 𝒱.covers x
      have hx : x ∈ (𝒱.f (𝒱.idx x)).opensRange := ⟨y, hy⟩
      obtain ⟨_, ⟨b, rfl⟩, hxb, hbU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx
          (𝒱.f (𝒱.idx x)).opensRange.isOpen
      refine ⟨b, hxb, ?_⟩
      rw [← functorPushforward_map_iff]
      let g : Spec (.of (Localization.Away b)) ⟶ Y :=
        Spec.map (CommRingCat.ofHom (algebraMap X.ring (Localization.Away b)))
      have hg : Set.range g ⊆ Set.range (𝒱.f (𝒱.idx x)) := by
        have h1 := PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
        exact (Eq.subset h1).trans hbU
      let l := IsOpenImmersion.lift (𝒱.f (𝒱.idx x)) g hg
      have hl : l ≫ 𝒱.f (𝒱.idx x) = g := IsOpenImmersion.lift_fac _ _ hg
      have hfac : (affineToOver S).map (locMap X b) =
          Over.homMk (U := (affineToOver S).obj (loc X b))
            (V := coverObj ((affineToOver S).obj X) 𝒰 (𝒱.idx x)) l
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) hl)) ≫
            coverMap ((affineToOver S).obj X) 𝒰 (𝒱.idx x) := by
        apply Over.OverMorphism.ext
        exact hl.symm
      rw [hfac]
      exact Sieve.downward_closed _ (h𝒰 _) _
    choose b hb hbT using key
    have hspan : Ideal.span (Set.range b) = ⊤ := by
      rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff]
      exact top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hb x⟩
    obtain ⟨t, ht, hts⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
    refine ⟨t.card, fun i => (t.equivFin.symm i : X.ring), ?_, fun i => ?_⟩
    · rw [← hts]
      congr 1
      ext r
      constructor
      · rintro ⟨i, rfl⟩
        exact (t.equivFin.symm i).property
      · intro hr
        exact ⟨t.equivFin ⟨r, hr⟩, by simp⟩
    · obtain ⟨x, hx⟩ := ht (t.equivFin.symm i).property
      change T (locMap X (t.equivFin.symm i : X.ring))
      rw [← hx]
      exact hbT x
  · rintro ⟨n, a, ha, hT⟩
    have hr : Set.range (a ∘ ULift.down.{u}) = Set.range a :=
      ULift.down_surjective.range_comp a
    refine GrothendieckTopology.superset_covering _ ?_
      (stdSieve_mem X (a ∘ ULift.down.{u}) (by rw [hr, ha]))
    rw [stdSieve_eq, Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hT _

/-! ### Exactness on the localizations -/

/-- The exactness of `F(R) → ∏ F(R_{aᵢ}) ⇉ ∏ F(R_{aᵢaⱼ})`: every family of elements of the
`F(R_{aᵢ})` with the same images in the `F(R_{aᵢaⱼ})` comes from a unique element of `F(R)`. The
two maps to `R_{aᵢaⱼ}` are expressed by an arbitrary object `W = Spec R_{aᵢaⱼ}` through the maps
`p : W ⟶ Spec R_{aᵢ}` and `q : W ⟶ Spec R_{aⱼ}` over `Spec R`. -/
def IsExactOn (F : (AffineOver S)ᵒᵖ ⥤ Type w) (X : AffineOver S) {ι : Type*}
    (a : ι → X.ring) : Prop :=
  ∀ x : ∀ i, F.obj (op (loc X (a i))),
    (∀ (i j : ι) (p : loc X (a i * a j) ⟶ loc X (a i)) (q : loc X (a i * a j) ⟶ loc X (a j)),
      p ≫ locMap X (a i) = locMap X (a i * a j) → q ≫ locMap X (a j) = locMap X (a i * a j) →
        F.map p.op (x i) = F.map q.op (x j)) →
      ∃! s : F.obj (op X), ∀ i, F.map (locMap X (a i)).op s = x i

/-- `Spec R_a ⟶ Spec R` is a monomorphism. -/
instance (X : AffineOver S) (a : X.ring) : Mono (locMap X a) := by
  refine ⟨fun {Y} f g h => ?_⟩
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  have key : ∀ f g : Localization.Away a →+* Y.ring,
      f.comp (algebraMap X.ring _) = g.comp (algebraMap X.ring _) → f = g :=
    fun f g h => IsLocalization.ringHom_ext (Submonoid.powers a) h
  exact key _ _ (congrArg (fun k => k.left.unop.hom) h)

/-- The sheaf condition for the family of localizations is the exactness of the sequence. -/
theorem isSheafFor_stdSieve_iff (F : (AffineOver S)ᵒᵖ ⥤ Type w) (X : AffineOver S) {ι : Type*}
    (a : ι → X.ring) : (stdSieve X a).arrows.IsSheafFor F ↔ IsExactOn F X a := by
  rw [stdSieve_eq, Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_arrows_iff]
  refine forall_congr' fun x => ?_
  refine imp_congr ⟨fun h i j p q hp hq => h i j _ p q (hp.trans hq.symm), ?_⟩ Iff.rfl
  intro h i j Z gi gj hg
  have hu : IsUnit (ringMap (gi ≫ locMap X (a i)) (a i * a j)) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · exact ((stdSieve X fun _ : Unit => a i).downward_closed
        (stdSieve_locMap X (fun _ : Unit => a i) ()) gi).choose_spec
    · rw [hg]
      exact ((stdSieve X fun _ : Unit => a j).downward_closed
        (stdSieve_locMap X (fun _ : Unit => a j) ()) gj).choose_spec
  obtain ⟨l, hl⟩ := exists_fac_loc (a i * a j) _ hu
  have hij : IsUnit (algebraMap X.ring (Localization.Away (a i * a j)) (a i * a j)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hij
  obtain ⟨p, hp⟩ := exists_fac_loc (a i) (locMap X (a i * a j)) (isUnit_of_mul_isUnit_left hij)
  obtain ⟨q, hq⟩ := exists_fac_loc (a j) (locMap X (a i * a j)) (isUnit_of_mul_isUnit_right hij)
  have e1 : gi = l ≫ p := by
    rw [← cancel_mono (locMap X (a i)), Category.assoc, hp, hl]
  have e2 : gj = l ≫ q := by
    rw [← cancel_mono (locMap X (a j)), Category.assoc, hq, hl, hg]
  rw [e1, e2, op_comp, op_comp, F.map_comp, F.map_comp, types_comp_apply, types_comp_apply,
    h i j p q hp hq]

/-- thSz9ZHDK9o-19365 (5:22:45) [prop] A functor `F` on `S`-algebras (rings `R` with
`Spec R ⟶ S`; for `S = Spec k`, `k`-algebras) is a Zariski sheaf iff for all `f₁, …, fₙ ∈ R`
generating the unit ideal the sequence `F(R) → ∏ F(R_{fᵢ}) ⇉ ∏ F(R_{fᵢfⱼ})` is exact. -/
@[buffalo "thSz9ZHDK9o-19365"]
theorem prop_19365_iff (F : (AffineOver S)ᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (zariskiAffine S) F ↔
      ∀ (X : AffineOver S) (n : ℕ) (f : Fin n → X.ring),
        Ideal.span (Set.range f) = ⊤ → IsExactOn F X f := by
  constructor
  · intro h X n f hf
    rw [← isSheafFor_stdSieve_iff]
    exact h _ (mem_zariskiAffine_iff.2 ⟨n, f, hf, stdSieve_locMap X f⟩)
  · intro h X T hT
    obtain ⟨n, f, hf, hT⟩ := mem_zariskiAffine_iff.1 hT
    refine Presieve.isSheafFor_subsieve F (S := stdSieve X f) ?_ fun Y g => ?_
    · have : stdSieve X f ≤ T := by
        rw [stdSieve_eq, Sieve.ofArrows, Sieve.generate_le_iff]
        rintro _ _ ⟨i⟩
        exact hT i
      exact this
    · rw [stdSieve_pullback, isSheafFor_stdSieve_iff]
      refine h Y n _ ?_
      have : Set.range (fun i => ringMap g (f i)) = ringMap g '' Set.range f :=
        Set.range_comp (ringMap g) f
      rw [this, ← Ideal.map_span, hf, Ideal.map_top]

/-- thSz9ZHDK9o-19428 (5:23:48) [prop] A functor `G` on `S`-algebras which is a sheaf (exact on
the localizations at elements generating the unit ideal) extends to a Zariski sheaf on schemes
over `S`, and the extension is unique up to a unique isomorphism. -/
@[buffalo "thSz9ZHDK9o-19428"]
theorem prop_19428_exists (G : (AffineOver S)ᵒᵖ ⥤ Type u)
    (hG : ∀ (X : AffineOver S) (n : ℕ) (f : Fin n → X.ring),
      Ideal.span (Set.range f) = ⊤ → IsExactOn G X f) :
    ∃ (F : Sheaf (zariskiOver S) (Type u)) (e : (affineToOver S).op ⋙ F.obj ≅ G),
      ∀ (F' : Sheaf (zariskiOver S) (Type u)) (e' : (affineToOver S).op ⋙ F'.obj ≅ G),
        ∃! i : F' ≅ F, Functor.whiskerLeft (affineToOver S).op i.hom.hom ≫ e.hom = e'.hom := by
  have hs : Presheaf.IsSheaf (zariskiAffine S) G :=
    (isSheaf_iff_isSheaf_of_type _ _).2 ((prop_19365_iff G).2 hG)
  let E := (affineToOver S).sheafPushforwardContinuous (Type u) (zariskiAffine S) (zariskiOver S)
  let G' : Sheaf (zariskiAffine S) (Type u) := ⟨G, hs⟩
  let ε : E.obj (E.objPreimage G') ≅ G' := E.objObjPreimageIso G'
  let e := (sheafToPresheaf _ _).mapIso ε
  refine ⟨E.objPreimage G', e, fun F' e' => ?_⟩
  let η : E.obj F' ≅ G' :=
    (fullyFaithfulSheafToPresheaf (zariskiAffine S) (Type u)).preimageIso e'
  have hη : η.hom.hom = e'.hom := rfl
  refine ⟨E.preimageIso (η ≪≫ ε.symm), ?_, fun i hi => ?_⟩
  · have h1 : E.map (E.preimageIso (η ≪≫ ε.symm)).hom ≫ ε.hom = η.hom := by simp
    exact congrArg (fun k => k.hom) h1
  · ext1
    apply E.map_injective
    rw [← cancel_mono ε.hom]
    have h1 : E.map (E.preimageIso (η ≪≫ ε.symm)).hom ≫ ε.hom = η.hom := by simp
    rw [h1]
    apply (sheafToPresheaf _ _).map_injective
    exact hi

/-- thSz9ZHDK9o-20737 (5:45:37) [prop] For a Zariski sheaf `F` on schemes over `S`
(`S = Spec k`) and subfunctors `F_i ⊂ F`, the `F_i` cover `F` (their sheafified union is `F`) iff
for every `S`-algebra `R` and every `a ∈ F(R)` there are `f₁, …, fₙ ∈ R` generating the unit ideal
and indices `i(α)` with `a|_{R_{f_α}} ∈ F_{i(α)}(R_{f_α})`. -/
@[buffalo "thSz9ZHDK9o-20737"]
theorem prop_20737_iff (F : Sheaf (zariskiOver S) (Type u)) {ι : Type*}
    (G : ι → Subfunctor F.obj) :
    (⨆ i, G i).sheafify (zariskiOver S) = ⊤ ↔
      ∀ (X : AffineOver S) (a : F.obj.obj (op ((affineToOver S).obj X))),
        ∃ (n : ℕ) (f : Fin n → X.ring), Ideal.span (Set.range f) = ⊤ ∧
          ∀ α, ∃ i, F.obj.map ((affineToOver S).map (locMap X (f α))).op a ∈
            (G i).obj (op ((affineToOver S).obj (loc X (f α)))) := by
  constructor
  · intro h X a
    have ha : (⨆ i, G i).sieveOfSection a ∈ zariskiOver S ((affineToOver S).obj X) := by
      have : a ∈ ((⨆ i, G i).sheafify (zariskiOver S)).obj (op ((affineToOver S).obj X)) := by
        rw [h]; trivial
      exact this
    have h2 : ((⨆ i, G i).sieveOfSection a).functorPullback (affineToOver S) ∈
        zariskiAffine S X := by
      rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff (J := zariskiAffine S)
        (K := zariskiOver S) (G := affineToOver S)]
      exact Functor.IsCoverDense.functorPullback_pushforward_covering ⟨_, ha⟩
    obtain ⟨n, f, hf, hT⟩ := mem_zariskiAffine_iff.1 h2
    refine ⟨n, f, hf, fun α => ?_⟩
    have := hT α
    simpa [Subfunctor.iSup_obj] using this
  · intro h
    refine le_antisymm le_top fun U s _ => ?_
    change (⨆ i, G i).sieveOfSection s ∈ zariskiOver S U.unop
    obtain ⟨κ, V, g, hg⟩ := exists_affine_cover U.unop
    refine GrothendieckTopology.transitive _ hg _ ?_
    rintro Y _ ⟨_, p, _, ⟨i⟩, rfl⟩
    rw [Sieve.pullback_comp]
    refine GrothendieckTopology.pullback_stable _ _ ?_
    obtain ⟨n, f, hf, hα⟩ := h (V i) (F.obj.map (g i).op s)
    have hm := mem_zariskiAffine_iff.2 ⟨n, f, hf, stdSieve_locMap (V i) f⟩
    rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff (J := zariskiAffine S)
        (K := zariskiOver S) (G := affineToOver S), stdSieve_eq,
      Sieve.functorPushforward_ofArrows] at hm
    refine GrothendieckTopology.superset_covering _ ?_ hm
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨α⟩
    obtain ⟨j, hj⟩ := hα α
    change F.obj.map _ s ∈ (⨆ i, G i).obj _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨j, ?_⟩
    rw [op_comp, F.obj.map_comp]
    exact hj

/-! ### Reduction to affine coverings -/

/-- thSz9ZHDK9o-19171 (5:19:31) [prop] A presheaf on schemes over `S` is a Zariski sheaf as soon
as it satisfies the sheaf condition for the coverings by families of affine open immersions; on
affine objects the coverings by the open sets `D(f)` suffice (`prop_19365_iff`). -/
@[buffalo "thSz9ZHDK9o-19171"]
theorem prop_19171_affine (F : (Over S)ᵒᵖ ⥤ Type w) :
    Presieve.IsSheaf (zariskiOver S) F ↔
      ∀ (X : Over S) (𝒰 : Scheme.OpenCover.{u} X.left), (∀ i, IsAffine (𝒰.X i)) →
        (Presieve.ofArrows (coverObj X 𝒰) (coverMap X 𝒰)).IsSheafFor F := by
  constructor
  · intro h X 𝒰 _
    rw [Presieve.isSheafFor_iff_generate]
    exact h _ (coverMap_mem X 𝒰)
  · intro h X T hT
    have key : ∀ {Y : Over S} {R : Sieve Y}, R ∈ zariskiOver S Y →
        ∃ 𝒱 : Scheme.OpenCover.{u} Y.left, (∀ i, IsAffine (𝒱.X i)) ∧
          Sieve.ofArrows (coverObj Y 𝒱) (coverMap Y 𝒱) ≤ R := by
      intro Y R hR
      obtain ⟨𝒰, h𝒰⟩ := exists_cover_of_mem_zariskiOver hR
      refine ⟨𝒰.affineRefinement.openCover, fun i => ?_, ?_⟩
      · exact inferInstanceAs (IsAffine (Spec _))
      · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
        rintro ⟨i, j⟩
        have : coverMap Y 𝒰.affineRefinement.openCover ⟨i, j⟩ =
            Over.homMk ((𝒰.X i).affineCover.f j) (Category.assoc _ _ _).symm ≫
              coverMap Y 𝒰 i := by
          apply Over.OverMorphism.ext
          rfl
        rw [this]
        exact R.downward_closed (h𝒰 i) _
    obtain ⟨𝒱, h𝒱, hle⟩ := key hT
    refine Presieve.isSheafFor_subsieve_aux F (S := Sieve.ofArrows _ (coverMap X 𝒱)) hle ?_ ?_
    · exact (Presieve.isSheafFor_iff_generate _).1 (h X 𝒱 h𝒱)
    · intro Y f _
      obtain ⟨𝒲, h𝒲, hle'⟩ := key ((zariskiOver S).pullback_stable f (coverMap_mem X 𝒱))
      have h1 := ((Presieve.isSheafFor_iff_generate _).1 (h Y 𝒲 h𝒲)).isSeparatedFor
      intro x t₁ t₂ ht₁ ht₂
      exact h1.ext fun Z g hg => (ht₁ g (hle' _ hg)).trans (ht₂ g (hle' _ hg)).symm

/-- thSz9ZHDK9o-16339 (4:32:19) [prop] For a Zariski sheaf `F` and a scheme `Y`, covered by
affines `Y_i` whose intersections `Y_i ∩ Y_j` are covered by affines `Y_{ijk}`, `F(Y)` is the
projective limit of the diagram of the `F(Y_i)` and `F(Y_{ijk})`; all these values are taken on
affine schemes. -/
@[buffalo "thSz9ZHDK9o-16339"]
theorem prop_16339_isLimit (F : Sheaf Scheme.zariskiTopology.{u} (Type w)) (Y : Scheme.{u}) :
    Nonempty (IsLimit (Y.affineOneHypercover.multifork F.obj)) ∧
      (∀ i, IsAffine (Y.affineOneHypercover.X i)) ∧
      ∀ i j k, IsAffine (Y.affineOneHypercover.Y (i₁ := i) (i₂ := j) k) :=
  ⟨⟨Y.affineOneHypercover.isLimitMultifork F⟩,
    fun _ => inferInstanceAs (IsAffine (Spec _)), fun _ _ _ => inferInstanceAs (IsAffine (Spec _))⟩

end

end Buffalo.AG.Part04
