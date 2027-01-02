/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart02b
public import StacksFrontier.Topology.Sober.Soberification
import Grothendieck.Attr
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Buffalo, algebraic geometry, part 02 (d): sums and very dense subspaces

Complements to the entries of part 02 that were only partly formalised:

* a morphism from an affine space `Z` to a finite sum `∐ X_i` is the same as a decomposition of
  `Z` as a sum `∐ Z_i` with morphisms `Z_i → X_i` (`prop_21041_equiv`);
* if `X₀` is very dense in `X`, the inverse image `Sh(X) → Sh(X₀)` is an equivalence
  (`prop_28472_sheaves`); conversely, if it is faithful, or conservative, `X₀` is very dense
  (`prop_28537_sheaves`);
* if moreover `X` is sober, it is homeomorphic to the sober space associated to `X₀`
  (`prop_28667_homeo`), and determined by `X₀` up to homeomorphism;
* the closed, open, locally closed, irreducible closed subsets and the irreducible components of
  `X` and of `X₀` correspond by intersection (`veryDense_bijOn`), in particular for `X = Spec A`
  and `X₀ = X(k)` (`prop_29114_sets`).

## References

* the Buffalo lectures on algebraic geometry (1973), 5 June 1973, video `51wmmpHand0`,
  5:50:41–8:05:14 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace Buffalo.AG.Part02

noncomputable section

/-! ### Morphisms to a finite sum -/

section Sum

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] (A : ι → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] (C : Type*) [CommRing C] [Algebra k C]

/-- The ring of the open and closed part of `V_C` where the idempotent `e` is `1`. -/
abbrev Piece {C : Type*} [CommRing C] (e : C) : Type _ := C ⧸ Ideal.span {1 - e}

/-- The isomorphism `C ≃ ∏ C_i` attached to a decomposition of `V_C`. -/
def pieceEquiv {C : Type*} [CommRing C] [Algebra k C] {e : ι → C}
    (he : CompleteOrthogonalIdempotents e) : C ≃ₐ[k] ∀ i, Piece (e i) :=
  AlgEquiv.ofBijective (AlgHom.pi fun _ => Ideal.Quotient.mkₐ k _) he.bijective_pi

/-- The morphism `V_C = ∐ Z_i → ∐ X_i` defined by a decomposition and morphisms `Z_i → X_i`. -/
def ofDecomp (d : Σ e : {e : ι → C // CompleteOrthogonalIdempotents e},
    ∀ i, A i →ₐ[k] Piece (e.val i)) : (∀ i, A i) →ₐ[k] C :=
  (pieceEquiv (k := k) d.1.property).symm.toAlgHom.comp
    (AlgHom.pi fun i => (d.2 i).comp (Pi.evalAlgHom k A i))

theorem mk_ofDecomp (d : Σ e : {e : ι → C // CompleteOrthogonalIdempotents e},
    ∀ i, A i →ₐ[k] Piece (e.val i)) (a : ∀ i, A i) (i : ι) :
    Ideal.Quotient.mk _ (ofDecomp A C d a) = d.2 i (a i) :=
  congrFun ((pieceEquiv (k := k) d.1.property).apply_symm_apply _) i

theorem piece_ext {C : Type*} [CommRing C] {e : ι → C} (he : CompleteOrthogonalIdempotents e)
    {x y : C} (h : ∀ i, Ideal.Quotient.mk (Ideal.span {1 - e i}) x = Ideal.Quotient.mk _ y) :
    x = y :=
  he.bijective_pi.1 (_root_.funext h)

open scoped Classical in
theorem ofDecomp_single (d : Σ e : {e : ι → C // CompleteOrthogonalIdempotents e},
    ∀ i, A i →ₐ[k] Piece (e.val i)) (i : ι) :
    ofDecomp A C d (Pi.single i 1) = d.1.val i := by
  refine piece_ext d.1.property fun j => ?_
  rw [mk_ofDecomp]
  obtain rfl | hj := eq_or_ne j i
  · rw [Pi.single_eq_same, map_one, eq_comm, ← map_one (Ideal.Quotient.mk _), eq_comm,
      Ideal.Quotient.eq]
    exact Ideal.subset_span rfl
  · rw [Pi.single_eq_of_ne hj, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    refine ⟨d.1.val i, ?_⟩
    rw [sub_mul, one_mul, d.1.property.ortho hj, sub_zero]

theorem ofDecomp_injective : Function.Injective (ofDecomp (k := k) A C) := by
  classical
  rintro ⟨⟨e, he⟩, u⟩ ⟨⟨e', he'⟩, u'⟩ h
  obtain rfl : e = e' := _root_.funext fun i => by
    exact (ofDecomp_single A C ⟨⟨e, he⟩, u⟩ i).symm.trans
      ((DFunLike.congr_fun h _).trans (ofDecomp_single A C ⟨⟨e', he'⟩, u'⟩ i))
  congr
  funext i
  ext a
  have h1 := mk_ofDecomp A C ⟨⟨e, he⟩, u⟩ (Pi.single i a) i
  have h2 := mk_ofDecomp A C ⟨⟨e, he⟩, u'⟩ (Pi.single i a) i
  rw [Pi.single_eq_same] at h1 h2
  rw [← h1, ← h2, h]

theorem ofDecomp_surjective : Function.Surjective (ofDecomp (k := k) A C) := by
  classical
  intro φ
  have he : CompleteOrthogonalIdempotents fun i => φ (Pi.single i 1) :=
    prop_21041 k A φ
  have key : ∀ (i : ι) (a : ∀ i, A i),
      Ideal.Quotient.mk (Ideal.span {1 - φ (Pi.single i 1)}) (φ (Pi.single i (a i))) =
        Ideal.Quotient.mk _ (φ a) := by
    intro i a
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨-φ a, ?_⟩
    have : Pi.single i (a i) = Pi.single i 1 * a := by
      rw [← Pi.single_mul_left, one_mul]
    rw [this, map_mul]
    ring
  let u (i : ι) : A i →ₐ[k] Piece (φ (Pi.single i 1)) :=
    { toFun a := Ideal.Quotient.mk _ (φ (Pi.single i a))
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk _), eq_comm, Ideal.Quotient.eq]
        exact Ideal.subset_span rfl
      map_mul' a b := by rw [Pi.single_mul, map_mul, map_mul]
      map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
      map_add' a b := by rw [Pi.single_add, map_add, map_add]
      commutes' c := by
        have := key i (algebraMap k (∀ i, A i) c)
        rw [AlgHom.commutes] at this
        exact this }
  refine ⟨⟨⟨_, he⟩, u⟩, AlgHom.ext fun a => piece_ext he fun i => ?_⟩
  exact (mk_ofDecomp A C ⟨⟨_, he⟩, u⟩ a i).trans (key i a)

/-- 51wmmpHand0-21041 (5:50:41) [prop] For `Z = V_C` affine, a morphism `Z → ∐_i X_i` to a finite
sum of affine spaces `X_i = V_{A_i}`, i.e. a homomorphism `∏ A_i → C`, is equivalent to a
decomposition `Z = ∐ Z_i` (a complete family of orthogonal idempotents `e_i` of `C`, the ring of
`Z_i` being `C/(1 - e_i)`) together with morphisms `Z_i → X_i`, i.e. homomorphisms
`A_i → C/(1 - e_i)`. The correspondence is characterised by `mk_ofDecomp`: on `Z_i` the morphism
is the given one. -/
@[buffalo "51wmmpHand0-21041"]
def prop_21041_equiv : (Σ e : {e : ι → C // CompleteOrthogonalIdempotents e},
    ∀ i, A i →ₐ[k] Piece (e.val i)) ≃ ((∀ i, A i) →ₐ[k] C) :=
  Equiv.ofBijective (ofDecomp A C) ⟨ofDecomp_injective A C, ofDecomp_surjective A C⟩

end Sum

/-! ### Sheaves on a very dense subspace -/

section Sheaves

variable {X : TopCat.{u}} (X₀ : Set X)

/-- The inclusion of a subspace. -/
abbrev inclTop : TopCat.of X₀ ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

theorem opensMap_isEquivalence (h : VeryDense X₀) : (Opens.map (inclTop X₀)).IsEquivalence :=
  inferInstanceAs (prop_28472 X₀ h).equivalence.functor.IsEquivalence

theorem isDenseSubsite_opensMap (h : VeryDense X₀) :
    (Opens.map (inclTop X₀)).IsDenseSubsite (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of X₀)) := by
  have := opensMap_isEquivalence X₀ h
  refine { functorPushforward_mem_iff := fun {U S} => ⟨fun hS x hx => ?_, fun hS x hx => ?_⟩ }
  · let W : Opens X := ⨆ V : {V : Opens X // ∃ f : V ⟶ U, S f}, V.val
    have hWU : W = U := h (by
      ext y
      refine ⟨fun ⟨hy, hy0⟩ => ⟨?_, hy0⟩, fun ⟨hy, hy0⟩ => ⟨?_, hy0⟩⟩
      · obtain ⟨⟨V, f, _⟩, hV⟩ := Opens.mem_iSup.1 hy
        exact f.le hV
      · obtain ⟨V, -, ⟨Z, g, i, hg, -⟩, hV⟩ := hS ⟨y, hy0⟩ hy
        exact Opens.mem_iSup.2 ⟨⟨Z, g, hg⟩, i.le hV⟩)
    obtain ⟨⟨V, f, hf⟩, hV⟩ := Opens.mem_iSup.1 (hWU.symm ▸ hx : x ∈ W)
    exact ⟨V, f, hf, hV⟩
  · obtain ⟨V, f, hf, hV⟩ := hS x.val hx
    exact ⟨(Opens.map (inclTop X₀)).obj V, (Opens.map (inclTop X₀)).map f,
      Sieve.image_mem_functorPushforward _ _ hf, hV⟩

/-- 51wmmpHand0-28472 (7:54:32) [prop] If `X₀` is very dense in `X`, the inverse image functor
`Sh(X) → Sh(X₀)` is an equivalence of categories (and so is the direct image `Sh(X₀) → Sh(X)`). -/
@[buffalo "51wmmpHand0-28472"]
theorem prop_28472_sheaves (h : VeryDense X₀) :
    (TopCat.Sheaf.pullback (Type u) (inclTop X₀)).IsEquivalence ∧
      (TopCat.Sheaf.pushforward (Type u) (inclTop X₀)).IsEquivalence := by
  have := isDenseSubsite_opensMap X₀ h
  have h1 : (TopCat.Sheaf.pushforward (Type u) (inclTop X₀)).IsEquivalence :=
    inferInstanceAs (((Opens.map (inclTop X₀)).sheafPushforwardContinuous _ _ _).IsEquivalence)
  exact ⟨(TopCat.Sheaf.pullbackPushforwardAdjunction _ _).isEquivalence_left_of_isEquivalence_right,
    h1⟩

instance subcanonical_opens (Y : TopCat.{u}) :
    (Opens.grothendieckTopology Y).Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun U V S hS x _ => ?_
  have hV : V ≤ U := fun y hy => by
    obtain ⟨W, f, hf, hW⟩ := hS y hy
    exact (x f hf).le hW
  exact ⟨homOfLE hV, fun _ _ _ => Subsingleton.elim (α := (_ ⟶ _)) _ _,
    fun _ _ => Subsingleton.elim (α := (_ ⟶ _)) _ _⟩

/-- For `U ⊆ V` with the same trace on `X₀`, the inverse image on `X₀` of the inclusion of the
subsheaves `U ⊆ V` of the final sheaf is an isomorphism. -/
theorem isIso_pullback_yoneda {U V : Opens X} (i : U ⟶ V)
    (h : (U : Set X) ∩ X₀ = (V : Set X) ∩ X₀) :
    IsIso ((TopCat.Sheaf.pullback (Type u) (inclTop X₀)).map
      ((Opens.grothendieckTopology X).yoneda.map i)) := by
  have hUV : (Opens.map (inclTop X₀)).obj U = (Opens.map (inclTop X₀)).obj V := by
    ext x
    exact (and_iff_left x.property).symm.trans
      ((Set.ext_iff.1 h x.val).trans (and_iff_left x.property))
  have hiso : IsIso ((Opens.map (inclTop X₀)).map i) := by
    refine ⟨eqToHom hUV.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) (inclTop X₀)
  refine isIso_of_coyoneda_map_bijective _ fun F => ?_
  have key : ∀ g, (adj.homEquiv _ F)
      ((TopCat.Sheaf.pullback (Type u) (inclTop X₀)).map
        ((Opens.grothendieckTopology X).yoneda.map i) ≫ g) =
      (Opens.grothendieckTopology X).yoneda.map i ≫ adj.homEquiv _ F g :=
    fun g => adj.homEquiv_naturality_left _ _
  have hb : Function.Bijective fun g : (Opens.grothendieckTopology X).yoneda.obj V ⟶
      (TopCat.Sheaf.pushforward (Type u) (inclTop X₀)).obj F =>
        (Opens.grothendieckTopology X).yoneda.map i ≫ g := by
    have h1 : Function.Bijective (((TopCat.Sheaf.pushforward (Type u) (inclTop X₀)).obj
        F).obj.map i.op) := by
      change Function.Bijective (F.obj.map ((Opens.map (inclTop X₀)).map i).op)
      rw [← isIso_iff_bijective]
      infer_instance
    have h2 := ((Opens.grothendieckTopology X).yonedaEquiv.symm.bijective.comp h1).comp
      ((Opens.grothendieckTopology X).yonedaEquiv (X := V)
        (F := (TopCat.Sheaf.pushforward (Type u) (inclTop X₀)).obj F)).bijective
    convert h2 using 1
    funext g
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    exact ((Opens.grothendieckTopology X).yonedaEquiv_naturality g i).symm
  have h3 := ((adj.homEquiv _ F).symm.bijective.comp hb).comp (adj.homEquiv _ F).bijective
  convert h3 using 1
  funext g
  rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
  exact key g

/-- 51wmmpHand0-28537 (7:55:37) [prop] If the inverse image functor `Sh(X) → Sh(X₀)` is
conservative, or if it is faithful, then `X₀` is very dense in `X`. -/
@[buffalo "51wmmpHand0-28537"]
theorem prop_28537_sheaves
    (h : (TopCat.Sheaf.pullback (Type u) (inclTop X₀)).ReflectsIsomorphisms ∨
      (TopCat.Sheaf.pullback (Type u) (inclTop X₀)).Faithful) : VeryDense X₀ := by
  have h' : (TopCat.Sheaf.pullback (Type u) (inclTop X₀)).ReflectsIsomorphisms := by
    rcases h with h | h
    · exact h
    · have : Balanced (TopCat.Sheaf (Type u) X) :=
        inferInstanceAs (Balanced (Sheaf (Opens.grothendieckTopology X) (Type u)))
      exact reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms _
  refine prop_28537 X₀ fun U V hUV hX => ?_
  have := isIso_pullback_yoneda X₀ (homOfLE hUV) hX
  have h1 := isIso_of_reflects_iso ((Opens.grothendieckTopology X).yoneda.map (homOfLE hUV))
    (TopCat.Sheaf.pullback (Type u) (inclTop X₀))
  have h2 := isIso_of_reflects_iso (homOfLE hUV) (Opens.grothendieckTopology X).yoneda
  exact le_antisymm hUV (inv (homOfLE hUV)).le

end Sheaves

/-! ### The sober space associated to a very dense subspace -/

section Sober

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For `j : Y → X`, the irreducible closed subset `j⁻¹(closure {x})` of `Y`, when `j` is
inducing with very dense image. -/
def trace (j : Y → X) (hj : IsInducing j) (h : VeryDense (Set.range j)) (x : X) :
    Soberification Y where
  carrier := j ⁻¹' closure {x}
  isClosed' := isClosed_closure.preimage hj.continuous
  isIrreducible' := by
    have hx := (prop_28403 _).1 h (closure {x}) isClosed_closure
    refine ⟨?_, ?_⟩
    · obtain ⟨_, hy, y, rfl⟩ := (prop_28339 _).1 h (closure {x}) ⟨x, subset_closure rfl⟩
        isClosed_closure.isLocallyClosed
      exact ⟨y, hy⟩
    · rintro U V hU hV ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
      obtain ⟨U', hU', rfl⟩ := hj.isOpen_iff.1 hU
      obtain ⟨V', hV', rfl⟩ := hj.isOpen_iff.1 hV
      have h1 : x ∈ U' := by
        obtain ⟨z, hz, rfl⟩ := mem_closure_iff.1 ha U' hU' haU
        exact hz
      have h2 : x ∈ V' := by
        obtain ⟨z, hz, rfl⟩ := mem_closure_iff.1 hb V' hV' hbV
        exact hz
      obtain ⟨_, ⟨hyU, hyV⟩, hy, y, rfl⟩ := mem_closure_iff.1 (hx (subset_closure rfl))
        (U' ∩ V') (hU'.inter hV') ⟨h1, h2⟩
      exact ⟨y, hy, hyU, hyV⟩

theorem trace_mem_openOf (j : Y → X) (hj : IsInducing j) (h : VeryDense (Set.range j)) (x : X)
    {U : Set X} (hU : IsOpen U) :
    trace j hj h x ∈ Soberification.openOf (j ⁻¹' U) ↔ x ∈ U := by
  constructor
  · rintro ⟨y, hy, hyU⟩
    obtain ⟨z, hz, rfl⟩ := mem_closure_iff.1 hy U hU hyU
    exact hz
  · intro hx
    obtain ⟨_, ⟨hyU, hy⟩, y, rfl⟩ := (prop_28339 _).1 h (U ∩ closure {x})
      ⟨x, hx, subset_closure rfl⟩ (hU.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
    exact ⟨y, hy, hyU⟩

/-- For `X` sober and `j : Y → X` inducing with very dense image, `X` is homeomorphic to the
sober space associated to `Y`. -/
def soberHomeo [QuasiSober X] [T0Space X] (j : Y → X) (hj : IsInducing j)
    (h : VeryDense (Set.range j)) : X ≃ₜ Soberification Y := by
  have hinj : Function.Injective (trace j hj h) := by
    intro x y hxy
    refine (inseparable_iff_forall_isOpen.2 fun U hU => ?_).eq
    rw [← trace_mem_openOf j hj h x hU, ← trace_mem_openOf j hj h y hU, hxy]
  have hsurj : Function.Surjective (trace j hj h) := by
    intro Z
    have hZ : IsIrreducible (closure (j '' Z.carrier)) :=
      (Z.isIrreducible_carrier.image j hj.continuous.continuousOn).closure
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ isClosed_closure
    refine ⟨x, Soberification.ext ?_⟩
    change j ⁻¹' closure {x} = _
    rw [hx.def, ← hj.closure_eq_preimage_closure_image, Z.isClosed_carrier.closure_eq]
  refine (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen ?_ ?_
  · refine continuous_def.2 ?_
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨U, hU, rfl⟩ := hj.isOpen_iff.1 hV
    have : Equiv.ofBijective _ ⟨hinj, hsurj⟩ ⁻¹' Soberification.openOf (j ⁻¹' U) = U :=
      Set.ext fun x => trace_mem_openOf j hj h x hU
    rwa [this]
  · intro U hU
    refine ⟨j ⁻¹' U, hU.preimage hj.continuous, ?_⟩
    ext Z
    obtain ⟨x, rfl⟩ := hsurj Z
    rw [trace_mem_openOf j hj h x hU]
    exact ⟨fun ⟨y, hy, hxy⟩ => hinj hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- 51wmmpHand0-28667 (7:57:47) [prop] If `X` is sober and `X₀` very dense, `X` is homeomorphic to
the sober space associated to `X₀` (its points are the irreducible closed subsets of `X₀`), by
`x ↦ closure {x} ∩ X₀`; hence two sober spaces having homeomorphic very dense subspaces are
homeomorphic, by a homeomorphism extending the given one. -/
@[buffalo "51wmmpHand0-28667"]
theorem prop_28667_homeo [QuasiSober X] [T0Space X] (X₀ : Set X) (h : VeryDense X₀) :
    (∃ e : X ≃ₜ Soberification X₀, ∀ x, (e x).carrier = Subtype.val ⁻¹' closure {x}) ∧
      ∀ (X' : Type*) [TopologicalSpace X'] [QuasiSober X'] [T0Space X'] (X₀' : Set X'),
        VeryDense X₀' → ∀ e : X₀ ≃ₜ X₀', ∃ E : X ≃ₜ X', ∀ x : X₀, E x = e x := by
  have hr : VeryDense (Set.range (Subtype.val : X₀ → X)) := by rwa [Subtype.range_val]
  refine ⟨⟨soberHomeo Subtype.val IsInducing.subtypeVal hr, fun x => rfl⟩, ?_⟩
  intro X' _ _ _ X₀' h' e
  have hj : IsInducing fun x : X₀ => (e x : X') := IsInducing.subtypeVal.comp e.isInducing
  have hr' : VeryDense (Set.range fun x : X₀ => (e x : X')) := by
    have : Set.range (fun x : X₀ => (e x : X')) = X₀' := by
      change Set.range (Subtype.val ∘ e) = X₀'
      rw [e.surjective.range_comp, Subtype.range_val]
    rwa [this]
  refine ⟨(soberHomeo _ IsInducing.subtypeVal hr).trans (soberHomeo _ hj hr').symm, fun x => ?_⟩
  change (soberHomeo _ hj hr').symm _ = _
  rw [Homeomorph.symm_apply_eq]
  refine Soberification.ext ?_
  change Subtype.val ⁻¹' closure {x.val} = (fun x : X₀ => (e x : X')) ⁻¹' closure {(e x).val}
  have h1 := IsInducing.subtypeVal.closure_eq_preimage_closure_image ({x} : Set X₀)
  have h2 := hj.closure_eq_preimage_closure_image ({x} : Set X₀)
  rw [Set.image_singleton] at h1 h2
  rw [← h1, ← h2]

end Sober

/-! ### Closed, locally closed, irreducible subsets -/

section Subsets

variable {X : Type*} [TopologicalSpace X] {X₀ : Set X}

theorem VeryDense.closure_inter (h : VeryDense X₀) {T : Set X} (hT : IsClosed T) :
    closure (T ∩ X₀) = T :=
  (closure_minimal Set.inter_subset_left hT).antisymm ((prop_28403 X₀).1 h T hT)

theorem VeryDense.subset_iff (h : VeryDense X₀) {S T : Set X} (hS : IsLocallyClosed S)
    (hT : IsLocallyClosed T) :
    (Subtype.val ⁻¹' S : Set X₀) ⊆ Subtype.val ⁻¹' T ↔ S ⊆ T := by
  refine ⟨fun hST x hx => ?_, fun hST x hx => hST hx⟩
  by_contra hxT
  obtain ⟨U, C, hU, hC, rfl⟩ := hT
  rw [Set.mem_inter_iff, not_and_or] at hxT
  rcases hxT with hxT | hxT
  · obtain ⟨y, ⟨hy, hyU⟩, hy0⟩ := (prop_28339 X₀).1 h (S ∩ Uᶜ) ⟨x, hx, hxT⟩
      (hS.inter hU.isClosed_compl.isLocallyClosed)
    exact hyU (@hST ⟨y, hy0⟩ hy).1
  · obtain ⟨y, ⟨hy, hyC⟩, hy0⟩ := (prop_28339 X₀).1 h (S ∩ Cᶜ) ⟨x, hx, hxT⟩
      (hS.inter hC.isOpen_compl.isLocallyClosed)
    exact hyC (@hST ⟨y, hy0⟩ hy).2

theorem VeryDense.injOn (h : VeryDense X₀) :
    Set.InjOn (fun T : Set X => (Subtype.val ⁻¹' T : Set X₀)) {T | IsLocallyClosed T} :=
  fun _ hS _ hT hST =>
    ((h.subset_iff hS hT).1 (subset_of_eq hST)).antisymm
      ((h.subset_iff hT hS).1 (subset_of_eq hST.symm))

theorem VeryDense.isIrreducible_iff (h : VeryDense X₀) {T : Set X} (hT : IsClosed T) :
    IsIrreducible (Subtype.val ⁻¹' T : Set X₀) ↔ IsIrreducible T := by
  have himg : (Subtype.val '' (Subtype.val ⁻¹' T : Set X₀)) = T ∩ X₀ := by
    rw [Subtype.image_preimage_coe, Set.inter_comm]
  constructor
  · intro hi
    rw [← h.closure_inter hT, ← himg]
    exact (hi.image _ continuous_subtypeVal.continuousOn).closure
  · rintro ⟨⟨x, hx⟩, hi⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hy0⟩ := (prop_28339 X₀).1 h T ⟨x, hx⟩ hT.isLocallyClosed
      exact ⟨⟨y, hy0⟩, hy⟩
    · rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
      obtain ⟨y, ⟨hy, hyUV⟩, hy0⟩ := (prop_28339 X₀).1 h (T ∩ (U ∩ V))
        (hi U V hU hV ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩)
        (hT.isLocallyClosed.inter (hU.inter hV).isLocallyClosed)
      exact ⟨⟨y, hy0⟩, hy, hyUV⟩

/-- If `X₀` is very dense in `X`, then `T ↦ T ∩ X₀` is a bijection from the open (resp. closed,
locally closed, irreducible closed subsets, resp. irreducible components) of `X` to those
of `X₀`. -/
theorem veryDense_bijOn (h : VeryDense X₀) :
    let r := fun T : Set X => (Subtype.val ⁻¹' T : Set X₀)
    Set.BijOn r {T | IsOpen T} {T | IsOpen T} ∧ Set.BijOn r {T | IsClosed T} {T | IsClosed T} ∧
      Set.BijOn r {T | IsLocallyClosed T} {T | IsLocallyClosed T} ∧
      Set.BijOn r {T | IsClosed T ∧ IsIrreducible T} {T | IsClosed T ∧ IsIrreducible T} ∧
      Set.BijOn r (irreducibleComponents X) (irreducibleComponents X₀) := by
  intro r
  have hirr : Set.BijOn r {T | IsClosed T ∧ IsIrreducible T}
      {T | IsClosed T ∧ IsIrreducible T} := by
    refine ⟨fun T hT => ⟨hT.1.preimage continuous_subtypeVal, (h.isIrreducible_iff hT.1).2 hT.2⟩,
      h.injOn.mono fun T hT => hT.1.isLocallyClosed, ?_⟩
    rintro S ⟨hS, hSi⟩
    obtain ⟨T, hT, rfl⟩ := isClosed_induced_iff.1 hS
    exact ⟨T, ⟨hT, (h.isIrreducible_iff hT).1 hSi⟩, rfl⟩
  refine ⟨⟨fun T hT => hT.preimage continuous_subtypeVal,
      h.injOn.mono fun T hT => hT.isLocallyClosed, fun S hS => isOpen_induced_iff.1 hS⟩,
    ⟨fun T hT => hT.preimage continuous_subtypeVal,
      h.injOn.mono fun T hT => hT.isLocallyClosed, fun S hS => isClosed_induced_iff.1 hS⟩,
    ⟨fun T hT => hT.preimage continuous_subtypeVal, h.injOn, ?_⟩, hirr, ?_⟩
  · rintro _ ⟨_, _, ⟨U, hU, rfl⟩, hC₀, rfl⟩
    obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hC₀
    exact ⟨U ∩ C, ⟨U, C, hU, hC, rfl⟩, rfl⟩
  · rw [irreducibleComponents_eq_maximals_closed, irreducibleComponents_eq_maximals_closed]
    refine ⟨fun T hT => ⟨hirr.1 hT.1, fun S hS hTS => ?_⟩,
      h.injOn.mono fun T hT => hT.1.1.isLocallyClosed, fun S hS => ?_⟩
    · obtain ⟨S', hS', rfl⟩ := hirr.2.2 hS
      have := hT.2 hS' ((h.subset_iff hT.1.1.isLocallyClosed hS'.1.isLocallyClosed).1 hTS)
      exact fun x hx => this hx
    · obtain ⟨T, hT, rfl⟩ := hirr.2.2 hS.1
      exact ⟨T, ⟨hT, fun T' hT' hTT' => (h.subset_iff hT'.1.isLocallyClosed
        hT.1.isLocallyClosed).1 (hS.2 (hirr.1 hT') fun x hx => hTT' hx)⟩, rfl⟩

/-- 51wmmpHand0-29114 (8:05:14) [prop] For `k` algebraically closed and `A` of finite type, the
space `X(k)` of the `k`-points (the closed points) of `X = Spec A`, with the induced topology, has
the same open, closed, locally closed and irreducible closed subsets and the same irreducible
components as `Spec A`; but it contains the generic point of an irreducible closed subset `T`
only if `T` is reduced to this point. -/
@[buffalo "51wmmpHand0-29114"]
theorem prop_29114_sets (K A : Type u) [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] :
    let X₀ := closedPoints (PrimeSpectrum A)
    let r := fun T : Set (PrimeSpectrum A) => (Subtype.val ⁻¹' T : Set X₀)
    (∀ x : PrimeSpectrum A, x ∈ X₀ ↔ ∃ u : A →ₐ[K] K, RingHom.ker u.toRingHom = x.asIdeal) ∧
      Set.BijOn r {T | IsOpen T} {T | IsOpen T} ∧ Set.BijOn r {T | IsClosed T} {T | IsClosed T} ∧
      Set.BijOn r {T | IsLocallyClosed T} {T | IsLocallyClosed T} ∧
      Set.BijOn r {T | IsClosed T ∧ IsIrreducible T} {T | IsClosed T ∧ IsIrreducible T} ∧
      Set.BijOn r (irreducibleComponents (PrimeSpectrum A)) (irreducibleComponents X₀) ∧
      ∀ (T : Set (PrimeSpectrum A)) (x : PrimeSpectrum A), IsGenericPoint x T → x ∈ X₀ →
        T = {x} := by
  refine ⟨fun x => ⟨prop_28083_algClosed x, ?_⟩, ?_⟩
  · rintro ⟨u, hu⟩
    have := prop_28083 (K := K) (A := A) u
    rwa [show (⟨RingHom.ker u.toRingHom, _⟩ : PrimeSpectrum A) = x from
      PrimeSpectrum.ext hu] at this
  · obtain ⟨h1, h2, h3, h4, h5⟩ := veryDense_bijOn (prop_28733 K A)
    exact ⟨h1, h2, h3, h4, h5, fun T x hT hx => hT.def.symm.trans
      (mem_closedPoints_iff.1 hx).closure_eq⟩

end Subsets

end

end Buffalo.AG.Part02
