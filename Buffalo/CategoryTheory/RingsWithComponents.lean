/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingComponents
public import Mathlib.RingTheory.Idempotents
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the rings with `n` connected components

In the course, a ring of a topos which has locally `n` connected components is described by a
locally constant object `I` of rank `n` and by a ring `A₀` over `I` with a connected spectrum. We
prove the case of the topos of sets: `I` is a finite set with `n` elements, `A₀` a family of rings
with connected spectra indexed by `I`, and the ring is the product of the family.

The morphisms between the pairs `(I, A₀) → (J, B₀)` are the bijections `I ≃ J` with, for
corresponding elements, a ring homomorphism; the morphisms between the rings are those which induce
a bijection between the sets of connected components of the spectra.

## Main results

* `ConnFam.toRing_full_faithful`: with these morphisms, the functor `(I, A₀) ↦ ∏ A₀` is fully
  faithful;
* `ConnFam.toRing_isEquivalence`: it is an equivalence to the category of the rings with `n`
  connected components.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:57:59 and 4:00:09
-/

@[expose] public section

universe u

open CategoryTheory hiding ConnectedComponents
open PrimeSpectrum

namespace Buffalo.Topos.Classify

/-! ## Homomorphisms from a finite product to a ring with a connected spectrum -/

section Algebra

/-- The idempotents of a ring with a connected spectrum. -/
lemma idem_of_connected {S : Type*} [CommRing S] [PreconnectedSpace (PrimeSpectrum S)] {e : S}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have h0 : ∀ {f : S}, IsIdempotentElem f → (basicOpen f : Set (PrimeSpectrum S)) = ∅ → f = 0 :=
    fun {f} hf h => by
      have h1 : IsNilpotent f := basicOpen_eq_bot_iff f |>.1 (SetLike.coe_injective h)
      obtain ⟨k, hk⟩ := h1
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · rw [pow_zero] at hk
        rw [← mul_one f, hk, mul_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
        rwa [hf.pow_succ_eq] at hk
  rcases _root_.isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩) with h | h
  · exact Or.inl (h0 he h)
  · refine Or.inr (sub_eq_zero.1 (h0 he.one_sub ?_)).symm
    rw [← zeroLocus_eq_basicOpen_of_isIdempotentElem e he]
    rw [basicOpen_eq_zeroLocus_compl] at h
    exact Set.compl_univ_iff.1 h

/-- The idempotents of a product given by its factors. -/
lemma isIdempotentElem_single {I : Type*} [DecidableEq I] (A : I → Type*) [∀ i, CommRing (A i)]
    (i : I) : IsIdempotentElem (Pi.single i 1 : ∀ i, A i) := by
  change _ * _ = _
  rw [← Pi.single_mul, one_mul]

variable {I : Type*} [Finite I] {A : I → Type*} [∀ i, CommRing (A i)] {S : Type*} [CommRing S]
  [ConnectedSpace (PrimeSpectrum S)]

/-- A homomorphism from a finite product to a ring with a connected spectrum factors through one
of the projections. -/
theorem exists_factor_eval (h : (∀ i, A i) →+* S) :
    ∃ (i : I) (k : A i →+* S), h = k.comp (Pi.evalRingHom A i) := by
  classical
  have := Fintype.ofFinite I
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  have hs : ∑ i, h (Pi.single i 1) = 1 := by
    rw [← map_sum, Finset.univ_sum_single (fun i => (1 : A i))]
    exact map_one h
  obtain ⟨i, hi⟩ : ∃ i, h (Pi.single i 1) = 1 := by
    by_contra hc
    refine one_ne_zero (hs.symm.trans (Finset.sum_eq_zero fun i _ => ?_))
    exact (idem_of_connected ((isIdempotentElem_single A i).map h)).resolve_right
      fun h2 => hc ⟨i, h2⟩
  have hk : ∀ x y : ∀ i, A i, x i = y i → h x = h y := fun x y hxy => by
    have h1 : x * Pi.single i 1 = y * Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hxy]
      · simp [hj]
    have h2 := congrArg h h1
    rwa [map_mul, map_mul, hi, mul_one, mul_one] at h2
  refine ⟨i, ⟨⟨⟨fun a => h (Pi.single i a + 1 - Pi.single i 1), ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (hk _ 1 (by simp)).trans (map_one h)
  · exact fun a b => (hk _ _ (by simp)).trans (map_mul h _ _)
  · exact (hk _ 0 (by simp)).trans (map_zero h)
  · exact fun a b => (hk _ _ (by simp)).trans (map_add h _ _)
  · exact RingHom.ext fun x => hk _ _ (by simp)

omit [Finite I] in
/-- The factorization is unique. -/
lemma eval_index_unique {i i' : I} {k : A i →+* S} {k' : A i' →+* S}
    (h : k.comp (Pi.evalRingHom A i) = k'.comp (Pi.evalRingHom A i')) : i = i' := by
  classical
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  by_contra hi
  have h1 := RingHom.congr_fun h (Pi.single i 1)
  simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Pi.single_eq_same, map_one,
    Pi.single_eq_of_ne (Ne.symm hi), map_zero] at h1
  exact one_ne_zero h1

end Algebra

/-! ## The components of the spectrum of a product -/

section Components

/-- The map induced by a homomorphism on the sets of connected components of the spectra. -/
def compMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ConnectedComponents (PrimeSpectrum S) → ConnectedComponents (PrimeSpectrum R) :=
  (continuous_comap f).connectedComponentsMap

lemma compMap_id (R : Type*) [CommRing R] : compMap (RingHom.id R) = id :=
  funext fun c => by obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c; rfl

lemma compMap_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S)
    (g : S →+* T) : compMap (g.comp f) = compMap f ∘ compMap g :=
  funext fun c => by obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c; rfl

variable {I : Type*} (A : I → Type*) [∀ i, CommRing (A i)]
  [∀ i, ConnectedSpace (PrimeSpectrum (A i))]

/-- The component of the spectrum of the product attached to an index. -/
noncomputable def compOf (i : I) : ConnectedComponents (PrimeSpectrum (∀ i, A i)) :=
  .mk (comap (Pi.evalRingHom A i) (Classical.arbitrary _))

lemma mk_eq_compOf (i : I) (p : PrimeSpectrum (A i)) :
    ConnectedComponents.mk (comap (Pi.evalRingHom A i) p) = compOf A i :=
  congrArg (compMap (Pi.evalRingHom A i)) (Subsingleton.elim (ConnectedComponents.mk p) (.mk _))

lemma compOf_bijective [Finite I] : Function.Bijective (compOf A) := by
  classical
  constructor
  · intro i j h
    by_contra hij
    have h1 : IsClopen (basicOpen (Pi.single i 1 : ∀ i, A i) : Set (PrimeSpectrum _)) :=
      PrimeSpectrum.isClopen_iff.2 ⟨_, isIdempotentElem_single A i, rfl⟩
    have h2 := ConnectedComponents.coe_eq_coe'.1 h.symm
    have h3 := h1.connectedComponent_subset (x := comap (Pi.evalRingHom A i)
      (Classical.arbitrary _)) (by
        change (Pi.single i 1 : ∀ i, A i) i ∉
          (Classical.arbitrary (PrimeSpectrum (A i))).asIdeal
        rw [Pi.single_eq_same]
        exact (Ideal.ne_top_iff_one _).1
          (Classical.arbitrary (PrimeSpectrum (A i))).isPrime.ne_top) h2
    refine h3 ?_
    change (Pi.single i 1 : ∀ i, A i) j ∈ (Classical.arbitrary (PrimeSpectrum (A j))).asIdeal
    rw [Pi.single_eq_of_ne (Ne.symm hij)]
    exact zero_mem _
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨⟨i, p⟩, rfl⟩ := (PrimeSpectrum.sigmaToPi_bijective A).2 x
    exact ⟨i, (mk_eq_compOf A i p).symm⟩

/-- The action on the components of a homomorphism between products. -/
lemma compMap_compOf {J : Type*} (B : J → Type*) [∀ j, CommRing (B j)]
    [∀ j, ConnectedSpace (PrimeSpectrum (B j))] {g : (∀ i, A i) →+* ∀ j, B j} {j : J} {i : I}
    {k : A i →+* B j} (h : (Pi.evalRingHom B j).comp g = k.comp (Pi.evalRingHom A i)) :
    compMap g (compOf B j) = compOf A i := by
  let x : PrimeSpectrum (B j) := Classical.arbitrary _
  have h1 := congrFun (compMap_comp g (Pi.evalRingHom B j)) (.mk x)
  have h2 : compMap (k.comp (Pi.evalRingHom A i)) (.mk x) = compOf A i :=
    mk_eq_compOf A i (comap k x)
  rw [h] at h1
  exact h1.symm.trans h2

end Components

/-! ## The two categories -/

/-- The pairs formed of a finite set with `n` elements and of a family of rings with connected
spectra indexed by this set. -/
structure ConnFam (n : ℕ) : Type (u + 1) where
  /-- The set of the indices. -/
  I : Type u
  /-- It is finite. -/
  [fin : Finite I]
  /-- It has `n` elements. -/
  card : Nat.card I = n
  /-- The rings. -/
  A : I → CommRingCat.{u}
  /-- Their spectra are connected. -/
  [conn : ∀ i, ConnectedSpace (PrimeSpectrum (A i))]

attribute [instance] ConnFam.fin ConnFam.conn

namespace ConnFam

variable {n : ℕ}

/-- The morphisms: a bijection between the sets of indices, given by its inverse, and
homomorphisms between the corresponding rings. -/
structure Hom (X Y : ConnFam.{u} n) where
  /-- The bijection. -/
  σ : Y.I → X.I
  /-- It is a bijection. -/
  bij : Function.Bijective σ
  /-- The homomorphisms. -/
  f : ∀ j, X.A (σ j) ⟶ Y.A j

instance : Category (ConnFam.{u} n) where
  Hom := Hom
  id _ := ⟨id, Function.bijective_id, fun _ => 𝟙 _⟩
  comp a b := ⟨a.σ ∘ b.σ, a.bij.comp b.bij, fun k => a.f (b.σ k) ≫ b.f k⟩

end ConnFam

/-- The rings whose spectrum has exactly `n` connected components. -/
structure CompRing (n : ℕ) : Type (u + 1) where
  /-- The ring. -/
  R : CommRingCat.{u}
  /-- The number of components is finite. -/
  [fin : Finite (ConnectedComponents (PrimeSpectrum R))]
  /-- There are `n` components. -/
  card : Nat.card (ConnectedComponents (PrimeSpectrum R)) = n

namespace CompRing

variable {n : ℕ}

/-- The morphisms: the homomorphisms which induce a bijection between the sets of components. -/
@[ext]
structure Hom (X Y : CompRing.{u} n) where
  /-- The homomorphism. -/
  hom : X.R ⟶ Y.R
  /-- The condition on the components. -/
  bij : Function.Bijective (compMap hom.hom)

instance : Category (CompRing.{u} n) where
  Hom := Hom
  id X := ⟨𝟙 X.R, by
    have h := compMap_id X.R
    change Function.Bijective (compMap (RingHom.id X.R))
    rw [h]
    exact Function.bijective_id⟩
  comp a b := ⟨a.hom ≫ b.hom, by
    have h := compMap_comp a.hom.hom b.hom.hom
    change Function.Bijective (compMap (b.hom.hom.comp a.hom.hom))
    rw [h]
    exact a.bij.comp b.bij⟩

end CompRing

namespace ConnFam

variable {n : ℕ}

/-- The homomorphism of the products attached to a morphism. -/
def prodMap {X Y : ConnFam.{u} n} (a : X ⟶ Y) : (∀ i, X.A i) →+* ∀ j, Y.A j :=
  RingHom.pi fun j => (a.f j).hom.comp (Pi.evalRingHom (fun i => X.A i) (a.σ j))

lemma compMap_prodMap {X Y : ConnFam.{u} n} (a : X ⟶ Y) (j : Y.I) :
    compMap (prodMap a) (compOf (fun j => Y.A j) j) = compOf (fun i => X.A i) (a.σ j) :=
  compMap_compOf (fun i => X.A i) (fun j => Y.A j) (k := (a.f j).hom) rfl

/-- The functor `(I, A₀) ↦ ∏ A₀`: the direct image of the ring `A₀` over `I`. -/
noncomputable def toRing (n : ℕ) : ConnFam.{u} n ⥤ CompRing.{u} n where
  obj X :=
    { R := CommRingCat.of (∀ i, X.A i)
      fin := Finite.of_surjective _ (compOf_bijective fun i => X.A i).2
      card := (Nat.card_eq_of_bijective _ (compOf_bijective fun i => X.A i)).symm.trans X.card }
  map {X Y} a := ⟨CommRingCat.ofHom (prodMap a), by
    have h1 := (compOf_bijective fun j => Y.A j)
    rw [← Function.Bijective.of_comp_iff _ h1]
    have h2 : compMap (prodMap a) ∘ compOf (fun j => Y.A j) =
        compOf (fun i => X.A i) ∘ a.σ := funext (compMap_prodMap a)
    change Function.Bijective (compMap (prodMap a) ∘ compOf (fun j => Y.A j))
    rw [h2]
    exact (compOf_bijective fun i => X.A i).comp a.bij⟩

/-- ORG14LNb5gE-14409 (4:00:09) [prop], in the topos of sets: the functor `(I, A₀) ↦ ∏ A₀` is
fully faithful, if the morphisms between the rings are the homomorphisms which induce a bijection
between the sets of connected components of the spectra. -/
@[buffalo "ORG14LNb5gE-14409"]
theorem toRing_full_faithful (n : ℕ) : (toRing.{u} n).Full ∧ (toRing.{u} n).Faithful := by
  refine ⟨⟨fun {X Y} g => ?_⟩, ⟨fun {X Y} a b h => ?_⟩⟩
  · let g' : (∀ i, X.A i) →+* ∀ j, Y.A j := g.hom.hom
    have h1 : ∀ j, ∃ (i : X.I) (k : X.A i →+* Y.A j),
        (Pi.evalRingHom (fun j => Y.A j) j).comp g' = k.comp (Pi.evalRingHom (fun i => X.A i) i) :=
      fun j => exists_factor_eval _
    choose σ k hk using h1
    have h2 : compMap g' ∘ compOf (fun j => Y.A j) = compOf (fun i => X.A i) ∘ σ :=
      funext fun j => compMap_compOf (fun i => X.A i) (fun j => Y.A j) (hk j)
    have h3 : Function.Bijective σ := by
      rw [← Function.Bijective.of_comp_iff' (compOf_bijective fun i => X.A i), ← h2]
      exact Function.Bijective.comp g.bij (compOf_bijective fun j => Y.A j)
    refine ⟨⟨σ, h3, fun j => CommRingCat.ofHom (k j)⟩, CompRing.Hom.ext ?_⟩
    refine CommRingCat.hom_ext (RingHom.ext fun x => funext fun j => ?_)
    exact (RingHom.congr_fun (hk j) x).symm
  · have h1 : prodMap a = prodMap b := congrArg (fun k => (CompRing.Hom.hom k).hom) h
    have h2 : ∀ j, (a.f j).hom.comp (Pi.evalRingHom (fun i => X.A i) (a.σ j)) =
        (b.f j).hom.comp (Pi.evalRingHom (fun i => X.A i) (b.σ j)) := fun j =>
      congrArg (fun k => (Pi.evalRingHom (fun j => Y.A j) j).comp k) h1
    obtain ⟨σ, hσ, f⟩ := a
    obtain ⟨τ, hτ, f'⟩ := b
    obtain rfl : σ = τ := funext fun j => eval_index_unique (h2 j)
    congr 1
    funext j
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨y, rfl⟩ : ∃ y : ∀ i, X.A i, y (σ j) = x := by
      classical exact ⟨Pi.single (σ j) x, Pi.single_eq_same _ _⟩
    exact RingHom.congr_fun (h2 j) y

/-- A ring whose spectrum has finitely many connected components is the product of rings with
connected spectra, indexed by these components. -/
theorem exists_iso_prod (R : Type u) [CommRing R]
    [Finite (ConnectedComponents (PrimeSpectrum R))] :
    ∃ A : ConnectedComponents (PrimeSpectrum R) → CommRingCat.{u},
      (∀ c, ConnectedSpace (PrimeSpectrum (A c))) ∧ Nonempty (R ≃+* ∀ c, A c) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents (PrimeSpectrum R))
  let U (c : ConnectedComponents (PrimeSpectrum R)) := (clopensEquivSet (PrimeSpectrum R)).symm {c}
  have hU : ∀ c, (U c : Set (PrimeSpectrum R)) = ConnectedComponents.mk ⁻¹' {c} := fun _ => rfl
  choose e he hUe using fun c => PrimeSpectrum.isClopen_iff.1 (U c).isClopen
  have hzero : ∀ {f : R}, IsIdempotentElem f → (∀ p : PrimeSpectrum R, f ∈ p.asIdeal) → f = 0 :=
    fun {f} hf h => by
      obtain ⟨k, hk⟩ : IsNilpotent f := nilpotent_iff_mem_prime.2 fun J hJ => h ⟨J, hJ⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · rw [pow_zero] at hk
        rw [← mul_one f, hk, mul_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk'.ne'
        rwa [hf.pow_succ_eq] at hk
  have hmem : ∀ c (p : PrimeSpectrum R), e c ∉ p.asIdeal ↔ ConnectedComponents.mk p = c :=
    fun c p => by
      have h1 : p ∈ (basicOpen (e c) : Set (PrimeSpectrum R)) ↔ p ∈ (U c : Set _) := by
        rw [hUe c]
      exact h1
  have horth : OrthogonalIdempotents e := ⟨he, fun c c' hc => hzero ((he c).mul (he c')) fun p => by
    by_contra hp
    have h1 : e c ∉ p.asIdeal := fun h => hp (Ideal.mul_mem_right _ _ h)
    have h2 : e c' ∉ p.asIdeal := fun h => hp (Ideal.mul_mem_left _ _ h)
    exact hc (((hmem c p).1 h1).symm.trans ((hmem c' p).1 h2))⟩
  have hcomp : CompleteOrthogonalIdempotents e := ⟨horth, by
    refine (sub_eq_zero.1 (hzero horth.isIdempotentElem_sum.one_sub fun p => ?_)).symm
    have h1 : e (.mk p) * (1 - ∑ c, e c) = 0 := by
      rw [mul_sub, mul_one, horth.mul_sum_of_mem (Finset.mem_univ _), sub_self]
    exact (p.isPrime.mem_or_mem (h1 ▸ zero_mem p.asIdeal)).resolve_left ((hmem _ p).2 rfl)⟩
  refine ⟨fun c => CommRingCat.of (R ⧸ Ideal.span {1 - e c}), fun c => ?_,
    ⟨RingEquiv.ofBijective _ hcomp.bijective_pi⟩⟩
  let q := Ideal.Quotient.mk (Ideal.span {1 - e c})
  have h1 : Set.range (comap q) = (U c : Set (PrimeSpectrum R)) := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker, zeroLocus_span,
      zeroLocus_eq_basicOpen_of_isIdempotentElem _ (he c).one_sub, sub_sub_cancel]
    exact (hUe c).symm
  have h2 : _root_.IsConnected (U c : Set (PrimeSpectrum R)) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hU, connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have h3 := (isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective).isEmbedding
  rw [connectedSpace_iff_univ]
  change _root_.IsConnected (Set.univ : Set (PrimeSpectrum (R ⧸ Ideal.span {1 - e c})))
  rw [← Set.image_univ] at h1
  refine ⟨?_, h3.isInducing.isPreconnected_image.1 (h1 ▸ h2.isPreconnected)⟩
  exact Set.image_nonempty.1 (h1 ▸ h2.nonempty)

/-- ORG14LNb5gE-14279 (3:57:59) [prop], in the topos of sets: the rings whose spectrum has `n`
connected components are equivalent to the pairs formed of a set `I` with `n` elements and of a
ring over `I` (a family of rings indexed by `I`) with connected spectra, of which they are the
direct image (the product). -/
@[buffalo "ORG14LNb5gE-14279"]
theorem toRing_isEquivalence (n : ℕ) : (toRing.{u} n).IsEquivalence where
  full := (toRing_full_faithful n).1
  faithful := (toRing_full_faithful n).2
  essSurj := ⟨fun X => by
    have := X.fin
    obtain ⟨A, hA, ⟨e⟩⟩ := exists_iso_prod X.R
    have hb : ∀ {R S : CommRingCat.{u}} (i : R ≅ S), Function.Bijective (compMap i.hom.hom) :=
      fun {R S} i => by
        refine Function.bijective_iff_has_inverse.2 ⟨compMap i.inv.hom, fun c => ?_, fun c => ?_⟩
        · rw [← Function.comp_apply (f := compMap _), ← compMap_comp, ← CommRingCat.hom_comp,
            i.inv_hom_id, CommRingCat.hom_id, compMap_id]
          rfl
        · rw [← Function.comp_apply (f := compMap _), ← compMap_comp, ← CommRingCat.hom_comp,
            i.hom_inv_id, CommRingCat.hom_id, compMap_id]
          rfl
    let Y : ConnFam.{u} n := ⟨_, X.card, A⟩
    let i : CommRingCat.of (∀ c, A c) ≅ X.R := e.symm.toCommRingCatIso
    exact ⟨Y, ⟨⟨⟨i.hom, hb i⟩, ⟨i.inv, hb i.symm⟩, CompRing.Hom.ext i.hom_inv_id,
      CompRing.Hom.ext i.inv_hom_id⟩⟩⟩⟩

end ConnFam

end Buffalo.Topos.Classify
