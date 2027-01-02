/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.SoberExamples
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the spectrum with the constructible topology

Let `A` be a commutative ring and `X = Spec A`. A function on a constructible subset of `X`, with
its reduced structure, is determined by its values in the residue fields `κ(x)`. The ring `B` of the
constructible functions (`constructibleRing A`) is the subring of `∏ κ(x)` formed of the families
which are given, on every member of some finite partition of `X` into constructible subsets, by a
fraction `a / b` of elements of `A`, where `b` vanishes at no point of this member
(`mem_constructibleRing_iff`): it is the union, in `∏ κ(x)`, of the rings of functions of the finite
constructible partitions.

We prove that the points of `X` correspond to the prime ideals of `B`, that this is a homeomorphism
for the constructible topology on `X` (`constructibleHomeomorph`), and that the local ring of `B` at
the point `x` is the residue field `κ(x)` (`isLocalization_residueField`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:43:01
-/

@[expose] public section

universe u

open TopologicalSpace Topology PrimeSpectrum

namespace Buffalo.Topos.Constructible

variable (A : Type u) [CommRing A]

/-- The value at the point `x` of an element of `A`. -/
noncomputable abbrev val (x : PrimeSpectrum A) : A →+* x.asIdeal.ResidueField :=
  algebraMap A x.asIdeal.ResidueField

variable {A}

lemma val_eq_zero {x : PrimeSpectrum A} {a : A} : val A x a = 0 ↔ a ∈ x.asIdeal :=
  Ideal.algebraMap_residueField_eq_zero

lemma isOpen_basicOpen (a : A) :
    IsOpen[constructibleTopology (PrimeSpectrum A)] {x : PrimeSpectrum A | a ∉ x.asIdeal} :=
  (isCompact_basicOpen a).isOpen_constructibleTopology_of_isOpen (basicOpen a).isOpen

lemma isOpen_zeroLocus (a : A) :
    IsOpen[constructibleTopology (PrimeSpectrum A)] {x : PrimeSpectrum A | a ∈ x.asIdeal} := by
  have h : {x : PrimeSpectrum A | a ∈ x.asIdeal} = (basicOpen a : Set (PrimeSpectrum A))ᶜ := by
    ext x; simp
  rw [h]
  exact IsCompact.isOpen_constructibleTopology_of_isClosed
    (by rw [compl_compl]; exact isCompact_basicOpen a) (basicOpen a).isOpen.isClosed_compl

/-- On `V(I) ∩ D(f)`, an element `a` has the value zero at every point if and only if `f a` belongs
to the radical of `I`, that is if `a` is zero in the ring `(A / √I)_f` of this reduced scheme. -/
lemma vanish_iff (I : Ideal A) (f a : A) :
    (∀ x : PrimeSpectrum A, I ≤ x.asIdeal → f ∉ x.asIdeal → val A x a = 0) ↔ f * a ∈ I.radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  constructor
  · rintro h J ⟨hJ, hJ'⟩
    by_cases hf : f ∈ J
    · exact Ideal.mul_mem_right (I := J) _ hf
    · exact Ideal.mul_mem_left (I := J) _ (val_eq_zero.1 (h ⟨J, hJ'⟩ hJ hf))
  · exact fun h x hx hf => val_eq_zero.2
      ((x.isPrime.mem_or_mem (h _ ⟨hx, x.isPrime⟩)).resolve_left hf)

/-- The property of being given by a fraction near `x`, for the constructible topology. -/
def IsFrac (s : ∀ x : PrimeSpectrum A, x.asIdeal.ResidueField) (x : PrimeSpectrum A) : Prop :=
  ∃ U : Set (PrimeSpectrum A), IsOpen[constructibleTopology (PrimeSpectrum A)] U ∧ x ∈ U ∧
    ∃ a b : A, ∀ y ∈ U, val A y b ≠ 0 ∧ s y = val A y a / val A y b

lemma IsFrac.map₂ {s t w : ∀ x : PrimeSpectrum A, x.asIdeal.ResidueField} {x : PrimeSpectrum A}
    (hs : IsFrac s x) (ht : IsFrac t x) (n d : A → A → A → A → A)
    (h : ∀ a b a' b' y, val A y b ≠ 0 → val A y b' ≠ 0 → s y = val A y a / val A y b →
      t y = val A y a' / val A y b' →
      val A y (d a b a' b') ≠ 0 ∧ w y = val A y (n a b a' b') / val A y (d a b a' b')) :
    IsFrac w x := by
  obtain ⟨U, hU, hx, a, b, h1⟩ := hs
  obtain ⟨V, hV, hx', a', b', h2⟩ := ht
  exact ⟨U ∩ V, @IsOpen.inter _ (constructibleTopology _) _ _ hU hV, ⟨hx, hx'⟩, _, _,
    fun y hy => h a b a' b' y (h1 y hy.1).1 (h2 y hy.2).1 (h1 y hy.1).2 (h2 y hy.2).2⟩

lemma isFrac_const (a : A) (x : PrimeSpectrum A) : IsFrac (fun y => val A y a) x :=
  ⟨Set.univ, @isOpen_univ _ (constructibleTopology _), trivial, a, 1, fun y _ => by simp⟩

variable (A) in
/-- The ring of the constructible functions on `Spec A`: the families of elements of the residue
fields which are locally fractions, for the constructible topology. -/
noncomputable def constructibleRing : Subring (∀ x : PrimeSpectrum A, x.asIdeal.ResidueField) where
  carrier := {s | ∀ x, IsFrac s x}
  zero_mem' x := by simpa using! isFrac_const (0 : A) x
  one_mem' x := by simpa using! isFrac_const (1 : A) x
  add_mem' hs ht x := (hs x).map₂ (ht x) (fun a b a' b' => a * b' + b * a') (fun _ b _ b' => b * b')
    fun a b a' b' y hb hb' h h' => by
      rw [map_mul, map_add, map_mul, map_mul, Pi.add_apply, h, h', div_add_div _ _ hb hb']
      exact ⟨mul_ne_zero hb hb', rfl⟩
  mul_mem' hs ht x := (hs x).map₂ (ht x) (fun a _ a' _ => a * a') (fun _ b _ b' => b * b')
    fun a b a' b' y hb hb' h h' => by
      rw [map_mul, map_mul, Pi.mul_apply, h, h', div_mul_div_comm]
      exact ⟨mul_ne_zero hb hb', rfl⟩
  neg_mem' hs x := (hs x).map₂ (hs x) (fun a _ _ _ => -a) (fun _ b _ _ => b)
    fun a b a' b' y hb hb' h h' => by
      rw [map_neg, Pi.neg_apply, h, neg_div]
      exact ⟨hb, rfl⟩

/-- The constructible function defined by an element of `A`. -/
noncomputable def ofRing : A →+* constructibleRing A :=
  (RingHom.pi (val A)).codRestrict _ fun a x => isFrac_const a x

lemma ofRing_apply (a : A) (x : PrimeSpectrum A) : (ofRing a).val x = val A x a := rfl

/-- The set where a constructible function is not zero is open for the constructible topology. -/
lemma isOpen_ne_zero (s : constructibleRing A) :
    IsOpen[constructibleTopology (PrimeSpectrum A)] {x | s.val x ≠ 0} := by
  refine (@isOpen_iff_forall_mem_open _ (constructibleTopology _) _).2 fun x hx => ?_
  obtain ⟨U, hU, hxU, a, b, h⟩ := s.property x
  have e : ∀ y ∈ U, s.val y ≠ 0 ↔ a ∉ y.asIdeal := fun y hy => by
    rw [(h y hy).2, Ne, div_eq_zero_iff, or_iff_left (h y hy).1, val_eq_zero]
  exact ⟨U ∩ {y | a ∉ y.asIdeal}, fun y hy => (e y hy.1).2 hy.2,
    @IsOpen.inter _ (constructibleTopology _) _ _ hU (isOpen_basicOpen a), hxU, (e x hxU).1 hx⟩

/-- The set where a constructible function is zero is open for the constructible topology. -/
lemma isOpen_eq_zero (s : constructibleRing A) :
    IsOpen[constructibleTopology (PrimeSpectrum A)] {x | s.val x = 0} := by
  refine (@isOpen_iff_forall_mem_open _ (constructibleTopology _) _).2 fun x hx => ?_
  obtain ⟨U, hU, hxU, a, b, h⟩ := s.property x
  have e : ∀ y ∈ U, s.val y = 0 ↔ a ∈ y.asIdeal := fun y hy => by
    rw [(h y hy).2, div_eq_zero_iff, or_iff_left (h y hy).1, val_eq_zero]
  exact ⟨U ∩ {y | a ∈ y.asIdeal}, fun y hy => (e y hy.1).2 hy.2,
    @IsOpen.inter _ (constructibleTopology _) _ _ hU (isOpen_zeroLocus a), hxU, (e x hxU).1 hx⟩

open Classical in
/-- The function equal to the fraction `a / b` on an open and closed subset, on which `b` does not
vanish, and to zero elsewhere. -/
noncomputable def piece (U : Set (PrimeSpectrum A))
    (hU : IsOpen[constructibleTopology (PrimeSpectrum A)] U)
    (hU' : IsOpen[constructibleTopology (PrimeSpectrum A)] Uᶜ) (a b : A)
    (hb : ∀ x ∈ U, val A x b ≠ 0) : constructibleRing A :=
  ⟨fun x => if x ∈ U then val A x a / val A x b else 0, fun x => by
    by_cases hx : x ∈ U
    · exact ⟨U, hU, hx, a, b, fun y hy => ⟨hb y hy, ite_eq_left hy⟩⟩
    · exact ⟨Uᶜ, hU', hx, 0, 1, fun y hy => ⟨by simp, by simp [Set.notMem_of_mem_compl hy]⟩⟩⟩

lemma piece_of_mem {U : Set (PrimeSpectrum A)} {hU hU'} {a b : A} {hb} {x : PrimeSpectrum A}
    (hx : x ∈ U) : (piece U hU hU' a b hb).val x = val A x a / val A x b := ite_eq_left hx

lemma piece_of_notMem {U : Set (PrimeSpectrum A)} {hU hU'} {a b : A} {hb} {x : PrimeSpectrum A}
    (hx : x ∉ U) : (piece U hU hU' a b hb).val x = 0 := ite_eq_right hx

variable (A) in
/-- The evaluation of the constructible functions at the point `x`. -/
noncomputable def ev (x : PrimeSpectrum A) : constructibleRing A →+* x.asIdeal.ResidueField :=
  (Pi.evalRingHom _ x).comp (constructibleRing A).subtype

lemma ev_apply (x : PrimeSpectrum A) (s : constructibleRing A) : ev A x s = s.val x := rfl

lemma ev_surjective (x : PrimeSpectrum A) : Function.Surjective (ev A x) := by
  intro z
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A ⧸ x.asIdeal) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h : ∀ c : A, algebraMap (A ⧸ x.asIdeal) x.asIdeal.ResidueField
      (Ideal.Quotient.mk x.asIdeal c) = val A x c := fun c => rfl
  rw [h, h]
  by_cases hb : val A x b = 0
  · exact ⟨0, by rw [hb, div_zero, map_zero]⟩
  · have h1 : IsOpen[constructibleTopology (PrimeSpectrum A)]
        {y : PrimeSpectrum A | b ∉ y.asIdeal}ᶜ := by
      have h : {y : PrimeSpectrum A | b ∉ y.asIdeal}ᶜ = {y | b ∈ y.asIdeal} := by ext; simp
      rw [h]
      exact isOpen_zeroLocus b
    have h2 : ∀ y ∈ {y : PrimeSpectrum A | b ∉ y.asIdeal}, val A y b ≠ 0 :=
      fun y hy h => hy (val_eq_zero.1 h)
    exact ⟨piece {y | b ∉ y.asIdeal} (isOpen_basicOpen b) h1 a b h2,
      piece_of_mem (hU := isOpen_basicOpen b) (hU' := h1) (hb := h2)
        fun h => hb (val_eq_zero.2 h)⟩

/-- The prime ideal of the constructible functions which vanish at `x`. -/
noncomputable def point (x : PrimeSpectrum A) : PrimeSpectrum (constructibleRing A) :=
  ⟨RingHom.ker (ev A x), RingHom.ker_isPrime _⟩

lemma mem_point {x : PrimeSpectrum A} {s : constructibleRing A} :
    s ∈ (point x).asIdeal ↔ s.val x = 0 := RingHom.mem_ker

lemma comap_point (x : PrimeSpectrum A) : comap ofRing (point x) = x := by
  ext a
  change ofRing a ∈ (point x).asIdeal ↔ _
  rw [mem_point, ofRing_apply, val_eq_zero]

/-- Let `P` be a prime ideal of the ring of constructible functions and `x` the prime ideal of `A`
below it. For every neighbourhood of `x`, there is a function which is zero outside of it and does
not belong to `P`. -/
lemma exists_supported (P : PrimeSpectrum (constructibleRing A)) {U : Set (PrimeSpectrum A)}
    (hU : IsOpen[constructibleTopology (PrimeSpectrum A)] U) (hx : comap ofRing P ∈ U) :
    ∃ e : constructibleRing A, e ∉ P.asIdeal ∧ ∀ y ∉ U, e.val y = 0 := by
  induction hU with
  | univ => exact ⟨1, P.isPrime.one_notMem, fun y hy => (hy trivial).elim⟩
  | inter U V _ _ h1 h2 =>
    obtain ⟨e, he, he'⟩ := h1 hx.1
    obtain ⟨f, hf, hf'⟩ := h2 hx.2
    refine ⟨e * f, P.isPrime.mul_notMem he hf, fun y hy => ?_⟩
    change e.val y * f.val y = 0
    by_cases hyU : y ∈ U
    · rw [hf' y fun h => hy ⟨hyU, h⟩, mul_zero]
    · rw [he' y hyU, zero_mul]
  | sUnion S _ h =>
    obtain ⟨V, hV, hxV⟩ := hx
    obtain ⟨e, he, he'⟩ := h V hV hxV
    exact ⟨e, he, fun y hy => he' y fun h => hy ⟨V, hV, h⟩⟩
  | basic U hU =>
    rcases hU with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨V, ⟨a, rfl⟩, hxV, hV⟩ :=
        isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx h1
      exact ⟨ofRing a, hxV, fun y hy => val_eq_zero.2 (by_contra fun h => hy (hV h))⟩
    · obtain ⟨S, hS'⟩ := isCompact_isOpen_iff.1 ⟨h2, h1.isOpen_compl⟩
      have hU : ∀ y, y ∈ U ↔ ∀ a ∈ S, a ∈ y.asIdeal := fun y => by
        rw [← not_iff_not, ← Set.mem_compl_iff, ← hS', Set.mem_compl_iff, not_iff_not]
        rfl
      have hc : ∀ a : A, {y : PrimeSpectrum A | a ∈ y.asIdeal}ᶜ = {y | a ∉ y.asIdeal} :=
        fun a => rfl
      let e : A → constructibleRing A := fun a => piece {y | a ∈ y.asIdeal} (isOpen_zeroLocus a)
        (hc a ▸ isOpen_basicOpen a) 1 1 fun _ _ => by simp
      refine ⟨∏ a ∈ S, e a, ?_, fun y hy => ?_⟩
      · intro h
        obtain ⟨a, ha, ha'⟩ := (P.isPrime.prod_mem_iff).1 h
        have h3 : ofRing a ∈ P.asIdeal := (hU _).1 hx a ha
        let i : constructibleRing A := piece {y | a ∉ y.asIdeal} (isOpen_basicOpen a)
          (by
            have h : {y : PrimeSpectrum A | a ∉ y.asIdeal}ᶜ = {y | a ∈ y.asIdeal} := by ext; simp
            rw [h]; exact isOpen_zeroLocus a) 1 a fun y hy h => hy (val_eq_zero.1 h)
        have h4 : (1 : constructibleRing A) = e a + ofRing a * i := Subtype.ext (funext fun y => by
          change 1 = (e a).val y + val A y a * i.val y
          by_cases hy : a ∈ y.asIdeal
          · rw [piece_of_mem (U := {y | a ∈ y.asIdeal}) hy, val_eq_zero.2 hy]
            simp
          · rw [piece_of_notMem (U := {y | a ∈ y.asIdeal}) hy,
              piece_of_mem (U := {y | a ∉ y.asIdeal}) hy, map_one, zero_add,
              mul_one_div_cancel fun h => hy (val_eq_zero.1 h)])
        exact P.isPrime.one_notMem (h4 ▸ P.asIdeal.add_mem ha' (P.asIdeal.mul_mem_right _ h3))
      · rw [hU] at hy
        push Not at hy
        obtain ⟨a, ha, hay⟩ := hy
        rw [← ev_apply, map_prod]
        have h3 : (e a).val y = 0 := piece_of_notMem (U := {y | a ∈ y.asIdeal}) hay
        exact Finset.prod_eq_zero ha h3

lemma point_comap (P : PrimeSpectrum (constructibleRing A)) : point (comap ofRing P) = P := by
  let x := comap ofRing P
  have hle : (point x).asIdeal ≤ P.asIdeal := fun s hs => by
    obtain ⟨U, hU, hxU, a, b, h⟩ := s.property x
    obtain ⟨e, he, he'⟩ := exists_supported P hU hxU
    have ha : ofRing a ∈ P.asIdeal := by
      have h1 := mem_point.1 hs
      rw [(h x hxU).2, div_eq_zero_iff, or_iff_left (h x hxU).1, val_eq_zero] at h1
      exact h1
    have hb : ofRing b ∉ P.asIdeal := fun h1 => (h x hxU).1 (val_eq_zero.2 h1)
    have h2 : s * (ofRing b * e) = ofRing a * e := Subtype.ext (funext fun y => by
      change s.val y * (val A y b * e.val y) = val A y a * e.val y
      by_cases hy : y ∈ U
      · rw [(h y hy).2, ← mul_assoc, div_mul_cancel₀ _ (h y hy).1]
      · rw [he' y hy, mul_zero, mul_zero, mul_zero])
    exact (P.isPrime.mem_or_mem (h2 ▸ P.asIdeal.mul_mem_right _ ha)).resolve_right
      (P.isPrime.mul_notMem hb he)
  have hmax : (point x).asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (ev_surjective x)
  exact PrimeSpectrum.ext (hmax.eq_of_le P.isPrime.ne_top hle)

/-- The constructible topology is the topology induced by the spectrum of the ring of the
constructible functions. -/
lemma constructibleTopology_eq :
    constructibleTopology (PrimeSpectrum A) = induced point inferInstance := by
  refine le_antisymm ?_ (le_generateFrom fun U hU => ?_)
  · rw [← continuous_iff_le_induced]
    refine (@IsTopologicalBasis.continuous_iff _ _ (constructibleTopology _) _ _
      isTopologicalBasis_basic_opens _).2 ?_
    rintro _ ⟨s, rfl⟩
    have h : point ⁻¹' (basicOpen s : Set (PrimeSpectrum (constructibleRing A))) =
        {x : PrimeSpectrum A | s.val x ≠ 0} := by
      ext x
      exact not_congr mem_point
    rw [h]
    exact isOpen_ne_zero s
  · have h1 : IsOpen[constructibleTopology (PrimeSpectrum A)] U := isOpen_generateFrom_of_mem hU
    have h2 : IsOpen[constructibleTopology (PrimeSpectrum A)] Uᶜ :=
      isOpen_generateFrom_of_mem (compl_mem_constructibleTopologySubbasis_iff.2 hU)
    let e : constructibleRing A := piece U h1 h2 1 1 fun _ _ => by simp
    refine isOpen_induced_iff.2 ⟨basicOpen e, (basicOpen e).isOpen, ?_⟩
    ext x
    refine (not_congr mem_point).trans ⟨fun h => by_contra fun hx => h (piece_of_notMem hx),
      fun hx h => ?_⟩
    have h3 := (piece_of_mem hx).symm.trans h
    simp at h3

variable (A) in
/-- ORG14LNb5gE-16981 (4:43:01) [prop] The spectrum of the ring of the constructible functions on
`X = Spec A` is `X` with the constructible topology. -/
@[buffalo "ORG14LNb5gE-16981"]
noncomputable def constructibleHomeomorph :
    @Homeomorph (PrimeSpectrum A) (PrimeSpectrum (constructibleRing A))
      (constructibleTopology (PrimeSpectrum A)) inferInstance :=
  letI := constructibleTopology (PrimeSpectrum A)
  Equiv.toHomeomorphOfIsInducing ⟨point, comap ofRing, comap_point, point_comap⟩
    ⟨constructibleTopology_eq⟩

/-- The constructible functions are the families which are given by a fraction on every member of
some finite partition of the spectrum into constructible subsets. -/
theorem mem_constructibleRing_iff (s : ∀ x : PrimeSpectrum A, x.asIdeal.ResidueField) :
    s ∈ constructibleRing A ↔ ∃ (n : ℕ) (c : PrimeSpectrum A → Fin n) (a b : Fin n → A),
      (∀ i, IsConstructible (c ⁻¹' {i})) ∧
        ∀ x, val A x (b (c x)) ≠ 0 ∧ s x = val A x (a (c x)) / val A x (b (c x)) := by
  have hb : @IsTopologicalBasis (PrimeSpectrum A) (constructibleTopology _)
      {s | IsConstructible s} := by
    have h := @isTopologicalBasis_of_subbasis_of_inter _ (constructibleTopology _) _
      (constructibleTopology_eq_generateFrom_isConstructible (PrimeSpectrum A))
      fun s hs t ht => hs.inter ht
    have hu : (Set.univ : Set (PrimeSpectrum A)) ∈ {s | IsConstructible s} := IsConstructible.univ
    rwa [Set.insert_eq_of_mem hu] at h
  constructor
  · intro hs
    choose U hU hx a b h using hs
    choose V hV hxV hVU using fun x =>
      @IsTopologicalBasis.exists_subset_of_mem_open _ (constructibleTopology _) _ hb _ _ (hx x)
        (hU x)
    have hK : @CompactSpace (PrimeSpectrum A) (constructibleTopology _) :=
      @Function.Surjective.compactSpace _ _ _ (constructibleTopology _)
        _ (WithTopology.continuous_ofTopology _)
        (compactSpace_withConstructibleTopology (X := PrimeSpectrum A))
        (WithTopology.ofTopology_surjective _)
    obtain ⟨t, ht⟩ := @IsCompact.elim_finite_subcover _ (constructibleTopology _) _ _
      (@isCompact_univ _ (constructibleTopology _) hK) V
      (fun x => @IsTopologicalBasis.isOpen _ (constructibleTopology _) _ _ hb (hV x))
      fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
    let e := t.equivFin
    have h1 : ∀ x, ∃ i : Fin t.card, x ∈ V (e.symm i).val := fun x => by
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
      exact ⟨e ⟨y, hy⟩, by rwa [Equiv.symm_apply_apply]⟩
    classical
    refine ⟨t.card, fun x => Fin.find (fun i => x ∈ V (e.symm i).val) (h1 x),
      fun i => a (e.symm i).val, fun i => b (e.symm i).val, fun i => ?_, fun x => ?_⟩
    · have h2 : (fun x => Fin.find (fun i => x ∈ V (e.symm i).val) (h1 x)) ⁻¹' {i} =
          V (e.symm i).val \ ⋃ j ∈ Finset.univ.filter (· < i), V (e.symm j).val := by
        ext x
        rw [Set.mem_preimage, Set.mem_singleton_iff, Fin.find_eq_iff]
        simp
      rw [h2]
      exact (hV _).sdiff (IsConstructible.biUnion (Finset.finite_toSet _) fun j _ => hV _)
    · exact h _ x (hVU _ (Fin.find_spec (h1 x)))
  · rintro ⟨n, c, a, b, hc, h⟩ x
    refine ⟨c ⁻¹' {c x}, @IsTopologicalBasis.isOpen _ (constructibleTopology _) _ _ hb (hc _), rfl,
      a (c x), b (c x), fun y hy => ?_⟩
    have h1 : c y = c x := hy
    rw [← h1]
    exact h y

/-- The local ring at the point `x` of the ring of the constructible functions is the residue field
of `x`. -/
theorem isLocalization_residueField (x : PrimeSpectrum A) :
    letI := (ev A x).toAlgebra
    IsLocalization.AtPrime x.asIdeal.ResidueField (point x).asIdeal := by
  let := (ev A x).toAlgebra
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun z => ?_, fun {s t} h => ?_⟩
  · exact (IsUnit.mk0 _ fun h => s.property (mem_point.2 h))
  · obtain ⟨s, rfl⟩ := ev_surjective x z
    exact ⟨(s, 1), by rw [OneMemClass.coe_one, map_one, mul_one]; rfl⟩
  · have h1 : (s - t).val x = 0 := by
      have h2 : ev A x (s - t) = 0 := by rw [map_sub]; exact sub_eq_zero.2 h
      exact h2
    let e := piece {y | (s - t).val y = 0} (isOpen_eq_zero _) (isOpen_ne_zero (s - t)) 1 1
      fun _ _ => by simp
    refine ⟨⟨e, fun h2 => ?_⟩, ?_⟩
    · have h3 := mem_point.1 h2
      rw [piece_of_mem (U := {y | (s - t).val y = 0}) h1] at h3
      simp at h3
    · rw [← sub_eq_zero, ← mul_sub]
      refine Subtype.ext (funext fun y => ?_)
      change e.val y * (s - t).val y = 0
      by_cases hy : (s - t).val y = 0
      · rw [hy, mul_zero]
      · rw [piece_of_notMem (U := {y | (s - t).val y = 0}) hy, zero_mul]

end Buffalo.Topos.Constructible
