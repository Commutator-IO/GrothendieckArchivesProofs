/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.ConstructibleFunctionsUniversal
public import Buffalo.CategoryTheory.ToposFieldRings
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.CategoryTheory.Presentable.Adjunction
import Grothendieck.Attr

/-!
# The category of the regular rings

The regular commutative rings (in the sense of von Neumann) form a reflective subcategory of the
category of the commutative rings, stable under filtered colimits. The reflection of `A` is the ring
of the constructible functions on `Spec A`. The category of the regular rings is therefore locally
finitely presentable, and its finitely presentable objects are the rings of the constructible
functions on the spectra of the rings of finite type over `ℤ`.

## Main definitions

* `RegCat`: the category of the regular rings;
* `RegCat.free`: the reflection, `A ↦` the constructible functions on `Spec A`;
* `RegCat.adj`: the adjunction.

## Main results

* `isFinitelyPresentable_of_finiteType`: the rings of finite type over `ℤ` are finitely presentable;
* `RegCat.isFinitelyPresentable_iff`: the finitely presentable regular rings.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:44:06
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Constructible

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The rings of finite type over `ℤ` are finitely presentable in the category of the commutative
rings. -/
theorem isFinitelyPresentable_of_finiteType (R : CommRingCat.{v}) (h : Algebra.FiniteType ℤ R) :
    IsFinitelyPresentable.{v} R := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  let Z : CommRingCat.{v} := CommRingCat.of (ULift.{v} ℤ)
  have hZ (B : CommRingCat.{v}) (f g : Z ⟶ B) : f = g := by
    ext x
    exact congrArg (fun h : ℤ →+* B => h x.down)
      (Subsingleton.elim (f.hom.comp ULift.ringEquiv.symm.toRingHom)
        (g.hom.comp ULift.ringEquiv.symm.toRingHom))
  let z (B : CommRingCat.{v}) : Z ⟶ B :=
    CommRingCat.ofHom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom)
  have hZN : IsNoetherianRing (ULift.{v} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have hf : (z R).hom.FinitePresentation := by
    refine (RingHom.FinitePresentation.of_finiteType (A := ULift.{v} ℤ)).1 ?_
    let e : ULift.{v} ℤ ≃+* ℤ := ULift.ringEquiv
    refine RingHom.FiniteType.comp (f := e.toRingHom) ?_
      (RingHom.FiniteType.of_surjective _ e.surjective)
    have h1 : algebraMap ℤ R = Int.castRingHom R := rfl
    rw [← h1]
    exact RingHom.finiteType_algebraMap.2 h
  refine ⟨fun I _ _ => ⟨fun {F} => ⟨fun {c} hc => ⟨Types.FilteredColimit.isColimitOf _ _ ?_ ?_⟩⟩⟩⟩
  · intro f
    obtain ⟨i, g, -, h2⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      Z F { app i := z _, naturality := fun _ _ _ => hZ _ _ _ } (z R) c hc hf f (fun _ => hZ _ _ _)
    exact ⟨i, g, h2⟩
  · intro i j f₁ f₂ e
    obtain ⟨k, hik, hjk, e⟩ := RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit
      Z F { app i := z _, naturality := fun _ _ _ => hZ _ _ _ } (z R) c hc
      (RingHom.FiniteType.of_finitePresentation hf).essFiniteType
      f₁ (hZ _ _ _) f₂ (hZ _ _ _) e
    exact ⟨k, hik, hjk, e⟩

/-- The regular rings, in the category of the commutative rings. -/
def isRegular : ObjectProperty CommRingCat.{v} := fun R => IsVNRegular R

/-- The category of the regular rings. -/
abbrev RegCat : Type (v + 1) := isRegular.{v}.FullSubcategory

instance (I : Type u) [Category.{v} I] [IsFiltered I]
    [PreservesColimitsOfShape I (forget CommRingCat.{v})] :
    isRegular.{v}.IsClosedUnderColimitsOfShape I where
  colimitsOfShape_le := by
    rintro R ⟨p⟩
    change ∀ x : R, _
    intro x
    obtain ⟨i, y, rfl⟩ := Concrete.isColimit_exists_rep _ p.isColimit x
    obtain ⟨z, hz⟩ := p.prop_diag_obj i y
    exact ⟨p.ι.app i z, by rw [← map_mul, ← map_mul, hz]⟩

namespace RegCat

/-- The ring of the constructible functions on `Spec A`, as a regular ring. -/
noncomputable def freeObj (A : CommRingCat.{v}) : RegCat.{v} :=
  ⟨CommRingCat.of (constructibleRing A), isVNRegular_constructibleRing⟩

/-- The morphism from `A` to the constructible functions. -/
noncomputable def unit (A : CommRingCat.{v}) : A ⟶ (freeObj A).obj := CommRingCat.ofHom ofRing

/-- The universal property of the constructible functions. -/
noncomputable def homEquiv (A : CommRingCat.{v}) (R : RegCat.{v}) :
    (freeObj A ⟶ R) ≃ (A ⟶ isRegular.ι.obj R) where
  toFun f := unit A ≫ f.hom
  invFun g := ObjectProperty.homMk (CommRingCat.ofHom (liftRegular g.hom R.property))
  left_inv _ := ObjectProperty.hom_ext _ (CommRingCat.hom_ext (hom_ext_ofRing fun a =>
    liftRegular_ofRing _ R.property a))
  right_inv _ := CommRingCat.hom_ext (RingHom.ext fun a => liftRegular_ofRing _ R.property a)

lemma homEquiv_naturality (A : CommRingCat.{v}) (R R' : RegCat.{v}) (g : R ⟶ R')
    (h : freeObj A ⟶ R) : homEquiv A R' (h ≫ g) = homEquiv A R h ≫ isRegular.ι.map g :=
  (Category.assoc (unit A) h.hom g.hom).symm

/-- The reflection of the commutative rings to the regular rings. -/
noncomputable def free : CommRingCat.{v} ⥤ RegCat.{v} :=
  Adjunction.leftAdjointOfEquiv homEquiv homEquiv_naturality

/-- The reflection is left adjoint to the inclusion. -/
noncomputable def adj : free.{v} ⊣ isRegular.{v}.ι :=
  Adjunction.adjunctionOfEquivLeft homEquiv homEquiv_naturality

@[ext] lemma hom_ext_free {A : CommRingCat.{v}} {R : RegCat.{v}} {f g : freeObj A ⟶ R}
    (h : unit A ≫ f.hom = unit A ≫ g.hom) : f = g := (homEquiv A R).injective h

/-- A morphism of rings to a regular ring extends to the constructible functions. -/
noncomputable def lift {A : CommRingCat.{v}} {R : RegCat.{v}} (g : A ⟶ R.obj) : freeObj A ⟶ R :=
  (homEquiv A R).symm g

@[reassoc (attr := simp)] lemma unit_lift {A : CommRingCat.{v}} {R : RegCat.{v}} (g : A ⟶ R.obj) :
    unit A ≫ (lift g).hom = g := (homEquiv A R).apply_symm_apply g

lemma exists_lift (A : CommRingCat.{v}) (R : RegCat.{v}) (g : A →+* R.obj) :
    ∃ w : freeObj A ⟶ R, ∀ a : A, w.hom.hom (ofRing a) = g a :=
  ⟨lift (CommRingCat.ofHom g), fun a => ConcreteCategory.congr_hom (unit_lift _) a⟩

lemma hom_ext_ofRing {A : CommRingCat.{v}} {R : RegCat.{v}} {f g : freeObj A ⟶ R}
    (h : ∀ a : A, f.hom.hom (ofRing a) = g.hom.hom (ofRing a)) : f = g :=
  hom_ext_free (CommRingCat.hom_ext (RingHom.ext h))

noncomputable instance : Reflective isRegular.{v}.ι := ⟨free, adj⟩

instance : isRegular.{v}.ι.IsCardinalAccessible Cardinal.aleph0.{v} where
  preservesColimitOfShape I _ _ := by
    have := isFiltered_of_isCardinalFiltered I Cardinal.aleph0.{v}
    infer_instance

/-- The category of the regular rings is locally finitely presentable. -/
instance : IsLocallyFinitelyPresentable.{v} RegCat.{v} :=
  adj.isCardinalLocallyPresentable Cardinal.aleph0.{v}

/-- The ring of the constructible functions on the spectrum of a finitely presentable ring is
finitely presentable among the regular rings. -/
theorem isFinitelyPresentable_freeObj (A : CommRingCat.{v}) (hA : IsFinitelyPresentable.{v} A) :
    IsFinitelyPresentable.{v} (freeObj A) :=
  have h := adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{v} A
  h

/-! ### The finitely presentable regular rings -/

section Generation

variable {A : Type v} [CommRing A]

/-- A subring `B` of the ring of the constructible functions which contains the image of `A`, which
is of finite type if `A` is, and such that the morphisms from `B` are determined by their values on
the image of `A`. -/
def Good (B : Subring (constructibleRing A)) : Prop :=
  (∀ a, ofRing a ∈ B) ∧
    (∃ s : Finset (constructibleRing A), B = Subring.closure s ⊔ (ofRing (A := A)).range) ∧
    ∀ (S : Type v) [CommRing S] (f g : B →+* S),
      (∀ b : B, b.val ∈ (ofRing (A := A)).range → f b = g b) → f = g

lemma good_range : Good (ofRing (A := A)).range :=
  ⟨fun a => ⟨a, rfl⟩, ⟨∅, by simp⟩, fun S _ f g h => RingHom.ext fun b => h b b.property⟩

lemma Good.le_eqLocus {B C : Subring (constructibleRing A)} (hB : Good B) (hBC : B ≤ C)
    {S : Type v} [CommRing S] {f g : C →+* S}
    (h : ∀ b : C, b.val ∈ (ofRing (A := A)).range → f b = g b) :
    B ≤ (f.eqLocus g).map C.subtype := fun x hx => by
  have h1 := hB.2.2 S (f.comp (Subring.inclusion hBC)) (g.comp (Subring.inclusion hBC))
    fun b hb => h _ hb
  exact ⟨⟨x, hBC hx⟩, RingHom.congr_fun h1 ⟨x, hx⟩, rfl⟩

lemma eq_of_le_map {C : Subring (constructibleRing A)} {S : Type v} [CommRing S] {f g : C →+* S}
    (h : C ≤ (f.eqLocus g).map C.subtype) : f = g := RingHom.ext fun x => by
  obtain ⟨y, hy, hyx⟩ := h x.property
  obtain rfl : y = x := Subtype.ext hyx
  exact hy

lemma Good.sup {B C : Subring (constructibleRing A)} (hB : Good B) (hC : Good C) :
    Good (B ⊔ C) := by
  classical
  refine ⟨fun a => le_sup_left (a := B) (hB.1 a), ?_, fun S _ f g h => eq_of_le_map
    (sup_le (hB.le_eqLocus le_sup_left h) (hC.le_eqLocus le_sup_right h))⟩
  obtain ⟨s, hs⟩ := hB.2.1
  obtain ⟨t, ht⟩ := hC.2.1
  refine ⟨s ∪ t, ?_⟩
  rw [Finset.coe_union, Subring.closure_union, hs, ht, sup_sup_sup_comm, sup_idem]

lemma Good.adjoin {B : Subring (constructibleRing A)} (hB : Good B) {s t : constructibleRing A}
    (hs : s ∈ B) (ht : IsQInv s t) : Good (B ⊔ Subring.closure {t}) := by
  classical
  refine ⟨fun a => le_sup_left (a := B) (hB.1 a), ?_, fun S _ f g h => eq_of_le_map ?_⟩
  · obtain ⟨u, hu⟩ := hB.2.1
    refine ⟨u ∪ {t}, ?_⟩
    rw [Finset.coe_union, Subring.closure_union, Finset.coe_singleton, hu, sup_right_comm]
  · have h1 := hB.le_eqLocus le_sup_left h
    refine sup_le h1 (Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_))
    obtain ⟨y, hy, rfl⟩ := h1 hs
    have hy' : f y = g y := hy
    let t' : (B ⊔ Subring.closure {t} : Subring _) :=
      ⟨t, (le_sup_right : Subring.closure {t} ≤ _) (Subring.subset_closure rfl)⟩
    have h2 : IsQInv y t' := ⟨Subtype.ext ht.1, Subtype.ext ht.2⟩
    have h3 := h2.map f
    rw [hy'] at h3
    exact ⟨t', h3.unique (h2.map g), rfl⟩

lemma exists_good (F : Finset (constructibleRing A)) :
    ∃ B : Subring (constructibleRing A), Good B ∧ ∀ s ∈ F, s ∈ B := by
  classical
  let U : Subring (constructibleRing A) :=
    { carrier := {s | ∃ B, Good B ∧ s ∈ B}
      zero_mem' := ⟨_, good_range, zero_mem _⟩
      one_mem' := ⟨_, good_range, one_mem _⟩
      add_mem' := fun ⟨B, hB, h⟩ ⟨C, hC, h'⟩ => ⟨_, hB.sup hC,
        add_mem (le_sup_left (a := B) h) (le_sup_right (b := C) h')⟩
      mul_mem' := fun ⟨B, hB, h⟩ ⟨C, hC, h'⟩ => ⟨_, hB.sup hC,
        mul_mem (le_sup_left (a := B) h) (le_sup_right (b := C) h')⟩
      neg_mem' := fun ⟨B, hB, h⟩ => ⟨B, hB, neg_mem h⟩ }
  have hU : U = ⊤ := subring_eq_top U (fun a => ⟨_, good_range, ⟨a, rfl⟩⟩)
    fun s t ⟨B, hB, h⟩ ht => ⟨_, hB.adjoin h ht,
      (le_sup_right : Subring.closure {t} ≤ _) (Subring.subset_closure rfl)⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨_, good_range, by simp⟩
  | insert s F _ ih =>
    obtain ⟨B, hB, h⟩ := ih
    obtain ⟨C, hC, h'⟩ : s ∈ U := hU ▸ Subring.mem_top s
    refine ⟨_, hB.sup hC, fun x hx => ?_⟩
    obtain rfl | hx := Finset.mem_insert.1 hx
    · exact le_sup_right (b := C) h'
    · exact le_sup_left (a := B) (h x hx)

lemma Good.finiteType {B : Subring (constructibleRing A)} (hB : Good B)
    (hA : Algebra.FiniteType ℤ A) : Algebra.FiniteType ℤ B := by
  classical
  obtain ⟨u, hu⟩ := hA.out
  obtain ⟨s, hs⟩ := hB.2.1
  have h1 : (ofRing (A := A)).range = Subring.closure (ofRing '' (u : Set A)) := by
    rw [← RingHom.map_closure, RingHom.range_eq_map]
    congr 1
    have h2 := Algebra.adjoin_int (u : Set A)
    rw [hu] at h2
    refine (eq_top_iff.2 fun x _ => ?_).symm
    have h3 : x ∈ (⊤ : Subalgebra ℤ A) := trivial
    rw [h2] at h3
    exact h3
  have h4 : subalgebraOfSubring B = Algebra.adjoin ℤ (s ∪ u.image ofRing : Finset _) := by
    rw [Algebra.adjoin_int, Finset.coe_union, Subring.closure_union, Finset.coe_image, ← h1, ← hs]
  exact (Subalgebra.fg_iff_finiteType (subalgebraOfSubring B)).1 ⟨_, h4.symm⟩

end Generation

/-- A retract `R` of the ring of the constructible functions on `Spec A`, `A` of finite type over
`ℤ`, is the ring of the constructible functions on `Spec C`, for a ring `C` of finite type. -/
lemma exists_iso_of_retract {A : CommRingCat.{v}} (hA : Algebra.FiniteType ℤ A) {R : RegCat.{v}}
    (i : R ⟶ freeObj A) (r : freeObj A ⟶ R) (hir : i ≫ r = 𝟙 R) :
    ∃ C : CommRingCat.{v}, Algebra.FiniteType ℤ C ∧ Nonempty (freeObj C ≅ R) := by
  classical
  obtain ⟨u, hu⟩ := hA.out
  let η : A →+* constructibleRing A := ofRing
  let e : constructibleRing A →+* constructibleRing A := (r ≫ i).hom.hom
  let ρ : constructibleRing A →+* R.obj := r.hom.hom
  have hρe (x) : ρ (e x) = ρ x :=
    ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom
      (show (r ≫ i) ≫ r = r by rw [Category.assoc, hir, Category.comp_id])) x
  obtain ⟨B, hB, hF⟩ := exists_good (u.image fun a => e (η a) - η a)
  have hB' := hB.finiteType hA
  let j : A →+* B := η.codRestrict B hB.1
  -- the ring of finite type, with its morphism to `R`
  obtain ⟨C, hC, π, hπ, hπ', α, hα₀⟩ : ∃ (C : CommRingCat.{v}) (_ : Algebra.FiniteType ℤ C)
      (π : B →+* C), Function.Surjective π ∧ (∀ a ∈ u, ∀ b : B, b.val = e (η a) - η a → π b = 0) ∧
      ∃ α : C →+* R.obj, ∀ b, α (π b) = ρ b.val := by
    let I : Ideal B := Ideal.span {b | ∃ a ∈ u, b.val = e (η a) - η a}
    refine ⟨CommRingCat.of (B ⧸ I), inferInstanceAs (Algebra.FiniteType ℤ (B ⧸ I)),
      Ideal.Quotient.mk I, Ideal.Quotient.mk_surjective, fun a ha b hb =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, ha, hb⟩),
      Ideal.Quotient.lift I (ρ.comp B.subtype) fun b hb => ?_, fun b => rfl⟩
    have h1 : I ≤ RingHom.ker (ρ.comp B.subtype) := Ideal.span_le.2 (by
      rintro b ⟨a, -, hb⟩
      change ρ b.val = 0
      rw [hb, map_sub, hρe, sub_self])
    exact h1 hb
  obtain ⟨α', hα'⟩ := exists_lift C R α
  -- the morphism from `T(A)`
  let q : B →+* constructibleRing C := (ofRing (A := C)).comp π
  obtain ⟨w, hwη⟩ := exists_lift A (freeObj C) (q.comp j)
  have hw (b : B) : w.hom.hom b.val = q b := by
    refine RingHom.congr_fun (f := w.hom.hom.comp B.subtype) (g := q) (hB.2.2 _ _ _ ?_) b
    rintro ⟨_, _⟩ ⟨a, rfl⟩
    exact hwη a
  have hα (b : B) : α'.hom.hom (q b) = ρ b.val := (hα' (π b)).trans (hα₀ b)
  have h1 : w ≫ α' = r := hom_ext_ofRing fun a =>
    (congrArg α'.hom.hom (hwη a)).trans (hα (j a))
  have h2 (x : constructibleRing A) : w.hom.hom (e x) = w.hom.hom x := by
    let f : A →+* constructibleRing C := (w.hom.hom.comp e).comp η
    let g : A →+* constructibleRing C := w.hom.hom.comp η
    have h3 : (⊤ : Subalgebra ℤ A) ≤ AlgHom.equalizer f.toIntAlgHom g.toIntAlgHom := by
      rw [← hu]
      refine Algebra.adjoin_le fun a ha => ?_
      change w.hom.hom (e (η a)) = w.hom.hom (η a)
      let b : B := ⟨e (η a) - η a, hF _ (Finset.mem_image_of_mem _ ha)⟩
      have h4 : q b = 0 := (congrArg ofRing (hπ' a ha b rfl)).trans (map_zero _)
      exact sub_eq_zero.1 ((map_sub w.hom.hom (e (η a)) (η a)).symm.trans ((hw b).trans h4))
    exact RingHom.congr_fun (Constructible.hom_ext_ofRing (f := w.hom.hom.comp e)
      (g := w.hom.hom) fun a => h3 (x := a) trivial) x
  have h5 : α' ≫ i ≫ w = 𝟙 _ := hom_ext_ofRing fun c => by
    obtain ⟨b, rfl⟩ := hπ c
    exact (congrArg (fun x => w.hom.hom (i.hom.hom x)) (hα b)).trans ((h2 b.val).trans (hw b))
  have h6 : (i ≫ w) ≫ α' = 𝟙 _ := by rw [Category.assoc, h1, hir]
  exact ⟨C, hC, ⟨⟨α', i ≫ w, h5, h6⟩⟩⟩

/-- The finitely presentable objects of the category of the regular rings are the rings of the
constructible functions on the spectra of the rings of finite type over `ℤ`. -/
theorem isFinitelyPresentable_iff (R : RegCat.{v}) : IsFinitelyPresentable.{v} R ↔
    ∃ C : CommRingCat.{v}, Algebra.FiniteType ℤ C ∧ Nonempty (freeObj C ≅ R) := by
  constructor
  · intro hR
    obtain ⟨P, -, hP⟩ := HasCardinalFilteredGenerator.exists_generator CommRingCat.{v}
      Cardinal.aleph0.{v}
    have h1 : isCardinalPresentable RegCat.{v} Cardinal.aleph0.{v} R := hR
    rw [(adj.isCardinalFilteredGenerator hP).isPresentable_eq_retractClosure] at h1
    obtain ⟨S, ⟨A, hA, ⟨e⟩⟩, ⟨ρ⟩⟩ := h1
    exact exists_iso_of_retract (finiteType_of_isFinitelyPresentable A
      (hP.le_isCardinalPresentable A hA)) (ρ.i ≫ e.inv) (e.hom ≫ ρ.r) (by
        refine (Category.assoc _ _ _).trans ((congrArg (ρ.i ≫ ·) ?_).trans ρ.retract)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ ρ.r) e.inv_hom_id).trans (Category.id_comp _)))
  · rintro ⟨C, hC, ⟨e⟩⟩
    have := isFinitelyPresentable_freeObj C (isFinitelyPresentable_of_finiteType C hC)
    exact isCardinalPresentable_of_iso e Cardinal.aleph0.{v}

/-! ### Quotients and products -/

/-- The quotient of a regular ring by a principal ideal. -/
noncomputable def quot (R : RegCat.{v}) (a : R.obj) : RegCat.{v} :=
  ⟨CommRingCat.of (R.obj ⧸ Ideal.span {a}),
    R.property.of_surjective _ Ideal.Quotient.mk_surjective⟩

/-- The projection to the quotient. -/
noncomputable def proj (R : RegCat.{v}) (a : R.obj) : R ⟶ quot R a :=
  ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))

lemma proj_self (R : RegCat.{v}) (a : R.obj) : (proj R a).hom a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

lemma proj_surjective (R : RegCat.{v}) (a : R.obj) : Function.Surjective (proj R a).hom :=
  Ideal.Quotient.mk_surjective

/-- The universal property of the quotient. -/
noncomputable def descQuot {R S : RegCat.{v}} {a : R.obj} (f : R ⟶ S) (h : f.hom a = 0) :
    quot R a ⟶ S :=
  ObjectProperty.homMk (CommRingCat.ofHom (Ideal.Quotient.lift _ f.hom.hom fun b hb => by
    have h1 : Ideal.span {a} ≤ RingHom.ker f.hom.hom :=
      Ideal.span_le.2 (Set.singleton_subset_iff.2 h)
    exact h1 hb))

@[reassoc (attr := simp)] lemma proj_descQuot {R S : RegCat.{v}} {a : R.obj} (f : R ⟶ S)
    (h : f.hom a = 0) : proj R a ≫ descQuot f h = f := rfl

lemma hom_ext_quot {R S : RegCat.{v}} {a : R.obj} {f g : quot R a ⟶ S}
    (h : proj R a ≫ f = proj R a ≫ g) : f = g := by
  refine ObjectProperty.hom_ext _ (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
  obtain ⟨y, rfl⟩ := proj_surjective R a x
  exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom h) y

/-- The quotient of a finitely presentable regular ring by a principal ideal is finitely
presentable. -/
theorem isFinitelyPresentable_quot (R : RegCat.{v}) (hR : IsFinitelyPresentable.{v} R)
    (a : R.obj) : IsFinitelyPresentable.{v} (quot R a) := by
  let f : freeObj freeOne ⟶ R := lift (freeOne.lift a)
  let g : freeObj freeOne ⟶ R := lift (freeOne.lift 0)
  have hf {S : RegCat.{v}} (h : R ⟶ S) : f ≫ h = g ≫ h ↔ h.hom a = 0 := by
    have h1 : h.hom.hom ((unit freeOne ≫ f.hom) freeOne.gen) = h.hom a := by
      rw [unit_lift]
      exact congrArg _ (freeOne.lift_gen a)
    have h2 : h.hom.hom ((unit freeOne ≫ g.hom) freeOne.gen) = 0 := by
      rw [unit_lift]
      exact (congrArg _ (freeOne.lift_gen 0)).trans (map_zero _)
    constructor
    · intro h3
      rw [← h1, ← h2]
      exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom h3)
        (unit freeOne freeOne.gen)
    · intro h3
      exact hom_ext_free (freeOne.hom_ext (h1.trans (h3.trans h2.symm)))
  let c : Cofork f g := Cofork.ofπ (proj R a) ((hf _).2 (proj_self R a))
  have hc : IsColimit c := Cofork.IsColimit.mk' _ fun s =>
    ⟨descQuot s.π ((hf _).1 s.condition), proj_descQuot _ _, fun {m} hm =>
      hom_ext_quot (hm.trans (proj_descQuot _ _).symm)⟩
  have hF := isFinitelyPresentable_freeObj freeOne.{v} isFinitelyPresentable_freeOne
  exact (ObjectProperty.isFinitelyPresentable.{v} RegCat.{v}).prop_of_isColimit hc
    (by rintro (_ | _) <;> assumption)

/-- The product of two regular rings. -/
noncomputable def prod (R S : RegCat.{v}) : RegCat.{v} :=
  ⟨CommRingCat.of (R.obj × S.obj), by
    change ∀ x : R.obj × S.obj, _
    intro x
    obtain ⟨y, hy⟩ := R.property x.1
    obtain ⟨z, hz⟩ := S.property x.2
    exact ⟨(y, z), Prod.ext hy hz⟩⟩

/-- For a surjective morphism `p : E ⟶ A` whose kernel is generated by an element `c` which acts on
it as the identity, the morphism `T(p)` between the rings of constructible functions is surjective
and `c` acts as the identity on its kernel. -/
lemma exists_surjective {E A : CommRingCat.{v}} (p : E →+* A) (hp : Function.Surjective p) (c : E)
    (hc : p c = 0) (hc' : ∀ x, p x = 0 → c * x = x) :
    ∃ P : constructibleRing E →+* constructibleRing A, (∀ x, P (ofRing x) = ofRing (p x)) ∧
      Function.Surjective P ∧ ∀ x, P x = 0 → ofRing c * x = x := by
  obtain ⟨P, hP⟩ := exists_lift E (freeObj A) ((ofRing (A := A)).comp p)
  refine ⟨P.hom.hom, hP, ?_, fun x hx => ?_⟩
  · refine RingHom.range_eq_top.1 (subring_eq_top _ (fun a => ?_) ?_)
    · obtain ⟨x, rfl⟩ := hp a
      exact ⟨ofRing x, hP x⟩
    · rintro _ t ⟨y, rfl⟩ ht
      obtain ⟨z, hz⟩ := isVNRegular_constructibleRing.exists_isQInv y
      exact ⟨z, (hz.map P.hom.hom).unique ht⟩
  · let π : E →+* (quot (freeObj E) (ofRing c)).obj :=
      (proj (freeObj E) (ofRing c)).hom.hom.comp ofRing
    have hπ : RingHom.ker p ≤ RingHom.ker π := fun y hy => by
      change (proj (freeObj E) (ofRing c)).hom.hom (ofRing y) = 0
      have h3 : ofRing (A := E) y = ofRing c * ofRing y := by rw [← map_mul, hc' y hy]
      refine (congrArg _ h3).trans ((map_mul (proj (freeObj E) (ofRing c)).hom.hom _ _).trans ?_)
      exact (congrArg (· * _) (proj_self (freeObj E) (ofRing c))).trans (zero_mul _)
    obtain ⟨γ, hγ⟩ := exists_lift A (quot (freeObj E) (ofRing c))
      (RingHom.liftOfSurjective p hp ⟨π, hπ⟩)
    have h1 : P ≫ γ = proj (freeObj E) (ofRing c) := hom_ext_ofRing fun y =>
      (congrArg γ.hom.hom (hP y)).trans ((hγ (p y)).trans
        (RingHom.liftOfRightInverse_comp_apply _ _ _ _ y))
    have h2 : (proj (freeObj E) (ofRing c)).hom.hom x = 0 := by
      rw [← h1]
      exact (congrArg γ.hom.hom hx).trans (map_zero _)
    obtain ⟨y, rfl⟩ : ∃ y : constructibleRing E, y * ofRing c = x :=
      Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
    rw [mul_left_comm, ← map_mul, hc' c hc]

/-- A criterion for a ring to be the product of two others. -/
lemma bijective_prod {T : Type*} {R : Type*} {S : Type*} [CommRing T] [CommRing R] [CommRing S]
    {P : T →+* R} {Q : T →+* S} (hP : Function.Surjective P) (hQ : Function.Surjective Q) {c d : T}
    (hc : ∀ x, P x = 0 → c * x = x) (hd : ∀ x, Q x = 0 → d * x = x) (h0 : c * d = 0)
    (h1 : P d = 1) (h2 : Q c = 1) : Function.Bijective (P.prod Q) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rw [← hc x (congrArg Prod.fst hx), ← hd x (congrArg Prod.snd hx), ← mul_assoc, h0, zero_mul]
  · have h3 : P c = 0 := by
      have h := congrArg P h0
      rwa [map_mul, h1, mul_one, map_zero] at h
    have h4 : Q d = 0 := by
      have h := congrArg Q h0
      rwa [map_mul, h2, one_mul, map_zero] at h
    rintro ⟨x, y⟩
    obtain ⟨x, rfl⟩ := hP x
    obtain ⟨y, rfl⟩ := hQ y
    refine ⟨d * x + c * y, Prod.ext ?_ ?_⟩
    · change P _ = P x
      rw [map_add, map_mul, map_mul, h1, h3, one_mul, zero_mul, add_zero]
    · change Q _ = Q y
      rw [map_add, map_mul, map_mul, h2, h4, one_mul, zero_mul, zero_add]

/-- The product of two finitely presentable regular rings is finitely presentable: the disjoint sum
of two of the compact spaces considered here is again one of them. -/
theorem isFinitelyPresentable_prod (R S : RegCat.{v}) (hR : IsFinitelyPresentable.{v} R)
    (hS : IsFinitelyPresentable.{v} S) : IsFinitelyPresentable.{v} (prod R S) := by
  obtain ⟨A, hA, ⟨a⟩⟩ := (isFinitelyPresentable_iff R).1 hR
  obtain ⟨B, hB, ⟨b⟩⟩ := (isFinitelyPresentable_iff S).1 hS
  let E : CommRingCat.{v} := CommRingCat.of (A × B)
  obtain ⟨P, hP, hP1, hP2⟩ := exists_surjective (E := E) (A := A) (RingHom.fst A B)
    Prod.fst_surjective (0, 1) rfl fun x hx => Prod.ext ((zero_mul _).trans hx.symm) (one_mul _)
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_surjective (E := E) (A := B) (RingHom.snd A B)
    Prod.snd_surjective (1, 0) rfl fun x hx => Prod.ext (one_mul _) ((zero_mul _).trans hx.symm)
  have hC : Function.Bijective (P.prod Q) := by
    refine bijective_prod hP1 hQ1 hP2 hQ2 ?_ ?_ ?_
    · rw [← map_mul]
      exact (congrArg (ofRing (A := E)) (Prod.ext (zero_mul _) (mul_zero _))).trans (map_zero _)
    · rw [hP]
      exact map_one _
    · rw [hQ]
      exact map_one _
  let ea : constructibleRing A ≃+* R.obj := (isRegular.ι.mapIso a).commRingCatIsoToRingEquiv
  let eb : constructibleRing B ≃+* S.obj := (isRegular.ι.mapIso b).commRingCatIsoToRingEquiv
  exact (isFinitelyPresentable_iff _).2 ⟨E, inferInstanceAs (Algebra.FiniteType ℤ (A × B)),
    ⟨isRegular.isoMk ((RingEquiv.ofBijective _ hC).trans (ea.prodCongr eb)).toCommRingCatIso⟩⟩

end RegCat

end Buffalo.Topos.Classify
