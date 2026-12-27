/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.Buffalo
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Order.ULift
import Grothendieck.Attr

/-!
# p:presheaf: a topos with (A) and (B) that is not a topos of presheaves

In the topos course (video `PqCQM3Pcl6Q`, 1:26:22 and 7:31:23), Grothendieck asked whether the
topoi of presheaves are the topoi in which the products of epimorphisms are epimorphisms and the
products distribute over the sums (conditions (A) and (B) of the edition's note
`docs/buffalo-open/article.tex`; `OpenProblems.Buffalo.PresheafToposConjecture`, whose docstring
says how the question was read). The note answers no, with the sheaves on `[0,1)` for the topology
of the intervals `[0,a)`. This file checks that answer on a site. The argument is ours.

The site is the ordered set `ℚ`, where a sieve covers `a` when it contains all the `b < a`: `a`
stands for the open set of the rational numbers `< a`. (These sheaves are those on `[0,1)` for the
intervals `[0,a)`, by the comparison lemma and an increasing bijection of `ℚ` with
`ℚ ∩ (0,1)`; this is not proved here.) Every object of this site has a smallest covering sieve,
and on such a site (A) and (B) hold: to lift a family of sections, however large, one restricts
to the smallest covering sieve only once. On the other hand, a representable presheaf has the
following property: every family of arrows to it that is jointly epimorphic has a member with a
section. No sheaf `P` on the site has this property, since `P` is covered by its parts below `c`,
for the `c` strictly smaller than some `b` with `P(b) ≠ ∅`.

The paper hexagon:2612.07760 (v1), §§ 3.8 and 7.3, says that it neither confirms nor refutes the
statement that a locally connected topos in which the products of epimorphisms are epimorphisms is
a topos of presheaves. The example applies to it too if one grants that (B) amounts to local
connectedness, which the lecture states and which is not proved here.

## Main results

* `OpenProblems.Buffalo.productsOfEpisAreEpi_of_smallestCover`,
  `productsDistributeOverCoproducts_of_smallestCover`: (A) and (B) hold for the sheaves of sets
  on a small site where every object has a smallest covering sieve.
* `OpenProblems.Buffalo.isEmpty_sheaf_lowerIntervalTopology_equiv`: the sheaves on a nonempty
  dense linear order without smallest element, for the topology above, are not equivalent to the
  presheaves on a small category.
* `OpenProblems.Buffalo.not_presheafToposConjecture`: the question, as stated in
  `PresheafToposConjecture`, has the answer no, in every universe.

## Not formalised

The equivalence, stated in the lecture, of (B) with local connectedness; the comparison with the
sheaves on `[0,1)`; what (A) and (B) characterise among the topoi.

## References

* the Buffalo lectures (1973), topos course, video `PqCQM3Pcl6Q`, 1:24:13–1:28:00 and
  7:31:23–7:33:15
* the edition's note on the open problems, `docs/buffalo-open/article.tex`, p:presheaf
* hexagon:2612.07760 (v1), §§ 3.8 and 7.3
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace OpenProblems.Buffalo

section SmallestCover

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-- A section of a product of sheaves of sets is given by a section of each factor. -/
theorem exists_section_pi {ι : Type u} (X : ι → Sheaf J (Type u)) (U : Cᵒᵖ)
    (x : ∀ i, (X i).obj.obj U) :
    ∃ y : (∏ᶜ X).obj.obj U, ∀ i, (Pi.π X i).hom.app U y = x i := by
  let Φ : Sheaf J (Type u) ⥤ Type u := sheafToPresheaf J (Type u) ⋙ (evaluation _ _).obj U
  have h := isLimitOfPreserves Φ (limit.isLimit (Discrete.functor X))
  obtain ⟨y, hy, -⟩ := (Types.isLimit_iff _).1 ⟨h⟩ (fun j => x j.as) (by
    rintro ⟨i⟩ ⟨j⟩ f
    obtain rfl : i = j := Discrete.eq_of_hom f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    simp)
  exact ⟨y, fun i => hy ⟨i⟩⟩

/-- Two sections of a product of sheaves of sets with the same components are equal. -/
theorem section_pi_ext {ι : Type u} (X : ι → Sheaf J (Type u)) (U : Cᵒᵖ)
    {y z : (∏ᶜ X).obj.obj U}
    (h : ∀ i, (Pi.π X i).hom.app U y = (Pi.π X i).hom.app U z) : y = z := by
  let Φ : Sheaf J (Type u) ⥤ Type u := sheafToPresheaf J (Type u) ⋙ (evaluation _ _).obj U
  have hl := isLimitOfPreserves Φ (limit.isLimit (Discrete.functor X))
  exact (Types.isLimitEquivSections hl).injective (Subtype.ext (funext fun j => h j.as))

/-- The presheaf of the pairs of an index and a section of the sheaf with this index: the sum of
the sheaves `X i` among the presheaves. -/
def sigmaPresheaf {ι : Type u} (X : ι → Sheaf J (Type u)) : Cᵒᵖ ⥤ Type u where
  obj U := Σ i, (X i).obj.obj U
  map f := ↾fun x => ⟨x.1, (X x.1).obj.map f x.2⟩

/-- The sum of the sheaves `X i` among the presheaves, as a cocone. -/
def sigmaPresheafCocone {ι : Type u} (X : ι → Sheaf J (Type u)) :
    Cocone (Discrete.functor X ⋙ sheafToPresheaf J (Type u)) where
  pt := sigmaPresheaf X
  ι := Discrete.natTrans fun i => { app := fun U => ↾fun x => ⟨i.as, x⟩ }

/-- The cocone `sigmaPresheafCocone` is a colimit. -/
def isColimitSigmaPresheafCocone {ι : Type u} (X : ι → Sheaf J (Type u)) :
    IsColimit (sigmaPresheafCocone X) where
  desc s :=
    { app := fun U => ↾fun x => (s.ι.app ⟨x.1⟩).app U x.2
      naturality := fun U V f => by
        ext x
        exact ConcreteCategory.congr_hom ((s.ι.app ⟨x.1⟩).naturality f) x.2 }
  fac s j := rfl
  uniq s m hm := by
    ext U x
    exact ConcreteCategory.congr_hom (congr_app (hm ⟨x.1⟩) U) x.2

/-- The map from the sum of the sheaves `X i` among the presheaves to their sum among the
sheaves. -/
noncomputable def sigmaPresheafMap {ι : Type u} (X : ι → Sheaf J (Type u)) :
    sigmaPresheaf X ⟶ (∐ X).obj :=
  (isColimitSigmaPresheafCocone X).desc
    ((sheafToPresheaf J (Type u)).mapCocone (colimit.cocone (Discrete.functor X)))

/-- The map `sigmaPresheafMap` is the sheafification of `sigmaPresheaf X`, up to an isomorphism. -/
theorem exists_sigmaPresheafMap_eq {ι : Type u} (X : ι → Sheaf J (Type u)) :
    ∃ e : sheafify J (sigmaPresheaf X) ≅ (∐ X).obj,
      sigmaPresheafMap X = toSheafify J (sigmaPresheaf X) ≫ e.hom := by
  let e := (Sheaf.isColimitSheafifyCocone _
    (isColimitSigmaPresheafCocone X)).coconePointUniqueUpToIso
      (colimit.isColimit (Discrete.functor X))
  refine ⟨(sheafToPresheaf J (Type u)).mapIso e, ?_⟩
  refine (isColimitSigmaPresheafCocone X).hom_ext fun j => ?_
  have h := (Sheaf.isColimitSheafifyCocone _
    (isColimitSigmaPresheafCocone X)).comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (Discrete.functor X)) j
  have h' := congr_arg (fun f => f.hom) h
  have h₁ := Sheaf.sheafifyCocone_ι_app_val (sigmaPresheafCocone X) j
  refine ((isColimitSigmaPresheafCocone X).fac _ j).trans (h'.symm.trans ?_)
  change ((Sheaf.sheafifyCocone (sigmaPresheafCocone X)).ι.app j).hom ≫ e.hom.hom = _
  rw [h₁]
  rfl

instance {ι : Type u} (X : ι → Sheaf J (Type u)) :
    Presheaf.IsLocallyInjective J (sigmaPresheafMap X) := by
  obtain ⟨e, he⟩ := exists_sigmaPresheafMap_eq X
  rw [he]
  infer_instance

instance {ι : Type u} (X : ι → Sheaf J (Type u)) :
    Presheaf.IsLocallySurjective J (sigmaPresheafMap X) := by
  obtain ⟨e, he⟩ := exists_sigmaPresheafMap_eq X
  rw [he]
  infer_instance

theorem sigmaPresheafMap_app {ι : Type u} (X : ι → Sheaf J (Type u)) (U : Cᵒᵖ) (i : ι)
    (x : (X i).obj.obj U) :
    (sigmaPresheafMap X).app U ⟨i, x⟩ = (Sigma.ι X i).hom.app U x := rfl

variable (M : ∀ U : C, Sieve U) (hM : ∀ (U : C) (S : Sieve U), S ∈ J U ↔ M U ≤ S)

include hM

/-- If every object of the site has a smallest covering sieve, then the products of epimorphisms
of sheaves of sets are epimorphisms. -/
theorem productsOfEpisAreEpi_of_smallestCover : ProductsOfEpisAreEpi (Sheaf J (Type u)) := by
  intro ι X Y f hf
  rw [← Sheaf.isLocallySurjective_iff_epi]
  refine ⟨fun {U} y => (hM U _).2 fun V g hg => ?_⟩
  have h : ∀ i, ∃ x : (X i).obj.obj (op V), (f i).hom.app _ x =
      (Y i).obj.map g.op ((Pi.π Y i).hom.app _ y) := fun i => by
    have := (Sheaf.isLocallySurjective_iff_epi (f i)).2 (hf i)
    exact (hM U _).1 (Presheaf.imageSieve_mem J (f i).hom ((Pi.π Y i).hom.app _ y)) g hg
  choose x hx using h
  obtain ⟨x', hx'⟩ := exists_section_pi X (op V) x
  refine ⟨x', section_pi_ext Y _ fun i => ?_⟩
  have h₁ := ConcreteCategory.congr_hom
    (congr_app (congr_arg (fun f => f.hom) (Limits.Pi.map_π f i)) (op V)) x'
  have h₂ := ConcreteCategory.congr_hom ((Pi.π Y i).hom.naturality g.op) y
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change (f i).hom.app _ ((Pi.π X i).hom.app _ x') = _
  rw [hx', hx]
  rfl

/-- If every object of the site has a smallest covering sieve, then the products distribute over
the sums in the category of sheaves of sets. -/
theorem productsDistributeOverCoproducts_of_smallestCover :
    ProductsDistributeOverCoproducts (Sheaf J (Type u)) := by
  intro ι I X
  set θ := Sigma.desc fun s : (∀ i, I i) =>
    (Limits.Pi.map fun i => Sigma.ι (X i) (s i) : ∏ᶜ (fun i => X i (s i)) ⟶ ∏ᶜ fun i => ∐ X i)
    with hθ
  let P : (∀ i, I i) → Sheaf J (Type u) := fun s => ∏ᶜ fun i => X i (s i)
  have key : ∀ (U : Cᵒᵖ) (s : ∀ i, I i) (x : (P s).obj.obj U) (i : ι),
      (Pi.π (fun i => ∐ X i) i).hom.app U ((sigmaPresheafMap P ≫ θ.hom).app U ⟨s, x⟩) =
        (sigmaPresheafMap (X i)).app U ⟨s i, (Pi.π (fun i => X i (s i)) i).hom.app U x⟩ := by
    intro U s x i
    have h : Sigma.ι P s ≫ θ ≫ Pi.π (fun i => ∐ X i) i =
        Pi.π (fun i => X i (s i)) i ≫ Sigma.ι (X i) (s i) := by
      rw [hθ, ← Category.assoc, Sigma.ι_comp_desc, Limits.Pi.map_π]
    exact ConcreteCategory.congr_hom (congr_app (congr_arg (fun f => f.hom) h) U) x
  have hinj : Presheaf.IsLocallyInjective J (sigmaPresheafMap P ≫ θ.hom) := by
    refine ⟨fun {U} => ?_⟩
    rintro ⟨s, x⟩ ⟨t, y⟩ h
    refine (hM _ _).2 fun V g hg => ?_
    have h₁ : ∀ i, (⟨s i, (X i (s i)).obj.map g.op ((Pi.π (fun i => X i (s i)) i).hom.app U x)⟩ :
        Σ j, (X i j).obj.obj (op V)) =
          ⟨t i, (X i (t i)).obj.map g.op ((Pi.π (fun i => X i (t i)) i).hom.app U y)⟩ := by
      intro i
      have h₂ : (sigmaPresheafMap (X i)).app U
          ⟨s i, (Pi.π (fun i => X i (s i)) i).hom.app U x⟩ =
          (sigmaPresheafMap (X i)).app U ⟨t i, (Pi.π (fun i => X i (t i)) i).hom.app U y⟩ := by
        rw [← key, ← key, h]
      exact (hM _ _).1 (Presheaf.equalizerSieve_mem J (sigmaPresheafMap (X i)) _ _ h₂) g hg
    obtain rfl : s = t := funext fun i => congr_arg Sigma.fst (h₁ i)
    refine congr_arg (Sigma.mk s) (section_pi_ext _ _ fun i => ?_)
    have h₃ := eq_of_heq (Sigma.mk.inj (h₁ i)).2
    exact (ConcreteCategory.congr_hom
      ((Pi.π (fun i => X i (s i)) i).hom.naturality g.op) x).trans (h₃.trans
        (ConcreteCategory.congr_hom
          ((Pi.π (fun i => X i (s i)) i).hom.naturality g.op) y).symm)
  have hsurj : Presheaf.IsLocallySurjective J (sigmaPresheafMap P ≫ θ.hom) := by
    refine ⟨fun {U} z => (hM U _).2 fun V g hg => ?_⟩
    have h : ∀ i, ∃ w : (sigmaPresheaf (X i)).obj (op V), (sigmaPresheafMap (X i)).app _ w =
        (∐ X i).obj.map g.op ((Pi.π (fun i => ∐ X i) i).hom.app _ z) := fun i => by
      let z' : (∐ X i).obj.obj (op U) := (Pi.π (fun i => ∐ X i) i).hom.app _ z
      exact (hM U _).1 (Presheaf.imageSieve_mem J (sigmaPresheafMap (X i)) z') g hg
    choose w hw using h
    obtain ⟨x, hx⟩ := exists_section_pi (fun i => X i (w i).1) (op V) fun i => (w i).2
    refine ⟨⟨fun i => (w i).1, x⟩, section_pi_ext _ _ fun i => ?_⟩
    rw [key, hx]
    exact (hw i).trans
      (ConcreteCategory.congr_hom ((Pi.π (fun i => ∐ X i) i).hom.naturality g.op) z).symm
  have h₁ : Presheaf.IsLocallyInjective J θ.hom :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective J
      (sigmaPresheafMap P) θ.hom
  have h₂ : Presheaf.IsLocallySurjective J θ.hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective J (sigmaPresheafMap P) θ.hom
  exact (Sheaf.isLocallyBijective_iff_isIso θ).1 ⟨h₁, h₂⟩

end SmallestCover

section Refinement

/-- Every jointly epimorphic (small) family of arrows to `P` has a member with a section. The
representable presheaves have this property. -/
def HasSectionOfJointlyEpi {E : Type*} [Category.{v} E] (P : E) : Prop :=
  ∀ (ι : Type v) (Q : ι → E) (q : ∀ i, Q i ⟶ P),
    (∀ (Z : E) (f g : P ⟶ Z), (∀ i, q i ≫ f = q i ≫ g) → f = g) → ∃ i, ∃ s : P ⟶ Q i, s ≫ q i = 𝟙 P

theorem hasSectionOfJointlyEpi_yoneda {D : Type u} [SmallCategory D] (d : D) :
    HasSectionOfJointlyEpi (yoneda.obj d) := by
  intro ι Q q hq
  let R : Subfunctor (yoneda.obj d) := ⨆ i, Subfunctor.range (q i)
  have hR : ∀ i, Subfunctor.range (q i) ≤ R := fun i => le_iSup (fun i => Subfunctor.range (q i)) i
  have : Epi R.ι := ⟨fun f g h => hq _ f g fun i => by
    rw [← Subfunctor.lift_ι (q i) (hR i), Category.assoc, h, Category.assoc]⟩
  have htop : R = ⊤ := by rw [← Subfunctor.range_ι R, Subfunctor.range_eq_top]
  have hmem : 𝟙 d ∈ R.obj (op d) := by rw [htop]; trivial
  rw [Subfunctor.iSup_obj] at hmem
  obtain ⟨i, x, hx⟩ := Set.mem_iUnion.1 hmem
  refine ⟨i, yonedaEquiv.symm x, yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hx]
  rfl

theorem HasSectionOfJointlyEpi.map {E : Type*} [Category.{v} E] {E' : Type*} [Category.{v} E']
    (e : E ≌ E') {P : E} (hP : HasSectionOfJointlyEpi P) :
    HasSectionOfJointlyEpi (e.functor.obj P) := by
  intro ι Q q hq
  obtain ⟨i, s, hs⟩ := hP ι (fun i => e.inverse.obj (Q i))
    (fun i => e.inverse.map (q i) ≫ e.unitInv.app P) (fun Z f g h => by
      apply e.functor.map_injective
      refine hq _ _ _ fun i => ?_
      apply e.inverse.map_injective
      have h' := h i
      simp only [Category.assoc] at h'
      simp only [Functor.map_comp, Equivalence.inv_fun_map]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      simpa using h')
  refine ⟨i, e.functor.map s ≫ e.counit.app (Q i), ?_⟩
  have h := congr_arg e.functor.map hs
  simp only [Functor.map_comp, Equivalence.fun_inv_map, Category.assoc] at h
  simpa using h

end Refinement

section LowerIntervals

variable (C : Type u) [LinearOrder C] [DenselyOrdered C]

/-- The topology of the lower intervals on a dense linear order `C`: a sieve covers `a` when it
contains all `b < a`. The object `a` stands for the open interval of the `b < a`. -/
def lowerIntervalTopology : GrothendieckTopology C where
  sieves a := {S | ∀ (b : C) (h : b < a), S (homOfLE h.le : b ⟶ a)}
  top_mem' _ _ _ := trivial
  pullback_stable' a a' S f hS b h := hS b (h.trans_le (leOfHom f))
  transitive' a S hS R hR b h := by
    obtain ⟨c, hbc, hca⟩ := exists_between h
    exact hR (hS c hca) b hbc

variable {C}

/-- The smallest covering sieve of `a`: all the `b < a`. -/
def strictSieve (a : C) : Sieve a where
  arrows b _ := b < a
  downward_closed h g := (leOfHom g).trans_lt h

theorem mem_lowerIntervalTopology_iff (a : C) (S : Sieve a) :
    S ∈ lowerIntervalTopology C a ↔ strictSieve a ≤ S :=
  ⟨fun h _ _ hb => h _ hb, fun h _ hb => h (homOfLE hb.le) hb⟩

/-- The part of the sheaf `P` below `c`: the sections of `P` over the `b ≤ c`. -/
def below (P : Sheaf (lowerIntervalTopology C) (Type u)) (c : C) :
    Subfunctor P.obj where
  obj b := {_y | unop b ≤ c}
  map f _ hx := (leOfHom f.unop).trans hx

/-- The part of the sheaf `P` below `c` is a sheaf. -/
def belowSheaf (P : Sheaf (lowerIntervalTopology C) (Type u)) (c : C) :
    Sheaf (lowerIntervalTopology C) (Type u) where
  obj := (below P c).toFunctor
  property := by
    rw [isSheaf_iff_isSheaf_of_type,
      Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1 P.property)]
    exact fun U s hs => le_of_forall_lt_imp_le_of_dense fun b hb => hs b hb

/-- No sheaf for the topology of the lower intervals has the property of the representable
presheaves: a sheaf `P` is covered by its parts below `c`, for the `c` smaller than some `b` with
a section of `P` over `b`, and none of these parts is all of `P`. -/
theorem not_hasSectionOfJointlyEpi (P : Sheaf (lowerIntervalTopology C) (Type u)) :
    ¬ HasSectionOfJointlyEpi P := by
  intro hP
  obtain ⟨⟨c, b, hcb, ⟨x⟩⟩, s, -⟩ := hP {c : C // ∃ b, c < b ∧ Nonempty (P.obj.obj (op b))}
    (fun c => belowSheaf P c.val) (fun c => ⟨(below P c.val).ι⟩) (fun Z f g h => by
      ext U x
      refine (((isSheaf_iff_isSheaf_of_type _ _).1 Z.property).isSeparated _
        ((mem_lowerIntervalTopology_iff _ (strictSieve U.unop)).2 le_rfl)).ext ?_
      intro c k hc
      have h₁ := ConcreteCategory.congr_hom (congr_app (congr_arg (fun f => f.hom)
        (h ⟨c, U.unop, hc, ⟨x⟩⟩)) (op c)) ⟨P.obj.map k.op x, le_refl c⟩
      exact (ConcreteCategory.congr_hom (f.hom.naturality k.op) x).symm.trans
        (h₁.trans (ConcreteCategory.congr_hom (g.hom.naturality k.op) x)))
  exact absurd (s.hom.app _ x).property (not_le.2 hcb)

/-- The empty sheaf, for a dense linear order without smallest element. -/
def emptySheaf [NoMinOrder C] : Sheaf (lowerIntervalTopology C) (Type u) where
  obj := (Functor.const _).obj PEmpty
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro a S hS x _
    obtain ⟨b, hb⟩ := exists_lt a
    exact (x _ (hS b hb)).elim

/-- The sheaves on a nonempty dense linear order without smallest element, for the topology of the
lower intervals, are not equivalent to the presheaves on a small category. -/
theorem isEmpty_sheaf_lowerIntervalTopology_equiv [NoMinOrder C] [Nonempty C]
    (D : Type u) [SmallCategory D] :
    IsEmpty (Sheaf (lowerIntervalTopology C) (Type u) ≌ (Dᵒᵖ ⥤ Type u)) := by
  refine ⟨fun e => ?_⟩
  by_cases hD : Nonempty D
  · obtain ⟨d⟩ := hD
    exact not_hasSectionOfJointlyEpi _ ((hasSectionOfJointlyEpi_yoneda d).map e.symm)
  · let T : Sheaf (lowerIntervalTopology C) (Type u) := Sheaf.terminal _ Types.isTerminalPUnit
    let f : e.functor.obj T ⟶ e.functor.obj emptySheaf :=
      { app := fun d => (hD ⟨d.unop⟩).elim
        naturality := fun d => (hD ⟨d.unop⟩).elim }
    obtain ⟨a⟩ := ‹Nonempty C›
    exact PEmpty.elim ((e.functor.preimage f).hom.app (op a) PUnit.unit)

end LowerIntervals

/-- **p:presheaf**, answered no: the sheaves on the ordered set `ℚ`, for the topology in which the
`b < a` cover `a`, satisfy (A) and (B) and are not equivalent to presheaves on a small category. -/
theorem not_presheafToposConjecture : ¬ PresheafToposConjecture.{u} := by
  intro h
  have : DenselyOrdered (ULift.{u} ℚ) := ⟨fun a b hab => by
    obtain ⟨c, h₁, h₂⟩ := exists_between (ULift.down_lt.2 hab)
    exact ⟨⟨c⟩, h₁, h₂⟩⟩
  have : NoMinOrder (ULift.{u} ℚ) := ⟨fun a => ⟨⟨a.down - 1⟩, sub_one_lt a.down⟩⟩
  obtain ⟨D, _, ⟨e⟩⟩ := h (ULift.{u} ℚ) (lowerIntervalTopology _)
    (productsOfEpisAreEpi_of_smallestCover _ mem_lowerIntervalTopology_iff)
    (productsDistributeOverCoproducts_of_smallestCover _ mem_lowerIntervalTopology_iff)
  exact (isEmpty_sheaf_lowerIntervalTopology_equiv D).false e

end OpenProblems.Buffalo
