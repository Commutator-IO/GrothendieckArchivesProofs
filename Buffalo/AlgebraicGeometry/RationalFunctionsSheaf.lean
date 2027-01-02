/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sheaf of rational functions of an integral scheme

A rational function on an open set `U` of a scheme `X` is a section of the structure sheaf over an
open set `V` dense in `U`, two sections being identified if they agree on a smaller open set dense
in `U`. The rational functions form a presheaf of rings (`ratPresheaf`). If `X` is integral, it is a
sheaf, and it is the constant sheaf with value the function field of `X`
(`ratPresheaf_constant`).

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 6:22:14
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

namespace Buffalo.Topos.Rational

noncomputable section

/-! ## Rational functions -/

section Def

variable {X : Scheme.{u}}

/-- The open sets dense in `U`. -/
abbrev DenseIn (U : X.Opens) : Type u := {V : X.Opens // V ≤ U ∧ (U : Set X) ⊆ closure V}

/-- The trace on `U'` of an open set dense in `U`. -/
def DenseIn.trace {U U' : X.Opens} (h : U' ≤ U) (V : DenseIn U) : DenseIn U' :=
  ⟨V.val ⊓ U', inf_le_right, fun x hx => mem_closure_iff.2 fun N hN hxN => by
    obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ :=
      mem_closure_iff.1 (V.property.2 (h hx)) (N ∩ U') (hN.inter U'.isOpen) ⟨hxN, hx⟩
    exact ⟨y, hy1, hy3, hy2⟩⟩

lemma DenseIn.trace_le {U U' : X.Opens} (h : U' ≤ U) (V : DenseIn U) :
    (V.trace h).val ≤ V.val := inf_le_left

/-- The restriction of the sections of the structure sheaf. -/
abbrev sres {V W : X.Opens} (h : W ≤ V) : X.presheaf.obj (op V) ⟶ X.presheaf.obj (op W) :=
  X.presheaf.map (homOfLE h).op

@[reassoc]
lemma sres_sres {V W T : X.Opens} (h : W ≤ V) (h' : T ≤ W) :
    sres h ≫ sres h' = sres (h'.trans h) := (X.presheaf.map_comp _ _).symm

instance (U : X.Opens) : IsFiltered (DenseIn U)ᵒᵖ :=
  have : Nonempty (DenseIn U) := ⟨⟨U, le_rfl, subset_closure⟩⟩
  have : IsCodirectedOrder (DenseIn U) := ⟨fun V W => ⟨⟨(W.trace V.property.1).val,
    inf_le_right.trans V.property.1, V.property.2.trans
      (closure_minimal (W.trace V.property.1).property.2 isClosed_closure)⟩,
    (inf_le_right : W.val ⊓ V.val ≤ V.val), (inf_le_left : W.val ⊓ V.val ≤ W.val)⟩⟩
  inferInstance

/-- The sections of the structure sheaf over the open sets dense in `U`. -/
def denseDiagram (U : X.Opens) : (DenseIn U)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Subtype.val_monotone _ : Monotone fun V : DenseIn U => V.val).functor.op ⋙ X.presheaf

/-- The ring of the rational functions on `U`. -/
def ratRing (U : X.Opens) : CommRingCat.{u} := colimit (denseDiagram U)

/-- The rational function defined by a section over an open set dense in `U`. -/
def toRat {U : X.Opens} (V : DenseIn U) : X.presheaf.obj (op V.val) ⟶ ratRing U :=
  colimit.ι (denseDiagram U) (op V)

lemma map_toRat {U : X.Opens} {V W : DenseIn U} (h : W.val ≤ V.val) :
    sres h ≫ toRat W = toRat V :=
  colimit.w (denseDiagram U) (homOfLE (show W ≤ V from h)).op

lemma ratRing_ext {U : X.Opens} {A : CommRingCat.{u}} {f g : ratRing U ⟶ A}
    (h : ∀ V : DenseIn U, toRat V ≫ f = toRat V ≫ g) : f = g :=
  colimit.hom_ext fun V => h V.unop

/-- The restriction of the rational functions. -/
def ratRes {U U' : X.Opens} (h : U' ≤ U) : ratRing U ⟶ ratRing U' :=
  colimit.desc (denseDiagram U)
    { pt := ratRing U'
      ι :=
        { app := fun V => sres (V.unop.trace_le h) ≫ toRat (V.unop.trace h)
          naturality := fun V W i => by
            have h1 : (W.unop.trace h).val ≤ (V.unop.trace h).val :=
              inf_le_inf_right _ (leOfHom i.unop)
            have h3 : W.unop.val ≤ V.unop.val := leOfHom i.unop
            have h2 : sres h3 ≫ sres (W.unop.trace_le h) ≫ toRat (W.unop.trace h) =
                sres (V.unop.trace_le h) ≫ toRat (V.unop.trace h) := by
              rw [← map_toRat h1, sres_sres_assoc, sres_sres_assoc]
            exact h2.trans (Category.comp_id _).symm } }

@[reassoc]
lemma toRat_ratRes {U U' : X.Opens} (h : U' ≤ U) (V : DenseIn U) :
    toRat V ≫ ratRes h = sres (V.trace_le h) ≫ toRat (V.trace h) :=
  colimit.ι_desc _ _

variable (X) in
/-- The presheaf of the rational functions on a scheme. -/
def ratPresheaf : X.toTopCat.Presheaf CommRingCat.{u} where
  obj U := ratRing U.unop
  map i := ratRes (leOfHom i.unop)
  map_id U := ratRing_ext fun V => by
    exact (toRat_ratRes _ V).trans ((map_toRat _).trans (Category.comp_id _).symm)
  map_comp {U U' U''} i j := ratRing_ext fun V => by
    have hi := leOfHom i.unop
    have hj := leOfHom j.unop
    have h1 : (V.trace (hj.trans hi)).val ≤ ((V.trace hi).trace hj).val :=
      le_inf (le_inf inf_le_left (inf_le_right.trans hj)) inf_le_right
    change toRat V ≫ ratRes (hj.trans hi) = toRat V ≫ ratRes hi ≫ ratRes hj
    rw [toRat_ratRes, toRat_ratRes_assoc, toRat_ratRes, ← map_toRat h1, sres_sres_assoc,
      sres_sres_assoc]

end Def

/-! ## Presheaves on an irreducible space -/

/-- On an irreducible space, a presheaf of sets whose restrictions between nonempty open sets are
bijective and which has one section over the empty set is a sheaf. -/
lemma isSheaf_of_bijective {Z : TopCat.{u}} [IrreducibleSpace Z] (P : Z.Presheaf (Type u))
    (h0 : ∀ U : Opens Z, (U : Set Z) = ∅ → Subsingleton (P.obj (op U)) ∧ Nonempty (P.obj (op U)))
    (h1 : ∀ {U V : Opens Z} (h : V ≤ U), (V : Set Z).Nonempty →
      Function.Bijective (P.map (homOfLE h).op)) : P.IsSheaf := by
  refine (isSheaf_iff_isSheaf_of_type _ _).2 fun U S hS x hx => ?_
  rcases (U : Set Z).eq_empty_or_nonempty with hU | ⟨p, hp⟩
  · obtain ⟨_, ⟨t⟩⟩ := h0 U hU
    refine ⟨t, fun W i hi => ?_, fun _ _ => Subsingleton.elim _ _⟩
    have := (h0 W (Set.eq_empty_of_subset (leOfHom i) hU)).1
    exact Subsingleton.elim _ _
  · obtain ⟨W, i, hi, hpW⟩ := hS p hp
    obtain ⟨t, ht⟩ := (h1 (leOfHom i) ⟨p, hpW⟩).2 (x i hi)
    refine ⟨t, fun W' j hj => ?_, fun t' ht' =>
      (h1 (leOfHom i) ⟨p, hpW⟩).1 ((ht' i hi).trans ht.symm)⟩
    rcases (W' : Set Z).eq_empty_or_nonempty with hW | hW
    · have := (h0 W' hW).1
      exact Subsingleton.elim _ _
    · have h2 : ((W ⊓ W' : Opens Z) : Set Z).Nonempty :=
        nonempty_preirreducible_inter W.isOpen W'.isOpen ⟨p, hpW⟩ hW
      refine (h1 (inf_le_right : W ⊓ W' ≤ W') h2).1 ?_
      have h3 := hx (homOfLE inf_le_left : W ⊓ W' ⟶ W) (homOfLE inf_le_right : W ⊓ W' ⟶ W') hi hj
        (Subsingleton.elim _ _)
      refine Eq.trans ?_ h3
      rw [← ht]
      change (P.map _ ≫ P.map _) t = (P.map _ ≫ P.map _) t
      rw [← P.map_comp, ← P.map_comp]
      rfl

/-! ## Integral schemes -/

section Integral

variable {X : Scheme.{u}} [IsIntegral X]

lemma generic_mem {U : X.Opens} (hU : (U : Set X).Nonempty) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by rwa [Set.univ_inter])

omit [AlgebraicGeometry.IsIntegral X] in
lemma DenseIn.nonempty {U : X.Opens} (hU : (U : Set X).Nonempty) (V : DenseIn U) :
    (V.val : Set X).Nonempty := by
  obtain ⟨x, hx⟩ := hU
  exact closure_nonempty_iff.1 ⟨x, V.property.2 hx⟩

/-- The value at the generic point of a rational function on a nonempty open set. -/
def ratGerm {U : X.Opens} (hU : (U : Set X).Nonempty) : ratRing U ⟶ X.functionField :=
  colimit.desc (denseDiagram U)
    { pt := X.functionField
      ι :=
        { app := fun V => X.presheaf.germ V.unop.val _ (generic_mem (V.unop.nonempty hU))
          naturality := fun V W i => by
            exact (X.presheaf.germ_res _ _ _).trans (Category.comp_id _).symm } }

lemma toRat_ratGerm {U : X.Opens} (hU : (U : Set X).Nonempty) (V : DenseIn U) :
    toRat V ≫ ratGerm hU = X.presheaf.germ V.val _ (generic_mem (V.nonempty hU)) :=
  colimit.ι_desc _ _

lemma ratRes_ratGerm {U U' : X.Opens} (h : U' ≤ U) (hU' : (U' : Set X).Nonempty) :
    ratRes h ≫ ratGerm hU' = ratGerm (hU'.mono h) := ratRing_ext fun V => by
  rw [toRat_ratRes_assoc, toRat_ratGerm, toRat_ratGerm]
  exact X.presheaf.germ_res (homOfLE (V.trace_le h)) _ _

lemma ratGerm_bijective {U : X.Opens} (hU : (U : Set X).Nonempty) :
    Function.Bijective (ratGerm hU) := by
  have hrep : ∀ a : ratRing U, ∃ (V : DenseIn U) (s : X.presheaf.obj (op V.val)), toRat V s = a :=
    fun a => by
      obtain ⟨V, s, hs⟩ := Concrete.colimit_exists_rep (denseDiagram U) a
      exact ⟨V.unop, s, hs⟩
  constructor
  · intro a b hab
    obtain ⟨V, s, rfl⟩ := hrep a
    obtain ⟨W, t, rfl⟩ := hrep b
    let T : DenseIn U := ((IsFiltered.max (op V) (op W)).unop : DenseIn U)
    have hV : T.val ≤ V.val := leOfHom (IsFiltered.leftToMax (op V) (op W)).unop
    have hW : T.val ≤ W.val := leOfHom (IsFiltered.rightToMax (op V) (op W)).unop
    have h1 : ∀ {V : DenseIn U} (h : T.val ≤ V.val) (s : X.presheaf.obj (op V.val)),
        toRat T (sres h s) = toRat V s := fun h s =>
      ConcreteCategory.congr_hom (map_toRat h) s
    have h2 : ∀ s : X.presheaf.obj (op T.val), ratGerm hU (toRat T s) =
        X.presheaf.germ T.val _ (generic_mem (T.nonempty hU)) s := fun s =>
      ConcreteCategory.congr_hom (toRat_ratGerm hU T) s
    rw [← h1 hV, ← h1 hW, h2, h2] at hab
    rw [← h1 hV, ← h1 hW, germ_injective_of_isIntegral X _ _ hab]
  · intro s
    obtain ⟨V, hV, t, ht⟩ := X.presheaf.exists_germ_eq s
    let W : DenseIn U := ⟨V ⊓ U, inf_le_right, fun x _ => by
      have h1 : (V ⊓ U : X.Opens) ∈ {W : X.Opens | (W : Set X).Nonempty} :=
        ⟨_, hV, generic_mem hU⟩
      exact ((V ⊓ U).isOpen.dense h1) x⟩
    refine ⟨toRat W (sres inf_le_left t), ?_⟩
    refine (ConcreteCategory.congr_hom (toRat_ratGerm hU W) _).trans (Eq.trans ?_ ht)
    exact X.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ t

lemma ratRes_bijective {U U' : X.Opens} (h : U' ≤ U) (hU' : (U' : Set X).Nonempty) :
    Function.Bijective (ratRes h) := by
  have h1 := ratGerm_bijective (hU'.mono h)
  rw [← ratRes_ratGerm h hU'] at h1
  exact (Function.Bijective.of_comp_iff' (ratGerm_bijective hU') _).1 h1

omit [AlgebraicGeometry.IsIntegral X] in
lemma ratRing_empty {U : X.Opens} (hU : (U : Set X) = ∅) : Subsingleton (ratRing U) := by
  obtain rfl : U = ⊥ := Opens.ext hU
  let V : DenseIn (⊥ : X.Opens) := ⟨⊥, le_rfl, subset_closure⟩
  have h1 : (0 : X.presheaf.obj (op V.val)) = 1 :=
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton Γ(X, ⊥))) _ _
  have h2 := congrArg (toRat V) h1
  rw [map_zero, map_one] at h2
  exact subsingleton_of_zero_eq_one h2

variable (X) in
lemma ratPresheaf_isSheaf : (ratPresheaf X).IsSheaf := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).2 ?_
  have : IrreducibleSpace X.toTopCat := inferInstanceAs (IrreducibleSpace X)
  exact isSheaf_of_bijective _ (fun U hU => ⟨ratRing_empty hU, ⟨(0 : ratRing U)⟩⟩)
    fun h hV => ratRes_bijective h hV

variable (X) in
/-- The rational functions on open sets defined by the elements of the function field. -/
def constToRat : (Functor.const _).obj X.functionField ⟶ ratPresheaf X :=
  have hX : ((⊤ : X.Opens) : Set X).Nonempty := ⟨genericPoint X, trivial⟩
  have : IsIso (ratGerm hX) := (ConcreteCategory.isIso_iff_bijective _).2 (ratGerm_bijective hX)
  { app := fun U => inv (ratGerm hX) ≫ ratRes le_top
    naturality := fun U V i => by
      refine (Category.id_comp _).trans ((congrArg (inv (ratGerm hX) ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm)
      exact (ratPresheaf X).map_comp (homOfLE le_top).op i }

lemma constToRat_bijective {U : X.Opens} (hU : (U : Set X).Nonempty) :
    Function.Bijective ((constToRat X).app (op U)) := by
  have hX : ((⊤ : X.Opens) : Set X).Nonempty := ⟨genericPoint X, trivial⟩
  have h1 : IsIso (ratGerm hX) := (ConcreteCategory.isIso_iff_bijective _).2 (ratGerm_bijective hX)
  have h2 : IsIso (ratRes (le_top : U ≤ ⊤)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (ratRes_bijective _ hU)
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (inferInstanceAs (IsIso (inv (ratGerm hX) ≫ ratRes le_top)))

variable (X) in
/-- URU5jgTvjhU-22934 (6:22:14) [prop], first clause: on an integral scheme `X`, the presheaf of
the rational functions (the sections of the structure sheaf over dense open subsets, two of them
being identified if they agree on a smaller dense open subset) is a sheaf, and it is the constant
sheaf of fields with value the function field of `X`. -/
@[buffalo "URU5jgTvjhU-22934"]
theorem ratPresheaf_constant : ∃ h : (ratPresheaf X).IsSheaf,
    Nonempty ((constantSheaf (Opens.grothendieckTopology X) CommRingCat.{u}).obj X.functionField ≅
      ⟨ratPresheaf X, h⟩) := by
  refine ⟨ratPresheaf_isSheaf X, ?_⟩
  let J := Opens.grothendieckTopology X
  have h1 : J.W (constToRat X) := by
    rw [J.W_iff_isLocallyBijective]
    refine ⟨⟨fun {U} x y h p hp => ⟨U.unop, 𝟙 _, ?_, hp⟩⟩, ⟨fun {U} s p hp => ⟨U, 𝟙 _, ?_, hp⟩⟩⟩
    · exact congrArg _ ((constToRat_bijective ⟨p, hp⟩).1 h)
    · obtain ⟨t, ht⟩ := (constToRat_bijective ⟨p, hp⟩).2 s
      refine ⟨t, ht.trans ?_⟩
      exact (ConcreteCategory.congr_hom ((ratPresheaf X).map_id _) s).symm
  have h2 : IsIso ((presheafToSheaf J CommRingCat.{u}).map (constToRat X)) := (J.W_iff _).1 h1
  exact ⟨asIso ((presheafToSheaf J CommRingCat.{u}).map (constToRat X)) ≪≫
    (asIso ((sheafificationAdjunction J CommRingCat.{u}).counit.app
      ⟨ratPresheaf X, ratPresheaf_isSheaf X⟩))⟩

end Integral

end

end Buffalo.Topos.Rational
