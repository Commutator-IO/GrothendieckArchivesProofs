/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BundleBaseChangeDegreeOne
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.TwistPullbackIso
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.ClassifiesDescent.Uniqueness
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.UniversalOver
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.DegreeOne
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: morphisms to projective bundles

For a quasi-coherent module `E` on `Y`, the `Y`-morphisms `X ⟶ ℙ(E)` correspond to the invertible
quotients of the inverse image of `E` on `X`, by the pull-back of the fundamental quotient. The
property of being relatively very ample is stable under base change.

The AxiomMath/Stacks library has the bijection for the sections of `ℙ(E) ⟶ Y` and the base change
of the bundle. The passage from the sections to the morphisms, in the first sections of this file,
is adapted from the files `ProjectiveBundle/TautologicalDatumBaseChange`,
`ProjectiveBundle/TautologicalDatumBaseChangeSpec`,
`ProjectiveBundle/TautologicalDatumUniversalOver` and `Chow/GenuineChern/BundleBaseChangeTwist` of
that library (Apache 2.0), whose imports are too large for this project.

## Main results

* `Buffalo.AG.Part07.prop_25734`: the morphisms to `ℙ(E)`.
* `Buffalo.AG.Part07.prop_26447`: very ample under base change.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:08:54 and 7:20:47)
* Stacks Project, tags 01O4, 0B3V and 0B3F
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.SymGraded

universe u

namespace Buffalo.AG.Part07.BundleQuotient

section Chart

open Stacks.ProjectiveBundle Stacks.AlgebraicGeometry.RelativeProj Opposite

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (hqc : IsQuasicoherentPieces E) (E' : X'.Modules) [E'.IsQuasicoherent]
  (hqc' : IsQuasicoherentPieces E') (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- **The base-change morphism is chart-wise `Proj` of a graded ring map that is the pullback in
degree one.** Every point of `X'` has an affine neighbourhood `U'` mapping into an affine open `U`
of `X`, over which the base-change morphism is `Proj φ` on charts, for a graded ring map
`φ : Γ(U, Sym E) ⟶ Γ(U', Sym E')` that carries a degree-one section `x` of `E` to the restriction
of its pullback, read in `E'` through `hE`. -/
theorem exists_chart_baseChangeHom (x' : X') :
    ∃ (U' : X'.Opens) (hU' : IsAffineOpen U') (_ : x' ∈ U') (U : X.Opens)
      (hU : IsAffineOpen U) (hUU' : U' ≤ g ⁻¹ᵁ U)
      (φ : (schemeSheafGradedAlgebra E hqc).grading U →+*ᵍ
        (schemeSheafGradedAlgebra E' hqc').grading U')
      (hφ : HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra E' hqc').grading U') ≤
        (HomogeneousIdeal.irrelevant ((schemeSheafGradedAlgebra E hqc).grading U)).map φ),
      (relativeProj (schemeSheafGradedAlgebra E' hqc')).chart U' hU' ≫
          baseChangeHom g E hqc E' hqc' hE =
        AlgebraicGeometry.Proj.map φ hφ ≫
          (relativeProj (schemeSheafGradedAlgebra E hqc)).chart U hU ∧
      ∀ x : Γ(E, U), φ (DirectSum.of ((schemeSheafGradedAlgebra E hqc).sectionPieces U) 1
          ((Scheme.Modules.symmetricAlgebraGen X E).val.app (op U) x)) =
        DirectSum.of ((schemeSheafGradedAlgebra E' hqc').sectionPieces U') 1
          ((Scheme.Modules.symmetricAlgebraGen X' E').val.app (op U')
            (E'.val.map (homOfLE hUU').op
              (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ hE.inv).val.app
                (op U) x))) := by
  obtain ⟨W, W', h, hx⟩ := exists_affineZariskiSite_le_preimage g x'
  exact ⟨W'.toOpens, W'.property, hx, W.toOpens, W.property, h,
      baseChangeGradedHom g E hqc E' hqc' hE W W' h,
    irrelevant_le_baseChangeGradedHom g E hqc E' hqc' hE W W' h,
    chart_baseChangeHom g E hqc E' hqc' hE W W' h,
    baseChangeGradedHom_of_one g E E' hE hqc hqc' W W' h⟩

end Chart

section Pasting

/-- The two contractions of a triple inverse image along morphisms given with their composites are
equal. -/
theorem pullbackComp_congr_assoc' {A B C D : Scheme.{u}} (f : A ⟶ B) (h : B ⟶ C) (k : C ⟶ D)
    (c : A ⟶ C) (hc : f ≫ h = c) (d : B ⟶ D) (hd : h ≫ k = d) (e : A ⟶ D)
    (he : c ≫ k = e) (M : D.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp h k).hom.app M ≫
          (Scheme.Modules.pullbackCongr hd).hom.app M) ≫
        (Scheme.Modules.pullbackComp f d).hom.app M ≫
        (Scheme.Modules.pullbackCongr
          (show f ≫ d = e by rw [← hd, ← Category.assoc, hc, he])).hom.app M =
      ((Scheme.Modules.pullbackComp f h).hom.app ((Scheme.Modules.pullback k).obj M) ≫
          (Scheme.Modules.pullbackCongr hc).hom.app ((Scheme.Modules.pullback k).obj M)) ≫
        ((Scheme.Modules.pullbackComp c k).hom.app M ≫
          (Scheme.Modules.pullbackCongr he).hom.app M) :=
  Stacks.Modules.pullbackComp_congr_assoc f h k c hc d hd e he M

variable {P' P S S' Z Z' : Scheme.{u}}

/-- The pasting coherence of the pullback pseudofunctor at two commuting squares: the outer square
`b ≫ π = p ≫ g` is pasted from `b ≫ s = s' ≫ r` and `r ≫ t = q ≫ g`, and the two resulting
identifications of `b^*π^*M` with `s'^*q^*g^*M` agree. -/
theorem squarePaste_coherence (b : P' ⟶ P) (s : P ⟶ S) (t : S ⟶ Z) (s' : P' ⟶ S')
    (r : S' ⟶ S) (q : S' ⟶ Z') (g : Z' ⟶ Z) (hb : b ≫ s = s' ≫ r) (hr : r ≫ t = q ≫ g)
    (π : P ⟶ Z) (hs : s ≫ t = π) (p : P' ⟶ Z') (hq : s' ≫ q = p)
    (hbp : b ≫ π = p ≫ g) (M : Z.Modules) :
    (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackComp s t).hom.app M) ≫
        (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackCongr hs).hom.app M) ≫
        (Scheme.Modules.pullbackComp b π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hbp).hom.app M =
      (Scheme.Modules.pullbackComp b s).hom.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullbackCongr hb).hom.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullbackComp s' r).inv.app ((Scheme.Modules.pullback t).obj M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp r t).hom.app M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr hr).hom.app M) ≫
        (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp q g).inv.app M) ≫
        (Scheme.Modules.pullbackComp s' q).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackCongr hq).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp p g).hom.app M := by
  have he : (s' ≫ r) ≫ t = p ≫ g := by
    rw [Category.assoc, hr, ← Category.assoc, hq]
  have h1 := pullbackComp_congr_assoc' b s t (s' ≫ r) hb π hs (p ≫ g) he M
  have h2 := pullbackComp_congr_assoc' s' r t (s' ≫ r) rfl (q ≫ g) hr (p ≫ g) he M
  have h3 := pullbackComp_congr_assoc' s' q g p hq (q ≫ g) rfl (p ≫ g) rfl M
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, Category.comp_id, Functor.map_comp, Category.assoc] at h1 h2 h3 ⊢
  rw [h1]
  refine whisker_eq _ (whisker_eq _ ?_)
  rw [← h3]
  have hcancel : (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp q g).inv.app M) ≫
      (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackComp q g).hom.app M) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, (Scheme.Modules.pullback s').map_id]
  rw [reassoc_of% hcancel, h2, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end Pasting

section Twist

open Stacks.RelativeProj

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (E' : X'.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The base-change morphism of `Stacks.RelativeProj.projectiveBundle` corresponds to that of the
other presentation of the projective bundle, through the comparison of the presentations. -/
theorem projectiveBundleBaseChange_comp_bundlePresentationIso_inv :
    projectiveBundleBaseChange g E E' hE ≫ (bundlePresentationIso E).inv =
      (bundlePresentationIso E').inv ≫
        Stacks.ProjectiveBundle.baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E)
          E' (isQuasicoherentPieces_of_isQuasicoherent E') hE := by
  change projectiveBundleBaseChange g E E' hE ≫
      (Stacks.ProjectiveBundle.presentationIso E
        (isQuasicoherentPieces_of_isQuasicoherent E)).inv =
    (Stacks.ProjectiveBundle.presentationIso E'
        (isQuasicoherentPieces_of_isQuasicoherent E')).inv ≫
      Stacks.ProjectiveBundle.baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E)
        E' (isQuasicoherentPieces_of_isQuasicoherent E') hE
  rw [Stacks.ProjectiveBundle.baseChangeHom, Iso.inv_hom_id_assoc]

/-- The comparison `h^*𝒪(1) ≅ 𝒪(1)` for the base-change morphism `h` of the projective bundles, in
the presentation by a sheaf of graded algebras. -/
def symTwistBaseChangeIso :
    (Scheme.Modules.pullback
          (Stacks.ProjectiveBundle.baseChangeHom g E
            (isQuasicoherentPieces_of_isQuasicoherent E) E'
            (isQuasicoherentPieces_of_isQuasicoherent E') hE)).obj
        (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
          (isQuasicoherentPieces_of_isQuasicoherent E)) ≅
      Stacks.ProjectiveBundleSplitting.tautologicalTwist E'
        (isQuasicoherentPieces_of_isQuasicoherent E') :=
  Stacks.Chow.GenuineChern.twistPullbackIso g (isQuasicoherentPieces_of_isQuasicoherent E)
    (isQuasicoherentPieces_of_isQuasicoherent E') hE.inv _
    (Stacks.ProjectiveBundle.baseChangeHom_toBase g E
      (isQuasicoherentPieces_of_isQuasicoherent E) E'
      (isQuasicoherentPieces_of_isQuasicoherent E') hE)
    (exists_chart_baseChangeHom g E
      (isQuasicoherentPieces_of_isQuasicoherent E) E'
      (isQuasicoherentPieces_of_isQuasicoherent E') hE)

/-- The comparison of the tautological twists carries the pulled-back tautological quotient of `E`
to the tautological quotient of `E'` read through `hE`. -/
theorem symTwistBaseChangeIso_spec :
    Stacks.Chow.GenuineChern.twistQuotientPullback g
          (isQuasicoherentPieces_of_isQuasicoherent E)
          (isQuasicoherentPieces_of_isQuasicoherent E') _
          (Stacks.ProjectiveBundle.baseChangeHom_toBase g E
            (isQuasicoherentPieces_of_isQuasicoherent E) E'
            (isQuasicoherentPieces_of_isQuasicoherent E') hE) ≫
        (symTwistBaseChangeIso g E E' hE).hom =
      Stacks.Chow.GenuineChern.twistQuotientTarget g
        (isQuasicoherentPieces_of_isQuasicoherent E') hE.inv :=
  Stacks.Chow.GenuineChern.twistQuotientPullback_comp_twistPullbackIso g _ _ hE.inv _ _ _

/-- The comparison `b^*𝒪_{𝐏(E)}(1) ≅ 𝒪_{𝐏(E')}(1)` for the base-change morphism `b` of the
projective bundles. -/
def tautologicalDatumTwistBaseChangeIso :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).obj
        (tautologicalDatumTwist E) ≅ tautologicalDatumTwist E' :=
  (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
        (bundlePresentationIso E).inv).app
      (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
        (isQuasicoherentPieces_of_isQuasicoherent E)) ≪≫
    (Scheme.Modules.pullbackCongr
        (projectiveBundleBaseChange_comp_bundlePresentationIso_inv g E E' hE)).app
      (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
        (isQuasicoherentPieces_of_isQuasicoherent E)) ≪≫
    ((Scheme.Modules.pullbackComp (bundlePresentationIso E').inv
        (Stacks.ProjectiveBundle.baseChangeHom g E
          (isQuasicoherentPieces_of_isQuasicoherent E) E'
          (isQuasicoherentPieces_of_isQuasicoherent E') hE)).app
      (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
        (isQuasicoherentPieces_of_isQuasicoherent E))).symm ≪≫
    (Scheme.Modules.pullback (bundlePresentationIso E').inv).mapIso
      (symTwistBaseChangeIso g E E' hE)

end Twist

section PastingFlip

variable {P P' R R' B B' : Scheme.{u}}

/-- The forward map of `pullbackCongr h.symm` is the inverse of `pullbackCongr h`. -/
theorem pullbackCongr_symm_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h.symm).hom = (Scheme.Modules.pullbackCongr h).inv := by
  subst h; rfl

/-- The inverse of `pullbackCongr h.symm` is the forward map of `pullbackCongr h`. -/
theorem pullbackCongr_symm_inv {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    (Scheme.Modules.pullbackCongr h.symm).inv = (Scheme.Modules.pullbackCongr h).hom := by
  subst h; rfl

/-- Naturality of the three-factor square comparison. -/
theorem squareComp_naturality (b : P' ⟶ P) (k : P ⟶ R) (k' : P' ⟶ R') (hh : R' ⟶ R)
    (hbk : b ≫ k = k' ≫ hh) {M N : R.Modules} (f : M ⟶ N) :
    (Scheme.Modules.pullback b).map ((Scheme.Modules.pullback k).map f) ≫
        (Scheme.Modules.pullbackComp b k).hom.app N ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app N ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app N =
      (Scheme.Modules.pullbackComp b k).hom.app M ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app M ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app M ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullback hh).map f) := by
  simpa using ((Scheme.Modules.pullbackComp b k).hom ≫ (Scheme.Modules.pullbackCongr hbk).hom ≫
    (Scheme.Modules.pullbackComp k' hh).inv).naturality f

/-- Naturality of the two-factor factorisation comparison, inverse side. -/
theorem congrComp_inv_naturality (k' : P' ⟶ R') (q : R' ⟶ B') (p : P' ⟶ B')
    (hq : k' ≫ q = p) {M N : B'.Modules} (f : M ⟶ N) :
    (Scheme.Modules.pullbackCongr hq).inv.app M ≫
        (Scheme.Modules.pullbackComp k' q).inv.app M ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullback q).map f) =
      (Scheme.Modules.pullback p).map f ≫
        (Scheme.Modules.pullbackCongr hq).inv.app N ≫
        (Scheme.Modules.pullbackComp k' q).inv.app N := by
  simp

/-- Associativity of a four-fold composite against a fifth factor, in a bare category. -/
theorem comp_assoc_right {C : Type*} [Category C] {A B₁ B₂ B₃ B₄ B₅ : C}
    (a : A ⟶ B₁) (b : B₁ ⟶ B₂) (c : B₂ ⟶ B₃) (d : B₃ ⟶ B₄) (u : B₄ ⟶ B₅) :
    (a ≫ b ≫ c ≫ d) ≫ u = a ≫ b ≫ c ≫ d ≫ u := by
  simp

/-- A bare-category rearrangement of a pasting identity. -/
theorem flip_paste {C : Type*} [Category C] {A B₁ B₂ B₃ B₄ : C}
    (φ : B₁ ≅ A) (c : A ≅ B₂) (n : B₁ ≅ B₃) (w : B₄ ≅ B₃) (d : B₄ ≅ B₂)
    (H : φ.hom ≫ c.hom = n.hom ≫ w.inv ≫ d.hom) :
    c.hom ≫ d.inv ≫ w.hom = φ.inv ≫ n.hom := by
  rw [← cancel_epi φ.hom, reassoc_of% H]
  simp

/-- The pasting coherence, rearranged so that the right-hand side crosses no comparison
backwards. -/
theorem squarePaste_flip (b : P' ⟶ P) (k : P ⟶ R) (Q : R ⟶ B) (k' : P' ⟶ R')
    (hh : R' ⟶ R) (q : R' ⟶ B') (g : B' ⟶ B) (hbk : b ≫ k = k' ≫ hh)
    (hhQ : hh ≫ Q = q ≫ g) (π : P ⟶ B) (hk : k ≫ Q = π) (π' : P' ⟶ B')
    (hk' : k' ≫ q = π') (hb : b ≫ π = π' ≫ g) (M : B.Modules) :
    (Scheme.Modules.pullbackComp b π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hb).hom.app M ≫
        (Scheme.Modules.pullbackComp π' g).inv.app M ≫
        (Scheme.Modules.pullbackCongr hk').inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp k' q).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullbackComp q g).hom.app M) ≫
        (Scheme.Modules.pullback k').map
          ((Scheme.Modules.pullbackCongr hhQ.symm).hom.app M) ≫
        (Scheme.Modules.pullback k').map ((Scheme.Modules.pullbackComp hh Q).inv.app M) =
      (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackCongr hk).inv.app M) ≫
        (Scheme.Modules.pullback b).map ((Scheme.Modules.pullbackComp k Q).inv.app M) ≫
        (Scheme.Modules.pullbackComp b k).hom.app ((Scheme.Modules.pullback Q).obj M) ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app ((Scheme.Modules.pullback Q).obj M) ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app ((Scheme.Modules.pullback Q).obj M) := by
  have hcs : (Scheme.Modules.pullbackCongr hhQ.symm).inv =
      (Scheme.Modules.pullbackCongr hhQ).hom := pullbackCongr_symm_inv hhQ
  have key := flip_paste
    ((Scheme.Modules.pullback b).mapIso
      ((Scheme.Modules.pullbackComp k Q).app M ≪≫ (Scheme.Modules.pullbackCongr hk).app M))
    ((Scheme.Modules.pullbackComp b π).app M ≪≫ (Scheme.Modules.pullbackCongr hb).app M)
    ((Scheme.Modules.pullbackComp b k).app ((Scheme.Modules.pullback Q).obj M) ≪≫
      (Scheme.Modules.pullbackCongr hbk).app ((Scheme.Modules.pullback Q).obj M) ≪≫
      ((Scheme.Modules.pullbackComp k' hh).app ((Scheme.Modules.pullback Q).obj M)).symm)
    ((Scheme.Modules.pullback k').mapIso
      ((Scheme.Modules.pullbackComp q g).app M ≪≫
        (Scheme.Modules.pullbackCongr hhQ.symm).app M ≪≫
        ((Scheme.Modules.pullbackComp hh Q).app M).symm))
    ((Scheme.Modules.pullbackComp k' q).app ((Scheme.Modules.pullback g).obj M) ≪≫
      (Scheme.Modules.pullbackCongr hk').app ((Scheme.Modules.pullback g).obj M) ≪≫
      (Scheme.Modules.pullbackComp π' g).app M)
    (by
      simpa [hcs] using
        squarePaste_coherence b k Q k' hh q g hbk hhQ π hk π' hk' hb M)
  simpa using key

/-- `b` compares two relative `Proj`s, `k` and `k'` compare the two presentations of each, `hh` is
the base-change morphism on the second presentation, `t` and `t'` are the two tautological
quotients and `sym` the comparison of their targets, pinned by `hsym`. The conclusion is that
the transported tautological quotient of `M` is the tautological quotient of `M'`. -/
theorem tautologicalBaseChange_general
    (b : P' ⟶ P) (k : P ⟶ R) (k' : P' ⟶ R') (hh : R' ⟶ R)
    (Q : R ⟶ B) (q : R' ⟶ B') (g : B' ⟶ B) (π : P ⟶ B) (π' : P' ⟶ B')
    (hk : k ≫ Q = π) (hk' : k' ≫ q = π') (hbk : b ≫ k = k' ≫ hh)
    (hhQ : hh ≫ Q = q ≫ g) (hb : b ≫ π = π' ≫ g)
    {M : B.Modules} {M' : B'.Modules} (e : (Scheme.Modules.pullback g).obj M ⟶ M')
    {T : R.Modules} {T' : R'.Modules}
    (t : (Scheme.Modules.pullback Q).obj M ⟶ T)
    (t' : (Scheme.Modules.pullback q).obj M' ⟶ T')
    (sym : (Scheme.Modules.pullback hh).obj T ≅ T')
    (hsym :
      (((Scheme.Modules.pullbackComp q g).hom.app M ≫
            (Scheme.Modules.pullbackCongr hhQ.symm).hom.app M ≫
            (Scheme.Modules.pullbackComp hh Q).inv.app M) ≫
          (Scheme.Modules.pullback hh).map t) ≫ sym.hom =
      (Scheme.Modules.pullback q).map e ≫ t') :
    (Scheme.Modules.pullback b).map
          ((Scheme.Modules.pullbackCongr hk).inv.app M ≫
            (Scheme.Modules.pullbackComp k Q).inv.app M ≫
            (Scheme.Modules.pullback k).map t) ≫
        (Scheme.Modules.pullbackComp b k).hom.app T ≫
        (Scheme.Modules.pullbackCongr hbk).hom.app T ≫
        (Scheme.Modules.pullbackComp k' hh).inv.app T ≫
        (Scheme.Modules.pullback k').map sym.hom =
      (Scheme.Modules.pullbackComp b π).hom.app M ≫
        (Scheme.Modules.pullbackCongr hb).hom.app M ≫
        (Scheme.Modules.pullbackComp π' g).inv.app M ≫
        (Scheme.Modules.pullback π').map e ≫
        (Scheme.Modules.pullbackCongr hk').inv.app M' ≫
        (Scheme.Modules.pullbackComp k' q).inv.app M' ≫
        (Scheme.Modules.pullback k').map t' := by
  simp only [Category.assoc] at hsym
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    reassoc_of% (squareComp_naturality b k k' hh hbk t),
    ← reassoc_of% (squarePaste_flip b k Q k' hh q g hbk hhQ π hk π' hk' hb M),
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hsym,
    Functor.map_comp, reassoc_of% (congrComp_inv_naturality k' q π' hk' e)]

end PastingFlip

section Spec

open Stacks.RelativeProj

variable {X X' : Scheme.{u}} (g : X' ⟶ X) (E : X.Modules) [E.IsQuasicoherent]
  (E' : X'.Modules) [E'.IsQuasicoherent] (hE : E' ≅ (Scheme.Modules.pullback g).obj E)

/-- The tautological surjection of `𝐏(F)`, as the composite it is defined to be. -/
theorem tautologicalDatumUniv_eq {Z : Scheme.{u}} (F : Z.Modules) [F.IsQuasicoherent] :
    tautologicalDatumUniv F =
      (Scheme.Modules.pullbackCongr (bundlePresentationIso_inv_comp_toBase F)).inv.app F ≫
        (Scheme.Modules.pullbackComp (bundlePresentationIso F).inv
          (symGradedBundle F).toBase).inv.app F ≫
        (Scheme.Modules.pullback (bundlePresentationIso F).inv).map
          (Stacks.ProjectiveBundleSplitting.tautologicalMap F
            (isQuasicoherentPieces_of_isQuasicoherent F)) :=
  rfl

/-- The comparison of the tautological twists, as the composite it is defined to be. -/
theorem tautologicalDatumTwistBaseChangeIso_hom :
    (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
            (bundlePresentationIso E).inv).hom.app
          (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
            (isQuasicoherentPieces_of_isQuasicoherent E)) ≫
        (Scheme.Modules.pullbackCongr
            (projectiveBundleBaseChange_comp_bundlePresentationIso_inv g E E' hE)).hom.app
          (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
            (isQuasicoherentPieces_of_isQuasicoherent E)) ≫
        (Scheme.Modules.pullbackComp (bundlePresentationIso E').inv
            (Stacks.ProjectiveBundle.baseChangeHom g E
              (isQuasicoherentPieces_of_isQuasicoherent E) E'
              (isQuasicoherentPieces_of_isQuasicoherent E') hE)).inv.app
          (Stacks.ProjectiveBundleSplitting.tautologicalTwist E
            (isQuasicoherentPieces_of_isQuasicoherent E)) ≫
        (Scheme.Modules.pullback (bundlePresentationIso E').inv).map
          (symTwistBaseChangeIso g E E' hE).hom :=
  rfl

/-- The comparison of the tautological twists is an isomorphism of tautological quotients: the
pullback along the canonical base-change comparison of `𝐏(E)`'s own universal quotient is
`𝐏(E')`'s own universal quotient, read through the canonical identification of `b^*π^*E` with
`π'^*E'`. -/
theorem tautologicalDatumTwistBaseChangeIso_spec :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).map
          (tautologicalDatumUniv E) ≫
        (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (Scheme.Modules.pullbackComp (projectiveBundleBaseChange g E E' hE)
          (projectiveBundleToBase X E)).hom.app E ≫
        (Scheme.Modules.pullbackCongr
          (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE)).hom.app E ≫
        (Scheme.Modules.pullbackComp (projectiveBundleToBase X' E') g).inv.app E ≫
        (Scheme.Modules.pullback (projectiveBundleToBase X' E')).map hE.inv ≫
        tautologicalDatumUniv E'   := by
  have h :=
    tautologicalBaseChange_general
      (projectiveBundleBaseChange g E E' hE) (bundlePresentationIso E).inv
      (bundlePresentationIso E').inv
      (Stacks.ProjectiveBundle.baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E) E'
        (isQuasicoherentPieces_of_isQuasicoherent E') hE)
      (symGradedBundle E).toBase (symGradedBundle E').toBase g
      (projectiveBundleToBase X E) (projectiveBundleToBase X' E')
      (bundlePresentationIso_inv_comp_toBase E) (bundlePresentationIso_inv_comp_toBase E')
      (projectiveBundleBaseChange_comp_bundlePresentationIso_inv g E E' hE)
      (Stacks.ProjectiveBundle.baseChangeHom_toBase g E
        (isQuasicoherentPieces_of_isQuasicoherent E) E'
        (isQuasicoherentPieces_of_isQuasicoherent E') hE)
      (projectiveBundleBaseChange_comp_projectiveBundleToBase g E E' hE) hE.inv
      (Stacks.ProjectiveBundleSplitting.tautologicalMap E
        (isQuasicoherentPieces_of_isQuasicoherent E))
      (Stacks.ProjectiveBundleSplitting.tautologicalMap E'
        (isQuasicoherentPieces_of_isQuasicoherent E'))
      (symTwistBaseChangeIso g E E' hE) (symTwistBaseChangeIso_spec g E E' hE)
  rw [tautologicalDatumUniv_eq E, tautologicalDatumTwistBaseChangeIso_hom g E E' hE,
    tautologicalDatumUniv_eq E']
  exact h

/-- The same identity with the four-step comparison written as
`Stacks.RelativeProj.tautologicalBaseChangeIso`. -/
theorem tautologicalDatumTwistBaseChangeIso_spec' :
    (Scheme.Modules.pullback (projectiveBundleBaseChange g E E' hE)).map
          (tautologicalDatumUniv E) ≫
        (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (tautologicalBaseChangeIso g E E' hE).hom ≫ tautologicalDatumUniv E' :=
  (tautologicalDatumTwistBaseChangeIso_spec g E E' hE).trans
    (((congrArg (fun z => z ≫ tautologicalDatumUniv E')
          (tautologicalBaseChangeIso_hom g E E' hE)).trans
        (comp_assoc_right _ _ _ _ _)).symm)

/-- The base change of the canonical tautological datum is the canonical tautological datum: the
universal surjection of the base-changed datum, composed with the comparison of the twists, is
`𝐏(E')`'s own universal surjection. -/
theorem tautologicalDatum_baseChange_univ_comp_tautologicalDatumTwistBaseChangeIso_hom :
    ((tautologicalDatum E).baseChange g E E' hE).univ ≫
        (tautologicalDatumTwistBaseChangeIso g E E' hE).hom =
      (tautologicalDatum E').univ :=
  ((Category.assoc _ _ _).trans
    ((congrArg (fun w => (tautologicalBaseChangeIso g E E' hE).inv ≫ w)
        (tautologicalDatumTwistBaseChangeIso_spec' g E E' hE)).trans
      (Iso.inv_hom_id_assoc _ _)))

end Spec

section SectionCoherence

variable {T X P P' : Scheme.{u}}

/-- **The pasting coherence of a section of a base change.** For a square `b ≫ π = π' ≫ f`, a
section `σ` of `π'` and `h = σ ≫ b`, the two identifications of `f^*M` with `h^*π^*M` agree: one
through the section `σ` and the square, the other directly. -/
theorem sectionOfBaseChange_coherence (f : T ⟶ X) (π : P ⟶ X) (π' : P' ⟶ T) (b : P' ⟶ P)
    (hb : b ≫ π = π' ≫ f) (h : T ⟶ P) (hh : h ≫ π = f) (σ : T ⟶ P') (hσ : σ ≫ π' = 𝟙 T)
    (hσb : σ ≫ b = h) (M : X.Modules) :
    (Scheme.Modules.pullbackId T).inv.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullbackCongr hσ).inv.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullbackComp σ π').inv.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackComp π' f).hom.app M) ≫
        (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackCongr hb).inv.app M) ≫
        (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackComp b π).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ b).hom.app ((Scheme.Modules.pullback π).obj M) ≫
        (Scheme.Modules.pullbackCongr hσb).hom.app ((Scheme.Modules.pullback π).obj M) =
      (Scheme.Modules.pullbackCongr hh).inv.app M ≫
        (Scheme.Modules.pullbackComp h π).inv.app M := by
  subst hσb
  have hA := pullbackComp_congr_assoc' σ b π (σ ≫ b) rfl (π' ≫ f) hb f
    (by rw [Category.assoc, hb, ← Category.assoc, hσ, Category.id_comp]) M
  have hB := pullbackComp_congr_assoc' σ π' f (𝟙 T) hσ (π' ≫ f) rfl f (Category.id_comp f) M
  have u := NatTrans.congr_app (Scheme.Modules.pseudofunctor_right_unitality (f := f)) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at u
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, Category.comp_id, Functor.map_comp, Category.assoc] at hA hB ⊢
  -- `u` reads `(pullbackComp (𝟙 T) f).hom` through the unit of the identity
  have u' : (Scheme.Modules.pullbackComp (𝟙 T) f).hom.app M =
      (Scheme.Modules.pullbackId T).hom.app ((Scheme.Modules.pullback f).obj M) ≫
        eqToHom (by simp) := by
    have u₂ : (Scheme.Modules.pullbackComp (𝟙 T) f).inv.app M ≫
        (Scheme.Modules.pullbackId T).hom.app ((Scheme.Modules.pullback f).obj M) =
          eqToHom (by simp) := by
      simpa using u
    have u₃ := (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp (𝟙 T) f).app M)).1 u₂
    simp only [Iso.app_hom] at u₃
    rw [u₃, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have cancel₁ : ∀ {W : T.Modules}
      (t : (Scheme.Modules.pullback σ).obj ((Scheme.Modules.pullback (b ≫ π)).obj M) ⟶ W),
      (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackComp b π).inv.app M) ≫
        (Scheme.Modules.pullback σ).map ((Scheme.Modules.pullbackComp b π).hom.app M) ≫ t = t := by
    intro W t
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  refine ((Iso.app (Scheme.Modules.pullbackComp (σ ≫ b) π) M).cancel_iso_hom_right _ _).1 ?_
  simp only [Iso.app_hom, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have hA' := hA =≫ eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj M) hh.symm)
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hA'
  rw [← hA', cancel₁]
  have hB' := hB =≫ eqToHom (congrArg (fun g => (Scheme.Modules.pullback g).obj M) hh.symm)
  simp only [Category.assoc, eqToHom_trans] at hB'
  simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hB', u', Iso.inv_hom_id_app_assoc]
  simp

end SectionCoherence

section Universal

open Stacks.RelativeProj Stacks.RelativeProj.TautologicalDatum

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- Two tautological data identified over their universal quotients pull back identified
quotients along a section. -/
theorem pullbackQuotientMap_comp_map_of_univ_comp (D₁ D₂ : TautologicalDatum X F)
    (α : D₁.twist ≅ D₂.twist) (hα : D₁.univ ≫ α.hom = D₂.univ) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) :
    D₁.pullbackQuotientMap σ hσ ≫ (Scheme.Modules.pullback σ).map α.hom =
      D₂.pullbackQuotientMap σ hσ := by
  simp only [pullbackQuotientMap, Category.assoc, ← Functor.map_comp, hα]

/-- **Two tautological data identified over their universal quotients classify the same
quotients.** -/
theorem classifies_iff_of_univ_comp (D₁ D₂ : TautologicalDatum X F) (α : D₁.twist ≅ D₂.twist)
    (hα : D₁.univ ≫ α.hom = D₂.univ) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) (Q : Stacks.Divisors.InvertibleQuotient X F) :
    D₁.Classifies σ hσ Q ↔ D₂.Classifies σ hσ Q := by
  rw [classifies_iff, classifies_iff]
  constructor <;> rintro ⟨β, hβ⟩
  · refine ⟨(Scheme.Modules.pullback σ).mapIso α.symm ≪≫ β, ?_⟩
    simp [← pullbackQuotientMap_comp_map_of_univ_comp D₁ D₂ α hα σ hσ, hβ]
  · refine ⟨(Scheme.Modules.pullback σ).mapIso α ≪≫ β, ?_⟩
    simp [← hβ, ← pullbackQuotientMap_comp_map_of_univ_comp D₁ D₂ α hα σ hσ]

/-- **Universality depends on a tautological datum only up to isomorphism over the universal
quotients.** -/
theorem isUniversal_of_univ_comp (D₁ D₂ : TautologicalDatum X F) [D₁.IsUniversal]
    (α : D₁.twist ≅ D₂.twist) (hα : D₁.univ ≫ α.hom = D₂.univ) : D₂.IsUniversal where
  exists_classifies Q := by
    obtain ⟨σ, hσ, h⟩ := IsUniversal.exists_classifies (D := D₁) Q
    exact ⟨σ, hσ, (classifies_iff_of_univ_comp D₁ D₂ α hα σ hσ Q).1 h⟩
  eq_of_classifies σ σ' hσ hσ' Q h h' :=
    IsUniversal.eq_of_classifies (D := D₁) σ σ' hσ hσ' Q
      ((classifies_iff_of_univ_comp D₁ D₂ α hα σ hσ Q).2 h)
      ((classifies_iff_of_univ_comp D₁ D₂ α hα σ' hσ' Q).2 h')

/-- **The canonical tautological datum is universal over every test scheme**: its base change
along any `f : T ⟶ X` is identified with the canonical datum of `𝐏(F')`, which is universal. -/
instance isUniversalOver_tautologicalDatum {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent] :
    (tautologicalDatum F).IsUniversalOver where
  isUniversal_baseChange f F' _ hF :=
    isUniversal_of_univ_comp (tautologicalDatum F')
      ((tautologicalDatum F).baseChange f F F' hF)
      (tautologicalDatumTwistBaseChangeIso f F F' hF).symm
      ((Iso.comp_inv_eq _).2
        (tautologicalDatum_baseChange_univ_comp_tautologicalDatumTwistBaseChangeIso_hom
          f F F' hF).symm)

end Universal

section Over

open Stacks.RelativeProj Stacks.RelativeProj.TautologicalDatum

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent] {T : Scheme.{u}} {f : T ⟶ X}
  (F' : T.Modules) [F'.IsQuasicoherent] (hF : F' ≅ (Scheme.Modules.pullback f).obj F)

/-- The inverse of the canonical identification `b^*π^*F ≅ π'^*F'`, written out. -/
theorem tautologicalBaseChangeIso_inv_eq :
    (tautologicalBaseChangeIso f F F' hF).inv =
      (Scheme.Modules.pullback (projectiveBundleToBase T F')).map hF.hom ≫
        (Scheme.Modules.pullbackComp (projectiveBundleToBase T F') f).hom.app F ≫
        (Scheme.Modules.pullbackCongr
          (projectiveBundleBaseChange_comp_projectiveBundleToBase f F F' hF)).inv.app F ≫
        (Scheme.Modules.pullbackComp (projectiveBundleBaseChange f F F' hF)
          (projectiveBundleToBase X F)).inv.app F := by
  simp [tautologicalBaseChangeIso]

/-- **The quotient a morphism over the base pulls back is the one its section pulls back from the
base-changed datum.** For `h : T ⟶ 𝐏(F)` over `f` and `σ : T ⟶ 𝐏(F')` the section it corresponds
to, the invertible quotient `σ^*` of the base-changed tautological datum is `h^*𝒪(1)` with the
pulled-back tautological quotient. -/
theorem pullbackQuotient_overMorphismEquivSection_isEquivalent (D : TautologicalDatum X F)
    (h : T ⟶ projectiveBundle X F) (hh : h ≫ projectiveBundleToBase X F = f) :
    ((D.baseChange f F F' hF).pullbackQuotient (overMorphismEquivSection F' hF ⟨h, hh⟩).val
      (overMorphismEquivSection F' hF ⟨h, hh⟩).property).IsEquivalent (D.overQuotient F' hF h
          hh) := by
  set σ := (overMorphismEquivSection F' hF ⟨h, hh⟩).val with hσdef
  have hσ : σ ≫ projectiveBundleToBase T F' = 𝟙 T :=
    (overMorphismEquivSection F' hF ⟨h, hh⟩).property
  have hσb : σ ≫ projectiveBundleBaseChange f F F' hF = h :=
    congrArg Subtype.val ((overMorphismEquivSection F' hF).symm_apply_apply ⟨h, hh⟩)
  refine ⟨(Scheme.Modules.pullbackComp σ (projectiveBundleBaseChange f F F' hF)).app D.twist ≪≫
    (Scheme.Modules.pullbackCongr hσb).app D.twist, ?_⟩
  have coh := sectionOfBaseChange_coherence f (projectiveBundleToBase X F)
    (projectiveBundleToBase T F') (projectiveBundleBaseChange f F F' hF)
    (projectiveBundleBaseChange_comp_projectiveBundleToBase f F F' hF) h hh σ hσ hσb F
  have n₁ := (Scheme.Modules.pullbackComp σ (projectiveBundleToBase T F')).inv.naturality hF.hom
  have n₂ := (Scheme.Modules.pullbackCongr hσ).inv.naturality hF.hom
  have n₃ := (Scheme.Modules.pullbackId T).inv.naturality hF.hom
  have n₄ := ((Scheme.Modules.pullbackComp σ (projectiveBundleBaseChange f F F' hF)).hom ≫
    (Scheme.Modules.pullbackCongr hσb).hom).naturality D.univ
  simp only [Functor.comp_map, Functor.id_map, NatTrans.comp_app, Category.assoc] at n₁ n₂ n₃ n₄
  change ((Scheme.Modules.pullbackId T).inv.app F' ≫
      (Scheme.Modules.pullbackCongr hσ).inv.app F' ≫
      (Scheme.Modules.pullbackComp σ (projectiveBundleToBase T F')).inv.app F' ≫
      (Scheme.Modules.pullback σ).map ((tautologicalBaseChangeIso f F F' hF).inv ≫
        (Scheme.Modules.pullback (projectiveBundleBaseChange f F F' hF)).map D.univ)) ≫
      ((Scheme.Modules.pullbackComp σ (projectiveBundleBaseChange f F F' hF)).hom.app D.twist ≫
        (Scheme.Modules.pullbackCongr hσb).hom.app D.twist) =
    hF.hom ≫ (Scheme.Modules.pullbackCongr hh).inv.app F ≫
      (Scheme.Modules.pullbackComp h (projectiveBundleToBase X F)).inv.app F ≫
      (Scheme.Modules.pullback h).map D.univ
  rw [tautologicalBaseChangeIso_inv_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [n₄, ← reassoc_of% n₁, ← reassoc_of% n₂, ← reassoc_of% n₃, reassoc_of% coh]

/-- **Tag 01O4's mapping-in bijection on a morphism**: it sends `h : T ⟶ 𝐏(F)` over `f` to the
class of the invertible quotient `h^*𝒪(1)` of `F'` that `h` pulls back. -/
theorem overMorphismEquivInvertibleQuotients_apply (D : TautologicalDatum X F) [D.IsUniversalOver]
    (h : T ⟶ projectiveBundle X F) (hh : h ≫ projectiveBundleToBase X F = f) :
    D.overMorphismEquivInvertibleQuotients F' hF ⟨h, hh⟩ =
      Quotient.mk (Stacks.Divisors.invertibleQuotientSetoid T F') (D.overQuotient F' hF h hh) :=
  Quotient.sound (pullbackQuotient_overMorphismEquivSection_isEquivalent F' hF D h hh)

/-- **Two morphisms over the base pulling back equivalent quotients are equal.** -/
theorem eq_of_overQuotient_isEquivalent (D : TautologicalDatum X F) [D.IsUniversalOver]
    (h₁ h₂ : T ⟶ projectiveBundle X F) (hh₁ : h₁ ≫ projectiveBundleToBase X F = f)
    (hh₂ : h₂ ≫ projectiveBundleToBase X F = f)
    (he : (D.overQuotient F' hF h₁ hh₁).IsEquivalent (D.overQuotient F' hF h₂ hh₂)) :
    h₁ = h₂ :=
  congrArg Subtype.val (D.eq_of_overMorphismEquivInvertibleQuotients_eq F' hF ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    (by rw [overMorphismEquivInvertibleQuotients_apply, overMorphismEquivInvertibleQuotients_apply];
        exact Quotient.sound he))

/-- **The morphism over the base classified by a quotient pulls back that quotient.** -/
theorem overQuotient_classifyingMorphismOver_isEquivalent (D : TautologicalDatum X F)
    [D.IsUniversalOver] (Q : Stacks.Divisors.InvertibleQuotient T F') :
    (D.overQuotient F' hF (D.classifyingMorphismOver F' hF Q).val
      (D.classifyingMorphismOver F' hF Q).property).IsEquivalent Q := by
  have h := D.overMorphismEquivInvertibleQuotients_classifyingMorphismOver F' hF Q
  rw [show D.classifyingMorphismOver F' hF Q = ⟨(D.classifyingMorphismOver F' hF Q).val,
    (D.classifyingMorphismOver F' hF Q).property⟩ from rfl,
    overMorphismEquivInvertibleQuotients_apply] at h
  exact Quotient.exact h

end Over

end Buffalo.AG.Part07.BundleQuotient

namespace Buffalo.AG.Part07

open Buffalo.AG.Part07.BundleQuotient Stacks.RelativeProj Stacks.Divisors

/-- Oqhr-Gt66es-25734 (7:08:54) [prop] Let `E` be a quasi-coherent module on `Y` and `f : X ⟶ Y` a
morphism. The `Y`-morphisms `X ⟶ ℙ(E)` correspond bijectively to the invertible quotients of the
inverse image `f^*E`, up to isomorphism of quotients: `h` goes to the inverse image by `h` of the
fundamental quotient of `ℙ(E)`. -/
@[buffalo "Oqhr-Gt66es-25734"]
theorem prop_25734 {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent]
    [((Scheme.Modules.pullback f).obj E).IsQuasicoherent] :
    Function.Bijective
      (fun h : { h : X ⟶ projectiveBundle Y E // h ≫ projectiveBundleToBase Y E = f } =>
        (Quotient.mk (invertibleQuotientSetoid X ((Scheme.Modules.pullback f).obj E))
          ((tautologicalDatum E).overQuotient _ (Iso.refl _) h.val h.property) :
          InvertibleQuotientClass X ((Scheme.Modules.pullback f).obj E))) := by
  convert ((tautologicalDatum E).overMorphismEquivInvertibleQuotients
    ((Scheme.Modules.pullback f).obj E) (Iso.refl _)).bijective using 1
  funext h
  exact (overMorphismEquivInvertibleQuotients_apply _ (Iso.refl _) (tautologicalDatum E) h.val
    h.property).symm

section VeryAmple

open Stacks.Tag01VMVeryAmple Stacks.Ample Stacks.ProjectiveBundle
open Stacks.AlgebraicGeometry.RelativeProj

/-- Oqhr-Gt66es-26447 (7:20:47) [prop] Being very ample is stable under base change: if `L` is very
ample relative to `f : X ⟶ S`, its inverse image on `S' ×_S X` is very ample relative to `S'`, for
every `g : S' ⟶ S`. -/
@[buffalo "Oqhr-Gt66es-26447"]
theorem prop_26447 {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsRelativelyVeryAmple f L) :
    IsRelativelyVeryAmple (pullback.fst g f)
      ((Scheme.Modules.pullback (pullback.snd g f)).obj L) := by
  obtain ⟨E, hE, i, him, hover, ⟨e⟩⟩ := hL
  have : E.IsQuasicoherent := hE
  have : ((Scheme.Modules.pullback g).obj E).IsQuasicoherent :=
    @AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent S'.toRingedSpace
      S.toRingedSpace g.toLRSHom.toShHom E hE
  have hsq := isPullback_baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E)
    ((Scheme.Modules.pullback g).obj E) (isQuasicoherentPieces_of_isQuasicoherent _) (Iso.refl _)
  obtain ⟨tw⟩ : Nonempty (_ ≅ twistOne ((Scheme.Modules.pullback g).obj E)) :=
    ⟨symTwistBaseChangeIso g E ((Scheme.Modules.pullback g).obj E) (Iso.refl _)⟩
  generalize baseChangeHom g E (isQuasicoherentPieces_of_isQuasicoherent E)
    ((Scheme.Modules.pullback g).obj E) (isQuasicoherentPieces_of_isQuasicoherent _)
    (Iso.refl _) = b at hsq tw
  have hs : IsPullback (pullback.snd g f) (pullback.fst g f)
      (i ≫ (relativeProj (Stacks.Tag01VMRelativeVeryAmple.symAlgebra E)).toBase) g := by
    rw [hover]
    exact (IsPullback.of_hasPullback g f).flip
  have hfin := hs.of_bot' hsq.flip
  exact isRelativelyVeryAmple_of_immersion _ _ ((Scheme.Modules.pullback g).obj E)
    (hsq.flip.lift (pullback.snd g f ≫ i) (pullback.fst g f) ((Category.assoc _ _ _).trans hs.w))
    (IsImmersion.isStableUnderBaseChange.of_isPullback hfin him) (hsq.flip.lift_snd _ _ _)
    ((Scheme.Modules.pullback (pullback.snd g f)).mapIso e ≪≫
      (Scheme.Modules.pullbackComp (pullback.snd g f) i).app (twistOne E) ≪≫
      (Scheme.Modules.pullbackCongr (hsq.flip.lift_fst _ _ _).symm).app (twistOne E) ≪≫
      ((Scheme.Modules.pullbackComp _ b).app (twistOne E)).symm ≪≫
      (Scheme.Modules.pullback _).mapIso tw)

end VeryAmple

end Buffalo.AG.Part07

end
