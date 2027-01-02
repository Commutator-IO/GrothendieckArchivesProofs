/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RelativeLimits
import Grothendieck.Attr

/-!
# When a functor on the 2-colimit of a chain is an equivalence

Let `Ψ` be a chain of categories of `Cat_D`, let `c` be a cocone which is its 2-colimit in `Cat_D`,
with vertex `X`, and let `φ : X ⥤ R` be a `D`-functor. Suppose that the arrows of `R` between the
images of two objects of a stage come from arrows of a later stage, that two arrows of a stage with
the same image in `R` become equal at a later stage, and that every family of stages indexed by the
objects of a shape of `D` is bounded. We prove that `φ` is an equivalence if every object of `R`
is reached from a family of objects coming from the stages by limits and colimits with shapes
in `D` (condition (G)). The 2-colimit in `Cat_D` is not computed in `Cat`: an inverse of `φ` is
constructed from the arrows which come from the stages.

## Main results

* `ChainData.isEquivalence`: the statement above.

## References

* the companion article on problem three, `docs/problem-three/article.tex`, §4, second proof
* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:03:54
-/

@[expose] public section

universe w t v u

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

section Legs

variable {K : Type w} [LinearOrder K] {Ψ : K ⥤ Cat.{v, u}} (c : Cocone Ψ)

/-- The functors of a cocone. -/
abbrev leg (k : K) : Ψ.obj k ⥤ c.pt := (c.ι.app k).toFunctor

/-- The transition functors. -/
abbrev tr (Ψ : K ⥤ Cat.{v, u}) {k l : K} (h : k ≤ l) : Ψ.obj k ⥤ Ψ.obj l :=
  (Ψ.map (homOfLE h)).toFunctor

theorem tr_leg {k l : K} (h : k ≤ l) : tr Ψ h ⋙ leg c l = leg c k :=
  congrArg Cat.Hom.toFunctor (c.w (homOfLE h))

theorem leg_obj {k l : K} (h : k ≤ l) (x : Ψ.obj k) :
    (leg c l).obj ((tr Ψ h).obj x) = (leg c k).obj x :=
  Functor.congr_obj (tr_leg c h) x

theorem leg_map {k l : K} (h : k ≤ l) {x y : Ψ.obj k} (f : x ⟶ y) :
    (leg c l).map ((tr Ψ h).map f) =
      eqToHom (leg_obj c h x) ≫ (leg c k).map f ≫ eqToHom (leg_obj c h y).symm :=
  Functor.congr_hom (tr_leg c h) f

theorem tr_tr {k l m : K} (h : k ≤ l) (h' : l ≤ m) (x : Ψ.obj k) :
    (tr Ψ h').obj ((tr Ψ h).obj x) = (tr Ψ (h.trans h')).obj x := by
  have := Ψ.map_comp (homOfLE h) (homOfLE h')
  exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor this) x).symm

theorem tr_refl {k : K} (x : Ψ.obj k) : (tr Ψ (le_refl k)).obj x = x :=
  Functor.congr_obj (congrArg Cat.Hom.toFunctor (Ψ.map_id k)) x

/-- The direct image of an object of the Grothendieck construction. -/
abbrev push (p : Grothendieck Ψ) {m : K} (h : p.base ≤ m) : Ψ.obj m := (tr Ψ h).obj p.fiber

/-- The functor defined by the cocone on the Grothendieck construction. -/
abbrev tot : Grothendieck Ψ ⥤ c.pt := coconeFunctor Ψ c

theorem push_eq (p : Grothendieck Ψ) {m : K} (h : p.base ≤ m) :
    (leg c m).obj (push p h) = (tot c).obj p := leg_obj c h p.fiber

theorem cat_eqToHom_app' {A B : Cat.{v, u}} {F G : A ⟶ B} (h : F = G) (x : A) :
    (eqToHom h).toNatTrans.app x = eqToHom (congrArg (fun F => F.toFunctor.obj x) h) := by
  subst h
  rfl

theorem tot_map {p q : Grothendieck Ψ} (f : p ⟶ q) :
    (tot c).map f = eqToHom (push_eq c p (leOfHom f.base)).symm ≫ (leg c q.base).map f.fiber :=
  congrArg (· ≫ (leg c q.base).map f.fiber) (cat_eqToHom_app' (c.ι.naturality f.base).symm p.fiber)

theorem eqToHom_comp_map_aux {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {x y z : A}
    (h : x = y) (f : y ⟶ z) (h' : F.obj y = F.obj x) :
    eqToHom h' ≫ F.map (eqToHom h ≫ f) = F.map f := by
  subst h
  simp

theorem map_comp_eqToHom_aux {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {x y z : A}
    {b : B} (f : x ⟶ y) (h : y = z) (h₁ : F.obj x = b) (h₂ : b = F.obj x)
    (h₃ : F.obj y = F.obj z) :
    F.map (f ≫ eqToHom h) = eqToHom h₁ ≫ (eqToHom h₂ ≫ F.map f) ≫ eqToHom h₃ := by
  subst h h₁
  simp

/-- The restriction to a stage of the functor on the Grothendieck construction. -/
def ιTot (k : K) : Grothendieck.ι Ψ k ⋙ tot c ≅ leg c k :=
  NatIso.ofComponents (fun x => Iso.refl _) fun {x y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (tot_map c _).trans ?_
    exact eqToHom_comp_map_aux (leg c k) _ f _

/-- An arrow of `X` between objects coming from the stages, which comes from an arrow of the
stage `m`. -/
def StageAt {p q : Grothendieck Ψ} (s : (tot c).obj p ⟶ (tot c).obj q) (m : K) : Prop :=
  ∃ (hp : p.base ≤ m) (hq : q.base ≤ m) (f : push p hp ⟶ push q hq),
    (leg c m).map f = eqToHom (push_eq c p hp) ≫ s ≫ eqToHom (push_eq c q hq).symm

variable {c}

theorem StageAt.mono {p q : Grothendieck Ψ} {s : (tot c).obj p ⟶ (tot c).obj q} {m m' : K}
    (h : StageAt c s m) (hm : m ≤ m') : StageAt c s m' := by
  obtain ⟨hp, hq, f, hf⟩ := h
  refine ⟨hp.trans hm, hq.trans hm, eqToHom (tr_tr hp hm _).symm ≫ (tr Ψ hm).map f ≫
    eqToHom (tr_tr hq hm _), ?_⟩
  rw [Functor.map_comp, Functor.map_comp, leg_map, hf]
  simp [eqToHom_map]

theorem StageAt.comp {p q r : Grothendieck Ψ} {s : (tot c).obj p ⟶ (tot c).obj q}
    {s' : (tot c).obj q ⟶ (tot c).obj r} {m : K} (h : StageAt c s m) (h' : StageAt c s' m) :
    StageAt c (s ≫ s') m := by
  obtain ⟨hp, hq, f, hf⟩ := h
  obtain ⟨_, hr, f', hf'⟩ := h'
  refine ⟨hp, hr, f ≫ f', ?_⟩
  rw [Functor.map_comp, hf, hf']
  simp

theorem stageAt_id (p : Grothendieck Ψ) : StageAt c (𝟙 ((tot c).obj p)) p.base :=
  ⟨le_rfl, le_rfl, 𝟙 _, by simp⟩

theorem stageAt_map {p q : Grothendieck Ψ} (f : p ⟶ q) : StageAt c ((tot c).map f) q.base :=
  ⟨leOfHom f.base, le_rfl, f.fiber ≫ eqToHom (tr_refl _).symm, by
    rw [tot_map]
    exact map_comp_eqToHom_aux (leg c q.base) f.fiber (tr_refl _).symm _ _ _⟩

variable (c)

/-- The arrow comes from an arrow of a stage. -/
def IsStage {p q : Grothendieck Ψ} (s : (tot c).obj p ⟶ (tot c).obj q) : Prop := ∃ m, StageAt c s m

variable {c}

theorem IsStage.comp {p q r : Grothendieck Ψ} {s : (tot c).obj p ⟶ (tot c).obj q}
    {s' : (tot c).obj q ⟶ (tot c).obj r} (h : IsStage c s) (h' : IsStage c s') :
    IsStage c (s ≫ s') := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  exact ⟨max m m', (h.mono (le_max_left _ _)).comp (h'.mono (le_max_right _ _))⟩

end Legs

/-- The data and the hypotheses of the theorem. -/
structure ChainData (D : ShapeClass.{w, t}) {K : Type w} [LinearOrder K] {Ψ : K ⥤ Cat.{v, u}}
    (c : Cocone Ψ) {R : Type u} [Category.{v} R] (φ : c.pt ⥤ R) : Prop where
  hasDLimits : HasDLimits D R
  hasDLimits_stage (k : K) : HasDLimits D (Ψ.obj k)
  isBicolimit : IsBicolimitD D Ψ c.pt (coconeFunctor Ψ c)
  isDFunctor : IsDFunctor D φ
  exists_map (k : K) : ∃ (m : K) (_ : k ≤ m) (l : K) (h : m ≤ l), ∀ (x y : Ψ.obj m)
    (u : φ.obj ((leg c m).obj x) ⟶ φ.obj ((leg c m).obj y)), ∃ g : (tr Ψ h).obj x ⟶ (tr Ψ h).obj y,
      φ.map ((leg c l).map g) = φ.map (eqToHom (leg_obj c h x)) ≫ u ≫
        φ.map (eqToHom (leg_obj c h y).symm)
  exists_eq (k : K) : ∃ (m : K) (_ : k ≤ m) (l : K) (h : m ≤ l), ∀ (x y : Ψ.obj m) (f g : x ⟶ y),
    φ.map ((leg c m).map f) = φ.map ((leg c m).map g) → (tr Ψ h).map f = (tr Ψ h).map g
  boundL (i : D.LimIndex) (a : D.limShape i → K) : ∃ m, ∀ j, a j ≤ m
  boundM (i : D.ColimIndex) (a : D.colimShape i → K) : ∃ m, ∀ j, a j ≤ m

namespace ChainData

variable {D : ShapeClass.{w, t}} {K : Type w} [LinearOrder K] {Ψ : K ⥤ Cat.{v, u}}
  {c : Cocone Ψ} {R : Type u} [Category.{v} R] {φ : c.pt ⥤ R} (h : ChainData D c φ)

include h

theorem isDFunctor_leg (k : K) : IsDFunctor D (leg c k) :=
  (h.isBicolimit.isPseudoCocone.2 k).of_iso D (ιTot c k)

theorem exists_eq' (k : K) : ∃ (l : K) (h : k ≤ l), ∀ (x y : Ψ.obj k) (f g : x ⟶ y),
    φ.map ((leg c k).map f) = φ.map ((leg c k).map g) → (tr Ψ h).map f = (tr Ψ h).map g := by
  obtain ⟨m, hm, l, hl, H⟩ := h.exists_eq k
  refine ⟨l, hm.trans hl, fun x y f g e => ?_⟩
  have h₁ := H _ _ ((tr Ψ hm).map f) ((tr Ψ hm).map g) (by
    rw [leg_map, leg_map, Functor.map_comp, Functor.map_comp, e, Functor.map_comp,
      Functor.map_comp])
  have h₂ : tr Ψ (hm.trans hl) = tr Ψ hm ⋙ tr Ψ hl :=
    congrArg Cat.Hom.toFunctor (Ψ.map_comp (homOfLE hm) (homOfLE hl))
  refine (Functor.congr_hom h₂ f).trans (Eq.trans ?_ (Functor.congr_hom h₂ g).symm)
  exact congrArg (fun a => eqToHom _ ≫ a ≫ eqToHom _) h₁

theorem exists_stage {p q : Grothendieck Ψ}
    (u : φ.obj ((tot c).obj p) ⟶ φ.obj ((tot c).obj q)) : ∃ s, IsStage c s ∧ φ.map s = u := by
  obtain ⟨m, hm, l, hl, H⟩ := h.exists_map (max p.base q.base)
  have hp : p.base ≤ m := (le_max_left _ _).trans hm
  have hq : q.base ≤ m := (le_max_right _ _).trans hm
  obtain ⟨g, hg⟩ := H (push p hp) (push q hq)
    (φ.map (eqToHom (push_eq c p hp)) ≫ u ≫ φ.map (eqToHom (push_eq c q hq).symm))
  refine ⟨eqToHom ((push_eq c p hp).symm.trans (leg_obj c hl _).symm) ≫ (leg c l).map g ≫
    eqToHom ((leg_obj c hl _).trans (push_eq c q hq)), ⟨l, hp.trans hl, hq.trans hl,
      eqToHom (tr_tr hp hl _).symm ≫ g ≫ eqToHom (tr_tr hq hl _), ?_⟩, ?_⟩
  · simp [eqToHom_map]
  · rw [Functor.map_comp, Functor.map_comp, hg]
    simp [eqToHom_map]

theorem stage_ext {p q : Grothendieck Ψ} {s s' : (tot c).obj p ⟶ (tot c).obj q}
    (hs : IsStage c s) (hs' : IsStage c s') (e : φ.map s = φ.map s') : s = s' := by
  obtain ⟨m₁, hs⟩ := hs
  obtain ⟨m₂, hs'⟩ := hs'
  obtain ⟨hp, hq, f, hf⟩ := hs.mono (le_max_left m₁ m₂)
  obtain ⟨_, _, f', hf'⟩ := hs'.mono (le_max_right m₁ m₂)
  obtain ⟨l, hl, H⟩ := h.exists_eq' (max m₁ m₂)
  have h₁ := congrArg (leg c l).map (H _ _ f f' (by rw [hf, hf']; simp [e]))
  rw [leg_map, leg_map, cancel_epi, cancel_mono, hf, hf', cancel_epi, cancel_mono] at h₁
  exact h₁

/-- A diagram of `R` whose objects come from the stages comes from a diagram of a stage. -/
theorem exists_diagram {S : Type w} [SmallCategory S] (hS : ∀ a : S → K, ∃ m, ∀ j, a j ≤ m)
    (d : S ⥤ R) (hd : ∀ j, ∃ p, Nonempty (φ.obj ((tot c).obj p) ≅ d.obj j)) :
    ∃ (m : K) (d' : S ⥤ Ψ.obj m), Nonempty (d' ⋙ leg c m ⋙ φ ≅ d) := by
  choose p e using hd
  obtain ⟨m₀, hm₀⟩ := hS fun j => (p j).base
  obtain ⟨m, hm₁, l, hl, H⟩ := h.exists_map m₀
  have hm (j : S) : (p j).base ≤ m := (hm₀ j).trans hm₁
  let x (j : S) : Ψ.obj m := push (p j) (hm j)
  let e₀ (j : S) : φ.obj ((leg c m).obj (x j)) ≅ d.obj j :=
    φ.mapIso (eqToIso (push_eq c (p j) (hm j))) ≪≫ (e j).some
  choose g hg using fun (i j : S) (a : i ⟶ j) => H (x i) (x j) ((e₀ i).hom ≫ d.map a ≫ (e₀ j).inv)
  obtain ⟨n, hn, H'⟩ := h.exists_eq' l
  let d' : S ⥤ Ψ.obj n :=
    { obj := fun j => (tr Ψ hn).obj ((tr Ψ hl).obj (x j))
      map := fun a => (tr Ψ hn).map (g _ _ a)
      map_id := fun j => by
        rw [← CategoryTheory.Functor.map_id]
        refine H' _ _ _ _ ?_
        rw [hg]
        simp [eqToHom_map]
      map_comp := fun a b => by
        rw [← Functor.map_comp]
        refine H' _ _ _ _ ?_
        rw [Functor.map_comp, Functor.map_comp, hg, hg, hg]
        simp [eqToHom_map] }
  have hn' (j : S) : (leg c n).obj ((tr Ψ hn).obj ((tr Ψ hl).obj (x j))) = (leg c m).obj (x j) :=
    (leg_obj c hn _).trans (leg_obj c hl _)
  let e₁ (j : S) : (d' ⋙ leg c n ⋙ φ).obj j ≅ d.obj j := φ.mapIso (eqToIso (hn' j)) ≪≫ e₀ j
  refine ⟨n, d', ⟨NatIso.ofComponents e₁ fun {i j} a => ?_⟩⟩
  change φ.map ((leg c n).map ((tr Ψ hn).map (g _ _ a))) ≫ φ.map (eqToHom (hn' j)) ≫ (e₀ j).hom =
    (φ.map (eqToHom (hn' i)) ≫ (e₀ i).hom) ≫ d.map a
  rw [leg_map, Functor.map_comp, Functor.map_comp, hg]
  simp [eqToHom_map]

/-- The objects coming from the stages are stable under limits and colimits with shapes in `D`. -/
theorem exists_iso {I : Type w} {i : I → R} (hi : ConditionG D i)
    (h₀ : ∀ x, ∃ p, Nonempty (φ.obj ((tot c).obj p) ≅ i x)) (Y : R) :
    ∃ p, Nonempty (φ.obj ((tot c).obj p) ≅ Y) := by
  let P : ObjectProperty R := fun Y => ∃ p, Nonempty (φ.obj ((tot c).obj p) ≅ Y)
  refine hi P ⟨fun e ⟨p, ⟨e'⟩⟩ => ⟨p, ⟨e' ≪≫ e⟩⟩⟩ h₀ (fun k => ⟨fun Y ⟨y⟩ => ?_⟩)
    (fun k => ⟨fun Y ⟨y⟩ => ?_⟩) Y
  · obtain ⟨m, d, ⟨e⟩⟩ := h.exists_diagram (h.boundL k) y.diag y.prop_diag_obj
    have := (h.hasDLimits_stage m).hasLimitsOfShape k
    have := ((h.isDFunctor_leg m).comp D h.isDFunctor).1 k
    exact ⟨⟨m, limit d⟩, ⟨(isLimitOfPreserves (leg c m ⋙ φ) (limit.isLimit d)).conePointsIsoOfNatIso
      y.isLimit e⟩⟩
  · obtain ⟨m, d, ⟨e⟩⟩ := h.exists_diagram (h.boundM k) y.diag y.prop_diag_obj
    have := (h.hasDLimits_stage m).hasColimitsOfShape k
    have := ((h.isDFunctor_leg m).comp D h.isDFunctor).2 k
    exact ⟨⟨m, colimit d⟩, ⟨(isColimitOfPreserves (leg c m ⋙ φ)
      (colimit.isColimit d)).coconePointsIsoOfNatIso y.isColimit e⟩⟩

omit h in
/-- The full subcategory of `R` of the images of the objects of the stages. -/
abbrev Img (c : Cocone Ψ) (φ : c.pt ⥤ R) := InducedCategory R fun p => φ.obj ((tot c).obj p)

/-- The functor to `X` given by the arrows which come from the stages. -/
def back : Img c φ ⥤ c.pt where
  obj p := (tot c).obj p
  map u := (h.exists_stage u.hom).choose
  map_id p := h.stage_ext (h.exists_stage _).choose_spec.1 ⟨_, stageAt_id p⟩
    ((h.exists_stage _).choose_spec.2.trans (φ.map_id _).symm)
  map_comp u v := h.stage_ext (h.exists_stage _).choose_spec.1
    ((h.exists_stage _).choose_spec.1.comp (h.exists_stage _).choose_spec.1)
    ((h.exists_stage _).choose_spec.2.trans (by
      rw [φ.map_comp, (h.exists_stage u.hom).choose_spec.2, (h.exists_stage v.hom).choose_spec.2]
      rfl))

/-- `back` is a section of `φ`. -/
def backIso : h.back ⋙ φ ≅ inducedFunctor _ :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun u =>
    (Category.comp_id _).trans
      ((h.exists_stage u.hom).choose_spec.2.trans (Category.id_comp _).symm)

omit h in
/-- The functor to the images. -/
def toImg (c : Cocone Ψ) (φ : c.pt ⥤ R) : Grothendieck Ψ ⥤ Img c φ where
  obj p := p
  map f := InducedCategory.homMk (φ.map ((tot c).map f))
  map_id p := InducedCategory.hom_ext (by
    change φ.map ((tot c).map (𝟙 p)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])
  map_comp f g := InducedCategory.hom_ext (by
    change φ.map ((tot c).map (f ≫ g)) = φ.map ((tot c).map f) ≫ φ.map ((tot c).map g)
    rw [Functor.map_comp, Functor.map_comp])

/-- `back` gives back the arrows of the Grothendieck construction. -/
def toImgIso : toImg c φ ⋙ h.back ≅ tot c :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((h.stage_ext (h.exists_stage _).choose_spec.1 ⟨_, stageAt_map f⟩
      (h.exists_stage _).choose_spec.2).trans (Category.id_comp _).symm)

/-- **The theorem.** Under the hypotheses of `ChainData` and condition (G) for a family of objects
coming from the stages, `φ` is an equivalence. -/
theorem isEquivalence {I : Type w} {i : I → R} (hi : ConditionG D i)
    (h₀ : ∀ x, ∃ p, Nonempty (φ.obj ((tot c).obj p) ≅ i x)) : φ.IsEquivalence := by
  have hP := h.exists_iso hi h₀
  let ind : Img c φ ⥤ R := inducedFunctor _
  have : ind.EssSurj := ⟨fun Y => (hP Y).imp fun _ => id⟩
  have : ind.IsEquivalence := { }
  let E := ind.asEquivalence
  let ρ : R ⥤ c.pt := E.inverse ⋙ h.back
  let e₁ : ρ ⋙ φ ≅ 𝟭 R := isoWhiskerLeft E.inverse h.backIso ≪≫ E.counitIso
  let e₂ : tot c ⋙ φ ⋙ ρ ≅ tot c :=
    isoWhiskerLeft (toImg c φ) (isoWhiskerRight E.unitIso.symm h.back) ≪≫ h.toImgIso
  have e₃ (m : K) : (leg c m ⋙ φ) ⋙ ρ ≅ leg c m :=
    isoWhiskerRight (ιTot c m).symm (φ ⋙ ρ) ≪≫ isoWhiskerLeft (Grothendieck.ι Ψ m) e₂ ≪≫ ιTot c m
  have hρ : IsDFunctor D ρ := by
    refine ⟨fun k => ⟨fun {d} => ?_⟩, fun k => ⟨fun {d} => ?_⟩⟩
    · obtain ⟨m, d', ⟨e⟩⟩ := h.exists_diagram (h.boundL k) d fun j => hP _
      have := (h.hasDLimits_stage m).hasLimitsOfShape k
      have := ((h.isDFunctor_leg m).comp D h.isDFunctor).1 k
      have := (h.isDFunctor_leg m).1 k
      have h₁ := isLimitOfPreserves (leg c m ⋙ φ) (limit.isLimit d')
      have : PreservesLimitsOfShape (D.limShape k) ((leg c m ⋙ φ) ⋙ ρ) :=
        preservesLimitsOfShape_of_natIso (e₃ m).symm
      have : PreservesLimit (d' ⋙ leg c m ⋙ φ) ρ :=
        preservesLimit_of_preserves_limit_cone h₁
          (isLimitOfPreserves ((leg c m ⋙ φ) ⋙ ρ) (limit.isLimit d'))
      exact preservesLimit_of_iso_diagram ρ e
    · obtain ⟨m, d', ⟨e⟩⟩ := h.exists_diagram (h.boundM k) d fun j => hP _
      have := (h.hasDLimits_stage m).hasColimitsOfShape k
      have := ((h.isDFunctor_leg m).comp D h.isDFunctor).2 k
      have := (h.isDFunctor_leg m).2 k
      have h₁ := isColimitOfPreserves (leg c m ⋙ φ) (colimit.isColimit d')
      have : PreservesColimitsOfShape (D.colimShape k) ((leg c m ⋙ φ) ⋙ ρ) :=
        preservesColimitsOfShape_of_natIso (e₃ m).symm
      have : PreservesColimit (d' ⋙ leg c m ⋙ φ) ρ :=
        preservesColimit_of_preserves_colimit_cocone h₁
          (isColimitOfPreserves ((leg c m ⋙ φ) ⋙ ρ) (colimit.isColimit d'))
      exact preservesColimit_of_iso_diagram ρ e
  have := h.isBicolimit.hasDLimits
  obtain ⟨e₄⟩ := (h.isBicolimit.bijective c.pt).nonempty_iso D (h.isDFunctor.comp D hρ)
    (isDFunctor_id D _) (e₂ ≪≫ (rightUnitor _).symm)
  exact (CategoryTheory.Equivalence.mk φ ρ e₄.symm e₁).isEquivalence_functor

end ChainData

end

end Buffalo.RelativeLimits
