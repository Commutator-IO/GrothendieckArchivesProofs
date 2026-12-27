/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.PresentableColimits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: 2-colimits of cocomplete accessible categories

Let `Ψ` be a functor from a small category `K` to categories. We prove, in the terms of
`Buffalo/CategoryTheory/RelativeLimits.lean`:

* `exists_isBicolimitD_colimits`, `isLocallyPresentable_of_isBicolimitD`: if the `Ψ k` are locally
  presentable (accessible with small colimits) and the transition functors commute with small
  colimits, the 2-colimit of `Ψ` in the 2-category of the categories with small colimits exists,
  and is locally presentable. This is entry 4gynb9uTEE4-5320 of `docs/buffalo-topos/index.tex`;
* `exists_isBicolimitD_limits`, `isCoaccessible_of_isBicolimitD`: the same for the categories whose
  opposites are locally presentable and for small limits.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:28:40
-/

@[expose] public section

universe w v u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.RelativeLimits

noncomputable section

/-! ## Arrows of the Grothendieck construction -/

section Arrows

variable {K : Type v} [SmallCategory K] (Ψ : K ⥤ Cat.{v, v + 1})

theorem map_id_toFunctor (i : K) : (Ψ.map (𝟙 i)).toFunctor = 𝟭 (Ψ.obj i) := by
  rw [Ψ.map_id]
  rfl

theorem map_comp_toFunctor {i j k : K} (f : i ⟶ j) (g : j ⟶ k) :
    (Ψ.map (f ≫ g)).toFunctor = (Ψ.map f).toFunctor ⋙ (Ψ.map g).toFunctor := by
  rw [Ψ.map_comp]
  rfl

variable {Ψ} in
/-- The cocartesian arrow `(i, p) ⟶ (j, Ψ f p)`. -/
def cc {i j : K} (f : i ⟶ j) (p : Ψ.obj i) :
    (⟨i, p⟩ : Grothendieck Ψ) ⟶ ⟨j, (Ψ.map f).toFunctor.obj p⟩ := ⟨f, 𝟙 _⟩

variable {Ψ} in
/-- The arrow `(i, p) ⟶ (i, q)` defined by an arrow of the fibre. -/
def vert {i : K} {p q : Ψ.obj i} (h : p ⟶ q) :
    (⟨i, p⟩ : Grothendieck Ψ) ⟶ ⟨i, q⟩ := (Grothendieck.ι Ψ i).map h

theorem eqToHom_trans₃ {X : Type u} [Category.{v} X] {Y : Type u₁} [Category.{w} Y] (F : Y ⥤ X)
    {a b d e : X} {c : Y} (h₁ : a = b) (h₂ : b = F.obj c) (h₃ : F.obj c = d) (h : a = d)
    (x : d ⟶ e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ F.map (𝟙 c) ≫ eqToHom h₃ ≫ x = eqToHom h ≫ x := by
  subst h₁ h₂ h₃
  simp

theorem eqToHom_trans₂ {X : Type u} [Category.{v} X] {Y : Type u₁} [Category.{w} Y] (F : Y ⥤ X)
    {a d e : X} {c : Y} (h₂ : a = F.obj c) (h₃ : F.obj c = d) (h : a = d) (x : d ⟶ e) :
    eqToHom h₂ ≫ F.map (𝟙 c) ≫ eqToHom h₃ ≫ x = eqToHom h ≫ x := by
  subst h₂ h₃
  simp

theorem eqToHom_trans_map {X : Type u} [Category.{v} X] {Y : Type u₁} [Category.{w} Y] (F : Y ⥤ X)
    {a b : X} {c d e : Y} (h₁ : a = b) (h₂ : b = F.obj c) (h₃ : c = d) (h : a = F.obj d)
    (x : d ⟶ e) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ F.map (eqToHom h₃ ≫ x) ≫ 𝟙 _ = eqToHom h ≫ F.map x := by
  subst h₁ h₃
  simp

theorem cc_vert {x y : Grothendieck Ψ} (a : x ⟶ y) : cc a.base x.fiber ≫ vert a.fiber = a := by
  refine Grothendieck.ext _ _ (Category.comp_id _) ?_
  change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ a.fiber = a.fiber
  exact (eqToHom_trans₃ _ _ _ _ rfl _).trans (Category.id_comp _)

variable {Ψ} in
theorem vert_cc {i j : K} (f : i ⟶ j) {p q : Ψ.obj i} (h : p ⟶ q) :
    vert h ≫ cc f q = cc f p ≫ vert ((Ψ.map f).toFunctor.map h) := by
  refine Grothendieck.ext _ _ ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
  change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map f).toFunctor.map (eqToHom _ ≫ h) ≫ 𝟙 _ =
    eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ (Ψ.map f).toFunctor.map h
  have h₂ : (Ψ.map (f ≫ 𝟙 j)).toFunctor.obj p = (Ψ.map f).toFunctor.obj p := by
    rw [Category.comp_id]
  exact (eqToHom_trans_map _ _ _ _ h₂ _).trans (eqToHom_trans₂ _ _ _ h₂ _).symm

variable {Ψ} in
theorem cc_id (i : K) (p : Ψ.obj i) (h : (Ψ.map (𝟙 i)).toFunctor.obj p = p) :
    cc (𝟙 i) p ≫ vert (eqToHom h) = 𝟙 _ := by
  refine Grothendieck.ext _ _ (Category.comp_id _) ?_
  change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ eqToHom h =
    eqToHom h
  exact (eqToHom_trans₃ _ _ _ _ rfl _).trans (Category.id_comp _)

variable {Ψ} in
theorem cc_comp {i j k : K} (f : i ⟶ j) (g : j ⟶ k) (p : Ψ.obj i)
    (h : (Ψ.map (f ≫ g)).toFunctor.obj p =
      (Ψ.map g).toFunctor.obj ((Ψ.map f).toFunctor.obj p)) :
    cc (f ≫ g) p ≫ vert (eqToHom h) = cc f p ≫ cc g ((Ψ.map f).toFunctor.obj p) := by
  refine Grothendieck.ext _ _ (Category.comp_id _) ?_
  change eqToHom _ ≫ eqToHom _ ≫ (Ψ.map (𝟙 _)).toFunctor.map (𝟙 _) ≫ eqToHom _ ≫ eqToHom h =
    eqToHom h ≫ (Ψ.map g).toFunctor.map (𝟙 _) ≫ 𝟙 _
  refine (eqToHom_trans₃ _ _ _ _ rfl _).trans ((Category.id_comp _).trans ?_)
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]

end Arrows

/-! ## Colimits -/

section Colimits

variable {K : Type v} [SmallCategory K] (Ψ : K ⥤ Cat.{v, v + 1})

/-- A functor to categories as a diagram. -/
abbrev diag : Diag K where
  S i := Ψ.obj i
  T f := (Ψ.map f).toFunctor
  mapId i := eqToIso (map_id_toFunctor Ψ i)
  mapComp f g := eqToIso (map_comp_toFunctor Ψ f g)

theorem diag_mapId_app (i : K) (p : Ψ.obj i) : ((diag Ψ).mapId i).hom.app p =
    (eqToHom (congrArg (fun F : Ψ.obj i ⥤ Ψ.obj i => F.obj p) (map_id_toFunctor Ψ i)) :
      (Ψ.map (𝟙 i)).toFunctor.obj p ⟶ p) :=
  CategoryTheory.eqToHom_app (map_id_toFunctor Ψ i) p

theorem diag_mapComp_app {i j k : K} (f : i ⟶ j) (g : j ⟶ k) (p : Ψ.obj i) :
    ((diag Ψ).mapComp f g).hom.app p =
      (eqToHom (congrArg (fun F : Ψ.obj i ⥤ Ψ.obj k => F.obj p) (map_comp_toFunctor Ψ f g)) :
        (Ψ.map (f ≫ g)).toFunctor.obj p ⟶
          (Ψ.map g).toFunctor.obj ((Ψ.map f).toFunctor.obj p)) :=
  CategoryTheory.eqToHom_app (map_comp_toFunctor Ψ f g) p

variable {Ψ} {C : Type u} [Category.{v} C]

theorem isIso_map_cc {G : Grothendieck Ψ ⥤ C}
    (hG : ∀ {x y : Grothendieck Ψ} (f : x ⟶ y), IsIso f.fiber → IsIso (G.map f)) {i j : K}
    (f : i ⟶ j) (p : Ψ.obj i) : IsIso (G.map (cc f p)) :=
  hG _ (inferInstanceAs (IsIso (𝟙 _)))

/-- A pseudo-cocone in the sense of `IsPseudoCoconeD`, as a `PsCocone`. -/
def psOf (G : Grothendieck Ψ ⥤ C)
    (hG : ∀ {x y : Grothendieck Ψ} (f : x ⟶ y), IsIso f.fiber → IsIso (G.map f)) :
    (diag Ψ).PsCocone C where
  G i := Grothendieck.ι Ψ i ⋙ G
  e {i j} f := (NatIso.ofComponents (fun p : Ψ.obj i => @asIso _ _ _ _ (G.map (cc f p))
    (isIso_map_cc hG f p)) (fun {p q} h => by
      change G.map (vert h) ≫ G.map (cc f q) =
        G.map (cc f p) ≫ G.map (vert ((Ψ.map f).toFunctor.map h))
      rw [← G.map_comp, ← G.map_comp, vert_cc])).symm
  e_id i p := by
    have := isIso_map_cc hG (𝟙 i) p
    change CategoryTheory.inv (G.map (cc (𝟙 i) p)) = G.map (vert (((diag Ψ).mapId i).hom.app p))
    refine Eq.trans ?_ (congrArg (fun t => G.map (vert t)) (diag_mapId_app Ψ i p)).symm
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [← G.map_comp, cc_id, G.map_id]
  e_comp {i j k} f g p := by
    have := isIso_map_cc hG (f ≫ g) p
    have := isIso_map_cc hG f p
    have := isIso_map_cc hG g ((Ψ.map f).toFunctor.obj p)
    change CategoryTheory.inv (G.map (cc (f ≫ g) p)) =
      G.map (vert (((diag Ψ).mapComp f g).hom.app p)) ≫
        CategoryTheory.inv (G.map (cc g ((Ψ.map f).toFunctor.obj p))) ≫
          CategoryTheory.inv (G.map (cc f p))
    refine Eq.trans ?_ (congrArg (fun t => G.map (vert t) ≫ _) (diag_mapComp_app Ψ f g p)).symm
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [← Category.assoc, ← G.map_comp, cc_comp, G.map_comp]
    simp

/-- A `PsCocone` as a functor on the Grothendieck construction. -/
def Diag.PsCocone.functor (N : (diag Ψ).PsCocone C) :
    Grothendieck Ψ ⥤ C where
  obj x := (N.G x.base).obj x.fiber
  map {x y} a := (N.e a.base).inv.app x.fiber ≫ (N.G y.base).map a.fiber
  map_id x := by
    have h := N.e_id x.base x.fiber
    rw [diag_mapId_app] at h
    exact (congrArg (_ ≫ ·) h.symm).trans ((N.e (𝟙 x.base)).inv_hom_id_app x.fiber)
  map_comp {x y z} a b := by
    have h := N.e_comp a.base b.base x.fiber
    have h₁ := N.G_map_e b.base a.fiber
    have h₂ : (N.G z.base).map (a ≫ b).fiber =
        (N.G z.base).map (((diag Ψ).mapComp a.base b.base).hom.app x.fiber) ≫
          (N.G z.base).map (((diag Ψ).T b.base).map a.fiber) ≫ (N.G z.base).map b.fiber := by
      rw [← Functor.map_comp, ← Functor.map_comp, diag_mapComp_app]
      rfl
    refine (Iso.inv_comp_eq ((N.e (a.base ≫ b.base)).app x.fiber)).2 ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) h.symm)
    rw [h₂]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [Iso.hom_inv_id_app_assoc, ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc]

theorem functor_map_cc (N : (diag Ψ).PsCocone C) {i j : K} (f : i ⟶ j) (p : Ψ.obj i) :
    N.functor.map (cc f p) = (N.e f).inv.app p :=
  (congrArg (_ ≫ ·) ((N.G j).map_id _)).trans (Category.comp_id _)

theorem functor_map_vert (N : (diag Ψ).PsCocone C) {i : K} {p q : Ψ.obj i} (h : p ⟶ q) :
    N.functor.map (vert h) = (N.G i).map h := by
  have h₁ := N.e_id i p
  rw [diag_mapId_app] at h₁
  refine (congrArg (_ ≫ ·) ((N.G i).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  exact (congrArg (_ ≫ ·) h₁.symm).trans ((N.e (𝟙 i)).inv_hom_id_app p)

theorem functor_isPseudoCoconeD (N : (diag Ψ).PsCocone C) [∀ i, (N.G i).IsLeftAdjoint] :
    IsPseudoCoconeD ShapeClass.colimits.{v} Ψ N.functor := by
  constructor
  · intro x y f hf
    exact IsIso.comp_isIso' ((N.e f.base).symm.app x.fiber).isIso_hom
      (Functor.map_isIso (N.G y.base) f.fiber)
  · intro k
    refine (isDFunctor_of_isLeftAdjoint (ψ := N.G k)).of_iso _ ?_
    exact NatIso.ofComponents (fun p => Iso.refl _) (fun h =>
      (Category.comp_id _).trans ((functor_map_vert N h).symm.trans (Category.id_comp _).symm))

theorem square_inv {a b a' b' : C} (s : a ≅ b) (s' : a' ≅ b') (α : a ⟶ a') (β : b ⟶ b') :
    s.hom ≫ β = α ≫ s'.hom ↔ s.inv ≫ α = β ≫ s'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact eq_comm

/-- A natural transformation between functors on the Grothendieck construction, from its components
on the fibres. -/
theorem naturality_of_cc_vert {F G : Grothendieck Ψ ⥤ C} (α : ∀ x, F.obj x ⟶ G.obj x)
    (h₁ : ∀ {i j : K} (f : i ⟶ j) (p : Ψ.obj i),
      F.map (cc f p) ≫ α _ = α ⟨i, p⟩ ≫ G.map (cc f p))
    (h₂ : ∀ {i : K} {p q : Ψ.obj i} (h : p ⟶ q),
      F.map (vert h) ≫ α ⟨i, q⟩ = α ⟨i, p⟩ ≫ G.map (vert h)) {x y : Grothendieck Ψ} (a : x ⟶ y) :
    F.map a ≫ α y = α x ≫ G.map a := by
  have e₁ : F.map a = F.map (cc a.base x.fiber) ≫ F.map (vert a.fiber) := by
    rw [← F.map_comp, cc_vert]
  have e₂ : G.map a = G.map (cc a.base x.fiber) ≫ G.map (vert a.fiber) := by
    rw [← G.map_comp, cc_vert]
  rw [e₁, e₂, Category.assoc, h₂ a.fiber, ← Category.assoc, h₁, Category.assoc]

variable [∀ k, IsLocallyPresentable.{v} (Ψ.obj k)]
  [hΨ : ∀ {i j : K} (f : i ⟶ j), (Ψ.map f).toFunctor.IsLeftAdjoint]

instance diag_isLeftAdjoint {i j : K} (f : i ⟶ j) : ((diag Ψ).T f).IsLeftAdjoint := hΨ f

instance diag_isLocallyPresentable (i : K) : IsLocallyPresentable.{v} ((diag Ψ).S i) :=
  inferInstanceAs (IsLocallyPresentable.{v} (Ψ.obj i))

instance coc_isLeftAdjoint (i : K) : ((diag Ψ).coc.G i).IsLeftAdjoint :=
  inferInstanceAs ((diag Ψ).inc i).IsLeftAdjoint

variable (Ψ) in
/-- The 2-limit of the right adjoints is the 2-colimit of `Ψ`. -/
theorem coc_functor_isBicolimitD :
    IsBicolimitD ShapeClass.colimits.{v} Ψ (diag Ψ).Lim (diag Ψ).coc.functor where
  hasDLimits := (hasDLimits_colimits_iff _).2 inferInstance
  isPseudoCocone := functor_isPseudoCoconeD _
  exists_lift C _ _ G' hG' := by
    have := (hasDLimits_colimits_iff C).1 inferInstance
    let N := psOf G' hG'.1
    have hN (i : K) : (N.G i).IsLeftAdjoint := (hG'.2 i).isLeftAdjoint
    obtain ⟨r, _, ζ, hζ⟩ := (diag Ψ).exists_lift N
    refine ⟨r, isDFunctor_of_isLeftAdjoint, ⟨NatIso.ofComponents
      (fun x => (ζ x.base).app x.fiber) (fun {x y} a => ?_)⟩⟩
    refine naturality_of_cc_vert (F := (diag Ψ).coc.functor ⋙ r)
      (fun x => (ζ x.base).hom.app x.fiber) (fun {i j} f p => ?_) (fun {i p q} h => ?_) a
    · refine (congrArg (fun t => r.map t ≫ _) (functor_map_cc _ f p)).trans ?_
      exact (square_inv (r.mapIso (((diag Ψ).incIso f).app p)) ((N.e f).app p) _ _).1 (hζ f p)
    · refine (congrArg (fun t => r.map t ≫ _) (functor_map_vert _ h)).trans ?_
      exact (ζ i).hom.naturality h
  bijective C _ _ r r' hr hr' := by
    have := (hasDLimits_colimits_iff C).1 inferInstance
    have := hr.isLeftAdjoint
    have := hr'.isLeftAdjoint
    constructor
    · intro τ τ' h
      exact Diag.hom_ext_of_inc (fun i p => congrArg (fun t => NatTrans.app t ⟨i, p⟩) h)
    · intro σ
      obtain ⟨τ, hτ⟩ := Diag.exists_hom_of_inc (d := diag Ψ) (r := r) (r' := r')
        (fun i =>
          { app := fun p => σ.app ⟨i, p⟩
            naturality := fun p q h => by
              have := σ.naturality (vert h)
              refine Eq.trans ?_ (this.trans ?_)
              · exact congrArg (fun t => r.map t ≫ _) (functor_map_vert (diag Ψ).coc h).symm
              · exact congrArg (fun t => _ ≫ r'.map t) (functor_map_vert (diag Ψ).coc h) })
        (fun {i j} f p => by
          refine (square_inv (r.mapIso (((diag Ψ).incIso f).app p))
            (r'.mapIso (((diag Ψ).incIso f).app p)) _ _).2 ?_
          refine Eq.trans ?_ ((σ.naturality (cc f p)).trans ?_)
          · exact congrArg (fun t => r.map t ≫ _) (functor_map_cc (diag Ψ).coc f p).symm
          · exact congrArg (fun t => _ ≫ r'.map t) (functor_map_cc (diag Ψ).coc f p))
      refine ⟨τ, ?_⟩
      ext x
      exact congrArg (fun t => NatTrans.app t x.fiber) (hτ x.base)

end Colimits

end

end Buffalo.RelativeLimits
