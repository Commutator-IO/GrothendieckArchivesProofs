/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart04e
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.WithTerminal.Cone
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: representability over a base, and projective limits

The representability of a Zariski sheaf on the schemes over `S` is local on `S`; as a consequence,
every projective limit of schemes affine over `S` exists in the schemes over `S`, and is affine
over `S`.

## Implementation notes

For a presheaf `F` on the schemes over `S`, the presheaf `totalPresheaf F` on all schemes sends `T`
to the pairs of a morphism `a : T ⟶ S` and a section of `F` over `(T, a)`. The representability of
`F` is that of `totalPresheaf F`, to which Mathlib's `Scheme.LocalRepresentability` applies.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`,
  7:43:08 and 10:02:27 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace Buffalo.AG.Part05

open Buffalo.AG.Part04 (zariskiOver coverObj coverMap coverMap_mem)

noncomputable section

variable {S : Scheme.{u}}

/-! ### The presheaf on schemes of a presheaf on schemes over `S` -/

section Total

variable (F : (Over S)ᵒᵖ ⥤ Type u)

theorem map_map {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj (op Z)) :
    F.map f.op (F.map g.op x) = F.map (f ≫ g).op x := by
  rw [op_comp, F.map_comp, types_comp_apply]

theorem map_congr {X Y : Over S} {f g : X ⟶ Y} (h : f.left = g.left) (x : F.obj (op Y)) :
    F.map f.op x = F.map g.op x := by
  rw [Over.OverMorphism.ext h]

/-- For an equality `a = b` of morphisms `T ⟶ S`, the morphism `(T, a) ⟶ (T, b)`. -/
def eqHom {T : Scheme.{u}} {a b : T ⟶ S} (h : a = b) : Over.mk a ⟶ Over.mk b :=
  Over.homMk (𝟙 T) (by simp [h])

@[simp]
theorem eqHom_left {T : Scheme.{u}} {a b : T ⟶ S} (h : a = b) : (eqHom h).left = 𝟙 T :=
  rfl

theorem map_eqHom_self {T : Scheme.{u}} (a : T ⟶ S) (x : F.obj (op (Over.mk a))) :
    F.map (eqHom (rfl : a = a)).op x = x := by
  have h : eqHom (rfl : a = a) = 𝟙 (Over.mk a) := Over.OverMorphism.ext rfl
  rw [h, op_id, F.map_id, types_id_apply]

/-- The pairs of a morphism `a : T ⟶ S` and of a section of `F` over `(T, a)`. -/
abbrev TotalObj (T : Scheme.{u}) : Type u := Σ a : T ⟶ S, F.obj (op (Over.mk a))

variable {F} in
theorem totalObj_ext {T : Scheme.{u}} {p q : TotalObj F T} (h : p.1 = q.1)
    (h' : p.2 = F.map (eqHom h).op q.2) : p = q := by
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  obtain rfl : a = b := h
  rw [map_eqHom_self] at h'
  exact congrArg (Sigma.mk a) h'

variable {F} in
theorem totalObj_snd {T : Scheme.{u}} {p q : TotalObj F T} (h : p = q) :
    p.2 = F.map (eqHom (congrArg Sigma.fst h)).op q.2 := by
  subst h
  exact (map_eqHom_self F _ _).symm

/-- The inverse image of a pair. -/
def totalMap {T T' : Scheme.{u}} (g : T' ⟶ T) (p : TotalObj F T) : TotalObj F T' :=
  ⟨g ≫ p.1, F.map (Over.homMk g rfl : Over.mk (g ≫ p.1) ⟶ Over.mk p.1).op p.2⟩

theorem totalMap_id {T : Scheme.{u}} (p : TotalObj F T) : totalMap F (𝟙 T) p = p :=
  totalObj_ext (Category.id_comp p.1) (map_congr F rfl p.2)

theorem totalMap_comp {T T' T'' : Scheme.{u}} (g : T' ⟶ T) (g' : T'' ⟶ T') (p : TotalObj F T) :
    totalMap F (g' ≫ g) p = totalMap F g' (totalMap F g p) := by
  refine totalObj_ext (Category.assoc g' g p.1) ?_
  refine Eq.trans ?_ (map_map F _ _ _).symm
  refine Eq.trans ?_ (map_map F _ _ _).symm
  exact map_congr F (Category.id_comp _).symm p.2

/-- The presheaf on schemes `T ↦ {(a, x) | a : T ⟶ S, x ∈ F(T, a)}`. -/
def totalPresheaf : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := TotalObj F T.unop
  map g := ↾totalMap F g.unop
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact totalMap_id F p
  map_comp g h := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact totalMap_comp F g.unop h.unop p

theorem totalPresheaf_map {T T' : Scheme.{u}} (g : T' ⟶ T) (p : TotalObj F T) :
    (totalPresheaf F).map g.op p = totalMap F g p :=
  rfl

/-- The projection of `totalPresheaf F` to the functor of points of `S`. -/
def totalProj : totalPresheaf F ⟶ yoneda.obj S where
  app _ := ↾fun p => p.1
  naturality _ _ _ := rfl

end Total

/-- The presheaf on schemes of a Zariski sheaf on the schemes over `S` is a Zariski sheaf. -/
theorem isSheaf_totalPresheaf (F : Sheaf (zariskiOver S) (Type u)) :
    Presheaf.IsSheaf Scheme.zariskiTopology.{u} (totalPresheaf F.obj) := by
  rw [isSheaf_iff_isSheaf_of_type,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange_of_small.{u}]
  intro T (𝒰 : T.OpenCover.{u})
  rw [Presieve.isSheafFor_arrows_iff_pullbacks]
  intro p hp
  have hp' (i j) : totalMap F.obj (pullback.fst (𝒰.f i) (𝒰.f j)) (p i) =
      totalMap F.obj (pullback.snd (𝒰.f i) (𝒰.f j)) (p j) := hp i j
  obtain ⟨a, ha⟩ : ∃ a : T ⟶ S, ∀ i, 𝒰.f i ≫ a = (p i).1 :=
    ⟨𝒰.glueMorphisms (fun i => (p i).1) fun i j => congrArg Sigma.fst (hp' i j),
      fun i => 𝒰.ι_glueMorphisms _ _ i⟩
  let y (i : 𝒰.I₀) : F.obj.obj (op (coverObj (Over.mk a) 𝒰 i)) :=
    F.obj.map (eqHom (ha i)).op (p i).2
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.property _ (coverMap_mem (Over.mk a) 𝒰)
  have hF' := (Presieve.isSheafFor_iff_generate _).2 hF
  rw [Presieve.isSheafFor_arrows_iff] at hF'
  obtain ⟨t, ht, ht'⟩ := hF' y (by
    intro i j Z gi gj h
    have hl : gi.left ≫ 𝒰.f i = gj.left ≫ 𝒰.f j := congrArg CommaMorphism.left h
    have hw : gi.left ≫ (p i).1 = Z.hom := by
      rw [← ha i]
      exact Over.w gi
    let l : Z ⟶ Over.mk (pullback.fst (𝒰.f i) (𝒰.f j) ≫ (p i).1) :=
      Over.homMk (pullback.lift gi.left gj.left hl) (by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (p i).1) (pullback.lift_fst _ _ hl)).trans hw))
    have h2 := congrArg (F.obj.map l.op) (totalObj_snd (hp' i j))
    refine (map_map F.obj gi _ _).trans (Eq.trans ?_ (h2.trans ?_))
    · refine Eq.trans ?_ (map_map F.obj l _ _).symm
      exact map_congr F.obj ((Category.comp_id _).trans (pullback.lift_fst _ _ hl).symm) _
    · refine (map_map F.obj l _ _).trans ((map_map F.obj _ _ _).trans ?_)
      refine Eq.trans ?_ (map_map F.obj gj _ _).symm
      refine map_congr F.obj ?_ _
      change (pullback.lift gi.left gj.left hl ≫ 𝟙 _) ≫ pullback.snd _ _ = gj.left ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id]
      exact pullback.lift_snd _ _ hl)
  refine ⟨⟨a, t⟩, fun i => ?_, ?_⟩
  · refine totalObj_ext (ha i) ((map_congr F.obj rfl t).trans (ht i))
  · rintro ⟨b, t₂⟩ hq
    have hq' (i) : totalMap F.obj (𝒰.f i) ⟨b, t₂⟩ = p i := hq i
    obtain rfl : b = a := 𝒰.hom_ext _ _ fun i =>
      (congrArg Sigma.fst (hq' i)).trans (ha i).symm
    refine congrArg (Sigma.mk b) (ht' t₂ fun i => ?_)
    exact (map_congr F.obj rfl t₂).trans (totalObj_snd (hq' i))

/-- If the presheaf on schemes of `F` is representable, so is `F`. -/
theorem isRepresentable_of_total (F : (Over S)ᵒᵖ ⥤ Type u)
    (h : (totalPresheaf F).IsRepresentable) : F.IsRepresentable := by
  obtain ⟨X, ⟨r⟩⟩ := h
  let ξ : TotalObj F X := r.homEquiv (𝟙 X)
  have hr {T : Scheme.{u}} (g : T ⟶ X) : r.homEquiv g = totalMap F g ξ := r.homEquiv_eq g
  have hb (Y : Over S) :
      Function.Bijective fun g : Y ⟶ Over.mk ξ.1 => F.map g.op ξ.2 := by
    obtain ⟨T, ⟨⟨⟩⟩, a⟩ := Y
    change Function.Bijective fun g : Over.mk a ⟶ Over.mk ξ.1 => F.map g.op ξ.2
    constructor
    · intro g g' hg
      have w : g.left ≫ ξ.1 = a := Over.w g
      have w' : g'.left ≫ ξ.1 = a := Over.w g'
      refine Over.OverMorphism.ext (r.homEquiv.injective ?_)
      rw [hr, hr]
      refine totalObj_ext (w.trans w'.symm) ?_
      have h1 := congrArg (F.map (eqHom w).op) hg
      refine Eq.trans ?_ ((h1.trans (map_map F _ _ _)).trans ?_)
      · refine Eq.trans ?_ (map_map F _ _ _).symm
        exact map_congr F (Category.id_comp _).symm _
      · refine Eq.trans ?_ (map_map F _ _ _).symm
        exact map_congr F rfl _
    · intro x
      have h1 : totalMap F (r.homEquiv.symm ⟨a, x⟩) ξ = ⟨a, x⟩ :=
        (hr _).symm.trans (r.homEquiv.apply_symm_apply _)
      have w : r.homEquiv.symm ⟨a, x⟩ ≫ ξ.1 = a := congrArg Sigma.fst h1
      refine ⟨Over.homMk (r.homEquiv.symm ⟨a, x⟩) w, ?_⟩
      refine Eq.trans ?_ (totalObj_snd h1.symm).symm
      refine Eq.trans ?_ (map_map F _ _ _).symm
      exact map_congr F (Category.id_comp _).symm _
  exact ⟨Over.mk ξ.1, ⟨{
    homEquiv := fun {Y} => Equiv.ofBijective _ (hb Y)
    homEquiv_comp := fun g g' => (map_map F g g' ξ.2).symm }⟩⟩

/-! ### Representability is local on the base -/

section Local

variable (F : (Over S)ᵒᵖ ⥤ Type u) {U : Scheme.{u}} (f : U ⟶ S) {Z : Over U}
  (r : ((Over.map f).op ⋙ F).RepresentableBy Z)

/-- The universal section of the restriction of `F` to the schemes over `U`. -/
def univSection : F.obj (op (Over.mk (Z.hom ≫ f))) :=
  r.homEquiv (𝟙 Z)

/-- The morphism from the scheme which represents `F` over `U`. -/
def localChart : yoneda.obj Z.left ⟶ totalPresheaf F where
  app T := ↾fun t => totalMap F t ⟨Z.hom ≫ f, univSection F f r⟩
  naturality T T' g := by
    ext t
    exact totalMap_comp F _ _ _

/-- `Z = U ×_S F`. -/
theorem isPullback_localChart :
    IsPullback (yoneda.map Z.hom) (localChart F f r) (yoneda.map f) (totalProj F) := by
  have hr {Y : Over U} (g : Y ⟶ Z) :
      r.homEquiv g = F.map ((Over.map f).map g).op (univSection F f r) := r.homEquiv_eq g
  refine IsPullback.of_forall_isPullback_app fun T => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext t
    exact (Category.assoc _ _ _)
  · intro (t : T.unop ⟶ Z.left) (t' : T.unop ⟶ Z.left) h
    have h1 : t ≫ Z.hom = t' ≫ Z.hom := h.1
    have h2 : totalMap F t ⟨Z.hom ≫ f, univSection F f r⟩ =
      totalMap F t' ⟨Z.hom ≫ f, univSection F f r⟩ := h.2
    let g : Over.mk (t ≫ Z.hom) ⟶ Z := Over.homMk t rfl
    let g' : Over.mk (t ≫ Z.hom) ⟶ Z := Over.homMk t' h1.symm
    have h3 : g = g' := by
      apply r.homEquiv.injective
      rw [hr, hr]
      have h4 := congrArg (F.map (eqHom (Category.assoc t Z.hom f)).op) (totalObj_snd h2)
      refine Eq.trans ?_ (h4.trans ?_)
      · refine Eq.trans ?_ (map_map F _ _ _).symm
        exact map_congr F (Category.id_comp _).symm _
      · refine (map_map F _ _ _).trans ((map_map F _ _ _).trans ?_)
        refine map_congr F ?_ _
        change (𝟙 _ ≫ 𝟙 _) ≫ t' = t'
        rw [Category.comp_id, Category.id_comp]
    exact congrArg CommaMorphism.left h3
  · intro (v : T.unop ⟶ U) (p : TotalObj F T.unop) h
    have h1 : v ≫ f = p.1 := h
    let g : Over.mk v ⟶ Z := r.homEquiv.symm (F.map (eqHom h1).op p.2)
    have h2 : F.map ((Over.map f).map g).op (univSection F f r) = F.map (eqHom h1).op p.2 :=
      (hr g).symm.trans (r.homEquiv.apply_symm_apply _)
    have w : g.left ≫ Z.hom = v := Over.w g
    refine ⟨g.left, w, ?_⟩
    have w' : g.left ≫ Z.hom ≫ f = v ≫ f := by rw [← Category.assoc, w]
    refine totalObj_ext (w'.trans h1) ?_
    have h3 := congrArg (F.map (eqHom w').op) h2
    refine Eq.trans ?_ (h3.trans ?_)
    · refine Eq.trans ?_ (map_map F _ _ _).symm
      exact map_congr F (Category.id_comp _).symm _
    · refine (map_map F _ _ _).trans ?_
      exact map_congr F (Category.id_comp _) _

end Local

/-- thSz9ZHDK9o-27788 (7:43:08) [prop] The representability of a sheaf is local on the base: let
`(S_i)` be an open covering of `S` and `F` a Zariski sheaf on the schemes over `S`; if the
restriction of `F` to the schemes over `S_i` is representable for all `i`, then `F` is. -/
@[buffalo "thSz9ZHDK9o-27788"]
theorem prop_27788_base (F : Sheaf (zariskiOver S) (Type u)) (𝒰 : S.OpenCover.{u})
    (h : ∀ i, ((Over.map (𝒰.f i)).op ⋙ F.obj).IsRepresentable) : F.obj.IsRepresentable := by
  choose Z hZ using fun i => (h i).has_representation
  let r i := (hZ i).some
  refine isRepresentable_of_total F.obj ?_
  let G : Sheaf Scheme.zariskiTopology.{u} (Type u) :=
    ⟨totalPresheaf F.obj, isSheaf_totalPresheaf F⟩
  let η (i : 𝒰.I₀) : yoneda.obj (Z i).left ⟶ G.obj := localChart F.obj (𝒰.f i) (r i)
  have hsq (i : 𝒰.I₀) := isPullback_localChart F.obj (𝒰.f i) (r i)
  have hopen (i : 𝒰.I₀) : IsOpenImmersion.presheaf (η i) := by
    have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda (C := Scheme.{u}))
      @IsOpenImmersion
    exact MorphismProperty.of_isPullback (hsq i)
      (MorphismProperty.relative_map (F := yoneda) (𝒰.map_prop i))
  have hsurj : Presheaf.IsLocallySurjective Scheme.zariskiTopology.{u} (Sigma.desc η) := by
    constructor
    intro T (p : TotalObj F.obj T)
    let 𝒱 := 𝒰.pullback₁ p.1
    refine Scheme.zariskiTopology.superset_covering ?_ (Scheme.Cover.mem_grothendieckTopology 𝒱)
    refine (Sieve.generate_le_iff _ _).2 ?_
    rintro V a ⟨i⟩
    have h1 := (hsq i).map ((evaluation _ _).obj (op (𝒱.X i)))
    have hc : pullback.snd p.1 (𝒰.f i) ≫ 𝒰.f i = pullback.fst p.1 (𝒰.f i) ≫ p.1 :=
      pullback.condition.symm
    obtain ⟨t, -, ht⟩ := Types.exists_of_isPullback h1 (pullback.snd p.1 (𝒰.f i))
      (totalMap F.obj (𝒱.f i) p) hc
    refine ⟨(Sigma.ι (fun i => yoneda.obj (Z i).left) i).app _ t, ?_⟩
    refine Eq.trans ?_ ht
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_comp_desc η i) (op (𝒱.X i))) t
  exact Scheme.LocalRepresentability.isRepresentable (F := G) hopen

/-! ### Projective limits of schemes affine over `S` -/

section Limits

variable {J : Type u} [SmallCategory J] (D : J ⥤ Over S)

/-- A projective system of affine schemes over an affine scheme has a limit, which is affine. -/
theorem exists_limit_of_isAffine [IsAffine S] (hD : ∀ j, IsAffine (D.obj j).left) :
    ∃ (c : Cone D) (_ : IsLimit c), IsAffine c.pt.left := by
  let K : WithTerminal J ⥤ Scheme.{u} := WithTerminal.liftFromOver.obj D
  have hK : ∀ x, IsAffine (K.obj x)
    | .star => inferInstanceAs (IsAffine S)
    | .of j => hD j
  let K' : WithTerminal J ⥤ AffineScheme.{u} :=
    { obj := fun x => have := hK x; AffineScheme.of (K.obj x)
      map := fun {x y} g => have := hK x; have := hK y; AffineScheme.ofHom (K.map g)
      map_id := fun x => AffineScheme.forgetToScheme.map_injective (K.map_id x)
      map_comp := fun g g' => AffineScheme.forgetToScheme.map_injective (K.map_comp g g') }
  let cK : Cone K := AffineScheme.forgetToScheme.mapCone (limit.cone K')
  let hcK : IsLimit cK := isLimitOfPreserves AffineScheme.forgetToScheme (limit.isLimit K')
  let c : Cone D := WithTerminal.coneEquiv.inverse.obj cK
  let e : WithTerminal.coneEquiv.functor.obj c ≅ cK := WithTerminal.coneEquiv.counitIso.app cK
  refine ⟨c, WithTerminal.isLimitEquiv (hcK.ofIsoLimit e.symm), ?_⟩
  have h1 : IsAffine cK.pt := inferInstanceAs (IsAffine (limit K').obj)
  let e' : c.pt.left ≅ cK.pt := (Cone.forget K).mapIso e
  exact .of_isIso e'.hom

set_option backward.isDefEq.respectTransparency.types false in
theorem isAffine_pullback {X Y : Scheme.{u}} (g : X ⟶ S) (f : Y ⟶ S) [IsAffine Y]
    (hg : IsAffineHom g) : IsAffine (pullback g f) :=
  have : IsAffineHom (pullback.snd g f) :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) g f hg
  isAffine_of_isAffineHom (pullback.snd g f)

/-- The restriction to the schemes over `U` of the projective limit of the functors of points of
the `D_j`, for `U` affine. -/
theorem isRepresentable_restrict [∀ j, IsAffineHom (D.obj j).hom] {U : Scheme.{u}} [IsAffine U]
    (f : U ⟶ S) {c : Cone (D ⋙ yoneda)} (hc : IsLimit c) :
    ((Over.map f).op ⋙ c.pt).IsRepresentable := by
  obtain ⟨c', hc', -⟩ := exists_limit_of_isAffine (D ⋙ Over.pullback f) fun j =>
    isAffine_pullback (D.obj j).hom f inferInstance
  let W := (Functor.whiskeringLeft (Over U)ᵒᵖ (Over S)ᵒᵖ (Type u)).obj (Over.map f).op
  let e : (D ⋙ Over.pullback f) ⋙ yoneda ≅ (D ⋙ yoneda) ⋙ W :=
    Functor.isoWhiskerLeft D (Over.mapPullbackAdj f).compYonedaIso
  let h1 : IsLimit (W.mapCone c) := isLimitOfPreserves W hc
  let h2 : IsLimit (yoneda.mapCone c') := isLimitOfPreserves yoneda hc'
  let i : yoneda.obj c'.pt ≅ W.obj c.pt := h2.conePointsIsoOfNatIso h1 e
  exact ⟨c'.pt, ⟨Functor.representableByEquiv.symm i⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- thSz9ZHDK9o-36147 (10:02:27) [prop] If the `X_i` are affine over `S` and form a diagram, their
projective limit exists in the schemes over `S` and is affine over `S`. (That its algebra is the
inductive limit of those of the `X_i` is `prop_36147_colimit`.) -/
@[buffalo "thSz9ZHDK9o-36147"]
theorem prop_36147_exists [∀ j, IsAffineHom (D.obj j).hom] :
    ∃ (c : Cone D) (_ : IsLimit c), IsAffineHom c.pt.hom := by
  let c₀ : Cone (D ⋙ (zariskiOver S).yoneda) := limit.cone _
  let G : Sheaf (zariskiOver S) (Type u) := c₀.pt
  let cG : Cone (D ⋙ yoneda) := (sheafToPresheaf (zariskiOver S) (Type u)).mapCone c₀
  let hG : IsLimit cG := isLimitOfPreserves (sheafToPresheaf (zariskiOver S) (Type u))
    (limit.isLimit (D ⋙ (zariskiOver S).yoneda))
  have hrep : G.obj.IsRepresentable := prop_27788_base G S.affineCover fun i =>
    isRepresentable_restrict D (S.affineCover.f i) hG
  obtain ⟨L, ⟨r⟩⟩ := hrep
  let e : yoneda.obj L ≅ cG.pt := Functor.representableByEquiv r
  let c : Cone D :=
    { pt := L
      π :=
        { app := fun j => yoneda.preimage (e.hom ≫ cG.π.app j)
          naturality := fun j j' g => yoneda.map_injective (by
            have h := cG.w g
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              Functor.map_comp, Functor.map_preimage, Category.assoc]
            exact congrArg (e.hom ≫ ·) h.symm) } }
  let hc : IsLimit c := isLimitOfReflects yoneda (hG.ofIsoLimit (Cone.ext e.symm fun j => by
    change cG.π.app j = e.inv ≫ yoneda.map (yoneda.preimage (e.hom ≫ cG.π.app j))
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]))
  refine ⟨c, hc, ?_⟩
  refine (HasAffineProperty.iff_of_openCover (P := @IsAffineHom) S.affineCover).2 fun i => ?_
  let f := S.affineCover.f i
  obtain ⟨c', hc', ha⟩ := exists_limit_of_isAffine (D ⋙ Over.pullback f) fun j =>
    isAffine_pullback (D.obj j).hom f inferInstance
  have : PreservesLimits (Over.pullback f) := (Over.mapPullbackAdj f).rightAdjoint_preservesLimits
  let e' : (Over.pullback f).obj L ≅ c'.pt :=
    (isLimitOfPreserves (Over.pullback f) hc).conePointUniqueUpToIso hc'
  have : IsAffine ((Over.forget _).obj c'.pt) := ha
  exact IsAffine.of_isIso ((Over.forget _).mapIso e').hom

end Limits

end

end Buffalo.AG.Part05
