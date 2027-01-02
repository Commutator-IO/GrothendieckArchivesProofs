/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Localization.Construction
import Grothendieck.Attr

/-!
# Folder 157-1 (*Les Dérivateurs*, chapitre I): prederivators and the axioms Der 1 – Der 4

Issue #414, step 4. Pages are the archivists' numbering of folder 157-1 (the Montpellier PDF
page minus one).

* p. 6–7: a *dérivateur* on a sub-2-category `Dia` of `Cat` is a 2-functor contravariant on
  `Dia`, strict « pour simplifier », to `Cat`: for `f : I → J` a functor
  `f* : 𝔻(J) → 𝔻(I)`, for `u : f ⇒ g` a morphism `u* : g* ⇒ f*` (the page draws it from `g*`
  to `f*`, and writes `(vu)* = u* v*`), with `(gf)* = f* g*`, `id* = id`.
  Here: `Prederivator`, with `Dia` the whole 2-category of small categories (« Ça peut être
  tout Cat »). The coefficients are presheaves (p. 3: `A(I) = Hom(I°, A)`), which is why the
  2-functor reverses the 2-cells as well as the 1-cells.
* p. 35: the prederivator `𝔻_ℳ` of a category `ℳ` (`Σ = ∅`), `I ↦ Hom(I°, ℳ)`:
  `Prederivator.ofCategory`.
* pp. 36–39: the axioms in the form the folder settles on first:
  - `Der1` (p. 36, « premier axiome de localisation »): `𝔻(I ⊔ J) → 𝔻(I) × 𝔻(J)` is an
    equivalence and `𝔻(∅)` is the final category;
  - `Der2` (p. 36, « deuxième axiome »): `𝔻(I) → Hom(I°, 𝔻(e))` is conservative, in the form
    of p. 13: a morphism is invertible as soon as its fibres are;
  - `Der3g`, `Der3d` (p. 37): each `f*` has a right adjoint `f_*`, resp. a left adjoint `f_!`;
  - `Der4g` (p. 39, « Der 5 » corrected to « Der 4 »): for `f : X → Y` and `y ∈ Y`, the base
    change morphism `f_*(F)_y → Γ(X_{/y}, F|X_{/y})` is invertible; `Der4d` is its dual
    (p. 37: « la mention (g) ou (d) … »).
  A *dérivateur à gauche* (p. 37) satisfies Der 1, Der 2 and the axioms (g):
  `IsLeftDerivator`; dually `IsRightDerivator`, and `IsDerivator` for both.
* `ofCategory_der2`: `𝔻_ℳ` satisfies Der 2.
* pp. 14, 35: for a category with equivalences `(ℳ, Σ)`, `𝔻_{ℳ,Σ}(I) = ℳ(I)Σ_I⁻¹` with `Σ_I`
  the fibrewise equivalences (`sigmaI`), its inverse images `locMap` and 2-cells `locMap₂`, with
  `id* = id`, `(gf)* = f* g*` strictly (`locMap_id`, `locMap_comp`) and `(vu)* = u* v*`,
  `id* = id` on 2-cells (`locMap₂_comp`, `locMap₂_id`), and the compatibility with horizontal
  composition (`locMap₂_hcomp`); together they make `𝔻_{ℳ,Σ}` a `Prederivator`
  (`ofLocalization`).

Later pages renumber the axioms (p. 60: « Je vais renuméroter les 4 axiomes » — Der 3 becomes
the asphericity axiom, Der 4 the adjoints, Der 5 the fibres); this file keeps the numbering of
pp. 36–39, which is also the one used since in the literature.

## Implementation notes

`X_{/y}` is `CostructuredArrow f y` (objects `x` with `f x → y`): with presheaf coefficients
the fibre of `f_*` at `y` is a limit over these. The base change morphism is the mate
(`mateEquiv`) of the 2-cell of the square `X_{/y} → X → Y`, `X_{/y} → e → Y`; the axioms are
stated for any choice of the adjoints.

## References

* A. Grothendieck, *Les Dérivateurs*, folder 157-1, pp. 6–7, 13, 35–39.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Functor

universe w' w u

/-- A **prederivator** (folder 157-1, pp. 6–7): a strict 2-functor from small categories to
categories, contravariant on functors and on natural transformations. -/
structure Prederivator where
  /-- The category `𝔻(I)` of coefficients over `I`. -/
  obj : ∀ (I : Type u) [SmallCategory I], Type w
  /-- `𝔻(I)` is a category. -/
  category : ∀ (I : Type u) [SmallCategory I], Category.{w'} (obj I)
  /-- The inverse image `f* : 𝔻(J) → 𝔻(I)` of `f : I → J`. -/
  map : ∀ {I J : Type u} [SmallCategory I] [SmallCategory J], (I ⥤ J) → (obj J ⥤ obj I)
  /-- The morphism `u* : g* ⇒ f*` of `u : f ⇒ g`. -/
  map₂ : ∀ {I J : Type u} [SmallCategory I] [SmallCategory J] {f g : I ⥤ J},
    (f ⟶ g) → (map g ⟶ map f)
  map_id : ∀ (I : Type u) [SmallCategory I], map (𝟭 I) = 𝟭 (obj I)
  map_comp : ∀ {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]
    (f : I ⥤ J) (g : J ⥤ K), map (f ⋙ g) = map g ⋙ map f
  map₂_id : ∀ {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J),
    map₂ (𝟙 f) = 𝟙 (map f)
  map₂_comp : ∀ {I J : Type u} [SmallCategory I] [SmallCategory J] {f g h : I ⥤ J}
    (u : f ⟶ g) (v : g ⟶ h), map₂ (u ≫ v) = map₂ v ≫ map₂ u
  map₂_hcomp : ∀ {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]
    {f f' : I ⥤ J} {g g' : J ⥤ K} (u : f ⟶ f') (v : g ⟶ g'),
    map₂ (u ◫ v) = eqToHom (map_comp f' g') ≫ (map₂ v ◫ map₂ u) ≫ eqToHom (map_comp f g).symm

attribute [instance] Prederivator.category

namespace Prederivator

variable (D : Prederivator.{w', w, u})

/-- The punctual category `e`. -/
abbrev Pt : Type u := Discrete PUnit.{u + 1}

/-- The fibre functor `F ↦ F_i = i* F`, for `i : e → I`. -/
abbrev fibre {I : Type u} [SmallCategory I] (i : I) : D.obj I ⥤ D.obj Pt :=
  D.map (fromPUnit i)

/-- **Der 1** (p. 36): `𝔻(I ⊔ J) → 𝔻(I) × 𝔻(J)` is an equivalence, and `𝔻(∅)` is the final
category. -/
@[montpellier "157-1, 36"]
def Der1 : Prop :=
  (∀ (I J : Type u) [SmallCategory I] [SmallCategory J],
    (Functor.prod' (D.map (Sum.inl_ I J)) (D.map (Sum.inr_ I J))).IsEquivalence) ∧
    (Functor.star.{0} (D.obj (Discrete PEmpty.{u + 1}))).IsEquivalence

/-- **Der 2** (p. 36, in the form of p. 13): for every `I`, a morphism `F → G` of `𝔻(I)` is
invertible as soon as every `F_i → G_i` is: `𝔻(I) → Hom(I°, 𝔻(e))` is conservative. -/
@[montpellier "157-1, 13, 36"]
def Der2 : Prop :=
  ∀ (I : Type u) [SmallCategory I] {F G : D.obj I} (φ : F ⟶ G),
    (∀ i : I, IsIso ((D.fibre i).map φ)) → IsIso φ

/-- **Der 3 (g)** (p. 37): every inverse image `f*` has a right adjoint `f_*`. -/
@[montpellier "157-1, 37"]
def Der3g : Prop :=
  ∀ {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J), (D.map f).IsLeftAdjoint

/-- **Der 3 (d)** (p. 37): every inverse image `f*` has a left adjoint `f_!`. -/
@[montpellier "157-1, 37"]
def Der3d : Prop :=
  ∀ {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J), (D.map f).IsRightAdjoint

section BaseChange

variable {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y) (y : Y)

/-- The 2-cell `q ⋙ f ⇒ f' ⋙ p` of the square `X_{/y} → X → Y`, `X_{/y} → e → Y`. -/
def overCell : CostructuredArrow.proj f y ⋙ f ⟶ Functor.star _ ⋙ fromPUnit y where
  app c := c.hom
  naturality c c' φ := by simp

/-- The 2-cell `f' ⋙ p ⇒ q ⋙ f` of the square `y\X → X → Y`, `y\X → e → Y`. -/
def underCell : Functor.star _ ⋙ fromPUnit y ⟶ StructuredArrow.proj y f ⋙ f where
  app c := c.hom
  naturality c c' φ := by simp

/-- The square `p* ⋙ f'* ⇒ f* ⋙ q*` of inverse images, for `X_{/y}`. -/
def overSquare :
    TwoSquare (D.map (fromPUnit y)) (D.map f) (D.map (Functor.star (CostructuredArrow f y)))
      (D.map (CostructuredArrow.proj f y)) :=
  eqToHom (D.map_comp _ _).symm ≫ D.map₂ (overCell f y) ≫ eqToHom (D.map_comp _ _)

/-- The square `f* ⋙ q* ⇒ p* ⋙ f'*` of inverse images, for `y\X`. -/
def underSquare :
    TwoSquare (D.map f) (D.map (fromPUnit y)) (D.map (StructuredArrow.proj y f))
      (D.map (Functor.star (StructuredArrow y f))) :=
  eqToHom (D.map_comp _ _).symm ≫ D.map₂ (underCell f y) ≫ eqToHom (D.map_comp _ _)

end BaseChange

/-- **Der 4 (g)** (p. 39): for `f : X → Y` and `y ∈ Y`, the base change morphism
`p* f_* F → f'_* q* F`, i.e. `f_*(F)_y → Γ(X_{/y}, q* F)`, is invertible (for any choice of the
right adjoints). -/
@[montpellier "157-1, 39"]
def Der4g : Prop :=
  ∀ {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y) (y : Y)
    {R : D.obj X ⥤ D.obj Y} (adj : D.map f ⊣ R)
    {R' : D.obj (CostructuredArrow f y) ⥤ D.obj Pt}
    (adj' : D.map (Functor.star (CostructuredArrow f y)) ⊣ R'),
    IsIso (mateEquiv adj adj' (D.overSquare f y))

/-- **Der 4 (d)**, the dual of Der 4 (g) (p. 37): the base change morphism
`f'_! q* F → p* f_! F`, i.e. `H(y\X, q* F) → f_!(F)_y`, is invertible. -/
@[montpellier "157-1, 37, 39"]
def Der4d : Prop :=
  ∀ {X Y : Type u} [SmallCategory X] [SmallCategory Y] (f : X ⥤ Y) (y : Y)
    {L : D.obj X ⥤ D.obj Y} (adj : L ⊣ D.map f)
    {L' : D.obj (StructuredArrow y f) ⥤ D.obj Pt}
    (adj' : L' ⊣ D.map (Functor.star (StructuredArrow y f))),
    IsIso ((mateEquiv adj adj').symm (D.underSquare f y))

/-- A **dérivateur à gauche** (p. 37): Der 1, Der 2 and the axioms (g). -/
@[montpellier "157-1, 37"]
def IsLeftDerivator : Prop := D.Der1 ∧ D.Der2 ∧ D.Der3g ∧ D.Der4g

/-- A **dérivateur à droite**: Der 1, Der 2 and the axioms (d). -/
@[montpellier "157-1, 37"]
def IsRightDerivator : Prop := D.Der1 ∧ D.Der2 ∧ D.Der3d ∧ D.Der4d

/-- A **dérivateur**: both. -/
def IsDerivator : Prop := D.IsLeftDerivator ∧ D.IsRightDerivator

/-! ## The prederivator of a category (p. 35, `Σ = ∅`) -/

section OfCategory

variable (M : Type w) [Category.{w'} M]

/-- **`𝔻_ℳ`** (p. 35): `I ↦ Hom(I°, ℳ)`, `f* = − ∘ f°`, `u* = − ∘ u°`. -/
@[montpellier "157-1, 35"]
def ofCategory : Prederivator.{max u w', max u w w', u} where
  obj I _ := Iᵒᵖ ⥤ M
  category _ _ := inferInstance
  map f := (whiskeringLeft _ _ M).obj f.op
  map₂ u := (whiskeringLeft _ _ M).map (NatTrans.op u)
  map_id _ _ := rfl
  map_comp _ _ := rfl
  map₂_id _ := by ext; simp
  map₂_comp _ _ := by ext; simp
  map₂_hcomp u v := by
    ext F i
    simp [NatTrans.hcomp_app]

/-- `𝔻_ℳ` satisfies **Der 2**: a morphism of presheaves is invertible as soon as it is
invertible at every object. -/
@[montpellier "157-1, 36"]
theorem ofCategory_der2 : (ofCategory M : Prederivator.{max u w', max u w w', u}).Der2 := by
  intro I _ F G φ h
  have h' : ∀ i : Iᵒᵖ, IsIso (φ.app i) := fun i => by
    obtain ⟨ψ, hψ₁, hψ₂⟩ := (h i.unop).out
    exact ⟨⟨ψ.app (Opposite.op ⟨⟨⟩⟩), congrArg (fun t => t.app (Opposite.op ⟨⟨⟩⟩)) hψ₁,
      congrArg (fun t => t.app (Opposite.op ⟨⟨⟩⟩)) hψ₂⟩⟩
  exact NatIso.isIso_of_isIso_app φ

end OfCategory

/-! ## The category with equivalences `(ℳ, Σ)` (pp. 14, 35) -/

/-- The morphism `f : X' ⟶ Y'` read between `X` and `Y`, along equalities of objects. -/
def conj {D : Type*} [Category* D] {X X' Y Y' : D} (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
    X ⟶ Y :=
  eqToHom hX ≫ f ≫ eqToHom hY.symm

section Conj

variable {D E : Type*} [Category* D] [Category* E] {X X' X'' Y Y' Y'' Z Z' : D}

theorem conj_id (hX : X = X') : conj hX hX (𝟙 X') = 𝟙 X := by
  subst hX; simp [conj]

theorem conj_comp_conj (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (f : X' ⟶ Y') (g : Y' ⟶ Z') :
    conj hX hY f ≫ conj hY hZ g = conj hX hZ (f ≫ g) := by
  subst hX hY hZ; simp [conj]

theorem conj_conj (hX : X = X') (hY : Y = Y') (hX' : X' = X'') (hY' : Y' = Y'') (f : X'' ⟶ Y'') :
    conj hX hY (conj hX' hY' f) = conj (hX.trans hX') (hY.trans hY') f := by
  subst hX hY hX' hY'; simp [conj]

theorem eqToHom_comp_conj_comp {W T : D} (e : W = X) (e' : Y = T) (hX : X = X') (hY : Y = Y')
    (f : X' ⟶ Y') : eqToHom e ≫ conj hX hY f ≫ eqToHom e' =
      conj (e.trans hX) (e'.symm.trans hY) f := by
  subst hX hY e e'; simp [conj]

theorem map_conj (F : D ⥤ E) (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
    F.map (conj hX hY f) = conj (congrArg F.obj hX) (congrArg F.obj hY) (F.map f) := by
  subst hX hY; simp [conj]

theorem app_eq_conj {F F' : D ⥤ E} (α : F ⟶ F') (h : X = Y) :
    α.app X = conj (congrArg F.obj h) (congrArg F'.obj h) (α.app Y) := by
  subst h; simp [conj]

theorem isIso_conj_iff (hX : X = X') (hY : Y = Y') (f : X' ⟶ Y') :
    IsIso (conj hX hY f) ↔ IsIso f := by
  subst hX hY; simp [conj]

end Conj

section OfLocalization

open Localization.Construction

variable {M : Type w} [Category.{w'} M] (W : MorphismProperty M)

/-- The equivalences of `ℳ(I) = Hom(I°, ℳ)`: the morphisms that are in `Σ` fibre by fibre
(p. 14: `Σ_I`). -/
abbrev sigmaI (I : Type u) [SmallCategory I] : MorphismProperty (Iᵒᵖ ⥤ M) :=
  W.functorCategory Iᵒᵖ

/-- `f* : ℳ(J) → ℳ(I)` takes `Σ_J` into `Σ_I`. -/
theorem sigmaI_isInvertedBy {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J) :
    (sigmaI W J).IsInvertedBy ((whiskeringLeft _ _ M).obj f.op ⋙ (sigmaI W I).Q) :=
  fun _ _ _ hφ => MorphismProperty.Q_inverts _ _ fun i => hφ (f.op.obj i)

/-- The inverse image `f* : 𝔻_{ℳ,Σ}(J) → 𝔻_{ℳ,Σ}(I)` on `𝔻_{ℳ,Σ}(I) = ℳ(I)Σ_I⁻¹` (p. 14). -/
@[montpellier "157-1, 14"]
noncomputable def locMap {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J) :
    (sigmaI W J).Localization ⥤ (sigmaI W I).Localization :=
  lift _ (sigmaI_isInvertedBy W f)

theorem locMap_fac {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J) :
    (sigmaI W J).Q ⋙ locMap W f = (whiskeringLeft _ _ M).obj f.op ⋙ (sigmaI W I).Q :=
  fac _ _

/-- `id* = id` (p. 15: « dépend de `I` de façon fonctorielle contravariante »). -/
theorem locMap_id (I : Type u) [SmallCategory I] : locMap W (𝟭 I) = 𝟭 _ :=
  uniq _ _ (by rw [locMap_fac]; rfl)

/-- `(gf)* = f* g*`, strictly. -/
theorem locMap_comp {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]
    (f : I ⥤ J) (g : J ⥤ K) : locMap W (f ⋙ g) = locMap W g ⋙ locMap W f :=
  uniq _ _ (by
    rw [locMap_fac, ← Functor.assoc, locMap_fac, Functor.assoc, locMap_fac]
    rfl)

/-- The morphism `u* : g* ⇒ f*` of `u : f ⇒ g` (p. 15: « et même de façon 2-fonctorielle »). -/
noncomputable def locMap₂ {I J : Type u} [SmallCategory I] [SmallCategory J] {f g : I ⥤ J}
    (u : f ⟶ g) : locMap W g ⟶ locMap W f :=
  natTransExtension (eqToHom (locMap_fac W g) ≫
    whiskerRight ((whiskeringLeft _ _ M).map (NatTrans.op u)) (sigmaI W I).Q ≫
    eqToHom (locMap_fac W f).symm)

theorem locMap₂_id {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J) :
    locMap₂ W (𝟙 f) = 𝟙 _ := by
  refine natTrans_hcomp_injective ?_
  ext F
  simp [locMap₂]

/-- `(vu)* = u* v*`. -/
theorem locMap₂_comp {I J : Type u} [SmallCategory I] [SmallCategory J] {f g h : I ⥤ J}
    (u : f ⟶ g) (v : g ⟶ h) : locMap₂ W (u ≫ v) = locMap₂ W v ≫ locMap₂ W u := by
  refine natTrans_hcomp_injective ?_
  ext F
  simp [locMap₂]

/-- `f*` on an object of `ℳ(J)`. -/
theorem locMap_obj_Q {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J)
    (F : Jᵒᵖ ⥤ M) : (locMap W f).obj ((sigmaI W J).Q.obj F) = (sigmaI W I).Q.obj (f.op ⋙ F) :=
  Functor.congr_obj (locMap_fac W f) F

/-- `f*` on the image of a morphism of `ℳ(J)`. -/
theorem locMap_map_Q {I J : Type u} [SmallCategory I] [SmallCategory J] (f : I ⥤ J)
    {F G : Jᵒᵖ ⥤ M} (φ : F ⟶ G) :
    (locMap W f).map ((sigmaI W J).Q.map φ) =
      conj (locMap_obj_Q W f F) (locMap_obj_Q W f G)
        ((sigmaI W I).Q.map (whiskerLeft f.op φ)) :=
  Functor.congr_hom (locMap_fac W f) φ

/-- `u*` at an object of `ℳ(J)`. -/
theorem locMap₂_app_Q {I J : Type u} [SmallCategory I] [SmallCategory J] {f g : I ⥤ J}
    (u : f ⟶ g) (F : Jᵒᵖ ⥤ M) :
    (locMap₂ W u).app ((sigmaI W J).Q.obj F) =
      conj (locMap_obj_Q W g F) (locMap_obj_Q W f F)
        ((sigmaI W I).Q.map (((whiskeringLeft _ _ M).map (NatTrans.op u)).app F)) := by
  refine (NatTrans.congr_app (whiskerLeft_natTransExtension (eqToHom (locMap_fac W g) ≫
    whiskerRight ((whiskeringLeft _ _ M).map (NatTrans.op u)) (sigmaI W I).Q ≫
    eqToHom (locMap_fac W f).symm)) F).trans ?_
  simp only [NatTrans.comp_app, eqToHom_app, whiskerRight_app]
  rfl

/-- Compatibility of `u ↦ u*` with horizontal composition. -/
theorem locMap₂_hcomp {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]
    {f f' : I ⥤ J} {g g' : J ⥤ K} (u : f ⟶ f') (v : g ⟶ g') :
    locMap₂ W (u ◫ v) = eqToHom (locMap_comp W f' g') ≫ (locMap₂ W v ◫ locMap₂ W u) ≫
      eqToHom (locMap_comp W f g).symm := by
  refine natTrans_hcomp_injective ?_
  ext F
  have h₁ := (app_eq_conj (locMap₂ W u) (locMap_obj_Q W g' F)).trans
    ((congrArg (conj _ _) (locMap₂_app_Q W u (g'.op ⋙ F))).trans (conj_conj _ _ _ _ _))
  have h₂ := (congrArg (locMap W f).map (locMap₂_app_Q W v F)).trans
    ((map_conj (locMap W f) _ _ _).trans
      ((congrArg (conj _ _) (locMap_map_Q W f _)).trans (conj_conj _ _ _ _ _)))
  simp only [NatTrans.hcomp_app, NatTrans.id_app, Functor.map_id,
    NatTrans.comp_app, eqToHom_app, Category.comp_id]
  refine (locMap₂_app_Q W (u ◫ v) F).trans (Eq.trans ?_ (congrArg (fun t => eqToHom _ ≫ t ≫
    eqToHom _) ((congrArg₂ (· ≫ ·) h₁ h₂).trans (conj_comp_conj _ _ _ _ _))).symm)
  refine Eq.trans ?_ (eqToHom_comp_conj_comp _ _ _ _ _).symm
  refine congrArg (conj _ _) (Eq.trans ?_ ((sigmaI W I).Q.map_comp _ _))
  refine congrArg (sigmaI W I).Q.map (NatTrans.ext (funext fun i => ?_))
  rw [whiskeringLeft_map_app_app, NatTrans.op_app, NatTrans.hcomp_app, op_comp]
  exact F.map_comp _ _

/-- The prederivator `𝔻_{ℳ,Σ}` : `I ↦ ℳ(I)Σ_I⁻¹` (p. 14), strictly 2-functorial. -/
@[montpellier "157-1, 14"]
noncomputable def ofLocalization : Prederivator.{_, _, u} where
  obj I _ := (sigmaI W I).Localization
  category _ _ := inferInstance
  map f := locMap W f
  map₂ u := locMap₂ W u
  map_id I _ := locMap_id W I
  map_comp f g := locMap_comp W f g
  map₂_id f := locMap₂_id W f
  map₂_comp u v := locMap₂_comp W u v
  map₂_hcomp u v := locMap₂_hcomp W u v

end OfLocalization

end Prederivator

end Grothendieck.Folder157
