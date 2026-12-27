/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_01498Elements

/-!
# Alderliefste, hexagon:2612.01498, Theorem 6.3: composition of strict and of total functors

*Grothendieck's total presheaves can have nontotal categories of elements, and totally dwyérienne
sieves compose*, Alderliefste (AI-produced research programme; not checked by a human),
hexagon:2612.01498, version 1 (https://hexagonmath.org/2612.01498v1). It bears on *Les
Dérivateurs*, chapter XII, V.2.3 and V.2.4.

Theorem 6.3 is proved for every basic localizer `W` (`IsBasicLocalizer`), except its last
assertion. The proof is the paper's: a category `Z` with `P` and `Y` as disjoint full
subcategories, and the elements of `p_! Y(f(-), y)` as arrows from `P` to `Y`.

## Main results

* `IsTotal.pullback`: if `f` is strictly `W`-aspherical and `H` is total, `f^* H` is total.
* `IsStrict.comp`: strictly `W`-aspherical functors compose.
* `IsTotalFunctor.isStrict`: a totally `W`-aspherical functor is strictly `W`-aspherical.
* `IsTotalFunctor.comp`: totally `W`-aspherical functors compose.
* `IsTotalCat.of_functor`: the source of a totally `W`-aspherical functor to a total category is
  total.

## What is not checked

* The last assertion of Theorem 6.3, on the Grothendieck construction of `D : B → Cat`.
* Theorems 1.1, 1.2, 3.1, 4.1 and 5.1 of the paper, on weak homotopy equivalences. The files
  `Alderliefste2612_01498Examples`, `Gluing` and `Sieves` have parts of § 2, § 4 and Corollary 6.4.
-/

@[expose] public section

universe u

namespace Literature.Alderliefste2612_01498

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open Literature.PursuingStacks

variable {W : MorphismProperty Cat.{u, u}}

section Collage

variable {X Y P : Type u} [SmallCategory X] [SmallCategory Y] [SmallCategory P]

/-- The functor `X/Y(f(-), y) → X → P`. -/
abbrev slicePt (f : X ⥤ Y) (p : X ⥤ P) (y : Y) : El (f.op ⋙ yoneda.obj y) ⥤ P := El.proj _ ⋙ p

/-- The arrow `(x, b : f(x) → y, a : s → p(x))`. -/
def gen (f : X ⥤ Y) (p : X ⥤ P) {y : Y} {s : P} (x : X) (b : f.obj x ⟶ y) (a : s ⟶ p.obj x) :
    Gen (slicePt f p y) s := ⟨⟨x, b⟩, a⟩

/-- The category `Z` of the proof: `P` and `Y` side by side, with the elements of `p_! Y(f(-), y)`
over `s` as the arrows from `s ∈ P` to `y ∈ Y`. -/
inductive Col (f : X ⥤ Y) (p : X ⥤ P) : Type u
  /-- an object of `P` -/
  | base (s : P) : Col f p
  /-- an object of `Y` -/
  | top (y : Y) : Col f p

variable (f : X ⥤ Y) (p : X ⥤ P)

namespace Col

/-- The arrows of `Z`. -/
def Hom : Col f p → Col f p → Type u
  | base s, base s' => s ⟶ s'
  | base s, top y => Quot (Step (slicePt f p y) s)
  | top _, base _ => PEmpty
  | top y, top y' => y ⟶ y'

variable {f p}

/-- Composition of `(x, b, a)` with an arrow `y → y'`. -/
def postGen {y y' : Y} (g : y ⟶ y') {s : P} (x : Gen (slicePt f p y) s) :
    Gen (slicePt f p y') s :=
  gen f p x.fst.pt ((x.fst.elt : f.obj x.fst.pt ⟶ y) ≫ g) x.snd

lemma step_post {y y' : Y} (g : y ⟶ y') {s : P} {x x' : Gen (slicePt f p y) s}
    (h : Step _ s x x') : Step _ s (postGen g x) (postGen g x') := by
  obtain ⟨m, hm⟩ := h
  refine ⟨⟨m.base, ?_⟩, hm⟩
  have h1 : f.map m.base ≫ (x'.fst.elt : f.obj x'.fst.pt ⟶ y) = x.fst.elt := m.map_elt
  change f.map m.base ≫ (x'.fst.elt : f.obj x'.fst.pt ⟶ y) ≫ g = (x.fst.elt : f.obj _ ⟶ y) ≫ g
  rw [← h1, Category.assoc]

/-- The composition of `Z`. -/
def comp : ∀ {a b c : Col f p}, Hom f p a b → Hom f p b c → Hom f p a c
  | base _, base _, base _, g, h => (show _ ⟶ _ from g) ≫ h
  | base _, base _, top _, g, h => Quot.map (Gen.pre g) (fun _ _ k => k.pre g) h
  | base _, top _, top _, g, h => Quot.map (postGen h) (fun _ _ k => step_post h k) g
  | top _, top _, top _, g, h => (show _ ⟶ _ from g) ≫ h
  | base _, top _, base _, _, h => h.elim
  | top _, base _, _, g, _ => g.elim
  | top _, top _, base _, _, h => h.elim

/-- The identities of `Z`. -/
def id : ∀ a : Col f p, Hom f p a a
  | base s => 𝟙 s
  | top y => 𝟙 y

instance : SmallCategory (Col f p) where
  Hom := Hom f p
  id := id
  comp := comp
  id_comp := by
    rintro (s | y) (s' | y') g
    · exact Category.id_comp (show s ⟶ s' from g)
    · obtain ⟨x⟩ := g
      exact congrArg (Quot.mk _) (by simp [Gen.pre, id])
    · exact g.elim
    · exact Category.id_comp (show y ⟶ y' from g)
  comp_id := by
    rintro (s | y) (s' | y') g
    · exact Category.comp_id (show s ⟶ s' from g)
    · obtain ⟨x⟩ := g
      exact congrArg (fun e => Quot.mk _ (gen f p x.fst.pt e x.snd))
        (Category.comp_id (show f.obj x.fst.pt ⟶ y' from x.fst.elt))
    · exact g.elim
    · exact Category.comp_id (show y ⟶ y' from g)
  assoc := by
    rintro (a | a) (b | b) (c | c) (d | d) g h k
    · exact Category.assoc (obj := P) g h k
    · obtain ⟨x⟩ := k
      exact congrArg (fun e => Quot.mk _ (⟨x.fst, e⟩ : Gen (slicePt f p d) a))
        (Category.assoc (obj := P) g h x.snd)
    · exact PEmpty.elim k
    · obtain ⟨x⟩ := h
      rfl
    · exact PEmpty.elim h
    · exact PEmpty.elim h
    · exact PEmpty.elim k
    · obtain ⟨x⟩ := g
      exact congrArg (fun e => Quot.mk _ (gen f p x.fst.pt e x.snd))
        (Category.assoc (obj := Y) (show f.obj x.fst.pt ⟶ b from x.fst.elt) h k)
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · exact PEmpty.elim h
    · exact PEmpty.elim h
    · exact PEmpty.elim k
    · exact Category.assoc (obj := Y) g h k

/-- The arrow of `Z` given by `(x, b, a)`. -/
def cross {y : Y} {s : P} (x : Gen (slicePt f p y) s) : (base s : Col f p) ⟶ top y := Quot.mk _ x

variable (f p) in
/-- The inclusion of `P`. -/
def inP : P ⥤ Col f p where
  obj := base
  map g := g

variable (f p) in
/-- The inclusion of `Y`. -/
def inY : Y ⥤ Col f p where
  obj := top
  map g := g

end Col

open Col

variable {f p} {H : Yᵒᵖ ⥤ Type u} {K : Pᵒᵖ ⥤ Type u} (σ : Sec (El.proj (f.op ⋙ H) ⋙ p) K)

/-- The element of `K(s)` given by `(x, b, a)` and an element of `H(y)`. -/
def act {y : Y} (h : H.obj (op y)) {s : P} (x : Gen (slicePt f p y) s) : K.obj (op s) :=
  σ.ev (⟨⟨x.fst.pt, H.map (Quiver.Hom.op (x.fst.elt : f.obj x.fst.pt ⟶ y)) h⟩, x.snd⟩ :
    Gen (El.proj (f.op ⋙ H) ⋙ p) s)

lemma act_step {y : Y} (h : H.obj (op y)) {s : P} {x x' : Gen (slicePt f p y) s}
    (hx : Step _ s x x') : act σ h x = act σ h x' := by
  obtain ⟨m, hm⟩ := hx
  refine σ.ev_step ⟨⟨m.base, ?_⟩, hm⟩
  have h1 : f.map m.base ≫ (x'.fst.elt : f.obj x'.fst.pt ⟶ y) = x.fst.elt := m.map_elt
  change H.map (f.map m.base).op (H.map (Quiver.Hom.op (x'.fst.elt : f.obj _ ⟶ y)) h) = _
  rw [← Functor.map_comp_apply, ← op_comp, h1]

/-- The restriction maps of the presheaf `j_! H` on `Z`. -/
def glueMap : ∀ {a b : Col f p}, (a ⟶ b) →
    (Col.rec (fun s => K.obj (op s)) (fun y => H.obj (op y)) b : Type u) →
    (Col.rec (fun s => K.obj (op s)) (fun y => H.obj (op y)) a : Type u)
  | base _, base _, g, k => K.map (Quiver.Hom.op (show _ ⟶ _ from g)) k
  | base _, top _, g, h => Quot.lift (act σ h) (fun _ _ e => act_step σ h e) g
  | top _, base _, g, _ => PEmpty.elim g
  | top _, top _, g, h => H.map (Quiver.Hom.op (show _ ⟶ _ from g)) h

/-- The presheaf `j_! H` on `Z`: `K = p_! f^* H` on `P`, and `H` on `Y`. -/
def glue : (Col f p)ᵒᵖ ⥤ Type u where
  obj a := Col.rec (fun s => K.obj (op s)) (fun y => H.obj (op y)) a.unop
  map g := ↾(glueMap σ g.unop)
  map_id := by
    rintro ⟨s | y⟩
    · exact K.map_id _
    · exact H.map_id _
  map_comp := by
    rintro ⟨a | a⟩ ⟨b | b⟩ ⟨c | c⟩ ⟨g⟩ ⟨h⟩
    · exact K.map_comp (Quiver.Hom.op (show b ⟶ a from g)) (Quiver.Hom.op (show c ⟶ b from h))
    · exact PEmpty.elim h
    · exact PEmpty.elim g
    · exact PEmpty.elim g
    · ext k
      obtain ⟨x⟩ := g
      exact Functor.map_comp_apply K (Quiver.Hom.op (show b ⟶ p.obj x.fst.pt from x.snd))
        (Quiver.Hom.op (show c ⟶ b from h)) _
    · exact PEmpty.elim h
    · ext k
      obtain ⟨x⟩ := h
      exact congrArg (fun e => σ.ev (⟨⟨x.fst.pt, e⟩, x.snd⟩ : Gen (El.proj (f.op ⋙ H) ⋙ p) c))
        (Functor.map_comp_apply H (Quiver.Hom.op (show b ⟶ a from g))
          (Quiver.Hom.op (show f.obj x.fst.pt ⟶ b from x.fst.elt)) k)
    · exact H.map_comp (Quiver.Hom.op (show b ⟶ a from g)) (Quiver.Hom.op (show c ⟶ b from h))

/-- The family of elements of `j_! H` given by `H`. -/
def glueSec : Sec (El.proj H ⋙ inY f p) (glue σ) where
  val e := e.elt
  map m := m.map_elt

/-- The presheaf `glue σ` is the left Kan extension of `H` along `Y → Z`. -/
lemma isKan_glueSec {σ : Sec (El.proj (f.op ⋙ H) ⋙ p) K} (hσ : IsKan σ) : IsKan (glueSec σ) := by
  -- from the generators of `K` to those of `j_! H`
  let θ {s : P} (x : Gen (El.proj (f.op ⋙ H) ⋙ p) s) :
      Gen (El.proj H ⋙ inY f p) (base s : Col f p) :=
    ⟨⟨f.obj x.fst.pt, x.fst.elt⟩, cross (gen f p x.fst.pt (𝟙 _) x.snd)⟩
  have hθ {s : P} (x : Gen (El.proj (f.op ⋙ H) ⋙ p) s) : (glueSec σ).ev (θ x) = σ.ev x := by
    change act σ _ _ = _
    simp only [act, gen]
    congr 1
    refine Sigma.ext ?_ HEq.rfl
    exact congrArg (El.mk (H := f.op ⋙ H) x.fst.pt) (map_op_id (F := H) (f.obj x.fst.pt) x.fst.elt)
  have hθ' {s : P} {x x' : Gen (El.proj (f.op ⋙ H) ⋙ p) s} (h : Step _ s x x') :
      Step _ _ (θ x) (θ x') := by
    obtain ⟨m, hm⟩ := h
    refine ⟨⟨f.map m.base, m.map_elt⟩, ?_⟩
    refine Quot.sound ⟨⟨m.base, ?_⟩, hm⟩
    change f.map m.base ≫ 𝟙 _ = 𝟙 _ ≫ f.map m.base
    rw [Category.comp_id, Category.id_comp]
  constructor
  · rintro (s | y) c
    · obtain ⟨x, hx⟩ := hσ.surj (v := s) c
      exact ⟨θ x, (hθ x).trans hx⟩
    · exact ⟨⟨⟨y, c⟩, 𝟙 _⟩, map_op_id (F := glue σ) (top y) c⟩
  · rintro (s | y) x x' h
    · have key (x : Gen (El.proj H ⋙ inY f p) (base s : Col f p)) :
          ∃ z, Step _ _ (θ z) x := by
        obtain ⟨⟨y, h⟩, ⟨⟨⟨x, b⟩, a⟩⟩⟩ := x
        refine ⟨⟨⟨x, H.map (Quiver.Hom.op (show f.obj x ⟶ y from b)) h⟩, a⟩, ⟨b, rfl⟩, ?_⟩
        change Quot.mk _ (gen f p x (𝟙 _ ≫ (show f.obj x ⟶ y from b)) a) = _
        rw [Category.id_comp]
        rfl
      obtain ⟨z, hz⟩ := key x
      obtain ⟨z', hz'⟩ := key x'
      have h1 : σ.ev z = σ.ev z' := by
        rw [← hθ, ← hθ, (glueSec σ).ev_step hz, (glueSec σ).ev_step hz', h]
      have h2 : Relation.EqvGen (Step _ _) (θ z) (θ z') := by
        have h3 := hσ.conn z z' h1
        clear h1 hz hz'
        induction h3 with
        | rel _ _ h => exact .rel _ _ (hθ' h)
        | refl => exact .refl _
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
      exact ((Relation.EqvGen.rel _ _ hz).symm.trans _ _ _ h2).trans _ _ _ (.rel _ _ hz')
    · have key (x : Gen (El.proj H ⋙ inY f p) (top y : Col f p)) :
          Step (El.proj H ⋙ inY f p) (top y : Col f p) ⟨⟨y, (glueSec σ).ev x⟩, 𝟙 _⟩ x := by
        obtain ⟨⟨y', h⟩, a⟩ := x
        exact ⟨⟨a, rfl⟩, Category.id_comp _⟩
      have h1 := key x
      rw [h] at h1
      exact (Relation.EqvGen.rel _ _ h1).symm.trans _ _ _ (.rel _ _ (key x'))

/-- The inclusion of the elements of `K` into the elements of `j_! H`. -/
def inEl : El K ⥤ El (glue σ) where
  obj a := ⟨base a.pt, a.elt⟩
  map g := ⟨g.base, g.map_elt⟩

instance : (inEl σ).Full := ⟨fun g => ⟨⟨g.base, g.map_elt⟩, rfl⟩⟩

instance : (inEl σ).Faithful := ⟨fun h => El.hom_ext (congrArg (fun k => k.base) h)⟩

/-- The slice of `inEl` over an element `h` of `H(y)`: the elements of `p_! Y(f(-), y)`. -/
def sliceEl {y : Y} (h : H.obj (op y)) : El (model (slicePt f p y)) ⥤
    CostructuredArrow (inEl σ) (⟨top y, h⟩ : El (glue σ)) where
  obj a := CostructuredArrow.mk (Y := (⟨a.pt, glueMap σ (a := base a.pt) (b := top y) a.elt h⟩ :
    El K)) ⟨a.elt, rfl⟩
  map {a b} g := CostructuredArrow.homMk ⟨g.base, by
      have h1 := g.map_elt
      rw [← h1]
      exact (Functor.map_comp_apply (glue σ) (Quiver.Hom.op (X := (base b.pt : Col f p))
        (Y := top y) b.elt) (Quiver.Hom.op (X := (base a.pt : Col f p)) (Y := base b.pt)
          g.base) h).symm⟩
    (El.hom_ext g.map_elt)

lemma isEquivalence_sliceEl {y : Y} (h : H.obj (op y)) : (sliceEl σ h).IsEquivalence where
  faithful := ⟨fun e => El.hom_ext (congrArg (fun k => k.left.base) e)⟩
  full := ⟨fun {a b} g => ⟨⟨(show a.pt ⟶ b.pt from g.left.base),
    congrArg (fun k => k.base) (CostructuredArrow.w g)⟩, rfl⟩⟩
  essSurj := ⟨fun t => by
    have ht : glueMap σ (a := base t.left.pt) (b := top y) t.hom.base h = t.left.elt :=
      t.hom.map_elt
    refine ⟨⟨t.left.pt, t.hom.base⟩, ⟨CostructuredArrow.isoMk
      ⟨⟨𝟙 _, (map_op_id (F := K) _ _).trans ht.symm⟩, ⟨𝟙 _, (map_op_id (F := K) _ _).trans ht⟩,
        El.hom_ext (Category.id_comp _), El.hom_ext (Category.id_comp _)⟩ ?_⟩⟩
    exact El.hom_ext (Category.id_comp (X := (base t.left.pt : Col f p)) (Y := top y) t.hom.base)⟩

/-- **The step of the proof of Theorem 6.3.** The inclusion of `P/K` into `Z/j_! H` is in `W`. -/
lemma inEl_mem (hW : IsBasicLocalizer W) (hf : IsStrict W f) : W (inEl σ).toCatHom := by
  refine mem_of_isAsphericalFunctor hW _ ?_
  rintro ⟨s | y, h⟩
  · have : HasTerminal (CostructuredArrow (inEl σ) (⟨base s, h⟩ : El (glue σ))) :=
      (CostructuredArrow.mkIdTerminal (S := inEl σ) (Y := (⟨s, h⟩ : El K))).hasTerminal
    exact hW.aspherical_of_hasTerminal _
  · have := isEquivalence_sliceEl σ (y := y) h
    exact (isAspherical_iff_of_isEquivalence hW (sliceEl σ (y := y) h)).1
      ((isTotal_iff (equivInv hW) _).1 (hf y) P p _ _ (isKan_modelSec _))

end Collage

section Main

variable {X Y Z : Type u} [SmallCategory X] [SmallCategory Y] [SmallCategory Z]

/-- **Restriction along a strict functor.** If `f : X → Y` is strictly `W`-aspherical and the
presheaf `H` on `Y` is total, `f^* H` is total. -/
theorem IsTotal.pullback (hW : IsBasicLocalizer W) {f : X ⥤ Y} (hf : IsStrict W f)
    {H : Yᵒᵖ ⥤ Type u} (hH : IsTotal W H) : IsTotal W (f.op ⋙ H) :=
  (isTotal_iff (equivInv hW) _).2 fun _ _ p _ σ hσ =>
    (isAspherical_iff_of_mem hW (inEl σ) (inEl_mem σ hW hf)).2
      ((isTotal_iff (equivInv hW) H).1 hH _ (Col.inY f p) (glue σ) (glueSec σ) (isKan_glueSec hσ))

/-- **Theorem 6.3, first part.** For every basic localizer `W`, strictly `W`-aspherical functors
compose. -/
theorem IsStrict.comp (hW : IsBasicLocalizer W) {f : X ⥤ Y} {g : Y ⥤ Z} (hf : IsStrict W f)
    (hg : IsStrict W g) : IsStrict W (f ⋙ g) := fun z =>
  IsTotal.pullback hW hf (hg z)

/-- A totally `W`-aspherical functor is strictly `W`-aspherical. -/
theorem IsTotalFunctor.isStrict (hW : IsBasicLocalizer W) {f : X ⥤ Y} (hf : IsTotalFunctor W f) :
    IsStrict W f := fun y => by
  let r : CostructuredArrow f y ⥤ El (f.op ⋙ yoneda.obj y) :=
    { obj := fun t => ⟨t.left, t.hom⟩
      map := fun g => ⟨g.left, CostructuredArrow.w g⟩ }
  have : r.IsEquivalence :=
    { faithful := ⟨fun h => CostructuredArrow.hom_ext _ _ (congrArg (fun k => k.base) h)⟩
      full := ⟨fun g => ⟨CostructuredArrow.homMk g.base g.map_elt, rfl⟩⟩
      essSurj := ⟨fun a => ⟨CostructuredArrow.mk (Y := a.pt) a.elt, ⟨Iso.refl _⟩⟩⟩ }
  exact IsTotal.of_elements (equivInv hW) ((hf y).of_final (equivInv hW) r)

/-- If `f : X → Y` is totally `W`-aspherical and `Y` is total, `X` is total. -/
theorem IsTotalCat.of_functor (hW : IsBasicLocalizer W) {f : X ⥤ Y} (hf : IsTotalFunctor W f)
    (hY : IsTotalCat W Y) : IsTotalCat W X :=
  IsTotal.pullback hW (hf.isStrict hW) hY

/-- **Theorem 6.3, second part.** For every basic localizer `W`, totally `W`-aspherical functors
compose. -/
theorem IsTotalFunctor.comp (hW : IsBasicLocalizer W) {f : X ⥤ Y} {g : Y ⥤ Z}
    (hf : IsTotalFunctor W f) (hg : IsTotalFunctor W g) : IsTotalFunctor W (f ⋙ g) := fun z =>
  IsTotalCat.of_functor hW (f := CostructuredArrow.pre f g z)
    (fun β => (hf β.left).of_final (equivInv hW) (CostructuredArrow.preEquivalence f β).inverse)
    (hg z)

end Main

end Literature.Alderliefste2612_01498
