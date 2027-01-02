/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_01498Elements
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Image

/-!
# The category of necklaces is a test category

A. Mertens, *The category of necklaces is a test category*, arXiv:2607.25399, version 1,
Theorem 3.2. The test categories are those of *Pursuing Stacks*.

A necklace is a wedge `Δ^{n₁} ∨ ⋯ ∨ Δ^{nₖ}` of standard simplices, `nᵢ > 0`, where the last vertex
of each one is the first vertex of the next. The paper takes for the maps those of bipointed
simplicial sets. The category is written here on the vertices: a necklace is a set
`{0, …, p}` with a set of joints that contains `0` and `p`, and a map is a monotone map that
preserves the first and the last vertices and whose image of the joints contains the joints of the
target. This description is known; that it agrees with the simplicial sets is **not** proved here.

## The proof

The paper checks a criterion of Jardine with the functor that sends a necklace to the cube on its
vertices that are not joints. The homotopies of the paper are used here with another interval and
with the criterion of `Literature.PursuingStacks.TotallyAspheric`:

* `isAsphericalPresheaf_of_contraction`: a criterion for the asphericity of `I × y(a)`, for a
  presheaf `I` on a small category `A`, by two endofunctors of `A` over the identity.
* `interval`: the presheaf whose elements on a necklace are the sets of sets of vertices that
  contain the joints. A map acts through the direct image, as for the cubes of the paper.
* `ext b U`: the necklace `U` with two vertices added before it: `Δ² ∨ U` when `b` is false, and
  `Δ¹ ∨ Δ¹ ∨ U` when `b` is true. The paper also uses `Δ¹ ∨ U`, which is not needed here.

## Main results

* `isTestCategory`: **Theorem 3.2**, for every basic localizer: the category of necklaces is a test
  category.

## What is not checked

* The agreement of this category of necklaces with that of the bipointed simplicial sets.
* The criterion of Jardine (Proposition 3.1 of the paper) and the functor `dim` to the cubes.
* Whether the category is a strict test category: the paper does not say it.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open Literature.Alderliefste2612_01498

namespace Literature.PursuingStacks

/-! ### A contraction criterion -/

section Contraction

variable {W : MorphismProperty Cat.{u, u}} {A : Type u} [SmallCategory A] {I : Aᵒᵖ ⥤ Type u}

/-- An endofunctor `G` of `A` over the identity, and maps `I(a) → I(G a)`, natural in `a`, give an
endofunctor of the category of elements of `I × X`. -/
def contractLift {G : A ⥤ A} (ε : G ⟶ 𝟭 A) (θ : ∀ a : A, I.obj (op a) → I.obj (op (G.obj a)))
    (hθ : ∀ {a b : A} (g : a ⟶ b) (i : I.obj (op b)),
      I.map (G.map g).op (θ b i) = θ a (I.map g.op i)) (X : Aᵒᵖ ⥤ Type u) :
    El (FunctorToTypes.prod I X) ⥤ El (FunctorToTypes.prod I X) where
  obj t := ⟨G.obj t.pt, (θ t.pt t.elt.1, X.map (ε.app t.pt).op t.elt.2)⟩
  map {s t} g := El.Hom.mk (G.map g.base) (by
    refine Prod.ext ((hθ g.base t.elt.1).trans
      (congrArg (θ s.pt) (congrArg Prod.fst g.map_elt))) ?_
    change X.map (G.map g.base).op (X.map (ε.app t.pt).op t.elt.2) =
      X.map (ε.app s.pt).op s.elt.2
    rw [← show X.map g.base.op t.elt.2 = s.elt.2 from congrArg Prod.snd g.map_elt,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ε.naturality]
    rfl)
  map_id t := El.hom_ext (G.map_id t.pt)
  map_comp f g := El.hom_ext (G.map_comp f.base g.base)

/-- **A contraction criterion.** Let `G` and `G'` be endofunctors of `A` over the identity, `φ` and
`ψ` two maps `G → G'` over the identity, and `θ : I(a) → I(G' a)` a natural extension of the
elements of `I`, whose restriction by `φ` is the restriction to `G a`, and whose restriction by `ψ`
is a section `e` of `I`. Then `I × y(a)` is aspheric, for every basic localizer. -/
theorem isAsphericalPresheaf_of_contraction (hW : IsBasicLocalizer W) {G G' : A ⥤ A}
    (ε : G ⟶ 𝟭 A) (ε' : G' ⟶ 𝟭 A) (φ ψ : G ⟶ G') (hφ : φ ≫ ε' = ε) (hψ : ψ ≫ ε' = ε)
    (e : ∀ a : A, I.obj (op a)) (he : ∀ {a b : A} (f : a ⟶ b), I.map f.op (e b) = e a)
    (θ : ∀ a : A, I.obj (op a) → I.obj (op (G'.obj a)))
    (hθ : ∀ {a b : A} (g : a ⟶ b) (i : I.obj (op b)),
      I.map (G'.map g).op (θ b i) = θ a (I.map g.op i))
    (hθφ : ∀ (a : A) (i : I.obj (op a)), I.map (φ.app a).op (θ a i) = I.map (ε.app a).op i)
    (hθψ : ∀ (a : A) (i : I.obj (op a)), I.map (ψ.app a).op (θ a i) = e (G.obj a)) (a : A) :
    IsAsphericalPresheaf W (FunctorToTypes.prod I (yoneda.obj a)) := by
  let X : Aᵒᵖ ⥤ Type u := yoneda.obj a
  -- the four functors
  let H := contractLift (I := I) ε (fun a i => I.map (ε.app a).op i) (fun {a b} g i => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ε.naturality]
    rfl) X
  let K := contractLift (I := I) ε' θ hθ X
  let L := contractLift (I := I) ε (fun a _ => e (G.obj a)) (fun g _ => he (G.map g)) X
  let r : El (FunctorToTypes.prod I X) ⥤ El X :=
    { obj := fun t => ⟨t.pt, t.elt.2⟩
      map := fun g => El.Hom.mk g.base (congrArg Prod.snd g.map_elt) }
  let i : El X ⥤ El (FunctorToTypes.prod I X) :=
    { obj := fun t => ⟨t.pt, (e t.pt, t.elt)⟩
      map := fun g => El.Hom.mk g.base (Prod.ext (he g.base) g.map_elt) }
  have hX (χ : G ⟶ G') (hχ : χ ≫ ε' = ε) (b : A) (x : X.obj (op b)) :
      X.map (χ.app b).op (X.map (ε'.app b).op x) = X.map (ε.app b).op x := by
    rw [← Functor.map_comp_apply, ← op_comp, ← hχ]
    rfl
  -- the four homotopies
  let α₁ : H ⟶ 𝟭 _ :=
    { app := fun t => El.Hom.mk (a := H.obj t) (b := t) (ε.app t.pt) rfl
      naturality := fun _ _ g => El.hom_ext (ε.naturality g.base) }
  let α₂ : H ⟶ K :=
    { app := fun t => El.Hom.mk (a := H.obj t) (b := K.obj t) (φ.app t.pt)
        (Prod.ext (hθφ t.pt t.elt.1) (hX φ hφ t.pt t.elt.2))
      naturality := fun _ _ g => El.hom_ext (φ.naturality g.base) }
  let α₃ : L ⟶ K :=
    { app := fun t => El.Hom.mk (a := L.obj t) (b := K.obj t) (ψ.app t.pt)
        (Prod.ext (hθψ t.pt t.elt.1) (hX ψ hψ t.pt t.elt.2))
      naturality := fun _ _ g => El.hom_ext (ψ.naturality g.base) }
  let α₄ : L ⟶ r ⋙ i :=
    { app := fun t => El.Hom.mk (a := L.obj t) (b := (r ⋙ i).obj t) (ε.app t.pt)
        (Prod.ext (he (ε.app t.pt)) rfl)
      naturality := fun _ _ g => El.hom_ext (ε.naturality g.base) }
  have hri : W (r ⋙ i).toCatHom :=
    (mem_iff_of_natTrans hW α₄).1 ((mem_iff_of_natTrans hW α₃).2 ((mem_iff_of_natTrans hW α₂).1
      ((mem_iff_of_natTrans hW α₁).2 (hW.id_mem (Cat.of _)))))
  have hr : W r.toCatHom := hW.retract i.toCatHom r.toCatHom rfl hri
  rw [isAsphericalPresheaf_iff (equivInv hW)]
  exact (isAspherical_iff_of_mem hW r hr).2
    ((isAsphericalPresheaf_iff (equivInv hW) X).1 (isAsphericalPresheaf_yoneda hW a))

end Contraction

/-! ### The category of necklaces -/

/-- A necklace: the vertices are `0, …, len`, and the joints form a set that contains the first and
the last. -/
structure Necklace where
  /-- the last vertex -/
  len : ℕ
  /-- the joints -/
  joint : Fin (len + 1) → Prop
  joint_zero : joint 0
  joint_last : joint (Fin.last len)

namespace Necklace

/-- A map of necklaces, on the vertices. -/
@[ext]
structure Hom (T U : Necklace) where
  /-- the map on the vertices -/
  toFun : Fin (T.len + 1) → Fin (U.len + 1)
  mono : Monotone toFun
  zero : toFun 0 = 0
  last : toFun (Fin.last _) = Fin.last _
  /-- every joint of the target is the image of a joint -/
  joints : ∀ u, U.joint u → ∃ t, T.joint t ∧ toFun t = u

instance : SmallCategory Necklace where
  Hom := Hom
  id _ := ⟨id, monotone_id, rfl, rfl, fun u hu => ⟨u, hu, rfl⟩⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.mono.comp f.mono, (congrArg g.toFun f.zero).trans g.zero,
    (congrArg g.toFun f.last).trans g.last, fun u hu => by
      obtain ⟨t, ht, rfl⟩ := g.joints u hu
      obtain ⟨s, hs, rfl⟩ := f.joints t ht
      exact ⟨s, hs, rfl⟩⟩

lemma hom_ext {T U : Necklace} {f g : T ⟶ U} (h : f.toFun = g.toFun) : f = g := Hom.ext h

/-- The necklace `Δ⁰`. -/
def point : Necklace := ⟨0, fun _ => True, trivial, trivial⟩

/-- `Δ⁰` is a terminal object. -/
def isTerminalPoint : IsTerminal point :=
  IsTerminal.ofUniqueHom (X := point)
    (fun T => ⟨fun _ => 0, monotone_const, rfl, rfl, fun _ _ =>
      ⟨0, T.joint_zero, (Subsingleton.elim (α := Fin 1) _ _)⟩⟩)
    fun _ _ => hom_ext (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-! ### Two more vertices -/

section Two

variable {X : Type*} {n : ℕ}

/-- The family `a, b, h 0, h 1, …`. -/
def two (a b : X) (h : Fin n → X) : Fin (n + 2) → X := Fin.cons a (Fin.cons b h)

lemma forall_two {p : Fin (n + 2) → Prop} (h0 : p 0) (h1 : p (Fin.succ 0))
    (h : ∀ i : Fin n, p i.succ.succ) (i : Fin (n + 2)) : p i :=
  Fin.cases h0 (Fin.cases h1 h) i

lemma monotone_two [Preorder X] {a b : X} {h : Fin n → X} (hab : a ≤ b) (hb : ∀ i, b ≤ h i)
    (hh : Monotone h) : Monotone (two a b h) := by
  refine forall_two (forall_two ?_ ?_ ?_) (forall_two ?_ ?_ ?_) fun i => forall_two ?_ ?_ ?_
  · exact fun _ => le_rfl
  · exact fun _ => hab
  · exact fun j _ => hab.trans (hb j)
  · exact fun h => absurd h (Fin.not_le.2 (Fin.succ_pos _))
  · exact fun _ => le_rfl
  · exact fun j _ => hb j
  · exact fun h => absurd h (Fin.not_le.2 (Fin.succ_pos _))
  · exact fun h => absurd (Fin.succ_le_succ_iff.1 h) (Fin.not_le.2 (Fin.succ_pos _))
  · exact fun j h => hh (Fin.succ_le_succ_iff.1 (Fin.succ_le_succ_iff.1 h))

end Two

/-- The necklace `U` with two vertices added before it. The first is a joint, and the second is one
when `b` holds: this is `Δ¹ ∨ Δ¹ ∨ U` or `Δ² ∨ U`. -/
def ext (b : Prop) (U : Necklace) : Necklace where
  len := U.len + 2
  joint := two (n := U.len + 1) True b U.joint
  joint_zero := trivial
  joint_last := U.joint_last

/-- The second of the two new vertices. -/
def snd (b : Prop) (U : Necklace) : Fin ((ext b U).len + 1) := Fin.succ (n := U.len + 2) 0

/-- The functor `U ↦ Δ¹ ∨ Δ¹ ∨ U` or `U ↦ Δ² ∨ U`. -/
def extFunctor (b : Prop) : Necklace ⥤ Necklace where
  obj := ext b
  map {T U} f := Hom.mk (T := ext b T) (U := ext b U)
    (two (n := T.len + 1) 0 (snd b U) fun i => (f.toFun i).succ.succ)
    (monotone_two (Fin.zero_le _) (fun _ => Fin.succ_le_succ_iff.2 (Fin.zero_le _))
      fun _ _ h => Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 (f.mono h)))
    rfl (congrArg (fun i => i.succ.succ) f.last)
    (forall_two (n := U.len + 1) (fun _ => ⟨0, trivial, rfl⟩) (fun h => ⟨snd b T, h, rfl⟩)
      fun u hu => by
        obtain ⟨t, ht, rfl⟩ := f.joints u hu
        exact ⟨t.succ.succ, ht, rfl⟩)
  map_id T := hom_ext (funext (forall_two (n := T.len + 1) rfl rfl fun _ => rfl))
  map_comp {T _ _} _ _ := hom_ext (funext (forall_two (n := T.len + 1) rfl rfl fun _ => rfl))

/-- The map that sends the two new vertices to the first one of `U`. -/
def extProj (b : Prop) : extFunctor b ⟶ 𝟭 Necklace where
  app U := Hom.mk (T := ext b U) (U := U) (two (n := U.len + 1) 0 0 id)
    (monotone_two le_rfl (fun _ => Fin.zero_le _) monotone_id) rfl rfl
    fun u hu => ⟨u.succ.succ, hu, rfl⟩
  naturality {T _} f := hom_ext (funext (forall_two (n := T.len + 1) f.zero.symm f.zero.symm
    fun _ => rfl))

/-- The map `Δ¹ ∨ Δ¹ ∨ U → Δ² ∨ U` that is the identity on the vertices. -/
def extId : extFunctor True ⟶ extFunctor False where
  app U := Hom.mk (T := ext True U) (U := ext False U) id monotone_id rfl rfl
    (forall_two (n := U.len + 1) (fun _ => ⟨0, trivial, rfl⟩) (fun h => h.elim)
      fun u hu => ⟨u.succ.succ, hu, rfl⟩)
  naturality _ _ _ := rfl

/-- The map `Δ¹ ∨ Δ¹ ∨ U → Δ² ∨ U` that sends the second vertex to the first one of `U`. -/
def extSkip : extFunctor True ⟶ extFunctor False where
  app U := Hom.mk (T := ext True U) (U := ext False U)
    (two (n := U.len + 1) 0 (Fin.succ (Fin.succ 0)) fun i => i.succ.succ)
    (monotone_two (Fin.zero_le _)
      (fun _ => Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))
      fun _ _ h => Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 h)) rfl rfl
    (forall_two (n := U.len + 1) (fun _ => ⟨0, trivial, rfl⟩) (fun h => h.elim)
      fun u hu => ⟨u.succ.succ, hu, rfl⟩)
  naturality {T _} f := hom_ext (funext (forall_two (n := T.len + 1) rfl
    (congrArg (fun i => i.succ.succ) f.zero).symm fun _ => rfl))

/-! ### The interval -/

/-- The sets of vertices that contain the joints: the vertices of the cube of the paper. -/
abbrev Cube (U : Necklace) : Type := { S : Set (Fin (U.len + 1)) // ∀ u, U.joint u → u ∈ S }

/-- The direct image. -/
def Cube.push {T U : Necklace} (f : T ⟶ U) (S : Cube T) : Cube U :=
  ⟨f.toFun '' S.val, fun u hu => by
    obtain ⟨t, ht, rfl⟩ := f.joints u hu
    exact ⟨t, S.property t ht, rfl⟩⟩

lemma Cube.push_id {T : Necklace} (S : Cube T) : S.push (𝟙 T) = S :=
  Subtype.ext (Set.image_id S.val)

lemma Cube.push_comp {T U V : Necklace} (f : T ⟶ U) (g : U ⟶ V) (S : Cube T) :
    S.push (f ≫ g) = (S.push f).push g :=
  Subtype.ext (Set.image_comp g.toFun f.toFun S.val)

/-- The interval: the sets of vertices of the cube, with the inverse image. -/
def interval : SeparatingInterval Necklace where
  I :=
    { obj := fun U => Cube U.unop → Prop
      map := fun f => ↾fun F S => F (S.push f.unop)
      map_id := fun U => by
        ext F S
        exact iff_of_eq (congrArg F (Cube.push_id S))
      map_comp := fun f g => by
        ext F S
        exact iff_of_eq (congrArg F (Cube.push_comp g.unop f.unop S)) }
  e₀ _ _ := False
  e₁ _ _ := True
  map_e₀ _ := rfl
  map_e₁ _ := rfl
  ne _ h := (congrFun h ⟨Set.univ, fun _ _ => trivial⟩).mpr trivial

/-- The extension of `F` to `Δ² ∨ U`: it is true on the sets that contain the new vertex which is
not a joint. -/
def extend (U : Necklace) (F : Cube U → Prop) (S : Cube ((extFunctor False).obj U)) : Prop :=
  snd False U ∈ S.val ∨ F (S.push ((extProj False).app U))

lemma one_mem_push {T U : Necklace} (f : T ⟶ U) (S : Cube ((extFunctor False).obj T)) :
    snd False U ∈ (S.push ((extFunctor False).map f)).val ↔
      snd False T ∈ S.val := by
  constructor
  · rintro ⟨t, ht, h⟩
    have key : ∀ t, ((extFunctor False).map f).toFun t = snd False U → t = snd False T :=
      forall_two (n := T.len + 1) (fun h => absurd h (Fin.succ_ne_zero _).symm) (fun _ => rfl)
        fun i h => (Fin.succ_ne_zero (f.toFun i) (Fin.succ_injective _ h)).elim
    exact key t h ▸ ht
  · exact fun h => ⟨_, h, rfl⟩

lemma one_notMem_push_extSkip (U : Necklace) (S : Cube ((extFunctor True).obj U)) :
    snd False U ∉ (S.push (extSkip.app U)).val := by
  rintro ⟨t, -, h⟩
  have key : ∀ t, (extSkip.app U).toFun t ≠ snd False U :=
    forall_two (n := U.len + 1) (fun h => absurd h (Fin.succ_ne_zero _).symm)
      (fun h => Fin.succ_ne_zero (0 : Fin (U.len + 1)) (Fin.succ_injective _ h))
      fun i h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
  exact key t h

/-- The products of the interval with the representable presheaves are aspheric. -/
theorem isAsphericalPresheaf_interval_prod {W : MorphismProperty Cat.{0, 0}}
    (hW : IsBasicLocalizer W) (T : Necklace) :
    IsAsphericalPresheaf W (FunctorToTypes.prod interval.I (yoneda.obj T)) := by
  have hskip : extSkip ≫ extProj False = extProj True := by
    ext U
    exact hom_ext (funext (forall_two (n := U.len + 1) rfl rfl fun _ => rfl))
  refine isAsphericalPresheaf_of_contraction hW (I := interval.I) (extProj True) (extProj False)
    extSkip extId hskip rfl interval.e₁ interval.map_e₁ extend ?_ ?_ ?_ T
  · intro T U f F
    refine funext fun S => propext (or_congr (one_mem_push f S) (iff_of_eq (congrArg F ?_)))
    exact (Cube.push_comp _ _ S).symm.trans ((congrArg (fun k => Cube.push k S)
      ((extProj False).naturality f)).trans (Cube.push_comp _ _ S))
  · intro U F
    refine funext fun S => propext ((or_iff_right (one_notMem_push_extSkip U S)).trans
      (iff_of_eq (congrArg F ?_)))
    exact (Cube.push_comp _ _ S).symm.trans (congrArg (fun k => Cube.push k S)
      (congrArg (fun k => k.app U) hskip))
  · intro U F
    exact funext fun S => propext (iff_of_true (Or.inl ⟨_, S.property (snd True U) trivial, rfl⟩)
      trivial)

/-- **Theorem 3.2.** The category of necklaces is a test category, for every basic localizer. -/
theorem isTestCategory {W : MorphismProperty Cat.{0, 0}} (hW : IsBasicLocalizer W) :
    IsTestCategory Necklace W := by
  have := isTerminalPoint.hasTerminal
  exact ⟨interval.isWeakTestCategory hW (hW.aspherical_of_hasTerminal _)
    (isAsphericalPresheaf_interval_prod hW),
    interval.isLocalTestCategory hW (isAsphericalPresheaf_interval_prod hW)⟩

end Necklace

end Literature.PursuingStacks
