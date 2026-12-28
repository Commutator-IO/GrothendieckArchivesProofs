/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.StructuredStack
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the fibre spaces over the open sets of a space form a stack

For a topological space `X`, the fibred category `U ↦` (topological spaces over `U`) on the open
sets of `X` is a stack (`fibreSpaces_isStack`). This is one of the examples of URU5jgTvjhU-27167.

A space over `U` is described by the family of its fibres, a family of sets indexed by the points
of `U` (`families`), and a topology on the total set for which the projection is continuous
(`TopStr`). The restriction to `V ⊆ U` keeps the fibres over `V` and gives the total set the
induced topology; it is an open subspace (`TopStr.tinc_isOpenEmbedding`). The category obtained
over `U` is equivalent to the category of spaces over `U` (`toOver_isEquivalence`).

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:32:47 (18 May 1973)
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace Topology Bicategory

namespace Buffalo.Topos.Stack

variable (X : Type u) [TopologicalSpace X]

variable {X} in
/-- The inclusion of a smaller open set. -/
def inc {U V : Opens X} (f : V ⟶ U) (x : V) : U := ⟨x.val, leOfHom f x.property⟩

/-- The families of sets indexed by the points of the open sets, with the restriction. -/
def families : Pseudofunctor (LocallyDiscrete (Opens X)ᵒᵖ) Cat.{u, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun U => Cat.of (∀ _ : U.unop, Type u))
    (fun f => (Pi.comap (fun _ => Type u) (inc f.unop)).toCatHom)
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)))
    (fun _ _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)))
    (fun _ _ _ => by
      exact Cat.Hom₂.ext (NatTrans.ext (funext fun E => funext fun x => by rfl)))
    (fun _ => by
      exact Cat.Hom₂.ext (NatTrans.ext (funext fun E => funext fun x => by rfl)))
    (fun _ => by
      exact Cat.Hom₂.ext (NatTrans.ext (funext fun E => funext fun x => by rfl)))

variable {X}

/-- A family of sets over an open set. -/
abbrev Fam (U : Opens X) := U → Type u

/-- The restriction of a family. -/
abbrev resFam {U V : Opens X} (f : V ⟶ U) (E : Fam U) : Fam V := fun x => E (inc f x)

/-- The map of a morphism at a point. -/
def mapAt {U : Opens X} {E E' : Fam U} (φ : E ⟶ E') (x : U) : E x → E' x := φ x

lemma mapAt_comp {U : Opens X} {E E' E'' : Fam U} (φ : E ⟶ E') (ψ : E' ⟶ E'') (x : U) (e : E x) :
    mapAt (φ ≫ ψ) x e = mapAt ψ x (mapAt φ x e) := rfl

lemma mapComp'_hom_at {U V W : Opens X} (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U)
    (hh : f.op.toLoc ≫ g.op.toLoc = h.op.toLoc) (E : Fam U) (x : W) (e : E (inc h x)) :
    mapAt (E := resFam h E) (E' := resFam g (resFam f E))
      (((families X).mapComp' f.op.toLoc g.op.toLoc h.op.toLoc hh).hom.toNatTrans.app E) x e =
      e := by
  obtain rfl : h = g ≫ f := Subsingleton.elim _ _
  rfl

lemma mapComp'_inv_at {U V W : Opens X} (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U)
    (hh : f.op.toLoc ≫ g.op.toLoc = h.op.toLoc) (E : Fam U) (x : W) (e : E (inc h x)) :
    mapAt (E := resFam g (resFam f E)) (E' := resFam h E)
      (((families X).mapComp' f.op.toLoc g.op.toLoc h.op.toLoc hh).inv.toNatTrans.app E) x e =
      e := by
  obtain rfl : h = g ≫ f := Subsingleton.elim _ _
  rfl

lemma loc_eq {U V W : Opens X} (f : V ⟶ U) (g : W ⟶ V) (h : W ⟶ U) :
    f.op.toLoc ≫ g.op.toLoc = h.op.toLoc := by
  obtain rfl : h = g ≫ f := Subsingleton.elim _ _
  rfl

lemma hom_ext_at {U : Opens X} {E E' : Fam U} {φ ψ : E ⟶ E'}
    (h : ∀ x e, mapAt φ x e = mapAt ψ x e) : φ = ψ :=
  funext fun x => ConcreteCategory.hom_ext _ _ (h x)

/-- The morphism of families with given maps at the points. -/
def ofMaps {U : Opens X} {E E' : Fam U} (φ : ∀ x, E x → E' x) : E ⟶ E' := fun x => ↾(φ x)

lemma mapAt_ofMaps {U : Opens X} {E E' : Fam U} (φ : ∀ x, E x → E' x) (x : U) :
    mapAt (ofMaps φ) x = φ x := rfl

section Descent

variable {S : Opens X} {R : Sieve S}

/-- The descent datum of a family. -/
abbrev ddFam (E : Fam S) : (families X).DescentData (fun i : R.arrows.category => i.obj.hom) :=
  ((families X).toDescentData _).obj E

/-- The gluing maps of a descent datum of families, at a point. -/
def dh (D : (families X).DescentData (fun i : R.arrows.category => i.obj.hom)) {Y : Opens X}
    (q : Y ⟶ S) {i j : R.arrows.category} (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left) (x : Y) :
    (D.obj i : Fam i.obj.left) (inc a x) → (D.obj j : Fam j.obj.left) (inc b x) :=
  mapAt (E := resFam a (D.obj i)) (E' := resFam b (D.obj j))
    (D.hom q a b (Subsingleton.elim _ _) (Subsingleton.elim _ _)) x

lemma dh_dd (E : Fam S) {Y : Opens X} (q : Y ⟶ S) {i j : R.arrows.category}
    (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left) (x : Y) (e : E (inc q x)) :
    dh (ddFam (R := R) E) q a b x e = e :=
  (congrArg (mapAt (E := resFam q E) (E' := resFam b (resFam j.obj.hom E)) _ x)
    (mapComp'_inv_at i.obj.hom a q (loc_eq _ _ _) E x e)).trans
    (mapComp'_hom_at j.obj.hom b q (loc_eq _ _ _) E x e)

lemma dh_pull (D : (families X).DescentData (fun i : R.arrows.category => i.obj.hom))
    {Y Y' : Opens X} (g : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S) {i j : R.arrows.category}
    (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left) (a' : Y' ⟶ i.obj.left) (b' : Y' ⟶ j.obj.left)
    (x : Y') : dh D q' a' b' x = dh D q a b (inc g x) := by
  funext e
  have h := D.pullHom_hom g q q' (Subsingleton.elim _ _) a b (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) a' b' (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine (congrArg (fun k => mapAt (E := resFam a' (D.obj i)) (E' := resFam b' (D.obj j)) k x e)
    h).symm.trans ?_
  refine (mapComp'_inv_at b g b' (loc_eq _ _ _) (D.obj j) x _).trans ?_
  exact congrArg (dh D q a b (inc g x)) (mapComp'_hom_at a g a' (loc_eq _ _ _) (D.obj i) x e)

lemma dh_indep (D : (families X).DescentData (fun i : R.arrows.category => i.obj.hom))
    {Y Y' : Opens X} (q : Y ⟶ S) (q' : Y' ⟶ S) {i j : R.arrows.category}
    (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left) (a' : Y' ⟶ i.obj.left) (b' : Y' ⟶ j.obj.left)
    (x : X) (h : x ∈ Y) (h' : x ∈ Y') : dh D q a b ⟨x, h⟩ = dh D q' a' b' ⟨x, h'⟩ :=
  (dh_pull D (homOfLE inf_le_left) q (homOfLE inf_le_left ≫ q) a b (homOfLE inf_le_left ≫ a)
    (homOfLE inf_le_left ≫ b) (⟨x, h, h'⟩ : (Y ⊓ Y' : Opens X))).symm.trans
  (dh_pull D (homOfLE inf_le_right) q' _ a' b' _ _ (⟨x, h, h'⟩ : (Y ⊓ Y' : Opens X)))

lemma dh_self (D : (families X).DescentData (fun i : R.arrows.category => i.obj.hom))
    {Y : Opens X} (q : Y ⟶ S) {i : R.arrows.category} (a : Y ⟶ i.obj.left) (x : Y)
    (e : (D.obj i : Fam i.obj.left) (inc a x)) : dh D q a a x e = e :=
  congrArg (fun k => mapAt (E := resFam a (D.obj i)) (E' := resFam a (D.obj i)) k x e)
    (D.hom_self q a (Subsingleton.elim _ _))

lemma dh_comp (D : (families X).DescentData (fun i : R.arrows.category => i.obj.hom))
    {Y : Opens X} (q : Y ⟶ S) {i j k : R.arrows.category} (a : Y ⟶ i.obj.left)
    (b : Y ⟶ j.obj.left) (c : Y ⟶ k.obj.left) (x : Y)
    (e : (D.obj i : Fam i.obj.left) (inc a x)) :
    dh D q b c x (dh D q a b x e) = dh D q a c x e :=
  congrArg (fun k' => mapAt (E := resFam a (D.obj i)) (E' := resFam c (D.obj k)) k' x e)
    (D.hom_comp q a b c (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- The maps of a morphism of descent data. -/
def homAt {D D' : (families X).DescentData (fun i : R.arrows.category => i.obj.hom)} (φ : D ⟶ D')
    (i : R.arrows.category) (x : i.obj.left) :
    (D.obj i : Fam i.obj.left) x → (D'.obj i : Fam i.obj.left) x :=
  mapAt (E := D.obj i) (E' := D'.obj i) (φ.hom i) x

lemma homAt_dh {D D' : (families X).DescentData (fun i : R.arrows.category => i.obj.hom)}
    (φ : D ⟶ D') {Y : Opens X} (q : Y ⟶ S) {i j : R.arrows.category} (a : Y ⟶ i.obj.left)
    (b : Y ⟶ j.obj.left) (x : Y) (e : (D.obj i : Fam i.obj.left) (inc a x)) :
    dh D' q a b x (homAt φ i (inc a x) e) = homAt φ j (inc b x) (dh D q a b x e) :=
  congrArg (fun k => mapAt (E := resFam a (D.obj i)) (E' := resFam b (D'.obj j)) k x e)
    (φ.comm q a b (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end Descent

variable (X) in
/-- The families of sets form a stack. -/
theorem families_isStack : (families X).IsStack (Opens.grothendieckTopology X) := by
  refine .of_isStackFor fun S R hR => (Pseudofunctor.isStackFor_iff _ _).2 ?_
  have hc : ∀ x : S, ∃ i : R.arrows.category, x.val ∈ i.obj.left := fun x => by
    obtain ⟨V, f, hf, hx⟩ := hR x.val x.property
    exact ⟨⟨Over.mk f, hf⟩, hx⟩
  choose c hc using hc
  -- the intersection of an open set of the covering with the chosen neighbourhood of a point
  let N : ∀ (i : R.arrows.category) (x : i.obj.left), Opens X := fun i x =>
    (c (inc i.obj.hom x)).obj.left ⊓ i.obj.left
  let a : ∀ i x, N i x ⟶ (c (inc i.obj.hom x)).obj.left := fun i x => homOfLE inf_le_left
  let b : ∀ i x, N i x ⟶ i.obj.left := fun i x => homOfLE inf_le_right
  let pt : ∀ i x, N i x := fun i x => ⟨x.val, hc _, x.property⟩
  refine
    { faithful := ⟨fun {E E' φ ψ} h => ?_⟩
      full := ⟨fun {E E'} ψ => ?_⟩
      essSurj := ⟨fun D => ?_⟩ }
  · refine hom_ext_at (E := E) (E' := E') fun x e => ?_
    exact congrFun (congrArg (fun k => homAt k (c x) ⟨x.val, hc x⟩) h) e
  · let φ : (E : Fam S) ⟶ (E' : Fam S) := ofMaps fun x => homAt ψ (c x) ⟨x.val, hc x⟩
    refine ⟨φ, Pseudofunctor.DescentData.hom_ext fun i => ?_⟩
    refine hom_ext_at (E := resFam i.obj.hom E) (E' := resFam i.obj.hom E') fun x e => ?_
    have h1 := homAt_dh ψ (b i x ≫ i.obj.hom) (a i x) (b i x) (pt i x) e
    exact ((dh_dd (R := R) E' _ _ _ _ _).symm.trans h1).trans
      (congrArg (homAt ψ i x) (dh_dd (R := R) E _ _ _ _ _))
  · let E : Fam S := fun x => (D.obj (c x) : Fam _) ⟨x.val, hc x⟩
    let e : ∀ i : R.arrows.category,
        (resFam i.obj.hom E : Fam i.obj.left) ≅ (D.obj i : Fam i.obj.left) := fun i =>
      { hom := ofMaps (E := resFam i.obj.hom E) (E' := D.obj i)
          fun x => dh D (b i x ≫ i.obj.hom) (a i x) (b i x) (pt i x)
        inv := ofMaps (E := D.obj i) (E' := resFam i.obj.hom E)
          fun x => dh D (b i x ≫ i.obj.hom) (b i x) (a i x) (pt i x)
        hom_inv_id := by
          refine hom_ext_at (E := resFam i.obj.hom E) (E' := resFam i.obj.hom E) fun x e => ?_
          exact (dh_comp D (b i x ≫ i.obj.hom) (a i x) (b i x) (a i x) (pt i x) e).trans
            (dh_self D _ (a i x) (pt i x) e)
        inv_hom_id := by
          refine hom_ext_at (E := D.obj i) (E' := D.obj i) fun x e => ?_
          exact (dh_comp D (b i x ≫ i.obj.hom) (b i x) (a i x) (b i x) (pt i x) e).trans
            (dh_self D _ (b i x) (pt i x) e) }
    refine ⟨E, ⟨Pseudofunctor.DescentData.isoMk e fun Y q i j a' b' ha hb => ?_⟩⟩
    refine hom_ext_at (E := resFam a' (resFam i.obj.hom E)) (E' := resFam b' (D.obj j))
      fun x z => ?_
    let i₀ := c (inc q x)
    let W : Opens X := i₀.obj.left ⊓ Y
    let w : W := ⟨x.val, hc _, x.property⟩
    let l : W ⟶ i₀.obj.left := homOfLE inf_le_left
    let r : W ⟶ Y := homOfLE inf_le_right
    have h1 : ∀ z, dh D q a' b' x z = dh D (r ≫ q) (r ≫ a') (r ≫ b') w z := fun z =>
      (congrFun (dh_pull D r q (r ≫ q) a' b' (r ≫ a') (r ≫ b') w) z).symm
    have h2 := dh_indep D (b i (inc a' x) ≫ i.obj.hom) (r ≫ q) (a i (inc a' x))
      (b i (inc a' x)) l (r ≫ a') x.val (pt i (inc a' x)).property w.property
    have h3 := dh_indep D (b j (inc b' x) ≫ j.obj.hom) (r ≫ q) (a j (inc b' x))
      (b j (inc b' x)) l (r ≫ b') x.val (pt j (inc b' x)).property w.property
    refine (h1 _).trans ((congrArg _ (congrFun h2 z)).trans ?_)
    refine (dh_comp D _ _ _ _ w z).trans ((congrFun h3 z).symm.trans ?_)
    exact (congrArg (dh D _ (a j (inc b' x)) (b j (inc b' x)) (pt j (inc b' x)))
      (dh_dd (R := R) E q a' b' x z)).symm

/-! ## Topologies on the total spaces -/

/-- The total set of a family. -/
abbrev Tot {U : Opens X} (E : Fam U) := Σ x : U, E x

/-- The map of total sets of a morphism of families. -/
def tmap {U : Opens X} {E E' : Fam U} (φ : E ⟶ E') (p : Tot E) : Tot E' := ⟨p.fst, mapAt φ _ p.snd⟩

/-- The inclusion of the total set of a restriction. -/
def tinc {U V : Opens X} (f : V ⟶ U) (E : Fam U) (p : Tot (resFam f E)) : Tot E :=
  ⟨inc f p.fst, p.snd⟩

/-- A structure of fibre space over `U` on a family of sets: a topology on the total set for which
the projection to `U` is continuous. -/
structure TopStr {U : Opens X} (E : Fam U) where
  /-- The topology of the total space. -/
  top : TopologicalSpace (Tot E)
  cont : @Continuous _ _ top _ (Sigma.fst : Tot E → U)

namespace TopStr

/-- The restriction to a smaller open set, with the induced topology. -/
def pull {U V : Opens X} (f : V ⟶ U) {E : Fam U} (s : TopStr E) : TopStr (resFam f E) where
  top := s.top.induced (tinc f E)
  cont := by
    let t := s.top
    let t' := t.induced (tinc f E)
    have h : Continuous (tinc f E) := continuous_induced_dom
    have h' : Continuous (Sigma.fst : Tot E → U) := s.cont
    exact Continuous.subtype_mk (continuous_subtypeVal.comp (h'.comp h)) _

/-- The continuous morphisms. -/
def Cont {U : Opens X} {E E' : Fam U} (s : TopStr E) (t : TopStr E') (φ : E ⟶ E') : Prop :=
  @Continuous _ _ s.top t.top (tmap φ)

lemma pull_comp {U V W : Opens X} (f : V ⟶ U) (g : W ⟶ V) {E : Fam U} (s : TopStr E) :
    ((s.pull f).pull g).top = s.top.induced (tinc f E ∘ tinc g (resFam f E)) := by
  let := s.top
  exact induced_compose

lemma cont_of_ind {U : Opens X} {E E' : Fam U} {t : TopStr E} {t' : TopStr E'} {φ : E ⟶ E'}
    {Z : Type*} (T : TopologicalSpace Z) (k : Tot E → Z) (k' : Tot E' → Z)
    (h : t.top = T.induced k) (h' : t'.top = T.induced k') (hk : k' ∘ tmap φ = k) :
    t.Cont t' φ :=
  continuous_iff_le_induced.2 (by rw [h, h', induced_compose, hk])

lemma pull_cont {U V : Opens X} (f : V ⟶ U) {E E' : Fam U} {s : TopStr E} {t : TopStr E'}
    {φ : E ⟶ E'} (h : s.Cont t φ) (ψ : resFam f E ⟶ resFam f E')
    (hψ : tinc f E' ∘ tmap ψ = tmap φ ∘ tinc f E) : (s.pull f).Cont (t.pull f) ψ := by
  let := s.top
  let := t.top
  let := s.top.induced (tinc f E)
  have h1 : Continuous (tinc f E) := continuous_induced_dom
  have h2 : Continuous (tmap φ) := h
  refine continuous_induced_rng.2 ?_
  rw [hψ]
  exact h2.comp h1

end TopStr

variable (X) in
/-- The fibre spaces, as families of sets with a topology on the total set. -/
def topDisp : Disp.{u} (families X) where
  Str {U} E := TopStr (U := U.as.unop) E
  Hom s t φ := TopStr.Cont s t φ
  id_hom _ := @continuous_id _ (TopStr.top _)
  comp_hom h h' := @Continuous.comp _ _ _ (TopStr.top _) (TopStr.top _) (TopStr.top _) _ _ h' h
  pull {_ _} f {_} s := TopStr.pull f.as.unop s
  pull_hom f _ _ _ _ _ h := TopStr.pull_cont f.as.unop h _ rfl
  mapId_hom {U _} s := TopStr.cont_of_ind s.top
    (tinc (𝟙 U.as.unop) _) id rfl (@induced_id _ s.top).symm rfl
  mapId_inv {U _} s := TopStr.cont_of_ind s.top id
    (tinc (𝟙 U.as.unop) _) (@induced_id _ s.top).symm rfl rfl
  mapComp_hom f g _ s := TopStr.cont_of_ind s.top (tinc (g.as.unop ≫ f.as.unop) _) _ rfl
    (TopStr.pull_comp f.as.unop g.as.unop s) rfl
  mapComp_inv f g _ s := TopStr.cont_of_ind s.top _ (tinc (g.as.unop ≫ f.as.unop) _)
    (TopStr.pull_comp f.as.unop g.as.unop s) rfl rfl

namespace TopStr

lemma tinc_injective {U V : Opens X} (f : V ⟶ U) (E : Fam U) :
    Function.Injective (tinc f E) := by
  rintro ⟨x, e⟩ ⟨y, e'⟩ h
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have h1 : x = y := congrArg (fun p : Tot E => p.fst.val) h
  subst h1
  have h2 : e = e' := eq_of_heq (Sigma.mk.inj h).2
  rw [h2]

lemma tinc_isOpenEmbedding {U V : Opens X} (f : V ⟶ U) {E : Fam U} (s : TopStr E) :
    @IsOpenEmbedding _ _ (s.pull f).top s.top (tinc f E) := by
  let t := s.top
  let t' := t.induced (tinc f E)
  have hf : Continuous (Sigma.fst : Tot E → U) := s.cont
  have hr : Set.range (tinc f E) = (Subtype.val ∘ (Sigma.fst : Tot E → U)) ⁻¹' (V : Set X) := by
    ext p
    refine ⟨?_, fun h => ⟨⟨⟨p.fst.val, h⟩, p.snd⟩, rfl⟩⟩
    rintro ⟨q, rfl⟩
    exact q.fst.property
  refine ⟨⟨⟨rfl⟩, tinc_injective f E⟩, ?_⟩
  rw [hr]
  exact V.isOpen.preimage (continuous_subtypeVal.comp hf)

lemma isOpen_tinc_image {U V : Opens X} (f : V ⟶ U) {E : Fam U} (s : TopStr E)
    {B : Set (Tot (resFam f E))} (h : IsOpen[(s.pull f).top] B) :
    IsOpen[s.top] (tinc f E '' B) := by
  let := (s.pull f).top
  let := s.top
  exact (s.tinc_isOpenEmbedding f).isOpenMap B h

lemma transport {U : Opens X} {E E' : Fam U} (e : E ≅ E') (t : TopStr E') :
    ∃ s : TopStr E, s.Cont t e.hom ∧ t.Cont s e.inv := by
  let T := t.top
  have hf : Continuous (Sigma.fst : Tot E' → U) := t.cont
  refine ⟨⟨T.induced (tmap e.hom), ?_⟩, ?_, ?_⟩
  · let := T.induced (tmap e.hom)
    have h : Continuous (tmap e.hom) := continuous_induced_dom
    exact hf.comp h
  · exact cont_of_ind T (tmap e.hom) id rfl (@induced_id _ T).symm rfl
  · refine cont_of_ind T id (tmap e.hom) (@induced_id _ T).symm rfl (funext fun p => ?_)
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact congrArg (fun k => mapAt k p.fst p.snd) e.inv_hom_id

variable {S : Opens X} {R : Sieve S}

lemma hom_local (hR : R ∈ Opens.grothendieckTopology X S) {E E' : Fam S} (s : TopStr E)
    (t : TopStr E') (φ : E ⟶ E') (h : ∀ i : R.arrows.category, (s.pull i.obj.hom).Cont
      (t.pull i.obj.hom) (((families X).map i.obj.hom.op.toLoc).toFunctor.map φ)) :
    s.Cont t φ := by
  let := s.top
  let := t.top
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨V, f, hf, hx⟩ := hR p.fst.val p.fst.property
  let i : R.arrows.category := ⟨Over.mk f, hf⟩
  let := (s.pull f).top
  let := (t.pull f).top
  let q : Tot (resFam f E) := ⟨⟨p.fst.val, hx⟩, p.snd⟩
  have h1 : Continuous (tmap (E := resFam f E) (E' := resFam f E')
      (((families X).map f.op.toLoc).toFunctor.map φ)) := h i
  have h2 : Continuous (tinc f E') := (t.tinc_isOpenEmbedding f).continuous
  have h3 : ContinuousAt (tmap φ ∘ tinc f E) q := (h2.comp h1).continuousAt
  exact (s.tinc_isOpenEmbedding f).continuousAt_iff.1 h3

lemma glue {E : Fam S} (s : ∀ i : R.arrows.category, TopStr (resFam i.obj.hom E))
    (hs : ∀ {Y : Opens X} (q : Y ⟶ S) {i j : R.arrows.category} (a : Y ⟶ i.obj.left)
      (b : Y ⟶ j.obj.left) (ha : a ≫ i.obj.hom = q) (hb : b ≫ j.obj.hom = q),
      (topDisp X).Hom ((topDisp X).pull a.op.toLoc (s i)) ((topDisp X).pull b.op.toLoc (s j))
        (Disp.can (F := families X) (fun i : R.arrows.category => i.obj.hom) E q a b ha hb)) :
    ∃ s₀ : TopStr E, ∀ i, (s₀.pull i.obj.hom).top = (s i).top := by
  -- the topologies agree on the intersections
  have hle : ∀ {Y : Opens X} (q : Y ⟶ S) {i j : R.arrows.category} (a : Y ⟶ i.obj.left)
      (b : Y ⟶ j.obj.left), ((s i).pull a).top ≤
        ((s j).pull b).top.induced (id : Tot (resFam q E) → Tot (resFam q E)) := by
    intro Y q i j a b
    have h1 := hs q a b (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have h2 : tmap (E := resFam q E) (E' := resFam q E) (Disp.can (F := families X)
        (fun i : R.arrows.category => i.obj.hom) E q a b (Subsingleton.elim _ _)
          (Subsingleton.elim _ _)) = id := by
      funext p
      exact Sigma.ext rfl (heq_of_eq (dh_dd (R := R) E q a b p.fst p.snd))
    have h3 := continuous_iff_le_induced.1 h1
    exact h3.trans (le_of_eq (congrArg (fun k => TopologicalSpace.induced k _) h2))
  let T : TopologicalSpace (Tot E) := ⨆ i, (s i).top.coinduced (tinc i.obj.hom E)
  have hO : ∀ (i j : R.arrows.category) (B : Set (Tot (resFam j.obj.hom E))),
      IsOpen[(s j).top] B → IsOpen[(s i).top] (tinc i.obj.hom E ⁻¹' (tinc j.obj.hom E '' B)) := by
    intro i j B hB
    let a : i.obj.left ⊓ j.obj.left ⟶ i.obj.left := homOfLE inf_le_left
    let b : i.obj.left ⊓ j.obj.left ⟶ j.obj.left := homOfLE inf_le_right
    have h1 : IsOpen[((s j).pull b).top] (tinc b (resFam j.obj.hom E) ⁻¹' B) := ⟨B, hB, rfl⟩
    have h2 : IsOpen[((s i).pull a).top] (tinc b (resFam j.obj.hom E) ⁻¹' B) :=
      hle (a ≫ i.obj.hom) a b _ ⟨_, h1, rfl⟩
    have h3 := (s i).isOpen_tinc_image a h2
    refine (congrArg (IsOpen[(s i).top]) ?_).mp h3
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro ⟨⟨x, e⟩, hq, h⟩
      obtain ⟨⟨y, hy⟩, e'⟩ := p
      obtain ⟨x, hx⟩ := x
      have h4 : x = y := congrArg (fun p : Tot E => p.fst.val) h
      subst h4
      have h5 : e = e' := eq_of_heq (Sigma.mk.inj h).2
      subst h5
      exact ⟨⟨⟨x, hy, hx⟩, e⟩, hq, rfl⟩
  have hc : ∀ i, @Continuous _ _ (s i).top T (tinc i.obj.hom E) := fun i =>
    continuous_iff_coinduced_le.2 (le_iSup (fun i : R.arrows.category =>
      (s i).top.coinduced (tinc i.obj.hom E)) i)
  refine ⟨⟨T, ?_⟩, fun j => le_antisymm (fun B hB => ?_) (continuous_iff_le_induced.1 (hc j))⟩
  · refine continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2 ?_
    let := (s i).top
    have h1 : Continuous (Sigma.fst : Tot (resFam i.obj.hom E) → i.obj.left) := (s i).cont
    exact Continuous.subtype_mk (continuous_subtypeVal.comp h1) _
  · refine ⟨tinc j.obj.hom E '' B, isOpen_iSup_iff.2 fun i => isOpen_coinduced.2 (hO i j B hB), ?_⟩
    exact Set.preimage_image_eq _ (tinc_injective _ _)

end TopStr

variable (X) in
theorem topDisp_isLocal : (topDisp X).IsLocal (Opens.grothendieckTopology X) where
  transport e t := TopStr.transport e t
  hom_local _ hR _ _ s t φ h := TopStr.hom_local hR s t φ h
  glue _ _ _ s hs := by
    obtain ⟨s₀, h₀⟩ := TopStr.glue s hs
    exact ⟨s₀, fun i => ⟨continuous_iff_le_induced.2 (le_of_eq
      ((h₀ i).symm.trans (@induced_id _ (s₀.pull i.obj.hom).top).symm)),
      continuous_iff_le_induced.2 (le_of_eq
      ((h₀ i).trans (@induced_id _ (s i).top).symm))⟩⟩

variable (X) in
/-- The fibre spaces over the open sets `U` of `X` form a
stack: continuous maps over `U` glue, and a descent datum of spaces over the open sets of a covering
of `U` comes from a space over `U`. See `toOver_isEquivalence` for the comparison with the
spaces over `U`. -/
theorem fibreSpaces_isStack : (topDisp X).total.IsStack (Opens.grothendieckTopology X) :=
  haveI := families_isStack X
  (topDisp_isLocal X).isStack

/-! ## Comparison with the spaces over `U` -/

/-- The space over `U` of a family of sets with a topology on the total set. -/
def toOver (U : Opens X) : (topDisp X).Obj ⟨op U⟩ ⥤ Over (TopCat.of U) where
  obj P := Over.mk (Y := @TopCat.of (Tot (U := U) P.M) (TopStr.top P.s))
    (@TopCat.ofHom _ _ (TopStr.top P.s) _ (@ContinuousMap.mk _ _ (TopStr.top P.s) _ Sigma.fst
      (TopStr.cont P.s)))
  map {P Q} a := Over.homMk (@TopCat.ofHom _ _ (TopStr.top P.s) (TopStr.top Q.s)
    (@ContinuousMap.mk _ _ (TopStr.top P.s) (TopStr.top Q.s) (tmap a.φ) a.h)) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The objects of the fibred category over `U` are the topological spaces over `U`. -/
theorem toOver_isEquivalence (U : Opens X) : (toOver U).IsEquivalence where
  faithful := ⟨fun {P Q a b} h => by
    refine Disp.Mor.ext (hom_ext_at (E := P.M) (E' := Q.M) fun x e => ?_)
    have h1 : tmap a.φ ⟨x, e⟩ = tmap b.φ ⟨x, e⟩ :=
      congrArg (fun k : (toOver U).obj P ⟶ (toOver U).obj Q => k.left (⟨x, e⟩ : Tot _)) h
    exact eq_of_heq (Sigma.mk.inj h1).2⟩
  full := ⟨fun {P Q} f => by
    let g : Tot (U := U) P.M → Tot (U := U) Q.M := fun p => f.left p
    have hg : ∀ p, (g p).fst = p.fst := fun p =>
      ConcreteCategory.congr_hom (Over.w f) (show ((toOver U).obj P).left from p)
    let φ : (P.M : Fam U) ⟶ (Q.M : Fam U) := ofMaps (E := P.M) (E' := Q.M) fun x e =>
      cast (congrArg (Q.M : Fam U) (hg ⟨x, e⟩)) (g ⟨x, e⟩).snd
    have h1 : tmap φ = g := funext fun p => Sigma.ext (hg p).symm (cast_heq _ _)
    have h2 : (topDisp X).Hom P.s Q.s φ := by
      change @Continuous _ _ (TopStr.top P.s) (TopStr.top Q.s) (tmap φ)
      rw [h1]
      exact f.left.hom.continuous
    refine ⟨⟨φ, h2⟩, Over.OverMorphism.ext (ConcreteCategory.hom_ext _ _ fun p => ?_)⟩
    exact congrFun h1 p⟩
  essSurj := ⟨fun p => by
    let E : Fam U := fun x => {t : p.left // p.hom t = x}
    let k : Tot E → p.left := fun q => q.snd.val
    let T : TopologicalSpace (Tot E) := TopologicalSpace.induced k inferInstance
    have hk : Continuous k := continuous_induced_dom
    have hf : (Sigma.fst : Tot E → U) = fun q => p.hom (k q) :=
      funext fun q => q.snd.property.symm
    let s : TopStr E := ⟨T, by
      rw [hf]
      exact p.hom.hom.continuous.comp hk⟩
    let h : Tot E ≃ₜ p.left :=
      { toFun := k
        invFun t := ⟨p.hom t, t, rfl⟩
        left_inv := by
          rintro ⟨x, t, rfl⟩
          rfl
        right_inv _ := rfl
        continuous_toFun := hk
        continuous_invFun := continuous_induced_rng.2 continuous_id }
    refine ⟨⟨E, s⟩, ⟨Over.isoMk (TopCat.isoOfHomeo h) ?_⟩⟩
    exact ConcreteCategory.hom_ext _ _ fun q => (congrFun hf q).symm⟩

end Buffalo.Topos.Stack
