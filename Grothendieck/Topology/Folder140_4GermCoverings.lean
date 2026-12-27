/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4Germs
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Covering.Basic
import Grothendieck.Attr

/-!
# Folder 140-4, pages 241 to 246: the coverings of a germ of spaces

A covering of the germ `𝒮 = (S, Φ)` is a covering `E → U` of an element `U` of `Φ`; the morphisms
are the germs of the morphisms of coverings. This is the direct limit (47) of page 241, and `Cov 𝒮`
here.

## Main results

* `toOver`, `toOver_full`, `toOver_faithful`: the functor (54) from the coverings of `𝒮` to the
  germs over `𝒮` is fully faithful (pages 245, 246);
* `const`: the functor (48) of page 242, `E ↦ S × E`; `𝒮` is `0`-connected if it is fully faithful,
  and `1`-connected if it is an equivalence;
* `zeroConnected_iff`: the criterion 1°) of page 242 for `0`-connected germs, on a locally connected
  space, when `Φ` has a basis of open sets;
* `oneConnected_atPoint`: the germ of `X` at `x` is `1`-connected (NB of page 244), when `X` is
  locally connected. The page says that this is always so; `not_full_const` is an example of a
  space, the one-point compactification of `ℕ`, for which `const` is not full.

The criterion 2°) of page 242 is in `Folder140_4GermOneConnected`. The coverings of a germ
as a multigaloisian category are in `Folder140_4GermGalois`, for a germ with a universal covering.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 241–246,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set Opposite

universe u

/-- A covering of the germ `(S, Φ)`: a covering of an element of `Φ`. -/
structure Cov (𝒮 : SpaceGerm.{u}) : Type (u + 1) where
  /-- The element of `Φ`. -/
  base : Set 𝒮
  base_mem : base ∈ 𝒮.filter
  /-- The covering space. -/
  E : Type u
  [top : TopologicalSpace E]
  /-- The covering map. -/
  p : E → base
  covering : IsCoveringMap p

namespace Cov

open SpaceGerm

variable {𝒮 : SpaceGerm.{u}} {A B C D : Cov 𝒮}

instance (A : Cov 𝒮) : TopologicalSpace A.E := A.top

/-- The projection on `S`. -/
def proj (A : Cov 𝒮) (e : A.E) : 𝒮 := A.p e

lemma continuous_proj (A : Cov 𝒮) : Continuous A.proj :=
  continuous_subtypeVal.comp A.covering.continuous

/-- A morphism of coverings over an element `W` of `Φ`. -/
structure RevRep (A B : Cov 𝒮) where
  /-- The element of `Φ`. -/
  W : Set 𝒮
  W_mem : W ∈ 𝒮.filter
  /-- The map, on the part of `A` over `W`. -/
  toFun : A.proj ⁻¹' W → B.E
  continuous_toFun : Continuous toFun
  proj_toFun : ∀ x, B.proj (toFun x) = A.proj x

lemma RevRep.mem_iff (f : RevRep A B) (x) (T : Set 𝒮) :
    B.proj (f.toFun x) ∈ T ↔ A.proj x ∈ T := by rw [f.proj_toFun]

/-- Two morphisms are identified if they agree over an element of `Φ`. -/
instance RevRep.setoid (A B : Cov 𝒮) : Setoid (RevRep A B) where
  r f g := ∃ T ∈ 𝒮.filter, ∀ x, A.proj x ∈ T → ∃ (h : A.proj x ∈ f.W) (h' : A.proj x ∈ g.W),
    f.toFun ⟨x, h⟩ = g.toFun ⟨x, h'⟩
  iseqv :=
    { refl := fun f => ⟨_, f.W_mem, fun _ h => ⟨h, h, rfl⟩⟩
      symm := fun ⟨W, hW, h⟩ => ⟨W, hW, fun x hx =>
        ⟨(h x hx).choose_spec.choose, (h x hx).choose, (h x hx).choose_spec.choose_spec.symm⟩⟩
      trans := fun ⟨W, hW, h⟩ ⟨W', hW', h'⟩ => ⟨W ∩ W', inter_mem hW hW', fun x hx => by
        obtain ⟨a, _, e⟩ := h x hx.1
        obtain ⟨_, b, e'⟩ := h' x hx.2
        exact ⟨a, b, e.trans e'⟩⟩ }

/-- The identity. -/
def RevRep.id (A : Cov 𝒮) : RevRep A A where
  W := univ
  W_mem := univ_mem
  toFun x := x
  continuous_toFun := continuous_subtypeVal
  proj_toFun _ := rfl

/-- The composite, over `W ∩ W′`. -/
def RevRep.comp (f : RevRep A B) (g : RevRep B C) : RevRep A C where
  W := f.W ∩ g.W
  W_mem := inter_mem f.W_mem g.W_mem
  toFun x := g.toFun ⟨f.toFun ⟨x, x.property.1⟩,
    (f.mem_iff _ _).2 x.property.2⟩
  continuous_toFun := g.continuous_toFun.comp <| Continuous.subtype_mk
    (f.continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _)) _
  proj_toFun x := (g.proj_toFun _).trans (f.proj_toFun ⟨x, x.property.1⟩)

/-- The category of the coverings of a germ, (47), page 241. -/
@[montpellier "140-4, 241"]
instance : Category (Cov 𝒮) where
  Hom A B := Quotient (RevRep.setoid A B)
  id A := ⟦RevRep.id A⟧
  comp := Quotient.map₂ RevRep.comp fun f f' ⟨T, hT, h⟩ g g' ⟨T', hT', h'⟩ =>
    ⟨_, inter_mem hT hT', fun x ⟨hx, hx'⟩ => by
      obtain ⟨a, b, e⟩ := h x hx
      have e0 := f.mem_iff ⟨x, a⟩
      obtain ⟨c, d, e'⟩ := h' (f.toFun ⟨x, a⟩) ((e0 _).2 hx')
      refine ⟨⟨a, (e0 _).1 c⟩, ⟨b, (e0 _).1 d⟩, e'.trans ?_⟩
      change g'.toFun ⟨_, d⟩ = g'.toFun ⟨_, _⟩
      congr 2⟩
  id_comp f := Quotient.inductionOn f fun f =>
    Quotient.sound ⟨_, f.W_mem, fun _ h => ⟨⟨mem_univ _, h⟩, h, rfl⟩⟩
  comp_id f := Quotient.inductionOn f fun f =>
    Quotient.sound ⟨_, f.W_mem, fun _ h => ⟨⟨h, mem_univ _⟩, h, rfl⟩⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h =>
    Quotient.sound ⟨_, ((f.comp g).comp h).W_mem, fun _ ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h1, h2, h3⟩, rfl⟩⟩

/-- The class of a morphism over an element of `Φ`. -/
def RevRep.hom (f : RevRep A B) : A ⟶ B := Quotient.mk _ f

lemma exists_revRep (f : A ⟶ B) : ∃ g : RevRep A B, g.hom = f := Quotient.exists_rep f

lemma RevRep.hom_eq_iff {f g : RevRep A B} : f.hom = g.hom ↔ ∃ T ∈ 𝒮.filter, ∀ x,
    A.proj x ∈ T → ∃ (h : A.proj x ∈ f.W) (h' : A.proj x ∈ g.W),
      f.toFun ⟨x, h⟩ = g.toFun ⟨x, h'⟩ :=
  Quotient.eq (r := RevRep.setoid A B)

/-! ## The functor (54) -/

/-- The germ defined by a covering: the total space with the inverse image of `Φ`, page 245. -/
@[montpellier "140-4, 245"]
def germ (A : Cov 𝒮) : SpaceGerm.{u} := ⟨A.E, comap A.proj 𝒮.filter⟩

/-- The projection of the germ of a covering on `𝒮`. -/
def projHom (A : Cov 𝒮) : A.germ ⟶ 𝒮 :=
  (Rep.ofMap (𝒮 := A.germ) A.proj A.continuous_proj tendsto_comap).hom

/-- The morphism of germs defined by a morphism of coverings. -/
def RevRep.toRep (f : RevRep A B) : Rep A.germ B.germ where
  dom := A.proj ⁻¹' f.W
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  preimage_mem := fun _ ⟨_, hT, hV⟩ => ⟨_, inter_mem f.W_mem hT, fun x hx =>
    ⟨hx.1, hV ((f.mem_iff ⟨x, hx.1⟩ _).2 hx.2)⟩⟩

lemma RevRep.toRep_comp_projHom (f : RevRep A B) : f.toRep.hom ≫ B.projHom = A.projHom :=
  Rep.hom_eq_iff.2 ⟨_, preimage_mem_comap f.W_mem, fun x hx =>
    ⟨⟨hx, mem_univ _⟩, mem_univ _, f.proj_toFun ⟨x, hx⟩⟩⟩

/-- The functor (54) of page 246, from the coverings of `𝒮` to the germs over `𝒮`. -/
@[montpellier "140-4, 246"]
def toOver : Cov 𝒮 ⥤ Over 𝒮 where
  obj A := Over.mk A.projHom
  map {A B} := Quotient.lift (fun f : RevRep A B => Over.homMk f.toRep.hom f.toRep_comp_projHom)
    fun _ _ ⟨_, hT, h⟩ => Over.OverMorphism.ext
      (Rep.hom_eq_iff.2 ⟨_, preimage_mem_comap hT, h⟩)
  map_id _ := Over.OverMorphism.ext rfl
  map_comp f g := Quotient.inductionOn₂ f g fun f g => Over.OverMorphism.ext <|
    Rep.hom_eq_iff.2 ⟨_, preimage_mem_comap (inter_mem f.W_mem g.W_mem), fun x hx =>
      ⟨hx, ⟨hx.1, (f.mem_iff ⟨x, hx.1⟩ _).2 hx.2⟩, rfl⟩⟩

/-- Page 246: the functor (54) is faithful. -/
@[montpellier "140-4, 246"]
instance toOver_faithful : (toOver (𝒮 := 𝒮)).Faithful := ⟨fun {A B} f g h => by
  obtain ⟨f, rfl⟩ := exists_revRep f
  obtain ⟨g, rfl⟩ := exists_revRep g
  have h1 : f.toRep.hom = g.toRep.hom := congrArg CommaMorphism.left h
  obtain ⟨_, ⟨T, hT, hT'⟩, h⟩ := Rep.hom_eq_iff.1 h1
  exact RevRep.hom_eq_iff.2 ⟨T, hT, fun x hx => h x (hT' hx)⟩⟩

/-- Page 246: the functor (54) is full. -/
@[montpellier "140-4, 246"]
instance toOver_full : (toOver (𝒮 := 𝒮)).Full := ⟨fun {A B} k => by
  obtain ⟨r, hr⟩ : ∃ r : Rep A.germ B.germ, r.hom = k.left := exists_rep _
  have h1 : r.hom ≫ B.projHom = A.projHom := by
    rw [hr]
    exact Over.w k
  obtain ⟨_, ⟨T, hT, hT'⟩, h⟩ := Rep.hom_eq_iff.1 h1
  have h2 : ∀ x : A.E, A.proj x ∈ T → x ∈ r.dom := fun x hx => (h x (hT' hx)).choose.choose
  let f : RevRep A B :=
    { W := T
      W_mem := hT
      toFun := fun x => r.toFun ⟨x.val, h2 x.val x.property⟩
      continuous_toFun := r.continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _)
      proj_toFun := fun x => (h x.val (hT' x.property)).choose_spec.choose_spec }
  refine ⟨f.hom, Over.OverMorphism.ext (Eq.trans ?_ hr)⟩
  exact Rep.hom_eq_iff.2 ⟨_, preimage_mem_comap hT, fun x hx => ⟨hx, h2 x hx, rfl⟩⟩⟩

/-! ## The constant coverings -/

/-- A set with the discrete topology. -/
def Disc (E : Type u) : Type u := E

instance (E : Type u) : TopologicalSpace (Disc E) := ⊥

instance (E : Type u) : DiscreteTopology (Disc E) := ⟨rfl⟩

/-- The identity of `E`. -/
def toDisc {E : Type u} (e : E) : Disc E := e

lemma continuous_toDisc {T E : Type*} [TopologicalSpace T] [DiscreteTopology T] (g : T → E) :
    Continuous fun t => toDisc (g t) := continuous_of_discreteTopology

variable (𝒮) in
/-- The constant covering of value `E`. -/
def constCov (E : Type u) : Cov 𝒮 where
  base := univ
  base_mem := univ_mem
  E := 𝒮 × Disc E
  p x := ⟨x.1, mem_univ _⟩
  covering := fun x => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Disc E)
    ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ,
      { toFun := fun e => (⟨⟨e.val.1, mem_univ _⟩, mem_univ _⟩, e.val.2)
        invFun := fun e => ⟨(e.1.val.val, e.2), mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ => rfl⟩

variable (𝒮) in
lemma continuous_fst_constCov (E : Type u) : Continuous fun x : (constCov 𝒮 E).E => x.1 :=
  continuous_fst (X := 𝒮) (Y := Disc E)

variable (𝒮) in
lemma continuous_snd_constCov (E : Type u) : Continuous fun x : (constCov 𝒮 E).E => x.2 :=
  continuous_snd (X := 𝒮) (Y := Disc E)

/-- The morphism of constant coverings `(s, e) ↦ (s, c(s, e))`, over an element `W` of `Φ`. -/
def constRepOf {E F : Type u} (W : Set 𝒮) (hW : W ∈ 𝒮.filter) (c : W × Disc E → Disc F)
    (hc : Continuous c) : RevRep (constCov 𝒮 E) (constCov 𝒮 F) where
  W := W
  W_mem := hW
  toFun x := (x.val.1, c (⟨x.val.1, x.property⟩, x.val.2))
  continuous_toFun := Continuous.prodMk (X := 𝒮) (Y := Disc F)
    ((continuous_fst_constCov 𝒮 E).comp continuous_subtypeVal) <| hc.comp <|
      (Continuous.subtype_mk ((continuous_fst_constCov 𝒮 E).comp continuous_subtypeVal) _).prodMk
        ((continuous_snd_constCov 𝒮 E).comp continuous_subtypeVal)
  proj_toFun _ := rfl

/-- The morphism of constant coverings defined by a map. -/
def constRep {E F : Type u} (g : E → F) : RevRep (constCov 𝒮 E) (constCov 𝒮 F) :=
  constRepOf univ univ_mem (fun x => toDisc (g x.2)) <|
    (continuous_toDisc (T := Disc E) g).comp continuous_snd

variable (𝒮) in
/-- The functor (48) of page 242, `E ↦` the constant covering of value `E`. -/
@[montpellier "140-4, 242"]
def const : Type u ⥤ Cov 𝒮 where
  obj := constCov 𝒮
  map g := (constRep g).hom
  map_id _ := RevRep.hom_eq_iff.2 ⟨univ, univ_mem, fun _ _ => ⟨mem_univ _, mem_univ _, rfl⟩⟩
  map_comp f g := (RevRep.hom_eq_iff (g := (constRep f).comp (constRep g))).2
    ⟨univ, univ_mem, fun _ _ => ⟨mem_univ _, ⟨mem_univ _, mem_univ _⟩, rfl⟩⟩

variable (𝒮) in
/-- Page 242: a germ is `0`-connected if the functor (48) is fully faithful. -/
@[montpellier "140-4, 242"]
def ZeroConnected : Prop := (const 𝒮).Full ∧ (const 𝒮).Faithful

variable (𝒮) in
/-- Page 242: a germ is `1`-connected if the functor (48) is an equivalence. -/
@[montpellier "140-4, 242"]
def OneConnected : Prop := (const 𝒮).IsEquivalence

/-- A morphism of constant coverings, in coordinates. -/
lemma fst_toFun {E F : Type u} (f : RevRep (constCov 𝒮 E) (constCov 𝒮 F)) (s : 𝒮) (hs : s ∈ f.W)
    (e : Disc E) : (f.toFun ⟨(s, e), hs⟩).1 = s := f.proj_toFun ⟨(s, e), hs⟩

/-- Page 242, 1°), sufficiency: it holds for any space and any filter. -/
theorem zeroConnected_of (h : ∀ U ∈ 𝒮.filter, ∃ V ∈ 𝒮.filter, V ⊆ U ∧ V.Nonempty ∧
    ∀ x ∈ V, ∀ y ∈ V, connectedComponentIn U x = connectedComponentIn U y) : ZeroConnected 𝒮 := by
  constructor
  · refine ⟨fun {E F} k => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f : RevRep (constCov 𝒮 E) (constCov 𝒮 F), f.hom = k := exists_revRep k
    obtain ⟨V, hV, hVW, ⟨s₀, hs₀⟩, hc⟩ := h f.W f.W_mem
    refine ⟨TypeCat.ofHom fun e => (f.toFun ⟨(s₀, e), hVW hs₀⟩).2, ?_⟩
    refine RevRep.hom_eq_iff.2 ⟨V, hV, ?_⟩
    rintro ⟨s, e⟩ hs
    refine ⟨mem_univ _, hVW hs, Prod.ext (fst_toFun f s (hVW hs) e).symm ?_⟩
    have h1 : IsPreconnected ((Subtype.val : f.W → 𝒮) ⁻¹' connectedComponentIn f.W s₀) := by
      rw [connectedComponentIn_eq_image (hVW hs₀),
        preimage_image_eq _ Subtype.val_injective]
      exact isPreconnected_connectedComponent
    have h2 : Continuous fun x : f.W => (f.toFun ⟨(x.val, e), x.property⟩).2 :=
      continuous_snd.comp <| f.continuous_toFun.comp <| Continuous.subtype_mk
        (continuous_subtypeVal.prodMk continuous_const) _
    have h3 : s ∈ connectedComponentIn f.W s₀ :=
      hc s hs s₀ hs₀ ▸ mem_connectedComponentIn (hVW hs)
    exact h1.constant h2.continuousOn (x := ⟨s₀, hVW hs₀⟩) (y := ⟨s, hVW hs⟩)
      (mem_connectedComponentIn (hVW hs₀)) h3
  · refine ⟨fun {E F} g g' hg => ?_⟩
    obtain ⟨T, hT, h1⟩ := RevRep.hom_eq_iff.1 hg
    obtain ⟨V, -, hVT, ⟨s, hs⟩, -⟩ := h T hT
    ext e
    exact congrArg Prod.snd (h1 (s, e) (hVT hs)).choose_spec.choose_spec

/-- Page 242, 1°): on a locally connected space `S`, the germ `(S, Φ)` is `0`-connected if and only
if every element `U` of `Φ` contains a nonempty element `V` of `Φ` such that `π₀(V) → π₀(U)` is
constant. The page does not say that `Φ` has a basis of open sets, which we assume. -/
@[montpellier "140-4, 242"]
theorem zeroConnected_iff [LocallyConnectedSpace 𝒮] (hΦ : ∀ U ∈ 𝒮.filter, interior U ∈ 𝒮.filter) :
    ZeroConnected 𝒮 ↔ ∀ U ∈ 𝒮.filter, ∃ V ∈ 𝒮.filter, V ⊆ U ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ y ∈ V, connectedComponentIn U x = connectedComponentIn U y := by
  refine ⟨fun ⟨hf, hf'⟩ U hU => ?_, zeroConnected_of⟩
  have hne : ∀ V ∈ 𝒮.filter, V.Nonempty := by
    intro V hV
    by_contra hV'
    rw [not_nonempty_iff_eq_empty] at hV'
    let a : Bool → PUnit.{u + 1} → ULift.{u} Bool := fun b _ => .up b
    have h1 : (const 𝒮).map (TypeCat.ofHom (a true)) = (const 𝒮).map (TypeCat.ofHom (a false)) :=
      RevRep.hom_eq_iff.2 ⟨V, hV, fun x hx => absurd hx (hV' ▸ notMem_empty _)⟩
    have h2 := congrArg (fun g => (TypeCat.homEquiv g) PUnit.unit) ((const 𝒮).map_injective h1)
    exact Bool.noConfusion (congrArg ULift.down h2)
  let U₀ := interior U
  have : LocallyConnectedSpace U₀ := isOpen_interior.locallyConnectedSpace
  have : DiscreteTopology (ConnectedComponents U₀) :=
    ConnectedComponents.discreteTopology_iff.2 fun x => isOpen_connectedComponent
  let f : RevRep (constCov 𝒮 PUnit.{u + 1}) (constCov 𝒮 (ConnectedComponents U₀)) :=
    constRepOf U₀ (hΦ U hU) (fun x => toDisc (ConnectedComponents.mk x.1)) <|
      (continuous_toDisc (T := ConnectedComponents U₀) id).comp
        (ConnectedComponents.continuous_coe.comp continuous_fst)
  obtain ⟨g, hg⟩ := (const 𝒮).map_surjective
    (X := PUnit.{u + 1}) (Y := ConnectedComponents U₀) f.hom
  obtain ⟨T, hT, h⟩ := RevRep.hom_eq_iff.1 hg
  have h1 : ∀ x (hx : x ∈ T ∩ U₀), (ConnectedComponents.mk ⟨x, hx.2⟩ : ConnectedComponents U₀) =
      g PUnit.unit := fun x hx =>
    (congrArg Prod.snd (h (x, PUnit.unit) hx.1).choose_spec.choose_spec).symm
  refine ⟨T ∩ U₀, inter_mem hT (hΦ U hU), fun x hx => interior_subset hx.2,
    hne _ (inter_mem hT (hΦ U hU)), fun x hx y hy => ?_⟩
  have h2 : connectedComponent (⟨x, hx.2⟩ : U₀) = connectedComponent ⟨y, hy.2⟩ :=
    ConnectedComponents.coe_eq_coe.1 ((h1 x hx).trans (h1 y hy).symm)
  refine connectedComponentIn_eq (connectedComponentIn_mono x interior_subset ?_)
  rw [connectedComponentIn_eq_image hx.2, h2]
  exact ⟨⟨y, hy.2⟩, mem_connectedComponent, rfl⟩

/-! ## The germ of a space at a point -/

section Point

variable {X : Type u} [TopologicalSpace X] (x : X)

/-- The germ of `X` at `x`. -/
abbrev atPoint : SpaceGerm.{u} := ⟨X, 𝓝 x⟩

/-- A covering of the germ of `X` at `x` is constant. -/
lemma essSurj_const : (const (atPoint x)).EssSurj := by
  refine ⟨fun A => ?_⟩
  have hx : x ∈ A.base := mem_of_mem_nhds A.base_mem
  let I := A.p ⁻¹' {⟨x, hx⟩}
  have hI : IsEvenlyCovered A.p ⟨x, hx⟩ I := A.covering ⟨x, hx⟩
  have := hI.1
  have hd : IsEvenlyCovered A.p ⟨x, hx⟩ (Disc I) := hI.of_fiber_homeomorph
    { toFun := toDisc
      invFun := fun i => i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  obtain ⟨-, U, hxU, hU, -, H, hH⟩ := hd
  let V : Set (atPoint x) := Subtype.val '' U
  have hV : V ∈ 𝓝 x := by
    have h1 := image_mem_map (m := (Subtype.val : A.base → X)) (hU.mem_nhds hxU)
    rwa [map_nhds_subtypeVal, nhdsWithin_eq_nhds.2 A.base_mem] at h1
  have hm : ∀ y ∈ V, ∃ h : y ∈ A.base, ⟨y, h⟩ ∈ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  have hm' : ∀ e, A.proj e ∈ V → A.p e ∈ U := fun e he => (hm _ he).choose_spec
  let l : V → U := fun y => ⟨⟨y.val, (hm _ y.property).choose⟩, (hm _ y.property).choose_spec⟩
  have hl : Continuous l :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _
  let f : RevRep (constCov (atPoint x) I) A :=
    { W := V
      W_mem := hV
      toFun := fun y => (H.symm (l ⟨y.val.1, y.property⟩, y.val.2)).val
      continuous_toFun := continuous_subtypeVal.comp <| H.symm.continuous.comp <|
        (hl.comp (Continuous.subtype_mk ((continuous_fst_constCov _ I).comp
          continuous_subtypeVal) _)).prodMk
            ((continuous_snd_constCov _ I).comp continuous_subtypeVal)
      proj_toFun := fun y => by
        have h1 := hH (H.symm (l ⟨y.val.1, y.property⟩, y.val.2))
        rw [H.apply_symm_apply] at h1
        exact (congrArg Subtype.val h1).symm }
  let g : RevRep A (constCov (atPoint x) I) :=
    { W := V
      W_mem := hV
      toFun := fun e => (A.proj e, (H ⟨e, hm' e e.property⟩).2)
      continuous_toFun := Continuous.prodMk (X := X) (Y := Disc I)
        (A.continuous_proj.comp continuous_subtypeVal) <|
          continuous_snd.comp <| H.continuous.comp <| Continuous.subtype_mk continuous_subtypeVal _
      proj_toFun := fun _ => rfl }
  refine ⟨I, ⟨⟨f.hom, g.hom, ?_, ?_⟩⟩⟩
  · refine (RevRep.hom_eq_iff (f := f.comp g) (g := RevRep.id _)).2 ⟨V, hV, fun y hy => ?_⟩
    refine ⟨⟨hy, hy⟩, mem_univ _, Prod.ext (f.proj_toFun ⟨y, hy⟩) ?_⟩
    change (H ⟨(H.symm _).val, _⟩).2 = y.2
    rw [Subtype.coe_eta, H.apply_symm_apply]
  · refine (RevRep.hom_eq_iff (f := g.comp f) (g := RevRep.id _)).2 ⟨V, hV, fun e he => ?_⟩
    refine ⟨⟨he, he⟩, mem_univ _, ?_⟩
    change (H.symm (_, (H ⟨e, _⟩).2)).val = e
    have h1 : H.symm (⟨A.p e, hm' e he⟩, (H ⟨e, hm' e he⟩).2) = ⟨e, hm' e he⟩ := by
      rw [H.symm_apply_eq]
      exact Prod.ext (Subtype.ext (hH ⟨e, hm' e he⟩).symm) rfl
    exact congrArg Subtype.val h1

/-- Page 244, NB: the germ of `X` at `x` is `1`-connected. We assume that `X` is locally connected;
see `not_full_const`. -/
@[montpellier "140-4, 244"]
theorem oneConnected_atPoint [LocallyConnectedSpace X] : OneConnected (atPoint x) := by
  have h : ZeroConnected (atPoint x) := zeroConnected_of fun U hU => by
    refine ⟨connectedComponentIn U x, connectedComponentIn_mem_nhds hU,
      connectedComponentIn_subset _ _,
      ⟨x, mem_connectedComponentIn (mem_of_mem_nhds hU)⟩, fun y hy z hz => ?_⟩
    rw [← connectedComponentIn_eq hy, ← connectedComponentIn_eq hz]
  have h1 := h.1
  have h2 := h.2
  have h3 := essSurj_const x
  exact {}

/-- For the one-point compactification of `ℕ`, the germ at the point at infinity is not
`0`-connected, hence not `1`-connected: the functor (48) is not full. The morphism of constant
coverings `(s, e) ↦ (s, s ≤ e)` comes from no map. We have found this example on no page. -/
theorem not_full_const : ¬ (const (atPoint (OnePoint.infty : OnePoint ℕ))).Full := by
  intro h
  let c : OnePoint ℕ → ℕ → Prop := fun s e => ∃ n : ℕ, n ≤ e ∧ (n : OnePoint ℕ) = s
  have hc : ∀ e, IsClopen {s | c s e} := fun e =>
    ⟨((finite_le_nat e).image _).isClosed,
      OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete {n : ℕ | n ≤ e})⟩
  have h2 : Continuous fun y : ↥(univ : Set (OnePoint ℕ)) × Disc ℕ =>
      toDisc (c y.1.val y.2) := by
    refine continuous_prod_of_discrete_right.2 fun e => ?_
    refine continuous_discrete_rng.2 fun P => ?_
    have h3 : (fun s : ↥(univ : Set (OnePoint ℕ)) => toDisc (c s.val e)) ⁻¹' {P} =
        Subtype.val ⁻¹' {s | c s e ↔ P} := by
      ext s
      exact eq_iff_iff
    rw [h3]
    refine IsOpen.preimage continuous_subtypeVal ?_
    rcases Classical.em P with hP | hP
    · convert (hc e).isOpen using 1
      ext s
      exact iff_true_right hP
    · convert (hc e).compl.isOpen using 1
      ext s
      exact iff_false_right hP
  let f := constRepOf (𝒮 := atPoint (OnePoint.infty : OnePoint ℕ)) (E := ℕ) (F := Prop)
    univ univ_mem _ h2
  obtain ⟨g, hg⟩ := h.map_surjective (X := ℕ) (Y := Prop) f.hom
  obtain ⟨T, hT, h1⟩ := RevRep.hom_eq_iff.1 hg
  have h2 : ∀ s ∈ T, ∀ e : ℕ, g e = c s e := fun s hs e =>
    congrArg Prod.snd (h1 (s, e) hs).choose_spec.choose_spec
  have h3 : ∀ᶠ n : ℕ in atTop, (n : OnePoint ℕ) ∈ T := by
    have := OnePoint.tendsto_coe_infty (X := ℕ)
    rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this
    exact this.eventually hT
  obtain ⟨n, hn⟩ := h3.exists
  have h4 : c n n := ⟨n, le_rfl, rfl⟩
  rw [← h2 n hn, h2 _ (mem_of_mem_nhds hT)] at h4
  obtain ⟨m, -, hm⟩ := h4
  exact OnePoint.coe_ne_infty m hm

end Point

end Cov

end Grothendieck.Folder140_4Germs
