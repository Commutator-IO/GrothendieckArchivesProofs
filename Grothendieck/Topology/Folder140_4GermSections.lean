/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermPullback
import Grothendieck.Attr

/-!
# Folder 140-4, page 243: the universal coverings of a germ

A covering `X` of a germ `𝒮 = (S, Φ)` is called universal here if its germ is `1`-connected and its
projection is surjective over an element of `Φ` (`IsUniversal`).

The morphisms from `X` to a covering `E` of `𝒮` are given by sections over elements of `Φ` which
depend on the morphism. This file shows that one element `T` of `Φ` is enough for all of them
(`exists_sects`): there is one family of maps `s_f : X|_T → E`, with `f` in `Hom(X, E)`, such that
`s_f` represents `f` and that `f ↦ s_f(x)` is a bijection of `Hom(X, E)` on the fibre of `E` over
the image of `x`. The family is unique up to the choice of `T` (`exists_uniform`).

These lemmas are ours. They are used in `Folder140_4GermGalois` for the equivalence (51) of
page 244.

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 243, 247,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set

universe u

namespace Cov

open SpaceGerm

variable {𝒮 : SpaceGerm.{u}}

/-- The filter of a `0`-connected germ is proper. -/
lemma neBot_of_zeroConnected (h : ZeroConnected 𝒮) : 𝒮.filter.NeBot := by
  have hf := h.2
  refine ⟨fun h0 => ?_⟩
  have hV : (∅ : Set 𝒮) ∈ 𝒮.filter := h0 ▸ mem_bot
  let a : Bool → PUnit.{u + 1} → ULift.{u} Bool := fun b _ => .up b
  have h1 : (const 𝒮).map (TypeCat.ofHom (a true)) = (const 𝒮).map (TypeCat.ofHom (a false)) :=
    RevRep.hom_eq_iff.2 ⟨∅, hV, fun x hx => absurd hx (notMem_empty _)⟩
  have h2 := congrArg (fun g => (TypeCat.homEquiv g) PUnit.unit) ((const 𝒮).map_injective h1)
  exact Bool.noConfusion (congrArg ULift.down h2)

lemma OneConnected.zeroConnected (h : OneConnected 𝒮) : ZeroConnected 𝒮 :=
  have : (const 𝒮).IsEquivalence := h
  ⟨inferInstance, inferInstance⟩

/-- A covering of `𝒮` is universal if its germ is `1`-connected and if it is surjective over an
element of `Φ`. -/
@[montpellier "140-4, 247"]
def IsUniversal (X : Cov 𝒮) : Prop := OneConnected X.germ ∧ range X.proj ∈ 𝒮.filter

/-! ## The morphisms over a fixed element of `Φ` -/

/-- The continuous maps from the part of `X` over `T` to `E`, over `𝒮`. -/
structure Sect (X E : Cov 𝒮) (T : Set 𝒮) where
  /-- The map. -/
  toFun : X.proj ⁻¹' T → E.E
  continuous_toFun : Continuous toFun
  proj_toFun : ∀ x, E.proj (toFun x) = X.proj x

namespace Sect

variable {X Y E : Cov 𝒮} {T T' : Set 𝒮}

/-- The morphism over `T`. -/
def rep (k : Sect X E T) (hT : T ∈ 𝒮.filter) : RevRep X E :=
  ⟨T, hT, k.toFun, k.continuous_toFun, k.proj_toFun⟩

/-- The morphism of coverings defined by `k`. -/
def cls (k : Sect X E T) (hT : T ∈ 𝒮.filter) : X ⟶ E := (k.rep hT).hom

/-- The restriction. -/
def restr (k : Sect X E T) (h : T' ⊆ T) : Sect X E T' :=
  ⟨fun x => k.toFun ⟨x, h x.property⟩,
    k.continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _),
    fun x => k.proj_toFun ⟨x, h x.property⟩⟩

lemma mem_proj (k : Sect X Y T) (x : X.proj ⁻¹' T) : k.toFun x ∈ Y.proj ⁻¹' T := by
  rw [mem_preimage, k.proj_toFun]
  exact x.property

/-- The composite. -/
def comp (k : Sect X Y T) (l : Sect Y E T) : Sect X E T :=
  ⟨fun x => l.toFun ⟨k.toFun x, k.mem_proj x⟩,
    l.continuous_toFun.comp (Continuous.subtype_mk k.continuous_toFun _),
    fun x => (l.proj_toFun _).trans (k.proj_toFun x)⟩

lemma cls_comp (k : Sect X Y T) (l : Sect Y E T) (hT : T ∈ 𝒮.filter) :
    (k.comp l).cls hT = k.cls hT ≫ l.cls hT :=
  (RevRep.hom_eq_iff (g := (k.rep hT).comp (l.rep hT))).2 ⟨T, hT, fun _ hx => ⟨hx, ⟨hx, hx⟩, rfl⟩⟩

lemma cls_restr (k : Sect X E T) (h : T' ⊆ T) (hT : T ∈ 𝒮.filter) (hT' : T' ∈ 𝒮.filter) :
    (k.restr h).cls hT' = k.cls hT :=
  RevRep.hom_eq_iff.2 ⟨T', hT', fun _ hx => ⟨hx, h hx, rfl⟩⟩

variable (X T) in
/-- The identity over `T`. -/
def one : Sect X X T := ⟨Subtype.val, continuous_subtypeVal, fun _ => rfl⟩

lemma cls_one (hT : T ∈ 𝒮.filter) : (one X T).cls hT = 𝟙 X :=
  (RevRep.hom_eq_iff (g := RevRep.id X)).2 ⟨T, hT, fun _ hx => ⟨hx, mem_univ _, rfl⟩⟩

lemma cls_eq_iff (k : Sect X E T) (l : Sect X E T') (hT : T ∈ 𝒮.filter) (hT' : T' ∈ 𝒮.filter) :
    k.cls hT = l.cls hT' ↔ ∃ V ∈ 𝒮.filter, ∀ x, X.proj x ∈ V → ∃ h h',
      k.toFun ⟨x, h⟩ = l.toFun ⟨x, h'⟩ := RevRep.hom_eq_iff

lemma exists_cls (f : X ⟶ E) : ∃ (T : Set 𝒮) (hT : T ∈ 𝒮.filter) (k : Sect X E T),
    k.cls hT = f := by
  obtain ⟨g, rfl⟩ := exists_revRep f
  exact ⟨g.W, g.W_mem, ⟨g.toFun, g.continuous_toFun, g.proj_toFun⟩, rfl⟩

end Sect

variable {X : Cov 𝒮}

/-- If the germ of `X` is `0`-connected, a family of locally constant functions on a part `X|_T` of
`X` is constant on a smaller part, which does not depend on the member of the family. -/
lemma exists_const (hX : ZeroConnected X.germ) {F F' : Type u} {T : Set 𝒮} (hT : T ∈ 𝒮.filter)
    (c : F → X.proj ⁻¹' T → Disc F') (hc : ∀ f, Continuous (c f)) :
    ∃ T' ∈ 𝒮.filter, ∃ (h : T' ⊆ T) (φ : F → F'), ∀ f x (hx : X.proj x ∈ T'),
      c f ⟨x, h hx⟩ = φ f := by
  have hf := hX.1
  let k := constRepOf (𝒮 := X.germ) (E := F) (F := F') (X.proj ⁻¹' T) (preimage_mem_comap hT)
    (fun y => c y.2 y.1) (continuous_prod_of_discrete_right.2 hc)
  obtain ⟨g, hg⟩ := (const X.germ).map_surjective (X := F) (Y := F') k.hom
  obtain ⟨T₁, ⟨T₂, hT₂, h₂⟩, h⟩ := RevRep.hom_eq_iff.1 hg
  exact ⟨T₂ ∩ T, inter_mem hT₂ hT, inter_subset_right, g, fun f x hx =>
    (congrArg Prod.snd (h (x, f) (h₂ hx.1)).choose_spec.choose_spec).symm⟩

section Triv

variable {E : Cov 𝒮} {F₀ F : Type u} {T₀ T : Set 𝒮}

/-- Every family of sections over `T` comes, over a smaller element of `Φ`, from a family which is a
bijection on each fibre. -/
lemma exists_factor (hX : ZeroConnected X.germ) (hT₀ : T₀ ∈ 𝒮.filter) (s : F₀ → Sect X E T₀)
    (hs : ∀ x e, E.proj e = X.proj x.val → ∃! f, (s f).toFun x = e) (hT : T ∈ 𝒮.filter)
    (m : F → Sect X E T) : ∃ T' ∈ 𝒮.filter, ∃ (h₀ : T' ⊆ T₀) (h : T' ⊆ T) (φ : F → F₀),
      ∀ f x (hx : X.proj x ∈ T'), (m f).toFun ⟨x, h hx⟩ = (s (φ f)).toFun ⟨x, h₀ hx⟩ := by
  let V := T₀ ∩ T
  have h1 : ∀ f (x : X.proj ⁻¹' V), ∃! a, (s a).toFun ⟨x, x.property.1⟩ =
      (m f).toFun ⟨x, x.property.2⟩ := fun f x => hs _ _ ((m f).proj_toFun _)
  let c : F → X.proj ⁻¹' V → Disc F₀ := fun f x => (h1 f x).choose
  have hc : ∀ f, Continuous (c f) := fun f => by
    refine continuous_def.2 fun O _ => isOpen_iff_mem_nhds.2 fun x hx => ?_
    let k := (s (c f x)).restr (inter_subset_left : V ⊆ T₀)
    let l := (m f).restr (inter_subset_right : V ⊆ T)
    have h2 : IsOpen {y | k.toFun y = l.toFun y} :=
      E.covering.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus k.continuous_toFun
        l.continuous_toFun <|
          funext fun y => Subtype.ext ((k.proj_toFun y).trans (l.proj_toFun y).symm)
    have h3 : k.toFun x = l.toFun x := (h1 f x).choose_spec.1
    refine mem_of_superset (h2.mem_nhds h3) fun y hy => ?_
    have h4 : c f x = c f y := (h1 f y).choose_spec.2 _ hy
    rw [mem_preimage, ← h4]
    exact hx
  obtain ⟨T', hT', h, φ, hφ⟩ := exists_const hX (inter_mem hT₀ hT) c hc
  refine ⟨T', hT', h.trans inter_subset_left, h.trans inter_subset_right, φ, fun f x hx => ?_⟩
  rw [← hφ f x hx]
  exact (h1 f ⟨x, h hx⟩).choose_spec.1.symm

/-- The classes of a family of sections which is a bijection on each fibre are all the morphisms
from `X` to `E`, each once. -/
lemma cls_bijective (hX : ZeroConnected X.germ) (hT₀ : T₀ ∈ 𝒮.filter) (s : F₀ → Sect X E T₀)
    (hs : ∀ x e, E.proj e = X.proj x.val → ∃! f, (s f).toFun x = e) :
    Function.Bijective fun f => (s f).cls hT₀ := by
  have hne := neBot_of_zeroConnected hX
  constructor
  · intro a b hab
    obtain ⟨V, hV, h⟩ := (Sect.cls_eq_iff _ _ _ _).1 hab
    obtain ⟨x, hx⟩ := hne.nonempty_of_mem (preimage_mem_comap (m := X.proj) hV)
    obtain ⟨h1, _, h2⟩ := h x hx
    exact (hs ⟨x, h1⟩ _ ((s a).proj_toFun _)).unique rfl h2.symm
  · intro f
    obtain ⟨T, hT, k, rfl⟩ := Sect.exists_cls f
    obtain ⟨T', hT', h₀, h, φ, hφ⟩ := exists_factor hX hT₀ s hs hT (fun _ : PUnit.{u + 1} => k)
    exact ⟨φ PUnit.unit, (Sect.cls_eq_iff _ _ _ _).2
      ⟨T', hT', fun x hx => ⟨h₀ hx, h hx, (hφ PUnit.unit x hx).symm⟩⟩⟩

end Triv

/-! ## The inverse image on `X` -/

/-- The inverse image of a covering `E` of `𝒮` on `X`. -/
def onCov (X E : Cov 𝒮) : Cov X.germ where
  base := X.proj ⁻¹' E.base
  base_mem := preimage_mem_comap E.base_mem
  E := Function.Pullback (fun x : X.proj ⁻¹' E.base => (⟨X.proj x, x.property⟩ : E.base)) E.p
  p := Function.Pullback.fst
  covering := E.covering.pullback_fst (Continuous.subtype_mk
    (X.continuous_proj.comp continuous_subtypeVal) _)

/-- If the germ of `X` is `1`-connected, there is a family of sections of `E` over one element of
`Φ` which is a bijection on each fibre. -/
lemma exists_triv (hX : OneConnected X.germ) (E : Cov 𝒮) :
    ∃ (F₀ : Type u) (T : Set 𝒮) (_ : T ∈ 𝒮.filter) (s : F₀ → Sect X E T),
      ∀ x e, E.proj e = X.proj x.val → ∃! f, (s f).toFun x = e := by
  have h0 : (const X.germ).IsEquivalence := hX
  let P := onCov X E
  obtain ⟨F₀, ⟨i⟩⟩ := h0.essSurj.mem_essImage P
  obtain ⟨f, hf⟩ : ∃ f : RevRep (constCov X.germ F₀) P, f.hom = i.hom := exists_revRep _
  obtain ⟨g, hg⟩ : ∃ g : RevRep P (constCov X.germ F₀), g.hom = i.inv := exists_revRep _
  have h1 : (f.comp g).hom = (RevRep.id _).hom := by
    change f.hom ≫ g.hom = 𝟙 _
    rw [hf, hg]
    exact i.hom_inv_id
  have h2 : (g.comp f).hom = (RevRep.id _).hom := by
    change g.hom ≫ f.hom = 𝟙 _
    rw [hf, hg]
    exact i.inv_hom_id
  obtain ⟨V₁, ⟨U₁, hU₁, hV₁⟩, h1⟩ := RevRep.hom_eq_iff.1 h1
  obtain ⟨V₂, ⟨U₂, hU₂, hV₂⟩, h2⟩ := RevRep.hom_eq_iff.1 h2
  let T := (U₁ ∩ U₂) ∩ E.base
  have h3 : ∀ (x : X.E) (_ : X.proj x ∈ T) (a : F₀), ∃ h : x ∈ f.W, ∃ h',
      g.toFun ⟨f.toFun ⟨(x, a), h⟩, h'⟩ = (x, a) := fun x hx a => by
    obtain ⟨⟨h, h'⟩, _, e⟩ := h1 (x, a) (hV₁ hx.1.1)
    exact ⟨h, (f.mem_iff ⟨(x, a), h⟩ _).2 h', e⟩
  have hfx : ∀ x a h, ((f.toFun ⟨(x, a), h⟩).val.1.val : X.E) = x := fun x a h =>
    f.proj_toFun ⟨(x, a), h⟩
  refine ⟨F₀, T, inter_mem (inter_mem hU₁ hU₂) E.base_mem, fun a =>
    ⟨fun x => (f.toFun ⟨(x.val, a), (h3 x x.property a).choose⟩).val.2, ?_, fun x => ?_⟩, ?_⟩
  · refine continuous_snd.comp (continuous_subtypeVal.comp (f.continuous_toFun.comp ?_))
    exact Continuous.subtype_mk (Continuous.prodMk (X := X.E) (Y := Disc F₀)
      continuous_subtypeVal continuous_const) _
  · have h4 := (f.toFun ⟨(x.val, a), (h3 x x.property a).choose⟩).property
    refine (congrArg Subtype.val h4).symm.trans ?_
    exact congrArg X.proj (hfx _ _ _)
  · rintro ⟨x, hx⟩ e he
    let z : P.E := ⟨(⟨x, hx.2⟩, e), Subtype.ext he.symm⟩
    obtain ⟨⟨h, h'⟩, _, e'⟩ := h2 z (hV₂ hx.1.2)
    have h5 : f.toFun ⟨g.toFun ⟨z, h⟩, (g.mem_iff ⟨z, h⟩ _).2 h'⟩ = z := e'
    have h6 : (g.toFun ⟨z, h⟩).1 = x := g.proj_toFun ⟨z, h⟩
    refine ⟨(g.toFun ⟨z, h⟩).2, ?_, fun b hb => ?_⟩
    · have h7 : ∀ (w : (constCov X.germ F₀).E) (hw : w.1 ∈ f.W) (h8 : w.1 = x) (h9 : x ∈ f.W),
          f.toFun ⟨(x, w.2), h9⟩ = f.toFun ⟨w, hw⟩ := by
        rintro ⟨w, a⟩ hw rfl _
        rfl
      exact congrArg (fun y : P.E => y.val.2)
        ((h7 _ ((g.mem_iff ⟨z, h⟩ _).2 h') h6 (h3 x hx (g.toFun ⟨z, h⟩).2).choose).trans h5)
    · obtain ⟨h8, h9, h10⟩ := h3 x hx b
      have h11 : f.toFun ⟨(x, b), h8⟩ = z :=
        Subtype.ext (Prod.ext (Subtype.ext (hfx _ _ _)) hb)
      have h12 : ∀ (w : P.E) (hw : P.proj w ∈ g.W), w = z → g.toFun ⟨w, hw⟩ = g.toFun ⟨z, h⟩ := by
        rintro _ _ rfl
        rfl
      exact congrArg Prod.snd (h10.symm.trans (h12 _ h9 h11))

/-- If the germ of `X` is `1`-connected, all the morphisms from `X` to `E` are represented by
sections over one element `T` of `Φ`, and `f ↦ s_f(x)` is a bijection of `Hom(X, E)` on the fibre of
`E`, for every point `x` over `T`. -/
theorem exists_sects (hX : OneConnected X.germ) (E : Cov 𝒮) :
    ∃ (T : Set 𝒮) (hT : T ∈ 𝒮.filter) (s : (X ⟶ E) → Sect X E T), (∀ f, (s f).cls hT = f) ∧
      ∀ x e, E.proj e = X.proj x.val → ∃! f, (s f).toFun x = e := by
  obtain ⟨F₀, T, hT, s, hs⟩ := exists_triv hX E
  let φ := Equiv.ofBijective _ (cls_bijective hX.zeroConnected hT s hs)
  refine ⟨T, hT, fun f => s (φ.symm f), fun f => φ.apply_symm_apply f, fun x e he => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hs x e he
  refine ⟨φ a, ?_, fun f hf => ?_⟩
  · change (s (φ.symm (φ a))).toFun x = e
    rwa [φ.symm_apply_apply]
  · rw [← ha' _ hf, φ.apply_symm_apply]

/-- A family of sections over one element of `Φ` agrees with the family `s` of `exists_sects` over a
smaller element, which does not depend on the member of the family. -/
theorem exists_uniform (hX : ZeroConnected X.germ) {E : Cov 𝒮} {T₀ T : Set 𝒮}
    (hT₀ : T₀ ∈ 𝒮.filter) (s : (X ⟶ E) → Sect X E T₀) (hs : ∀ f, (s f).cls hT₀ = f)
    (hs' : ∀ x e, E.proj e = X.proj x.val → ∃! f, (s f).toFun x = e) (hT : T ∈ 𝒮.filter)
    {F : Type u} (m : F → Sect X E T) : ∃ T' ∈ 𝒮.filter, ∃ (h₀ : T' ⊆ T₀) (h : T' ⊆ T),
      ∀ f x (hx : X.proj x ∈ T'),
        (m f).toFun ⟨x, h hx⟩ = (s ((m f).cls hT)).toFun ⟨x, h₀ hx⟩ := by
  obtain ⟨T', hT', h₀, h, φ, hφ⟩ := exists_factor hX hT₀ s hs' hT m
  refine ⟨T', hT', h₀, h, fun f x hx => ?_⟩
  have h1 : (m f).cls hT = φ f := by
    rw [← hs (φ f)]
    exact (Sect.cls_eq_iff _ _ _ _).2 ⟨T', hT', fun x hx => ⟨h hx, h₀ hx, hφ f x hx⟩⟩
  rw [h1]
  exact hφ f x hx

end Cov

end Grothendieck.Folder140_4Germs
