/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder143Extensions
import Grothendieck.Attr

/-!
# Folder 143, pages 20 to 24: the groupoid `⟨𝒯, π⟩` of a set with operators

Let `𝓔` be a group, `π` a normal subgroup and `𝒯` an `𝓔`-set. Page 20 introduces the groupoid
`⟨𝒯, π⟩` with set of objects `𝒯` and `Isom(t, t') = {λ ∈ π | λ t = t'}`. Its set of connected
components is `𝒯/π`, its groups of automorphisms are the stabilisers `π_t`, the group `𝓔` operates
on it, and there is a faithful functor to the groupoid `⟨π⟩` with one object and group `π`.

Pages 23 and 24 go in the other direction: let `Λ` be a groupoid with a functor to `⟨π⟩` such that,
for every object `t` and every `λ ∈ π`, there is one and only one arrow of `Λ` with origin `t` over
`λ`. Then `π` operates on the set `𝒯` of the objects of `Λ`, and `Λ ≃ ⟨𝒯, π⟩` over `⟨π⟩`. The page
asks in addition that the functor be faithful; this is a consequence (`IsPartition.faithful`).

The group `T` of the pages, with which the stabilisers are identified, is not used here, nor
the operation of `𝓔` on `Λ`: see `Folder143Operators`.

## Main results

* `ActGroupoid`: the groupoid `⟨𝒯, π⟩`; `nonempty_hom_iff`, `endEquiv`: its components and its
  automorphisms; `ActGroupoid.act`, `act_mul`: the action of `𝓔`;
* `IsPartition`: the condition of page 24; `isPartition_toPi`: it holds for `⟨𝒯, π⟩`;
* `IsPartition.action`, `IsPartition.toActGroupoid_spec`: the reconstruction.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder143

/-- P. 20: the set of objects of the groupoid `⟨𝒯, π⟩`, which is `𝒯`. -/
@[montpellier "143, 20", ext]
structure ActGroupoid (π T : Type*) where
  /-- The point of `𝒯`. -/
  pt : T

namespace ActGroupoid

variable {π T : Type*} [Group π] [MulAction π T]

/-- P. 20: `Isom(t, t') = {λ ∈ π | λ t = t'}`. -/
@[montpellier "143, 20", ext]
structure Arrow (t t' : ActGroupoid π T) where
  /-- The element of `π`. -/
  g : π
  /-- It sends `t` to `t'`. -/
  smul : g • t.pt = t'.pt

/-- P. 20: the groupoid `⟨𝒯, π⟩`. -/
@[montpellier "143, 20"]
instance : Groupoid (ActGroupoid π T) where
  Hom := Arrow
  id t := ⟨1, one_smul _ _⟩
  comp f f' := ⟨f'.g * f.g, by rw [mul_smul, f.smul, f'.smul]⟩
  inv f := ⟨f.g⁻¹, inv_smul_eq_iff.2 f.smul.symm⟩
  id_comp f := Arrow.ext (mul_one f.g)
  comp_id f := Arrow.ext (one_mul f.g)
  assoc f f' f'' := Arrow.ext (mul_assoc f''.g f'.g f.g).symm
  inv_comp f := Arrow.ext (mul_inv_cancel f.g)
  comp_inv f := Arrow.ext (inv_mul_cancel f.g)

/-- P. 20: the set of the connected components of `⟨𝒯, π⟩` is `𝒯/π`: two points are joined by an
arrow if and only if they are in the same orbit. -/
@[montpellier "143, 20"]
theorem nonempty_hom_iff (t t' : ActGroupoid π T) :
    Nonempty (t ⟶ t') ↔ t'.pt ∈ MulAction.orbit π t.pt :=
  ⟨fun ⟨f⟩ => ⟨Arrow.g f, Arrow.smul f⟩, fun ⟨g, h⟩ => ⟨(⟨g, h⟩ : Arrow t t')⟩⟩

/-- P. 20: the group of the automorphisms of `t` is the stabiliser `π_t`. -/
@[montpellier "143, 20"]
def endEquiv (t : ActGroupoid π T) : End t ≃* MulAction.stabilizer π t.pt where
  toFun f := ⟨Arrow.g f.asHom, Arrow.smul f.asHom⟩
  invFun g := .of (⟨g.val, g.property⟩ : Arrow t t)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (π T) in
/-- P. 22: the functor from `⟨𝒯, π⟩` to the groupoid with one object and group `π`. -/
@[montpellier "143, 22"]
def toPi : ActGroupoid π T ⥤ SingleObj π where
  obj _ := SingleObj.star π
  map f := Arrow.g f
  map_id _ := rfl
  map_comp _ _ := rfl

end ActGroupoid

/-! ### The action of `𝓔` -/

section Operators

variable {S : Type*} [Group S] {N : Subgroup S} [hN : N.Normal] {T : Type*} [MulAction S T]

/-- P. 21: the operation of an element `γ` of `𝓔` on `⟨𝒯, π⟩`: the given one on `𝒯`, and `int(γ)` on
`π`. -/
@[montpellier "143, 21"]
def ActGroupoid.act (γ : S) : ActGroupoid N T ⥤ ActGroupoid N T where
  obj t := ⟨γ • t.pt⟩
  map {t t'} f := (⟨⟨γ * (Arrow.g f).val * γ⁻¹, hN.conj_mem _ (Arrow.g f).property γ⟩, by
    have h : (Arrow.g f).val • t.pt = t'.pt := Arrow.smul f
    change (γ * (Arrow.g f).val * γ⁻¹) • γ • t.pt = γ • t'.pt
    rw [← h, smul_smul, inv_mul_cancel_right, mul_smul]⟩ :
      Arrow (⟨γ • t.pt⟩ : ActGroupoid N T) ⟨γ • t'.pt⟩)
  map_id t := Arrow.ext (Subtype.ext (by
    change γ * 1 * γ⁻¹ = 1
    rw [mul_one, mul_inv_cancel]))
  map_comp f f' := Arrow.ext (Subtype.ext (by
    change γ * ((Arrow.g f').val * (Arrow.g f).val) * γ⁻¹ =
      γ * (Arrow.g f').val * γ⁻¹ * (γ * (Arrow.g f).val * γ⁻¹)
    group))

omit hN in
theorem ActGroupoid.functor_ext' {C : Type*} [Category* C] {F F' : C ⥤ ActGroupoid N T}
    (h : ∀ x, F.obj x = F'.obj x)
    (h' : ∀ {x y : C} (f : x ⟶ y), Arrow.g (F.map f) = Arrow.g (F'.map f)) : F = F' := by
  refine CategoryTheory.Functor.ext h fun x y f => Arrow.ext ?_
  have key : ∀ {a a' b b' : ActGroupoid N T} (ha : a = a') (hb : b' = b) (g : a' ⟶ b'),
      Arrow.g (eqToHom ha ≫ g ≫ eqToHom hb) = Arrow.g g := by
    rintro a _ b _ rfl rfl g
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (h' f).trans (key _ _ _).symm

/-- P. 21: this is an operation of the group `𝓔`. -/
@[montpellier "143, 21"]
theorem ActGroupoid.act_mul (γ γ' : S) :
    (act (γ * γ') : ActGroupoid N T ⥤ _) = act γ' ⋙ act γ ∧
      (act 1 : ActGroupoid N T ⥤ _) = 𝟭 _ := by
  constructor
  · refine functor_ext' (fun t => ActGroupoid.ext (mul_smul _ _ _)) fun f => Subtype.ext ?_
    change γ * γ' * (Arrow.g f).val * (γ * γ')⁻¹ = γ * (γ' * (Arrow.g f).val * γ'⁻¹) * γ⁻¹
    group
  · refine functor_ext' (fun t => ActGroupoid.ext (one_smul _ _)) fun f => Subtype.ext ?_
    change 1 * (Arrow.g f).val * 1⁻¹ = (Arrow.g f).val
    group

end Operators

/-! ### Pages 23 and 24 -/

variable {π : Type*} [Group π] {Λ : Type*} [Groupoid Λ]

/-- P. 24: for every object `t` of `Λ` and every `λ ∈ π` there is one and only one arrow of `Λ` with
origin `t` over `λ`. The page says that the sets `π_{t,t'}`, for `t'` variable, are a
« pseudo-partition » of `π`. -/
@[montpellier "143, 24"]
def IsPartition (F : Λ ⥤ SingleObj π) : Prop :=
  ∀ (t : Λ) (l : π), ∃! p : Σ t' : Λ, (t ⟶ t'), F.map p.2 = l

/-- The condition of page 24 holds for `⟨𝒯, π⟩`. -/
@[montpellier "143, 24"]
theorem isPartition_toPi {T : Type*} [MulAction π T] :
    IsPartition (ActGroupoid.toPi π T) := by
  intro t l
  refine ⟨⟨⟨l • t.pt⟩, (⟨l, rfl⟩ : ActGroupoid.Arrow t ⟨l • t.pt⟩)⟩, rfl, ?_⟩
  rintro ⟨⟨t'⟩, ⟨g, h⟩⟩ hg
  obtain rfl : g = l := hg
  obtain rfl : g • t.pt = t' := h
  rfl

namespace IsPartition

variable {F : Λ ⥤ SingleObj π} (hF : IsPartition F)

include hF

/-- The page asks that `F` be faithful; this follows from the condition of page 24. -/
theorem faithful : F.Faithful where
  map_injective {t t'} f f' h := by
    have h1 := (hF t (F.map f')).unique (y₁ := ⟨t', f⟩) (y₂ := ⟨t', f'⟩) h rfl
    exact eq_of_heq (Sigma.mk.inj h1).2

/-- The end of the arrow with origin `t` over `l`. -/
noncomputable def target (l : π) (t : Λ) : Λ := (hF t l).choose.1

/-- The arrow with origin `t` over `l`. -/
noncomputable def arrow (l : π) (t : Λ) : t ⟶ hF.target l t := (hF t l).choose.2

theorem map_arrow (l : π) (t : Λ) : F.map (hF.arrow l t) = l := (hF t l).choose_spec.1

theorem target_eq {t t' : Λ} (f : t ⟶ t') {l : π} (h : F.map f = l) : hF.target l t = t' :=
  congrArg Sigma.fst ((hF t l).unique (y₁ := ⟨_, hF.arrow l t⟩) (y₂ := ⟨t', f⟩)
    (hF.map_arrow l t) h)

/-- P. 24: the operation of `π` on the set of the objects of `Λ`. -/
@[montpellier "143, 24"]
noncomputable abbrev action : MulAction π Λ where
  smul := hF.target
  one_smul t := hF.target_eq (𝟙 t) (F.map_id t)
  mul_smul l l' t := hF.target_eq (hF.arrow l' t ≫ hF.arrow l _) (by
    refine (F.map_comp _ _).trans ?_
    rw [hF.map_arrow, hF.map_arrow]
    rfl)

/-- P. 24: the functor `Λ → ⟨𝒯, π⟩`, for `𝒯 = Ob Λ`. -/
@[montpellier "143, 24"]
noncomputable def toActGroupoid :
    letI := hF.action
    Λ ⥤ ActGroupoid π Λ :=
  letI := hF.action
  { obj := fun t => ⟨t⟩
    map := fun {t t'} f => (⟨F.map f, hF.target_eq f rfl⟩ : ActGroupoid.Arrow ⟨t⟩ ⟨t'⟩)
    map_id := fun t => ActGroupoid.Arrow.ext (F.map_id t)
    map_comp := fun f f' => ActGroupoid.Arrow.ext (F.map_comp f f') }

/-- P. 24: `Λ ≃ ⟨𝒯, π⟩`: the functor is bijective on the objects and on the arrows, and it is
compatible with the functors to `⟨π⟩`. -/
@[montpellier "143, 24"]
theorem toActGroupoid_spec :
    letI := hF.action
    Function.Bijective hF.toActGroupoid.obj ∧
      (∀ t t' : Λ, Function.Bijective (hF.toActGroupoid.map (X := t) (Y := t'))) ∧
        hF.toActGroupoid ⋙ ActGroupoid.toPi π Λ = F := by
  let := hF.action
  refine ⟨⟨fun _ _ h => congrArg ActGroupoid.pt h, fun t => ⟨t.pt, rfl⟩⟩, fun t t' => ⟨?_, ?_⟩, rfl⟩
  · intro f f' h
    exact hF.faithful.map_injective (congrArg ActGroupoid.Arrow.g h)
  · rintro ⟨g, h⟩
    obtain rfl : hF.target g t = t' := h
    exact ⟨hF.arrow g t, ActGroupoid.Arrow.ext (hF.map_arrow g t)⟩

end IsPartition

end Grothendieck.Folder143
