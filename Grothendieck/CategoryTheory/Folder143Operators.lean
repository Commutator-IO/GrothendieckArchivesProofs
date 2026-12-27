/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder143ActionGroupoid
import Grothendieck.Attr

/-!
# Folder 143, pages 18 to 24: the group `T` of the stabilisers, and the operation of `𝓔` on `Λ`

Let `𝓔` be a group, `π` a normal subgroup, `G = 𝓔/π` and `𝒯` an `𝓔`-set. Pages 18 to 20 add a group
`T` with an operation `χ` of `G`, and homomorphisms `Φ_t : T → π`, compatible with the operations of
`𝓔`; page 20 supposes that `Φ_t` is an isomorphism of `T` with the stabiliser `π_t`. Page 21 says
that this identifies all the `π_t` with `T`, and makes `⟨𝒯, π⟩` a « `T`-groupoïde » on which `𝓔`
operates.

Pages 23 and 24 start from a groupoid `Λ` with a functor `F` to the groupoid with one object and
group `π`, and an operation of `𝓔` on `Λ` compatible with `F`. `Folder143ActionGroupoid` treats
`Λ ≃ ⟨𝒯, π⟩` without `𝓔`; here `𝓔` operates.

The letter `𝓔` is written `S`, `π` is a normal subgroup `N`, `𝒯` is `X`.

## Main results

* `Identification`: the data `(χ, 𝒯, T, Φ)`; `Identification.conj`: the identifications of the `π_t`
  with `T` are transitive; `Identification.comm`: `T` is commutative, which page 20 supposes
  (the remark is ours);
* `Identification.toEnd_comp`, `Identification.act_toEnd`: page 21, `T` is identified with the
  automorphisms of each object, compatibly with the arrows, and `𝓔` operates on `T` by `χ`;
* `conj_eq_of_comm`: page 24, if the stabilisers are commutative, those of the points of one orbit
  are identified with one another;
* `Operators`, `Operators.act_target`, `Operators.toActGroupoid_spec`: pages 23 and 24, the
  operation of `𝓔` on `Λ`.
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder143

variable {S : Type*} [Group S] {N : Subgroup S} [hN : N.Normal] {X : Type*} [MulAction S X]

/-! ### Pages 18 to 21: the identification of the stabilisers -/

variable (N X) in
/-- Pp. 18 to 20: an operation `χ` of `G = 𝓔/π` on a group `T`, and isomorphisms `Φ_t` of `T` with
the stabilisers `π_t`, `t ∈ 𝒯`, compatible with the operations of `𝓔`: `Φ_{γt}(χ(γ) a)` is
`γ Φ_t(a) γ⁻¹`. Page 18 has only homomorphisms `Φ_t : T → π`; page 20 supposes that they are
isomorphisms with the `π_t`. -/
@[montpellier "143, 18, 20"]
structure Identification (T : Type*) [Group T] where
  /-- The operation of `G` on `T`. -/
  χ : S ⧸ N →* MulAut T
  /-- The isomorphism of `T` with `π_t`. -/
  Φ : ∀ t : X, T ≃* MulAction.stabilizer N t
  /-- The compatibility with the operations of `𝓔`. -/
  equivariant : ∀ (γ : S) (t : X) (a : T),
    ((Φ (γ • t) (χ γ a)).val : S) = γ * (Φ t a).val * γ⁻¹

namespace Identification

variable {T : Type*} [Group T] (D : Identification N X T)

/-- P. 21: the isomorphisms between the `π_t` that come from `T` are a transitive system, and those
between two points `t`, `λ t` of an orbit of `π` are the conjugations by `λ`. -/
@[montpellier "143, 21"]
theorem conj (l : N) (t : X) (a : T) : (D.Φ (l • t) a).val = l * (D.Φ t a).val * l⁻¹ := by
  have h := D.equivariant l t a
  have h1 : ((l : S) : S ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 l.property
  rw [h1, map_one, MulAut.one_apply] at h
  exact Subtype.ext h

include D in
/-- P. 20 supposes that `T` is commutative. The remark that this is a consequence, if `𝒯` is not
empty, is ours; the page says that `π_t` centralises `Φ_t(T)`, which gives it. -/
theorem comm [hX : Nonempty X] (a b : T) : a * b = b * a := by
  obtain ⟨t⟩ := hX
  have h := D.conj (D.Φ t b).val t a
  have h1 : (D.Φ t b).val • t = t := (D.Φ t b).property
  have h2 : ∀ t', t' = t → ((D.Φ t' a).val : N) = (D.Φ t a).val := by
    rintro _ rfl
    rfl
  rw [h2 _ h1, eq_mul_inv_iff_mul_eq] at h
  exact (D.Φ t).injective (Subtype.ext (by rw [map_mul, map_mul]; exact h))

/-- P. 21: the group `T` is identified with the group of the automorphisms of each object `t` of
`⟨𝒯, π⟩`. -/
@[montpellier "143, 21"]
def toEnd (t : ActGroupoid N X) : T ≃* End t := (D.Φ t.pt).trans (ActGroupoid.endEquiv t).symm

/-- P. 21: `⟨𝒯, π⟩` is a « `T`-groupoïde »: the identifications of `T` with the groups of
automorphisms are compatible with the arrows. -/
@[montpellier "143, 21"]
theorem toEnd_comp {t t' : ActGroupoid N X} (f : t ⟶ t') (a : T) :
    (D.toEnd t a).asHom ≫ f = f ≫ (D.toEnd t' a).asHom := by
  refine ActGroupoid.Arrow.ext ?_
  change ActGroupoid.Arrow.g f * (D.Φ t.pt a).val = (D.Φ t'.pt a).val * ActGroupoid.Arrow.g f
  have h : ActGroupoid.Arrow.g f • t.pt = t'.pt := ActGroupoid.Arrow.smul f
  rw [← h, D.conj, inv_mul_cancel_right]

/-- P. 21: `𝓔` operates on `⟨𝒯, π⟩` and, through `G`, on `T`; the identifications are compatible
with these operations. -/
@[montpellier "143, 21"]
theorem act_toEnd (γ : S) (t : ActGroupoid N X) (a : T) :
    (ActGroupoid.act γ).map (D.toEnd t a).asHom =
      (D.toEnd ((ActGroupoid.act γ).obj t) (D.χ γ a)).asHom :=
  ActGroupoid.Arrow.ext (Subtype.ext (D.equivariant γ t.pt a).symm)

end Identification

omit hN in
/-- P. 24: if the stabiliser `π_t` is commutative, the isomorphism `π_t → π_{t'}` given by
an element `λ ∈ π` with `λ t = t'` does not depend on `λ`. So there is one group `T_j` for
each orbit `j`. -/
@[montpellier "143, 24"]
theorem conj_eq_of_comm {t : X}
    (ht : ∀ a ∈ MulAction.stabilizer N t, ∀ b ∈ MulAction.stabilizer N t, a * b = b * a)
    {l m : N} (h : l • t = m • t) {a : N} (ha : a ∈ MulAction.stabilizer N t) :
    l * a * l⁻¹ = m * a * m⁻¹ := by
  have h1 : m⁻¹ * l ∈ MulAction.stabilizer N t := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
  calc l * a * l⁻¹ = m * (m⁻¹ * l * a) * l⁻¹ := by group
    _ = m * a * m⁻¹ := by
      rw [ht _ h1 _ ha]
      group

/-! ### Pages 23 and 24: the operation of `𝓔` on `Λ` -/

variable {Λ : Type*} [Groupoid Λ]

omit hN in
/-- The element of `π` under an arrow of `Λ`. -/
def under (F : Λ ⥤ SingleObj N) {t t' : Λ} (f : t ⟶ t') : N := F.map f

/-- P. 23: an operation of `𝓔` on `Λ`, compatible with the functor `F` to the groupoid with one
object and group `π`, where `𝓔` operates on `π` by the automorphisms `int(γ)`. -/
@[montpellier "143, 23"]
structure Operators (F : Λ ⥤ SingleObj N) where
  /-- The operation of `γ`. -/
  act : S → (Λ ⥤ Λ)
  act_one : act 1 = 𝟭 Λ
  act_mul : ∀ γ γ', act (γ * γ') = act γ' ⋙ act γ
  /-- The compatibility with `F`. -/
  map_act : ∀ (γ : S) {t t' : Λ} (f : t ⟶ t'),
    (under F ((act γ).map f)).val = γ * (under F f).val * γ⁻¹

variable (N X) in
/-- P. 21: the operation of `𝓔` on `⟨𝒯, π⟩`. -/
@[montpellier "143, 21"]
def ActGroupoid.operators : Operators (ActGroupoid.toPi N X) where
  act := ActGroupoid.act
  act_one := (ActGroupoid.act_mul 1 1).2
  act_mul γ γ' := (ActGroupoid.act_mul γ γ').1
  map_act _ _ _ _ := rfl

namespace Operators

variable {F : Λ ⥤ SingleObj N} (A : Operators F)

/-- P. 23: the set `𝒯 = Ob Λ` is an `𝓔`-set. -/
@[montpellier "143, 23"]
abbrev mulAction : MulAction S Λ where
  smul γ t := (A.act γ).obj t
  one_smul t := Functor.congr_obj A.act_one t
  mul_smul γ γ' t := Functor.congr_obj (A.act_mul γ γ') t

/-- P. 24: the operation of `π` on `Ob Λ`, that comes from the condition on the origins of the
arrows (`IsPartition.action`), is compatible with that of `𝓔`: `γ (λ t) = (γ λ γ⁻¹) (γ t)`. -/
@[montpellier "143, 24"]
theorem act_target (hF : IsPartition F) (γ : S) (l : N) (t : Λ) :
    (A.act γ).obj (hF.target l t) =
      hF.target ⟨γ * l * γ⁻¹, hN.conj_mem _ l.property γ⟩ ((A.act γ).obj t) := by
  refine (hF.target_eq ((A.act γ).map (hF.arrow l t)) (Subtype.ext ?_)).symm
  have h : under F (hF.arrow l t) = l := hF.map_arrow l t
  exact (A.map_act γ (hF.arrow l t)).trans (by rw [h])

/-- P. 24: the functor `Λ → ⟨𝒯, π⟩`, `𝒯 = Ob Λ`, where `π` operates on `𝒯` through `𝓔`. We ask that
this operation of `π` be the one that comes from the condition on the origins of the arrows. The
page has these two operations and does not write this condition. -/
@[montpellier "143, 24"]
def toActGroupoid (hF : IsPartition F) (h : ∀ (l : N) (t : Λ), (A.act l).obj t = hF.target l t) :
    letI := A.mulAction
    Λ ⥤ ActGroupoid N Λ :=
  letI := A.mulAction
  { obj := fun t => ⟨t⟩
    map := fun {t t'} f =>
      (⟨under F f, (h _ t).trans (hF.target_eq f rfl)⟩ : ActGroupoid.Arrow ⟨t⟩ ⟨t'⟩)
    map_id := fun t => ActGroupoid.Arrow.ext (F.map_id t)
    map_comp := fun f f' => ActGroupoid.Arrow.ext (F.map_comp f f') }

/-- P. 24: `Λ ≃ ⟨𝒯, π⟩`, compatibly with the operations of `𝓔`: the functor is bijective on the
objects and on the arrows, it is compatible with the functors to the groupoid with one object and
group `π`, and it commutes with the operations of `𝓔`. -/
@[montpellier "143, 24"]
theorem toActGroupoid_spec (hF : IsPartition F)
    (h : ∀ (l : N) (t : Λ), (A.act l).obj t = hF.target l t) :
    letI := A.mulAction
    Function.Bijective (A.toActGroupoid hF h).obj ∧
      (∀ t t' : Λ, Function.Bijective ((A.toActGroupoid hF h).map (X := t) (Y := t'))) ∧
      A.toActGroupoid hF h ⋙ ActGroupoid.toPi N Λ = F ∧
      ∀ γ : S, A.act γ ⋙ A.toActGroupoid hF h = A.toActGroupoid hF h ⋙ ActGroupoid.act γ := by
  let := A.mulAction
  refine ⟨⟨fun _ _ h => congrArg ActGroupoid.pt h, fun t => ⟨t.pt, rfl⟩⟩, fun t t' => ⟨?_, ?_⟩, rfl,
    fun γ => ActGroupoid.functor_ext' (fun _ => rfl) fun f => Subtype.ext (A.map_act γ f)⟩
  · intro f f' h1
    exact hF.faithful.map_injective (congrArg ActGroupoid.Arrow.g h1)
  · rintro ⟨g, h1⟩
    obtain rfl : hF.target g t = t' := (h g t).symm.trans h1
    exact ⟨hF.arrow g t, ActGroupoid.Arrow.ext (hF.map_arrow g t)⟩

end Operators

end Grothendieck.Folder143
