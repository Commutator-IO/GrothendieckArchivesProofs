/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# Folder 140-4, pages 187 and 188: germs of exterior homomorphisms

Page 187 presents the structure of an `L`-group `Π` by a free `ℤ`-module `T` of rank 1 and a finite
family of germs of exterior homomorphisms (5) `kᵢ : T → Π`; « germ » refers to the subgroups of
finite index of `T`. Page 188 restricts such a germ to a subgroup `Π₀` of finite index of `Π`: the
homomorphisms `nT → Π` of the class of `kᵢ` with values in `Π₀` define a finite number of germs of
exterior homomorphisms `T → Π₀`. We define the germs and prove this finiteness, with the bound
`[Π : Π₀]`, which is ours; `T` is any commutative group here.

## Main definitions and results

* `PartialHom`, `OuterGerm`: the germs of exterior homomorphisms from `T` to `Π`;
* `induced`: the germs with values in `Π₀` induced by a germ with values in `Π`;
* `finite_induced`, `card_induced_le`, `finite_induced_family`: page 188.

## Not formalised

The axiom of the `L`-structures, page 188: for some `Π₀` of finite index the induced structure comes
from a loop structure of `Π₀`; and the `LT`-groups of pages 188 to 191, in which `Π₀` is normal, no
longer of finite index. They need the loop structures of the groups `Π_{g,ν}` for every type.

## References

* A. Grothendieck, cote 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 187–191,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4OuterGerms

variable (T : Type*) [AddCommGroup T] (Γ : Type*) [Group Γ]

/-- A homomorphism to `Γ` defined on a subgroup of finite index of `T`. -/
structure PartialHom where
  /-- The subgroup of definition. -/
  dom : AddSubgroup T
  finiteIndex : dom.FiniteIndex
  /-- The homomorphism. -/
  hom : Multiplicative dom →* Γ

variable {T Γ}

namespace PartialHom

/-- The value of a partial homomorphism. -/
def val (f : PartialHom T Γ) (t : T) (ht : t ∈ f.dom) : Γ := f.hom (.ofAdd ⟨t, ht⟩)

/-- `f` and `g` have the same germ up to conjugation by `c`: they satisfy `f = c g c⁻¹` on a
subgroup of finite index of `T`. -/
def ConjBy (c : Γ) (f g : PartialHom T Γ) : Prop :=
  ∃ D : AddSubgroup T, D.FiniteIndex ∧ ∃ (h : D ≤ f.dom) (h' : D ≤ g.dom),
    ∀ (t : T) (ht : t ∈ D), f.val t (h ht) = c * g.val t (h' ht) * c⁻¹

lemma ConjBy.symm {c : Γ} {f g : PartialHom T Γ} (h : ConjBy c f g) : ConjBy c⁻¹ g f := by
  obtain ⟨D, hD, h1, h2, h3⟩ := h
  exact ⟨D, hD, h2, h1, fun t ht => by rw [h3 t ht]; group⟩

lemma ConjBy.trans {c d : Γ} {f g k : PartialHom T Γ} (h : ConjBy c f g) (h' : ConjBy d g k) :
    ConjBy (c * d) f k := by
  obtain ⟨D, hD, h1, h2, h3⟩ := h
  obtain ⟨E, hE, h4, h5, h6⟩ := h'
  exact ⟨D ⊓ E, inferInstance, inf_le_left.trans h1, inf_le_right.trans h5, fun t ht => by
    rw [h3 t ht.1, h6 t ht.2]; group⟩

/-- Two partial homomorphisms have the same exterior germ if they are conjugate on a subgroup of
finite index of `T`. -/
instance setoid : Setoid (PartialHom T Γ) where
  r f g := ∃ c, ConjBy c f g
  iseqv :=
    { refl := fun f => ⟨1, f.dom, f.finiteIndex, le_rfl, le_rfl, fun t ht => by group⟩
      symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
      trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩ }

/-- The composite with a homomorphism `φ`. -/
def map {Δ : Type*} [Group Δ] (φ : Γ →* Δ) (f : PartialHom T Γ) : PartialHom T Δ :=
  ⟨f.dom, f.finiteIndex, φ.comp f.hom⟩

lemma ConjBy.map {Δ : Type*} [Group Δ] (φ : Γ →* Δ) {c : Γ} {f g : PartialHom T Γ}
    (h : ConjBy c f g) : ConjBy (φ c) (f.map φ) (g.map φ) := by
  obtain ⟨D, hD, h1, h2, h3⟩ := h
  refine ⟨D, hD, h1, h2, fun t ht => ?_⟩
  change φ (f.val t (h1 ht)) = φ c * φ (g.val t (h2 ht)) * (φ c)⁻¹
  rw [h3 t ht, map_mul, map_mul, map_inv]

/-- For a subgroup `Γ₀`, the relation of conjugation in `Γ` by an element of `Γ₀` between partial
homomorphisms with values in `Γ₀` is that of `Γ₀`. -/
lemma ConjBy.of_subtype {Γ₀ : Subgroup Γ} {c : Γ₀} {f g : PartialHom T Γ₀}
    (h : ConjBy (c : Γ) (f.map Γ₀.subtype) (g.map Γ₀.subtype)) : ConjBy c f g := by
  obtain ⟨D, hD, h1, h2, h3⟩ := h
  exact ⟨D, hD, h1, h2, fun t ht => Subtype.ext (h3 t ht)⟩

end PartialHom

variable (T Γ) in
/-- Page 187, (5): the germs of exterior homomorphisms from `T` to `Γ`. -/
@[montpellier "140-4, 187"]
def OuterGerm : Type _ := Quotient (PartialHom.setoid (T := T) (Γ := Γ))

/-- The composite of a germ of exterior homomorphisms with a homomorphism. -/
def OuterGerm.map {Δ : Type*} [Group Δ] (φ : Γ →* Δ) : OuterGerm T Γ → OuterGerm T Δ :=
  Quotient.map (PartialHom.map φ) fun _ _ ⟨_, h⟩ => ⟨_, h.map φ⟩

/-- Page 188: the germs of exterior homomorphisms from `T` to a subgroup `Γ₀` induced by a germ `k`
of exterior homomorphisms from `T` to `Γ`: those of the homomorphisms of the class `k`, defined on a
subgroup of finite index of `T`, with values in `Γ₀`. -/
@[montpellier "140-4, 188"]
def induced (Γ₀ : Subgroup Γ) (k : OuterGerm T Γ) : Set (OuterGerm T Γ₀) :=
  {q | q.map Γ₀.subtype = k}

/-- The induced germs are distinguished by a class of `Γ` modulo `Γ₀`. -/
lemma exists_injective (Γ₀ : Subgroup Γ) (k : OuterGerm T Γ) :
    ∃ F : induced Γ₀ k → Γ ⧸ Γ₀, Function.Injective F := by
  obtain ⟨k, rfl⟩ := Quotient.exists_rep k
  have key : ∀ q : induced Γ₀ ⟦k⟧, ∃ (f : PartialHom T Γ₀) (c : Γ), ⟦f⟧ = q.val ∧
      PartialHom.ConjBy c (f.map Γ₀.subtype) k := by
    rintro ⟨q, hq⟩
    obtain ⟨f, rfl⟩ := Quotient.exists_rep q
    obtain ⟨c, hc⟩ := Quotient.exact (hq : (⟦f.map Γ₀.subtype⟧ : OuterGerm T Γ) = ⟦k⟧)
    exact ⟨f, c, rfl, hc⟩
  choose f c hf hc using key
  refine ⟨fun q => (((c q)⁻¹ : Γ) : Γ ⧸ Γ₀), fun q q' h => ?_⟩
  have h1 : c q * (c q')⁻¹ ∈ Γ₀ := by
    have h2 := QuotientGroup.eq.1 h
    rwa [inv_inv] at h2
  have h3 : PartialHom.ConjBy (⟨_, h1⟩ : Γ₀) (f q) (f q') :=
    PartialHom.ConjBy.of_subtype ((hc q).trans (hc q').symm)
  apply Subtype.ext
  rw [← hf q, ← hf q']
  exact Quotient.sound ⟨_, h3⟩

/-- Page 188: a germ of exterior homomorphisms from `T` to `Γ` induces a finite number of germs of
exterior homomorphisms from `T` to a subgroup `Γ₀` of finite index. -/
@[montpellier "140-4, 188"]
theorem finite_induced (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex] (k : OuterGerm T Γ) :
    (induced Γ₀ k).Finite := by
  obtain ⟨F, hF⟩ := exists_injective Γ₀ k
  exact Finite.of_injective F hF

/-- The number of induced germs is at most the index of `Γ₀`. The bound is ours. -/
theorem card_induced_le (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex] (k : OuterGerm T Γ) :
    Nat.card (induced Γ₀ k) ≤ Γ₀.index := by
  obtain ⟨F, hF⟩ := exists_injective Γ₀ k
  exact Nat.card_le_card_of_injective F hF

/-- Page 188: the same for a finite family of germs. -/
@[montpellier "140-4, 188"]
theorem finite_induced_family {I : Type*} [Finite I] (Γ₀ : Subgroup Γ) [Γ₀.FiniteIndex]
    (k : I → OuterGerm T Γ) : (⋃ i, induced Γ₀ (k i)).Finite :=
  Set.finite_iUnion fun i => finite_induced Γ₀ (k i)

end Grothendieck.Folder140_4OuterGerms
