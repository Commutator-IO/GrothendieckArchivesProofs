/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Orders
public import Grothendieck.Combinatorics.Folder74Shadows
public import Mathlib.CategoryTheory.Products.Basic
import Grothendieck.Attr

/-!
# Folder 74: the `𝒯₁` in a cubic graph, the bibases, and `(Ens)₆` (pages 58–59, (17) and (18))

First part of the equivalences of categories of pp. 46–60. The cubic graph (`𝒯₂`) is a graph
isomorphic to `Folder69.C`, a `𝒯₁` a graph isomorphic to that of the duads, `Folder74.duad`.

## Main results

* (p. 58, (17)) the complement of a `𝒯₁` of the cubic graph `S` is a bibase, and this is a
  bijection from the set of the `𝒯₁` of `S` to that of the bibases (`page58_17`); there are thus
  `36` of them (`card_T1`);
* (p. 58, (17)) the category of the `𝒯₂` with a bibase, that of the `𝒯₂` with a `𝒯₁`, and
  `(Ens)₆ × (Ens)₂` are equivalent: `page58_17_compl` (the complement) and `page58_17_equiv`, the
  functor `(B, E) ↦ (B × E) ⊔ 𝔓₂(B)`;
* (p. 59, (18)) `B ↦ 𝒯₁(B)` is an equivalence from `(Ens)₆` to the category of the `𝒯₁`
  (`page59_18`).

## Implementation notes

The categories are groupoids: a morphism of `(Ens)ₙ` is a bijection, a morphism of graphs an
isomorphism (respecting the given part). The page does not say so, but an equivalence with a
category of graphs and isomorphisms forces it. The page gives no proof of (17), nor the functor.
Here the letter `b ∈ B` is read off the bibase from outside: the vertices `(b, e)`, `e ∈ E`, are
linked to the same vertices of the `𝒯₁`, the pairs containing `b`. The last illegible words of (17)
were read on the facsimile: « (Ens)₆ × (Ens)₂ ».

## Not formalised

The quasi-inverse of (18) as a functor (the set of the discrete parts with five elements; see
`Folder74Symmetries.page59` and `Folder74Orders.disc5_eq` for the case of the model), and the last
lines of p. 59 on the bitriangles; the other equivalences of pp. 48–58.

## References

* A. Grothendieck, folder 74, pp. 57–59; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Categories

open Folder69 Folder69Skew Folder74 Folder74Lines Folder74Counts Folder74Hexagons Folder74Shadows
open Folder74Orders CategoryTheory

/-! ## Page 58, (17): the bijection -/

/-- The pavé of the duads with one letter in `{0, 1, 2}` and the other in `{3, 4, 5}`. -/
def rd (u : Fin 9) : Fin 15 := ([2, 10, 8, 11, 6, 3, 7, 4, 9] : List (Fin 15)).getD u.val 0

theorem rd_facts : Function.Injective rd ∧ ∀ u v, dadj (rd u) (rd v) = radj u v := by
  decide +kernel

/-- A `𝒯₁` contains a pavé. -/
theorem exists_pave_sub {Y : Finset (Fin 27)} (h : IsT1 Y) : ∃ X ∈ paves, X ⊆ Y := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨_, mem_paves.2 ⟨⟨fun u => e (rd u), fun u v h => rd_facts.1 (e.injective h)⟩,
    fun u v => ?_, rfl⟩, fun x hx => ?_⟩
  · change C.Adj (e (rd u)) (e (rd v)) ↔ radj u v = true
    rw [e.map_adj_iff, ← rd_facts.2 u v]
    rfl
  · obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
    exact Finset.mem_map.2 ⟨rd u, Finset.mem_univ _, rfl⟩

/-- The two halves of the complement of the `𝒯₁` on `X₀` and the `k`-th diagonal. -/
def half (k : Fin 3) : Finset (Fin 27) × Finset (Fin 27) :=
  ![({3, 4, 5, 12, 13, 17}, {6, 7, 8, 24, 25, 26}), ({0, 1, 2, 3, 4, 5}, {6, 7, 8, 9, 10, 11}),
    ({0, 1, 2, 24, 25, 26}, {9, 10, 11, 12, 13, 17})] k

theorem half_facts : ∀ k, BidB (half k).1 (half k).2 ∧ (half k).1.card = 6 ∧
    (half k).1 ∪ (half k).2 = (X₀ ∪ (hexT (dg k) ∪ hexT (dg k + 3)))ᶜ := by
  decide +kernel

theorem compl_image (h : C ≃g C) (X : Finset (Fin 27)) : (X.image h)ᶜ = Xᶜ.image h :=
  Finset.coe_injective (by
    rw [Finset.coe_compl, Finset.coe_image, Finset.coe_image, Finset.coe_compl,
      Set.image_compl_eq h.bijective])

theorem IsBibase.image {X : Finset (Fin 27)} (hX : IsBibase X) (h : C ≃g C) :
    IsBibase (X.image h) := by
  obtain ⟨A, A', hA, h6, rfl⟩ := hX
  exact ⟨A.image h, A'.image h, hA.image h,
    by rw [Finset.card_image_of_injective _ h.injective, h6],
    (Finset.image_union _ _).symm⟩

theorem compl_T1 {Y : Finset (Fin 27)} (hY : IsT1 Y) : IsBibase Yᶜ := by
  obtain ⟨X, hX, hs⟩ := exists_pave_sub hY
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨k, hk⟩ := T1_X₀ (hY.image h.symm) (by
    rw [← image_symm h X₀]
    exact Finset.image_subset_image hs)
  rw [← symm_image h Y, hk, compl_image]
  obtain ⟨h1, h2, h3⟩ := half_facts k
  exact IsBibase.image ⟨_, _, (bidisc_iff _ _).2 h1, h2, h3⟩ h

/-- The twelve lines `aᵢ, bᵢ`. -/
def D₀ : Finset (Fin 27) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}

theorem D₀_eq : B₀ ∪ oppB B₀ = D₀ := by
  decide +kernel

theorem D₀_compl : D₀ᶜ = X₀ ∪ (hexT (dg 1) ∪ hexT (dg 1 + 3)) := by
  decide +kernel

/-- The automorphisms are transitive on the bibases. -/
theorem bibase_transitive {X : Finset (Fin 27)} (hX : IsBibase X) :
    ∃ h : C ≃g C, X = D₀.image h := by
  obtain ⟨A, A', hA, h6, rfl⟩ := hX
  have hm : A ∈ bases := mem_bases.2 ⟨h6, hA.left⟩
  obtain ⟨h, rfl⟩ := base_transitive hm
  refine ⟨h, ?_⟩
  rw [eq_oppB hm hA, oppB, levF_image, ← Finset.image_union, ← D₀_eq, oppB]

theorem compl_bibase {X : Finset (Fin 27)} (hX : IsBibase X) : IsT1 Xᶜ := by
  obtain ⟨h, rfl⟩ := bibase_transitive hX
  rw [compl_image, D₀_compl]
  exact (isT1_X₀ 1).image h

/-- **Page 58, (17).** If `𝒳` is a `𝒯₁` in the cubic graph `S`, `S ∖ 𝒳` is a bibase of `S`, and this
is a bijection from the set of the `𝒯₁` of `S` to the set of the bibases. -/
@[montpellier "74, 58"]
theorem page58_17 : Set.BijOn (fun Y : Finset (Fin 27) => Yᶜ) {Y | IsT1 Y} {X | IsBibase X} :=
  ⟨fun _ hY => compl_T1 hY, fun _ _ _ _ h => compl_injective h,
    fun X hX => ⟨Xᶜ, compl_bibase hX, compl_compl X⟩⟩

/-- There are `36` embedded `𝒯₁`. -/
theorem card_T1 : Set.ncard {Y | IsT1 Y} = 36 := by
  have h : {X | IsBibase X} = (bibases : Set (Finset (Fin 27))) :=
    Set.ext fun X => mem_bibases.symm
  rw [← Set.InjOn.ncard_image page58_17.injOn, page58_17.image_eq, h, Set.ncard_coe_finset,
    card_bibases]

/-! ## The categories -/

/-- `(Ens)ₙ`: the sets with `n` elements, with their bijections. -/
structure Ens (n : ℕ) where
  /-- The set. -/
  B : Type
  card : Nat.card B = n

instance (n : ℕ) : Category (Ens n) where
  Hom X Y := X.B ≃ Y.B
  id X := Equiv.refl X.B
  comp f g := f.trans g

/-- The category of the graphs isomorphic to a given graph, with their isomorphisms. -/
structure Form {W : Type} (H : SimpleGraph W) where
  /-- The vertices. -/
  V : Type
  /-- The graph. -/
  G : SimpleGraph V
  iso : Nonempty (G ≃g H)

instance {W : Type} (H : SimpleGraph W) : Category (Form H) where
  Hom X Y := X.G ≃g Y.G
  id X := RelIso.refl _
  comp f g := f.trans g

/-- A `𝒯₁` in a graph: a set of vertices on which the graph is that of the duads. -/
def IsT1In {V : Type} (G : SimpleGraph V) (Y : Set V) : Prop := ∃ e : duad ↪g G, Set.range e = Y

/-- A bibase of a graph: a part on which the graph is bidiscrete, with halves of six elements. -/
def IsBibaseIn {V : Type} (G : SimpleGraph V) (X : Set V) : Prop :=
  ∃ A A' : Finset V, Bidisc G A A' ∧ A.card = 6 ∧ (A : Set V) ∪ A' = X

/-- The cubic graphs (`𝒯₂`) with a part having the property `P`; the morphisms are the
isomorphisms of graphs sending the part onto the part. -/
structure CubicWith (P : ∀ {V : Type}, SimpleGraph V → Set V → Prop) extends Form C where
  /-- The given part. -/
  X : Set V
  prop : P G X

/-- The isomorphisms of graphs sending the given part onto the given part. -/
@[ext]
structure PartIso {P : ∀ {V : Type}, SimpleGraph V → Set V → Prop} (S T : CubicWith P) where
  /-- The isomorphism. -/
  f : S.G ≃g T.G
  image_eq : f '' S.X = T.X

instance (P : ∀ {V : Type}, SimpleGraph V → Set V → Prop) : Category (CubicWith P) where
  Hom S T := PartIso S T
  id S := ⟨RelIso.refl _, Set.image_id _⟩
  comp f g := ⟨f.f.trans g.f, by
    refine Eq.trans ?_ g.image_eq
    rw [← f.image_eq, Set.image_image]
    rfl⟩

theorem isBibaseIn_C {X : Set (Fin 27)} : IsBibaseIn C X ↔ ∃ Y, IsBibase Y ∧ (Y : Set _) = X := by
  constructor
  · rintro ⟨A, A', h, h6, rfl⟩
    exact ⟨A ∪ A', ⟨A, A', h, h6, rfl⟩, Finset.coe_union _ _⟩
  · rintro ⟨_, ⟨A, A', h, h6, rfl⟩, rfl⟩
    exact ⟨A, A', h, h6, (Finset.coe_union _ _).symm⟩

theorem isT1In_C {X : Set (Fin 27)} : IsT1In C X ↔ ∃ Y, IsT1 Y ∧ (Y : Set _) = X := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨_, ⟨e, rfl⟩, by rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl⟩
  · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
    exact ⟨e, by rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]; rfl⟩

theorem IsT1In.map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {X : Set V}
    (h : IsT1In G X) (f : G ≃g H) : IsT1In H (f '' X) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e.trans f.toRelEmbedding, by rw [← Set.range_comp]; rfl⟩

theorem IsBibaseIn.map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {X : Set V}
    (h : IsBibaseIn G X) (f : G ≃g H) : IsBibaseIn H (f '' X) := by
  classical
  obtain ⟨A, A', h, h6, rfl⟩ := h
  have key : ∀ {D D' : Finset V}, (∀ x ∈ D, ∃! y, y ∈ D' ∧ ¬ G.Adj x y) →
      ∀ x ∈ D.image f, ∃! y, y ∈ D'.image f ∧ ¬ H.Adj x y := by
    intro D D' h x hx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := h x hx'
    refine ⟨f y, ⟨Finset.mem_image_of_mem f hy, fun e => hxy (f.map_adj_iff.1 e)⟩, ?_⟩
    rintro z ⟨hz, hxz⟩
    obtain ⟨z, hz', rfl⟩ := Finset.mem_image.1 hz
    exact congrArg f (hu z ⟨hz', fun e => hxz (f.map_adj_iff.2 e)⟩)
  refine ⟨A.image f, A'.image f, ⟨(Finset.disjoint_image f.injective).2 h.disj, ?_, ?_,
    key h.lr, fun y hy => ?_⟩, by rw [Finset.card_image_of_injective _ f.injective, h6], ?_⟩
  · simp only [Finset.forall_mem_image, f.map_adj_iff]
    exact h.left
  · simp only [Finset.forall_mem_image, f.map_adj_iff]
    exact h.right
  · simpa only [H.adj_comm y] using key h.symm.lr y hy
  · rw [Finset.coe_image, Finset.coe_image, Set.image_union]

theorem image_compl' {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (X : Set V) : f '' Xᶜ = (f '' X)ᶜ := Set.image_compl_eq f.bijective

theorem symm_image_image {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (X : Set V) : f.symm '' (f '' X) = X := f.toEquiv.symm_image_image X

/-- (17) in any cubic graph: the complement of a `𝒯₁` is a bibase. -/
theorem compl_T1In {V : Type} {G : SimpleGraph V} (i : Nonempty (G ≃g C)) {X : Set V}
    (h : IsT1In G X) : IsBibaseIn G Xᶜ := by
  obtain ⟨f⟩ := i
  obtain ⟨Y, hY, e⟩ := isT1In_C.1 (h.map f)
  have h1 : IsBibaseIn C (f '' Xᶜ) := isBibaseIn_C.2
    ⟨Yᶜ, compl_T1 hY, by rw [Finset.coe_compl, e, image_compl']⟩
  have := h1.map f.symm
  rwa [symm_image_image] at this

/-- (17) in any cubic graph: the complement of a bibase is a `𝒯₁`. -/
theorem compl_bibaseIn {V : Type} {G : SimpleGraph V} (i : Nonempty (G ≃g C)) {X : Set V}
    (h : IsBibaseIn G X) : IsT1In G Xᶜ := by
  obtain ⟨f⟩ := i
  obtain ⟨Y, hY, e⟩ := isBibaseIn_C.1 (h.map f)
  have h1 : IsT1In C (f '' Xᶜ) := isT1In_C.2
    ⟨Yᶜ, compl_bibase hY, by rw [Finset.coe_compl, e, image_compl']⟩
  have := h1.map f.symm
  rwa [symm_image_image] at this

/-- The complement, as a functor between categories of cubic graphs with a part. -/
def complFunctor (P Q : ∀ {V : Type}, SimpleGraph V → Set V → Prop)
    (h : ∀ {V : Type} {G : SimpleGraph V}, Nonempty (G ≃g C) → ∀ {X : Set V}, P G X → Q G Xᶜ) :
    CubicWith P ⥤ CubicWith Q where
  obj S := ⟨S.toForm, S.Xᶜ, h S.iso S.prop⟩
  map f := PartIso.mk f.f (by rw [image_compl', f.image_eq])

theorem compl_isEquivalence (P Q : ∀ {V : Type}, SimpleGraph V → Set V → Prop)
    (h : ∀ {V : Type} {G : SimpleGraph V}, Nonempty (G ≃g C) → ∀ {X : Set V}, P G X → Q G Xᶜ)
    (h' : ∀ {V : Type} {G : SimpleGraph V}, Nonempty (G ≃g C) → ∀ {X : Set V}, Q G X → P G Xᶜ) :
    (complFunctor P Q h).IsEquivalence where
  faithful := ⟨fun {S T} f g e => PartIso.ext (by
    have h := congrArg (fun k : PartIso _ _ => k.f) e
    exact h)⟩
  full := ⟨fun f => ⟨PartIso.mk f.f (compl_injective ((image_compl' f.f _).symm.trans f.image_eq)),
    rfl⟩⟩
  essSurj := ⟨fun T => ⟨⟨T.toForm, T.Xᶜ, h' T.iso T.prop⟩,
    ⟨⟨PartIso.mk (RelIso.refl _) ((Set.image_id _).trans (compl_compl T.X)),
      PartIso.mk (RelIso.refl _) ((Set.image_id _).trans (compl_compl T.X).symm), rfl, rfl⟩⟩⟩⟩

/-- **Page 58, (17).** The category of the `𝒯₂` with a `𝒯₁` is equivalent to that of the `𝒯₂` with a
bibase, by the complement. -/
@[montpellier "74, 58"]
theorem page58_17_compl :
    (complFunctor @IsT1In @IsBibaseIn compl_T1In).IsEquivalence :=
  compl_isEquivalence _ _ compl_T1In compl_bibaseIn

/-! ## Page 59, (18): the graph `𝒯₁(B)` -/

/-- `𝔓₂(B)`: the parts with two elements. -/
abbrev P2 (B : Type) : Type := {s : Finset B // s.card = 2}

/-- **Page 59, (18).** The graph `𝒯₁(B)`: the vertices are the parts of `B` with two elements,
linked when they are disjoint. -/
def T1G (B : Type) : SimpleGraph (P2 B) where
  Adj s t := Disjoint s.val t.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by
    have h2 := s.property
    rw [(Finset.disjoint_self_iff_empty _).1 h] at h2
    exact absurd h2.symm (Nat.succ_ne_zero 1)⟩

/-- The effect of a bijection on the pairs. -/
def mapP {B B' : Type} (f : B ≃ B') : P2 B ≃ P2 B' where
  toFun s := ⟨s.val.map f.toEmbedding, by rw [Finset.card_map, s.property]⟩
  invFun s := ⟨s.val.map f.symm.toEmbedding, by rw [Finset.card_map, s.property]⟩
  left_inv s := Subtype.ext (by
    change (s.val.map f.toEmbedding).map f.symm.toEmbedding = s.val
    ext x
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply])
  right_inv s := Subtype.ext (by
    change (s.val.map f.symm.toEmbedding).map f.toEmbedding = s.val
    ext x
    simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply])

theorem mem_mapP {B B' : Type} (f : B ≃ B') (s : P2 B) (b : B) : f b ∈ (mapP f s).val ↔ b ∈ s.val :=
  Finset.mem_map' f.toEmbedding

/-- The effect of a bijection on `𝒯₁(B)`. -/
def isoP {B B' : Type} (f : B ≃ B') : T1G B ≃g T1G B' where
  toEquiv := mapP f
  map_rel_iff' := Finset.disjoint_map f.toEmbedding

/-- Two elements lying in the same pairs are equal. -/
theorem eq_of_pairs {B : Type} (hB : Nat.card B = 6) {x y : B}
    (h : ∀ s : P2 B, x ∈ s.val ↔ y ∈ s.val) : x = y := by
  classical
  by_contra hxy
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; decide)
  have := Fintype.ofFinite B
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, y} : Finset B) := by
    by_contra H
    have h1 : (Finset.univ : Finset B) ⊆ {x, y} := fun z _ => by
      by_contra h
      exact H ⟨z, h⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hB] at h2
    exact absurd h2 (by decide)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have h1 := (h ⟨{x, z}, Finset.card_pair (Ne.symm hz.1)⟩).1 (Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.1 h1 with h1 | h1
  · exact hxy h1.symm
  · exact hz.2 (Finset.mem_singleton.1 h1).symm

theorem mapP_injective {B B' : Type} (hB : Nat.card B' = 6) {f g : B ≃ B'}
    (h : ∀ s, mapP f s = mapP g s) : f = g :=
  Equiv.ext fun b => eq_of_pairs hB fun s => by
    obtain ⟨t, rfl⟩ := (mapP f).surjective s
    rw [mem_mapP, h, mem_mapP]

/-- The pair of letters of a duad. -/
def dpair (v : Fin 15) : P2 (Fin 6) := ⟨{p₁ v, p₂ v}, Finset.card_pair (p_ne v)⟩

theorem dpair_bij : Function.Bijective dpair := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem dpair_adj : ∀ u v, dadj u v = true ↔ Disjoint (dpair u).val (dpair v).val := by
  decide +kernel

/-- `𝒯₁({0, …, 5})` is the graph `duad`. -/
noncomputable def isoD : duad ≃g T1G (Fin 6) where
  toEquiv := Equiv.ofBijective dpair dpair_bij
  map_rel_iff' := fun {u v} => (dpair_adj u v).symm

theorem isoD_act (π : Equiv.Perm (Fin 6)) (v : Fin 15) :
    isoD (act π v) = isoP π (isoD v) := by
  refine Subtype.ext ?_
  change ({p₁ (act π v), p₂ (act π v)} : Finset (Fin 6)) =
    ({p₁ v, p₂ v} : Finset (Fin 6)).map π.toEmbedding
  rw [Finset.map_insert, Finset.map_singleton]
  change _ = ({π (p₁ v), π (p₂ v)} : Finset (Fin 6))
  rcases p_ix _ _ (π.injective.ne (p_ne v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [act, h1, h2]
  · rw [act, h1, h2, Finset.pair_comm]

theorem equiv6 {B : Type} {n : ℕ} [NeZero n] (hB : Nat.card B = n) : Nonempty (B ≃ Fin n) :=
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; exact NeZero.ne n)
  ⟨Finite.equivFinOfCardEq hB⟩

/-- An isomorphism from `𝒯₁(B)` to `𝒯₁(B')` comes from a bijection from `B` to `B'`. -/
theorem isoP_full {B B' : Type} (hB : Nat.card B = 6) (hB' : Nat.card B' = 6)
    (φ : T1G B ≃g T1G B') : ∃ f : B ≃ B', isoP f = φ := by
  obtain ⟨b⟩ := equiv6 hB
  obtain ⟨b'⟩ := equiv6 hB'
  let ψ : duad ≃g duad :=
    (((isoD.trans (isoP b.symm)).trans φ).trans (isoP b')).trans isoD.symm
  obtain ⟨π, hπ⟩ := autDuad.surjective ψ
  have key : ∀ v, isoP b' (φ (isoP b.symm (isoD v))) = isoP π (isoD v) := fun v => by
    rw [← isoD_act]
    have h : act π v = ψ v := congrArg (fun g : duad ≃g duad => g v) hπ
    rw [h]
    exact (isoD.apply_symm_apply _).symm
  refine ⟨(b.trans π).trans b'.symm, RelIso.ext fun s => (isoP b').injective ?_⟩
  obtain ⟨v, hv⟩ := isoD.surjective (isoP b s)
  have hs : isoP b.symm (isoD v) = s := by
    rw [hv]
    exact (mapP b).symm_apply_apply s
  have h := key v
  rw [hs, hv] at h
  rw [h]
  refine Subtype.ext (Finset.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := ((b.trans π).trans b'.symm).trans b' |>.surjective x
  rw [show (((b.trans π).trans b'.symm).trans b') x = b' (((b.trans π).trans b'.symm) x) from rfl]
  refine (mem_mapP b' _ _).trans ((mem_mapP _ _ _).trans ?_)
  rw [show b' (((b.trans π).trans b'.symm) x) = π (b x) from b'.apply_symm_apply _]
  exact ((mem_mapP π _ _).trans (mem_mapP b _ _)).symm

/-- The functor `B ↦ 𝒯₁(B)` of p. 59. -/
noncomputable def T1Functor : Ens 6 ⥤ Form duad where
  obj B := ⟨P2 B.B, T1G B.B, by
    obtain ⟨b⟩ := equiv6 B.card
    exact ⟨(isoP b).trans isoD.symm⟩⟩
  map f := isoP f
  map_id B := RelIso.ext fun s => Subtype.ext Finset.map_refl
  map_comp {X Y Z} f g := RelIso.ext fun s => Subtype.ext
    (Finset.map_map (Equiv.toEmbedding f) (Equiv.toEmbedding g) s.val).symm

/-- **Page 59, (18).** The functor `B ↦ 𝒯₁(B)` is an equivalence from the category `(Ens)₆` to the
category of the `𝒯₁` (with the bijections and the isomorphisms as morphisms). -/
@[montpellier "74, 59"]
theorem page59_18 : T1Functor.IsEquivalence where
  faithful := ⟨fun {X Y} f g h => mapP_injective Y.card fun s =>
    congrArg (fun k : T1G X.B ≃g T1G Y.B => k s) h⟩
  full := ⟨fun {X Y} φ => isoP_full X.card Y.card φ⟩
  essSurj := ⟨fun T => by
    obtain ⟨t⟩ := T.iso
    let k : T1G (Fin 6) ≃g T.G := isoD.symm.trans t.symm
    exact ⟨⟨Fin 6, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]⟩,
      ⟨⟨k, k.symm, RelIso.ext k.symm_apply_apply, RelIso.ext k.apply_symm_apply⟩⟩⟩⟩

/-! ## Page 58, (17): `(Ens)₆ × (Ens)₂` -/

/-- The cubic graph of a pair `(B, E)`: the vertices are those of `B × E` and the pairs of `B`;
`(b, e)` and `(b', e')` are linked when `b ≠ b'` and `e ≠ e'`, `(b, e)` and `s` when `b ∈ s`, two
pairs when they are disjoint. -/
def sch (B E : Type) : SimpleGraph ((B × E) ⊕ P2 B) where
  Adj
    | .inl x, .inl y => x.1 ≠ y.1 ∧ x.2 ≠ y.2
    | .inl x, .inr s => x.1 ∈ s.val
    | .inr s, .inl x => x.1 ∈ s.val
    | .inr s, .inr t => (T1G B).Adj s t
  symm := ⟨by
    rintro (x | s) (y | t) h
    exacts [⟨h.1.symm, h.2.symm⟩, h, h, (T1G B).adj_symm h]⟩
  loopless := ⟨by
    rintro (x | s) h
    exacts [h.1 rfl, (T1G B).loopless.irrefl s h]⟩

/-- The effect of two bijections on `sch`. -/
def schIso {B B' E E' : Type} (f : B ≃ B') (g : E ≃ E') : sch B E ≃g sch B' E' where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr f g) (mapP f)
  map_rel_iff' := by
    rintro (x | s) (y | t)
    exacts [and_congr f.injective.ne_iff g.injective.ne_iff, mem_mapP f t x.1, mem_mapP f s y.1,
      (isoP f).map_rel_iff']

theorem schIso_image {B B' E E' : Type} (f : B ≃ B') (g : E ≃ E') :
    schIso f g '' Set.range Sum.inl = Set.range Sum.inl := by
  rw [← Set.range_comp]
  change Set.range (Sum.inl ∘ Equiv.prodCongr f g) = _
  exact (Equiv.prodCongr f g).surjective.range_comp _

/-- The lines `aᵢ`, `bᵢ`, `cᵢⱼ` as vertices of `sch {0, …, 5} {0, 1}`. -/
def lab (v : Fin 27) : (Fin 6 × Fin 2) ⊕ P2 (Fin 6) :=
  if h : v.val < 12 then .inl (⟨v.val % 6, Nat.mod_lt _ (by decide)⟩, ⟨v.val / 6, by omega⟩)
  else .inr (dpair ⟨v.val - 12, by omega⟩)

instance : DecidableRel (sch (Fin 6) (Fin 2)).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 ≠ y.2))
  | .inl x, .inr s => inferInstanceAs (Decidable (x.1 ∈ s.val))
  | .inr s, .inl x => inferInstanceAs (Decidable (x.1 ∈ s.val))
  | .inr s, .inr t => inferInstanceAs (Decidable (Disjoint s.val t.val))

theorem lab_bij : Function.Bijective lab := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem lab_adj : ∀ u v, (sch (Fin 6) (Fin 2)).Adj (lab u) (lab v) ↔ mt u v = true := by
  decide +kernel

theorem lab_left : ∀ v, (lab v).isLeft = true ↔ v ∈ D₀ := by
  decide +kernel

/-- The cubic graph is `sch {0, …, 5} {0, 1}`. -/
noncomputable def labIso : C ≃g sch (Fin 6) (Fin 2) where
  toEquiv := Equiv.ofBijective lab lab_bij
  map_rel_iff' := fun {u v} => (lab_adj u v).trans (adj_iff u v).symm

theorem labIso_image : labIso '' (D₀ : Set (Fin 27)) = Set.range Sum.inl := by
  ext x
  obtain ⟨v, rfl⟩ := labIso.surjective x
  rw [labIso.injective.mem_set_image, Finset.mem_coe, ← lab_left, Sum.isLeft_iff]
  exact exists_congr fun y => eq_comm

theorem isBibase_D₀ : IsBibaseIn C (D₀ : Set (Fin 27)) :=
  isBibaseIn_C.2 ⟨D₀, D₀_eq ▸ ⟨B₀, oppB B₀, bidisc_oppB B₀_mem, by decide, rfl⟩, rfl⟩

/-- An isomorphism from `sch B E` to `sch B' E'` that respects the bibases comes from a bijection
from `B` to `B'` and one from `E` to `E'`. -/
theorem sch_full {B B' E E' : Type} (hB : Nat.card B = 6) (hB' : Nat.card B' = 6)
    (hE : Nat.card E = 2) (hE' : Nat.card E' = 2) (φ : sch B E ≃g sch B' E')
    (hφ : φ '' Set.range Sum.inl = Set.range Sum.inl) :
    ∃ (f : B ≃ B') (g : E ≃ E'), schIso f g = φ := by
  classical
  have : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; decide)
  have : Finite B' := Nat.finite_of_card_ne_zero (by rw [hB']; decide)
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hE]; decide)
  have : Finite E' := Nat.finite_of_card_ne_zero (by rw [hE']; decide)
  have hl : ∀ x, ∃ y, φ (.inl x) = .inl y := fun x => by
    have : φ (.inl x) ∈ Set.range Sum.inl := hφ ▸ Set.mem_image_of_mem φ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := this
    exact ⟨y, hy.symm⟩
  have hr : ∀ s, ∃ t, φ (.inr s) = .inr t := fun s => by
    rcases h : φ (.inr s) with y | t
    · have : φ (.inr s) ∈ φ '' Set.range Sum.inl := hφ.symm ▸ ⟨y, h.symm⟩
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := this
      exact absurd (φ.injective hx) Sum.inl_ne_inr
    · exact ⟨t, rfl⟩
  choose p hp using hl
  choose q hq using hr
  have hqs : Function.Surjective q := fun t => by
    obtain ⟨x | s, hx⟩ := φ.surjective (.inr t)
    · rw [hp] at hx
      exact absurd hx Sum.inl_ne_inr
    · exact ⟨s, Sum.inr_injective ((hq s).symm.trans hx)⟩
  have hpi : Function.Injective p := fun x y h => by
    have := (hp x).trans ((congrArg _ h).trans (hp y).symm)
    exact Sum.inl_injective (φ.injective this)
  have hpq : ∀ x s, (p x).1 ∈ (q s).val ↔ x.1 ∈ s.val := fun x s => by
    have h : (sch B' E').Adj (φ (.inl x)) (φ (.inr s)) ↔ (sch B E).Adj (.inl x) (.inr s) :=
      φ.map_adj_iff
    rw [hp, hq] at h
    exact h
  have hpp : ∀ x y, (p x).1 ≠ (p y).1 ∧ (p x).2 ≠ (p y).2 ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := fun x y => by
    have h : (sch B' E').Adj (φ (.inl x)) (φ (.inl y)) ↔ (sch B E).Adj (.inl x) (.inl y) :=
      φ.map_adj_iff
    rw [hp, hp] at h
    exact h
  -- the first component only depends on `b`
  have h1 : ∀ x y, (p x).1 = (p y).1 ↔ x.1 = y.1 := fun x y => by
    constructor
    · exact fun h => eq_of_pairs hB fun s => by rw [← hpq x s, ← hpq y s, h]
    · refine fun h => eq_of_pairs hB' fun t => ?_
      obtain ⟨s, rfl⟩ := hqs t
      rw [hpq, hpq, h]
  -- in a set with two elements, two elements different from a third one are equal
  have two : ∀ {F : Type}, Nat.card F = 2 → ∀ {x y z : F}, x ≠ z → y ≠ z → x = y := by
    intro F hF x y z hx hy
    obtain ⟨e⟩ := equiv6 hF
    refine e.injective ?_
    have h1 := e.injective.ne hx
    have h2 := e.injective.ne hy
    omega
  have other : ∀ {F : Type}, 2 ≤ Nat.card F → ∀ x : F, ∃ y, y ≠ x := by
    intro F hF x
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    have := Finite.one_lt_card_iff_nontrivial.1 (show 1 < Nat.card F by omega)
    exact exists_ne x
  -- the second component only depends on `e`
  have h2 : ∀ x y, x.2 = y.2 → (p x).2 = (p y).2 := fun x y h => by
    by_cases hb : x.1 = y.1
    · rw [Prod.ext hb h]
    · obtain ⟨e, he⟩ := other hE.ge x.2
      by_cases hxy : (p x).2 = (p y).2
      · exact hxy
      · -- a vertex `(c, e)` with `c` different from `x.1` and `y.1`
        obtain ⟨c, hcx, hcy⟩ : ∃ c, c ≠ x.1 ∧ c ≠ y.1 := by
          by_contra H
          refine hb (eq_of_pairs hB fun s => ?_)
          exfalso
          have : Function.Injective fun c : B => decide (c = x.1) := fun c d hcd => by
            have hcd : decide (c = x.1) = decide (d = x.1) := hcd
            by_cases h1 : c = x.1
            · have : d = x.1 := of_decide_eq_true (hcd ▸ decide_eq_true h1)
              rw [h1, this]
            · have h2 : d ≠ x.1 := of_decide_eq_false (hcd ▸ decide_eq_false h1)
              have a : ∀ z, z ≠ x.1 → z = y.1 := fun z hz => by
                by_contra h
                exact H ⟨z, hz, h⟩
              rw [a c h1, a d h2]
          have := Nat.card_le_card_of_injective _ this
          rw [hB, Nat.card_eq_fintype_card, Fintype.card_bool] at this
          exact absurd this (by decide)
        have k1 := ((hpp x (c, e)).2 ⟨hcx.symm, he.symm⟩).2
        have k2 := ((hpp y (c, e)).2 ⟨hcy.symm, fun h' => he (h.trans h').symm⟩).2
        exact two hE' k1 k2
  obtain ⟨b₀⟩ : Nonempty B := (equiv6 hB).map fun e => e.symm 0
  obtain ⟨e₀⟩ : Nonempty E := (equiv6 hE).map fun e => e.symm 0
  have hf : Function.Injective fun b => (p (b, e₀)).1 := fun b b' h => (h1 _ _).1 h
  have hg : Function.Injective fun e => (p (b₀, e)).2 := fun e e' h =>
    congrArg Prod.snd (hpi (Prod.ext ((h1 (b₀, e) (b₀, e')).2 rfl) h))
  let f : B ≃ B' := Equiv.ofBijective _ (hf.bijective_of_nat_card_le (by rw [hB, hB']))
  let g : E ≃ E' := Equiv.ofBijective _ (hg.bijective_of_nat_card_le (by rw [hE, hE']))
  refine ⟨f, g, RelIso.ext ?_⟩
  rintro (x | s)
  · rw [hp]
    exact congrArg Sum.inl (Prod.ext ((h1 (x.1, e₀) x).2 rfl) (h2 (b₀, x.2) x rfl))
  · rw [hq]
    refine congrArg Sum.inr (Subtype.ext (Finset.ext fun b' => ?_))
    obtain ⟨b, rfl⟩ := f.surjective b'
    exact (mem_mapP f s b).trans (hpq (b, e₀) s).symm

/-- The functor `(B, E) ↦ (sch B E, B × E)` from `(Ens)₆ × (Ens)₂` to the cubic graphs with a
bibase. -/
noncomputable def schFunctor : Ens 6 × Ens 2 ⥤ CubicWith @IsBibaseIn where
  obj P := ⟨⟨_, sch P.1.B P.2.B, by
      obtain ⟨b⟩ := equiv6 P.1.card
      obtain ⟨e⟩ := equiv6 P.2.card
      exact ⟨(schIso b e).trans labIso.symm⟩⟩, Set.range Sum.inl, by
      obtain ⟨b⟩ := equiv6 P.1.card
      obtain ⟨e⟩ := equiv6 P.2.card
      have h := (isBibase_D₀.map labIso).map (schIso b.symm e.symm)
      rwa [labIso_image, schIso_image] at h⟩
  map f := PartIso.mk (schIso f.1 f.2) (schIso_image _ _)
  map_id P := PartIso.ext (RelIso.ext (by
    rintro (x | s)
    exacts [rfl, congrArg Sum.inr (Subtype.ext Finset.map_refl)]))
  map_comp f g := PartIso.ext (RelIso.ext (by
    rintro (x | s)
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (Finset.map_map (Equiv.toEmbedding f.1)
        (Equiv.toEmbedding g.1) s.val).symm)))

/-- **Page 58, (17).** The category of the `𝒯₂` with a bibase is equivalent to `(Ens)₆ × (Ens)₂`; so
is that of the `𝒯₂` with a `𝒯₁`, by `page58_17_compl`. -/
@[montpellier "74, 58"]
theorem page58_17_equiv : schFunctor.IsEquivalence where
  faithful := ⟨fun {P Q} f g h => by
    have h' : ∀ x, schIso f.1 f.2 x = schIso g.1 g.2 x := fun x =>
      congrArg (fun k : sch P.1.B P.2.B ≃g sch Q.1.B Q.2.B => k x) (congrArg PartIso.f h)
    obtain ⟨b₀⟩ : Nonempty P.1.B := (equiv6 P.1.card).map fun e => e.symm 0
    exact Prod.ext (mapP_injective Q.1.card fun s => Sum.inr_injective (h' (.inr s)))
      (Equiv.ext fun e => congrArg Prod.snd (Sum.inl_injective (h' (.inl (b₀, e)))))⟩
  full := ⟨fun {P Q} φ => by
    obtain ⟨f, g, h⟩ := sch_full P.1.card Q.1.card P.2.card Q.2.card φ.f φ.image_eq
    exact ⟨(f, g), PartIso.ext h⟩⟩
  essSurj := ⟨fun T => by
    obtain ⟨t⟩ := T.iso
    obtain ⟨X, hX, e⟩ := isBibaseIn_C.1 (T.prop.map t)
    obtain ⟨h, rfl⟩ := bibase_transitive hX
    let k : sch (Fin 6) (Fin 2) ≃g T.G := (labIso.symm.trans h).trans t.symm
    have hk : k '' Set.range Sum.inl = T.X := by
      rw [← symm_image_image t T.X, ← e, Finset.coe_image, ← labIso_image, Set.image_image,
        Set.image_image]
      exact Set.image_congr fun x _ => congrArg (fun y => t.symm (h y)) (labIso.symm_apply_apply x)
    have hk' : k.symm '' T.X = Set.range Sum.inl := by rw [← hk, symm_image_image]
    exact ⟨(⟨Fin 6, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]⟩,
        ⟨Fin 2, by rw [Nat.card_eq_fintype_card, Fintype.card_fin]⟩),
      ⟨⟨PartIso.mk k hk, PartIso.mk k.symm hk', PartIso.ext (RelIso.ext k.symm_apply_apply),
        PartIso.ext (RelIso.ext k.apply_symm_apply)⟩⟩⟩⟩

end Grothendieck.Folder74Categories
