/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147Contraction
public import Mathlib.CategoryTheory.EpiMono
import Grothendieck.Attr

/-!
# Folder 147, pages 89 to 99: normalisation morphisms of weighted graphs

A normalisation morphism `G' → G` of « maquettes » (p. 94) identifies `G'` with a subgraph of `G`,
together with an injective map from the marked points of `G'` to the marked points of `G` and the
half-edges of `G` which are not in the subgraph; the genera are the same. In the language of the
« graphes avec boucles aplaties » (pp. 95, 96), where a marked point is a half-edge fixed by the
reversal, this is an injective map on vertices and an injective map on half-edges, compatible with
the origins, and with the reversal on the half-edges which belong to an edge of `G'`.

* `Normalisation`, `Normalisation.ofPair` (p. 94): the definition, and the pair `(f_G, f_I)` of the
  page.
* `Normalisation.refl`, `Normalisation.trans`, `Strict.trans`, `Maquette`: composition, category of
  the strict morphisms, `isIso_iff` its isomorphisms, `mono` (p. 98).
* `cut`, `Strict.exists_iso_cut`, `exists_cut_to_cut_iff` (pp. 97-99): the strict morphisms to `G`
  correspond to the sets of edges of `G`, with the opposite order.
* `glue`, `Strict.exists_iso_glue` (margin of p. 97): the converse construction.
* `exists_factorisation` (pp. 97, 98): a morphism is a strict one, after the removal of marked
  points and of connected components.
* `Strict.stable_iff`, `stable_of_surjective` (p. 99).
* `point`, `pointTo` (p. 93): the morphism from the vertex `α` with its half-edges.
* `exists_iso_of_generisation_normalisation` (p. 89): a morphism which is both a generisation and a
  normalisation is an isomorphism.

The curves, the multiplicities `M_G` and the proposition of p. 100 are not formalised.

## References

* A. Grothendieck, folder 147, pp. 89-99, transcription `transcripts/147/batch-05.fr.tex`. The
  facsimile was read.
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

universe u

namespace WeightedGraph

variable {S H S' H' S'' H'' : Type*}

/-- P. 94: a normalisation morphism from `G'` to `G`. The map `half` is `f_G` on the half-edges
which belong to an edge, and `f_I` on the marked points; its injectivity says that `f_G` and `f_I`
are injective and that the image of `f_I` avoids that of `f_G`. -/
@[ext, montpellier "147, 94"]
structure Normalisation (G' : WeightedGraph S' H') (G : WeightedGraph S H) where
  /-- The map on the vertices. -/
  vert : S' → S
  vert_injective : Function.Injective vert
  /-- The map on the half-edges, marked points included. -/
  half : H' → H
  half_injective : Function.Injective half
  origin_half : ∀ h, G.origin (half h) = vert (G'.origin h)
  inv_half : ∀ h, G'.inv h ≠ h → G.inv (half h) = half (G'.inv h)
  genus_vert : ∀ α, G.genus (vert α) = G'.genus α

/-- P. 94: the morphism defined by a pair `(f_G, f_I)`, for graphs given as on the page by the
half-edges `Ã`, `Ã'` with their reversals, and by the marked points `I`, `I'`. -/
@[montpellier "147, 94"]
def Normalisation.ofPair {A I A' I' : Type*} {o : A → S} {σ : A → A} {hσ : ∀ a, σ (σ a) = a}
    {p : I → S} {g : S → ℕ} {o' : A' → S'} {σ' : A' → A'} {hσ' : ∀ a, σ' (σ' a) = a} {p' : I' → S'}
    {g' : S' → ℕ} (fS : S' → S) (fA : A' → A) (fI : I' → A ⊕ I) (hS : Function.Injective fS)
    (hA : Function.Injective fA) (hI : Function.Injective fI)
    (hJ : ∀ i a, fI i ≠ .inl (fA a)) (ho : ∀ a, o (fA a) = fS (o' a))
    (hAσ : ∀ a, σ (fA a) = fA (σ' a)) (hp : ∀ i, Sum.elim o p (fI i) = fS (p' i))
    (hg : ∀ α, g (fS α) = g' α) :
    Normalisation (ofLegs o' σ' hσ' p' g') (ofLegs o σ hσ p g) where
  vert := fS
  vert_injective := hS
  half := Sum.elim (fun a => .inl (fA a)) fI
  half_injective := by
    rintro (a | i) (b | j) h
    · exact congrArg _ (hA (Sum.inl_injective h))
    · exact absurd h.symm (hJ j a)
    · exact absurd h (hJ i b)
    · exact congrArg _ (hI h)
  origin_half := by
    rintro (a | i)
    · exact ho a
    · exact hp i
  inv_half := by
    rintro (a | i) h
    · exact congrArg Sum.inl (hAσ a)
    · exact absurd rfl h
  genus_vert := hg

namespace Normalisation

variable {G : WeightedGraph S H} {G' : WeightedGraph S' H'} {G'' : WeightedGraph S'' H''}

/-- A half-edge which belongs to an edge goes to one which belongs to an edge. -/
lemma inv_half_ne (f : Normalisation G' G) {h : H'} (hh : G'.inv h ≠ h) :
    G.inv (f.half h) ≠ f.half h := by
  rw [f.inv_half h hh]
  exact fun e => hh (f.half_injective e)

/-- P. 98: the identity. -/
@[montpellier "147, 98"]
def refl (G : WeightedGraph S H) : Normalisation G G where
  vert := id
  vert_injective := Function.injective_id
  half := id
  half_injective := Function.injective_id
  origin_half _ := rfl
  inv_half _ _ := rfl
  genus_vert _ := rfl

/-- P. 98: the composite of two normalisation morphisms, `f` and then `f'`. -/
@[montpellier "147, 98"]
def trans (f : Normalisation G'' G') (f' : Normalisation G' G) : Normalisation G'' G where
  vert := f'.vert ∘ f.vert
  vert_injective := f'.vert_injective.comp f.vert_injective
  half := f'.half ∘ f.half
  half_injective := f'.half_injective.comp f.half_injective
  origin_half h := (f'.origin_half _).trans (congrArg _ (f.origin_half h))
  inv_half h hh := (f'.inv_half _ (f.inv_half_ne hh)).trans (congrArg _ (f.inv_half h hh))
  genus_vert α := (f'.genus_vert _).trans (f.genus_vert α)

/-- The inverse of an isomorphism. -/
def isoInv (φ : Iso G' G) : Iso G G' where
  vert := φ.vert.symm
  half := φ.half.symm
  origin_half h := by
    obtain ⟨k, rfl⟩ := φ.half.surjective h
    rw [φ.half.symm_apply_apply, φ.origin_half, φ.vert.symm_apply_apply]
  inv_half h := by
    obtain ⟨k, rfl⟩ := φ.half.surjective h
    rw [φ.half.symm_apply_apply, φ.inv_half, φ.half.symm_apply_apply]
  genus_vert α := by
    obtain ⟨β, rfl⟩ := φ.vert.surjective α
    rw [φ.vert.symm_apply_apply, φ.genus_vert]

/-- P. 94: an isomorphism is a normalisation morphism. -/
@[montpellier "147, 94"]
def ofIso (φ : Iso G' G) : Normalisation G' G where
  vert := φ.vert
  vert_injective := φ.vert.injective
  half := φ.half
  half_injective := φ.half.injective
  origin_half := φ.origin_half
  inv_half h _ := φ.inv_half h
  genus_vert := φ.genus_vert

/-- P. 94, margin: a normalisation morphism is strict if `S' ≃ S` and `I' ≃ I ⊔ J̃`, where `J̃` is
the set of the half-edges of `G` that belong to an edge but do not come from an edge of `G'`. -/
@[montpellier "147, 94"]
def Strict (f : Normalisation G' G) : Prop :=
  Function.Surjective f.vert ∧
    ∀ k, (∃ h, G'.inv h ≠ h ∧ f.half h = k) ∨ ∃ h, G'.inv h = h ∧ f.half h = k

/-- A morphism is strict if and only if it is bijective on the vertices and on the half-edges. -/
theorem strict_iff (f : Normalisation G' G) :
    f.Strict ↔ Function.Bijective f.vert ∧ Function.Bijective f.half := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨⟨f.vert_injective, h1⟩, f.half_injective, fun k => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨h1.2, fun k => ?_⟩⟩
  · rcases h2 k with ⟨h, -, e⟩ | ⟨h, -, e⟩ <;> exact ⟨h, e⟩
  · obtain ⟨h, e⟩ := h2.2 k
    by_cases hh : G'.inv h = h
    · exact .inr ⟨h, hh, e⟩
    · exact .inl ⟨h, hh, e⟩

theorem strict_refl (G : WeightedGraph S H) : (refl G).Strict :=
  (strict_iff _).2 ⟨Function.bijective_id, Function.bijective_id⟩

theorem strict_ofIso (φ : Iso G' G) : (ofIso φ).Strict :=
  (strict_iff _).2 ⟨φ.vert.bijective, φ.half.bijective⟩

/-- P. 98: the composite of two strict morphisms is strict. -/
@[montpellier "147, 98"]
theorem Strict.trans {f : Normalisation G'' G'} {f' : Normalisation G' G} (h : f.Strict)
    (h' : f'.Strict) : (f.trans f').Strict := by
  rw [strict_iff] at h h' ⊢
  exact ⟨h'.1.comp h.1, h'.2.comp h.2⟩

/-- Two morphisms to `G'` with the same composite with `f` are equal. -/
theorem trans_cancel (f : Normalisation G' G) {a b : Normalisation G'' G'}
    (h : a.trans f = b.trans f) : a = b := by
  ext x
  · exact f.vert_injective (congrArg (fun c : Normalisation G'' G => c.vert x) h)
  · exact f.half_injective (congrArg (fun c : Normalisation G'' G => c.half x) h)

end Normalisation

end WeightedGraph

/-! ### The category of the strict morphisms (p. 98) -/

/-- The objects of the category of p. 98: a weighted graph with its sets of vertices and half-edges
(« maquette »). -/
@[montpellier "147, 98"]
structure Maquette : Type (u + 1) where
  /-- The set of vertices. -/
  vertices : Type u
  /-- The set of half-edges, marked points included. -/
  halfEdges : Type u
  /-- The weighted graph. -/
  graph : WeightedGraph vertices halfEdges

namespace Maquette

open CategoryTheory WeightedGraph

/-- P. 98: the maquettes and the strict normalisation morphisms form a category. -/
@[montpellier "147, 98"]
instance : Category Maquette.{u} where
  Hom G' G := {f : Normalisation G'.graph G.graph // f.Strict}
  id G := ⟨.refl G.graph, Normalisation.strict_refl _⟩
  comp f f' := ⟨f.val.trans f'.val, f.property.trans f'.property⟩

/-- P. 98: the morphisms of this category are monomorphisms. -/
@[montpellier "147, 98"]
instance mono {G' G : Maquette.{u}} (f : G' ⟶ G) : Mono f :=
  ⟨fun _ _ h => Subtype.ext (f.val.trans_cancel (congrArg Subtype.val h))⟩

/-- P. 98: the isomorphisms of this category are the ordinary isomorphisms of maquettes: a strict
morphism is an isomorphism if and only if it comes from one. -/
@[montpellier "147, 98"]
theorem isIso_iff {G' G : Maquette.{u}} (f : G' ⟶ G) :
    IsIso f ↔ ∃ φ : Iso G'.graph G.graph, f.val = Normalisation.ofIso φ := by
  constructor
  · rintro ⟨k, h1, h2⟩
    have v1 : ∀ x, k.val.vert (f.val.vert x) = x := fun x =>
      congrArg (fun c : G' ⟶ G' => c.val.vert x) h1
    have v2 : ∀ x, f.val.vert (k.val.vert x) = x := fun x =>
      congrArg (fun c : G ⟶ G => c.val.vert x) h2
    have w1 : ∀ x, k.val.half (f.val.half x) = x := fun x =>
      congrArg (fun c : G' ⟶ G' => c.val.half x) h1
    have w2 : ∀ x, f.val.half (k.val.half x) = x := fun x =>
      congrArg (fun c : G ⟶ G => c.val.half x) h2
    refine ⟨⟨⟨f.val.vert, k.val.vert, v1, v2⟩, ⟨f.val.half, k.val.half, w1, w2⟩,
      f.val.origin_half, fun h => ?_, f.val.genus_vert⟩, rfl⟩
    change G.graph.inv (f.val.half h) = f.val.half (G'.graph.inv h)
    by_cases hh : G'.graph.inv h = h
    · by_contra hne
      have h3 : G.graph.inv (f.val.half h) ≠ f.val.half h := by rwa [hh] at hne
      have h4 := k.val.inv_half_ne h3
      rw [w1] at h4
      exact h4 hh
    · exact f.val.inv_half h hh
  · rintro ⟨φ, h⟩
    refine ⟨⟨Normalisation.ofIso (Normalisation.isoInv φ), Normalisation.strict_ofIso _⟩, ?_, ?_⟩
    · refine Subtype.ext (Normalisation.ext (funext fun x => ?_) (funext fun x => ?_))
      · change φ.vert.symm (f.val.vert x) = x
        rw [h]
        exact φ.vert.symm_apply_apply x
      · change φ.half.symm (f.val.half x) = x
        rw [h]
        exact φ.half.symm_apply_apply x
    · refine Subtype.ext (Normalisation.ext (funext fun x => ?_) (funext fun x => ?_))
      · change f.val.vert (φ.vert.symm x) = x
        rw [h]
        exact φ.vert.apply_symm_apply x
      · change f.val.half (φ.half.symm x) = x
        rw [h]
        exact φ.half.apply_symm_apply x

end Maquette

namespace WeightedGraph

variable {S H S' H' S'' H'' : Type*}

/-! ### Cutting edges (pp. 97 to 99) -/

section Cut

variable (G : WeightedGraph S H) [DecidableEq H] [Fintype H]

/-- P. 97: the graph obtained from `G` by cutting the edges of the set `C`, each of which becomes
two marked points (« découpé de `G` suivant `C` », p. 99). -/
@[montpellier "147, 97", montpellier "147, 99"]
def cut (C : Finset (Sym2 H)) : WeightedGraph S H := G.keep (G.edges \ C)

variable {G}

lemma isIn_sdiff {C : Finset (Sym2 H)} {h : H} :
    G.IsIn (G.edges \ C) h ↔ G.inv h ≠ h ∧ s(h, G.inv h) ∉ C := by
  rw [IsIn, mem_sdiff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, G.mk_mem_edges h.1, h.2⟩⟩

lemma cut_inv_of_ne {C : Finset (Sym2 H)} {h : H} (hh : (G.cut C).inv h ≠ h) :
    G.inv h = (G.cut C).inv h :=
  (G.keep_inv_of_isIn ((G.keep_inv_ne_iff _).1 hh)).symm

lemma cut_inv_ne_iff {C : Finset (Sym2 H)} {h : H} :
    (G.cut C).inv h ≠ h ↔ G.inv h ≠ h ∧ s(h, G.inv h) ∉ C :=
  (G.keep_inv_ne_iff _).trans isIn_sdiff

variable (G) in
/-- P. 97: the strict normalisation morphism from the cut graph to `G`. -/
@[montpellier "147, 97"]
def cutTo (C : Finset (Sym2 H)) : Normalisation (G.cut C) G where
  vert := id
  vert_injective := Function.injective_id
  half := id
  half_injective := Function.injective_id
  origin_half _ := rfl
  inv_half _ hh := cut_inv_of_ne hh
  genus_vert _ := rfl

theorem strict_cutTo (C : Finset (Sym2 H)) : (G.cutTo C).Strict :=
  (Normalisation.strict_iff _).2 ⟨Function.bijective_id, Function.bijective_id⟩

/-- Pp. 97 to 99: every strict normalisation morphism `f` to `G` is isomorphic to `G.cutTo C`, for
the set `C` of the edges of `G` which do not come from an edge of the source. -/
@[montpellier "147, 97–99"]
theorem Normalisation.Strict.exists_iso_cut {G' : WeightedGraph S' H'} {f : Normalisation G' G}
    (hf : f.Strict) : ∃ C ⊆ G.edges, ∃ φ : Iso G' (G.cut C),
      (Normalisation.ofIso φ).trans (G.cutTo C) = f := by
  classical
  obtain ⟨h1, h2⟩ := (Normalisation.strict_iff f).1 hf
  let C : Finset (Sym2 H) := (univ.filter fun k => G.inv k ≠ k ∧
    ∀ h, f.half h = k → G'.inv h = h).image fun k => s(k, G.inv k)
  have hC : ∀ h, G.inv (f.half h) ≠ f.half h → (s(f.half h, G.inv (f.half h)) ∈ C ↔
      G'.inv h = h) := by
    intro h hh
    constructor
    · intro hm
      obtain ⟨k, hk, e⟩ := mem_image.1 hm
      obtain ⟨-, hk1, hk2⟩ := mem_filter.1 hk
      rcases G.mk_eq_mk_iff.1 e with rfl | rfl
      · exact hk2 h rfl
      · by_contra hne
        have h3 := f.inv_half h hne
        have h4 := hk2 (G'.inv h) h3.symm
        rw [G'.inv_inv] at h4
        exact hne h4.symm
    · intro he
      refine mem_image.2 ⟨f.half h, mem_filter.2 ⟨mem_univ _, hh, fun k hk => ?_⟩, rfl⟩
      rwa [f.half_injective hk]
  refine ⟨C, fun e he => ?_, ⟨Equiv.ofBijective _ h1, Equiv.ofBijective _ h2, f.origin_half,
    fun h => ?_, f.genus_vert⟩, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 he
    exact G.mk_mem_edges (mem_filter.1 hk).2.1
  · change (G.cut C).inv (f.half h) = f.half (G'.inv h)
    by_cases hh : G'.inv h = h
    · rw [hh]
      by_contra hne
      obtain ⟨h3, h4⟩ := cut_inv_ne_iff.1 hne
      exact h4 ((hC h h3).2 hh)
    · have h3 := f.inv_half_ne hh
      rw [← cut_inv_of_ne (cut_inv_ne_iff.2 ⟨h3, fun h4 => hh ((hC h h3).1 h4)⟩)]
      exact f.inv_half h hh

/-- P. 98: for two sets `C`, `D` of edges, the graph cut along `C` maps to the graph cut along `D`,
over `G`, if and only if `D ⊆ C`: the strict subobjects of `G` form an ordered set anti-isomorphic
to the set of the parts of `A(G)`. In particular `C` is determined by the subobject. -/
@[montpellier "147, 98"]
theorem exists_cut_to_cut_iff {C D : Finset (Sym2 H)} (hD : D ⊆ G.edges) :
    (∃ k : Normalisation (G.cut C) (G.cut D), k.trans (G.cutTo D) = G.cutTo C) ↔ D ⊆ C := by
  constructor
  · rintro ⟨k, hk⟩ e he
    have h1 : ∀ h, k.half h = h := fun h =>
      congrArg (fun c : Normalisation (G.cut C) G => c.half h) hk
    obtain ⟨h, hh, rfl⟩ := mem_image.1 (hD he)
    by_contra hC
    have h2 := k.inv_half_ne (cut_inv_ne_iff.2 ⟨G.mem_arcs.1 hh, hC⟩)
    rw [h1] at h2
    exact (cut_inv_ne_iff.1 h2).2 he
  · intro h
    refine ⟨⟨id, Function.injective_id, id, Function.injective_id, fun _ => rfl, fun k hk => ?_,
      fun _ => rfl⟩, rfl⟩
    have h1 := cut_inv_ne_iff.1 hk
    exact (cut_inv_of_ne (cut_inv_ne_iff.2 ⟨h1.1, fun h2 => h1.2 (h h2)⟩)).symm.trans
      (cut_inv_of_ne hk)

/-- Two sets of edges with isomorphic cut graphs over `G` are equal. -/
theorem cut_injective {C D : Finset (Sym2 H)} (hC : C ⊆ G.edges) (hD : D ⊆ G.edges)
    (φ : Iso (G.cut C) (G.cut D))
    (hφ : (Normalisation.ofIso φ).trans (G.cutTo D) = G.cutTo C) : C = D := by
  refine Subset.antisymm ((exists_cut_to_cut_iff hC).1 ⟨.ofIso (Normalisation.isoInv φ), ?_⟩)
    ((exists_cut_to_cut_iff hD).1 ⟨_, hφ⟩)
  rw [← hφ]
  refine Normalisation.ext (funext fun x => ?_) (funext fun x => ?_)
  · exact φ.vert.apply_symm_apply x
  · exact φ.half.apply_symm_apply x

/-- Cutting the edges of `C` adds `2 card C` marked points. -/
theorem nu_cut {C : Finset (Sym2 H)} (hC : C ⊆ G.edges) :
    (G.cut C).nu = G.nu + 2 * C.card ∧ (G.cut C).edges = G.edges \ C := by
  have h1 := (G.cut C).card_halfEdges
  have h2 := G.card_halfEdges
  have h3 : (G.cut C).edges = G.edges \ C := G.edges_keep _ sdiff_subset
  refine ⟨?_, h3⟩
  rw [h3, card_sdiff_of_subset hC] at h1
  have h4 := card_le_card hC
  lia

end Cut

/-! ### Glueing marked points (margin of p. 97) -/

/-- P. 97, margin: the graph obtained by glueing marked points two by two, according to an
involution `τ` which moves only marked points. -/
@[montpellier "147, 97"]
def glue [DecidableEq H] (G : WeightedGraph S H) (τ : H → H) (hτ : ∀ h, τ (τ h) = h)
    (hG : ∀ h, τ h ≠ h → G.inv h = h) : WeightedGraph S H where
  origin := G.origin
  inv h := if τ h = h then G.inv h else τ h
  inv_inv h := by
    by_cases h1 : τ h = h
    · rw [ite_eq_left h1]
      by_cases h2 : τ (G.inv h) = G.inv h
      · rw [ite_eq_left h2, G.inv_inv]
      · have h3 := hG _ h2
        rw [G.inv_inv] at h3
        rw [← h3] at h2
        exact absurd h1 h2
    · rw [ite_eq_right h1, hτ, ite_eq_right (Ne.symm h1)]
  genus := G.genus

section Glue

variable [DecidableEq H] {G : WeightedGraph S H} {τ : H → H} (hτ : ∀ h, τ (τ h) = h)
  (hG : ∀ h, τ h ≠ h → G.inv h = h)

/-- The strict morphism from `G` to the glued graph. -/
def toGlue : Normalisation G (G.glue τ hτ hG) where
  vert := id
  vert_injective := Function.injective_id
  half := id
  half_injective := Function.injective_id
  origin_half _ := rfl
  inv_half h hh := ite_eq_left (by_contra fun h1 => hh (hG h h1))
  genus_vert _ := rfl

theorem strict_toGlue : (toGlue hτ hG).Strict :=
  (Normalisation.strict_iff _).2 ⟨Function.bijective_id, Function.bijective_id⟩

/-- P. 97, margin: conversely the target of a strict normalisation morphism is obtained from its
source by glueing marked points two by two. -/
@[montpellier "147, 97"]
theorem Normalisation.Strict.exists_iso_glue {K : WeightedGraph S' H'} {f : Normalisation G K}
    (hf : f.Strict) : ∃ (τ : H → H) (hτ : ∀ h, τ (τ h) = h) (hG : ∀ h, τ h ≠ h → G.inv h = h)
      (φ : Iso (G.glue τ hτ hG) K), (toGlue hτ hG).trans (.ofIso φ) = f := by
  obtain ⟨h1, h2⟩ := (Normalisation.strict_iff f).1 hf
  let e : H ≃ H' := Equiv.ofBijective _ h2
  have he : ∀ h, e h = f.half h := fun _ => rfl
  have hs : ∀ k, f.half (e.symm k) = k := e.apply_symm_apply
  let τ : H → H := fun h => if G.inv h = h then e.symm (K.inv (f.half h)) else h
  have t1 : ∀ h, G.inv h = h → τ h = e.symm (K.inv (f.half h)) := fun h hh => ite_eq_left hh
  have t2 : ∀ h, G.inv h ≠ h → τ h = h := fun h hh => ite_eq_right hh
  have t3 : ∀ h, G.inv h = h → G.inv (τ h) = τ h := fun h hh => by
    by_contra hne
    have h3 := f.inv_half _ hne
    rw [t1 h hh, hs, K.inv_inv] at h3
    have h4 := f.half_injective h3
    rw [← t1 h hh] at h4
    have h5 := congrArg G.inv h4
    rw [G.inv_inv, hh] at h5
    exact hne (h4.symm.trans h5)
  have hτ : ∀ h, τ (τ h) = h := fun h => by
    by_cases hh : G.inv h = h
    · rw [t1 _ (t3 h hh), t1 h hh, hs, K.inv_inv]
      exact e.symm_apply_apply h
    · rw [t2 h hh, t2 h hh]
  have hG : ∀ h, τ h ≠ h → G.inv h = h := fun h hh => by_contra fun h3 => hh (t2 h h3)
  refine ⟨τ, hτ, hG, ⟨Equiv.ofBijective _ h1, e, f.origin_half, fun h => ?_, f.genus_vert⟩, rfl⟩
  change K.inv (f.half h) = f.half (if τ h = h then G.inv h else τ h)
  by_cases hh : G.inv h = h
  · rw [hh, show (if τ h = h then h else τ h) = τ h by split_ifs with h3; exacts [h3.symm, rfl],
      t1 h hh, hs]
  · rw [ite_eq_left (t2 h hh)]
    exact f.inv_half h hh

end Glue

/-! ### The general morphism (pp. 97, 98) -/

namespace Normalisation

variable {G : WeightedGraph S H} {G' : WeightedGraph S' H'}

/-- Pp. 97, 98: a normalisation morphism `f : G' → G` is the composite of a morphism `k` which sends
marked points to marked points and of a strict one; and the vertices of `G'` form a union of
connected components of the target of `k`. So `G'` is obtained from `G` by cutting edges, removing
marked points, and keeping some of the connected components. -/
@[montpellier "147, 97–98"]
theorem exists_factorisation [DecidableEq H] [Fintype H] (f : Normalisation G' G) :
    ∃ C ⊆ G.edges, ∃ k : Normalisation G' (G.cut C), k.trans (G.cutTo C) = f ∧
      (∀ h, G'.inv h = h → (G.cut C).inv (k.half h) = k.half h) ∧
      (∀ x, (G.cut C).inv x ≠ x → ∃ h, k.half h = x) ∧
      ∀ α β, (G.cut C).toSimple.Reachable (k.vert α) β → β ∈ Set.range k.vert := by
  classical
  let C : Finset (Sym2 H) := (univ.filter fun x => G.inv x ≠ x ∧
    ¬∃ h, G'.inv h ≠ h ∧ f.half h = x).image fun x => s(x, G.inv x)
  have hC : ∀ x, G.inv x ≠ x → (s(x, G.inv x) ∉ C ↔ ∃ h, G'.inv h ≠ h ∧ f.half h = x) := by
    intro x hx
    constructor
    · intro hm
      by_contra hne
      exact hm (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx, hne⟩, rfl⟩)
    · rintro ⟨h, hh, rfl⟩ hm
      obtain ⟨k, hk, e⟩ := mem_image.1 hm
      obtain ⟨-, hk1, hk2⟩ := mem_filter.1 hk
      rcases G.mk_eq_mk_iff.1 e with rfl | rfl
      · exact hk2 ⟨h, hh, rfl⟩
      · exact hk2 ⟨G'.inv h, by rwa [G'.inv_inv, ne_comm], (f.inv_half h hh).symm⟩
  have h1 : ∀ x, (G.cut C).inv x ≠ x → ∃ h, G'.inv h ≠ h ∧ f.half h = x := fun x hx =>
    (hC x (cut_inv_ne_iff.1 hx).1).1 (cut_inv_ne_iff.1 hx).2
  let k : Normalisation G' (G.cut C) :=
    { vert := f.vert
      vert_injective := f.vert_injective
      half := f.half
      half_injective := f.half_injective
      origin_half := f.origin_half
      inv_half := fun h hh => by
        have h2 := f.inv_half_ne hh
        rw [← cut_inv_of_ne (cut_inv_ne_iff.2 ⟨h2, (hC _ h2).2 ⟨h, hh, rfl⟩⟩)]
        exact f.inv_half h hh
      genus_vert := f.genus_vert }
  refine ⟨C, fun e he => ?_, k, rfl, fun h hh => ?_, fun x hx => ?_, fun α β hαβ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    exact G.mk_mem_edges (mem_filter.1 hx).2.1
  · by_contra hne
    obtain ⟨h', hh', e⟩ := h1 _ hne
    rw [f.half_injective e] at hh'
    exact hh' hh
  · obtain ⟨h, -, e⟩ := h1 x hx
    exact ⟨h, e⟩
  · have key : ∀ γ δ, (G.cut C).toSimple.Reachable γ δ → γ ∈ Set.range k.vert →
        δ ∈ Set.range k.vert := by
      rintro γ δ ⟨p⟩
      induction p with
      | nil => exact id
      | cons hadj _ ih =>
        rintro hγ
        refine ih ?_
        obtain ⟨-, x, rfl, rfl⟩ := (G.cut C).toSimple_adj.1 hadj
        by_cases hx : (G.cut C).inv x = x
        · rwa [hx]
        · obtain ⟨h, hh, rfl⟩ := h1 x hx
          exact ⟨G'.origin (G'.inv h), by
            rw [← k.origin_half, ← k.inv_half h hh]⟩
    exact key _ _ hαβ ⟨α, rfl⟩

/-! ### Stability (p. 99) -/

section Stability

variable [Fintype H] [Fintype H'] [DecidableEq S] [DecidableEq S']

/-- The number of half-edges at a vertex does not decrease. -/
theorem valence_le (f : Normalisation G' G) (α : S') : G'.valence α ≤ G.valence (f.vert α) := by
  refine card_le_card_of_injOn f.half (fun h hh => ?_) f.half_injective.injOn
  have h1 : G'.origin h = α := by simpa using hh
  rw [mem_coe, mem_filter, f.origin_half, h1]
  exact ⟨mem_univ _, rfl⟩

theorem Strict.valence_eq {f : Normalisation G' G} (hf : f.Strict) (α : S') :
    G.valence (f.vert α) = G'.valence α := by
  refine (card_bij (fun h _ => f.half h) (fun h hh => ?_) (fun h _ k _ e => f.half_injective e)
    fun x hx => ?_).symm
  · rw [mem_filter] at hh ⊢
    exact ⟨mem_univ _, by rw [f.origin_half, hh.2]⟩
  · obtain ⟨h, rfl⟩ := ((strict_iff f).1 hf).2.2 x
    rw [mem_filter, f.origin_half] at hx
    exact ⟨h, mem_filter.2 ⟨mem_univ _, f.vert_injective hx.2⟩, rfl⟩

/-- P. 99: for a strict normalisation morphism `G' → G`, `G'` is stable if and only if `G` is. -/
@[montpellier "147, 99"]
theorem Strict.stable_iff {f : Normalisation G' G} (hf : f.Strict) : G'.Stable ↔ G.Stable := by
  constructor
  · intro h β
    obtain ⟨α, rfl⟩ := hf.1 β
    rw [hf.valence_eq, f.genus_vert]
    exact h α
  · intro h α
    have h1 := h (f.vert α)
    rwa [hf.valence_eq, f.genus_vert] at h1

/-- P. 99: in general, if `S' → S` is surjective and `G'` is stable, then `G` is stable. -/
@[montpellier "147, 99"]
theorem stable_of_surjective (f : Normalisation G' G) (hf : Function.Surjective f.vert)
    (h : G'.Stable) : G.Stable := by
  intro β
  obtain ⟨α, rfl⟩ := hf β
  have h1 := h α
  have h2 := f.valence_le α
  rw [f.genus_vert]
  lia

end Stability

end Normalisation

/-! ### The case of one vertex (p. 93) -/

/-- P. 93: the graph with the only vertex `α` and no edge, whose marked points are all the
half-edges of `G` at `α`: `I' = I_α ⊔ Ã_α`. -/
@[montpellier "147, 93"]
def point (G : WeightedGraph S H) (α : S) : WeightedGraph Unit {h // G.origin h = α} where
  origin _ := ()
  inv h := h
  inv_inv _ := rfl
  genus _ := G.genus α

/-- P. 93: its normalisation morphism to `G`. -/
@[montpellier "147, 93"]
def pointTo (G : WeightedGraph S H) (α : S) : Normalisation (G.point α) G where
  vert _ := α
  vert_injective _ _ _ := rfl
  half := Subtype.val
  half_injective := Subtype.val_injective
  origin_half h := h.property
  inv_half _ hh := absurd rfl hh
  genus_vert _ := rfl

/-- The one-vertex graphs are connected, and they are stable when `G` is. -/
theorem point_isMD (G : WeightedGraph S H) [Fintype H] [DecidableEq S] (hG : G.Stable) (α : S) :
    (G.point α).IsMD := by
  refine ⟨⟨fun a b => ?_⟩, fun a => ?_⟩
  · exact SimpleGraph.Reachable.refl _
  · have h1 := hG α
    have h2 : (G.point α).valence a = G.valence α := by
      rw [valence, filter_true_of_mem fun h _ => rfl, card_univ, Fintype.card_subtype]
      rfl
    rw [h2]
    exact h1

/-! ### Generisations and normalisations (p. 89) -/

/-- P. 89: the intersection of the two notions of morphism, generisation and normalisation, is that
of isomorphism: a generisation which is injective on the vertices and respects the genera
contracts no edge. -/
@[montpellier "147, 89"]
theorem Generisation.contracted_eq_empty_of_injective [Fintype S'] [Fintype H']
    [DecidableEq H'] {G' : WeightedGraph S' H'} {G : WeightedGraph S H}
    (f : Generisation G' G) (hf : Function.Injective f.vert)
    (hg : ∀ α, G.genus (f.vert α) = G'.genus α) : f.contracted = ∅ := by
  classical
  by_contra hne
  obtain ⟨e, he⟩ := ne_empty_iff_nonempty.1 hne
  obtain ⟨h, hh, rfl⟩ := mem_image.1 (f.contracted_subset he)
  have h1 : G'.IsIn f.contracted h := ⟨G'.mem_arcs.1 hh, he⟩
  have h3 := (G'.keep f.contracted).componentGenus_formula
    ((G'.keep f.contracted).toSimple.connectedComponentMk (G'.origin h))
  have h4 : (univ.filter fun β => (G'.keep f.contracted).toSimple.connectedComponentMk β =
      (G'.keep f.contracted).toSimple.connectedComponentMk (G'.origin h)) = {G'.origin h} := by
    ext β
    rw [mem_filter, mem_singleton, SimpleGraph.ConnectedComponent.eq, ← f.vert_eq_iff]
    exact ⟨fun h => hf h.2, fun h => h ▸ ⟨mem_univ _, rfl⟩⟩
  rw [h4, card_singleton, sum_singleton, ← f.genus_vert, hg] at h3
  have h5 : 0 < ((G'.keep f.contracted).arcs.filter fun k =>
      (G'.keep f.contracted).toSimple.connectedComponentMk ((G'.keep f.contracted).origin k) =
      (G'.keep f.contracted).toSimple.connectedComponentMk (G'.origin h)).card :=
    card_pos.2 ⟨h, mem_filter.2 ⟨mem_arcs _ |>.2 ((G'.keep_inv_ne_iff _).2 h1), rfl⟩⟩
  change _ = 2 * G'.genus (G'.origin h) + _ + 2 at h3
  lia

/-- P. 89: if a generisation `f` and a normalisation morphism `n` from `G'` to `G` are the same map
on the vertices, then `f` is an isomorphism. -/
@[montpellier "147, 89"]
theorem exists_iso_of_generisation_normalisation [Fintype S'] [Fintype H']
    [DecidableEq H'] {G' : WeightedGraph S' H'} {G : WeightedGraph S H}
    (f : Generisation G' G) (n : Normalisation G' G) (h : ∀ α, f.vert α = n.vert α) :
    ∃ φ : Iso G' G, (∀ α, φ.vert α = f.vert α) ∧
      ∀ h : {h // ¬G'.IsIn f.contracted h}, φ.half h = f.half h :=
  f.exists_iso_of_contracted_eq_empty (f.contracted_eq_empty_of_injective
    (fun α β e => n.vert_injective (by rw [← h, ← h, e])) fun α => by rw [h, n.genus_vert])

end WeightedGraph

end Grothendieck.Folder147
