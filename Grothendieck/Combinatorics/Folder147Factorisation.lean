/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147Contraction
import Grothendieck.Attr

/-!
# Folder 147, pages 48–49: the order between generisations, factorisations of « écart » 1

`Folder147Contraction` shows that the generisations of a weighted graph `G` are given, up to
isomorphism, by the sets of contracted edges. This file adds the composition of generisation
morphisms and what pp. 48–49 state with it.

* `Generisation.IsComp f h g`: the morphism `g` is the composite of `f` and `h`; `Generisation.comp`
  is the composite and `IsComp.card_contracted` says that the « écart » is additive.
* `Generisation.existsUnique_isComp_iff`: `g` factors through `f` if and only if the edges
  contracted by `f` are contracted by `g`, and the second factor is unique.
* `Generisation.generalisationsEquiv`, `generalisationsEquivKept`: the ordered set of the
  generisations of `G` is the opposite of that of the sets of contracted edges, or that of the
  sets of the edges which are kept (p. 48).
* `Generisation.Factorisation.exists_list`: a morphism of « écart » `δ` has `δ!` factorisations into
  morphisms of « écart » `1`, up to isomorphism (p. 49).

What is ours: the reading of « à isomorphisme près » for a factorisation, namely isomorphisms of the
intermediate graphs compatible with the morphisms from the source (`Factorisation.Isomorphic`), and
the proofs. Finite graphs only; neither connectedness nor stability is needed (p. 48 makes the
remark for the notion of generisation).

The rest of p. 49, on the closed substacks of `M̂_{g,ν}`, is not formalised.

## References

* A. Grothendieck, folder 147, pp. 36, 48–49, transcriptions `transcripts/147/batch-02.fr.tex` and
  `batch-03.fr.tex` (the facsimile was read for these two pages).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147.WeightedGraph.Generisation

variable {S₀ H₀ S₁ H₁ S₂ H₂ : Type*} [Fintype S₀] [Fintype H₀] [DecidableEq H₀]
  {G₀ : WeightedGraph S₀ H₀} {G₁ : WeightedGraph S₁ H₁} {G₂ : WeightedGraph S₂ H₂}

/-! ### The genus formula of a generisation morphism -/

/-- The two ends of a contracted edge have the same image. -/
theorem vert_inv (f : Generisation G₀ G₁) {k : H₀} (hk : G₀.IsIn f.contracted k) :
    f.vert (G₀.origin (G₀.inv k)) = f.vert (G₀.origin k) := by
  refine (f.vert_eq_iff _ _).2 ?_
  have := (G₀.keep f.contracted).reachable_origin_inv k
  rw [G₀.keep_inv_of_isIn hk] at this
  exact this.symm

open scoped Classical in
/-- The genus of a vertex of the target through the vertices and the contracted half-edges over
it (Euler–Poincaré). -/
theorem genus_formula (f : Generisation G₀ G₁) (x : S₁) :
    2 * G₁.genus x + 2 * (univ.filter fun α => f.vert α = x).card =
      2 * (∑ α with f.vert α = x, G₀.genus α) +
        (univ.filter fun k => G₀.IsIn f.contracted k ∧ f.vert (G₀.origin k) = x).card + 2 := by
  obtain ⟨α, rfl⟩ := f.vert_surjective x
  have h1 := (G₀.keep f.contracted).componentGenus_formula
    ((G₀.keep f.contracted).toSimple.connectedComponentMk α)
  simp only [SimpleGraph.ConnectedComponent.eq, ← f.vert_eq_iff] at h1
  have h2 : ((G₀.keep f.contracted).arcs.filter fun k =>
      f.vert ((G₀.keep f.contracted).origin k) = f.vert α) =
      univ.filter fun k => G₀.IsIn f.contracted k ∧ f.vert (G₀.origin k) = f.vert α := by
    ext k
    rw [mem_filter, mem_arcs, keep_inv_ne_iff, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [h2, ← f.genus_vert] at h1
  exact h1

open scoped Classical in
/-- Conversely the formula gives the genus condition of a generisation morphism. -/
theorem genus_vert_of_formula {C : Finset (Sym2 H₀)} {vert : S₀ → S₁}
    (hvert : ∀ α β, vert α = vert β ↔ (G₀.keep C).toSimple.Reachable α β) {α : S₀} {n : ℕ}
    (h : 2 * n + 2 * (univ.filter fun β => vert β = vert α).card =
      2 * (∑ β with vert β = vert α, G₀.genus β) +
        (univ.filter fun k => G₀.IsIn C k ∧ vert (G₀.origin k) = vert α).card + 2) :
    n = (G₀.keep C).componentGenus ((G₀.keep C).toSimple.connectedComponentMk α) := by
  have h1 := (G₀.keep C).componentGenus_formula ((G₀.keep C).toSimple.connectedComponentMk α)
  simp only [SimpleGraph.ConnectedComponent.eq, ← hvert] at h1
  have h2 : ((G₀.keep C).arcs.filter fun k => vert ((G₀.keep C).origin k) = vert α) =
      univ.filter fun k => G₀.IsIn C k ∧ vert (G₀.origin k) = vert α := by
    ext k
    rw [mem_filter, mem_arcs, keep_inv_ne_iff, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  rw [h2] at h1
  change _ = 2 * (∑ β with vert β = vert α, G₀.genus β) + _ + _ at h1
  lia

theorem sum_fibres {A T : Type*} [Fintype A] [DecidableEq T] (p : A → Prop) [DecidablePred p]
    (φ : A → T) (X : Finset T) (w : A → ℕ) :
    ∑ x ∈ X, ∑ a with p a ∧ φ a = x, w a = ∑ a with p a ∧ φ a ∈ X, w a := by
  rw [sum_comm' (t' := univ.filter fun a => p a ∧ φ a ∈ X) (s' := fun a => {φ a})]
  · exact sum_congr rfl fun a _ => sum_singleton _ _
  · intro x a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2, rfl⟩
      exact ⟨rfl, h2, h1⟩
    · rintro ⟨rfl, h2, h1⟩
      exact ⟨h1, h2, rfl⟩

open scoped Classical in
/-- The sum of the genus formulas over the vertices `x` with `y x = c`. -/
theorem sum_over [Fintype S₁] {T : Type*} (f : Generisation G₀ G₁) (y : S₁ → T) (c : T) :
    2 * (∑ x with y x = c, G₁.genus x) + 2 * (univ.filter fun α => y (f.vert α) = c).card =
      2 * (∑ α with y (f.vert α) = c, G₀.genus α) + (univ.filter fun k =>
        G₀.IsIn f.contracted k ∧ y (f.vert (G₀.origin k)) = c).card +
        2 * (univ.filter fun x => y x = c).card := by
  let X := univ.filter fun x => y x = c
  have h2 : ∑ x ∈ X, (2 * G₁.genus x + 2 * (univ.filter fun α => f.vert α = x).card) =
      ∑ x ∈ X, (2 * (∑ α with f.vert α = x, G₀.genus α) +
        (univ.filter fun k => G₀.IsIn f.contracted k ∧ f.vert (G₀.origin k) = x).card + 2) :=
    sum_congr rfl fun x _ => f.genus_formula x
  have h3 := sum_fibres (fun _ : S₀ => True) f.vert X G₀.genus
  have h4 := sum_fibres (fun _ : S₀ => True) f.vert X fun _ => 1
  have h5 := sum_fibres (G₀.IsIn f.contracted) (fun k => f.vert (G₀.origin k)) X fun _ => 1
  have hX : ∀ x, x ∈ X ↔ y x = c := fun x => by simp [X]
  simp only [true_and, hX, ← card_eq_sum_ones] at h3 h4 h5
  simp only [sum_add_distrib, ← mul_sum, h3, h4, h5, sum_const, smul_eq_mul] at h2
  change 2 * (∑ x ∈ X, G₁.genus x) + _ = _ + 2 * X.card
  lia

open scoped Classical in
/-- A count of half-edges of the source: those contracted by `f` and the others. -/
theorem card_split [Fintype H₁] {T : Type*} (f : Generisation G₀ G₁) (y : S₁ → T) (c : T)
    {P : H₀ → Prop} {Q : H₁ → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ k, P k ↔ G₀.IsIn f.contracted k ∨
      ∃ hk : ¬G₀.IsIn f.contracted k, Q (f.half ⟨k, hk⟩)) :
    (univ.filter fun k => P k ∧ y (f.vert (G₀.origin k)) = c).card =
      (univ.filter fun k => G₀.IsIn f.contracted k ∧ y (f.vert (G₀.origin k)) = c).card +
      (univ.filter fun k => Q k ∧ y (G₁.origin k) = c).card := by
  let ψ : H₁ ↪ H₀ := f.half.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hψ : ∀ k hk, ψ (f.half ⟨k, hk⟩) = k := fun k hk =>
    congrArg Subtype.val (f.half.symm_apply_apply ⟨k, hk⟩)
  rw [← card_map ψ, ← card_union_of_disjoint]
  · congr 1
    ext k
    simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, hPQ]
    constructor
    · rintro ⟨h7 | ⟨h7, h8⟩, h9⟩
      · exact .inl ⟨h7, h9⟩
      · refine .inr ⟨_, ⟨h8, ?_⟩, hψ k h7⟩
        rw [f.origin_half]
        exact h9
    · rintro (⟨h7, h8⟩ | ⟨l, ⟨h7, h8⟩, rfl⟩)
      · exact ⟨.inl h7, h8⟩
      · obtain ⟨⟨l, hl⟩, rfl⟩ := f.half.surjective l
        rw [hψ]
        rw [f.origin_half] at h8
        exact ⟨.inr ⟨hl, h7⟩, h8⟩
  · rw [disjoint_left]
    intro k h7 h8
    obtain ⟨l, -, rfl⟩ := mem_map.1 h8
    exact (f.half.symm l).property (mem_filter.1 h7).2.1

/-! ### Triangles -/

variable [Fintype S₁] [Fintype H₁] [DecidableEq H₁]

/-- The morphism `g` is the composite of `f` and `h`: on the vertices, and on the half-edges which
`g` does not contract, which are those contracted neither by `f` nor by `h`. -/
structure IsComp (f : Generisation G₀ G₁) (h : Generisation G₁ G₂) (g : Generisation G₀ G₂) :
    Prop where
  vert : ∀ α, h.vert (f.vert α) = g.vert α
  isIn_iff : ∀ k, G₀.IsIn g.contracted k ↔ G₀.IsIn f.contracted k ∨
    ∃ hk : ¬G₀.IsIn f.contracted k, G₁.IsIn h.contracted (f.half ⟨k, hk⟩)
  half : ∀ (k : H₀) (h₁ : ¬G₀.IsIn f.contracted k)
    (h₂ : ¬G₁.IsIn h.contracted (f.half ⟨k, h₁⟩)) (h₃ : ¬G₀.IsIn g.contracted k),
    h.half ⟨f.half ⟨k, h₁⟩, h₂⟩ = g.half ⟨k, h₃⟩

/-- P. 48: the contracted edges of a composite contain those of the first factor. -/
theorem IsComp.subset {f : Generisation G₀ G₁} {h : Generisation G₁ G₂} {g : Generisation G₀ G₂}
    (H : IsComp f h g) : f.contracted ⊆ g.contracted :=
  subset_of_isIn_imp f.contracted_subset fun k hk => (H.isIn_iff k).2 (.inl hk)

/-- The « écart » is additive. -/
theorem IsComp.card_contracted [Finite H₂] {f : Generisation G₀ G₁}
    {h : Generisation G₁ G₂} {g : Generisation G₀ G₂} (_ : IsComp f h g) :
    g.contracted.card = f.contracted.card + h.contracted.card := by
  classical
  have := Fintype.ofFinite H₂
  have h1 := f.card_edges_add
  have h2 := h.card_edges_add
  have h3 := g.card_edges_add
  lia

section Comp

variable (f : Generisation G₀ G₁) (h : Generisation G₁ G₂)

open scoped Classical in
/-- The edges contracted by the composite of `f` and `h`. -/
noncomputable def compContracted : Finset (Sym2 H₀) :=
  G₀.edges.filter fun e => ∃ k, e = s(k, G₀.inv k) ∧ (G₀.IsIn f.contracted k ∨
    ∃ hk : ¬G₀.IsIn f.contracted k, G₁.IsIn h.contracted (f.half ⟨k, hk⟩))

theorem isIn_compContracted (k : H₀) : G₀.IsIn (compContracted f h) k ↔
    G₀.IsIn f.contracted k ∨
      ∃ hk : ¬G₀.IsIn f.contracted k, G₁.IsIn h.contracted (f.half ⟨k, hk⟩) := by
  constructor
  · rintro ⟨-, h1⟩
    obtain ⟨-, l, hl, h2⟩ := mem_filter.1 h1
    rcases G₀.mk_eq_mk_iff.1 hl with rfl | rfl
    · exact h2
    · rcases h2 with h2 | ⟨h2, h3⟩
      · exact .inl ((G₀.isIn_inv _).2 h2)
      · refine .inr ⟨fun h4 => h2 ((G₀.isIn_inv _).1 h4), ?_⟩
        rw [← G₁.isIn_inv, f.inv_half] at h3
        exact h3
  · intro h1
    have h2 : G₀.inv k ≠ k := by
      rcases h1 with h1 | ⟨h1, h2⟩
      · exact h1.1
      · intro h3
        refine h2.1 ((f.inv_half _).trans (congrArg f.half (Subtype.ext h3)))
    exact ⟨h2, mem_filter.2 ⟨G₀.mk_mem_edges h2, k, rfl, h1⟩⟩

theorem comp_vert_eq_iff (α β : S₀) : h.vert (f.vert α) = h.vert (f.vert β) ↔
    (G₀.keep (compContracted f h)).toSimple.Reachable α β := by
  let K := G₀.keep (compContracted f h)
  have hK : ∀ k, G₀.IsIn (compContracted f h) k → K.toSimple.connectedComponentMk
      (G₀.origin (G₀.inv k)) = K.toSimple.connectedComponentMk (G₀.origin k) := fun k hk => by
    have := K.mk_origin_inv k
    rwa [G₀.keep_inv_of_isIn hk] at this
  have hf : ∀ α β, f.vert α = f.vert β →
      K.toSimple.connectedComponentMk α = K.toSimple.connectedComponentMk β := by
    intro α β hαβ
    refine (G₀.keep f.contracted).eq_of_reachable (f := K.toSimple.connectedComponentMk)
      (fun k => ?_) ((f.vert_eq_iff _ _).1 hαβ)
    by_cases hk : G₀.IsIn f.contracted k
    · rw [G₀.keep_inv_of_isIn hk]
      exact (hK k ((isIn_compContracted f h k).2 (.inl hk))).symm
    · rw [G₀.keep_inv_of_not_isIn hk]
  constructor
  · intro hαβ
    let F : S₁ → K.Pi0 := fun x =>
      K.toSimple.connectedComponentMk (Function.surjInv f.vert_surjective x)
    have hF : ∀ α, F (f.vert α) = K.toSimple.connectedComponentMk α := fun α =>
      hf _ _ (Function.surjInv_eq f.vert_surjective _)
    refine SimpleGraph.ConnectedComponent.exact ((hF α).symm.trans (Eq.trans ?_ (hF β)))
    refine (G₁.keep h.contracted).eq_of_reachable (f := F) (fun k => ?_) ((h.vert_eq_iff _ _).1 hαβ)
    by_cases hk : G₁.IsIn h.contracted k
    · rw [G₁.keep_inv_of_isIn hk]
      obtain ⟨l, rfl⟩ := f.half.surjective k
      change F (G₁.origin _) = F (G₁.origin _)
      rw [f.inv_half, f.origin_half, f.origin_half, hF, hF]
      exact (hK l ((isIn_compContracted f h l).2 (.inr ⟨l.property, hk⟩))).symm
    · rw [G₁.keep_inv_of_not_isIn hk]
  · intro hαβ
    refine K.eq_of_reachable (f := h.vert ∘ f.vert) (fun k => ?_) hαβ
    by_cases hk : G₀.IsIn (compContracted f h) k
    · rw [G₀.keep_inv_of_isIn hk]
      change h.vert (f.vert (G₀.origin k)) = h.vert (f.vert (G₀.origin (G₀.inv k)))
      rcases (isIn_compContracted f h k).1 hk with h1 | ⟨h1, h2⟩
      · rw [f.vert_inv h1]
      · have h3 := h.vert_inv h2
        rw [f.inv_half, f.origin_half, f.origin_half] at h3
        exact h3.symm
    · rw [G₀.keep_inv_of_not_isIn hk]

/-- The half-edges which are contracted neither by `f` nor by `h`. -/
noncomputable def compHalf : {k // ¬G₀.IsIn (compContracted f h) k} ≃
    {k // ¬G₁.IsIn h.contracted k} :=
  Equiv.ofBijective
    (fun k => ⟨f.half ⟨k, fun h1 => k.property ((isIn_compContracted f h k).2 (.inl h1))⟩,
      fun h1 => k.property ((isIn_compContracted f h k).2 (.inr ⟨_, h1⟩))⟩)
    ⟨fun k l hkl => by
      have h1 := f.half.injective (congrArg Subtype.val hkl)
      exact Subtype.ext (congrArg (fun x : {k // ¬G₀.IsIn f.contracted k} => x.val) h1), fun k => by
      obtain ⟨l, hl⟩ := f.half.surjective k
      refine ⟨⟨l, fun h1 => ?_⟩, Subtype.ext hl⟩
      rcases (isIn_compContracted f h l).1 h1 with h1 | ⟨h1, h2⟩
      · exact l.property h1
      · exact k.property (hl ▸ h2)⟩

/-- The composite of two generisation morphisms. P. 36 says that the notion is « stable par
composition » for graphs without genera; the genus condition is checked here. -/
noncomputable def comp : Generisation G₀ G₂ where
  contracted := compContracted f h
  contracted_subset := by
    classical
    exact filter_subset _ _
  vert := h.vert ∘ f.vert
  vert_surjective := h.vert_surjective.comp f.vert_surjective
  vert_eq_iff := comp_vert_eq_iff f h
  half := (compHalf f h).trans h.half
  origin_half k := by
    rw [Equiv.trans_apply, h.origin_half]
    exact congrArg h.vert (f.origin_half _)
  inv_half k := by
    rw [Equiv.trans_apply, h.inv_half]
    exact congrArg h.half (Subtype.ext (f.inv_half _))
  genus_vert α := by
    classical
    refine genus_vert_of_formula (comp_vert_eq_iff f h) ?_
    have h1 := h.genus_formula (h.vert (f.vert α))
    have h2 := f.sum_over h.vert (h.vert (f.vert α))
    have h3 := f.card_split h.vert (h.vert (f.vert α)) (isIn_compContracted f h)
    simp only [Function.comp_apply]
    lia

theorem isComp_comp : IsComp f h (comp f h) where
  vert _ := rfl
  isIn_iff := isIn_compContracted f h
  half _ _ _ _ := rfl

end Comp

/-! ### Factorisation through a smaller contraction -/

section Factor

variable (f : Generisation G₀ G₁) (g : Generisation G₀ G₂)

open scoped Classical in
/-- The edges of `G₁` whose half-edges are contracted by `g`. -/
noncomputable def factorContracted : Finset (Sym2 H₁) :=
  G₁.edges.filter fun e => ∃ l, e = s(l, G₁.inv l) ∧ G₀.IsIn g.contracted (f.half.symm l)

omit [Fintype S₁] [Fintype H₁] [DecidableEq H₁] in
theorem symm_inv (l : H₁) :
    (f.half.symm (G₁.inv l) : H₀) = G₀.inv (f.half.symm l) := by
  obtain ⟨k, rfl⟩ := f.half.surjective l
  rw [f.inv_half, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

omit [Fintype S₁] in
theorem isIn_factorContracted (l : H₁) : G₁.IsIn (factorContracted f g) l ↔
    G₀.IsIn g.contracted (f.half.symm l) := by
  constructor
  · rintro ⟨-, h1⟩
    obtain ⟨-, m, hm, h2⟩ := mem_filter.1 h1
    rcases G₁.mk_eq_mk_iff.1 hm with rfl | rfl
    · exact h2
    · rw [f.symm_inv, isIn_inv]
      exact h2
  · intro h1
    have h2 : G₁.inv l ≠ l := fun h2 => h1.1 (by rw [← f.symm_inv, h2])
    exact ⟨h2, mem_filter.2 ⟨G₁.mk_mem_edges h2, l, rfl, h1⟩⟩

variable {f g} (hfg : f.contracted ⊆ g.contracted)

include hfg

omit [Fintype S₁] [Fintype H₁] [DecidableEq H₁] in
theorem vert_eq_of_subset {α β : S₀} (h : f.vert α = f.vert β) : g.vert α = g.vert β := by
  refine (G₀.keep f.contracted).eq_of_reachable (f := g.vert) (fun k => ?_)
    ((f.vert_eq_iff _ _).1 h)
  by_cases hk : G₀.IsIn f.contracted k
  · rw [G₀.keep_inv_of_isIn hk]
    exact (g.vert_inv ⟨hk.1, hfg hk.2⟩).symm
  · rw [G₀.keep_inv_of_not_isIn hk]

omit [Fintype S₁] [Fintype H₁] [DecidableEq H₁] in
theorem vert_surjInv (α : S₀) :
    g.vert (Function.surjInv f.vert_surjective (f.vert α)) = g.vert α :=
  vert_eq_of_subset hfg (Function.surjInv_eq f.vert_surjective _)

omit [Fintype S₁] in
theorem isIn_iff_factor (k : H₀) : G₀.IsIn g.contracted k ↔ G₀.IsIn f.contracted k ∨
    ∃ hk : ¬G₀.IsIn f.contracted k, G₁.IsIn (factorContracted f g) (f.half ⟨k, hk⟩) := by
  simp only [isIn_factorContracted, Equiv.symm_apply_apply]
  refine ⟨fun h => ?_, ?_⟩
  · by_cases h1 : G₀.IsIn f.contracted k
    · exact .inl h1
    · exact .inr ⟨h1, h⟩
  · rintro (h | ⟨-, h⟩)
    · exact ⟨h.1, hfg h.2⟩
    · exact h

omit [Fintype S₁] in
theorem factor_vert_eq_iff (x y : S₁) : g.vert (Function.surjInv f.vert_surjective x) =
    g.vert (Function.surjInv f.vert_surjective y) ↔
      (G₁.keep (factorContracted f g)).toSimple.Reachable x y := by
  let K := G₁.keep (factorContracted f g)
  constructor
  · intro h
    have h1 := (G₀.keep g.contracted).eq_of_reachable
      (f := fun α => K.toSimple.connectedComponentMk (f.vert α)) (fun k => ?_)
      ((g.vert_eq_iff _ _).1 h)
    · simp only [Function.surjInv_eq] at h1
      exact SimpleGraph.ConnectedComponent.exact h1
    · by_cases hk : G₀.IsIn g.contracted k
      · rw [G₀.keep_inv_of_isIn hk]
        change K.toSimple.connectedComponentMk (f.vert (G₀.origin k)) =
          K.toSimple.connectedComponentMk (f.vert (G₀.origin (G₀.inv k)))
        rcases (isIn_iff_factor hfg k).1 hk with h2 | ⟨h2, h3⟩
        · rw [f.vert_inv h2]
        · have h4 := K.mk_origin_inv (f.half ⟨k, h2⟩)
          rw [G₁.keep_inv_of_isIn h3] at h4
          change K.toSimple.connectedComponentMk (G₁.origin _) =
            K.toSimple.connectedComponentMk (G₁.origin _) at h4
          rw [f.inv_half, f.origin_half, f.origin_half] at h4
          exact h4.symm
      · rw [G₀.keep_inv_of_not_isIn hk]
  · refine K.eq_of_reachable (f := fun x => g.vert (Function.surjInv f.vert_surjective x))
      fun l => ?_
    by_cases hl : G₁.IsIn (factorContracted f g) l
    · rw [G₁.keep_inv_of_isIn hl]
      obtain ⟨k, rfl⟩ := f.half.surjective l
      change g.vert (Function.surjInv _ (G₁.origin _)) = g.vert (Function.surjInv _ (G₁.origin _))
      rw [f.inv_half, f.origin_half, f.origin_half, vert_surjInv hfg, vert_surjInv hfg]
      exact (g.vert_inv ((isIn_iff_factor hfg k).2 (.inr ⟨k.property, hl⟩))).symm
    · rw [G₁.keep_inv_of_not_isIn hl]

/-- The half-edges of `G₁` which are not contracted by the factor. -/
noncomputable def factorHalf : {l // ¬G₁.IsIn (factorContracted f g) l} ≃
    {k // ¬G₀.IsIn g.contracted k} where
  toFun l := ⟨f.half.symm l, fun h => l.property ((isIn_factorContracted f g l).2 h)⟩
  invFun k := ⟨f.half ⟨k, fun h => k.property ⟨h.1, hfg h.2⟩⟩, fun h => k.property (by
    rwa [isIn_factorContracted, Equiv.symm_apply_apply] at h)⟩
  left_inv l := Subtype.ext (f.half.apply_symm_apply l)
  right_inv k := Subtype.ext (by simp)

/-- If `f` contracts only edges which `g` contracts, the factor `G₁ → G₂` of `g` through `f`. -/
noncomputable def factor : Generisation G₁ G₂ where
  contracted := factorContracted f g
  contracted_subset := by
    classical
    exact filter_subset _ _
  vert x := g.vert (Function.surjInv f.vert_surjective x)
  vert_surjective c := by
    obtain ⟨α, rfl⟩ := g.vert_surjective c
    exact ⟨f.vert α, vert_surjInv hfg α⟩
  vert_eq_iff := factor_vert_eq_iff hfg
  half := (factorHalf hfg).trans g.half
  origin_half l := by
    obtain ⟨l, hl⟩ := l
    obtain ⟨k, rfl⟩ := f.half.surjective l
    rw [Equiv.trans_apply, g.origin_half]
    change _ = g.vert (Function.surjInv _ (G₁.origin (f.half k)))
    rw [f.origin_half, vert_surjInv hfg]
    exact congrArg (fun k => g.vert (G₀.origin k)) (congrArg Subtype.val
      (f.half.symm_apply_apply k))
  inv_half l := by
    rw [Equiv.trans_apply, g.inv_half]
    exact congrArg g.half (Subtype.ext (f.symm_inv l).symm)
  genus_vert x := by
    classical
    refine genus_vert_of_formula (factor_vert_eq_iff hfg) ?_
    let y : S₁ → S₂ := fun x => g.vert (Function.surjInv f.vert_surjective x)
    have h1 := g.genus_formula (y x)
    have h2 := f.sum_over y (y x)
    have h3 := f.card_split y (y x) (isIn_iff_factor hfg)
    simp only [y, vert_surjInv hfg] at h1 h2 h3
    lia

theorem isComp_factor : IsComp f (factor hfg) g where
  vert := vert_surjInv hfg
  isIn_iff := isIn_iff_factor hfg
  half k _ _ h₃ := congrArg g.half ((factorHalf hfg).apply_symm_apply ⟨k, h₃⟩)

omit hfg in
/-- The second factor is determined by the first and the composite: in the category of the maquettes
and the generisations every morphism is an epimorphism (p. 86). -/
@[montpellier "147, 86"]
theorem IsComp.unique {h h' : Generisation G₁ G₂} (H : IsComp f h g) (H' : IsComp f h' g) :
    h = h' := by
  have h1 : ∀ {h : Generisation G₁ G₂}, IsComp f h g → ∀ l, G₁.IsIn h.contracted l ↔
      G₀.IsIn g.contracted (f.half.symm l) := by
    intro h H l
    obtain ⟨k, rfl⟩ := f.half.surjective l
    rw [Equiv.symm_apply_apply, H.isIn_iff]
    exact ⟨fun h => .inr ⟨k.property, h⟩, fun h => (h.resolve_left k.property).choose_spec⟩
  have h2 : h.contracted = h'.contracted := Subset.antisymm
    (subset_of_isIn_imp h.contracted_subset fun l hl => (h1 H' l).2 ((h1 H l).1 hl))
    (subset_of_isIn_imp h'.contracted_subset fun l hl => (h1 H l).2 ((h1 H' l).1 hl))
  have h3 : h.vert = h'.vert := by
    ext x
    obtain ⟨α, rfl⟩ := f.vert_surjective x
    rw [H.vert, H'.vert]
  have h4 : ∀ l hl hl', h.half ⟨l, hl⟩ = h'.half ⟨l, hl'⟩ := by
    intro l hl hl'
    obtain ⟨k, rfl⟩ := f.half.surjective l
    have h5 : ¬G₀.IsIn g.contracted k := fun h5 => hl ((h1 H _).2 (by
      rwa [Equiv.symm_apply_apply]))
    exact (H.half k k.property hl h5).trans (H'.half k k.property hl' h5).symm
  rcases h with ⟨C, _, v, _, _, e, _, _, _⟩
  rcases h' with ⟨C', _, v', _, _, e', _, _, _⟩
  obtain rfl : C = C' := h2
  obtain rfl : v = v' := h3
  obtain rfl : e = e' := Equiv.ext fun l => h4 l l.property l.property
  rfl

omit hfg in
/-- P. 48: `G₂` is a quotient of `G₁`, compatibly with the morphisms from `G₀`, if and only if the
edges contracted in `G₁` are contracted in `G₂`. That the factor is then unique is ours. -/
@[montpellier "147, 48"]
theorem existsUnique_isComp_iff : (∃! h, IsComp f h g) ↔ f.contracted ⊆ g.contracted :=
  ⟨fun ⟨_, h, _⟩ => h.subset, fun h => ⟨factor h, isComp_factor h, fun _ H =>
    H.unique (isComp_factor h)⟩⟩

omit hfg in
theorem exists_isComp_iff : (∃ h, IsComp f h g) ↔ f.contracted ⊆ g.contracted :=
  ⟨fun ⟨_, h⟩ => h.subset, fun h => ⟨factor h, isComp_factor h⟩⟩

end Factor

/-! ### The ordered set of the generisations of a graph -/

section Order

universe u v

variable {S : Type u} {H : Type v} [Fintype S] [Fintype H] [DecidableEq H]

/-- A generisation of `G` (p. 48): a graph with a generisation morphism from `G`. -/
structure GeneralisationOf (G : WeightedGraph S H) where
  /-- The vertices. -/
  S : Type u
  /-- The half-edges. -/
  H : Type v
  [fintypeS : Fintype S]
  [fintypeH : Fintype H]
  [decEqH : DecidableEq H]
  /-- The graph. -/
  graph : WeightedGraph S H
  /-- The generisation morphism. -/
  map : Generisation G graph

attribute [instance] GeneralisationOf.fintypeS GeneralisationOf.fintypeH GeneralisationOf.decEqH

variable (G : WeightedGraph S H)

/-- Isomorphism of generisations of `G`, compatible with the morphisms from `G`. -/
instance quotientSetoid : Setoid (GeneralisationOf G) where
  r p q := p.map.Equivalent q.map
  iseqv :=
    { refl := fun _ => (equivalent_iff _ _).2 rfl
      symm := fun h => (equivalent_iff _ _).2 ((equivalent_iff _ _).1 h).symm
      trans := fun h h' => (equivalent_iff _ _).2
        (((equivalent_iff _ _).1 h).trans ((equivalent_iff _ _).1 h')) }

/-- The set of the generisations of `G`, up to isomorphism (p. 48, « maquettes générisations » or
« maquettes quotients »). -/
def Generalisations : Type _ := Quotient (quotientSetoid G)

/-- The order of p. 48: `p ≤ q` when `p` is a quotient of `q`, compatibly with the morphisms
from `G`. -/
instance : LE (Generalisations G) where
  le := Quotient.lift₂ (fun p q => ∃ h, IsComp q.map h p.map) fun _ _ _ _ hp hq => by
    have h1 := (equivalent_iff _ _).1 hp
    have h2 := (equivalent_iff _ _).1 hq
    rw [exists_isComp_iff, exists_isComp_iff, h1, h2]

/-- P. 48: the ordered set of the generisations of `G` is isomorphic to the opposite of the
ordered set of the sets of edges of `G`, by the set of the contracted edges. -/
@[montpellier "147, 48"]
noncomputable def generalisationsEquiv :
    Generalisations G ≃o {C : Finset (Sym2 H) // C ⊆ G.edges}ᵒᵈ where
  toFun := Quotient.lift (fun p => OrderDual.toDual ⟨p.map.contracted, p.map.contracted_subset⟩)
    fun _ _ h => congrArg OrderDual.toDual (Subtype.ext ((equivalent_iff _ _).1 h))
  invFun C := Quotient.mk _ (by
    classical
    exact ⟨_, _, G.contract C.ofDual.val, ofContract G C.ofDual.val C.ofDual.property⟩)
  left_inv := by
    rintro ⟨p⟩
    exact Quotient.sound ((equivalent_iff _ _).2 rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨p⟩ ⟨q⟩
    exact (exists_isComp_iff (f := q.map) (g := p.map)).symm

/-- The order isomorphism for the sets of the edges which are kept (p. 48). This is condition (123)
of p. 87: the ordered set of the quotients of `G` is that of the subsets of a finite set. -/
@[montpellier "147, 48, 87"]
noncomputable def generalisationsEquivKept :
    Generalisations G ≃o {B : Finset (Sym2 H) // B ⊆ G.edges} :=
  (generalisationsEquiv G).trans
    { toFun := fun C => ⟨G.edges \ C.ofDual.val, sdiff_subset⟩
      invFun := fun B => OrderDual.toDual ⟨G.edges \ B.val, sdiff_subset⟩
      left_inv := fun C => congrArg OrderDual.toDual
        (Subtype.ext (Finset.sdiff_sdiff_eq_self C.ofDual.property))
      right_inv := fun B => Subtype.ext (Finset.sdiff_sdiff_eq_self B.property)
      map_rel_iff' := by
        intro C D
        change G.edges \ C.ofDual.val ⊆ G.edges \ D.ofDual.val ↔ D.ofDual.val ⊆ C.ofDual.val
        refine ⟨fun h => ?_, fun h => sdiff_subset_sdiff subset_rfl h⟩
        have := sdiff_subset_sdiff (subset_refl G.edges) h
        rwa [Finset.sdiff_sdiff_eq_self C.ofDual.property,
          Finset.sdiff_sdiff_eq_self D.ofDual.property] at this }

/-! ### Factorisations into morphisms of « écart » 1 -/

variable {G}

/-- A factorisation of a generisation morphism `f` with source `G` into `n` generisation morphisms
of « écart » `1`: graphs `K₀, …, Kₙ` with morphisms from `G`, the first one contracting nothing, the
last one being `f` up to isomorphism, and compatible morphisms `Kᵢ → Kᵢ₊₁` of « écart » `1`. -/
structure Factorisation {S' H' : Type*} {G' : WeightedGraph S' H'} (f : Generisation G G')
    (n : ℕ) where
  /-- The intermediate graphs, with their morphisms from `G`. -/
  obj : Fin (n + 1) → GeneralisationOf G
  /-- The morphisms of « écart » `1`. -/
  step : ∀ i : Fin n, Generisation (obj i.castSucc).graph (obj i.succ).graph
  isComp : ∀ i, IsComp (obj i.castSucc).map (step i) (obj i.succ).map
  card_step : ∀ i, (step i).contracted.card = 1
  obj_zero : (obj 0).map.contracted = ∅
  obj_last : (obj (Fin.last n)).map.Equivalent f

namespace Factorisation

variable {S' H' : Type*} {G' : WeightedGraph S' H'} {f : Generisation G G'} {n : ℕ}

/-- Two factorisations are isomorphic when their intermediate graphs are, compatibly with the
morphisms from `G`. That these isomorphisms then commute with the morphisms of « écart » `1` comes
from the uniqueness of the factors (`IsComp.unique`); it is not stated here. -/
def Isomorphic (F F' : Factorisation f n) : Prop :=
  ∀ i, (F.obj i).map.Equivalent (F'.obj i).map

/-- After `i` steps, `i` edges are contracted. -/
theorem card_obj (F : Factorisation f n) (i : ℕ) (hi : i < n + 1) :
    (F.obj ⟨i, hi⟩).map.contracted.card = i := by
  induction i with
  | zero => exact card_eq_zero.2 F.obj_zero
  | succ i ih =>
    have h1 := (F.isComp ⟨i, by lia⟩).card_contracted
    rw [F.card_step] at h1
    exact h1.trans (congrArg (· + 1) (ih (by lia)))

/-- The length of a factorisation is the « écart » of the morphism. -/
theorem length_eq (F : Factorisation f n) : n = f.contracted.card := by
  rw [← (equivalent_iff _ _).1 F.obj_last]
  exact (F.card_obj n (by lia)).symm

theorem mono (F : Factorisation f n) {i j : ℕ} (hij : i ≤ j) (hj : j < n + 1) :
    (F.obj ⟨i, by lia⟩).map.contracted ⊆ (F.obj ⟨j, hj⟩).map.contracted := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih => exact (ih (by lia)).trans (F.isComp ⟨j, by lia⟩).subset

/-- The edges contracted in the first `i` steps, for an enumeration `e` of the contracted edges. -/
def first (e : Fin n ≃ f.contracted) (i : ℕ) : Finset (Sym2 H) :=
  (univ.filter fun j : Fin n => j.val < i).image fun j => (e j).val

theorem mem_first {e : Fin n ≃ f.contracted} {i : ℕ} {j : Fin n} :
    (e j).val ∈ first e i ↔ j.val < i := by
  rw [first, mem_image]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [← e.injective (Subtype.ext h)]
    exact (mem_filter.1 hk).2
  · exact fun h => ⟨j, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

theorem first_subset (e : Fin n ≃ f.contracted) (i : ℕ) : first e i ⊆ f.contracted := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hx
  exact (e j).property

theorem card_first (e : Fin n ≃ f.contracted) {i : ℕ} (hi : i ≤ n) : (first e i).card = i := by
  rw [first, card_image_of_injective _ fun j k h => e.injective (Subtype.ext h)]
  have : (univ.filter fun j : Fin n => j.val < i) = (univ : Finset (Fin i)).map
      (Fin.castLEEmb hi) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun h => ⟨⟨j, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.isLt⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- The factorisation given by an enumeration of the contracted edges. -/
noncomputable def ofEnum (e : Fin n ≃ f.contracted) : Factorisation f n := by
  classical
  let C : Fin (n + 1) → Finset (Sym2 H) := fun i => first e i
  have hC : ∀ i, C i ⊆ G.edges := fun i => (first_subset e i).trans f.contracted_subset
  have hsub : ∀ i : Fin n, C i.castSucc ⊆ C i.succ := fun i =>
    image_subset_image fun j hj => mem_filter.2 ⟨mem_univ _,
      (mem_filter.1 hj).2.trans (Nat.lt_succ_self _)⟩
  exact
  { obj := fun i => ⟨_, _, G.contract (C i), ofContract G (C i) (hC i)⟩
    step := fun i => factor (f := ofContract G (C i.castSucc) (hC _))
      (g := ofContract G (C i.succ) (hC _)) (hsub i)
    isComp := fun i => isComp_factor (f := ofContract G (C i.castSucc) (hC _))
      (g := ofContract G (C i.succ) (hC _)) (hsub i)
    card_step := fun i => by
      have h1 := (isComp_factor (f := ofContract G (C i.castSucc) (hC _))
        (g := ofContract G (C i.succ) (hC _)) (hsub i)).card_contracted
      have h2 : (C i.succ).card = i.val + 1 := card_first e i.isLt
      have h3 : (C i.castSucc).card = i.val := card_first e i.isLt.le
      change (C i.succ).card = (C i.castSucc).card + _ at h1
      lia
    obj_zero := by
      change first e 0 = ∅
      exact card_eq_zero.1 (card_first e (Nat.zero_le _))
    obj_last := by
      refine (equivalent_iff _ _).2 ?_
      change first e n = f.contracted
      refine eq_of_subset_of_card_le (first_subset e n) ?_
      rw [card_first e le_rfl, ← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin] }

theorem isomorphic_ofEnum_iff (F : Factorisation f n) (e : Fin n ≃ f.contracted) :
    F.Isomorphic (ofEnum e) ↔ ∀ i : Fin (n + 1), (F.obj i).map.contracted = first e i :=
  forall_congr' fun _ => equivalent_iff _ _

/-- Every factorisation comes from exactly one enumeration of the contracted edges. -/
theorem existsUnique_enum (F : Factorisation f n) :
    ∃! e : Fin n ≃ f.contracted, F.Isomorphic (ofEnum e) := by
  let D : ∀ i, i < n + 1 → Finset (Sym2 H) := fun i hi => (F.obj ⟨i, hi⟩).map.contracted
  have hlast : D n (by lia) = f.contracted := (equivalent_iff _ _).1 F.obj_last
  have hx : ∀ i : Fin n, ∃ x, x ∉ D i (by lia) ∧ insert x (D i (by lia)) = D (i + 1) (by lia) := by
    intro i
    have h1 : D i (by lia) ⊆ D (i + 1) (by lia) := F.mono (Nat.le_succ _) (by lia)
    have h2 : D i (by lia) ∈ (powersetCard i.val (D (i + 1) (by lia))) :=
      mem_powersetCard.2 ⟨h1, F.card_obj i (by lia)⟩
    have h3 : (D (i + 1) (by lia)).card = i + 1 := F.card_obj (i + 1) (by lia)
    obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card (s := D i (by lia))
      (t := D (i + 1) (by lia)) (by rw [h3]; exact (F.card_obj i (by lia)).trans_lt (by lia))
    refine ⟨x, hx', eq_of_subset_of_card_le (insert_subset hx h1) ?_⟩
    rw [card_insert_of_notMem hx', h3]
    exact (congrArg (· + 1) (F.card_obj i (by lia))).ge
  choose x hx hx' using hx
  have hxD : ∀ i : Fin n, x i ∈ D (i + 1) (by lia) := fun i => by
    rw [← hx' i]
    exact mem_insert_self _ _
  have hxmem : ∀ i, x i ∈ f.contracted := fun i => by
    rw [← hlast]
    exact F.mono (i := i + 1) (j := n) (by lia) (by lia) (hxD i)
  have hinj : Function.Injective fun i => (⟨x i, hxmem i⟩ : f.contracted) := by
    have key : ∀ i j : Fin n, i < j → x i ≠ x j := fun i j hij h => hx j (by
      rw [← h]
      exact F.mono (i := i + 1) (j := j) hij (by lia) (hxD i))
    intro i j h
    have h' : x i = x j := congrArg Subtype.val h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h' (key i j h1)
    · exact h1
    · exact absurd h'.symm (key j i h1)
  let e : Fin n ≃ f.contracted := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact F.length_eq⟩)
  refine ⟨e, (isomorphic_ofEnum_iff F e).2 fun i => ?_, fun e' he' => ?_⟩
  · refine (eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      have hj := (mem_filter.1 hj).2
      exact F.mono (i := j + 1) (j := i) hj i.isLt (hxD j)
    · rw [card_first e (by lia)]
      exact (F.card_obj i i.isLt).le
  · have h1 := (isomorphic_ofEnum_iff F e').1 he'
    ext i : 2
    obtain ⟨j, hj⟩ := e'.surjective (e i)
    have h2 : x i = (e' j).val := (congrArg Subtype.val hj).symm
    have h3 : j.val < i.val + 1 := by
      rw [← mem_first (e := e'), ← h2, ← h1 ⟨i + 1, by lia⟩]
      exact hxD i
    have h4 : ¬j.val < i.val := by
      rw [← mem_first (e := e'), ← h2, ← h1 ⟨i, by lia⟩]
      exact hx i
    have h5 : j = i := Fin.ext (by lia)
    rw [← h5, hj, h5]

/-- P. 49: a generisation morphism of « écart » `δ` is a composite of generisation morphisms of
« écart » `1`, and there are `δ!` such factorisations up to isomorphism: there is a list of `δ!` of
them such that each is isomorphic to exactly one of the list. -/
@[montpellier "147, 49"]
theorem exists_list (f : Generisation G G') :
    ∃ F : Fin f.contracted.card.factorial → Factorisation f f.contracted.card,
      ∀ F' : Factorisation f f.contracted.card, ∃! i, F'.Isomorphic (F i) := by
  have h0 : Fintype.card (Fin f.contracted.card ≃ f.contracted) = f.contracted.card.factorial := by
    rw [Fintype.card_equiv f.contracted.equivFin.symm, Fintype.card_fin]
  let u := Fintype.equivFinOfCardEq h0
  refine ⟨fun i => ofEnum (u.symm i), fun F' => ?_⟩
  obtain ⟨e, he, he'⟩ := F'.existsUnique_enum
  refine ⟨u e, ?_, fun i hi => ?_⟩
  · change F'.Isomorphic (ofEnum (u.symm (u e)))
    rwa [Equiv.symm_apply_apply]
  · rw [← u.symm_apply_eq]
    exact he' _ hi

end Factorisation

end Order

end Grothendieck.Folder147.WeightedGraph.Generisation
