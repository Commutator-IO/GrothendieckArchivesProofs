/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147Factorisation
import Grothendieck.Attr

/-!
# Folder 147, pages 71–74: the boundary is connected, graphs with several vertices

P. 71 states that `M^∞_G = M̂_G ∖ M_G` is connected when `dim M_G ≥ 2`. `Folder147BoundaryConnected`
proves the combinatorial version for a graph with one vertex, that is, for `M̂_{g,I}`. This file
proves it for every MD-graph `G`: the strata of `M̂_G` are replaced by their combinatorial types,
the MD-graphes with a generisation morphism to `G` (`Specialisation G`), and the closure relation
by the generisation morphisms compatible with the morphisms to `G`.

* `Specialisation.Divisor.nonempty_iff`: there is a divisor at infinity if and only if the modular
  dimension is positive (used on p. 72).
* `Specialisation.Divisor.joined`: if the modular dimension of `G` is at least `2`, any two divisors
  at infinity, that is, specialisations with one more edge, can be joined by a chain, two
  consecutive ones having a common specialisation.
* `Specialisation.Stratum.joined`: the same for all the strata at infinity.

P. 72 writes `M̂_G` as a product over the vertices of `G` and distinguishes two cases: when two
vertices have a positive modular dimension the boundary of the product is connected; otherwise one
is reduced to a graph with one vertex. The proof given here is ours, although it has the same two
cases. It does not use a product: a divisor whose edge is over a vertex has a common
specialisation with a suitable divisor whose edge is over any other vertex of positive modular
dimension, and when only one vertex has a positive modular
dimension, which is then at least `2`, the edge stays over it and the argument is that of
`Folder147BoundaryConnected`. Over a vertex of genus `≥ 1` one goes through a loop, as on p. 73;
over a vertex of genus `0` one goes through pairs of half-edges, in place of the total orders of
pp. 73–74. `G` itself is only assumed of modular dimension `≥ 2`: a graph which has a specialisation
which is an MD-graph is one.

What is not proved: that these combinatorial types are those of the strata of the multiplicity
`M̂_G` over `Spec ℤ`, the product formula (89), and that the strata are themselves connected, which
are the facts by which the page passes from graphs to `M^∞_G`.

## References

* A. Grothendieck, folder 147, pp. 71–74, transcription `transcripts/147/batch-04.fr.tex` (the
  facsimile was read for pp. 71–74; the statement ends with « géom. connexe (fibre par fibre) »,
  which concerns the geometric fibres over `Spec ℤ` and has no counterpart here).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

open WeightedGraph

universe u v

/-! ### Generisation morphisms which contract one edge -/

namespace WeightedGraph.Generisation

variable {S₀ H₀ S H : Type*} [Fintype S₀] [Fintype H₀] [DecidableEq H₀]
  {E : WeightedGraph S₀ H₀} {G : WeightedGraph S H} {f : Generisation E G}

theorem exists_half (h : f.contracted.card = 1) : ∃ a, E.IsIn f.contracted a ∧
    ∀ k, E.IsIn f.contracted k → k = a ∨ k = E.inv a := by
  obtain ⟨e, he⟩ := card_eq_one.1 h
  obtain ⟨a, ha, hae⟩ := mem_image.1 (f.contracted_subset (he ▸ mem_singleton_self e))
  refine ⟨a, ⟨E.mem_arcs.1 ha, by rw [hae, he]; exact mem_singleton_self e⟩, fun k hk => ?_⟩
  have h1 := hk.2
  rw [he, mem_singleton, ← hae, mk_eq_mk_iff] at h1
  exact h1

/-- `a` is a half of the only contracted edge. -/
def IsHalf (f : Generisation E G) (a : H₀) : Prop :=
  E.IsIn f.contracted a ∧ ∀ k, E.IsIn f.contracted k → k = a ∨ k = E.inv a

theorem IsHalf.inv {a : H₀} (h : f.IsHalf a) : f.IsHalf (E.inv a) := by
  refine ⟨(E.isIn_inv _).2 h.1, fun k hk => ?_⟩
  rw [WeightedGraph.inv_inv]
  exact (h.2 k hk).symm

theorem isHalf_of_isIn (h : f.contracted.card = 1) {a : H₀} (ha : E.IsIn f.contracted a) :
    f.IsHalf a := by
  obtain ⟨b, hb⟩ := exists_half h
  rcases hb.2 a ha with rfl | rfl
  · exact hb
  · exact IsHalf.inv hb

theorem IsHalf.vert_eq_iff {a : H₀} (h : f.IsHalf a) {x y : S₀} : f.vert x = f.vert y ↔
    x = y ∨ (x = E.origin a ∧ y = E.origin (E.inv a)) ∨
      (x = E.origin (E.inv a) ∧ y = E.origin a) := by
  classical
  constructor
  · intro hxy
    let F : S₀ → Option S₀ := fun z =>
      if z = E.origin a ∨ z = E.origin (E.inv a) then none else some z
    have h1 : F x = F y := by
      refine (E.keep f.contracted).eq_of_reachable (f := F) (fun k => ?_)
        ((f.vert_eq_iff _ _).1 hxy)
      by_cases hk : E.IsIn f.contracted k
      · rw [E.keep_inv_of_isIn hk]
        change F (E.origin k) = F (E.origin (E.inv k))
        have h2 : F (E.origin a) = none := ite_eq_left (.inl rfl)
        have h3 : F (E.origin (E.inv a)) = none := ite_eq_left (.inr rfl)
        rcases h.2 k hk with rfl | rfl
        · rw [h2, h3]
        · rw [WeightedGraph.inv_inv, h2, h3]
      · rw [E.keep_inv_of_not_isIn hk]
    by_cases h2 : x = E.origin a ∨ x = E.origin (E.inv a)
    · by_cases h3 : y = E.origin a ∨ y = E.origin (E.inv a)
      · rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inl rfl
      · simp [F, h2, h3] at h1
    · by_cases h3 : y = E.origin a ∨ y = E.origin (E.inv a)
      · simp [F, h2, h3] at h1
      · simp only [F, h2, h3, ite_false, Option.some.injEq] at h1
        exact .inl h1
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (f.vert_inv h.1).symm
    · exact f.vert_inv h.1

/-- Away from the image of the contracted edge, the genus does not change. -/
theorem IsHalf.genus_eq {a : H₀} (h : f.IsHalf a) {x : S₀}
    (hx : f.vert x ≠ f.vert (E.origin a)) : G.genus (f.vert x) = E.genus x := by
  classical
  have h1 := f.genus_formula (f.vert x)
  have h2 : (univ.filter fun y => f.vert y = f.vert x) = {x} := by
    ext y
    rw [mem_filter, mem_singleton, h.vert_eq_iff]
    refine ⟨fun h3 => ?_, fun h3 => ⟨mem_univ _, .inl h3⟩⟩
    rcases h3.2 with h3 | ⟨-, h3⟩ | ⟨-, h3⟩
    · exact h3
    · exact absurd (h3 ▸ f.vert_inv h.1) hx
    · exact absurd (h3 ▸ rfl) hx
  have h3 : (univ.filter fun k => E.IsIn f.contracted k ∧ f.vert (E.origin k) = f.vert x) = ∅ := by
    refine filter_eq_empty_iff.2 fun k _ hk => ?_
    rcases h.2 k hk.1 with rfl | rfl
    · exact hx hk.2.symm
    · exact hx (hk.2.symm.trans (f.vert_inv h.1))
  rw [h2, h3, card_singleton, card_empty, sum_singleton] at h1
  lia

open scoped Classical in
theorem IsHalf.genus_origin_aux {a : H₀} (h : f.IsHalf a) :
    G.genus (f.vert (E.origin a)) + (({E.origin a, E.origin (E.inv a)} : Finset S₀).card) =
      ∑ x ∈ {E.origin a, E.origin (E.inv a)}, E.genus x + 2 := by
  have h1 := f.genus_formula (f.vert (E.origin a))
  have h2 : (univ.filter fun y => f.vert y = f.vert (E.origin a)) =
      {E.origin a, E.origin (E.inv a)} := by
    ext y
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h3⟩
      rcases h.vert_eq_iff.1 h3 with h3 | ⟨h3, -⟩ | ⟨h3, -⟩
      · exact .inl h3
      · exact .inl h3
      · exact .inr h3
    · rintro (rfl | rfl)
      · exact ⟨mem_univ _, rfl⟩
      · exact ⟨mem_univ _, f.vert_inv h.1⟩
  have h3 : (univ.filter fun k => E.IsIn f.contracted k ∧
      f.vert (E.origin k) = f.vert (E.origin a)) = {a, E.inv a} := by
    ext k
    rw [mem_filter, mem_insert, mem_singleton]
    refine ⟨fun h3 => h.2 k h3.2.1, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨mem_univ _, h.1, rfl⟩
    · exact ⟨mem_univ _, h.inv.1, f.vert_inv h.1⟩
  rw [h2, h3, card_pair h.1.1.symm] at h1
  lia

/-- Contracting a loop adds `1` to the genus of its vertex. -/
theorem IsHalf.genus_loop {a : H₀} (h : f.IsHalf a) (ha : E.origin a = E.origin (E.inv a)) :
    G.genus (f.vert (E.origin a)) = E.genus (E.origin a) + 1 := by
  classical
  have h1 := h.genus_origin_aux
  rw [← ha, pair_eq_singleton, card_singleton, sum_singleton] at h1
  lia

/-- Contracting an edge which is not a loop adds the genera of its ends. -/
theorem IsHalf.genus_edge {a : H₀} (h : f.IsHalf a) (ha : E.origin a ≠ E.origin (E.inv a)) :
    G.genus (f.vert (E.origin a)) = E.genus (E.origin a) + E.genus (E.origin (E.inv a)) := by
  classical
  have h1 := h.genus_origin_aux
  rw [card_pair ha, sum_pair ha] at h1
  lia

/-- The half-edges of the source: those of the target and the two halves of the edge. -/
noncomputable def IsHalf.equiv {a : H₀} (h : f.IsHalf a) : H ⊕ Bool ≃ H₀ :=
  Equiv.ofBijective (Sum.elim (fun k => (f.half.symm k : H₀)) fun b => if b then a else E.inv a) (by
    have h1 : ∀ k, (f.half.symm k : H₀) ≠ a := fun k h1 => (f.half.symm k).property (h1 ▸ h.1)
    have h2 : ∀ k, (f.half.symm k : H₀) ≠ E.inv a := fun k h1 =>
      (f.half.symm k).property (h1 ▸ h.inv.1)
    constructor
    · rintro (k | _ | _) (l | _ | _) hkl
      · exact congrArg _ (f.half.symm.injective (Subtype.ext hkl))
      · exact absurd hkl (h2 k)
      · exact absurd hkl (h1 k)
      · exact absurd hkl.symm (h2 l)
      · rfl
      · exact absurd hkl h.1.1
      · exact absurd hkl.symm (h1 l)
      · exact absurd hkl.symm h.1.1
      · rfl
    · intro k
      by_cases hk : E.IsIn f.contracted k
      · rcases h.2 k hk with rfl | rfl
        · exact ⟨.inr true, rfl⟩
        · exact ⟨.inr false, rfl⟩
      · exact ⟨.inl (f.half ⟨k, hk⟩), congrArg Subtype.val (f.half.symm_apply_apply _)⟩)

/-- An isomorphism between two graphs with a morphism to `G` which contracts one edge, from a
bijection of the vertices compatible with everything. -/
noncomputable def IsHalf.iso {S₁ H₁ : Type*} [Fintype S₁] [Fintype H₁] [DecidableEq H₁]
    {E' : WeightedGraph S₁ H₁} {f' : Generisation E' G} {a : H₀} {b : H₁} (ha : f.IsHalf a)
    (hb : f'.IsHalf b) (w : S₀ ≃ S₁) (hg : ∀ x, E'.genus (w x) = E.genus x)
    (h1 : E'.origin b = w (E.origin a)) (h2 : E'.origin (E'.inv b) = w (E.origin (E.inv a)))
    (h3 : ∀ k, E'.origin (f'.half.symm k) = w (E.origin (f.half.symm k))) : Iso E E' where
  vert := w
  half := ha.equiv.symm.trans hb.equiv
  genus_vert := hg
  origin_half k := by
    obtain ⟨x, rfl⟩ := ha.equiv.surjective k
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases x with k | _ | _
    · exact h3 k
    · exact h2
    · exact h1
  inv_half k := by
    obtain ⟨x, rfl⟩ := ha.equiv.surjective k
    have h4 : ∀ x, E.inv (ha.equiv x) = ha.equiv (Sum.map G.inv not x) := by
      rintro (k | _ | _)
      · exact (f.symm_inv k).symm
      · exact E.inv_inv a
      · rfl
    have h5 : ∀ x, E'.inv (hb.equiv x) = hb.equiv (Sum.map G.inv not x) := by
      rintro (k | _ | _)
      · exact (f'.symm_inv k).symm
      · exact E'.inv_inv b
      · rfl
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, h4, h5, Equiv.trans_apply,
      Equiv.symm_apply_apply]

/-- The isomorphism is compatible with the morphisms to `G`. -/
theorem IsHalf.isComp_iso {S₁ H₁ : Type*} [Fintype S₁] [Fintype H₁] [DecidableEq H₁]
    {E' : WeightedGraph S₁ H₁} {f' : Generisation E' G} {a : H₀} {b : H₁} (ha : f.IsHalf a)
    (hb : f'.IsHalf b) (w : S₀ ≃ S₁) (hg : ∀ x, E'.genus (w x) = E.genus x)
    (h1 : E'.origin b = w (E.origin a)) (h2 : E'.origin (E'.inv b) = w (E.origin (E.inv a)))
    (h3 : ∀ k, E'.origin (f'.half.symm k) = w (E.origin (f.half.symm k)))
    (hw : ∀ x, f'.vert (w x) = f.vert x) :
    IsComp (ofIso (ha.iso hb w hg h1 h2 h3)) f' f := by
  have key : ∀ k, (ha.iso hb w hg h1 h2 h3).half (f.half.symm k) = f'.half.symm k := fun k =>
    congrArg hb.equiv (ha.equiv.symm_apply_apply (.inl k))
  refine ⟨hw, fun k => ?_, fun k hk hk' hk'' => ?_⟩
  · have h4 : ¬E.IsIn (ofIso (ha.iso hb w hg h1 h2 h3)).contracted k := fun h => notMem_empty _ h.2
    refine Iff.trans ?_ (or_iff_right h4).symm
    refine Iff.trans ?_ (exists_prop_of_true h4).symm
    change _ ↔ E'.IsIn f'.contracted ((ha.iso hb w hg h1 h2 h3).half k)
    constructor
    · intro h5
      rcases ha.2 k h5 with rfl | rfl
      · have h6 : (ha.iso hb w hg h1 h2 h3).half k = b :=
          congrArg hb.equiv (ha.equiv.symm_apply_apply (.inr true))
        rw [h6]
        exact hb.1
      · have h6 : (ha.iso hb w hg h1 h2 h3).half (E.inv a) = E'.inv b :=
          congrArg hb.equiv (ha.equiv.symm_apply_apply (.inr false))
        rw [h6]
        exact hb.inv.1
    · intro h5
      by_contra h6
      have h7 := key (f.half ⟨k, h6⟩)
      rw [Equiv.symm_apply_apply] at h7
      rw [h7] at h5
      exact (f'.half.symm _).property h5
  · obtain ⟨l, hl⟩ := f.half.symm.surjective ⟨k, hk''⟩
    obtain rfl : (f.half.symm l : H₀) = k := congrArg Subtype.val hl
    change f'.half ⟨(ha.iso hb w hg h1 h2 h3).half (f.half.symm l), hk'⟩ = f.half (f.half.symm l)
    rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
    exact Subtype.ext (key l)

/-- Two triangles over a common target compose. -/
theorem isComp_comp_left {S₁ H₁ S₂ H₂ : Type*} [Fintype S₁] [Fintype H₁] [DecidableEq H₁]
    [Fintype S₂] [Fintype H₂] [DecidableEq H₂] {E₁ : WeightedGraph S₁ H₁}
    {E₂ : WeightedGraph S₂ H₂} {p : Generisation E E₁} {q : Generisation E₁ E₂}
    {f₁ : Generisation E₁ G} {f₂ : Generisation E₂ G} (hp : IsComp p f₁ f) (hq : IsComp q f₂ f₁) :
    IsComp (comp p q) f₂ f := by
  refine ⟨fun x => (hq.vert _).trans (hp.vert x), fun k => ?_, fun k h₁ h₂ h₃ => ?_⟩
  · refine (hp.isIn_iff k).trans (Iff.trans ?_ (or_congr_left
      ((isComp_comp p q).isIn_iff k)).symm)
    by_cases hk : E.IsIn p.contracted k
    · simp [hk]
    · by_cases hk' : E₁.IsIn q.contracted (p.half ⟨k, hk⟩)
      · have : E₁.IsIn f₁.contracted (p.half ⟨k, hk⟩) := (hq.isIn_iff _).2 (.inl hk')
        exact iff_of_true (.inr ⟨hk, this⟩) (.inl (.inr ⟨hk, hk'⟩))
      · have h1 : ¬E.IsIn (comp p q).contracted k := fun h => by
          rcases ((isComp_comp p q).isIn_iff k).1 h with h | ⟨_, h⟩
          · exact hk h
          · exact hk' h
        have h2 := hq.isIn_iff (p.half ⟨k, hk⟩)
        have h3 : (comp p q).half ⟨k, h1⟩ = q.half ⟨p.half ⟨k, hk⟩, hk'⟩ := rfl
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact absurd h hk
          · rcases h2.1 h with h | ⟨_, h⟩
            · exact absurd h hk'
            · exact .inr ⟨h1, h3 ▸ h⟩
        · rintro ((h | ⟨_, h⟩) | ⟨_, h⟩)
          · exact absurd h hk
          · exact absurd h hk'
          · exact .inr ⟨hk, h2.2 (.inr ⟨hk', h3 ▸ h⟩)⟩
  · have h4 : ¬E.IsIn p.contracted k := fun h => h₁ (((isComp_comp p q).isIn_iff k).2 (.inl h))
    have h5 : ¬E₁.IsIn q.contracted (p.half ⟨k, h4⟩) := fun h =>
      h₁ (((isComp_comp p q).isIn_iff k).2 (.inr ⟨h4, h⟩))
    have h6 : ¬E₁.IsIn f₁.contracted (p.half ⟨k, h4⟩) := fun h => h₃ ((hp.isIn_iff k).2
      (.inr ⟨h4, h⟩))
    exact (hq.half _ h5 h₂ h6).trans (hp.half k h4 h6 h₃)

end WeightedGraph.Generisation

/-! ### The specialisations of a graph -/

/-- A specialisation of the MD-graph `G`: an MD-graph with a generisation morphism to `G`. These are
the combinatorial types of the strata of `M̂_G`: a `G`-épinglée curve over an algebraically closed
field has a graph with a generisation morphism to `G`. -/
structure Specialisation {S : Type u} {H : Type v} (G : WeightedGraph S H) where
  /-- The vertices. -/
  V : Type u
  /-- The half-edges. -/
  K : Type v
  [fintypeV : Fintype V]
  [fintypeK : Fintype K]
  [decEqV : DecidableEq V]
  [decEqK : DecidableEq K]
  /-- The graph. -/
  graph : WeightedGraph V K
  isMD : graph.IsMD
  /-- The generisation morphism. -/
  toBase : Generisation graph G

namespace Specialisation

open WeightedGraph.Generisation

attribute [instance] fintypeV fintypeK decEqV decEqK

variable {S : Type u} {H : Type v} {G : WeightedGraph S H}

/-- `E` specialises `D`: there is a generisation morphism `E → D` compatible with the morphisms to
`G`. -/
def Specialises (E D : Specialisation G) : Prop :=
  ∃ h : Generisation E.graph D.graph, IsComp h D.toBase E.toBase

/-- `D` and `D'` have a common specialisation. -/
def Meets (D D' : Specialisation G) : Prop :=
  ∃ E : Specialisation G, E.Specialises D ∧ E.Specialises D'

theorem Meets.symm {D D' : Specialisation G} (h : D.Meets D') : D'.Meets D := by
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, h2, h1⟩

theorem Specialises.trans {E D D' : Specialisation G} (h : E.Specialises D)
    (h' : D.Specialises D') : E.Specialises D' := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨comp p q, isComp_comp_left hp hq⟩

/-- The specialisation of `D` which replaces one unit of the genus of `x` by a loop. -/
noncomputable def addLoop (D : Specialisation G) (x : D.V) (hx : 1 ≤ D.graph.genus x) :
    Specialisation G where
  V := D.V
  K := D.K ⊕ Bool
  graph := D.graph.addLoop x
  isMD := D.isMD.addLoop hx
  toBase := comp (addLoopGenerisation x hx) D.toBase

theorem addLoop_isComp (D : Specialisation G) (x : D.V) (hx : 1 ≤ D.graph.genus x) :
    IsComp (addLoopGenerisation x hx) D.toBase (D.addLoop x hx).toBase := isComp_comp _ _

/-- The specialisation of `D` which separates from `x` a vertex of genus `0`, to which the
half-edges of `U` at `x` are attached. -/
noncomputable def splitVertex (D : Specialisation G) (x : D.V) (U : Finset D.K)
    (h : (D.graph.splitVertex x U).IsMD) : Specialisation G where
  V := Option D.V
  K := D.K ⊕ Bool
  graph := D.graph.splitVertex x U
  isMD := h
  toBase := comp (splitVertexGenerisation x U) D.toBase

theorem splitVertex_isComp (D : Specialisation G) (x : D.V) (U : Finset D.K)
    (h : (D.graph.splitVertex x U).IsMD) :
    IsComp (splitVertexGenerisation x U) D.toBase (D.splitVertex x U h).toBase := isComp_comp _ _

/-- An edge of `E` which `G` contracts can be contracted alone. -/
theorem exists_contract (E : Specialisation G) {C : Finset (Sym2 E.K)}
    (hC : C ⊆ E.toBase.contracted) : ∃ (D : Specialisation G)
      (p : Generisation E.graph D.graph), IsComp p D.toBase E.toBase ∧ p.contracted = C := by
  classical
  have hC' : C ⊆ E.graph.edges := hC.trans E.toBase.contracted_subset
  exact ⟨{ V := (E.graph.keep C).Pi0
           K := {h // ¬E.graph.IsIn C h}
           graph := E.graph.contract C
           isMD := by convert E.isMD.contract C
           toBase := factor (f := ofContract E.graph C hC') hC },
    ofContract E.graph C hC', isComp_factor (f := ofContract E.graph C hC') hC, rfl⟩

end Specialisation

/-- The combinatorial types of the divisors at infinity of `M̂_G`: the specialisations of `G` with
one more edge. -/
def Specialisation.Divisor {S : Type u} {H : Type v} (G : WeightedGraph S H) :
    Type (max (u + 1) (v + 1)) :=
  {D : Specialisation G // D.toBase.contracted.card = 1}

namespace Specialisation.Divisor

open WeightedGraph.Generisation (exists_half isHalf_of_isIn IsComp factor isComp_factor)

variable {S : Type u} {H : Type v} {G : WeightedGraph S H}

/-- Two divisors which can be joined by a chain of divisors, two consecutive ones having a common
specialisation. -/
def Joined (D D' : Divisor G) : Prop :=
  Relation.ReflTransGen (fun D D' : Divisor G => D.val.Meets D'.val) D D'

theorem joined_of_meets {D D' : Divisor G} (h : D.val.Meets D'.val) : D.Joined D' :=
  Relation.ReflTransGen.single h

theorem Joined.trans {D D' D'' : Divisor G} (h : D.Joined D') (h' : D'.Joined D'') :
    D.Joined D'' :=
  Relation.ReflTransGen.trans h h'

theorem Joined.symm {D D' : Divisor G} (h : D.Joined D') : D'.Joined D := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (joined_of_meets h.symm).trans ih

/-- The edge of `D` is a loop over `β`. -/
def LoopAt (D : Divisor G) (β : S) : Prop :=
  ∃ a, D.val.graph.IsIn D.val.toBase.contracted a ∧
    D.val.graph.origin a = D.val.graph.origin (D.val.graph.inv a) ∧
      D.val.toBase.vert (D.val.graph.origin a) = β

/-- The edge of `D` is over `β`, it is not a loop, and `T` is the set of the half-edges of `G` which
are at one of its ends. -/
def Cuts (D : Divisor G) (β : S) (T : Finset H) : Prop :=
  ∃ a, D.val.graph.IsIn D.val.toBase.contracted a ∧
    D.val.graph.origin a ≠ D.val.graph.origin (D.val.graph.inv a) ∧
      D.val.toBase.vert (D.val.graph.origin a) = β ∧
        ∀ k, D.val.graph.origin (D.val.toBase.half.symm k) = D.val.graph.origin a ↔ k ∈ T

/-- A half of the edge. -/
theorem exists_isHalf (D : Divisor G) : ∃ a, D.val.toBase.IsHalf a := exists_half D.property

theorem isHalf (D : Divisor G) {a : D.val.K} (h : D.val.graph.IsIn D.val.toBase.contracted a) :
    D.val.toBase.IsHalf a := isHalf_of_isIn D.property h

theorem vert_origin (D : Divisor G) (k : H) :
    D.val.toBase.vert (D.val.graph.origin (D.val.toBase.half.symm k)) = G.origin k := by
  rw [← D.val.toBase.origin_half, Equiv.apply_symm_apply]

/-- Let `E` specialise the divisor `D` with one more edge, of half `b`. The contraction in `E` of
the old edge, of half `a`, is a divisor `D'` which meets `D` and whose edge is the image of `b`. -/
theorem exists_square [Finite H] {D : Divisor G} {E : Specialisation G}
    {q : Generisation E.graph D.val.graph} (hq : IsComp q D.val.toBase E.toBase) {b : E.K}
    (hb : q.IsHalf b) {a : D.val.K} (ha : D.val.toBase.IsHalf a) :
    ∃ D' : Divisor G, D.val.Meets D'.val ∧ ∃ p : Generisation E.graph D'.val.graph,
      IsComp p D'.val.toBase E.toBase ∧ p.IsHalf (q.half.symm a) ∧
        ∃ hb' : ¬E.graph.IsIn p.contracted b,
          D'.val.graph.IsIn D'.val.toBase.contracted (p.half ⟨b, hb'⟩) := by
  classical
  let k : E.K := q.half.symm a
  have hkq : ¬E.graph.IsIn q.contracted k := (q.half.symm a).property
  have hk : E.graph.IsIn E.toBase.contracted k :=
    (hq.isIn_iff k).2 (.inr ⟨hkq, by
      have : q.half ⟨k, hkq⟩ = a := q.half.apply_symm_apply a
      rw [this]
      exact ha.1⟩)
  have hq1 : q.contracted.card = 1 := by
    refine card_eq_one.2 ⟨s(b, E.graph.inv b), eq_singleton_iff_unique_mem.2
      ⟨hb.1.2, fun e he => ?_⟩⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (q.contracted_subset he)
    rcases hb.2 c ⟨E.graph.mem_arcs.1 hc, he⟩ with rfl | rfl
    · rfl
    · rw [WeightedGraph.inv_inv, Sym2.eq_swap]
  have hE : E.toBase.contracted.card = 2 := by
    rw [hq.card_contracted, D.property, hq1]
  obtain ⟨D', p, hp, hpC⟩ := E.exists_contract (singleton_subset_iff.2 hk.2)
  have hp1 : p.contracted.card = 1 := by rw [hpC, card_singleton]
  have hpk : p.IsHalf k := isHalf_of_isIn hp1 ⟨hk.1, by rw [hpC]; exact mem_singleton_self _⟩
  have hbp : ¬E.graph.IsIn p.contracted b := fun h => by
    rcases hpk.2 b h with h | h
    · exact hkq (h ▸ hb.1)
    · exact hkq ((E.graph.isIn_inv _).1 (h ▸ hb.1))
  refine ⟨⟨D', ?_⟩, ⟨E, ⟨q, hq⟩, ⟨p, hp⟩⟩, p, hp, hpk, hbp, ?_⟩
  · have := hp.card_contracted
    lia
  · rcases (hp.isIn_iff b).1 ((hq.isIn_iff b).2 (.inl hb.1)) with h | ⟨_, h⟩
    · exact absurd h hbp
    · exact h

/-! ### Loops -/

/-- Two divisors whose edges are loops over the same vertex are isomorphic. -/
theorem LoopAt.specialises {D D' : Divisor G} {β : S} (hD : D.LoopAt β) (hD' : D'.LoopAt β) :
    D.val.Specialises D'.val := by
  obtain ⟨a, ha, ha', ha''⟩ := hD
  obtain ⟨b, hb, hb', hb''⟩ := hD'
  have ha := D.isHalf ha
  have hb := D'.isHalf hb
  have key : ∀ (F : Divisor G) {c} (hc : F.val.toBase.IsHalf c),
      F.val.graph.origin c = F.val.graph.origin (F.val.graph.inv c) →
      Function.Bijective F.val.toBase.vert := by
    intro F c hc hc'
    refine ⟨fun x y h => ?_, F.val.toBase.vert_surjective⟩
    rcases hc.vert_eq_iff.1 h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · rw [h1, h2, hc']
    · rw [h1, h2, hc']
  let e := Equiv.ofBijective _ (key D ha ha')
  let e' := Equiv.ofBijective _ (key D' hb hb')
  have hw : ∀ x, D'.val.toBase.vert ((e.trans e'.symm) x) = D.val.toBase.vert x := fun x =>
    e'.apply_symm_apply _
  have hinj : Function.Injective D'.val.toBase.vert := (key D' hb hb').1
  have hw' : ∀ x y, D'.val.toBase.vert y = D.val.toBase.vert x → y = (e.trans e'.symm) x :=
    fun x y h => hinj (h.trans (hw x).symm)
  refine ⟨_, ha.isComp_iso hb (e.trans e'.symm) (fun x => ?_) (hw' _ _ (hb''.trans ha''.symm))
    (hw' _ _ ?_) (fun k => hw' _ _ ?_) hw⟩
  · by_cases hx : D.val.toBase.vert x = β
    · have h1 := ha.genus_loop ha'
      have h2 := hb.genus_loop hb'
      rw [ha''] at h1
      rw [hb''] at h2
      obtain rfl : x = D.val.graph.origin a := (key D ha ha').1 (hx.trans ha''.symm)
      rw [← hw' _ _ (hb''.trans ha''.symm)]
      lia
    · rw [← ha.genus_eq (x := x) (by rw [ha'']; exact hx),
        ← hb.genus_eq (x := (e.trans e'.symm) x) (by rw [hw, hb'']; exact hx), hw]
  · rw [D'.val.toBase.vert_inv hb.1, D.val.toBase.vert_inv ha.1, hb'', ha'']
  · rw [vert_origin, vert_origin]

/-- P. 73, for a vertex `β` of genus `≥ 1`: every divisor meets one whose edge is a loop over
`β`. -/
theorem exists_loopAt [Finite H] (D : Divisor G) {β : S} (hβ : 1 ≤ G.genus β) :
    ∃ D' : Divisor G, D.val.Meets D'.val ∧ D'.LoopAt β := by
  classical
  by_cases hD : D.LoopAt β
  · exact ⟨D, ⟨D.val, hD.specialises hD, hD.specialises hD⟩, hD⟩
  obtain ⟨a, ha⟩ := D.exists_isHalf
  obtain ⟨x, hx, hxg⟩ : ∃ x, D.val.toBase.vert x = β ∧ 1 ≤ D.val.graph.genus x := by
    by_cases h1 : D.val.toBase.vert (D.val.graph.origin a) = β
    · have h2 := ha.genus_edge fun h2 => hD ⟨a, ha.1, h2, h1⟩
      rw [h1] at h2
      by_cases h3 : 1 ≤ D.val.graph.genus (D.val.graph.origin a)
      · exact ⟨_, h1, h3⟩
      · exact ⟨_, (D.val.toBase.vert_inv ha.1).trans h1, by lia⟩
    · obtain ⟨x, hx⟩ := D.val.toBase.vert_surjective β
      refine ⟨x, hx, ?_⟩
      rw [← ha.genus_eq (by rw [hx]; exact fun h => h1 h.symm), hx]
      exact hβ
  have hloop : (addLoopGenerisation (G := D.val.graph) x hxg).IsHalf (.inr true) :=
    isHalf_of_isIn (card_singleton _) ⟨by simp [WeightedGraph.addLoop], mem_singleton_self _⟩
  obtain ⟨D', h1, p, hp, -, hb, hc⟩ := exists_square (E := D.val.addLoop x hxg)
    (D.val.addLoop_isComp x hxg) hloop ha
  refine ⟨D', h1, _, hc, ?_, ?_⟩
  · rw [p.inv_half, p.origin_half, p.origin_half]
    rfl
  · rw [p.origin_half, hp.vert]
    exact hx

/-! ### Edges which are not loops -/

theorem _root_.Grothendieck.Folder147.WeightedGraph.Generisation.IsComp.symm_half
    {S₀ H₀ S₁ H₁ S₂ H₂ : Type*} [Fintype S₀] [Fintype H₀] [DecidableEq H₀] [Fintype S₁]
    [Fintype H₁] [DecidableEq H₁] {G₀ : WeightedGraph S₀ H₀} {G₁ : WeightedGraph S₁ H₁}
    {G₂ : WeightedGraph S₂ H₂} {f : Generisation G₀ G₁} {h : Generisation G₁ G₂}
    {g : Generisation G₀ G₂} (H : IsComp f h g) (k : H₂) :
    ((f.half.symm (h.half.symm k) : _) : H₀) = g.half.symm k := by
  obtain ⟨⟨l, hl⟩, rfl⟩ := g.half.surjective k
  rw [Equiv.symm_apply_apply]
  have h1 : ¬G₀.IsIn f.contracted l := fun h1 => hl ((H.isIn_iff l).2 (.inl h1))
  have h2 : ¬G₁.IsIn h.contracted (f.half ⟨l, h1⟩) := fun h2 =>
    hl ((H.isIn_iff l).2 (.inr ⟨h1, h2⟩))
  rw [← H.half l h1 h2 hl, Equiv.symm_apply_apply]
  exact congrArg Subtype.val (f.half.symm_apply_apply ⟨l, h1⟩)

/-- The half-edges of `G` over `β`, when the edge is over `β`, are at one of its two ends. -/
theorem origin_of_vert (D : Divisor G) {a : D.val.K} (ha : D.val.toBase.IsHalf a) {k : H}
    (hk : G.origin k = D.val.toBase.vert (D.val.graph.origin a)) :
    D.val.graph.origin (D.val.toBase.half.symm k) = D.val.graph.origin a ∨
      D.val.graph.origin (D.val.toBase.half.symm k) = D.val.graph.origin (D.val.graph.inv a) := by
  rw [← D.vert_origin] at hk
  rcases ha.vert_eq_iff.1 hk with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl h
  · exact .inl h
  · exact .inr h

/-- The position of the vertices of a graph whose edge is not a loop. -/
theorem bijective_position (D : Divisor G) [DecidableEq D.val.V] {a : D.val.K}
    (ha : D.val.toBase.IsHalf a)
    (hne : D.val.graph.origin a ≠ D.val.graph.origin (D.val.graph.inv a)) :
    Function.Bijective fun x : D.val.V =>
      if x = D.val.graph.origin a then none else some (D.val.toBase.vert x) := by
  constructor
  · intro x y hxy
    by_cases hx : x = D.val.graph.origin a <;> by_cases hy : y = D.val.graph.origin a
    · rw [hx, hy]
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp only [hx, hy, ite_false, Option.some.injEq] at hxy
      rcases ha.vert_eq_iff.1 hxy with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h hx
      · exact absurd h hy
  · rintro (_ | γ)
    · exact ⟨D.val.graph.origin a, ite_eq_left rfl⟩
    · obtain ⟨x, rfl⟩ := D.val.toBase.vert_surjective γ
      by_cases hx : x = D.val.graph.origin a
      · refine ⟨D.val.graph.origin (D.val.graph.inv a), ?_⟩
        beta_reduce
        rw [ite_eq_right hne.symm, D.val.toBase.vert_inv ha.1, hx]
      · exact ⟨x, ite_eq_right hx⟩

/-- Two divisors whose edges, over a vertex `β` of genus `0`, separate the half-edges at `β` in the
same way are isomorphic. -/
theorem Cuts.specialises {D D' : Divisor G} {β : S} {T : Finset H} (hβ : G.genus β = 0)
    (hD : D.Cuts β T) (hD' : D'.Cuts β T) : D.val.Specialises D'.val := by
  classical
  obtain ⟨a, ha, hne, hv, hT⟩ := hD
  obtain ⟨b, hb, hne', hv', hT'⟩ := hD'
  have ha := D.isHalf ha
  have hb := D'.isHalf hb
  let e := Equiv.ofBijective _ (D.bijective_position ha hne)
  let e' := Equiv.ofBijective _ (D'.bijective_position hb hne')
  have he : ∀ x, e x = if x = D.val.graph.origin a then none else some (D.val.toBase.vert x) :=
    fun _ => rfl
  have he' : ∀ x, e' x = if x = D'.val.graph.origin b then none else
    some (D'.val.toBase.vert x) := fun _ => rfl
  have hw' : ∀ x y, e' y = e x → y = (e.trans e'.symm) x := fun x y h =>
    (Equiv.eq_symm_apply e').2 h
  have hw : ∀ x, D'.val.toBase.vert ((e.trans e'.symm) x) = D.val.toBase.vert x := fun x => by
    have h1 : e' ((e.trans e'.symm) x) = e x := e'.apply_symm_apply _
    generalize (e.trans e'.symm) x = y at h1
    rw [he, he'] at h1
    split_ifs at h1 with h2 h3 h3
    · rw [h2, h3, hv, hv']
    · exact Option.some.inj h1
  have hg : ∀ (F : Divisor G) {c} (hc : F.val.toBase.IsHalf c),
      F.val.graph.origin c ≠ F.val.graph.origin (F.val.graph.inv c) →
      F.val.toBase.vert (F.val.graph.origin c) = β → ∀ x, F.val.toBase.vert x = β →
      F.val.graph.genus x = 0 := by
    intro F c hc h1 h2 x hx
    have h3 := hc.genus_edge h1
    rw [h2, hβ] at h3
    rcases hc.vert_eq_iff.1 (hx.trans h2.symm) with h | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> lia
  have h1 := hw' _ _ (((he' _).trans (ite_eq_left rfl)).trans
    ((he (D.val.graph.origin a)).trans (ite_eq_left rfl)).symm)
  refine ⟨_, ha.isComp_iso hb (e.trans e'.symm) (fun x => ?_) h1 (hw' _ _ ?_)
    (fun k => hw' _ _ ?_) hw⟩
  · by_cases hx : D.val.toBase.vert x = β
    · rw [hg D ha hne hv x hx, hg D' hb hne' hv' _ ((hw x).trans hx)]
    · rw [← ha.genus_eq (x := x) (by rw [hv]; exact hx),
        ← hb.genus_eq (x := (e.trans e'.symm) x) (by rw [hw, hv']; exact hx), hw]
  · rw [he, he', ite_eq_right hne.symm, ite_eq_right hne'.symm, D'.val.toBase.vert_inv hb.1,
      D.val.toBase.vert_inv ha.1, hv, hv']
  · rw [he, he', vert_origin, vert_origin]
    exact if_congr ((hT' k).trans (hT k).symm) rfl rfl

/-- Let `x` be a vertex of the divisor `D`, and `T` a set of at least two half-edges of `G` which
are at `x`. If two other half-edges are at `x`, then `D` meets a divisor whose edge separates `T`.
-/ theorem exists_cuts [Finite H] (D : Divisor G) {x : D.val.V} {T : Finset H}
    (hT : ∀ k ∈ T, D.val.graph.origin (D.val.toBase.half.symm k) = x) (h2 : 2 ≤ T.card)
    {c d : D.val.K} (hcd : c ≠ d) (hc : D.val.graph.origin c = x) (hd : D.val.graph.origin d = x)
    (hcT : ∀ k ∈ T, (D.val.toBase.half.symm k : D.val.K) ≠ c)
    (hdT : ∀ k ∈ T, (D.val.toBase.half.symm k : D.val.K) ≠ d) :
    ∃ D' : Divisor G, D.val.Meets D'.val ∧ D'.Cuts (D.val.toBase.vert x) T := by
  classical
  let U : Finset D.val.K := T.image fun k => (D.val.toBase.half.symm k : D.val.K)
  have hinj : Function.Injective fun k => (D.val.toBase.half.symm k : D.val.K) := fun k l h =>
    D.val.toBase.half.symm.injective (Subtype.ext h)
  have hmem : ∀ k, (D.val.toBase.half.symm k : D.val.K) ∈ U ↔ k ∈ T := fun k => by
    refine ⟨fun h => ?_, fun h => mem_image_of_mem _ h⟩
    obtain ⟨l, hl, h4⟩ := mem_image.1 h
    rwa [← hinj h4]
  have hMD : (D.val.graph.splitVertex x U).IsMD := by
    have h3 : ∀ e : D.val.K, (∀ k ∈ T, (D.val.toBase.half.symm k : D.val.K) ≠ e) → e ∉ U :=
      fun e he h => by
        obtain ⟨k, hk, h4⟩ := mem_image.1 h
        exact he k hk h4
    refine D.val.isMD.splitVertex ?_ (le_add_left (le_of_eq_of_le (card_pair hcd).symm
      (insert_subset (mem_filter.2 ⟨mem_univ _, hc, h3 c hcT⟩)
        (singleton_subset_iff.2 (mem_filter.2 ⟨mem_univ _, hd, h3 d hdT⟩)) |> card_le_card)))
    refine h2.trans (le_of_eq_of_le (card_image_of_injective T hinj).symm
      (card_le_card fun h hh => mem_filter.2 ⟨mem_univ _, ?_, hh⟩))
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hh
    exact hT k hk
  obtain ⟨a, ha⟩ := D.exists_isHalf
  have hU : ∀ c, D.val.graph.IsIn D.val.toBase.contracted c → c ∉ U := fun c hc h => by
    obtain ⟨k, -, rfl⟩ := mem_image.1 h
    exact (D.val.toBase.half.symm k).property hc
  have hq := D.val.splitVertex_isComp x U hMD
  have hb : (splitVertexGenerisation (G := D.val.graph) x U).IsHalf (.inr false) :=
    isHalf_of_isIn (card_singleton _) ⟨by simp [WeightedGraph.splitVertex], by
      change s(_, _) ∈ ({s(_, _)} : Finset (Sym2 (D.val.K ⊕ Bool)))
      rw [mem_singleton]
      exact Sym2.eq_swap⟩
  obtain ⟨D', h1, p, hp, hpa, hb', hc'⟩ := exists_square (E := D.val.splitVertex x U hMD) hq hb ha
  have hpa : p.IsHalf (.inl a) := hpa
  have horig : ∀ c, (D.val.graph.splitVertex x U).origin (.inl c) = none ↔
      D.val.graph.origin c = x ∧ c ∈ U := fun c => by
    change (if _ then _ else _) = _ ↔ _
    rw [ite_eq_left_iff]
    exact ⟨fun h => by_contra fun h4 => Option.some_ne_none _ (h h4), fun h h4 => absurd h h4⟩
  -- the class of the new vertex
  have hclass : ∀ y, p.vert y = p.vert none ↔ y = none := fun y => by
    refine hpa.vert_eq_iff.trans ⟨?_, .inl⟩
    rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd ((horig _).1 h.symm).2 (hU _ ha.inv.1)
    · exact absurd ((horig _).1 h.symm).2 (hU _ ha.1)
  refine ⟨D', h1, _, hc', ?_, ?_, fun k => ?_⟩
  · rw [p.inv_half, p.origin_half, p.origin_half]
    exact fun h => Option.some_ne_none x ((hclass _).1 h.symm)
  · rw [p.origin_half, hp.vert]
    exact (hq.vert none).symm
  · have h4 : (p.half.symm (D'.val.toBase.half.symm k)).val =
        Sum.inl (D.val.toBase.half.symm k).val := (hp.symm_half k).trans (hq.symm_half k).symm
    have h5 : D'.val.graph.origin (D'.val.toBase.half.symm k) =
        p.vert ((D.val.graph.splitVertex x U).origin (.inl (D.val.toBase.half.symm k))) := by
      refine Eq.trans ?_ (congrArg (fun c => p.vert ((D.val.graph.splitVertex x U).origin c)) h4)
      exact ((congrArg D'.val.graph.origin (p.half.apply_symm_apply _)).symm.trans
        (p.origin_half _))
    rw [h5, p.origin_half]
    refine (hclass _).trans ((horig _).trans ?_)
    rw [hmem]
    exact ⟨fun h => h.2, fun h => ⟨hT k h, h⟩⟩

section Star

variable [Fintype H] [DecidableEq S]

/-- The half-edges of `G` at `β`. -/
def star (G : WeightedGraph S H) (β : S) : Finset H := univ.filter fun k => G.origin k = β

theorem mem_star {β : S} {k : H} : k ∈ star G β ↔ G.origin k = β := by simp [star]

/-- Away from the edge of `D`, one can separate any pair of half-edges at a vertex of total weight
at least `4`. -/
theorem exists_cuts_of_ne (D : Divisor G) {a : D.val.K} (ha : D.val.toBase.IsHalf a) {β : S}
    (hβ : D.val.toBase.vert (D.val.graph.origin a) ≠ β) (h4 : 4 ≤ G.valence β) {Q : Finset H}
    (hQ : Q ⊆ star G β) (hQ2 : Q.card = 2) :
    ∃ D' : Divisor G, D.val.Meets D'.val ∧ D'.Cuts β Q := by
  classical
  obtain ⟨x, rfl⟩ := D.val.toBase.vert_surjective β
  have h1 : ∀ k ∈ star G (D.val.toBase.vert x),
      D.val.graph.origin (D.val.toBase.half.symm k) = x := fun k hk => by
    have h2 := (D.vert_origin k).trans (mem_star.1 hk)
    rcases ha.vert_eq_iff.1 h2 with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (h ▸ (D.val.toBase.vert_inv ha.1).symm) hβ
    · exact absurd (h ▸ rfl) hβ
  have h2 : 1 < (star G (D.val.toBase.vert x) \ Q).card := by
    have := card_sdiff_add_card_eq_card hQ
    have h5 : (star G (D.val.toBase.vert x)).card = G.valence (D.val.toBase.vert x) := rfl
    lia
  obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 h2
  rw [mem_sdiff] at hc hd
  have hinj : ∀ {k l : H}, (D.val.toBase.half.symm k : D.val.K) = D.val.toBase.half.symm l →
      k = l := fun h => D.val.toBase.half.symm.injective (Subtype.ext h)
  exact D.exists_cuts (fun k hk => h1 k (hQ hk)) hQ2.ge (fun h => hcd (hinj h)) (h1 c hc.1)
    (h1 d hd.1) (fun k hk h => hc.2 (hinj h ▸ hk)) fun k hk h => hd.2 (hinj h ▸ hk)

/-- A divisor whose edge is over `β` of genus `0` separates some set of half-edges at `β`. -/
theorem exists_cuts_self (D : Divisor G) {a : D.val.K} (ha : D.val.toBase.IsHalf a) {β : S}
    (hβ : D.val.toBase.vert (D.val.graph.origin a) = β) (h0 : G.genus β = 0) :
    ∃ T ⊆ star G β, D.Cuts β T := by
  classical
  refine ⟨univ.filter fun k => D.val.graph.origin (D.val.toBase.half.symm k) =
    D.val.graph.origin a, fun k hk => ?_, a, ha.1, fun h => ?_, hβ, fun k => by simp⟩
  · rw [mem_star, ← D.vert_origin, (mem_filter.1 hk).2, hβ]
  · have := ha.genus_loop h
    rw [hβ] at this
    lia

theorem Cuts.subset {D : Divisor G} {β : S} {T : Finset H} (hD : D.Cuts β T) : T ⊆ star G β := by
  obtain ⟨a, -, -, hv, hT⟩ := hD
  intro k hk
  rw [mem_star, ← D.vert_origin, (hT k).2 hk, hv]

theorem Cuts.compl [DecidableEq H] {D : Divisor G} {β : S} {T : Finset H} (hD : D.Cuts β T) :
    D.Cuts β (star G β \ T) := by
  obtain ⟨a, ha, hne, hv, hT⟩ := hD
  have ha := D.isHalf ha
  refine ⟨D.val.graph.inv a, ha.inv.1, ?_, (D.val.toBase.vert_inv ha.1).trans hv, fun k => ?_⟩
  · rw [WeightedGraph.inv_inv]
    exact hne.symm
  · rw [mem_sdiff, mem_star, ← hT]
    constructor
    · intro h
      refine ⟨?_, fun h1 => hne (h1.symm.trans h)⟩
      rw [← D.vert_origin, h, D.val.toBase.vert_inv ha.1, hv]
    · rintro ⟨h1, h2⟩
      exact (D.origin_of_vert ha (h1.trans hv.symm)).resolve_left h2

/-- A divisor which separates `P` at `β` meets one which separates `R` at `β`, when `P` and `R` are
disjoint and do not cover the half-edges at `β`. -/
theorem Cuts.exists_meets {D : Divisor G} {β : S} {P R : Finset H} (hD : D.Cuts β P)
    (hR : R ⊆ star G β) (hPR : Disjoint P R) (h2 : 2 ≤ R.card) {i : H} (hi : i ∈ star G β)
    (hiP : i ∉ P) (hiR : i ∉ R) : ∃ D' : Divisor G, D.val.Meets D'.val ∧ D'.Cuts β R := by
  obtain ⟨a, ha, hne, hv, hT⟩ := hD
  have ha := D.isHalf ha
  have h1 : ∀ k ∈ star G β, k ∉ P →
      D.val.graph.origin (D.val.toBase.half.symm k) = D.val.graph.origin (D.val.graph.inv a) :=
    fun k hk hkP => (D.origin_of_vert ha ((mem_star.1 hk).trans hv.symm)).resolve_left
      fun h => hkP ((hT k).1 h)
  have h3 : ∀ k : H, (D.val.toBase.half.symm k : D.val.K) ≠ D.val.graph.inv a := fun k h =>
    (D.val.toBase.half.symm k).property (h ▸ ha.inv.1)
  have h4 : D.val.toBase.vert (D.val.graph.origin (D.val.graph.inv a)) = β :=
    (D.val.toBase.vert_inv ha.1).trans hv
  rw [← h4]
  exact D.exists_cuts (fun k hk => h1 k (hR hk) (disjoint_right.1 hPR hk)) h2 (h3 i)
    (h1 i hi hiP) rfl (fun k hk h => hiR
      (D.val.toBase.half.symm.injective (Subtype.ext h) ▸ hk)) fun k _ => h3 k

/-- From a divisor whose edge is over a vertex `β` of genus `0` and total weight at least `5`, one
can reach a divisor which separates a given pair of half-edges at `β`. -/
theorem exists_joined_cuts_self (D : Divisor G) {a : D.val.K} (ha : D.val.toBase.IsHalf a) {β : S}
    (hβ : D.val.toBase.vert (D.val.graph.origin a) = β) (h0 : G.genus β = 0)
    (h5 : 5 ≤ G.valence β) {Q : Finset H} (hQ : Q ⊆ star G β) (hQ2 : Q.card = 2) :
    ∃ D' : Divisor G, D.Joined D' ∧ D'.Cuts β Q := by
  classical
  have hcard : 5 ≤ (star G β).card := h5
  have hstep : ∀ (D : Divisor G) (P R : Finset H), D.Cuts β P → Disjoint P R → P.card = 2 →
      R ⊆ star G β → R.card = 2 → ∃ D' : Divisor G, D.val.Meets D'.val ∧ D'.Cuts β R := by
    intro D P R hD hPR hP hRs hR
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (s := P ∪ R) (t := star G β)
      (by rw [card_union_of_disjoint hPR]; lia)
    rw [mem_union, not_or] at hi'
    exact hD.exists_meets hRs hPR hR.ge hi hi'.1 hi'.2
  obtain ⟨D₁, P, hD₁, hPs, hP, hD₁P⟩ : ∃ (D₁ : Divisor G) (P : Finset H),
      D.val.Meets D₁.val ∧ P ⊆ star G β ∧ P.card = 2 ∧ D₁.Cuts β P := by
    obtain ⟨T, hTs, hT, hT3⟩ : ∃ T ⊆ star G β, D.Cuts β T ∧ 3 ≤ (star G β \ T).card := by
      obtain ⟨T, hTs, hT⟩ := D.exists_cuts_self ha hβ h0
      have h1 := card_sdiff_add_card_eq_card hTs
      by_cases h2 : 3 ≤ (star G β \ T).card
      · exact ⟨T, hTs, hT, h2⟩
      · refine ⟨_, sdiff_subset, hT.compl, ?_⟩
        rw [Finset.sdiff_sdiff_eq_self hTs]
        lia
    obtain ⟨P, hP, hP2⟩ := exists_subset_card_eq (n := 2) (s := star G β \ T) (by lia)
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (s := P) (t := star G β \ T) (by lia)
    rw [mem_sdiff] at hi
    obtain ⟨D₁, h1, h2⟩ := hT.exists_meets (hP.trans sdiff_subset)
      (disjoint_right.2 fun i h => (mem_sdiff.1 (hP h)).2) hP2.ge hi.1 hi.2 hi'
    exact ⟨D₁, P, h1, hP.trans sdiff_subset, hP2, h2⟩
  by_cases hPQ : Disjoint P Q
  · obtain ⟨D₂, h1, h2⟩ := hstep D₁ P Q hD₁P hPQ hP hQ hQ2
    exact ⟨D₂, (joined_of_meets hD₁).trans (joined_of_meets h1), h2⟩
  · have h1 : (P ∪ Q).card ≤ 3 := by
      have h2 := card_union_add_card_inter P Q
      have h3 : 0 < (P ∩ Q).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 hPQ)
      lia
    have h2 := card_sdiff_add_card_eq_card (union_subset hPs hQ)
    obtain ⟨R, hR, hR2⟩ := exists_subset_card_eq (n := 2) (s := star G β \ (P ∪ Q)) (by lia)
    have hRs := hR.trans sdiff_subset
    have h3 : ∀ i ∈ R, i ∉ P ∧ i ∉ Q := fun i hi => by
      have := (mem_sdiff.1 (hR hi)).2
      rwa [mem_union, not_or] at this
    obtain ⟨D₂, h4, h5⟩ := hstep D₁ P R hD₁P (disjoint_right.2 fun i hi => (h3 i hi).1) hP hRs hR2
    obtain ⟨D₃, h6, h7⟩ := hstep D₂ R Q h5 (disjoint_left.2 fun i hi => (h3 i hi).2) hR2 hQ hQ2
    exact ⟨D₃, ((joined_of_meets hD₁).trans (joined_of_meets h4)).trans (joined_of_meets h6), h7⟩

/-! ### The theorem -/

variable [Fintype S]

/-- If the modular dimension is at least `2`, one can reach from any divisor one which separates a
given pair of half-edges at a given vertex of genus `0` and total weight at least `4`. This lemma is
ours. If the edge is over this vertex and its total weight is `4`, one goes through another vertex
of positive modular dimension, as in the first case of p. 72. -/
theorem exists_joined_cuts (hdim : 2 ≤ G.modularDim) (D : Divisor G) {β : S}
    (h0 : G.genus β = 0) (h4 : 4 ≤ G.valence β) {Q : Finset H} (hQ : Q ⊆ star G β)
    (hQ2 : Q.card = 2) : ∃ D' : Divisor G, D.Joined D' ∧ D'.Cuts β Q := by
  classical
  obtain ⟨a, ha⟩ := D.exists_isHalf
  by_cases hβ : D.val.toBase.vert (D.val.graph.origin a) = β
  · by_cases h5 : 5 ≤ G.valence β
    · exact D.exists_joined_cuts_self ha hβ h0 h5 hQ hQ2
    · -- another vertex of positive modular dimension
      obtain ⟨γ, hγ, h6⟩ : ∃ γ, γ ≠ β ∧ 0 < 3 * ((G.genus γ : ℤ) - 1) + G.valence γ := by
        by_contra! h
        have h6 := add_sum_erase univ (fun γ => 3 * ((G.genus γ : ℤ) - 1) + G.valence γ)
          (mem_univ β)
        have h7 := sum_nonpos fun γ (hγ : γ ∈ univ.erase β) => h γ (mem_erase.1 hγ).1
        rw [modularDim, ← h6, h0] at hdim
        lia
      -- a divisor whose edge is over this vertex
      obtain ⟨D₁, h7, b, hb, hbγ⟩ : ∃ D₁ : Divisor G, D.val.Meets D₁.val ∧
          ∃ b, D₁.val.toBase.IsHalf b ∧ D₁.val.toBase.vert (D₁.val.graph.origin b) = γ := by
        rcases Nat.eq_zero_or_pos (G.genus γ) with h8 | h8
        · obtain ⟨R, hR, hR2⟩ := exists_subset_card_eq (n := 2) (s := star G γ) (by
            change 2 ≤ G.valence γ
            lia)
          obtain ⟨D₁, h9, b, hb, -, hbγ, -⟩ := D.exists_cuts_of_ne ha (β := γ)
            (fun h => hγ (h.symm.trans hβ)) (by lia) hR hR2
          exact ⟨D₁, h9, b, D₁.isHalf hb, hbγ⟩
        · obtain ⟨D₁, h9, b, hb, -, hbγ⟩ := D.exists_loopAt h8
          exact ⟨D₁, h9, b, D₁.isHalf hb, hbγ⟩
      obtain ⟨D₂, h8, h9⟩ := D₁.exists_cuts_of_ne hb (fun h => hγ (hbγ.symm.trans h)) h4 hQ hQ2
      exact ⟨D₂, (joined_of_meets h7).trans (joined_of_meets h8), h9⟩
  · obtain ⟨D₁, h1, h2⟩ := D.exists_cuts_of_ne ha hβ h4 hQ hQ2
    exact ⟨D₁, joined_of_meets h1, h2⟩

/-- `M̂_G` has a divisor at infinity if and only if the modular dimension is positive. P. 72 uses
that the boundary is not empty when the dimension is `≥ 1`, for the factor of one vertex; the
converse is ours. -/
@[montpellier "147, 72"]
theorem nonempty_iff (hG : G.IsMD) : Nonempty (Divisor G) ↔ 0 < G.modularDim := by
  classical
  constructor
  · rintro ⟨D⟩
    have h1 := D.val.toBase.modularDim_eq_add D.val.isMD.connected
    have h2 := D.val.isMD.stable.modularDim_nonneg
    rw [D.property] at h1
    lia
  · intro h
    obtain ⟨β, hβ⟩ : ∃ β, 0 < 3 * ((G.genus β : ℤ) - 1) + G.valence β := by
      by_contra! h1
      have := sum_nonpos fun β (_ : β ∈ univ) => h1 β
      rw [modularDim] at h
      lia
    rcases Nat.eq_zero_or_pos (G.genus β) with h0 | h0
    · have h4 : 4 ≤ (star G β).card := by
        change 4 ≤ G.valence β
        lia
      obtain ⟨Q, hQ, hQ2⟩ := exists_subset_card_eq (n := 2) (s := star G β) (by lia)
      have h5 := card_sdiff_add_card_eq_card hQ
      have hMD : (G.splitVertex β Q).IsMD := by
        refine hG.splitVertex (hQ2.ge.trans (card_le_card fun k hk =>
          mem_filter.2 ⟨mem_univ _, mem_star.1 (hQ hk), hk⟩)) (le_add_left
          ((by lia : 2 ≤ (star G β \ Q).card).trans (card_le_card fun k hk => ?_)))
        rw [mem_sdiff, mem_star] at hk
        exact mem_filter.2 ⟨mem_univ _, hk⟩
      exact ⟨⟨{ V := Option S, K := H ⊕ Bool, graph := G.splitVertex β Q, isMD := hMD
                toBase := splitVertexGenerisation β Q }, card_singleton _⟩⟩
    · exact ⟨⟨{ V := S, K := H ⊕ Bool, graph := G.addLoop β, isMD := hG.addLoop h0
                toBase := addLoopGenerisation β h0 }, card_singleton _⟩⟩

/-- P. 71, combinatorial version: if the modular dimension of the MD-graph `G` is at least `2`, any
two divisors at infinity of `M̂_G` can be joined by a chain of divisors, two consecutive ones having
a common specialisation. -/
@[montpellier "147, 71–74"]
theorem joined (hdim : 2 ≤ G.modularDim) (D D' : Divisor G) : D.Joined D' := by
  obtain ⟨β, hβ⟩ : ∃ β, 0 < 3 * ((G.genus β : ℤ) - 1) + G.valence β := by
    by_contra! h
    have := sum_nonpos fun β (_ : β ∈ univ) => h β
    rw [modularDim] at hdim
    lia
  rcases Nat.eq_zero_or_pos (G.genus β) with h0 | h0
  · have h4 : 4 ≤ G.valence β := by lia
    obtain ⟨Q, hQ, hQ2⟩ := exists_subset_card_eq (n := 2) (s := star G β) (by
      change 2 ≤ G.valence β
      lia)
    obtain ⟨D₁, h1, h2⟩ := D.exists_joined_cuts hdim h0 h4 hQ hQ2
    obtain ⟨D₂, h3, h5⟩ := D'.exists_joined_cuts hdim h0 h4 hQ hQ2
    exact (h1.trans (joined_of_meets ⟨D₁.val, h2.specialises h0 h2, h2.specialises h0 h5⟩)).trans
      h3.symm
  · obtain ⟨D₁, h1, h2⟩ := D.exists_loopAt h0
    obtain ⟨D₂, h3, h5⟩ := D'.exists_loopAt h0
    exact ((joined_of_meets h1).trans (joined_of_meets
      ⟨D₁.val, h2.specialises h2, h2.specialises h5⟩)).trans (joined_of_meets h3.symm)

end Star

end Specialisation.Divisor

/-! ### All the strata at infinity -/

/-- The combinatorial types of the strata at infinity of `M̂_G`: the specialisations of `G` with at
least one more edge. -/
def Specialisation.Stratum {S : Type u} {H : Type v} (G : WeightedGraph S H) :
    Type (max (u + 1) (v + 1)) :=
  {E : Specialisation G // E.toBase.contracted.Nonempty}

namespace Specialisation.Stratum

variable {S : Type u} {H : Type v} {G : WeightedGraph S H}

/-- Two strata which can be joined by a chain in which, of two consecutive strata, one is in the
closure of the other. -/
def Joined (E E' : Stratum G) : Prop :=
  Relation.EqvGen (fun E E' : Stratum G => E.val.Specialises E'.val) E E'

/-- A divisor is a stratum at infinity. -/
def ofDivisor (D : Divisor G) : Stratum G := ⟨D.val, card_pos.1 (by rw [D.property]; exact one_pos)⟩

/-- Every stratum at infinity is in the closure of a divisor at infinity. -/
theorem exists_divisor [Finite H] (E : Stratum G) :
    ∃ D : Divisor G, E.val.Specialises D.val := by
  classical
  obtain ⟨e, he⟩ := E.property
  obtain ⟨D, p, hp, hpC⟩ := E.val.exists_contract (erase_subset e _)
  have h1 := hp.card_contracted
  have h2 := card_erase_add_one he
  rw [hpC] at h1
  exact ⟨⟨D, by lia⟩, p, hp⟩

/-- P. 71, combinatorial version: if the modular dimension of the MD-graph `G` is at least `2`, the
ordered set of the strata at infinity of `M̂_G` is connected. -/
@[montpellier "147, 71–74"]
theorem joined [Fintype S] [Fintype H] [DecidableEq S] (hdim : 2 ≤ G.modularDim)
    (E E' : Stratum G) : E.Joined E' := by
  obtain ⟨D, hD⟩ := E.exists_divisor
  obtain ⟨D', hD'⟩ := E'.exists_divisor
  have key : ∀ D₁ D₂ : Divisor G, D₁.Joined D₂ → (ofDivisor D₁).Joined (ofDivisor D₂) := by
    intro D₁ D₂ h
    induction h with
    | refl => exact .refl _
    | @tail D₂ D₃ _ h ih =>
      obtain ⟨F, h1, h2⟩ := h
      obtain ⟨p, hp⟩ := id h1
      let F' : Stratum G := ⟨F, card_pos.1 (by
        have := hp.card_contracted
        rw [D₂.property] at this
        lia)⟩
      have h3 : F'.Joined (ofDivisor D₂) := .rel _ _ h1
      have h4 : F'.Joined (ofDivisor D₃) := .rel _ _ h2
      exact (Relation.EqvGen.trans _ _ _ ih h3.symm).trans _ _ _ h4
  have h1 : E.Joined (ofDivisor D) := .rel _ _ hD
  have h2 : E'.Joined (ofDivisor D') := .rel _ _ hD'
  exact (h1.trans _ _ _ (key D D' (Divisor.joined hdim D D'))).trans _ _ _ (h2.symm)

end Specialisation.Stratum

end Grothendieck.Folder147
