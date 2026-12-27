/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# Hessler, hexagon:2612.07760: the axioms on one object, and the localisation morphisms of `BG`

*Reading Grothendieck's Buffalo Lectures on Topoi*, J. Hessler, hexagon:2612.07760, version 1
(25 December 2026, https://hexagonmath.org/2612.07760v1), a commentary on the lectures on topoi
of 1973 (`Buffalo/`); its author says that it is not refereed. Section 7.3 lists five points on
which it departs from the lectures. This file checks two of them. What the lecturer says is taken
from the commentary, not from the recordings.

## Theorem 6.9, on topologies

The classifying topos of an object is the topos of functors `FinSet → Set`, the presheaves on
`FinSetᵒᵖ`, and its subtopoi are the topologies on `FinSetᵒᵖ` (SGA 4). A finite set `A` satisfies
the axioms given by a topology `J` if every map `B → A` belongs to every covering sieve of `B`
(`IsModel`).

* `mem_iff_sizes`: a topology on `FinSetᵒᵖ` is determined by the sizes of the finite sets that
  satisfy its axioms. The commentary deduces this from Deligne's theorem on the points of coherent
  topoi; the proof here is direct, by induction on the number of elements.
* `topologyEquiv`: the topologies correspond to the sets of natural numbers that contain with `n`
  all `m` with `1 ≤ m ≤ n`; `le_iff_sizes_subset`: a finer topology has fewer sizes.
* `isClosedDown_iff`: these sets are `∅`, `{0}`, `{1, …, n}` and `{0, …, n}` for `n ≥ 1`, `ℕ*`
  and `ℕ`, the list of Theorem 6.9. Hence there are infinitely many (`infinite_topologies`).

## Section 3.12

* `injective_of_localization`: if the morphism `BG' → BG` given by a homomorphism `φ : G' → G` is
  a localisation morphism, then `φ` is injective. The proof here is not the one of the commentary,
  which uses the automorphisms of points: the left adjoint of a localisation functor is faithful,
  so the unit of the adjunction is a monomorphism.

## Not formalised

That the functors `FinSet → Set` classify objects, that subtopoi are topologies, the infinite
models (the commentary's points are all sets, here only the finite ones), and the converse in
section 3.12 (Proposition 3.29: for a subgroup `H` of `G`, `BG/(G/H) ≃ BH`).
-/

@[expose] public section

namespace Literature.Hessler2612_07760

open CategoryTheory Limits Opposite

universe u

/-! ### Theorem 6.9, on topologies -/

section Topologies

/-- The finite set `A` satisfies the axioms defined by the topology `J` on `FinSetᵒᵖ`: for every
covering sieve `S` of `B`, every map `B → A` belongs to `S`. (The functor `F ↦ F(A)` on the
functors `FinSet → Set` then sends the inclusion of `S` in the representable functor of `B` to a
bijection.) -/
def IsModel (J : GrothendieckTopology FintypeCat.{0}ᵒᵖ) (A : FintypeCat.{0}) : Prop :=
  ∀ (B : FintypeCat.{0}) (S : Sieve (op B)), S ∈ J (op B) → ∀ g : B ⟶ A, S g.op

/-- The set of the sizes of the finite sets that satisfy the axioms defined by `J`. -/
def sizes (J : GrothendieckTopology FintypeCat.{0}ᵒᵖ) : Set ℕ :=
  {n | IsModel J (FintypeCat.of (Fin n))}

variable {J : GrothendieckTopology FintypeCat.{0}ᵒᵖ} {A B C : FintypeCat.{0}}

theorem IsModel.of_retract (hA : IsModel J A) (i : C ⟶ A) (r : A ⟶ C) (h : i ≫ r = 𝟙 C) :
    IsModel J C := by
  intro B S hS g
  have h1 := S.downward_closed (hA B S hS (g ≫ i)) r.op
  rwa [← op_comp, Category.assoc, h, Category.comp_id] at h1

theorem exists_retraction [Nonempty C] (i : C ⟶ A) (hi : Function.Injective i) :
    ∃ r : A ⟶ C, i ≫ r = 𝟙 C :=
  ⟨FintypeCat.homMk (Function.invFun i), by
    ext x; exact Function.leftInverse_invFun hi x⟩

theorem isModel_iff_mem_sizes : IsModel J A ↔ Nat.card A ∈ sizes J := by
  let e : A ≅ FintypeCat.of (Fin (Nat.card A)) :=
    FintypeCat.equivEquivIso (Finite.equivFin A)
  exact ⟨fun h => h.of_retract e.inv e.hom e.inv_hom_id,
    fun h => h.of_retract e.hom e.inv e.hom_inv_id⟩

theorem pullback_forall {S : Sieve (op B)} (hS : ∀ A, IsModel J A → ∀ g : B ⟶ A, S g.op)
    (h : B ⟶ C) : ∀ A, IsModel J A → ∀ g : C ⟶ A, (S.pullback h.op) g.op := fun A hA g => by
  rw [Sieve.pullback_apply, ← op_comp]
  exact hS A hA _

/-- If `B` does not satisfy the axioms, it has a covering sieve that does not contain the
identity. -/
theorem exists_proper_cover (hB : ¬ IsModel J B) : ∃ T ∈ J (op B), ¬ T (𝟙 (op B)) := by
  simp only [IsModel, not_forall] at hB
  obtain ⟨B', T, hT, g, hg⟩ := hB
  refine ⟨T.pullback g.op, J.pullback_stable _ hT, fun h => hg ?_⟩
  rwa [Sieve.pullback_apply, Category.id_comp] at h

theorem mem_of_nonempty (n : ℕ) : ∀ (B : FintypeCat.{0}), Nat.card B = n → Nonempty B →
    ∀ S : Sieve (op B), (∀ A, IsModel J A → ∀ g : B ⟶ A, S g.op) → S ∈ J (op B) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hBn hne S hS
    by_cases hB : IsModel J B
    · have : S = ⊤ := Sieve.id_mem_iff_eq_top.1 (hS B hB (𝟙 B))
      rw [this]
      exact J.top_mem _
    · obtain ⟨T, hT, hT1⟩ := exists_proper_cover hB
      refine J.transitive hT S ?_
      rintro ⟨Y⟩ f hf
      -- factor `B → Y` as a surjection onto `I` followed by an injection
      let h : B ⟶ Y := f.unop
      let I : FintypeCat.{0} := FintypeCat.of (Set.range h)
      let q : B ⟶ I := FintypeCat.homMk (Set.rangeFactorization h)
      let i : I ⟶ Y := FintypeCat.homMk Subtype.val
      have hqi : q ≫ i = h := rfl
      have hI : Nonempty I := ⟨q hne.some⟩
      obtain ⟨r, hr⟩ := exists_retraction i Subtype.val_injective
      have hq : T q.op := by
        have h1 := T.downward_closed hf r.op
        have h2 : r.op ≫ f = q.op := by
          change r.op ≫ h.op = q.op
          rw [← hqi, op_comp, ← Category.assoc, ← op_comp, hr]
          exact Category.id_comp _
        rwa [h2] at h1
      have hcard : Nat.card I < n := by
        rw [← hBn]
        have hsurj : Function.Surjective q := Set.rangeFactorization_surjective
        refine lt_of_le_of_ne (Nat.card_le_card_of_surjective q hsurj) fun heq => ?_
        have hinj : Function.Injective q :=
          ((Nat.bijective_iff_surjective_and_card q).2 ⟨hsurj, heq.symm⟩).1
        obtain ⟨r', hr'⟩ := exists_retraction q hinj
        apply hT1
        have h1 := T.downward_closed hq r'.op
        rwa [← op_comp, hr'] at h1
      have h3 := ih _ hcard I rfl hI (S.pullback q.op) (pullback_forall hS q)
      have h4 : S.pullback f = (S.pullback q.op).pullback i.op := by
        rw [← Sieve.pullback_comp, ← op_comp, hqi]
        rfl
      rw [h4]
      exact J.pullback_stable _ h3

/-- A topology on `FinSetᵒᵖ` is determined by the finite sets that satisfy its axioms. This is
the place where the commentary uses Deligne's theorem on the points of coherent topoi; the proof
here is direct. -/
theorem mem_iff_forall_isModel (S : Sieve (op B)) :
    S ∈ J (op B) ↔ ∀ A, IsModel J A → ∀ g : B ⟶ A, S g.op := by
  refine ⟨fun hS A hA => hA B S hS, fun hS => ?_⟩
  rcases isEmpty_or_nonempty B with hB0 | hB0
  · by_cases hB : IsModel J B
    · have : S = ⊤ := Sieve.id_mem_iff_eq_top.1 (hS B hB (𝟙 B))
      rw [this]
      exact J.top_mem _
    · obtain ⟨T, hT, hT1⟩ := exists_proper_cover hB
      refine J.transitive hT S ?_
      rintro ⟨Y⟩ f hf
      have hY : Nonempty Y := by
        by_contra hY
        rw [not_nonempty_iff] at hY
        apply hT1
        have h1 := T.downward_closed hf (FintypeCat.homMk (fun y : Y => hY.elim y) : Y ⟶ B).op
        convert h1
        exact Quiver.Hom.unop_inj (by ext x; exact hB0.elim x)
      exact mem_of_nonempty _ Y rfl hY _ (pullback_forall hS f.unop)
  · exact mem_of_nonempty _ B rfl hB0 S hS

theorem mem_iff_sizes (S : Sieve (op B)) :
    S ∈ J (op B) ↔ ∀ n ∈ sizes J, ∀ g : B ⟶ FintypeCat.of (Fin n), S g.op := by
  rw [mem_iff_forall_isModel]
  refine ⟨fun h n hn g => h _ hn g, fun h A hA g => ?_⟩
  let e : A ≅ FintypeCat.of (Fin (Nat.card A)) :=
    FintypeCat.equivEquivIso (Finite.equivFin A)
  have h1 := S.downward_closed (h _ (isModel_iff_mem_sizes.1 hA) (g ≫ e.hom)) e.inv.op
  rwa [← op_comp, Category.assoc, e.hom_inv_id, Category.comp_id] at h1

/-- The sets of natural numbers that contain with `n` all `m` with `1 ≤ m ≤ n`. -/
def IsClosedDown (N : Set ℕ) : Prop := ∀ n ∈ N, ∀ m, 1 ≤ m → m ≤ n → m ∈ N

theorem isClosedDown_sizes (J : GrothendieckTopology FintypeCat.{0}ᵒᵖ) :
    IsClosedDown (sizes J) := by
  intro n hn m hm hmn
  have : Nonempty (FintypeCat.of (Fin m)) := ⟨(⟨0, hm⟩ : Fin m)⟩
  let i : FintypeCat.of (Fin m) ⟶ FintypeCat.of (Fin n) := FintypeCat.homMk (Fin.castLE hmn)
  obtain ⟨r, hr⟩ := exists_retraction i (Fin.castLE_injective hmn)
  exact IsModel.of_retract hn i r hr

/-- The topology whose axioms are those satisfied by the finite sets with a number of elements
in `N`. -/
def ofSizes (N : Set ℕ) : GrothendieckTopology FintypeCat.{0}ᵒᵖ where
  sieves X := {S | ∀ n ∈ N, ∀ g : X.unop ⟶ FintypeCat.of (Fin n), S g.op}
  top_mem' _ _ _ _ := trivial
  pullback_stable' _ _ _ f hS n hn g := hS n hn (f.unop ≫ g)
  transitive' X S hS R hR n hn g := by
    have h1 := hR (hS n hn g) n hn (𝟙 _)
    rw [Sieve.pullback_apply] at h1
    simpa using h1

theorem sizes_ofSizes {N : Set ℕ} (hN : IsClosedDown N) : sizes (ofSizes N) = N := by
  ext m
  constructor
  · intro hm
    let S : Sieve (op (FintypeCat.of (Fin m))) :=
      { arrows := fun Y f => ∃ n ∈ N, ∃ (a : FintypeCat.of (Fin m) ⟶ FintypeCat.of (Fin n))
          (b : FintypeCat.of (Fin n) ⟶ Y.unop), f.unop = a ≫ b
        downward_closed := by
          rintro Y Z f ⟨n, hn, a, b, hf⟩ g
          exact ⟨n, hn, a, b ≫ g.unop, by rw [unop_comp, hf, Category.assoc]⟩ }
    obtain ⟨n, hn, a, b, hab⟩ := hm _ S (fun n hn g => ⟨n, hn, g, 𝟙 _, by simp⟩) (𝟙 _)
    have hli : Function.LeftInverse b a := fun x => by
      have := congrArg (fun k : FintypeCat.of (Fin m) ⟶ FintypeCat.of (Fin m) => k x) hab
      exact this.symm
    have hmn : m ≤ n := by
      simpa using Nat.card_le_card_of_injective (α := Fin m) (β := Fin n) a hli.injective
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact hn
      · exact (b (⟨0, hn0⟩ : Fin n) : Fin 0).elim0
    · exact hN n hn m hm0 hmn
  · intro hm B S hS g
    exact hS m hm g

/-- **Theorem 6.9, on topologies.** The topologies on `FinSetᵒᵖ` correspond to the sets of
natural numbers that contain with `n` all `m` with `1 ≤ m ≤ n`: to a topology belongs the set of
the sizes of the finite sets that satisfy its axioms. -/
def topologyEquiv : GrothendieckTopology FintypeCat.{0}ᵒᵖ ≃ {N : Set ℕ // IsClosedDown N} where
  toFun J := ⟨sizes J, isClosedDown_sizes J⟩
  invFun N := ofSizes N.val
  left_inv J := by
    ext ⟨B⟩ S
    exact (mem_iff_sizes S).symm
  right_inv N := Subtype.ext (sizes_ofSizes N.property)

/-- A finer topology (a smaller subtopos) has fewer models. -/
theorem le_iff_sizes_subset (J J' : GrothendieckTopology FintypeCat.{0}ᵒᵖ) :
    J ≤ J' ↔ sizes J' ⊆ sizes J := by
  constructor
  · intro h n hn B S hS g
    exact hn B S (h _ hS) g
  · rintro h ⟨B⟩ S hS
    exact (mem_iff_sizes S).2 fun n hn g => (mem_iff_sizes S).1 hS n (h hn) g

/-- The list of Theorem 6.9: `∅`, `{0}`, `{1, …, n}` and `{0, …, n}` for `n ≥ 1`, `ℕ*`, `ℕ`. -/
theorem isClosedDown_iff (N : Set ℕ) :
    IsClosedDown N ↔ N = ∅ ∨ N = {0} ∨ (∃ n, 1 ≤ n ∧ N = Set.Icc 1 n) ∨
      (∃ n, 1 ≤ n ∧ N = Set.Iic n) ∨ N = Set.Ici 1 ∨ N = Set.univ := by
  constructor
  · intro h
    by_cases hb : BddAbove N
    · rcases N.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · have hmem := Nat.sSup_mem hne hb
        have hle : ∀ m ∈ N, m ≤ sSup N := fun m hm => le_csSup hb hm
        rcases Nat.eq_zero_or_pos (sSup N) with h0 | h0
        · refine Or.inr (Or.inl (Set.eq_singleton_iff_unique_mem.2
            ⟨h0 ▸ hmem, fun m hm => ?_⟩))
          have := hle m hm
          omega
        · by_cases hz : 0 ∈ N
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sSup N, h0, ?_⟩)))
            ext m
            refine ⟨hle m, fun hm => ?_⟩
            rcases Nat.eq_zero_or_pos m with rfl | hm0
            · exact hz
            · exact h _ hmem m hm0 hm
          · refine Or.inr (Or.inr (Or.inl ⟨sSup N, h0, ?_⟩))
            ext m
            refine ⟨fun hm => ⟨Nat.pos_of_ne_zero fun h' => hz (h' ▸ hm), hle m hm⟩,
              fun hm => h _ hmem m hm.1 hm.2⟩
    · have hall : ∀ m, 1 ≤ m → m ∈ N := by
        intro m hm
        rw [not_bddAbove_iff] at hb
        obtain ⟨n, hn, hmn⟩ := hb m
        exact h n hn m hm hmn.le
      by_cases hz : 0 ∈ N
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.eq_univ_of_forall fun m => ?_)))))
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact hz
        · exact hall m hm0
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
        ext m
        exact ⟨fun hm => Nat.pos_of_ne_zero fun h' => hz (h' ▸ hm), hall m⟩
  · rintro (rfl | rfl | ⟨n, -, rfl⟩ | ⟨n, -, rfl⟩ | rfl | rfl) k hk m hm hmk
    · exact hk
    · simp only [Set.mem_singleton_iff] at hk ⊢
      omega
    · exact ⟨hm, hmk.trans hk.2⟩
    · exact hmk.trans hk
    · exact hm
    · trivial

/-- There are infinitely many topologies on `FinSetᵒᵖ`. -/
theorem infinite_topologies : Infinite (GrothendieckTopology FintypeCat.{0}ᵒᵖ) := by
  refine Infinite.of_injective (fun n : ℕ => ofSizes (Set.Iic n)) fun n n' h => ?_
  have hc : ∀ k, IsClosedDown (Set.Iic k) := fun k m hm l _ hl => hl.trans hm
  have h1 := congrArg sizes h
  simp only [sizes_ofSizes (hc _)] at h1
  exact Set.Iic_injective h1

end Topologies

/-! ### § 3.12: `BG' → BG` for a homomorphism that is not injective -/

/-- **§ 3.12 of the commentary, one direction.** Let `φ : G' → G` be a homomorphism of groups. If
the morphism `BG' → BG` is a localisation morphism, that is, if there are a `G`-set `X` and an
equivalence `BG/X ≃ BG'` that carries `Y ↦ Y × X` to the restriction along `φ`, then `φ` is
injective. -/
theorem injective_of_localization {G G' : Type u} [Group G] [Group G'] (φ : G' →* G)
    (X : Action (Type u) G) (e : Over X ≌ Action (Type u) G')
    (i : Over.star X ⋙ e.functor ≅ Action.res (Type u) φ) : Function.Injective φ := by
  let adj : e.inverse ⋙ Over.forget X ⊣ Action.res (Type u) φ :=
    (e.symm.toAdjunction.comp (Over.forgetAdjStar X)).ofNatIsoRight i
  rw [injective_iff_map_eq_one]
  intro k hk
  let R := Action.leftRegular G'
  have hmono : Mono (adj.unit.app R) := inferInstance
  have hinj : Function.Injective (adj.unit.app R).hom :=
    (mono_iff_injective _).1 ((Action.forget (Type u) G').map_mono (adj.unit.app R))
  apply hinj
  -- `k` acts trivially on every restriction along `φ`
  have h1 := ConcreteCategory.congr_hom ((adj.unit.app R).comm k) (1 : G')
  have h2 : R.ρ k (1 : G') = k := mul_one k
  have h3 : ((Action.res (Type u) φ).obj ((e.inverse ⋙ Over.forget X).obj R)).ρ k = 1 := by
    change ((e.inverse ⋙ Over.forget X).obj R).ρ (φ k) = 1
    rw [hk, map_one]
  change (adj.unit.app R).hom (R.ρ k (1 : G')) = _ at h1
  rw [h2] at h1
  refine h1.trans ?_
  change ((Action.res (Type u) φ).obj ((e.inverse ⋙ Over.forget X).obj R)).ρ k _ = _
  rw [h3]
  rfl

end Literature.Hessler2612_07760
