/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Lines
public import Grothendieck.Combinatorics.Folder74Symmetries
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Grothendieck.Attr

/-!
# Folder 74: bases and pavés of the cubic graph (pages 25, 28, 62–63, 66)

The cubic graph of folder 74 is the graph of the twenty-seven lines, `Folder69.C` on `Fin 27`,
two lines linked when they meet. A *triad* is three pairwise non-linked lines; a *base*
(« hexaplet », p. 46) six pairwise non-linked lines; a *pavé* (« bitriangle ») nine lines on which
the graph is the pavé `3 × 3` (`Folder74.rook`: two cells linked when they share a row or a
column).

## Main results

* (p. 28, Prop.) every triad lies in exactly two bases (`page28_two_bases`);
* (p. 28) there are `72` bases (`card_bases`);
* (p. 63, (20)) a triad `τ` lies in exactly one pavé, formed of `τ` and the six lines linked to
  exactly two lines of `τ` (`page63`); `Folder74Lines.page64_hbar` shows these six form a
  hexagon;
* (pp. 25, 62, 66) there are `120` pavés (`card_paves`).

## Implementation notes

The automorphisms of the graph are transitive on triads (`triad_transitive`, from the
transitivity on ordered skew pairs and the orbits of row 3° of folder 69, p. 61), so the
statements about one triad are checked by the kernel on `τ₀ = {a₀, a₁, a₂}` only and moved by
automorphisms. `72` and `120` then come by double counting against the `720` triads
(`Folder74Lines.card_triads`): a base contains `C(6, 3) = 20` triads and a triad lies in two
bases; a pavé contains six triads (its transversals, `rookTriads`) and a triad lies in one pavé.
A direct enumeration of the `6`-subsets (or of the pavés as `Finset`s) runs the kernel out of
memory.

## Not formalised

The `36` double-sixes (« bitriades », p. 28), the `40` trihexagons (p. 28) and the `120`
hexagons of linked triads (p. 46), which need the bases or the pavés listed; pp. 68–70.

## References

* A. Grothendieck, folder 74, pp. 25, 28, 46–47, 62–64, 66; modernised reading
  `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Counts

open Folder69 Folder69Skew Folder74Lines

/-! ## Bases -/

/-- The bases (« hexaplets »): six pairwise non-linked lines. -/
def bases : Finset (Finset (Fin 27)) :=
  (Finset.univ.powersetCard 6).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ C.Adj x y

theorem mem_triads {τ : Finset (Fin 27)} :
    τ ∈ triads ↔ τ.card = 3 ∧ ∀ x ∈ τ, ∀ y ∈ τ, ¬ C.Adj x y := by
  simp [triads, Finset.mem_powersetCard]

theorem mem_bases {B : Finset (Fin 27)} :
    B ∈ bases ↔ B.card = 6 ∧ ∀ x ∈ B, ∀ y ∈ B, ¬ C.Adj x y := by
  simp [bases, Finset.mem_powersetCard]

/-- `L(τ)`: the lines outside `τ` linked to no line of `τ` (p. 47). -/
def Lset (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ ∀ y ∈ τ, ¬ C.Adj x y

/-- The triads linked to `τ` (p. 46: disjoint from `τ`, with discrete union). -/
def linkedF (τ : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  ((Lset τ).powersetCard 3).filter fun σ => ∀ x ∈ σ, ∀ y ∈ σ, ¬ C.Adj x y

/-- The triad `{a₀, a₁, a₂}`. -/
def τ₀ : Finset (Fin 27) := {0, 1, 2}

theorem linkedF_τ₀ : (linkedF τ₀).card = 2 := by
  decide +kernel

theorem τ₀_mem : τ₀ ∈ triads :=
  mem_triads.2 ⟨by decide, by decide +kernel⟩

/-- **The automorphisms are transitive on triads.** -/
theorem triad_transitive {τ : Finset (Fin 27)} (hτ : τ ∈ triads) :
    ∃ h : C ≃g C, τ = τ₀.image h := by
  rw [mem_triads] at hτ
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hτ.1
  have hd := hτ.2
  have nab : ¬ C.Adj a b := hd a (by simp) b (by simp)
  have nac : ¬ C.Adj c a := hd c (by simp) a (by simp)
  have nbc : ¬ C.Adj c b := hd c (by simp) b (by simp)
  obtain ⟨f, hf0, hf1⟩ := exists_iso_of_skew ((SimpleGraph.compl_adj C a b).2 ⟨hab, nab⟩)
  have hc0 : ¬ C.Adj (f.symm c) 0 := fun h => nac (by
    rw [← f.apply_symm_apply c, ← hf0]; exact f.map_adj_iff.2 h)
  have hc1 : ¬ C.Adj (f.symm c) 1 := fun h => nbc (by
    rw [← f.apply_symm_apply c, ← hf1]; exact f.map_adj_iff.2 h)
  have hn0 : f.symm c ≠ 0 := fun h => hac (by rw [← hf0, ← h, f.apply_symm_apply])
  have hn1 : f.symm c ≠ 1 := fun h => hbc (by rw [← hf1, ← h, f.apply_symm_apply])
  have hs : sig 0 1 (f.symm c) = (false, false, false, false) := by
    rw [sig, beq_eq_false_iff_ne.2 hn0, beq_eq_false_iff_ne.2 hn1,
      Bool.eq_false_iff.2 fun h => hc0 ((adj_iff _ _).2 h),
      Bool.eq_false_iff.2 fun h => hc1 ((adj_iff _ _).2 h)]
  have e2 : cls 0 1 2 = 5 := by
    decide +kernel
  have e : cls 0 1 2 = cls 0 1 (f.symm c) := by
    rw [e2, cls, hs]
    rfl
  obtain ⟨g, hg0, hg1, hg2⟩ := (orbit_ordered ((SimpleGraph.compl_adj C 0 1).2
    ⟨by decide, by decide +kernel⟩) 2 (f.symm c)).2 e
  refine ⟨g.trans f, ?_⟩
  rw [τ₀, Finset.image_insert, Finset.image_insert, Finset.image_singleton, iso_trans_apply,
    iso_trans_apply, iso_trans_apply, hg0, hg1, hg2, hf0, hf1, f.apply_symm_apply]

theorem image_mem_bases (h : C ≃g C) {B : Finset (Fin 27)} (hB : B ∈ bases) :
    B.image h ∈ bases := by
  rw [mem_bases] at hB ⊢
  refine ⟨by rw [Finset.card_image_of_injective _ h.injective, hB.1], fun x hx y hy => ?_⟩
  rw [Finset.mem_image] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [h.map_adj_iff]
  exact hB.2 u hu v hv

/-- Moving a triad by an automorphism does not change the number of members of an invariant
family containing it. -/
theorem card_filter_image (F : Finset (Finset (Fin 27)))
    (hF : ∀ (h : C ≃g C) X, X ∈ F → X.image h ∈ F) (h : C ≃g C) (τ : Finset (Fin 27)) :
    (F.filter (τ.image h ⊆ ·)).card = (F.filter (τ ⊆ ·)).card := by
  have back : ∀ (k : C ≃g C) (X : Finset (Fin 27)), (X.image k).image k.symm = X := fun k X => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun x _ => k.symm_apply_apply x).trans Finset.image_id
  refine Finset.card_nbij' (fun X => X.image h.symm) (fun X => X.image h) ?_ ?_ ?_ ?_
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter] at hX ⊢
    refine ⟨hF h.symm X hX.1, ?_⟩
    rw [← back h τ]
    exact Finset.image_subset_image hX.2
  · intro X hX
    rw [Finset.mem_coe, Finset.mem_filter] at hX ⊢
    exact ⟨hF h X hX.1, Finset.image_subset_image hX.2⟩
  · intro X _
    exact back h.symm X
  · intro X _
    exact back h X

theorem mem_linkedF {τ σ : Finset (Fin 27)} (h : σ ∈ linkedF τ) :
    σ.card = 3 ∧ Disjoint τ σ ∧ (∀ x ∈ σ, ∀ y ∈ τ, ¬ C.Adj x y) ∧
      ∀ x ∈ σ, ∀ y ∈ σ, ¬ C.Adj x y := by
  rw [linkedF, Finset.mem_filter, Finset.mem_powersetCard] at h
  obtain ⟨⟨hL, h3⟩, hd⟩ := h
  have hL' : ∀ x ∈ σ, x ∉ τ ∧ ∀ y ∈ τ, ¬ C.Adj x y := fun x hx => by
    have := hL hx
    rw [Lset, Finset.mem_filter] at this
    exact this.2
  exact ⟨h3, Finset.disjoint_left.2 fun x hx hxσ => (hL' x hxσ).1 hx,
    fun x hx => (hL' x hx).2, hd⟩

/-- The bases containing a triad `τ` are the `τ ∪ σ`, `σ` a triad linked to `τ`. -/
theorem bases_above {τ : Finset (Fin 27)} (hτ : τ ∈ triads) :
    (bases.filter (τ ⊆ ·)).card = (linkedF τ).card := by
  rw [mem_triads] at hτ
  refine Finset.card_nbij' (fun B => B \ τ) (fun σ => τ ∪ σ) ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_filter, mem_bases] at hB
    obtain ⟨⟨h6, hd⟩, hτB⟩ := hB
    rw [Finset.mem_coe, linkedF, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨fun x hx => ?_, ?_⟩, fun x hx y hy =>
      hd x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1⟩
    · rw [Finset.mem_sdiff] at hx
      rw [Lset, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx.2, fun y hy => hd x hx.1 y (hτB hy)⟩
    · rw [Finset.card_sdiff_of_subset hτB, h6, hτ.1]
  · intro σ hσ
    obtain ⟨h3, hdis, hst, hss⟩ := mem_linkedF hσ
    rw [Finset.mem_coe, Finset.mem_filter, mem_bases]
    refine ⟨⟨by rw [Finset.card_union_of_disjoint hdis, hτ.1, h3], fun x hx y hy => ?_⟩,
      Finset.subset_union_left⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact hτ.2 x hx y hy
    · exact fun h => hst y hy x hx h.symm
    · exact hst x hx y hy
    · exact hss x hx y hy
  · intro B hB
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.1 hB).2
  · intro σ hσ
    exact Finset.union_sdiff_cancel_left (mem_linkedF hσ).2.1

/-- **Page 28, Proposition.** Every triad lies in exactly two bases. -/
@[montpellier "74, 28"]
theorem page28_two_bases : ∀ τ ∈ triads, (bases.filter (τ ⊆ ·)).card = 2 :=
  fun τ hτ => by
    obtain ⟨h, rfl⟩ := triad_transitive hτ
    rw [card_filter_image bases (fun k _ hX => image_mem_bases k hX) h, bases_above τ₀_mem,
      linkedF_τ₀]

/-- **Page 28.** There are `72` bases. -/
@[montpellier "74, 28"]
theorem card_bases : bases.card = 72 := by
  have h := Finset.card_mul_eq_card_mul (s := bases) (t := triads) (r := fun B τ => τ ⊆ B)
    (m := 20) (n := 2) (fun B hB => ?_) (fun τ hτ => ?_)
  · rw [card_triads] at h
    omega
  · rw [mem_bases] at hB
    have : triads.filter (· ⊆ B) = B.powersetCard 3 := by
      ext τ
      rw [Finset.mem_filter, mem_triads, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.1⟩,
        fun h => ⟨⟨h.2, fun x hx y hy => hB.2 x (h.1 hx) y (h.1 hy)⟩, h.1⟩⟩
    change (triads.filter (· ⊆ B)).card = 20
    rw [this, Finset.card_powersetCard, hB.1]
    rfl
  · change (bases.filter (τ ⊆ ·)).card = 2
    exact page28_two_bases τ hτ

/-! ## Pavés -/

/-- A pavé (bitriangle): nine lines on which the graph is the pavé `3 × 3`. -/
def IsPave (X : Finset (Fin 27)) : Prop :=
  ∃ e : Fin 9 ↪ Fin 27, (∀ u v, C.Adj (e u) (e v) ↔ Folder74.rook.Adj u v) ∧
    Finset.univ.map e = X

/-- The pavés of the cubic graph. -/
noncomputable def paves : Finset (Finset (Fin 27)) := by
  classical exact (Finset.univ.powersetCard 9).filter IsPave

theorem card_of_isPave {X : Finset (Fin 27)} (h : IsPave X) : X.card = 9 := by
  obtain ⟨e, -, rfl⟩ := h
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mem_paves {X : Finset (Fin 27)} : X ∈ paves ↔ IsPave X := by
  classical
  rw [paves, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => h.2, fun h => ⟨⟨Finset.subset_univ _, card_of_isPave h⟩, h⟩⟩

/-- The lines outside `τ` linked to exactly two lines of `τ`. -/
def lev2 (τ : Finset (Fin 27)) : Finset (Fin 27) :=
  Finset.univ.filter fun x => x ∉ τ ∧ (τ.filter (C.Adj x)).card = 2

/-- The pavé of a triad (p. 63): `τ` and the six lines linked to exactly two lines of `τ`. -/
def paveOf (τ : Finset (Fin 27)) : Finset (Fin 27) := τ ∪ lev2 τ

/-- The cells of the pavé `3 × 3` read off a set of nine lines (`Folder74Lines.paveCells`). -/
def cellsOf (X : Finset (Fin 27)) (k : Fin 9) : Fin 27 :=
  (paveCells ((List.finRange 27).filter fun x => decide (x ∈ X))).getD k 0

/-- A finite check that `cellsOf X` labels `X` as a pavé. -/
def Check (X : Finset (Fin 27)) : Prop :=
  (∀ u v : Fin 9, cellsOf X u = cellsOf X v → u = v) ∧
    (∀ u v : Fin 9, mt (cellsOf X u) (cellsOf X v) = Folder74.radj u v) ∧
    Finset.univ.image (cellsOf X) = X

instance : DecidablePred Check := fun X => by unfold Check; infer_instance

theorem isPave_of_check {X : Finset (Fin 27)} (h : Check X) : IsPave X := by
  obtain ⟨hi, ha, hx⟩ := h
  refine ⟨⟨cellsOf X, fun u v huv => hi u v huv⟩, fun u v => ?_, ?_⟩
  · change C.Adj (cellsOf X u) (cellsOf X v) ↔ _
    rw [adj_iff, ha u v]
    rfl
  · rw [Finset.map_eq_image]
    exact hx

theorem check_paveOf_τ₀ : Check (paveOf τ₀) := by
  decide +kernel

theorem image_isPave (h : C ≃g C) {X : Finset (Fin 27)} (hX : IsPave X) : IsPave (X.image h) := by
  obtain ⟨e, hadj, rfl⟩ := hX
  refine ⟨e.trans h.toEquiv.toEmbedding, fun u v => ?_, ?_⟩
  · change C.Adj (h (e u)) (h (e v)) ↔ _
    rw [h.map_adj_iff]
    exact hadj u v
  · rw [Finset.map_eq_image, Finset.map_eq_image, Finset.image_image]
    rfl

theorem lev2_image (h : C ≃g C) (τ : Finset (Fin 27)) : lev2 (τ.image h) = (lev2 τ).image h := by
  ext x
  obtain ⟨y, rfl⟩ := h.surjective x
  have hf : (τ.image h).filter (C.Adj (h y)) = (τ.filter (C.Adj y)).image h := by
    rw [Finset.filter_image]
    exact congrArg (Finset.image h) (Finset.filter_congr fun z _ => h.map_adj_iff)
  rw [lev2, Finset.mem_filter, h.injective.mem_finset_image, h.injective.mem_finset_image, lev2,
    Finset.mem_filter, hf,
    Finset.card_image_of_injective _ h.injective]
  simp only [Finset.mem_univ, true_and]

theorem paveOf_image (h : C ≃g C) (τ : Finset (Fin 27)) :
    paveOf (τ.image h) = (paveOf τ).image h := by
  rw [paveOf, paveOf, Finset.image_union, lev2_image]

theorem isPave_paveOf {τ : Finset (Fin 27)} (hτ : τ ∈ triads) : IsPave (paveOf τ) := by
  obtain ⟨h, rfl⟩ := triad_transitive hτ
  rw [paveOf_image]
  exact image_isPave h (isPave_of_check check_paveOf_τ₀)

/-- The independent `3`-sets of the pavé `3 × 3` (its transversals). -/
def rookTriads : Finset (Finset (Fin 9)) :=
  (Finset.univ.powersetCard 3).filter fun s => ∀ x ∈ s, ∀ y ∈ s, ¬ Folder74.rook.Adj x y

theorem card_rookTriads : rookTriads.card = 6 := by
  decide

theorem rook_two : ∀ s ∈ rookTriads, ∀ u, u ∉ s → (s.filter (Folder74.rook.Adj u)).card = 2 := by
  decide +kernel

/-- The triads contained in a pavé are the images of the transversals. -/
theorem triads_in_pave (e : Fin 9 ↪ Fin 27)
    (hadj : ∀ u v, C.Adj (e u) (e v) ↔ Folder74.rook.Adj u v) :
    triads.filter (· ⊆ Finset.univ.map e) = rookTriads.image (Finset.map e) := by
  ext τ
  rw [Finset.mem_filter, Finset.mem_image, mem_triads]
  constructor
  · rintro ⟨⟨h3, hd⟩, hsub⟩
    obtain ⟨u, -, rfl⟩ := Finset.subset_map_iff.1 hsub
    refine ⟨u, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩, rfl⟩
    · rwa [Finset.card_map] at h3
    · exact fun x hx y hy hxy =>
        hd (e x) (Finset.mem_map_of_mem e hx) (e y) (Finset.mem_map_of_mem e hy) ((hadj x y).2 hxy)
  · rintro ⟨u, hu, rfl⟩
    rw [rookTriads, Finset.mem_filter, Finset.mem_powersetCard] at hu
    refine ⟨⟨by rw [Finset.card_map]; exact hu.1.2, ?_⟩,
      Finset.map_subset_map.2 (Finset.subset_univ _)⟩
    intro x hx y hy hxy
    rw [Finset.mem_map] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact hu.2 a ha b hb ((hadj a b).1 hxy)

theorem pave_eq {X τ : Finset (Fin 27)} (hX : IsPave X) (hτ : τ ∈ triads) (hτX : τ ⊆ X) :
    X = paveOf τ := by
  have h9 := card_of_isPave (isPave_paveOf hτ)
  obtain ⟨e, hadj, rfl⟩ := hX
  have hm : τ ∈ triads.filter (· ⊆ Finset.univ.map e) := Finset.mem_filter.2 ⟨hτ, hτX⟩
  rw [triads_in_pave e hadj, Finset.mem_image] at hm
  obtain ⟨s, hs, rfl⟩ := hm
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rw [Finset.mem_map] at hx
    obtain ⟨u, -, rfl⟩ := hx
    by_cases hu : u ∈ s
    · exact Finset.mem_union_left _ (Finset.mem_map_of_mem e hu)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun h => hu ((Finset.mem_map' e).1 h), ?_⟩)
      rw [Finset.filter_map, Finset.card_map]
      exact (congrArg Finset.card (Finset.filter_congr fun v _ => hadj u v)).trans
        (rook_two s hs u hu)
  · rw [h9, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Page 63, (20).** A triad `τ` lies in exactly one pavé, formed of `τ` and the six lines of
`S ∖ τ` linked to exactly two lines of `τ`. -/
@[montpellier "74, 63"]
theorem page63 : ∀ τ ∈ triads, ∀ X, X ∈ paves ∧ τ ⊆ X ↔ X = paveOf τ := by
  intro τ hτ X
  constructor
  · exact fun h => pave_eq (mem_paves.1 h.1) hτ h.2
  · rintro rfl
    exact ⟨mem_paves.2 (isPave_paveOf hτ), Finset.subset_union_left⟩

/-- **Pages 25, 62, 66.** There are `120` pavés. -/
@[montpellier "74, 25, 62, 66"]
theorem card_paves : paves.card = 120 := by
  have h := Finset.card_mul_eq_card_mul (s := paves) (t := triads) (r := fun X τ => τ ⊆ X)
    (m := 6) (n := 1) (fun X hX => ?_) (fun τ hτ => ?_)
  · rw [card_triads] at h
    omega
  · obtain ⟨e, hadj, rfl⟩ := mem_paves.1 hX
    change (triads.filter (· ⊆ Finset.univ.map e)).card = 6
    rw [triads_in_pave e hadj, Finset.card_image_of_injective _ (Finset.map_injective e),
      card_rookTriads]
  · change (paves.filter (τ ⊆ ·)).card = 1
    exact Finset.card_eq_one.2 ⟨paveOf τ, Finset.ext fun X => by
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact page63 τ hτ X⟩

end Grothendieck.Folder74Counts
