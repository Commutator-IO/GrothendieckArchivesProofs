/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_9
public import Grothendieck.Order.Folder156_9Spatios
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Order
import Grothendieck.Attr

/-!
# Folder 156-9, pages 49 and 83–121: density, transposes, comorphisms, commensurable families

Chapter IX of *Vers une géométrie des formes* (July 1986), continued from
`Grothendieck.Order.Folder156_9Spatios` (dispositions, spatios `Σ_E`, Propositions 1 and 2), in
the order of the pages, with the numbering of the register
`docs/geometrie-des-formes/chapter-9-spatios.md`.
A *disposition* is an orthogonality space, a *spatios* a complete ortholattice; « Boolean »
sub-spatios are formalised as distributive ones (`∁` is then a complement by Spat 3), as in
`GeneratesBoolean`.

## Main results

* 9.8, page 49 (partial). `AtspatData`: the data `(𝒜, ⊴, |o|)` with Atspat 1 and Atspat 2;
  `AtspatData.Atspat3`: `X ↦ Dép X` (with its transported order) is injective. Atspat 2 as our
  transcription reads it (`X ⊴ Y ⇒ X |o| Y`) leaves no stratum (`atspat2_page_false`); the second
  transcription reads the strict `X ◁ Y`, formalised here. `RingLE`: `X ≪̊ Y` defined by the
  condition (R) of page 45; `ringLE_preorder` (page 47); `ringLE_antisymm_iff`: under At 4 (two
  distinct faces are disjoint, « à imposer d'avance », pages 46 and 48), `≪̊` is an order iff
  Atspat 3 holds (page 47, (ii)). Not formalised: the atelier axioms At 1–At 4 of the chapter, so
  the « same thing » of page 49 is not proved.
* 9.13, pages 83–86. `cor1_p83`: the five conditions of Corollaire 1 are equivalent; (ii) is in
  the form the proof uses (`S ↦ S ∩ E'` maps `Σ_E` into `Σ_E'` injectively: the page leaves it
  unfinished); `cor1_p83_iso`: then `S ↦ S ∩ E'` and `ψ` are inverse isomorphisms of spatios.
  (i) ⇒ (v) and (v) ⇒ (iv) follow the page (the latter through `lemme_p85`), (ii) ⇔ (i) is
  `cor2_p86`, (i) ⇒ (iii) is `prop2Iso`. `cor1_p83_surjection_false`: with the word
  « surjection » that the second transcription keeps in (ii), read onto `𝔓(E')`, (ii) is not
  equivalent to (i).
* 9.16, page 87. `Cor5Page`, `cor5_page_false`: for an arbitrary preorder, the density hypothesis
  does not give `Σ_E ≃ Σ_E'`; `cor5_p87`: it does when the preorder is finer than the canonical
  one (the reading's hypothesis), through criterion (v), as the page says.
* 9.17, page 89. `prop3`: (i) `x |o| β(x') ↔ α(x) |o| x'`, (ii) the same for parts, (iii) a) the
  same for supports with `α_*`, `β_*` and b) the relations `(∗∗)`, are equivalent (`Transposes`).
* 9.18, pages 90–93. `cor_p91`: under (ii), `ᾱ(A)` and `ᾱ(supp° A)` have the same support, and
  likewise for `β`; `cor_p91_sigma`: `α_*(supp° {x}) = supp°(α x)`; `alphaStar_eq_iSup`:
  `α_*(S) = Sup_{x ∈ S} α'(x)` for every `α`; `transpose_unique`: two transposes have the same
  `β'`, hence the same `β_*` (pages 90 and 93).
* 9.19, pages 94–96. `prop4`: the five conditions of Proposition 4 are equivalent; the page's
  chain (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i), with the transpose `β(x') = ∁ γ(x')`, and (ii) ⇔ (v).
* 9.20–9.22, pages 104–105, for sets. `CommSup`, `Graph` (`E ← Γ → E'`), `apply_eq_graph`:
  `α_*(A) = f'(f⁻¹(A))`; `betaStarSet_transpose`. `A_p104` (A), `B_p105` (B), `cor1_p104`,
  `cor1_p104_g` (`g = f ∘ f'⁻¹`), `cor2_p105`, `cor3_p105`. Both transcriptions read `f' : Γ ≃ E'`
  and `g = f f'⁻¹` in Corollaire 1, the correct form; the misplacement of `f` and `f'` recorded by
  the reading and the inventory is not in the revised transcriptions.
* 9.27, page 114. `lemme1_p114`: for mutually disjoint `e_i` of Sup `1`, `(e_i)` is commensurable
  iff `J ↦ e_J` commutes with `∁`; `lemme1_p114_min`: its image is then the smallest Boolean
  sub-spatios containing the `e_i`; `lemme1_p114_nb`: for non-zero `e_i`, `J = {i | e_i ≤ e_J}`.
  The page's hypothesis « non nuls » is only needed for the NB.
* 9.28, page 115. `cor1_p115` (`famExt` adds `e₀ = ∁ e`); `Admissible`, `admissible_iff`.
* 9.29, pages 117–118. `lemme2_p118`, `lemme2_p118_min`. The page says the generated algebra is
  isomorphic to `𝔓(B̂)`; it is `𝔓(B̂ ⊔ {e₀})` when `Sup A ≠ 1` (Corollaire 1); not formalised.
* 9.30, pages 120–121. `lemme3_discrete`: the `A''_i` are non-zero, mutually disjoint, and
  disjoint from each other; `lemme3_forward`: a commensurable flag gives a commensurable `A`.
  `Lemme3Page`, `lemme3_page_false`: the converse is false — in the hexagon (`O6`), the flag
  `{1} ≪ {1, 3}` has `A = {{1}}` commensurable but is not commensurable itself (Lemme 2 of page
  108). `lemme3_corrected`: the converse holds when condition a) of Lemme 2 holds at each step.

## Not formalised here

* 9.8: the atelier axioms At 1–At 4 of the chapter and the equivalence « atelier spatial = data
  with Atspat 1–3 ». The axioms Atmagsupp 1–3 (pages 116–121) and the scholie of page 59.
* The cardinals and isomorphisms with `𝔓(I ⊔ {e₀})`, `𝔓(B̂)` of pages 115 and 118.

## The two transcriptions

* Page 49, Atspat 2: `X ⊴ Y` in ours (a stroke after `|o|` is noted), `X ◁ Y` in the second.
* Page 83, Corollaire 1 (ii): ours has « surjection » struck, the second keeps « est surjection »
  underlined.
* Pages 89 and 94: the second reads « prétransposées », « prétransposée » where ours reads
  « transposées », « transposée ». Page 89, (iii) b): the first relation ends in `ᾱ(A')` in the
  second, `ᾱ(A)` in ours; both have `supp°_E(β̄(B))` in the second relation (read
  `supp°_E(β̄(A'))`). Page 94, (v) b): `supp°_E'(ᾱ(x))` in the second, `supp°_E'(α(x))` in ours.
* Page 104, A): ours puts `S ∧ T` and the non-empty Inf in (ii) and numbers the next two (ii′),
  (iii′); the second numbers them (ii), (ii′), (iii′), (iii″). Corollaire 1: the second places
  « i.e. `f' : Γ ≃ E'` » under (iv), ours under (iii). Corollaire 2 (iii): the surjection is `g`
  in ours, `f` in the second.
* Page 120: the sentence « Alors les `A''_i` sont formés d'éléments non nuls mut. disj., et ils
  sont mut. disjoints entre eux » is in the second transcription only (ours passes from the
  definition of `A` to page 121). Both write `⋃_{1 ≤ i ≤ n} A_i` in the definition of a
  commensurable flag and `⋃_{0 ≤ i ≤ n}` in Lemme 3; the latter is used.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter IX (July 1986), Folder 156-9,
  pp. 43–49, 83–121 (reading `transcripts/156-9/156-9.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_9

open Spatios

/-! ### Disjoint parts of a disposition (page 41) -/

namespace Disposition

variable {E : Type*} {D : Disposition E}

variable (D) in
/-- Two parts of a disposition are disjoint (page 41, `S |o| S'`) when every element of the
first is disjoint from every element of the second. -/
def SDisj (A B : Set E) : Prop := ∀ x ∈ A, ∀ y ∈ B, D.disj x y

lemma sdisj_comm {A B : Set E} : D.SDisj A B ↔ D.SDisj B A :=
  ⟨fun h x hx y hy => D.disp1 (h y hy x hx), fun h x hx y hy => D.disp1 (h y hy x hx)⟩

lemma sdisj_iff_subset_cosupp {A B : Set E} : D.SDisj A B ↔ B ⊆ D.cosupp A :=
  ⟨fun h y hy x hx => D.disp1 (h x hx y hy), fun h x hx _ hy => D.disp1 (h hy x hx)⟩

lemma mem_cosupp_iff {B : Set E} {y : E} : y ∈ D.cosupp B ↔ D.SDisj B {y} := by
  rw [sdisj_iff_subset_cosupp, Set.singleton_subset_iff]

/-- `A |o| B` does not change when `A` is replaced by its support (page 90). -/
lemma sdisj_supp_left {A B : Set E} : D.SDisj (D.supp A) B ↔ D.SDisj A B := by
  rw [sdisj_iff_subset_cosupp, sdisj_iff_subset_cosupp, cosupp_supp]

lemma sdisj_supp_right {A B : Set E} : D.SDisj A (D.supp B) ↔ D.SDisj A B := by
  rw [sdisj_comm, sdisj_supp_left, sdisj_comm]

lemma supp_mono {A B : Set E} (h : A ⊆ B) : D.supp A ⊆ D.supp B :=
  cosupp_anti (cosupp_anti h)

lemma supp_le_supp {A B : Set E} (h : A ⊆ D.supp B) : D.supp A ⊆ D.supp B :=
  (supp_mono h).trans (supp_supp B).le

lemma supp_biUnion_supp {ι : Type*} (A : Set ι) (f : ι → Set E) :
    D.supp (⋃ i ∈ A, D.supp (f i)) = D.supp (⋃ i ∈ A, f i) :=
  Set.Subset.antisymm (supp_le_supp (Set.iUnion₂_subset fun _ hi =>
      supp_mono (Set.subset_biUnion_of_mem (u := f) hi)))
    (supp_mono (Set.iUnion₂_mono fun i _ => subset_supp (f i)))

/-- The Sup in `Σ_E` is the support of the union. -/
lemma sSup_val (F : Set D.Supports) : (sSup F).val = D.supp (⋃ S ∈ F, S.val) := by
  refine Set.Subset.antisymm ?_ (supp_subset (Set.iUnion₂_subset fun S hS =>
    (le_sSup hS : S ≤ sSup F)))
  have h : sSup F ≤ ⟨D.supp (⋃ S ∈ F, S.val), supp_supp _⟩ := sSup_le fun S hS =>
    (Set.subset_biUnion_of_mem (u := fun S : D.Supports => S.val) hS).trans (subset_supp _)
  exact h

lemma biSup_val {ι : Type*} (f : ι → D.Supports) (A : Set ι) :
    (⨆ i ∈ A, f i).val = D.supp (⋃ i ∈ A, (f i).val) := by
  rw [← sSup_image, sSup_val, Set.biUnion_image]

/-- The support generated by a part: `⨆_{x ∈ A} σ_E(x) = supp° A`. -/
lemma biSup_sigma_val (A : Set E) : (⨆ x ∈ A, D.sigma x).val = D.supp A := by
  rw [biSup_val]
  simp only [sigma_val]
  rw [supp_biUnion_supp, Set.biUnion_of_singleton]

/-- `σ_E` respects the disjunction exactly (page 76). -/
lemma condA_sigma : CondA D D.sigma := fun x y => by
  rw [sigma_le_iff, cpl_val, sigma_val, cosupp_supp]
  simp [cosupp]

end Disposition

open Disposition

/-! ### Spatial ateliers (pages 43–49) -/

section Atspat

/-- **Atspat 1 and Atspat 2 (page 49).** The data `(𝒜, ⊴, |o|)` of a spatial atelier: Atspat 1
a) `⊴` is an order, b) `|o|` is symmetric and antireflexive; Atspat 2, two comparable distinct
strata are disjoint (`X ◁ Y` strict, as the second transcription reads it). -/
structure AtspatData (𝒜 : Type*) where
  /-- The relation `X ⊴ Y`, « `X` is a face of `Y` ». -/
  le : 𝒜 → 𝒜 → Prop
  /-- The disjunction `X |o| Y`. -/
  disj : 𝒜 → 𝒜 → Prop
  /-- Atspat 1 a): `⊴` is reflexive. -/
  atspat1a_refl : ∀ X, le X X
  /-- Atspat 1 a): `⊴` is antisymmetric. -/
  atspat1a_antisymm : ∀ {X Y}, le X Y → le Y X → X = Y
  /-- Atspat 1 a): `⊴` is transitive. -/
  atspat1a_trans : ∀ {X Y Z}, le X Y → le Y Z → le X Z
  /-- Atspat 1 b): `|o|` is symmetric. -/
  atspat1b_symm : ∀ {X Y}, disj X Y → disj Y X
  /-- Atspat 1 b): `|o|` is antireflexive. -/
  atspat1b_irrefl : ∀ X, ¬ disj X X
  /-- Atspat 2: `X ◁ Y` (`X ⊴ Y`, `X ≠ Y`) implies `X |o| Y`. -/
  atspat2 : ∀ {X Y}, le X Y → X ≠ Y → disj X Y

/-- **Atspat 2 with `⊴`, as our transcription reads it, is inconsistent.** With `⊴` reflexive and
`|o|` antireflexive, « `X ⊴ Y` implies `X |o| Y` » leaves no stratum at all. -/
theorem atspat2_page_false {𝒜 : Type*} (le disj : 𝒜 → 𝒜 → Prop) (hrefl : ∀ X, le X X)
    (hirr : ∀ X, ¬ disj X X) (h2 : ∀ X Y, le X Y → disj X Y) : IsEmpty 𝒜 :=
  ⟨fun X => hirr X (h2 X X (hrefl X))⟩

namespace AtspatData

variable {𝒜 : Type*} (A : AtspatData 𝒜)

/-- The disposition `(𝒜, |o|)`: Disp 2 holds vacuously. -/
def toDisposition : Disposition 𝒜 where
  disj := A.disj
  disp1 := A.atspat1b_symm
  disp2 h := absurd h (A.atspat1b_irrefl _)

/-- `Dép X` (page 43), with the order transported from `X̃ = {X' ⊴ X}`: `S ≤ T` in `Dép X` when
`S = X'°`, `T = Y'°` with `X' ⊴ Y' ⊴ X`, where `Y° = supp° {Y}` (page 49). Its elements are the
`S` with `S ≤ S`. -/
def dep (X : 𝒜) (S T : Set 𝒜) : Prop :=
  ∃ X' Y', A.le X' Y' ∧ A.le Y' X ∧ S = A.toDisposition.supp {X'} ∧
    T = A.toDisposition.supp {Y'}

/-- **Atspat 3 (page 49).** `X ↦ Dép X`, with its order, is injective. -/
def Atspat3 : Prop := Function.Injective A.dep

/-- The axiom At 4 that the page says must be imposed in advance (page 46, margin, and
page 48): two distinct faces of a stratum are disjoint. -/
def At4 : Prop := ∀ X X' X'', A.le X' X → A.le X'' X → X' ≠ X'' → A.disj X' X''

/-- `X ≪̊ Y` (pages 44–47): condition (R), a map `ψ : Dép X → Dép Y`, increasing for the
transported orders, with `S ⊆ ψ(S)`, sending the largest element `X°` to `Y°`. -/
def RingLE (X Y : 𝒜) : Prop :=
  ∃ ψ : Set 𝒜 → Set 𝒜, (∀ S T, A.dep X S T → A.dep Y (ψ S) (ψ T)) ∧
    (∀ S, A.dep X S S → S ⊆ ψ S) ∧
    ψ (A.toDisposition.supp {X}) = A.toDisposition.supp {Y}

/-- **Page 47.** `≪̊` is a preorder. -/
@[montpellier "156-9, 47"]
theorem ringLE_preorder :
    (∀ X, A.RingLE X X) ∧ ∀ X Y Z, A.RingLE X Y → A.RingLE Y Z → A.RingLE X Z := by
  refine ⟨fun X => ⟨id, fun _ _ h => h, fun _ _ => le_rfl, rfl⟩, ?_⟩
  rintro X Y Z ⟨ψ, h1, h2, h3⟩ ⟨χ, k1, k2, k3⟩
  refine ⟨χ ∘ ψ, fun S T h => k1 _ _ (h1 S T h), fun S h => ?_, by simp [h3, k3]⟩
  exact (h2 S h).trans (k2 _ (h1 S S h))

lemma dep_refl_left {X : 𝒜} {S T : Set 𝒜} (h : A.dep X S T) : A.dep X S S := by
  obtain ⟨X', Y', h1, h2, rfl, -⟩ := h
  exact ⟨X', X', A.atspat1a_refl X', A.atspat1a_trans h1 h2, rfl, rfl⟩

lemma dep_refl_right {X : 𝒜} {S T : Set 𝒜} (h : A.dep X S T) : A.dep X T T := by
  obtain ⟨-, Y', -, h2, -, rfl⟩ := h
  exact ⟨Y', Y', A.atspat1a_refl Y', h2, rfl, rfl⟩

/-- `X°` is the largest element of `Dép X` (page 43). -/
lemma dep_le_top {X : 𝒜} {S : Set 𝒜} (h : A.dep X S S) :
    A.dep X S (A.toDisposition.supp {X}) := by
  obtain ⟨X', Y', h1, h2, rfl, -⟩ := h
  exact ⟨X', X, A.atspat1a_trans h1 h2, A.atspat1a_refl X, rfl, rfl⟩

lemma dep_top (X : 𝒜) : A.dep X (A.toDisposition.supp {X}) (A.toDisposition.supp {X}) :=
  ⟨X, X, A.atspat1a_refl X, A.atspat1a_refl X, rfl, rfl⟩

/-- Under At 4, the supports of two distinct faces of `X` are disjoint, so one is not contained
in the other (page 44: a non-zero support is not contained in two disjoint ones). -/
lemma eq_of_supp_subset (h4 : A.At4) {X X' X'' : 𝒜} (hX' : A.le X' X) (hX'' : A.le X'' X)
    (h : A.toDisposition.supp {X'} ⊆ A.toDisposition.supp {X''}) : X' = X'' := by
  by_contra hne
  have hd : A.toDisposition.SDisj (A.toDisposition.supp {X'}) (A.toDisposition.supp {X''}) :=
    sdisj_supp_left.2 (sdisj_supp_right.2 (by
      intro a ha b hb
      rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]
      exact h4 X X' X'' hX' hX'' hne))
  have hm : X' ∈ A.toDisposition.supp {X'} := subset_supp _ rfl
  exact A.atspat1b_irrefl X' (hd X' hm X' (h hm))

lemma dep_eq_of_subset (h4 : A.At4) {X : 𝒜} {S S' : Set 𝒜} (hS : A.dep X S S)
    (hS' : A.dep X S' S') (h : S ⊆ S') : S = S' := by
  obtain ⟨X', Y', h1, h2, rfl, -⟩ := hS
  obtain ⟨X'', Y'', k1, k2, rfl, -⟩ := hS'
  rw [A.eq_of_supp_subset h4 (A.atspat1a_trans h1 h2) (A.atspat1a_trans k1 k2) h]

lemma dep_antisymm (h4 : A.At4) {X : 𝒜} {S T : Set 𝒜} (h : A.dep X S T) (h' : A.dep X T S) :
    S = T := by
  obtain ⟨X', Y', h1, h2, rfl, rfl⟩ := h
  obtain ⟨Z', W', k1, k2, e1, e2⟩ := h'
  have hYZ := A.eq_of_supp_subset h4 h2 (A.atspat1a_trans k1 k2) e1.le
  have hXW := A.eq_of_supp_subset h4 (A.atspat1a_trans h1 h2) k2 e2.le
  subst hYZ hXW
  rw [A.atspat1a_antisymm h1 k1]

/-- **Page 47, (ii).** Under At 4, `≪̊` is an order iff `X ↦ Dép X` is injective, i.e. iff
Atspat 3 holds. -/
@[montpellier "156-9, 47"]
theorem ringLE_antisymm_iff (h4 : A.At4) :
    (∀ X Y, A.RingLE X Y → A.RingLE Y X → X = Y) ↔ A.Atspat3 := by
  constructor
  · intro h X Y hXY
    have e : ∀ S T, A.dep X S T ↔ A.dep Y S T := fun S T => by rw [hXY]
    have hsup : A.toDisposition.supp {X} = A.toDisposition.supp {Y} := by
      have k1 : A.dep Y (A.toDisposition.supp {Y}) (A.toDisposition.supp {X}) :=
        (e _ _).1 (A.dep_le_top ((e _ _).2 (A.dep_top Y)))
      have k2 : A.dep Y (A.toDisposition.supp {X}) (A.toDisposition.supp {Y}) :=
        A.dep_le_top ((e _ _).1 (A.dep_top X))
      exact A.dep_antisymm h4 k2 k1
    exact h X Y ⟨id, fun S T hST => (e S T).1 hST, fun _ _ => le_rfl, hsup⟩
      ⟨id, fun S T hST => (e S T).2 hST, fun _ _ => le_rfl, hsup.symm⟩
  · rintro h3 X Y ⟨ψ, h1, h2, -⟩ ⟨χ, k1, k2, -⟩
    -- `ψ` and `χ` are the identity on `Dép X` and on `Dép Y`
    have hX : ∀ S, A.dep X S S → ψ S = S := fun S hS => by
      have e : S = χ (ψ S) := A.dep_eq_of_subset h4 hS (k1 _ _ (h1 S S hS))
        ((h2 S hS).trans (k2 _ (h1 S S hS)))
      exact le_antisymm ((k2 _ (h1 S S hS)).trans (le_of_eq e.symm)) (h2 S hS)
    have hY : ∀ T, A.dep Y T T → χ T = T := fun T hT => by
      have e : T = ψ (χ T) := A.dep_eq_of_subset h4 hT (h1 _ _ (k1 T T hT))
        ((k2 T hT).trans (h2 _ (k1 T T hT)))
      exact le_antisymm ((h2 _ (k1 T T hT)).trans (le_of_eq e.symm)) (k2 T hT)
    refine h3 (funext₂ fun S T => propext ⟨fun h => ?_, fun h => ?_⟩)
    · have := h1 S T h
      rwa [hX S (A.dep_refl_left h), hX T (A.dep_refl_right h)] at this
    · have := k1 S T h
      rwa [hY S (A.dep_refl_left h), hY T (A.dep_refl_right h)] at this

end AtspatData

end Atspat

/-! ### Corollaire 1 (pages 83–86): five forms of density -/

section Density

variable {E : Type*} (D : Disposition E) (E' : Set E)

/-- The disposition induced on a part `E'` of `E` (page 83). -/
def Disposition.induced : Disposition E' where
  disj x y := D.disj x.val y.val
  disp1 h := D.disp1 h
  disp2 h := D.disp2 h

/-- `φ : Σ_E → 𝔓(E')`, `S ↦ S ∩ E'` (page 83, condition (ii)). -/
def phiDense (S : D.Supports) : Set E' := Subtype.val ⁻¹' S.val

/-- `ψ : Σ_E' → Σ_E`, `S' ↦ supp°_E(S')` (page 83, condition (iii)). -/
def psiDense (S' : (D.induced E').Supports) : D.Supports :=
  ⟨D.supp (Subtype.val '' S'.val), supp_supp _⟩

variable {D E'}

lemma betaP_sigma (S : D.Supports) :
    betaP (fun x : E' => D.sigma x.val) S = phiDense D E' S := by
  ext x
  exact sigma_le_iff

lemma condA_induced : CondA (D.induced E') (fun x : E' => D.sigma x.val) :=
  fun x y => condA_sigma x.val y.val

lemma psiDense_eq (S' : (D.induced E').Supports) :
    psiDense D E' S' = ⨆ x ∈ S'.val, D.sigma x.val := by
  apply Subtype.ext
  rw [psiDense, ← iSup_image (g := D.sigma), biSup_sigma_val]

/-- **Corollaire 1 (pages 83–86).** For a part `E'` of a disposition `E`, with the induced
disposition, the following are equivalent: (i) `σ_E(E')` is dense for the Sup in `Σ_E`;
(ii) `S ↦ S ∩ E'` maps `Σ_E` into `Σ_E'` and is injective (the form the proof uses: the page
leaves (ii) unfinished); (iii) `ψ : S' ↦ supp°_E(S')` is surjective; (iv) `σ(E')` is dense in
`σ(E)`; (v) if all `x', y' ∈ E'` with `σ(x') ≤ σ(x)`, `σ(y') ≤ σ(y)` are disjoint, then
`x |o| y`. -/
@[montpellier "156-9, 83–86"]
theorem cor1_p83 :
    List.TFAE [CondB (fun x : E' => D.sigma x.val),
      (∀ S : D.Supports, (D.induced E').supp (phiDense D E' S) = phiDense D E' S) ∧
        Function.Injective (phiDense D E'),
      Function.Surjective (psiDense D E'),
      ∀ x : E, D.sigma x = ⨆ x' ∈ {x' : E' | D.sigma x'.val ≤ D.sigma x}, D.sigma x'.val,
      ∀ x y : E, (∀ x' y' : E', D.sigma x'.val ≤ D.sigma x → D.sigma y'.val ≤ D.sigma y →
        D.disj x'.val y'.val) → D.disj x y] := by
  have hφ : phiDense D E' = betaP (fun x : E' => D.sigma x.val) :=
    funext fun S => (betaP_sigma S).symm
  tfae_have 1 ↔ 2 := by
    rw [cor2_p86 condA_induced, hφ]
  tfae_have 1 → 4 := fun h x => h (D.sigma x)
  tfae_have 4 → 1 := by
    intro h S
    refine le_antisymm ?_ (iSup₂_le fun x hx => hx)
    refine (iSup_sigma S).trans_le (iSup₂_le fun x hx => ?_)
    rw [h x]
    exact iSup₂_le fun x' hx' => le_iSup₂ (f := fun x' (_ : x' ∈ {x' : E' |
      D.sigma x'.val ≤ S}) => D.sigma x'.val) x' (hx'.trans (sigma_le_iff.2 hx))
  tfae_have 1 → 5 := by
    intro h x y hxy
    rw [condA_sigma, h (D.sigma x)]
    refine iSup₂_le fun x' hx' => le_cpl_comm.1 ?_
    rw [h (D.sigma y)]
    refine iSup₂_le fun y' hy' => le_cpl_comm.1 ?_
    exact (condA_sigma x'.val y'.val).1 (hxy x' y' hx' hy')
  tfae_have 5 → 4 := by
    intro h x
    have hd : ∀ s : D.Supports, s = sSup {e | e ∈ Set.range D.sigma ∧ e ≤ s} := fun s =>
      le_antisymm ((iSup_sigma s).trans_le (iSup₂_le fun z hz => le_sSup
        ⟨⟨z, rfl⟩, sigma_le_iff.2 hz⟩)) (sSup_le fun _ he => he.2)
    have hS : (⨆ x' ∈ {x' : E' | D.sigma x'.val ≤ D.sigma x}, D.sigma x'.val) =
        sSup ((fun x' : E' => D.sigma x'.val) '' {x' | D.sigma x'.val ≤ D.sigma x}) :=
      (sSup_image).symm
    rw [hS]
    refine (lemme_p85 hd (sSup_le ?_)).2 ?_
    · rintro _ ⟨x', hx', rfl⟩
      exact hx'
    · rintro _ ⟨y, rfl⟩ hy
      rw [← condA_sigma]
      refine h x y fun x' y' hx' hy' => (condA_sigma _ _).2 ?_
      exact (hy _ ⟨x', hx', rfl⟩).trans (cpl_le_cpl hy')
  tfae_have 1 → 3 := fun hb S => ⟨(prop2Iso condA_induced hb).symm S, by
    rw [psiDense_eq]
    exact (prop2Iso condA_induced hb).apply_symm_apply S⟩
  tfae_have 3 → 1 := by
    intro h S
    obtain ⟨S', rfl⟩ := h S
    refine le_antisymm ?_ (iSup₂_le fun x hx => hx)
    rw [psiDense_eq]
    exact iSup₂_le fun x hx => le_iSup₂ (f := fun x' (_ : x' ∈ {x' : E' |
      D.sigma x'.val ≤ ⨆ x ∈ S'.val, D.sigma x.val}) => D.sigma x'.val) x
      (le_iSup₂ (f := fun x (_ : x ∈ S'.val) => D.sigma x.val) x hx)
  tfae_finish

/-- **Corollaire 1 (page 84), the conclusion.** Under these conditions, `φ : S ↦ S ∩ E'` and
`ψ : S' ↦ supp°_E(S')` are isomorphisms of spatios, inverse to each other. -/
@[montpellier "156-9, 84"]
theorem cor1_p83_iso (h : CondB (fun x : E' => D.sigma x.val)) :
    ∃ Φ : (D.induced E').Supports ≃o D.Supports, (∀ A, Φ (cpl A) = cpl (Φ A)) ∧
      (∀ A, Φ A = psiDense D E' A) ∧ ∀ S, (Φ.symm S).val = phiDense D E' S := by
  refine ⟨prop2Iso condA_induced h, ?_, fun A => (psiDense_eq A).symm, fun S => ?_⟩
  · obtain ⟨Φ, hΦ, hσ⟩ := (prop2 (D := D.induced E')).2 ⟨condA_induced, h⟩
    intro A
    have hu : ∀ B, Φ B = prop2Iso condA_induced h B := fun B =>
      (prop2_unique Φ hσ B).trans rfl
    rw [← hu, ← hu, hΦ]
  · rw [prop2Iso_symm_val, betaP_sigma]

/-- **Corollaire 1 (ii) with « surjection ».** The second transcription keeps « est surjection »
in (ii), struck in ours. Read as « `S ↦ S ∩ E'` maps `Σ_E` onto `𝔓(E')` », it is not equivalent
to (i): for `E' = E` on two points where nothing is disjoint, `E'` is dense (`Σ_E = {∅, E}`) but
`{true}` is not of the form `S ∩ E'`. -/
theorem cor1_p83_surjection_false :
    CondB (fun x : (Set.univ : Set Bool) => (noDisj Bool).sigma x.val) ∧
      ¬ Function.Surjective (phiDense (noDisj Bool) Set.univ) := by
  refine ⟨((cor1_p83 (D := noDisj Bool) (E' := Set.univ)).out 1 4).2 fun x =>
    le_antisymm (le_iSup₂ (f := fun x' (_ : x' ∈ {x' : (Set.univ : Set Bool) |
      (noDisj Bool).sigma x'.val ≤ (noDisj Bool).sigma x}) => (noDisj Bool).sigma x'.val)
      ⟨x, trivial⟩ (le_refl ((noDisj Bool).sigma x))) (iSup₂_le fun _ h => h), fun h => ?_⟩
  have hσ : ∀ (A : (noDisj Bool).Supports) (b : Bool), b ∈ A.val → A.val = Set.univ :=
    fun A b hb => by
      rw [← Disposition.supp_val A]
      refine Set.eq_univ_of_forall fun x y hy => ?_
      exact (hy b hb).elim
  obtain ⟨A, hA⟩ := h {⟨true, trivial⟩}
  have h1 : (⟨true, trivial⟩ : (Set.univ : Set Bool)) ∈ phiDense (noDisj Bool) Set.univ A :=
    hA ▸ rfl
  have h2 : false ∈ A.val := (hσ A true h1) ▸ trivial
  have h3 : (⟨false, trivial⟩ : (Set.univ : Set Bool)) ∈ phiDense (noDisj Bool) Set.univ A := h2
  rw [hA] at h3
  exact Bool.false_ne_true (congrArg Subtype.val h3)

/-- **Corollaire 5 (page 87), as on the page.** For a preorder `≤` on a disposition `E` and a part
`E'` such that `E'_{≤ x} |o| E'_{≤ y}` implies `x |o| y`, `S ↦ S ∩ E'` and `ψ` are inverse
isomorphisms `Σ_E ≃ Σ_E'`; stated here through its weakest part, `S ↦ S ∩ E'` is injective. -/
@[montpellier "156-9, 87"]
def Cor5Page (D : Disposition E) (r : E → E → Prop) (E' : Set E) : Prop :=
  IsPreorder E r →
    (∀ x y, D.SDisj {x' | x' ∈ E' ∧ r x' x} {y' | y' ∈ E' ∧ r y' y} → D.disj x y) →
      ∀ S T : D.Supports, phiDense D E' S = phiDense D E' T → S = T

/-- **Corollaire 5 is false for an arbitrary preorder.** On two points with the trivial
disposition (`Σ_E = 𝔓(E)`), with the preorder where everything is `≤` everything and
`E' = {true}`, the density hypothesis holds vacuously (`true` is not disjoint from itself), but
`{false}` and `∅` both meet `E'` in `∅`. -/
theorem cor5_page_false : ¬ Cor5Page (trivialDisp Bool) (fun _ _ => True) {true} := by
  intro h
  have hS := h { refl := fun _ => trivial, trans := fun _ _ _ _ _ => trivial } (fun x y hxy => ?_)
    ⟨{false}, trivialDisp_supp _⟩ ⟨∅, trivialDisp_supp _⟩ ?_
  · have := congrArg (fun A : (trivialDisp Bool).Supports => false ∈ A.val) hS
    simp at this
  · exact absurd (hxy true ⟨rfl, trivial⟩ true ⟨rfl, trivial⟩) (fun h => h rfl)
  · ext ⟨x, hx⟩
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    simp [phiDense]

/-- **Corollaire 5 (page 87), corrected.** If the preorder `≤` is finer than the canonical
order (`x' ≤ x` implies `σ(x') ≤ σ(x)`: whatever is disjoint from `x` is disjoint from `x'`),
the density hypothesis implies condition (v) of Corollaire 1, and `S ↦ S ∩ E'`,
`S' ↦ supp°_E(S')` are inverse isomorphisms of spatios. -/
theorem cor5_p87 (r : E → E → Prop) (hr : ∀ x' x, r x' x → D.sigma x' ≤ D.sigma x)
    (hE' : ∀ x y, D.SDisj {x' | x' ∈ E' ∧ r x' x} {y' | y' ∈ E' ∧ r y' y} → D.disj x y) :
    ∃ Φ : (D.induced E').Supports ≃o D.Supports, (∀ A, Φ (cpl A) = cpl (Φ A)) ∧
      (∀ A, Φ A = psiDense D E' A) ∧ ∀ S, (Φ.symm S).val = phiDense D E' S := by
  refine cor1_p83_iso (((cor1_p83 (D := D) (E' := E')).out 1 5).2 fun x y h => hE' x y ?_)
  rintro x' ⟨hx', hrx⟩ y' ⟨hy', hry⟩
  exact h ⟨x', hx'⟩ ⟨y', hy'⟩ (hr x' x hrx) (hr y' y hry)

end Density

/-! ### Transposes (pages 87–98) -/

section Transposes

variable {E E' : Type*} {D : Disposition E} {D' : Disposition E'}

/-- `ᾱ(A) = ⋃_{x ∈ A} α(x)`, the extension of a correspondence `α : E → 𝔓(E')` to the parts of
`E` (page 88). -/
def bar (α : E → Set E') (A : Set E) : Set E' := ⋃ x ∈ A, α x

lemma bar_singleton (α : E → Set E') (x : E) : bar α {x} = α x := by simp [bar]

lemma bar_mono (α : E → Set E') {A B : Set E} (h : A ⊆ B) : bar α A ⊆ bar α B :=
  Set.biUnion_subset_biUnion_left h

lemma subset_bar (α : E → Set E') {A : Set E} {x : E} (hx : x ∈ A) : α x ⊆ bar α A :=
  Set.subset_biUnion_of_mem (u := α) hx

lemma sdisj_bar_left {α : E → Set E'} {A : Set E} {B : Set E'} :
    D'.SDisj (bar α A) B ↔ ∀ x ∈ A, D'.SDisj (α x) B := by
  simp only [SDisj, bar, Set.mem_iUnion]
  exact ⟨fun h x hx y hy => h y ⟨x, hx, hy⟩, fun h y ⟨x, hx, hy⟩ => h x hx y hy⟩

lemma sdisj_bar_right {β : E' → Set E} {A : Set E} {A' : Set E'} :
    D.SDisj A (bar β A') ↔ ∀ x' ∈ A', D.SDisj A (β x') := by
  rw [sdisj_comm, sdisj_bar_left]
  exact forall₂_congr fun _ _ => sdisj_comm

lemma sdisj_singleton_left {x : E} {B : Set E} : D.SDisj {x} B ↔ ∀ y ∈ B, D.disj x y := by
  simp [SDisj]

lemma sdisj_singleton_right {x : E} {B : Set E} : D.SDisj B {x} ↔ ∀ y ∈ B, D.disj y x := by
  simp [SDisj]

variable (D D') in
/-- **Transposes (page 89, condition (i) of Proposition 3).** `α : E → 𝔓(E')` and
`β : E' → 𝔓(E)` are transposes of each other when `x |o| β(x') ↔ α(x) |o| x'`. -/
def Transposes (α : E → Set E') (β : E' → Set E) : Prop :=
  ∀ x x', D.SDisj {x} (β x') ↔ D'.SDisj (α x) {x'}

/-- The common step of Proposition 3 and of its corollary: under (ii) of Proposition 3, the
parts `ᾱ(A)` and `ᾱ(supp° A)` have the same orthogonal, hence the same support (page 91). -/
lemma cosupp_bar_supp {α : E → Set E'} {β : E' → Set E}
    (h : ∀ A A', D'.SDisj (bar α A) A' ↔ D.SDisj A (bar β A')) (A : Set E) :
    D'.cosupp (bar α (D.supp A)) = D'.cosupp (bar α A) := by
  ext y
  rw [mem_cosupp_iff, mem_cosupp_iff, h, h, sdisj_supp_left]

lemma supp_bar_supp {α : E → Set E'} {β : E' → Set E}
    (h : ∀ A A', D'.SDisj (bar α A) A' ↔ D.SDisj A (bar β A')) (A : Set E) :
    D'.supp (bar α (D.supp A)) = D'.supp (bar α A) :=
  congrArg D'.cosupp (cosupp_bar_supp h A)

/-- **Proposition 3 (page 89).** For `α : E → 𝔓(E')` and `β : E' → 𝔓(E)`, the following are
equivalent: (i) `x |o| β(x') ↔ α(x) |o| x'`; (ii) `A |o| β̄(A') ↔ ᾱ(A) |o| A'` for all parts;
(iii) a) with `α_*(A) = supp°(ᾱ A)`, `β_*(A') = supp°(β̄ A')`, `A |o| β_*(A') ↔ α_*(A) |o| A'`
for supports `A`, `A'`, and b) `α_*(supp° A) = supp°(ᾱ A)`, `β_*(supp° A') = supp°(β̄ A')` for
all parts. -/
@[montpellier "156-9, 89"]
theorem prop3 (α : E → Set E') (β : E' → Set E) :
    List.TFAE [Transposes D D' α β,
      ∀ A A', D.SDisj A (bar β A') ↔ D'.SDisj (bar α A) A',
      (∀ A A', D.supp A = A → D'.supp A' = A' →
          (D.SDisj A (D.supp (bar β A')) ↔ D'.SDisj (D'.supp (bar α A)) A')) ∧
        (∀ A, D'.supp (bar α (D.supp A)) = D'.supp (bar α A)) ∧
        ∀ A', D.supp (bar β (D'.supp A')) = D.supp (bar β A')] := by
  tfae_have 2 → 1 := fun h x x' => by
    simpa only [bar_singleton] using h {x} {x'}
  tfae_have 1 → 2 := fun h A A' => by
    rw [sdisj_bar_right, sdisj_bar_left]
    constructor
    · intro H x hx y hy x' hx'
      exact sdisj_singleton_right.1 ((h x x').1 (sdisj_singleton_left.2 fun z hz =>
        H x' hx' x hx z hz)) y hy
    · intro H x' hx' x hx z hz
      exact sdisj_singleton_left.1 ((h x x').2 (sdisj_singleton_right.2 fun y hy =>
        H x hx y hy x' hx')) z hz
  tfae_have 2 → 3 := by
    intro h
    have h1 : ∀ A A', D'.SDisj (bar α A) A' ↔ D.SDisj A (bar β A') := fun A A' => (h A A').symm
    have h2 : ∀ A' A, D.SDisj (bar β A') A ↔ D'.SDisj A' (bar α A) := fun A' A => by
      rw [sdisj_comm, h, sdisj_comm]
    refine ⟨fun A A' _ _ => ?_, supp_bar_supp h1, supp_bar_supp h2⟩
    rw [sdisj_supp_right, sdisj_supp_left, h]
  tfae_have 3 → 2 := by
    rintro ⟨ha, hb, hc⟩ A A'
    rw [← sdisj_supp_left, ← sdisj_supp_right, ← hc, ha _ _ (supp_supp A) (supp_supp A'),
      hb, sdisj_supp_left, sdisj_supp_right]
  tfae_finish

/-- **Corollaire (page 91).** If `α` and `β` are transposes, `ᾱ(A)` and `ᾱ(supp° A)` have the
same support for every part `A` of `E`, and likewise for `β`. -/
@[montpellier "156-9, 91"]
theorem cor_p91 {α : E → Set E'} {β : E' → Set E} (h : Transposes D D' α β) :
    (∀ A, D'.supp (bar α (D.supp A)) = D'.supp (bar α A)) ∧
      ∀ A', D.supp (bar β (D'.supp A')) = D.supp (bar β A') := by
  have h3 := ((prop3 (D := D) (D' := D') α β).out 1 3).1 h
  exact h3.2

/-- **Corollaire (page 92), the special case `A = {x}`.** `α_*(supp°_E {x}) = supp°_E'(α x)`. -/
@[montpellier "156-9, 92"]
theorem cor_p91_sigma {α : E → Set E'} {β : E' → Set E} (h : Transposes D D' α β) (x : E) :
    D'.supp (bar α (D.supp {x})) = D'.supp (α x) := by
  rw [(cor_p91 h).1, bar_singleton]

/-- `α_* : Σ_E → Σ_E'`, `S ↦ supp°_E'(ᾱ S)` (pages 89 and 94). -/
def alphaStar (D' : Disposition E') (α : E → Set E') (S : D.Supports) : D'.Supports :=
  ⟨D'.supp (bar α S.val), supp_supp _⟩

/-- **Page 92, the formula valid for every `α`.** `α_*(S) = Sup_{x ∈ S} α'(x)` in `Σ_E'`, with
`α'(x) = supp°_E'(α x)`. -/
@[montpellier "156-9, 92"]
theorem alphaStar_eq_iSup (α : E → Set E') (S : D.Supports) :
    alphaStar D' α S = ⨆ x ∈ S.val, (⟨D'.supp (α x), supp_supp _⟩ : D'.Supports) := by
  apply Subtype.ext
  change D'.supp (bar α S.val) = _
  rw [biSup_val]
  exact (supp_biUnion_supp S.val α).symm

/-- **Uniqueness of the transpose (pages 90 and 93).** Two transposes of `α` have the same
supports `β'(x') = supp°_E(β x')`, hence the same `β_*`. -/
@[montpellier "156-9, 90"]
theorem transpose_unique {α : E → Set E'} {β₁ β₂ : E' → Set E} (h₁ : Transposes D D' α β₁)
    (h₂ : Transposes D D' α β₂) (x' : E') : D.supp (β₁ x') = D.supp (β₂ x') := by
  refine congrArg D.cosupp (Set.ext fun x => ?_)
  rw [mem_cosupp_iff, mem_cosupp_iff, sdisj_comm, h₁, ← h₂, sdisj_comm]

/-- `γ(x') = {x | α(x) |o| x'}` (page 94, condition (iv)). -/
def gammaP (D' : Disposition E') (α : E → Set E') (x' : E') : Set E := {x | D'.SDisj (α x) {x'}}

lemma alphaStar_sSup_val (α : E → Set E') (F : Set D.Supports) :
    (sSup (alphaStar D' α '' F)).val = D'.supp (bar α (⋃ S ∈ F, S.val)) := by
  rw [sSup_val, Set.biUnion_image]
  change D'.supp (⋃ S ∈ F, D'.supp (bar α S.val)) = _
  rw [supp_biUnion_supp F (fun S => bar α S.val)]
  congr 1
  ext y
  simp [bar]

/-- **Proposition 4 (page 94).** For `α : E → 𝔓(E')`, with `α_*(S) = supp°_E'(ᾱ S)`, the
following are equivalent: (i) `α` has a transpose; (ii) `α_*(supp° A) = supp°(ᾱ A)` for every
part `A`; (iii) `{x | α(x) ⊆ S'}` is a support for every support `S'` of `E'`; (iv)
`γ(x') = {x | α(x) |o| x'}` is a support for every `x'`; (v) a) `α_*` commutes with arbitrary Sup
and b) `α_*(supp° {x}) = supp°(α x)`. The numbering is the page's final one ((v) was first (ii)). -/
@[montpellier "156-9, 94–96"]
theorem prop4 (α : E → Set E') :
    List.TFAE [∃ β, Transposes D D' α β,
      ∀ A, D'.supp (bar α (D.supp A)) = D'.supp (bar α A),
      ∀ S', D'.supp S' = S' → D.supp {x | α x ⊆ S'} = {x | α x ⊆ S'},
      ∀ x', D.supp (gammaP D' α x') = gammaP D' α x',
      (∀ F : Set D.Supports, alphaStar D' α (sSup F) = sSup (alphaStar D' α '' F)) ∧
        ∀ x, (alphaStar D' α (D.sigma x)).val = D'.supp (α x)] := by
  tfae_have 1 → 2 := fun ⟨_, h⟩ => (cor_p91 h).1
  tfae_have 2 → 3 := by
    intro h S' hS'
    refine Set.Subset.antisymm (fun x hx => ?_) (subset_supp _)
    have hsub : bar α {x | α x ⊆ S'} ⊆ S' := Set.iUnion₂_subset fun _ h => h
    calc α x ⊆ bar α (D.supp {x | α x ⊆ S'}) := subset_bar α hx
      _ ⊆ D'.supp (bar α (D.supp {x | α x ⊆ S'})) := subset_supp _
      _ = D'.supp (bar α {x | α x ⊆ S'}) := h _
      _ ⊆ S' := (supp_mono hsub).trans hS'.le
  tfae_have 3 → 4 := by
    intro h x'
    have : gammaP D' α x' = {x | α x ⊆ D'.cosupp {x'}} := by
      ext x
      change D'.SDisj (α x) {x'} ↔ α x ⊆ D'.cosupp {x'}
      rw [sdisj_comm, sdisj_iff_subset_cosupp]
    rw [this]
    exact h _ (supp_cosupp _)
  tfae_have 4 → 1 := by
    intro h
    refine ⟨fun x' => D.cosupp (gammaP D' α x'), fun x x' => ?_⟩
    rw [sdisj_comm, ← mem_cosupp_iff]
    change x ∈ D.supp (gammaP D' α x') ↔ _
    rw [h]
    rfl
  tfae_have 2 → 5 := by
    intro h
    refine ⟨fun F => Subtype.ext ?_, fun x => ?_⟩
    · rw [alphaStar_sSup_val]
      change D'.supp (bar α (sSup F).val) = _
      rw [sSup_val, h]
    · change D'.supp (bar α (D.supp {x})) = _
      rw [h, bar_singleton]
  tfae_have 5 → 2 := by
    rintro ⟨ha, hb⟩ A
    have hA : (⟨D.supp A, supp_supp A⟩ : D.Supports) = sSup (D.sigma '' A) :=
      Subtype.ext (by rw [sSup_image, biSup_sigma_val])
    have key := congrArg Subtype.val (ha (D.sigma '' A))
    rw [← hA, sSup_val, Set.biUnion_image, Set.biUnion_image] at key
    simp only [hb] at key
    rw [supp_biUnion_supp] at key
    exact key
  tfae_finish

end Transposes

/-! ### The set-theoretic analogy (pages 103–105): comorphisms and morphisms -/

section Sets

variable {E E' : Type*} {φ : Set E → Set E'}

/-- `α_* : 𝔓(E) → 𝔓(E')` commutes with arbitrary Sup (page 104). -/
def CommSup (φ : Set E → Set E') : Prop := ∀ F : Set (Set E), φ (⋃₀ F) = ⋃ S ∈ F, φ S

variable (φ) in
/-- The graph `Γ ⊆ E × E'` of the correspondence `α_*` (page 104): the pairs with
`x' ∈ α_*({x})`. -/
def Graph : Type _ := {p : E × E' // p.2 ∈ φ {p.1}}

/-- The projection `f : Γ → E`. -/
def Graph.f (p : Graph φ) : E := p.val.1

/-- The projection `f' : Γ → E'`. -/
def Graph.f' (p : Graph φ) : E' := p.val.2

/-- The transpose `β_* : 𝔓(E') → 𝔓(E)`, `S' ↦ f(f'⁻¹(S'))` (pages 103–105). -/
def betaStarSet (φ : Set E → Set E') (S' : Set E') : Set E :=
  Graph.f '' (Graph.f' (φ := φ) ⁻¹' S')

variable (hφ : CommSup φ)
include hφ

lemma mem_apply {A : Set E} {x' : E'} : x' ∈ φ A ↔ ∃ x ∈ A, x' ∈ φ {x} := by
  have : A = ⋃₀ ((fun x => ({x} : Set E)) '' A) := by simp
  rw [this, hφ, Set.biUnion_image]
  simp

/-- **Page 104.** `α_*(A) = f'(f⁻¹(A))`. -/
@[montpellier "156-9, 104"]
theorem apply_eq_graph (A : Set E) : φ A = Graph.f' '' (Graph.f (φ := φ) ⁻¹' A) := by
  ext x'
  rw [mem_apply hφ]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨(x, x'), h⟩, hx, rfl⟩
  · rintro ⟨⟨⟨x, y⟩, h⟩, hx, rfl⟩
    exact ⟨x, hx, h⟩

/-- `β_*` is the transpose of `α_*`: `α_*(A) |o| A' ↔ A |o| β_*(A')` (page 88). -/
theorem betaStarSet_transpose (A : Set E) (A' : Set E') :
    Disjoint (φ A) A' ↔ Disjoint A (betaStarSet φ A') := by
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · rintro h x hx ⟨⟨⟨y, y'⟩, hp⟩, hy', rfl⟩
    exact h ((mem_apply hφ).2 ⟨y, hx, hp⟩) hy'
  · intro h x' hx' hA'
    obtain ⟨x, hx, hp⟩ := (mem_apply hφ).1 hx'
    exact h hx ⟨⟨(x, x'), hp⟩, hA', rfl⟩

lemma apply_mono {A B : Set E} (h : A ⊆ B) : φ A ⊆ φ B := fun _ hx' => by
  obtain ⟨x, hx, h'⟩ := (mem_apply hφ).1 hx'
  exact (mem_apply hφ).2 ⟨x, h hx, h'⟩

lemma apply_empty : φ ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by simpa using (mem_apply hφ).1 h

lemma apply_union (A B : Set E) : φ (A ∪ B) = φ A ∪ φ B := by
  ext x'
  rw [Set.mem_union, mem_apply hφ, mem_apply hφ (A := A), mem_apply hφ (A := B)]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    exacts [Or.inl ⟨x, hx, h⟩, Or.inr ⟨x, hx, h⟩]
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    exacts [⟨x, Or.inl hx, h⟩, ⟨x, Or.inr hx, h⟩]

omit hφ in
lemma injective_f'_iff :
    Function.Injective (Graph.f' (φ := φ)) ↔ ∀ x y x', x' ∈ φ {x} → x' ∈ φ {y} → x = y := by
  constructor
  · intro h x y x' hx hy
    exact congrArg (fun p : E × E' => p.1)
      (congrArg Subtype.val (@h ⟨(x, x'), hx⟩ ⟨(y, x'), hy⟩ rfl))
  · rintro h ⟨⟨x, x'⟩, hx⟩ ⟨⟨y, y'⟩, hy⟩ (rfl : x' = y')
    obtain rfl := h x y x' hx hy
    rfl

lemma surjective_f'_iff : Function.Surjective (Graph.f' (φ := φ)) ↔ φ Set.univ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  refine forall_congr' fun x' => ?_
  rw [mem_apply hφ]
  exact ⟨fun ⟨⟨⟨x, y⟩, h⟩, hy⟩ => ⟨x, trivial, hy ▸ h⟩, fun ⟨x, _, h⟩ => ⟨⟨(x, x'), h⟩, rfl⟩⟩

lemma surjective_f_iff : Function.Surjective (Graph.f (φ := φ)) ↔ ∀ S, φ S = ∅ → S = ∅ := by
  constructor
  · intro h S hS
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨⟨⟨y, y'⟩, hp⟩, rfl⟩ := h x
    have : y' ∈ φ S := (mem_apply hφ).2 ⟨y, hx, hp⟩
    simp [hS] at this
  · intro h x
    have hne : (φ {x}).Nonempty := Set.ne_empty_iff_nonempty.1 fun h' => by
      simpa using h {x} h'
    obtain ⟨x', hx'⟩ := hne
    exact ⟨⟨(x, x'), hx'⟩, rfl⟩

/-- **A) (page 104).** For `α_* : 𝔓(E) → 𝔓(E')` commuting with arbitrary Sup, of graph
`E ← Γ → E'`, the following are equivalent: (i) `α_*` respects disjunction; (ii) it commutes with
`S ∧ T`; (ii) bis, it commutes with `⋀_{i ∈ I} S_i` for `I ≠ ∅`; (ii′) it commutes with
`S ∧ ∁ T`; (iii′) the same for `T ≤ S`; (iv) `f'` is injective. Our transcription puts the two
forms of (ii) on one line, the second transcription numbers them (ii) and (ii′), and the next two
(iii′) and (iii″). -/
@[montpellier "156-9, 104"]
theorem A_p104 :
    List.TFAE [∀ S T, Disjoint S T → Disjoint (φ S) (φ T),
      ∀ S T, φ (S ∩ T) = φ S ∩ φ T,
      ∀ F : Set (Set E), F.Nonempty → φ (⋂₀ F) = ⋂ S ∈ F, φ S,
      ∀ S T, φ (S \ T) = φ S \ φ T,
      ∀ S T, T ⊆ S → φ (S \ T) = φ S \ φ T,
      Function.Injective (Graph.f' (φ := φ))] := by
  rw [injective_f'_iff]
  tfae_have 1 → 6 := by
    intro h x y x' hx hy
    by_contra hxy
    exact Set.disjoint_left.1 (h {x} {y} (Set.disjoint_singleton.2 hxy)) hx hy
  tfae_have 6 → 3 := by
    rintro h F ⟨S₀, hS₀⟩
    refine Set.Subset.antisymm (Set.subset_iInter₂ fun S hS =>
      apply_mono hφ (Set.sInter_subset_of_mem hS)) fun x' hx' => ?_
    rw [Set.mem_iInter₂] at hx'
    obtain ⟨x, hx, hxx⟩ := (mem_apply hφ).1 (hx' S₀ hS₀)
    refine (mem_apply hφ).2 ⟨x, fun S hS => ?_, hxx⟩
    obtain ⟨y, hy, hyy⟩ := (mem_apply hφ).1 (hx' S hS)
    exact h x y x' hxx hyy ▸ hy
  tfae_have 3 → 2 := fun h S T => by
    simpa [Set.sInter_pair] using h {S, T} ⟨S, by simp⟩
  tfae_have 2 → 1 := fun h S T hST => by
    rw [Set.disjoint_iff_inter_eq_empty, ← h, Set.disjoint_iff_inter_eq_empty.1 hST,
      apply_empty hφ]
  tfae_have 6 → 4 := by
    intro h S T
    ext x'
    rw [Set.mem_sdiff, mem_apply hφ, mem_apply hφ (A := S), mem_apply hφ (A := T)]
    constructor
    · rintro ⟨x, ⟨hxS, hxT⟩, hx⟩
      exact ⟨⟨x, hxS, hx⟩, fun ⟨y, hy, hy'⟩ => hxT (h x y x' hx hy' ▸ hy)⟩
    · rintro ⟨⟨x, hxS, hx⟩, hT⟩
      exact ⟨x, ⟨hxS, fun hxT => hT ⟨x, hxT, hx⟩⟩, hx⟩
  tfae_have 4 → 5 := fun h S T _ => h S T
  tfae_have 5 → 6 := by
    intro h x y x' hx hy
    by_contra hxy
    have e := h {x, y} {y} (by simp)
    have : ({x, y} : Set E) \ {y} = {x} := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h'⟩
        exacts [rfl, absurd rfl h']
      · rintro rfl
        exact ⟨Or.inl rfl, hxy⟩
    rw [this] at e
    have := e ▸ hx
    exact this.2 hy
  tfae_finish

/-- **B) (page 105).** The following are equivalent: (i) `α_*(1_E) = 1_E'`; (ii) the transpose
`β_*` kills no non-empty part; (iii) `f'` is surjective. -/
@[montpellier "156-9, 105"]
theorem B_p105 :
    List.TFAE [φ Set.univ = Set.univ, ∀ S', betaStarSet φ S' = ∅ → S' = ∅,
      Function.Surjective (Graph.f' (φ := φ))] := by
  tfae_have 1 ↔ 3 := (surjective_f'_iff hφ).symm
  tfae_have 3 → 2 := by
    intro h S' hS'
    refine Set.eq_empty_of_forall_notMem fun x' hx' => ?_
    obtain ⟨p, rfl⟩ := h x'
    have : Graph.f p ∈ betaStarSet φ S' := ⟨p, hx', rfl⟩
    rw [hS'] at this
    exact this
  tfae_have 2 → 3 := by
    intro h x'
    by_contra hx
    have := h {x'} (Set.eq_empty_of_forall_notMem fun _ ⟨p, hp, _⟩ => hx ⟨p, hp⟩)
    simp at this
  tfae_finish

lemma apply_inter_of_compl (h : ∀ S, φ Sᶜ = (φ S)ᶜ) (S T : Set E) :
    φ (S ∩ T) = φ S ∩ φ T := by
  rw [← compl_compl (S ∩ T), Set.compl_inter, h, apply_union hφ, h, h, Set.compl_union,
    compl_compl, compl_compl]

/-- **Corollaire 1 (pages 104–105).** The following are equivalent: (i) `α_*` respects
disjunction and `α_*(1) = 1`; (ii) it commutes with `S ∧ T` and `α_*(1) = 1`; (ii′) it commutes
with finite Inf; (ii″) with arbitrary Inf; (iii) it commutes with `∁`, i.e. `f' : Γ → E'` is
bijective; (iv) `α` is a comorphism, `α_*(A) = g⁻¹(A)` for a map `g : E' → E`. Both
transcriptions read `f' : Γ ≃ E'` in (iii) and `g = f f'⁻¹` in (iv) (`cor1_p104_g`). -/
@[montpellier "156-9, 104–105"]
theorem cor1_p104 :
    List.TFAE [(∀ S T, Disjoint S T → Disjoint (φ S) (φ T)) ∧ φ Set.univ = Set.univ,
      (∀ S T, φ (S ∩ T) = φ S ∩ φ T) ∧ φ Set.univ = Set.univ,
      ∀ (n : ℕ) (S : Fin n → Set E), φ (⋂ i, S i) = ⋂ i, φ (S i),
      ∀ F : Set (Set E), φ (⋂₀ F) = ⋂ S ∈ F, φ S,
      ∀ S, φ Sᶜ = (φ S)ᶜ,
      Function.Bijective (Graph.f' (φ := φ)),
      ∃ g : E' → E, ∀ A, φ A = g ⁻¹' A] := by
  have hA := A_p104 hφ
  have hA16 := hA.out 1 6
  have hA21 := hA.out 2 1
  tfae_have 1 → 6 := fun ⟨h1, h2⟩ =>
    ⟨hA16.1 h1, (surjective_f'_iff hφ).2 h2⟩
  tfae_have 6 → 7 := by
    intro hb
    refine ⟨Graph.f ∘ (Equiv.ofBijective _ hb).symm, fun A => ?_⟩
    rw [apply_eq_graph hφ]
    ext x'
    constructor
    · rintro ⟨p, hp, rfl⟩
      change Graph.f ((Equiv.ofBijective _ hb).symm (Graph.f' p)) ∈ A
      rwa [show Graph.f' p = Equiv.ofBijective _ hb p from rfl, Equiv.symm_apply_apply]
    · intro hx'
      exact ⟨(Equiv.ofBijective _ hb).symm x', hx', (Equiv.ofBijective _ hb).apply_symm_apply x'⟩
  tfae_have 7 → 4 := fun ⟨g, hg⟩ F => by
    rw [hg, Set.preimage_sInter]
    simp only [hg]
  tfae_have 4 → 3 := fun h n S => by
    rw [← Set.sInter_range, h, Set.biInter_range]
  tfae_have 3 → 2 := fun h => by
    refine ⟨fun S T => ?_, ?_⟩
    · have e := h 2 ![S, T]
      have e1 : (⋂ i, ![S, T] i) = S ∩ T := by ext; simp [Fin.forall_fin_two]
      have e2 : (⋂ i, φ (![S, T] i)) = φ S ∩ φ T := by ext; simp [Fin.forall_fin_two]
      rwa [e1, e2] at e
    · simpa using h 0 Fin.elim0
  tfae_have 2 → 1 := fun ⟨h1, h2⟩ => ⟨hA21.1 h1, h2⟩
  tfae_have 7 → 5 := fun ⟨g, hg⟩ S => by
    rw [hg, hg, Set.preimage_compl]
  tfae_have 5 → 2 := fun h => by
    refine ⟨apply_inter_of_compl hφ h, ?_⟩
    rw [← Set.compl_empty, h, apply_empty hφ, Set.compl_empty]
  tfae_finish

/-- **Corollaire 1 (page 105), the map `g`.** When `f'` is bijective, `α_*(A) = g⁻¹(A)` with
`g = f ∘ f'⁻¹ : E' → E`. -/
@[montpellier "156-9, 105"]
theorem cor1_p104_g (hb : Function.Bijective (Graph.f' (φ := φ))) (A : Set E) :
    φ A = (Graph.f ∘ (Equiv.ofBijective _ hb).symm) ⁻¹' A := by
  rw [apply_eq_graph hφ]
  ext x'
  constructor
  · rintro ⟨p, hp, rfl⟩
    change Graph.f ((Equiv.ofBijective _ hb).symm (Graph.f' p)) ∈ A
    rwa [show Graph.f' p = Equiv.ofBijective _ hb p from rfl, Equiv.symm_apply_apply]
  · intro hx'
    exact ⟨(Equiv.ofBijective _ hb).symm x', hx', (Equiv.ofBijective _ hb).apply_symm_apply x'⟩

/-- **Corollaire 2 (page 105).** The following are equivalent: (i) `α_*` respects disjunction
faithfully, `S |o| T ↔ α_*(S) |o| α_*(T)`; (ii) it respects disjunction and kills no non-empty
part; (iii) `α` is a comorphism along a surjection followed by an injective morphism: `f` is
surjective and `f'` injective. (The surjection is `g` in our transcription, `f` in the second.) -/
@[montpellier "156-9, 105"]
theorem cor2_p105 :
    List.TFAE [∀ S T, Disjoint S T ↔ Disjoint (φ S) (φ T),
      (∀ S T, Disjoint S T → Disjoint (φ S) (φ T)) ∧ ∀ S, φ S = ∅ → S = ∅,
      Function.Surjective (Graph.f (φ := φ)) ∧ Function.Injective (Graph.f' (φ := φ))] := by
  have hA := A_p104 hφ
  have hA16 := hA.out 1 6
  tfae_have 1 → 2 := fun h => ⟨fun S T => (h S T).1, fun S hS =>
    disjoint_self.1 ((h S S).2 (by rw [hS]; exact Set.empty_disjoint _))⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ => ⟨(surjective_f_iff hφ).2 h2, hA16.1 h1⟩
  tfae_have 3 → 1 := by
    rintro ⟨hf, hf'⟩ S T
    refine ⟨hA16.2 hf' S T, fun h => Set.disjoint_left.2 fun x hS hT => ?_⟩
    obtain ⟨⟨⟨y, y'⟩, hp⟩, rfl⟩ := hf x
    exact Set.disjoint_left.1 h ((mem_apply hφ).2 ⟨y, hS, hp⟩) ((mem_apply hφ).2 ⟨y, hT, hp⟩)
  tfae_finish

/-- **Corollaire 3 (page 105).** The following are equivalent: (i) `α_*` commutes with `∁` and
kills no non-empty part; (ii) it respects disjunction faithfully and `α_*(1) = 1`; (iii) `α` is
the comorphism of a surjection `g : E' → E`, `α_*(A) = g⁻¹(A)`. -/
@[montpellier "156-9, 105"]
theorem cor3_p105 :
    List.TFAE [(∀ S, φ Sᶜ = (φ S)ᶜ) ∧ ∀ S, φ S = ∅ → S = ∅,
      (∀ S T, Disjoint S T ↔ Disjoint (φ S) (φ T)) ∧ φ Set.univ = Set.univ,
      ∃ g : E' → E, Function.Surjective g ∧ ∀ A, φ A = g ⁻¹' A] := by
  have h51 := (cor1_p104 hφ).out 5 1
  have h21 := (cor2_p105 hφ).out 2 1
  have h13 := (cor2_p105 hφ).out 1 3
  tfae_have 1 → 2 := fun ⟨hc, hk⟩ => by
    obtain ⟨hd, hu⟩ := h51.1 hc
    exact ⟨h21.1 ⟨hd, hk⟩, hu⟩
  tfae_have 2 → 3 := fun ⟨hf, hu⟩ => by
    obtain ⟨hs, hi⟩ := h13.1 hf
    have hb : Function.Bijective (Graph.f' (φ := φ)) := ⟨hi, (surjective_f'_iff hφ).2 hu⟩
    refine ⟨Graph.f ∘ (Equiv.ofBijective _ hb).symm, hs.comp (Equiv.surjective _),
      cor1_p104_g hφ hb⟩
  tfae_have 3 → 1 := fun ⟨g, hg, h⟩ => by
    refine ⟨fun S => by rw [h, h, Set.preimage_compl], fun S hS => ?_⟩
    rw [h] at hS
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨x', rfl⟩ := hg x
    have : x' ∈ g ⁻¹' S := hx
    rw [hS] at this
    exact this
  tfae_finish

end Sets

/-! ### Commensurable families (pages 114–121) -/

section Commensurable

variable {S : Type*} [CompleteLattice S] [Spatios S]

/-- A part of a spatios stable by arbitrary Sup, Inf and `∁`, which is a Boolean algebra for
the induced order and `∁` (page 114, condition (i)). « Boolean » is formalised as
distributivity: `∁` is then a complement by Spat 3. -/
def IsBoolSub (T : Set S) : Prop :=
  (∀ F ⊆ T, sSup F ∈ T) ∧ (∀ F ⊆ T, sInf F ∈ T) ∧ (∀ x ∈ T, cpl x ∈ T) ∧
    ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z

/-- A *commensurable* part (pages 119–120): one contained in a sub-spatios that is a Boolean
algebra. -/
def Commensurable (A : Set S) : Prop := ∃ T, A ⊆ T ∧ IsBoolSub T

lemma Commensurable.mono {A B : Set S} (h : Commensurable A) (hBA : B ⊆ A) :
    Commensurable B :=
  let ⟨T, hT, hT'⟩ := h
  ⟨T, hBA.trans hT, hT'⟩

namespace IsBoolSub

variable {T : Set S} (hT : IsBoolSub T)
include hT

lemma sSup_mem {F : Set S} (h : F ⊆ T) : sSup F ∈ T := hT.1 F h

lemma cpl_mem {x : S} (hx : x ∈ T) : cpl x ∈ T := hT.2.2.1 x hx

lemma bot_mem : (⊥ : S) ∈ T := sSup_empty (α := S) ▸ hT.sSup_mem (Set.empty_subset T)

lemma sup_mem {x y : S} (hx : x ∈ T) (hy : y ∈ T) : x ⊔ y ∈ T :=
  sSup_pair (a := x) (b := y) ▸ hT.sSup_mem (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))

lemma inf_mem {x y : S} (hx : x ∈ T) (hy : y ∈ T) : x ⊓ y ∈ T :=
  sInf_pair (a := x) (b := y) ▸ hT.2.1 _ (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))

/-- In a Boolean sub-spatios, a complement of `x` is `∁ x`. -/
lemma eq_cpl {x y : S} (hx : x ∈ T) (hy : y ∈ T) (h1 : x ⊓ y = ⊥) (h2 : x ⊔ y = ⊤) :
    y = cpl x := by
  have hc := hT.cpl_mem hx
  have d := hT.2.2.2
  calc y = y ⊓ (x ⊔ cpl x) := by rw [sup_cpl, inf_top_eq]
    _ = y ⊓ x ⊔ y ⊓ cpl x := d y hy x hx _ hc
    _ = cpl x ⊓ y := by rw [inf_comm y x, h1, bot_sup_eq, inf_comm]
    _ = cpl x ⊓ x ⊔ cpl x ⊓ y := by rw [inf_comm (cpl x) x, spat3, bot_sup_eq]
    _ = cpl x ⊓ (x ⊔ y) := (d _ hc x hx y hy).symm
    _ = cpl x := by rw [h2, inf_top_eq]

lemma gen_subset {G : Set S} (hG : G ⊆ T) {x : S} (hx : Gen G x) : x ∈ T := by
  induction hx with
  | base h => exact hG h
  | sup _ _ ih1 ih2 => exact hT.sup_mem ih1 ih2
  | inf _ _ ih1 ih2 => exact hT.inf_mem ih1 ih2
  | compl _ ih => exact hT.cpl_mem ih

end IsBoolSub

lemma sInf_eq_cpl_sSup (F : Set S) : sInf F = cpl (sSup (cpl '' F)) := by
  rw [cpl_sSup, iInf_image, sInf_eq_iInf]
  simp only [cpl_cpl]

/-! #### Lemme 1 and Corollaire 1 (pages 114–115) -/

variable {I : Type*}

/-- `e_J = Sup_{i ∈ J} e_i` (page 114). -/
def eJ (e : I → S) (J : Set I) : S := ⨆ i ∈ J, e i

lemma eJ_le_cpl {e : I → S} (hd : ∀ i j, i ≠ j → e i ≤ cpl (e j)) {J K : Set I}
    (h : Disjoint J K) : eJ e J ≤ cpl (eJ e K) :=
  iSup₂_le fun i hi => le_cpl_comm.1 (iSup₂_le fun j hj =>
    hd j i fun hji => Set.disjoint_left.1 h hi (hji ▸ hj))

omit [Spatios S] in
lemma eJ_union (e : I → S) (J K : Set I) : eJ e (J ∪ K) = eJ e J ⊔ eJ e K := iSup_union

omit [Spatios S] in
lemma eJ_singleton (e : I → S) (i : I) : eJ e {i} = e i := by simp [eJ]

lemma eJ_inter {e : I → S} (hc : ∀ J, cpl (eJ e J) = eJ e Jᶜ) (J K : Set I) :
    eJ e (J ∩ K) = eJ e J ⊓ eJ e K := by
  apply cpl_injective
  rw [hc, cpl_inf, hc, hc, Set.compl_inter, eJ_union]

/-- Under (ii) of Lemme 1, the image of `J ↦ e_J` is a Boolean sub-spatios, the smallest one
containing the `e_i` (page 115). -/
@[montpellier "156-9, 115"]
theorem lemme1_p114_min {e : I → S} (hc : ∀ J, cpl (eJ e J) = eJ e Jᶜ) :
    IsBoolSub (Set.range (eJ e)) ∧
      ∀ T, Set.range e ⊆ T → IsBoolSub T → Set.range (eJ e) ⊆ T := by
  have hsSup : ∀ F ⊆ Set.range (eJ e), sSup F ∈ Set.range (eJ e) := fun F hF =>
    ⟨⋃₀ {J | eJ e J ∈ F}, by
      refine le_antisymm ?_ (sSup_le fun x hx => ?_)
      · rw [eJ, iSup_sUnion]
        exact iSup₂_le fun J hJ => le_sSup hJ
      · obtain ⟨J, rfl⟩ := hF hx
        change _ ≤ ⨆ i ∈ ⋃₀ {J | eJ e J ∈ F}, e i
        rw [iSup_sUnion]
        exact le_iSup₂ (f := fun J (_ : J ∈ {J | eJ e J ∈ F}) => ⨆ i ∈ J, e i) J hx⟩
  have hcpl : ∀ x ∈ Set.range (eJ e), cpl x ∈ Set.range (eJ e) := by
    rintro _ ⟨J, rfl⟩
    exact ⟨Jᶜ, (hc J).symm⟩
  refine ⟨⟨hsSup, fun F hF => ?_, hcpl, ?_⟩, fun T hT hT' => ?_⟩
  · rw [sInf_eq_cpl_sSup]
    exact hcpl _ (hsSup _ (by rintro _ ⟨x, hx, rfl⟩; exact hcpl x (hF hx)))
  · rintro _ ⟨J, rfl⟩ _ ⟨K, rfl⟩ _ ⟨L, rfl⟩
    rw [← eJ_union, ← eJ_inter hc, ← eJ_inter hc, ← eJ_inter hc, ← eJ_union,
      Set.inter_union_distrib_left]
  · rintro _ ⟨J, rfl⟩
    rw [eJ, ← sSup_image]
    exact hT'.sSup_mem ((Set.image_subset_range e J).trans hT)

/-- **Lemme 1 (page 114).** Let `(e_i)` be mutually disjoint elements of a spatios with
`Sup e_i = 1`. They lie in a sub-spatios that is a Boolean algebra iff `J ↦ e_J` commutes with
`∁`: `∁ e_J = e_{I ∖ J}`. (The page also asks the `e_i` to be non-zero; this is used only by the
NB, `lemme1_p114_nb`.) -/
@[montpellier "156-9, 114"]
theorem lemme1_p114 {e : I → S} (hd : ∀ i j, i ≠ j → e i ≤ cpl (e j))
    (htop : ⨆ i, e i = ⊤) :
    Commensurable (Set.range e) ↔ ∀ J, cpl (eJ e J) = eJ e Jᶜ := by
  refine ⟨fun ⟨T, hT, hT'⟩ J => ?_, fun hc => ⟨Set.range (eJ e), ?_, (lemme1_p114_min hc).1⟩⟩
  · have hJ : ∀ K, eJ e K ∈ T := fun K => by
      rw [eJ, ← sSup_image]
      exact hT'.sSup_mem ((Set.image_subset_range e K).trans hT)
    refine (hT'.eq_cpl (hJ J) (hJ Jᶜ) (le_bot_iff.1 ?_) ?_).symm
    · calc eJ e J ⊓ eJ e Jᶜ ≤ eJ e J ⊓ cpl (eJ e J) :=
            inf_le_inf_left _ (eJ_le_cpl hd disjoint_compl_left)
        _ = ⊥ := spat3 _
    · rw [← eJ_union, Set.union_compl_self, eJ, iSup_univ, htop]
  · rintro _ ⟨i, rfl⟩
    exact ⟨{i}, eJ_singleton e i⟩

/-- **Lemme 1 (page 114), NB.** When the `e_i` are non-zero, `J = {i | e_i ≤ e_J}`: the map
`J ↦ e_J` is injective. -/
@[montpellier "156-9, 114"]
theorem lemme1_p114_nb {e : I → S} (hd : ∀ i j, i ≠ j → e i ≤ cpl (e j))
    (hne : ∀ i, e i ≠ ⊥) : (∀ J i, e i ≤ eJ e J ↔ i ∈ J) ∧ Function.Injective (eJ e) := by
  have key : ∀ J i, e i ≤ eJ e J ↔ i ∈ J := fun J i => by
    refine ⟨fun h => ?_, fun h => le_iSup₂ (f := fun i (_ : i ∈ J) => e i) i h⟩
    by_contra hi
    have h2 : e i ≤ cpl (e i) :=
      h.trans ((eJ_le_cpl hd (Set.disjoint_singleton_right.2 hi)).trans_eq (by
        rw [eJ_singleton]))
    exact hne i (by simpa [inf_eq_left.2 h2] using spat3 (e i))
  refine ⟨key, fun J K h => Set.ext fun i => ?_⟩
  rw [← key, ← key, h]

/-- The family `(e_i)` completed by `e₀ = ∁ (Sup e_i)`, indexed by `I ⊔ {0}` (page 115). -/
def famExt (e : I → S) : Option I → S := fun o => o.elim (cpl (⨆ i, e i)) e

lemma famExt_disj {e : I → S} (hd : ∀ i j, i ≠ j → e i ≤ cpl (e j)) :
    ∀ i j, i ≠ j → famExt e i ≤ cpl (famExt e j) := by
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact cpl_le_cpl (le_iSup e j)
  · exact (le_iSup e i).trans_eq (cpl_cpl _).symm
  · exact hd i j fun h => hij (congrArg some h)

lemma famExt_top (e : I → S) : ⨆ o, famExt e o = ⊤ := by
  rw [iSup_option]
  exact sup_comm _ (⨆ i, e i) ▸ sup_cpl _

lemma eJ_famExt (e : I → S) (J : Set (Option I)) :
    eJ (famExt e) J = (⨆ (_ : none ∈ J), cpl (⨆ i, e i)) ⊔ eJ e (some ⁻¹' J) :=
  iSup_option _

/-- **Corollaire 1 (page 115).** For mutually disjoint `e_i` with `e = Sup e_i` possibly `≠ 1`,
the family completed by `e₀ = ∁ e` satisfies the lemma iff `∁ e_{I'} = e_{I''} ∨ e₀` for every
partition `I = I' ⊔ I''`, or equivalently `e_{I'} = e ∧ ∁ e_{I''}`. -/
@[montpellier "156-9, 115"]
theorem cor1_p115 {e : I → S} (hd : ∀ i j, i ≠ j → e i ≤ cpl (e j)) :
    (Commensurable (Set.range (famExt e)) ↔
      ∀ I' : Set I, cpl (eJ e I') = eJ e I'ᶜ ⊔ cpl (⨆ i, e i)) ∧
    ((∀ I' : Set I, cpl (eJ e I') = eJ e I'ᶜ ⊔ cpl (⨆ i, e i)) ↔
      ∀ I' : Set I, eJ e I' = (⨆ i, e i) ⊓ cpl (eJ e I'ᶜ)) := by
  refine ⟨?_, forall_congr' fun I' => ?_⟩
  · rw [lemme1_p114 (famExt_disj hd) (famExt_top e)]
    constructor
    · intro h I'
      have := h (some '' I')
      rw [eJ_famExt, eJ_famExt, Set.preimage_compl,
        Set.preimage_image_eq _ (Option.some_injective I)] at this
      have hn : none ∉ some '' I' := by simp
      have hn' : none ∈ (some '' I')ᶜ := hn
      rw [iSup_neg hn, iSup_pos hn', bot_sup_eq, sup_comm] at this
      exact this
    · intro h J
      rw [eJ_famExt, eJ_famExt, Set.preimage_compl]
      by_cases hn : none ∈ J
      · have hn' : none ∉ Jᶜ := fun h' => h' hn
        rw [iSup_pos hn, iSup_neg hn', bot_sup_eq]
        have := h (some ⁻¹' J)ᶜ
        rw [compl_compl] at this
        rw [← cpl_cpl (eJ e (some ⁻¹' J)ᶜ), this, sup_comm]
      · have hn' : none ∈ Jᶜ := hn
        rw [iSup_neg hn, iSup_pos hn', bot_sup_eq, h, sup_comm]
  · rw [cpl_sup_eq_iff, cpl_sup, cpl_cpl, inf_comm]

/-- An *admissible* part (page 115): its elements are mutually disjoint and
`Sup Y = Sup X ∧ ∁ Sup (X ∖ Y)` for every `Y ⊆ X` (the condition of Corollaire 1). -/
def Admissible (X : Set S) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ≤ cpl y) ∧ ∀ Y ⊆ X, sSup Y = sSup X ⊓ cpl (sSup (X \ Y))

/-- Admissible means: mutually disjoint, and commensurable once `∁ (Sup X)` is added. -/
lemma admissible_iff {X : Set S} : Admissible X ↔
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → x ≤ cpl y) ∧ Commensurable (insert (cpl (sSup X)) X) := by
  refine and_congr_right fun hX => ?_
  have hd : ∀ i j : X, i ≠ j → (i : S) ≤ cpl (j : S) := fun i j h =>
    hX _ i.property _ j.property (Subtype.coe_ne_coe.2 h)
  have hsup : (⨆ i : X, (i : S)) = sSup X := (sSup_eq_iSup' X).symm
  have hrange : Set.range (famExt (Subtype.val : X → S)) = insert (cpl (sSup X)) X := by
    ext x
    simp only [Set.mem_range, Option.exists, famExt, Option.elim, hsup, Set.mem_insert_iff,
      Subtype.exists, exists_prop, exists_eq_right]
    exact or_congr eq_comm Iff.rfl
  have himg : ∀ J : Set X, eJ Subtype.val J = sSup (Subtype.val '' J) := fun J => sSup_image.symm
  have hcompl : ∀ J : Set X, Subtype.val '' Jᶜ = X \ Subtype.val '' J := fun J => by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Subtype.exists, exists_and_right,
      exists_eq_right, Set.mem_sdiff, not_exists]
    exact ⟨fun ⟨h, h'⟩ => ⟨h, fun _ => h'⟩, fun ⟨h, h'⟩ => ⟨h, h' h⟩⟩
  rw [← hrange, (cor1_p115 hd).1, (cor1_p115 hd).2, hsup]
  constructor
  · intro h I'
    rw [himg, himg, hcompl, h _ (Subtype.coe_image_subset X I')]
  · intro h Y hY
    have hY' : Subtype.val '' (Subtype.val ⁻¹' Y : Set X) = Y := by
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 hY]
    have := h (Subtype.val ⁻¹' Y)
    rwa [himg, himg, hcompl, hY'] at this

/-! #### Lemme 2 (pages 117–118) -/

/-- A *discrete spatial figure* (page 117): a part formed of non-zero mutually disjoint
elements. -/
def IsDiscrete (A : Set S) : Prop := ∀ x ∈ A, x ≠ ⊥ ∧ ∀ y ∈ A, x ≠ y → x ≤ cpl y

/-- `B ≪ A` (page 117): every element of `B` lies under an element of `A`. -/
def FigLE (B A : Set S) : Prop := ∀ b ∈ B, ∃ a ∈ A, b ≤ a

/-- `a' = Sup B_a`, `B_a = {b ∈ B | b ≤ a}` (page 117). -/
def restP (B : Set S) (a : S) : S := sSup {b | b ∈ B ∧ b ≤ a}

/-- `a'' = a ∧ ∁ a'`, what is left of `a` outside `B` (page 117). -/
def restPP (B : Set S) (a : S) : S := a ⊓ cpl (restP B a)

/-- `B̂ = B ∪ {a'' | a ∈ A, a'' ≠ 0}` (page 118). -/
def bHat (A B : Set S) : Set S := B ∪ {x | ∃ a ∈ A, x = restPP B a ∧ x ≠ ⊥}

omit [Spatios S] in
lemma restP_le (B : Set S) (a : S) : restP B a ≤ a := sSup_le fun _ h => h.2

lemma restPP_le (B : Set S) (a : S) : restPP B a ≤ a := inf_le_left

omit [Spatios S] in
lemma le_restP {B : Set S} {a b : S} (hb : b ∈ B) (hba : b ≤ a) : b ≤ restP B a :=
  le_sSup ⟨hb, hba⟩

lemma restPP_le_cpl {B : Set S} {a b : S} (hb : b ∈ B) (hba : b ≤ a) :
    restPP B a ≤ cpl b :=
  inf_le_right.trans (cpl_le_cpl (le_restP hb hba))

lemma bHat_disj {A B : Set S} (hA : IsDiscrete A) (hB : IsDiscrete B) (hBA : FigLE B A) :
    ∀ x ∈ bHat A B, ∀ y ∈ bHat A B, x ≠ y → x ≤ cpl y := by
  -- `b ∈ B` against `a''`
  have key : ∀ b ∈ B, ∀ a ∈ A, b ≤ cpl (restPP B a) := fun b hb a ha => by
    obtain ⟨a₀, ha₀, hba₀⟩ := hBA b hb
    by_cases h : a₀ = a
    · subst h
      exact le_cpl_comm.1 (restPP_le_cpl hb hba₀)
    · exact hba₀.trans ((hA a₀ ha₀).2 a ha h |>.trans (cpl_le_cpl (restPP_le B a)))
  rintro x (hx | ⟨a, ha, rfl, -⟩) y (hy | ⟨a', ha', rfl, -⟩) hxy
  · exact (hB x hx).2 y hy hxy
  · exact key x hx a' ha'
  · exact le_cpl_comm.1 (key y hy a ha)
  · have haa : a ≠ a' := fun h => hxy (h ▸ rfl)
    exact (restPP_le B a).trans (((hA a ha).2 a' ha' haa).trans (cpl_le_cpl (restPP_le B a')))

lemma bHat_subset {A B T : Set S} (hT : IsBoolSub T) (hAB : A ∪ B ⊆ T) :
    insert (cpl (sSup (bHat A B))) (bHat A B) ⊆ T := by
  have hB : B ⊆ T := Set.subset_union_right.trans hAB
  have hb : bHat A B ⊆ T := by
    rintro x (hx | ⟨a, ha, rfl, -⟩)
    · exact hB hx
    · exact hT.inf_mem (hAB (Or.inl ha)) (hT.cpl_mem (hT.sSup_mem fun _ h => hB h.1))
  exact Set.insert_subset (hT.cpl_mem (hT.sSup_mem hb)) hb

lemma subset_of_bHat {A B T : Set S} (hT : IsBoolSub T) (ha : ∀ a ∈ A, a = restP B a ⊔ restPP B a)
    (h : bHat A B ⊆ T) : A ∪ B ⊆ T := by
  have hB : B ⊆ T := Set.subset_union_left.trans h
  rintro x (hx | hx)
  · rw [ha x hx]
    refine hT.sup_mem (hT.sSup_mem fun _ h => hB h.1) ?_
    by_cases h0 : restPP B x = ⊥
    · exact h0 ▸ hT.bot_mem
    · exact h (Or.inr ⟨x, hx, rfl, h0⟩)
  · exact hB hx

/-- **Lemme 2 (page 118).** Let `A`, `B` be discrete spatial figures with `B ≪ A`. Then
`A ∪ B` is commensurable iff a) `a = a' ∨ a''` for every `a ∈ A`, and b) `B̂` is admissible. -/
@[montpellier "156-9, 118"]
theorem lemme2_p118 {A B : Set S} (hA : IsDiscrete A) (hB : IsDiscrete B) (hBA : FigLE B A) :
    Commensurable (A ∪ B) ↔
      (∀ a ∈ A, a = restP B a ⊔ restPP B a) ∧ Admissible (bHat A B) := by
  constructor
  · rintro ⟨T, hAB, hT⟩
    refine ⟨fun a ha => ?_, admissible_iff.2 ⟨bHat_disj hA hB hBA, T, bHat_subset hT hAB, hT⟩⟩
    have haT : a ∈ T := hAB (Or.inl ha)
    have hpT : restP B a ∈ T := hT.sSup_mem fun _ h => hAB (Or.inr h.1)
    calc a = a ⊓ (restP B a ⊔ cpl (restP B a)) := by rw [sup_cpl, inf_top_eq]
      _ = a ⊓ restP B a ⊔ a ⊓ cpl (restP B a) := hT.2.2.2 _ haT _ hpT _ (hT.cpl_mem hpT)
      _ = restP B a ⊔ restPP B a := by rw [inf_eq_right.2 (restP_le B a), restPP]
  · rintro ⟨ha, hadm⟩
    obtain ⟨-, T, hT, hT'⟩ := admissible_iff.1 hadm
    exact ⟨T, subset_of_bHat hT' ha ((Set.subset_insert _ _).trans hT), hT'⟩

/-- **Lemme 2 (page 118), the end.** Under these conditions the Boolean algebra `Σ_B̂` generated
by `B̂` (and `∁ Sup B̂`), the image of `J ↦ e_J`, is the smallest sub-spatios that is a Boolean
algebra containing `A ∪ B`. -/
@[montpellier "156-9, 118"]
theorem lemme2_p118_min {A B : Set S} (ha : ∀ a ∈ A, a = restP B a ⊔ restPP B a)
    (hadm : Admissible (bHat A B)) :
    IsBoolSub (Set.range (eJ (famExt (Subtype.val : bHat A B → S)))) ∧
      A ∪ B ⊆ Set.range (eJ (famExt (Subtype.val : bHat A B → S))) ∧
      ∀ T, A ∪ B ⊆ T → IsBoolSub T →
        Set.range (eJ (famExt (Subtype.val : bHat A B → S))) ⊆ T := by
  obtain ⟨hX, hcomm⟩ := admissible_iff.1 hadm
  have hd : ∀ i j : bHat A B, i ≠ j → (i : S) ≤ cpl (j : S) := fun i j h =>
    hX _ i.property _ j.property (Subtype.coe_ne_coe.2 h)
  have hsup : (⨆ i : bHat A B, (i : S)) = sSup (bHat A B) := (sSup_eq_iSup' _).symm
  have hrange : Set.range (famExt (Subtype.val : bHat A B → S)) =
      insert (cpl (sSup (bHat A B))) (bHat A B) := by
    ext x
    simp only [Set.mem_range, Option.exists, famExt, Option.elim, hsup, Set.mem_insert_iff,
      Subtype.exists, exists_prop, exists_eq_right]
    exact or_congr eq_comm Iff.rfl
  have hc := (lemme1_p114 (famExt_disj hd) (famExt_top _)).1 (hrange ▸ hcomm)
  obtain ⟨hB0, hmin⟩ := lemme1_p114_min hc
  have hsub : Set.range (famExt (Subtype.val : bHat A B → S)) ⊆
      Set.range (eJ (famExt (Subtype.val : bHat A B → S))) := by
    rintro _ ⟨o, rfl⟩
    exact ⟨{o}, eJ_singleton _ o⟩
  refine ⟨hB0, subset_of_bHat hB0 ha ?_, fun T hAB hT => hmin T ?_ hT⟩
  · exact (hrange ▸ Set.subset_insert _ _ : bHat A B ⊆ _).trans hsub
  · rw [hrange]
    exact bHat_subset hT hAB

/-! #### Lemme 3 (pages 120–121): a flag of figures -/

variable (A : ℕ → Set S) (n : ℕ)

/-- `A_0 ≪ A_1 ≪ ⋯ ≪ A_n` is a flag of discrete spatial figures. -/
def IsFlag : Prop := (∀ i ≤ n, IsDiscrete (A i)) ∧ ∀ i < n, FigLE (A i) (A (i + 1))

/-- `⋃_{0 ≤ i ≤ n} A_i`; the flag is *commensurable* when this union is (page 120; both
transcriptions write `1 ≤ i ≤ n` in the definition, and `0 ≤ i ≤ n` in the lemma). -/
def flagUnion : Set S := {x | ∃ i ≤ n, x ∈ A i}

/-- `A''_0 = A_0` and `A''_i = {a''_i | a_i ∈ A_i, a''_i ≠ 0}`, `a''_i` taken for
`A_{i-1} ≪ A_i` (page 120). -/
def restSet : ℕ → Set S
  | 0 => A 0
  | i + 1 => {x | ∃ a ∈ A (i + 1), x = restPP (A i) a ∧ x ≠ ⊥}

/-- `A = ⋃_{0 ≤ i ≤ n} A''_i` (page 120). -/
def flagRest : Set S := {x | ∃ i ≤ n, x ∈ restSet A i}

variable {A n}

lemma flag_chain (hF : IsFlag A n) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) {x : S}
    (hx : x ∈ A j) : ∃ y ∈ A k, x ≤ y := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨x, hx, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨y, hy, hxy⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨z, hz, hyz⟩ := hF.2 k hk y hy
    exact ⟨z, hz, hxy.trans hyz⟩

lemma restSet_le (hF : IsFlag A n) {i : ℕ} (hi : i ≤ n) {x : S} (hx : x ∈ restSet A i) :
    x ≠ ⊥ ∧ ∃ c ∈ A i, x ≤ c := by
  cases i with
  | zero => exact ⟨((hF.1 0 hi) x hx).1, x, hx, le_rfl⟩
  | succ i =>
    obtain ⟨a, ha, rfl, h0⟩ := hx
    exact ⟨h0, a, ha, restPP_le _ a⟩

lemma restSet_disj_lt (hF : IsFlag A n) {j k : ℕ} (hjk : j ≤ k) (hk : k + 1 ≤ n) {x y : S}
    (hx : x ∈ restSet A j) (hy : y ∈ restSet A (k + 1)) : x ≤ cpl y := by
  obtain ⟨-, c, hc, hxc⟩ := restSet_le hF (hjk.trans (Nat.le_of_succ_le hk)) hx
  obtain ⟨d, hd, hcd⟩ := flag_chain hF hjk (Nat.le_of_succ_le hk) hc
  obtain ⟨e, he, hde⟩ := hF.2 k hk d hd
  obtain ⟨a, ha, rfl, -⟩ := hy
  by_cases hea : e = a
  · subst hea
    exact hxc.trans (hcd.trans (le_cpl_comm.1 (restPP_le_cpl hd hde)))
  · exact hxc.trans (hcd.trans (hde.trans (((hF.1 (k + 1) hk) e he).2 a ha hea |>.trans
      (cpl_le_cpl (restPP_le _ a)))))

lemma restSet_disj_eq (hF : IsFlag A n) {i : ℕ} (hi : i ≤ n) {x y : S}
    (hx : x ∈ restSet A i) (hy : y ∈ restSet A i) (hxy : x ≠ y) : x ≤ cpl y := by
  cases i with
  | zero => exact ((hF.1 0 hi) x hx).2 y hy hxy
  | succ i =>
    obtain ⟨a, ha, rfl, -⟩ := hx
    obtain ⟨a', ha', rfl, -⟩ := hy
    have haa : a ≠ a' := fun h => hxy (h ▸ rfl)
    exact (restPP_le _ a).trans (((hF.1 (i + 1) hi) a ha).2 a' ha' haa |>.trans
      (cpl_le_cpl (restPP_le _ a')))

/-- **Lemme 3 (page 120), first part** (in the second transcription only; ours omits the end of
page 120). The `A''_i` are formed of non-zero mutually disjoint elements and are mutually
disjoint, so `A = ⋃ A''_i` is a discrete spatial figure. -/
@[montpellier "156-9, 120–121"]
theorem lemme3_discrete (hF : IsFlag A n) : IsDiscrete (flagRest A n) := by
  rintro x ⟨j, hj, hx⟩
  refine ⟨(restSet_le hF hj hx).1, fun y ⟨i, hi, hy⟩ hxy => ?_⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact restSet_disj_lt hF (by omega) hi hx hy
  · exact restSet_disj_eq hF hj hx hy hxy
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact le_cpl_comm.1 (restSet_disj_lt hF (by omega) hj hy hx)

/-- **Lemme 3 (page 121), the necessary condition.** If the flag is commensurable, so is
`A = ⋃ A''_i`. -/
@[montpellier "156-9, 121"]
theorem lemme3_forward (h : Commensurable (flagUnion A n)) : Commensurable (flagRest A n) := by
  obtain ⟨T, hU, hT⟩ := h
  refine ⟨T, ?_, hT⟩
  rintro x ⟨i, hi, hx⟩
  cases i with
  | zero => exact hU ⟨0, hi, hx⟩
  | succ i =>
    obtain ⟨a, ha, rfl, -⟩ := hx
    exact hT.inf_mem (hU ⟨i + 1, hi, ha⟩)
      (hT.cpl_mem (hT.sSup_mem fun _ h => hU ⟨i, Nat.le_of_succ_le hi, h.1⟩))

/-- **Lemme 3 (page 121), the sufficient condition, corrected.** If moreover condition a) of
Lemme 2 holds at each step, `a_i = a'_i ∨ a''_i`, then the flag is commensurable as soon as `A`
is. Without a) the condition is not sufficient: `lemme3_page_false`. -/
theorem lemme3_corrected (ha : ∀ i < n, ∀ a ∈ A (i + 1), a = restP (A i) a ⊔ restPP (A i) a)
    (h : Commensurable (flagRest A n)) : Commensurable (flagUnion A n) := by
  obtain ⟨T, hR, hT⟩ := h
  have key : ∀ i ≤ n, A i ⊆ T := by
    intro i
    induction i with
    | zero => exact fun hi x hx => hR ⟨0, hi, hx⟩
    | succ i ih =>
      intro hi a hA
      have hAi := ih (Nat.le_of_succ_le hi)
      rw [ha i hi a hA]
      refine hT.sup_mem (hT.sSup_mem fun _ h => hAi h.1) ?_
      by_cases h0 : restPP (A i) a = ⊥
      · exact h0 ▸ hT.bot_mem
      · exact hR ⟨i + 1, hi, a, hA, rfl, h0⟩
  exact ⟨T, fun x ⟨i, hi, hx⟩ => key i hi hx, hT⟩

variable (S) in
/-- **Lemme 3 (pages 120–121), as on the page.** For every flag `A_0 ≪ ⋯ ≪ A_n` of discrete
spatial figures, the flag is commensurable iff `A = ⋃ A''_i` is. -/
@[montpellier "156-9, 120–121"]
def Lemme3Page : Prop :=
  ∀ (A : ℕ → Set S) (n : ℕ), IsFlag A n →
    (Commensurable (flagUnion A n) ↔ Commensurable (flagRest A n))

/-- A single element is commensurable: `{0, x, ∁ x, 1}` is a Boolean sub-spatios. -/
lemma commensurable_singleton (x : S) : Commensurable ({x} : Set S) := by
  let e : Bool → S := fun b => if b then x else cpl x
  have hd : ∀ i j, i ≠ j → e i ≤ cpl (e j) := by
    rintro (_ | _) (_ | _) h <;> simp [e] at h ⊢
  have htop : ⨆ i, e i = ⊤ := by
    rw [iSup_bool_eq]
    exact sup_cpl x
  have hc : ∀ J : Set Bool, cpl (eJ e J) = eJ e Jᶜ := by
    intro J
    simp only [eJ, iSup_bool_eq, e, Set.mem_compl_iff]
    by_cases h1 : true ∈ J <;> by_cases h2 : false ∈ J <;>
      simp [h1, h2, sup_cpl, Bool.false_eq_true]
  exact ((lemme1_p114 hd htop).2 hc).mono (by simp [e])

/-! #### The hexagon: Lemme 3 as read is false -/

section Hexagon

/-- The disposition of the hexagon (`O6`, page 110): the path `0 - 1 - 2 - 3`. -/
def o6Disp : Disposition (Fin 4) where
  disj := O6
  disp1 h := Or.symm h
  disp2 h := (by rcases h with h | h <;> omega : False).elim

lemma o6_cosupp (A : Finset (Fin 4)) : o6Disp.cosupp ↑A = ↑(perp O6 A) := by
  ext x
  simp [Disposition.cosupp, perp, o6Disp]

lemma o6_supp (A : Finset (Fin 4)) : o6Disp.supp ↑A = ↑(supp O6 A) := by
  rw [Disposition.supp, o6_cosupp, o6_cosupp]
  rfl

/-- A support of the hexagon given by a finite set with `supp O6 A = A`. -/
def o6Sup (A : Finset (Fin 4)) (h : supp O6 A = A) : o6Disp.Supports :=
  ⟨↑A, show o6Disp.supp ↑A = ↑A by rw [o6_supp, h]⟩

lemma o6Sup_ne_bot (A : Finset (Fin 4)) (h : supp O6 A = A) (hA : A.Nonempty) :
    o6Sup A h ≠ ⊥ := by
  intro h0
  obtain ⟨x, hx⟩ := hA
  have : x ∈ (⊥ : o6Disp.Supports).val := h0 ▸ (Finset.mem_coe.2 hx)
  have hb : (⊥ : o6Disp.Supports) ≤ o6Sup ∅ (by decide) := bot_le
  simpa [o6Sup] using hb this

/-- `b = {1}` and `a = {1, 3}` in the hexagon: `b ≤ a`, and Lemme 1 fails for them,
`b ∨ (∁ b ∧ a) = b` (`o6_not_orthomodular`); moreover `a'' = a ∧ ∁ b = 0`. -/
lemma o6_pair :
    o6Sup {1} (by decide) ≤ o6Sup {1, 3} (by decide) ∧
      ¬ L1 (o6Sup {1} (by decide)) (o6Sup {1, 3} (by decide)) ∧
      restPP {o6Sup {1} (by decide)} (o6Sup {1, 3} (by decide)) = ⊥ := by
  set b := o6Sup {1} (by decide)
  set a := o6Sup {1, 3} (by decide)
  have hba : b ≤ a := fun x hx => by simp [b, a, o6Sup] at hx ⊢; omega
  refine ⟨hba, fun h => ?_, ?_⟩
  · have hv := congrArg Subtype.val h
    change o6Disp.supp (↑({1} : Finset (Fin 4)) ∪ (o6Disp.cosupp ↑({1} : Finset (Fin 4)) ∩
      ↑({1, 3} : Finset (Fin 4)))) = ↑({1, 3} : Finset (Fin 4)) at hv
    rw [o6_cosupp, ← Finset.coe_inter, ← Finset.coe_union, o6_supp, Finset.coe_inj] at hv
    revert hv
    decide
  · have hp : restP {b} a = b := by
      rw [restP, show {x | x ∈ ({b} : Set o6Disp.Supports) ∧ x ≤ a} = {b} by
        ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hba⟩⟩, sSup_singleton]
    rw [restPP, hp]
    refine le_bot_iff.1 fun x hx => ?_
    change x ∈ (↑({1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∩ o6Disp.cosupp ↑({1} : Finset (Fin 4))
      at hx
    rw [o6_cosupp, ← Finset.coe_inter, show ({1, 3} : Finset (Fin 4)) ∩ perp O6 {1} = ∅ by
      decide] at hx
    simp at hx

/-- **Lemme 3 as read is false.** In the hexagon, take the flag `A₀ = {b} ≪ A₁ = {a}` with
`b = {1} ≤ a = {1, 3}`. Then `a'' = a ∧ ∁ b = 0`, so `A = ⋃ A''_i = {b}`, which is commensurable;
but `{b, a}` is not, since `b` and `a` fail Lemme 1 (they generate no Boolean subalgebra, by
Lemme 2 of page 108). The missing hypothesis is condition a) of Lemme 2 at each step
(`lemme3_corrected`). -/
theorem lemme3_page_false : ¬ Lemme3Page o6Disp.Supports := by
  obtain ⟨hba, hL1, h0⟩ := o6_pair
  set b := o6Sup {1} (by decide)
  set a := o6Sup {1, 3} (by decide)
  have hb0 : b ≠ ⊥ := o6Sup_ne_bot _ _ ⟨1, by decide⟩
  have ha0 : a ≠ ⊥ := o6Sup_ne_bot _ _ ⟨1, by decide⟩
  let A : ℕ → Set o6Disp.Supports := fun i => if i = 0 then {b} else {a}
  have hF : IsFlag A 1 := by
    refine ⟨fun i _ x hx => ?_, fun i hi c hc => ?_⟩
    · by_cases h : i = 0 <;> simp only [A, h, ↓reduceIte, Set.mem_singleton_iff] at hx <;>
        subst hx
      · exact ⟨hb0, fun y hy hxy => absurd (by simpa [A, h] using hy) (Ne.symm hxy)⟩
      · exact ⟨ha0, fun y hy hxy => absurd (by simpa [A, h] using hy) (Ne.symm hxy)⟩
    · obtain rfl : i = 0 := by omega
      simp only [A, ↓reduceIte, Set.mem_singleton_iff] at hc
      subst hc
      exact ⟨a, by simp [A], hba⟩
  intro h
  have hR : Commensurable (flagRest A 1) := (commensurable_singleton b).mono (by
    rintro x ⟨i, hi, hx⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · simpa [restSet, A] using hx
    · obtain ⟨a', ha', rfl, hne⟩ := hx
      simp only [A] at ha'
      subst ha'
      exact absurd h0 hne)
  obtain ⟨T, hU, hT⟩ := (h A 1 hF).2 hR
  have hsub : ({b, a} : Set o6Disp.Supports) ⊆ T := by
    rintro x (rfl | rfl)
    · exact hU ⟨0, by omega, by simp [A]⟩
    · exact hU ⟨1, le_rfl, by simp [A]⟩
  have hG : GeneratesBoolean ({b, a} : Set o6Disp.Supports) := fun x y z hx hy hz =>
    hT.2.2.2 x (hT.gen_subset hsub hx) y (hT.gen_subset hsub hy) z (hT.gen_subset hsub hz)
  exact hL1 (iii_of_generatesBoolean hba hG).1

end Hexagon

end Commensurable

end Grothendieck.Folder156_9
