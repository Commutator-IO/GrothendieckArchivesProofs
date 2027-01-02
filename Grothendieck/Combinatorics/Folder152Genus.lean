/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder152
public import Grothendieck.Combinatorics.Folder152Criterion
public import Mathlib.GroupTheory.Perm.Fin
import Grothendieck.Attr

/-!
# Folder 152, the genus bound and the whole criterion of page 9

The boxed *Critère* of page 9 of folder 152 reads (transcription, `transcripts/152/batch-01.fr.tex`;
modernised reading `transcripts/152/152.modern.tex`):

> `Γ` un arbre `⟺` `C` est un polygone connexe (non ponctuel), et l'involution `σ_C` dans `A(C)`
> est totalement non [illisible], i.e. pour deux orbites disjointes d'arêtes sous `σ_C`, [la]
> composition est n. p.

`Grothendieck/Combinatorics/Folder152Criterion.lean` proves it when the contour is already one
polygon. The direction « tree ⇒ one polygon » needs a bound valid for maps with several faces;
the reading's proof gets it from the Euler formula and the genus of the glued surface (a proof
the reading marks as its own). Here it is proved combinatorially, and the whole equivalence
follows.

## Main results

* `numCycles_add_numCycles_le` (the edition's complement, not on the page): for a
  fixed-point-free involution `σ` of a finite set of `2n` darts and a permutation `ρ` with
  `⟨σ, ρ⟩` transitive, `numCycles ρ + numCycles (ρ * σ) ≤ n + 2`. In map terms, vertices plus
  faces is at most edges plus two: `V - E + F ≤ 2`, genus `≥ 0`.
* `une_face_of_arbre`: a tree with `n ≥ 1` edges has a contour with a single cycle.
* `arbre_iff_nonCrossing_of_polygone`: when the contour is one polygon, labelled in its cyclic
  order, `Γ` is a tree iff the gluing is non-crossing.
* `critere`: the boxed criterion, as an equivalence: `Γ` is a tree iff its contour is one
  polygon (some labelling carries `ρ_C` to `finRotate (2n)`) whose gluing is non-crossing.

Along the way: `numCycles_mul_swap_le` (a transposition adds at most one cycle) and
`numCycles_mul_swap_lt` (a transposition of two points of different cycles removes one).

## Implementation notes

The genus bound is proved by gluing the edges one at a time. For a set `S` of darts closed
under `σ`, let `τ_S` be `σ` on `S` and the identity elsewhere (`partialGluing`), and `k_S` the
number of orbits of `⟨ρ, τ_S⟩` (`numComponents`). By induction on `|S| = 2m`,
`numCycles ρ + numCycles (ρ τ_S) ≤ 2 k_S + m`. Adding the edge `{d, σ d}` multiplies `ρ τ_S` by
the transposition `(d σd)`: if `d` and `σ d` were already joined, `k` does not change and the
number of cycles grows by at most one; otherwise `k` drops by at most one and, since `d` and
`σ d` lie in different cycles of `ρ τ_S`, the number of cycles drops. At `S` = all darts,
transitivity gives `k = 1`.

« Non ponctuel » is the hypothesis `n ≥ 1`; « polygone connexe » is a single cycle of `ρ_C`;
the illegible word of « totalement non … » is read, as in the reading, as « non-crossing »
(`NonCrossing`).

## References

* A. Grothendieck, folder 152, p. 9; modernised reading `transcripts/152/152.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder152

open Equiv Function

section Setoids

variable {α : Type*}

/-- If every step `x ↦ π x` stays in the classes of `r`, so does every cycle of `π`. -/
theorem sameCycle_le_of_step [Finite α] {π : Perm α} (r : Setoid α) (h : ∀ x, r x (π x))
    {x y : α} (hxy : π.SameCycle x y) : r x y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => exact r.iseqv.refl _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact r.iseqv.trans (ih (sameCycle_of_pow_eq n rfl)) (h _)

/-- A finer equivalence relation has at least as many classes. -/
theorem card_quotient_le_of_le [Finite α] {r r' : Setoid α} (h : ∀ x y, r x y → r' x y) :
    Nat.card (Quotient r') ≤ Nat.card (Quotient r) :=
  Nat.card_le_card_of_surjective (Quotient.map id h) fun q => by
    induction q using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk _ x, rfl⟩

/-- The equivalence relation `r` with the classes of `a` and `b` merged. -/
def mergeSetoid (s : Setoid α) (a b : α) : Setoid α where
  r x y := s x y ∨ ((s x a ∨ s x b) ∧ (s y a ∨ s y b))
  iseqv := by
    refine ⟨fun x => Or.inl (s.iseqv.refl x), fun h => ?_, fun h₁ h₂ => ?_⟩
    · rcases h with h | ⟨h₁, h₂⟩
      · exact Or.inl (s.iseqv.symm h)
      · exact Or.inr ⟨h₂, h₁⟩
    · have tr := @s.iseqv.trans
      have sy := @s.iseqv.symm
      rcases h₁ with h₁ | ⟨hx, hy⟩ <;> rcases h₂ with h₂ | ⟨hy', hz⟩
      · exact Or.inl (tr h₁ h₂)
      · refine Or.inr ⟨?_, hz⟩
        rcases hy' with h | h
        · exact Or.inl (tr h₁ h)
        · exact Or.inr (tr h₁ h)
      · refine Or.inr ⟨hx, ?_⟩
        rcases hy with h | h
        · exact Or.inl (tr (sy h₂) h)
        · exact Or.inr (tr (sy h₂) h)
      · exact Or.inr ⟨hx, hz⟩

/-- Merging two classes removes at most one class. -/
theorem card_quotient_le_merge_add_one [Finite α] (r : Setoid α) (a b : α) :
    Nat.card (Quotient r) ≤ Nat.card (Quotient (mergeSetoid r a b)) + 1 := by
  classical
  let F : Quotient r → Option (Quotient (mergeSetoid r a b)) := fun q =>
    if q = Quotient.mk r b then none
    else some (Quotient.map id (fun x y h => Or.inl h) q)
  have hF : Injective F := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h x =>
    induction q₂ using Quotient.inductionOn with
    | h y =>
    simp only [F] at hq
    by_cases hx : Quotient.mk r x = Quotient.mk r b <;>
      by_cases hy : Quotient.mk r y = Quotient.mk r b
    · rw [hx, hy]
    · rw [ite_eq_left hx, ite_eq_right hy] at hq
      exact absurd hq (by simp)
    · rw [ite_eq_right hx, ite_eq_left hy] at hq
      exact absurd hq (by simp)
    · rw [ite_eq_right hx, ite_eq_right hy, Option.some.injEq] at hq
      have hq' : Quotient.mk (mergeSetoid r a b) x = Quotient.mk (mergeSetoid r a b) y := hq
      rcases (Quotient.exact hq' : mergeSetoid r a b x y) with h | ⟨h₁, h₂⟩
      · exact Quotient.sound h
      · have hx' : ¬ r x b := fun h => hx (Quotient.sound h)
        have hy' : ¬ r y b := fun h => hy (Quotient.sound h)
        rcases h₁ with h₁ | h₁
        · rcases h₂ with h₂ | h₂
          · exact Quotient.sound (r.iseqv.trans h₁ (r.iseqv.symm h₂))
          · exact absurd h₂ hy'
        · exact absurd h₁ hx'
  have := Nat.card_le_card_of_injective F hF
  rwa [Finite.card_option] at this

/-- If `r'` lies inside `r` with the classes of `a` and `b` merged, it has at most one class
less than `r`. -/
theorem card_quotient_le_add_one_of_le_merge [Finite α] {r r' : Setoid α} {a b : α}
    (h : ∀ x y, r' x y → mergeSetoid r a b x y) :
    Nat.card (Quotient r) ≤ Nat.card (Quotient r') + 1 :=
  (card_quotient_le_merge_add_one r a b).trans (Nat.add_le_add_right
    (card_quotient_le_of_le h) 1)

end Setoids

section Swap

variable {α : Type*} [Finite α] [DecidableEq α]

omit [Finite α] in
/-- `x` and `swap a b x` lie in the same class of `r` with the classes of `a` and `b` merged. -/
theorem mergeSetoid_swap (r : Setoid α) (a b x : α) : mergeSetoid r a b x (swap a b x) := by
  rcases eq_or_ne x a with rfl | hxa
  · rw [swap_apply_left]
    exact Or.inr ⟨Or.inl (r.iseqv.refl _), Or.inr (r.iseqv.refl _)⟩
  rcases eq_or_ne x b with rfl | hxb
  · rw [swap_apply_right]
    exact Or.inr ⟨Or.inr (r.iseqv.refl _), Or.inl (r.iseqv.refl _)⟩
  rw [swap_apply_of_ne_of_ne hxa hxb]

/-- **Multiplying by a transposition adds at most one cycle.** -/
theorem numCycles_mul_swap_le (π : Perm α) (a b : α) :
    numCycles (π * swap a b) ≤ numCycles π + 1 := by
  unfold numCycles
  let π' := π * swap a b
  let r := Perm.SameCycle.setoid π'
  refine card_quotient_le_add_one_of_le_merge (r := r) (a := a) (b := b) fun x y hxy => ?_
  refine sameCycle_le_of_step (mergeSetoid r a b) (fun z => ?_) hxy
  have hz : π z = π' (swap a b z) := by simp [π']
  rw [hz]
  refine (mergeSetoid r a b).iseqv.trans (mergeSetoid_swap r a b z) (Or.inl ?_)
  exact (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _) : π'.SameCycle _ _)

/-- Multiplying by the transposition of two points of different cycles joins the two cycles:
afterwards the two points are in the same cycle. -/
theorem sameCycle_mul_swap_of_not (π : Perm α) {a b : α} (hab : ¬ π.SameCycle a b) :
    (π * swap a b).SameCycle a b := by
  let π' := π * swap a b
  have hπa : π' a = π b := by simp [π']
  have key : ∀ j : ℕ, π'.SameCycle a ((π ^ (j + 1)) b) := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, pow_one, ← hπa]
      exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply]
      by_cases hj : (π ^ (j + 1)) b = b
      · rw [hj, ← hπa]
        exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
      · have ha : (π ^ (j + 1)) b ≠ a := fun h =>
          hab (sameCycle_of_pow_eq (j + 1) h).symm
        have : π ((π ^ (j + 1)) b) = π' ((π ^ (j + 1)) b) := by
          simp [π', swap_apply_of_ne_of_ne ha hj]
        rw [this]
        exact Perm.sameCycle_apply_right.mpr ih
  obtain ⟨k, hk⟩ := (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl π b) :
    π.SameCycle (π b) b).exists_nat_pow_eq
  have : (π ^ (k + 1)) b = b := by rw [pow_succ, Perm.mul_apply, hk]
  have hk' := key k
  rw [this] at hk'
  exact hk'

/-- **Multiplying by the transposition of two points of different cycles removes a cycle.** -/
theorem numCycles_mul_swap_lt (π : Perm α) {a b : α} (hab : ¬ π.SameCycle a b) :
    numCycles (π * swap a b) < numCycles π := by
  classical
  let π' := π * swap a b
  have hab' := sameCycle_mul_swap_of_not π hab
  have step : ∀ z, π'.SameCycle z (π z) := by
    intro z
    have hz : π z = π' (swap a b z) := by simp [π']
    rw [hz, Perm.sameCycle_apply_right]
    rcases eq_or_ne z a with hza | hza
    · rw [hza, swap_apply_left]
      exact hab'
    rcases eq_or_ne z b with hzb | hzb
    · rw [hzb, swap_apply_right]
      exact hab'.symm
    rw [swap_apply_of_ne_of_ne hza hzb]
  let f : Quotient (Perm.SameCycle.setoid π) → Quotient (Perm.SameCycle.setoid π') :=
    Quotient.map id fun x y h => sameCycle_le_of_step (Perm.SameCycle.setoid π') step h
  have hf : Surjective f := fun q => by
    induction q using Quotient.inductionOn with
    | h x => exact ⟨Quotient.mk _ x, rfl⟩
  have hf' : ¬ Injective f := fun hinj => hab (Quotient.exact
    (hinj (a₁ := Quotient.mk _ a) (a₂ := Quotient.mk _ b) (Quotient.sound hab')))
  have := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid π))
  have := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid π'))
  have hlt := Fintype.card_lt_of_surjective_not_injective f hf hf'
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
  exact hlt

end Swap

section Genus

variable {α : Type*}

/-- The relation « joined by a chain of moves `x ↦ ρ x`, `x ↦ τ x` », as a setoid. -/
def connSetoid (ρ τ : Perm α) : Setoid α :=
  Relation.EqvGen.setoid fun x y => y = ρ x ∨ y = τ x

/-- The number of orbits of the group generated by `ρ` and `τ`: the number of connected
components when `ρ` is a rotation and `τ` a gluing. -/
noncomputable def numComponents (ρ τ : Perm α) : ℕ :=
  Nat.card (Quotient (connSetoid ρ τ))

/-- Every chain of moves stays in a setoid that contains the moves. -/
theorem connSetoid_le {ρ τ : Perm α} (r : Setoid α) (hρ : ∀ x, r x (ρ x)) (hτ : ∀ x, r x (τ x))
    {x y : α} (h : connSetoid ρ τ x y) : r x y := by
  have h' : Relation.EqvGen (fun x y => y = ρ x ∨ y = τ x) x y := h
  clear h
  induction h' with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact hρ x
    · exact hτ x
  | refl x => exact r.iseqv.refl x
  | symm x y _ ih => exact r.iseqv.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact r.iseqv.trans ih₁ ih₂

theorem connSetoid_ρ (ρ τ : Perm α) (x : α) : connSetoid ρ τ x (ρ x) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem connSetoid_τ (ρ τ : Perm α) (x : α) : connSetoid ρ τ x (τ x) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- The involution `σ` on the darts of `S` (and those `σ` sends into `S`), the identity
elsewhere: the gluing of the edges in `S` only. -/
def partialGluing [DecidableEq α] (σ : Perm α) (hinv : ∀ x, σ (σ x) = x) (S : Finset α) :
    Perm α :=
  Involutive.toPerm (fun x => if x ∈ S ∨ σ x ∈ S then σ x else x) fun x => by
    by_cases h : x ∈ S ∨ σ x ∈ S
    · simp only [h, h.symm, ↓reduceIte, hinv]
    · simp only [h, ↓reduceIte]

theorem partialGluing_apply [DecidableEq α] (σ : Perm α) (hinv : ∀ x, σ (σ x) = x)
    (S : Finset α) (x : α) :
    partialGluing σ hinv S x = if x ∈ S ∨ σ x ∈ S then σ x else x :=
  rfl

/-- The genus inequality, along the gluing of the edges one by one. -/
theorem genus_aux [Finite α] [DecidableEq α] (ρ σ : Perm α) (hinv : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x ≠ x) (m : ℕ) (S : Finset α) (hS : ∀ x ∈ S, σ x ∈ S)
    (hcard : S.card = 2 * m) :
    numCycles ρ + numCycles (ρ * partialGluing σ hinv S) ≤
      2 * numComponents ρ (partialGluing σ hinv S) + m := by
  induction m generalizing S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    have h1 : partialGluing σ hinv ∅ = 1 := by
      ext x
      simp [partialGluing_apply]
    rw [h1, mul_one]
    have : numCycles ρ ≤ numComponents ρ 1 := by
      unfold numCycles numComponents
      refine card_quotient_le_of_le fun x y h => ?_
      refine connSetoid_le (Perm.SameCycle.setoid ρ) (fun z => ?_) (fun z => ?_) h
      · exact (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _) : ρ.SameCycle _ _)
      · exact Perm.SameCycle.refl _ _
    omega
  | succ m ih =>
    obtain ⟨d, hd⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ : ∃ e, e = σ d := ⟨_, rfl⟩
    have hde : e ≠ d := he ▸ hfix d
    have hσe : σ e = d := by rw [he, hinv]
    have heS : e ∈ S.erase d := Finset.mem_erase.mpr ⟨hde, he ▸ hS d hd⟩
    obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = (S.erase d).erase e := ⟨_, rfl⟩
    have hc₀ : S₀.card = 2 * m := by
      rw [hS₀, Finset.card_erase_of_mem heS, Finset.card_erase_of_mem hd]
      omega
    have hdS₀ : d ∉ S₀ := by
      rw [hS₀]
      simp
    have heS₀ : e ∉ S₀ := by
      rw [hS₀]
      simp
    have hmem : ∀ x, x ≠ d → x ≠ e → (x ∈ S₀ ↔ x ∈ S) := fun x h₁ h₂ => by
      rw [hS₀]
      simp [h₁, h₂]
    have hσd : ∀ x, x ≠ e → σ x ≠ d := fun x hx h => hx (by rw [he, ← h, hinv])
    have hσe' : ∀ x, x ≠ d → σ x ≠ e := fun x hx h => hx (by rw [← hinv x, h, hσe])
    have hS₀' : ∀ x ∈ S₀, σ x ∈ S₀ := by
      intro x hx
      have hxd : x ≠ d := fun h => hdS₀ (h ▸ hx)
      have hxe : x ≠ e := fun h => heS₀ (h ▸ hx)
      exact (hmem (σ x) (hσd x hxe) (hσe' x hxd)).mpr (hS x ((hmem x hxd hxe).mp hx))
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = partialGluing σ hinv S₀ := ⟨_, rfl⟩
    have hτ' : partialGluing σ hinv S = τ * swap d e := by
      ext x
      rw [hτ, Perm.mul_apply, partialGluing_apply, partialGluing_apply]
      have h₁ : ¬ (e ∈ S₀ ∨ σ e ∈ S₀) := by
        rw [hσe]
        exact not_or.mpr ⟨heS₀, hdS₀⟩
      have h₂ : ¬ (d ∈ S₀ ∨ σ d ∈ S₀) := by
        rw [← he]
        exact not_or.mpr ⟨hdS₀, heS₀⟩
      rcases eq_or_ne x d with hxd | hxd
      · rw [hxd, swap_apply_left, ite_eq_left (Or.inl hd), ite_eq_right h₁, he]
      rcases eq_or_ne x e with hxe | hxe
      · rw [hxe, swap_apply_right, ite_eq_left (Or.inl (Finset.mem_of_mem_erase heS)),
          ite_eq_right h₂, hσe]
      rw [swap_apply_of_ne_of_ne hxd hxe]
      have h₃ : (x ∈ S₀ ∨ σ x ∈ S₀) ↔ (x ∈ S ∨ σ x ∈ S) := by
        rw [hmem x hxd hxe, hmem (σ x) (hσd x hxe) (hσe' x hxd)]
      by_cases h : x ∈ S ∨ σ x ∈ S
      · rw [ite_eq_left h, ite_eq_left (h₃.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (h₃.mp h'))]
    have IH := ih S₀ hS₀' hc₀
    rw [← hτ] at IH
    rw [hτ', ← mul_assoc]
    -- a move of `τ * swap d e` is a move of `τ` after the swap
    have hmove : ∀ x, (τ * swap d e) x = τ (swap d e x) := fun x => rfl
    by_cases hconn : connSetoid ρ τ d e
    · -- the two ends of the new edge were already joined
      have hcomp : numComponents ρ τ ≤ numComponents ρ (τ * swap d e) := by
        unfold numComponents
        refine card_quotient_le_of_le fun x y h => ?_
        refine connSetoid_le (connSetoid ρ τ) (connSetoid_ρ ρ τ) (fun z => ?_) h
        rw [hmove]
        refine (connSetoid ρ τ).iseqv.trans ?_ (connSetoid_τ ρ τ _)
        rcases eq_or_ne z d with hzd | hzd
        · rw [hzd, swap_apply_left]
          exact hconn
        rcases eq_or_ne z e with hze | hze
        · rw [hze, swap_apply_right]
          exact (connSetoid ρ τ).iseqv.symm hconn
        rw [swap_apply_of_ne_of_ne hzd hze]
      have := numCycles_mul_swap_le (ρ * τ) d e
      omega
    · -- the new edge joins two components
      have hnot : ¬ (ρ * τ).SameCycle d e := fun h => hconn (sameCycle_le_of_step
        (connSetoid ρ τ) (fun z => (connSetoid ρ τ).iseqv.trans (connSetoid_τ ρ τ z)
          (connSetoid_ρ ρ τ (τ z))) h)
      have hlt := numCycles_mul_swap_lt (ρ * τ) hnot
      have hcomp : numComponents ρ τ ≤ numComponents ρ (τ * swap d e) + 1 := by
        unfold numComponents
        refine card_quotient_le_add_one_of_le_merge (a := d) (b := e) fun x y h => ?_
        refine connSetoid_le _ (fun z => Or.inl (connSetoid_ρ ρ τ z)) (fun z => ?_) h
        rw [hmove]
        exact (mergeSetoid _ d e).iseqv.trans (mergeSetoid_swap _ d e z)
          (Or.inl (connSetoid_τ ρ τ _))
      omega

/-- **The genus bound.** Let `σ` be a fixed-point-free involution of a finite set of `2n` darts
and `ρ` a permutation such that the group generated by `σ` and `ρ` is transitive. Then
`numCycles ρ + numCycles (ρ * σ) ≤ n + 2`: vertices plus faces is at most edges plus two, the
Euler inequality `V - E + F ≤ 2`. -/
theorem numCycles_add_numCycles_le [Finite α] {n : ℕ} (hcard : Nat.card α = 2 * n)
    (ρ σ : Perm α) (hinv : ∀ x, σ (σ x) = x) (hfix : ∀ x, σ x ≠ x)
    (hconn : ∀ a b, Relation.EqvGen (fun x y => y = ρ x ∨ y = σ x) a b) :
    numCycles ρ + numCycles (ρ * σ) ≤ n + 2 := by
  classical
  have := Fintype.ofFinite α
  have hσ : partialGluing σ hinv Finset.univ = σ := by
    ext x
    simp [partialGluing_apply]
  have h := genus_aux ρ σ hinv hfix n Finset.univ (fun x _ => Finset.mem_univ _)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard])
  rw [hσ] at h
  have h1 : numComponents ρ σ ≤ 1 := by
    unfold numComponents
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun q₁ q₂ => ?_⟩
    induction q₁ using Quotient.inductionOn with
    | h a =>
    induction q₂ using Quotient.inductionOn with
    | h b => exact Quotient.sound (hconn a b)
  omega

end Genus

section Critere

variable {α D : Type*}

/-- A permutation of a non-empty finite set has at least one cycle. -/
theorem one_le_numCycles [Finite α] [Nonempty α] (π : Perm α) : 1 ≤ numCycles π :=
  have : Nonempty (Quotient (Perm.SameCycle.setoid π)) :=
    ⟨Quotient.mk _ (Classical.arbitrary α)⟩
  Nat.card_pos

/-- **Tree ⇒ one polygon.** If the graph `Γ`, with `n ≥ 1` edges, is a tree (connected, with
`n + 1` vertices), then its contour `ρ_C = ρ_Γ σ_Γ` has a single cycle: `C` is one polygon. -/
@[montpellier "152, 9"]
theorem une_face_of_arbre [Finite D] {n : ℕ} (hcard : Nat.card D = 2 * n) (hn : 1 ≤ n)
    (Γ : GrapheCircularise D) (hconn : Γ.Connexe) (hV : numCycles Γ.ρ = n + 1) :
    numCycles (dictionnaire Γ).ρC = 1 := by
  have h := numCycles_add_numCycles_le hcard Γ.ρ Γ.σ.σ Γ.σ.invol Γ.σ.sansPointFixe hconn
  have : Nonempty D := (Nat.card_pos_iff.mp (by omega)).left
  have h1 := one_le_numCycles (dictionnaire Γ).ρC
  change 1 ≤ numCycles (Γ.ρ * Γ.σ.σ) at h1
  change numCycles (Γ.ρ * Γ.σ.σ) = 1
  omega

/-- A permutation of `N ≥ 2` points with a single cycle is the rotation of an `N`-gon: some
labelling `e` of the points by `Fin N` carries it to `finRotate N`. -/
theorem exists_equiv_finRotate [Finite α] {N : ℕ} (hcard : Nat.card α = N) (hN : 2 ≤ N)
    (π : Perm α) (h : numCycles π = 1) :
    ∃ e : α ≃ Fin N, ∀ x, e (π x) = finRotate N (e x) := by
  classical
  have := Fintype.ofFinite α
  have hsc : ∀ a b, π.SameCycle a b := by
    have hsub : Subsingleton (Quotient (Perm.SameCycle.setoid π)) :=
      Finite.card_le_one_iff_subsingleton.mp (by change numCycles π ≤ 1; omega)
    intro a b
    exact (Quotient.exact (Subsingleton.elim (Quotient.mk (Perm.SameCycle.setoid π) a)
      (Quotient.mk (Perm.SameCycle.setoid π) b)) : π.SameCycle a b)
  have hcardF : Fintype.card α = N := by rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨d₀⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hfp : ∀ x, π x ≠ x := by
    intro x hx
    have hall : ∀ y, y = x := fun y => ((hsc x y).eq_of_left hx).symm
    have : Fintype.card α ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  have hsupp : π.supportFinset = Finset.univ := by
    ext x
    simp [Perm.mem_supportFinset_iff, hfp x]
  have hcyc : π.IsCycle := ⟨d₀, hfp d₀, fun ⦃y⦄ _ => hsc d₀ y⟩
  have hord : orderOf π = N := by rw [hcyc.orderOf, hsupp, Finset.card_univ, hcardF]
  let f : Fin N → α := fun i => (π ^ (i : ℕ)) d₀
  have hf : Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun y => ?_, by rw [Fintype.card_fin, hcardF]⟩
    obtain ⟨i, hi, hiy⟩ := (hsc d₀ y).exists_pow_eq'
    exact ⟨⟨i, hord ▸ hi⟩, hiy⟩
  let g := Equiv.ofBijective f hf
  refine ⟨g.symm, fun x => ?_⟩
  obtain ⟨i, rfl⟩ := hf.surjective x
  change g.symm (π (g i)) = finRotate N (g.symm (g i))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  change π ((π ^ (i : ℕ)) d₀) = (π ^ ((finRotate N i : Fin N) : ℕ)) d₀
  rw [finRotate_val, ← Perm.mul_apply, ← pow_succ']
  split_ifs with hi
  · rw [hi, ← hord, pow_orderOf_eq_one, pow_zero]
  · rfl

/-- **The criterion of page 9, for a labelled polygon.** Let the contour of `Γ` be one polygon
with `2n` sides, `n ≥ 1`, its sides labelled by `e` in their cyclic order. Then `Γ` is a tree
(connected, with `n + 1` vertices) iff the gluing `σ_C`, read through `e`, is non-crossing. -/
@[montpellier "152, 9"]
theorem arbre_iff_nonCrossing_of_polygone [Finite D] {n : ℕ} (hn : 1 ≤ n)
    (Γ : GrapheCircularise D) (e : D ≃ Fin (2 * n))
    (he : ∀ x, e ((dictionnaire Γ).ρC x) = finRotate (2 * n) (e x)) :
    (Γ.Connexe ∧ numCycles Γ.ρ = n + 1) ↔ NonCrossing (e.permCongr Γ.σ.σ) := by
  set σ' := e.permCongr Γ.σ.σ
  have hσ' : ∀ x, σ' (e x) = e (Γ.σ.σ x) := fun x => by
    simp [σ', Equiv.permCongr_apply]
  have hfix' : ∀ z, σ' z ≠ z := fun z h => by
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [hσ'] at h
    exact Γ.σ.sansPointFixe x (e.injective h)
  have hinv' : ∀ z, σ' (σ' z) = z := fun z => by
    obtain ⟨x, rfl⟩ := e.surjective z
    rw [hσ', hσ', Γ.σ.invol]
  have hcount : numCycles Γ.ρ = numCycles (finRotate (2 * n) * σ') := by
    refine numCycles_eq_of_semiconj _ _ e fun x => ?_
    rw [Perm.mul_apply, hσ', ← he]
    change e (Γ.ρ x) = e (Γ.ρ (Γ.σ.σ (Γ.σ.σ x)))
    rw [Γ.σ.invol]
  have hpow : ∀ k : ℕ, ∀ x, e (((dictionnaire Γ).ρC ^ k) x) = (finRotate (2 * n) ^ k) (e x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, he, ih, pow_succ', Perm.mul_apply]
  have hconn : Γ.Connexe := by
    refine connexe_of_une_face Γ fun a b => ?_
    have hmem : ∀ z, finRotate (2 * n) z ≠ z := fun z =>
      Perm.mem_supportFinset_iff.mp (by
        rw [supportFinset_finRotate_of_le (by omega)]; exact Finset.mem_univ _)
    obtain ⟨k, hk⟩ := ((isCycle_finRotate_of_le (by omega)).sameCycle (hmem (e a))
      (hmem (e b))).exists_nat_pow_eq
    rw [← hpow] at hk
    exact sameCycle_of_pow_eq k (e.injective hk)
  rw [hcount, numCycles_finRotate_mul_eq_iff hn σ' hfix' hinv']
  exact and_iff_right hconn

/-- **The criterion of page 9.** A graph `Γ` with `n ≥ 1` edges (`2n` arcs) is a tree, that is,
connected with `n + 1` vertices, iff its contour `C` is one polygon (some labelling `e` of its
`2n` sides carries `ρ_C` to the rotation of `Fin (2n)`) and the gluing `σ_C` is non-crossing in
that labelling. The direction « tree ⇒ one polygon » goes through the genus bound
`numCycles_add_numCycles_le`. -/
@[montpellier "152, 9"]
theorem critere [Finite D] {n : ℕ} (hcard : Nat.card D = 2 * n) (hn : 1 ≤ n)
    (Γ : GrapheCircularise D) :
    (Γ.Connexe ∧ numCycles Γ.ρ = n + 1) ↔
      ∃ e : D ≃ Fin (2 * n), (∀ x, e ((dictionnaire Γ).ρC x) = finRotate (2 * n) (e x)) ∧
        NonCrossing (e.permCongr Γ.σ.σ) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_equiv_finRotate hcard (by omega) _
      (une_face_of_arbre hcard hn Γ h.left h.right)
    exact ⟨e, he, (arbre_iff_nonCrossing_of_polygone hn Γ e he).mp h⟩
  · rintro ⟨e, he, hnc⟩
    exact (arbre_iff_nonCrossing_of_polygone hn Γ e he).mpr hnc

end Critere

end Grothendieck.Folder152
