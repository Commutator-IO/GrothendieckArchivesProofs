/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 91, pages 43 and 76: descent of properness, and finite parts of a scheme

Two statements of folder 91 about schemes that need no Weil restriction to be stated.

* **Page 43, Question** (in the margin): « Si `T/S` est fidèlement plat et fini, et `Y/S` est
  tel que `Y ×_S T/T` soit propre, est-il vrai que `Y/S` l'est ? — Oui dans le cas `S` loc.
  noeth. » (by Chow's criterion). The answer is yes without the noetherian hypothesis, by fpqc
  descent (`page43_question`): universally closed and locally of finite type descend along
  surjective flat quasi-compact morphisms (Mathlib), and so does « separated », because the
  diagonal is an immersion and is a closed immersion as soon as it is universally closed.
* **Page 76, Lemme**: `S` noetherian, `𝔛` of finite type over `S`, `(𝔛ᵢ)` a family of open
  sets such that every part `E` of `𝔛` with `card E ≤ n` lies in some `𝔛ᵢ`: a finite
  subfamily has the same property (`page76_lemma`). The page uses that
  `𝔛 ×_S ⋯ ×_S 𝔛` is noetherian; the proof here uses that `|𝔛|ⁿ` is quasi-compact (Tychonoff),
  which is all that is needed of the hypotheses.

## Not formalised

The margin (*) of page 43 for « projectif » (descent of projectivity along `T/S`, and the
ampleness of `det f_*(L)`); the Corollaire 2 of page 76 that the Lemme serves
(`φ_{S'/S}(𝔛)` of finite type), which needs the Weil restriction as a scheme.

## References

* A. Grothendieck, folder 91, pages 43, 76
* Stacks Project, tags 02KZ (descent of universally closed), 02L0 (of separated)
-/

@[expose] public section

open CategoryTheory Limits

namespace Grothendieck.Folder91SchemeLemmas

open AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- **Page 43, Question.** If `T → S` is finite, flat and surjective (« fidèlement plat et
fini ») and `Y ×_S T → T` is proper, then `Y → S` is proper. The page answers « oui » for `S`
locally noetherian; no hypothesis on `S` is needed. -/
@[montpellier "91, 43"]
theorem page43_question {S T Y : Scheme.{u}} (f : T ⟶ S) [IsFinite f] [Flat f] [Surjective f]
    (g : Y ⟶ S) [IsProper (pullback.snd g f)] : IsProper g := by
  have hQ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) f :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hUC : UniversallyClosed g :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @UniversallyClosed)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hQ
      (inferInstanceAs (UniversallyClosed (pullback.snd g f)))
  have hLFT : LocallyOfFiniteType g :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (P := @LocallyOfFiniteType)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hQ
      (inferInstanceAs (LocallyOfFiniteType (pullback.snd g f)))
  have : MorphismProperty.RespectsIso (@UniversallyClosed : MorphismProperty Scheme.{u}) :=
    universallyClosed_respectsIso
  have hd : UniversallyClosed (pullback.diagonal g) :=
    MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := MorphismProperty.diagonal (@UniversallyClosed : MorphismProperty Scheme.{u}))
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hQ
      (show UniversallyClosed (pullback.diagonal (pullback.snd g f)) from inferInstance)
  have hci : IsClosedImmersion (pullback.diagonal g) :=
    .of_isPreimmersion _ (pullback.diagonal g).isClosedMap.isClosed_range
  have : IsSeparated g := ⟨hci⟩
  exact IsProper.mk

/-- A non-empty finite set with at most `n` elements is the range of a map `Fin n → X`. -/
theorem exists_fin_surj {X : Type*} {n : ℕ} (E : Finset X) (hE : E.Nonempty) (hn : E.card ≤ n) :
    ∃ x : Fin n → X, ∀ e ∈ E, ∃ k, x k = e := by
  classical
  obtain ⟨e₀, he₀⟩ := hE
  refine ⟨fun k => if h : (k : ℕ) < E.card then (E.equivFin.symm ⟨k, h⟩ : X) else e₀, ?_⟩
  intro e he
  refine ⟨⟨E.equivFin ⟨e, he⟩, lt_of_lt_of_le (E.equivFin ⟨e, he⟩).isLt hn⟩, ?_⟩
  simp

/-- **Page 76, Lemme.** `S` noetherian, `𝔛` of finite type over `S`, `n` an integer, `(𝔛ᵢ)` a
family of open sets of `𝔛` such that every part `E` of `𝔛` with `card E ≤ n` is contained in
some `𝔛ᵢ`. Then a finite subfamily has the same property. -/
@[montpellier "91, 76"]
theorem page76_lemma {S X : Scheme.{u}} [IsNoetherian S] (p : X ⟶ S) [LocallyOfFiniteType p]
    [QuasiCompact p] (n : ℕ) {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (h : ∀ E : Finset X, E.card ≤ n → ∃ i, (E : Set X) ⊆ U i) :
    ∃ J : Finset ι, ∀ E : Finset X, E.card ≤ n → ∃ i ∈ J, (E : Set X) ⊆ U i := by
  classical
  have hX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨i₀, -⟩ := h ∅ (by simp)
  let V : ι → Set (Fin n → X) := fun i => Set.univ.pi fun _ => U i
  have hV : ∀ i, IsOpen (V i) := fun i =>
    isOpen_set_pi Set.finite_univ fun _ _ => hU i
  have hcov : (Set.univ : Set (Fin n → X)) ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i, hi⟩ := h (Finset.univ.image x)
      ((Finset.card_image_le).trans (by simp))
    refine Set.mem_iUnion.2 ⟨i, fun k _ => hi ?_⟩
    simp
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover V hV hcov
  refine ⟨insert i₀ J, fun E hE => ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨i₀, Finset.mem_insert_self _ _, by simp⟩
  obtain ⟨x, hx⟩ := exists_fin_surj E hne hE
  obtain ⟨i, hiJ, hi⟩ := Set.mem_iUnion₂.1 (hJ (Set.mem_univ x))
  refine ⟨i, Finset.mem_insert_of_mem hiJ, fun e he => ?_⟩
  obtain ⟨k, rfl⟩ := hx e he
  exact hi k (Set.mem_univ k)

end Grothendieck.Folder91SchemeLemmas
