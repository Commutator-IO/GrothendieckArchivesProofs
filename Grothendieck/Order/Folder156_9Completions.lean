/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8
public import Grothendieck.Order.Folder156_9Transposes
import Grothendieck.Attr

/-!
# Folder 156-9, page 49: a spatial atelier is the same thing as `(𝒜, ⊴, |o|)` (9.8)

`Folder156_9Transposes.lean` encodes the data `(𝒜, ⊴, |o|)` of page 49 (`AtspatData`, Atspat 1
and Atspat 2 read strictly), Atspat 3 (`AtspatData.Atspat3`) and the relation `≪̊` given by
condition (R) with `ψ (X°) = Y°` (`AtspatData.RingLE`), and proves that it is a preorder, an
order iff Atspat 3 under At 4. What was missing for the Proposition of page 49 is the atelier
side. This file adds it and proves the Proposition, corrected.

## The atelier side

Chapter IX works with the axioms of chapter VIII (folder 156-8), « Mag 1 à Mag 4 » renamed
« At 1 à At 4 » from page 40 on (the reading, p. 40: « Les axiomes Mag 1 à Mag 4 deviennent
désormais At 1 à At 4 »). They are literally the same axioms, so the structure
`Grothendieck.Folder156_8.IsMagasin le ref dis` of `Folder156_8.lean` is used as At 1 – At 4:
`⊴` and `≪` orders with `⊴ ⇒ ≪` (At 1), the least face of Mag 2 (At 2), `|o|` symmetric,
antireflexive and stable under `≪̊` (At 3), two distinct faces disjoint (At 4).

* `AtspatData.CondR` — condition (R) of page 45: a map `ψ : Dép X → Dép Y`, increasing for the
  transported orders, with `S ⊂ ψ(S)` (no condition on `ψ (X°)`: that is `RingLE`).
* `toAtspatData`, `Spatial` — the data `(𝒜, ⊴, |o|)` of an atelier, and the definition of
  pages 45–46: an atelier is *spatial* when (R) is also sufficient for `X ≪ Y`.
* `condR_of_ref` — pages 44–45: in every atelier, `X ≪ Y` implies (R) (`ψ` from the least faces
  of At 2, `X' ≪̊ φ(X')` giving `X'° ⊂ φ(X')°` by At 3).
* `AtspatData.isMagasin_condR` — pages 46–48: on data with Atspat 1, Atspat 2, Atspat 3 and At 4,
  the relation (R) satisfies At 1 – At 4 (« les axiomes At 1 à At 3 se vérifient alors »), with
  `≪̊` = `RingLE` (`AtspatData.intLe_condR_iff`).

## Main results

* `prop49` — **Proposition of page 49, corrected**: a spatial atelier structure `≪` on
  `(𝒜, ⊴, |o|)` exists iff these data satisfy Atspat 1, Atspat 2, Atspat 3 *and At 4*, and it is
  then unique: `≪` is (R). So a spatial atelier is the same thing as `(𝒜, ⊴, |o|)` with Atspat 1
  – Atspat 3 and At 4.
* `prop49_page_false` — **as listed on page 49 (« avec les seuls axiomes » Atspat 1 – Atspat 3),
  false**: four strata `X, X', X'', W`, `X'`, `X''` faces of `X` that are not disjoint, satisfy
  Atspat 1 – Atspat 3 and carry no atelier structure at all, since At 4 fails. The page itself
  says twice that At 4 must be imposed in advance (p. 46 margin, « l'axiome At 4 qu'il faut
  supposer »; p. 48, « il faut bien sûr l'imposer d'avance »), and the reading's footnote calls
  the strict Atspat 2 « At 4 »; the list of page 49 drops it. Atspat 2 is At 4 only for
  comparable faces.

The proofs follow the page's route: (R) is necessary by the map `φ` of At 2 (page 44), the
least face of At 2 for (R) is the face `Y₀` with `ψ (X°) = Y₀°` (a non-zero support is in no two
disjoint supports, page 44), and antisymmetry is page 47, (ii) (`ringLE_antisymm_iff`).

## Where the two transcriptions differ

Page 49: ours reads Atspat 2 as « Si `X ⊴ Y`, on a `X |o| Y` » (a stroke after `|o|`), the second
transcription (Book V) the strict `X ◁ Y`, which is the one formalised (as in
`Folder156_9Transposes.lean`). Both have « avec les seuls axiomes » and the list Atspat 1 –
Atspat 3 only. Page 46: the margin naming At 4 is in both; ours reads « qu'il faut supposer »
(uncertain), the second « qu'il faut rappeler » or « supposer » « ici, comme condition (i) ».

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter IX (July 1986), Folder 156-9,
  pp. 40, 43–49 (reading `transcripts/156-9/156-9.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_9

open Disposition Grothendieck.Folder156_8

section Atspat

variable {𝒜 : Type*}

namespace AtspatData

variable (A : AtspatData 𝒜)

/-- `Y° = supp° {Y}` (page 49). -/
abbrev o (Y : 𝒜) : Set 𝒜 := A.toDisposition.supp {Y}

/-- **Condition (R)** (page 45): every element of `Dép X` lies in an element of `Dép Y`, and the
map `ψ` so obtained is increasing for the transported orders. -/
@[montpellier "156-9, 45"]
def CondR (X Y : 𝒜) : Prop :=
  ∃ ψ : Set 𝒜 → Set 𝒜, (∀ S T, A.dep X S T → A.dep Y (ψ S) (ψ T)) ∧
    ∀ S, A.dep X S S → S ⊆ ψ S

variable {A}

lemma mem_o_self (X : 𝒜) : X ∈ A.o X := subset_supp _ rfl

lemma mem_o_iff {x Y : 𝒜} : x ∈ A.o Y ↔ ∀ y, A.disj y Y → A.disj x y := by
  change (∀ y, (∀ z ∈ ({Y} : Set 𝒜), A.disj y z) → A.disj x y) ↔ _
  simp

/-- `X |o| Y` gives `X° |o| Y°`. -/
lemma sdisj_o {X Y : 𝒜} (h : A.disj X Y) : A.toDisposition.SDisj (A.o X) (A.o Y) :=
  sdisj_supp_left.2 (sdisj_supp_right.2 fun a ha b hb => by
    rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb]; exact h)

/-- Two faces of `Y` whose supports meet are equal (At 4; page 44). -/
lemma eq_of_mem_o (h4 : A.At4) {Y a b z : 𝒜} (ha : A.le a Y) (hb : A.le b Y) (hza : z ∈ A.o a)
    (hzb : z ∈ A.o b) : a = b := by
  by_contra hne
  exact A.atspat1b_irrefl z (sdisj_o (h4 Y a b ha hb hne) z hza z hzb)

lemma exists_face_of_dep {Y : 𝒜} {S T : Set 𝒜} (h : A.dep Y S T) :
    ∃ a, A.le a Y ∧ S = A.o a := by
  obtain ⟨a, b, h1, h2, rfl, -⟩ := h
  exact ⟨a, A.atspat1a_trans h1 h2, rfl⟩

lemma dep_of_le {X Y : 𝒜} (h : A.le X Y) {S T : Set 𝒜} (hST : A.dep X S T) : A.dep Y S T := by
  obtain ⟨a, b, h1, h2, rfl, rfl⟩ := hST
  exact ⟨a, b, h1, A.atspat1a_trans h2 h, rfl, rfl⟩

lemma condR_refl (X : 𝒜) : A.CondR X X := ⟨id, fun _ _ h => h, fun _ _ => le_rfl⟩

lemma condR_trans {X Y Z : 𝒜} : A.CondR X Y → A.CondR Y Z → A.CondR X Z := by
  rintro ⟨ψ, h1, h2⟩ ⟨χ, k1, k2⟩
  exact ⟨χ ∘ ψ, fun S T h => k1 _ _ (h1 S T h), fun S h => (h2 S h).trans (k2 _ (h1 S S h))⟩

/-- `X ⊴ Y` implies (R), with `ψ` the identity. -/
lemma condR_of_le {X Y : 𝒜} (h : A.le X Y) : A.CondR X Y :=
  ⟨id, fun _ _ hST => dep_of_le h hST, fun _ _ => le_rfl⟩

lemma condR_of_ringLE {X Y : 𝒜} (h : A.RingLE X Y) : A.CondR X Y :=
  let ⟨ψ, h1, h2, _⟩ := h
  ⟨ψ, h1, h2⟩

lemma o_subset_of_ringLE {X Y : 𝒜} (h : A.RingLE X Y) : A.o X ⊆ A.o Y := by
  obtain ⟨ψ, -, h2, he⟩ := h
  intro z hz
  have := h2 _ (A.dep_top X) hz
  rwa [he] at this

variable (h4 : A.At4)
include h4

/-- The image of `X°` under `ψ` is the support of a face `Y₀` of `Y`, and `ψ` is then a map
`Dép X → Dép Y₀` sending `X°` to `Y₀°`: `X ≪̊ Y₀` in the sense of `RingLE`. -/
lemma exists_top_face {X Y : 𝒜} {ψ : Set 𝒜 → Set 𝒜}
    (h1 : ∀ S T, A.dep X S T → A.dep Y (ψ S) (ψ T)) (h2 : ∀ S, A.dep X S S → S ⊆ ψ S) :
    ∃ Y₀, A.le Y₀ Y ∧ ψ (A.o X) = A.o Y₀ ∧ A.RingLE X Y₀ := by
  obtain ⟨Y₀, hY₀, he⟩ := exists_face_of_dep (h1 _ _ (A.dep_top X))
  refine ⟨Y₀, hY₀, he, ψ, fun S T hST => ?_, h2, he⟩
  obtain ⟨a, b, hab, hbY, hSa, hTb⟩ := h1 S T hST
  have hT : A.dep X T (A.o X) := A.dep_le_top (A.dep_refl_right hST)
  obtain ⟨c, d, hcd, hdY, hTc, hXd⟩ := h1 T (A.o X) hT
  rw [he] at hXd
  have hbc : b = c := eq_of_mem_o h4 hbY (A.atspat1a_trans hcd hdY) (mem_o_self b)
    ((hTb.symm.trans hTc : A.o b = A.o c) ▸ mem_o_self b)
  have hdY₀ : d = Y₀ :=
    eq_of_mem_o h4 hdY hY₀ (mem_o_self d) ((hXd : A.o Y₀ = A.o d) ▸ mem_o_self d)
  subst hbc hdY₀
  exact ⟨a, b, hab, hcd, hSa, hTb⟩

/-- The face `Y₀` with `ψ (X°) = Y₀°` is the least face `W ⊴ Y` with (R) for `X, W`: the least
element of At 2 (page 44: a non-zero support lies in no two disjoint supports). -/
lemma top_face_le {X Y Y₀ W : 𝒜} {ψ : Set 𝒜 → Set 𝒜} (h2 : ∀ S, A.dep X S S → S ⊆ ψ S)
    (hY₀ : A.le Y₀ Y) (he : ψ (A.o X) = A.o Y₀) (hW : A.le W Y) (hXW : A.CondR X W) :
    A.le Y₀ W := by
  obtain ⟨χ, k1, k2⟩ := hXW
  obtain ⟨W₁, hW₁, he', -⟩ := exists_top_face h4 k1 k2
  have hx₁ : X ∈ A.o Y₀ := (he : ψ (A.o X) = A.o Y₀) ▸ h2 _ (A.dep_top X) (mem_o_self X)
  have hx₂ : X ∈ A.o W₁ := (he' : χ (A.o X) = A.o W₁) ▸ k2 _ (A.dep_top X) (mem_o_self X)
  rw [eq_of_mem_o h4 hY₀ (A.atspat1a_trans hW₁ hW) hx₁ hx₂]
  exact hW₁

/-- If (R) holds both ways, `χ (Y°) = X°`. -/
lemma top_eq_of_condR {X Y : 𝒜} {ψ χ : Set 𝒜 → Set 𝒜}
    (h1 : ∀ S T, A.dep X S T → A.dep Y (ψ S) (ψ T)) (h2 : ∀ S, A.dep X S S → S ⊆ ψ S)
    (k1 : ∀ S T, A.dep Y S T → A.dep X (χ S) (χ T)) (k2 : ∀ S, A.dep Y S S → S ⊆ χ S) :
    χ (A.o Y) = A.o X := by
  obtain ⟨Y₀, hY₀, he, -⟩ := exists_top_face h4 h1 h2
  have hXX := A.dep_top X
  have hψ : A.dep Y (ψ (A.o X)) (ψ (A.o X)) := h1 _ _ hXX
  have hc : A.o X = χ (ψ (A.o X)) := A.dep_eq_of_subset h4 hXX (k1 _ _ hψ)
    ((h2 _ hXX).trans (k2 _ hψ))
  have hY : A.dep Y (A.o Y₀) (A.o Y) := ⟨Y₀, Y, hY₀, A.atspat1a_refl Y, rfl, rfl⟩
  rw [← he] at hY
  have k := k1 _ _ hY
  rw [← hc] at k
  exact (A.dep_antisymm h4 k (A.dep_le_top (A.dep_refl_right k))).symm

/-- Under Atspat 3, (R) is antisymmetric (page 47, (ii)). -/
lemma condR_antisymm (h3 : A.Atspat3) {X Y : 𝒜} (hXY : A.CondR X Y) (hYX : A.CondR Y X) :
    X = Y := by
  obtain ⟨ψ, h1, h2⟩ := hXY
  obtain ⟨χ, k1, k2⟩ := hYX
  exact (A.ringLE_antisymm_iff h4).2 h3 X Y ⟨ψ, h1, h2, top_eq_of_condR h4 k1 k2 h1 h2⟩
    ⟨χ, k1, k2, top_eq_of_condR h4 h1 h2 k1 k2⟩

/-- For (R), the interior refinement of At 2 is `RingLE`: `X ≪̊ Y` iff some `ψ` with (R) sends
`X°` to `Y°` (page 47). -/
lemma intLe_condR_iff {X Y : 𝒜} : IntLe A.le A.CondR X Y ↔ A.RingLE X Y := by
  constructor
  · rintro ⟨⟨ψ, h1, h2⟩, hmin⟩
    obtain ⟨Y₀, hY₀, he, hr⟩ := exists_top_face h4 h1 h2
    rwa [hmin Y₀ hY₀ (condR_of_ringLE hr)] at hr
  · intro hr
    obtain ⟨ψ, h1, h2, he⟩ := hr
    refine ⟨⟨ψ, h1, h2⟩, fun Z hZ hXZ => ?_⟩
    exact A.atspat1a_antisymm hZ (top_face_le h4 h2 (A.atspat1a_refl Y) he hZ hXZ)

/-- **Pages 46–48.** On data with Atspat 1 – Atspat 3 and At 4, condition (R) is an atelier
structure: At 1 – At 4 hold (« les axiomes At 1 à At 3 se vérifient alors, At 4 devant être
imposé d'avance »). -/
@[montpellier "156-9, 46–48"]
theorem isMagasin_condR (h3 : A.Atspat3) : IsMagasin A.le A.CondR A.disj where
  le_refl := A.atspat1a_refl
  le_trans _ _ _ := A.atspat1a_trans
  le_antisymm _ _ := A.atspat1a_antisymm
  ref_refl := condR_refl
  ref_trans _ _ _ := condR_trans
  ref_antisymm _ _ := condR_antisymm h4 h3
  le_ref _ _ := condR_of_le
  mag2 X Y hXY := by
    obtain ⟨ψ, h1, h2⟩ := hXY
    obtain ⟨Y₀, hY₀, he, hr⟩ := exists_top_face h4 h1 h2
    exact ⟨Y₀, hY₀, condR_of_ringLE hr, fun W hW hXW => top_face_le h4 h2 hY₀ he hW hXW⟩
  dis_symm _ _ := A.atspat1b_symm
  dis_irrefl := A.atspat1b_irrefl
  mag3 X Y X' Y' hXY hX' hY' := sdisj_o hXY X'
    (o_subset_of_ringLE ((intLe_condR_iff h4).1 hX') (mem_o_self X')) Y'
    (o_subset_of_ringLE ((intLe_condR_iff h4).1 hY') (mem_o_self Y'))
  mag4 := h4

end AtspatData

variable {le ref dis : 𝒜 → 𝒜 → Prop}

/-- The data `(𝒜, ⊴, |o|)` of an atelier (At 1 – At 4 = Mag 1 – Mag 4): Atspat 1 and Atspat 2
hold (Atspat 2 is At 4 for `X ◁ Y` and `Y` itself). -/
def toAtspatData (h : IsMagasin le ref dis) : AtspatData 𝒜 where
  le := le
  disj := dis
  atspat1a_refl := h.le_refl
  atspat1a_antisymm := h.le_antisymm _ _
  atspat1a_trans := h.le_trans _ _ _
  atspat1b_symm := h.dis_symm _ _
  atspat1b_irrefl := h.dis_irrefl
  atspat2 {X Y} hXY hne := h.mag4 Y X Y hXY (h.le_refl Y) hne

/-- **Definition, pages 45–46**: an atelier is *spatial* when condition (R) is also sufficient
for `X ≪ Y`. -/
@[montpellier "156-9, 45–46"]
def Spatial (h : IsMagasin le ref dis) : Prop :=
  ∀ X Y, (toAtspatData h).CondR X Y → ref X Y

/-- **Pages 44–45**: in every atelier, `X ≪ Y` implies condition (R). The map `ψ` sends `X'°`,
`X' ⊴ X`, to `φ(X')°`, `φ(X')` the least face of `Y` refined by `X'` (At 2); it is increasing by
the minimality, and `X'° ⊂ φ(X')°` since `X' ≪̊ φ(X')` (At 3). -/
@[montpellier "156-9, 44–45"]
theorem condR_of_ref (h : IsMagasin le ref dis) {X Y : 𝒜} (hXY : ref X Y) :
    (toAtspatData h).CondR X Y := by
  classical
  set A := toAtspatData h
  have h4 : A.At4 := h.mag4
  have hr : ∀ a, le a X → ref a Y := fun a ha => h.ref_trans _ _ _ (h.le_ref _ _ ha) hXY
  let φ : 𝒜 → 𝒜 := fun a => if ha : ref a Y then Classical.choose (h.mag2 a Y ha) else a
  have hφ : ∀ a, le a X → le (φ a) Y ∧ ref a (φ a) ∧ ∀ W, le W Y → ref a W → le (φ a) W := by
    intro a ha
    simp only [φ]
    split_ifs with hra
    · exact Classical.choose_spec (h.mag2 a Y hra)
    · exact absurd (hr a ha) hra
  let ψ : Set 𝒜 → Set 𝒜 := fun S =>
    if hS : ∃ a, le a X ∧ S = A.o a then A.o (φ (Classical.choose hS)) else S
  have hψ : ∀ a, le a X → ψ (A.o a) = A.o (φ a) := by
    intro a ha
    simp only [ψ]
    split_ifs with hS
    · obtain ⟨ha', he⟩ := Classical.choose_spec hS
      rw [← AtspatData.eq_of_mem_o h4 ha ha' (AtspatData.mem_o_self a)
        ((he : A.o a = A.o _) ▸ AtspatData.mem_o_self a)]
    · exact absurd ⟨a, ha, rfl⟩ hS
  refine ⟨ψ, fun S T hST => ?_, fun S hS => ?_⟩
  · obtain ⟨a, b, hab, hbX, rfl, rfl⟩ := hST
    have haX : le a X := h.le_trans _ _ _ hab hbX
    rw [hψ a haX, hψ b hbX]
    obtain ⟨hφb, hbφ, -⟩ := hφ b hbX
    obtain ⟨-, -, hamin⟩ := hφ a haX
    exact ⟨φ a, φ b, hamin _ hφb (h.ref_trans _ _ _ (h.le_ref _ _ hab) hbφ), hφb, rfl, rfl⟩
  · obtain ⟨a, haX, rfl⟩ := AtspatData.exists_face_of_dep hS
    rw [hψ a haX]
    obtain ⟨-, haφ, hamin⟩ := hφ a haX
    have hint : IntLe le ref a (φ a) :=
      ⟨haφ, fun W hW haW => h.le_antisymm _ _ hW (hamin W (h.le_trans _ _ _ hW (hφ a haX).1) haW)⟩
    refine cosupp_anti fun z hz => ?_
    have hz' : dis z (φ a) := hz (φ a) rfl
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact h.mag3 z (φ a) z a hz' (intLe_refl h z) hint

/-- **Proposition, page 49, corrected.** On `(𝒜, ⊴, |o|)`, a spatial atelier structure `≪`
exists iff the data satisfy Atspat 1, Atspat 2 (strict), Atspat 3 and At 4; it is then unique,
`≪` being condition (R). So a spatial atelier is the same thing as data `(𝒜, ⊴, |o|)` with
Atspat 1 – Atspat 3 *and At 4*, the axiom the page says must be imposed in advance (pp. 46, 48)
and drops from its list (`prop49_page_false`). -/
theorem prop49 :
    (∃ h : IsMagasin le ref dis, Spatial h) ↔
      ∃ A : AtspatData 𝒜, A.le = le ∧ A.disj = dis ∧ A.At4 ∧ A.Atspat3 ∧ ref = A.CondR := by
  constructor
  · rintro ⟨h, hs⟩
    set A := toAtspatData h
    have h4 : A.At4 := h.mag4
    have heq : ref = A.CondR :=
      funext₂ fun X Y => propext ⟨condR_of_ref h, hs X Y⟩
    refine ⟨A, rfl, rfl, h4, (A.ringLE_antisymm_iff h4).1 fun X Y hXY hYX => ?_, heq⟩
    exact h.ref_antisymm _ _ (hs X Y (AtspatData.condR_of_ringLE hXY))
      (hs Y X (AtspatData.condR_of_ringLE hYX))
  · rintro ⟨A, rfl, rfl, h4, h3, rfl⟩
    exact ⟨A.isMagasin_condR h4 h3, fun _ _ hc => hc⟩

/-! ### The list of page 49 alone is not enough -/

/-- The disjunction of the counter-example: `X = 0` is disjoint from its faces `X' = 1`,
`X'' = 2`, and `W = 3` from `X'`. -/
def disj₄ (a b : Fin 4) : Prop :=
  ({a, b} : Finset (Fin 4)) ∈ ({{0, 1}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4)))

instance : DecidableRel disj₄ := fun _ _ => by unfold disj₄; infer_instance

/-- The faces of the counter-example: `1 ⊴ 0`, `2 ⊴ 0`. -/
def le₄ (a b : Fin 4) : Prop := a = b ∨ (b = 0 ∧ (a = 1 ∨ a = 2))

instance : DecidableRel le₄ := fun _ _ => by unfold le₄; infer_instance

/-- The data `(𝒜, ⊴, |o|)` of the counter-example, with Atspat 1 and Atspat 2. -/
def ex₄ : AtspatData (Fin 4) where
  le := le₄
  disj := disj₄
  atspat1a_refl := by decide
  atspat1a_antisymm {X Y} := by revert X Y; decide
  atspat1a_trans {X Y Z} := by revert X Y Z; decide
  atspat1b_symm {X Y} := by revert X Y; decide
  atspat1b_irrefl := by decide
  atspat2 {X Y} := by revert X Y; decide

/-- If `Y ↦ Y°` is injective, Atspat 3 holds. -/
theorem AtspatData.atspat3_of_injective (A : AtspatData 𝒜) (hinj : Function.Injective A.o) :
    A.Atspat3 := by
  intro X Y hXY
  have face : ∀ {X Y : 𝒜}, A.dep X = A.dep Y → A.le X Y := by
    intro X Y e
    have hX : A.dep Y (A.o X) (A.o X) := e ▸ A.dep_top X
    obtain ⟨a, ha, he⟩ := AtspatData.exists_face_of_dep hX
    exact hinj he ▸ ha
  exact A.atspat1a_antisymm (face hXY) (face hXY.symm)

/-- **Page 49, as listed (« avec les seuls axiomes » Atspat 1 – Atspat 3): false.** The four
strata `X = 0`, `X' = 1`, `X'' = 2`, `W = 3`, with `X', X'' ◁ X`, `X |o| X'`, `X |o| X''` and
`W |o| X'`, satisfy Atspat 1 – Atspat 3, but `X'` and `X''` are distinct faces of `X` that are not
disjoint: At 4 fails, so no relation `≪` makes them an atelier, spatial or not. -/
@[montpellier "156-9, 49"]
theorem prop49_page_false : ex₄.Atspat3 ∧ ¬ ex₄.At4 ∧ ∀ ref, ¬ IsMagasin ex₄.le ref ex₄.disj := by
  have key : ∀ i j : Fin 4, (∀ y, disj₄ y j → disj₄ i y) → (∀ y, disj₄ y i → disj₄ j y) →
      i = j := by decide
  have hnot : ¬ disj₄ 1 2 := by decide
  refine ⟨ex₄.atspat3_of_injective fun i j e => key i j ?_ ?_, fun h4 => hnot ?_,
    fun ref h => hnot (h.mag4 0 1 2 (by decide : le₄ 1 0) (by decide : le₄ 2 0) (by decide))⟩
  · exact AtspatData.mem_o_iff.1 (e ▸ AtspatData.mem_o_self i)
  · exact AtspatData.mem_o_iff.1 (e.symm ▸ AtspatData.mem_o_self j)
  · exact h4 0 1 2 (by decide : le₄ 1 0) (by decide : le₄ 2 0) (by decide)

end Atspat

end Grothendieck.Folder156_9
