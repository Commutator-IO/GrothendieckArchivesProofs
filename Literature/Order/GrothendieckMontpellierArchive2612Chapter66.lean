/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Order.Alderliefste2612_02941MagPrime
public import Literature.Order.GrothendieckMontpellierArchive2612Issue1Formes

/-!
# An outside chapter of 23 December 2026 on the four drafts of *Analysis situs*: the mirror, the
smallest disjointness, the missing axiom

The source is Chapter 66, « The four versions of *Analysis situs* compared », of *Tame topology
and finite figures* (Book V), draft of 23 December 2026 of the repository
grothendieck-montpellier-archive, the edition of the second transcription (AI-produced; not
checked by a human). Its Theorems `fv:mirror`, `fv:smallest`, `fv:missing-axiom`, its Example
`fv:three-pieces` and the infinite example after `fv:missing-axiom` are read here as claims to
test. They bear on folders 156-4 (pp. 52–88), 156-6 (pp. 13, 16–27), 156-7 (pp. 3–6, 42) and 156-8
(pp. 7–11, 17–20, 28–30). The statements are the chapter's or ours, not the manuscript's, and
carry no page tag.

**1. The mirror** (`fv:mirror`): **confirmed**. A *system of pieces* (`IsPieces`) has two orders,
`≤` and « interior to » `≪̊`, with (P1), (P2), which are Mag 2′ a), b) of 156-8 p. 30.
* `IsPieces.mirror`, `isPieces_mirror_iff`: `X ≤* Y ⟺ Y ≪̊ X`, `X ≪̊* Y ⟺ Y ≤ X` is again one.
* `isCompat_iff_isDisj_mirror`, `isDisj_iff_isCompat_mirror`: a relation is a compatibility
  ((C1′)–(C3′), `IsCompat`) iff its negation is a disjointness ((D1)–(D3), `IsDisj`) for the
  mirror. No axiom on the two orders is used.
* On the drafts. `isMagasin_iff`: a magasin (Mag 1 – Mag 4) is a system of pieces with a
  disjointness; `pieces_of_atelier`, `exists_atelier_of_pieces`: the multistrates of an atelier
  are a system of pieces with a compatibility, and all such systems arise so. Hence
  `isMagasin_mirror_atelier`: the mirror of the multistrates of any atelier of 156-6
  (At 1 – At 7) is a magasin of 156-8, with `|∘|` « not compatible »; and
  `exists_atelier_mirror_magasin`: the mirror of any magasin is the set of multistrates of an
  atelier.
The proofs of the first two items follow the chapter; the translation to the drafts is ours, with
the construction of 156-7 p. 42 (`Folder156_7.MLambdaOrd.atelier`).

**2. The smallest disjointness** (`fv:smallest`): **confirmed**, (a) `isDisj_dis₀`, (b)
`dis₀_le_iff`, (c) `exists_isDisj_iff`, `criterion_iff_dis₀`, `dis₀_le_of_compatOf`, by the
chapter's proofs. `compat_iff_compatOf`: its compatibility of a disjointness is `≶` of 156-8 p. 7.
On the drafts (ours):
* `exists_isMagasin_iff`: the multistrates of an atelier come from a magasin iff the criterion
  (`MagCriterion`) holds.
* `iso_figAtelier_iff`: **an atelier of 156-7 is the atelier of figures of a magasin**
  (156-8 pp. 17–20), up to an isomorphism matching `≪`, **iff the criterion holds and every set of
  pairwise compatible multistrates is bounded above**. The second condition is not in the chapter,
  which compares pieces only.
* `threeStrata_not_magCriterion`: the Example `fv:three-pieces` is our `threeStrata` of
  22 December, its pieces `a, b, b'` being our `b, a, c`. `threeStrata_no_first`: as the chapter
  says, it comes from no structure of the first draft (C 6 (a), C 7₀) either.

**3. The missing axiom** (`fv:missing-axiom`): **confirmed**, with the hypotheses made exact.
`sd` is `≼`, and « a piece refines » is (1.29), `Raff`.
* `missing_axiom_tfae`: (i) `RaffInf`, (ii) `InfCommFam`, (iii) `PropP78b` (4.16 b), At 5) are
  equivalent for non-empty families, under C 1, C 2, C 6 (a), (b), (c), C 7₀ and sup-prime
  multistrates. (i) ⟺ (ii) needs only C 2, C 6 (a), (b), C 7₀. C 3, C 4, C 5, C 8 are not used, nor
  that `≼` is an order.
* `two_parts_tfae`: for two sub-figures, (i), (ii) (which is `Depart5.InfComm`) and Lemme 2 of
  156-4 p. 78 are equivalent, under C 2, C 6 (a), (b), C 7₀.
* `propP78b_of_raffInf₂`: two sub-figures suffice if the multistrates have no infinite descending
  chain (C 1, C 2, C 6 (c), sup-prime). `Depart5.prop_p78_b_of_infComm` asked this of all figures.
* `at7_raff_of_raffInf₂`: « interior to » is transitive (At 7) under the axiom for two
  sub-figures, without finiteness (`≼` transitive, C 1, C 2, C 6, C 7₀, sup-prime).
* `pieces_of_propP78b`, `atelierOfContree` (ours): with the axiom, a contrée with sup-prime
  multistrates is an atelier (At 1 – At 7) on the same figures, for the refinement by strata.
* `comb_example`: in the chapter's infinite example the axiom holds for two sub-figures and fails
  for families. **C 4 fails there** (`Comb.not_c4`), all the other axioms hold: the example meets
  the hypotheses the theorem lists and is not a contrée.
* `combContree`, `comb_contree` (ours): with one more piece, a common face of all the others,
  C 1 – C 8 all hold and the conclusion is the same. So C 1 – C 8, sup-primeness and `InfComm` do
  not give 4.16 b).
* The Examples `fv:nine-six` are the models of the 22 December file: (1) is `NineFig`, `p` and `q`
  exchanged (`nineFig_not_at7`); (2) is `SixFig` (`sixFig_not_at4_mpr`), and `sixFig_propP78b`
  adds that the missing axiom holds there.

## Discrepancies

None of the three theorems is false. The chapter does not say that its infinite example fails
C 4, and does not state the boundedness condition of `iso_figAtelier_iff`. That condition does not
follow from the criterion: the finite subsets of an infinite set, with `≪` the inclusion, form an
atelier that satisfies the criterion and not the condition (checked by hand, not in Lean).

## Not formalised

The remarks on strict factorization systems and distributive laws. The part of At Fil (156-8 p. 19)
for the ateliers inside `𝔉_𝓜`.

## References

* A. Grothendieck, folder 156-4, pp. 52–88; folder 156-6, pp. 13, 16–27; folder 156-7, pp. 3–6,
  42; folder 156-8, pp. 7–11, 17–20, 28–30
* *Tame topology and finite figures*, Book V, draft of 23 December 2026, Chapter 66
  (AI-produced)
-/

@[expose] public section

namespace Literature.GrothendieckMontpellierArchive2612Ch66

open Grothendieck
open Folder156_8 (IsMagasin IsMagasin' IntLe disOf isMagasin'_disOf_iff)
open Folder156_7 (Mult MLambdaOrd IntLlD)
open Folder156_6.Atelier (IsMult IntLl)
open Folder156_Versions (Fig figAtelier tildeF isMult_iff_tildeF isMult_tildeF tildeF_le_tildeF
  tildeF_injective intLl_tildeF compat_of_compat_tildeF intLe_mult_iff isMagasin'_of_isMagasin)
open Literature.Alderliefste2612_02941 (RefOf Mag4 intLe_refOf_iff isMagasin_of_isMagasin')
open Literature.GrothendieckMontpellierArchive2612Issue1 (isMult_map compat_map Tri hTri
  threeStrata)

/-! ## 1. Systems of pieces, compatibilities, disjointnesses, and the mirror -/

section Pieces

variable {M : Type*}

/-- A *system of pieces* (chapter 66, Definition `fv:pieces`): two orders, `le` (« is a face
of ») and `int` (« is interior to »), with (P1) and (P2), which are Mag 2′ a) and b) of 156-8
p. 30. -/
structure IsPieces (le int : M → M → Prop) : Prop where
  le_refl : ∀ X, le X X
  le_trans : ∀ X Y Z, le X Y → le Y Z → le X Z
  le_antisymm : ∀ X Y, le X Y → le Y X → X = Y
  int_refl : ∀ X, int X X
  int_trans : ∀ X Y Z, int X Y → int Y Z → int X Z
  int_antisymm : ∀ X Y, int X Y → int Y X → X = Y
  /-- (P1): `X` is interior to at most one face of `Y`. -/
  p1 : ∀ X Y Z Z', int X Z → le Z Y → int X Z' → le Z' Y → Z = Z'
  /-- (P2): a face of a piece interior to `Z` is interior to a face of `Z`. -/
  p2 : ∀ X Y Z, le X Y → int Y Z → ∃ W, int X W ∧ le W Z

/-- A *compatibility* (Definition `fv:relations`): symmetric, with (C1′), (C2′), (C3′). -/
structure IsCompat (le int c : M → M → Prop) : Prop where
  symm : ∀ X Y, c X Y → c Y X
  c1 : ∀ X, c X X
  c2 : ∀ X Y X' Y', c X Y → le X' X → le Y' Y → c X' Y'
  c3 : ∀ X Y Z, int X Y → int X Z → Y ≠ Z → ¬ c Y Z

/-- A *disjointness* (Definition `fv:relations`): symmetric, with (D1), (D2) (Mag 3 of 156-8
p. 7) and (D3) (Mag 4 of p. 7). -/
structure IsDisj (le int d : M → M → Prop) : Prop where
  symm : ∀ X Y, d X Y → d Y X
  d1 : ∀ X, ¬ d X X
  d2 : ∀ X Y X' Y', d X Y → int X' X → int Y' Y → d X' Y'
  d3 : ∀ X Y Z, le Y X → le Z X → Y ≠ Z → d Y Z

variable {le int : M → M → Prop}

/-- **The mirror of a system of pieces is one** (`fv:mirror`, first half): reverse and exchange
the two orders, `X ≤* Y ⟺ Y ≪̊ X` and `X ≪̊* Y ⟺ Y ≤ X`. -/
theorem IsPieces.mirror (h : IsPieces le int) : IsPieces (flip int) (flip le) where
  le_refl := h.int_refl
  le_trans _ _ _ h1 h2 := h.int_trans _ _ _ h2 h1
  le_antisymm _ _ h1 h2 := h.int_antisymm _ _ h2 h1
  int_refl := h.le_refl
  int_trans _ _ _ h1 h2 := h.le_trans _ _ _ h2 h1
  int_antisymm _ _ h1 h2 := h.le_antisymm _ _ h2 h1
  p1 X Y Z Z' h1 h2 h3 h4 := h.p1 Y X Z Z' h2 h1 h4 h3
  p2 X Y Z h1 h2 :=
    let ⟨W, hW, hW'⟩ := h.p2 Z Y X h2 h1
    ⟨W, hW', hW⟩

/-- The mirror is an involution, so the first half of `fv:mirror` is an equivalence. -/
theorem isPieces_mirror_iff : IsPieces (flip int) (flip le) ↔ IsPieces le int :=
  ⟨fun h => h.mirror, fun h => h.mirror⟩

/-- **The mirror exchanges compatibility and disjointness** (`fv:mirror`, second half): `c` is a
compatibility for `(≤, ≪̊)` iff its negation is a disjointness for the mirror orders. (C1′) is
(D1), (C2′) is (D2), (C3′) is (D3). No axiom on the two relations is used. -/
theorem isCompat_iff_isDisj_mirror {c : M → M → Prop} :
    IsCompat le int c ↔ IsDisj (flip int) (flip le) fun X Y => ¬ c X Y := by
  constructor
  · intro h
    exact ⟨fun X Y hn hc => hn (h.symm Y X hc), fun X hn => hn (h.c1 X),
      fun X Y X' Y' hn h1 h2 hc => hn (h.c2 X' Y' X Y hc h1 h2), h.c3⟩
  · intro h
    refine ⟨fun X Y hc => ?_, fun X => not_not.1 (h.d1 X), fun X Y X' Y' hc h1 h2 => ?_, h.d3⟩
    · by_contra hn
      exact h.symm Y X hn hc
    · by_contra hn
      exact h.d2 X' Y' X Y hn h1 h2 hc

/-- The same, from the side of the disjointness. -/
theorem isDisj_iff_isCompat_mirror {d : M → M → Prop} :
    IsDisj le int d ↔ IsCompat (flip int) (flip le) fun X Y => ¬ d X Y := by
  rw [isCompat_iff_isDisj_mirror]
  simp only [not_not]
  exact Iff.rfl

/-- The refinement `≪` of `(*)` of 156-8 p. 28 is reversed by the mirror. -/
theorem refOf_mirror {X Y : M} : RefOf (flip int) (flip le) X Y ↔ RefOf le int Y X :=
  ⟨fun ⟨Z, h1, h2⟩ => ⟨Z, h2, h1⟩, fun ⟨Z, h1, h2⟩ => ⟨Z, h2, h1⟩⟩

/-- In a system of pieces the interior incidence of `≪` (`RefOf`) is the given one. -/
theorem IsPieces.intLe_refOf (h : IsPieces le int) {X Y : M} :
    IntLe le (RefOf le int) X Y ↔ int X Y :=
  intLe_refOf_iff (isMagasin'_disOf_iff.2 ⟨⟨h.le_refl, h.le_trans, h.le_antisymm, h.int_refl,
    h.int_trans, h.int_antisymm⟩, h.p1, fun X Y X' h1 h2 =>
      let ⟨W, hW, hW'⟩ := h.p2 X' X Y h2 h1
      ⟨W, hW', hW⟩⟩)

/-! ### The fourth draft: a magasin is a system of pieces with a disjointness -/

/-- Mag 1′ – Mag 4′ of 156-8 p. 30, with Mag 4 of p. 7, are a system of pieces with a
disjointness. (Mag 4′ of p. 30 alone is weaker, as the chapter says:
`Alderliefste2612_02941.vee_not_isMagasin`.) -/
theorem isMagasin'_and_mag4_iff {d : M → M → Prop} :
    IsMagasin' le int d ∧ Mag4 le d ↔ IsPieces le int ∧ IsDisj le int d := by
  constructor
  · rintro ⟨h, h4⟩
    refine ⟨⟨h.le_refl, h.le_trans, h.le_antisymm, h.intLe_refl, h.intLe_trans, h.intLe_antisymm,
      h.mag2'a, fun X Y Z h1 h2 => ?_⟩, ⟨h.dis_symm, h.dis_irrefl, h.mag3', h4⟩⟩
    obtain ⟨W, hW, hW'⟩ := h.mag2'b Y Z X h2 h1
    exact ⟨W, hW', hW⟩
  · rintro ⟨h, hd⟩
    refine ⟨⟨h.le_refl, h.le_trans, h.le_antisymm, h.int_refl, h.int_trans, h.int_antisymm,
      hd.symm, hd.d1, h.p1, fun X Y X' h1 h2 => ?_, hd.d2,
      fun X Y hXY hne => hd.d3 Y X Y hXY (h.le_refl Y) hne⟩, hd.d3⟩
    obtain ⟨W, hW, hW'⟩ := h.p2 X' X Y h2 h1
    exact ⟨W, hW', hW⟩

/-- A system of pieces with a disjointness is a magasin (Mag 1 – Mag 4), `≪` being `(*)`. -/
theorem IsPieces.isMagasin (h : IsPieces le int) {d : M → M → Prop} (hd : IsDisj le int d) :
    IsMagasin le (RefOf le int) d :=
  let h' := isMagasin'_and_mag4_iff.2 ⟨h, hd⟩
  isMagasin_of_isMagasin' h'.1 h'.2

/-- **A magasin (Mag 1 – Mag 4 of 156-8 p. 7) is the same thing as a system of pieces with a
disjointness**, `≪̊` being derived from `≪` and `≪` recovered by `(*)`. -/
theorem isMagasin_iff {ref d : M → M → Prop} :
    IsMagasin le ref d ↔ IsPieces le (IntLe le ref) ∧ IsDisj le (IntLe le ref) d ∧
      ∀ X Y, ref X Y ↔ RefOf le (IntLe le ref) X Y := by
  constructor
  · intro h
    have h' := isMagasin'_and_mag4_iff.1 ⟨isMagasin'_of_isMagasin h, h.mag4⟩
    refine ⟨h'.1, h'.2, fun X Y => ⟨fun hXY => ?_, fun ⟨Z, h1, h2⟩ => ?_⟩⟩
    · obtain ⟨Z, h1, h2⟩ := Folder156_8.exists_intLe h hXY
      exact ⟨Z, h2, h1⟩
    · exact h.ref_trans _ _ _ h1.1 (h.le_ref _ _ h2)
  · rintro ⟨h, hd, hr⟩
    have e : RefOf le (IntLe le ref) = ref := funext₂ fun X Y => propext (hr X Y).symm
    have h' := h.isMagasin hd
    rwa [e] at h'

/-! ### The second and third drafts: an atelier is, on its multistrates, a system of pieces with
a compatibility -/

/-- The first order of a system of pieces, as an instance to be used locally. -/
@[reducible]
def IsPieces.order (h : IsPieces le int) : PartialOrder M where
  le := le
  le_refl := h.le_refl
  le_trans := h.le_trans
  le_antisymm := h.le_antisymm

/-- A system of pieces with a compatibility satisfies MΛ 0 – MΛ 5 of 156-7 p. 42 with `Λ = 𝓜`,
and `≪` is an order. -/
theorem IsPieces.mLambdaOrd (h : IsPieces le int) {c : M → M → Prop} (hc : IsCompat le int c) :
    @MLambdaOrd M h.order (RefOf le int) c Set.univ := by
  let := h.order
  have hint : ∀ {X Y : M}, IntLlD (RefOf le int) X Y ↔ int X Y := h.intLe_refOf
  exact {
    mΛ0 := fun X Y hXY => ⟨X, h.int_refl X, hXY⟩
    mΛ1 := by
      rintro Y X X' Z ⟨X₁, hYX₁, hX₁⟩ hX' - ⟨Y', hZY', hY'⟩ ⟨X₃, hZX₃, hX₃⟩
      refine ⟨⟨Y', hY', ?_, Y', hZY', h.le_refl Y'⟩,
        fun hYX => ⟨Y', hY', ?_, Y', hZY', h.le_refl Y'⟩⟩
      · obtain ⟨X₂, hY'X₂, hX₂⟩ := h.p2 Y' Y X₁ hY' hYX₁
        have he := h.p1 Z X X₂ X₃ (h.int_trans _ _ _ hZY' hY'X₂) (h.le_trans _ _ _ hX₂ hX₁) hZX₃
          (h.le_trans _ _ _ hX₃ hX')
        exact ⟨X₃, he ▸ hY'X₂, hX₃⟩
      · have he := h.p1 Z X Y' X₃ hZY' (h.le_trans _ _ _ hY' hYX) hZX₃ (h.le_trans _ _ _ hX₃ hX')
        exact he ▸ hX₃
    mΛ2 := fun X => ⟨X, Set.mem_univ X, hint.2 (h.int_refl X)⟩
    mΛ3 := fun X Z _ ⟨X', h1, h2⟩ => ⟨X', h2, hint.2 h1⟩
    mΛ4 := ⟨hc.c1, hc.symm, fun X Y X' Y' h1 h2 h3 => hc.c2 X Y X' Y' h1 h2 h3⟩
    mΛ5 := by
      rintro X Y Z hXY - ⟨X₁, hZX₁, hX₁⟩ ⟨Y₁, hZY₁, hY₁⟩
      have he : X₁ = Y₁ := by
        by_contra hne
        exact hc.c3 Z X₁ Y₁ hZX₁ hZY₁ hne (hc.c2 X Y X₁ Y₁ hXY hX₁ hY₁)
      exact ⟨X₁, ⟨X₁, hZX₁, h.le_refl X₁⟩, hX₁, he ▸ hY₁⟩
    ll_trans := by
      rintro X Y Z ⟨Y', hXY', hY'Y⟩ ⟨Z', hYZ', hZ'Z⟩
      obtain ⟨W, hW, hWZ'⟩ := h.p2 Y' Y Z' hY'Y hYZ'
      exact ⟨W, h.int_trans _ _ _ hXY' hW, h.le_trans _ _ _ hWZ' hZ'Z⟩
    ll_antisymm := by
      have key : ∀ X Y, RefOf le int X Y → RefOf le int Y X → le X Y := by
        rintro X Y ⟨Y', hXY', hY'Y⟩ ⟨X', hYX', hX'X⟩
        obtain ⟨W, hW, hWX'⟩ := h.p2 Y' Y X' hY'Y hYX'
        have he : W = X := h.p1 X X W X (h.int_trans _ _ _ hXY' hW) (h.le_trans _ _ _ hWX' hX'X)
          (h.int_refl X) (h.le_refl X)
        have he' : Y' = X := h.int_antisymm _ _ (he ▸ hW) hXY'
        exact he' ▸ hY'Y
      exact fun X Y h1 h2 => h.le_antisymm _ _ (key X Y h1 h2) (key Y X h2 h1) }

/-- Conversely, data satisfying MΛ 0 – MΛ 5 with `Λ = 𝓜` and `≪` an order are a system of pieces
with a compatibility, and `≪` is `(*)`. -/
theorem isPieces_of_mLambdaOrd [PartialOrder M] {ll c : M → M → Prop}
    (H : MLambdaOrd M ll c Set.univ) :
    IsPieces (· ≤ ·) (IntLlD ll) ∧ IsCompat (· ≤ ·) (IntLlD ll) c ∧
      ∀ X Y, ll X Y ↔ RefOf (· ≤ ·) (IntLlD ll) X Y := by
  have key : ∀ X Y Z, IntLlD ll X Y → IntLlD ll X Z → c Y Z → Y = Z := fun X Y Z h1 h2 hc =>
    le_antisymm (H.le_of_intLlD_compat hc h1 h2.1)
      (H.le_of_intLlD_compat (H.mΛ4.2.1 _ _ hc) h2 h1.1)
  refine ⟨⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm,
    fun X => ⟨H.ll_refl X, fun X' h1 h2 => H.ll_antisymm _ _ (H.mΛ0 _ _ h1) h2⟩,
    fun _ _ _ => H.intLlD_trans, fun _ _ h1 h2 => H.ll_antisymm _ _ h1.1 h2.1,
    fun X Y Z Z' h1 h2 h3 h4 => key X Z Z' h1 h3 (H.compat_of_le_le h2 h4),
    fun X Y Z h1 h2 => ?_⟩, ⟨H.mΛ4.2.1, H.mΛ4.1, H.mΛ4.2.2,
    fun X Y Z h1 h2 hne hc => hne (key X Y Z h1 h2 hc)⟩, fun X Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨W, hW, hW'⟩ := H.exists_intLlD (H.ll_trans _ _ _ (H.mΛ0 _ _ h1) h2.1)
    exact ⟨W, hW', hW⟩
  · obtain ⟨W, hW, hW'⟩ := H.exists_intLlD h
    exact ⟨W, hW', hW⟩
  · rintro ⟨Z, h1, h2⟩
    exact H.ll_trans _ _ _ h1.1 (H.mΛ0 _ _ h2)

end Pieces

section Drafts

universe u

variable {𝔉 : Type u} [PartialOrder 𝔉]

/-- **The multistrates of an atelier** (At 0 – At 7 of 156-7; the same for At 1 – At 7 of 156-6,
`Folder156_Versions.toThird`) **are a system of pieces with a compatibility**, for `≤`, the
interior refinement `≪̊` and `≬`; and `≪` is `(*)`. -/
theorem pieces_of_atelier (A : Folder156_7.Atelier 𝔉) :
    IsPieces (M := Mult 𝔉) (· ≤ ·) (fun X Y => IntLl A.ll X.val Y.val) ∧
      IsCompat (M := Mult 𝔉) (· ≤ ·) (fun X Y => IntLl A.ll X.val Y.val)
        (fun X Y => Folder156_6.Atelier.Compat X.val Y.val) ∧
      ∀ X Y : Mult 𝔉, A.ll X.val Y.val ↔
        RefOf (· ≤ ·) (fun X Y : Mult 𝔉 => IntLl A.ll X.val Y.val) X Y := by
  have H := A.prop42_ord Set.univ fun X => ⟨X, Set.mem_univ X, A.ll_refl X.val,
    fun Y' _ h1 h2 => A.ll_antisymm _ _ (A.at0 _ _ h2) h1⟩
  have e : (IntLlD fun X Y : Mult 𝔉 => A.ll X.val Y.val) =
      fun X Y => IntLl A.ll X.val Y.val :=
    funext₂ fun X Y => propext (intLe_mult_iff A)
  have h := isPieces_of_mLambdaOrd H
  rwa [e] at h

/-- **Every system of pieces with a compatibility is that of the multistrates of an atelier**
(At 0 – At 7 of 156-7), by the construction of 156-7 p. 42 (`MLambdaOrd.atelier`). -/
theorem exists_atelier_of_pieces {M : Type u} {le int c : M → M → Prop} (h : IsPieces le int)
    (hc : IsCompat le int c) :
    ∃ (𝔄 : Type u) (_ : PartialOrder 𝔄) (A : Folder156_7.Atelier 𝔄) (e : M ≃ Mult 𝔄),
      ∀ X Y, (e X ≤ e Y ↔ le X Y) ∧ (A.ll (e X).val (e Y).val ↔ RefOf le int X Y) ∧
        (IntLl A.ll (e X).val (e Y).val ↔ int X Y) ∧
        (Folder156_6.Atelier.Compat (e X).val (e Y).val ↔ c X Y) := by
  let := h.order
  have H := h.mLambdaOrd hc
  refine ⟨MLambdaOrd.Fig M c, inferInstance, MLambdaOrd.atelier H,
    Equiv.ofBijective (fun X => ⟨MLambdaOrd.tilde H X, MLambdaOrd.isMult_tilde H X⟩)
      ⟨fun X Y hXY => ?_, fun F => ?_⟩, fun X Y => ⟨MLambdaOrd.tilde_le_tilde H,
        MLambdaOrd.figLl_tilde H, (MLambdaOrd.intLl_tilde H).trans h.intLe_refOf,
        MLambdaOrd.compat_tilde H⟩⟩
  · have he := congrArg Subtype.val hXY
    exact le_antisymm ((MLambdaOrd.tilde_le_tilde H).1 he.le)
      ((MLambdaOrd.tilde_le_tilde H).1 he.ge)
  · obtain ⟨X, hX⟩ := (MLambdaOrd.isMult_iff H).1 F.property
    exact ⟨X, Subtype.ext hX.symm⟩

/-- **The mirror of an atelier is a magasin** (`fv:mirror`, read on the drafts). For an atelier
of 156-6 (At 1 – At 7), its multistrates with `X ≤* Y ⟺ Y ≪̊ X`, `X ≪* Y ⟺ Y ≪ X` and
`X |∘|* Y` iff `X`, `Y` are not compatible satisfy Mag 1 – Mag 4 of 156-8. Neither divisibility
(At 8) nor At 10 is used, unlike in `Folder156_Versions.isMagasin_mult_second`, which keeps the
orders and takes another disjointness. -/
theorem isMagasin_mirror_atelier (A : Folder156_6.Atelier 𝔉) :
    IsMagasin (M := Mult 𝔉) (fun X Y => IntLl A.ll Y.val X.val) (fun X Y => A.ll Y.val X.val)
      (fun X Y => ¬ Folder156_6.Atelier.Compat X.val Y.val) := by
  obtain ⟨h, hc, hr⟩ := pieces_of_atelier (Folder156_Versions.toThird A)
  have h' := h.mirror.isMagasin (isCompat_iff_isDisj_mirror.1 hc)
  have e : RefOf (flip fun X Y : Mult 𝔉 => IntLl A.ll X.val Y.val) (flip (· ≤ ·)) =
      fun X Y : Mult 𝔉 => A.ll Y.val X.val :=
    funext₂ fun X Y => propext (refOf_mirror.trans (hr Y X).symm)
  rw [Folder156_Versions.toThird_ll, e] at h'
  exact h'

/-- **The mirror of a magasin is an atelier**: for a magasin (Mag 1 – Mag 4) there is an atelier
of 156-6 (At 1 – At 7) whose multistrates are the elements of the magasin, with `X ≤ Y` iff
`Y ≪̊ X`, `X ≪ Y` iff `Y ≪ X`, `X ≪̊ Y` iff `Y ≤ X`, and `X ≬ Y` iff not `X |∘| Y`. It is not the
atelier of figures of 156-8 pp. 17–20, which keeps the orders. -/
theorem exists_atelier_mirror_magasin {M : Type u} {le ref dis : M → M → Prop}
    (h : IsMagasin le ref dis) :
    ∃ (𝔄 : Type u) (_ : PartialOrder 𝔄) (A : Folder156_6.Atelier 𝔄) (e : M ≃ Mult 𝔄),
      ∀ X Y, (e X ≤ e Y ↔ IntLe le ref Y X) ∧ (A.ll (e X).val (e Y).val ↔ ref Y X) ∧
        (IntLl A.ll (e X).val (e Y).val ↔ le Y X) ∧
        (Folder156_6.Atelier.Compat (e X).val (e Y).val ↔ ¬ dis X Y) := by
  obtain ⟨hp, hd, hr⟩ := isMagasin_iff.1 h
  obtain ⟨𝔄, _, A, e, he⟩ :=
    exists_atelier_of_pieces hp.mirror (isDisj_iff_isCompat_mirror.1 hd)
  refine ⟨𝔄, _, Folder156_Versions.toSecond A, e, fun X Y => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := he X Y
  exact ⟨h1, h2.trans (refOf_mirror.trans (hr Y X).symm), h3, h4⟩

end Drafts

/-! ## 2. Which ateliers come from a magasin -/

section Criterion

variable {M : Type*} {le int : M → M → Prop}

/-- The relation `δ₀` of Theorem `fv:smallest`: `X` and `Y` are interior to two *different*
compatible pieces. -/
def dis₀ (int c : M → M → Prop) (X Y : M) : Prop := ∃ U V, U ≠ V ∧ c U V ∧ int X U ∧ int Y V

/-- The compatibility `∥_δ` given by a disjointness, in the chapter's form: any two different
faces of `X` and of `Y` are disjoint. -/
def compatOf (le d : M → M → Prop) (X Y : M) : Prop :=
  ∀ X' Y', le X' X → le Y' Y → X' ≠ Y' → d X' Y'

/-- Under (D3) (Mag 4), the chapter's form is the compatibility `X ≶ Y` of 156-8 p. 7, which asks
the same only of the faces of `X` not under `Y` and of the faces of `Y` not under `X`. -/
theorem compat_iff_compatOf {d : M → M → Prop} (hd : IsDisj le int d) {X Y : M} :
    Folder156_8.Compat le d X Y ↔ compatOf le d X Y := by
  constructor
  · intro h X' Y' h1 h2 hne
    by_cases h3 : le X' Y
    · exact hd.d3 Y X' Y' h3 h2 hne
    by_cases h4 : le Y' X
    · exact hd.d3 X X' Y' h1 h4 hne
    exact h X' Y' h1 h3 h2 h4
  · intro h X' Y' h1 h2 h3 _
    exact h X' Y' h1 h3 fun he => h2 (he ▸ h3)

/-- A disjointness gives a compatibility (the paragraph after Definition `fv:relations`). -/
theorem isCompat_compatOf (h : IsPieces le int) {d : M → M → Prop} (hd : IsDisj le int d) :
    IsCompat le int (compatOf le d) where
  symm _ _ hc X' Y' h1 h2 hne := hd.symm _ _ (hc Y' X' h2 h1 hne.symm)
  c1 X X' Y' h1 h2 hne := hd.d3 X X' Y' h1 h2 hne
  c2 _ _ _ _ hc h1 h2 X'' Y'' h3 h4 hne :=
    hc X'' Y'' (h.le_trans _ _ _ h3 h1) (h.le_trans _ _ _ h4 h2) hne
  c3 X Y Z h1 h2 hne hc :=
    hd.d1 X (hd.d2 Y Z X X (hc Y Z (h.le_refl Y) (h.le_refl Z) hne) h1 h2)

variable {c : M → M → Prop}

/-- **`fv:smallest` (a)**: `δ₀` is a disjointness. -/
theorem isDisj_dis₀ (h : IsPieces le int) (hc : IsCompat le int c) :
    IsDisj le int (dis₀ int c) where
  symm _ _ := fun ⟨U, V, hne, hUV, hU, hV⟩ => ⟨V, U, hne.symm, hc.symm _ _ hUV, hV, hU⟩
  d1 X := fun ⟨U, V, hne, hUV, hU, hV⟩ => hc.c3 X U V hU hV hne hUV
  d2 _ _ _ _ := fun ⟨U, V, hne, hUV, hU, hV⟩ h1 h2 =>
    ⟨U, V, hne, hUV, h.int_trans _ _ _ h1 hU, h.int_trans _ _ _ h2 hV⟩
  d3 X Y Z h1 h2 hne :=
    ⟨Y, Z, hne, hc.c2 X X Y Z (hc.c1 X) h1 h2, h.int_refl Y, h.int_refl Z⟩

/-- **`fv:smallest` (b)**: a disjointness contains `δ₀` iff pieces compatible for `c` are
compatible for it. -/
theorem dis₀_le_iff (h : IsPieces le int) (hc : IsCompat le int c) {d : M → M → Prop}
    (hd : IsDisj le int d) :
    (∀ X Y, dis₀ int c X Y → d X Y) ↔ ∀ X Y, c X Y → compatOf le d X Y := by
  constructor
  · intro h0 X Y hXY X' Y' h1 h2 hne
    exact h0 X' Y' ⟨X', Y', hne, hc.c2 X Y X' Y' hXY h1 h2, h.int_refl X', h.int_refl Y'⟩
  · rintro h0 X Y ⟨U, V, hne, hUV, hU, hV⟩
    exact hd.d2 U V X Y (h0 U V hUV U V (h.le_refl U) (h.le_refl V) hne) hU hV

/-- The condition of `fv:smallest` (c): `X`, `Y` are compatible whenever any two different faces
`X' ≤ X`, `Y' ≤ Y` are interior to two different compatible pieces. -/
def Criterion (le int c : M → M → Prop) : Prop :=
  ∀ X Y, (∀ X' Y', le X' X → le Y' Y → X' ≠ Y' → dis₀ int c X' Y') → c X Y

/-- Under the criterion the compatibility is that of `δ₀`; the converse is immediate. -/
theorem criterion_iff_dis₀ (h : IsPieces le int) (hc : IsCompat le int c) :
    Criterion le int c ↔ ∀ X Y, c X Y ↔ compatOf le (dis₀ int c) X Y :=
  ⟨fun hK X Y => ⟨(dis₀_le_iff h hc (isDisj_dis₀ h hc)).1 (fun _ _ h => h) X Y, hK X Y⟩,
    fun hK X Y => (hK X Y).2⟩

/-- **`fv:smallest` (c), first half**: a compatibility comes from a disjointness iff it satisfies
the criterion. -/
theorem exists_isDisj_iff (h : IsPieces le int) (hc : IsCompat le int c) :
    (∃ d, IsDisj le int d ∧ ∀ X Y, c X Y ↔ compatOf le d X Y) ↔ Criterion le int c := by
  constructor
  · rintro ⟨d, hd, hcd⟩ X Y h0
    have hle := (dis₀_le_iff h hc hd).2 fun X Y => (hcd X Y).1
    exact (hcd X Y).2 fun X' Y' h1 h2 hne => hle X' Y' (h0 X' Y' h1 h2 hne)
  · intro hK
    exact ⟨dis₀ int c, isDisj_dis₀ h hc, (criterion_iff_dis₀ h hc).1 hK⟩

/-- **`fv:smallest` (c), second half**: `δ₀` is contained in every disjointness that gives `c`
(and gives `c` itself under the criterion, `criterion_iff_dis₀`). -/
theorem dis₀_le_of_compatOf (h : IsPieces le int) (hc : IsCompat le int c) {d : M → M → Prop}
    (hd : IsDisj le int d) (hcd : ∀ X Y, c X Y ↔ compatOf le d X Y) {X Y : M}
    (h0 : dis₀ int c X Y) : d X Y :=
  (dis₀_le_iff h hc hd).2 (fun X Y => (hcd X Y).1) X Y h0

end Criterion

section CriterionAtelier

universe u

variable {𝔉 : Type u} [PartialOrder 𝔉]

open Folder156_6.Atelier (Compat mem_depl compat_of_le)

/-- The criterion of `fv:smallest` (c) for the multistrates of an atelier of 156-7. -/
def MagCriterion (A : Folder156_7.Atelier 𝔉) : Prop :=
  Criterion (M := Mult 𝔉) (· ≤ ·) (fun X Y => IntLl A.ll X.val Y.val)
    fun X Y => Compat X.val Y.val

/-- **The multistrates of an atelier come from a magasin iff the criterion holds**: there is an
interior disjointness `|∘|` on them making `(𝓜, ≤, ≪, |∘|)` a magasin (Mag 1 – Mag 4 of 156-8
p. 7) whose compatibility `≶` is that of the atelier. -/
theorem exists_isMagasin_iff (A : Folder156_7.Atelier 𝔉) :
    (∃ d, IsMagasin (M := Mult 𝔉) (· ≤ ·) (fun X Y => A.ll X.val Y.val) d ∧
      ∀ X Y : Mult 𝔉, Compat X.val Y.val ↔ Folder156_8.Compat (· ≤ ·) d X Y) ↔
      MagCriterion A := by
  obtain ⟨h, hc, hr⟩ := pieces_of_atelier A
  have e : (IntLe (· ≤ ·) fun X Y : Mult 𝔉 => A.ll X.val Y.val) =
      fun X Y => IntLl A.ll X.val Y.val :=
    funext₂ fun X Y => propext (intLe_mult_iff A)
  have hmag : ∀ d, IsMagasin (M := Mult 𝔉) (· ≤ ·) (fun X Y => A.ll X.val Y.val) d ↔
      IsDisj (M := Mult 𝔉) (· ≤ ·) (fun X Y => IntLl A.ll X.val Y.val) d := by
    intro d
    rw [isMagasin_iff, e]
    exact ⟨fun h' => h'.2.1, fun h' => ⟨h, h', hr⟩⟩
  rw [MagCriterion, ← exists_isDisj_iff h hc]
  constructor
  · rintro ⟨d, hd, hcd⟩
    have hd' := (hmag d).1 hd
    exact ⟨d, hd', fun X Y => (hcd X Y).trans (compat_iff_compatOf hd')⟩
  · rintro ⟨d, hd, hcd⟩
    exact ⟨d, (hmag d).2 hd, fun X Y => (hcd X Y).trans (compat_iff_compatOf hd).symm⟩

/-- An order isomorphism matching the refinements matches the interior refinements. -/
theorem intLl_map {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α ≃o β)
    {ll : α → α → Prop} {ll' : β → β → Prop} (he : ∀ F G, ll F G ↔ ll' (e F) (e G)) {F G : α}
    (h : IntLl ll F G) : IntLl ll' (e F) (e G) := by
  refine ⟨(he _ _).1 h.1, fun W hW hFW hWG => ?_⟩
  rw [← e.apply_symm_apply W] at hFW ⊢
  rw [h.2 (e.symm W) (isMult_map e.symm hW) ((he _ _).2 hFW) (e.symm_apply_le.2 hWG)]

/-- Compatible elements of a magasin have compatible elementary figures. -/
theorem compat_tildeF_of_compat {M : Type*} {le ref dis : M → M → Prop}
    (h : IsMagasin le ref dis) {a b : M} (hab : Folder156_8.Compat le dis a b) :
    Compat (tildeF h a) (tildeF h b) := by
  have hfig : Folder156_8.IsFigure le dis ((tildeF h a).val ∪ (tildeF h b).val) := by
    refine ⟨?_, ?_⟩
    · rintro Z (hZ | hZ) W hW
      · exact Or.inl (h.le_trans _ _ _ hW hZ)
      · exact Or.inr (h.le_trans _ _ _ hW hZ)
    · rintro Z (hZ | hZ) W (hW | hW)
      · exact Folder156_8.compat_mono h hZ hW (Folder156_8.compat_refl a)
      · exact Folder156_8.compat_mono h hZ hW hab
      · exact Folder156_8.compat_mono h hZ hW (Folder156_8.compat_symm h hab)
      · exact Folder156_8.compat_mono h hZ hW (Folder156_8.compat_refl b)
  exact compat_of_le (H := (⟨_, hfig⟩ : Fig le dis)) Set.subset_union_left Set.subset_union_right

/-- **The atelier of figures of a magasin satisfies the criterion** (156-8 pp. 17–18), and so
does every atelier isomorphic to it. This contains the necessary condition
`GrothendieckMontpellierArchive2612Issue1.compat_of_intLl_figAtelier`. -/
theorem magCriterion_of_figAtelier (A : Folder156_7.Atelier 𝔉) {M : Type*}
    {le ref dis : M → M → Prop} (h : IsMagasin le ref dis) (e : 𝔉 ≃o Fig le dis)
    (he : ∀ F G, A.ll F G ↔ (figAtelier h).ll (e F) (e G)) : MagCriterion A := by
  intro X Y h0
  have ht : ∀ Z : Mult 𝔉, ∃ a, e Z.val = tildeF h a := fun Z =>
    let ⟨a, _, ha⟩ := (isMult_iff_tildeF h).1 (isMult_map e Z.property)
    ⟨a, ha⟩
  obtain ⟨a, ha⟩ := ht X
  obtain ⟨b, hb⟩ := ht Y
  have hd := (isMagasin_iff.1 h).2.1
  have hab : Folder156_8.Compat le dis a b := by
    refine (compat_iff_compatOf hd).2 fun a' b' h1 h2 hne => ?_
    let X' : Mult 𝔉 := ⟨e.symm (tildeF h a'), isMult_map e.symm (isMult_tildeF h a')⟩
    let Y' : Mult 𝔉 := ⟨e.symm (tildeF h b'), isMult_map e.symm (isMult_tildeF h b')⟩
    have hX' : e X'.val = tildeF h a' := e.apply_symm_apply _
    have hY' : e Y'.val = tildeF h b' := e.apply_symm_apply _
    obtain ⟨U, V, hUV, hc, hU, hV⟩ := h0 X' Y'
      (e.symm_apply_le.2 (ha ▸ (tildeF_le_tildeF h).2 h1))
      (e.symm_apply_le.2 (hb ▸ (tildeF_le_tildeF h).2 h2)) fun heq => hne
        (tildeF_injective h (by rw [← hX', ← hY', heq]))
    obtain ⟨u, hu⟩ := ht U
    obtain ⟨v, hv⟩ := ht V
    have hU' := intLl_map e he hU
    have hV' := intLl_map e he hV
    have hc' := compat_map e hc
    rw [hX', hu] at hU'
    rw [hY', hv] at hV'
    rw [hu, hv] at hc'
    have huv : u ≠ v := fun heq => hUV (Subtype.ext (e.injective (by rw [hu, hv, heq])))
    exact h.mag3 u v a' b' (Folder156_8.dis_of_compat h huv (compat_of_compat_tildeF h hc'))
      ((intLl_tildeF h).1 hU') ((intLl_tildeF h).1 hV')
  have hf := compat_map e.symm (compat_tildeF_of_compat h hab)
  rwa [← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply] at hf

/-- **Which ateliers are ateliers of figures of a magasin** (the question left by 156-8
pp. 17–20). An atelier of 156-7 is isomorphic, by an order isomorphism matching `≪`, to the
atelier of figures of a magasin (`Folder156_Versions.figAtelier`) iff its multistrates satisfy
the criterion of `fv:smallest` (c) and every set of pairwise compatible multistrates is bounded
above. The second condition is ours: the chapter compares pieces only, and « every set of pieces
of one figure » there is bounded by definition. It says that `𝔉` contains all the figures
`𝔉_𝓜`. -/
theorem iso_figAtelier_iff (A : Folder156_7.Atelier 𝔉) :
    (∃ (M : Type u) (le ref dis : M → M → Prop) (h : IsMagasin le ref dis)
      (e : 𝔉 ≃o Fig le dis), ∀ F G, A.ll F G ↔ (figAtelier h).ll (e F) (e G)) ↔
      MagCriterion A ∧ ∀ S : Set 𝔉, (∀ X ∈ S, IsMult X) → (∀ X ∈ S, ∀ Y ∈ S, Compat X Y) →
        BddAbove S := by
  constructor
  · rintro ⟨M, le, ref, dis, h, e, he⟩
    refine ⟨magCriterion_of_figAtelier A h e he, fun S _ hS => ?_⟩
    have hfig : Folder156_8.IsFigure le dis (⋃ F ∈ S, (e F).val) := by
      refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_⟩
      · simp only [Set.mem_iUnion, exists_prop] at ha ⊢
        obtain ⟨F, hF, haF⟩ := ha
        exact ⟨F, hF, (e F).property.1 a haF b hb⟩
      · simp only [Set.mem_iUnion, exists_prop] at ha hb
        obtain ⟨F, hF, haF⟩ := ha
        obtain ⟨G, hG, hbG⟩ := hb
        obtain ⟨K, hFK, hGK⟩ := Folder156_6.Atelier.le_of_compat (compat_map e (hS F hF G hG))
        exact K.property.2 a (hFK haF) b (hGK hbG)
    exact ⟨e.symm ⟨_, hfig⟩, fun F hF => e.le_symm_apply.2
      (Set.subset_biUnion_of_mem (u := fun F => (e F).val) hF)⟩
  · rintro ⟨hK, hB⟩
    obtain ⟨d, h, hcd⟩ := (exists_isMagasin_iff A).2 hK
    let f : 𝔉 → Fig (M := Mult 𝔉) (· ≤ ·) d := fun F => ⟨{X | X.val ≤ F},
      fun X hX Y hY => le_trans (show Y.val ≤ X.val from hY) hX,
      fun X hX Y hY => (hcd X Y).1 (compat_of_le hX hY)⟩
    have hf : ∀ F G, f F ≤ f G ↔ F ≤ G := fun F G =>
      ⟨fun hFG => (A.at2 F).2 fun X hX =>
        hFG (show (⟨X, (mem_depl.1 hX).1⟩ : Mult 𝔉).val ≤ F from (mem_depl.1 hX).2),
        fun hFG X hX => le_trans (show X.val ≤ F from hX) hFG⟩
    have hsurj : Function.Surjective f := by
      intro Φ
      obtain ⟨s, hs⟩ := A.at1.2 (Subtype.val '' Φ.val) (hB _
        (by rintro _ ⟨X, -, rfl⟩; exact X.property)
        (by rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩; exact (hcd X Y).2 (Φ.property.2 X hX Y hY)))
      refine ⟨s, Subtype.ext (Set.Subset.antisymm (fun X hX => ?_) fun X hX => ?_)⟩
      · obtain ⟨_, ⟨Y, hY, rfl⟩, hXY⟩ := X.property _ s hs hX
        exact Φ.property.1 Y hY X hXY
      · exact hs.1 ⟨X, hX, rfl⟩
    refine ⟨Mult 𝔉, _, _, d, h, RelIso.ofSurjective (OrderEmbedding.ofMapLEIff f hf) hsurj,
      fun F G => (A.at4 F G).trans ⟨fun h4 X hX => ?_, fun h4 X hX => ?_⟩⟩
    · obtain ⟨Y, hY, hXY⟩ := h4 X.val (mem_depl.2 ⟨X.property, hX⟩)
      exact ⟨⟨Y, (mem_depl.1 hY).1⟩, (mem_depl.1 hY).2, hXY⟩
    · obtain ⟨Y, hY, hXY⟩ := h4 ⟨X, (mem_depl.1 hX).1⟩ (mem_depl.1 hX).2
      exact ⟨Y.val, mem_depl.2 ⟨Y.property, hY⟩, hXY⟩

end CriterionAtelier

/-! ### The example `fv:three-pieces` is `threeStrata` -/

section ThreePieces

open Folder156_7.MLambdaOrd (tilde isMult_tilde compat_tilde intLl_tilde tilde_le_tilde
  figLl_tilde)
open Folder156_6.Atelier (Compat)

/-- **The example `fv:three-pieces` fails the criterion.** Its pieces `a, b, b'` are the `b, a, c`
of `threeStrata` (our `a` is its `b`): no proper face, `c ≪̊ a`, and `a ≬ b` the only compatible
pair. The faces `b`, `c` of `b`, `c` are interior to the different compatible `b`, `a`, and `b`,
`c` are not compatible. -/
theorem threeStrata_not_magCriterion : ¬ MagCriterion threeStrata := by
  intro hK
  let T : Tri → Mult (MLambdaOrd.Fig Tri Tri.compat) := fun p =>
    ⟨tilde hTri p, isMult_tilde hTri p⟩
  have hface : ∀ (p : Tri) (X : Mult (MLambdaOrd.Fig Tri Tri.compat)), X ≤ T p → X = T p := by
    intro p X hX
    obtain ⟨q, hq⟩ := (MLambdaOrd.isMult_iff hTri).1 X.property
    have hX' : X.val ≤ tilde hTri p := hX
    rw [hq] at hX'
    have hqp : q = p := (tilde_le_tilde hTri).1 hX'
    exact Subtype.ext (hq.trans (hqp ▸ rfl))
  have hc := hK (T .b) (T .c) fun X' Y' h1 h2 _ => by
    rw [hface _ _ h1, hface _ _ h2]
    refine ⟨T .b, T .a, fun he => ?_, (compat_tilde hTri).2 (by decide),
      (intLl_tilde hTri).2 (by decide), (intLl_tilde hTri).2 (by decide)⟩
    exact absurd ((tilde_le_tilde hTri).1 (congrArg Subtype.val he).le) (by decide)
  exact absurd ((compat_tilde hTri).1 hc) (by decide)

/-- `threeStrata_not_figAtelier` of the 22 December file, from the criterion. -/
theorem threeStrata_no_iso {M : Type*} {le ref dis : M → M → Prop} (h : IsMagasin le ref dis)
    (e : MLambdaOrd.Fig Tri Tri.compat ≃o Fig le dis) :
    ¬ ∀ F G, threeStrata.ll F G ↔ (figAtelier h).ll (e F) (e G) :=
  fun he => threeStrata_not_magCriterion (magCriterion_of_figAtelier threeStrata h e he)

open Folder156_4.Depart5 (C6a C7₀ Raff) in
/-- **`threeStrata` comes from no structure of the first draft** (`fv:three-pieces`, last part):
no relation `≼` on its figures, reflexive and with C 6 (a) and C 7₀ of 156-4, has (1.29) equal to
its `≪`. As in the chapter: `{c}` would subdivide `{a}`, hence extend to a subdivision of
`{a, b}`, which can only be `{c}`; it would induce the empty figure on `{b}`, against the
uniqueness in C 6 (a). -/
theorem threeStrata_no_first : ¬ ∃ sd, (∀ F, sd F F) ∧ C6a sd ∧ C7₀ sd ∧
    ∀ F G, threeStrata.ll F G ↔ Raff sd F G := by
  rintro ⟨sd, hrefl, h6, h7, hll⟩
  have hcomp : ∀ q : Tri, Tri.compat .c q → q = .c := by decide
  have honly : ∀ H : MLambdaOrd.Fig Tri Tri.compat, Tri.c ∈ H.val → H = tilde hTri .c := by
    intro H hH
    refine le_antisymm (fun q hq => ?_) ((MLambdaOrd.tilde_le_iff hTri).2 hH)
    exact Set.mem_Iic.2 (hcomp q (H.property.2 _ hH q hq)).le
  -- `{c}` subdivides `{a}`
  obtain ⟨H, hcH, hHa⟩ := (hll (tilde hTri .c) (tilde hTri .a)).1
    ((figLl_tilde hTri).2 (by decide))
  rw [honly H ((MLambdaOrd.tilde_le_iff hTri).1 hcH)] at hHa
  -- it extends to `{a, b}`, and the subdivision is `{c}`
  obtain ⟨U, haU, hbU⟩ := Folder156_6.Atelier.le_of_compat
    ((compat_tilde hTri (X := .a) (Y := .b)).2 (by decide))
  obtain ⟨F', hF'U, hcF'⟩ := h7 U _ _ haU hHa
  rw [honly F' ((MLambdaOrd.tilde_le_iff hTri).1 hcF')] at hF'U
  -- the induced subdivision of `{b}` is empty
  obtain ⟨G', ⟨hG'b, hG'c⟩, -⟩ := h6 _ U _ hF'U hbU
  have hemp : ∀ q, q ∉ G'.val := by
    intro q hq
    have hqc : q = .c := Set.mem_Iic.1 (hG'c hq)
    rw [hqc] at hq
    rw [honly G' hq] at hG'b
    have := (figLl_tilde hTri).1 ((hll _ _).2 ⟨_, le_rfl, hG'b⟩)
    exact absurd this (by decide)
  obtain ⟨K, -, hu⟩ := h6 _ _ _ (hrefl (tilde hTri .b)) le_rfl
  have he := (hu G' ⟨hG'b, fun q hq => (hemp q hq).elim⟩).trans
    (hu (tilde hTri .b) ⟨hrefl _, le_rfl⟩).symm
  exact hemp .b (he ▸ Set.mem_Iic.2 le_rfl)

end ThreePieces

/-! ## 3. The axiom missing in the first draft -/

section Missing

open Folder156_4.Depart5

variable {𝔉 : Type*} [PartialOrder 𝔉] (sd : 𝔉 → 𝔉 → Prop)

/-- (i) of `fv:missing-axiom`: a multistrate that refines every member of a non-empty family `S`
of sub-figures of one figure `F` refines their infimum. -/
def RaffInf : Prop :=
  ∀ (X F : 𝔉) (S : Set 𝔉) (D : 𝔉), Irred X → S.Nonempty → (∀ G ∈ S, G ≤ F) → IsGLB S D →
    (∀ G ∈ S, Raff sd X G) → Raff sd X D

/-- (ii) of `fv:missing-axiom`: for `P ≼ F` and a non-empty family `S` of sub-figures of `F`, the
subdivision induced on `⋀ S` is the infimum of the induced subdivisions. For two sub-figures it
is `Depart5.InfComm`, our reading of the NB in the margin of 156-4 p. 78. -/
def InfCommFam : Prop :=
  ∀ (P F : 𝔉) (S : Set 𝔉) (D D' : 𝔉), sd P F → S.Nonempty → (∀ G ∈ S, G ≤ F) → IsGLB S D →
    sd D' D → D' ≤ P → IsGLB {G' | ∃ G ∈ S, sd G' G ∧ G' ≤ P} D'

/-- (i) for two sub-figures. -/
def RaffInf₂ : Prop :=
  ∀ X F A B D : 𝔉, Irred X → A ≤ F → B ≤ F → IsGLB {A, B} D → Raff sd X A → Raff sd X B →
    Raff sd X D

variable {sd}

/-- `X ≪ Y ≤ D` gives `X ≪ D`, from C 7₀ alone. -/
theorem raff_of_raff_of_le (h7 : C7₀ sd) {X Y D : 𝔉} (h : Raff sd X Y) (hYD : Y ≤ D) :
    Raff sd X D := by
  obtain ⟨Y', hXY', hY'⟩ := h
  obtain ⟨D', hD', hY'D'⟩ := h7 D Y Y' hYD hY'
  exact ⟨D', hXY'.trans hY'D', hD'⟩

theorem raffInf₂_of_raffInf (h : RaffInf sd) : RaffInf₂ sd := by
  intro X F A B D hX hA hB hD hXA hXB
  refine h X F {A, B} D hX ⟨A, Set.mem_insert _ _⟩ ?_ hD ?_
  · rintro _ (rfl | rfl)
    exacts [hA, hB]
  · rintro _ (rfl | rfl)
    exacts [hXA, hXB]

/-- The step (i) ⇒ (ii) for one family `S`. -/
theorem isGLB_induced (h2 : C2 𝔉) (h6 : C6a sd) (h6b : C6b sd) (h7 : C7₀ sd) {P F D D' : 𝔉}
    {S : Set 𝔉} (hPF : sd P F) (hne : S.Nonempty) (hS : ∀ G ∈ S, G ≤ F) (hD : IsGLB S D)
    (hD' : sd D' D) (hD'P : D' ≤ P)
    (hR : ∀ X, Irred X → (∀ G ∈ S, Raff sd X G) → Raff sd X D) :
    IsGLB {G' | ∃ G ∈ S, sd G' G ∧ G' ≤ P} D' := by
  obtain ⟨G₀, hG₀⟩ := hne
  have hDF : D ≤ F := (hD.1 hG₀).trans (hS G₀ hG₀)
  constructor
  · rintro G' ⟨G, hG, hG'G, hG'P⟩
    refine (h2 D').2 fun X hX => ?_
    have hX' := (h6b P F D D' hPF hDF hD' hD'P X).1 hX
    exact ((h6b P F G G' hPF (hS G hG) hG'G hG'P X).2
      ⟨hX'.1, raff_of_raff_of_le h7 hX'.2 (hD.1 hG)⟩).2
  · intro K hK
    refine (h2 K).2 fun X hX => ?_
    have key : ∀ G ∈ S, X ∈ strates P ∧ Raff sd X G := by
      intro G hG
      obtain ⟨G', ⟨hG'G, hG'P⟩, -⟩ := h6 P F G hPF (hS G hG)
      exact (h6b P F G G' hPF (hS G hG) hG'G hG'P X).1
        ⟨hX.1, hX.2.trans (hK ⟨G, hG, hG'G, hG'P⟩)⟩
    exact ((h6b P F D D' hPF hDF hD' hD'P X).2
      ⟨(key G₀ hG₀).1, hR X hX.1 fun G hG => (key G hG).2⟩).2

/-- (i) ⇒ (ii), from C 2, C 6 (a), C 6 (b), C 7₀. -/
theorem infCommFam_of_raffInf (h2 : C2 𝔉) (h6 : C6a sd) (h6b : C6b sd) (h7 : C7₀ sd)
    (h : RaffInf sd) : InfCommFam sd :=
  fun _ F _ _ _ hPF hne hS hD hD' hD'P => isGLB_induced h2 h6 h6b h7 hPF hne hS hD hD' hD'P
    fun X hX hXS => h X F _ _ hX hne hS hD hXS

/-- (ii) ⇒ (i), from C 6 (a), C 6 (b), C 7₀, by the chapter's argument: with `X ≤ G' ≼ G₁`,
C 7₀ extends `G'` to a subdivision `P` of `F`; `X` lies in every subdivision induced by `P`. -/
theorem raffInf_of_infCommFam (h6 : C6a sd) (h6b : C6b sd) (h7 : C7₀ sd) (h : InfCommFam sd) :
    RaffInf sd := by
  intro X F S D hX hne hS hD hXS
  obtain ⟨G₁, hG₁⟩ := hne
  obtain ⟨G₁', hXG₁', hG₁'⟩ := hXS G₁ hG₁
  obtain ⟨P, hPF, hG₁'P⟩ := h7 F G₁ G₁' (hS G₁ hG₁) hG₁'
  obtain ⟨D', ⟨hD'D, hD'P⟩, -⟩ := h6 P F D hPF ((hD.1 hG₁).trans (hS G₁ hG₁))
  refine ⟨D', (h P F S D D' hPF ⟨G₁, hG₁⟩ hS hD hD'D hD'P).2 ?_, hD'D⟩
  rintro G' ⟨G, hG, hG'G, hG'P⟩
  exact ((h6b P F G G' hPF (hS G hG) hG'G hG'P X).2
    ⟨⟨hX, hXG₁'.trans hG₁'P⟩, hXS G hG⟩).2

/-- (i) ⇒ (iii), from C 1, C 2, C 6 (c) and sup-prime multistrates: `X` refines the infimum of
the strata of `F` that it refines, hence a stratum of it (Proposition a) of 156-4 p. 78). -/
theorem propP78b_of_raffInf (h1 : C1 𝔉) (h2 : C2 𝔉) (h6c : C6c sd) (hp : SupPrime 𝔉)
    (h : RaffInf sd) : PropP78b sd := by
  intro X F hX hXF
  obtain ⟨Y₀, hY₀, hXY₀⟩ := prop_p78_a h2 h6c hp hX hXF
  have hne : {Y | Y ∈ strates F ∧ Raff sd X Y}.Nonempty := ⟨Y₀, hY₀, hXY₀⟩
  obtain ⟨D, hD, -⟩ := prop_p56_b h1 hne
  have hXD := h X F _ D hX hne (fun G hG => hG.1.2) hD fun G hG => hG.2
  obtain ⟨Z, hZ, hXZ⟩ := prop_p78_a h2 h6c hp hX hXD
  exact ⟨Z, ⟨hZ.1, hZ.2.trans ((hD.1 ⟨hY₀, hXY₀⟩).trans hY₀.2)⟩, hXZ,
    fun Y hY hXY => hZ.2.trans (hD.1 ⟨hY, hXY⟩)⟩

/-- (iii) ⇒ (i), from C 2, C 6 (c), C 7₀ and sup-prime multistrates. -/
theorem raffInf_of_propP78b (h2 : C2 𝔉) (h6c : C6c sd) (h7 : C7₀ sd) (hp : SupPrime 𝔉)
    (h : PropP78b sd) : RaffInf sd := by
  intro X F S D hX hne hS hD hXS
  obtain ⟨G₁, hG₁⟩ := hne
  obtain ⟨Y, -, hXY, hmin⟩ := h X F hX (raff_of_raff_of_le h7 (hXS G₁ hG₁) (hS G₁ hG₁))
  refine raff_of_raff_of_le h7 hXY (hD.2 fun G hG => ?_)
  obtain ⟨Z, hZ, hXZ⟩ := prop_p78_a h2 h6c hp hX (hXS G hG)
  exact (hmin Z ⟨hZ.1, hZ.2.trans (hS G hG)⟩ hXZ).trans hZ.2

/-- **The missing axiom of the first draft** (`fv:missing-axiom`), for non-empty families of
sub-figures of one figure: (i) a multistrate refining every member refines the infimum; (ii) the
induced subdivision commutes with infima; (iii) the Proposition b) of 156-4 pp. 78–79 (`PropP78b`,
At 5 of 156-6). Hypotheses: C 1, C 2, C 6 (a), (b), (c), C 7₀ and sup-prime multistrates. C 3,
C 4, C 5, C 8 and that `≼` is an order are not used; (i) ⟺ (ii) needs only C 2, C 6 (a), (b) and
C 7₀. -/
theorem missing_axiom_tfae (h1 : C1 𝔉) (h2 : C2 𝔉) (h6 : C6a sd) (h6b : C6b sd) (h6c : C6c sd)
    (h7 : C7₀ sd) (hp : SupPrime 𝔉) :
    [RaffInf sd, InfCommFam sd, PropP78b sd].TFAE := by
  tfae_have 1 → 2 := infCommFam_of_raffInf h2 h6 h6b h7
  tfae_have 2 → 1 := raffInf_of_infCommFam h6 h6b h7
  tfae_have 1 → 3 := propP78b_of_raffInf h1 h2 h6c hp
  tfae_have 3 → 1 := raffInf_of_propP78b h2 h6c h7 hp
  tfae_finish

/-- **Two sub-figures**: (i) for two, `InfComm` ((ii) for two) and Lemme 2 of 156-4 p. 78 are
equivalent under C 2, C 6 (a), (b) and C 7₀. `InfComm ⇒ Lemme 2` is
`Depart5.lemma2_p78_of_infComm`. -/
theorem two_parts_tfae (h2 : C2 𝔉) (h6 : C6a sd) (h6b : C6b sd) (h7 : C7₀ sd) :
    [RaffInf₂ sd, InfComm sd, Lemma2P78 sd].TFAE := by
  tfae_have 1 → 2 := by
    intro h P F A B D A' B' D' hPF hA hB hD hA' hA'P hB' hB'P hD' hD'P
    have hS : ∀ G ∈ ({A, B} : Set 𝔉), G ≤ F := by
      rintro _ (rfl | rfl)
      exacts [hA, hB]
    have hg := isGLB_induced h2 h6 h6b h7 hPF ⟨A, Set.mem_insert _ _⟩ hS hD hD' hD'P
      fun X hX hXS => h X F A B D hX hA hB hD (hXS A (Set.mem_insert _ _))
        (hXS B (Set.mem_insert_of_mem _ rfl))
    have e : {G' | ∃ G ∈ ({A, B} : Set 𝔉), sd G' G ∧ G' ≤ P} = {A', B'} := by
      ext G'
      constructor
      · rintro ⟨_, rfl | rfl, h3, h4⟩
        · exact Or.inl ((h6 P F _ hPF hA).unique ⟨h3, h4⟩ ⟨hA', hA'P⟩)
        · exact Or.inr ((h6 P F _ hPF hB).unique ⟨h3, h4⟩ ⟨hB', hB'P⟩)
      · rintro (rfl | rfl)
        · exact ⟨A, Set.mem_insert _ _, hA', hA'P⟩
        · exact ⟨B, Set.mem_insert_of_mem _ rfl, hB', hB'P⟩
    rwa [e] at hg
  tfae_have 2 → 3 := lemma2_p78_of_infComm h2 h6 h6b h7
  tfae_have 3 → 1 := fun h X F A B D _ hA hB hD => h F A B D hA hB hD X
  tfae_finish

/-- **Two sub-figures suffice when chains of faces are finite** (`fv:missing-axiom`, last
sentence): if no multistrate has an infinite descending chain of multistrates below it, (i) for
two sub-figures gives (iii), hence (i) and (ii) for all non-empty families
(`missing_axiom_tfae`). Hypotheses: C 1, C 2, C 6 (c) and sup-prime multistrates; the argument is
that of 156-4 p. 79. `Depart5.prop_p78_b_of_infComm` asks well-foundedness of all figures. -/
theorem propP78b_of_raffInf₂ [WellFoundedLT {X : 𝔉 // Irred X}] (h1 : C1 𝔉) (h2 : C2 𝔉)
    (h6c : C6c sd) (hp : SupPrime 𝔉) (h : RaffInf₂ sd) : PropP78b sd := by
  intro X F hX hXF
  obtain ⟨Y₀, hY₀, hXY₀⟩ := prop_p78_a h2 h6c hp hX hXF
  obtain ⟨Y, ⟨hYF, hXY⟩, hmin⟩ := wellFounded_lt.has_min
    {Y : {X : 𝔉 // Irred X} | Y.val ≤ F ∧ Raff sd X Y.val} ⟨⟨Y₀, hY₀.1⟩, hY₀.2, hXY₀⟩
  refine ⟨Y.val, ⟨Y.property, hYF⟩, hXY, fun Y' hY' hXY' => ?_⟩
  obtain ⟨D, hD, -⟩ := prop_p56_b h1 (S := {Y.val, Y'}) ⟨Y.val, Set.mem_insert _ _⟩
  obtain ⟨Z, hZ, hXZ⟩ := prop_p78_a h2 h6c hp hX (h X F _ _ D hX hYF hY'.2 hD hXY hXY')
  have hZY : Z ≤ Y.val := hZ.2.trans (hD.1 (Set.mem_insert _ _))
  have hZeq : Z = Y.val := by
    by_contra hne
    exact hmin ⟨Z, hZ.1⟩ ⟨hZY.trans hYF, hXZ⟩ (lt_of_le_of_ne (α := {X : 𝔉 // Irred X}) hZY
      fun he => hne (congrArg Subtype.val he))
  exact hZeq ▸ hZ.2.trans (hD.1 (Set.mem_insert_of_mem _ rfl))

/-- **At 7 for (1.29) under the axiom for two sub-figures** (`fv:missing-axiom`, transitivity of
« interior to »). Hypotheses: `≼` transitive, C 1, C 2, C 6 (a), (b), (c), C 7₀, sup-prime
multistrates; no finiteness. The proof is that of
`GrothendieckMontpellierArchive2612Issue1.at7_raff_of_lemma2`, which is stated for a whole
contrée; the chapter's own proof is a variant. -/
theorem at7_raff_of_raffInf₂ (hsd : ∀ F G H, sd F G → sd G H → sd F H) (h1 : C1 𝔉) (h2 : C2 𝔉)
    (h6 : C6a sd) (h6b : C6b sd) (h6c : C6c sd) (h7 : C7₀ sd) (hp : SupPrime 𝔉)
    (h : RaffInf₂ sd) {X Y Z : 𝔉} (hX : IsMult X) (hXY : IntLl (Raff sd) X Y)
    (hYZ : IntLl (Raff sd) Y Z) : IntLl (Raff sd) X Z := by
  have hXi := Folder156_Versions.irred_of_isMult hX
  refine ⟨raff_trans hsd h7 hXY.1 hYZ.1, fun Z' hZ' hXZ' hZ'Z => ?_⟩
  obtain ⟨Φ, hYΦ, hΦZ⟩ := hYZ.1
  obtain ⟨Φ', ⟨hΦ'Z', hΦ'Φ⟩, -⟩ := h6 Φ Z Z' hΦZ hZ'Z
  have hXΦ' : Raff sd X Φ' :=
    lemma1_p77 hsd h2 h6 h6b hΦZ hZ'Z hΦ'Z' hΦ'Φ (raff_of_raff_of_le h7 hXY.1 hYΦ) hXZ'
  obtain ⟨D, hD, -⟩ := prop_p56_b h1 (S := {Y, Φ'}) ⟨Y, Set.mem_insert _ _⟩
  obtain ⟨W, hW, hXW⟩ := prop_p78_a h2 h6c hp hXi (h X Φ Y Φ' D hXi hYΦ hΦ'Φ hD hXY.1 hXΦ')
  have hWY : W = Y := hXY.2 W (Folder156_Versions.isMult_of_irred hp hW.1) hXW
    (hW.2.trans (hD.1 (Set.mem_insert _ _)))
  have hYΦ' : Y ≤ Φ' := hWY ▸ hW.2.trans (hD.1 (Set.mem_insert_of_mem _ rfl))
  exact hYZ.2 Z' hZ' ⟨Φ', hYΦ', hΦ'Z'⟩ hZ'Z

/-- **With the missing axiom, the first draft gives the second** (`fv:missing-axiom`, « the
pieces with `≪` form a prime atelier »): the multistrates, with `≤`, the interior refinement of
(1.29) and `≬` (bounded pairs) are a system of pieces with a compatibility, and (1.29) is `(*)`
on them. By `exists_atelier_of_pieces` they are then the multistrates of an atelier. Of C 1 – C 8,
the axioms C 3, C 4, C 5 and C 8 are not used. On figures (1.29) need not be the refinement by
strata: `GrothendieckMontpellierArchive2612Issue1.sixFig_not_at4_mpr`. -/
theorem pieces_of_propP78b (ho : IsOrder sd) (h1 : C1 𝔉) (h2 : C2 𝔉) (h6 : C6a sd)
    (h6b : C6b sd) (h6c : C6c sd) (h7 : C7₀ sd) (hp : SupPrime 𝔉) (h : PropP78b sd) :
    IsPieces (M := Mult 𝔉) (· ≤ ·) (fun X Y => IntLl (Raff sd) X.val Y.val) ∧
      IsCompat (M := Mult 𝔉) (· ≤ ·) (fun X Y => IntLl (Raff sd) X.val Y.val)
        (fun X Y => Folder156_6.Atelier.Compat X.val Y.val) ∧
      ∀ X Y : Mult 𝔉, Raff sd X.val Y.val ↔
        RefOf (· ≤ ·) (fun X Y : Mult 𝔉 => IntLl (Raff sd) X.val Y.val) X Y := by
  have hi : ∀ X : Mult 𝔉, Irred X.val := fun X => Folder156_Versions.irred_of_isMult X.property
  have hanti : ∀ {F G : 𝔉}, Raff sd F G → Raff sd G F → F = G := raff_antisymm ho h6 h7
  -- the pieces in which `X` is interior, below one figure, are one
  have huniq : ∀ (X Y Z : Mult 𝔉) (F : 𝔉), Y.val ≤ F → Z.val ≤ F →
      IntLl (Raff sd) X.val Y.val → IntLl (Raff sd) X.val Z.val → Y = Z := by
    intro X Y Z F hY hZ hXY hXZ
    obtain ⟨W, hW, hXW, hmin⟩ := h X.val F (hi X) (raff_of_raff_of_le h7 hXY.1 hY)
    have hWm := Folder156_Versions.isMult_of_irred hp hW.1
    exact Subtype.ext ((hXY.2 W hWm hXW (hmin _ ⟨hi Y, hY⟩ hXY.1)).symm.trans
      (hXZ.2 W hWm hXW (hmin _ ⟨hi Z, hZ⟩ hXZ.1)))
  have hcar : ∀ X Z : Mult 𝔉, Raff sd X.val Z.val →
      ∃ W : Mult 𝔉, IntLl (Raff sd) X.val W.val ∧ W ≤ Z := by
    intro X Z hXZ
    obtain ⟨W, hW, hXW, hmin⟩ := h X.val Z.val (hi X) hXZ
    refine ⟨⟨W, Folder156_Versions.isMult_of_irred hp hW.1⟩, ⟨hXW, fun W' hW' hXW' hle => ?_⟩,
      hW.2⟩
    exact le_antisymm hle
      (hmin W' ⟨Folder156_Versions.irred_of_isMult hW', hle.trans hW.2⟩ hXW')
  refine ⟨⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm, fun X =>
    ⟨raff_of_le ho.1 le_rfl, fun Y' _ h3 h4 => hanti (raff_of_le ho.1 h4) h3⟩,
    fun X Y Z => at7_raff_of_raffInf₂ ho.2.1 h1 h2 h6 h6b h6c h7 hp
      (raffInf₂_of_raffInf (raffInf_of_propP78b h2 h6c h7 hp h)) X.property,
    fun X Y h3 h4 => Subtype.ext (hanti h3.1 h4.1),
    fun X Y Z Z' h3 h4 h5 h6 => huniq X Z Z' Y.val h4 h6 h3 h5,
    fun X Y Z h3 h4 => hcar X Z (h4.1.of_le h3)⟩, ⟨fun X Y hc => ?_,
    fun X => Folder156_6.Atelier.compat_of_le le_rfl le_rfl, fun X Y X' Y' hc h3 h4 => ?_,
    fun X Y Z h3 h4 hne hc => ?_⟩, fun X Y => ⟨hcar X Y, ?_⟩⟩
  · obtain ⟨H, hX, hY⟩ := Folder156_6.Atelier.le_of_compat hc
    exact Folder156_6.Atelier.compat_of_le hY hX
  · obtain ⟨H, hX, hY⟩ := Folder156_6.Atelier.le_of_compat hc
    exact Folder156_6.Atelier.compat_of_le (le_trans (show X'.val ≤ X.val from h3) hX)
      (le_trans (show Y'.val ≤ Y.val from h4) hY)
  · obtain ⟨H, hY, hZ⟩ := Folder156_6.Atelier.le_of_compat hc
    exact hne (huniq X Y Z H hY hZ h3 h4)
  · rintro ⟨Z, h3, h4⟩
    exact raff_of_raff_of_le h7 h3.1 h4

/-- The refinement by strata, At 4 of 156-6: every stratum of `F` refines, for (1.29), a stratum
of `G`. -/
def RaffStr (sd : 𝔉 → 𝔉 → Prop) (F G : 𝔉) : Prop :=
  ∀ X ∈ Folder156_6.Atelier.depl F, ∃ Y ∈ Folder156_6.Atelier.depl G, Raff sd X Y

/-- On multistrates the refinement of `atelierOfContree` is (1.29). -/
theorem raffStr_iff_raff (h7 : C7₀ sd) {X Y : 𝔉} (hX : IsMult X) (hY : IsMult Y) :
    RaffStr sd X Y ↔ Raff sd X Y := by
  constructor
  · intro hXY
    obtain ⟨Z, hZ, hXZ⟩ := hXY X (Folder156_6.Atelier.mem_depl_self hX)
    exact raff_of_raff_of_le h7 hXZ (Folder156_6.Atelier.mem_depl.1 hZ).2
  · exact fun hXY Z hZ => ⟨Y, Folder156_6.Atelier.mem_depl_self hY,
      hXY.of_le (Folder156_6.Atelier.mem_depl.1 hZ).2⟩

/-- **A contrée with sup-prime multistrates and the missing axiom is an atelier, on the same
figures**: At 0 – At 7 of 156-7 (At 1 – At 7 of 156-6, `Folder156_Versions.toSecond`), with `≪` the
refinement by strata `RaffStr`, which is (1.29) on multistrates (`raffStr_iff_raff`). It is (1.29)
in one direction only on figures (`Folder156_Versions.at4_mp_raff`,
`GrothendieckMontpellierArchive2612Issue1.sixFig_not_at4_mpr`). C 4, C 5 and C 8 are not used; C 3
is At 3. -/
def atelierOfContree (C : Contree 𝔉) (hp : SupPrime 𝔉) (h : PropP78b C.sd) :
    Folder156_7.Atelier 𝔉 := by
  have hP := pieces_of_propP78b C.isOrder C.c1 C.c2 C.c6a C.c6b C.c6c C.c7₀ hp h
  have htr : ∀ {F G H : 𝔉}, Raff C.sd F G → Raff C.sd G H → Raff C.sd F H :=
    raff_trans C.isOrder.2.1 C.c7₀
  have h123 := Folder156_Versions.at123_of_c123 C.c1 C.c2 C.c3 hp
  have hstr : ∀ {X Y : 𝔉}, IsMult X → IsMult Y → (RaffStr C.sd X Y ↔ Raff C.sd X Y) :=
    raffStr_iff_raff C.c7₀
  have hint : ∀ {X Y : 𝔉}, IsMult X → IsMult Y →
      (IntLl (RaffStr C.sd) X Y ↔ IntLl (Raff C.sd) X Y) := fun hX hY =>
    and_congr (hstr hX hY) (forall₂_congr fun Z hZ => imp_congr (hstr hX hZ) Iff.rfl)
  have hleast : ∀ X F : 𝔉, IsMult X → (∃ Y ∈ Folder156_6.Atelier.depl F, Raff C.sd X Y) →
      ∃ Y, IsLeast {Y | Y ∈ Folder156_6.Atelier.depl F ∧ Raff C.sd X Y} Y := by
    rintro X F hX ⟨Y, hY, hXY⟩
    exact (Folder156_Versions.at5_raff_iff C.sd hp).2 h X F hX
      (raff_of_raff_of_le C.c7₀ hXY (Folder156_6.Atelier.mem_depl.1 hY).2)
  have hsub : ∀ {F G : 𝔉}, RaffStr C.sd F G → RaffStr C.sd G F → F ≤ G := by
    intro F G hFG hGF
    refine (h123.2.1 F).2 fun X hX => ?_
    obtain ⟨hXm, hXF⟩ := Folder156_6.Atelier.mem_depl.1 hX
    obtain ⟨Y, ⟨hY, hXY⟩, hYmin⟩ := hleast X G hXm (hFG X hX)
    obtain ⟨hYm, hYG⟩ := Folder156_6.Atelier.mem_depl.1 hY
    obtain ⟨W, ⟨hW, hYW⟩, hWmin⟩ := hleast Y F hYm (hGF Y hY)
    obtain ⟨hWm, hWF⟩ := Folder156_6.Atelier.mem_depl.1 hW
    have hXYi : IntLl (Raff C.sd) X Y := ⟨hXY, fun Z hZ hXZ hZY => le_antisymm hZY
      (hYmin ⟨Folder156_6.Atelier.mem_depl.2 ⟨hZ, hZY.trans hYG⟩, hXZ⟩)⟩
    have hYWi : IntLl (Raff C.sd) Y W := ⟨hYW, fun Z hZ hYZ hZW => le_antisymm hZW
      (hWmin ⟨Folder156_6.Atelier.mem_depl.2 ⟨hZ, hZW.trans hWF⟩, hYZ⟩)⟩
    have hXW : X ≤ W := GrothendieckMontpellierArchive2612Issue1.at6_raff C hXm
      (Folder156_6.Atelier.compat_of_le hXF hWF) (htr hXY hYW)
    have hXWi := hP.1.int_trans ⟨X, hXm⟩ ⟨Y, hYm⟩ ⟨W, hWm⟩ hXYi hYWi
    have he : X = W := hXWi.2 X hXm (raff_of_le C.isOrder.1 le_rfl) hXW
    have hXY' : X = Y := raff_antisymm C.isOrder C.c6a C.c7₀ hXY (he ▸ hYW)
    exact hXY' ▸ hYG
  exact {
    ll := RaffStr C.sd
    ll_refl := fun F X hX => ⟨X, hX, raff_of_le C.isOrder.1 le_rfl⟩
    ll_trans := fun F G H h1 h2 X hX => by
      obtain ⟨Y, hY, hXY⟩ := h1 X hX
      obtain ⟨Z, hZ, hYZ⟩ := h2 Y hY
      exact ⟨Z, hZ, htr hXY hYZ⟩
    ll_antisymm := fun F G h1 h2 => le_antisymm (hsub h1 h2) (hsub h2 h1)
    at0 := fun F G hFG X hX => ⟨X, Folder156_6.Atelier.depl_mono hFG hX,
      raff_of_le C.isOrder.1 le_rfl⟩
    at1 := h123.1
    at2 := h123.2.1
    at3 := h123.2.2
    at4 := fun F G => forall₂_congr fun X hX => exists_congr fun Y => and_congr_right fun hY =>
      (hstr (Folder156_6.Atelier.mem_depl.1 hX).1 (Folder156_6.Atelier.mem_depl.1 hY).1).symm
    at5 := fun X Y hX hY hc hXY =>
      GrothendieckMontpellierArchive2612Issue1.at6_raff C hX hc ((hstr hX hY).1 hXY)
    at6 := fun X F hX hXF => by
      obtain ⟨Y, ⟨hY, hXY⟩, hmin⟩ :=
        hleast X F hX (hXF X (Folder156_6.Atelier.mem_depl_self hX))
      exact ⟨Y, ⟨hY, (hstr hX (Folder156_6.Atelier.mem_depl.1 hY).1).2 hXY⟩, fun Z hZ =>
        hmin ⟨hZ.1, (hstr hX (Folder156_6.Atelier.mem_depl.1 hZ.1).1).1 hZ.2⟩⟩
    at7 := fun X Y Z hX hY hZ hXY hYZ => (hint hX hZ).2 (hP.1.int_trans ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩
      ((hint hX hY).1 hXY) ((hint hY hZ).1 hYZ)) }

open GrothendieckMontpellierArchive2612Issue1 in
/-- **The Example `fv:nine-six` (2) is our `SixFig`** (`k, y, a, b` are the points `a, e, b, c`): a
contrée with sup-prime multistrates (`SixFig.contree`, `SixFig.supPrime`) in which the missing
axiom holds, in the form (iii). By `sixFig_not_at4_mpr`, (1.29) and the refinement by strata still
differ there. -/
theorem sixFig_propP78b : PropP78b SixFig.sd := by
  simp only [PropP78b, SixFig.mem_strates, SixFig.irred_iff]
  decide

end Missing

/-! ## 4. Two sub-figures are not enough: the infinite example

The model of the chapter is `WithBot Comb`: the figures `∅`, `{x}` and `Yₙ = {yₙ, yₙ₊₁, …}`. In
it C 4 fails. One more piece, a common face of all the others, gives `WithBot (WithBot Comb)`,
where C 1 – C 8 all hold. Both are checked at once, through the properties `Core`, which pass from
`α` to `WithBot α`. -/

section Infinite

open Folder156_4.Depart5

/-- What the two infinite models have in common: `≼` is an order with C 6 (a), C 6 (b) for all
sub-figures and C 7₀, and every non-empty bounded family has a greatest member. -/
structure Core {α : Type*} [PartialOrder α] (sd : α → α → Prop) : Prop where
  ord : IsOrder sd
  c6a : C6a sd
  c6b : ∀ F' F G G', sd F' F → G ≤ F → sd G' G → G' ≤ F' →
    ∀ X, X ≤ F' → Raff sd X G → X ≤ G'
  c7 : C7₀ sd
  top : ∀ S : Set α, S.Nonempty → BddAbove S → ∃ F ∈ S, ∀ G ∈ S, G ≤ F

section General

variable {α : Type*} [PartialOrder α] {sd : α → α → Prop}

theorem Core.total (H : Core sd) {A B F : α} (hA : A ≤ F) (hB : B ≤ F) : A ≤ B ∨ B ≤ A := by
  obtain ⟨C, hC, hmax⟩ := H.top {A, B} ⟨A, Set.mem_insert _ _⟩
    ⟨F, by rintro _ (rfl | rfl); exacts [hA, hB]⟩
  rcases hC with rfl | rfl
  · exact Or.inr (hmax B (Set.mem_insert_of_mem _ rfl))
  · exact Or.inl (hmax A (Set.mem_insert _ _))

/-- (i) for two sub-figures: one of them is the infimum. -/
theorem Core.raffInf₂ (H : Core sd) : RaffInf₂ sd := by
  intro X F A B D _ hA hB hD hXA hXB
  rcases H.total hA hB with h | h
  · have he : D = A := hD.unique ⟨by rintro _ (rfl | rfl); exacts [le_rfl, h],
      fun K hK => hK (Set.mem_insert _ _)⟩
    exact he ▸ hXA
  · have he : D = B := hD.unique ⟨by rintro _ (rfl | rfl); exacts [h, le_rfl],
      fun K hK => hK (Set.mem_insert_of_mem _ rfl)⟩
    exact he ▸ hXB

variable [OrderBot α]

theorem Core.irred_iff (H : Core sd) {F : α} : Irred F ↔ F ≠ ⊥ := by
  constructor
  · rintro h rfl
    exact h ∅ isLUB_empty
  · intro h S hS
    have hne : S.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      rintro rfl
      exact h (isLUB_empty_iff.1 hS).eq_bot
    obtain ⟨G, hG, hmax⟩ := H.top S hne ⟨F, hS.1⟩
    rwa [le_antisymm (hS.2 hmax) (hS.1 hG)]

omit [OrderBot α] in
/-- The supremum of a non-empty family belongs to it. -/
theorem Core.mem_of_isLUB (H : Core sd) {S : Set α} {F : α} (hne : S.Nonempty)
    (hS : IsLUB S F) : F ∈ S := by
  obtain ⟨G, hG, hmax⟩ := H.top S hne ⟨F, hS.1⟩
  rwa [le_antisymm (hS.2 hmax) (hS.1 hG)]

theorem Core.c1 (H : Core sd) : C1 α := by
  refine ⟨⟨⊥⟩, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, isLUB_empty⟩
  · obtain ⟨F, hF, hmax⟩ := H.top S hne hS
    exact ⟨F, hmax, fun K hK => hK hF⟩

theorem Core.c2 (H : Core sd) : C2 α := by
  intro F
  refine ⟨fun X hX => hX.2, fun K hK => ?_⟩
  by_cases hF : F = ⊥
  · exact hF ▸ bot_le
  · exact hK ⟨H.irred_iff.2 hF, le_rfl⟩

theorem Core.c3 (H : Core sd) : C3 α := by
  intro F G h
  by_cases hF : F = ⊥
  · exact compat_iff.2 ⟨G, hF ▸ bot_le, le_rfl⟩
  by_cases hG : G = ⊥
  · exact compat_iff.2 ⟨F, le_rfl, hG ▸ bot_le⟩
  exact h F ⟨H.irred_iff.2 hF, le_rfl⟩ G ⟨H.irred_iff.2 hG, le_rfl⟩

theorem Core.supPrime (H : Core sd) : SupPrime α := by
  intro S F hS X hX
  have hne : S.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    exact H.irred_iff.1 hX.1 (le_bot_iff.1 ((isLUB_empty_iff.1 hS).eq_bot ▸ hX.2))
  exact ⟨F, H.mem_of_isLUB hne hS, hX.2⟩

theorem Core.disj_iff (H : Core sd) {F G : α} : Disj F G ↔ F = ⊥ ∨ G = ⊥ := by
  constructor
  · rintro ⟨hc, hd⟩
    obtain ⟨K, hF, hG⟩ := compat_iff.1 hc
    rcases H.total hF hG with h | h
    · exact Or.inl (le_bot_iff.1 (hd F le_rfl h ⊥))
    · exact Or.inr (le_bot_iff.1 (hd G h le_rfl ⊥))
  · rintro (rfl | rfl)
    · exact ⟨compat_iff.2 ⟨G, bot_le, le_rfl⟩, fun K hK _ L => hK.trans bot_le⟩
    · exact ⟨compat_iff.2 ⟨F, le_rfl, bot_le⟩, fun K _ hK L => hK.trans bot_le⟩

theorem Core.c5 (H : Core sd) (hb : ∀ F, sd F ⊥ → F = ⊥) (hb' : ∀ F, sd ⊥ F → F = ⊥) :
    C5 sd := by
  intro F' F h G
  rw [H.disj_iff, H.disj_iff]
  exact or_congr_right ⟨fun he => hb F' (he ▸ h), fun he => hb' F (he ▸ h)⟩

omit [OrderBot α] in
theorem Core.c6b' (H : Core sd) : C6b sd := by
  intro F' F G G' h1 h2 h3 h4 X
  exact ⟨fun hX => ⟨⟨hX.1, hX.2.trans h4⟩, G', hX.2, h3⟩,
    fun hX => ⟨hX.1.1, H.c6b F' F G G' h1 h2 h3 h4 X hX.1.2 hX.2⟩⟩

theorem Core.c6c (H : Core sd) (hb : ∀ F, sd F ⊥ → F = ⊥) : C6c sd := by
  intro F' F S G G' hF hS hG hG' hG'F
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hG0 : G = ⊥ := (isLUB_empty_iff.1 hG).eq_bot
    have hG'0 : G' = ⊥ := hb G' (hG0 ▸ hG')
    have he : {H' | ∃ H ∈ (∅ : Set α), sd H' H ∧ H' ≤ F'} = ∅ := by
      ext H'
      simp
    rw [he, hG'0]
    exact isLUB_empty
  · have hGS := H.mem_of_isLUB hne hG
    refine ⟨?_, fun K hK => hK ⟨G, hGS, hG', hG'F⟩⟩
    rintro L' ⟨L, hL, hL'L, hL'F⟩
    obtain ⟨M', ⟨hM'L, hM'G⟩, -⟩ := H.c6a G' G L hG' (hG.1 hL)
    rw [(H.c6a F' F L hF (hS L hL)).unique ⟨hL'L, hL'F⟩ ⟨hM'L, hM'G.trans hG'F⟩]
    exact hM'G

omit [OrderBot α] in
/-- C 8: the figure `F` is a member of the cover, and its subdivision contains the others. -/
theorem Core.c8 (H : Core sd) : C8 sd := by
  intro S sub F hF hsub hag
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨F, ?_, H.ord.1 F⟩
    rwa [Set.image_empty]
  · have hFS := H.mem_of_isLUB hne hF
    refine ⟨sub F, ⟨?_, fun K hK => hK ⟨F, hFS, rfl⟩⟩, hsub F hFS⟩
    rintro _ ⟨L, hL, rfl⟩
    have hglb : IsGLB {L, F} L :=
      ⟨by rintro _ (rfl | rfl); exacts [le_rfl, hF.1 hL], fun K hK => hK (Set.mem_insert _ _)⟩
    exact ((hag L hL F hFS L hglb (sub L)).1 ⟨hsub L hL, le_rfl⟩).2

end General

/-! ### Adding a least figure -/

/-- The subdivisions of `WithBot α`: those of `α`, and `⊥ ≼ ⊥`. -/
def sdBot {α : Type*} (sd : α → α → Prop) (F G : WithBot α) : Prop :=
  (F = ⊥ ∧ G = ⊥) ∨ ∃ a b : α, F = a ∧ G = b ∧ sd a b

section WithBot

variable {α : Type*} {sd : α → α → Prop}

theorem sdBot_coe {a b : α} : sdBot sd (a : WithBot α) b ↔ sd a b := by
  constructor
  · rintro (⟨h, -⟩ | ⟨a', b', h1, h2, h3⟩)
    · exact absurd h WithBot.coe_ne_bot
    · rw [WithBot.coe_inj] at h1 h2
      exact h1 ▸ h2 ▸ h3
  · exact fun h => Or.inr ⟨a, b, rfl, rfl, h⟩

theorem sdBot_bot_right {F : WithBot α} (h : sdBot sd F ⊥) : F = ⊥ := by
  rcases h with ⟨h, -⟩ | ⟨_, b, -, h, -⟩
  · exact h
  · exact absurd h.symm WithBot.coe_ne_bot

theorem sdBot_bot_left {F : WithBot α} (h : sdBot sd ⊥ F) : F = ⊥ := by
  rcases h with ⟨-, h⟩ | ⟨a, _, h, -, -⟩
  · exact h
  · exact absurd h.symm WithBot.coe_ne_bot

theorem sdBot_coe_right {F : WithBot α} {b : α} (h : sdBot sd F b) :
    ∃ a : α, F = a ∧ sd a b := by
  rcases h with ⟨-, h⟩ | ⟨a, b', h1, h2, h3⟩
  · exact absurd h WithBot.coe_ne_bot
  · exact ⟨a, h1, WithBot.coe_inj.1 h2 ▸ h3⟩

theorem sdBot_coe_left {F : WithBot α} {a : α} (h : sdBot sd a F) :
    ∃ b : α, F = b ∧ sd a b := by
  rcases h with ⟨h, -⟩ | ⟨a', b, h1, h2, h3⟩
  · exact absurd h WithBot.coe_ne_bot
  · exact ⟨b, h2, WithBot.coe_inj.1 h1 ▸ h3⟩

variable [PartialOrder α]

theorem raff_coe {a b : α} : Raff (sdBot sd) (a : WithBot α) b ↔ Raff sd a b := by
  constructor
  · rintro ⟨F, h1, h2⟩
    obtain ⟨c, rfl, h3⟩ := sdBot_coe_right h2
    exact ⟨c, WithBot.coe_le_coe.1 h1, h3⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨c, WithBot.coe_le_coe.2 h1, sdBot_coe.2 h2⟩

/-- `Core` passes from `α` to `WithBot α`. -/
theorem Core.withBot (H : Core sd) : Core (sdBot sd) where
  ord := by
    refine ⟨fun F => ?_, fun F G K h1 h2 => ?_, fun F G h1 h2 => ?_⟩
    · induction F using WithBot.recBotCoe with
      | bot => exact Or.inl ⟨rfl, rfl⟩
      | coe a => exact sdBot_coe.2 (H.ord.1 a)
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨b, c, rfl, rfl, h2⟩
      · exact h1
      · obtain ⟨a, rfl, h3⟩ := sdBot_coe_right h1
        exact sdBot_coe.2 (H.ord.2.1 _ _ _ h3 h2)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, h1⟩
      · rfl
      · exact congrArg _ (H.ord.2.2 _ _ h1 (sdBot_coe.1 h2))
  c6a := by
    intro F' F G hF hG
    induction G using WithBot.recBotCoe with
    | bot => exact ⟨⊥, ⟨Or.inl ⟨rfl, rfl⟩, bot_le⟩, fun G' h => sdBot_bot_right h.1⟩
    | coe g =>
      obtain ⟨f, rfl, hgf⟩ := WithBot.coe_le_iff.1 hG
      obtain ⟨f', rfl, hf⟩ := sdBot_coe_right hF
      obtain ⟨g', ⟨h1, h2⟩, hu⟩ := H.c6a f' f g hf hgf
      refine ⟨g', ⟨sdBot_coe.2 h1, WithBot.coe_le_coe.2 h2⟩, fun G' h => ?_⟩
      obtain ⟨g'', rfl, h3⟩ := sdBot_coe_right h.1
      exact congrArg _ (hu g'' ⟨h3, WithBot.coe_le_coe.1 h.2⟩)
  c6b := by
    intro F' F G G' hF hG hG' hG'F X hX hXG
    induction X using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe x =>
      obtain ⟨f', rfl, hxf⟩ := WithBot.coe_le_iff.1 hX
      obtain ⟨f, rfl, hf⟩ := sdBot_coe_left hF
      induction G using WithBot.recBotCoe with
      | bot =>
        obtain ⟨K, hK, hK'⟩ := hXG
        rw [sdBot_bot_right hK'] at hK
        exact absurd (le_bot_iff.1 hK) WithBot.coe_ne_bot
      | coe g =>
        obtain ⟨g', rfl, hg⟩ := sdBot_coe_right hG'
        exact WithBot.coe_le_coe.2 (H.c6b f' f g g' hf (WithBot.coe_le_coe.1 hG) hg
          (WithBot.coe_le_coe.1 hG'F) x hxf (raff_coe.1 hXG))
  c7 := by
    intro F G G' hG hG'
    rcases hG' with ⟨rfl, rfl⟩ | ⟨g', g, rfl, rfl, h⟩
    · refine ⟨F, ?_, bot_le⟩
      induction F using WithBot.recBotCoe with
      | bot => exact Or.inl ⟨rfl, rfl⟩
      | coe a => exact sdBot_coe.2 (H.ord.1 a)
    · obtain ⟨f, rfl, hgf⟩ := WithBot.coe_le_iff.1 hG
      obtain ⟨f', h1, h2⟩ := H.c7 f g g' hgf h
      exact ⟨f', sdBot_coe.2 h1, WithBot.coe_le_coe.2 h2⟩
  top := by
    intro S hne hS
    by_cases hS' : ∃ a : α, (a : WithBot α) ∈ S
    · obtain ⟨K, hK⟩ := hS
      obtain ⟨a₀, ha₀⟩ := hS'
      obtain ⟨k, rfl, -⟩ := WithBot.coe_le_iff.1 (hK ha₀)
      obtain ⟨f, hf, hmax⟩ := H.top {a | (a : WithBot α) ∈ S} ⟨a₀, ha₀⟩
        ⟨k, fun a ha => WithBot.coe_le_coe.1 (hK ha)⟩
      refine ⟨f, hf, fun G hG => ?_⟩
      induction G using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe g => exact WithBot.coe_le_coe.2 (hmax g hG)
    · obtain ⟨F, hF⟩ := hne
      have hbot : ∀ G ∈ S, G = ⊥ := by
        intro G hG
        induction G using WithBot.recBotCoe with
        | bot => rfl
        | coe g => exact absurd ⟨g, hG⟩ hS'
      exact ⟨F, hF, fun G hG => (hbot G hG).le.trans bot_le⟩

/-- If `α` has a least element, all the multistrates of `WithBot α` have a common face, and C 4
holds for want of two components. -/
theorem Core.c4_withBot [OrderBot α] (H : Core sd) : C4 (WithBot α) := by
  intro X Y hX hY h
  refine (h ?_).elim
  have hA : Irred ((⊥ : α) : WithBot α) := H.withBot.irred_iff.2 WithBot.coe_ne_bot
  have key : ∀ Z : WithBot α, Irred Z → SameComp Z ((⊥ : α) : WithBot α) := by
    intro Z hZ
    refine Relation.EqvGen.rel _ _ ⟨hZ, hA, Or.inr ?_⟩
    obtain ⟨z, rfl⟩ := WithBot.ne_bot_iff_exists.1 (H.withBot.irred_iff.1 hZ)
    exact WithBot.coe_le_coe.2 bot_le
  exact Relation.EqvGen.trans _ _ _ (key X hX) (Relation.EqvGen.symm _ _ (key Y hY))

/-- Some `X ≪ F` has no least `Y ≤ F` with `X ≪ Y`. -/
def NoLeast {β : Type*} [PartialOrder β] (sd : β → β → Prop) : Prop :=
  ∃ X F, Raff sd X F ∧ ∀ Y ≤ F, Raff sd X Y → ∃ Y' ≤ F, Raff sd X Y' ∧ ¬ Y ≤ Y'

theorem NoLeast.withBot (h : NoLeast sd) : NoLeast (sdBot sd) := by
  obtain ⟨X, F, hXF, h⟩ := h
  refine ⟨X, F, raff_coe.2 hXF, fun Y hY hXY => ?_⟩
  induction Y using WithBot.recBotCoe with
  | bot =>
    obtain ⟨K, hK, hK'⟩ := hXY
    rw [sdBot_bot_right hK'] at hK
    exact absurd (le_bot_iff.1 hK) WithBot.coe_ne_bot
  | coe y =>
    obtain ⟨Y', h1, h2, h3⟩ := h y (WithBot.coe_le_coe.1 hY) (raff_coe.1 hXY)
    exact ⟨Y', WithBot.coe_le_coe.2 h1, raff_coe.2 h2, fun h' => h3 (WithBot.coe_le_coe.1 h')⟩

/-- `NoLeast` on `α` refutes (iii) on `WithBot α`. -/
theorem NoLeast.not_propP78b (H : Core sd) (h : NoLeast sd) : ¬ PropP78b (sdBot sd) := by
  intro hP
  obtain ⟨X, F, hXF, h⟩ := h
  obtain ⟨Y, hY, hXY, hmin⟩ := hP X F (H.withBot.irred_iff.2 WithBot.coe_ne_bot) (raff_coe.2 hXF)
  obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.1 (H.withBot.irred_iff.1 hY.1)
  obtain ⟨Y', h1, h2, h3⟩ := h y (WithBot.coe_le_coe.1 hY.2) (raff_coe.1 hXY)
  exact h3 (WithBot.coe_le_coe.1 (hmin Y'
    ⟨H.withBot.irred_iff.2 WithBot.coe_ne_bot, WithBot.coe_le_coe.2 h1⟩ (raff_coe.2 h2)))

end WithBot

/-! ### The pieces `x` and `y₀ > y₁ > ⋯` -/

/-- The pieces of the chapter's infinite example, or its non-empty figures `{x}` and `Yₙ`. -/
inductive Comb
  /-- The piece that subdivides all the others. -/
  | x
  /-- The piece `yₙ`; `yₙ₊₁` is a face of `yₙ`. -/
  | y (n : ℕ)

namespace Comb

/-- The faces: `yₘ ≤ yₙ` iff `n ≤ m`. -/
def le : Comb → Comb → Prop
  | x, x => True
  | y m, y n => n ≤ m
  | _, _ => False

instance : PartialOrder Comb where
  le := le
  le_refl F := by
    cases F
    · trivial
    · exact Nat.le_refl _
  le_trans F G H h1 h2 := by
    cases F <;> cases G <;> cases H <;> first | trivial | exact Nat.le_trans h2 h1
  le_antisymm F G h1 h2 := by
    cases F <;> cases G <;> first | rfl | exact h1.elim |
      exact congrArg y (Nat.le_antisymm h2 h1)

theorem y_le_y {m n : ℕ} : y m ≤ y n ↔ n ≤ m := Iff.rfl

theorem le_x {F : Comb} (h : F ≤ x) : F = x := by
  cases F
  · rfl
  · exact False.elim h

theorem le_y {F : Comb} {n : ℕ} (h : F ≤ y n) : ∃ m, F = y m ∧ n ≤ m := by
  cases F
  · exact False.elim h
  · exact ⟨_, rfl, h⟩

/-- The subdivisions: the equality, and `{x} ≼ Yₙ`. -/
def sd (F G : Comb) : Prop := F = G ∨ F = x

theorem core : Core sd where
  ord := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro F G H (rfl | rfl) h
      · exact h
      · exact Or.inr rfl
    · rintro F G (rfl | rfl) (h | h)
      · rfl
      · rfl
      · exact h.symm
      · exact h.symm
  c6a := by
    rintro F' F G (rfl | rfl) hG
    · refine ⟨G, ⟨Or.inl rfl, hG⟩, ?_⟩
      rintro G' ⟨rfl | rfl, h⟩
      · rfl
      · cases F'
        · exact (le_x hG).symm
        · exact False.elim h
    · exact ⟨x, ⟨Or.inr rfl, le_rfl⟩, fun G' h => le_x h.2⟩
  c6b := by
    rintro F' F G G' - - hG' hG'F X hX ⟨G'', hXG'', hG''⟩
    cases F' with
    | x => rw [le_x hX, le_x hG'F]
    | y n =>
      obtain ⟨m, rfl, -⟩ := le_y hG'F
      obtain ⟨k, rfl, -⟩ := le_y hX
      rcases hG' with rfl | h
      · rcases hG'' with rfl | rfl
        · exact hXG''
        · exact False.elim hXG''
      · exact absurd h (by simp)
  c7 := by
    rintro F G G' hG (rfl | rfl)
    · exact ⟨F, Or.inl rfl, hG⟩
    · exact ⟨x, Or.inr rfl, le_rfl⟩
  top := by
    rintro S ⟨F, hF⟩ ⟨K, hK⟩
    cases K with
    | x => exact ⟨F, hF, fun G hG => (le_x (hK hG)).trans (le_x (hK hF)).symm |>.le⟩
    | y n =>
      classical
      have hex : ∃ m, y m ∈ S := by
        obtain ⟨m, rfl, -⟩ := le_y (hK hF)
        exact ⟨m, hF⟩
      refine ⟨y (Nat.find hex), Nat.find_spec hex, fun G hG => ?_⟩
      obtain ⟨m, rfl, -⟩ := le_y (hK hG)
      exact y_le_y.2 (Nat.find_min' hex hG)

theorem raff_x (F : Comb) : Raff sd x F := ⟨x, le_rfl, Or.inr rfl⟩

theorem noLeast : NoLeast sd := by
  refine ⟨x, y 0, raff_x _, fun F hF _ => ?_⟩
  obtain ⟨m, rfl, -⟩ := le_y hF
  exact ⟨y (m + 1), Nat.zero_le _, raff_x _, fun h => absurd (y_le_y.1 h) (by omega)⟩

/-- The chapter's infinite example does not satisfy C 4: `{x}` and `Y₀` are multistrates of two
components, and no figure contains both. -/
theorem not_c4 : ¬ C4 (WithBot Comb) := by
  intro h
  have hi : ∀ F : Comb, Irred (F : WithBot Comb) := fun F =>
    core.withBot.irred_iff.2 WithBot.coe_ne_bot
  have hcomp : ∀ F G : WithBot Comb, SameComp F G → (F = (x : Comb) ↔ G = (x : Comb)) := by
    intro F G hFG
    induction hFG with
    | rel F G hr =>
      obtain ⟨hF, hG, hr⟩ := hr
      obtain ⟨f, rfl⟩ := WithBot.ne_bot_iff_exists.1 (core.withBot.irred_iff.1 hF)
      obtain ⟨g, rfl⟩ := WithBot.ne_bot_iff_exists.1 (core.withBot.irred_iff.1 hG)
      rw [WithBot.coe_le_coe, WithBot.coe_le_coe] at hr
      rw [WithBot.coe_inj, WithBot.coe_inj]
      cases f <;> cases g <;> simp only [reduceCtorEq]
      · exact (hr.elim id id : False).elim
      · exact (hr.elim id id : False).elim
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨K, h1, h2⟩ := compat_iff.1 (h (x : Comb) (y 0 : Comb) (hi _) (hi _) fun hs =>
    absurd (WithBot.coe_inj.1 ((hcomp _ _ hs).1 rfl)) (by simp))
  obtain ⟨k, rfl, h3⟩ := WithBot.coe_le_iff.1 h1
  rw [WithBot.coe_le_coe] at h2
  cases k
  · exact h2
  · exact h3

end Comb

/-- **The chapter's infinite example** (after `fv:missing-axiom`): the figures `∅`, `{x}`,
`Yₙ = {yₙ, yₙ₊₁, …}`, with `{x} ≼ Yₙ`. All the axioms of the fifth start of 156-4 hold **except
C 4**, the multistrates are sup-prime, the axiom holds for two sub-figures ((i), and (ii) which is
`InfComm`), and (iii), (i), (ii) for families fail: `x` refines every `Yₙ` and has no least
carrier in `Y₀`. So the example meets the hypotheses that the theorem lists, and is not a contrée;
`comb_contree` repairs this. -/
theorem comb_example :
    (C1 (WithBot Comb) ∧ C2 (WithBot Comb) ∧ C3 (WithBot Comb) ∧ SupPrime (WithBot Comb)) ∧
      (IsOrder (sdBot Comb.sd) ∧ C5 (sdBot Comb.sd) ∧ C6a (sdBot Comb.sd) ∧
        C6b (sdBot Comb.sd) ∧ C6c (sdBot Comb.sd) ∧ C7₀ (sdBot Comb.sd) ∧ C8₀ (sdBot Comb.sd) ∧
        C8 (sdBot Comb.sd)) ∧
      ¬ C4 (WithBot Comb) ∧ (RaffInf₂ (sdBot Comb.sd) ∧ InfComm (sdBot Comb.sd)) ∧
      ¬ PropP78b (sdBot Comb.sd) ∧ ¬ RaffInf (sdBot Comb.sd) ∧ ¬ InfCommFam (sdBot Comb.sd) := by
  have H := Comb.core.withBot
  have h6c := H.c6c fun _ => sdBot_bot_right
  have hn := Comb.noLeast.not_propP78b Comb.core
  have ht := missing_axiom_tfae H.c1 H.c2 H.c6a H.c6b' h6c H.c7 H.supPrime
  exact ⟨⟨H.c1, H.c2, H.c3, H.supPrime⟩, ⟨H.ord, H.c5 (fun _ => sdBot_bot_right)
    fun _ => sdBot_bot_left, H.c6a, H.c6b', h6c, H.c7, c8₀_of_c6a H.c6a H.ord.1, H.c8⟩,
    Comb.not_c4, ⟨H.raffInf₂, ((two_parts_tfae H.c2 H.c6a H.c6b' H.c7).out 1 2).1 H.raffInf₂⟩, hn,
    fun h => hn ((ht.out 1 3).1 h), fun h => hn ((ht.out 2 3).1 h)⟩

/-- The infinite example with one more piece `a`, a proper face of `x` and of every `yₙ`: the
figures are `∅`, `{a}`, `{a, x}` and `{a} ∪ Yₙ`, with `{a, x} ≼ {a} ∪ Yₙ`. It is a contrée of the
fifth start: C 1 – C 8 all hold, C 4 included. -/
def combContree : Contree (WithBot (WithBot Comb)) where
  sd := sdBot (sdBot Comb.sd)
  isOrder := Comb.core.withBot.withBot.ord
  c1 := Comb.core.withBot.withBot.c1
  c2 := Comb.core.withBot.withBot.c2
  c3 := Comb.core.withBot.withBot.c3
  c4 := Comb.core.withBot.c4_withBot
  c5 := Comb.core.withBot.withBot.c5 (fun _ => sdBot_bot_right) fun _ => sdBot_bot_left
  c6a := Comb.core.withBot.withBot.c6a
  c6b := Comb.core.withBot.withBot.c6b'
  c6c := Comb.core.withBot.withBot.c6c fun _ => sdBot_bot_right
  c7₀ := Comb.core.withBot.withBot.c7
  c8₀ := c8₀_of_c6a Comb.core.withBot.withBot.c6a Comb.core.withBot.withBot.ord.1
  c8 := Comb.core.withBot.withBot.c8

/-- **C 1 – C 8, sup-prime multistrates and `InfComm` (two sub-figures) do not give the
Proposition b) of 156-4 pp. 78–79**: without finite chains of faces the axiom must be asked for
families. The model `combContree` is ours, the chapter's with a common face added so that C 4
holds. -/
theorem comb_contree : SupPrime (WithBot (WithBot Comb)) ∧ InfComm combContree.sd ∧
    Lemma2P78 combContree.sd ∧ ¬ PropP78b combContree.sd ∧ ¬ RaffInf combContree.sd ∧
    ¬ InfCommFam combContree.sd := by
  have H := Comb.core.withBot.withBot
  have hn : ¬ PropP78b combContree.sd :=
    Comb.noLeast.withBot.not_propP78b Comb.core.withBot
  have ht := missing_axiom_tfae combContree.c1 combContree.c2 combContree.c6a combContree.c6b
    combContree.c6c combContree.c7₀ H.supPrime
  have h2 := two_parts_tfae combContree.c2 combContree.c6a combContree.c6b combContree.c7₀
  exact ⟨H.supPrime, (h2.out 1 2).1 H.raffInf₂, (h2.out 1 3).1 H.raffInf₂, hn,
    fun h => hn ((ht.out 1 3).1 h), fun h => hn ((ht.out 2 3).1 h)⟩

end Infinite

end Literature.GrothendieckMontpellierArchive2612Ch66
