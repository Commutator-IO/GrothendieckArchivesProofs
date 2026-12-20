/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8
public import Mathlib.Tactic.Order
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
import Grothendieck.Attr

/-!
# Folder 156-8, pages 89–101: the magasin of an ordered set

On 1 July 1986 (page 89 of the folder, chapter VIII of *Vers une géométrie des formes*)
Grothendieck attaches a magasin to every ordered set `L`: the points `P_x`, `x ∈ L`, and the
intervals `S_{a,b}`, `a < b` (`Cell L`, defined in `Folder156_8`), with an incidence `≤`, an
interior incidence `≪̊` and an interior disjointness `|∘|` given by explicit formulas (pages 89
and 90). The relations are those of the sets `{x}` and `[a, b]` of `L` when `L` is totally ordered
and *divisible* (densely ordered); for any `L` the formulas are taken as definitions.

## Main results

* `IsMagasin'`: Mag 1′ – Mag 4′, the axioms of page 30 with `≪̊` primitive, as fields named after
  his numbering (Mag 4′ in the form of page 30, for comparable elements).
* `cle`, `cintLe`, `cref`: `≤`, `≪̊` (page 89) and the `≪` that page 91 finds.
  `isMagasin'_cell`: **for every ordered set `L`, Mag 1′ – Mag 4′ hold** (page 91).
  `isMagasin_cell`: Mag 1 – Mag 4 of page 7 hold as well, with `≪`; `intLe_cle_cref_iff`: the
  interior incidence derived from `≪` is that of page 89, and `cref_iff_exists` is `(*)` of page 28.
* Page 91: `cref_iff_subset` (`X ≪ Y ⇔ |X| ⊂ |Y|`), `cref_iff_cintLe_iv`,
  `disjoint_cellInt_of_dis` with `can_disjoint_not_dis` (the converse fails, in the three cases,
  as the page says), `compat_iff` (the margin's NB: `X ≶ Y ⇔ X = Y` or `X |∘| Y`), `isMin_cref_iff`
  (the lieux are the `P_x`), `isMin_cle_iff`, `isMin_cintLe_iff` (the `S_{a,b}` with `]a,b[ = ∅`
  are `≪̊`-minimal too). Page 90: `cellInt_subset_of_cintLe`, and its converse fails,
  `can_cellInt_subset_not_cintLe`.
* Page 92: `magL1_iff` (Mag L 1 iff `L` divisible); **`magL2_iff`, the lemma: Mag L 2 iff
  (i) `L` divisible and (ii) `x ∥ ]a,b[ ⇒ x ≤ a` or `x ≥ b`**, with `iv_of_condII` (part b) of
  the page follows from a), as the second transcription reads). Mag L 1, Mag L 2 (`MagL1`,
  `MagL2`, pages 14–15) are stated after the modernised reading; they are not checked here
  against the transcription of those pages.
* Page 92, the alternative condition (iii), introduced by « ou encore »: as written it is not
  equivalent to Mag L 2 (`anti_magL2_not_condIII`, a two-element antichain, where the intersection
  is over the empty set). Corrected to `CondIII'` (« `a` has a strict majorant »), it follows from
  (i) and (ii) (`condIII'_of_condII`) but does not imply (ii): `threeLines_condIII'_not_magL2`,
  an infinite divisible ordered set built on three copies of `ℚ`. So (iii) is no substitute for
  (ii) in either reading.
* Page 93: **`isFidele_iff`, the lemma: the magasin is faithful iff `L` is totally ordered**,
  by the page's four cases. `magL2_lieux_iff`: the corollary, read as « Mag L 2 with pairwise
  disjoint lieux (quasi-ensembliste) iff `L` totally ordered and divisible ».
* Page 96, **`compat_pairwise_iff`, the proposition**: `F` is formed of mutually compatible
  elements iff `δF` is totally ordered and the elements of `F` are interstitial for `δF`. Proved
  directly for any part `F`, not by induction on the cardinal of a finite `F` as the page says.
* Page 97, **`canonFig_dis_iff`, the lemma**: `F_T ∥ F_{T'}` iff `T < T'` or `T' < T`, for finite
  `T`, `T'`. Page 98, `canonFig_pairwise_dis_iff`, the corollary on families of flags.
* Pages 99–101, **`supp_tilde`, Lemma 1 with Corollaries 1 and 2**: under Hypothesis H,
  `supp°(X̃) = Omb(X)` for every `X` (points: `supp_pt` of `Folder156_8`; intervals: new). The
  inclusion `Omb(X) ⊂ supp°(X̃)` needs no hypothesis (`ombSet_subset_supp_tilde`). Corollary 3:
  `supp_iv`, `ombInt_iv`; Corollary 4: `supp_iv_left`, `supp_iv_right`. The proof is the page's:
  `S_{x,a}` and `S_{b,y}`, given by H, are in the cosupport.

## What differs from the sources

* The modernised reading states the lemma of page 92 without divisibility (« Mag L 2 équivaut à :
  si `x` est comparable et distinct de tout point de `]a,b[`, alors `x ≤ a` ou `x ≥ b` »). This is
  false: on the two-element chain (ii) holds and Mag L 2 fails (`fin2_condII_not_magL2`). Both
  transcriptions put the divisibility (i) into the lemma.
* Page 92, after b): our transcription reads « b) vraisemblablement … (i) L soit div. », largely
  illegible; the second transcription (Book V) reads that b) follows from a). The latter is what
  `iv_of_condII` proves, with divisibility.
* Page 93, the corollary: the property is read « parfait » with doubt in our transcription and
  « ponctuel » in the second one; we formalise it as quasi-ensembliste (Mag L 2 with pairwise
  disjoint lieux). The page says « intérieur commun », the second transcription « raffinement
  interne commun »: same mathematics.
* Page 91, Mag 4: our transcription reads the relation as illegible, the second transcription as
  `X < Y` or `X ≤ Y` with a doubtful index; both forms of Mag 4 are proved.
* Page 89, b) of `≪̊`: both transcriptions read « `x ∈ |X|°` »; it must be `|Y|°`.
* The readings of these pages are machine passes not checked by a human reader.

## Not formalised

* The theorem of page 98: `𝒯 ↦ F_𝒯` is a bijection from the flags of non-empty flags onto the
  finite figures (« indication de la démonstration » only, by connected components).
* The maximality of `F_T` among the compatible parts with `δF = T` (page 96), and the « autre
  présentation » of the margin of page 99 (`2^{n-1}` figures for a flag of `n` elements).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) » (26 June – 4 July 1986), Folder 156-8, pp. 30, 89–101 (transcription
  `transcripts/156-8/batch-02.fr.tex`, `batch-05.fr.tex`, `batch-06.fr.tex`; reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

/-! ## The axioms with interior incidence as primitive (page 30) -/

section Primitive

variable {M : Type*}

/-- Mag 1′ – Mag 4′ of page 30, for an incidence `le`, an interior incidence `intLe` (`≪̊`) and
an interior disjointness `dis`. Mag 4′ is written as on page 30, for comparable elements: a
strict face is interiorly disjoint from what it is a face of (the doubtful « non » before the
conclusion is left out, as in the reading). -/
@[montpellier "156-8, 30"]
structure IsMagasin' (le intLe dis : M → M → Prop) : Prop where
  le_refl : ∀ X, le X X
  le_trans : ∀ X Y Z, le X Y → le Y Z → le X Z
  le_antisymm : ∀ X Y, le X Y → le Y X → X = Y
  intLe_refl : ∀ X, intLe X X
  intLe_trans : ∀ X Y Z, intLe X Y → intLe Y Z → intLe X Z
  intLe_antisymm : ∀ X Y, intLe X Y → intLe Y X → X = Y
  dis_symm : ∀ X Y, dis X Y → dis Y X
  dis_irrefl : ∀ X, ¬ dis X X
  mag2'a : ∀ X Y Y₁ Y₂, intLe X Y₁ → le Y₁ Y → intLe X Y₂ → le Y₂ Y → Y₁ = Y₂
  mag2'b : ∀ X Y X', intLe X Y → le X' X → ∃ Y', le Y' Y ∧ intLe X' Y'
  mag3' : ∀ X Y X' Y', dis X Y → intLe X' X → intLe Y' Y → dis X' Y'
  mag4' : ∀ X Y, le X Y → X ≠ Y → dis X Y

/-- A *lieu* (pages 14 and 31): an element minimal for the refinement `≪`. -/
def IsLieu (ref : M → M → Prop) (x : M) : Prop := ∀ y, ref y x → y = x

/-- Mag L 1 (page 14, as in the reading): every `X` has a lieu in its interior,
`omb(X)° ≠ ∅`. -/
def MagL1 (le ref : M → M → Prop) : Prop :=
  ∀ X, ∃ x, IsLieu ref x ∧ IntLe le ref x X

/-- Mag L 2 (page 14, as in the reading): if every lieu interior to `X` is disjoint from every
lieu interior to `Y`, then `X |∘| Y`. A magasin satisfying it is *strictly divisible*. -/
def MagL2 (le ref dis : M → M → Prop) : Prop :=
  ∀ X Y, (∀ x y, IsLieu ref x → IntLe le ref x X → IsLieu ref y → IntLe le ref y Y → dis x y) →
    dis X Y

/-- Mag L 2 implies Mag L 1, by antireflexivity (page 14, as in the reading). -/
theorem MagL2.magL1 {le ref dis : M → M → Prop} (h : IsMagasin le ref dis)
    (h2 : MagL2 le ref dis) : MagL1 le ref := by
  intro X
  by_contra hX
  push Not at hX
  exact h.dis_irrefl X (h2 X X fun x _ hx hxX _ _ => (hX x hx hxX).elim)

/-- The faithfulness condition `(*)` of page 93: `Omb°(X) ∩ Omb°(Y) = ∅ ⇒ X |∘| Y`, where
`Omb°(X)` is the set of the `Z ≪̊ X`. -/
@[montpellier "156-8, 93"]
def IsFidele (intLe dis : M → M → Prop) : Prop :=
  ∀ X Y, (∀ Z, intLe Z X → ¬ intLe Z Y) → dis X Y

end Primitive

/-! ## The relations of the magasin of an ordered set (pages 89 to 91) -/

section Relations

variable {L : Type*} [PartialOrder L]

/-- The incidence `X ≤ Y` of page 89, 1°): `X = Y`, or `X = P_x`, `Y = S_{a,b}` with `x = a`
or `x = b`. -/
@[montpellier "156-8, 89"]
def cle : Cell L → Cell L → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr s => x = s.val.1 ∨ x = s.val.2
  | .inr _, .inl _ => False
  | .inr s, .inr t => s = t

/-- The interior incidence `X ≪̊ Y` of page 89, 2°): a) `x = y`; b) `a < x < b`;
c) `a' ≤ a < b ≤ b'`. -/
@[montpellier "156-8, 89"]
def cintLe : Cell L → Cell L → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr s => s.val.1 < x ∧ x < s.val.2
  | .inr _, .inl _ => False
  | .inr s, .inr t => t.val.1 ≤ s.val.1 ∧ s.val.2 ≤ t.val.2

/-- The refinement `X ≪ Y` that page 91 finds: `x = y`; `a ≤ x ≤ b`; `a' ≤ a < b ≤ b'`. -/
@[montpellier "156-8, 91"]
def cref : Cell L → Cell L → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr s => s.val.1 ≤ x ∧ x ≤ s.val.2
  | .inr _, .inl _ => False
  | .inr s, .inr t => t.val.1 ≤ s.val.1 ∧ s.val.2 ≤ t.val.2

theorem cle_pt_iff {x : L} {Y : Cell L} : cle (pt x) Y ↔ Y = pt x ∨ ∃ s, Y = .inr s ∧
    (x = s.val.1 ∨ x = s.val.2) := by
  rcases Y with y | s <;> simp [cle, eq_comm]

/-- Case analysis on cells: unfold the relations, then close by order reasoning. -/
local macro "cell_tac" : tactic => `(tactic| (
  simp only [cle, cref, cintLe, dis, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq,
    Prod.mk.injEq, reduceCtorEq] at * <;>
  aesop (add unsafe 50% tactic (by order))))

/-- The interior incidence derived from `≤` and the `≪` of page 91 by the definition of page 7
is the `≪̊` of page 89: the two forms of the magasin of `L` are the same magasin. -/
theorem intLe_cle_cref_iff {X Y : Cell L} : IntLe cle cref X Y ↔ cintLe X Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · refine ⟨fun h => h.1, fun h => ⟨h, fun Z hZ _ => ?_⟩⟩
    rcases Z with z | t
    · simp only [cle] at hZ
      rw [hZ]
    · exact hZ.elim
  · simp only [IntLe, cref, cintLe]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨lt_of_le_of_ne h1 fun he => ?_, lt_of_le_of_ne h2 fun he => ?_⟩
      · have := h3 (pt c) (Or.inl rfl) he.symm
        simp at this
      · have := h3 (pt d) (Or.inr rfl) he
        simp at this
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1.le, h2.le⟩, fun Z hZ hxZ => ?_⟩
      rcases Z with z | t
      · simp only [cle] at hZ
        rcases hZ with h | h
        · exact (h1.ne (h ▸ (show x = z from hxZ)).symm).elim
        · exact (h2.ne (h ▸ (show x = z from hxZ))).elim
      · simp only [cle] at hZ
        rw [hZ]
  · simp [IntLe, cref, cintLe]
  · simp only [IntLe, cintLe]
    refine ⟨fun h => h.1, fun h => ⟨h, fun Z hZ hr => ?_⟩⟩
    rcases Z with z | t
    · exact hr.elim
    · simp only [cle] at hZ
      rw [hZ]

/-- Page 28, `(*)`, in the magasin of `L`: `X ≪ Y` iff `X ≪̊ Y' ≤ Y` for some `Y'`. -/
theorem cref_iff_exists {X Y : Cell L} : cref X Y ↔ ∃ Y', cintLe X Y' ∧ cle Y' Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · constructor
    · intro h
      exact ⟨pt y, h, rfl⟩
    · rintro ⟨Y' | t, h1, h2⟩
      · simp only [cintLe, cle] at h1 h2
        exact h1.trans h2
      · exact h2.elim
  · simp only [cref]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | h1
      · exact ⟨pt c, rfl, Or.inl rfl⟩
      rcases eq_or_lt_of_le h2 with rfl | h2
      · exact ⟨pt x, rfl, Or.inr rfl⟩
      exact ⟨iv c d hcd, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨Y' | t, h1, h2⟩
      · simp only [cintLe, cle] at h1 h2
        subst h1
        rcases h2 with rfl | rfl
        · exact ⟨le_rfl, hcd.le⟩
        · exact ⟨hcd.le, le_rfl⟩
      · simp only [cintLe, cle] at h1 h2
        subst h2
        exact ⟨h1.1.le, h1.2.le⟩
  · simp only [cref, false_iff, not_exists, not_and]
    rintro (Y' | t) h1 h2
    · exact h1
    · exact h2
  · simp only [cref]
    constructor
    · intro h
      exact ⟨iv c d hcd, h, rfl⟩
    · rintro ⟨Y' | t, h1, h2⟩
      · exact h1.elim
      · simp only [cle] at h2
        subst h2
        exact h1

/-- **Page 91, the magasin of `L` in the form of page 30**: for every ordered set `L`,
`(𝓜, ≤, ≪̊, |∘|)` satisfies Mag 1′ – Mag 4′. -/
@[montpellier "156-8, 91"]
theorem isMagasin'_cell : IsMagasin' (cle (L := L)) cintLe dis where
  le_refl X := by rcases X with x | s <;> simp [cle]
  le_trans X Y Z h1 h2 := by
    rcases Y with y | t
    · rcases Z with z | u
      · exact (show y = z from h2) ▸ h1
      · rcases X with x | s
        · exact (show x = y from h1) ▸ h2
        · exact h1.elim
    · rcases Z with z | u
      · exact h2.elim
      · exact (show t = u from h2) ▸ h1
  le_antisymm X Y h1 h2 := by
    rcases X with x | s <;> rcases Y with y | t
    · exact congrArg Sum.inl (show x = y from h1)
    · exact h2.elim
    · exact h1.elim
    · exact congrArg Sum.inr (show s = t from h1)
  intLe_refl X := by rcases X with x | s <;> simp [cintLe]
  intLe_trans X Y Z := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      rcases Z with z | ⟨⟨e, f⟩, hef⟩ <;> cell_tac
  intLe_antisymm X Y := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;> cell_tac
  dis_symm _ _ := dis_symm
  dis_irrefl := dis_irrefl
  mag2'a X Y Y₁ Y₂ := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      rcases Y₁ with y₁ | ⟨⟨e, f⟩, hef⟩ <;> rcases Y₂ with y₂ | ⟨⟨g, h⟩, hgh⟩ <;> cell_tac
  mag2'b X Y X' := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
    · rintro h hX'
      rcases X' with x' | t
      · simp only [cle, cintLe] at h hX'
        exact ⟨pt y, rfl, hX'.trans h⟩
      · exact hX'.elim
    · rintro h hX'
      rcases X' with x' | t
      · simp only [cle] at hX'
        subst hX'
        exact ⟨iv c d hcd, rfl, h⟩
      · exact hX'.elim
    · rintro h
      exact h.elim
    · rintro ⟨h1, h2⟩ hX'
      change c ≤ a at h1
      change b ≤ d at h2
      rcases X' with x' | t
      · change x' = a ∨ x' = b at hX'
        rcases hX' with rfl | rfl
        · rcases eq_or_lt_of_le h1 with rfl | h1
          · exact ⟨pt c, Or.inl rfl, rfl⟩
          · exact ⟨iv c d hcd, rfl, h1, hab.trans_le h2⟩
        · rcases eq_or_lt_of_le h2 with rfl | h2
          · exact ⟨pt x', Or.inr rfl, rfl⟩
          · exact ⟨iv c d hcd, rfl, h1.trans_lt hab, h2⟩
      · simp only [cle] at hX'
        subst hX'
        exact ⟨iv c d hcd, rfl, h1, h2⟩
  mag3' X Y X' Y' := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      rcases X' with x' | ⟨⟨e, f⟩, hef⟩ <;> rcases Y' with y' | ⟨⟨g, h⟩, hgh⟩ <;> cell_tac
  mag4' X Y := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;> cell_tac

theorem cref_of_cintLe {X Y : Cell L} (h : cintLe X Y) : cref X Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;> cell_tac

/-- **The magasin of `L` in the form of page 7**: with the refinement `≪` that page 91 finds,
`(𝓜, ≤, ≪, |∘|)` satisfies Mag 1 – Mag 4 of page 7 (`IsMagasin`, with Mag 4 for two faces of a
same `X`), for every ordered set `L`. Page 91 checks the form of page 30; this is the other. -/
theorem isMagasin_cell : IsMagasin (cle (L := L)) cref dis where
  le_refl := isMagasin'_cell.le_refl
  le_trans := isMagasin'_cell.le_trans
  le_antisymm := isMagasin'_cell.le_antisymm
  ref_refl X := by rcases X with x | s <;> simp [cref]
  ref_trans X Y Z := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      rcases Z with z | ⟨⟨e, f⟩, hef⟩ <;> cell_tac
  ref_antisymm X Y := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;> cell_tac
  le_ref X Y := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;> cell_tac
  mag2 X Y h := by
    obtain ⟨Y', h1, h2⟩ := cref_iff_exists.1 h
    refine ⟨Y', h2, cref_of_cintLe h1, fun W hW hXW => ?_⟩
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      rcases Y' with y' | ⟨⟨e, f⟩, hef⟩ <;> rcases W with w | ⟨⟨g, k⟩, hgk⟩ <;> cell_tac
  dis_symm _ _ := dis_symm
  dis_irrefl := dis_irrefl
  mag3 X Y X' Y' h h1 h2 :=
    isMagasin'_cell.mag3' X Y X' Y' h (intLe_cle_cref_iff.1 h1) (intLe_cle_cref_iff.1 h2)
  mag4 X Y Z := by
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
      rcases Z with z | ⟨⟨e, f⟩, hef⟩ <;> cell_tac

/-- The support `|X|` of page 89: `{x}` for `P_x`, `[a, b]` for `S_{a,b}`. -/
def cellSet : Cell L → Set L
  | .inl x => {x}
  | .inr s => Set.Icc s.val.1 s.val.2

/-- The interior `|X|°` of page 90: `{x}` for `P_x`, `]a, b[` for `S_{a,b}`. -/
def cellInt : Cell L → Set L
  | .inl x => {x}
  | .inr s => Set.Ioo s.val.1 s.val.2

/-- Page 91: `X ≪ Y ⇔ |X| ⊂ |Y|`. -/
@[montpellier "156-8, 91"]
theorem cref_iff_subset {X Y : Cell L} : cref X Y ↔ cellSet X ⊆ cellSet Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · simp [cref, cellSet]
  · simp [cref, cellSet]
  · simp only [cref, cellSet, false_iff]
    intro h
    have h1 := h (Set.left_mem_Icc.2 hab.le)
    have h2 := h (Set.right_mem_Icc.2 hab.le)
    simp only [Set.mem_singleton_iff] at h1 h2
    exact hab.ne (h1.trans h2.symm)
  · simp only [cref, cellSet]
    rw [Set.Icc_subset_Icc_iff hab.le]

/-- Page 91: between intervals, `≪` and `≪̊` coincide. -/
@[montpellier "156-8, 91"]
theorem cref_iff_cintLe_iv {s t : {p : L × L // p.1 < p.2}} :
    cref (.inr s : Cell L) (.inr t) ↔ cintLe (.inr s : Cell L) (.inr t) := Iff.rfl

/-- Page 90: `S_{a,b} ≪̊ S_{a',b'}` gives `|S_{a,b}|° ⊂ |S_{a',b'}|°`. -/
@[montpellier "156-8, 90"]
theorem cellInt_subset_of_cintLe {X Y : Cell L} (h : cintLe X Y) : cellInt X ⊆ cellInt Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · simp only [cintLe] at h
    simp [cellInt, h]
  · simpa [cellInt, cintLe] using h
  · exact h.elim
  · exact Set.Ioo_subset_Ioo h.1 h.2

/-- Page 91: interior disjointness implies that the interiors `|X|°`, `|Y|°` are disjoint. -/
@[montpellier "156-8, 91"]
theorem disjoint_cellInt_of_dis {X Y : Cell L} (h : dis X Y) :
    Disjoint (cellInt X) (cellInt Y) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
    simp only [cellInt, Set.mem_singleton_iff, Set.mem_Ioo] at hz hz' <;> cell_tac

/-- The NB in the margin of page 91: `X ≶ Y ⇔ X = Y` or `X |∘| Y` (« très spécial »). -/
@[montpellier "156-8, 91"]
theorem compat_iff {X Y : Cell L} : Compat cle dis X Y ↔ X = Y ∨ dis X Y := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases he : X = Y
    · exact Or.inl he
    · exact Or.inr (dis_of_compat isMagasin_cell he h)
  rintro (rfl | h)
  · exact compat_refl X
  intro X' Y' h1 h2 h3 h4
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
    rcases X' with x' | ⟨⟨e, f⟩, hef⟩ <;> rcases Y' with y' | ⟨⟨g, k⟩, hgk⟩ <;> cell_tac

/-- Page 91: the lieux, the elements minimal for `≪`, are the points `P_x`. -/
@[montpellier "156-8, 91"]
theorem isMin_cref_iff {X : Cell L} : (∀ Z, cref Z X → Z = X) ↔ ∃ x, X = pt x := by
  constructor
  · intro h
    rcases X with x | ⟨⟨a, b⟩, hab⟩
    · exact ⟨x, rfl⟩
    · have := h (pt a) ⟨le_rfl, hab.le⟩
      simp at this
  · rintro ⟨x, rfl⟩ Z hZ
    rcases Z with z | t
    · exact congrArg Sum.inl (show z = x from hZ)
    · exact hZ.elim

/-- Page 91: the points are the only elements minimal for `≤`. -/
@[montpellier "156-8, 91"]
theorem isMin_cle_iff {X : Cell L} : (∀ Z, cle Z X → Z = X) ↔ ∃ x, X = pt x := by
  constructor
  · intro h
    rcases X with x | ⟨⟨a, b⟩, hab⟩
    · exact ⟨x, rfl⟩
    · have := h (pt a) (Or.inl rfl)
      simp at this
  · rintro ⟨x, rfl⟩ Z hZ
    rcases Z with z | t
    · exact congrArg Sum.inl (show z = x from hZ)
    · exact hZ.elim

/-- Page 91: the elements minimal for `≪̊` are the points and the `S_{a,b}` with `]a, b[ = ∅`. -/
@[montpellier "156-8, 91"]
theorem isMin_cintLe_iff {X : Cell L} : (∀ Z, cintLe Z X → Z = X) ↔
    (∃ x, X = pt x) ∨ ∃ s : {p : L × L // p.1 < p.2}, X = .inr s ∧
      ∀ z, ¬ (s.val.1 < z ∧ z < s.val.2) := by
  constructor
  · intro h
    rcases X with x | s
    · exact Or.inl ⟨x, rfl⟩
    · refine Or.inr ⟨s, rfl, fun z hz => ?_⟩
      have := h (pt z) hz
      simp at this
  · rintro (⟨x, rfl⟩ | ⟨⟨⟨a, b⟩, hab⟩, rfl, hs⟩) Z hZ
    · rcases Z with z | t
      · exact congrArg Sum.inl (show z = x from hZ)
      · exact hZ.elim
    · rcases Z with z | ⟨⟨c, d⟩, hcd⟩
      · exact (hs z hZ).elim
      · obtain ⟨h1, h2⟩ : a ≤ c ∧ d ≤ b := hZ
        have hc : c = a := by
          by_contra hne
          exact hs c ⟨lt_of_le_of_ne h1 (Ne.symm hne), hcd.trans_le h2⟩
        have hd : d = b := by
          by_contra hne
          exact hs d ⟨h1.trans_lt hcd, lt_of_le_of_ne h2 hne⟩
        subst hc hd
        rfl

/-- The ordered set `L` is *divisible* (page 89): `a < b` implies `]a, b[ ≠ ∅`. This is
Mathlib's `DenselyOrdered`. -/
@[montpellier "156-8, 89"]
def Divisible (L : Type*) [PartialOrder L] : Prop := ∀ a b : L, a < b → ∃ x, a < x ∧ x < b

theorem divisible_iff_denselyOrdered : Divisible L ↔ DenselyOrdered L :=
  ⟨fun h => ⟨h⟩, fun h => h.dense⟩

/-- `L` is totally ordered. -/
def IsTotalOrder (L : Type*) [PartialOrder L] : Prop := ∀ a b : L, a ≤ b ∨ b ≤ a

/-- Condition (ii) of the lemma of page 92: if `x` is comparable with, and distinct from, every
point of `]a, b[` (`x ∥ ]a, b[`), then `x ≤ a` or `x ≥ b`. -/
@[montpellier "156-8, 92"]
def CondII (L : Type*) [PartialOrder L] : Prop :=
  ∀ x a b : L, a < b → (∀ y, a < y → y < b → x < y ∨ y < x) → x ≤ a ∨ b ≤ x

theorem isLieu_cref_iff {X : Cell L} : IsLieu cref X ↔ ∃ x, X = pt x := isMin_cref_iff

/-- The lieux interior to `X` are the `P_x` with `x ∈ |X|°`. -/
theorem lieu_intLe_iff {X Z : Cell L} :
    IsLieu cref Z ∧ IntLe cle cref Z X ↔ ∃ x, Z = pt x ∧ x ∈ cellInt X := by
  rw [isLieu_cref_iff, intLe_cle_cref_iff]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    refine ⟨x, rfl, ?_⟩
    rcases X with y | ⟨⟨a, b⟩, hab⟩
    · exact (show x = y from h)
    · exact h
  · rintro ⟨x, rfl, h⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rcases X with y | ⟨⟨a, b⟩, hab⟩
    · exact (show x = y from h)
    · exact h

/-- **Page 92**: in the magasin of `L`, Mag L 1 is the divisibility of `L`. -/
@[montpellier "156-8, 92"]
theorem magL1_iff : MagL1 (cle (L := L)) cref ↔ Divisible L := by
  constructor
  · intro h a b hab
    obtain ⟨Z, hZ⟩ := h (iv a b hab)
    obtain ⟨x, -, hx⟩ := lieu_intLe_iff.1 hZ
    exact ⟨x, hx⟩
  · intro h X
    rcases X with x | ⟨⟨a, b⟩, hab⟩
    · exact ⟨pt x, lieu_intLe_iff.2 ⟨x, rfl, rfl⟩⟩
    · obtain ⟨x, hx⟩ := h a b hab
      exact ⟨pt x, lieu_intLe_iff.2 ⟨x, rfl, hx⟩⟩

/-- Mag L 2 of the magasin of `L`, read on `L`: if every point of `|X|°` is comparable with, and
distinct from, every point of `|Y|°`, then `X |∘| Y`. -/
theorem magL2_iff_cellInt : MagL2 (cle (L := L)) cref dis ↔
    ∀ X Y : Cell L, (∀ x ∈ cellInt X, ∀ y ∈ cellInt Y, x < y ∨ y < x) → dis X Y := by
  constructor
  · intro h X Y hXY
    refine h X Y fun Z W hZ hZX hW hWY => ?_
    obtain ⟨x, rfl, hx⟩ := lieu_intLe_iff.1 ⟨hZ, hZX⟩
    obtain ⟨y, rfl, hy⟩ := lieu_intLe_iff.1 ⟨hW, hWY⟩
    exact hXY x hx y hy
  · intro h X Y hXY
    exact h X Y fun x hx y hy => hXY (pt x) (pt y) (isLieu_cref_iff.2 ⟨x, rfl⟩)
      (lieu_intLe_iff.2 ⟨x, rfl, hx⟩).2 (isLieu_cref_iff.2 ⟨y, rfl⟩)
      (lieu_intLe_iff.2 ⟨y, rfl, hy⟩).2

/-- Page 92, b) follows from a): for divisible `L` satisfying (ii), `]a, b[ ∥ ]a', b'[`
implies `b ≤ a'` or `b' ≤ a`. -/
theorem iv_of_condII (hd : Divisible L) (h2 : CondII L) {a b a' b' : L} (hab : a < b)
    (hab' : a' < b') (h : ∀ y, a < y → y < b → ∀ y', a' < y' → y' < b' → y < y' ∨ y' < y) :
    b ≤ a' ∨ b' ≤ a := by
  have hy : ∀ y, a < y → y < b → y ≤ a' ∨ b' ≤ y := fun y h1 h2' =>
    h2 y a' b' hab' fun y' h3 h4 => h y h1 h2' y' h3 h4
  obtain ⟨y₀, hy₀, hy₀'⟩ := hd a b hab
  by_cases hA : ∀ y, a < y → y < b → y ≤ a'
  · -- every point of `]a, b[` lies below `a'`
    have hlt : ∀ y, a < y → y < b → y < a' := by
      intro y h1 h3
      refine lt_of_le_of_ne (hA y h1 h3) fun he => ?_
      subst he
      obtain ⟨w, hw, hw'⟩ := hd y b h3
      exact lt_irrefl _ (hw.trans_le (hA w (h1.trans hw) hw'))
    rcases h2 a' a b hab fun y h1 h3 => Or.inr (hlt y h1 h3) with h4 | h4
    · exact (lt_irrefl _ (hy₀.trans_le ((hA y₀ hy₀ hy₀').trans h4))).elim
    · exact Or.inl h4
  push Not at hA
  obtain ⟨z₂, hz₂, hz₂', hz₂a⟩ := hA
  have hb'z₂ : b' ≤ z₂ := (hy z₂ hz₂ hz₂').resolve_left hz₂a
  by_cases hB : ∀ y, a < y → y < b → b' ≤ y
  · have hgt : ∀ y, a < y → y < b → b' < y := by
      intro y h1 h3
      refine lt_of_le_of_ne (hB y h1 h3) fun he => ?_
      subst he
      obtain ⟨w, hw, hw'⟩ := hd a b' h1
      exact lt_irrefl _ (hw'.trans_le (hB w hw (hw'.trans h3)))
    rcases h2 b' a b hab fun y h1 h3 => Or.inl (hgt y h1 h3) with h4 | h4
    · exact Or.inr h4
    · exact (lt_irrefl _ (hy₀'.trans_le (h4.trans (hB y₀ hy₀ hy₀')))).elim
  push Not at hB
  obtain ⟨z₁, hz₁, hz₁', hz₁b⟩ := hB
  have hz₁a' : z₁ ≤ a' := (hy z₁ hz₁ hz₁').resolve_right hz₁b
  obtain ⟨w, hw, hw'⟩ := hd a' b' hab'
  have := h w ((hz₁.trans_le hz₁a').trans hw) ((hw'.trans_le hb'z₂).trans hz₂') w hw hw'
  rcases this with h5 | h5 <;> exact absurd h5 (lt_irrefl w)

/-- **Lemma of page 92**, as in the second transcription (Book V): Mag L 2 holds iff (i) `L` is
divisible and (ii) `x ∥ ]a, b[` implies `x ≤ a` or `x ≥ b`. -/
@[montpellier "156-8, 92"]
theorem magL2_iff : MagL2 (cle (L := L)) cref dis ↔ Divisible L ∧ CondII L := by
  constructor
  · intro h
    refine ⟨magL1_iff.1 (h.magL1 isMagasin_cell), fun x a b hab hx => ?_⟩
    exact magL2_iff_cellInt.1 h (pt x) (iv a b hab) fun z hz y hy => by
      rw [show z = x from hz]
      exact hx y hy.1 hy.2
  · rintro ⟨hd, h2⟩
    rw [magL2_iff_cellInt]
    intro X Y hXY
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
    · exact hXY x rfl y rfl
    · exact h2 x c d hcd fun z h1 h3 => hXY x rfl z ⟨h1, h3⟩
    · exact h2 y a b hab fun z h1 h3 => (hXY z ⟨h1, h3⟩ y rfl).symm
    · exact iv_of_condII hd h2 hab hcd fun y h1 h3 y' h4 h5 => hXY y ⟨h1, h3⟩ y' ⟨h4, h5⟩

/-- On a totally ordered set, condition (ii) of page 92 always holds. -/
theorem condII_of_total (ht : IsTotalOrder L) : CondII L := by
  intro x a b hab hx
  by_contra h
  push Not at h
  have h1 : a < x := lt_of_le_of_ne ((ht a x).resolve_right h.1) fun he => h.1 he.ge
  have h3 : x < b := lt_of_le_of_ne ((ht x b).resolve_right h.2) fun he => h.2 he.ge
  rcases hx x h1 h3 with h4 | h4 <;> exact lt_irrefl x h4

/-- **Lemma of page 93**: the magasin of `L` is faithful iff `L` is totally ordered. -/
@[montpellier "156-8, 93"]
theorem isFidele_iff : IsFidele (cintLe (L := L)) dis ↔ IsTotalOrder L := by
  constructor
  · intro h x y
    by_cases he : x = y
    · exact Or.inl he.le
    have := h (pt x) (pt y) fun Z hZx hZy => by
      rcases Z with z | t
      · exact he ((show z = x from hZx).symm.trans hZy)
      · exact hZx.elim
    rcases this with h1 | h1
    · exact Or.inl h1.le
    · exact Or.inr h1.le
  · intro ht X Y h
    have key : ∀ x a b : L, a < b → ¬ (a < x ∧ x < b) → x ≤ a ∨ b ≤ x := by
      intro x a b hab hx
      by_contra hn
      simp only [not_or] at hn
      exact hx ⟨lt_of_le_of_ne ((ht a x).resolve_right hn.1) fun he => hn.1 he.ge,
        lt_of_le_of_ne ((ht x b).resolve_right hn.2) fun he => hn.2 he.ge⟩
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
    · have hne : x ≠ y := fun he => h (pt x) rfl he
      rcases ht x y with h1 | h1
      · exact Or.inl (lt_of_le_of_ne h1 hne)
      · exact Or.inr (lt_of_le_of_ne h1 hne.symm)
    · exact key x c d hcd (h (pt x) rfl)
    · exact key y a b hab fun h' => h (pt y) h' rfl
    · by_contra hn
      simp only [dis, not_or] at hn
      have h1 : c < b := lt_of_le_of_ne ((ht c b).resolve_right hn.1) fun he => hn.1 he.ge
      have h2 : a < d := lt_of_le_of_ne ((ht a d).resolve_right hn.2) fun he => hn.2 he.ge
      rcases ht a c with hac | hac <;> rcases ht b d with hbd | hbd
      · exact h (iv c b h1) ⟨hac, le_rfl⟩ ⟨le_rfl, hbd⟩
      · exact h (iv c d hcd) ⟨hac, hbd⟩ ⟨le_rfl, le_rfl⟩
      · exact h (iv a b hab) ⟨le_rfl, le_rfl⟩ ⟨hac, hbd⟩
      · exact h (iv a d h2) ⟨le_rfl, hbd⟩ ⟨hac, le_rfl⟩

/-- **Corollary of page 93**, in our reading: the magasin of `L` is strictly divisible
(Mag L 2) with pairwise disjoint lieux — quasi-ensembliste, page 16 — iff `L` is totally
ordered and divisible. The page's word for this property is doubtful (« parfait » in our
transcription, « ponctuel » in the second one, Book V). -/
theorem magL2_lieux_iff :
    (MagL2 (cle (L := L)) cref dis ∧ ∀ x y : L, x ≠ y → dis (pt x) (pt y)) ↔
      IsTotalOrder L ∧ Divisible L := by
  constructor
  · rintro ⟨h2, hl⟩
    refine ⟨fun x y => ?_, (magL2_iff.1 h2).1⟩
    by_cases he : x = y
    · exact Or.inl he.le
    rcases hl x y he with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  · rintro ⟨ht, hd⟩
    refine ⟨magL2_iff.2 ⟨hd, condII_of_total ht⟩, fun x y he => ?_⟩
    rcases ht x y with h | h
    · exact Or.inl (lt_of_le_of_ne h he)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm he))

/-- Condition (iii) of page 92, literally: a) for `a` not a greatest element,
`⋂_{c > a} L_{≤ c} = L_{≤ a}`; b) the dual statement. Only `⊆` is a condition. -/
@[montpellier "156-8, 92"]
def CondIII (L : Type*) [PartialOrder L] : Prop :=
  (∀ a : L, ¬ (∀ x, x ≤ a) → ∀ x, (∀ c, a < c → x ≤ c) → x ≤ a) ∧
    (∀ b : L, ¬ (∀ x, b ≤ x) → ∀ x, (∀ c, c < b → c ≤ x) → b ≤ x)

/-- Condition (iii) corrected: « `a` not a greatest element » replaced by « `a` has a strict
majorant » (and dually), so that the intersection is never empty. -/
def CondIII' (L : Type*) [PartialOrder L] : Prop :=
  (∀ a : L, (∃ c, a < c) → ∀ x, (∀ c, a < c → x ≤ c) → x ≤ a) ∧
    (∀ b : L, (∃ c, c < b) → ∀ x, (∀ c, c < b → c ≤ x) → b ≤ x)

/-- For divisible `L`, condition (ii) of page 92 implies the corrected condition (iii). -/
theorem condIII'_of_condII (hd : Divisible L) (h2 : CondII L) : CondIII' L := by
  constructor
  · rintro a ⟨c₀, hc₀⟩ x hx
    obtain ⟨y₀, hy₀, hy₀'⟩ := hd a c₀ hc₀
    have hlt : ∀ y, a < y → y < c₀ → x < y := by
      intro y h1 _
      refine lt_of_le_of_ne (hx y h1) fun he => ?_
      subst he
      obtain ⟨w, hw, hw'⟩ := hd a x h1
      exact lt_irrefl _ (hw'.trans_le (hx w hw))
    rcases h2 x a c₀ hc₀ fun y h1 h3 => Or.inl (hlt y h1 h3) with h | h
    · exact h
    · exact (lt_irrefl _ (hy₀'.trans_le (h.trans (hx y₀ hy₀)))).elim
  · rintro b ⟨c₀, hc₀⟩ x hx
    obtain ⟨y₀, hy₀, hy₀'⟩ := hd c₀ b hc₀
    have hlt : ∀ y, c₀ < y → y < b → y < x := by
      intro y _ h3
      refine lt_of_le_of_ne (hx y h3) fun he => ?_
      subst he
      obtain ⟨w, hw, hw'⟩ := hd y b h3
      exact lt_irrefl _ (hw.trans_le (hx w hw'))
    rcases h2 x c₀ b hc₀ fun y h1 h3 => Or.inr (hlt y h1 h3) with h | h
    · exact (lt_irrefl _ (hy₀.trans_le ((hx y₀ hy₀').trans h))).elim
    · exact h

/-- The lowest vertex of a cell. -/
def lo : Cell L → L
  | .inl x => x
  | .inr s => s.val.1

/-- The highest vertex of a cell. -/
def hi : Cell L → L
  | .inl x => x
  | .inr s => s.val.2

theorem lo_le_hi (X : Cell L) : lo X ≤ hi X := by
  rcases X with x | ⟨⟨c, d⟩, hcd⟩
  · exact le_rfl
  · exact hcd.le

/-! ### Compatible parts and interstitial cells (pages 94 to 96) -/

/-- `δX` (page 95): `{x}` for `P_x`, `{a, b}` for `S_{a,b}`. -/
@[montpellier "156-8, 95"]
def verts : Cell L → Set L
  | .inl x => {x}
  | .inr s => {s.val.1, s.val.2}

/-- `δF = ⋃_{X ∈ F} δX` (page 96). -/
@[montpellier "156-8, 96"]
def deltaF (F : Set (Cell L)) : Set L := ⋃ X ∈ F, verts X

/-- `X` is *interstitial* for `T` (page 95): a lieu `P_t`, `t ∈ T`, or a segment `S_{a,b}` with
`a, b ∈ T` and no point of `T` strictly between them. -/
@[montpellier "156-8, 95"]
def Interstitial (T : Set L) : Cell L → Prop
  | .inl x => x ∈ T
  | .inr s => s.val.1 ∈ T ∧ s.val.2 ∈ T ∧ ∀ t ∈ T, ¬ (s.val.1 < t ∧ t < s.val.2)

theorem mem_verts_lo_hi {X : Cell L} {u : L} (hu : u ∈ verts X) : u = lo X ∨ u = hi X := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact Or.inl hu
  · exact hu

theorem lo_mem_verts (X : Cell L) : lo X ∈ verts X := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact rfl
  · exact Or.inl rfl

theorem hi_mem_verts (X : Cell L) : hi X ∈ verts X := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact rfl
  · exact Or.inr rfl

/-- Two vertices of equal or interiorly disjoint cells are comparable. -/
theorem comparable_of_eq_or_dis {X Y : Cell L} (h : X = Y ∨ dis X Y) {u v : L}
    (hu : u ∈ verts X) (hv : v ∈ verts Y) : u ≤ v ∨ v ≤ u := by
  rcases h with rfl | h
  · rcases mem_verts_lo_hi hu with rfl | rfl <;> rcases mem_verts_lo_hi hv with rfl | rfl <;>
      first
      | exact Or.inl le_rfl
      | exact Or.inl (lo_le_hi _)
      | exact Or.inr (lo_le_hi _)
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;>
    simp only [verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv <;> cell_tac

/-- A point strictly inside an interval is a vertex of no cell equal to it or interiorly
disjoint from it. -/
theorem not_between_of_eq_or_dis {a b : L} {hab : a < b} {Y : Cell L}
    (h : iv a b hab = Y ∨ dis (iv a b hab) Y) {t : L} (ht : t ∈ verts Y) :
    ¬ (a < t ∧ t < b) := by
  rcases h with rfl | h
  · rintro ⟨h1, h2⟩
    rcases ht with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  rcases Y with y | ⟨⟨c, d⟩, hcd⟩ <;> simp only [verts, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ht <;> cell_tac

theorem eq_or_dis_pt_iv {x a b : L} (hab : a < b) (hxa : x ≤ a ∨ a ≤ x) (hxb : x ≤ b ∨ b ≤ x)
    (hx : ¬ (a < x ∧ x < b)) : dis (pt x) (iv a b hab) := by
  change x ≤ a ∨ b ≤ x
  rcases hxa with h | h
  · exact Or.inl h
  rcases eq_or_lt_of_le h with rfl | h
  · exact Or.inl le_rfl
  rcases hxb with h' | h'
  · rcases eq_or_lt_of_le h' with rfl | h'
    · exact Or.inr le_rfl
    · exact (hx ⟨h, h'⟩).elim
  · exact Or.inr h'

theorem eq_or_dis_iv_iv {a b c d : L} (hab : a < b) (hcd : c < d) (hac : a ≤ c ∨ c ≤ a)
    (hbd : b ≤ d ∨ d ≤ b) (hbc : b ≤ c ∨ c ≤ b) (had : a ≤ d ∨ d ≤ a)
    (hc : ¬ (a < c ∧ c < b)) (hd : ¬ (a < d ∧ d < b)) (ha : ¬ (c < a ∧ a < d))
    (hb : ¬ (c < b ∧ b < d)) : iv a b hab = iv c d hcd ∨ dis (iv a b hab) (iv c d hcd) := by
  change _ ∨ (b ≤ c ∨ d ≤ a)
  rcases hac with hac | hac
  · rcases eq_or_lt_of_le hac with rfl | hac
    · rcases hbd with hbd | hbd
      · rcases eq_or_lt_of_le hbd with rfl | hbd
        · exact Or.inl rfl
        · exact (hb ⟨hab, hbd⟩).elim
      · rcases eq_or_lt_of_le hbd with rfl | hbd
        · exact Or.inl rfl
        · exact (hd ⟨hcd, hbd⟩).elim
    · rcases hbc with hbc | hbc
      · exact Or.inr (Or.inl hbc)
      · rcases eq_or_lt_of_le hbc with rfl | hbc
        · exact Or.inr (Or.inl le_rfl)
        · exact (hc ⟨hac, hbc⟩).elim
  · rcases eq_or_lt_of_le hac with rfl | hac
    · rcases hbd with hbd | hbd
      · rcases eq_or_lt_of_le hbd with rfl | hbd
        · exact Or.inl rfl
        · exact (hb ⟨hab, hbd⟩).elim
      · rcases eq_or_lt_of_le hbd with rfl | hbd
        · exact Or.inl rfl
        · exact (hd ⟨hcd, hbd⟩).elim
    · rcases had with had | had
      · rcases eq_or_lt_of_le had with rfl | had
        · exact Or.inr (Or.inr le_rfl)
        · exact (ha ⟨hac, had⟩).elim
      · exact Or.inr (Or.inr had)

/-- **Proposition of page 96**: a part `F` of `𝓜` is formed of mutually compatible elements iff
(i) `δF` is totally ordered (a flag, when `F` is finite) and (ii) the elements of `F` are
interstitial for `δF`. The page states it for `F` finite and non-empty, and proves it by
induction on the cardinal; the proof here is direct, and needs neither hypothesis. -/
@[montpellier "156-8, 96"]
theorem compat_pairwise_iff (F : Set (Cell L)) :
    (∀ X ∈ F, ∀ Y ∈ F, Compat cle dis X Y) ↔
      IsChain (· ≤ ·) (deltaF F) ∧ ∀ X ∈ F, Interstitial (deltaF F) X := by
  simp only [compat_iff]
  constructor
  · intro h
    refine ⟨fun u hu v hv _ => ?_, fun X hX => ?_⟩
    · simp only [deltaF, Set.mem_iUnion] at hu hv
      obtain ⟨X, hX, hu⟩ := hu
      obtain ⟨Y, hY, hv⟩ := hv
      exact comparable_of_eq_or_dis (h X hX Y hY) hu hv
    · have hv : ∀ u ∈ verts X, u ∈ deltaF F := fun u hu => by
        simp only [deltaF, Set.mem_iUnion]
        exact ⟨X, hX, hu⟩
      rcases X with x | ⟨⟨a, b⟩, hab⟩
      · exact hv x rfl
      · refine ⟨hv a (Or.inl rfl), hv b (Or.inr rfl), fun t ht => ?_⟩
        simp only [deltaF, Set.mem_iUnion] at ht
        obtain ⟨Y, hY, ht⟩ := ht
        exact not_between_of_eq_or_dis (h _ hX Y hY) ht
  · rintro ⟨hc, hi⟩ X hX Y hY
    have hmem : ∀ {Z}, Z ∈ F → ∀ u ∈ verts Z, u ∈ deltaF F := fun {Z} hZ u hu => by
      simp only [deltaF, Set.mem_iUnion]
      exact ⟨Z, hZ, hu⟩
    have cmp : ∀ u ∈ deltaF F, ∀ v ∈ deltaF F, u ≤ v ∨ v ≤ u := fun u hu v hv => by
      by_cases he : u = v
      · exact Or.inl he.le
      · exact hc hu hv he
    have hX' := hi X hX
    have hY' := hi Y hY
    rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
    · by_cases he : x = y
      · exact Or.inl (congrArg Sum.inl he)
      rcases cmp x hX' y hY' with h | h
      · exact Or.inr (Or.inl (lt_of_le_of_ne h he))
      · exact Or.inr (Or.inr (lt_of_le_of_ne h (Ne.symm he)))
    · exact Or.inr (eq_or_dis_pt_iv hcd (cmp x hX' c hY'.1) (cmp x hX' d hY'.2.1)
        (hY'.2.2 x hX'))
    · exact Or.inr (dis_symm (eq_or_dis_pt_iv hab (cmp y hY' a hX'.1) (cmp y hY' b hX'.2.1)
        (hX'.2.2 y hY')))
    · exact eq_or_dis_iv_iv hab hcd (cmp a hX'.1 c hY'.1) (cmp b hX'.2.1 d hY'.2.1)
        (cmp b hX'.2.1 c hY'.1) (cmp a hX'.1 d hY'.2.1) (hX'.2.2 c hY'.1) (hX'.2.2 d hY'.2.1)
        (hY'.2.2 a hX'.1) (hY'.2.2 b hX'.2.1)

/-! ### Canonical figures and flags of flags (pages 97 and 98) -/

/-- The canonical figure `F_T` of a flag `T` (pages 96 and 97): its interstitial elements. -/
@[montpellier "156-8, 97"]
def canonFig (T : Set L) : Set (Cell L) := {X | Interstitial T X}

/-- The order of page 97 on non-empty flags: `T < T'` iff `t < t'` for all `t ∈ T`,
`t' ∈ T'`. -/
@[montpellier "156-8, 97"]
def FlagLt (T T' : Set L) : Prop := ∀ t ∈ T, ∀ t' ∈ T', t < t'

theorem dis_of_hi_lt_lo {X Y : Cell L} (h : hi X < lo Y) : dis X Y := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩ <;> rcases Y with y | ⟨⟨c, d⟩, hcd⟩
  · exact Or.inl h
  · exact Or.inl h.le
  · exact Or.inr h.le
  · exact Or.inl h.le

theorem lo_hi_mem_of_interstitial {T : Set L} {X : Cell L} (h : Interstitial T X) :
    lo X ∈ T ∧ hi X ∈ T := by
  rcases X with x | ⟨⟨a, b⟩, hab⟩
  · exact ⟨h, h⟩
  · exact ⟨h.1, h.2.1⟩

/-- A point comparable with, and distinct from, every point of a finite `T`, and disjoint from
every element of `F_T`, lies below all of `T` or above all of `T`. -/
theorem side_of_dis (T : Finset L) (t' : L) (hcomp : ∀ t ∈ T, t < t' ∨ t' < t)
    (hdis : ∀ X ∈ canonFig (T : Set L), dis X (pt t')) :
    (∀ t ∈ T, t < t') ∨ ∀ t ∈ T, t' < t := by
  classical
  by_contra hn
  simp only [not_or, not_forall] at hn
  obtain ⟨⟨t2, ht2, h2⟩, ⟨t1, ht1, h1⟩⟩ := hn
  have h2' : t' < t2 := (hcomp t2 ht2).resolve_left h2
  have h1' : t1 < t' := (hcomp t1 ht1).resolve_right h1
  obtain ⟨u, hu⟩ := (T.filter (· < t')).exists_maximal ⟨t1, by simp [ht1, h1']⟩
  obtain ⟨v, hv⟩ := (T.filter (t' < ·)).exists_minimal ⟨t2, by simp [ht2, h2']⟩
  have huT : u ∈ T ∧ u < t' := by simpa using hu.prop
  have hvT : v ∈ T ∧ t' < v := by simpa using hv.prop
  have huv : u < v := huT.2.trans hvT.2
  have hS : iv u v huv ∈ canonFig (T : Set L) := by
    refine ⟨huT.1, hvT.1, fun t ht h34 => ?_⟩
    obtain ⟨h3, h4⟩ := h34
    rcases hcomp t ht with h5 | h5
    · exact lt_irrefl _ (h3.trans_le (hu.2 (by simp [Finset.mem_coe.1 ht, h5]) h3.le))
    · exact lt_irrefl _ (h4.trans_le (hv.2 (by simp [Finset.mem_coe.1 ht, h5]) h4.le))
  rcases hdis _ hS with h | h
  · exact lt_irrefl _ (huT.2.trans_le h)
  · exact lt_irrefl _ (hvT.2.trans_le h)

/-- **Lemma of page 97**: for finite flags `T`, `T'`, the canonical figures `F_T` and `F_{T'}`
are disjoint (every element of one interiorly disjoint from every element of the other) iff
`T < T'` or `T' < T`. The page asks `T, T'` non-empty; the proof needs only that they are
finite, and not that they are totally ordered. -/
@[montpellier "156-8, 97"]
theorem canonFig_dis_iff (T T' : Finset L) :
    (∀ X ∈ canonFig (T : Set L), ∀ Y ∈ canonFig (T' : Set L), dis X Y) ↔
      FlagLt (T : Set L) T' ∨ FlagLt (T' : Set L) T := by
  constructor
  · intro h
    have comp : ∀ t ∈ T, ∀ t' ∈ T', t < t' ∨ t' < t := fun t ht t' ht' =>
      h (pt t) (Finset.mem_coe.2 ht) (pt t') (Finset.mem_coe.2 ht')
    have side' : ∀ t' ∈ T', (∀ t ∈ T, t < t') ∨ ∀ t ∈ T, t' < t := fun t' ht' =>
      side_of_dis T t' (fun t ht => comp t ht t' ht') fun X hX => h X hX (pt t')
        (Finset.mem_coe.2 ht')
    have side : ∀ t ∈ T, (∀ t' ∈ T', t' < t) ∨ ∀ t' ∈ T', t < t' := fun t ht =>
      side_of_dis T' t (fun t' ht' => (comp t ht t' ht').symm) fun Y hY =>
        dis_symm (h (pt t) (Finset.mem_coe.2 ht) Y hY)
    by_cases h1 : FlagLt (T : Set L) T'
    · exact Or.inl h1
    by_cases h2 : FlagLt (T' : Set L) T
    · exact Or.inr h2
    exfalso
    simp only [FlagLt, Finset.mem_coe, not_forall] at h1 h2
    obtain ⟨t1, ht1, t1', ht1', n1⟩ := h1
    obtain ⟨t2', ht2', t2, ht2, n2⟩ := h2
    have hb : ∀ t ∈ T, t1' < t :=
      (side' t1' ht1').resolve_left fun hall => n1 (hall t1 ht1)
    have ha : ∀ t ∈ T, t < t2' :=
      (side' t2' ht2').resolve_right fun hall => n2 (hall t2 ht2)
    rcases side t1 ht1 with h | h
    · exact lt_irrefl _ ((ha t1 ht1).trans (h t2' ht2'))
    · exact lt_irrefl _ ((hb t1 ht1).trans (h t1' ht1'))
  · rintro (h | h) X hX Y hY
    · exact dis_of_hi_lt_lo (h _ (lo_hi_mem_of_interstitial hX).2 _
        (lo_hi_mem_of_interstitial hY).1)
    · exact dis_symm (dis_of_hi_lt_lo (h _ (lo_hi_mem_of_interstitial hY).2 _
        (lo_hi_mem_of_interstitial hX).1))

/-- **Corollary of page 98**: for a set `𝒯` of finite flags, the figures `F_T`, `T ∈ 𝒯`, are
pairwise disjoint iff `𝒯` is totally ordered by `<` (a flag of `Drap*(L)` when `𝒯` is finite
and its members non-empty). -/
@[montpellier "156-8, 98"]
theorem canonFig_pairwise_dis_iff (𝒯 : Set (Finset L)) :
    (∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' →
      ∀ X ∈ canonFig (T : Set L), ∀ Y ∈ canonFig (T' : Set L), dis X Y) ↔
      IsChain (fun T T' : Finset L => FlagLt (T : Set L) T') 𝒯 :=
  ⟨fun h _ hT _ hT' hne => (canonFig_dis_iff _ _).1 (h _ hT _ hT' hne),
    fun h _ hT _ hT' hne => (canonFig_dis_iff _ _).2 (h hT hT' hne)⟩

/-! ### Lemma 1 and its corollaries (pages 99 to 101) -/

/-- `X̃`, the faces of `X`. -/
def tilde (X : Cell L) : Set (Cell L) := {Z | cle Z X}

/-- `Omb(X) = {Z | Z ≪ X} = {Z | |Z| ⊂ |X|}` (pages 91 and 99). -/
def ombSet (X : Cell L) : Set (Cell L) := {Z | cref Z X}

/-- `Omb°(X) = {Z | Z ≪̊ X}`. -/
def ombInt (X : Cell L) : Set (Cell L) := {Z | cintLe Z X}

theorem mem_supp_iff {Φ : Set (Cell L)} {X : Cell L} :
    X ∈ supp Φ ↔ ∀ Y, (∀ Z ∈ Φ, dis Z Y) → dis Y X := Iff.rfl

/-- `Omb°(X) ⊂ supp° Φ` as soon as `X ∈ Φ`, by Mag 3. -/
theorem ombInt_subset_supp {Φ : Set (Cell L)} {X : Cell L} (hX : X ∈ Φ) :
    ombInt X ⊆ supp Φ := fun Z hZ Y hY =>
  dis_symm (isMagasin'_cell.mag3' X Y Z Y (hY X hX) hZ (isMagasin'_cell.intLe_refl Y))

/-- The easy half of Lemma 1, for every ordered set: `Omb(X) ⊂ supp(X) = supp°(X̃)`. -/
@[montpellier "156-8, 99"]
theorem ombSet_subset_supp_tilde (X : Cell L) : ombSet X ⊆ supp (tilde X) := by
  intro Z hZ
  obtain ⟨Z', h1, h2⟩ := cref_iff_exists.1 hZ
  exact ombInt_subset_supp (Φ := tilde X) h2 h1

theorem cref_iv_iff {X : Cell L} {a b : L} (hab : a < b) :
    cref X (iv a b hab) ↔ a ≤ lo X ∧ hi X ≤ b := by
  rcases X with x | ⟨⟨c, d⟩, hcd⟩ <;> rfl

/-- A cell whose vertices are all `≤ a` is disjoint from every `Z ≪ S_{a,b}` but `P_a`. -/
theorem dis_of_hi_le {X Z : Cell L} {a b : L} (hab : a < b) (hZ : cref Z (iv a b hab))
    (hX : hi X ≤ a) (hne : X ≠ pt a ∨ Z ≠ pt a) : dis X Z := by
  rw [cref_iv_iff] at hZ
  rcases X with x | ⟨⟨c, d⟩, hcd⟩ <;> rcases Z with z | ⟨⟨e, f⟩, hef⟩ <;>
    simp only [hi, lo, dis, ne_eq] at hX hZ hne ⊢
  · refine Or.inl (lt_of_le_of_ne (hX.trans hZ.1) fun he => ?_)
    subst he
    have : x = a := le_antisymm hX hZ.1
    subst this
    simp at hne
  · exact Or.inl (hX.trans hZ.1)
  · exact Or.inr (hX.trans hZ.1)
  · exact Or.inl (hX.trans hZ.1)

/-- Dually, a cell whose vertices are all `≥ b` is disjoint from every `Z ≪ S_{a,b}` but
`P_b`. -/
theorem dis_of_le_lo {X Z : Cell L} {a b : L} (hab : a < b) (hZ : cref Z (iv a b hab))
    (hX : b ≤ lo X) (hne : X ≠ pt b ∨ Z ≠ pt b) : dis X Z := by
  rw [cref_iv_iff] at hZ
  rcases X with x | ⟨⟨c, d⟩, hcd⟩ <;> rcases Z with z | ⟨⟨e, f⟩, hef⟩ <;>
    simp only [hi, lo, dis, ne_eq] at hX hZ hne ⊢
  · refine Or.inr (lt_of_le_of_ne (hZ.2.trans hX) fun he => ?_)
    subst he
    have : z = b := le_antisymm hZ.2 hX
    subst this
    simp at hne
  · exact Or.inr (hZ.2.trans hX)
  · exact Or.inl (hZ.2.trans hX)
  · exact Or.inr (hZ.2.trans hX)

/-- The core of Corollary 2 (page 101): under H, if `Φ ⊂ Omb(S_{a,b})`, every element of
`supp° Φ` has its vertices in `[a, b]`. -/
theorem supp_subset_ombSet (H : HypH L) {a b : L} (hab : a < b) {Φ : Set (Cell L)}
    (hΦ : Φ ⊆ ombSet (iv a b hab)) :
    supp Φ ⊆ ombSet (iv a b hab) := by
  intro X hX
  have hnc : X ∉ cosupp Φ := not_mem_cosupp_of_mem_supp hX
  change cref X (iv a b hab)
  rw [cref_iv_iff]
  constructor
  · by_cases hmin : ∀ x, a ≤ x
    · exact hmin _
    obtain ⟨x, hxa⟩ := H.exists_lt hmin
    have hmem : iv x a hxa ∈ cosupp Φ := fun Z hZ =>
      dis_symm (dis_of_hi_le hab (hΦ hZ) le_rfl (Or.inl (by simp)))
    have h := hX _ hmem
    rcases X with z | ⟨⟨c, d⟩, hcd⟩ <;> simp only [dis, lo] at h ⊢
    · rcases h with h | h
      · refine (hnc fun Z hZ => dis_symm (dis_of_hi_le hab (hΦ hZ) (h.trans hxa.le)
          (Or.inl ?_))).elim
        intro he
        simp only [pt, Sum.inl.injEq] at he
        exact lt_irrefl a (lt_of_eq_of_lt he.symm (h.trans_lt hxa))
      · exact h
    · rcases h with h | h
      · exact h
      · exact (hnc fun Z hZ => dis_symm (dis_of_hi_le hab (hΦ hZ) (h.trans hxa.le)
          (Or.inl (by simp)))).elim
  · by_cases hmax : ∀ x, x ≤ b
    · exact hmax _
    obtain ⟨y, hby⟩ := H.exists_gt hmax
    have hmem : iv b y hby ∈ cosupp Φ := fun Z hZ =>
      dis_symm (dis_of_le_lo hab (hΦ hZ) le_rfl (Or.inl (by simp)))
    have h := hX _ hmem
    rcases X with z | ⟨⟨c, d⟩, hcd⟩ <;> simp only [dis, hi] at h ⊢
    · rcases h with h | h
      · exact h
      · refine (hnc fun Z hZ => dis_symm (dis_of_le_lo hab (hΦ hZ) (hby.le.trans h)
          (Or.inl ?_))).elim
        intro he
        simp only [pt, Sum.inl.injEq] at he
        exact lt_irrefl b ((hby.trans_le h).trans_eq he)
    · rcases h with h | h
      · exact (hnc fun Z hZ => dis_symm (dis_of_le_lo hab (hΦ hZ) (hby.le.trans h)
          (Or.inl (by simp)))).elim
      · exact h

theorem tilde_pt (a : L) : tilde (pt a) = {pt a} := by
  ext Z
  rcases Z with z | t
  · simp only [tilde, Set.mem_singleton_iff, Sum.inl.injEq]
    exact Iff.rfl
  · simp only [tilde, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    exact id

theorem ombSet_pt (a : L) : ombSet (pt a) = {pt a} := by
  ext Z
  rcases Z with z | t
  · simp only [ombSet, Set.mem_singleton_iff, Sum.inl.injEq]
    exact Iff.rfl
  · simp only [ombSet, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    exact id

theorem tilde_subset_ombSet (X : Cell L) : tilde X ⊆ ombSet X :=
  fun Z hZ => isMagasin_cell.le_ref Z X hZ

/-- **Lemma 1 (page 99), with Corollaries 1 and 2 (page 100)**: under Hypothesis H,
`supp(X) = supp°(X̃) = Omb(X)` for every `X`. -/
@[montpellier "156-8, 99–101"]
theorem supp_tilde (H : HypH L) (X : Cell L) : supp (tilde X) = ombSet X := by
  rcases X with a | ⟨⟨a, b⟩, hab⟩
  · rw [tilde_pt, ombSet_pt]
    exact supp_pt H a
  · exact Set.Subset.antisymm (supp_subset_ombSet H hab (tilde_subset_ombSet _))
      (ombSet_subset_supp_tilde _)

theorem cintLe_of_cref_of_ne {X : Cell L} {a b : L} {hab : a < b} (h : cref X (iv a b hab))
    (ha : X ≠ pt a) (hb : X ≠ pt b) : cintLe X (iv a b hab) := by
  rcases X with x | ⟨⟨c, d⟩, hcd⟩
  · obtain ⟨h1, h2⟩ : a ≤ x ∧ x ≤ b := h
    exact ⟨lt_of_le_of_ne h1 fun he => ha (congrArg Sum.inl he.symm),
      lt_of_le_of_ne h2 fun he => hb (congrArg Sum.inl he)⟩
  · exact h

/-- Page 100: `Omb°(S_{a,b}) = Omb(S_{a,b}) ∖ ∂S_{a,b}`, `∂S_{a,b} = {P_a, P_b}`. -/
@[montpellier "156-8, 100"]
theorem ombInt_iv (a b : L) (hab : a < b) :
    ombInt (iv a b hab) = ombSet (iv a b hab) \ {pt a, pt b} := by
  ext X
  simp only [ombInt, ombSet, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · intro h
    refine ⟨cref_of_cintLe h, ?_, ?_⟩ <;> rintro rfl
    · exact lt_irrefl a h.1
    · exact lt_irrefl b h.2
  · rintro ⟨h, ha, hb⟩
    exact cintLe_of_cref_of_ne h ha hb

/-- **Corollary 3 (page 100)**: under H, `supp°{S_{a,b}} = Omb°(S_{a,b})`, the points `P_x`
with `a < x < b` and the intervals inside `[a, b]`. -/
@[montpellier "156-8, 100"]
theorem supp_iv (H : HypH L) (a b : L) (hab : a < b) :
    supp {iv a b hab} = ombInt (iv a b hab) := by
  refine Set.Subset.antisymm (fun X hX => ?_) (ombInt_subset_supp rfl)
  have h1 : cref X (iv a b hab) := supp_subset_ombSet H hab (Φ := {iv a b hab})
    (by simpa [ombSet] using isMagasin_cell.ref_refl (iv a b hab)) hX
  refine cintLe_of_cref_of_ne h1 ?_ ?_ <;> rintro rfl
  · exact dis_irrefl _ (hX (pt a) (by simp [cosupp, dis]))
  · exact dis_irrefl _ (hX (pt b) (by simp [cosupp, dis]))

/-- **Corollary 4 (page 100)**, first formula: under H,
`supp°{S_{a,b}, P_a} = Omb°(S_{a,b}) ∪ {P_a}`. -/
@[montpellier "156-8, 100"]
theorem supp_iv_left (H : HypH L) (a b : L) (hab : a < b) :
    supp {iv a b hab, pt a} = ombInt (iv a b hab) ∪ {pt a} := by
  refine Set.Subset.antisymm (fun X hX => ?_) (Set.union_subset
    (ombInt_subset_supp (Φ := ({iv a b hab, pt a} : Set (Cell L))) (by simp))
    (Set.singleton_subset_iff.2 (subset_supp _ (by simp))))
  have hΦ : ({iv a b hab, pt a} : Set (Cell L)) ⊆ ombSet (iv a b hab) := by
    intro Z hZ
    rcases hZ with rfl | rfl
    · exact (isMagasin_cell (L := L)).ref_refl (iv a b hab)
    · exact ⟨le_rfl, hab.le⟩
  have h1 := supp_subset_ombSet H hab hΦ hX
  by_cases ha : X = pt a
  · exact Or.inr ha
  refine Or.inl (cintLe_of_cref_of_ne h1 ha ?_)
  rintro rfl
  refine dis_irrefl _ (hX (pt b) ?_)
  intro Z hZ
  rcases hZ with rfl | rfl
  · exact Or.inr le_rfl
  · exact Or.inl hab

/-- **Corollary 4 (page 100)**, second formula: under H,
`supp°{S_{a,b}, P_b} = Omb°(S_{a,b}) ∪ {P_b}`. -/
@[montpellier "156-8, 100"]
theorem supp_iv_right (H : HypH L) (a b : L) (hab : a < b) :
    supp {iv a b hab, pt b} = ombInt (iv a b hab) ∪ {pt b} := by
  refine Set.Subset.antisymm (fun X hX => ?_) (Set.union_subset
    (ombInt_subset_supp (Φ := ({iv a b hab, pt b} : Set (Cell L))) (by simp))
    (Set.singleton_subset_iff.2 (subset_supp _ (by simp))))
  have hΦ : ({iv a b hab, pt b} : Set (Cell L)) ⊆ ombSet (iv a b hab) := by
    intro Z hZ
    rcases hZ with rfl | rfl
    · exact (isMagasin_cell (L := L)).ref_refl (iv a b hab)
    · exact ⟨hab.le, le_rfl⟩
  have h1 := supp_subset_ombSet H hab hΦ hX
  by_cases hb : X = pt b
  · exact Or.inr hb
  refine Or.inl (cintLe_of_cref_of_ne h1 ?_ hb)
  rintro rfl
  refine dis_irrefl _ (hX (pt a) ?_)
  intro Z hZ
  rcases hZ with rfl | rfl
  · exact Or.inl le_rfl
  · exact Or.inr hab

end Relations

/-! ## Finite counterexamples (pages 90 to 92) -/

section Counterexamples

open Can

theorem can_Ioo_ab : Set.Ioo Can.a Can.b = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨h1, h2⟩ := hz
    cases z <;> revert h1 h2 <;> decide

theorem can_Ioo_cb : Set.Ioo Can.c Can.b = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun z hz => by
    obtain ⟨h1, h2⟩ := hz
    cases z <;> revert h1 h2 <;> decide

/-- Page 91, « l'implication inverse pas valable en général », in the three cases, on the
ordered set `a < b > c` of page 102: `|P_a|° ∩ |P_c|° = ∅`, `|P_c|° ∩ |S_{a,b}|° = ∅` and
`|S_{a,b}|° ∩ |S_{a,b}|° = ∅`, but none of these pairs is interiorly disjoint. -/
@[montpellier "156-8, 91"]
theorem can_disjoint_not_dis :
    Disjoint (cellInt Pa) (cellInt Pc) ∧ ¬ dis Pa Pc ∧
      Disjoint (cellInt Pc) (cellInt Sab) ∧ ¬ dis Pc Sab ∧
      Disjoint (cellInt Sab) (cellInt Sab) ∧ ¬ dis Sab Sab := by
  have h : cellInt Sab = ∅ := can_Ioo_ab
  refine ⟨Set.disjoint_singleton.2 (by decide), by decide, ?_, by decide, ?_, dis_irrefl _⟩ <;>
    simp [h]

/-- Page 90, « l'implication inverse pas nécessairement valable »: `|S_{a,b}|° ⊂ |S_{c,b}|°`
(both are empty) without `S_{a,b} ≪̊ S_{c,b}`. -/
@[montpellier "156-8, 90"]
theorem can_cellInt_subset_not_cintLe : cellInt Sab ⊆ cellInt Scb ∧ ¬ cintLe Sab Scb := by
  refine ⟨?_, ?_⟩
  · change Set.Ioo Can.a Can.b ⊆ Set.Ioo Can.c Can.b
    rw [can_Ioo_ab]
    exact Set.empty_subset _
  · change ¬ (Can.c ≤ Can.a ∧ Can.b ≤ Can.b)
    decide

/-- **The modern reading's form of the lemma of page 92 is false**: on the two-element chain,
condition (ii) holds but Mag L 2 fails, since `]0, 1[ = ∅`. Both transcriptions put the
divisibility (i) into the lemma, and `magL2_iff` proves it with (i). -/
theorem fin2_condII_not_magL2 : CondII (Fin 2) ∧ ¬ MagL2 (cle (L := Fin 2)) cref dis := by
  refine ⟨condII_of_total fun a b => le_total a b, fun h => ?_⟩
  have := (magL2_iff.1 h).1 0 1 (by decide)
  revert this
  decide

/-- **Condition (iii) of page 92, as written, is not equivalent to Mag L 2**: on a two-element
antichain Mag L 2 holds, but (iii) a) fails, the intersection over the empty set of the strict
majorants of `a` being `L`. -/
@[montpellier "156-8, 92"]
theorem anti_magL2_not_condIII : MagL2 (cle (L := Anti)) cref dis ∧ ¬ CondIII Anti := by
  refine ⟨magL2_iff.2 (by unfold Divisible CondII; decide), by unfold CondIII; decide⟩

end Counterexamples

/-! ## Condition (iii) corrected does not give back condition (ii) (page 92) -/

section ThreeLines

/-- A divisible ordered set where (iii′) holds and (ii) fails: two points `a`, `x` and three
copies `c 0`, `c 1`, `c 2` of `ℚ`; `a` lies below the copies `0` and `1`, `x` below the copies
`0` and `2`, and `a`, `x` are incomparable. -/
inductive ThreeLines
  | a
  | x
  | c (i : Fin 3) (q : ℚ)

namespace ThreeLines

/-- The order of `ThreeLines`. -/
def le : ThreeLines → ThreeLines → Prop
  | a, a => True
  | x, x => True
  | a, c i _ => i ≠ 2
  | x, c i _ => i ≠ 1
  | c i q, c j r => i = j ∧ q ≤ r
  | _, _ => False

instance : PartialOrder ThreeLines where
  le := le
  le_refl u := by cases u <;> simp [le]
  le_trans u v w := by
    cases u <;> cases v <;> cases w <;> simp only [le, imp_self, implies_true, IsEmpty.forall_iff,
      forall_const] <;> grind
  le_antisymm u v := by
    cases u <;> cases v <;> simp only [le, imp_self, implies_true, IsEmpty.forall_iff,
      reduceCtorEq, c.injEq]
    grind

theorem le_def {u v : ThreeLines} : u ≤ v ↔ le u v := Iff.rfl

theorem c_lt_c {i j : Fin 3} {q r : ℚ} : c i q < c j r ↔ i = j ∧ q < r := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  simp only [le]
  grind

theorem a_lt_c {i : Fin 3} {q : ℚ} : a < c i q ↔ i ≠ 2 := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  simp [le]

theorem x_lt_c {i : Fin 3} {q : ℚ} : x < c i q ↔ i ≠ 1 := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  simp [le]

theorem not_lt_a (u : ThreeLines) : ¬ u < a := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  cases u <;> simp [le]

theorem not_lt_x (u : ThreeLines) : ¬ u < x := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  cases u <;> simp [le]

theorem divisible : Divisible ThreeLines := by
  intro u v h
  cases v with
  | a => exact (not_lt_a _ h).elim
  | x => exact (not_lt_x _ h).elim
  | c j r =>
    cases u with
    | a => exact ⟨c j (r - 1), a_lt_c.2 (a_lt_c.1 h), c_lt_c.2 ⟨rfl, by linarith⟩⟩
    | x => exact ⟨c j (r - 1), x_lt_c.2 (x_lt_c.1 h), c_lt_c.2 ⟨rfl, by linarith⟩⟩
    | c i q =>
      obtain ⟨rfl, h⟩ := c_lt_c.1 h
      exact ⟨c i ((q + r) / 2), c_lt_c.2 ⟨rfl, by linarith⟩, c_lt_c.2 ⟨rfl, by linarith⟩⟩

theorem condIII' : CondIII' ThreeLines := by
  constructor
  · rintro u - v hv
    cases u with
    | a =>
      cases v with
      | a => exact le_rfl
      | x =>
        have h1 := hv (c 1 0) (a_lt_c.2 (by decide))
        simp [le_def, le] at h1
      | c j r =>
        have h1 := hv (c 0 (r - 1)) (a_lt_c.2 (by decide))
        simp only [le_def, le] at h1
        linarith [h1.2]
    | x =>
      cases v with
      | a =>
        have h1 := hv (c 2 0) (x_lt_c.2 (by decide))
        simp [le_def, le] at h1
      | x => exact le_rfl
      | c j r =>
        have h1 := hv (c 0 (r - 1)) (x_lt_c.2 (by decide))
        simp only [le_def, le] at h1
        linarith [h1.2]
    | c i q =>
      have h1 := hv (c i (q + 1)) (c_lt_c.2 ⟨rfl, by linarith⟩)
      cases v with
      | a => exact h1
      | x => exact h1
      | c j r =>
        obtain ⟨rfl, -⟩ := h1
        refine ⟨rfl, ?_⟩
        by_contra hr
        push Not at hr
        have := (hv (c j ((q + r) / 2)) (c_lt_c.2 ⟨rfl, by linarith⟩)).2
        linarith
  · rintro u ⟨w, hw⟩ v hv
    cases u with
    | a => exact (not_lt_a _ hw).elim
    | x => exact (not_lt_x _ hw).elim
    | c i q =>
      have h1 := hv (c i (q - 1)) (c_lt_c.2 ⟨rfl, by linarith⟩)
      cases v with
      | a => exact h1.elim
      | x => exact h1.elim
      | c j r =>
        obtain ⟨rfl, -⟩ := h1
        refine ⟨rfl, ?_⟩
        by_contra hr
        push Not at hr
        have := (hv (c i ((q + r) / 2)) (c_lt_c.2 ⟨rfl, by linarith⟩)).2
        linarith

theorem not_condII : ¬ CondII ThreeLines := by
  intro h
  have := h x a (c 0 1) (a_lt_c.2 (by decide)) fun y hy hy' => by
    cases y with
    | a => exact (not_lt_a _ hy).elim
    | x => exact (not_lt_x _ hy).elim
    | c i q =>
      obtain ⟨rfl, -⟩ := c_lt_c.1 hy'
      exact Or.inl (x_lt_c.2 (by decide))
  rcases this with h1 | h1 <;> exact h1

end ThreeLines

/-- **The corrected condition (iii′) does not imply (ii)**: `ThreeLines` is divisible and
satisfies (iii′), but not (ii), so its magasin is not strictly divisible. The page's « ou
encore » (iii) is therefore not equivalent to (ii), in either reading of (iii). -/
theorem threeLines_condIII'_not_magL2 :
    Divisible ThreeLines ∧ CondIII' ThreeLines ∧ ¬ MagL2 (cle (L := ThreeLines)) cref dis :=
  ⟨ThreeLines.divisible, ThreeLines.condIII', fun h => ThreeLines.not_condII (magL2_iff.1 h).2⟩

end ThreeLines

end Grothendieck.Folder156_8
