/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_5
public import Grothendieck.Order.Folder156_5Sets
public import Grothendieck.Order.Folder156_4Axioms
import Grothendieck.Attr

/-!
# Folder 156-5, pages 1–11 and 31–33: admissible families, the axioms C 1, C 2, page 31

Chapter V of *Vers une géométrie des formes*, « Algèbre des figures » (14–18 June 1986), builds
the poorest model of the axioms C of the first mouture (folder 156-4, fifth start,
`Folder156_4Axioms.lean`): a figure of a set `L` is an *admissible* family `F` of parts of `L`,
its members are its closed strata, and `A° = A ∖ ⋃ {B ∈ F | B ⊊ A}` is the open stratum of `A`
(`stratum`, `Admissible`, `SubFig` of `Folder156_5.lean`). The numbers 5.x are those of the
inventory `docs/review/folder-156-inventory.md`.

## Main results

* 5.1, Proposition 1 (pages 1–2), for any family of parts of any set: `prop1_one_iff_two`
  (1° ⇔ 2°: least members ⇔ α) and β)), `prop1_two_three` (2° ⇒ 3°: γ), δ), η)),
  `prop1_three_one` (3° ⇒ 1°), each by the page's argument; the key step, that a member whose
  open stratum contains `x` is the least member containing `x`, is `least_of_mem_stratum` (from
  α) alone). `admissible_iff`: admissible = 1° and non-empty open strata (page 3).
* 5.2, Proposition (pages 6–7): `stratum_subFig` and `admissible_of_subFig` (page 6: a closed
  sub-family has the same open strata and is admissible), and `prop_p6`: for `𝔏` admissible,
  `Ψ` is a closed sub-family of `𝔏` iff `Ψ ⊂ 𝔏` is admissible and its equivalence relation
  « same open stratum » is induced by that of `𝔏`. The page's proof of b) ⇒ a) uses that
  `|Ψ|` is saturated (added in the margin); the proof here does not need it, and uses only
  that `R_Ψ ⊂ R_𝔏`.
* The set model of the axioms (pages 10–11, not in the count): `SetFig L`, the admissible
  families of `L` ordered by sub-figure, satisfies C 1 (`setFig_c1`: a bounded family has a
  supremum, its union) and C 2 (`setFig_c2`: a figure is the supremum of its multiplicities
  `F_A = {B ∈ F | B ⊂ A}`, which are irreducible, `irred_restrict`). C 4 fails
  (`not_C4`, `Folder156_5.lean`).
* 5.11, the true parts of the Corollaire of page 31 (refuted as stated by `Sets.not_corP31`),
  in the finite encoding of `Folder156_5Sets.lean`, for a subdivision `F''` of `F` inducing
  `G'` on the sub-figure `G`: `Sets.condB_iff_condC` (b) ⇔ c), by the argument of page 33
  through the open strata outside `|G|`); `Sets.condC_condD_iff` (c) and d) together
  characterise `F' = G' ∪ (F ∖ G)`, the reading's correction); `Sets.subd_extended` (a), struck
  on the page with « Ultra faux », is true: `F''` subdivides `F'`, so `F'` is the largest for
  `≼`).

## Not formalised

C 3 in the set model (it rests on the characterisation of compatibility, 5.3); 5.3–5.10; 5.13;
C 5–C 8 in the set model (they need 5.5–5.10).

## The two transcriptions

The second transcription (Book V) and ours agree on Proposition 1 and on the Proposition of
pages 6–7. Both write, in 1°, « pour tout `x ∈ L` » and, in β), « `∀ x ∈ 𝔏` », where `x ∈ |𝔏|`
is meant; and `B ⊂ A` under the union defining `∂A`, where the inclusion must be strict (as
in `stratum`).

## References

* A. Grothendieck, Folder 156-5, pp. 1–11 (reading `transcripts/156-5/156-5.modern.tex`)
-/

@[expose] public section


namespace Grothendieck.Folder156_5

/-! ## Proposition 1 (pages 1–2) -/

section Prop1

variable {L : Type*} (F : Set (Set L))

/-- Condition 1° (page 1): every point of `|F|` lies in a least member of `F`. -/
@[montpellier "156-5, 1"]
def Cond1 : Prop := ∀ x ∈ ⋃₀ F, ∃ A ∈ F, x ∈ A ∧ ∀ B ∈ F, x ∈ B → A ⊆ B

/-- Condition α) (page 1): `A ∩ B` is the union of the members it contains. -/
@[montpellier "156-5, 1"]
def CondAlpha : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∩ B = ⋃₀ {C | C ∈ F ∧ C ⊆ A ∩ B}

/-- Condition β) (page 1): every point of `|F|` has a minimal member, i.e. lies in an open
stratum. -/
@[montpellier "156-5, 1"]
def CondBeta : Prop := ∀ x ∈ ⋃₀ F, ∃ A ∈ F, x ∈ stratum F A

/-- Condition γ) (page 1): the open strata form a partition of `|F|`. -/
@[montpellier "156-5, 1"]
def CondGamma : Prop :=
  (∀ x ∈ ⋃₀ F, ∃ A ∈ F, x ∈ stratum F A) ∧
    ∀ x, ∀ A ∈ F, ∀ B ∈ F, x ∈ stratum F A → x ∈ stratum F B → A = B

/-- Condition δ) (page 1): every member is saturated for the partition into open strata. -/
@[montpellier "156-5, 1"]
def CondDelta : Prop := ∀ A ∈ F, ∀ x ∈ A, ∀ B ∈ F, x ∈ stratum F B → stratum F B ⊆ A

/-- Condition η) (page 1): `A° ⊂ B` and `A° ≠ ∅` imply `A ⊂ B`. -/
@[montpellier "156-5, 1"]
def CondEta : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, stratum F A ⊆ B → (stratum F A).Nonempty → A ⊆ B

variable {F}

/-- Under α), a member whose open stratum contains `x` is the least member containing `x`
(page 2, proof of γ)). -/
theorem least_of_mem_stratum (hα : CondAlpha F) {A : Set L} {x : L} (hA : A ∈ F)
    (hx : x ∈ stratum F A) : ∀ B ∈ F, x ∈ B → A ⊆ B := by
  intro B hB hxB
  have hxAB : x ∈ A ∩ B := ⟨hx.1, hxB⟩
  rw [hα A hA B hB] at hxAB
  obtain ⟨C, ⟨hC, hCAB⟩, hxC⟩ := hxAB
  have hCA : C = A := by
    by_contra hne
    exact hx.2 ⟨C, ⟨hC, LE.le.ssubset_of_ne (fun y hy => (hCAB hy).1) hne⟩, hxC⟩
  exact hCA ▸ fun y hy => (hCAB hy).2

/-- **Proposition 1** (pages 1–2), 1° ⇔ 2°. -/
@[montpellier "156-5, 1–2"]
theorem prop1_one_iff_two : Cond1 F ↔ CondAlpha F ∧ CondBeta F := by
  constructor
  · intro h1
    refine ⟨fun A hA B hB => ?_, fun x hx => ?_⟩
    · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun C hC => hC.2)
      obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := h1 x ⟨A, hA, hx.1⟩
      exact ⟨A₀, ⟨hA₀, fun y hy => ⟨hmin A hA hx.1 hy, hmin B hB hx.2 hy⟩⟩, hxA₀⟩
    · obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := h1 x hx
      refine ⟨A₀, hA₀, hxA₀, ?_⟩
      rintro ⟨C, ⟨hC, hCA⟩, hxC⟩
      exact hCA.2 (hmin C hC hxC)
  · rintro ⟨hα, hβ⟩ x hx
    obtain ⟨A, hA, hxA⟩ := hβ x hx
    exact ⟨A, hA, hxA.1, least_of_mem_stratum hα hA hxA⟩

/-- **Proposition 1** (pages 1–2), 2° ⇒ 3°. -/
@[montpellier "156-5, 1–2"]
theorem prop1_two_three (hα : CondAlpha F) (hβ : CondBeta F) :
    CondGamma F ∧ CondDelta F ∧ CondEta F := by
  refine ⟨⟨hβ, fun x A hA B hB hxA hxB => ?_⟩, fun A hA x hx B hB hxB => ?_,
    fun A hA B hB hAB ⟨x, hx⟩ => ?_⟩
  · exact Set.Subset.antisymm (least_of_mem_stratum hα hA hxA B hB hxB.1)
      (least_of_mem_stratum hα hB hxB A hA hxA.1)
  · exact fun y hy => least_of_mem_stratum hα hB hxB A hA hx hy.1
  · exact least_of_mem_stratum hα hA hx B hB (hAB hx)

/-- **Proposition 1** (pages 1–2), 3° ⇒ 1°. -/
@[montpellier "156-5, 1–2"]
theorem prop1_three_one (hγ : CondGamma F) (hδ : CondDelta F) (hη : CondEta F) : Cond1 F := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := hγ.1 x hx
  exact ⟨A, hA, hxA.1, fun B hB hxB => hη A hA B hB (hδ B hB x hxB A hA hxA) ⟨x, hxA⟩⟩

/-- Admissible (page 3): 1°, and every open stratum non-empty. -/
theorem admissible_iff : Admissible F ↔ Cond1 F ∧ ∀ A ∈ F, (stratum F A).Nonempty := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x ⟨A, hA, hxA⟩ => h1 x A hA hxA, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x A hA hxA => h1 x ⟨A, hA, hxA⟩, h2⟩

theorem Admissible.alpha (hF : Admissible F) : CondAlpha F :=
  (prop1_one_iff_two.1 (admissible_iff.1 hF).1).1

theorem Admissible.beta (hF : Admissible F) : CondBeta F :=
  (prop1_one_iff_two.1 (admissible_iff.1 hF).1).2

end Prop1

/-! ## Sub-families (pages 6–7) -/

section Subfamilies

variable {L : Type*} {F Ψ : Set (Set L)}

/-- Page 6: a closed sub-family has the same open strata. -/
@[montpellier "156-5, 6"]
theorem stratum_subFig (h : SubFig Ψ F) {A : Set L} (hA : A ∈ Ψ) : stratum Ψ A = stratum F A := by
  have : {B | B ∈ Ψ ∧ B ⊂ A} = {B | B ∈ F ∧ B ⊂ A} := by
    ext B
    exact ⟨fun ⟨hB, hBA⟩ => ⟨h.1 hB, hBA⟩, fun ⟨hB, hBA⟩ => ⟨h.2 A hA B hB hBA.1, hBA⟩⟩
  rw [stratum, stratum, this]

/-- Page 6: a closed sub-family of an admissible family is admissible. -/
@[montpellier "156-5, 6"]
theorem admissible_of_subFig (hF : Admissible F) (h : SubFig Ψ F) : Admissible Ψ := by
  refine ⟨fun x A hA hxA => ?_, fun A hA => stratum_subFig h hA ▸ hF.2 A (h.1 hA)⟩
  obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := hF.1 x A (h.1 hA) hxA
  exact ⟨A₀, h.2 A hA A₀ hA₀ (hmin A (h.1 hA) hxA), hxA₀, fun B hB => hmin B (h.1 hB)⟩

/-- The equivalence relation `R_𝔏` (page 6): two points lie in the same open stratum. -/
def Rel (F : Set (Set L)) (x y : L) : Prop := ∃ A ∈ F, x ∈ stratum F A ∧ y ∈ stratum F A

/-- Condition b) of the Proposition of page 6: `Ψ ⊂ 𝔏` is admissible, and `R_Ψ` is induced by
`R_𝔏` on `|Ψ|`. -/
def SubfamCondB (Ψ F : Set (Set L)) : Prop :=
  Ψ ⊆ F ∧ Admissible Ψ ∧ ∀ x ∈ ⋃₀ Ψ, ∀ y ∈ ⋃₀ Ψ, (Rel Ψ x y ↔ Rel F x y)

/-- **Proposition** (pages 6–7) (5.2): for `𝔏` admissible, `Ψ` is a closed sub-family of `𝔏`
iff `Ψ ⊂ 𝔏` is admissible with `R_Ψ` induced by `R_𝔏`. For b) ⇒ a), as on page 7: for
`B ⊂ A ∈ Ψ`, `B ∈ 𝔏`, a point `x` of `B°` lies in an open stratum `C°` of `Ψ`; `C°` is in
`B°`'s class, so `C° ⊂ B`, and then `C = B` (η) and the leastness of `B`). -/
@[montpellier "156-5, 6–7"]
theorem prop_p6 (hF : Admissible F) : SubFig Ψ F ↔ SubfamCondB Ψ F := by
  have hα := hF.alpha
  constructor
  · intro h
    refine ⟨h.1, admissible_of_subFig hF h, fun x hx y _ => ?_⟩
    constructor
    · rintro ⟨A, hA, hxA, hyA⟩
      rw [stratum_subFig h hA] at hxA hyA
      exact ⟨A, h.1 hA, hxA, hyA⟩
    · rintro ⟨D, hD, hxD, hyD⟩
      obtain ⟨A', hA', hxA'⟩ := hx
      have hDΨ : D ∈ Ψ := h.2 A' hA' D hD (least_of_mem_stratum hα hD hxD A' (h.1 hA') hxA')
      rw [← stratum_subFig h hDΨ] at hxD hyD
      exact ⟨D, hDΨ, hxD, hyD⟩
  · rintro ⟨hsub, hΨ, hrel⟩
    refine ⟨hsub, fun A hA B hB hBA => ?_⟩
    obtain ⟨x, hxB⟩ := hF.2 B hB
    have hxΨ : x ∈ ⋃₀ Ψ := ⟨A, hA, hBA hxB.1⟩
    obtain ⟨C, hC, hxC⟩ := hΨ.beta x hxΨ
    have hCB : stratum Ψ C ⊆ B := by
      intro y hy
      obtain ⟨D, hD, hxD, hyD⟩ := (hrel x hxΨ y ⟨C, hC, hy.1⟩).1 ⟨C, hC, hxC, hy⟩
      have hDB : D = B := Set.Subset.antisymm (least_of_mem_stratum hα hD hxD B hB hxB.1)
        (least_of_mem_stratum hα hB hxB D hD hxD.1)
      exact hDB ▸ hyD.1
    have hFC : stratum F C ⊆ stratum Ψ C := fun y hy =>
      ⟨hy.1, fun ⟨E, ⟨hE, hEC⟩, hyE⟩ => hy.2 ⟨E, ⟨hsub hE, hEC⟩, hyE⟩⟩
    have hC_B : C ⊆ B := ((prop1_two_three hα hF.beta).2.2) C (hsub hC) B hB
      (hFC.trans hCB) (hF.2 C (hsub hC))
    have hB_C : B ⊆ C := least_of_mem_stratum hα hB hxB C (hsub hC) hxC.1
    exact (Set.Subset.antisymm hB_C hC_B) ▸ hC

end Subfamilies

/-! ## The set model of the axioms C 1 and C 2 (pages 10–11) -/

section Model

variable (L : Type*)

/-- The figures of `L` (page 10, « figures ensemblistes »): the admissible families. -/
def SetFig : Type _ := {F : Set (Set L) // Admissible F}

variable {L}

theorem subFig_refl (F : Set (Set L)) : SubFig F F := ⟨le_rfl, fun _ _ _ hB _ => hB⟩

theorem subFig_trans {F G H : Set (Set L)} (h1 : SubFig F G) (h2 : SubFig G H) : SubFig F H :=
  ⟨h1.1.trans h2.1, fun A hA B hB hBA => h1.2 A hA B (h2.2 A (h1.1 hA) B hB hBA) hBA⟩

/-- Figures are ordered by « sous-figure » (page 10). -/
instance : PartialOrder (SetFig L) where
  le F G := SubFig F.val G.val
  le_refl F := subFig_refl F.val
  le_trans _ _ _ := subFig_trans
  le_antisymm F G h1 h2 := Subtype.ext (Set.Subset.antisymm h1.1 h2.1)

theorem le_def {F G : SetFig L} : F ≤ G ↔ SubFig F.val G.val := Iff.rfl

/-- The union of a family of figures. -/
def unionFig (S : Set (SetFig L)) : Set (Set L) := {A | ∃ F ∈ S, A ∈ F.val}

/-- A family of figures bounded by `H` has its union for supremum (page 10). -/
theorem isLUB_union {S : Set (SetFig L)} {H : SetFig L} (hH : H ∈ upperBounds S) :
    ∃ hU : Admissible (unionFig S), IsLUB S ⟨unionFig S, hU⟩ := by
  have hsub : SubFig (unionFig S) H.val :=
    ⟨fun A ⟨F, hF, hA⟩ => (hH hF).1 hA,
      fun A ⟨F, hF, hA⟩ B hB hBA => ⟨F, hF, (hH hF).2 A hA B hB hBA⟩⟩
  have hU := admissible_of_subFig H.property hsub
  refine ⟨hU, fun F hF => ?_, fun K hK => ?_⟩
  · exact ⟨fun A hA => ⟨F, hF, hA⟩, fun A hA B ⟨G, hG, hBG⟩ hBA =>
      (hH hF).2 A hA B ((hH hG).1 hBG) hBA⟩
  · exact ⟨fun A ⟨F, hF, hA⟩ => (hK hF).1 hA,
      fun A ⟨F, hF, hA⟩ B hB hBA => ⟨F, hF, (hK hF).2 A hA B hB hBA⟩⟩

/-- A supremum of a bounded family of figures is its union. -/
theorem val_eq_union {S : Set (SetFig L)} {G : SetFig L} (hG : IsLUB S G) :
    G.val = unionFig S := by
  obtain ⟨hU, hl⟩ := isLUB_union hG.1
  exact congrArg Subtype.val (hG.unique hl)

theorem admissible_empty : Admissible (∅ : Set (Set L)) :=
  ⟨fun _ _ h => h.elim, fun _ h => h.elim⟩

/-- **C 1** (page 10) holds in the set model: a bounded family of figures has a supremum, its
union. -/
@[montpellier "156-5, 10"]
theorem setFig_c1 : Folder156_4.Depart5.C1 (SetFig L) := by
  refine ⟨⟨⟨∅, admissible_empty⟩⟩, fun S ⟨H, hH⟩ => ?_⟩
  obtain ⟨hU, hl⟩ := isLUB_union hH
  exact ⟨_, hl⟩

/-- The multiplicity `F_A = {B ∈ F | B ⊂ A}` of a member `A` of `F` (page 11). -/
def restrict (F : SetFig L) (A : Set L) : SetFig L :=
  ⟨{B | B ∈ F.val ∧ B ⊆ A}, admissible_of_subFig F.property
    ⟨fun _ hB => hB.1, fun _ hB _ hC hCB => ⟨hC, hCB.trans hB.2⟩⟩⟩

theorem restrict_le (F : SetFig L) (A : Set L) : restrict F A ≤ F :=
  ⟨fun _ hB => hB.1, fun _ hB _ hC hCB => ⟨hC, hCB.trans hB.2⟩⟩

/-- The multiplicities `F_A`, `A ∈ F`, are irreducible: a figure of which `F_A` is the
supremum contains `A`, hence is `F_A`. -/
@[montpellier "156-5, 11"]
theorem irred_restrict (F : SetFig L) {A : Set L} (hA : A ∈ F.val) :
    Folder156_4.Depart5.Irred (restrict F A) := by
  intro S hS
  have hmem : A ∈ (restrict F A).val := ⟨hA, le_rfl⟩
  rw [val_eq_union hS] at hmem
  obtain ⟨G, hG, hAG⟩ := hmem
  have hGle : G ≤ restrict F A := hS.1 hG
  have : G = restrict F A := le_antisymm hGle
    ⟨fun B hB => hGle.2 A hAG B hB hB.2, fun _ _ _ hC _ => hGle.1 hC⟩
  exact this ▸ hG

/-- **C 2** (page 11) holds in the set model: every figure is the supremum of its strata. -/
@[montpellier "156-5, 11"]
theorem setFig_c2 : Folder156_4.Depart5.C2 (SetFig L) := by
  intro F
  refine ⟨fun X hX => hX.2, fun K hK => ?_⟩
  have hA : ∀ A ∈ F.val, restrict F A ≤ K := fun A hA =>
    hK ⟨irred_restrict F hA, restrict_le F A⟩
  exact ⟨fun A hAF => (hA A hAF).1 ⟨hAF, le_rfl⟩,
    fun A hAF B hB hBA => ((hA A hAF).2 A ⟨hAF, le_rfl⟩ B hB hBA).1⟩

end Model

/-! ## Page 31: what is true in the Corollaire on the extended subdivision (5.11)

In the finite encoding of `Folder156_5Sets.lean`. `Sets.not_corP31` shows the Corollaire false
as stated; here, conditions c) and d) together characterise `F' = G' ∪ (F ∖ G)`. -/

namespace Sets

variable {L : Type*} [DecidableEq L]

theorem mem_ostrat {F : Finset (Finset L)} {A : Finset L} {y : L} :
    y ∈ ostrat F A ↔ y ∈ A ∧ ∀ B ∈ F, B ⊂ A → y ∉ B := by
  simp only [ostrat, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, id, not_exists,
    not_and, and_imp]

/-- In a figure, a member whose open stratum contains `y` is the least member containing `y`. -/
theorem least_of_mem_ostrat {F : Finset (Finset L)} (hF : IsFigure F) {C : Finset L} {y : L}
    (hC : C ∈ F) (hy : y ∈ ostrat F C) : ∀ B ∈ F, y ∈ B → C ⊆ B := by
  rw [mem_ostrat] at hy
  obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hF.1 C hC y hy.1
  have hA₀C : A₀ = C := by
    by_contra hne
    exact hy.2 A₀ hA₀ (Finset.ssubset_iff_subset_ne.2 ⟨hmin C hC hy.1, hne⟩) hyA₀
  exact hA₀C ▸ hmin

/-- Under the hypotheses of the Corollaire of page 31, c) and d) imply `F'' = F'`. -/
@[montpellier "156-5, 31"]
theorem eq_of_condC_condD {F G G' F'' : Finset (Finset L)} (hF : IsFigure F) (hG : SubFig G F)
    (hF'' : IsFigure F'') (hsub : Subd F'' F) (htr : trace F'' G = G')
    (hc : CondC F G F'') (hd : CondD F G F'') : F'' = G' ∪ (F \ G) := by
  refine Finset.Subset.antisymm (fun C hC => ?_) ((condD_iff htr).1 hd)
  by_cases hCG : C ⊆ supp G
  · exact Finset.mem_union_left _ (htr ▸ Finset.mem_filter.2 ⟨hC, hCG⟩)
  obtain ⟨y, hy⟩ := hF''.2 C hC
  -- `y` is not in the support of `G`
  have hyG : y ∉ supp G := by
    intro hyG
    obtain ⟨B, hB, hyB⟩ := Finset.mem_biUnion.1 hyG
    have hCB := hsub.1.2 C hC B (hG.1 hB)
    have hyCB : y ∈ C ∩ B := Finset.mem_inter.2 ⟨(mem_ostrat.1 hy).1, hyB⟩
    rw [hCB] at hyCB
    obtain ⟨D, hD, hyD⟩ := Finset.mem_biUnion.1 hyCB
    have hDCB := (Finset.mem_filter.1 hD).2
    have := least_of_mem_ostrat hF'' hC hy D (Finset.mem_filter.1 hD).1 hyD
    exact hCG fun z hz => Finset.mem_biUnion.2
      ⟨B, hB, (Finset.mem_inter.1 (hDCB (this hz))).2⟩
  -- the least member `A` of `F` containing `y`
  have hyF : y ∈ supp F := hsub.2 ▸ Finset.mem_biUnion.2 ⟨C, hC, (mem_ostrat.1 hy).1⟩
  obtain ⟨A₁, hA₁, hyA₁⟩ := Finset.mem_biUnion.1 hyF
  obtain ⟨A, hA, hyA, hAmin⟩ := hF.1 A₁ hA₁ y hyA₁
  have hAG : A ∉ G := fun h => hyG (Finset.mem_biUnion.2 ⟨A, h, hyA⟩)
  have hyAo : y ∈ ostrat F A :=
    mem_ostrat.2 ⟨hyA, fun B hB hBA hyB => not_subset_of_ssubset hBA (hAmin B hB hyB)⟩
  obtain ⟨C', hC', hC'A⟩ := hc A (Finset.mem_sdiff.2 ⟨hA, hAG⟩)
  have hCC' : C = C' := by
    have hy' : y ∈ ostrat F'' C' := hC'A ▸ hyAo
    exact Finset.Subset.antisymm
      (least_of_mem_ostrat hF'' hC hy C' hC' (mem_ostrat.1 hy').1)
      (least_of_mem_ostrat hF'' hC' hy' C hC (mem_ostrat.1 hy).1)
  subst hCC'
  have hAF'' : A ∈ F'' := hd (Finset.mem_sdiff.2 ⟨hA, hAG⟩)
  have hCA : C ⊆ A := least_of_mem_ostrat hF'' hC hy A hAF'' hyA
  have hAC : C = A := by
    by_contra hne
    have hCsA : C ⊂ A := Finset.ssubset_iff_subset_ne.2 ⟨hCA, hne⟩
    obtain ⟨z, hz⟩ := hF''.2 A hAF''
    have hzC : z ∉ C := (mem_ostrat.1 hz).2 C hC hCsA
    have hzA : z ∉ ostrat F A := fun h => hzC (mem_ostrat.1 (hC'A ▸ h : z ∈ ostrat F'' C)).1
    rw [mem_ostrat] at hzA
    push Not at hzA
    obtain ⟨B, hB, hBA, hzB⟩ := hzA (mem_ostrat.1 hz).1
    have hAB := hsub.1.2 A hAF'' B hB
    have hzAB : z ∈ A ∩ B := Finset.mem_inter.2 ⟨(mem_ostrat.1 hz).1, hzB⟩
    rw [hAB] at hzAB
    obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.1 hzAB
    obtain ⟨hDF'', hDAB⟩ := Finset.mem_filter.1 hD
    have hDA : D ⊂ A := Finset.ssubset_of_subset_of_ssubset
      (fun w hw => (Finset.mem_inter.1 (hDAB hw)).2) hBA
    exact (mem_ostrat.1 hz).2 D hDF'' hDA hzD
  exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hAC ▸ hA, hAC ▸ hAG⟩)

/-- The extended subdivision `F' = G' ∪ (F ∖ G)` satisfies c): for `A ∈ F ∖ G`, the open
stratum of `A` in `F'` is its open stratum in `F`. -/
@[montpellier "156-5, 31"]
theorem condC_extended {F G G' : Finset (Finset L)} (hF : IsFigure F) (hG : SubFig G F)
    (hG' : Subd G' G) : CondC F G (G' ∪ (F \ G)) := by
  intro A hA
  obtain ⟨hAF, hAG⟩ := Finset.mem_sdiff.1 hA
  refine ⟨A, Finset.mem_union_right _ hA, ?_⟩
  ext y
  rw [mem_ostrat, mem_ostrat]
  refine and_congr_right fun hyA => ⟨fun h B hB hBA hyB => ?_, fun h B hB hBA hyB => ?_⟩
  · by_cases hBG : B ∈ G
    · have hyG' : y ∈ supp G' := hG'.2 ▸ Finset.mem_biUnion.2 ⟨B, hBG, hyB⟩
      obtain ⟨D, hD, hyD⟩ := Finset.mem_biUnion.1 hyG'
      have hDB := hG'.1.2 D hD B hBG
      have hyDB : y ∈ D ∩ B := Finset.mem_inter.2 ⟨hyD, hyB⟩
      rw [hDB] at hyDB
      obtain ⟨D', hD', hyD'⟩ := Finset.mem_biUnion.1 hyDB
      obtain ⟨hD'G', hD'DB⟩ := Finset.mem_filter.1 hD'
      exact h D' (Finset.mem_union_left _ hD'G') (Finset.ssubset_of_subset_of_ssubset
        (fun w hw => (Finset.mem_inter.1 (hD'DB hw)).2) hBA) hyD'
    · exact h B (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hB, hBG⟩)) hBA hyB
  · rcases Finset.mem_union.1 hB with hBG' | hBFG
    · have hyG : y ∈ supp G := hG'.2 ▸ Finset.mem_biUnion.2 ⟨B, hBG', hyB⟩
      obtain ⟨E, hE, hyE⟩ := Finset.mem_biUnion.1 hyG
      obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hF.1 A hAF y hyA
      have hA₀E := hmin E (hG.1 hE) hyE
      have hA₀G : A₀ ∈ G := hG.2 E hE A₀ hA₀ hA₀E
      have hA₀A : A₀ ⊂ A := Finset.ssubset_iff_subset_ne.2
        ⟨hmin A hAF hyA, fun e => hAG (e ▸ hA₀G)⟩
      exact h A₀ hA₀ hA₀A hyA₀
    · exact h B (Finset.mem_sdiff.1 hBFG).1 hBA hyB

/-- **What is true in the Corollaire of page 31** (5.11): among the subdivisions `F''` of `F`
inducing `G'` on `G`, c) and d) together characterise `F' = G' ∪ (F ∖ G)`. -/
@[montpellier "156-5, 31"]
theorem condC_condD_iff {F G G' F'' : Finset (Finset L)} (hF : IsFigure F) (hG : SubFig G F)
    (hG' : Subd G' G) (hF'' : IsFigure F'') (hsub : Subd F'' F) (htr : trace F'' G = G') :
    CondC F G F'' ∧ CondD F G F'' ↔ F'' = G' ∪ (F \ G) := by
  refine ⟨fun ⟨hc, hd⟩ => eq_of_condC_condD hF hG hF'' hsub htr hc hd, ?_⟩
  rintro rfl
  exact ⟨condC_extended hF hG hG', fun _ h => Finset.mem_union_right _ h⟩

/-- In a figure, `A ∩ B` is the union of the members it contains (α) of page 1). -/
theorem inter_eq_of_isFigure {F : Finset (Finset L)} (hF : IsFigure F) {A B : Finset L}
    (hA : A ∈ F) (hB : B ∈ F) : A ∩ B = (F.filter (· ⊆ A ∩ B)).biUnion id := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · intro hy
    obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hF.1 A hA y (Finset.mem_inter.1 hy).1
    exact ⟨A₀, ⟨hA₀, Finset.subset_inter (hmin A hA (Finset.mem_inter.1 hy).1)
      (hmin B hB (Finset.mem_inter.1 hy).2)⟩, hyA₀⟩
  · rintro ⟨C, ⟨-, hC⟩, hyC⟩
    exact hC hyC

/-- **a) of the Corollaire of page 31, struck on the page, is true** (5.11): every subdivision
`F''` of `F` inducing `G'` on `G` is a subdivision of `F' = G' ∪ (F ∖ G)`, so `F'` is the
largest of them for `≼`. -/
@[montpellier "156-5, 31"]
theorem subd_extended {F G G' F'' : Finset (Finset L)} (hG : SubFig G F) (hG' : Subd G' G)
    (hF'' : IsFigure F'') (hsub : Subd F'' F) (htr : trace F'' G = G') :
    Subd F'' (G' ∪ (F \ G)) := by
  have hG'F'' : G' ⊆ F'' := htr ▸ Finset.filter_subset _ _
  have hG'G : ∀ B ∈ G', B ⊆ supp G := fun B hB => hG'.2 ▸ Finset.subset_biUnion_of_mem id hB
  refine ⟨⟨fun A hA => ?_, fun A hA B hB => ?_⟩, ?_⟩
  · by_cases hAG : A ⊆ supp G
    · have hAG' : A ∈ G' := htr ▸ Finset.mem_filter.2 ⟨hA, hAG⟩
      exact ⟨A, Finset.mem_union_left _ hAG', Finset.mem_union_left _ hAG', le_rfl,
        fun _ _ h => h⟩
    · obtain ⟨B, -, hBF, hAB, hBmin⟩ := hsub.1.1 A hA
      have hBG : B ∉ G := fun h => hAG (hAB.trans (Finset.subset_biUnion_of_mem id h))
      have hBF' : B ∈ G' ∪ (F \ G) := Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hBF, hBG⟩)
      refine ⟨B, hBF', hBF', hAB, fun B' hB' hAB' => ?_⟩
      rcases Finset.mem_union.1 hB' with h | h
      · exact absurd (hAB'.trans (hG'G B' h)) hAG
      · exact hBmin B' (Finset.mem_sdiff.1 h).1 hAB'
  · rcases Finset.mem_union.1 hB with h | h
    · exact inter_eq_of_isFigure hF'' hA (hG'F'' h)
    · exact hsub.1.2 A hA B (Finset.mem_sdiff.1 h).1
  · have h2 : G'.biUnion id = G.biUnion id := hG'.2
    rw [hsub.2]
    unfold supp
    rw [Finset.union_biUnion, h2, ← Finset.union_biUnion, Finset.union_sdiff_of_subset hG.1]

theorem mem_ostrat_of_least {F : Finset (Finset L)} {C : Finset L} {y : L} (hyC : y ∈ C)
    (hmin : ∀ B ∈ F, y ∈ B → C ⊆ B) : y ∈ ostrat F C :=
  mem_ostrat.2 ⟨hyC, fun B hB hBC hyB => not_subset_of_ssubset hBC (hmin B hB hyB)⟩

/-- A point of the open stratum of a member of `F ∖ G` is outside `|G|`. -/
theorem not_mem_supp_of_ostrat {F G : Finset (Finset L)} (hF : IsFigure F) (hG : SubFig G F)
    {B : Finset L} {y : L} (hB : B ∈ F) (hBG : B ∉ G) (hy : y ∈ ostrat F B) : y ∉ supp G := by
  intro hyG
  obtain ⟨E, hE, hyE⟩ := Finset.mem_biUnion.1 hyG
  obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hF.1 B hB y (mem_ostrat.1 hy).1
  have hA₀G : A₀ ∈ G := hG.2 E hE A₀ hA₀ (hmin E (hG.1 hE) hyE)
  have hA₀B : A₀ ⊂ B := Finset.ssubset_iff_subset_ne.2
    ⟨hmin B hB (mem_ostrat.1 hy).1, fun e => hBG (e ▸ hA₀G)⟩
  exact (mem_ostrat.1 hy).2 A₀ hA₀ hA₀B hyA₀

/-- For `F'' ≪ F` and `C ∈ F''`, a member of `F` meeting the open stratum of `C` contains `C`. -/
theorem subset_of_mem_ostrat {F F'' : Finset (Finset L)} (hF'' : IsFigure F'') (hR : Raff F'' F)
    {B C : Finset L} {y : L} (hC : C ∈ F'') (hy : y ∈ ostrat F'' C) (hB : B ∈ F) (hyB : y ∈ B) :
    C ⊆ B := by
  have hyCB : y ∈ C ∩ B := Finset.mem_inter.2 ⟨(mem_ostrat.1 hy).1, hyB⟩
  rw [hR.2 C hC B hB] at hyCB
  obtain ⟨D, hD, hyD⟩ := Finset.mem_biUnion.1 hyCB
  obtain ⟨hDF'', hDCB⟩ := Finset.mem_filter.1 hD
  exact (least_of_mem_ostrat hF'' hC hy D hDF'' hyD).trans
    fun w hw => (Finset.mem_inter.1 (hDCB hw)).2

/-- For `F'' ≪ F`, the open stratum of `C ∈ F''` lies in that of `φ(C)`. -/
theorem ostrat_subset_of_isPhi {F F'' : Finset (Finset L)} (hF'' : IsFigure F'')
    (hR : Raff F'' F) {B C : Finset L} (hC : C ∈ F'') (hphi : IsPhi F C B) :
    ostrat F'' C ⊆ ostrat F B := by
  intro y hy
  refine mem_ostrat.2 ⟨hphi.2.1 (mem_ostrat.1 hy).1, fun B' hB' hB'B hyB' => ?_⟩
  exact not_subset_of_ssubset hB'B
    (hphi.2.2 B' hB' (subset_of_mem_ostrat hF'' hR hC hy hB' hyB'))

/-- For `F'' ≪ F`, if the open strata of `C ∈ F''` and `B ∈ F` meet, then `B = φ(C)`. -/
theorem isPhi_of_ostrat {F F'' : Finset (Finset L)} (hF : IsFigure F) (hF'' : IsFigure F'')
    (hR : Raff F'' F) {B C : Finset L} {y : L} (hC : C ∈ F'') (hB : B ∈ F)
    (hy : y ∈ ostrat F'' C) (hyB : y ∈ ostrat F B) : IsPhi F C B :=
  ⟨hB, subset_of_mem_ostrat hF'' hR hC hy hB (mem_ostrat.1 hyB).1, fun B' hB' hCB' =>
    least_of_mem_ostrat hF hB hyB B' hB' (hCB' (mem_ostrat.1 hy).1)⟩

/-- **What is true in the Corollaire of page 31** (5.11): conditions b) and c) are equivalent,
by the argument of page 33 (open strata of `F''` and of `F` outside `|G|`). -/
@[montpellier "156-5, 31–33"]
theorem condB_iff_condC {F G G' F'' : Finset (Finset L)} (hF : IsFigure F) (hG : SubFig G F)
    (hF'' : IsFigure F'') (hsub : Subd F'' F) (htr : trace F'' G = G') :
    CondB F G G' F'' ↔ CondC F G F'' := by
  have hG' : ∀ C, C ∈ F'' \ G' ↔ C ∈ F'' ∧ ¬ C ⊆ supp G := by
    intro C
    rw [Finset.mem_sdiff, ← htr, trace, Finset.mem_filter]
    tauto
  have hone : ∀ A ∈ F'' \ G', ∀ B ∈ F, IsPhi F A B → B ∈ F \ G := by
    intro A hA B hB hphi
    refine Finset.mem_sdiff.2 ⟨hB, fun hBG => ((hG' A).1 hA).2 ?_⟩
    exact hphi.2.1.trans (Finset.subset_biUnion_of_mem id hBG)
  have hpart : ∀ {C C' : Finset L} {y : L}, C ∈ F'' → C' ∈ F'' → y ∈ ostrat F'' C →
      y ∈ ostrat F'' C' → C = C' := fun hC hC' hy hy' => Finset.Subset.antisymm
    (least_of_mem_ostrat hF'' hC hy _ hC' (mem_ostrat.1 hy').1)
    (least_of_mem_ostrat hF'' hC' hy' _ hC (mem_ostrat.1 hy).1)
  constructor
  · rintro ⟨-, hex, hinj⟩ B hB
    obtain ⟨hBF, hBG⟩ := Finset.mem_sdiff.1 hB
    obtain ⟨A, hA, hphi⟩ := hex B hB
    have hAF'' := ((hG' A).1 hA).1
    refine ⟨A, hAF'', Finset.Subset.antisymm (ostrat_subset_of_isPhi hF'' hsub.1 hAF'' hphi)
      fun y hy => ?_⟩
    have hyG := not_mem_supp_of_ostrat hF hG hBF hBG hy
    have hyF'' : y ∈ supp F'' := hsub.2 ▸ Finset.mem_biUnion.2 ⟨B, hBF, (mem_ostrat.1 hy).1⟩
    obtain ⟨C₁, hC₁, hyC₁⟩ := Finset.mem_biUnion.1 hyF''
    obtain ⟨C₀, hC₀, hyC₀, hmin⟩ := hF''.1 C₁ hC₁ y hyC₁
    have hyC₀' := mem_ostrat_of_least hyC₀ hmin
    have hC₀G' : C₀ ∈ F'' \ G' := (hG' C₀).2
      ⟨hC₀, fun h => hyG (h hyC₀)⟩
    have hphi₀ := isPhi_of_ostrat hF hF'' hsub.1 hC₀ hBF hyC₀' hy
    exact hinj C₀ hC₀G' A hA B hBF hphi₀ hphi ▸ hyC₀'
  · intro hc
    refine ⟨hone, fun B hB => ?_, fun A₁ hA₁ A₂ hA₂ B hB hp₁ hp₂ => ?_⟩
    · obtain ⟨hBF, hBG⟩ := Finset.mem_sdiff.1 hB
      obtain ⟨C, hC, hCB⟩ := hc B hB
      obtain ⟨y, hy⟩ := hF.2 B hBF
      have hyC : y ∈ ostrat F'' C := hCB ▸ hy
      have hyG := not_mem_supp_of_ostrat hF hG hBF hBG hy
      exact ⟨C, (hG' C).2 ⟨hC, fun h => hyG (h (mem_ostrat.1 hyC).1)⟩,
        isPhi_of_ostrat hF hF'' hsub.1 hC hBF hyC hy⟩
    · obtain ⟨C, hC, hCB⟩ := hc B (hone A₁ hA₁ B hB hp₁)
      have hA₁F'' := ((hG' A₁).1 hA₁).1
      have hA₂F'' := ((hG' A₂).1 hA₂).1
      obtain ⟨y₁, hy₁⟩ := hF''.2 A₁ hA₁F''
      obtain ⟨y₂, hy₂⟩ := hF''.2 A₂ hA₂F''
      have h₁ : y₁ ∈ ostrat F'' C := hCB ▸ ostrat_subset_of_isPhi hF'' hsub.1 hA₁F'' hp₁ hy₁
      have h₂ : y₂ ∈ ostrat F'' C := hCB ▸ ostrat_subset_of_isPhi hF'' hsub.1 hA₂F'' hp₂ hy₂
      exact (hpart hA₁F'' hC hy₁ h₁).trans (hpart hA₂F'' hC hy₂ h₂).symm

end Sets

end Grothendieck.Folder156_5
