/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_7Supports
import Grothendieck.Attr

/-!
# Folder 156-7, pages 99–100: the Lemme and its Corollaire for a realisation by points

The Lemme of page 99 (7.27) says that for a subdivision `F ≼ X` of a multistrate, `X°` is the
supremum, in the supports, of the `X'°`, `X'` running over the interior strates `F̃°` of `F`;
the Corollaire of page 100 (7.28) is the inclusion `⊂` in the form « a `Z` disjoint from every
`omb(X')°` is disjoint from `omb(X)°` ». For ateliers they are false (`lemme99_false`,
`Folder156_7Supports.lean`): there `F ≼ X` is `F ≪ X` with `supp F = supp X`, and the witness
has both cosupports empty.

Page 100 then takes a realisation by points `X ↦ |X|`, `𝓜 → 𝔓(P)`, with the conditions
`Supp¹_P` (`X ∥ Y ⟺ |X| ∩ |Y| = ∅`) and `Supp²_P` (every point is some `|X|`) of page 80, under
which, for `F ≪ X`, « la condition `F ≼ X` signifie simplement que `|F| = |X|` », and stops
after the first inclusion of its (a). In that setting both statements hold.

## Main results

* `Atelier.img_subset_of_ll`: `X ≪ Y ⇒ |X| ⊂ |Y|` (condition (i)_𝓜 of page 73), from
  `Supp¹_P`, `Supp²_P` and At L 2.
* `Atelier.exists_lieu_mem`: a point of `|Y|` lies in `|w|` for a lieu `w ≪ Y` (condition
  (v)_𝓜 of page 73), from the same.
* `Atelier.lemme99_points`: the Lemme of page 99, `X° = Supp omb(X)°` (the definition of
  page 99), for `F ≼ X` read as `F ≪ X` and `|F| = |X|`, under At L 2 and At L 3.
* `Atelier.cor100_points`: the Corollaire of page 100 in the same setting.

The proof is ours; the page gives the reduction to lieux and points. A point of `|V|`, `V` an
interior lieu of `X`, lies in `|F|`, hence in `|w|` for a lieu `w` interior to the least strate
`X'` of `F` above it (At 6). If `X' ≪̊ X`, the point is in `|omb(X')°|`; otherwise `w` refines a
strate `Y < X`, so `w` is interior to a strate of `X` other than `X`, and At L 3 makes `V` and
`w` disjoint, which `Supp¹_P` forbids.
-/

@[expose] public section

namespace Grothendieck.Folder156_7

namespace Atelier

open Grothendieck.Folder156_6.Atelier (IsMult depl Compat Disj IntLl mem_depl compat_of_le)

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉} {P : Type*} {f : Mult 𝔉 → Set P}

/-- Page 100: `F ≼ X` for a realisation by points, `F ≪ X` and `|F| = |X|`. -/
@[montpellier "156-7, 100"]
def SubdivPts (A : Atelier 𝔉) (f : Mult 𝔉 → Set P) (F : 𝔉) (X : Mult 𝔉) : Prop :=
  A.ll F X.val ∧ img f (deplM F) = f X

section Real

variable (h1 : ∀ X Y, parM X Y ↔ f X ∩ f Y = ∅) (h2 : ∀ p : P, ∃ X, f X = {p})
include h1 h2

/-- (i)_𝓜 of page 73 from `Supp¹_P`, `Supp²_P` and At L 2: `X ≪ Y ⇒ |X| ⊂ |Y|`. -/
@[montpellier "156-7, 73"]
theorem img_subset_of_ll (hL2 : A.AtL2) {X Y : Mult 𝔉} (h : A.ll X.val Y.val) : f X ⊆ f Y := by
  intro p hp
  by_contra hpY
  obtain ⟨Z, hZ⟩ := h2 p
  have hZY : parM Z Y := (h1 Z Y).2 (by
    rw [hZ, Set.singleton_inter_eq_empty]
    exact hpY)
  have hZX : parM Z X := (hL2 Z.val X.val Z.property X.property).2 fun z hz x hx =>
    (hL2 Z.val Y.val Z.property Y.property).1 hZY z hz x ⟨hx.1, A.ll_trans _ _ _ hx.2 h⟩
  have := (h1 Z X).1 hZX
  rw [hZ, Set.singleton_inter_eq_empty] at this
  exact this hp

/-- (v)_𝓜 of page 73 from `Supp¹_P`, `Supp²_P` and At L 2: a point of `|Y|` lies in `|w|` for
some lieu `w ≪ Y`. -/
@[montpellier "156-7, 73"]
theorem exists_lieu_mem (hL2 : A.AtL2) {Y : Mult 𝔉} {p : P} (hp : p ∈ f Y) :
    ∃ w : Mult 𝔉, A.IsLieu w.val ∧ A.ll w.val Y.val ∧ p ∈ f w := by
  obtain ⟨Z, hZ⟩ := h2 p
  have hZY : ¬ parM Z Y := fun h => by
    have := (h1 Z Y).1 h
    rw [hZ, Set.singleton_inter_eq_empty] at this
    exact this hp
  have : ¬ ∀ z ∈ A.omb Z.val, ∀ y ∈ A.omb Y.val, Disj z y := fun h =>
    hZY ((hL2 Z.val Y.val Z.property Y.property).2 h)
  push Not at this
  obtain ⟨z, hz, w, hw, hzw⟩ := this
  let z' : Mult 𝔉 := ⟨z, A.isMult_of_isLieu hz.1⟩
  let w' : Mult 𝔉 := ⟨w, A.isMult_of_isLieu hw.1⟩
  have hne : (f z' ∩ f w').Nonempty := Set.ne_empty_iff_nonempty.1 fun h => hzw ((h1 z' w').2 h)
  obtain ⟨q, hqz, hqw⟩ := hne
  have hq : q = p := by
    have := img_subset_of_ll h1 h2 hL2 (X := z') (Y := Z) hz.2 hqz
    rw [hZ] at this
    exact this
  exact ⟨w', hw.1, hw.2, hq ▸ hqw⟩

/-- The key step: for `F ≼ X` by points, `|omb(X)°| ⊂ ⋃_{X' ∈ F̃°} |omb(X')°|`. -/
theorem img_ombIntM_subset (hL2 : A.AtL2) (hL3 : A.AtL3) {F : 𝔉} {X : Mult 𝔉}
    (hF : SubdivPts A f F X) :
    img f (A.ombIntM X.val) ⊆ img f (⋃ X' ∈ A.interiorStrates F X, A.ombIntM X'.val) := by
  intro p hp
  obtain ⟨V, hV, hpV⟩ := mem_img.1 hp
  have hpX : p ∈ img f (deplM F) := by
    rw [hF.2]
    exact img_subset_of_ll h1 h2 hL2 hV.2.1 hpV
  obtain ⟨Y, hY, hpY⟩ := mem_img.1 hpX
  obtain ⟨w, hw, hwY, hpw⟩ := exists_lieu_mem h1 h2 hL2 hpY
  have hwF : A.ll w.val F := A.ll_trans _ _ _ hwY (A.at0 _ _ hY)
  obtain ⟨Y₀, ⟨hY₀F, hwY₀⟩, hY₀min⟩ := A.at6 w.val F w.property hwF
  have hwY₀i : IntLl A.ll w.val Y₀ := ⟨hwY₀, fun Y' hY' hwY' hY'Y₀ => le_antisymm hY'Y₀
    (hY₀min ⟨mem_depl.2 ⟨hY', hY'Y₀.trans (mem_depl.1 hY₀F).2⟩, hwY'⟩)⟩
  let Y₀' : Mult 𝔉 := ⟨Y₀, (mem_depl.1 hY₀F).1⟩
  have hY₀X : A.ll Y₀ X.val := A.ll_trans _ _ _ (A.at0 _ _ (mem_depl.1 hY₀F).2) hF.1
  by_cases hint : IntLl A.ll Y₀ X.val
  · refine mem_img.2 ⟨w, Set.mem_biUnion (x := Y₀') ⟨(mem_depl.1 hY₀F).2, hint⟩ ⟨hw, hwY₀i⟩, hpw⟩
  · exfalso
    have : ∃ Y', IsMult Y' ∧ A.ll Y₀ Y' ∧ Y' ≤ X.val ∧ Y' ≠ X.val := by
      by_contra hc
      push Not at hc
      exact hint ⟨hY₀X, fun Y' hY' hll hle => hc Y' hY' hll hle⟩
    obtain ⟨Y', hY', hY₀Y', hY'X, hY'ne⟩ := this
    have hwX : A.ll w.val X.val :=
      A.ll_trans _ _ _ hwY₀ (A.ll_trans _ _ _ hY₀Y' (A.at0 _ _ hY'X))
    obtain ⟨Y'', ⟨hY''X, hwY''⟩, hY''min⟩ := A.at6 w.val X.val w.property hwX
    have hY''Y' : Y'' ≤ Y' :=
      hY''min ⟨mem_depl.2 ⟨hY', hY'X⟩, A.ll_trans _ _ _ hwY₀ hY₀Y'⟩
    have hY''ne : X.val ≠ Y'' := fun he =>
      hY'ne (le_antisymm hY'X (by rw [he]; exact hY''Y'))
    have hwi : IntLl A.ll w.val Y'' := ⟨hwY'', fun Z hZ hwZ hZY'' => le_antisymm hZY''
      (hY''min ⟨mem_depl.2 ⟨hZ, hZY''.trans (mem_depl.1 hY''X).2⟩, hwZ⟩)⟩
    have hd : Disj V.val w.val := hL3 X.val Y'' X.property (mem_depl.1 hY''X).1
      (compat_of_le le_rfl (mem_depl.1 hY''X).2) hY''ne V.val hV w.val ⟨hw, hwi⟩
    have := (h1 V w).1 hd
    exact (Set.eq_empty_iff_forall_notMem.1 this) p ⟨hpV, hpw⟩

/-- **Lemme** (page 99) (7.27), for a realisation by points (page 100): with `Supp¹_P`,
`Supp²_P` (page 80), At L 2 and At L 3, if `F ≪ X` and `|F| = |X|`, then
`X° = Sup_{X' ∈ F̃°} X'°` in the supports, `X° = Supp omb(X)°` as on page 99. -/
@[montpellier "156-7, 99–100"]
theorem lemme99_points (hL2 : A.AtL2) (hL3 : A.AtL3) {F : 𝔉} {X : Mult 𝔉}
    (hF : SubdivPts A f F X) :
    supp parM (A.ombIntM X.val) =
      supp parM (⋃ X' ∈ A.interiorStrates F X, A.ombIntM X'.val) := by
  refine Set.Subset.antisymm ((supp_subset_supp_iff h1 h2).2
    (img_ombIntM_subset h1 h2 hL2 hL3 hF)) ((supp_subset_supp_iff h1 h2).2 ?_)
  refine img_mono (Set.iUnion₂_subset fun X' hX' => ?_)
  rintro W ⟨hW, hWX'⟩
  exact ⟨hW, A.at7 W.val X'.val X.val W.property X'.property X.property hWX' hX'.2⟩

/-- **Corollaire** (page 100) (7.28), for a realisation by points: under the hypotheses of
`lemme99_points`, a `Z` disjoint from `omb(X')°` for every `X' ∈ F̃°` is disjoint from
`omb(X)°`. -/
@[montpellier "156-7, 100"]
theorem cor100_points (hL2 : A.AtL2) (hL3 : A.AtL3) {F : 𝔉} {X : Mult 𝔉}
    (hF : SubdivPts A f F X) (Z : Mult 𝔉)
    (hZ : ∀ X' ∈ A.interiorStrates F X, ∀ V ∈ A.ombIntM X'.val, parM Z V) :
    ∀ V ∈ A.ombIntM X.val, parM Z V := by
  intro V hV
  refine (h1 Z V).2 (Set.eq_empty_iff_forall_notMem.2 fun p ⟨hpZ, hpV⟩ => ?_)
  obtain ⟨W, hW, hpW⟩ :=
    mem_img.1 (img_ombIntM_subset h1 h2 hL2 hL3 hF (mem_img.2 ⟨V, hV, hpV⟩))
  obtain ⟨X', hX', hWX'⟩ := Set.mem_iUnion₂.1 hW
  exact (Set.eq_empty_iff_forall_notMem.1 ((h1 Z W).1 (hZ X' hX' W hWX'))) p ⟨hpZ, hpW⟩

end Real

end Atelier

end Grothendieck.Folder156_7
