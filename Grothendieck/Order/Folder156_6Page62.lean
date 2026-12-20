/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_234
public import Grothendieck.Order.Folder156_Versions
import Grothendieck.Attr

/-!
# Folder 156-6, p. 62: At 9 alone does not give (1.58)

The second Corollaire of page 62 (number 6.10 of `docs/geometrie-des-formes/chapter-6-ateliers.md`)
says that, in an arbitrary atelier, the stability of disjointness under refinement (1.58),
`F ∥ G`, `F' ≪ F`, `G' ≪ G ⇒ F' ∥ G'`, holds as soon as At 9 does. It is false.

The witness has four multistrates `a`, `b`, `x`, `y`, no two of them comparable for `≤`, with
`x ≪ a` and `y ≪ b`, and `a ≬ b` the only compatible pair of distinct elements. Its figures are
`∅`, `{a}`, `{b}`, `{a, b}`, `{x}`, `{y}`: six elements. The lieux are `{x}` and `{y}`; they are
not compatible, so At 9 holds because its hypothesis never does, while `{a} ∥ {b}` is refined by
`{x}` and `{y}`, which are not disjoint.

## Main results

* `atelierN4`: the atelier, by the construction of 156-7 (`MLambdaOrd.atelier`) read in the
  second mouture (`Folder156_Versions.toSecond`), hence At 1 to At 7.
* `atelierN4_at8`, `atelierN4_at9`: it satisfies At 8 and At 9.
* `page62_cor2_false`: (1.58) fails in it. The statement holds with Atens 2 added
  (`Atelier.disj_of_ll_of_atens2`) or from At 11 (`Atelier.disj_of_ll`).
* `atelierN4_not_atL2`: At L 2 of 156-7 (page 20) fails in it, so At 9 alone does not give At L 2.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 59–62 (reading
  `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

open Atelier (IsMult Compat Disj IntLl not_isMult_of_isBot)
open Grothendieck.Folder156_7 (MLambdaOrd)
open Grothendieck.Folder156_7.MLambdaOrd (Fig FigLl tilde tilde_le_tilde tilde_le_iff isMult_tilde
  isMult_iff compat_tilde figLl_tilde intLl_tilde)

/-- The four multistrates of the witness. -/
inductive N4
  /-- The first multistrate of the disjoint pair. -/
  | a
  /-- The second multistrate of the disjoint pair. -/
  | b
  /-- The lieu refining `a`. -/
  | x
  /-- The lieu refining `b`. -/
  | y
  deriving DecidableEq, Fintype

namespace N4

/-- The order `≤` is equality. -/
instance : PartialOrder N4 where
  le p q := p = q
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := Eq.trans h1 h2
  le_antisymm _ _ h _ := h

instance (p q : N4) : Decidable (p ≤ q) := inferInstanceAs (Decidable (p = q))

/-- The refinement `≪`: equality, `x ≪ a` and `y ≪ b`. -/
def ll (p q : N4) : Prop := p = q ∨ (p = x ∧ q = a) ∨ (p = y ∧ q = b)

instance : DecidableRel ll := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The compatibility `≬`: equality, and `a ≬ b`. -/
def compat (p q : N4) : Prop := p = q ∨ (p = a ∧ q = b) ∨ (p = b ∧ q = a)

instance : DecidableRel compat := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance (p q : N4) : Decidable (Folder156_7.IntLlD ll p q) :=
  inferInstanceAs (Decidable (ll p q ∧ ∀ q', q' ≤ q → ll p q' → q' = q))

/-- The lieu refining a multistrate. -/
def pt : N4 → N4
  | a => x
  | b => y
  | x => x
  | y => y

theorem pt_lieu : ∀ p : N4, pt p = x ∨ pt p = y := by decide +kernel

theorem pt_ll : ∀ p : N4, ll (pt p) p := by decide +kernel

theorem pt_intLl : ∀ p : N4, Folder156_7.IntLlD ll (pt p) p := by decide +kernel

theorem pt_eq_of_compat : ∀ p q : N4, compat (pt p) (pt q) → pt p = pt q := by decide +kernel

theorem eq_of_ll_lieu : ∀ z p q : N4, (z = x ∨ z = y) → q ≤ z → ll p q → p = z := by
  decide +kernel

theorem mΛ1' : ∀ Y X X' Z : N4, ll Y X → X' ≤ X → ll Z Y → ll Z X' →
    (∃ Y', Y' ≤ Y ∧ ll Y' X' ∧ ll Z Y') ∧ (Y ≤ X → ∃ Y', Y' ≤ Y ∧ Y' ≤ X' ∧ ll Z Y') := by
  decide +kernel

theorem mΛ5' : ∀ X Y Z : N4, compat X Y → ll Z X → ll Z Y → ∃ Z', ll Z Z' ∧ Z' ≤ X ∧ Z' ≤ Y := by
  decide +kernel

end N4

/-- The data `N4`, with `Λ = 𝓜`, satisfy MΛ 0 to MΛ 5, and `≪` is an order. -/
theorem hN4 : MLambdaOrd N4 N4.ll N4.compat Set.univ where
  mΛ0 _ _ h := Or.inl h
  mΛ1 Y X X' Z h1 h2 _ h4 h5 := N4.mΛ1' Y X X' Z h1 h2 h4 h5
  mΛ2 X := ⟨X, Set.mem_univ X, by revert X; decide +kernel⟩
  mΛ3 X Z _ := by revert X Z; decide +kernel
  mΛ4 := by decide +kernel
  mΛ5 X Y Z h _ := N4.mΛ5' X Y Z h
  ll_trans := by decide +kernel
  ll_antisymm := by decide +kernel

/-- The atelier of the figures of `N4`: At 1 to At 7. -/
def atelierN4 : Atelier (Fig N4 N4.compat) := Folder156_Versions.toSecond (MLambdaOrd.atelier hN4)

theorem atelierN4_ll {F G : Fig N4 N4.compat} : atelierN4.ll F G ↔ FigLl N4.ll F.val G.val :=
  Iff.rfl

/-- `x̃` and `ỹ` are lieux. -/
theorem isLieu_tilde_N4 {z : N4} (hz : z = N4.x ∨ z = N4.y) : atelierN4.IsLieu (tilde hN4 z) := by
  refine ⟨fun hb => not_isMult_of_isBot hb (isMult_tilde hN4 z), fun G hG => ?_⟩
  have key : ∀ p ∈ G.val, p = z := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := atelierN4_ll.1 hG p hp
    exact N4.eq_of_ll_lieu z p q hz (Set.mem_Iic.1 hq) hpq
  by_cases hzG : z ∈ G.val
  · exact Or.inr (le_antisymm (fun p hp => Set.mem_Iic.2 (key p hp).le)
      ((tilde_le_iff hN4).2 hzG))
  · refine Or.inl fun K p hp => absurd ?_ hzG
    rw [← key p hp]
    exact hp

/-- The lieu of `X̃` given by `N4.pt`. -/
theorem pt_mem_omb (p : N4) : tilde hN4 (N4.pt p) ∈ atelierN4.omb (tilde hN4 p) :=
  ⟨isLieu_tilde_N4 (N4.pt_lieu p), atelierN4_ll.2 ((figLl_tilde hN4).2 (N4.pt_ll p))⟩

/-- The witness satisfies At 8. -/
theorem atelierN4_at8 : atelierN4.At8 := by
  intro X hX
  obtain ⟨p, rfl⟩ := (isMult_iff hN4).1 hX
  exact ⟨tilde hN4 (N4.pt p), isLieu_tilde_N4 (N4.pt_lieu p),
    (intLl_tilde hN4).2 (N4.pt_intLl p)⟩

/-- The witness satisfies At 9: two multistrates never have all their lieux pairwise disjoint. -/
theorem atelierN4_at9 : atelierN4.At9 := by
  intro X Y hX hY h
  obtain ⟨p, rfl⟩ := (isMult_iff hN4).1 hX
  obtain ⟨q, rfl⟩ := (isMult_iff hN4).1 hY
  have hd : Disj (tilde hN4 (N4.pt p)) (tilde hN4 (N4.pt q)) :=
    h _ (pt_mem_omb p) _ (pt_mem_omb q)
  have he : N4.pt p = N4.pt q := N4.pt_eq_of_compat p q ((compat_tilde hN4).1 hd.1)
  have hb : IsBot (tilde hN4 (N4.pt p)) :=
    hd.2 _ le_rfl ((tilde_le_tilde hN4).2 he.le)
  exact absurd (isMult_tilde hN4 (N4.pt p)) (not_isMult_of_isBot hb)

/-- `ã ∥ b̃`. -/
theorem disj_ab : Disj (tilde hN4 N4.a) (tilde hN4 N4.b) := by
  refine ⟨(compat_tilde hN4).2 (by decide +kernel), fun H h1 h2 K p hp => ?_⟩
  have ha : p ≤ N4.a := Set.mem_Iic.1 (h1 hp)
  have hb : p ≤ N4.b := Set.mem_Iic.1 (h2 hp)
  have key : ∀ p : N4, p ≤ N4.a → ¬ p ≤ N4.b := by decide +kernel
  exact absurd hb (key p ha)

/-- `x̃` and `ỹ` are not disjoint: they are not compatible. -/
theorem not_disj_xy : ¬ Disj (tilde hN4 N4.x) (tilde hN4 N4.y) := fun h =>
  absurd ((compat_tilde hN4).1 h.1) (by decide +kernel)

/-- **Page 62, second Corollaire (6.10), is false**: « validité de (1.58), si `𝔉` satisfait
At 9 ». The six-element atelier `atelierN4` satisfies At 1 to At 9, and in it `ã ∥ b̃`, `x̃ ≪ ã`,
`ỹ ≪ b̃`, but `x̃` and `ỹ` are not disjoint. -/
@[montpellier "156-6, 62"]
theorem page62_cor2_false : atelierN4.At8 ∧ atelierN4.At9 ∧
    ¬ ∀ F G F' G' : Fig N4 N4.compat, Disj F G → atelierN4.ll F' F → atelierN4.ll G' G →
      Disj F' G' :=
  ⟨atelierN4_at8, atelierN4_at9, fun h => not_disj_xy (h _ _ _ _ disj_ab
    (pt_mem_omb N4.a).2 (pt_mem_omb N4.b).2)⟩

/-- At L 2 of 156-7 (page 20) fails in the witness: At 1 to At 9 do not give it. -/
theorem atelierN4_not_atL2 : ¬ (Folder156_Versions.toThird atelierN4).AtL2 := fun h =>
  not_disj_xy ((h _ _ (isMult_tilde hN4 N4.a) (isMult_tilde hN4 N4.b)).1 disj_ab _
    (pt_mem_omb N4.a) _ (pt_mem_omb N4.b))

end Grothendieck.Folder156_6
