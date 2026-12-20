/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder69Count432
import Grothendieck.Attr
import Mathlib.Data.Finset.Sort

/-!
# Folder 69, page 61: the « 5 bases » of row 8°

Row 8° of the table of page 61 reads « `5` base | `Ens₅` | `𝔖₅`, card. `5! = 120 = 2³·3·5` |
`2⁴·3³ = 27·16 = 432 = 6·72` | `1, 1, 5, 5, 5, 10` » (`27·16 = 432` overwritten). The last
column, like the whole transcription of the page, is a machine reading (first pass of
27 September 2026, second reading on the facsimile of 5 December 2026), checked by no reader. A
base is a set of six pairwise skew lines, and a 5-base is read here as a set of five lines
contained in a base (page 67 counts them, `B'₅(C) = 27·16·10·6·2 : 5! = 432`, with automorphism
group `𝔖₅`). This file proves the number `432` and the list `1, 1, 5, 5, 5, 10` as the orbit
decomposition of the 27 lines under the stabiliser of a 5-base: both agree with the page. Row 3°
(ordered skew pairs) has the same number and the same list, and the proof explains why.

The graph is `Folder69.C` (two lines joined when they meet); « skew » means distinct and not
joined.

## Main results

* `card_fiveBases`: there are `432` five-element sets of lines contained in a base.
* `fiveOf`, `fiveEquiv`: the 5-bases are in bijection with the ordered skew pairs `(ℓ, m)`, by
  `(ℓ, m) ↦` the five lines skew to `ℓ` and meeting `m`; conversely `ℓ` is the only line
  completing a 5-base `S` to a base (`recover_l`) and `m` the only line meeting the five lines
  of `S` (`recover_m`). For `S = {a₁, …, a₅}` this is `(ℓ, m) = (a₆, b₆)`.
* `stab_iff`: an automorphism of `C` preserves `fiveOf ℓ m` iff it fixes `ℓ` and `m`.
* `orbit_fiveBase`, `orbit_sizes_fiveBase` (row 8°): for a 5-base `S`, two lines lie in one orbit
  of the automorphisms of `C` preserving `S` iff they have the same type `typ S` (the line
  completing `S` to a base; the line meeting all of `S`; meeting exactly one line of `S`;
  meeting exactly four; in `S`; meeting exactly two), and the types have `1, 1, 5, 5, 5, 10`
  elements.

## Implementation notes

The bijection with ordered skew pairs is the edition's, after the proposition of page 67 (an
ordered skew pair `(x, y)` determines a base `b ∋ x` with `y` in the opposite base); through it
the orbits are those of row 3° (`Folder69Skew.orbit_ordered`), proved there with the tables
`gTab`, `hTab`, `tTab` of explicit automorphisms, which are reused here. The finite facts are
decided by the kernel (`decide +kernel`) on the adjacency table `Folder69Skew.mt`: the five lines
of `fiveOf ℓ m` are pairwise skew (`five_skew_of`), `ℓ` and `m` are recovered from them
(`recover_all`), and every 5-base is a `fiveOf` (`completeB_eq`, over the increasingly ordered
five-element sets of pairwise skew lines skew to a line `x`). The type `typ` is
compared with the type `cls` of row 3° at `(a₀, a₁)` only (`typ_base`), then transported by
automorphisms (`typ_map`).

## Not formalised

The order `120` of the stabiliser (third column) and the group `W(E₆)` itself. That the page's
« 5 base » means a 5-subset of a base is the edition's reading: not every five pairwise skew
lines lie in a base (`a₀, a₁, a₂, a₃, c₄₅` do not), and a program, outside Lean, finds `648` sets
of five pairwise skew lines, of which `432` lie in a base.

## References

* A. Grothendieck, folder 69, p. 61, row 8° (machine reading of 2026-12-05,
  `transcripts/69/batch-04.fr.tex`, not checked by a reader), and p. 67 (`B'₅(C)`)
-/

@[expose] public section

namespace Grothendieck.Folder69Five

open Grothendieck.Folder69 Grothendieck.Folder69Skew

/-! ### Bases and 5-bases -/

/-- A base: six pairwise skew lines. -/
def IsBase (B : Finset (Fin 27)) : Prop := B.card = 6 ∧ ∀ u ∈ B, ∀ v ∈ B, ¬ C.Adj u v

/-- A 5-base: a five-element set of lines contained in a base. -/
def IsFiveBase (S : Finset (Fin 27)) : Prop := S.card = 5 ∧ ∃ B, IsBase B ∧ S ⊆ B

/-- The lines skew to `l` and meeting `m`. -/
def fiveOf (l m : Fin 27) : Finset (Fin 27) :=
  Finset.univ.filter fun v => ¬ C.Adj v l ∧ C.Adj v m

/-- Boolean form of membership in `fiveOf`. -/
def fiveB (l m v : Fin 27) : Bool := !mt v l && mt v m

theorem mem_fiveOf {l m v : Fin 27} : v ∈ fiveOf l m ↔ fiveB l m v = true := by
  simp [fiveOf, fiveB, adj_iff]

theorem five_card_of : ∀ l m : Fin 27, l ≠ m → mt l m = false →
    ((List.finRange 27).filter (fiveB l m)).length = 5 := by
  decide +kernel

theorem five_skew_of : ∀ l m : Fin 27, l ≠ m → mt l m = false →
    ∀ u : Fin 27, fiveB l m u = true → ∀ v : Fin 27, fiveB l m v = true → mt u v = false := by
  decide +kernel

/-- For a skew pair `(l, m)`, five lines are skew to `l` and meet `m`. -/
theorem card_fiveOf {l m : Fin 27} (h : Cᶜ.Adj l m) : (fiveOf l m).card = 5 := by
  rw [← five_card_of l m (skew_iff.1 h).1 (skew_iff.1 h).2, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange 27).filter _)]
  congr 1
  ext v
  simp [mem_fiveOf]

/-- **`fiveOf l m` is a 5-base**: with `l`, it is a base. -/
theorem isFiveBase_fiveOf {l m : Fin 27} (h : Cᶜ.Adj l m) : IsFiveBase (fiveOf l m) := by
  have hl : l ∉ fiveOf l m := by
    rw [mem_fiveOf, fiveB, (skew_iff.1 h).2]
    simp
  have sk : ∀ u ∈ fiveOf l m, ∀ v ∈ fiveOf l m, ¬ C.Adj u v := fun u hu v hv => by
    rw [adj_iff, five_skew_of l m (skew_iff.1 h).1 (skew_iff.1 h).2 u (mem_fiveOf.1 hu) v
      (mem_fiveOf.1 hv)]
    simp
  have hx : ∀ u ∈ fiveOf l m, ¬ C.Adj u l := fun u hu => (Finset.mem_filter.1 hu).2.1
  refine ⟨card_fiveOf h, insert l (fiveOf l m),
    ⟨by rw [Finset.card_insert_of_notMem hl, card_fiveOf h], ?_⟩, Finset.subset_insert _ _⟩
  intro u hu v hv
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact C.irrefl
  · exact fun e => hx v hv e.symm
  · exact hx u hu
  · exact sk u hu v hv

/-! ### Recovering `l` and `m` -/

/-- Boolean form of « `v` lies outside `fiveOf l m` and meets none of its lines ». -/
def outB (l m v : Fin 27) : Bool :=
  !fiveB l m v && (List.finRange 27).all fun w => !fiveB l m w || !mt v w

/-- Boolean form of « `v` meets every line of `fiveOf l m` ». -/
def allB (l m v : Fin 27) : Bool := (List.finRange 27).all fun w => !fiveB l m w || mt v w

theorem recover_all : ∀ l m : Fin 27, l ≠ m → mt l m = false → ∀ v : Fin 27,
    outB l m v = (v == l) ∧ allB l m v = (v == m) := by
  decide +kernel

/-- **`l` is the only line completing `fiveOf l m` to a base.** -/
theorem recover_l {l m : Fin 27} (h : Cᶜ.Adj l m) (v : Fin 27) :
    (v ∉ fiveOf l m ∧ ∀ w ∈ fiveOf l m, ¬ C.Adj v w) ↔ v = l := by
  rw [show (v = l) ↔ (v == l) = true by simp,
    ← (recover_all l m (skew_iff.1 h).1 (skew_iff.1 h).2 v).1]
  simp only [outB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, mem_fiveOf, adj_iff]
  refine and_congr (by simp) (forall_congr' fun z => ?_)
  cases fiveB l m z <;> cases mt v z <;> simp

/-- **`m` is the only line meeting the five lines of `fiveOf l m`.** -/
theorem recover_m {l m : Fin 27} (h : Cᶜ.Adj l m) (v : Fin 27) :
    (∀ w ∈ fiveOf l m, C.Adj v w) ↔ v = m := by
  rw [show (v = m) ↔ (v == m) = true by simp,
    ← (recover_all l m (skew_iff.1 h).1 (skew_iff.1 h).2 v).2]
  simp only [allB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    mem_fiveOf, adj_iff]
  refine forall_congr' fun z => ?_
  cases fiveB l m z <;> cases mt v z <;> simp

theorem fiveOf_injective {l m l' m' : Fin 27} (h : Cᶜ.Adj l m) (h' : Cᶜ.Adj l' m')
    (e : fiveOf l m = fiveOf l' m') : l = l' ∧ m = m' :=
  ⟨(recover_l h' l).1 (by rw [← e]; exact (recover_l h l).2 rfl),
    (recover_m h' m).1 (by rw [← e]; exact (recover_m h m).2 rfl)⟩

/-! ### Every 5-base is a `fiveOf` -/

/-- The first line meeting `a, b, c, d, e`. -/
def topB (a b c d e : Fin 27) : Fin 27 :=
  ((List.finRange 27).find? fun v => mt v a && mt v b && mt v c && mt v d && mt v e).getD 0

/-- Boolean check that `{a, b, c, d, e} = fiveOf x m` for `m = topB a b c d e` skew to `x`. -/
def compB (x a b c d e : Fin 27) : Bool :=
  topB a b c d e != x && !mt x (topB a b c d e) &&
    (List.finRange 27).all fun v =>
      fiveB x (topB a b c d e) v == (v == a || v == b || v == c || v == d || v == e)

/-- Boolean form of « `e ≠ x`, `e` is skew to `x`, and `e` is greater than and skew to every
line of `l` ». -/
def guard (x : Fin 27) (l : List (Fin 27)) (e : Fin 27) : Bool :=
  x != e && !mt x e && l.all fun y => decide (y < e) && !mt y e

/-- The check `compB` over all increasing five-element sets of pairwise skew lines skew to a
sixth line `x`. -/
def completeB : Bool :=
  (List.finRange 27).all fun x =>
  (List.finRange 27).all fun a => !guard x [] a ||
  (List.finRange 27).all fun b => !guard x [a] b ||
  (List.finRange 27).all fun c => !guard x [a, b] c ||
  (List.finRange 27).all fun d => !guard x [a, b, c] d ||
  (List.finRange 27).all fun e => !guard x [a, b, c, d] e || compB x a b c d e

theorem completeB_eq : completeB = true := by
  decide +kernel

/-- The kernel check: for five increasing pairwise skew lines, all skew to a sixth line `x`,
the line meeting all five is skew to `x` and the five are the lines skew to `x` meeting it. -/
theorem complete_all {x a b c d e : Fin 27} (ha : guard x [] a = true)
    (hb : guard x [a] b = true) (hc : guard x [a, b] c = true)
    (hd : guard x [a, b, c] d = true) (he : guard x [a, b, c, d] e = true) :
    compB x a b c d e = true := by
  have k := completeB_eq
  simp only [completeB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true'] at k
  have nf : ∀ {p : Bool}, p = true → ¬ p = false := fun h => by simp [h]
  exact (((((k x a).resolve_left (nf ha) b).resolve_left (nf hb) c).resolve_left (nf hc)
    d).resolve_left (nf hd) e).resolve_left (nf he)

/-- **Every 5-base is `fiveOf l m` for a skew pair `(l, m)`.** -/
theorem exists_of_isFiveBase {S : Finset (Fin 27)} (hS : IsFiveBase S) :
    ∃ l m, Cᶜ.Adj l m ∧ S = fiveOf l m := by
  obtain ⟨hc, B, ⟨hB6, hB⟩, hSB⟩ := hS
  obtain ⟨x, hxB, hxS⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := B) (by omega)
  have hs : ∀ i, S.orderEmbOfFin hc i ∈ S := fun i => S.orderEmbOfFin_mem hc i
  have sk : ∀ i j, mt (S.orderEmbOfFin hc i) (S.orderEmbOfFin hc j) = false := fun i j => by
    have := hB _ (hSB (hs i)) _ (hSB (hs j))
    rwa [adj_iff, Bool.not_eq_true] at this
  have xk : ∀ i, mt x (S.orderEmbOfFin hc i) = false := fun i => by
    have := hB _ hxB _ (hSB (hs i))
    rwa [adj_iff, Bool.not_eq_true] at this
  have xn : ∀ i, x ≠ S.orderEmbOfFin hc i := fun i e => hxS (e ▸ hs i)
  have lt : ∀ i j : Fin 5, i < j → S.orderEmbOfFin hc i < S.orderEmbOfFin hc j :=
    fun i j h => (S.orderEmbOfFin hc).strictMono h
  have l01 := lt 0 1 (by decide)
  have l02 := lt 0 2 (by decide)
  have l03 := lt 0 3 (by decide)
  have l04 := lt 0 4 (by decide)
  have l12 := lt 1 2 (by decide)
  have l13 := lt 1 3 (by decide)
  have l14 := lt 1 4 (by decide)
  have l23 := lt 2 3 (by decide)
  have l24 := lt 2 4 (by decide)
  have l34 := lt 3 4 (by decide)
  have k := complete_all (x := x) (a := S.orderEmbOfFin hc 0) (b := S.orderEmbOfFin hc 1)
    (c := S.orderEmbOfFin hc 2) (d := S.orderEmbOfFin hc 3) (e := S.orderEmbOfFin hc 4)
    (by simp [guard, xn, xk]) (by simp [guard, xn, xk, sk, l01])
    (by simp [guard, xn, xk, sk, l02, l12]) (by simp [guard, xn, xk, sk, l03, l13, l23])
    (by simp [guard, xn, xk, sk, l04, l14, l24, l34])
  simp only [compB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at k
  obtain ⟨⟨hne, hmt⟩, hall⟩ := k
  refine ⟨x, _, skew_iff.2 ⟨fun e => hne e.symm, hmt⟩, ?_⟩
  ext v
  rw [mem_fiveOf, hall v, ← Finset.mem_coe, ← S.range_orderEmbOfFin hc, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hv
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (((h | h) | h) | h) | h <;> exact ⟨_, h.symm⟩

/-! ### The count `432` -/

/-- **5-bases and ordered skew pairs are in bijection**, by `(l, m) ↦` the lines skew to `l`
and meeting `m`. -/
noncomputable def fiveEquiv :
    {p : Fin 27 × Fin 27 // Cᶜ.Adj p.1 p.2} ≃ {S : Finset (Fin 27) // IsFiveBase S} :=
  Equiv.ofBijective (fun p => ⟨fiveOf p.val.1 p.val.2, isFiveBase_fiveOf p.prop⟩)
    ⟨fun p q e => by
      have := fiveOf_injective p.prop q.prop (congrArg Subtype.val e)
      exact Subtype.ext (Prod.ext this.1 this.2),
    fun S => by
      obtain ⟨l, m, h, e⟩ := exists_of_isFiveBase S.prop
      exact ⟨⟨(l, m), h⟩, Subtype.ext e.symm⟩⟩

/-- **Row 8° of page 61, the number `432`**: there are `432` five-element sets of lines
contained in a base. -/
@[montpellier "69, 61"]
theorem card_fiveBases : Nat.card {S : Finset (Fin 27) // IsFiveBase S} = 432 := by
  rw [← Nat.card_congr fiveEquiv, Folder69Count.card_orderedSkewPairs]

/-! ### The stabiliser and its orbits -/

theorem mem_fiveOf_map (f : C ≃g C) (l m v : Fin 27) :
    f v ∈ fiveOf (f l) (f m) ↔ v ∈ fiveOf l m := by
  simp [fiveOf, f.map_adj_iff]

/-- An automorphism carries `fiveOf l m` to `fiveOf (f l) (f m)`. -/
theorem fiveOf_map (f : C ≃g C) (l m : Fin 27) :
    (fiveOf l m).map f.toEquiv.toEmbedding = fiveOf (f l) (f m) := by
  ext v
  obtain ⟨w, rfl⟩ := f.surjective v
  rw [Finset.mem_map, mem_fiveOf_map]
  exact ⟨fun ⟨a, ha, e⟩ => f.injective e ▸ ha, fun h => ⟨w, h, rfl⟩⟩

/-- **The stabiliser of `fiveOf l m` is the stabiliser of `(l, m)`.** -/
theorem stab_iff {l m : Fin 27} (h : Cᶜ.Adj l m) (f : C ≃g C) :
    (∀ v, f v ∈ fiveOf l m ↔ v ∈ fiveOf l m) ↔ f l = l ∧ f m = m := by
  constructor
  · intro hf
    have back : ∀ w ∈ fiveOf l m, f.symm w ∈ fiveOf l m := fun w hw =>
      (hf _).1 (by rwa [f.apply_symm_apply])
    refine ⟨(recover_l h (f l)).1 ⟨fun e => ((recover_l h l).2 rfl).1 ((hf l).1 e),
      fun w hw => ?_⟩, (recover_m h (f m)).1 fun w hw => ?_⟩
    · rw [← f.apply_symm_apply w, f.map_adj_iff]
      exact ((recover_l h l).2 rfl).2 _ (back w hw)
    · rw [← f.apply_symm_apply w, f.map_adj_iff]
      exact (recover_m h m).2 rfl _ (back w hw)
  · rintro ⟨hl, hm⟩ v
    have := mem_fiveOf_map f l m v
    rwa [hl, hm] at this

/-- The orbits of the stabiliser of `fiveOf l m` are those of row 3° for `(l, m)`. -/
theorem orbit_fiveOf {l m : Fin 27} (h : Cᶜ.Adj l m) (u v : Fin 27) :
    (∃ f : C ≃g C, (∀ w, f w ∈ fiveOf l m ↔ w ∈ fiveOf l m) ∧ f u = v) ↔
      cls l m u = cls l m v := by
  rw [← orbit_ordered h]
  simp only [stab_iff h, and_assoc]

/-- The type of a line `v` with respect to a 5-base `S`: `4` if `v ∈ S`; otherwise, by the
number of lines of `S` it meets, `0 ↦ 0` (the line completing `S` to a base), `5 ↦ 1`,
`1 ↦ 2`, `4 ↦ 3`, `2 ↦ 5` (other numbers do not occur). -/
def typ (S : Finset (Fin 27)) (v : Fin 27) : Fin 6 :=
  if v ∈ S then 4 else
    match (S.filter (C.Adj v)).card with
    | 0 => 0
    | 1 => 2
    | 4 => 3
    | 5 => 1
    | _ => 5

theorem typ_map (f : C ≃g C) (S : Finset (Fin 27)) (v : Fin 27) :
    typ (S.map f.toEquiv.toEmbedding) (f v) = typ S v := by
  have h1 : f v ∈ S.map f.toEquiv.toEmbedding ↔ v ∈ S := Finset.mem_map' _
  have h2 : ((S.map f.toEquiv.toEmbedding).filter (C.Adj (f v))).card =
      (S.filter (C.Adj v)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext w
    simp [f.map_adj_iff]
  simp only [typ, h1, h2]

theorem typ_base : ∀ v : Fin 27, typ (fiveOf 0 1) v = cls 0 1 v := by
  decide +kernel

/-- For a skew pair `(l, m)`, the type `typ` with respect to `fiveOf l m` is the type `cls` of
row 3° for `(l, m)`. -/
theorem typ_fiveOf {l m : Fin 27} (h : Cᶜ.Adj l m) (v : Fin 27) :
    typ (fiveOf l m) v = cls l m v := by
  obtain ⟨k, hk0, hk1⟩ := exists_iso_of_skew h
  rw [← hk0, ← hk1, ← fiveOf_map, ← k.apply_symm_apply v, typ_map, typ_base, cls, cls,
    sig_map]

/-- **Row 8° of page 61, the orbits.** For a 5-base `S`, two lines lie in one orbit of the
automorphisms of the 27-line graph preserving `S` iff they have the same type: the line
completing `S` to a base; the line meeting the five lines of `S`; meeting exactly one, four,
or two lines of `S`; in `S`. -/
@[montpellier "69, 61"]
theorem orbit_fiveBase {S : Finset (Fin 27)} (hS : IsFiveBase S) (u v : Fin 27) :
    (∃ f : C ≃g C, (∀ w, f w ∈ S ↔ w ∈ S) ∧ f u = v) ↔ typ S u = typ S v := by
  obtain ⟨l, m, h, rfl⟩ := exists_of_isFiveBase hS
  rw [orbit_fiveOf h, typ_fiveOf h, typ_fiveOf h]

/-- **Row 8° of page 61, the list `1, 1, 5, 5, 5, 10`**: the sizes of the six orbits of
`orbit_fiveBase`. -/
@[montpellier "69, 61"]
theorem orbit_sizes_fiveBase {S : Finset (Fin 27)} (hS : IsFiveBase S) :
    (List.finRange 6).map (fun i => (Finset.univ.filter fun v => typ S v = i).card) =
      [1, 1, 5, 5, 5, 10] := by
  obtain ⟨l, m, h, rfl⟩ := exists_of_isFiveBase hS
  simp only [typ_fiveOf h]
  exact orbit_sizes_ordered h

end Grothendieck.Folder69Five
