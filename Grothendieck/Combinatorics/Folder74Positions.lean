/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Hexagons
import Grothendieck.Attr

/-!
# Folder 74: the position of a bitriangle relative to another, `X₁ ≃ I₁ × I₀` (pages 62–63, 69)

`X` is a pavé (bitriangle) of the cubic graph `Folder69.C` (`Folder74Counts.IsPave`). Page 62
sorts the `120` pavés `Y` by their intersection with `X`: `X` itself, the two pavés disjoint from
`X`, those meeting `X` in a « 2-étoile de triangles » (the two triangles of `X` through a point
`a`, `star X a`), in a « doublet » (two non-linked lines) and in a triangle. Page 69, 6) gives the
canonical bijections `X₁ ≃ I₁ × I₀`, `X₂ ≃ I₂ × I₀` for the two pavés `X₁, X₂` of `S ∖ X`.

## Main results

* (p. 62) the breakdown `1 + 2 + 27 + 54 + 36 = 120` (`page62`), and every pavé falls in one of
  the five classes (`page62_cases`);
* (p. 62) for a point `a` of `X` there are exactly three pavés meeting `X` in `star X a`
  (`page62_star`), and for a doublet of `X` exactly three meeting `X` in it (`page62_doublet`);
* (p. 63) for a triangle of `X` there are exactly six meeting `X` in it (`page63_triangle`);
* (p. 69, 6)) for a pavé `Y` of `S ∖ X`, with `I₁` the three fibres of the shadow map contained in
  `Y` (`fibT`, `mem_fibT`) and `I₀` the three diagonals `σ ∪ σ̄` of the hexagon of the triads with
  `bit(σ) = X` (`diagT`), every line of `Y` lies in one member of each, and each member of `I₁`
  meets each member of `I₀` in one line of `Y` (`page69_6`): the bijection `Y ≃ I₁ × I₀`
  (`page69_equiv`).

## Implementation notes

The `120` pavés are listed as bit masks (`pmask`, found by a program); the list is checked to be
made of pavés and to have no repetition, so it is all of them (`paves_eq`, by
`Folder74Counts.card_paves`). The kernel counts on `X₀` and its two complementary pavés only; the
automorphisms are transitive on the pavés (`Folder74Hexagons.pave_transitive`) and move the
counts (`card_transport`) and the sets `I₁`, `I₀` (`fibT_image`, `diagT_image`). The page reads
`I₀` as the quotient of `I'₁ ∪ I'₂` by the opposition; the diagonal `σ ∪ σ̄` is the class of `σ`.

## Not formalised

The bijection of p. 62 between the bitriangles and the couples `(a, u)`, whose reading is doubtful
(« bijection », « arêtes » uncertain), and the type III triads of p. 63.

## References

* A. Grothendieck, folder 74, pp. 61–64, 68–70; modernised reading
  `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Positions

open Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons

/-! ## The list of the pavés -/

/-- The `120` pavés, as bit masks of their nine lines (found by a program). -/
def pmask : List ℕ :=
  [
    143815, 283339, 562387, 1120483, 2122573, 2491278, 3768560, 3771395, 4236629, 4851094,
    5587176, 5589507, 7143832, 7144966, 7389528, 7390725, 8464741, 9224408, 9225731, 9570726,
    11092328, 11094533, 11829672, 11831814, 12943728, 12946437, 14172592, 14175238, 16629760,
    16827993, 17565338, 18030820, 18032899, 19595924, 19596554, 19964500, 19965193, 21431058,
    21431436, 22045457, 22045772, 23070492, 25366882, 25368709, 25465426, 25465993, 25711249,
    25711690, 26227105, 26228806, 33639017, 34250964, 34252035, 34867882, 36250212, 36251913,
    36864676, 36866314, 37917010, 37917829, 38081122, 38082697, 38285713, 38286406, 38818465,
    38819914, 42369826, 42371212, 42492705, 42494028, 44043052, 50561648, 50564105, 51913392,
    51915786, 54239232, 62919472, 62921740, 63410176, 64516096, 67210353, 67526860, 67527427,
    68684978, 69357898, 69358213, 69480841, 69481030, 69801058, 69802129, 70292641, 70293586,
    71640164, 71641361, 72500388, 72501522, 75801889, 75802708, 76170530, 76171412, 79695156,
    84100200, 84101649, 85206184, 85207570, 89612288, 94377256, 94378516, 95113216, 95727616,
    100845089, 100845656, 101459490, 101460120, 106960420, 106961176, 107819008, 108187648,
    110026752, 117444152
  ]

theorem pmask_length : pmask.length = 120 := rfl

theorem pmask_nodup : pmask.Nodup := by
  decide +kernel

/-- The `i`-th pavé of the list. -/
def pv (i : Fin 120) : Finset (Fin 27) :=
  Finset.univ.filter fun x => (pmask.get (i.cast pmask_length.symm)).testBit x.val

/-- The bit mask of a set of lines. -/
def key (s : Finset (Fin 27)) : ℕ := ∑ x ∈ s, 2 ^ x.val

theorem key_pv : ∀ i, key (pv i) = pmask.get (i.cast pmask_length.symm) := by
  decide +kernel

theorem pv_inj : Function.Injective pv := fun i j h => by
  have := (key_pv i).symm.trans ((congrArg key h).trans (key_pv j))
  exact Fin.cast_injective _ (List.nodup_iff_injective_get.1 pmask_nodup this)

theorem pv_check : ∀ i, Check (pv i) := by
  decide +kernel

/-- The list `pv` is the set of all the pavés. -/
theorem paves_eq : paves = Finset.univ.image pv := by
  symm
  refine Finset.eq_of_subset_of_card_le (fun Y hY => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hY
    exact mem_paves.2 (isPave_of_check (pv_check i))
  · rw [card_paves, Finset.card_image_of_injective _ pv_inj, Finset.card_univ, Fintype.card_fin]

theorem card_filter_paves (P : Finset (Fin 27) → Prop) [DecidablePred P] :
    (paves.filter P).card = (Finset.univ.filter fun i => P (pv i)).card := by
  rw [paves_eq, Finset.filter_image, Finset.card_image_of_injective _ pv_inj]

/-- An automorphism `h` permutes the pavés: a family of pavés defined by `P` has as many members
as the family of their images by `h⁻¹`. -/
theorem card_transport (h : C ≃g C) (P Q : Finset (Fin 27) → Prop) [DecidablePred P]
    [DecidablePred Q] (hPQ : ∀ Y, P (Y.image h) ↔ Q Y) :
    (paves.filter P).card = (paves.filter Q).card := by
  refine Finset.card_nbij' (fun Y => Y.image h.symm) (fun Y => Y.image h) ?_ ?_ ?_ ?_
  · intro Y hY
    rw [Finset.mem_coe, Finset.mem_filter] at hY ⊢
    refine ⟨mem_paves.2 (image_isPave h.symm (mem_paves.1 hY.1)), (hPQ _).1 ?_⟩
    rw [symm_image]
    exact hY.2
  · intro Y hY
    rw [Finset.mem_coe, Finset.mem_filter] at hY ⊢
    exact ⟨mem_paves.2 (image_isPave h (mem_paves.1 hY.1)), (hPQ Y).2 hY.2⟩
  · intro Y _
    exact symm_image h Y
  · intro Y _
    exact image_symm h Y

/-! ## Stars, doublets and triangles -/

/-- The « 2-étoile de triangles » of `a` in `X`: `a` and the lines of `X` linked to it (in a pavé,
the union of the two triangles of `X` through `a`). -/
def star (X : Finset (Fin 27)) (a : Fin 27) : Finset (Fin 27) := insert a (X.filter (C.Adj a))

theorem star_image (h : C ≃g C) (X : Finset (Fin 27)) (a : Fin 27) :
    star (X.image h) (h a) = (star X a).image h := by
  rw [star, star, Finset.image_insert, Finset.filter_image]
  exact congrArg (insert (h a)) (congrArg (Finset.image h)
    (Finset.filter_congr fun z _ => h.map_adj_iff))

theorem inter_image (h : C ≃g C) (X Y : Finset (Fin 27)) :
    X.image h ∩ Y.image h = (X ∩ Y).image h :=
  (Finset.image_inter _ _ h.injective).symm

theorem inter_eq_image_iff (h : C ≃g C) (X Y S : Finset (Fin 27)) :
    X.image h ∩ Y.image h = S.image h ↔ X ∩ Y = S := by
  rw [inter_image]
  exact (Finset.image_injective h.injective).eq_iff

theorem image_mem_triangles (h : C ≃g C) {t : Finset (Fin 27)} (ht : t ∈ triangles) :
    t.image h ∈ triangles := by
  rw [triangles, Finset.mem_filter, Finset.mem_powersetCard] at ht ⊢
  refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ h.injective, ht.1.2]⟩,
    fun x hx y hy hxy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
  exact h.map_adj_iff.2 (ht.2 u hu v hv fun e => hxy (congrArg h e))

theorem image_mem_triangles_iff (h : C ≃g C) (t : Finset (Fin 27)) :
    t.image h ∈ triangles ↔ t ∈ triangles := by
  refine ⟨fun ht => ?_, image_mem_triangles h⟩
  have := image_mem_triangles h.symm ht
  rwa [image_symm] at this

theorem star_iff (h : C ≃g C) (X Y : Finset (Fin 27)) :
    (∃ a ∈ X.image h, X.image h ∩ Y.image h = star (X.image h) a) ↔
      ∃ a ∈ X, X ∩ Y = star X a := by
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [star_image, inter_eq_image_iff] at e
    exact ⟨a, ha, e⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨h a, Finset.mem_image_of_mem h ha, by rw [star_image, inter_eq_image_iff]; exact e⟩

theorem pair_image (h : C ≃g C) (a b : Fin 27) : ({h a, h b} : Finset (Fin 27)) = ({a, b} :
    Finset (Fin 27)).image h := by
  rw [Finset.image_insert, Finset.image_singleton]

theorem doublet_iff (h : C ≃g C) (X Y : Finset (Fin 27)) :
    (∃ a ∈ X.image h, ∃ b ∈ X.image h, a ≠ b ∧ ¬ C.Adj a b ∧ X.image h ∩ Y.image h = {a, b}) ↔
      ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ C.Adj a b ∧ X ∩ Y = {a, b} := by
  constructor
  · rintro ⟨a', ha', b', hb', hab, hn, e⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    rw [pair_image, inter_eq_image_iff] at e
    exact ⟨a, ha, b, hb, fun e' => hab (congrArg h e'), fun e' => hn (h.map_adj_iff.2 e'), e⟩
  · rintro ⟨a, ha, b, hb, hab, hn, e⟩
    refine ⟨h a, Finset.mem_image_of_mem h ha, h b, Finset.mem_image_of_mem h hb,
      fun e' => hab (h.injective e'), fun e' => hn (h.map_adj_iff.1 e'), ?_⟩
    rw [pair_image, inter_eq_image_iff]
    exact e

theorem mem_triangles_iff {t : Finset (Fin 27)} :
    t ∈ triangles ↔ t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → C.Adj x y := by
  rw [triangles, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.1⟩, h.2⟩⟩

theorem doublet_iff_card {X I : Finset (Fin 27)} (hI : I ⊆ X) :
    (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ C.Adj a b ∧ I = {a, b}) ↔
      I.card = 2 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y := by
  constructor
  · rintro ⟨a, -, b, -, hab, hn, rfl⟩
    refine ⟨Finset.card_pair hab, fun x hx y hy => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact C.irrefl
    · exact hn
    · exact fun e => hn e.symm
    · exact C.irrefl
  · rintro ⟨h2, hn⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    have ha : a ∈ ({a, b} : Finset (Fin 27)) := Finset.mem_insert_self _ _
    have hb : b ∈ ({a, b} : Finset (Fin 27)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨a, hI ha, b, hI hb, hab, hn a ha b hb, rfl⟩

/-! ## The computation on `X₀` -/

theorem counts_X₀ :
    (Finset.univ.filter fun i => pv i = X₀).card = 1 ∧
    (Finset.univ.filter fun i => Disjoint X₀ (pv i)).card = 2 ∧
    (Finset.univ.filter fun i => ∃ a ∈ X₀, X₀ ∩ pv i = star X₀ a).card = 27 ∧
    (Finset.univ.filter fun i =>
      (X₀ ∩ pv i).card = 2 ∧ ∀ x ∈ X₀ ∩ pv i, ∀ y ∈ X₀ ∩ pv i, ¬ C.Adj x y).card = 54 ∧
    (Finset.univ.filter fun i => (X₀ ∩ pv i).card = 3 ∧
      ∀ x ∈ X₀ ∩ pv i, ∀ y ∈ X₀ ∩ pv i, x ≠ y → C.Adj x y).card = 36 := by
  decide +kernel

theorem cases_X₀ : ∀ i, pv i = X₀ ∨ Disjoint X₀ (pv i) ∨ (∃ a ∈ X₀, X₀ ∩ pv i = star X₀ a) ∨
    ((X₀ ∩ pv i).card = 2 ∧ ∀ x ∈ X₀ ∩ pv i, ∀ y ∈ X₀ ∩ pv i, ¬ C.Adj x y) ∨
    ((X₀ ∩ pv i).card = 3 ∧ ∀ x ∈ X₀ ∩ pv i, ∀ y ∈ X₀ ∩ pv i, x ≠ y → C.Adj x y) := by
  decide +kernel

theorem star_X₀ : ∀ a ∈ X₀, (Finset.univ.filter fun i => X₀ ∩ pv i = star X₀ a).card = 3 := by
  decide +kernel

theorem doublet_X₀ : ∀ a ∈ X₀, ∀ b ∈ X₀, a ≠ b → ¬ C.Adj a b →
    (Finset.univ.filter fun i => X₀ ∩ pv i = {a, b}).card = 3 := by
  decide +kernel

/-- The six triangles of `X₀`, as bit masks. -/
def tmask : List ℕ := [8929280, 5259264, 8683520, 3178496, 4521984, 2686976]

/-- The `j`-th triangle of `X₀`. -/
def tri (j : Fin 6) : Finset (Fin 27) :=
  Finset.univ.filter fun x => (tmask.getD j 0).testBit x.val

theorem tri_eq : ∀ x ∈ X₀, ∀ y ∈ X₀, ∀ z ∈ X₀, mt x y = true → mt x z = true → mt y z = true →
    ∃ j, ({x, y, z} : Finset (Fin 27)) = tri j := by
  decide +kernel

theorem triangle_X₀ : ∀ j, (Finset.univ.filter fun i => X₀ ∩ pv i = tri j).card = 6 := by
  decide +kernel

/-! ## Page 62 -/

/-- **Page 62.** The `120` bitriangles `Y`, by their position relative to a given one `X`:
`X` itself (`1`), the two disjoint from `X` (`2`), those meeting `X` in a « 2-étoile de
triangles » (`27`), in a doublet (`54`), in a triangle (`36`). -/
@[montpellier "74, 62"]
theorem page62 {X : Finset (Fin 27)} (hX : X ∈ paves) :
    (paves.filter (· = X)).card = 1 ∧
    (paves.filter (Disjoint X)).card = 2 ∧
    (paves.filter fun Y => ∃ a ∈ X, X ∩ Y = star X a).card = 27 ∧
    (paves.filter fun Y => ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ C.Adj a b ∧ X ∩ Y = {a, b}).card = 54 ∧
    (paves.filter fun Y => X ∩ Y ∈ triangles).card = 36 := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  obtain ⟨c1, c2, c3, c4, c5⟩ := counts_X₀
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_transport h _ (· = X₀) fun Y => (Finset.image_injective h.injective).eq_iff,
      card_filter_paves]
    exact c1
  · rw [card_transport h _ (Disjoint X₀) fun Y => Finset.disjoint_image h.injective,
      card_filter_paves]
    exact c2
  · rw [card_transport h _ (fun Y => ∃ a ∈ X₀, X₀ ∩ Y = star X₀ a) fun Y => star_iff h X₀ Y,
      card_filter_paves]
    exact c3
  · rw [card_transport h _ (fun Y => ∃ a ∈ X₀, ∃ b ∈ X₀, a ≠ b ∧ ¬ C.Adj a b ∧ X₀ ∩ Y = {a, b})
      fun Y => doublet_iff h X₀ Y, card_filter_paves, ← c4]
    exact congrArg Finset.card (Finset.filter_congr fun i _ =>
      doublet_iff_card Finset.inter_subset_left)
  · rw [card_transport h _ (fun Y => X₀ ∩ Y ∈ triangles) fun Y => by
      rw [inter_image, image_mem_triangles_iff], card_filter_paves, ← c5]
    exact congrArg Finset.card (Finset.filter_congr fun i _ => mem_triangles_iff)

/-- **Page 62.** Every bitriangle falls in one of the five classes of `page62` (so that
`1 + 2 + 27 + 54 + 36` is the total `120`). -/
@[montpellier "74, 62"]
theorem page62_cases {X Y : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves) :
    Y = X ∨ Disjoint X Y ∨ (∃ a ∈ X, X ∩ Y = star X a) ∨
      (∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ ¬ C.Adj a b ∧ X ∩ Y = {a, b}) ∨ X ∩ Y ∈ triangles := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  have hY' : Y.image h.symm ∈ paves := mem_paves.2 (image_isPave h.symm (mem_paves.1 hY))
  rw [paves_eq] at hY'
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hY'
  have hY'' : Y = (pv i).image h := by rw [hi, symm_image]
  rw [hY'', (Finset.image_injective h.injective).eq_iff, Finset.disjoint_image h.injective,
    star_iff, doublet_iff, inter_image, image_mem_triangles_iff,
    doublet_iff_card Finset.inter_subset_left, mem_triangles_iff]
  exact cases_X₀ i

/-- **Page 62.** For a point `a` of `X`, exactly three bitriangles meet `X` in the union of the
two triangles of `X` through `a`. -/
@[montpellier "74, 62"]
theorem page62_star {X : Finset (Fin 27)} (hX : X ∈ paves) {a : Fin 27} (ha : a ∈ X) :
    (paves.filter fun Y => X ∩ Y = star X a).card = 3 := by
  obtain ⟨h, hXh⟩ := pave_transitive hX
  rw [hXh] at ha
  obtain ⟨a', ha', haa⟩ := Finset.mem_image.1 ha
  have hPQ : ∀ Y : Finset (Fin 27), X ∩ Y.image h = star X a ↔ X₀ ∩ Y = star X₀ a' := fun Y => by
    rw [hXh, ← haa, star_image, inter_eq_image_iff]
  exact (card_transport h (fun Y => X ∩ Y = star X a) (fun Y => X₀ ∩ Y = star X₀ a') hPQ).trans
    ((card_filter_paves _).trans (star_X₀ a' ha'))

/-- **Page 62.** For a doublet `{a, b}` of `X` (`a`, `b` not linked), exactly three bitriangles
meet `X` in `{a, b}`. -/
@[montpellier "74, 62"]
theorem page62_doublet {X : Finset (Fin 27)} (hX : X ∈ paves) {a b : Fin 27} (ha : a ∈ X)
    (hb : b ∈ X) (hab : a ≠ b) (hn : ¬ C.Adj a b) :
    (paves.filter fun Y => X ∩ Y = {a, b}).card = 3 := by
  obtain ⟨h, hXh⟩ := pave_transitive hX
  rw [hXh] at ha hb
  obtain ⟨a', ha', haa⟩ := Finset.mem_image.1 ha
  obtain ⟨b', hb', hbb⟩ := Finset.mem_image.1 hb
  have hPQ : ∀ Y : Finset (Fin 27), X ∩ Y.image h = {a, b} ↔ X₀ ∩ Y = {a', b'} := fun Y => by
    rw [hXh, ← haa, ← hbb, pair_image, inter_eq_image_iff]
  subst haa hbb
  exact (card_transport h (fun Y => X ∩ Y = {h a', h b'}) (fun Y => X₀ ∩ Y = {a', b'})
    hPQ).trans ((card_filter_paves _).trans (doublet_X₀ a' ha' b' hb'
      (fun e => hab (congrArg h e)) fun e => hn (h.map_adj_iff.2 e)))

/-- **Page 63.** For a triangle `t` of `X`, exactly six bitriangles meet `X` in `t`. -/
@[montpellier "74, 63"]
theorem page63_triangle {X t : Finset (Fin 27)} (hX : X ∈ paves) (ht : t ∈ triangles)
    (htX : t ⊆ X) : (paves.filter fun Y => X ∩ Y = t).card = 6 := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  have hPQ : ∀ Y : Finset (Fin 27), X₀.image h ∩ Y.image h = t ↔ X₀ ∩ Y = t.image h.symm :=
    fun Y => by
      have := inter_eq_image_iff h X₀ Y (t.image h.symm)
      rwa [symm_image] at this
  rw [card_transport h (fun Y => X₀.image h ∩ Y = t) (fun Y => X₀ ∩ Y = t.image h.symm) hPQ,
    card_filter_paves]
  have ht'' := mem_triangles_iff.1 (image_mem_triangles h.symm ht)
  have hsub : t.image h.symm ⊆ X₀ := by
    rw [← image_symm h X₀]
    exact Finset.image_subset_image htX
  obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := Finset.card_eq_three.1 ht''.1
  have hx : x ∈ t.image h.symm := e ▸ Finset.mem_insert_self _ _
  have hy : y ∈ t.image h.symm := e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hz : z ∈ t.image h.symm :=
    e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨j, hj⟩ := tri_eq x (hsub hx) y (hsub hy) z (hsub hz)
    ((adj_iff _ _).1 (ht''.2 x hx y hy hxy)) ((adj_iff _ _).1 (ht''.2 x hx z hz hxz))
    ((adj_iff _ _).1 (ht''.2 y hy z hz hyz))
  rw [e, hj]
  exact triangle_X₀ j

/-! ## Page 69, 6): `X₁ ≃ I₁ × I₀` -/

/-- `I₁`: the triads of `Y` whose opposite triad lies in `X`. For a pavé `Y` of `S ∖ X`, these
are the fibres `t̄` of the shadow map `φ_X` contained in `Y` (p. 68, 2); `mem_fibT`). -/
def fibT (X Y : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  triads.filter fun σ => σ ⊆ Y ∧ levF 3 σ ⊆ X

/-- `I₀`: the three diagonals `σ ∪ σ̄` of the hexagon of the triads `σ` with `bit(σ) = X`, the
hexagon formed by `I'₁ ∪ I'₂` (`Folder74Shadows.page70_hexagon`). -/
def diagT (X : Finset (Fin 27)) : Finset (Finset (Fin 27)) :=
  (triads.filter fun ρ => levF 1 ρ = X).image fun ρ => ρ ∪ levF 3 ρ

theorem levF_hex3 (h : C ≃g C) (i : Fin 6) : levF 3 (hex h i) = hex h (i + 3) := by
  rw [hex, levF_image, hexT_opp]
  rfl

/-- The members of `I₁` are the fibres `t̄` of the shadow map, `t` a triad of `X`, lying in `Y`. -/
theorem mem_fibT {X Y σ : Finset (Fin 27)} :
    σ ∈ fibT X Y ↔ ∃ t ∈ triads, t ⊆ X ∧ σ = levF 3 t ∧ σ ⊆ Y := by
  rw [fibT, Finset.mem_filter]
  constructor
  · rintro ⟨hσ, hY, hX⟩
    obtain ⟨h, rfl⟩ := exists_hex hσ
    refine ⟨hex h 3, hex_mem h 3, ?_, ?_, hY⟩
    · rwa [levF_hex3] at hX
    · rw [levF_hex3]
      rfl
  · rintro ⟨t, ht, htX, rfl, hY⟩
    obtain ⟨h, rfl⟩ := exists_hex ht
    rw [levF_hex3] at hY ⊢
    refine ⟨hex_mem h _, hY, ?_⟩
    have e : (0 + 3 + 3 : Fin 6) = 0 := by decide
    rw [levF_hex3, e]
    exact htX

theorem image_mem_triads_iff (h : C ≃g C) (τ : Finset (Fin 27)) :
    τ.image h ∈ triads ↔ τ ∈ triads := by
  refine ⟨fun hτ => ?_, image_mem_triads h⟩
  have := image_mem_triads h.symm hτ
  rwa [image_symm] at this

theorem fibT_image (h : C ≃g C) (X Y : Finset (Fin 27)) :
    fibT (X.image h) (Y.image h) = (fibT X Y).image (Finset.image h) := by
  ext σ
  rw [fibT, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hσ, hY, hX⟩
    refine ⟨σ.image h.symm, Finset.mem_filter.2 ⟨image_mem_triads h.symm hσ, ?_, ?_⟩,
      symm_image h σ⟩
    · rw [← image_symm h Y]
      exact Finset.image_subset_image hY
    · rw [levF_image, ← image_symm h X]
      exact Finset.image_subset_image hX
  · rintro ⟨σ₀, hσ₀, rfl⟩
    obtain ⟨hσ, hY, hX⟩ := Finset.mem_filter.1 hσ₀
    refine ⟨image_mem_triads h hσ, Finset.image_subset_image hY, ?_⟩
    rw [levF_image]
    exact Finset.image_subset_image hX

theorem diagT_image (h : C ≃g C) (X : Finset (Fin 27)) :
    diagT (X.image h) = (diagT X).image (Finset.image h) := by
  ext d
  rw [diagT, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρt, hρX⟩ := Finset.mem_filter.1 hρ
    refine ⟨ρ.image h.symm ∪ levF 3 (ρ.image h.symm), Finset.mem_image.2 ⟨ρ.image h.symm,
      Finset.mem_filter.2 ⟨image_mem_triads h.symm hρt, ?_⟩, rfl⟩, ?_⟩
    · rw [levF_image, hρX, image_symm]
    · rw [Finset.image_union, levF_image, symm_image, symm_image]
  · rintro ⟨d₀, hd₀, rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hd₀
    obtain ⟨hρt, hρX⟩ := Finset.mem_filter.1 hρ
    refine ⟨ρ.image h, Finset.mem_filter.2 ⟨image_mem_triads h hρt, ?_⟩, ?_⟩
    · rw [levF_image, hρX]
    · rw [levF_image, Finset.image_union]

/-- The set of lines with bit mask `n`. -/
def ofMask (n : ℕ) : Finset (Fin 27) := Finset.univ.filter fun x => n.testBit x.val

/-- The two pavés `X₁`, `X₂` of `S ∖ X₀`. -/
def Yk (k : Fin 2) : Finset (Fin 27) := if k = 0 then X₁ else X₂

/-- The fibres of the shadow map on `X₀` contained in `Yk k`. -/
def fibM (k : Fin 2) (j : Fin 3) : Finset (Fin 27) :=
  ofMask ((([[131137, 8322, 4356], [67109384, 33555472, 16779296]] : List (List ℕ)).getD k
    []).getD j 0)

/-- The three diagonals `hexT j ∪ hexT (j + 3)`. -/
def diagM (j : Fin 3) : Finset (Fin 27) := ofMask (([3591, 117583872, 504] : List ℕ).getD j 0)

theorem fib_X₀ : ∀ k, ∀ x ∈ Yk k, ∀ y ∈ Yk k, ∀ z ∈ Yk k, x ≠ y → x ≠ z → y ≠ z →
    mt x y = false → mt x z = false → mt y z = false →
      (levF 3 {x, y, z} ⊆ X₀ ↔ ∃ j, ({x, y, z} : Finset (Fin 27)) = fibM k j) := by
  decide +kernel

theorem fibM_mem : ∀ k j, ((fibM k j).card = 3 ∧ ∀ x ∈ fibM k j, ∀ y ∈ fibM k j, ¬ C.Adj x y) ∧
    fibM k j ⊆ Yk k ∧ levF 3 (fibM k j) ⊆ X₀ := by
  decide +kernel

theorem diag_hexT : ∀ i : Fin 6, ∃ j, hexT i ∪ levF 3 (hexT i) = diagM j := by
  decide +kernel

theorem diag_hexT' : ∀ j : Fin 3, levF 1 (hexT (Fin.castLE (by decide) j)) = X₀ ∧
    hexT (Fin.castLE (by decide) j) ∪ levF 3 (hexT (Fin.castLE (by decide) j)) = diagM j := by
  decide +kernel

theorem hex_refl (i : Fin 6) : hex (SimpleGraph.Iso.refl) i = hexT i :=
  Finset.image_id

/-- The triads with `bit = X₀` are those of the hexagon `hexT`. -/
theorem bit_X₀ {ρ : Finset (Fin 27)} (hρ : ρ ∈ triads) (e : levF 1 ρ = X₀) : ∃ i, ρ = hexT i := by
  have h1 := page65 (hexE SimpleGraph.Iso.refl 0) ⟨ρ, hρ⟩
  rw [reachable_hex] at h1
  have b0 : levF 1 (hexT 0) = X₀ := by
    decide +kernel
  obtain ⟨j, hj⟩ := h1.2 (by
    change levF 1 (hex SimpleGraph.Iso.refl 0) = levF 1 ρ
    rw [hex_refl, b0, e])
  exact ⟨j, (Subtype.ext_iff.1 hj).trans (hex_refl j)⟩

theorem core_X₀ : ∀ k : Fin 2,
    (∀ x ∈ Yk k, ∃ j, x ∈ fibM k j ∧ ∀ j', x ∈ fibM k j' → j' = j) ∧
    (∀ x ∈ Yk k, ∃ j, x ∈ diagM j ∧ ∀ j', x ∈ diagM j' → j' = j) ∧
    (∀ j j', ∃ x ∈ Yk k, x ∈ fibM k j ∧ x ∈ diagM j' ∧
      ∀ y ∈ Yk k, y ∈ fibM k j → y ∈ diagM j' → y = x) ∧
    (∀ j j', fibM k j = fibM k j' → j = j') ∧ ∀ j j', diagM j = diagM j' → j = j' := by
  decide +kernel

theorem mem_fibT_X₀ (k : Fin 2) (σ : Finset (Fin 27)) :
    σ ∈ fibT X₀ (Yk k) ↔ ∃ j, σ = fibM k j := by
  rw [fibT, Finset.mem_filter]
  constructor
  · rintro ⟨hσ, hY, hX⟩
    obtain ⟨h3, hn⟩ := mem_triads.1 hσ
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h3
    have hx : x ∈ ({x, y, z} : Finset (Fin 27)) := Finset.mem_insert_self _ _
    have hy : y ∈ ({x, y, z} : Finset (Fin 27)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hz : z ∈ ({x, y, z} : Finset (Fin 27)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have nm : ∀ {u v}, u ∈ ({x, y, z} : Finset (Fin 27)) → v ∈ ({x, y, z} : Finset (Fin 27)) →
        mt u v = false := fun hu hv => Bool.eq_false_iff.2 fun e => hn _ hu _ hv ((adj_iff _ _).2 e)
    exact (fib_X₀ k x (hY hx) y (hY hy) z (hY hz) hxy hxz hyz (nm hx hy) (nm hx hz)
      (nm hy hz)).1 hX
  · rintro ⟨j, rfl⟩
    obtain ⟨h1, h2, h3⟩ := fibM_mem k j
    exact ⟨mem_triads.2 h1, h2, h3⟩

theorem mem_diagT_X₀ (d : Finset (Fin 27)) : d ∈ diagT X₀ ↔ ∃ j, d = diagM j := by
  rw [diagT, Finset.mem_image]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hρt, hρX⟩ := Finset.mem_filter.1 hρ
    obtain ⟨i, rfl⟩ := bit_X₀ hρt hρX
    exact diag_hexT i
  · rintro ⟨j, rfl⟩
    exact ⟨_, Finset.mem_filter.2 ⟨hexT_mem _, (diag_hexT' j).1⟩, (diag_hexT' j).2⟩

/-- The statement of `page69_6` on `X₀`. -/
theorem page69_6_X₀ (k : Fin 2) :
    (fibT X₀ (Yk k)).card = 3 ∧ (diagT X₀).card = 3 ∧
      (∀ x ∈ Yk k, ∃! σ, σ ∈ fibT X₀ (Yk k) ∧ x ∈ σ) ∧
      (∀ x ∈ Yk k, ∃! d, d ∈ diagT X₀ ∧ x ∈ d) ∧
      ∀ σ ∈ fibT X₀ (Yk k), ∀ d ∈ diagT X₀, ∃! x, x ∈ Yk k ∧ x ∈ σ ∧ x ∈ d := by
  obtain ⟨c1, c2, c3, i1, i2⟩ := core_X₀ k
  have e1 : fibT X₀ (Yk k) = Finset.univ.image (fibM k) := by
    ext σ
    rw [mem_fibT_X₀, Finset.mem_image]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, hj.symm⟩, fun ⟨j, _, hj⟩ => ⟨j, hj.symm⟩⟩
  have e2 : diagT X₀ = Finset.univ.image diagM := by
    ext d
    rw [mem_diagT_X₀, Finset.mem_image]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, hj.symm⟩, fun ⟨j, _, hj⟩ => ⟨j, hj.symm⟩⟩
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_, fun σ hσ d hd => ?_⟩
  · rw [e1, Finset.card_image_of_injective _ fun j j' => i1 j j', Finset.card_univ,
      Fintype.card_fin]
  · rw [e2, Finset.card_image_of_injective _ fun j j' => i2 j j', Finset.card_univ,
      Fintype.card_fin]
  · obtain ⟨j, hj, hu⟩ := c1 x hx
    refine ⟨fibM k j, ⟨(mem_fibT_X₀ k _).2 ⟨j, rfl⟩, hj⟩, ?_⟩
    rintro σ ⟨hσ, hxσ⟩
    obtain ⟨j', rfl⟩ := (mem_fibT_X₀ k σ).1 hσ
    rw [hu j' hxσ]
  · obtain ⟨j, hj, hu⟩ := c2 x hx
    refine ⟨diagM j, ⟨(mem_diagT_X₀ _).2 ⟨j, rfl⟩, hj⟩, ?_⟩
    rintro d ⟨hd, hxd⟩
    obtain ⟨j', rfl⟩ := (mem_diagT_X₀ d).1 hd
    rw [hu j' hxd]
  · obtain ⟨j, rfl⟩ := (mem_fibT_X₀ k σ).1 hσ
    obtain ⟨j', rfl⟩ := (mem_diagT_X₀ d).1 hd
    obtain ⟨x, hx, h1, h2, hu⟩ := c3 j j'
    exact ⟨x, ⟨hx, h1, h2⟩, fun y ⟨hy, hy1, hy2⟩ => hu y hy hy1 hy2⟩

theorem mem_image_image (h : C ≃g C) {F : Finset (Finset (Fin 27))} {σ : Finset (Fin 27)} :
    σ ∈ F.image (Finset.image h) ↔ σ.image h.symm ∈ F := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨σ₀, hσ₀, rfl⟩
    rwa [image_symm]
  · exact fun hσ => ⟨_, hσ, symm_image h σ⟩

theorem existsUnique_image (h : C ≃g C) {F : Finset (Finset (Fin 27))} {x : Fin 27}
    (H : ∃! σ, σ ∈ F ∧ x ∈ σ) : ∃! σ, σ ∈ F.image (Finset.image h) ∧ h x ∈ σ := by
  obtain ⟨σ, ⟨hσ, hx⟩, hu⟩ := H
  refine ⟨σ.image h, ⟨Finset.mem_image_of_mem _ hσ, Finset.mem_image_of_mem _ hx⟩, ?_⟩
  rintro τ ⟨hτ, hxτ⟩
  obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 hτ
  rw [hu τ₀ ⟨hτ₀, h.injective.mem_finset_image.1 hxτ⟩]

/-- **Page 69, 6).** Let `X` be a pavé and `Y` one of the two pavés `X₁, X₂` of `S ∖ X`. Let `I₁`
be the set of the three triads of `Y` that are fibres of the shadow map (`fibT X Y`), and `I₀` the
set of the three diagonals of the hexagon of the triads `σ` with `bit(σ) = X` (`diagT X`). Every
line of `Y` lies in exactly one member of `I₁` and in exactly one member of `I₀`, and every member
of `I₁` meets every member of `I₀` in exactly one line of `Y`: the map `Y → I₁ × I₀` is a
bijection (`page69_equiv`). -/
@[montpellier "74, 69"]
theorem page69_6 {X Y : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves)
    (hYX : Y ⊆ Finset.univ \ X) :
    (fibT X Y).card = 3 ∧ (diagT X).card = 3 ∧ (∀ x ∈ Y, ∃! σ, σ ∈ fibT X Y ∧ x ∈ σ) ∧
      (∀ x ∈ Y, ∃! d, d ∈ diagT X ∧ x ∈ d) ∧
      ∀ σ ∈ fibT X Y, ∀ d ∈ diagT X, ∃! x, x ∈ Y ∧ x ∈ σ ∧ x ∈ d := by
  obtain ⟨h, rfl⟩ := pave_transitive hX
  have hY' : Y.image h.symm ∈ paves := mem_paves.2 (image_isPave h.symm (mem_paves.1 hY))
  have hd : Disjoint X₀ (Y.image h.symm) := by
    rw [← image_symm h X₀]
    exact (Finset.disjoint_image h.symm.injective).2
      (Finset.disjoint_of_subset_right hYX Finset.disjoint_sdiff)
  obtain ⟨k, hk⟩ : ∃ k, Y.image h.symm = Yk k := by
    rcases disj_X₀ hY' hd with e | e
    exacts [⟨0, e⟩, ⟨1, e⟩]
  have hYe : Y = (Yk k).image h := by rw [← hk, symm_image]
  rw [hYe, fibT_image, diagT_image]
  obtain ⟨c1, c2, c3, c4, c5⟩ := page69_6_X₀ k
  have inj := Finset.image_injective (f := h) h.injective
  refine ⟨by rw [Finset.card_image_of_injective _ inj, c1],
    by rw [Finset.card_image_of_injective _ inj, c2], fun x hx => ?_, fun x hx => ?_,
    fun σ hσ d hd => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact existsUnique_image h (c3 y hy)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact existsUnique_image h (c4 y hy)
  · obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨x, ⟨hx, h1, h2⟩, hu⟩ := c5 σ₀ hσ₀ d₀ hd₀
    refine ⟨h x, ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ h1,
      Finset.mem_image_of_mem _ h2⟩, ?_⟩
    rintro y ⟨hy, hy1, hy2⟩
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hy
    rw [hu y₀ ⟨hy₀, h.injective.mem_finset_image.1 hy1, h.injective.mem_finset_image.1 hy2⟩]

/-- The map `Y → I₁ × I₀` of `page69_6`: a line goes to the member of `I₁` and to the diagonal
of `I₀` containing it. -/
noncomputable def page69_map {X Y : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves)
    (hYX : Y ⊆ Finset.univ \ X) (x : {x // x ∈ Y}) :
    {σ // σ ∈ fibT X Y} × {d // d ∈ diagT X} :=
  (⟨_, ((page69_6 hX hY hYX).2.2.1 x.val x.property).exists.choose_spec.1⟩,
    ⟨_, ((page69_6 hX hY hYX).2.2.2.1 x.val x.property).exists.choose_spec.1⟩)

theorem page69_map_spec {X Y : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves)
    (hYX : Y ⊆ Finset.univ \ X) (x : {x // x ∈ Y}) :
    x.val ∈ (page69_map hX hY hYX x).1.val ∧ x.val ∈ (page69_map hX hY hYX x).2.val :=
  ⟨((page69_6 hX hY hYX).2.2.1 x.val x.property).exists.choose_spec.2,
    ((page69_6 hX hY hYX).2.2.2.1 x.val x.property).exists.choose_spec.2⟩

theorem page69_map_bijective {X Y : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves)
    (hYX : Y ⊆ Finset.univ \ X) : Function.Bijective (page69_map hX hY hYX) := by
  obtain ⟨-, -, H1, H2, H3⟩ := page69_6 hX hY hYX
  constructor
  · intro x y e
    obtain ⟨hx1, hx2⟩ := page69_map_spec hX hY hYX x
    obtain ⟨hy1, hy2⟩ := page69_map_spec hX hY hYX y
    rw [← e] at hy1 hy2
    exact Subtype.ext ((H3 _ (page69_map hX hY hYX x).1.property _
      (page69_map hX hY hYX x).2.property).unique ⟨x.property, hx1, hx2⟩ ⟨y.property, hy1, hy2⟩)
  · rintro ⟨⟨σ, hσ⟩, ⟨d, hd⟩⟩
    obtain ⟨x, ⟨hx, h1, h2⟩, -⟩ := H3 σ hσ d hd
    obtain ⟨hx1, hx2⟩ := page69_map_spec hX hY hYX ⟨x, hx⟩
    refine ⟨⟨x, hx⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · exact (H1 x hx).unique ⟨(page69_map hX hY hYX ⟨x, hx⟩).1.property, hx1⟩ ⟨hσ, h1⟩
    · exact (H2 x hx).unique ⟨(page69_map hX hY hYX ⟨x, hx⟩).2.property, hx2⟩ ⟨hd, h2⟩

/-- **Page 69, 6).** The canonical bijections `X₁ ≃ I₁ × I₀`, `X₂ ≃ I₂ × I₀`. -/
noncomputable def page69_equiv {X Y : Finset (Fin 27)} (hX : X ∈ paves) (hY : Y ∈ paves)
    (hYX : Y ⊆ Finset.univ \ X) : {x // x ∈ Y} ≃ {σ // σ ∈ fibT X Y} × {d // d ∈ diagT X} :=
  Equiv.ofBijective _ (page69_map_bijective hX hY hYX)

end Grothendieck.Folder74Positions
