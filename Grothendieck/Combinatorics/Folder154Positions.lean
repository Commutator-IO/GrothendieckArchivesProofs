/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 154, pages 1, 2 and 4: positions close to a pseudo-line, and the free ends

Page 1 describes the positions close to a pseudo-line `D_i` of the system `Σ`, stable and
sub-stable, which surround the supersingular vertex of `𝒳₀` or the supersingular face of `𝒳₁` and
`𝒳₁'`. Page 2 counts the « bouts libres » of the red pictures on the boundary of that face:
`6 (n - 1)` or `2 (n - 1)` on `𝒳₁` according to the parity of `n`, and always `2 (n - 1)` on `𝒳₁'`.

## The model of the positions

`D_i` carries `m` vertices and `m` edges. A position `D` close to `D_i` crosses it once, on an edge
(`D` stable) or at a vertex (`D` sub-stable). The crossing point travels along `D_i`; after one
tour `D` leans on the other side of `D_i`, after two tours it is back (this is the half-turn of
`Folder154Transport`). So the positions are numbered by `ℤ/4m`, `p` lying on the facet `p mod 2m`
of `D_i`, an edge for `p` even and a vertex for `p` odd.

## The model of the free ends

`Σ` is simple, with `n` lines. The boundary of the face of `D` is the curve of the two banks of
`D`, a polygon; its vertices are the points where `D` meets `Σ`, on the two banks, and each of them,
the crossing with `D_i` apart, is the end of one red line. `D` has `n` crossings if it is stable,
`n - 1` if it passes through a double point (`crossings`): this is the number of sides between the
two points of the polygon over the crossing of `D` with `D_i`. The note of page 2 places the arc
along which the face meets the supersingular face at equal distance from these two points. Lengths
are counted in quarters of a side: the arc is `[2h - e, 2h + e]`, the vertices are the multiples of
`4`, and `e = 2` for an arc of length `1`, `e = 1` for `1/2`, `e = 0` for a point. The free ends are
the vertices in the closed arc (`ends`). For `n ≥ 3` none of them lies over the crossing with `D_i`
(`arcEnds_subset`); for `n = 2` the two ends of a sub-stable arc of length `1` do.

## Main results

* `card_stable`, `card_substable`, `card_position`, `kind_add_one`, `facet_eq_iff`: `2m` stable and
  `2m` sub-stable positions, alternating, `4m` in all, two for each facet of `D_i`;
* `four_mul_lt`: `m ≤ n - 1`, so the order `4m` of the vertex of `𝒳₀` is less than `4n`. As read,
  page 1 writes « d'ordre `4n` »; with the numbers of the same page it is `4 (n - 1)` for a simple
  system;
* `ends_substable₁`, `ends_stable₁`, `freeEnds₁`: the free ends of `𝒳₁`, face by face and in all,
  with their places (`arcEnds_two_of_odd`, `arcEnds_of_even`);
* `ends_substable₁'`, `ends_stable₁'`, `freeEnds₁'`: those of `𝒳₁'`. For `n` even a sub-stable face
  gives `0` and a stable one `1`, and the contrary for `n` odd, which is the reading adopted for the
  digit written over on page 2;
* `card_flags`, `flagPair_injective`: the `2m` flags `(s, a)` of `D_i` of page 4, a pair of opposite
  boundaries between neighbouring positions being one flag.

## What is not proved

That topological pseudo-lines close to `D_i` form this cycle, and that the red pictures inside the
faces have these ends. The equal distance is the page's choice, taken as a definition; for a stable
position the page only says that its face touches the supersingular face at a vertex of `𝒳₁`, and we
place this point by the same rule. How the ends are joined across the boundary is not treated.

## References

* A. Grothendieck, Folder 154, pp. 1, 2, 4 (reading `transcripts/154/154.modern.tex`)
* J. Hessler, *The Workshop behind the Sketch*, December 2026: the count `4 nᵢ` against the `4n` of
  page 1, and the reading `0` of the digit of page 2
-/

@[expose] public section

namespace Grothendieck.Folder154Positions

/-! ## The positions close to `D_i` -/

section Positions

variable {m : ℕ}

/-- The kind of the position number `p`: `0` if it is stable (the crossing point is on an edge of
`D_i`), `1` if it is sub-stable (the crossing point is a vertex). -/
@[montpellier "154, 1"]
def kind (m : ℕ) : ZMod (4 * m) →+* ZMod 2 :=
  ZMod.castHom (Dvd.dvd.mul_right (by decide) m) (ZMod 2)

/-- The facet of `D_i`, vertex or edge, on which the crossing point lies. -/
@[montpellier "154, 1"]
def facet (m : ℕ) : ZMod (4 * m) →+* ZMod (2 * m) :=
  ZMod.castHom (Nat.mul_dvd_mul_right (by decide) m) (ZMod (2 * m))

/-- Stable and sub-stable positions alternate. -/
@[montpellier "154, 1"]
theorem kind_add_one (p : ZMod (4 * m)) : kind m (p + 1) = kind m p + 1 := by simp

/-- Two positions have the same crossing facet when they are equal or opposite, that is when they
lean on the two sides of `D_i`. -/
@[montpellier "154, 1"]
theorem facet_eq_iff (hm : 0 < m) (p q : ZMod (4 * m)) :
    facet m q = facet m p ↔ q = p ∨ q = p + (2 * m : ℕ) := by
  have : NeZero (4 * m) := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨d, rfl⟩ : ∃ d, q = p + d := ⟨q - p, by ring⟩
    rw [map_add, add_eq_left, ← ZMod.natCast_zmod_val d, map_natCast,
      ZMod.natCast_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hd := ZMod.val_lt d
    have hk2 : k < 2 := by
      by_contra hc
      have : 2 * m * 2 ≤ 2 * m * k := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [← ZMod.natCast_zmod_val d, hk]
    interval_cases k
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · rfl
    · rw [map_add, map_natCast, ZMod.natCast_self, add_zero]

/-- The opposite position is of the same kind. -/
theorem kind_opposite (p : ZMod (4 * m)) : kind m (p + (2 * m : ℕ)) = kind m p := by
  rw [map_add, map_natCast, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl]; simp

variable [NeZero m]

instance : NeZero (4 * m) := ⟨by have := NeZero.ne m; omega⟩

/-- `4m` positions in all: the order of the supersingular vertex of `𝒳₀`. -/
@[montpellier "154, 1"]
theorem card_position (m : ℕ) [NeZero m] : Fintype.card (ZMod (4 * m)) = 4 * m := ZMod.card _

omit [NeZero m] in
theorem card_kind_eq (c d : ZMod 2) (h : d = c + 1) :
    {p : ZMod (4 * m) | kind m p = c}.ncard = {p : ZMod (4 * m) | kind m p = d}.ncard := by
  refine Set.ncard_congr (fun p _ => p + 1) ?_ ?_ ?_
  · intro p hp; rw [Set.mem_ofPred_eq, kind_add_one, hp, h]
  · intro p q _ _ h; exact add_right_cancel h
  · intro p hp
    refine ⟨p - 1, ?_, by simp⟩
    rw [Set.mem_ofPred_eq] at hp ⊢
    rw [map_sub, hp, h, map_one]; simp

/-- There are `2m` stable positions close to `D_i`. -/
@[montpellier "154, 1"]
theorem card_stable (m : ℕ) [NeZero m] : {p : ZMod (4 * m) | kind m p = 0}.ncard = 2 * m := by
  have h1 := card_kind_eq (m := m) 0 1 (by decide)
  have h2 := Set.ncard_add_ncard_compl {p : ZMod (4 * m) | kind m p = 0}
  have h3 : {p : ZMod (4 * m) | kind m p = 0}ᶜ = {p : ZMod (4 * m) | kind m p = 1} := by
    ext p
    have : ∀ c : ZMod 2, ¬ c = 0 ↔ c = 1 := by decide
    exact this _
  rw [h3, ← h1, Nat.card_zmod] at h2
  omega

/-- There are `2m` sub-stable positions close to `D_i`: « `2n_i`, où `n_i` est le nombre de sommets
sur `D_i` ». -/
@[montpellier "154, 1"]
theorem card_substable (m : ℕ) [NeZero m] : {p : ZMod (4 * m) | kind m p = 1}.ncard = 2 * m := by
  rw [← card_kind_eq (m := m) 0 1 (by decide), card_stable]

omit [NeZero m] in
/-- If the `m` vertices of `D_i` have orders `ν j ≥ 2` and carry together the `n - 1` other lines,
the number `4m` of positions close to `D_i` is less than `4n`. As read, page 1 writes that the
supersingular vertices of `𝒳₀` are of order `4n`. -/
@[montpellier "154, 1"]
theorem four_mul_lt {n : ℕ} (ν : Fin m → ℕ) (h2 : ∀ j, 2 ≤ ν j) (hs : ∑ j, (ν j - 1) + 1 = n) :
    4 * m < 4 * n := by
  have : ∑ _j : Fin m, 1 ≤ ∑ j, (ν j - 1) :=
    Finset.sum_le_sum fun j _ => by have := h2 j; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

omit [NeZero m] in
/-- When all the vertices of `D_i` are double, `m = n - 1` and the order is `4 (n - 1)`. -/
@[montpellier "154, 1"]
theorem four_mul_eq_of_simple {n : ℕ} (ν : Fin m → ℕ) (h2 : ∀ j, ν j = 2)
    (hs : ∑ j, (ν j - 1) + 1 = n) : 4 * m = 4 * (n - 1) := by
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

/-- The flags of `D_i`, « paires `(s, a)` », are numbered by `ℤ/2m`, the flag `q` being formed of
the consecutive facets `q` and `q + 1`: there are `2m` of them. -/
@[montpellier "154, 4"]
theorem card_flags (m : ℕ) [NeZero m] : Nat.card (ZMod (2 * m)) = 2 * m := Nat.card_zmod _

omit [NeZero m] in
/-- The boundary between the positions `p` and `p + 1` and the opposite one give the same flag of
`D_i`, and only these two do. -/
@[montpellier "154, 4"]
theorem boundary_flag_iff (hm : 0 < m) (p q : ZMod (4 * m)) :
    (facet m q = facet m p ∧ facet m (q + 1) = facet m (p + 1)) ↔
      q = p ∨ q = p + (2 * m : ℕ) := by
  rw [← facet_eq_iff hm, map_add, map_add, add_left_inj, and_self]

omit [NeZero m] in
/-- For `m ≥ 2` a flag of `D_i` is known by its vertex and its edge, taken as a pair. -/
@[montpellier "154, 4"]
theorem flagPair_injective (hm : 2 ≤ m) :
    Function.Injective fun q : ZMod (2 * m) => s(q, q + 1) := by
  intro q q' h
  rw [Sym2.eq_iff] at h
  rcases h with h | ⟨h1, h2⟩
  · exact h.1
  · have : ((2 : ℕ) : ZMod (2 * m)) = 0 := by push_cast; linear_combination h2 - h1
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega

/-- For `m = 1`, one vertex and one edge on `D_i`, the two flags have the same pair. -/
@[montpellier "154, 4"]
theorem flagPair_fails : ¬ Function.Injective fun q : ZMod (2 * 1) => s(q, q + 1) := by
  intro h; exact absurd (@h 0 1 (by decide)) (by decide)

end Positions

/-! ## The free ends -/

section FreeEnds

/-- The places of the free ends on the arc of centre the point at equal distance from the two
points over the crossing with `D_i`, and of half-length `e`; `h` sides separate these two points,
which are at `0` and `4h`. Unit: a quarter of a side. -/
@[montpellier "154, 2"]
def arcEnds (h e : ℤ) : Finset ℤ := (Finset.Icc (2 * h - e) (2 * h + e)).filter (4 ∣ ·)

/-- The number of free ends on the arc. -/
@[montpellier "154, 2"]
def ends (h e : ℤ) : ℕ := (arcEnds h e).card

/-- `h` even: one end, « au milieu de l'arête incidente commune ». -/
@[montpellier "154, 2"]
theorem arcEnds_of_even {h e : ℤ} (hh : Even h) (h0 : 0 ≤ e) (h2 : e ≤ 2) :
    arcEnds h e = {2 * h} := by
  obtain ⟨k, rfl⟩ := hh
  ext x; simp only [arcEnds, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega

/-- `h` odd, arc of length `1`: two ends, « aux extrémités de l'arête d'incidence ». -/
@[montpellier "154, 2"]
theorem arcEnds_two_of_odd {h : ℤ} (hh : Odd h) :
    arcEnds h 2 = {2 * h - 2, 2 * h + 2} := by
  obtain ⟨k, rfl⟩ := hh
  ext x
  simp only [arcEnds, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- `h` odd, arc of length less than `1`: no end. -/
@[montpellier "154, 2"]
theorem arcEnds_of_odd {h e : ℤ} (hh : Odd h) (h2 : e < 2) : arcEnds h e = ∅ := by
  obtain ⟨k, rfl⟩ := hh
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  simp only [arcEnds, Finset.mem_filter, Finset.mem_Icc] at hx; omega

/-- For `h ≥ 2` the ends on the arc are ends of lines other than `D_i`. -/
@[montpellier "154, 2"]
theorem arcEnds_subset {h e : ℤ} (hh : 2 ≤ h) (h2 : e ≤ 2) :
    arcEnds h e ⊆ Finset.Ioo 0 (4 * h) := by
  intro x; simp only [arcEnds, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega

/-- The number of points where a position of the given kind meets the `n` lines of a simple system:
`n` for a stable one, `n - 1` for a sub-stable one, which passes through one double point. -/
@[montpellier "154, 2"]
def crossings (n : ℕ) (c : ZMod 2) : ℤ := if c = 0 then n else n - 1

/-- The half-length of the arc of a face on the supersingular face of `𝒳₁`: an arc of length `1`
for the sub-stable faces, a point for the stable ones. -/
@[montpellier "154, 2"]
def arc₁ (c : ZMod 2) : ℤ := if c = 0 then 0 else 2

/-- **`𝒳₁`, sub-stable faces**: `2` free ends for `n` even, `1` for `n` odd. -/
@[montpellier "154, 2"]
theorem ends_substable₁ (n : ℕ) : ends (crossings n 1) (arc₁ 1) = if Even n then 2 else 1 := by
  rw [crossings, arc₁, ite_eq_right (by decide), ite_eq_right (by decide), ends]
  split_ifs with h
  · rw [arcEnds_two_of_odd (by have := (Int.even_natCast n).2 h; grind), Finset.card_pair]
    omega
  · rw [arcEnds_of_even (by have := (Int.even_natCast n).not.2 h; grind) (by simp) le_rfl]
    rfl

/-- **`𝒳₁`, stable faces**: `1` free end for `n` even, `0` for `n` odd. -/
@[montpellier "154, 2"]
theorem ends_stable₁ (n : ℕ) : ends (crossings n 0) (arc₁ 0) = if Even n then 1 else 0 := by
  rw [crossings, arc₁, ite_eq_left rfl, ite_eq_left rfl, ends]
  split_ifs with h
  · rw [arcEnds_of_even ((Int.even_natCast n).2 h) le_rfl (by simp)]; rfl
  · rw [arcEnds_of_odd ((Int.odd_natCast n).2 (Nat.not_even_iff_odd.1 h)) (by simp)]; rfl

/-- **`𝒳₁'`, sub-stable faces**, on arcs of length `1/2`: no free end for `n` even, `1` for `n`
odd. -/
@[montpellier "154, 2"]
theorem ends_substable₁' (n : ℕ) : ends (crossings n 1) 1 = if Even n then 0 else 1 := by
  rw [crossings, ite_eq_right (by decide), ends]
  split_ifs with h
  · rw [arcEnds_of_odd (by have := (Int.even_natCast n).2 h; grind) (by simp)]; rfl
  · rw [arcEnds_of_even (by have := (Int.even_natCast n).not.2 h; grind) (by simp) (by simp)]
    rfl

/-- **`𝒳₁'`, stable faces**, on arcs of length `1/2`: `1` free end for `n` even, none for `n`
odd. -/
@[montpellier "154, 2"]
theorem ends_stable₁' (n : ℕ) : ends (crossings n 0) 1 = if Even n then 1 else 0 := by
  rw [crossings, ite_eq_left rfl, ends]
  split_ifs with h
  · rw [arcEnds_of_even ((Int.even_natCast n).2 h) (by simp) (by simp)]; rfl
  · rw [arcEnds_of_odd ((Int.odd_natCast n).2 (Nat.not_even_iff_odd.1 h)) (by simp)]; rfl

/-- A sum over the positions close to `D_i` of a number depending on the kind only. -/
theorem sum_kind (m : ℕ) [NeZero m] (f : ZMod 2 → ℕ) :
    ∑ p : ZMod (4 * m), f (kind m p) = 2 * m * f 0 + 2 * m * f 1 := by
  classical
  have h : ∀ c, (Finset.univ.filter fun p : ZMod (4 * m) => kind m p = c).card =
      {p : ZMod (4 * m) | kind m p = c}.ncard := fun c => by
    rw [← Set.ncard_coe_finset]; simp
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := kind m),
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  have e : ∀ c, ∑ p with kind m p = c, f (kind m p) =
      (Finset.univ.filter fun p : ZMod (4 * m) => kind m p = c).card * f c := fun c => by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2, one_mul]
  have h0 := e 0
  have h1 := e 1
  rw [h, card_stable] at h0
  rw [h, card_substable] at h1
  exact congrArg₂ (· + ·) h0 h1

/-- The free ends around `D_i` in a simple system of `m + 1` lines, on arcs of half-length
`e c` for the faces of kind `c`. -/
@[montpellier "154, 2"]
def freeEnds (m : ℕ) [NeZero m] (e : ZMod 2 → ℤ) : ℕ :=
  ∑ p : ZMod (4 * m), ends (crossings (m + 1) (kind m p)) (e (kind m p))

/-- **Page 2, `𝒳₁`**: `6 (n - 1)` free ends for `n` even, `2 (n - 1)` for `n` odd. -/
@[montpellier "154, 2"]
theorem freeEnds₁ (n m : ℕ) [NeZero m] (h : n = m + 1) :
    freeEnds m arc₁ = if Even n then 6 * (n - 1) else 2 * (n - 1) := by
  rw [freeEnds, sum_kind m (fun c => ends (crossings (m + 1) c) (arc₁ c)), ← h,
    ends_stable₁, ends_substable₁, show n - 1 = m by omega]
  split_ifs <;> ring

/-- **Pages 2 and 3, `𝒳₁'`**: `2 (n - 1)` free ends in both cases, as many as the `n - 1` lines
other than `D_i` have ends in the affine picture with `D_i` at infinity. -/
@[montpellier "154, 2"]
theorem freeEnds₁' (n m : ℕ) [NeZero m] (h : n = m + 1) :
    freeEnds m (fun _ => 1) = 2 * (n - 1) := by
  rw [freeEnds, sum_kind m (fun c => ends (crossings (m + 1) c) 1), ← h,
    ends_stable₁', ends_substable₁', show n - 1 = m by omega]
  split_ifs <;> ring

end FreeEnds

end Grothendieck.Folder154Positions
