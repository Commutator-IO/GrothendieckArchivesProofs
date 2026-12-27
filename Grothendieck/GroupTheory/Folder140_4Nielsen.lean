/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4PuncturedTorus
public import TauCeti.Data.List.CommonPrefix
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Folder 140-4, pages 238 and 239: every automorphism of `Π_{1,1}` is in `Aut_lac` (Nielsen)

Page 238 of folder 140-4 has `𝒯_{1,1} ≃ Autext_lac(Π_{1,1})` (39), and page 239 the group
`Aut_lac(Π_{1,1})` in (41). `Folder140_4PuncturedTorus`
proves `Autext_lac(Π_{1,1}) ≃ GL(2, ℤ)`. Here `Aut_lac(Π_{1,1})` is shown to be the whole group of
automorphisms of the free group `Π_{1,1}` on two generators, so that the index `lac` can be omitted.

This is a theorem of J. Nielsen (1917); we have found it on no page of the folders, and the
statements below carry no page number.

## Main results

* `exists_conj_ell`: an automorphism of `Π_{1,1}` sends `l₀′` to a conjugate of `l₀′` or of
  `l₀′⁻¹`;
* `autLac_eq_top`: `Aut_lac(Π_{1,1}) = Aut(Π_{1,1})`;
* `toGL`, `ker_toGL`: the action on `ℤ²` is a surjection `Aut(Π_{1,1}) → GL(2, ℤ)`, with kernel the
  group of the inner automorphisms;
* `outEquiv`: `Aut(Π_{1,1})/Int(Π_{1,1}) ≃ GL(2, ℤ)`.

## Method

Among the automorphisms `φν`, `ν ∈ Aut_lac`, take one for which the sum of the lengths of the images
of `x` and `y` is the smallest. The moves `y ↦ yx^{±1}`, the exchange of `x` and `y` and the inner
automorphisms are in `Aut_lac`, and the minimality for them makes the pair of images reduced in the
sense of Nielsen: less than the whole of a letter is cancelled between its two neighbours. As the
images generate the group, they are then of length `1`. The use of the conjugations in place of a
lexicographic order is ours.

## References

* J. Nielsen, *Die Isomorphismen der allgemeinen, unendlichen Gruppe mit zwei Erzeugenden*,
  Math. Ann. 78 (1917), 385–397
* A. Grothendieck, cote 140-4, pp. 238, 239; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Nielsen

open Folder140_4Covering Folder140_4PuncturedTorus Folder140_2DiscreteLac
open FreeGroup (norm)

/-! ## Cancellation -/

/-- The number of letters common to the beginnings of the reduced words of `g` and `h`. -/
def canc (g h : F) : ℕ := g.toWord.commonPrefixLength h.toWord

lemma norm_canc (g h : F) : norm (g⁻¹ * h) + 2 * canc g h = norm g + norm h :=
  FreeGroup.norm_inv_mul_add_two_mul_commonPrefixLength g h

lemma canc_comm (g h : F) : canc g h = canc h g := List.commonPrefixLength_comm _ _

lemma canc_ultra (g h k : F) : min (canc g h) (canc h k) ≤ canc g k :=
  List.min_commonPrefixLength_le _ _ _

lemma canc_inv_lt {g : F} (hg : g ≠ 1) : 2 * canc g g⁻¹ < norm g := by
  have h1 := norm_canc g g⁻¹
  rw [← mul_inv_rev, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq, ← sq] at h1
  have h2 := FreeGroup.norm_pow_eq g (n := 1) one_pos
  have h3 := FreeGroup.norm_pow_eq g (n := 2) two_pos
  have h4 := FreeGroup.length_reduceCyclically_toWord_pos_iff.2 hg
  rw [pow_one] at h2
  omega

/-- The common beginning of two elements. -/
lemma exists_prefix (g h : F) : ∃ p : F, norm p = canc g h ∧
    norm (p⁻¹ * g) + canc g h = norm g ∧ norm (p⁻¹ * h) + canc g h = norm h := by
  have key : ∀ (k : F) (n : ℕ), n ≤ k.toWord.length →
      norm (FreeGroup.mk (k.toWord.take n)) = n ∧
        norm ((FreeGroup.mk (k.toWord.take n))⁻¹ * k) + n = norm k := by
    intro k n hn
    have h1 : (FreeGroup.mk (k.toWord.take n))⁻¹ * k = FreeGroup.mk (k.toWord.drop n) := by
      rw [inv_mul_eq_iff_eq_mul, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
    have h2 : (k.toWord.take n) <:+: k.toWord := (List.take_prefix _ _).isInfix
    have h3 : (k.toWord.drop n) <:+: k.toWord := (List.drop_suffix _ _).isInfix
    rw [h1, FreeGroup.norm, FreeGroup.norm, FreeGroup.norm, FreeGroup.toWord_mk,
      FreeGroup.toWord_mk,
      (FreeGroup.isReduced_toWord.infix h2).reduce_eq,
      (FreeGroup.isReduced_toWord.infix h3).reduce_eq, List.length_take, List.length_drop]
    omega
  have h1 := key g (canc g h) (List.commonPrefixLength_le_length_left _ _)
  have h2 := key h (canc g h) (List.commonPrefixLength_le_length_right _ _)
  have h3 : g.toWord.take (canc g h) = h.toWord.take (canc g h) :=
    List.take_commonPrefixLength_eq _ _
  rw [← h3] at h2
  exact ⟨_, h1.1, h1.2, h2.2⟩

/-! ## Reduced pairs -/

/-- The letter `(b, s)` in the pair `e`: `e b` or its inverse. -/
def letter (e : Bool → F) (g : Bool × Bool) : F := cond g.2 (e g.1) (e g.1)⁻¹

lemma letter_inv (e : Bool → F) (g : Bool × Bool) : letter e (g.1, !g.2) = (letter e g)⁻¹ := by
  obtain ⟨b, _ | _⟩ := g
  · exact (inv_inv _).symm
  · rfl

lemma norm_letter (e : Bool → F) (b s) : norm (letter e (b, s)) = norm (e b) := by
  cases s
  · exact FreeGroup.norm_inv_eq
  · rfl

/-- The pair `e` cannot be shortened by the moves `y ↦ yx^{±1}`, `x ↦ xy^{±1}`, up to
conjugation. -/
def Minimal (e : Bool → F) : Prop := ∀ (b s : Bool) (a : F),
  norm (e b) + norm (e !b) ≤
    norm (a⁻¹ * e b * a) + norm (a⁻¹ * (e (!b) * letter e (b, s)) * a)

lemma Minimal.move {e : Bool → F} (h : Minimal e) (b s t : Bool) (a : F) :
    norm (letter e (b, s)) + norm (letter e (!b, t)) ≤ norm (a⁻¹ * letter e (b, s) * a) +
      norm (a⁻¹ * (letter e (!b, t) * (letter e (b, s))⁻¹) * a) := by
  have hb : ∀ a', norm (a'⁻¹ * letter e (b, s) * a') = norm (a'⁻¹ * e b * a') := by
    intro a'
    cases s
    · rw [← FreeGroup.norm_inv_eq]
      congr 1
      simp only [letter, Bool.cond_false, mul_inv_rev, inv_inv, mul_assoc]
    · rfl
  rw [norm_letter, norm_letter, hb]
  cases t
  · have h1 := h b s ((letter e (b, s))⁻¹ * a)
    have h2 : ((letter e (b, s))⁻¹ * a)⁻¹ * e b * ((letter e (b, s))⁻¹ * a) = a⁻¹ * e b * a := by
      cases s <;> simp only [letter, Bool.cond_false, Bool.cond_true] <;> group
    have h3 : ((letter e (b, s))⁻¹ * a)⁻¹ * (e (!b) * letter e (b, s)) * ((letter e (b, s))⁻¹ * a) =
        (a⁻¹ * (letter e (!b, false) * (letter e (b, s))⁻¹) * a)⁻¹ := by
      simp only [letter, Bool.cond_false]
      group
    rwa [h2, h3, FreeGroup.norm_inv_eq] at h1
  · have h1 := h b (!s) a
    rwa [letter_inv e (b, s)] at h1

/-- The two conditions of Nielsen. -/
lemma Minimal.reduced {e : Bool → F} (h : Minimal e) (he : ∀ b, e b ≠ 1) :
    (∀ g h, h ≠ g → 2 * canc (letter e g) (letter e h) ≤ norm (letter e g)) ∧
    ∀ g h k, h ≠ g → k ≠ (g.1, !g.2) →
      canc (letter e g) (letter e h) + canc (letter e g)⁻¹ (letter e k) < norm (letter e g) := by
  have he' : ∀ g, letter e g ≠ 1 := by
    rintro ⟨b, _ | _⟩
    · exact inv_ne_one.2 (he b)
    · exact he b
  have hs : ∀ b s, 2 * canc (letter e (b, s)) (letter e (b, !s)) < norm (letter e (b, s)) := by
    intro b s
    rw [letter_inv e (b, s)]
    exact canc_inv_lt (he' _)
  have h2 : ∀ b s t, 2 * canc (letter e (b, s)) (letter e (!b, t)) ≤ norm (letter e (b, s)) ∧
      2 * canc (letter e (b, s)) (letter e (!b, t)) ≤ norm (letter e (!b, t)) := by
    intro b s t
    have h1 := h.move b (!s) (!t) 1
    have h1' := h.move (!b) (!t) (!s) 1
    have h3 := norm_canc (letter e (b, s)) (letter e (!b, t))
    have h3' := norm_canc (letter e (!b, t)) (letter e (b, s))
    rw [canc_comm] at h3'
    rw [Bool.not_not] at h1'
    simp only [inv_one, one_mul, mul_one, letter_inv e (b, s), letter_inv e (!b, t), inv_inv,
      FreeGroup.norm_inv_eq] at h1 h1'
    omega
  have hcase : ∀ g h : Bool × Bool, h ≠ g → h = (g.1, !g.2) ∨ ∃ t, h = (!g.1, t) := by decide
  have hN : ∀ g h, h ≠ g → 2 * canc (letter e g) (letter e h) ≤ norm (letter e g) := by
    intro g h hne
    rcases hcase g h hne with rfl | ⟨t, rfl⟩
    · exact (hs g.1 g.2).le
    · exact (h2 g.1 g.2 t).1
  refine ⟨hN, ?_⟩
  rintro ⟨b, s⟩ g' k h1 h1'
  have hinv := letter_inv e (b, s)
  have hn : norm (letter e (b, s))⁻¹ = norm (letter e (b, s)) := FreeGroup.norm_inv_eq
  have c1 := hN _ _ h1
  have c2 := hN _ _ h1'
  rw [hinv, hn] at c2
  rcases hcase _ _ h1 with rfl | ⟨t, rfl⟩
  · have := hs b s
    dsimp only at this c1 c2 ⊢
    omega
  rcases hcase _ _ h1' with rfl | ⟨t', rfl⟩
  · have := hs b (!s)
    rw [hinv, hn] at this
    dsimp only at this c1 c2 ⊢
    omega
  by_contra! hc
  dsimp only at hc c1 c2
  have hpos : 0 < norm (letter e (b, s)) :=
    Nat.pos_of_ne_zero fun h0 => he' (b, s) (FreeGroup.norm_eq_zero.1 h0)
  by_cases ht : t' = t
  · rw [ht] at hc c2
    have := canc_ultra (letter e (b, s)) (letter e (!b, t)) (letter e (b, s))⁻¹
    rw [canc_comm (letter e (!b, t))] at this
    have := canc_inv_lt (he' (b, s))
    omega
  · obtain rfl : t' = !t := by revert ht; cases t <;> cases t' <;> decide
    rw [letter_inv e (!b, t)] at hc c2
    have hle := (h2 b s t).2
    obtain ⟨p, p1, p2, p3⟩ := exists_prefix (letter e (b, s)) (letter e (!b, t))
    have hmv := h.move b s t p
    generalize letter e (b, s) = v at *
    generalize letter e (!b, t) = u at *
    -- `q = v⁻¹p`; both halves of `v` are cancelled
    have q1 : norm (v⁻¹ * p) = norm (p⁻¹ * v) := by
      rw [← FreeGroup.norm_inv_eq, mul_inv_rev, inv_inv]
    have q2 := norm_canc v⁻¹ (v⁻¹ * p)
    rw [inv_inv, mul_inv_cancel_left, hn] at q2
    have q3 := canc_ultra u⁻¹ v⁻¹ (v⁻¹ * p)
    rw [canc_comm u⁻¹] at q3
    have q4 := norm_canc (p⁻¹ * u)⁻¹ u⁻¹
    rw [inv_inv, mul_inv_cancel_right, FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq,
      FreeGroup.norm_inv_eq] at q4
    have q5 := canc_ultra (p⁻¹ * u)⁻¹ u⁻¹ (v⁻¹ * p)
    have q6 := norm_canc (p⁻¹ * u)⁻¹ (v⁻¹ * p)
    rw [inv_inv, FreeGroup.norm_inv_eq] at q6
    have q7 := FreeGroup.norm_mul_le (p⁻¹ * v) p
    rw [show p⁻¹ * (u * v⁻¹) * p = p⁻¹ * u * (v⁻¹ * p) by group] at hmv
    omega

/-- A word in a reduced pair is at least as long as each of its letters. -/
lemma Minimal.word {e : Bool → F} (h : Minimal e) (he : ∀ b, e b ≠ 1) (L : List (Bool × Bool)) :
    ∀ t, FreeGroup.IsReduced (t :: L) →
      (∀ g ∈ t :: L, norm (letter e g) ≤ norm (((t :: L).map (letter e)).prod)) ∧
      ∀ g, g ≠ t → canc (letter e g) (((t :: L).map (letter e)).prod) =
        canc (letter e g) (letter e t) := by
  obtain ⟨hN, hR⟩ := h.reduced he
  induction L with
  | nil =>
    intro t _
    simp
  | cons t' L ih =>
    intro t hr
    obtain ⟨hr1, hr2⟩ := List.isChain_cons_cons.1 hr
    have hne : (t.1, !t.2) ≠ t' := by
      rintro rfl
      exact absurd (hr1 rfl) (by simp)
    obtain ⟨h1, h2⟩ := ih t' hr2
    rw [List.map_cons, List.prod_cons]
    generalize ((t' :: L).map (letter e)).prod = w at *
    have h3 := h2 _ hne
    rw [letter_inv] at h3
    have h4 := norm_canc (letter e t)⁻¹ w
    rw [inv_inv, FreeGroup.norm_inv_eq, h3] at h4
    have h5 := norm_canc (letter e t) (letter e t * w)
    rw [inv_mul_cancel_left] at h5
    have h6 := hN _ _ hne.symm
    rw [letter_inv, FreeGroup.norm_inv_eq] at h6
    have h7 := hN _ _ hne
    rw [letter_inv, canc_comm] at h7
    have h8 := h1 t' List.mem_cons_self
    constructor
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · omega
      · have := h1 g hg
        omega
    · intro g hg
      have h9 := hR t g t' hg hne.symm
      have u1 := canc_ultra (letter e g) (letter e t) (letter e t * w)
      have u2 := canc_ultra (letter e g) (letter e t * w) (letter e t)
      rw [canc_comm (letter e t * w)] at u2
      rw [canc_comm (letter e t)] at h9
      omega

/-! ## Minimal automorphisms -/

/-- The images of `x` and `y`. -/
def pair (φ : MulAut F) (b : Bool) : F := φ (.of b)

lemma apply_eq_prod (φ : MulAut F) (w : F) :
    φ w = (w.toWord.map (letter (pair φ))).prod := by
  have h : φ.toMonoidHom = FreeGroup.lift (pair φ) := by
    ext b
    rw [FreeGroup.lift_apply_of]
    rfl
  have h1 := DFunLike.congr_fun h w
  conv_rhs at h1 => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  exact h1

lemma pair_ne_one (φ : MulAut F) (b : Bool) : pair φ b ≠ 1 := fun h =>
  FreeGroup.of_ne_one b ((map_eq_one_iff φ φ.injective).1 h)

/-- The images of the generators by a minimal automorphism are of length `1`. -/
lemma norm_pair_of_minimal {φ : MulAut F} (h : Minimal (pair φ)) (b : Bool) :
    norm (pair φ b) = 1 := by
  have h0 : 0 < norm (pair φ b) :=
    Nat.pos_of_ne_zero fun h0 => pair_ne_one φ b (FreeGroup.norm_eq_zero.1 h0)
  by_contra hc
  -- the letter `b` does not occur in the inverse images of the generators
  have h1 : ∀ c g, g ∈ (φ⁻¹ (.of c)).toWord → g.1 ≠ b := by
    intro c g hg hb
    have h2 := apply_eq_prod φ (φ⁻¹ (.of c))
    rw [MulAut.apply_inv_self] at h2
    have h3 : FreeGroup.IsReduced (φ⁻¹ (.of c)).toWord := FreeGroup.isReduced_toWord
    generalize (φ⁻¹ (.of c)).toWord = W at *
    match W with
    | [] => simp at hg
    | t :: L =>
      have h4 := (h.word (pair_ne_one φ) L t h3).1 g hg
      have h5 : norm (letter (pair φ) g) = norm (pair φ g.1) := norm_letter _ g.1 g.2
      rw [← h2, FreeGroup.norm_of, h5, hb] at h4
      omega
  have h2 : ∀ w : F, (∀ g ∈ w.toWord, g.1 ≠ b) → w ∈ Subgroup.zpowers (FreeGroup.of !b) := by
    intro w hw
    rw [← FreeGroup.mk_toWord (x := w)]
    generalize w.toWord = W at *
    induction W with
    | nil => exact one_mem _
    | cons g W ih =>
      have h3 := ih fun g' hg' => hw g' (List.mem_cons_of_mem _ hg')
      have h4 : g.1 = !b := by
        have := hw g List.mem_cons_self
        revert this
        cases g.1 <;> cases b <;> decide
      obtain ⟨g1, s⟩ := g
      subst h4
      rw [← List.singleton_append, ← FreeGroup.mul_mk]
      refine mul_mem ?_ h3
      cases s
      · exact inv_mem (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_zpowers _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (h2 _ (h1 false))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (h2 _ (h1 true))
  have h3 : φ⁻¹ (gx * gy) = φ⁻¹ (gy * gx) := by
    rw [map_mul, map_mul, gx, gy, ← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  exact absurd (φ⁻¹.injective h3) (by decide)

/-! ## The theorem -/

lemma mem_autLac_of {φ : MulAut F} (a : F)
    (h : a * φ ell * a⁻¹ = ell ∨ a * φ ell * a⁻¹ = ell⁻¹) : φ ∈ autLac :=
  ⟨a, mem_normL.2 h⟩

lemma conj_mem (a : F) : MulAut.conj a ∈ autLac :=
  mem_autLac_of a⁻¹ (.inl (by rw [MulAut.conj_apply]; group))

/-- The move `x ↦ x`, `y ↦ yx`. -/
def mv : MulAut F := autMk gx (gy * gx) gx (gy * gx⁻¹) (by simp [gx]) (by simp [gx, gy])
  (by simp [gx]) (by simp [gx, gy])

lemma mv_gx : mv gx = gx := (autMk_of ..).1
lemma mv_gy : mv gy = gy * gx := (autMk_of ..).2

lemma mv_mem : mv ∈ autLac := mem_autLac_of 1 <| .inl <| by
  simp only [ell, map_inv, map_mul, mv_gx, mv_gy]
  group

lemma mv_inv_gx : mv⁻¹ gx = gx := by
  apply mv.injective
  rw [MulAut.apply_inv_self, mv_gx]

lemma mv_inv_gy : mv⁻¹ gy = gy * gx⁻¹ := by
  apply mv.injective
  rw [MulAut.apply_inv_self, map_mul, map_inv, mv_gx, mv_gy, mul_inv_cancel_right]

lemma tA_mem : tA ∈ autLac := normL_le (mem_normL.2 (.inr tA_ell))

/-- An automorphism with images of the generators of length `1` is in `Aut_lac`. -/
lemma mem_of_norm_one {φ : MulAut F} (h : ∀ b, norm (pair φ b) = 1) : φ ∈ autLac := by
  have h1 : ∀ w : F, norm w = 1 → w = gx ∨ w = gx⁻¹ ∨ w = gy ∨ w = gy⁻¹ := by
    intro w hw
    obtain ⟨⟨c, s⟩, hl⟩ := List.length_eq_one_iff.1 hw
    have h2 := FreeGroup.mk_toWord (x := w)
    rw [hl] at h2
    rw [← h2]
    cases c <;> cases s
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr (.inr rfl))
    · exact .inr (.inr (.inl rfl))
  have hc : φ gx * φ gy ≠ φ gy * φ gx := by
    rw [← map_mul, ← map_mul]
    exact fun h => absurd (φ.injective h) (by decide)
  have hell : φ ell = (φ gx * φ gy * (φ gx)⁻¹ * (φ gy)⁻¹)⁻¹ := by
    simp only [ell, map_inv, map_mul]
  suffices h2 : ∃ a : F, a * φ ell * a⁻¹ = ell ∨ a * φ ell * a⁻¹ = ell⁻¹ from
    mem_autLac_of _ h2.choose_spec
  rw [hell]
  rcases h1 _ (h false) with e | e | e | e <;> rcases h1 _ (h true) with e' | e' | e' | e' <;>
    rw [show φ gx = _ from e, show φ gy = _ from e'] at hc ⊢ <;>
    first
    | exact absurd hc (by decide)
    | exact ⟨1, by decide⟩
    | exact ⟨gx, by decide⟩
    | exact ⟨gy, by decide⟩
    | exact ⟨gx * gy, by decide⟩

lemma conj_mul (φ : MulAut F) (a : F) : MulAut.conj a * φ = φ * MulAut.conj (φ⁻¹ a) := by
  ext1 w
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv, MulAut.apply_inv_self]

/-- Nielsen, 1917: every automorphism of `Π_{1,1}`, the free group on `x`, `y`, is in
`Aut_lac(Π_{1,1})`. -/
theorem autLac_eq_top : autLac = ⊤ := by
  classical
  rw [eq_top_iff]
  intro φ _
  -- the total length of the images of the generators
  let M : MulAut F → ℕ := fun ψ => norm (ψ gx) + norm (ψ gy)
  obtain ⟨ν, hν, hmin⟩ : ∃ ν ∈ autLac, ∀ μ ∈ autLac, M (φ * ν) ≤ M (φ * ν * μ) := by
    have hne : ∃ n, ∃ ν ∈ autLac, M (φ * ν) = n := ⟨_, 1, one_mem _, rfl⟩
    obtain ⟨ν, hν, h⟩ := Nat.find_spec hne
    refine ⟨ν, hν, fun μ hμ => ?_⟩
    rw [h, mul_assoc]
    exact Nat.find_min' hne ⟨_, mul_mem hν hμ, rfl⟩
  have hinn : ∀ μ ∈ autLac, ∀ a, M (φ * ν) ≤ M (MulAut.conj a⁻¹ * (φ * ν * μ)) := by
    intro μ hμ a
    rw [conj_mul, mul_assoc]
    exact hmin _ (mul_mem hμ (conj_mem _))
  have hM : Minimal (pair (φ * ν)) := by
    generalize φ * ν = ψ at *
    have hval : ∀ μ a, M (MulAut.conj a⁻¹ * (ψ * μ)) =
        norm (a⁻¹ * ψ (μ gx) * a) + norm (a⁻¹ * ψ (μ gy) * a) := by
      intro μ a
      change norm (a⁻¹ * ψ (μ gx) * a⁻¹⁻¹) + norm (a⁻¹ * ψ (μ gy) * a⁻¹⁻¹) = _
      rw [inv_inv]
    intro b s a
    cases b
    · change norm (ψ gx) + norm (ψ gy) ≤ _
      cases s
      · have := hinn _ (inv_mem mv_mem) a
        rwa [hval, mv_inv_gx, mv_inv_gy, map_mul, map_inv] at this
      · have := hinn _ mv_mem a
        rwa [hval, mv_gx, mv_gy, map_mul] at this
    · change norm (ψ gy) + norm (ψ gx) ≤ _
      cases s
      · have := hinn _ (mul_mem tA_mem (inv_mem mv_mem)) a
        rw [hval, MulAut.mul_apply, MulAut.mul_apply, mv_inv_gx, mv_inv_gy, map_mul, map_inv,
          tA_gx, tA_gy, map_mul, map_inv] at this
        exact (Nat.add_comm _ _).trans_le this
      · have := hinn _ (mul_mem tA_mem mv_mem) a
        rw [hval, MulAut.mul_apply, MulAut.mul_apply, mv_gx, mv_gy, map_mul, tA_gx, tA_gy,
          map_mul] at this
        exact (Nat.add_comm _ _).trans_le this
  have h := mul_mem (mem_of_norm_one (norm_pair_of_minimal hM)) (inv_mem hν)
  rwa [mul_inv_cancel_right] at h

/-- Nielsen, 1917: an automorphism of the free group on `x`, `y` sends `[x, y]` to a conjugate of
`[x, y]^{±1}`; stated for `l₀′ = [x, y]⁻¹`. -/
theorem exists_conj_ell (φ : MulAut F) :
    ∃ a : F, φ ell = a * ell * a⁻¹ ∨ φ ell = a * ell⁻¹ * a⁻¹ := by
  obtain ⟨a, ha⟩ : φ ∈ autLac := autLac_eq_top ▸ Subgroup.mem_top φ
  refine ⟨a⁻¹, ?_⟩
  rcases mem_normL.1 ha with h | h
  · exact .inl (by rwa [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_inv_eq_iff_eq_mul])
  · exact .inr (by rwa [inv_inv, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_inv_eq_iff_eq_mul])

/-! ## The exterior automorphisms -/

lemma exists_induces (φ : MulAut F) : ∃ u, Induces φ u := by
  obtain ⟨a, ha⟩ : φ ∈ autLac := autLac_eq_top ▸ Subgroup.mem_top φ
  obtain ⟨g, hg⟩ := range_action.symm ▸ ha
  refine ⟨proj g, ?_⟩
  have h := (induces_conj a).inv.mul (hg ▸ induces_action g)
  rwa [inv_mul_cancel_left, inv_one, one_mul] at h

/-- The action of `Aut(Π_{1,1})` on the abelianised group `ℤ²`. -/
def toGL : MulAut F →* GL (Fin 2) ℤ where
  toFun φ := (exists_induces φ).choose
  map_one' := (exists_induces 1).choose_spec.unique induces_one
  map_mul' φ ψ := (exists_induces (φ * ψ)).choose_spec.unique
    ((exists_induces φ).choose_spec.mul (exists_induces ψ).choose_spec)

/-- `toGL φ` is the matrix of `φ`. -/
theorem induces_toGL (φ : MulAut F) : Induces φ (toGL φ) := (exists_induces φ).choose_spec

lemma toGL_action (g : GLt) : toGL (action g) = proj g :=
  (induces_toGL _).unique (induces_action g)

theorem toGL_surjective : Function.Surjective toGL := fun u => by
  obtain ⟨g, rfl⟩ := proj_surjective u
  exact ⟨action g, toGL_action g⟩

/-- Nielsen, 1917: the automorphisms of the free group on `x`, `y` that act trivially on the
abelianised group are the inner ones. -/
theorem ker_toGL : toGL.ker = (MulAut.conj (G := F)).range := by
  apply le_antisymm
  · intro φ hφ
    obtain ⟨a, ha⟩ : φ ∈ autLac := autLac_eq_top ▸ Subgroup.mem_top φ
    obtain ⟨g, hg⟩ := range_action.symm ▸ ha
    have h1 : g ∈ proj.ker := by
      change proj g = 1
      rw [← toGL_action, hg, map_mul, show toGL φ = 1 from hφ, mul_one]
      exact (induces_toGL _).unique (induces_conj a)
    rw [ker_proj] at h1
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h1
    rw [map_zpow, action_w0_sq, ← map_zpow] at hg
    exact ⟨a⁻¹ * ell⁻¹ ^ k, by rw [map_mul, hg, map_inv, inv_mul_cancel_left]⟩
  · rintro _ ⟨a, rfl⟩
    exact (induces_toGL _).unique (induces_conj a)

instance : (MulAut.conj (G := F)).range.Normal := ker_toGL ▸ toGL.normal_ker

/-- `Autext(Π_{1,1}) = Aut(Π_{1,1})/Int(Π_{1,1}) ≃ GL(2, ℤ)` (Nielsen, 1917). -/
def outEquiv : MulAut F ⧸ (MulAut.conj (G := F)).range ≃* GL (Fin 2) ℤ :=
  (QuotientGroup.quotientMulEquivOfEq ker_toGL.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective toGL toGL_surjective)

theorem outEquiv_mk (φ : MulAut F) : outEquiv (QuotientGroup.mk φ) = toGL φ := rfl

end Grothendieck.Folder140_4Nielsen
