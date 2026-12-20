/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16
import Grothendieck.Attr

/-!
# Folder 16, no. 6: the primitive decomposition from `(6.3)`, and the converse `(2) ⇒ (1)`

Two gaps of finding `16-graded-ring-lefschetz-criterion` left open by `Folder16.lean`, in its
model: a ring `E` graded by orthogonal idempotents `π_a` of sum `1` (`a ∈ [0, 2n]`), `L ∈ E` of
degree `2`, a subring `ℰ ∋ L`, and the primitive decomposition read in `E` as the structure
`DecompositionPrimitive` (no module, everything over `ℤ`).

## What the pages say (read on the transcription and the reading, 20 December 2026)

Page 8 (no. 6) states `(6.1)ᵢ`, « `L^{n-i} | M^i : M^i → M^{2n-i}` est un isom. », its internal form
`(6.3)ᵢ`, `∃ wᵢ ∈ ℰ^{-(2n-2i)}`, `(wᵢ L^{n-i} - 1) πᵢ = 0`, `(L^{n-i} wᵢ - 1) π_{2n-i} = 0`,
and then: « Nous avons vu comment cette condition implique la décomposition de `M*` en termes de
morceaux primitifs (6.4) », `M^i ≃ P^i + L P^{i-2} + …`, `M^{2n-i} ≃ L^{n-i} P^i + …`. The
decomposition is not proved on the pages; the reading calls it « prise comme conséquence connue
de (6.1) ». Page 9 states the theorem, which the reading restores to three clauses: (1) the
Lefschetz conditions `(6.1)ᵢ`, `(6.2)ᵢ` (the inverse lies in `ℰ`) and `πᵢ ∈ ℰ`, i.e. `(6.3)ᵢ` in
`ℰ`; (2) some `Λ ∈ ℰ^{(-2)}` satisfies `(6.7)`, `LΛ = 1 - ∑_{i ≤ n} π_{i,0}`,
`ΛL = 1 - ∑_{i ≥ n} π_{i,0}`; (3) every `π_{i,α}` lies in `ℰ`. Its « Dém. » disposes of the
passage from `Λ` to the `wᵢ` in one parenthesis, « en prenant `wᵢ = Λ^{n-i}` ». Page 12 marks
« Démonstration à fournir » for (iv) ⇒ (ii), which is (3) ⇒ (1): `Folder16.lean` shows it false
(`reciproque_trois_un_fausse`).

## What the formalisation finds

Both statements hold as the pages give them, over `ℤ`, in any ring, with no module.

* **The decomposition exists** (`decomposition_primitive_existe`). The projector onto the
  primitive part `P^j` along `L M^{j-2}` is `p_j = π_j - L w_{j-2} L^{n-j+1} π_j` (`p_j = π_j`
  for `j < 2`): for `x ∈ M^j`, the `y ∈ M^{j-2}` with `L^{n-j+1} x = L^{n-j+2} y` is
  `w_{j-2} L^{n-j+1} x`. The block `L^β P^j ⊂ M^{j+2β}` then has the projector
  `p_{j,β} = L^β p_j w_j L^{n-j-β} π_{j+2β}`, for every `β ≤ n - j`, below and above the middle
  alike. Everything rests on `w_j L^{n-j-β} π_{j+2β} L^β p_j = p_j` (`descente`), and the sum
  `∑ p_{j,β} = 1` on the relation `S L S = L S` for `S = ∑ p_{j,β}`, with an induction on the
  degree through `π_j = p_j + L w_{j-2} L^{n-j+1} π_j` below `n` and
  `π_{2n-i} = L^{n-i} wᵢ π_{2n-i}` above. These formulas are the edition's; the pages give only
  the formulas `(6.9)`, `(6.10)` which compute a decomposition already known. The decomposition
  is moreover unique (`decomposition_primitive_unique`, from `(6.9)` and `(6.10)`), so
  `critere_lefschetz` of `Folder16.lean` no longer needs it as a hypothesis
  (`critere_lefschetz_decomposition`).
* **(2) ⇒ (1)** (`lefschetz_of_pseudoInverse`): `wᵢ = Λ^{n-i}`, as the page says. From the
  second relation of `(6.7)`, `ΛL` is the identity on every block but the tops, so
  `Λ^m L^m p_{j,β} = p_{j,β}` when `β + m ≤ n - j`, and `πᵢ` (`i ≤ n`) is a sum of such blocks;
  from both relations, `Λ` moves a block `p_{j,γ}` (`γ ≥ 1`) into `p_{j,γ-1}` and
  `L^m Λ^m p_{j,γ} = p_{j,γ}` when `m ≤ γ`, and `π_{2n-i}` is a sum of such blocks.
  With `critere_lefschetz`, (1) ⇔ (2) for any primitive decomposition
  (`lefschetz_iff_pseudoInverse`).

## Main results

* `decomposition_primitive_existe` (page 8): `(6.3)ᵢ` in `E` for all `i ≤ n` gives the
  primitive decomposition `blocPrimitif π n L w`.
* `decomposition_primitive_unique` (the edition's complement): two primitive decompositions of the
  same `(π, L)` coincide when the `wᵢ` exist in `E`.
* `critere_lefschetz_decomposition` (pages 4–12): `(6.3)ᵢ` in `ℰ` puts the `π_a`, the primitive
  projectors of a decomposition that exists, and a `Λ` satisfying `(6.7)` in `ℰ`.
* `lefschetz_of_pseudoInverse` (page 9, (2) ⇒ (1)), `lefschetz_iff_pseudoInverse` (page 9,
  (1) ⇔ (2)).

## Not formalised

The module statements `(6.1)`, `(6.2)` themselves (the model is the ring `E`, which for
`E = End(M)` they are); the Remarque of page 12, which determines `Λ` and the `π_{i,α}` from `L`
and the `πᵢ` alone through the eight formulas `(6.14)`, and its variant `(6.15)`; the universal
ring `Φ₀` of no. 7.

## References

* A. Grothendieck, Folder 16, pp. 8–12 (transcription `transcripts/16/batch-01.fr.tex`, reading
  `transcripts/16/16.modern.tex`; finding `16-graded-ring-lefschetz-criterion`)
* `Grothendieck/AlgebraicGeometry/Folder16.lean`: `projecteurs_mem_lefschetz`,
  `critere_lefschetz`, `formule_bas`, `formule_haut`, `reciproque_trois_un_fausse`
-/

@[expose] public section

namespace Grothendieck.Folder16

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ}

section Graduation

/-- `π_b x = π_b x π_{b-d}` for `x` homogeneous of degree `d`. -/
theorem Graduation.proj_mul (G : Graduation π n) {d : ℤ} {x : E} (hx : Homogene π d x)
    (b : ℤ) : π b * x = π b * x * π (b - d) := by
  calc π b * x = π b * x * ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), π a := by rw [G.sum, mul_one]
    _ = ∑ a ∈ Finset.Icc (0 : ℤ) (2 * n), π b * x * π a := by rw [Finset.mul_sum]
    _ = π b * x * π (b - d) := by
      refine Finset.sum_eq_single (b - d) (fun a _ ha => hx a b fun h => ha (by omega))
        fun h => ?_
      rw [G.supp _ h, mul_zero]

/-- A homogeneous element moves the grading projectors: `π_b x = x π_a` when `b = a + d`. -/
theorem Graduation.comm (G : Graduation π n) {d : ℤ} {x : E} (hx : Homogene π d x)
    {a b : ℤ} (h : b = a + d) : π b * x = x * π a := by
  rw [G.proj_mul hx, G.mul_proj hx a, h, add_sub_cancel_right]

theorem Graduation.homogene_pow' (G : Graduation π n) {d : ℤ} {x : E} (hx : Homogene π d x)
    (k : ℕ) : Homogene π (k * d) (x ^ k) := by
  induction k with
  | zero => simpa using G.homogene_one
  | succ k ih =>
    rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * d = k * d + d by push_cast; ring]
    exact G.homogene_mul ih hx

end Graduation

section Existence

/-- The hypotheses of `(6.3)ᵢ` for every `i ≤ n`, read in a ring `E` with grading idempotents:
`L` of degree `2` and one-sided inverses `wᵢ` of `L^{n-i}`, of degree `-(2n - 2i)`. -/
structure Lefschetz (π : ℤ → E) (n : ℕ) (L : E) (w : ℕ → E) : Prop where
  grad : Graduation π n
  hL : Homogene π 2 L
  hw : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w i)
  gauche : ∀ i ≤ n, w i * L ^ (n - i) * π i = π i
  droite : ∀ i ≤ n, L ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i)

/-- The projector onto the primitive part `P^j ⊂ M^j`, along `L M^{j-2}`:
`π_j - L w_{j-2} L^{n-j+1} π_j` (and `π_j` when `j < 2`). -/
def projPrimitif (π : ℤ → E) (n : ℕ) (L : E) (w : ℕ → E) (j : ℕ) : E :=
  if 2 ≤ j then π j - L * w (j - 2) * L ^ (n - j + 1) * π j else π j

/-- The projector onto `L^β P^j ⊂ M^{j+2β}`: `L^β p_j w_j L^{n-j-β} π_{j+2β}`. -/
def blocPrimitif (π : ℤ → E) (n : ℕ) (L : E) (w : ℕ → E) (j β : ℕ) : E :=
  L ^ β * projPrimitif π n L w j * w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β)

namespace Lefschetz

variable {L : E} {w : ℕ → E} (H : Lefschetz π n L w)
include H

theorem pow_comm {a b : ℤ} (k : ℕ) (h : b = a + 2 * k) : π b * L ^ k = L ^ k * π a :=
  H.grad.comm (H.grad.homogene_pow H.hL k) h

theorem projPrimitif_mul_proj (j : ℕ) :
    projPrimitif π n L w j * π j = projPrimitif π n L w j := by
  unfold projPrimitif
  split_ifs
  · simp only [sub_mul, mul_assoc, H.grad.idem]
  · exact H.grad.idem _

theorem proj_mul_projPrimitif {j : ℕ} (hj : j ≤ n) :
    π j * projPrimitif π n L w j = projPrimitif π n L w j := by
  unfold projPrimitif
  split_ifs with h2
  · have hX : Homogene π 0 (L * w (j - 2) * L ^ (n - j + 1)) :=
      homogene_congr (by omega) (H.grad.homogene_mul (H.grad.homogene_mul H.hL
        (H.hw (j - 2) (by omega))) (H.grad.homogene_pow H.hL _))
    rw [mul_sub, H.grad.idem, ← mul_assoc, H.grad.comm hX (a := j) (by ring), mul_assoc,
      H.grad.idem]
  · exact H.grad.idem _

/-- The image of `p_j` is primitive: `L^{n-j+1} p_j = 0`. -/
theorem pow_mul_projPrimitif {j : ℕ} (hj : j ≤ n) :
    L ^ (n - j + 1) * projPrimitif π n L w j = 0 := by
  unfold projPrimitif
  split_ifs with h2
  · set b : ℤ := 2 * n - ((j - 2 : ℕ) : ℤ)
    have hc : π b * L ^ (n - j + 1) = L ^ (n - j + 1) * π j := H.pow_comm _ (by omega)
    have e : π b * (L ^ (n - j + 1) * π j) = L ^ (n - j + 1) * π j := by
      rw [← hc, ← mul_assoc, H.grad.idem]
    have hk : L ^ (n - j + 1) * L = L ^ (n - (j - 2)) := by
      rw [← pow_succ]; congr 1; omega
    have h2' := H.droite (j - 2) (by omega)
    calc L ^ (n - j + 1) * (π j - L * w (j - 2) * L ^ (n - j + 1) * π j)
        = L ^ (n - j + 1) * π j - L ^ (n - j + 1) * L * w (j - 2) * (L ^ (n - j + 1) * π j) := by
          simp only [mul_sub, mul_assoc]
      _ = L ^ (n - j + 1) * π j -
          L ^ (n - (j - 2)) * w (j - 2) * π b * (L ^ (n - j + 1) * π j) := by
          rw [hk, mul_assoc (L ^ (n - (j - 2)) * w (j - 2)) (π b), e]
      _ = 0 := by rw [h2', e, sub_self]
  · rw [← H.pow_comm (b := (j : ℤ) + 2 * ((n - j + 1 : ℕ) : ℤ)) _ rfl,
      H.grad.supp _ (by simp only [Finset.mem_Icc]; omega), zero_mul]

/-- `p_j` kills `L M^{j-2}`: `p_j L = 0`. -/
theorem projPrimitif_mul_L {j : ℕ} (hj : j ≤ n) : projPrimitif π n L w j * L = 0 := by
  have hc : π j * L = L * π ((j : ℤ) - 2) := H.grad.comm H.hL (by ring)
  rw [← H.projPrimitif_mul_proj j, mul_assoc, hc]
  unfold projPrimitif
  split_ifs with h2
  · have hcast : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
    have h1 := H.gauche (j - 2) (by omega)
    rw [hcast] at h1
    have hk : L ^ (n - j + 1) * L = L ^ (n - (j - 2)) := by
      rw [← pow_succ]; congr 1; omega
    have e : π j * (L * π ((j : ℤ) - 2)) = L * π ((j : ℤ) - 2) := by
      rw [← mul_assoc, hc, mul_assoc, H.grad.idem]
    calc (π j - L * w (j - 2) * L ^ (n - j + 1) * π j) * (L * π ((j : ℤ) - 2))
        = π j * (L * π ((j : ℤ) - 2)) -
          L * (w (j - 2) * (L ^ (n - j + 1) * L) * π ((j : ℤ) - 2)) := by
          rw [sub_mul, mul_assoc _ (π j), e]; simp only [mul_assoc]
      _ = 0 := by rw [e, hk, h1, sub_self]
  · rw [H.grad.supp ((j : ℤ) - 2) (by simp only [Finset.mem_Icc]; omega), mul_zero, mul_zero]

theorem projPrimitif_idem {j : ℕ} (hj : j ≤ n) :
    projPrimitif π n L w j * projPrimitif π n L w j = projPrimitif π n L w j := by
  conv_lhs => arg 2; rw [projPrimitif]
  split_ifs with h2
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, H.projPrimitif_mul_L hj,
      H.projPrimitif_mul_proj, zero_mul, zero_mul, zero_mul, sub_zero]
  · exact H.projPrimitif_mul_proj j

theorem proj_mul_pow_projPrimitif {j β : ℕ} (hj : j ≤ n) :
    π ((j : ℤ) + 2 * β) * (L ^ β * projPrimitif π n L w j) = L ^ β * projPrimitif π n L w j := by
  conv_lhs => rw [← H.proj_mul_projPrimitif hj]
  rw [← mul_assoc, ← mul_assoc, H.pow_comm β rfl]
  simp only [mul_assoc, H.proj_mul_projPrimitif hj]

/-- The computation behind every block: `w_j L^{n-j-β} π_{j+2β} L^β p_j = p_j`. -/
theorem descente {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β) * (L ^ β * projPrimitif π n L w j) =
      projPrimitif π n L w j := by
  rw [mul_assoc _ (π _), H.proj_mul_pow_projPrimitif hj]
  conv_lhs => rw [← H.proj_mul_projPrimitif hj]
  calc w j * L ^ (n - j - β) * (L ^ β * (π j * projPrimitif π n L w j))
      = w j * (L ^ (n - j - β) * L ^ β) * π j * projPrimitif π n L w j := by
        simp only [mul_assoc]
    _ = _ := by
        rw [← pow_add, show n - j - β + β = n - j by omega, H.gauche j hj,
          H.proj_mul_projPrimitif hj]

theorem blocPrimitif_zero {j : ℕ} (hj : j ≤ n) :
    blocPrimitif π n L w j 0 = projPrimitif π n L w j := by
  simp only [blocPrimitif, pow_zero, one_mul, Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero]
  rw [mul_assoc, mul_assoc, ← mul_assoc (w j), H.gauche j hj, H.projPrimitif_mul_proj]

omit H in
theorem blocPrimitif_eq {j β : ℕ} :
    blocPrimitif π n L w j β =
      L ^ β * projPrimitif π n L w j * (w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β)) := by
  simp only [blocPrimitif, mul_assoc]

theorem blocPrimitif_mul_proj (j β : ℕ) :
    blocPrimitif π n L w j β * π ((j : ℤ) + 2 * β) = blocPrimitif π n L w j β := by
  rw [blocPrimitif, mul_assoc, H.grad.idem]

theorem proj_mul_blocPrimitif {j β : ℕ} (hj : j ≤ n) :
    π ((j : ℤ) + 2 * β) * blocPrimitif π n L w j β = blocPrimitif π n L w j β := by
  rw [blocPrimitif_eq, ← mul_assoc, H.proj_mul_pow_projPrimitif hj]

theorem blocPrimitif_idem {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    blocPrimitif π n L w j β * blocPrimitif π n L w j β = blocPrimitif π n L w j β := by
  conv_lhs => rw [blocPrimitif_eq]
  calc _ = L ^ β * projPrimitif π n L w j *
        (w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β) * (L ^ β * projPrimitif π n L w j)) *
        (w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β)) := by simp only [mul_assoc]
    _ = _ := by
      rw [H.descente hj hβ, mul_assoc (L ^ β), H.projPrimitif_idem hj, blocPrimitif_eq]

theorem blocPrimitif_orth {j β k γ : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hk : k ≤ n)
    (hγ : γ ≤ n - k) (hne : (j, β) ≠ (k, γ)) :
    blocPrimitif π n L w j β * blocPrimitif π n L w k γ = 0 := by
  rw [← H.blocPrimitif_mul_proj j β, ← H.proj_mul_blocPrimitif (β := γ) hk]
  by_cases hd : (j : ℤ) + 2 * β = k + 2 * γ
  · have hjk : j ≠ k := fun h => hne (by subst h; ext <;> simp; omega)
    have key : projPrimitif π n L w j * (w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β) *
        (L ^ γ * projPrimitif π n L w k)) = 0 := by
      rw [hd, mul_assoc _ (π _), H.proj_mul_pow_projPrimitif hk]
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · -- `k > j`: the power of `L` kills the primitive class of `P^k`
        have e : L ^ (n - j - β) * (L ^ γ * projPrimitif π n L w k) =
            L ^ (β - γ - 1) * (L ^ (n - k + 1) * projPrimitif π n L w k) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
        rw [mul_assoc, e, H.pow_mul_projPrimitif hk, mul_zero, mul_zero, mul_zero]
      · -- `k < j`: the class lands in `L M^{j-2}`, which `p_j` kills
        have e1 : L ^ (n - j - β) * (L ^ γ * projPrimitif π n L w k) =
            L ^ (n - j) * (π j * (L ^ (γ - β) * projPrimitif π n L w k)) := by
          rw [show (j : ℤ) = k + 2 * ((γ - β : ℕ) : ℤ) by omega,
            H.proj_mul_pow_projPrimitif hk, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
          congr 2; omega
        have e2 : L ^ (γ - β) = L * L ^ (γ - β - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [mul_assoc, e1, ← mul_assoc (L ^ (n - j)), ← mul_assoc (w j), ← mul_assoc (w j),
          H.gauche j hj, ← mul_assoc, H.projPrimitif_mul_proj, e2]
        simp only [← mul_assoc]
        rw [H.projPrimitif_mul_L hj, zero_mul, zero_mul]
    calc _ = L ^ β * (projPrimitif π n L w j * (w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β) *
          (L ^ γ * projPrimitif π n L w k))) * (w k * L ^ (n - k - γ) * π ((k : ℤ) + 2 * γ)) := by
          rw [H.blocPrimitif_mul_proj, H.proj_mul_blocPrimitif hk, blocPrimitif_eq,
            blocPrimitif_eq]
          simp only [mul_assoc]
      _ = 0 := by rw [key, mul_zero, zero_mul]
  · rw [mul_assoc, ← mul_assoc (π _), H.grad.orth _ _ hd, zero_mul, mul_zero]

theorem L_mul_blocPrimitif {j β : ℕ} (hβ : β < n - j) :
    L * blocPrimitif π n L w j β = blocPrimitif π n L w j (β + 1) * L := by
  have hc : π ((j : ℤ) + 2 * ((β + 1 : ℕ) : ℤ)) * L = L * π ((j : ℤ) + 2 * β) :=
    H.grad.comm H.hL (by push_cast; ring)
  have hk : L ^ (n - j - (β + 1)) * L = L ^ (n - j - β) := by
    rw [← pow_succ]; congr 1; omega
  simp only [blocPrimitif, mul_assoc]
  rw [hc, ← mul_assoc (L ^ (n - j - (β + 1))), hk, pow_succ', mul_assoc]

theorem L_mul_blocPrimitif_sommet {j : ℕ} (hj : j ≤ n) :
    L * blocPrimitif π n L w j (n - j) = 0 := by
  rw [blocPrimitif_eq, ← mul_assoc L (L ^ (n - j) * _), ← mul_assoc L, ← pow_succ',
    H.pow_mul_projPrimitif hj, zero_mul]

theorem proj_mul_blocPrimitif_ite {j β : ℕ} (hj : j ≤ n) (a : ℤ) :
    π a * blocPrimitif π n L w j β =
      if a = (j : ℤ) + 2 * β then blocPrimitif π n L w j β else 0 := by
  split_ifs with h
  · rw [h, H.proj_mul_blocPrimitif hj]
  · rw [← H.proj_mul_blocPrimitif hj, ← mul_assoc, H.grad.orth _ _ h, zero_mul]

theorem blocPrimitif_mul_proj_ite (j β : ℕ) (a : ℤ) :
    blocPrimitif π n L w j β * π a =
      if a = (j : ℤ) + 2 * β then blocPrimitif π n L w j β else 0 := by
  split_ifs with h
  · rw [h, H.blocPrimitif_mul_proj]
  · rw [← H.blocPrimitif_mul_proj j β, mul_assoc, H.grad.orth _ _ (Ne.symm h), mul_zero]

/-- The sum of all the blocks. -/
def _root_.Grothendieck.Folder16.sommeBlocs (π : ℤ → E) (n : ℕ) (L : E) (w : ℕ → E) : E :=
  ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1), blocPrimitif π n L w j β

theorem somme_mul_bloc {k γ : ℕ} (hk : k ≤ n) (hγ : γ ≤ n - k) :
    sommeBlocs π n L w * blocPrimitif π n L w k γ = blocPrimitif π n L w k γ := by
  rw [sommeBlocs, Finset.sum_mul, Finset.sum_eq_single k]
  · rw [Finset.sum_mul, Finset.sum_eq_single γ]
    · exact H.blocPrimitif_idem hk hγ
    · intro β hβ hne
      rw [Finset.mem_range] at hβ
      exact H.blocPrimitif_orth hk (by omega) hk hγ (by simp [hne])
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [Finset.mem_range] at hβ
    exact H.blocPrimitif_orth (by omega) (by omega) hk hγ (by simp [hne])
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

theorem somme_mul_L_bloc {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    sommeBlocs π n L w * (L * blocPrimitif π n L w j β) = L * blocPrimitif π n L w j β := by
  rcases Nat.lt_or_ge β (n - j) with h | h
  · rw [H.L_mul_blocPrimitif h, ← mul_assoc, H.somme_mul_bloc hj (by omega)]
  · rw [show β = n - j by omega, H.L_mul_blocPrimitif_sommet hj, mul_zero]

theorem somme_mul_L_somme :
    sommeBlocs π n L w * (L * sommeBlocs π n L w) = L * sommeBlocs π n L w := by
  have e : L * sommeBlocs π n L w = ∑ j ∈ Finset.range (n + 1),
      ∑ β ∈ Finset.range (n - j + 1), L * blocPrimitif π n L w j β := by
    simp only [sommeBlocs, Finset.mul_sum]
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [Finset.mem_range] at hj hβ
  exact H.somme_mul_L_bloc (by omega) (by omega)

theorem somme_mul_pow {X : E} (hX : sommeBlocs π n L w * X = X) (k : ℕ) :
    sommeBlocs π n L w * (L ^ k * X) = L ^ k * X := by
  induction k with
  | zero => rw [pow_zero, one_mul, hX]
  | succ k ih =>
    calc sommeBlocs π n L w * (L ^ (k + 1) * X)
        = sommeBlocs π n L w * (L * (sommeBlocs π n L w * (L ^ k * X))) := by
          rw [ih, pow_succ', mul_assoc]
      _ = sommeBlocs π n L w * (L * sommeBlocs π n L w) * (L ^ k * X) := by
          simp only [mul_assoc]
      _ = L * (L ^ k * X) := by rw [H.somme_mul_L_somme, mul_assoc, ih]
      _ = L ^ (k + 1) * X := by rw [pow_succ', mul_assoc]

theorem somme_mul_proj_bas : ∀ j : ℕ, j ≤ n → sommeBlocs π n L w * π j = π j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hP : sommeBlocs π n L w * projPrimitif π n L w j = projPrimitif π n L w j := by
      rw [← H.blocPrimitif_zero hj]; exact H.somme_mul_bloc hj (Nat.zero_le _)
    by_cases h2 : 2 ≤ j
    · have hπ : π j = projPrimitif π n L w j + L * w (j - 2) * L ^ (n - j + 1) * π j := by
        simp only [projPrimitif, h2, ↓reduceIte, sub_add_cancel]
      have hc1 : π ((j - 2 : ℕ) : ℤ) * w (j - 2) =
          w (j - 2) * π (2 * n - ((j - 2 : ℕ) : ℤ)) :=
        H.grad.comm (H.hw (j - 2) (by omega)) (by omega)
      have hc2 : π (2 * n - ((j - 2 : ℕ) : ℤ)) * L ^ (n - j + 1) = L ^ (n - j + 1) * π j :=
        H.pow_comm _ (by omega)
      have hY : L * w (j - 2) * L ^ (n - j + 1) * π j =
          L * (π ((j - 2 : ℕ) : ℤ) * (w (j - 2) * L ^ (n - j + 1) * π j)) := by
        symm
        simp only [mul_assoc]
        rw [← mul_assoc (π _), hc1, mul_assoc, ← mul_assoc (π _), hc2, mul_assoc, H.grad.idem]
      rw [hπ, mul_add, hP, hY]
      congr 1
      have := H.somme_mul_pow (X := π ((j - 2 : ℕ) : ℤ) * (w (j - 2) * L ^ (n - j + 1) * π j))
        (by rw [← mul_assoc, ih (j - 2) (by omega) (by omega)]) 1
      rwa [pow_one] at this
    · have : projPrimitif π n L w j = π j := by simp only [projPrimitif, h2, ↓reduceIte]
      rw [← this]; exact hP

theorem somme_mul_proj (a : ℤ) : sommeBlocs π n L w * π a = π a := by
  by_cases ha : a ∈ Finset.Icc (0 : ℤ) (2 * n)
  · rw [Finset.mem_Icc] at ha
    by_cases han : a ≤ n
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = j := ⟨a.toNat, by omega⟩
      exact H.somme_mul_proj_bas j (by omega)
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, a = 2 * n - i := ⟨(2 * n - a).toNat, by omega⟩
      have hin : i ≤ n := by omega
      have hc : π (i : ℤ) * w i = w i * π a := H.grad.comm (H.hw i hin) (by omega)
      have e : π a = L ^ (n - i) * (π i * (w i * π a)) := by
        rw [← mul_assoc (π (i : ℤ)), hc, mul_assoc, H.grad.idem, ← mul_assoc, hi,
          H.droite i hin]
      rw [e]
      exact H.somme_mul_pow (by rw [← mul_assoc, H.somme_mul_proj_bas i hin]) _
  · rw [H.grad.supp a ha, mul_zero]

theorem somme_blocs :
    ∑ j ∈ Finset.range (n + 1), ∑ β ∈ Finset.range (n - j + 1), blocPrimitif π n L w j β = 1 := by
  change sommeBlocs π n L w = 1
  rw [← mul_one (sommeBlocs π n L w), ← H.grad.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => H.somme_mul_proj a

/-- The blocks form a primitive decomposition. -/
theorem decompositionPrimitive : DecompositionPrimitive π n L (blocPrimitif π n L w) where
  idem _ hj _ hβ := H.blocPrimitif_idem hj hβ
  orth _ hj _ hβ _ hk _ hγ h := H.blocPrimitif_orth hj hβ hk hγ h
  sum := H.somme_blocs
  left _ hj _ _ a := H.proj_mul_blocPrimitif_ite hj a
  right j _ β _ a := H.blocPrimitif_mul_proj_ite j β a
  comm _ _ _ hβ := H.L_mul_blocPrimitif hβ
  top _ hj := H.L_mul_blocPrimitif_sommet hj
  image j hj β _ := ⟨w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β), by
    rw [H.blocPrimitif_zero hj, blocPrimitif_eq]⟩

end Lefschetz

/-- **Page 8, `(6.1) ⇒ (6.4)`: the primitive decomposition exists, over `ℤ` and with no module.**
In a ring `E` graded by orthogonal idempotents `π_a` (`a ∈ [0, 2n]`), let `L` have degree `2`
and let `wᵢ` (`i ≤ n`) of degree `-(2n - 2i)` satisfy `(6.3)ᵢ`:
`(wᵢ L^{n-i} - 1) πᵢ = 0` and `(L^{n-i} wᵢ - 1) π_{2n-i} = 0`. Then the elements
`p_{j,β} = L^β p_j w_j L^{n-j-β} π_{j+2β}`, with `p_j = π_j - L w_{j-2} L^{n-j+1} π_j`
(`p_j = π_j` for `j < 2`), form a primitive decomposition in the sense of
`DecompositionPrimitive`: orthogonal idempotents of sum `1`, `p_{j,β}` in degree `j + 2β`,
`L p_{j,β} = p_{j,β+1} L`, `L p_{j,n-j} = 0`, and `p_{j,β} ∈ L^β p_{j,0} E`. -/
@[montpellier "16, 8"]
theorem decomposition_primitive_existe (G : Graduation π n) {L : E} (hL : Homogene π 2 L)
    {w : ℕ → E} (hw : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w i))
    (h₁ : ∀ i ≤ n, w i * L ^ (n - i) * π i = π i)
    (h₂ : ∀ i ≤ n, L ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i)) :
    DecompositionPrimitive π n L (blocPrimitif π n L w) :=
  (Lefschetz.mk G hL hw h₁ h₂).decompositionPrimitive

/-- The primitive decomposition is unique: two decompositions for the same grading and the same
`L`, when the one-sided inverses `wᵢ` of `(6.3)` exist in `E`, coincide block by block. By the
formulas `(6.9)` and `(6.10)` of page 11 (`formule_bas`, `formule_haut`), each block is a
polynomial in `L`, the `wᵢ`, the `πₐ` and the blocks of smaller primitive degree. -/
theorem decomposition_primitive_unique {L : E} {w : ℕ → E}
    (h₁ : ∀ i ≤ n, w i * L ^ (n - i) * π i = π i)
    (h₂ : ∀ i ≤ n, L ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i)) {p p' : ℕ → ℕ → E}
    (D : DecompositionPrimitive π n L p) (D' : DecompositionPrimitive π n L p') :
    ∀ j ≤ n, ∀ β ≤ n - j, p j β = p' j β := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hS : ∑ j' ∈ Finset.range j, ∑ β' ∈ Finset.range (n - j' + 1), p j' β' =
        ∑ j' ∈ Finset.range j, ∑ β' ∈ Finset.range (n - j' + 1), p' j' β' :=
      Finset.sum_congr rfl fun j' hj' => Finset.sum_congr rfl fun β' hβ' => by
        rw [Finset.mem_range] at hj' hβ'
        exact ih j' hj' (by omega) β' (by omega)
    have bas : ∀ β, j + 2 * β ≤ n → p j β = p' j β := fun β hβ => by
      rw [D.formule_bas h₁ hj hβ, D'.formule_bas h₁ hj hβ, hS]
    intro β hβ
    by_cases hn : j + 2 * β ≤ n
    · exact bas β hn
    · rw [D.formule_haut h₂ hj hβ (by omega), D'.formule_haut h₂ hj hβ (by omega),
        bas _ (by omega)]

/-- **Pages 4–12, the criterion of no. 6 with the decomposition constructed** (finding
`16-graded-ring-lefschetz-criterion`): `critere_lefschetz` no longer assumes the primitive
decomposition. If `L ∈ ℰ` has degree `2` and the one-sided inverses `wᵢ` of `(6.3)` lie in the
subring `ℰ`, the primitive decomposition exists, and the grading projectors, every primitive
projector and a pseudo-inverse `Λ` of degree `-2` satisfying `(6.7)` lie in `ℰ`. -/
@[montpellier "16, 4–12"]
theorem critere_lefschetz_decomposition (ℰ : Subring E) (G : Graduation π n) {L : E}
    (hLE : L ∈ ℰ) (hL : Homogene π 2 L) {w : ℕ → E} (hwE : ∀ i ≤ n, w i ∈ ℰ)
    (hw : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w i))
    (h₁ : ∀ i ≤ n, w i * L ^ (n - i) * π i = π i)
    (h₂ : ∀ i ≤ n, L ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i)) :
    ∃ p : ℕ → ℕ → E, DecompositionPrimitive π n L p ∧ (∀ a, π a ∈ ℰ) ∧
      (∀ j ≤ n, ∀ β ≤ n - j, p j β ∈ ℰ) ∧
      ∃ Λ ∈ ℰ, Homogene π (-2) Λ ∧
        L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0 ∧
        Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j) :=
  have D := decomposition_primitive_existe G hL hw h₁ h₂
  ⟨_, D, critere_lefschetz ℰ G hLE hL hwE hw h₁ h₂ D⟩

end Existence

section Reciproque

namespace DecompositionPrimitive

variable {L : E} {p : ℕ → ℕ → E} (D : DecompositionPrimitive π n L p)
include D

theorem sommets_mul {k γ : ℕ} (hk : k ≤ n) (hγ : γ < n - k) :
    (∑ j ∈ Finset.range (n + 1), p j (n - j)) * p k γ = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact D.orth j (by omega) (n - j) le_rfl k hk γ hγ.le
    fun h => by simp only [Prod.mk.injEq] at h; omega

theorem bases_mul {k γ : ℕ} (hk : k ≤ n) (hγ1 : 1 ≤ γ) (hγ : γ ≤ n - k) :
    (∑ j ∈ Finset.range (n + 1), p j 0) * p k γ = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact D.orth j (by omega) 0 (Nat.zero_le _) k hk γ hγ
    fun h => by simp only [Prod.mk.injEq] at h; omega

variable {Λ : E}

theorem lambda_L_bloc (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {k γ : ℕ} (hk : k ≤ n) (hγ : γ < n - k) : Λ * L * p k γ = p k γ := by
  rw [r₂, sub_mul, one_mul, D.sommets_mul hk hγ, sub_zero]

theorem L_lambda_bloc (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    {k γ : ℕ} (hk : k ≤ n) (hγ1 : 1 ≤ γ) (hγ : γ ≤ n - k) : L * Λ * p k γ = p k γ := by
  rw [r₁, sub_mul, one_mul, D.bases_mul hk hγ1 hγ, sub_zero]

/-- Below the top of its chain, `Λ^m L^m` is the identity on a block. -/
theorem lambda_pow_L_pow_bloc (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {k β m : ℕ} (hk : k ≤ n) (h : β + m ≤ n - k) : Λ ^ m * L ^ m * p k β = p k β := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ m ih =>
    rw [pow_succ Λ m, pow_succ' L m]
    simp only [mul_assoc]
    rw [D.pow_mul_of_le hk (by omega), ← mul_assoc L, ← mul_assoc Λ, ← mul_assoc Λ,
      D.lambda_L_bloc r₂ hk (by omega), ← D.pow_mul_of_le hk (by omega), ← mul_assoc,
      ih (by omega)]

/-- `Λ` lowers a block that is not a bottom by one step. -/
theorem lambda_mul_bloc (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {k γ : ℕ} (hk : k ≤ n) (hγ1 : 1 ≤ γ) (hγ : γ ≤ n - k) :
    Λ * p k γ = p k (γ - 1) * (Λ * p k γ) := by
  obtain ⟨y, hy⟩ := D.image k hk γ hγ
  have hl := D.pow_mul_of_le (β := 0) (k := γ - 1) hk (by omega)
  rw [zero_add] at hl
  have hp : L ^ γ = L * L ^ (γ - 1) := by rw [← pow_succ']; congr 1; omega
  have e : p k γ = L * p k (γ - 1) * (L ^ (γ - 1) * y) := by
    rw [hy, hp, mul_assoc L, hl]; simp only [mul_assoc]
  have e2 : Λ * p k γ = p k (γ - 1) * (L ^ (γ - 1) * y) := by
    rw [e]; simp only [← mul_assoc]; rw [D.lambda_L_bloc r₂ hk (by omega)]
  rw [e2, ← mul_assoc (p k (γ - 1)) (p k (γ - 1)), D.idem k hk (γ - 1) (by omega)]

theorem lambda_pow_mul_bloc (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {k γ m : ℕ} (hk : k ≤ n) (hγ : γ ≤ n - k) (hm : m ≤ γ) :
    Λ ^ m * p k γ = p k (γ - m) * (Λ ^ m * p k γ) := by
  induction m with
  | zero => rw [pow_zero, one_mul, Nat.sub_zero, D.idem k hk γ hγ]
  | succ m ih =>
    have ih := ih (by omega)
    have hs := D.lambda_mul_bloc r₂ hk (γ := γ - m) (by omega) (by omega)
    rw [show γ - m - 1 = γ - (m + 1) by omega] at hs
    calc Λ ^ (m + 1) * p k γ = Λ * p k (γ - m) * (Λ ^ m * p k γ) := by
          conv_lhs => rw [pow_succ', mul_assoc, ih]
          rw [← mul_assoc]
      _ = p k (γ - (m + 1)) * (Λ * p k (γ - m)) * (Λ ^ m * p k γ) := by rw [← hs]
      _ = p k (γ - (m + 1)) * (Λ * (p k (γ - m) * (Λ ^ m * p k γ))) := by
          simp only [mul_assoc]
      _ = p k (γ - (m + 1)) * (Λ ^ (m + 1) * p k γ) := by
          rw [← ih, pow_succ', mul_assoc]

/-- Above the bottom of its chain, `L^m Λ^m` is the identity on a block. -/
theorem L_pow_lambda_pow_bloc (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {k γ m : ℕ} (hk : k ≤ n) (hγ : γ ≤ n - k) (hm : m ≤ γ) :
    L ^ m * Λ ^ m * p k γ = p k γ := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ m ih =>
    have T := D.lambda_pow_mul_bloc r₂ hk hγ (m := m) (by omega)
    calc L ^ (m + 1) * Λ ^ (m + 1) * p k γ = L ^ m * (L * Λ * (Λ ^ m * p k γ)) := by
          rw [pow_succ L, pow_succ' Λ]; simp only [mul_assoc]
      _ = L ^ m * (L * Λ * p k (γ - m) * (Λ ^ m * p k γ)) := by
          conv_lhs => rw [T]
          simp only [mul_assoc]
      _ = L ^ m * (p k (γ - m) * (Λ ^ m * p k γ)) := by
          rw [D.L_lambda_bloc r₁ hk (by omega) (by omega)]
      _ = L ^ m * Λ ^ m * p k γ := by rw [← T, mul_assoc]
      _ = p k γ := ih (by omega)

end DecompositionPrimitive

/-- **Page 9, `(2) ⇒ (1)`, over `ℤ` and with no module** (finding
`16-graded-ring-lefschetz-criterion`). Let `E` be graded by orthogonal idempotents `π_a`, `L` of
degree `2` with a primitive decomposition `p` in `E`, and `ℰ` a subring containing `L`. If some
`Λ ∈ ℰ` of degree `-2` satisfies `(6.7)`, `LΛ = 1 - ∑ p_{j,0}` and `ΛL = 1 - ∑ p_{j,n-j}`, then
`wᵢ = Λ^{n-i}` lies in `ℰ`, has degree `-(2n - 2i)` and satisfies `(6.3)ᵢ` — the folder's
« en prenant `wᵢ = Λ^{n-i}` » — and every grading projector lies in `ℰ`. -/
@[montpellier "16, 9"]
theorem lefschetz_of_pseudoInverse (ℰ : Subring E) (G : Graduation π n) {L : E}
    (hLE : L ∈ ℰ) (hL : Homogene π 2 L) {p : ℕ → ℕ → E} (D : DecompositionPrimitive π n L p)
    {Λ : E} (hΛE : Λ ∈ ℰ) (hΛ : Homogene π (-2) Λ)
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) :
    (∀ i ≤ n, Λ ^ (n - i) ∈ ℰ ∧ Homogene π (-(2 * ((n : ℤ) - i))) (Λ ^ (n - i)) ∧
      Λ ^ (n - i) * L ^ (n - i) * π i = π i ∧
      L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i) = π (2 * n - i)) ∧ ∀ a, π a ∈ ℰ := by
  have key : ∀ i ≤ n, Λ ^ (n - i) ∈ ℰ ∧ Homogene π (-(2 * ((n : ℤ) - i))) (Λ ^ (n - i)) ∧
      Λ ^ (n - i) * L ^ (n - i) * π i = π i ∧
      L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i) = π (2 * n - i) := by
    intro i hi
    refine ⟨ℰ.pow_mem hΛE _, homogene_congr (by omega) (G.homogene_pow' hΛ (n - i)), ?_, ?_⟩
    · rw [D.proj_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.mem_range] at hj hβ
      split_ifs with h
      · exact D.lambda_pow_L_pow_bloc r₂ (by omega) (by omega)
      · rw [mul_zero]
    · rw [D.proj_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [Finset.mem_range] at hj hβ
      split_ifs with h
      · exact D.L_pow_lambda_pow_bloc r₁ r₂ (by omega) (by omega) (by omega)
      · rw [mul_zero]
  exact ⟨key, projecteurs_mem_lefschetz ℰ G hLE hL (fun i => Λ ^ (n - i))
    (fun i hi => (key i hi).1) (fun i hi => (key i hi).2.1) (fun i hi => (key i hi).2.2.1)
    fun i hi => (key i hi).2.2.2⟩

/-- **Page 9, `(1) ⇔ (2)`, over `ℤ` and with no module.** For a primitive decomposition `p` of
`L` in `E` (it exists as soon as `(6.3)` holds in `E`, `decomposition_primitive_existe`), the
one-sided inverses `wᵢ` of `(6.3)` can be found in the subring `ℰ ∋ L` if and only if `ℰ`
contains a pseudo-inverse `Λ` of degree `-2` satisfying `(6.7)`. -/
@[montpellier "16, 9"]
theorem lefschetz_iff_pseudoInverse (ℰ : Subring E) (G : Graduation π n) {L : E}
    (hLE : L ∈ ℰ) (hL : Homogene π 2 L) {p : ℕ → ℕ → E} (D : DecompositionPrimitive π n L p) :
    (∃ w : ℕ → E, ∀ i ≤ n, w i ∈ ℰ ∧ Homogene π (-(2 * ((n : ℤ) - i))) (w i) ∧
      w i * L ^ (n - i) * π i = π i ∧ L ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i)) ↔
    ∃ Λ ∈ ℰ, Homogene π (-2) Λ ∧
      L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0 ∧
      Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j) := by
  constructor
  · rintro ⟨w, hw⟩
    exact (critere_lefschetz ℰ G hLE hL (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2.1)
      (fun i hi => (hw i hi).2.2.1) (fun i hi => (hw i hi).2.2.2) D).2.2
  · rintro ⟨Λ, hΛE, hΛ, r₁, r₂⟩
    exact ⟨fun i => Λ ^ (n - i), (lefschetz_of_pseudoInverse ℰ G hLE hL D hΛE hΛ r₁ r₂).1⟩

end Reciproque

end Grothendieck.Folder16
