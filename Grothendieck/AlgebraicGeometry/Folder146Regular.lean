/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.Tangent
import Grothendieck.Attr

/-!
# Folder 146: the orders of `L` and `Lₙ` with regular trivialisations

`OpenProblems.Tangent.TangentOrderL` and `TangentOrderLi` ask the question of the table of
folder 146 with the equivariant sections required to be regular. Both hold: the lower bounds of
`Folder146.lean` need no regularity (`dvd_of_trivL`, `dvd_of_trivLi`), and the trivialisations it
builds, `disc^q` and `(∏ᵢ [vᵢ p])^{2(k−1)q} / disc(v)^q`, are regular: a power of the polynomial
`discPoly` (resp. a product of powers of `discPolyLi` and `brpPoly`) divided by a power of the
product of the brackets.

## Main results

* `eval_discPoly`, `eval_discPolyLi`, `eval_brpPoly`: the brackets as polynomials;
* `isRegularL_disc`, `isRegularLi_brp`: the two trivialisations are regular;
* `tangentOrderL` (`n ≥ 2`), `tangentOrderLi` (`n ≥ 3`): the two propositions, over `ℂ`.
-/

@[expose] public section

namespace Grothendieck.Folder146Regular

open Grothendieck.Folder146 OpenProblems.Tangent MvPolynomial

variable {K : Type*} [Field K]

/-- The bracket `[vᵢ vⱼ]` as a polynomial in the coordinates. -/
noncomputable def brPoly {ι : Type*} (i j : ι) : MvPolynomial (ι × Fin 2) K :=
  X (i, 0) * X (j, 1) - X (i, 1) * X (j, 0)

theorem eval_brPoly {ι : Type*} (v : ι → K × K) (i j : ι) :
    eval (coord v) (brPoly i j) = br (v i) (v j) := by
  simp [brPoly, coord, br]

/-- The product of the brackets over the ordered pairs, as a polynomial. -/
noncomputable def discPoly (n : ℕ) : MvPolynomial (Fin n × Fin 2) K :=
  ∏ i, ∏ j, if i = j then 1 else brPoly i j

theorem eval_discPoly {n : ℕ} (v : Fin n → K × K) : eval (coord v) (discPoly n) = disc v := by
  simp only [discPoly, disc, map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [eval_brPoly]

/-- `disc v` as a polynomial in the coordinates of `p` (`none`) and `v` (`some i`). -/
noncomputable def discPolyLi (k : ℕ) : MvPolynomial (Option (Fin k) × Fin 2) K :=
  ∏ i, ∏ j, if i = j then 1 else brPoly (some i) (some j)

/-- `brp p v = ∏ᵢ [vᵢ p]` as a polynomial. -/
noncomputable def brpPoly (k : ℕ) : MvPolynomial (Option (Fin k) × Fin 2) K :=
  ∏ i, brPoly (some i) none

theorem eval_discPolyLi {k : ℕ} (p : K × K) (v : Fin k → K × K) :
    eval (coord fun o => o.elim p v) (discPolyLi k) = disc v := by
  simp only [discPolyLi, disc, map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [eval_brPoly]

theorem eval_brpPoly {k : ℕ} (p : K × K) (v : Fin k → K × K) :
    eval (coord fun o => o.elim p v) (brpPoly k) = brp p v := by
  simp [brpPoly, brp, map_prod, eval_brPoly]

/-- `disc^q` is regular. -/
theorem isRegularL_disc {n : ℕ} (q : ℤ) : IsRegularL (fun v : Fin n → K × K => disc v ^ q) := by
  refine ⟨discPoly n ^ q.toNat, (-q).toNat, fun v hv => ?_⟩
  have hd := disc_ne hv
  rw [map_pow, eval_discPoly, ← zpow_natCast (disc v) (-q).toNat, ← zpow_add₀ hd,
    ← zpow_natCast]
  congr 1
  omega

/-- `(∏ᵢ [vᵢ p])^{2(k−1)q} / disc(v)^q` is regular. -/
theorem isRegularLi_brp {k : ℕ} (q : ℤ) :
    IsRegularLi fun (p : K × K) (v : Fin k → K × K) =>
      (brp p v ^ (2 * (k - 1)) / disc v) ^ q := by
  set a := 2 * (k - 1)
  refine ⟨brpPoly k ^ ((a + 1) * q.toNat) * discPolyLi k ^ ((a + 1) * (-q).toNat),
    q.toNat + a * (-q).toNat, fun p v hv hp => ?_⟩
  have hD := disc_ne hv
  have hB : brp p v ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [show br (v i) p = -br p (v i) by simp only [br]; ring]; exact neg_ne_zero.2 (hp i)
  rw [map_mul, map_pow, map_pow, eval_brpPoly, eval_discPolyLi]
  dsimp only
  have hq : (q : ℤ) = (q.toNat : ℤ) - ((-q).toNat : ℤ) := by omega
  rw [div_eq_mul_inv, mul_zpow, inv_zpow', ← zpow_natCast (brp p v) a, ← zpow_mul, mul_pow,
    ← zpow_natCast (disc v), ← zpow_natCast (brp p v) (q.toNat + a * (-q).toNat),
    ← zpow_natCast (brp p v) ((a + 1) * q.toNat), ← zpow_natCast (disc v) ((a + 1) * (-q).toNat)]
  calc brp p v ^ ((a : ℤ) * q) * disc v ^ (-q) *
        (disc v ^ ((q.toNat + a * (-q).toNat : ℕ) : ℤ) *
          brp p v ^ ((q.toNat + a * (-q).toNat : ℕ) : ℤ))
      = brp p v ^ ((a : ℤ) * q + ((q.toNat + a * (-q).toNat : ℕ) : ℤ)) *
          disc v ^ (-q + ((q.toNat + a * (-q).toNat : ℕ) : ℤ)) := by
        rw [zpow_add₀ hB, zpow_add₀ hD]; ring
    _ = _ := by
        congr 2
        · push_cast; linear_combination (a : ℤ) * hq
        · push_cast; linear_combination (-1 : ℤ) * hq

/-- **The order of `L`, with regular sections**: `TangentOrderL n` holds for `n ≥ 2`. -/
@[montpellier "146, 70–73"]
theorem tangentOrderL {n : ℕ} (hn : 2 ≤ n) : TangentOrderL n := fun m => by
  refine ⟨fun ⟨F, _, hF⟩ => (trivL_iff hn (Complex.isPrimitiveRoot_exp (n - 1) (by omega)) m).1
    ⟨F, hF⟩, fun h => ?_⟩
  obtain ⟨q, rfl⟩ := h
  exact ⟨_, isRegularL_disc q, trivLWith_disc q⟩

/-- **The order of `Lₙ`, with regular sections**: `TangentOrderLi n` holds for `n ≥ 3`. -/
@[montpellier "146, 70–73"]
theorem tangentOrderLi {n : ℕ} (hn : 3 ≤ n) : TangentOrderLi n := fun m => by
  refine ⟨fun ⟨F, _, hF⟩ => (trivLi_iff hn (Complex.isPrimitiveRoot_exp (n - 1) (by omega))
    (Complex.isPrimitiveRoot_exp (n - 2) (by omega)) m).1 ⟨F, hF⟩, fun h => ?_⟩
  obtain ⟨q, rfl⟩ := h
  have e : (n - 1 - 1 : ℕ) = n - 2 := by omega
  have := trivLiWith_brp (K := ℂ) (k := n - 1) q
  rw [e] at this
  exact ⟨_, isRegularLi_brp q, this⟩

end Grothendieck.Folder146Regular
