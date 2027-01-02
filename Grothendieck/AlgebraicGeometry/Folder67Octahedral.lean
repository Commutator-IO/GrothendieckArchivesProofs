/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 67: Klein groups and octahedral configurations on the projective line (page 85)

The Proposition of page 85: let `X` be the projective line over an algebraically closed field `k`
of characteristic `≠ 2` (it is enough that `k` be stable under square roots) and `G = Aut_k X`;
then there is a one to one correspondence between a) the subgroups `V` of `G` isomorphic to `D₂`,
b) the subgroups `Γ` of `G` isomorphic to `𝔖₄`, c) the « octahedral » subsets `S` of `X(k)`, i.e.
those that an automorphism sends to `{0, ∞, ±1, ±i}`; `S` is the set of the ramification points of
the action of `V`.

Here `X(k) = k ∪ {∞}` is `OnePoint K` with the action of `GL₂(K)` of Mathlib and `G` is the image
`PG K` of `GL₂(K)` in the group of its permutations.

## Main results

* `page85_ac`: the correspondence between a) and c). The map `V ↦ S` takes its values in the
  octahedral subsets and is surjective, in every characteristic `≠ 2`; it is injective if and only
  if `5 ≠ 0` in `k`.
* `page85_fails`: so in characteristic `5` the Proposition, as it is written, is not correct: two
  different groups `V` have the same `S`. There `{0, ∞, ±1, ±i} = ℙ¹(𝔽₅)` is stable under
  `z ↦ z + 1`, which does not normalise the group `{z, −z, 1/z, −1/z}`
  (compare folder 64, `Folder64.fixer_nontrivial_char5` and `Folder64.card_pgl`).
* `page85_ac_bijective`: with the additional hypothesis `5 ≠ 0`, the correspondence between a) and
  c) is one to one.

* `page85_ab`: the correspondence between a) and b), in every characteristic `≠ 2`, `5` included:
  `V ↦ Nor_G(V)` is one to one from the subgroups isomorphic to `D₂` to the subgroups isomorphic
  to `𝔖₄`, and `V` is the only subgroup of `Nor_G(V)` isomorphic to `D₂` that is normal in it.

The equivalence of categories written in the margin and the octahedral structure of `S` are not
treated in this file.

## Sources

The remark on characteristic 5 is also in Book IV, Theorem 4.2, of the text aiXiv 261217.000002
(and the correspondence between a) and b) in its Proposition 4.1), produced by an AI and checked by
no person; the proofs here are ours.

## References

* A. Grothendieck, folder 67, p. 85; folder 64, pp. 48–51
-/

@[expose] public section

namespace Grothendieck.Folder67Octahedral

open OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-! ## The homographies -/

/-- The homography `z ↦ (az + b)/(cz + d)`. -/
noncomputable def mo (a b c d : K) (h : a * d - b * c ≠ 0) : Equiv.Perm (OnePoint K) :=
  MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rwa [Matrix.det_fin_two_of]))

variable (K) in
/-- The group of the automorphisms of the projective line, acting on its points. -/
noncomputable def PG : Subgroup (Equiv.Perm (OnePoint K)) :=
  (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)).range

theorem mo_infty {a b c d : K} (h : a * d - b * c ≠ 0) :
    mo a b c d h ∞ = if c = 0 then ∞ else ((a / c : K) : OnePoint K) :=
  smul_infty_eq_ite _

theorem mo_coe {a b c d : K} (h : a * d - b * c ≠ 0) (x : K) :
    mo a b c d h (x : OnePoint K) =
      if c * x + d = 0 then ∞ else (((a * x + b) / (c * x + d) : K) : OnePoint K) :=
  smul_some_eq_ite

theorem mo_mem {a b c d : K} (h : a * d - b * c ≠ 0) : mo a b c d h ∈ PG K := ⟨_, rfl⟩

theorem exists_mo {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K) :
    ∃ a b c d h, σ = mo a b c d h := by
  obtain ⟨g, rfl⟩ := hσ
  have h := g.det_ne_zero
  rw [Matrix.det_fin_two] at h
  refine ⟨_, _, _, _, h, congrArg _ (Units.ext ?_)⟩
  exact Matrix.eta_fin_two _

/-- Two proportional matrices define the same homography. -/
theorem mo_eq {a b c d a' b' c' d' : K} {h : a * d - b * c ≠ 0} {h' : a' * d' - b' * c' ≠ 0}
    (t : K) (ht : t ≠ 0) (ha : a = t * a') (hb : b = t * b') (hc : c = t * c')
    (hd : d = t * d') : mo a b c d h = mo a' b' c' d' h' := by
  subst ha hb hc hd
  refine Equiv.ext fun x => ?_
  cases x with
  | infty =>
    rw [mo_infty, mo_infty, mul_div_mul_left _ _ ht]
    simp only [mul_eq_zero, ht, false_or]
  | coe x =>
    rw [mo_coe, mo_coe, show t * c' * x + t * d' = t * (c' * x + d') by ring,
      show t * a' * x + t * b' = t * (a' * x + b') by ring, mul_div_mul_left _ _ ht]
    simp only [mul_eq_zero, ht, false_or]

theorem mo_mul {a b c d a' b' c' d' : K} (h : a * d - b * c ≠ 0) (h' : a' * d' - b' * c' ≠ 0) :
    mo a b c d h * mo a' b' c' d' h' =
      mo (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') (by
        intro e
        exact mul_ne_zero h h' (by linear_combination e)) := by
  rw [mo, mo, ← map_mul, mo]
  congr 1
  refine Units.ext ?_
  change !![a, b; c, d] * !![a', b'; c', d'] = _
  rw [Matrix.mul_fin_two]
  rfl

theorem mo_one : mo (1 : K) 0 0 1 (by norm_num) = 1 := by
  refine Equiv.ext fun x => ?_
  cases x with
  | infty => rw [mo_infty, ite_eq_left rfl]; rfl
  | coe x =>
    rw [mo_coe, ite_eq_right (by norm_num)]
    norm_num

/-- An involution is given by a matrix of trace `0`. -/
theorem exists_mo_inv {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K) (h1 : σ ≠ 1)
    (h2 : σ * σ = 1) : ∃ a b c, ∃ h : a * -a - b * c ≠ 0, σ = mo a b c (-a) h := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mo hσ
  by_cases hd : a + d = 0
  · obtain rfl : d = -a := by linear_combination hd
    exact ⟨a, b, c, h, rfl⟩
  · exfalso
    rw [mo_mul] at h2
    have e1 := congrArg (fun s => s ∞) h2
    simp only [mo_infty, Equiv.Perm.one_apply] at e1
    have hc : c = 0 := by
      by_contra hc
      have : c * a + d * c ≠ 0 := by
        rw [show c * a + d * c = c * (a + d) by ring]
        exact mul_ne_zero hc hd
      rw [ite_eq_right this] at e1
      exact coe_ne_infty _ e1
    subst hc
    have hd0 : d ≠ 0 := fun e => h (by rw [e]; ring)
    have ha0 : a ≠ 0 := fun e => h (by rw [e]; ring)
    have e0 := congrArg (fun s => s ((0 : K) : OnePoint K)) h2
    have e2 := congrArg (fun s => s ((1 : K) : OnePoint K)) h2
    simp only [mo_coe, Equiv.Perm.one_apply] at e0 e2
    rw [ite_eq_right (by simp [hd0]), OnePoint.coe_eq_coe, div_eq_iff (by simp [hd0])] at e0
    rw [ite_eq_right (by simp [hd0]), OnePoint.coe_eq_coe, div_eq_iff (by simp [hd0])] at e2
    have hb : b = 0 := (mul_eq_zero.1 (by linear_combination e0 : b * (a + d) = 0)).resolve_right hd
    subst hb
    have had : a = d := by
      have : (a - d) * (a + d) = 0 := by linear_combination e2
      linear_combination (mul_eq_zero.1 this).resolve_right hd
    subst had
    exact h1 ((mo_eq a ha0 (by ring) (by ring) (by ring) (by ring)).trans mo_one)

/-! ## The group `{z, −z, 1/z, −1/z}` -/

/-- The group `{1, n, j, nj}` for two commuting involutions `n`, `j`. -/
def kl {G : Type*} [Group G] (n j : G) (hn : n * n = 1) (hj : j * j = 1) (hc : n * j = j * n) :
    Subgroup G where
  carrier := {1, n, j, n * j}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have e1 : n * (n * j) = j := by rw [← mul_assoc, hn, one_mul]
    have e2 : j * (n * j) = n := by rw [hc, ← mul_assoc, hj, one_mul]
    have e3 : n * j * n = j := by rw [hc, mul_assoc, hn, mul_one]
    have e4 : n * j * j = n := by rw [mul_assoc, hj, mul_one]
    have e5 : n * j * (n * j) = 1 := by rw [mul_assoc, e2, hn]
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [one_mul, mul_one, hn, hj, e1, e2, e3, e4, e5, ← hc, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]
  inv_mem' := by
    have e5 : n * j * (n * j) = 1 := by rw [mul_assoc, hc, ← mul_assoc j, hj, one_mul, hn]
    rintro _ (rfl | rfl | rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_left hn))
    · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_left hj)))
    · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_left e5)))

theorem mem_kl {G : Type*} [Group G] {n j x : G} {hn : n * n = 1} {hj : j * j = 1}
    {hc : n * j = j * n} : x ∈ kl n j hn hj hc ↔ x = 1 ∨ x = n ∨ x = j ∨ x = n * j := Iff.rfl

theorem card_kl {G : Type*} [Group G] {n j : G} (hn : n * n = 1) (hj : j * j = 1)
    (hc : n * j = j * n) (h1 : n ≠ 1) (h2 : j ≠ 1) (h3 : n ≠ j) :
    Nat.card (kl n j hn hj hc) = 4 := by
  classical
  have h4 : n * j ≠ 1 := fun h => h3 (mul_right_cancel (h.trans hj.symm))
  have h5 : n * j ≠ n := fun h => h2 (mul_eq_left.1 h)
  have h6 : n * j ≠ j := fun h => h1 (mul_eq_right.1 h)
  have e : ((kl n j hn hj hc : Subgroup G) : Set G) = (({1, n, j, n * j} : Finset G) : Set G) := by
    push_cast
    rfl
  change Nat.card ((kl n j hn hj hc : Subgroup G) : Set G) = 4
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair h6.symm]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h3, h5.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1.symm, h2.symm, h4.symm⟩

/-- A Klein group is `{1, σ, τ, στ}`. -/
theorem exists_kl {G : Type*} [Group G] (V : Subgroup G) [IsKleinFour V] :
    ∃ σ ∈ V, ∃ τ ∈ V, ∃ hn hj hc, σ ≠ 1 ∧ τ ≠ 1 ∧ σ ≠ τ ∧ V = kl σ τ hn hj hc := by
  have c4 : Nat.card V = 4 := IsKleinFour.card_four
  have sq (x : V) : x * x = 1 := by
    have h := Monoid.pow_exponent_eq_one x
    rwa [IsKleinFour.exponent_two, sq] at h
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by rw [c4]; norm_num)
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by rw [c4]; norm_num)
  obtain ⟨x, hx⟩ := exists_ne (1 : V)
  have : ∃ y : V, y ≠ 1 ∧ y ≠ x := by
    by_contra! H
    have h2 : (Set.univ : Set V) ⊆ {1, x} := fun y _ => by
      by_cases hy : y = 1
      · exact Or.inl hy
      · exact Or.inr (H y hy)
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_univ, c4, Set.ncard_pair hx.symm] at h3
    omega
  obtain ⟨y, hy, hyx⟩ := this
  have hxx : x.val * x.val = 1 := congrArg Subtype.val (sq x)
  have hyy : y.val * y.val = 1 := congrArg Subtype.val (sq y)
  have hxy : x.val * y.val = y.val * x.val := by
    have h : x * y * (x * y) = 1 := sq _
    have h' : x * y = y * x := by
      have e1 : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_left h
      rw [← e1, mul_inv_rev, inv_eq_of_mul_eq_one_left (sq x), inv_eq_of_mul_eq_one_left (sq y)]
    exact congrArg Subtype.val h'
  have n1 : x.val ≠ 1 := fun h => hx (Subtype.ext h)
  have n2 : y.val ≠ 1 := fun h => hy (Subtype.ext h)
  have n3 : x.val ≠ y.val := fun h => hyx (Subtype.ext h.symm)
  refine ⟨x, x.property, y, y.property, hxx, hyy, hxy, n1, n2, n3, ?_⟩
  refine (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [one_mem _, x.property, y.property, mul_mem x.property y.property]
  · rw [c4, card_kl hxx hyy hxy n1 n2 n3]

variable (K) in
/-- `z ↦ −z`. -/
noncomputable def ng : Equiv.Perm (OnePoint K) := mo (-1) 0 0 1 (by norm_num)

variable (K) in
/-- `z ↦ 1/z`. -/
noncomputable def jj : Equiv.Perm (OnePoint K) := mo 0 1 1 0 (by norm_num)

theorem ng_ng : ng K * ng K = 1 := by
  rw [ng, mo_mul, ← mo_one]
  exact mo_eq 1 one_ne_zero (by ring) (by ring) (by ring) (by ring)

theorem jj_jj : jj K * jj K = 1 := by
  rw [jj, mo_mul, ← mo_one]
  exact mo_eq 1 one_ne_zero (by ring) (by ring) (by ring) (by ring)

theorem ng_jj_eq : ng K * jj K = mo 0 (-1) 1 0 (by norm_num) := by
  rw [ng, jj, mo_mul]
  exact mo_eq 1 one_ne_zero (by ring) (by ring) (by ring) (by ring)

theorem ng_jj : ng K * jj K = jj K * ng K := by
  rw [ng_jj_eq, ng, jj, mo_mul]
  exact mo_eq (-1) (by norm_num) (by ring) (by ring) (by ring) (by ring)

variable (K) in
/-- The group `{z, −z, 1/z, −1/z}`. -/
noncomputable def V0 : Subgroup (Equiv.Perm (OnePoint K)) := kl (ng K) (jj K) ng_ng jj_jj ng_jj

theorem ng_inf : ng K ∞ = ∞ := by rw [ng, mo_infty, ite_eq_left rfl]

theorem jj_inf : jj K ∞ = ((0 : K) : OnePoint K) := by
  rw [jj, mo_infty, ite_eq_right one_ne_zero, zero_div]

theorem ng_coe (x : K) : ng K (x : OnePoint K) = ((-x : K) : OnePoint K) := by
  rw [ng, mo_coe, ite_eq_right (by norm_num)]
  norm_num

theorem ng_ne_one (h2 : (2 : K) ≠ 0) : ng K ≠ 1 := fun h => by
  have e := congrArg (fun s => s ((1 : K) : OnePoint K)) h
  simp only [ng_coe, Equiv.Perm.one_apply, OnePoint.coe_eq_coe] at e
  exact h2 (by linear_combination -e)

theorem jj_ne_one : jj K ≠ 1 := fun h => by
  have e := congrArg (fun s => s ∞) h
  rw [jj_inf] at e
  exact coe_ne_infty _ e

theorem ng_ne_jj : ng K ≠ jj K := fun h => by
  have e := congrArg (fun s => s ∞) h
  rw [ng_inf, jj_inf] at e
  exact infty_ne_coe _ e

/-! ## The ramification points -/

/-- The set of the ramification points of `V`: the points fixed by an element `≠ 1`. -/
def ram (V : Subgroup (Equiv.Perm (OnePoint K))) : Set (OnePoint K) :=
  {x | ∃ σ ∈ V, σ ≠ 1 ∧ σ x = x}

/-- Conjugation of a subgroup. -/
def cj (h : Equiv.Perm (OnePoint K)) (V : Subgroup (Equiv.Perm (OnePoint K))) :
    Subgroup (Equiv.Perm (OnePoint K)) := V.map (MulAut.conj h).toMonoidHom

omit [Field K] [DecidableEq K] in
theorem mem_cj {h σ : Equiv.Perm (OnePoint K)} {V : Subgroup (Equiv.Perm (OnePoint K))} :
    σ ∈ cj h V ↔ ∃ τ ∈ V, h * τ * h⁻¹ = σ := Iff.rfl

omit [Field K] [DecidableEq K] in
theorem ram_cj (h : Equiv.Perm (OnePoint K)) (V : Subgroup (Equiv.Perm (OnePoint K))) :
    ram (cj h V) = h '' ram V := by
  ext x
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, h1, h2⟩
    refine ⟨h.symm x, ⟨τ, hτ, fun e => h1 ?_, ?_⟩, h.apply_symm_apply x⟩
    · rw [e, map_one]
    · have h3 : h (τ (h.symm x)) = x := h2
      have h4 := congrArg h.symm h3
      rwa [h.symm_apply_apply] at h4
  · rintro ⟨y, ⟨τ, hτ, h1, h2⟩, rfl⟩
    refine ⟨_, ⟨τ, hτ, rfl⟩, fun e => h1 ((MulAut.conj h).injective (e.trans (map_one _).symm)), ?_⟩
    change h (τ (h.symm (h y))) = h y
    rw [h.symm_apply_apply, h2]

variable (K) in
/-- The set `{0, ∞, ±1, ±i}`: `∞` and the roots of `x(x⁴ − 1)` (`octa_eq`). -/
def octa : Set (OnePoint K) := {∞} ∪ (↑) '' {x : K | x = 0 ∨ x ^ 4 = 1}

omit [DecidableEq K] in
theorem inf_mem : (∞ : OnePoint K) ∈ octa K := Or.inl rfl

omit [DecidableEq K] in
theorem coe_mem {x : K} : (x : OnePoint K) ∈ octa K ↔ x = 0 ∨ x ^ 4 = 1 := by
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · exact (coe_ne_infty _ h).elim
    · exact OnePoint.coe_eq_coe.1 h ▸ hy
  · exact fun h => Or.inr ⟨x, h, rfl⟩

omit [DecidableEq K] in
theorem pow_four {i x : K} (hi : i ^ 2 = -1) :
    x ^ 4 = 1 ↔ x = 1 ∨ x = -1 ∨ x = i ∨ x = -i := by
  have e : x ^ 4 - 1 = (x - 1) * ((x + 1) * ((x - i) * (x + i))) := by
    linear_combination (x ^ 2 - 1) * hi
  rw [← sub_eq_zero, e, mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

omit [DecidableEq K] in
theorem octa_eq {i : K} (hi : i ^ 2 = -1) :
    octa K = {∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ((-1 : K) : OnePoint K),
      (i : OnePoint K), ((-i : K) : OnePoint K)} := by
  ext x
  cases x with
  | infty => exact iff_of_true inf_mem (Or.inl rfl)
  | coe x =>
    rw [coe_mem, pow_four hi]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe, coe_ne_infty,
      false_or]

/-- The ramification points of `{z, −z, 1/z, −1/z}` are `0, ∞, ±1, ±i`. -/
theorem ram_V0 (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) : ram (V0 K) = octa K := by
  obtain ⟨i, hi⟩ := hs (-1)
  have hi : i ^ 2 = -1 := by rw [hi, sq]
  have h4 : ng K * jj K ≠ 1 := fun h => ng_ne_jj (mul_right_cancel (h.trans jj_jj.symm))
  have jc (x : K) (hx : x ≠ 0) : jj K (x : OnePoint K) = ((1 / x : K) : OnePoint K) := by
    rw [jj, mo_coe, ite_eq_right (by simpa using hx)]
    simp only [zero_mul, one_mul, zero_add, add_zero]
  ext x
  constructor
  · rintro ⟨σ, hσ, h1, hx⟩
    cases x with
    | infty => exact inf_mem
    | coe x =>
      rw [coe_mem]
      by_cases h0 : x = 0
      · exact Or.inl h0
      right
      rcases mem_kl.1 hσ with rfl | rfl | rfl | rfl
      · exact (h1 rfl).elim
      · rw [ng_coe, OnePoint.coe_eq_coe] at hx
        exact (mul_ne_zero h2 h0 (by linear_combination -hx)).elim
      · rw [jc x h0, OnePoint.coe_eq_coe, div_eq_iff h0] at hx
        linear_combination (-1 - x ^ 2) * hx
      · rw [Equiv.Perm.mul_apply, jc x h0, ng_coe, OnePoint.coe_eq_coe, ← neg_div,
          div_eq_iff h0] at hx
        linear_combination (1 - x ^ 2) * hx
  · intro hx
    cases x with
    | infty => exact ⟨ng K, Or.inr (Or.inl rfl), ng_ne_one h2, ng_inf⟩
    | coe x =>
      rcases coe_mem.1 hx with rfl | hx
      · exact ⟨ng K, Or.inr (Or.inl rfl), ng_ne_one h2, by rw [ng_coe, neg_zero]⟩
      · have h0 : x ≠ 0 := fun h => by rw [h] at hx; norm_num at hx
        have e : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by linear_combination hx
        rcases mul_eq_zero.1 e with e | e
        · refine ⟨jj K, Or.inr (Or.inr (Or.inl rfl)), jj_ne_one, ?_⟩
          rw [jc x h0, OnePoint.coe_eq_coe, div_eq_iff h0]
          linear_combination -e
        · refine ⟨ng K * jj K, Or.inr (Or.inr (Or.inr rfl)), h4, ?_⟩
          rw [Equiv.Perm.mul_apply, jc x h0, ng_coe, OnePoint.coe_eq_coe, ← neg_div,
            div_eq_iff h0]
          linear_combination -e

/-! ## All the Klein groups are conjugate -/

omit [DecidableEq K] in
theorem mo_inv_ne {a b c : K} (h : a * -a - b * c ≠ 0) : a ^ 2 + b * c ≠ 0 := fun e =>
  h (by linear_combination -e)

/-- An involution is conjugate to `z ↦ −z`. -/
theorem exists_conj_ng (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x)
    {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K) (h1 : σ ≠ 1) (h3 : σ * σ = 1) :
    ∃ h ∈ PG K, h * ng K = σ * h := by
  obtain ⟨a, b, c, hd, rfl⟩ := exists_mo_inv hσ h1 h3
  obtain ⟨r, hr⟩ := hs (a ^ 2 + b * c)
  have hr0 : r ≠ 0 := fun e => mo_inv_ne hd (by rw [hr, e, zero_mul])
  by_cases hc : c = 0
  · subst hc
    have ha : a ≠ 0 := fun e => hd (by rw [e]; ring)
    refine ⟨mo 1 (-b) 0 (2 * a) (by simpa using mul_ne_zero h2 ha), mo_mem _, ?_⟩
    rw [ng, mo_mul, mo_mul]
    exact mo_eq (-1 / a) (div_ne_zero (by norm_num) ha) (by field_simp; ring)
      (by field_simp; ring) (by ring) (by field_simp; ring)
  · have hdet : (a + r) * c - (a - r) * c ≠ 0 := by
      rw [show (a + r) * c - (a - r) * c = 2 * (r * c) by ring]
      exact mul_ne_zero h2 (mul_ne_zero hr0 hc)
    refine ⟨mo (a + r) (a - r) c c hdet, mo_mem _, ?_⟩
    rw [ng, mo_mul, mo_mul]
    refine mo_eq (-1 / r) (div_ne_zero (by norm_num) hr0) ?_ ?_ ?_ ?_ <;> field_simp
    · linear_combination hr
    · linear_combination hr
    · ring
    · ring

/-- An involution `≠ z ↦ −z` that commutes with `z ↦ −z` is `z ↦ q/z`. -/
theorem commute_ng (h2 : (2 : K) ≠ 0) {τ : Equiv.Perm (OnePoint K)} (hτ : τ ∈ PG K)
    (h1 : τ ≠ 1) (h3 : τ * τ = 1) (hn : τ ≠ ng K) (hc : ng K * τ = τ * ng K) :
    ∃ q : K, ∃ hq : (0 : K) * 0 - q * 1 ≠ 0, τ = mo 0 q 1 0 hq := by
  obtain ⟨a, b, c, hd, rfl⟩ := exists_mo_inv hτ h1 h3
  have e1 := congrArg (fun s => s ∞) hc
  have e2 := congrArg (fun s => s ((0 : K) : OnePoint K)) hc
  simp only [Equiv.Perm.mul_apply, ng_inf, ng_coe, neg_zero, mo_infty, mo_coe] at e1 e2
  by_cases hc0 : c = 0
  · subst hc0
    have ha : a ≠ 0 := fun e => hd (by rw [e]; ring)
    rw [ite_eq_right (by simpa using ha), ng_coe, OnePoint.coe_eq_coe] at e2
    have hb : b = 0 := by
      have h4 : (a * 0 + b) / (0 * 0 + -a) = 0 :=
        (mul_eq_zero.1 (by linear_combination -e2 : (2 : K) * _ = 0)).resolve_left h2
      simpa [ha] using h4
    subst hb
    exact (hn (mo_eq (-a) (neg_ne_zero.2 ha) (by ring) (by ring) (by ring) (by ring))).elim
  · rw [ite_eq_right hc0, ng_coe, OnePoint.coe_eq_coe] at e1
    have ha : a = 0 := by
      have h4 : a / c = 0 :=
        (mul_eq_zero.1 (by linear_combination -e1 : (2 : K) * _ = 0)).resolve_left h2
      simpa [hc0] using h4
    subst ha
    have hb : b ≠ 0 := fun e => hd (by rw [e]; ring)
    exact ⟨b / c, by simpa using ⟨hb, hc0⟩, mo_eq c hc0 (by ring) (by field_simp) (by ring)
      (by ring)⟩

theorem one_mem_PG : (1 : Equiv.Perm (OnePoint K)) ∈ PG K := one_mem _

/-- Every subgroup isomorphic to `D₂` is conjugate to `{z, −z, 1/z, −1/z}`. -/
theorem exists_cj (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x)
    {V : Subgroup (Equiv.Perm (OnePoint K))} (hV : V ≤ PG K) [IsKleinFour V] :
    ∃ h ∈ PG K, V = cj h (V0 K) := by
  obtain ⟨σ, hσ, τ, hτ, s1, t1, hc, nσ, nτ, nst, rfl⟩ := exists_kl V
  obtain ⟨h, hh, e⟩ := exists_conj_ng h2 hs (hV hσ) nσ s1
  have eσ : h⁻¹ * σ * h = ng K := by rw [mul_assoc, ← e, inv_mul_cancel_left]
  have cinj {x y : Equiv.Perm (OnePoint K)} (hxy : h⁻¹ * x * h = h⁻¹ * y * h) : x = y :=
    mul_left_cancel (mul_right_cancel hxy)
  obtain ⟨q, hq, eτ⟩ := commute_ng (τ := h⁻¹ * τ * h) h2
    (mul_mem (mul_mem (inv_mem hh) (hV hτ)) hh)
    (fun h1 => nτ (cinj (h1.trans (by group))))
    (by rw [show h⁻¹ * τ * h * (h⁻¹ * τ * h) = h⁻¹ * (τ * τ) * h by group, t1]; group)
    (fun h1 => nst (cinj (eσ.trans h1.symm)))
    (by rw [← eσ, show h⁻¹ * σ * h * (h⁻¹ * τ * h) = h⁻¹ * (σ * τ) * h by group, hc]; group)
  obtain ⟨s, rfl⟩ := hs q
  have hs0 : s ≠ 0 := fun e => hq (by rw [e]; ring)
  have hd : s * 1 - 0 * 0 ≠ 0 := by simpa using hs0
  let m := mo s 0 0 1 hd
  have em1 : m * ng K = ng K * m := by
    rw [ng, mo_mul, mo_mul]
    exact mo_eq 1 one_ne_zero (by ring) (by ring) (by ring) (by ring)
  have em2 : m * jj K = h⁻¹ * τ * h * m := by
    rw [eτ, jj, mo_mul, mo_mul]
    exact mo_eq s⁻¹ (inv_ne_zero hs0) (by ring) (by field_simp; ring) (by field_simp; ring)
      (by ring)
  have f1 : h * m * ng K * (h * m)⁻¹ = σ := by
    rw [mul_assoc h, em1, ← eσ]
    group
  have f2 : h * m * jj K * (h * m)⁻¹ = τ := by
    rw [mul_assoc h, em2]
    group
  have f3 : h * m * (ng K * jj K) * (h * m)⁻¹ = σ * τ := by
    rw [show h * m * (ng K * jj K) * (h * m)⁻¹ =
      h * m * ng K * (h * m)⁻¹ * (h * m * jj K * (h * m)⁻¹) by group, f1, f2]
  refine ⟨h * m, mul_mem hh (mo_mem _), ?_⟩
  ext x
  rw [mem_kl, mem_cj]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, one_mem _, by group⟩
    · exact ⟨ng K, Or.inr (Or.inl rfl), f1⟩
    · exact ⟨jj K, Or.inr (Or.inr (Or.inl rfl)), f2⟩
    · exact ⟨ng K * jj K, Or.inr (Or.inr (Or.inr rfl)), f3⟩
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (by group)
    · exact Or.inr (Or.inl f1)
    · exact Or.inr (Or.inr (Or.inl f2))
    · exact Or.inr (Or.inr (Or.inr f3))

/-! ## The group is determined by its ramification points when `5 ≠ 0` -/

/-- An involution that preserves `{0, ∞, ±1, ±i}` and has its fixed points in it is `−z`, `1/z` or
`−1/z`, if `5 ≠ 0`. -/
theorem mem_V0 (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hs : ∀ x : K, IsSquare x)
    {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K) (h1 : σ ≠ 1) (h3 : σ * σ = 1)
    (hS : ∀ x ∈ octa K, σ x ∈ octa K) (hF : ∀ x, σ x = x → x ∈ octa K) : σ ∈ V0 K := by
  obtain ⟨i, hi⟩ := hs (-1)
  have hi : i ^ 2 = -1 := by rw [hi, sq]
  have i4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have i0 : i ≠ 0 := fun e => by rw [e] at hi; norm_num at hi
  have i1 : i ≠ 1 := fun e => h2 (by rw [e] at hi; linear_combination hi)
  obtain ⟨a, b, c, hd, rfl⟩ := exists_mo_inv hσ h1 h3
  by_cases hc : c = 0
  · -- `σ z = −z + e`
    subst hc
    have ha : a ≠ 0 := fun e => hd (by rw [e]; ring)
    have val (x : K) : mo a b 0 (-a) hd (x : OnePoint K) = ((-x - b / a : K) : OnePoint K) := by
      rw [mo_coe, ite_eq_right (by simpa using ha), OnePoint.coe_eq_coe, zero_mul, zero_add]
      field_simp
      ring
    by_cases hb : b = 0
    · subst hb
      exact Or.inr (Or.inl (mo_eq (-a) (neg_ne_zero.2 ha) (by ring) (by ring) (by ring)
        (by ring)))
    exfalso
    have he : b / a ≠ 0 := div_ne_zero hb ha
    set e := b / a
    have g0 := hS _ (coe_mem.2 (Or.inl rfl))
    rw [val, coe_mem] at g0
    have g0 : e ^ 4 = 1 := by
      rcases g0 with g | g
      · exact (he (by linear_combination -g)).elim
      · linear_combination g
    have g1 := hS _ (coe_mem.2 (Or.inr (by linear_combination i ^ 4 * g0 + i4 :
      (i * e) ^ 4 = 1)))
    rw [val, coe_mem] at g1
    rcases g1 with g | g
    · have : e * (i + 1) = 0 := by linear_combination -g
      have h4 := (mul_eq_zero.1 this).resolve_left he
      exact h2 (by linear_combination hi - (i - 1) * h4)
    · refine h5 ?_
      have h4 : (i + 1) ^ 4 = -4 := by linear_combination (i ^ 2 + 4 * i + 5) * hi
      have h6 : (i + 1) ^ 4 * e ^ 4 = 1 := by linear_combination g
      rw [h4, g0] at h6
      linear_combination -h6
  · -- `σ z = (pz + q)/(z − p)`
    have hp : ∃ p q, ∃ h : p * -p - q * 1 ≠ 0, mo a b c (-a) hd = mo p q 1 (-p) h := by
      refine ⟨a / c, b / c, fun h => hd ?_, mo_eq c hc (by field_simp) (by field_simp) (by ring)
        (by field_simp)⟩
      have e : a * -a - b * c = c ^ 2 * (a / c * -(a / c) - b / c * 1) := by
        field_simp
      rw [e, h, mul_zero]
    obtain ⟨p, q, hd', e⟩ := hp
    rw [e] at hS hF ⊢
    have val (x : K) (hx : x ≠ p) : mo p q 1 (-p) hd' (x : OnePoint K) =
        (((p * x + q) / (x - p) : K) : OnePoint K) := by
      rw [mo_coe, ite_eq_right (by rw [one_mul, ← sub_eq_add_neg]; exact sub_ne_zero.2 hx),
        one_mul, ← sub_eq_add_neg]
    have g0 := hS _ inf_mem
    rw [mo_infty, ite_eq_right one_ne_zero, div_one, coe_mem] at g0
    rcases g0 with rfl | hp4
    · -- `σ z = q/z`
      obtain ⟨s, rfl⟩ := hs q
      have s0 : s ≠ 0 := fun e => hd' (by rw [e]; ring)
      have hf := hF (s : OnePoint K) (by
        rw [val s s0, OnePoint.coe_eq_coe]
        field_simp
        ring)
      have s4 := (coe_mem.1 hf).resolve_left s0
      have : (s * s - 1) * (s * s + 1) = 0 := by linear_combination s4
      rcases mul_eq_zero.1 this with g | g
      · exact Or.inr (Or.inr (Or.inl (mo_eq 1 one_ne_zero (by ring) (by linear_combination g)
          (by ring) (by ring))))
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [ng_jj_eq]
        exact mo_eq 1 one_ne_zero (by ring) (by linear_combination g) (by ring) (by ring)
    · exfalso
      have p0 : p ≠ 0 := fun e => by rw [e] at hp4; norm_num at hp4
      -- put `z = pw`
      obtain ⟨v, rfl⟩ : ∃ v, q = -(p ^ 2 * v) := ⟨-q / p ^ 2, by field_simp⟩
      have v1 : v ≠ 1 := fun e => hd' (by rw [e]; ring)
      have img (w : K) (hw : w ≠ 1) (h4 : w = 0 ∨ w ^ 4 = 1) :
          (w - v) / (w - 1) = 0 ∨ ((w - v) / (w - 1)) ^ 4 = 1 := by
        have w1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
        have g := hS ((p * w : K) : OnePoint K) (coe_mem.2 (h4.imp (fun e => by rw [e, mul_zero])
          fun e => by rw [mul_pow, hp4, e, one_mul]))
        rw [val (p * w) (fun e => hw (mul_left_cancel₀ p0 (e.trans (mul_one p).symm))),
          coe_mem] at g
        have e : (p * (p * w) + -(p ^ 2 * v)) / (p * w - p) = p * ((w - v) / (w - 1)) := by
          rw [show p * w - p = p * (w - 1) by ring]
          field_simp
          ring
        rw [e, mul_pow, hp4, one_mul] at g
        exact g.imp_left fun g => (mul_eq_zero.1 g).resolve_left p0
      have fix (w : K) (hw : w ≠ 1) (h4 : w ^ 2 - 2 * w + v = 0) : w = 0 ∨ w ^ 4 = 1 := by
        have w1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
        have g := hF ((p * w : K) : OnePoint K) (by
          rw [val (p * w) (fun e => hw (mul_left_cancel₀ p0 (e.trans (mul_one p).symm))),
            OnePoint.coe_eq_coe, show p * w - p = p * (w - 1) by ring]
          field_simp
          linear_combination -h4)
        exact (coe_mem.1 g).imp (fun g => (mul_eq_zero.1 g).resolve_left p0)
          fun g => by rwa [mul_pow, hp4, one_mul] at g
      have n1 : (-1 : K) ≠ 1 := fun e => h2 (by linear_combination -e)
      have im4 : (i - 1) ^ 4 = -4 := by linear_combination (i ^ 2 - 4 * i + 5) * hi
      have ip4 : (i + 1) ^ 4 = -4 := by linear_combination (i ^ 2 + 4 * i + 5) * hi
      have im : i - 1 ≠ 0 := sub_ne_zero.2 i1
      have ip : i + 1 ≠ 0 := fun e => h2 (by linear_combination hi - (i - 1) * e)
      have hv : v = 0 ∨ v ^ 4 = 1 := by
        have g := img 0 zero_ne_one (Or.inl rfl)
        rwa [show (0 - v) / (0 - 1) = v by ring] at g
      rw [pow_four hi] at hv
      rcases hv with rfl | rfl | rfl | hv | hv
      · have g := img i i1 (Or.inr i4)
        rw [sub_zero, div_pow, i4, im4] at g
        rcases g with g | g
        · exact (div_ne_zero i0 im) g
        · rw [div_eq_iff (by rw [← im4]; exact pow_ne_zero 4 im)] at g
          exact h5 (by linear_combination g)
      · exact v1 rfl
      · obtain ⟨r, hr⟩ := hs 2
        have r0 : r ≠ 0 := fun e => h2 (by rw [hr, e, mul_zero])
        have g := fix (1 + r) (fun e => r0 (by linear_combination e)) (by linear_combination -hr)
        have g' := fix (1 - r) (fun e => r0 (by linear_combination -e)) (by linear_combination -hr)
        rw [pow_four hi] at g g'
        have k : (1 + r) ^ 2 - 2 * (1 + r) + -1 = 0 := by linear_combination -hr
        rcases g with g | g | g | g | g
        · rw [g] at k; norm_num at k
        · exact r0 (by linear_combination g)
        · rw [g] at k
          exact h2 (by linear_combination k)
        · rw [g] at k
          have : (2 : K) * (i + 1) = 0 := by linear_combination hi - k
          exact ip ((mul_eq_zero.1 this).resolve_left h2)
        · rw [g] at k
          have : (2 : K) * (i - 1) = 0 := by linear_combination k - hi
          exact im ((mul_eq_zero.1 this).resolve_left h2)
      · have g := img (-1) n1 (Or.inr (by norm_num))
        rw [hv, show (-1 - i) / (-1 - 1) = (i + 1) / 2 by
          rw [show (-1 - 1 : K) = -2 by ring, show (-1 - i) = -(i + 1) by ring, neg_div_neg_eq],
          div_pow, ip4] at g
        rcases g with g | g
        · exact (div_ne_zero ip h2) g
        · rw [div_eq_iff (pow_ne_zero 4 h2)] at g
          have : (2 : K) * (2 * 5) = 0 := by linear_combination -g
          exact mul_ne_zero h2 (mul_ne_zero h2 h5) this
      · have g := img (-1) n1 (Or.inr (by norm_num))
        rw [hv, show (-1 - -i) / (-1 - 1) = -((i - 1) / 2) by
          rw [show (-1 - 1 : K) = -2 by ring, show (-1 - -i) = i - 1 by ring, div_neg],
          neg_pow, div_pow, im4] at g
        rcases g with g | g
        · exact (div_ne_zero im h2) (neg_eq_zero.1 g)
        · have g : (-4 : K) / 2 ^ 4 = 1 := by linear_combination g
          rw [div_eq_iff (pow_ne_zero 4 h2)] at g
          have : (2 : K) * (2 * 5) = 0 := by linear_combination -g
          exact mul_ne_zero h2 (mul_ne_zero h2 h5) this

/-- A Klein group with the ramification points `0, ∞, ±1, ±i` is `{z, −z, 1/z, −1/z}`. -/
theorem eq_V0 (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hs : ∀ x : K, IsSquare x)
    {V : Subgroup (Equiv.Perm (OnePoint K))} (hV : V ≤ PG K) [IsKleinFour V]
    (hr : ram V = octa K) : V = V0 K := by
  have hle : V ≤ V0 K := by
    intro σ hσ
    by_cases h1 : σ = 1
    · exact h1 ▸ one_mem _
    have sq (x) (hx : x ∈ V) : x * x = 1 := by
      have h := Monoid.pow_exponent_eq_one (⟨x, hx⟩ : V)
      rw [IsKleinFour.exponent_two, sq] at h
      exact congrArg Subtype.val h
    refine mem_V0 h2 h5 hs (hV hσ) h1 (sq σ hσ) (fun x hx => ?_) fun x hx =>
      hr ▸ ⟨σ, hσ, h1, hx⟩
    rw [← hr] at hx ⊢
    obtain ⟨τ, hτ, t1, tx⟩ := hx
    have hc : τ * σ = σ * τ := by
      have e := sq _ (mul_mem hτ hσ)
      have e1 := inv_eq_of_mul_eq_one_left e
      rw [← e1, mul_inv_rev, inv_eq_of_mul_eq_one_left (sq σ hσ),
        inv_eq_of_mul_eq_one_left (sq τ hτ)]
    refine ⟨τ, hτ, t1, ?_⟩
    rw [← Equiv.Perm.mul_apply, hc, Equiv.Perm.mul_apply, tx]
  have c4 : Nat.card (V0 K) = 4 := card_kl _ _ _ (ng_ne_one h2) jj_ne_one ng_ne_jj
  have : Finite (V0 K) := Nat.finite_of_card_ne_zero (by rw [c4]; norm_num)
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [c4, IsKleinFour.card_four])

/-! ## The correspondence -/

variable (K) in
/-- a) The subgroups `V` of `G` isomorphic to `D₂`. -/
abbrev Kleins : Type _ :=
  {V : Subgroup (Equiv.Perm (OnePoint K)) // V ≤ PG K ∧ IsKleinFour V}

variable (K) in
/-- c) The octahedral subsets of `X(k)`. -/
abbrev Octas : Type _ := {S : Set (OnePoint K) // ∃ h ∈ PG K, S = h '' octa K}

theorem ram_octa (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) (V : Kleins K) :
    ∃ h ∈ PG K, ram V.val = h '' octa K := by
  have := V.property.2
  obtain ⟨h, hh, e⟩ := exists_cj h2 hs V.property.1
  exact ⟨h, hh, by rw [e, ram_cj, ram_V0 h2 hs]⟩

/-- The map `V ↦ S` of page 85. -/
def ramMap (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) (V : Kleins K) : Octas K :=
  ⟨ram V.val, ram_octa h2 hs V⟩

theorem V0_le : V0 K ≤ PG K := by
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [one_mem _, mo_mem _, mo_mem _, mul_mem (mo_mem _) (mo_mem _)]

theorem klein_V0 (h2 : (2 : K) ≠ 0) : IsKleinFour (V0 K) where
  card_four := card_kl _ _ _ (ng_ne_one h2) jj_ne_one ng_ne_jj
  exponent_two := by
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_) ?_
    · refine Subtype.ext ?_
      change x.val ^ 2 = 1
      have e5 : ng K * jj K * (ng K * jj K) = 1 := by
        nth_rw 2 [ng_jj]
        rw [mul_assoc, ← mul_assoc (jj K), jj_jj, one_mul, ng_ng]
      rcases mem_kl.1 x.property with h | h | h | h <;> rw [h, sq]
      exacts [one_mul _, ng_ng, jj_jj, e5]
    · have h := Monoid.order_dvd_exponent (⟨ng K, Or.inr (Or.inl rfl)⟩ : V0 K)
      rwa [orderOf_eq_prime (p := 2) (Subtype.ext (by change ng K ^ 2 = 1; rw [sq, ng_ng]))
        fun h => ng_ne_one h2 (congrArg Subtype.val h)] at h

theorem cj_mem (h2 : (2 : K) ≠ 0) {h : Equiv.Perm (OnePoint K)} (hh : h ∈ PG K) :
    cj h (V0 K) ≤ PG K ∧ IsKleinFour (cj h (V0 K)) := by
  constructor
  · rintro _ ⟨τ, hτ, rfl⟩
    exact mul_mem (mul_mem hh (V0_le hτ)) (inv_mem hh)
  · have := klein_V0 h2
    let e : V0 K ≃* cj h (V0 K) :=
      (V0 K).equivMapOfInjective _ (MulAut.conj h).injective
    exact ⟨by rw [← Nat.card_congr e.toEquiv, IsKleinFour.card_four],
      by rw [← Monoid.exponent_eq_of_mulEquiv e, IsKleinFour.exponent_two]⟩

omit [Field K] [DecidableEq K] in
theorem cj_inv_cj (h : Equiv.Perm (OnePoint K)) (V : Subgroup (Equiv.Perm (OnePoint K))) :
    cj h (cj h⁻¹ V) = V := by
  ext x
  rw [mem_cj]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change h * (h⁻¹ * y * h⁻¹⁻¹) * h⁻¹ ∈ V
    rwa [show h * (h⁻¹ * y * h⁻¹⁻¹) * h⁻¹ = y by group]
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, by
      change h * (h⁻¹ * x * h⁻¹⁻¹) * h⁻¹ = x
      group⟩

/-- In characteristic `5`, `{0, ∞, ±1, ±i}` is stable under `z ↦ z + 1`. -/
theorem image_shift (h5 : (5 : K) = 0) :
    (mo (1 : K) 1 0 1 (by norm_num)) '' octa K = octa K := by
  have val (x : K) : mo (1 : K) 1 0 1 (by norm_num) (x : OnePoint K) =
      ((x + 1 : K) : OnePoint K) := by
    rw [mo_coe, ite_eq_right (by norm_num)]
    norm_num
  have key (x : K) : (x = 0 ∨ x ^ 4 = 1) ↔ x ^ 5 - x = 0 := by
    rw [show x ^ 5 - x = x * (x ^ 4 - 1) by ring, mul_eq_zero, sub_eq_zero]
  have key2 (x : K) : (x + 1) ^ 5 - (x + 1) = x ^ 5 - x := by
    linear_combination (x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x) * h5
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    cases y with
    | infty =>
      rw [mo_infty, ite_eq_left rfl]
      exact inf_mem
    | coe y => rwa [val, coe_mem, key, key2, ← key, ← coe_mem]
  · intro hx
    cases x with
    | infty => exact ⟨∞, inf_mem, by rw [mo_infty, ite_eq_left rfl]⟩
    | coe x =>
      refine ⟨((x - 1 : K) : OnePoint K), ?_, by rw [val, sub_add_cancel]⟩
      rw [coe_mem, key, ← key2, sub_add_cancel, ← key, ← coe_mem]
      exact hx

/-- **Page 85**, the correspondence between a) and c), in every characteristic `≠ 2`: the map
`V ↦ S` is surjective from the subgroups of `G` isomorphic to `D₂` to the octahedral subsets, and it
is injective if and only if `5 ≠ 0` in `k`. -/
theorem page85_ac (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) :
    Function.Surjective (ramMap h2 hs) ∧
      (Function.Injective (ramMap h2 hs) ↔ (5 : K) ≠ 0) := by
  refine ⟨?_, fun hi h5 => ?_, fun h5 => ?_⟩
  · rintro ⟨S, h, hh, rfl⟩
    exact ⟨⟨_, cj_mem h2 hh⟩, Subtype.ext (by
      change ram (cj h (V0 K)) = _
      rw [ram_cj, ram_V0 h2 hs])⟩
  · have hm : mo (1 : K) 1 0 1 (by norm_num) ∈ PG K := mo_mem _
    have e := hi (a₁ := ⟨_, cj_mem h2 hm⟩) (a₂ := ⟨_, V0_le, klein_V0 h2⟩) (Subtype.ext (by
      change ram (cj _ (V0 K)) = ram (V0 K)
      rw [ram_cj, ram_V0 h2 hs, image_shift h5]))
    have e : cj (mo (1 : K) 1 0 1 (by norm_num)) (V0 K) = V0 K := congrArg Subtype.val e
    -- the conjugate of `z ↦ −z` sends `0` to `2`
    have h3 : mo (-1 : K) 2 0 1 (by norm_num) ∈ V0 K := by
      rw [← e, mem_cj]
      refine ⟨ng K, Or.inr (Or.inl rfl), mul_inv_eq_of_eq_mul ?_⟩
      rw [ng, mo_mul, mo_mul]
      exact mo_eq 1 one_ne_zero (by ring) (by ring) (by ring) (by ring)
    have h4 : mo (-1 : K) 2 0 1 (by norm_num) ((0 : K) : OnePoint K) = ((2 : K) : OnePoint K) := by
      rw [mo_coe, ite_eq_right (by norm_num)]
      norm_num
    have j0 : jj K ((0 : K) : OnePoint K) = ∞ := by
      rw [jj, mo_coe, ite_eq_left (by norm_num)]
    rcases mem_kl.1 h3 with h | h | h | h <;> rw [h] at h4
    · exact h2 (OnePoint.coe_eq_coe.1 h4).symm
    · rw [ng_coe, neg_zero] at h4
      exact h2 (OnePoint.coe_eq_coe.1 h4).symm
    · rw [j0] at h4
      exact infty_ne_coe _ h4
    · rw [Equiv.Perm.mul_apply, j0, ng_inf] at h4
      exact infty_ne_coe _ h4
  · rintro ⟨V, hV, kV⟩ ⟨V', hV', kV'⟩ e
    have e : ram V = ram V' := congrArg Subtype.val e
    obtain ⟨h, hh, rfl⟩ := exists_cj h2 hs hV
    refine Subtype.ext ?_
    have hh' : h⁻¹ ∈ PG K := inv_mem hh
    have k : cj h⁻¹ V' ≤ PG K ∧ IsKleinFour (cj h⁻¹ V') := by
      constructor
      · rintro _ ⟨τ, hτ, rfl⟩
        exact mul_mem (mul_mem hh' (hV' hτ)) (inv_mem hh')
      · let f : V' ≃* cj h⁻¹ V' := V'.equivMapOfInjective _ (MulAut.conj h⁻¹).injective
        exact ⟨by rw [← Nat.card_congr f.toEquiv, IsKleinFour.card_four],
          by rw [← Monoid.exponent_eq_of_mulEquiv f, IsKleinFour.exponent_two]⟩
    have := k.2
    have h6 : cj h⁻¹ V' = V0 K := by
      refine eq_V0 h2 h5 hs k.1 ?_
      rw [ram_cj, ← e, ram_cj, ram_V0 h2 hs, Set.image_image]
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, Set.image_id']
    change cj h (V0 K) = V'
    rw [← h6, cj_inv_cj]

/-- **Page 85**, in characteristic `5`. The page states the correspondence between the subgroups
`V` isomorphic to `D₂` and the octahedral subsets `S` for every algebraically closed field of
characteristic `≠ 2`: in characteristic `5` two different `V` have the same `S`. -/
@[montpellier "67, 85"]
theorem page85_fails (h5 : (5 : K) = 0) (hs : ∀ x : K, IsSquare x) :
    ∃ V V' : Subgroup (Equiv.Perm (OnePoint K)), (V ≤ PG K ∧ IsKleinFour V) ∧
      (V' ≤ PG K ∧ IsKleinFour V') ∧ V ≠ V' ∧ ram V = ram V' ∧
        ∃ h ∈ PG K, ram V = h '' octa K := by
  have h2 : (2 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h5 - 2 * h)
  have h := (page85_ac h2 hs).2.not.2 (not_not.2 h5)
  simp only [Function.Injective, not_forall] at h
  obtain ⟨V, V', e, hne⟩ := h
  exact ⟨V.val, V'.val, V.property, V'.property, fun h => hne (Subtype.ext h),
    congrArg Subtype.val e, ram_octa h2 hs V⟩

/-- **Page 85**, the correspondence between a) and c), with the additional hypothesis that the
characteristic is not `5`: `V ↦ S` is one to one from the subgroups of `G` isomorphic to `D₂` to
the octahedral subsets. -/
@[montpellier "67, 85"]
theorem page85_ac_bijective (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) :
    Function.Bijective (ramMap h2 hs) :=
  ⟨(page85_ac h2 hs).2.2 h5, (page85_ac h2 hs).1⟩

/-! ## The normalisers -/

/-- The label of the pair `{x, y}` of elements of `{0, 1, 2, 3}`. -/
def lab : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 2, 4], ![0, 0, 5, 3], ![2, 5, 0, 1], ![4, 3, 1, 0]]

/-- The antipodism of the octahedron `∞, 0, 1, −1, i, −i`. -/
def ap : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

/-- The action of `𝔖₄` on the vertices of the octahedron: the action on the six pairs, followed by
the antipodism for the odd permutations. -/
def rh (s : Equiv.Perm (Fin 4)) (k : Fin 6) : Fin 6 :=
  let m := lab (s ((![0, 2, 0, 1, 0, 1] : Fin 6 → Fin 4) k))
    (s ((![1, 3, 2, 3, 3, 2] : Fin 6 → Fin 4) k))
  if Equiv.Perm.sign s = 1 then m else ap m

theorem rh_mul : ∀ s t k, rh (s * t) k = rh s (rh t k) := by decide +kernel

theorem rh_inj : ∀ s, (∀ k, rh s k = k) → s = 1 := by decide +kernel

theorem rh_one : ∀ k, rh 1 k = k := by decide +kernel

/-- The permutation `(01)(23)`, which corresponds to `z ↦ −z`. -/
def a4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The permutation `(02)(13)`, which corresponds to `z ↦ 1/z`. -/
def b4 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

theorem a4_mul : a4 * a4 = 1 := by decide +kernel

theorem b4_mul : b4 * b4 = 1 := by decide +kernel

theorem a4_b4 : a4 * b4 = b4 * a4 := by decide +kernel

/-- The normal Klein subgroup of `𝔖₄`. -/
def V4 : Subgroup (Equiv.Perm (Fin 4)) := kl a4 b4 a4_mul b4_mul a4_b4

theorem V4_conj : ∀ s x : Equiv.Perm (Fin 4), (x = 1 ∨ x = a4 ∨ x = b4 ∨ x = a4 * b4) →
    (s * x * s⁻¹ = 1 ∨ s * x * s⁻¹ = a4 ∨ s * x * s⁻¹ = b4 ∨ s * x * s⁻¹ = a4 * b4) := by
  decide +kernel

theorem V4_aut' : ∀ x ∈ ({a4, b4, a4 * b4} : Finset (Equiv.Perm (Fin 4))),
    ∀ y ∈ ({a4, b4, a4 * b4} : Finset (Equiv.Perm (Fin 4))), x = y ∨
      ∃ s : Equiv.Perm (Fin 4), s * a4 * s⁻¹ = x ∧ s * b4 * s⁻¹ = y := by decide +kernel

theorem V4_aut (x y : Equiv.Perm (Fin 4)) (hx : x = a4 ∨ x = b4 ∨ x = a4 * b4)
    (hy : y = a4 ∨ y = b4 ∨ y = a4 * b4) (h : x ≠ y) :
    ∃ s : Equiv.Perm (Fin 4), s * a4 * s⁻¹ = x ∧ s * b4 * s⁻¹ = y :=
  (V4_aut' x (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx) y
    (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hy)).resolve_left h

theorem S4_inv : ∀ s : Equiv.Perm (Fin 4), s * s = 1 →
    (∀ c, s * (c * s * c⁻¹) * (s * (c * s * c⁻¹)) = 1) →
    (s = 1 ∨ s = a4 ∨ s = b4 ∨ s = a4 * b4) := by decide +kernel

theorem klein_mul {G : Type*} [Group G] {V : Subgroup G} [IsKleinFour V] {x : G} (hx : x ∈ V) :
    x * x = 1 := by
  have h := Monoid.pow_exponent_eq_one (⟨x, hx⟩ : V)
  rw [IsKleinFour.exponent_two, sq] at h
  exact congrArg Subtype.val h

theorem klein_equiv {G H : Type*} [Group G] [Group H] [IsKleinFour G] (e : G ≃* H) :
    IsKleinFour H :=
  ⟨by rw [← Nat.card_congr e.toEquiv, IsKleinFour.card_four],
    by rw [← Monoid.exponent_eq_of_mulEquiv e, IsKleinFour.exponent_two]⟩

theorem card_V4 : Nat.card V4 = 4 :=
  card_kl _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `V4` is the only normal Klein subgroup of `𝔖₄`. -/
theorem V4_unique (W : Subgroup (Equiv.Perm (Fin 4))) [IsKleinFour W]
    (hW : ∀ c, ∀ x ∈ W, c * x * c⁻¹ ∈ W) : W = V4 :=
  Subgroup.eq_of_le_of_card_ge
    (fun s hs => S4_inv s (klein_mul hs) fun c => klein_mul (mul_mem hs (hW c s hs)))
    (by rw [card_V4, IsKleinFour.card_four])

theorem klein_V4 : IsKleinFour V4 where
  card_four := card_V4
  exponent_two := by
    refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_) ?_
    · refine Subtype.ext ?_
      change x.val ^ 2 = 1
      rw [sq]
      rcases mem_kl.1 x.property with h | h | h | h <;> rw [h] <;> decide +kernel
    · have h := Monoid.order_dvd_exponent (⟨a4, Or.inr (Or.inl rfl)⟩ : V4)
      rwa [orderOf_eq_prime (p := 2) (Subtype.ext (by change a4 ^ 2 = 1; rw [sq, a4_mul]))
        fun h => absurd (congrArg Subtype.val h) (by decide +kernel)] at h

/-- The vertices `∞, 0, 1, −1, i, −i`. -/
def ver (i : K) : Fin 6 → OnePoint K :=
  ![∞, ((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ((-1 : K) : OnePoint K), (i : OnePoint K),
    ((-i : K) : OnePoint K)]

omit [DecidableEq K] in
theorem ver_inj (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) : Function.Injective (ver i) := by
  have i0 : i ≠ 0 := fun e => by rw [e] at hi; norm_num at hi
  have i1 : i ≠ 1 := fun e => h2 (by rw [e] at hi; linear_combination hi)
  have i2 : i ≠ -1 := fun e => h2 (by rw [e] at hi; linear_combination hi)
  have n1 : (1 : K) ≠ -1 := fun e => h2 (by linear_combination e)
  have ii : i ≠ -i := fun e => mul_ne_zero h2 i0 (by linear_combination e)
  have i3 : -i ≠ 1 := fun e => i2 (by linear_combination -e)
  have i4 : -i ≠ -1 := fun e => i1 (by linear_combination -e)
  intro x y h
  fin_cases x <;> fin_cases y <;>
    first
    | rfl
    | (exfalso
       simp [ver, i0, i1, i2, n1, ii, i3, i4, i0.symm, i1.symm, i2.symm, n1.symm, ii.symm,
         i3.symm, i4.symm] at h)

/-- A homography that fixes `∞`, `0`, `1` is the identity. -/
theorem eq_one {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K) (h1 : σ ∞ = ∞)
    (h2 : σ ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (h3 : σ ((1 : K) : OnePoint K) = ((1 : K) : OnePoint K)) : σ = 1 := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mo hσ
  have hc : c = 0 := by
    by_contra hc
    rw [mo_infty, ite_eq_right hc] at h1
    exact coe_ne_infty _ h1
  subst hc
  have hd : d ≠ 0 := fun e => h (by rw [e]; ring)
  rw [mo_coe, ite_eq_right (by simpa using hd), OnePoint.coe_eq_coe,
    div_eq_iff (by simpa using hd)] at h2 h3
  have hb : b = 0 := by linear_combination h2
  have ha : a = d := by linear_combination h3 - hb
  subst hb ha
  rw [← mo_one]
  exact mo_eq a hd (by ring) (by ring) (by ring) (by ring)

/-- The homography `z ↦ (az + b)/(cz + d)` at a point that it sends to `y`. -/
theorem mo_val {a b c d : K} (h : a * d - b * c ≠ 0) {x y : K} (h1 : c * x + d ≠ 0)
    (h2 : a * x + b = y * (c * x + d)) : mo a b c d h (x : OnePoint K) = (y : OnePoint K) := by
  rw [mo_coe, ite_eq_right h1, OnePoint.coe_eq_coe, div_eq_iff h1, h2]

/-- Every element of `𝔖₄` comes from a homography. -/
theorem exists_real (h2 : (2 : K) ≠ 0) {i : K} (hi : i ^ 2 = -1) (s : Equiv.Perm (Fin 4)) :
    ∃ g ∈ PG K, ∀ k, g (ver i k) = ver i (rh s k) := by
  have i0 : i ≠ 0 := fun e => by rw [e] at hi; norm_num at hi
  have i1 : i + 1 ≠ 0 := fun e => h2 (by linear_combination hi - (i - 1) * e)
  have i2 : -i + 1 ≠ 0 := fun e => h2 (by linear_combination hi + (i + 1) * e)
  let S : Submonoid (Equiv.Perm (Fin 4)) :=
    { carrier := {s | ∃ g ∈ PG K, ∀ k, g (ver i k) = ver i (rh s k)}
      one_mem' := ⟨1, one_mem _, fun k => by rw [rh_one]; rfl⟩
      mul_mem' := by
        rintro s t ⟨g, hg, h⟩ ⟨g', hg', h'⟩
        exact ⟨g * g', mul_mem hg hg', fun k => by
          rw [Equiv.Perm.mul_apply, h', h, rh_mul]⟩ }
  have hS : S = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ 3, Submonoid.closure_le]
    rintro _ ⟨m, rfl⟩
    -- `z ↦ q/z`
    have inv (q : K) (hq : (0 : K) * 0 - q * 1 ≠ 0) :
        mo 0 q 1 0 hq ∞ = ((0 : K) : OnePoint K) ∧ mo 0 q 1 0 hq ((0 : K) : OnePoint K) = ∞ := by
      rw [mo_infty, mo_coe, ite_eq_right one_ne_zero, zero_div, ite_eq_left (by ring)]
      exact ⟨rfl, rfl⟩
    fin_cases m
    · have hq : (0 : K) * 0 - i * 1 ≠ 0 := fun e => i0 (by linear_combination -e)
      refine ⟨mo 0 i 1 0 hq, mo_mem _, fun k => ?_⟩
      have e : ∀ k, rh (Equiv.swap 0 1) k = (![1, 0, 4, 5, 2, 3] : Fin 6 → Fin 6) k := by
        decide +kernel
      refine Eq.trans ?_ (congrArg (ver i) (e k).symm)
      fin_cases k
      · exact (inv i hq).1
      · exact (inv i hq).2
      · exact mo_val hq (by norm_num) (by ring)
      · exact mo_val hq (by norm_num) (by ring)
      · exact mo_val hq (by simpa using i0) (by ring)
      · exact mo_val hq (by simpa using i0) (by ring)
    · have hq : (-1 : K) * 1 - 1 * 1 ≠ 0 := fun e => h2 (by linear_combination -e)
      refine ⟨mo (-1) 1 1 1 hq, mo_mem _, fun k => ?_⟩
      have e : ∀ k, rh (Equiv.swap 1 2) k = (![3, 2, 1, 0, 5, 4] : Fin 6 → Fin 6) k := by
        decide +kernel
      refine Eq.trans ?_ (congrArg (ver i) (e k).symm)
      fin_cases k
      · change mo (-1) 1 1 1 hq ∞ = ((-1 : K) : OnePoint K)
        rw [mo_infty, ite_eq_right one_ne_zero, div_one]
      · exact mo_val hq (by norm_num) (by ring)
      · exact mo_val hq (fun e => h2 (by linear_combination e)) (by ring)
      · change mo (-1) 1 1 1 hq ((-1 : K) : OnePoint K) = ∞
        rw [mo_coe, ite_eq_left (by ring)]
      · exact mo_val hq (by simpa using i1) (by linear_combination hi)
      · exact mo_val hq (by simpa using i2) (by linear_combination hi)
    · have hq : (0 : K) * 0 - -i * 1 ≠ 0 := fun e => i0 (by linear_combination e)
      refine ⟨mo 0 (-i) 1 0 hq, mo_mem _, fun k => ?_⟩
      have e : ∀ k, rh (Equiv.swap 2 3) k = (![1, 0, 5, 4, 3, 2] : Fin 6 → Fin 6) k := by
        decide +kernel
      refine Eq.trans ?_ (congrArg (ver i) (e k).symm)
      fin_cases k
      · exact (inv (-i) hq).1
      · exact (inv (-i) hq).2
      · exact mo_val hq (by norm_num) (by ring)
      · exact mo_val hq (by norm_num) (by ring)
      · exact mo_val hq (by simpa using i0) (by ring)
      · exact mo_val hq (by simpa using i0) (by ring)
  exact (hS ▸ Submonoid.mem_top s : s ∈ S)

/-- The group of the octahedron: an embedding of `𝔖₄` in the group of the homographies. -/
theorem exists_theta (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) :
    ∃ θ : Equiv.Perm (Fin 4) →* Equiv.Perm (OnePoint K), Function.Injective θ ∧
      (∀ s, θ s ∈ PG K) ∧ θ a4 = ng K ∧ θ b4 = jj K := by
  obtain ⟨i, hi⟩ := hs (-1)
  have hi : i ^ 2 = -1 := by rw [hi, sq]
  have i0 : i ≠ 0 := fun e => by rw [e] at hi; norm_num at hi
  have uniq {g g' : Equiv.Perm (OnePoint K)} (hg : g ∈ PG K) (hg' : g' ∈ PG K)
      (h : ∀ k, g (ver i k) = g' (ver i k)) : g = g' := by
    have k (m : Fin 6) : (g'⁻¹ * g) (ver i m) = ver i m := by
      change g'.symm (g (ver i m)) = ver i m
      rw [h, g'.symm_apply_apply]
    exact (inv_mul_eq_one.1 (eq_one (mul_mem (inv_mem hg') hg) (k 0) (k 1) (k 2))).symm
  choose θ hθ1 hθ2 using exists_real h2 hi
  let Θ : Equiv.Perm (Fin 4) →* Equiv.Perm (OnePoint K) := MonoidHom.mk' θ fun s t =>
    uniq (hθ1 _) (mul_mem (hθ1 _) (hθ1 _)) fun k => by
      rw [Equiv.Perm.mul_apply, hθ2, hθ2, hθ2, rh_mul]
  refine ⟨Θ, ?_, hθ1, uniq (hθ1 _) (mo_mem _) fun k => ?_, uniq (hθ1 _) (mo_mem _) fun k => ?_⟩
  · refine (injective_iff_map_eq_one Θ).2 fun s h => rh_inj s fun k => ver_inj h2 hi ?_
    rw [← hθ2, show θ s = 1 from h, Equiv.Perm.one_apply]
  · have e : ∀ k, rh a4 k = (![0, 1, 3, 2, 5, 4] : Fin 6 → Fin 6) k := by decide +kernel
    change θ a4 _ = ng K _
    rw [hθ2, e]
    fin_cases k
    · exact ng_inf.symm
    all_goals refine ((ng_coe _).trans (congrArg _ ?_)).symm
    exacts [neg_zero, rfl, neg_neg _, rfl, neg_neg _]
  · have e : ∀ k, rh b4 k = (![1, 0, 2, 3, 5, 4] : Fin 6 → Fin 6) k := by decide +kernel
    change θ b4 _ = _
    rw [hθ2, e]
    have hq : (0 : K) * 0 - 1 * 1 ≠ 0 := by norm_num
    fin_cases k
    · exact jj_inf.symm
    · change (∞ : OnePoint K) = mo 0 1 1 0 hq ((0 : K) : OnePoint K)
      rw [mo_coe, ite_eq_left (by ring)]
    · exact (mo_val hq (by norm_num) (by ring)).symm
    · exact (mo_val hq (by norm_num) (by ring)).symm
    · exact (mo_val hq (by simpa using i0) (by linear_combination hi)).symm
    · exact (mo_val hq (by simpa using i0) (by linear_combination hi)).symm

/-- A homography that commutes with `−z` and `1/z` and fixes `∞` is `z` or `−z`. -/
theorem comm_fix (h2 : (2 : K) ≠ 0) {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K)
    (h1 : σ * ng K = ng K * σ) (h3 : σ * jj K = jj K * σ) (h4 : σ ∞ = ∞) : σ = 1 ∨ σ = ng K := by
  obtain ⟨a, b, c, d, h, rfl⟩ := exists_mo hσ
  have hc : c = 0 := by
    by_contra hc
    rw [mo_infty, ite_eq_right hc] at h4
    exact coe_ne_infty _ h4
  subst hc
  have hd : d ≠ 0 := fun e => h (by rw [e]; ring)
  have ha : a ≠ 0 := fun e => h (by rw [e]; ring)
  have val (x : K) : mo a b 0 d h (x : OnePoint K) = (((a * x + b) / d : K) : OnePoint K) := by
    rw [mo_coe, ite_eq_right (by simpa using hd), zero_mul, zero_add]
  have e1 := congrArg (fun s => s ((0 : K) : OnePoint K)) h1
  simp only [Equiv.Perm.mul_apply, ng_coe, neg_zero, val, OnePoint.coe_eq_coe, mul_zero,
    zero_add] at e1
  have hb : b = 0 := by
    have : 2 * (b / d) = 0 := by linear_combination e1
    simpa [hd] using (mul_eq_zero.1 this).resolve_left h2
  subst hb
  have j1 {x : K} (hx : x ≠ 0) : jj K (x : OnePoint K) = ((1 / x : K) : OnePoint K) :=
    mo_val _ (by simpa using hx) (by field_simp; ring)
  have e2 := congrArg (fun s => s ((1 : K) : OnePoint K)) h3
  simp only [Equiv.Perm.mul_apply] at e2
  rw [j1 one_ne_zero, val, val, j1 (by simpa using ⟨ha, hd⟩), OnePoint.coe_eq_coe] at e2
  simp only [div_one, mul_one, add_zero, one_div_div] at e2
  rw [div_eq_div_iff hd ha] at e2
  have e3 : (a - d) * (a + d) = 0 := by linear_combination e2
  rcases mul_eq_zero.1 e3 with e | e
  · exact Or.inl ((mo_eq a ha (by ring) (by ring) (by ring) (by linear_combination -e)).trans
      mo_one)
  · exact Or.inr (mo_eq d hd (by linear_combination e) (by ring) (by ring) (by ring))

/-- The centraliser of `{z, −z, 1/z, −1/z}` is this group itself. -/
theorem centralizer_V0 (h2 : (2 : K) ≠ 0) {σ : Equiv.Perm (OnePoint K)} (hσ : σ ∈ PG K)
    (h1 : σ * ng K = ng K * σ) (h3 : σ * jj K = jj K * σ) : σ ∈ V0 K := by
  have e := congrArg (fun s => s ∞) h1
  simp only [Equiv.Perm.mul_apply, ng_inf] at e
  cases h : σ ∞ with
  | infty =>
    rcases comm_fix h2 hσ h1 h3 h with h | h
    · exact h ▸ one_mem _
    · exact Or.inr (Or.inl h)
  | coe x =>
    rw [h, ng_coe, OnePoint.coe_eq_coe] at e
    obtain rfl : x = 0 := (mul_eq_zero.1 (by linear_combination e : 2 * x = 0)).resolve_left h2
    have hj : jj K ((0 : K) : OnePoint K) = ∞ := by
      rw [← jj_inf, ← Equiv.Perm.mul_apply, jj_jj, Equiv.Perm.one_apply]
    have k := comm_fix (σ := jj K * σ) h2 (mul_mem (mo_mem _) hσ)
      (by rw [mul_assoc, h1, ← mul_assoc, ← ng_jj, mul_assoc]) (by rw [mul_assoc, h3])
      (by rw [Equiv.Perm.mul_apply, h, hj])
    have mj : jj K ∈ V0 K := Or.inr (Or.inr (Or.inl rfl))
    have k2 : jj K * σ ∈ V0 K := by
      rcases k with k | k
      · exact k ▸ one_mem _
      · exact Or.inr (Or.inl k)
    have := mul_mem mj k2
    rwa [← mul_assoc, jj_jj, one_mul] at this

/-- `Nor_G(V)`. -/
noncomputable def NG (V : Subgroup (Equiv.Perm (OnePoint K))) :
    Subgroup (Equiv.Perm (OnePoint K)) :=
  PG K ⊓ Subgroup.normalizer (V : Set (Equiv.Perm (OnePoint K)))

theorem mem_NG {V : Subgroup (Equiv.Perm (OnePoint K))} {g : Equiv.Perm (OnePoint K)} :
    g ∈ NG V ↔ g ∈ PG K ∧ ∀ x, x ∈ V ↔ g * x * g⁻¹ ∈ V := by
  rw [NG, Subgroup.mem_inf, Subgroup.mem_normalizer_iff]

theorem NG_V0 (h2 : (2 : K) ≠ 0) {θ : Equiv.Perm (Fin 4) →* Equiv.Perm (OnePoint K)}
    (h1 : ∀ s, θ s ∈ PG K) (ha : θ a4 = ng K) (hb : θ b4 = jj K) : NG (V0 K) = θ.range := by
  have im {x} : x ∈ V0 K ↔ ∃ s ∈ V4, θ s = x := by
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨1, one_mem _, map_one _⟩, ⟨a4, Or.inr (Or.inl rfl), ha⟩,
        ⟨b4, Or.inr (Or.inr (Or.inl rfl)), hb⟩,
        ⟨a4 * b4, Or.inr (Or.inr (Or.inr rfl)), by rw [map_mul, ha, hb]⟩]
    · rintro ⟨s, rfl | rfl | rfl | rfl, rfl⟩
      · rw [map_one]; exact one_mem _
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr (by rw [map_mul, ha, hb]; rfl)))
  have cj1 (s) {x} (hx : x ∈ V0 K) : θ s * x * (θ s)⁻¹ ∈ V0 K := by
    obtain ⟨t, ht, rfl⟩ := im.1 hx
    exact im.2 ⟨s * t * s⁻¹, V4_conj s t ht, by rw [map_mul, map_mul, map_inv]⟩
  ext g
  constructor
  · intro hg
    obtain ⟨hg1, hg2⟩ := mem_NG.1 hg
    have key {x} (hx : x ∈ V0 K) (hx1 : x ≠ 1) :
        ∃ s, (s = a4 ∨ s = b4 ∨ s = a4 * b4) ∧ θ s = g * x * g⁻¹ := by
      obtain ⟨s, hs, e⟩ := im.1 ((hg2 x).1 hx)
      rcases mem_kl.1 hs with rfl | hs
      · rw [map_one] at e
        exact (hx1 (conj_eq_one_iff.1 e.symm)).elim
      · exact ⟨s, hs, e⟩
    obtain ⟨x, hx, ex⟩ := key (Or.inr (Or.inl rfl)) (ng_ne_one h2)
    obtain ⟨y, hy, ey⟩ := key (Or.inr (Or.inr (Or.inl rfl))) jj_ne_one
    obtain ⟨s, s1, s2⟩ := V4_aut x y hx hy fun h => ng_ne_jj (K := K) (by
      rw [h, ey] at ex
      exact (mul_left_cancel (mul_right_cancel ex)).symm)
    rw [← s1, map_mul, map_mul, map_inv, ha] at ex
    rw [← s2, map_mul, map_mul, map_inv, hb] at ey
    have comm {u : Equiv.Perm (OnePoint K)} (hu : θ s * u * (θ s)⁻¹ = g * u * g⁻¹) :
        (θ s)⁻¹ * g * u = u * ((θ s)⁻¹ * g) := by
      have : g * u = θ s * u * (θ s)⁻¹ * g := by rw [hu]; group
      rw [mul_assoc, this]
      group
    have hc := centralizer_V0 h2 (mul_mem (inv_mem (h1 s)) hg1) (comm ex) (comm ey)
    obtain ⟨t, -, et⟩ := im.1 hc
    exact ⟨s * t, by rw [map_mul, et, mul_inv_cancel_left]⟩
  · rintro ⟨s, rfl⟩
    refine mem_NG.2 ⟨h1 s, fun x => ⟨cj1 s, fun hx => ?_⟩⟩
    have := cj1 s⁻¹ hx
    rwa [map_inv, show (θ s)⁻¹ * (θ s * x * (θ s)⁻¹) * (θ s)⁻¹⁻¹ = x by group] at this

omit [Field K] [DecidableEq K] in
theorem mem_cj' {h x : Equiv.Perm (OnePoint K)} {V : Subgroup (Equiv.Perm (OnePoint K))} :
    x ∈ cj h V ↔ h⁻¹ * x * h ∈ V := by
  rw [mem_cj]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [show h⁻¹ * (h * y * h⁻¹) * h = y by group]
  · exact fun hx => ⟨_, hx, by group⟩

theorem NG_cj {h : Equiv.Perm (OnePoint K)} (hh : h ∈ PG K)
    (V : Subgroup (Equiv.Perm (OnePoint K))) : NG (cj h V) = cj h (NG V) := by
  ext g
  rw [mem_cj', mem_NG, mem_NG]
  refine and_congr ⟨fun hg => mul_mem (mul_mem (inv_mem hh) hg) hh, fun hg => ?_⟩
    ⟨fun H x => ?_, fun H x => ?_⟩
  · have := mul_mem (mul_mem hh hg) (inv_mem hh)
    rwa [show h * (h⁻¹ * g * h) * h⁻¹ = g by group] at this
  · have := H (h * x * h⁻¹)
    rw [mem_cj', mem_cj'] at this
    rwa [show h⁻¹ * (h * x * h⁻¹) * h = x by group,
      show h⁻¹ * (g * (h * x * h⁻¹) * g⁻¹) * h = h⁻¹ * g * h * x * (h⁻¹ * g * h)⁻¹ by group]
      at this
  · rw [mem_cj', mem_cj', H,
      show h⁻¹ * g * h * (h⁻¹ * x * h) * (h⁻¹ * g * h)⁻¹ = h⁻¹ * (g * x * g⁻¹) * h by group]

/-- `Nor_G(V)` is isomorphic to `𝔖₄`. -/
theorem NG_equiv (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x)
    {V : Subgroup (Equiv.Perm (OnePoint K))} (hV : V ≤ PG K) [IsKleinFour V] :
    Nonempty (NG V ≃* Equiv.Perm (Fin 4)) := by
  obtain ⟨h, hh, rfl⟩ := exists_cj h2 hs hV
  obtain ⟨θ, hθ, h1, ha, hb⟩ := exists_theta h2 hs
  rw [NG_cj hh, NG_V0 h2 h1 ha hb]
  exact ⟨((MonoidHom.ofInjective hθ).trans
    (θ.range.equivMapOfInjective _ (MulAut.conj h).injective)).symm⟩

/-- In a group isomorphic to `𝔖₄` there is only one normal Klein subgroup. -/
theorem klein_unique {G : Type*} [Group G] {Γ : Subgroup G} (f : Γ ≃* Equiv.Perm (Fin 4))
    {W W' : Subgroup G} [IsKleinFour W] [IsKleinFour W'] (h : W ≤ Γ) (h' : W' ≤ Γ)
    (hn : ∀ g ∈ Γ, ∀ x ∈ W, g * x * g⁻¹ ∈ W) (hn' : ∀ g ∈ Γ, ∀ x ∈ W', g * x * g⁻¹ ∈ W') :
    W = W' := by
  have key (U : Subgroup G) [IsKleinFour U] (hU : U ≤ Γ)
      (hc : ∀ g ∈ Γ, ∀ x ∈ U, g * x * g⁻¹ ∈ U) :
      (U.subgroupOf Γ).map f.toMonoidHom = V4 := by
    have := klein_equiv (Subgroup.subgroupOfEquivOfLe hU).symm
    have := klein_equiv ((U.subgroupOf Γ).equivMapOfInjective f.toMonoidHom f.injective)
    refine V4_unique _ ?_
    rintro c _ ⟨x, hx, rfl⟩
    refine ⟨f.symm c * x * (f.symm c)⁻¹, hc _ (f.symm c).property _ hx, ?_⟩
    change f (f.symm c * x * (f.symm c)⁻¹) = c * f x * c⁻¹
    rw [map_mul, map_mul, map_inv, f.apply_symm_apply]
  have e := Subgroup.map_injective f.injective ((key W h hn).trans (key W' h' hn').symm)
  have e := congrArg (Subgroup.map Γ.subtype) e
  rwa [Subgroup.map_subgroupOf_eq_of_le h, Subgroup.map_subgroupOf_eq_of_le h'] at e

variable (K) in
/-- b) The subgroups `Γ` of `G` isomorphic to `𝔖₄`. -/
abbrev Sym4s : Type _ :=
  {Γ : Subgroup (Equiv.Perm (OnePoint K)) // Γ ≤ PG K ∧ Nonempty (Γ ≃* Equiv.Perm (Fin 4))}

/-- The map `V ↦ Nor_G(V)` of page 85. -/
noncomputable def norMap (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) (V : Kleins K) : Sym4s K :=
  ⟨NG V.val, inf_le_left, have := V.property.2; NG_equiv h2 hs V.property.1⟩

theorem le_NG {V : Subgroup (Equiv.Perm (OnePoint K))} (hV : V ≤ PG K) : V ≤ NG V :=
  le_inf hV Subgroup.le_normalizer

/-- **Page 85**, the correspondence between a) and b), in every characteristic `≠ 2`: `V ↦ Nor_G(V)`
is one to one from the subgroups of `G` isomorphic to `D₂` to those isomorphic to `𝔖₄`, and `V` is
the only subgroup of `Γ = Nor_G(V)` isomorphic to `D₂` and normal in `Γ`. -/
@[montpellier "67, 85"]
theorem page85_ab (h2 : (2 : K) ≠ 0) (hs : ∀ x : K, IsSquare x) :
    Function.Bijective (norMap h2 hs) ∧
      ∀ V : Kleins K, ∀ W : Subgroup (Equiv.Perm (OnePoint K)), IsKleinFour W →
        W ≤ NG V.val → (∀ g ∈ NG V.val, ∀ x ∈ W, g * x * g⁻¹ ∈ W) → W = V.val := by
  have uniq (V : Kleins K) (W : Subgroup (Equiv.Perm (OnePoint K))) (kW : IsKleinFour W)
      (hW : W ≤ NG V.val) (hn : ∀ g ∈ NG V.val, ∀ x ∈ W, g * x * g⁻¹ ∈ W) : W = V.val := by
    have := V.property.2
    obtain ⟨f⟩ := NG_equiv h2 hs V.property.1
    exact klein_unique f hW (le_NG V.property.1) hn fun g hg x hx => ((mem_NG.1 hg).2 x).1 hx
  refine ⟨⟨fun V V' h => ?_, ?_⟩, uniq⟩
  · have h : NG V.val = NG V'.val := congrArg Subtype.val h
    exact Subtype.ext (uniq V' V.val V.property.2 (h ▸ le_NG V.property.1)
      fun g hg x hx => ((mem_NG.1 (h ▸ hg)).2 x).1 hx)
  · rintro ⟨Γ, hΓ, ⟨f⟩⟩
    have := klein_V4
    let U : Subgroup Γ := V4.map f.symm.toMonoidHom
    have := klein_equiv (V4.equivMapOfInjective f.symm.toMonoidHom f.symm.injective)
    have kW := klein_equiv (U.equivMapOfInjective Γ.subtype Γ.subtype_injective)
    have hWΓ : U.map Γ.subtype ≤ Γ := Subgroup.map_subtype_le U
    have hWP := hWΓ.trans hΓ
    refine ⟨⟨U.map Γ.subtype, hWP, kW⟩, Subtype.ext ?_⟩
    change NG (U.map Γ.subtype) = Γ
    have cl {g} (hg : g ∈ Γ) {x} (hx : x ∈ U.map Γ.subtype) :
        g * x * g⁻¹ ∈ U.map Γ.subtype := by
      obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hx
      refine ⟨⟨g, hg⟩ * f.symm s * ⟨g, hg⟩⁻¹,
        ⟨f ⟨g, hg⟩ * s * (f ⟨g, hg⟩)⁻¹, V4_conj _ _ hs, ?_⟩, rfl⟩
      change f.symm _ = _
      rw [map_mul, map_mul, map_inv, f.symm_apply_apply]
    have hle : Γ ≤ NG (U.map Γ.subtype) := fun g hg => mem_NG.2 ⟨hΓ hg, fun x =>
      ⟨cl hg, fun hx => by
        have := cl (inv_mem hg) hx
        rwa [show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group] at this⟩⟩
    obtain ⟨f'⟩ := NG_equiv h2 hs hWP
    have : Finite (NG (U.map Γ.subtype)) := Finite.of_equiv _ f'.symm.toEquiv
    exact (Subgroup.eq_of_le_of_card_ge hle
      (by rw [Nat.card_congr f'.toEquiv, Nat.card_congr f.toEquiv])).symm

end Grothendieck.Folder67Octahedral
