/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# The pentagon in degree four: the integral computation

aixiv.261217.000001, Lemma 1.12 (AI-produced text; not checked by a human). It bears on the
pentagon relation of the Grothendieck–Teichmüller group, see `Grothendieck.GroupTheory.GTPentagon`
and *La Longue Marche à travers la théorie de Galois*.

The lemma says that an element of the fourth term of the lower central series of the free profinite
group on two generators which satisfies the pentagon is in the fifth term. Its proof lets the pure
braids act on a free algebra on four generators, takes the leading terms, and ends with an integral
computation on derivations. **Only this last computation is formalised**: it is the step where the
integral coefficients matter, since the determinant is `-15`.

Let `A` be the free associative algebra on `X₁, …, X₄` over a commutative ring `R`, and `Dᵢⱼ` the
derivation with `Dᵢⱼ(Xᵢ) = [Xⱼ, Xᵢ]`, `Dᵢⱼ(Xⱼ) = [Xᵢ, Xⱼ]`, which kills the other two generators.
The leading term of an element `f` of the fourth term is
`L(D, E) = a [D, [D, [D, E]]] + b [E, [D, [D, E]]] + c [E, [E, [D, E]]]`.

The generators `X₁, …, X₄` are indexed here by `0, …, 3`.

## Main results

* `der`, `der_mul`: the derivation of the free algebra with given values on the generators.
* `coeff_pentagon`: the coefficients of the pentagon on the words `X₁²X₂X₃X₄`, `X₁²X₂X₄X₃` and
  `X₁X₂²X₃X₄` are `-3a + 2b`, `a + b` and `-2b + 3c`, as in the text.
* `eq_zero_of_pentagon`: if multiplication by `3` and by `5` is injective on `R`, the pentagon
  forces `a = b = c = 0`. This applies to `ℤ`, to the `p`-adic integers and to the profinite
  integers.

## What is not checked

* That the leading term of the pentagon in the pure braid group is this expression, that the
  derivations `Dᵢⱼ` are the leading terms of the action of the braids `xᵢⱼ`, and that the
  quotient of the fourth term by the fifth is free on the three commutators. Without them,
  Lemma 1.12 itself is not proved.
-/

@[expose] public section

namespace Literature.PentagonDegreeFour

open MonoidAlgebra

variable (R : Type*) [CommRing R]

/-- The free associative algebra on four generators. -/
abbrev A : Type _ := MonoidAlgebra R (FreeMonoid (Fin 4))

variable {R}

/-- A word, as an element of the algebra. -/
noncomputable def word (w : List (Fin 4)) : A R := single (FreeMonoid.ofList w) 1

/-- The generators. -/
noncomputable def X (i : Fin 4) : A R := word [i]

lemma word_append (u w : List (Fin 4)) : word (R := R) (u ++ w) = word u * word w := by
  rw [word, word, word, single_mul_single, one_mul, FreeMonoid.ofList_append]

/-- The derivation on the words. -/
noncomputable def derWord (v : Fin 4 → A R) : List (Fin 4) → A R
  | [] => 0
  | i :: w => v i * word w + X i * derWord v w

/-- The derivation of the free algebra with the given values on the generators. -/
noncomputable def der (v : Fin 4 → A R) : A R →ₗ[R] A R :=
  (MonoidAlgebra.basis (FreeMonoid (Fin 4)) R).constr R fun w => derWord v w.toList

lemma der_word (v : Fin 4 → A R) (w : List (Fin 4)) : der v (word w) = derWord v w := by
  have h := (MonoidAlgebra.basis (FreeMonoid (Fin 4)) R).constr_basis R
    (fun w => derWord v w.toList) (FreeMonoid.ofList w)
  rwa [MonoidAlgebra.basis_apply] at h

lemma der_X (v : Fin 4 → A R) (i : Fin 4) : der v (X i) = v i := by
  rw [X, der_word, derWord, derWord, mul_zero, add_zero]
  exact mul_one _

lemma derWord_append (v : Fin 4 → A R) (u w : List (Fin 4)) :
    derWord v (u ++ w) = derWord v u * word w + word u * derWord v w := by
  induction u with
  | nil =>
    rw [derWord, zero_mul, zero_add]
    exact (one_mul _).symm
  | cons i u ih =>
    rw [List.cons_append, derWord, ih, derWord, word_append,
      show word (R := R) (i :: u) = X i * word u from word_append [i] u]
    noncomm_ring

/-- The Leibniz rule. -/
theorem der_mul (v : Fin 4 → A R) (x y : A R) : der v (x * y) = der v x * y + x * der v y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, map_zero, zero_mul, zero_mul, add_zero]
  | add x x' h h' => rw [add_mul, map_add, h, h', map_add]; noncomm_ring
  | single u r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, map_zero, mul_zero, mul_zero, add_zero]
    | add y y' h h' => rw [mul_add, map_add, h, h', map_add]; noncomm_ring
    | single w t =>
      have h (u : FreeMonoid (Fin 4)) (r : R) : single u r = r • word u.toList := by
        rw [word, smul_single, smul_eq_mul, mul_one, FreeMonoid.ofList_toList]
      rw [h, h, smul_mul_smul_comm, ← word_append, map_smul, map_smul, map_smul, der_word, der_word,
        der_word, derWord_append, smul_mul_smul_comm, smul_mul_smul_comm, smul_add]

/-! ### The pentagon -/

/-- The values of `Dᵢⱼ` on the generators. -/
noncomputable def val (i j k : Fin 4) : A R :=
  if k = i then X j * X i - X i * X j else if k = j then X i * X j - X j * X i else 0

/-- The derivation `Dᵢⱼ`. -/
noncomputable def D (i j : Fin 4) : Module.End R (A R) := der (val i j)

/-- The leading term `a [D, [D, [D, E]]] + b [E, [D, [D, E]]] + c [E, [E, [D, E]]]`. -/
noncomputable def leading (a b c : R) (D E : Module.End R (A R)) : Module.End R (A R) :=
  a • ⁅D, ⁅D, ⁅D, E⁆⁆⁆ + b • ⁅E, ⁅D, ⁅D, E⁆⁆⁆ + c • ⁅E, ⁅E, ⁅D, E⁆⁆⁆

/-- The leading term of the pentagon, for `f` with the coordinates `a`, `b`, `c`. -/
noncomputable def pentagon (a b c : R) : Module.End R (A R) :=
  leading a b c (D 0 1) (D 1 2 + D 1 3) + leading a b c (D 0 2 + D 1 2) (D 2 3)
    - leading a b c (D 1 2) (D 2 3) - leading a b c (D 0 1 + D 0 2) (D 1 3 + D 2 3)
    - leading a b c (D 0 1) (D 1 2)

/-! ### Computation on the coefficients

The coefficient of a word in `Dᵢⱼ x` is a combination of coefficients of `x` on shorter words: each
pair `i j` or `j i` of consecutive letters is replaced by `i` or `j`. -/

/-- The words have a decidable equality. -/
instance : DecidableEq (FreeMonoid (Fin 4)) := fun u w =>
  decidable_of_iff (u.toList = w.toList) ⟨fun h => congrArg FreeMonoid.ofList h, congrArg _⟩

lemma coeff_X_mul (a k : Fin 4) (w : List (Fin 4)) (y : A R) :
    (X k * y).coeff (FreeMonoid.ofList (a :: w)) =
      if a = k then y.coeff (FreeMonoid.ofList w) else 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, coeff_zero, Finsupp.zero_apply, Finsupp.zero_apply, ite_self]
  | add y y' h h' =>
    rw [mul_add, coeff_add, Finsupp.add_apply, h, h', coeff_add, Finsupp.add_apply]
    split_ifs
    exacts [rfl, add_zero 0]
  | single u r =>
    rw [X, word, single_mul_single, one_mul, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    have h : (FreeMonoid.ofList [k] * u = FreeMonoid.ofList (a :: w)) ↔
        a = k ∧ u = FreeMonoid.ofList w :=
      ⟨fun h => by
        have h' : k :: u.toList = a :: w := congrArg FreeMonoid.toList h
        exact ⟨(List.cons.inj h').1.symm, congrArg FreeMonoid.ofList (List.cons.inj h').2⟩, by
        rintro ⟨rfl, rfl⟩
        rfl⟩
    by_cases h1 : a = k
    · by_cases h2 : u = FreeMonoid.ofList w
      · rw [ite_eq_left (h.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right fun h' => h2 (h.1 h').2, ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right fun h' => h1 (h.1 h').1, ite_eq_right h1]

lemma coeff_X_mul_nil (k : Fin 4) (y : A R) :
    (X k * y).coeff (FreeMonoid.ofList []) = 0 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, coeff_zero, Finsupp.zero_apply]
  | add y y' h h' => rw [mul_add, coeff_add, Finsupp.add_apply, h, h', add_zero]
  | single u r =>
    rw [X, word, single_mul_single, coeff_single, Finsupp.single_apply]
    exact ite_eq_right fun h => List.cons_ne_nil k u.toList (congrArg FreeMonoid.toList h)

/-- Lists of words with integral coefficients. -/
abbrev P : Type := List (ℤ × List (Fin 4))

/-- The combination of coefficients given by a list. -/
def fn : P → A R → R
  | [], _ => 0
  | m :: p, x => (m.1 : R) * x.coeff (FreeMonoid.ofList m.2) + fn p x

lemma fn_append (p q : P) (x : A R) : fn (p ++ q) x = fn p x + fn q x := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons m p ih => rw [List.cons_append, fn, ih, fn, add_assoc]

lemma fn_add (p : P) (x y : A R) : fn p (x + y) = fn p x + fn p y := by
  induction p with
  | nil => exact (add_zero _).symm
  | cons m p ih => rw [fn, ih, fn, fn, coeff_add, Finsupp.add_apply]; ring

lemma fn_smul (p : P) (r : R) (x : A R) : fn p (r • x) = r * fn p x := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons m p ih => rw [fn, ih, fn, coeff_smul_apply, smul_eq_mul]; ring

lemma fn_zero (p : P) : fn p (0 : A R) = 0 := by
  have h := fn_smul p (0 : R) 0
  rwa [zero_smul, zero_mul] at h

/-- The product by an integer. -/
def smulP (n : ℤ) (p : P) : P := p.map fun m => (n * m.1, m.2)

lemma fn_smulP (n : ℤ) (p : P) (x : A R) : fn (smulP n p) x = n * fn p x := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons m p ih =>
    rw [smulP, List.map_cons, fn, ← smulP, ih, fn, Int.cast_mul]
    ring

lemma fn_map_cons (a k : Fin 4) (p : P) (y : A R) :
    fn (p.map fun m => (m.1, a :: m.2)) (X k * y) = if a = k then fn p y else 0 := by
  induction p with
  | nil => exact (ite_self _).symm
  | cons m p ih =>
    rw [List.map_cons, fn, ih, coeff_X_mul, fn]
    split_ifs
    exacts [rfl, by rw [mul_zero, add_zero]]

/-- The replacement of the first two letters. -/
def head (i j a : Fin 4) : List (Fin 4) → P
  | [] => []
  | b :: t => if a = j ∧ b = i then [(1, i :: t), (-1, j :: t)] else
      if a = i ∧ b = j then [(-1, i :: t), (1, j :: t)] else []

/-- The transpose of `Dᵢⱼ` on a word. -/
def dualW (i j : Fin 4) : List (Fin 4) → P
  | [] => []
  | a :: w => head i j a w ++ (dualW i j w).map fun m => (m.1, a :: m.2)

lemma fn_head {i j : Fin 4} (hij : i ≠ j) (a k : Fin 4) (w : List (Fin 4)) (y : A R) :
    (val i j k * y).coeff (FreeMonoid.ofList (a :: w)) = fn (head i j a w) (X k * y) := by
  have sub (p q : A R) (g : FreeMonoid (Fin 4)) : (p - q).coeff g = p.coeff g - q.coeff g := by
    rw [sub_eq_add_neg, ← neg_one_smul R q, coeff_add, Finsupp.add_apply, coeff_smul_apply,
      neg_one_smul, sub_eq_add_neg]
  have two (p q : Fin 4) : (X p * X q * y).coeff (FreeMonoid.ofList (a :: w)) =
      if a = p then (X q * y).coeff (FreeMonoid.ofList w) else 0 := by
    rw [mul_assoc, coeff_X_mul]
  have h : (val i j k * y).coeff (FreeMonoid.ofList (a :: w)) =
      if k = i then (if a = j then (X i * y).coeff (FreeMonoid.ofList w) else 0) -
        (if a = i then (X j * y).coeff (FreeMonoid.ofList w) else 0) else
      if k = j then (if a = i then (X j * y).coeff (FreeMonoid.ofList w) else 0) -
        (if a = j then (X i * y).coeff (FreeMonoid.ofList w) else 0) else 0 := by
    rw [val]
    split_ifs <;> simp_all [sub_mul]
  rw [h]
  cases w with
  | nil =>
    simp only [coeff_X_mul_nil, ite_self, sub_zero]
    rfl
  | cons b t =>
    simp only [coeff_X_mul, head]
    by_cases h1 : a = j ∧ b = i
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [and_self, ite_true, fn, coeff_X_mul, hij, hij.symm, ite_false]
      by_cases h2 : k = b
      · subst h2
        simp [hij.symm]
      · by_cases h3 : k = a
        · subst h3
          simp [hij, hij.symm]
        · simp [h2, h3, Ne.symm h2, Ne.symm h3]
    · rw [ite_eq_right h1]
      by_cases h2 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [and_self, ite_true, fn, coeff_X_mul, hij, hij.symm, ite_false]
        by_cases h2 : k = a
        · subst h2
          simp [hij.symm]
        · by_cases h3 : k = b
          · subst h3
            simp [hij, hij.symm]
          · simp [h2, h3, Ne.symm h2, Ne.symm h3]
      · rw [ite_eq_right h2, fn]
        have h3 (z : R) : (if a = j then if b = i then z else 0 else 0) = 0 := by
          split_ifs with h h'
          exacts [absurd ⟨h, h'⟩ h1, rfl, rfl]
        have h4 (z : R) : (if a = i then if b = j then z else 0 else 0) = 0 := by
          split_ifs with h h'
          exacts [absurd ⟨h, h'⟩ h2, rfl, rfl]
        rw [h3, h4, sub_zero, ite_self, ite_self]

lemma coeff_D {i j : Fin 4} (hij : i ≠ j) (w : List (Fin 4)) (x : A R) :
    (D i j x).coeff (FreeMonoid.ofList w) = fn (dualW i j w) x := by
  have hw (u w : List (Fin 4)) :
      (derWord (val i j) u).coeff (FreeMonoid.ofList w) = fn (dualW i j w) (word (R := R) u) := by
    induction u generalizing w with
    | nil =>
      rw [derWord, coeff_zero, Finsupp.zero_apply]
      symm
      have h0 (m : List (Fin 4)) (hm : m ≠ []) :
          (word (R := R) []).coeff (FreeMonoid.ofList m) = 0 := by
        rw [word, coeff_single, Finsupp.single_apply]
        exact ite_eq_right fun h => hm (congrArg FreeMonoid.toList h).symm
      have h1 (p : P) (hp : ∀ m ∈ p, m.2 ≠ []) : fn p (word (R := R) []) = 0 := by
        induction p with
        | nil => rfl
        | cons m p ih =>
          rw [fn, h0 _ (hp m List.mem_cons_self), mul_zero, zero_add]
          exact ih fun m hm => hp m (List.mem_cons_of_mem _ hm)
      refine h1 _ fun m hm => ?_
      cases w with
      | nil => exact absurd hm List.not_mem_nil
      | cons a w =>
        rcases List.mem_append.1 hm with hm | hm
        · cases w with
          | nil => exact absurd hm List.not_mem_nil
          | cons b t =>
            rw [head] at hm
            split_ifs at hm
            · rcases List.mem_pair.1 hm with rfl | rfl <;> exact List.cons_ne_nil _ _
            · rcases List.mem_pair.1 hm with rfl | rfl <;> exact List.cons_ne_nil _ _
            · exact absurd hm List.not_mem_nil
        · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hm
          exact List.cons_ne_nil _ _
    | cons k u ih =>
      rw [derWord, coeff_add, Finsupp.add_apply,
        show word (R := R) (k :: u) = X k * word u from word_append [k] u]
      cases w with
      | nil =>
        rw [coeff_X_mul_nil, add_zero]
        refine Eq.trans ?_ (show (0 : R) = fn (dualW i j []) _ from rfl)
        rw [val]
        split_ifs
        · rw [sub_mul, mul_assoc, mul_assoc, sub_eq_add_neg, ← neg_one_smul R, coeff_add,
            Finsupp.add_apply, coeff_smul_apply, coeff_X_mul_nil, coeff_X_mul_nil, smul_zero,
            add_zero]
        · rw [sub_mul, mul_assoc, mul_assoc, sub_eq_add_neg, ← neg_one_smul R, coeff_add,
            Finsupp.add_apply, coeff_smul_apply, coeff_X_mul_nil, coeff_X_mul_nil, smul_zero,
            add_zero]
        · rw [zero_mul, coeff_zero, Finsupp.zero_apply]
      | cons a w => rw [fn_head hij, coeff_X_mul, dualW, fn_append, fn_map_cons, ih]
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, coeff_zero, Finsupp.zero_apply, fn_zero]
  | add x y h h' => rw [map_add, coeff_add, Finsupp.add_apply, h, h', fn_add]
  | single u r =>
    have h : single u r = r • word (R := R) u.toList := by
      rw [word, smul_single, smul_eq_mul, mul_one, FreeMonoid.ofList_toList]
    rw [h, map_smul, coeff_smul_apply, D, der_word, hw, fn_smul, smul_eq_mul]

/-- An operator on lists that computes the transpose of an endomorphism of the algebra. -/
def Computes (F : P → P) (f : Module.End R (A R)) : Prop := ∀ p x, fn p (f x) = fn (F p) x

/-- The transpose of `Dᵢⱼ`. -/
def DP (i j : Fin 4) : P → P
  | [] => []
  | m :: p => smulP m.1 (dualW i j m.2) ++ DP i j p

lemma computes_D {i j : Fin 4} (hij : i ≠ j) : Computes (DP i j) (D (R := R) i j) := by
  intro p x
  induction p with
  | nil => rfl
  | cons m p ih => rw [fn, ih, DP, fn_append, fn_smulP, coeff_D hij]

/-- The sum of two operators. -/
def addP (F G : P → P) (p : P) : P := F p ++ G p

/-- The difference of two operators. -/
def subP (F G : P → P) (p : P) : P := F p ++ smulP (-1) (G p)

/-- The bracket of two operators; the transpose reverses the order of the products. -/
def brP (F G : P → P) (p : P) : P := G (F p) ++ smulP (-1) (F (G p))

lemma Computes.add {F G : P → P} {f g : Module.End R (A R)} (hF : Computes F f)
    (hG : Computes G g) : Computes (addP F G) (f + g) := fun p x => by
  rw [addP, fn_append, ← hF, ← hG, LinearMap.add_apply, fn_add]

lemma fn_sub (p : P) (x y : A R) : fn p (x - y) = fn p x - fn p y := by
  rw [sub_eq_add_neg, ← neg_one_smul R y, fn_add, fn_smul, neg_one_mul, sub_eq_add_neg]

lemma Computes.sub {F G : P → P} {f g : Module.End R (A R)} (hF : Computes F f)
    (hG : Computes G g) : Computes (subP F G) (f - g) := fun p x => by
  rw [subP, fn_append, fn_smulP, ← hF, ← hG, LinearMap.sub_apply, fn_sub, Int.cast_neg,
    Int.cast_one, neg_one_mul, sub_eq_add_neg]

lemma Computes.br {F G : P → P} {f g : Module.End R (A R)} (hF : Computes F f)
    (hG : Computes G g) : Computes (brP F G) ⁅f, g⁆ := fun p x => by
  rw [brP, fn_append, fn_smulP, ← hG, ← hF, ← hF, ← hG, Int.cast_neg, Int.cast_one, neg_one_mul,
    ← sub_eq_add_neg, ← fn_sub]
  rfl

/-- The three brackets on the lists. -/
def LP : Fin 3 → (P → P) → (P → P) → P → P
  | 0, F, G => brP F (brP F (brP F G))
  | 1, F, G => brP G (brP F (brP F G))
  | 2, F, G => brP G (brP G (brP F G))

/-- The three parts of the pentagon on the lists. -/
def pentP (k : Fin 3) : P → P :=
  subP (subP (subP (addP (LP k (DP 0 1) (addP (DP 1 2) (DP 1 3)))
    (LP k (addP (DP 0 2) (DP 1 2)) (DP 2 3))) (LP k (DP 1 2) (DP 2 3)))
      (LP k (addP (DP 0 1) (DP 0 2)) (addP (DP 1 3) (DP 2 3)))) (LP k (DP 0 1) (DP 1 2))

lemma fn_pentagon (p : P) (a b c : R) (x : A R) :
    fn p (pentagon a b c x) =
      a * fn (pentP 0 p) x + b * fn (pentP 1 p) x + c * fn (pentP 2 p) x := by
  have h0 {F G : P → P} {f g : Module.End R (A R)} (hF : Computes F f) (hG : Computes G g) :
      Computes (LP 0 F G) ⁅f, ⁅f, ⁅f, g⁆⁆⁆ := hF.br (hF.br (hF.br hG))
  have h1 {F G : P → P} {f g : Module.End R (A R)} (hF : Computes F f) (hG : Computes G g) :
      Computes (LP 1 F G) ⁅g, ⁅f, ⁅f, g⁆⁆⁆ := hG.br (hF.br (hF.br hG))
  have h2 {F G : P → P} {f g : Module.End R (A R)} (hF : Computes F f) (hG : Computes G g) :
      Computes (LP 2 F G) ⁅g, ⁅g, ⁅f, g⁆⁆⁆ := hG.br (hG.br (hF.br hG))
  have d01 := computes_D (R := R) (i := 0) (j := 1) (by decide)
  have d02 := computes_D (R := R) (i := 0) (j := 2) (by decide)
  have d12 := computes_D (R := R) (i := 1) (j := 2) (by decide)
  have d13 := computes_D (R := R) (i := 1) (j := 3) (by decide)
  have d23 := computes_D (R := R) (i := 2) (j := 3) (by decide)
  have e2 := d12.add d13
  have e3 := d02.add d12
  have e4 := d01.add d02
  have e5 := d13.add d23
  have k0 := ((((h0 d01 e2).add (h0 e3 d23)).sub (h0 d12 d23)).sub (h0 e4 e5)).sub (h0 d01 d12)
  have k1 := ((((h1 d01 e2).add (h1 e3 d23)).sub (h1 d12 d23)).sub (h1 e4 e5)).sub (h1 d01 d12)
  have k2 := ((((h2 d01 e2).add (h2 e3 d23)).sub (h2 d12 d23)).sub (h2 e4 e5)).sub (h2 d01 d12)
  rw [pentP, pentP, pentP, ← k0, ← k1, ← k2, ← fn_smul, ← fn_smul, ← fn_smul, ← fn_add, ← fn_add]
  refine congrArg (fn p) ?_
  simp only [pentagon, leading, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  module

/-- The value on the generator `X₁`. -/
def atX : P → ℤ
  | [] => 0
  | m :: p => (if m.2 = [0] then m.1 else 0) + atX p

lemma fn_X (p : P) : fn p (X (R := R) 0) = atX p := by
  induction p with
  | nil => exact Int.cast_zero.symm
  | cons m p ih =>
    rw [fn, ih, atX, Int.cast_add, X, word, coeff_single, Finsupp.single_apply]
    congr 1
    by_cases h : m.2 = [0]
    · rw [ite_eq_left h, ite_eq_left (congrArg _ h.symm), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (congrArg FreeMonoid.toList h').symm, mul_zero,
        Int.cast_zero]

lemma atX_pentP :
    (∀ k, atX (pentP k [(1, [0, 0, 1, 2, 3])]) = ![-3, 2, 0] k) ∧
    (∀ k, atX (pentP k [(1, [0, 0, 1, 3, 2])]) = ![1, 1, 0] k) ∧
      ∀ k, atX (pentP k [(1, [0, 1, 1, 2, 3])]) = ![0, -2, 3] k := by
  decide +kernel

/-- **The three coefficients of the pentagon.** -/
theorem coeff_pentagon (a b c : R) :
    (pentagon a b c (X 0)).coeff (FreeMonoid.ofList [0, 0, 1, 2, 3]) = -3 * a + 2 * b ∧
    (pentagon a b c (X 0)).coeff (FreeMonoid.ofList [0, 0, 1, 3, 2]) = a + b ∧
      (pentagon a b c (X 0)).coeff (FreeMonoid.ofList [0, 1, 1, 2, 3]) = -2 * b + 3 * c := by
  have h (w : List (Fin 4)) : (pentagon a b c (X 0)).coeff (FreeMonoid.ofList w) =
      a * atX (pentP 0 [(1, w)]) + b * atX (pentP 1 [(1, w)]) + c * atX (pentP 2 [(1, w)]) := by
    rw [← fn_X, ← fn_X, ← fn_X, ← fn_pentagon, fn, fn, Int.cast_one, one_mul, add_zero]
  obtain ⟨h1, h2, h3⟩ := atX_pentP
  rw [h, h, h, h1, h1, h1, h2, h2, h2, h3, h3, h3]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- **The integral computation of Lemma 1.12.** If multiplication by `3` and by `5` is injective on
`R`, the leading term of the pentagon vanishes only for `a = b = c = 0`. -/
theorem eq_zero_of_pentagon (h3 : ∀ r : R, 3 * r = 0 → r = 0) (h5 : ∀ r : R, 5 * r = 0 → r = 0)
    {a b c : R} (h : pentagon a b c (X 0) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨e1, e2, e3⟩ := coeff_pentagon a b c
  rw [h, coeff_zero, Finsupp.zero_apply] at e1 e2 e3
  have ha : a = 0 := h5 a (by linear_combination e1 - 2 * e2)
  have hb : b = 0 := by linear_combination -e2 - ha
  exact ⟨ha, hb, h3 c (by linear_combination -e3 + 2 * hb)⟩

end Literature.PentagonDegreeFour
