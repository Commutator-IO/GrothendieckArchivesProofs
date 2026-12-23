/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder76Hyperoctahedral
import Grothendieck.Attr

/-!
# Folder 76, pages 54–61: orientation, conjugacy classes and the diagonals of the cube

Pages 57–60 of folder 76 classify the automorphisms of the `n`-cube up to conjugacy and list
the ten classes of `Aut(C₃)`; the end of page 60 deduces from the Proposition (`page60`) that
`Aut(C)/(±1)` acts faithfully on `Φ₀(C)/σ`, the set of pairs of opposite vertices (the
diagonals), and page 61 draws the Corollary: for `n = 3`, `Aut⁺(C) ≃ Aut_ens(Φ₀(C)/σ)`, a set
of 4 elements.

The cube is taken on its maquette `𝔹 = Fin n × Bool`, as in `Folder76Hyperoctahedral.lean`:
`Aut n` is the commutant of the antipody `σ` in the permutations of `𝔹`, every element being a
signed permutation `signed π ε` (`eq_signed`). A vertex is a section `x : Fin n → Bool`, and
`vmap u x` is the vertex whose graph is the image of the graph of `x` (`apply_graph`).

## Main results

* `orient`: the orientation character `Aut(C) → {±1}`, the determinant of the linear map
  `eᵢ ↦ ±e_{π i}` of `E = ℝ^I` by which an automorphism acts on the cube `[-1, 1]ⁿ`;
  `orient_signed`: it is `sign π · ∏ᵢ (±1)`; `orient_eq_one_iff`: `orient u = 1` iff the real
  determinant is positive. `autPlus n`, its kernel, is `Aut⁺(C)`, of order `2ⁿ⁻¹ n!`
  (`two_mul_card_autPlus`).
* `page60_ker`: for `n ≥ 3`, the automorphisms acting trivially on `Φ₀(C)/σ` are `1` and `σ`,
  i.e. `Aut(C)/(±1) ↪ Aut(Φ₀(C)/σ)`; `page60_vertices`: `Aut(C)` acts faithfully on the
  vertices `Φ₀(C)` (the second line of the page, `Aut⁺(C) ↪ Aut(Φ₀(C))` for `n` odd, holds for
  every `n`); `page60_odd`: for `n ≥ 3` odd, `Aut⁺(C)` acts faithfully on `Φ₀(C)/σ`.
* `card_diag`: `Φ₀(C)/σ` has `2ⁿ⁻¹` elements, 4 for `n = 3`.
* `page61`: the Corollary of page 61, `Aut⁺(C₃) → Aut_ens(Φ₀(C₃)/σ)` is bijective;
  `page61Equiv` is the isomorphism `Aut⁺(C₃) ≃* 𝔖₄`.
* `card_conjClasses_three`: `Aut(C₃)` has ten conjugacy classes (« En tout il y a 10 classes »,
  page 60, `10` written over `14`).
* `page60_classes`: the ten automorphisms written on pages 59–60 represent the ten classes, and
  each has the sign and the class size written in the margin (`+, 8`, `−, 8`; `−, 6`, `+, 6`,
  `+, 6`, `−, 6`; `+, 1`, `−, 3`, `+, 3`, `−, 1`) and the order stated on the page (3 and 6;
  2, 2, 4, 4; 1, 2, 2, 2); `page59_60_antipody`: the « tordu » classes of pages 59 and 60 are those
  of the « non tordu » ones composed with the antipody, as the page says.

## Not formalised

The general classification of pages 57–58 by the two sequences `α_i^+`, `α_i^-` (signed cycle
types, not in Mathlib) and the fixed faces of pages 58–59; for `n = 3` the ten classes are
obtained by computation (`decide`), not from that classification. The geometric names of the
classes (rotation, plane reflection, quarter-turn) are those of the linear maps written on the
page and are not separately stated. The second Corollary of page 61 (an equivalence of
categories) is not set up.

## References

* A. Grothendieck, folder 76, pp. 54, 57–61; modernised reading `transcripts/76/76.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder76CubeAutomorphisms

open Grothendieck.Folder76Hyperoctahedral Equiv

variable {n : ℕ}

/-- `Aut(C)`: the automorphisms of the maquette, the commutant of the antipody. -/
abbrev Aut (n : ℕ) : Subgroup (Perm (Fin n × Bool)) :=
  Subgroup.centralizer {antipody n}

theorem signed_mem (π : Perm (Fin n)) (ε : Fin n → Bool) : signed π ε ∈ Aut n :=
  Subgroup.mem_centralizer_singleton_iff.mpr (signed_commute π ε)

theorem commute_of_mem {u : Perm (Fin n × Bool)} (hu : u ∈ Aut n) : Commute u (antipody n) :=
  Subgroup.mem_centralizer_singleton_iff.mp hu

theorem signed_mul (π π' : Perm (Fin n)) (ε ε' : Fin n → Bool) :
    signed π ε * signed π' ε' = signed (π * π') fun i => xor (ε' i) (ε (π' i)) := by
  refine Equiv.ext fun x => Prod.ext rfl ?_
  change xor (xor x.snd (ε' x.fst)) (ε (π' x.fst)) = xor x.snd (xor (ε' x.fst) (ε (π' x.fst)))
  rw [Bool.xor_assoc]

theorem signed_one : signed (1 : Perm (Fin n)) (fun _ => false) = 1 :=
  Equiv.ext fun x => Prod.ext rfl (Bool.xor_false x.snd)

theorem antipody_eq : antipody n = signed 1 fun _ => true :=
  Equiv.ext fun x => Prod.ext rfl (Bool.xor_true x.snd).symm

/-- The parametrisation `𝔖_I × {±1}^I ≃ Aut(C)` of page 50. -/
noncomputable def autEquiv (n : ℕ) : Perm (Fin n) × (Fin n → Bool) ≃ Aut n :=
  Equiv.ofBijective (fun p => ⟨signed p.fst p.snd, signed_mem p.fst p.snd⟩)
    ⟨fun p q h => by
      obtain ⟨h1, h2⟩ := signed_injective (congrArg Subtype.val h)
      exact Prod.ext h1 h2,
     fun u => by
      obtain ⟨π, ε, h⟩ := eq_signed (commute_of_mem u.property)
      exact ⟨(π, ε), Subtype.ext h.symm⟩⟩

@[simp]
theorem coe_autEquiv (p : Perm (Fin n) × (Fin n → Bool)) :
    (autEquiv n p : Perm (Fin n × Bool)) = signed p.fst p.snd := rfl

/-! ### The action on the vertices and on the diagonals -/

/-- The image `u x` of the vertex `x`: over `j`, the point `u (i, x i)` where `i` lies under
`u⁻¹ (j, false)`. -/
def vmap (u : Perm (Fin n × Bool)) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => xor (x (u.symm (j, false)).fst) (u.symm (j, false)).snd

theorem vmap_signed (π : Perm (Fin n)) (ε : Fin n → Bool) (x : Fin n → Bool) :
    vmap (signed π ε) x = fun j => xor (x (π.symm j)) (ε (π.symm j)) := by
  funext j
  change xor (x (π.symm j)) (xor false (ε (π.symm j))) = _
  rw [Bool.false_xor]

/-- `u` maps the graph of the vertex `x` into the graph of `vmap u x`. -/
theorem apply_graph {u : Perm (Fin n × Bool)} (hu : Commute u (antipody n)) (x : Fin n → Bool)
    (i : Fin n) : u (i, x i) = ((u (i, x i)).fst, vmap u x (u (i, x i)).fst) := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hu
  rw [vmap_signed]
  refine Prod.ext rfl ?_
  change xor (x i) (ε i) = xor (x (π.symm (π i))) (ε (π.symm (π i)))
  rw [π.symm_apply_apply]

theorem vmap_one (x : Fin n → Bool) : vmap 1 x = x := by
  funext j
  exact Bool.xor_false (x j)

theorem vmap_mul {u v : Perm (Fin n × Bool)} (hu : Commute u (antipody n))
    (hv : Commute v (antipody n)) (x : Fin n → Bool) :
    vmap (u * v) x = vmap u (vmap v x) := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hu
  obtain ⟨π', ε', rfl⟩ := eq_signed hv
  rw [signed_mul, vmap_signed, vmap_signed, vmap_signed]
  funext j
  simp only [Equiv.symm_trans_apply, Perm.mul_def, Equiv.apply_symm_apply, Bool.xor_assoc]

theorem vmap_not (u : Perm (Fin n × Bool)) (x : Fin n → Bool) :
    vmap u (fun j => !x j) = fun j => !vmap u x j := by
  funext j
  exact Bool.not_xor _ _

/-- `u x = x` (`s = false`) or `u x = σ x` (`s = true`) is the condition `SendsTo u x s` of
`page60`. -/
theorem sendsTo_iff {u : Perm (Fin n × Bool)} (hu : Commute u (antipody n)) (x : Fin n → Bool)
    (s : Bool) : SendsTo u x s ↔ vmap u x = fun j => xor s (x j) := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hu
  rw [vmap_signed, funext_iff]
  constructor
  · intro h j
    have := h (π.symm j)
    simp only [signed_apply, Equiv.apply_symm_apply] at this
    exact this
  · intro h i
    have := h (π i)
    simp only [Equiv.symm_apply_apply] at this
    simpa only [signed_apply] using this

/-- `x ~ y` iff `y = x` or `y = σ x`. -/
def diagSetoid (n : ℕ) : Setoid (Fin n → Bool) where
  r x y := y = x ∨ y = fun j => !x j
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (funext fun j => (Bool.not_not (x j)).symm)
    · rintro x y z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (funext fun j => Bool.not_not (x j))

/-- `Φ₀(C)/σ`: the vertices up to the antipody, i.e. the diagonals of the cube. -/
abbrev Diag (n : ℕ) : Type := Quotient (diagSetoid n)

theorem vmap_rel (u : Perm (Fin n × Bool)) {x y : Fin n → Bool} (h : diagSetoid n x y) :
    diagSetoid n (vmap u x) (vmap u y) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (vmap_not u x)

/-- The action of `u` on `Φ₀(C)/σ`. -/
def diagMap (u : Perm (Fin n × Bool)) : Diag n → Diag n :=
  Quotient.map (vmap u) fun _ _ h => vmap_rel u h

instance : MulAction (Aut n) (Diag n) where
  smul u d := diagMap (u : Perm (Fin n × Bool)) d
  one_smul d := by
    induction d using Quotient.ind with
    | _ x => exact congrArg (Quotient.mk _) (vmap_one x)
  mul_smul u v d := by
    induction d using Quotient.ind with
    | _ x =>
      have h := vmap_mul (commute_of_mem u.property) (commute_of_mem v.property) x
      exact congrArg (Quotient.mk _) h

theorem smul_mk (u : Aut n) (x : Fin n → Bool) :
    u • (Quotient.mk (diagSetoid n) x : Diag n) =
      Quotient.mk (diagSetoid n) (vmap (u : Perm (Fin n × Bool)) x) := rfl

/-- The action of `Aut(C)` on `Φ₀(C)/σ`. -/
def diagHom (n : ℕ) : Aut n →* Perm (Diag n) := MulAction.toPermHom (Aut n) (Diag n)

theorem diagHom_eq_one_iff (u : Aut n) :
    diagHom n u = 1 ↔ ∀ x, ∃ s, SendsTo (u : Perm (Fin n × Bool)) x s := by
  have hu := commute_of_mem u.property
  constructor
  · intro h x
    have hx : (Quotient.mk (diagSetoid n) (vmap (u : Perm (Fin n × Bool)) x) : Diag n) =
        Quotient.mk (diagSetoid n) x := by
      rw [← smul_mk]
      exact DFunLike.congr_fun h (Quotient.mk (diagSetoid n) x)
    rcases Quotient.exact hx with h' | h'
    · refine ⟨false, (sendsTo_iff hu x false).mpr (funext fun j => ?_)⟩
      rw [Bool.false_xor, ← h']
    · refine ⟨true, (sendsTo_iff hu x true).mpr (funext fun j => ?_)⟩
      rw [Bool.true_xor, congrFun h' j, Bool.not_not]
  · intro h
    refine Equiv.ext fun d => ?_
    induction d using Quotient.ind with
    | _ x =>
      obtain ⟨s, hs⟩ := h x
      change u • (Quotient.mk (diagSetoid n) x : Diag n) = _
      rw [smul_mk, (sendsTo_iff hu x s).mp hs]
      refine Quotient.sound ?_
      cases s
      · exact Or.inl (funext fun j => (Bool.false_xor (x j)).symm)
      · refine Or.inr (funext fun j => ?_)
        change x j = !(xor true (x j))
        rw [Bool.true_xor, Bool.not_not]

/-- **Page 60, « Donc `Aut(C)/(±1) ↪ Aut(Φ₀(C)/σ)` ».** For `n ≥ 3`, an automorphism of the cube
acts trivially on the set of pairs of opposite vertices iff it is `1` or the antipody `σ`. -/
@[montpellier "76, 60"]
theorem page60_ker (hn : 3 ≤ n) (u : Aut n) :
    diagHom n u = 1 ↔ (u : Perm (Fin n × Bool)) = 1 ∨ (u : Perm (Fin n × Bool)) = antipody n := by
  rw [diagHom_eq_one_iff]
  constructor
  · exact page60 hn (commute_of_mem u.property)
  · rintro (h | h) x
    · refine ⟨false, (sendsTo_iff (commute_of_mem u.property) x false).mpr ?_⟩
      rw [h, vmap_one]
      exact funext fun j => (Bool.false_xor (x j)).symm
    · refine ⟨true, (sendsTo_iff (commute_of_mem u.property) x true).mpr ?_⟩
      rw [h, antipody_eq, vmap_signed]
      funext j
      exact Bool.xor_comm (x j) true

/-- **Page 60, `Aut⁺(C) ↪ Aut(Φ₀(C))`.** `Aut(C)` acts faithfully on the vertices, for every
`n`; the page writes the injection for `Aut⁺(C)` and `n` odd, where the next page uses the
finer injection into `Aut(Φ₀(C)/σ)` (`page60_odd`). -/
@[montpellier "76, 60"]
theorem page60_vertices {u : Perm (Fin n × Bool)} (hu : Commute u (antipody n))
    (h : ∀ x, vmap u x = x) : u = 1 := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hu
  have hε : ∀ i, ε i = false := by
    intro i
    have := congrFun (h fun _ => false) (π i)
    simpa only [vmap_signed, Equiv.symm_apply_apply, Bool.false_xor] using this
  have hπ : ∀ i, π i = i := by
    intro i
    have := congrFun (h fun k => decide (k = i)) (π i)
    simp only [vmap_signed, Equiv.symm_apply_apply, hε, Bool.xor_false, decide_true] at this
    exact of_decide_eq_true this.symm
  rw [show π = 1 from Equiv.ext hπ, show ε = fun _ => false from funext hε, signed_one]

/-! ### The orientation character -/

/-- The sign `±1` of a point of `𝔹`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

/-- The matrix of the linear map of `E = ℝ^I` (here over `ℤ`) by which `u` acts on the cube:
`eᵢ ↦ ±e_j` where `u (i, true) = (j, ±)`. -/
def toMatrix (u : Perm (Fin n × Bool)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j i => if (u (i, true)).fst = j then (if (u (i, true)).snd then 1 else -1) else 0

theorem toMatrix_signed (π : Perm (Fin n)) (ε : Fin n → Bool) :
    toMatrix (signed π ε) = Matrix.of fun j i => if π i = j then sgn (ε i) else 0 := by
  ext j i
  simp only [toMatrix, Matrix.of_apply, signed_apply, sgn]
  rcases Bool.eq_false_or_eq_true (ε i) with h | h <;> simp [h]

theorem toMatrix_mul {u v : Perm (Fin n × Bool)} (hu : Commute u (antipody n))
    (hv : Commute v (antipody n)) : toMatrix (u * v) = toMatrix u * toMatrix v := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hu
  obtain ⟨π', ε', rfl⟩ := eq_signed hv
  rw [signed_mul, toMatrix_signed, toMatrix_signed, toMatrix_signed]
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (π' i)]
  · simp only [Matrix.of_apply, Perm.mul_apply, sgn_xor, ↓reduceIte]
    split_ifs <;> ring
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem toMatrix_one : toMatrix (1 : Perm (Fin n × Bool)) = 1 := by
  rw [← signed_one, toMatrix_signed]
  ext j i
  simp only [Matrix.of_apply, Matrix.one_apply, Perm.one_apply, sgn, Bool.false_eq_true,
    ↓reduceIte, eq_comm]

/-- `u ↦ toMatrix u` as a monoid hom on `Aut(C)`. -/
def toMatrixHom (n : ℕ) : Aut n →* Matrix (Fin n) (Fin n) ℤ where
  toFun u := toMatrix (u : Perm (Fin n × Bool))
  map_one' := toMatrix_one
  map_mul' u v := toMatrix_mul (commute_of_mem u.property) (commute_of_mem v.property)

/-- The orientation character `Aut(C) → {±1}`, `u ↦ det u`. -/
def orient (n : ℕ) : Aut n →* ℤˣ := (Matrix.detMonoidHom.comp (toMatrixHom n)).toHomUnits

theorem coe_orient (u : Aut n) : (orient n u : ℤ) = (toMatrix (u : Perm (Fin n × Bool))).det :=
  rfl

theorem det_toMatrix_signed (π : Perm (Fin n)) (ε : Fin n → Bool) :
    (toMatrix (signed π ε)).det = Perm.sign π * ∏ i, sgn (ε i) := by
  have h : toMatrix (signed π ε) =
      (π.permMatrix ℤ).transpose * Matrix.diagonal fun i => sgn (ε i) := by
    rw [toMatrix_signed]
    ext j i
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    split_ifs <;> ring
  rw [h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permutation, Matrix.det_diagonal]
  rfl

/-- **The orientation character.** `orient (signed π ε) = sign π · ∏ᵢ (±1)`. -/
theorem orient_signed (π : Perm (Fin n)) (ε : Fin n → Bool) :
    (orient n ⟨signed π ε, signed_mem π ε⟩ : ℤ) = Perm.sign π * ∏ i, sgn (ε i) :=
  det_toMatrix_signed π ε

/-- `orient u = 1` iff `u` preserves the orientation of `E = ℝ^I`: the determinant of the real
linear map `eᵢ ↦ ±e_{π i}` is positive. -/
theorem orient_eq_one_iff (u : Aut n) :
    orient n u = 1 ↔ 0 < ((toMatrix (u : Perm (Fin n × Bool))).map (Int.cast : ℤ → ℝ)).det := by
  have h : ((toMatrix (u : Perm (Fin n × Bool))).map (Int.cast : ℤ → ℝ)).det =
      ((orient n u : ℤ) : ℝ) := by
    rw [coe_orient]
    exact ((Int.castRingHom ℝ).map_det _).symm
  rw [h, Int.cast_pos]
  rcases Int.units_eq_one_or (orient n u) with h1 | h1 <;> rw [h1] <;> decide

/-- `Aut⁺(C)`: the automorphisms preserving the orientation. -/
abbrev autPlus (n : ℕ) : Subgroup (Aut n) := (orient n).ker

theorem orient_antipody :
    (orient n ⟨antipody n, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ : ℤ) = (-1) ^ n := by
  have := orient_signed (n := n) 1 fun _ => true
  simp only [← antipody_eq] at this
  rw [this]
  simp [sgn]

theorem orient_flipAt (k : Fin n) :
    (orient n ⟨flipAt k, signed_mem _ _⟩ : ℤ) = -1 := by
  rw [show (⟨flipAt k, signed_mem _ _⟩ : Aut n) = ⟨signed 1 fun i => decide (i = k),
    signed_mem _ _⟩ from rfl, orient_signed, map_one, Units.val_one, one_mul]
  rw [Finset.prod_eq_single k]
  · simp [sgn]
  · intro i _ hi
    simp [sgn, hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- `Aut⁺(C)` has index 2: `2 · card Aut⁺(C) = 2ⁿ n!` for `n ≥ 1`. -/
theorem two_mul_card_autPlus (hn : 1 ≤ n) :
    2 * Nat.card (autPlus n) = 2 ^ n * n.factorial := by
  have hsurj : Function.Surjective (orient n) := by
    intro y
    rcases Int.units_eq_one_or y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨⟨flipAt ⟨0, hn⟩, signed_mem _ _⟩, Units.ext (orient_flipAt _)⟩
  have hidx : (autPlus n).index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  rw [← card_centralizer, ← Subgroup.card_mul_index (autPlus n), hidx, mul_comm]

/-- **Page 60, for `n` odd.** For `n ≥ 3` odd, `Aut⁺(C)` acts faithfully on `Φ₀(C)/σ`: the
antipody, which reverses the orientation (`page54`), is not in `Aut⁺(C)`. -/
@[montpellier "76, 60"]
theorem page60_odd (hn : 3 ≤ n) (hodd : Odd n) :
    Function.Injective ((diagHom n).comp (autPlus n).subtype) := by
  refine (injective_iff_map_eq_one _).mpr fun u hu => ?_
  rcases (page60_ker hn u.val).mp hu with h | h
  · exact Subtype.ext (Subtype.ext h)
  · exfalso
    have h1 : orient n u.val = 1 := u.property
    have h2 : (orient n u.val : ℤ) = (-1) ^ n := by
      rw [show u.val = ⟨antipody n, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ from
        Subtype.ext h]
      exact orient_antipody
    rw [h1, hodd.neg_one_pow] at h2
    exact absurd h2 (by decide)

/-! ### The Corollary of page 61 -/

/-- `Φ₀(C)/σ ≃ {±1}^{n}` for a cube of dimension `n + 1`: a pair `{x, σx}` is recorded by the
signs `x 0 · x j`, `j ≥ 1`. -/
def diagEquiv (n : ℕ) : Diag (n + 1) ≃ (Fin n → Bool) where
  toFun := Quotient.lift (fun x j => xor (x 0) (x j.succ)) fun x y h => by
    rcases h with rfl | rfl
    · rfl
    · funext j
      exact (Bool.not_xor_not (x 0) (x j.succ)).symm
  invFun y := Quotient.mk _ (Fin.cons false y)
  left_inv d := by
    induction d using Quotient.ind with
    | _ x =>
      refine Quotient.sound ?_
      cases h : x 0
      · left
        refine funext fun j => Fin.cases ?_ (fun k => ?_) j
        · rw [Fin.cons_zero, h]
        · simp only [Fin.cons_succ, Quotient.lift_mk, h, Bool.false_xor]
      · right
        refine funext fun j => Fin.cases ?_ (fun k => ?_) j
        · simp only [Fin.cons_zero, h, Bool.not_false]
        · simp only [Fin.cons_succ, Quotient.lift_mk, h, Bool.true_xor, Bool.not_not]
  right_inv y := by
    funext j
    exact Bool.false_xor (y j)

/-- `Φ₀(C)/σ` has `2ⁿ` elements for a cube of dimension `n + 1`. -/
theorem card_diag : Nat.card (Diag (n + 1)) = 2 ^ n := by
  rw [Nat.card_congr (diagEquiv n), Nat.card_eq_fintype_card]
  simp

/-- **The Corollary of page 61.** For `n = 3`, `Aut⁺(C) → Aut_ens(Φ₀(C)/σ)` is bijective, and
`Φ₀(C)/σ` is a set of 4 elements. -/
@[montpellier "76, 61"]
theorem page61 : Function.Bijective ((diagHom 3).comp (autPlus 3).subtype) ∧
    Nat.card (Diag 3) = 4 := by
  have h4 : Nat.card (Diag 3) = 4 := card_diag
  refine ⟨(page60_odd le_rfl (by decide)).bijective_of_nat_card_le ?_, h4⟩
  have h := two_mul_card_autPlus (n := 3) (by decide)
  rw [Nat.card_perm, h4]
  norm_num [Nat.factorial] at h ⊢
  omega

/-- The isomorphism `Aut⁺(C₃) ≃* 𝔖(Φ₀(C₃)/σ) ≃ 𝔖₄` of page 61. -/
noncomputable def page61Equiv : autPlus 3 ≃* Perm (Diag 3) :=
  MulEquiv.ofBijective _ page61.1

/-! ### The ten conjugacy classes of `Aut(C₃)` -/

/-- The commuting pairs of `Aut(C₃)`, counted on the parameters `(π, ε)`. -/
theorem card_commute_three : Nat.card {p : Aut 3 × Aut 3 // Commute p.fst p.snd} = 480 := by
  let P : (Perm (Fin 3) × (Fin 3 → Bool)) × (Perm (Fin 3) × (Fin 3 → Bool)) → Prop :=
    fun q => signed q.1.1 q.1.2 * signed q.2.1 q.2.2 = signed q.2.1 q.2.2 * signed q.1.1 q.1.2
  have e : {q // P q} ≃ {p : Aut 3 × Aut 3 // Commute p.fst p.snd} :=
    ((autEquiv 3).prodCongr (autEquiv 3)).subtypeEquiv fun q => by
      change _ ↔ (autEquiv 3 q.1) * (autEquiv 3 q.2) = (autEquiv 3 q.2) * (autEquiv 3 q.1)
      rw [Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_mul, coe_autEquiv, coe_autEquiv]
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

/-- **Page 60, « En tout il y a 10 classes ».** `Aut(C₃)` has ten conjugacy classes. -/
@[montpellier "76, 60"]
theorem card_conjClasses_three : Nat.card (ConjClasses (Aut 3)) = 10 := by
  have h := card_comm_eq_card_conjClasses_mul_card (Aut 3)
  rw [card_commute_three, card_centralizer] at h
  norm_num [Nat.factorial] at h
  omega

/-- The ten automorphisms of `C₃` written on pages 59–60, as `(π, ε)`: `eᵢ ↦ eπᵢ` if `ε i` is
false, `eᵢ ↦ -eπᵢ` if it is true (indices `e₁, e₂, e₃` ↦ `0, 1, 2`). Page 59: `e₁ → e₂ → e₃ → e₁`
and `e₁ → e₂ → e₃ → -e₁`; page 60, b) 1°–4°: `e₂ ↔ e₃` with `e₁ → e₁`, then `e₁ → -e₁`, then
`e₁ → e₁`, `e₃ → -e₂`, then `e₁ → -e₁`, `e₃ → -e₂`; c) 1°–4°: the identity, `e₃ → -e₃`,
`e₂ → -e₂` and `e₃ → -e₃`, the antipody. -/
def rep : Fin 10 → Perm (Fin 3) × (Fin 3 → Bool) :=
  ![(finRotate 3, ![false, false, false]), (finRotate 3, ![false, false, true]),
    (swap 1 2, ![false, false, false]), (swap 1 2, ![true, false, false]),
    (swap 1 2, ![false, false, true]), (swap 1 2, ![true, false, true]),
    (1, ![false, false, false]), (1, ![false, false, true]),
    (1, ![false, true, true]), (1, ![true, true, true])]

/-- The left margins of pages 59–60: the sign. -/
def marginSign : Fin 10 → ℤ := ![1, -1, -1, 1, 1, -1, 1, -1, 1, -1]

/-- The left margins of pages 59–60: the number of elements of the class. -/
def marginCard : Fin 10 → ℕ := ![8, 8, 6, 6, 6, 6, 1, 3, 3, 1]

/-- The orders stated on pages 59–60 (« d'ordre 3 », « d'ordre 6 », « ordre 2 », « ordre 4 »;
the identity, the reflections, the half-turn and the antipody of c)). -/
def pageOrder : Fin 10 → ℕ := ![3, 6, 2, 2, 4, 4, 1, 2, 2, 2]

/-- The order of the centraliser of each `rep k` (`48 / marginCard k`). -/
def centCard : Fin 10 → ℕ := ![6, 6, 8, 8, 8, 8, 48, 16, 16, 48]

/-- `rep k` as an element of `Aut(C₃)`. -/
noncomputable def R (k : Fin 10) : Aut 3 := autEquiv 3 (rep k)

theorem cent_decide : ∀ k : Fin 10, Fintype.card {p : Perm (Fin 3) × (Fin 3 → Bool) //
    signed p.1 p.2 * signed (rep k).1 (rep k).2 = signed (rep k).1 (rep k).2 * signed p.1 p.2} =
      centCard k := by
  decide +kernel

theorem order_decide : ∀ k : Fin 10, signed (rep k).1 (rep k).2 ^ pageOrder k = 1 ∧
    ∀ m < pageOrder k, 0 < m → signed (rep k).1 (rep k).2 ^ m ≠ 1 := by
  decide +kernel

theorem card_centralizer_R (k : Fin 10) :
    Nat.card {c : Aut 3 // c * R k = R k * c} = centCard k := by
  rw [← cent_decide k, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((autEquiv 3).subtypeEquiv fun p => ?_).symm
  rw [Subtype.ext_iff, Subgroup.coe_mul, Subgroup.coe_mul]
  rfl

/-- In a finite group, (size of the class of `g`) · (order of its centraliser) = `card G`. -/
theorem card_carrier_mul {G : Type*} [Group G] [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier * Nat.card {c : G // c * g = g * c} = Nat.card G := by
  have h1 : Nat.card (ConjClasses.mk g).carrier =
      (MulAction.stabilizer (ConjAct G) g).index := by
    rw [MulAction.index_stabilizer, ConjAct.orbit_eq_carrier_conjClasses, Nat.card_coe_set_eq]
  have h2 : Nat.card {c : G // c * g = g * c} = Nat.card (MulAction.stabilizer (ConjAct G) g) := by
    refine Nat.card_congr (ConjAct.toConjAct.toEquiv.subtypeEquiv fun c => ?_)
    rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, MulEquiv.toEquiv_eq_coe,
      MulEquiv.coe_toEquiv, ConjAct.ofConjAct_toConjAct, mul_inv_eq_iff_eq_mul]
  rw [h1, h2, mul_comm, Subgroup.card_mul_index]
  exact (Nat.card_congr ConjAct.toConjAct.toEquiv).symm

theorem card_carrier_R (k : Fin 10) : Nat.card (ConjClasses.mk (R k)).carrier = marginCard k := by
  have h := card_carrier_mul (R k)
  rw [card_centralizer_R, card_centralizer] at h
  revert h
  fin_cases k <;> norm_num [centCard, marginCard, Nat.factorial] <;> omega

theorem orient_R (k : Fin 10) : (orient 3 (R k) : ℤ) = marginSign k := by
  rw [R, show autEquiv 3 (rep k) = ⟨signed (rep k).1 (rep k).2, signed_mem _ _⟩ from rfl,
    orient_signed]
  fin_cases k <;>
    simp [rep, marginSign, sgn, Fin.prod_univ_three, sign_finRotate, Perm.sign_swap']

theorem orderOf_R (k : Fin 10) : orderOf (R k) = pageOrder k := by
  rw [← Subgroup.orderOf_coe, R, coe_autEquiv,
    orderOf_eq_iff (by fin_cases k <;> decide)]
  exact order_decide k

/-- **The ten classes of pages 59–60.** The ten automorphisms written on the pages represent the
ten conjugacy classes of `Aut(C₃)`, each with the sign (the orientation character) and the number
of elements written in the left margin, and the order stated on the page. -/
@[montpellier "76, 59–60"]
theorem page60_classes : Function.Bijective (fun k => ConjClasses.mk (R k)) ∧
    ∀ k, (orient 3 (R k) : ℤ) = marginSign k ∧
      Nat.card (ConjClasses.mk (R k)).carrier = marginCard k ∧ orderOf (R k) = pageOrder k := by
  have hinj : Function.Injective fun k => ConjClasses.mk (R k) := by
    intro k l h
    have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h
    have hs : marginSign k = marginSign l := by
      rw [← orient_R, ← orient_R, isConj_iff_eq.mp ((orient 3).map_isConj hc)]
    have hm : marginCard k = marginCard l := by
      rw [← card_carrier_R, ← card_carrier_R]
      exact congrArg (fun c => Nat.card (ConjClasses.carrier c)) h
    have ho : pageOrder k = pageOrder l := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hc
      rw [← orderOf_R, ← orderOf_R, ← hc, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact (by decide : ∀ k l : Fin 10, marginSign k = marginSign l →
      marginCard k = marginCard l → pageOrder k = pageOrder l → k = l) k l hs hm ho
  refine ⟨hinj.bijective_of_nat_card_le ?_, fun k => ⟨orient_R k, card_carrier_R k, orderOf_R k⟩⟩
  rw [card_conjClasses_three, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem conj_decide :
    (∃ c : Perm (Fin 3) × (Fin 3 → Bool), signed c.1 c.2 * (signed (rep 0).1 (rep 0).2 *
        antipody 3) = signed (rep 1).1 (rep 1).2 * signed c.1 c.2) ∧
      (∃ c : Perm (Fin 3) × (Fin 3 → Bool), signed c.1 c.2 * (signed (rep 2).1 (rep 2).2 *
        antipody 3) = signed (rep 3).1 (rep 3).2 * signed c.1 c.2) ∧
      (∃ c : Perm (Fin 3) × (Fin 3 → Bool), signed c.1 c.2 * (signed (rep 4).1 (rep 4).2 *
        antipody 3) = signed (rep 5).1 (rep 5).2 * signed c.1 c.2) := by
  decide +kernel

/-- **Pages 59–60: the « tordu » classes and the antipody.** The twisted 3-cycle is, up to
conjugacy, the non-twisted one composed with the antipody (« vaut chaque fois que la dim `n` est
impair »), and so are the classes b) 2° and b) 4° of page 60 from b) 1° and b) 3°. -/
@[montpellier "76, 59–60"]
theorem page59_60_antipody :
    IsConj (signed (rep 0).1 (rep 0).2 * antipody 3) (signed (rep 1).1 (rep 1).2) ∧
      IsConj (signed (rep 2).1 (rep 2).2 * antipody 3) (signed (rep 3).1 (rep 3).2) ∧
      IsConj (signed (rep 4).1 (rep 4).2 * antipody 3) (signed (rep 5).1 (rep 5).2) := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩⟩ := conj_decide
  exact ⟨isConj_iff.mpr ⟨_, mul_inv_eq_of_eq_mul h₁⟩, isConj_iff.mpr ⟨_, mul_inv_eq_of_eq_mul h₂⟩,
    isConj_iff.mpr ⟨_, mul_inv_eq_of_eq_mul h₃⟩⟩

end Grothendieck.Folder76CubeAutomorphisms
