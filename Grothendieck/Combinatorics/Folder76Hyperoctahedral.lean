/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 76, pages 50–60: the automorphisms of the `n`-cube on its maquette

Pages 49–60 of folder 76 describe the cube `C(𝔹, σ)` through its « maquette » `(𝔹, σ)`, a finite
set with a fixed-point-free involution, and its automorphisms as those of the maquette: page 50
writes `Aut((𝔹, σ))` as the « commutant de `σ` dans `𝔖_𝔹` », isomorphic to `𝔖_I · {±1}^I`;
page 51 gives its order `2ⁿ n!`; page 53 says that its centre is `{1, σ}`, `σ` being the
antipody `-id`; page 60 states the Proposition: an automorphism `u` with `u x = ± x` for every
vertex `x` is the identity or the antipody « (si `n ≥ 3`) ».

Here `𝔹 = Fin n × Bool` (the point `(i, true)` is `+1` over `i`, `(i, false)` is `-1`),
`σ = antipody n` exchanges the two points over each `i`, and an automorphism of the maquette is a
permutation of `𝔹` commuting with `σ`. A vertex of the cube is a section `x : Fin n → Bool` of
`𝔹` over `I = Fin n`; `u` sends it to the section whose graph is the image of the graph of `x`.

## Main results

* `eq_signed`: a permutation of `𝔹` commuting with `σ` is `(i, b) ↦ (π i, b xor ε i)` for a
  permutation `π` of `I` and signs `ε`: the page's `𝔖_I · {±1}^I`.
* `card_centralizer`: the commutant of `σ` has `2ⁿ n!` elements (pages 50–52).
* `page51`: `Aut(C)` is simply transitive on the complete flags, a complete flag being a maximal
  chain of partial sections (the faces of page 49); `card_flags`: there are `2ⁿ n!` of them.
* `page53_center`: an element of the commutant that commutes with all of it is `1` or `σ`, for
  every `n` (the page argues through the centre of `𝔖_I`, trivial for `n ≥ 3`; the statement
  holds for all `n`, the sign changes at one coordinate suffice).
* `page54`: the antipody `-id` of `ℝⁿ` preserves the orientation if and only if `n` is even.
* `page60`: for `n ≥ 3`, an automorphism sending every vertex to itself or to its opposite is
  `1` or `σ`; `page60_two`: the hypothesis `n ≥ 3`, added between the lines, is needed (for the
  square the exchange of the two coordinates fixes two vertices and reverses the other two).

## Not formalised

The cube itself as a convex polytope and its faces (see `Folder76CubeFaces.lean`, GAP PR #343,
for faces as partial sections): the flags here are taken on the maquette, through that
correspondence. The Lemma of page 51 for an arbitrary convex polytope. The orientation character
of `Aut(C)`, the action on the diagonals, the Corollary of page 61 (for `n = 3`, `Aut⁺(C)` is the
group of permutations of the four diagonals) and the ten conjugacy classes of `Aut(C₃)` are in
`Folder76CubeAutomorphisms.lean`.

## References

* A. Grothendieck, folder 76, pp. 49–61; modernised reading `transcripts/76/76.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder76Hyperoctahedral

variable {n : ℕ}

/-- The antipody `σ` of the maquette `𝔹 = Fin n × Bool`: it exchanges the two points over each
`i`. -/
def antipody (n : ℕ) : Equiv.Perm (Fin n × Bool) where
  toFun x := (x.fst, !x.snd)
  invFun x := (x.fst, !x.snd)
  left_inv x := by simp
  right_inv x := by simp

@[simp]
theorem antipody_apply (x : Fin n × Bool) : antipody n x = (x.fst, !x.snd) := rfl

/-- The automorphism of the maquette with permutation `π` of `I` and signs `ε`:
`(i, b) ↦ (π i, b xor ε i)`. -/
def signed (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : Equiv.Perm (Fin n × Bool) where
  toFun x := (π x.fst, xor x.snd (ε x.fst))
  invFun y := (π.symm y.fst, xor y.snd (ε (π.symm y.fst)))
  left_inv x := by simp
  right_inv y := by simp

@[simp]
theorem signed_apply (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (x : Fin n × Bool) :
    signed π ε x = (π x.fst, xor x.snd (ε x.fst)) := rfl

theorem signed_commute (π : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    Commute (signed π ε) (antipody n) := by
  refine Equiv.ext fun x => Prod.ext rfl ?_
  change xor (!x.snd) (ε x.fst) = !(xor x.snd (ε x.fst))
  cases x.snd <;> cases ε x.fst <;> rfl

theorem apply_comm {f g : Equiv.Perm (Fin n × Bool)} (h : Commute f g) (x : Fin n × Bool) :
    f (g x) = g (f x) :=
  DFunLike.congr_fun h.eq x

/-- A permutation of `𝔹` commuting with `σ` is a signed permutation of `I`: the commutant of `σ`
in `𝔖_𝔹` is `𝔖_I · {±1}^I` (page 50). -/
@[montpellier "76, 50"]
theorem eq_signed {u : Equiv.Perm (Fin n × Bool)} (hu : Commute u (antipody n)) :
    ∃ π ε, u = signed π ε := by
  have key : ∀ i b, u (i, b) = ((u (i, false)).fst, xor b (u (i, false)).snd) := by
    intro i b
    cases b
    · simp
    · have h := apply_comm hu (i, false)
      simp only [antipody_apply, Bool.not_false] at h
      rw [h]
      simp
  have hinj : Function.Injective fun i => (u (i, false)).fst := by
    intro i j hij
    by_cases hs : (u (i, false)).snd = (u (j, false)).snd
    · have := u.injective (Prod.ext hij hs)
      simpa using this
    · have h1 : u (i, false) = u (j, true) := by
        rw [key j true]
        refine Prod.ext hij ?_
        cases h : (u (i, false)).snd <;> cases h' : (u (j, false)).snd <;> simp_all
      have := u.injective h1
      simp at this
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  refine ⟨π, fun i => (u (i, false)).snd, Equiv.ext fun x => ?_⟩
  rw [signed_apply, key x.fst x.snd]
  rfl

/-- The signed permutation is determined by its permutation and its signs. -/
theorem signed_injective {π π' : Equiv.Perm (Fin n)} {ε ε' : Fin n → Bool}
    (h : signed π ε = signed π' ε') : π = π' ∧ ε = ε' := by
  have h0 := fun i => DFunLike.congr_fun h (i, false)
  simp only [signed_apply, Bool.false_xor, Prod.mk.injEq] at h0
  exact ⟨Equiv.ext fun i => (h0 i).1, funext fun i => (h0 i).2⟩

/-- **Pages 50–52.** `Aut((𝔹, σ))`, the commutant of `σ` in `𝔖_𝔹`, has order `2ⁿ n!`. -/
@[montpellier "76, 51"]
theorem card_centralizer :
    Nat.card (Subgroup.centralizer ({antipody n} : Set (Equiv.Perm (Fin n × Bool)))) =
      2 ^ n * n.factorial := by
  let f : Equiv.Perm (Fin n) × (Fin n → Bool) →
      Subgroup.centralizer ({antipody n} : Set (Equiv.Perm (Fin n × Bool))) :=
    fun p => ⟨signed p.fst p.snd,
      Subgroup.mem_centralizer_singleton_iff.mpr (signed_commute p.fst p.snd)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨π, ε⟩ ⟨π', ε'⟩ h
      obtain ⟨h1, h2⟩ := signed_injective (congrArg Subtype.val h)
      exact Prod.ext h1 h2
    · rintro ⟨u, hu⟩
      obtain ⟨π, ε, rfl⟩ := eq_signed (Subgroup.mem_centralizer_singleton_iff.mp hu)
      exact ⟨(π, ε), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, mul_comm]

/-- The sign change at the single coordinate `k`. -/
def flipAt (k : Fin n) : Equiv.Perm (Fin n × Bool) :=
  signed 1 fun i => decide (i = k)

/-- **Page 53.** The centre of `Aut((𝔹, σ))` is `{1, σ}`: an automorphism commuting with every
automorphism is the identity or the antipody. The page argues for `n ≥ 3` through the centre of
`𝔖_I`; the sign changes at one coordinate give it for every `n`. -/
@[montpellier "76, 53"]
theorem page53_center {z : Equiv.Perm (Fin n × Bool)} (hz : Commute z (antipody n))
    (hc : ∀ u, Commute u (antipody n) → Commute z u) : z = 1 ∨ z = antipody n := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hz
  have hπ : ∀ i, π i = i := by
    intro i
    have h := congrArg Prod.snd
      (apply_comm (hc (flipAt i) (signed_commute _ _)) (i, false))
    cases hε : ε i <;> simpa [flipAt, hε] using h
  have hε : ∀ i j, ε j = ε i := by
    intro i j
    have h := congrArg Prod.snd
      (apply_comm (hc (signed (Equiv.swap i j) fun _ => false) (signed_commute _ _)) (i, false))
    simpa [hπ] using h
  by_cases h0 : ∀ i, ε i = false
  · left
    refine Equiv.ext fun x => ?_
    simp [hπ, h0]
  · right
    obtain ⟨i, hi⟩ := not_forall.mp h0
    refine Equiv.ext fun x => ?_
    have : ε x.fst = true := by
      rw [hε i x.fst]
      simpa using hi
    simp [hπ, this]

/-- The antipody commutes with every automorphism of the maquette. -/
theorem antipody_commute (u : Equiv.Perm (Fin n × Bool)) (hu : Commute u (antipody n)) :
    Commute (antipody n) u :=
  hu.symm

/-- `u` sends the vertex `x` (a section of `𝔹` over `I`) to `x` if `s = false`, to `σ x = -x` if
`s = true`: the point of `x` over `i` goes to the point of `x`, or of `-x`, over its image. -/
def SendsTo (u : Equiv.Perm (Fin n × Bool)) (x : Fin n → Bool) (s : Bool) : Prop :=
  ∀ i, (u (i, x i)).snd = xor s (x (u (i, x i)).fst)

/-- **The Proposition of page 60.** For `n ≥ 3`, an automorphism `u` of the cube with
`u x = ± x` for every vertex `x` is the identity or the antipody. -/
@[montpellier "76, 60"]
theorem page60 (hn : 3 ≤ n) {u : Equiv.Perm (Fin n × Bool)} (hu : Commute u (antipody n))
    (h : ∀ x : Fin n → Bool, ∃ s, SendsTo u x s) : u = 1 ∨ u = antipody n := by
  obtain ⟨π, ε, rfl⟩ := eq_signed hu
  have hx : ∀ x : Fin n → Bool, ∃ s, ∀ i, xor (x i) (ε i) = xor s (x (π i)) := by
    intro x
    obtain ⟨s, hs⟩ := h x
    exact ⟨s, fun i => by simpa using hs i⟩
  obtain ⟨s₀, hs₀⟩ := hx fun _ => false
  have hε : ∀ i, ε i = s₀ := fun i => by simpa using hs₀ i
  have hπ : ∀ i, π i = i := by
    by_contra hne
    obtain ⟨i, hi⟩ := not_forall.mp hne
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({i, π i} : Finset (Fin n))) (t := Finset.univ)
      (lt_of_le_of_lt (Finset.card_le_two)
        (by simp only [Finset.card_univ, Fintype.card_fin]; omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    obtain ⟨s, hs⟩ := hx fun k => decide (k = π i)
    have h1 := hs i
    have h2 := hs m
    have hmπ : π m ≠ π i := fun e => hm.1 (π.injective e)
    simp only [hε, Ne.symm hi, decide_false, Bool.false_xor, decide_true, hm.2, hmπ] at h1 h2
    revert h1 h2
    cases s <;> cases s₀ <;> decide
  by_cases h0 : s₀ = false
  · left
    refine Equiv.ext fun x => ?_
    simp [hπ, hε, h0]
  · right
    refine Equiv.ext fun x => ?_
    simp [hπ, hε, Bool.eq_true_of_not_eq_false h0]

/-- The hypothesis `n ≥ 3` of page 60 is needed: on the square, the exchange of the two
coordinates sends every vertex to itself or its opposite, and is neither `1` nor `σ`. -/
@[montpellier "76, 60"]
theorem page60_two :
    Commute (signed (Equiv.swap (0 : Fin 2) 1) fun _ => false) (antipody 2) ∧
      (∀ x : Fin 2 → Bool, ∃ s, SendsTo (signed (Equiv.swap (0 : Fin 2) 1) fun _ => false) x s) ∧
      signed (Equiv.swap (0 : Fin 2) 1) (fun _ => false) ≠ 1 ∧
      signed (Equiv.swap (0 : Fin 2) 1) (fun _ => false) ≠ antipody 2 := by
  refine ⟨signed_commute _ _, ?_, fun h => ?_, fun h => ?_⟩
  · unfold SendsTo
    decide
  · have := DFunLike.congr_fun h (0, false)
    revert this
    decide
  · have := DFunLike.congr_fun h (0, false)
    revert this
    decide

/-- A complete flag of the cube on its maquette. A complete flag `F₀ ⊂ ⋯ ⊂ Fₙ = C` of faces is a
maximal chain `Jₙ ⊃ ⋯ ⊃ J₀ = ∅` of partial sections of `𝔹` over `I` (pages 49 and 52: the face
of `J` has dimension `n - card J`); it is recorded by the point `f k` added at step `k + 1`, so
that `J_k = f '' {k' | k' < k}`, and the points `f k` lie over pairwise distinct `i`. -/
def IsFlag (f : Fin n → Fin n × Bool) : Prop :=
  Function.Bijective fun k => (f k).fst

/-- The flag of page 52: the constant section of value `1` and its restrictions to the
intervals `[1, i]`. -/
def stdFlag (n : ℕ) : Fin n → Fin n × Bool := fun k => (k, true)

theorem isFlag_stdFlag : IsFlag (stdFlag n) :=
  Function.bijective_id

/-- **The Proposition of page 51.** `Aut(C)` is simply transitive on the complete flags: for two
flags `f`, `g` there is exactly one automorphism of the maquette sending `f` to `g`. -/
@[montpellier "76, 51"]
theorem page51 {f g : Fin n → Fin n × Bool} (hf : IsFlag f) (hg : IsFlag g) :
    ∃! u : Equiv.Perm (Fin n × Bool), Commute u (antipody n) ∧ ∀ k, u (f k) = g k := by
  let a := Equiv.ofBijective _ hf
  let b := Equiv.ofBijective _ hg
  have ha : ∀ k, a.symm (f k).fst = k := fun k => a.symm_apply_apply k
  refine ⟨signed (a.symm.trans b) fun i => xor (f (a.symm i)).snd (g (a.symm i)).snd,
    ⟨signed_commute _ _, fun k => ?_⟩, ?_⟩
  · refine Prod.ext ?_ ?_
    · change b (a.symm (f k).fst) = (g k).fst
      rw [ha]
      rfl
    · change xor (f k).snd (xor (f (a.symm (f k).fst)).snd (g (a.symm (f k).fst)).snd) =
        (g k).snd
      rw [ha, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · rintro v ⟨hv, hvk⟩
    obtain ⟨π, ε, rfl⟩ := eq_signed hv
    have h : ∀ i, signed π ε (f (a.symm i)) =
        signed (a.symm.trans b) (fun i => xor (f (a.symm i)).snd (g (a.symm i)).snd)
          (f (a.symm i)) := by
      intro i
      rw [hvk]
      refine Prod.ext ?_ ?_
      · change (g (a.symm i)).fst = b (a.symm (f (a.symm i)).fst)
        rw [ha]
        rfl
      · change (g (a.symm i)).snd = xor (f (a.symm i)).snd
          (xor (f (a.symm (f (a.symm i)).fst)).snd (g (a.symm (f (a.symm i)).fst)).snd)
        rw [ha, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    have hfa : ∀ i, (f (a.symm i)).fst = i := fun i => a.apply_symm_apply i
    have hπ : ∀ i, π i = (a.symm.trans b) i := by
      intro i
      have := congrArg Prod.fst (h i)
      simpa [hfa] using this
    have hε : ∀ i, ε i = xor (f (a.symm i)).snd (g (a.symm i)).snd := by
      intro i
      have := congrArg Prod.snd (h i)
      simp only [signed_apply, hfa] at this
      exact (Bool.xor_right_inj).mp this
    rw [Equiv.ext hπ, funext hε]

/-- **Page 51.** The cube has `2ⁿ n!` complete flags (« qui est aussi l'ordre de `Aut(C)` »). -/
@[montpellier "76, 51"]
theorem card_flags : Nat.card {f : Fin n → Fin n × Bool // IsFlag f} = 2 ^ n * n.factorial := by
  rw [← card_centralizer]
  let F : Subgroup.centralizer ({antipody n} : Set (Equiv.Perm (Fin n × Bool))) →
      {f : Fin n → Fin n × Bool // IsFlag f} := fun u =>
    ⟨fun k => (u : Equiv.Perm (Fin n × Bool)) (stdFlag n k), by
      obtain ⟨π, ε, h⟩ := eq_signed (Subgroup.mem_centralizer_singleton_iff.mp u.property)
      have : (fun k => ((u : Equiv.Perm (Fin n × Bool)) (stdFlag n k)).fst) = π := by
        funext k
        rw [h]
        rfl
      rw [IsFlag, this]
      exact π.bijective⟩
  have hF : Function.Bijective F := by
    constructor
    · intro u v huv
      have h := congrArg Subtype.val huv
      obtain ⟨w, -, hw⟩ := page51 (isFlag_stdFlag (n := n)) (F v).property
      have hu := hw u ⟨Subgroup.mem_centralizer_singleton_iff.mp u.property,
        fun k => congrFun h k⟩
      have hv := hw v ⟨Subgroup.mem_centralizer_singleton_iff.mp v.property, fun _ => rfl⟩
      exact Subtype.ext (hu.trans hv.symm)
    · intro g
      obtain ⟨w, ⟨hw, hwk⟩, -⟩ := page51 (isFlag_stdFlag (n := n)) g.property
      exact ⟨⟨w, Subgroup.mem_centralizer_singleton_iff.mpr hw⟩,
        Subtype.ext (funext hwk)⟩
  exact (Nat.card_congr (Equiv.ofBijective F hF)).symm

/-- **The Proposition of page 54.** The antipody `-id` of `ℝⁿ` preserves the orientation (has
positive determinant) if and only if `n` is even. -/
@[montpellier "76, 54"]
theorem page54 :
    0 < LinearMap.det (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) ↔ Even n := by
  rw [show (-LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) = (-1 : ℝ) • LinearMap.id by simp,
    LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow, h]
  · simp [h.neg_one_pow, Nat.not_even_iff_odd.mpr h]

end Grothendieck.Folder76Hyperoctahedral
