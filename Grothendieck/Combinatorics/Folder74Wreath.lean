/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib

/-!
# The group of a nine-set with a partition of type `(3, 3, 3)`

Tools for `Folder74Exchanges` (folder 74, pages 52 and 57); no statement of this file is on the
pages. The nine-set is `Fin 3 × Fin 3`, the parts are the fibres of the first projection.

* `el π g` permutes the parts by `π` and the fibres by the `g i`; `W` is the group of the `el π g`.
* `swf a f`, the *exchange*: identity on the part `a`, and `f`, `f⁻¹` between the two others.
  `closure_swf`: the exchanges generate the subgroup `Wev` of the `el π g` for which the product of
  the signatures of the `g i` is `1`; `relIndex_Wev`: it is of index 2 in `W`.
* `Wcyc`: the permutations that respect a circular order on each part and on the set of the parts;
  `card_Wcyc`: it is of order 81; `normalizes_iff`, `card_Wnor`: its normaliser in `W`
  is `Wnor`, of order 324.
* `W0`: the elements of `W` that fix the points of one part; `card_W0`: it is of order 72.
-/

@[expose] public section

namespace Grothendieck.Folder74Wreath

open Function Equiv

/-- The permutation `(i, j) ↦ (π i, g i j)`. -/
def el (π : Perm (Fin 3)) (g : Fin 3 → Perm (Fin 3)) : Perm (Fin 3 × Fin 3) :=
  Equiv.prodShear π g

lemma el_apply (π : Perm (Fin 3)) (g : Fin 3 → Perm (Fin 3)) (p : Fin 3 × Fin 3) :
    el π g p = (π p.1, g p.1 p.2) := rfl

lemma el_mul (π ρ : Perm (Fin 3)) (g h : Fin 3 → Perm (Fin 3)) :
    el π g * el ρ h = el (π * ρ) fun i => g (ρ i) * h i :=
  Equiv.ext fun _ => rfl

lemma inv_app {α : Type*} (π : Perm α) (i : α) : π⁻¹ (π i) = i := π.symm_apply_apply i

lemma app_inv {α : Type*} (π : Perm α) (i : α) : π (π⁻¹ i) = i := π.apply_symm_apply i

lemma el_one : el 1 1 = 1 := rfl

lemma el_inv (π : Perm (Fin 3)) (g : Fin 3 → Perm (Fin 3)) :
    (el π g)⁻¹ = el π⁻¹ fun i => (g (π⁻¹ i))⁻¹ := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [el_mul, inv_mul_cancel, ← el_one]
  congr 1
  funext i
  rw [inv_app, inv_mul_cancel]
  rfl

lemma el_inj {π ρ : Perm (Fin 3)} {g h : Fin 3 → Perm (Fin 3)} (e : el π g = el ρ h) :
    π = ρ ∧ g = h := by
  have e' (i j : Fin 3) : (π i, g i j) = (ρ i, h i j) := congrArg (fun s => s (i, j)) e
  exact ⟨Equiv.ext fun i => congrArg Prod.fst (e' i 0),
    funext fun i => Equiv.ext fun j => congrArg Prod.snd (e' i j)⟩

/-- The permutations of `Fin 3 × Fin 3` that respect the partition. -/
def W : Subgroup (Perm (Fin 3 × Fin 3)) where
  carrier := {σ | ∃ π g, σ = el π g}
  mul_mem' := by
    rintro _ _ ⟨π, g, rfl⟩ ⟨ρ, h, rfl⟩
    exact ⟨_, _, el_mul _ _ _ _⟩
  one_mem' := ⟨1, 1, rfl⟩
  inv_mem' := by
    rintro _ ⟨π, g, rfl⟩
    exact ⟨_, _, el_inv _ _⟩

/-- The elements of `W` such that the product of the signatures of the bijections between the
fibres is `1`, the fibres being all identified with `Fin 3`. -/
def Wev : Subgroup (Perm (Fin 3 × Fin 3)) where
  carrier := {σ | ∃ π g, σ = el π g ∧ ∏ i, Perm.sign (g i) = 1}
  mul_mem' := by
    rintro _ _ ⟨π, g, rfl, hg⟩ ⟨ρ, h, rfl, hh⟩
    refine ⟨_, _, el_mul _ _ _ _, ?_⟩
    simp only [map_mul, Finset.prod_mul_distrib, hh, mul_one]
    rw [Equiv.prod_comp ρ fun i => Perm.sign (g i), hg]
  one_mem' := ⟨1, 1, rfl, by simp⟩
  inv_mem' := by
    rintro _ ⟨π, g, rfl, hg⟩
    refine ⟨_, _, el_inv _ _, ?_⟩
    simp only [map_inv, Finset.prod_inv_distrib]
    rw [Equiv.prod_comp π⁻¹ fun i => Perm.sign (g i), hg, inv_one]

lemma el_mem_Wev {π : Perm (Fin 3)} {g : Fin 3 → Perm (Fin 3)} :
    el π g ∈ Wev ↔ ∏ i, Perm.sign (g i) = 1 := by
  refine ⟨fun ⟨ρ, h, e, hh⟩ => ?_, fun h => ⟨π, g, rfl, h⟩⟩
  rw [(el_inj e).2, hh]

lemma Wev_le : Wev ≤ W := fun _ ⟨π, g, e, _⟩ => ⟨π, g, e⟩

/-- The transposition of the points of the part `0`. -/
def odd0 : Perm (Fin 3 × Fin 3) := el 1 ![swap 0 1, 1, 1]

lemma odd0_mem : odd0 ∈ W := ⟨_, _, rfl⟩

lemma prod_odd0 : ∏ i, Perm.sign ((![swap 0 1, 1, 1] : Fin 3 → Perm (Fin 3)) i) = -1 := by
  decide

lemma odd0_not_mem : odd0 ∉ Wev := fun h => by
  have h := el_mem_Wev.1 h
  rw [prod_odd0] at h
  exact absurd h (by decide)

/-- `Wev` is of index 2 in `W`. -/
theorem relIndex_Wev : Wev.relIndex W = 2 := by
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff]
  refine ⟨⟨odd0, odd0_mem⟩, ?_⟩
  rintro ⟨_, π, g, rfl⟩
  change Xor (el π g * odd0 ∈ Wev) (el π g ∈ Wev)
  rw [odd0, el_mul, el_mem_Wev, el_mem_Wev]
  simp only [map_mul, Finset.prod_mul_distrib, prod_odd0, Perm.one_apply]
  rcases Int.units_eq_one_or (∏ i, Perm.sign (g i)) with h | h <;> rw [h]
  · exact Or.inr ⟨rfl, by decide⟩
  · exact Or.inl ⟨rfl, by decide⟩

/-! ## The exchanges -/

/-- The exchange of the parts `a + 1` and `a + 2` by `f` and `f⁻¹`, identity on the part `a`. -/
def swf (a : Fin 3) (f : Perm (Fin 3)) : Perm (Fin 3 × Fin 3) :=
  el (swap (a + 1) (a + 2)) fun i => if i = a then 1 else if i = a + 1 then f else f⁻¹

/-- The identity on the parts and on the part `a`; `x⁻¹` and `x` on the two other parts. -/
def dg (a : Fin 3) (x : Perm (Fin 3)) : Perm (Fin 3 × Fin 3) :=
  el 1 fun i => if i = a then 1 else if i = a + 1 then x⁻¹ else x

lemma swf_mul (a : Fin 3) (f : Perm (Fin 3)) : swf a f * swf a 1 = dg a f := by
  rw [swf, swf, el_mul, dg, swap_mul_self]
  congr 1
  funext i
  fin_cases a <;> fin_cases i <;> rfl

lemma swf_mem (a : Fin 3) (f : Perm (Fin 3)) : swf a f ∈ Wev := by
  rw [swf, el_mem_Wev]
  have key (x : ℤˣ) : x * x = 1 := Int.units_mul_self x
  fin_cases a <;> simp [Fin.prod_univ_three, Perm.sign_inv, key]

/-- The group generated by the exchanges. -/
def Ex : Subgroup (Perm (Fin 3 × Fin 3)) := Subgroup.closure {s | ∃ a f, s = swf a f}

lemma swf_mem_Ex (a : Fin 3) (f : Perm (Fin 3)) : swf a f ∈ Ex :=
  Subgroup.subset_closure ⟨a, f, rfl⟩

lemma dg_mem_Ex (a : Fin 3) (x : Perm (Fin 3)) : dg a x ∈ Ex :=
  swf_mul a x ▸ mul_mem (swf_mem_Ex _ _) (swf_mem_Ex _ _)

lemma comm3 : ∀ c : Perm (Fin 3), Perm.sign c = 1 → ∃ x y, c = x * y * (y * x)⁻¹ := by
  decide

lemma last_mem_Ex {c : Perm (Fin 3)} (hc : Perm.sign c = 1) : el 1 ![1, 1, c] ∈ Ex := by
  obtain ⟨x, y, rfl⟩ := comm3 c hc
  have e : el 1 ![1, 1, x * y * (y * x)⁻¹] = dg 0 x * dg 0 y * dg 0 (y * x)⁻¹ := by
    rw [dg, dg, dg, el_mul, el_mul]
    congr 1
    funext i
    fin_cases i
    · rfl
    · change (1 : Perm (Fin 3)) = x⁻¹ * y⁻¹ * (y * x)⁻¹⁻¹
      group
    · rfl
  rw [e]
  exact mul_mem (mul_mem (dg_mem_Ex _ _) (dg_mem_Ex _ _)) (dg_mem_Ex _ _)

lemma el_one_mem_Ex {h : Fin 3 → Perm (Fin 3)} (hh : ∏ i, Perm.sign (h i) = 1) :
    el 1 h ∈ Ex := by
  have hs : Perm.sign (h 2 * h 0 * h 1) = 1 := by
    rw [Fin.prod_univ_three] at hh
    rw [map_mul, map_mul, ← hh]
    ac_rfl
  have e : el 1 h * dg 1 (h 0)⁻¹⁻¹⁻¹ * dg 0 (h 1) = el 1 ![1, 1, h 2 * h 0 * h 1] := by
    rw [dg, dg, el_mul, el_mul]
    congr 1
    funext i
    fin_cases i
    · change h 0 * (h 0)⁻¹⁻¹⁻¹ * 1 = 1
      group
    · change h 1 * 1 * (h 1)⁻¹ = 1
      group
    · change h 2 * (h 0)⁻¹⁻¹⁻¹⁻¹ * h 1 = h 2 * h 0 * h 1
      group
  have h1 := last_mem_Ex hs
  rw [← e] at h1
  exact (Subgroup.mul_mem_cancel_right _ (dg_mem_Ex _ _)).1
    ((Subgroup.mul_mem_cancel_right _ (dg_mem_Ex _ _)).1 h1)

lemma perm3_words : ∀ π : Perm (Fin 3), π = 1 ∨ (∃ a : Fin 3, π = swap (a + 1) (a + 2)) ∨
    ∃ a b : Fin 3, π = swap (a + 1) (a + 2) * swap (b + 1) (b + 2) := by
  decide

lemma exists_el_mem_Ex (π : Perm (Fin 3)) : ∃ g, el π g ∈ Ex := by
  rcases perm3_words π with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨1, one_mem _⟩
  · exact ⟨_, swf_mem_Ex a 1⟩
  · have h := mul_mem (swf_mem_Ex a 1) (swf_mem_Ex b 1)
    rw [swf, swf, el_mul] at h
    exact ⟨_, h⟩

/-- The exchanges generate `Wev`. -/
theorem closure_swf : Ex = Wev := by
  have h1 : Ex ≤ Wev := by
    rw [Ex, Subgroup.closure_le]
    rintro _ ⟨a, f, rfl⟩
    exact swf_mem a f
  refine le_antisymm h1 ?_
  rintro _ ⟨π, g, rfl, hg⟩
  obtain ⟨g', hg'⟩ := exists_el_mem_Ex π
  have e : el π g = el π g' * el 1 fun i => (g' i)⁻¹ * g i := by
    rw [el_mul, mul_one]
    congr 1
    funext i
    exact (mul_inv_cancel_left _ _).symm
  rw [e]
  refine mul_mem hg' (el_one_mem_Ex ?_)
  have h2 := el_mem_Wev.1 (h1 hg')
  simp only [map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h2, hg, inv_one,
    one_mul]

/-! ## Orders -/

lemma card_perm3 : Nat.card (Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card (α := Perm (Fin 3)), Fintype.card_perm, Fintype.card_fin]
  rfl

/-- `W` is of order `1296`. -/
theorem card_W : Nat.card W = 1296 := by
  have hb : Bijective fun x : Perm (Fin 3) × (Fin 3 → Perm (Fin 3)) =>
      (⟨el x.1 x.2, _, _, rfl⟩ : W) :=
    ⟨fun x y e => Prod.ext (el_inj (congrArg Subtype.val e)).1 (el_inj (congrArg Subtype.val e)).2,
      fun ⟨_, π, g, e⟩ => ⟨(π, g), Subtype.ext e.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_prod, Nat.card_fun, card_perm3,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- `Wev` is of order `648`. -/
theorem card_Wev : Nat.card Wev = 648 := by
  have h := Subgroup.relIndex_mul_card Wev W
  have h' := Subgroup.card_mul_index (Wev.subgroupOf W)
  rw [card_W, Nat.card_congr (Subgroup.subgroupOfEquivOfLe Wev_le).toEquiv] at h'
  have h2 : (Wev.subgroupOf W).index = 2 := relIndex_Wev
  rw [h2] at h'
  omega

/-- The elements of `W` that are the identity on the part `0`. -/
def W0 : Subgroup (Perm (Fin 3 × Fin 3)) where
  carrier := {σ | σ ∈ W ∧ ∀ j, σ (0, j) = (0, j)}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun j => by rw [Perm.mul_apply, hb.2, ha.2]⟩
  one_mem' := ⟨one_mem _, fun _ => rfl⟩
  inv_mem' ha := ⟨inv_mem ha.1, fun j => Perm.inv_eq_iff_eq.2 (ha.2 j).symm⟩

lemma stab0 : ∀ π : Perm (Fin 3), π 0 = 0 ↔ ∃ b : Bool, π = if b then swap 1 2 else 1 := by
  decide

/-- `W0` is of order `72`. -/
theorem card_W0 : Nat.card W0 = 72 := by
  let F : Bool × Perm (Fin 3) × Perm (Fin 3) → W0 := fun x =>
    ⟨el (if x.1 then swap 1 2 else 1) ![1, x.2.1, x.2.2], ⟨_, _, rfl⟩, fun j =>
      Prod.ext ((stab0 _).2 ⟨x.1, rfl⟩) rfl⟩
  have hb : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨b, g, h⟩ ⟨b', g', h'⟩ e
      obtain ⟨e1, e2⟩ := el_inj (congrArg Subtype.val e)
      have e3 : g = g' := congrFun e2 1
      have e4 : h = h' := congrFun e2 2
      have e5 : b = b' := by
        clear e2 e3 e4 e
        change (if b then swap 1 2 else 1 : Perm (Fin 3)) = if b' then swap 1 2 else 1 at e1
        revert e1
        revert b b'
        decide
      rw [e3, e4, e5]
    · rintro ⟨_, ⟨π, g, rfl⟩, h⟩
      obtain ⟨b, hb⟩ := (stab0 π).1 (congrArg Prod.fst (h 0))
      refine ⟨(b, g 1, g 2), Subtype.ext ?_⟩
      change el (if b then swap 1 2 else 1) ![1, g 1, g 2] = el π g
      rw [← hb]
      congr 1
      funext i
      fin_cases i
      · exact (Equiv.ext fun j => congrArg Prod.snd (h j)).symm
      · rfl
      · rfl
  rw [← Nat.card_congr (Equiv.ofBijective F hb), Nat.card_prod, Nat.card_prod, card_perm3,
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ## Circular orders -/

/-- The rotation of all the parts, `(i, j) ↦ (i, j + 1)`. -/
def rt : Perm (Fin 3 × Fin 3) := el 1 fun _ => finRotate 3

/-- The permutations that respect the circular orders of the parts and that of the set of the
parts. -/
def Wcyc : Subgroup (Perm (Fin 3 × Fin 3)) where
  carrier := {σ | ∃ π g, σ = el π g ∧ Commute π (finRotate 3) ∧ ∀ i, Commute (g i) (finRotate 3)}
  mul_mem' := by
    rintro _ _ ⟨π, g, rfl, hπ, hg⟩ ⟨ρ, h, rfl, hρ, hh⟩
    exact ⟨_, _, el_mul _ _ _ _, hπ.mul_left hρ, fun i => (hg _).mul_left (hh i)⟩
  one_mem' := ⟨1, 1, rfl, Commute.one_left _, fun _ => Commute.one_left _⟩
  inv_mem' := by
    rintro _ ⟨π, g, rfl, hπ, hg⟩
    exact ⟨_, _, el_inv _ _, hπ.inv_left, fun i => (hg _).inv_left⟩

lemma el_mem_Wcyc {π : Perm (Fin 3)} {g : Fin 3 → Perm (Fin 3)} : el π g ∈ Wcyc ↔
    Commute π (finRotate 3) ∧ ∀ i, Commute (g i) (finRotate 3) := by
  refine ⟨fun ⟨ρ, h, e, hh⟩ => ?_, fun h => ⟨π, g, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := el_inj e
  exact hh

lemma comm_rot : ∀ π : Perm (Fin 3), Commute π (finRotate 3) ↔ ∃ k : Fin 3,
    π = finRotate 3 ^ (k : ℕ) := by
  unfold Commute SemiconjBy
  decide

lemma rot_inj : ∀ k l : Fin 3, finRotate 3 ^ (k : ℕ) = finRotate 3 ^ (l : ℕ) → k = l := by
  decide

/-- `Wcyc` is of order `81`. -/
theorem card_Wcyc : Nat.card Wcyc = 81 := by
  let F : Fin 3 × (Fin 3 → Fin 3) → Wcyc := fun x =>
    ⟨el (finRotate 3 ^ (x.1 : ℕ)) fun i => finRotate 3 ^ (x.2 i : ℕ),
      el_mem_Wcyc.2 ⟨(comm_rot _).2 ⟨_, rfl⟩, fun i => (comm_rot _).2 ⟨_, rfl⟩⟩⟩
  have hb : Bijective F := by
    refine ⟨fun x y e => ?_, ?_⟩
    · have e0 : el (finRotate 3 ^ (x.1 : ℕ)) (fun i => finRotate 3 ^ (x.2 i : ℕ)) =
        el (finRotate 3 ^ (y.1 : ℕ)) fun i => finRotate 3 ^ (y.2 i : ℕ) := congrArg Subtype.val e
      obtain ⟨e1, e2⟩ := el_inj e0
      exact Prod.ext (rot_inj _ _ e1) (funext fun i => rot_inj _ _ (congrFun e2 i))
    · rintro ⟨_, π, g, rfl, h1, h2⟩
      obtain ⟨k, rfl⟩ := (comm_rot π).1 h1
      choose t ht using fun i => (comm_rot (g i)).1 (h2 i)
      refine ⟨(k, t), Subtype.ext ?_⟩
      change el (finRotate 3 ^ (k : ℕ)) (fun i => finRotate 3 ^ (t i : ℕ)) = el _ _
      congr 1
      funext i
      exact (ht i).symm
  rw [← Nat.card_congr (Equiv.ofBijective F hb), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- The elements `el π g` of `W` whose bijections `g i` all respect, or all reverse, the circular
orders. -/
def Wnor : Subgroup (Perm (Fin 3 × Fin 3)) where
  carrier := {σ | ∃ π g, σ = el π g ∧ ∀ i j, Perm.sign (g i) = Perm.sign (g j)}
  mul_mem' := by
    rintro _ _ ⟨π, g, rfl, hg⟩ ⟨ρ, h, rfl, hh⟩
    exact ⟨_, _, el_mul _ _ _ _, fun i j => by rw [map_mul, map_mul, hg _ (ρ j), hh i j]⟩
  one_mem' := ⟨1, 1, rfl, fun _ _ => rfl⟩
  inv_mem' := by
    rintro _ ⟨π, g, rfl, hg⟩
    exact ⟨_, _, el_inv _ _, fun i j => by rw [map_inv, map_inv, hg _ (π⁻¹ j)]⟩

lemma comm_iff_sign : ∀ x : Perm (Fin 3), Commute x (finRotate 3) ↔ Perm.sign x = 1 := by
  unfold Commute SemiconjBy
  decide

lemma mem_Wcyc_iff {π : Perm (Fin 3)} {g : Fin 3 → Perm (Fin 3)} : el π g ∈ Wcyc ↔
    Perm.sign π = 1 ∧ ∀ i, Perm.sign (g i) = 1 := by
  rw [el_mem_Wcyc, comm_iff_sign]
  exact and_congr_right fun _ => forall_congr' fun i => comm_iff_sign _

/-- The rotation of the set of the parts. -/
def rp : Perm (Fin 3 × Fin 3) := el (finRotate 3) 1

lemma sign_rot : Perm.sign (finRotate 3) = 1 := by decide

lemma trans_rot : ∀ i j : Fin 3, ∃ k : Fin 3, (finRotate 3 ^ (k : ℕ)) i = j := by decide

/-- An element of `W` normalises `Wcyc` if and only if it is in `Wnor`. -/
theorem normalizes_iff {σ : Perm (Fin 3 × Fin 3)} (hσ : σ ∈ W) :
    (∀ q ∈ Wcyc, σ * q * σ⁻¹ ∈ Wcyc) ↔ σ ∈ Wnor := by
  obtain ⟨π, g, rfl⟩ := hσ
  have conj (ρ : Perm (Fin 3)) (h : Fin 3 → Perm (Fin 3)) : el π g * el ρ h * (el π g)⁻¹ =
      el (π * ρ * π⁻¹) fun i => g (ρ (π⁻¹ i)) * h (π⁻¹ i) * (g (π⁻¹ i))⁻¹ := by
    rw [el_inv, el_mul, el_mul]
  constructor
  · intro H
    refine ⟨π, g, rfl, ?_⟩
    have h1 (i : Fin 3) : Perm.sign (g (finRotate 3 i)) = Perm.sign (g i) := by
      have h2 := H (el (finRotate 3) 1) (mem_Wcyc_iff.2 ⟨sign_rot, fun _ => rfl⟩)
      rw [conj, mem_Wcyc_iff] at h2
      have h3 := h2.2 (π i)
      rw [inv_app, Pi.one_apply, mul_one, map_mul, map_inv, mul_inv_eq_one] at h3
      exact h3
    have h4 : Perm.sign (g 1) = Perm.sign (g 0) := h1 0
    have h5 : Perm.sign (g 2) = Perm.sign (g 1) := h1 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h4, h5]
  · rintro ⟨π', g', e, hg⟩ _ ⟨ρ, h, rfl, hh⟩
    obtain ⟨rfl, rfl⟩ := el_inj e
    have hh := mem_Wcyc_iff.1 (el_mem_Wcyc.2 hh)
    rw [conj, mem_Wcyc_iff]
    refine ⟨?_, fun i => ?_⟩
    · rw [map_mul, map_mul, hh.1, mul_one, map_inv, mul_inv_cancel]
    · rw [map_mul, map_mul, hh.2, mul_one, map_inv, hg _ (π⁻¹ i), mul_inv_cancel]

lemma sign_param : ∀ x : Perm (Fin 3), ∃ k : Fin 3, x = finRotate 3 ^ (k : ℕ) *
    (if Perm.sign x = 1 then 1 else swap 1 2) := by
  decide

lemma sign_param' : ∀ (b : Bool) (k : Fin 3), Perm.sign (finRotate 3 ^ (k : ℕ) *
    (if b then 1 else swap 1 2 : Perm (Fin 3))) = if b then 1 else -1 := by
  decide

/-- `Wnor` is of order `324`. -/
theorem card_Wnor : Nat.card Wnor = 324 := by
  let F : Perm (Fin 3) × Bool × (Fin 3 → Fin 3) → Wnor := fun x =>
    ⟨el x.1 fun i => finRotate 3 ^ (x.2.2 i : ℕ) * (if x.2.1 then 1 else swap 1 2),
      _, _, rfl, fun i j => by rw [sign_param', sign_param']⟩
  have hb : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨π, b, t⟩ ⟨π', b', t'⟩ e
      have e0 : el π (fun i => finRotate 3 ^ (t i : ℕ) * (if b then 1 else swap 1 2)) =
        el π' fun i => finRotate 3 ^ (t' i : ℕ) * (if b' then 1 else swap 1 2) :=
          congrArg Subtype.val e
      obtain ⟨e1, e2⟩ := el_inj e0
      have e3 : b = b' := by
        have h := congrArg Perm.sign (congrFun e2 0)
        change Perm.sign (finRotate 3 ^ (t 0 : ℕ) * (if b then 1 else swap 1 2)) =
          Perm.sign (finRotate 3 ^ (t' 0 : ℕ) * (if b' then 1 else swap 1 2)) at h
        rw [sign_param', sign_param'] at h
        clear e0 e1 e2 e
        revert h
        revert b b'
        decide
      have e1 : π = π' := e1
      subst e1 e3
      refine Prod.ext rfl (Prod.ext rfl (funext fun i => rot_inj _ _ ?_))
      exact mul_right_cancel (congrFun e2 i)
    · rintro ⟨_, π, g, rfl, h⟩
      choose t ht using fun i => sign_param (g i)
      refine ⟨(π, decide (Perm.sign (g 0) = 1), t), Subtype.ext ?_⟩
      change el π (fun i => finRotate 3 ^ (t i : ℕ) *
        (if decide (Perm.sign (g 0) = 1) = true then 1 else swap 1 2)) = el π g
      congr 1
      funext i
      simp only [decide_eq_true_eq]
      rw [← h i 0]
      exact (ht i).symm
  rw [← Nat.card_congr (Equiv.ofBijective F hb), Nat.card_prod, Nat.card_prod, Nat.card_fun,
    card_perm3, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

/-! ## The subgroup that keeps each part -/

/-- The elements of `Wcyc` that keep each part. -/
def Wbase : Subgroup (Perm (Fin 3 × Fin 3)) where
  carrier := {σ | σ ∈ Wcyc ∧ ∀ p, (σ p).1 = p.1}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun p => by rw [Perm.mul_apply, ha.2, hb.2]⟩
  one_mem' := ⟨one_mem _, fun _ => rfl⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, fun p => by
    have h := ha.2 (a⁻¹ p)
    rw [app_inv] at h
    exact h.symm⟩

lemma rot_comm : ∀ x y : Perm (Fin 3), Perm.sign x = 1 → Perm.sign y = 1 → x * y = y * x := by
  decide

lemma not_diag : ∀ π : Perm (Fin 3), Perm.sign π = 1 → π ≠ 1 → ∃ i, π i ≠ i ∧ π (π i) ≠ i ∧
    π (π (π i)) = i := by
  decide

/-- The subgroup `Wbase` is determined by `Wcyc` as a group: it is formed of the elements that
commute with their conjugates. -/
theorem mem_Wbase_iff {x : Perm (Fin 3 × Fin 3)} (hx : x ∈ Wcyc) :
    x ∈ Wbase ↔ ∀ q ∈ Wcyc, Commute x (q * x * q⁻¹) := by
  obtain ⟨π, g, rfl, h⟩ := hx
  have hg := mem_Wcyc_iff.1 (el_mem_Wcyc.2 h)
  constructor
  · rintro ⟨-, h1⟩ _ ⟨ρ, k, rfl, hk⟩
    have hk := mem_Wcyc_iff.1 (el_mem_Wcyc.2 hk)
    obtain rfl : π = 1 := Equiv.ext fun i => h1 (i, 0)
    rw [el_inv, el_mul, el_mul]
    change _ * _ = _ * _
    rw [el_mul, el_mul]
    simp only [mul_one, Perm.one_apply, mul_inv_cancel]
    congr 1
    funext i
    refine rot_comm _ _ (hg.2 i) ?_
    rw [map_mul, map_mul, hk.2, hg.2, map_inv, hk.2]
    rfl
  · intro H
    refine ⟨el_mem_Wcyc.2 h, fun p => ?_⟩
    by_contra hp
    obtain ⟨i, h1, h2, h3⟩ := not_diag π hg.1 fun e => hp (by rw [e, el_apply]; rfl)
    -- conjugate by the rotation of the part `i` only
    let k : Fin 3 → Perm (Fin 3) := fun j => if j = i then finRotate 3 else 1
    have hk : el 1 k ∈ Wcyc := mem_Wcyc_iff.2 ⟨rfl, fun j => by
      by_cases hj : j = i
      · rw [show k j = finRotate 3 from ite_eq_left hj, sign_rot]
      · rw [show k j = 1 from ite_eq_right hj, map_one]⟩
    have e := H _ hk
    rw [el_inv, el_mul, el_mul] at e
    have e : _ * _ = _ * _ := e
    rw [el_mul, el_mul] at e
    have e' := congrFun (el_inj e).2 i
    simp only [mul_one, one_mul, Perm.one_apply, inv_one] at e'
    have k1 : k i = finRotate 3 := ite_eq_left rfl
    have k2 : k (π i) = 1 := ite_eq_right h1
    have k3 : k (π (π i)) = 1 := ite_eq_right h2
    rw [k1, k2, k3, one_mul, one_mul, inv_one, mul_one] at e'
    -- `g (π i) * g i * r⁻¹ = g (π i) * g i`
    rw [← mul_assoc, mul_eq_left, inv_eq_one] at e'
    exact absurd e' (by decide)

end Grothendieck.Folder74Wreath
