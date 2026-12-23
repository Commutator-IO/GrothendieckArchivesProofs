/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Transitive
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Index
import Grothendieck.Attr

/-!
# Folder 74
-/

@[expose] public section

namespace Grothendieck.Folder74Orders

open Function Grothendieck.Folder74

/-! ## `c = 2`: the group of the duad graph is `𝔖₆` -/

/-- The elements `i < j` of the duad `v = {i, j}`. -/
def p₁ (v : Fin 15) : Fin 6 := ⟨(dp v).1 % 6, Nat.mod_lt _ (by decide)⟩

/-- The larger element of the duad `v`. -/
def p₂ (v : Fin 15) : Fin 6 := ⟨(dp v).2 % 6, Nat.mod_lt _ (by decide)⟩

/-- The number of the duad `{i, j}`. -/
def ix (i j : Fin 6) : Fin 15 :=
  ((List.finRange 15).find? fun v => (p₁ v == i && p₂ v == j) || (p₁ v == j && p₂ v == i)).getD 0

theorem p_ne : ∀ v, p₁ v ≠ p₂ v := by
  decide +kernel

theorem ix_p : ∀ v, ix (p₁ v) (p₂ v) = v := by
  decide +kernel

theorem ix_comm : ∀ i j, ix i j = ix j i := by
  decide +kernel

theorem p_ix : ∀ i j, i ≠ j →
    p₁ (ix i j) = i ∧ p₂ (ix i j) = j ∨ p₁ (ix i j) = j ∧ p₂ (ix i j) = i := by
  decide +kernel

theorem dadj_iff : ∀ u v, dadj u v = true ↔
    p₁ u ≠ p₁ v ∧ p₁ u ≠ p₂ v ∧ p₂ u ≠ p₁ v ∧ p₂ u ≠ p₂ v := by
  decide +kernel

/-- The action of a permutation of the six letters on the duads. -/
def act (π : Equiv.Perm (Fin 6)) (v : Fin 15) : Fin 15 := ix (π (p₁ v)) (π (p₂ v))

theorem act_ix (π : Equiv.Perm (Fin 6)) {i j : Fin 6} (h : i ≠ j) :
    act π (ix i j) = ix (π i) (π j) := by
  rcases p_ix i j h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [act, h1, h2]
  · rw [act, h1, h2, ix_comm]

theorem act_mul (π ρ : Equiv.Perm (Fin 6)) (v : Fin 15) : act (π * ρ) v = act π (act ρ v) := by
  change _ = act π (ix (ρ (p₁ v)) (ρ (p₂ v)))
  rw [act_ix π (ρ.injective.ne (p_ne v))]
  rfl

theorem act_one (v : Fin 15) : act 1 v = v := ix_p v

theorem act_adj (π : Equiv.Perm (Fin 6)) (u v : Fin 15) :
    dadj (act π u) (act π v) = true ↔ dadj u v = true := by
  rw [dadj_iff, dadj_iff, act, act]
  have e : ∀ {i j : Fin 6}, π i ≠ π j ↔ i ≠ j := π.injective.ne_iff
  rcases p_ix _ _ (π.injective.ne (p_ne u)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases p_ix _ _ (π.injective.ne (p_ne v)) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4, e, e, e, e] <;> tauto

/-- The permutations of the six letters as automorphisms of the duad graph. -/
def Φ : Equiv.Perm (Fin 6) →* (duad ≃g duad) where
  toFun π :=
    { toFun := act π
      invFun := act π⁻¹
      left_inv := fun v => by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := fun v => by rw [← act_mul, mul_inv_cancel, act_one]
      map_rel_iff' := fun {a b} => act_adj π a b }
  map_one' := RelIso.ext act_one
  map_mul' π ρ := RelIso.ext (act_mul π ρ)

theorem Φ_apply (π : Equiv.Perm (Fin 6)) (v : Fin 15) : Φ π v = act π v := rfl

/-- The five duads containing the letter `i`. -/
def star (i : Fin 6) : Finset (Fin 15) := Finset.univ.filter fun v => p₁ v = i ∨ p₂ v = i

theorem star_disc : ∀ i, star i ∈ disc5 := by
  decide +kernel

theorem star_inj : Injective star := by
  decide +kernel

theorem star_inter : ∀ i j, i ≠ j → ∀ v, v ∈ star i → v ∈ star j → v = ix i j := by
  decide +kernel

theorem mem_star : ∀ v, v ∈ star (p₁ v) ∧ v ∈ star (p₂ v) := by
  decide +kernel

/-- The discrete `5`-sets are the six sets of duads containing a given letter (p. 59). -/
theorem disc5_eq {S : Finset (Fin 15)} (hS : S ∈ disc5) : ∃ i, S = star i := by
  have hsub : Finset.univ.image star ⊆ disc5 := by
    intro T hT
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hT
    exact star_disc i
  have e := Finset.eq_of_subset_of_card_le hsub (by
    rw [page59.1, Finset.card_image_of_injective _ star_inj, Finset.card_univ, Fintype.card_fin])
  rw [← e] at hS
  obtain ⟨i, -, h⟩ := Finset.mem_image.1 hS
  exact ⟨i, h.symm⟩

theorem image_disc5 (g : duad ≃g duad) {S : Finset (Fin 15)} (hS : S ∈ disc5) :
    S.image g ∈ disc5 := by
  rw [disc5, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
  refine ⟨⟨Finset.subset_univ _, by
    rw [Finset.card_image_of_injective _ g.injective, hS.1.2]⟩, ?_⟩
  simp only [Finset.forall_mem_image]
  intro x hx y hy
  rw [Bool.eq_false_iff]
  exact fun h => Bool.eq_false_iff.1 (hS.2 x hx y hy) (g.map_adj_iff.1 h)

theorem Φ_injective : Injective Φ := by
  rw [injective_iff_map_eq_one]
  intro π h
  have hv : ∀ v, act π v = v := fun v => DFunLike.congr_fun h v
  have key : ∀ i j, i ≠ j → π i = i ∨ π i = j := by
    intro i j hij
    have e := hv (ix i j)
    rw [act_ix π hij] at e
    rcases p_ix i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases p_ix _ _ (π.injective.ne hij) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [e] at h3 h4
    · exact Or.inl (h3.symm.trans h1)
    · exact Or.inr (h4.symm.trans h2)
    · exact Or.inr (h3.symm.trans h1)
    · exact Or.inl (h4.symm.trans h2)
  have ex : ∀ i : Fin 6, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  refine Equiv.ext fun i => ?_
  obtain ⟨j, k, hij, hik, hjk⟩ := ex i
  rcases key i j hij with e | e
  · exact e
  · exact (key i k hik).resolve_right fun e' => hjk (e.symm.trans e')

theorem Φ_surjective : Surjective Φ := by
  intro g
  choose f hf using fun i => disc5_eq (image_disc5 g (star_disc i))
  have hinj : Injective f := fun i j h =>
    star_inj (Finset.image_injective g.injective ((hf i).trans ((congrArg star h).trans
      (hf j).symm)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), RelIso.ext fun v => ?_⟩
  have h1 : g v ∈ star (f (p₁ v)) := hf _ ▸ Finset.mem_image_of_mem g (mem_star v).1
  have h2 : g v ∈ star (f (p₂ v)) := hf _ ▸ Finset.mem_image_of_mem g (mem_star v).2
  exact (star_inter _ _ (hinj.ne (p_ne v)) _ h1 h2).symm

/-- **Page 59, (18).** The group of automorphisms of `T₁(B)`, `card B = 6`, is the group of the
permutations of `B` (the quasi-inverse of `B ↦ T₁(B)`, on automorphisms). -/
@[montpellier "74, 59"]
noncomputable def autDuad : Equiv.Perm (Fin 6) ≃* (duad ≃g duad) :=
  MulEquiv.ofBijective Φ ⟨Φ_injective, Φ_surjective⟩

/-- **Page 115, NB** (and the table of p. 120). For `c = 2` the group of automorphisms has order
`720`. -/
@[montpellier "74, 115"]
theorem card_aut_duad : Nat.card (duad ≃g duad) = 720 := by
  rw [← Nat.card_congr autDuad.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  rfl

/-- The group `G°` of the duad graph. -/
def innerDuad : Subgroup (duad ≃g duad) := inner duad_axioms.1 duad_axioms.2

theorem swap_word : ∀ v : Fin 15, act (Equiv.swap 0 1) v =
    symB dadj 0 9 14 (symB dadj 0 10 13 (symB dadj 0 11 12 v)) := by
  decide +kernel

/-- **Page 115, NB.** For `c = 2`, `G = G°`: every automorphism is a product of symmetries `σ_t`. -/
@[montpellier "74, 115"]
theorem innerDuad_eq_top : innerDuad = ⊤ := by
  have hn : innerDuad.Normal := inner_normal _ _
  have s : ∀ {a b c : Fin 15} (hab : duad.Adj a b) (hbc : duad.Adj b c) (hac : duad.Adj a c),
      (∀ v, sg duad_axioms.1 duad_axioms.2 hab hbc hac v = symB dadj a b c v) ∧
        sg duad_axioms.1 duad_axioms.2 hab hbc hac ∈ innerDuad := fun hab hbc hac =>
    ⟨fun v => congrFun (sym_eq_symB15 (cfg duad_axioms.1 duad_axioms.2 hab hbc hac) rfl) v,
      IsSymm.mem _ _ ⟨_, _, _, hab, hbc, hac, rfl⟩⟩
  have a : ∀ {u v : Fin 15}, dadj u v = true → duad.Adj u v := id
  obtain ⟨e1, m1⟩ := s (a (u := 0) (v := 9) (by decide +kernel)) (a (v := 14) (by decide +kernel))
    (a (by decide +kernel))
  obtain ⟨e2, m2⟩ := s (a (u := 0) (v := 10) (by decide +kernel)) (a (v := 13)
    (by decide +kernel)) (a (by decide +kernel))
  obtain ⟨e3, m3⟩ := s (a (u := 0) (v := 11) (by decide +kernel)) (a (v := 12)
    (by decide +kernel)) (a (by decide +kernel))
  have h01 : Φ (Equiv.swap 0 1) ∈ innerDuad := by
    have := mul_mem m1 (mul_mem m2 m3)
    refine (congrArg (· ∈ innerDuad) (RelIso.ext fun v => ?_)).mpr this
    change act _ v = _
    rw [swap_word, ← e3, ← e2, ← e1]
    rfl
  have hc : innerDuad.comap Φ = ⊤ := by
    rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, rfl⟩
    obtain ⟨π, hπ⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap (show (0 : Fin 6) ≠ 1 by decide) hij)
    change Φ _ ∈ innerDuad
    rw [← hπ, map_mul, map_mul, map_inv]
    exact hn.conj_mem _ h01 _
  rw [eq_top_iff]
  rintro g -
  obtain ⟨π, rfl⟩ := Φ_surjective g
  have : π ∈ innerDuad.comap Φ := hc ▸ Subgroup.mem_top π
  exact this

/-- A standard pinned pavé: `{01, 23, 45}` and `{24, 05, 13}`, `{35, 14, 02}` as rows. -/
def e₀ (u : Fin 9) : Fin 15 := (![0, 9, 14, 10, 4, 6, 13, 7, 1] : Fin 9 → Fin 15) u

theorem e₀_adj : ∀ u v, dadj (e₀ u) (e₀ v) = radj u v := by
  decide +kernel

/-- The eight permutations fixing `01, 23, 45` letter pair by letter pair. -/
def flips (i j k : Bool) : Equiv.Perm (Fin 6) :=
  (if i then Equiv.swap 0 1 else 1) * (if j then Equiv.swap 2 3 else 1) *
    if k then Equiv.swap 4 5 else 1

theorem pin_check : ∀ x : Fin 15, dadj 0 x = true → dadj 9 x = false → x ≠ 9 → ∀ y : Fin 15,
    dadj 9 y = true → dadj x y = true → y ≠ 0 → ∃ i j k, act (flips i j k) 0 = 0 ∧
      act (flips i j k) 9 = 9 ∧ act (flips i j k) 10 = x ∧ act (flips i j k) 4 = y := by
  decide +kernel

theorem e₀_det : ∀ y z : Fin 15, (∀ u, dadj y (e₀ u) = dadj z (e₀ u)) → y = z := by
  decide +kernel

theorem radj_vals : radj 0 1 = true ∧ radj 0 3 = true ∧ radj 1 3 = false ∧ radj 1 4 = true ∧
    radj 3 4 = true ∧ radj 0 2 = true ∧ radj 1 2 = true ∧ radj 0 6 = true ∧ radj 3 6 = true ∧
    radj 3 5 = true ∧ radj 4 5 = true ∧ radj 1 7 = true ∧ radj 4 7 = true ∧ radj 2 5 = true ∧
    radj 2 8 = true ∧ radj 5 8 = true := by
  decide

/-- Two pinned pavés agreeing on the cells `(0,0), (0,1), (1,0), (1,1)` are equal. -/
theorem pin_ext {e e' : Fin 9 → Fin 15} (h : ∀ u v, radj u v = true → duad.Adj (e u) (e v))
    (h' : ∀ u v, radj u v = true → duad.Adj (e' u) (e' v)) (h0 : e 0 = e' 0) (h1 : e 1 = e' 1)
    (h3 : e 3 = e' 3) (h4 : e 4 = e' 4) : ∀ u, e u = e' u := by
  obtain ⟨a01, a03, -, a14, a34, a02, a12, a06, a36, a35, a45, a17, a47, a25, a28, a58⟩ :=
    radj_vals
  have step : ∀ {a b c : Fin 9}, radj a b = true → radj a c = true → radj b c = true →
      e a = e' a → e b = e' b → e c = e' c := fun hab hac hbc ha hb =>
    ax_eq duad_axioms.1 (h _ _ hab) (h _ _ hac) (h _ _ hbc) (ha ▸ h' _ _ hac) (hb ▸ h' _ _ hbc)
  have h2 := step a01 a02 a12 h0 h1
  have h6 := step a03 a06 a36 h0 h3
  have h5 := step a34 a35 a45 h3 h4
  have h7 := step a14 a17 a47 h1 h4
  have h8 := step a25 a28 a58 h2 h5
  intro u
  fin_cases u
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem pin_transitive (e : rook ↪g duad) : ∃ g : duad ≃g duad, ∀ u, g (e₀ u) = e u := by
  obtain ⟨a01, a03, a13, a14, a34, -⟩ := radj_vals
  have hE : ∀ u v, radj u v = true → duad.Adj (e u) (e v) := fun u v h => e.map_adj_iff.2 h
  have adj09 : duad.Adj 0 9 := by
    change dadj 0 9 = true
    decide +kernel
  obtain ⟨g, -, g0, g1⟩ := (page107 (h1 := duad_axioms.1) (h2 := duad_axioms.2) duad_three).1
    adj09 (hE 0 1 a01)
  have back : ∀ u, g (g.symm (e u)) = e u := fun u => g.apply_symm_apply _
  have s0 : g.symm (e 0) = 0 := by rw [← g0, g.symm_apply_apply]
  have s1 : g.symm (e 1) = 9 := by rw [← g1, g.symm_apply_apply]
  have hS : ∀ u v, radj u v = true → dadj (g.symm (e u)) (g.symm (e v)) = true := fun u v h =>
    g.symm.map_adj_iff.2 (hE u v h)
  have t1 := hS 0 3 a03
  have t2 := hS 1 4 a14
  have t3 := hS 3 4 a34
  rw [s0] at t1
  rw [s1] at t2
  have inj : ∀ {u v : Fin 9}, g.symm (e u) = g.symm (e v) → u = v := fun h =>
    e.injective (g.symm.injective h)
  have t4 : dadj 9 (g.symm (e 3)) = false := by
    rw [Bool.eq_false_iff, ← s1]
    intro h
    have : radj 1 3 = true := e.map_adj_iff.1 (g.symm.map_adj_iff.1 h)
    rw [a13] at this
    exact Bool.false_ne_true this
  obtain ⟨i, j, k, k0, k1, k3, k4⟩ := pin_check _ t1 t4
    (fun h => absurd (inj (h.trans s1.symm)) (by decide)) _ t2 t3
    (fun h => absurd (inj (h.trans s0.symm)) (by decide))
  refine ⟨g * Φ (flips i j k), pin_ext (fun u v h => ?_) hE ?_ ?_ ?_ ?_⟩
  · refine (g * Φ (flips i j k)).map_adj_iff.2 ?_
    change dadj (e₀ u) (e₀ v) = true
    rw [e₀_adj, h]
  · change g (act _ 0) = _
    rw [k0, g0]
  · change g (act _ 9) = _
    rw [k1, g1]
  · change g (act _ 10) = _
    rw [k3, back]
  · change g (act _ 4) = _
    rw [k4, back]

/-- **Page 115, NB, for `c = 2`.** The group `G = G°` of the automorphisms is simply transitive on
the pinned bitriangles (the embeddings of the pavé in the graph). -/
@[montpellier "74, 115"]
theorem page115_simply (e e' : rook ↪g duad) : ∃! g : duad ≃g duad, ∀ u, g (e u) = e' u := by
  obtain ⟨g, hg⟩ := pin_transitive e
  obtain ⟨g', hg'⟩ := pin_transitive e'
  refine ⟨g' * g⁻¹, fun u => ?_, fun k hk => ?_⟩
  · change g' (g.symm (e u)) = _
    rw [← hg, g.symm_apply_apply, hg']
  · have fix : ∀ m : duad ≃g duad, (∀ u, m (e₀ u) = e₀ u) → m = 1 := by
      refine fun m hm => RelIso.ext fun y => e₀_det _ _ fun u => ?_
      rw [Bool.eq_iff_iff]
      have := m.map_adj_iff (v := y) (w := e₀ u)
      rwa [hm] at this
    have h1 := fix (g'⁻¹ * (k * g)) fun u => by
      change g'.symm (k (g (e₀ u))) = _
      rw [hg, hk, ← hg', g'.symm_apply_apply]
    rw [inv_mul_eq_one] at h1
    rw [h1, mul_inv_cancel_right]

/-- **Page 115.** The number of pinned bitriangles, `12c²(1 + 2c)(1 + c)`, for `c = 2`: `720`. -/
@[montpellier "74, 115"]
theorem card_pinned_duad : Nat.card (rook ↪g duad) = 12 * 2 ^ 2 * (1 + 2 * 2) * (1 + 2) := by
  let E : rook ↪g duad := ⟨⟨e₀, by decide +kernel⟩, fun {u v} => by
    change dadj (e₀ u) (e₀ v) = true ↔ radj u v = true
    rw [e₀_adj]⟩
  have hb : Bijective fun g : duad ≃g duad => (E.trans g.toRelEmbedding : rook ↪g duad) := by
    constructor
    · intro g g' h
      refine (page115_simply E (E.trans g.toRelEmbedding)).unique (fun u => rfl) fun u => ?_
      exact (DFunLike.congr_fun h u).symm
    · intro e
      obtain ⟨g, hg, -⟩ := page115_simply E e
      exact ⟨g, RelEmbedding.ext hg⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), card_aut_duad]
  norm_num

/-! ## `c = 1`: the group of the pavé -/

/-- The cell in row `i` and column `j`. -/
def cell (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

/-- The row of a cell. -/
def rowOf (x : Fin 9) : Fin 3 := ⟨x.val / 3, by omega⟩

/-- The column of a cell. -/
def colOf (x : Fin 9) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

theorem cell_spec : (∀ x, cell (rowOf x) (colOf x) = x) ∧
    ∀ i j, rowOf (cell i j) = i ∧ colOf (cell i j) = j := by
  decide

theorem radj_iff : ∀ x y, radj x y = true ↔
    (rowOf x = rowOf y ∧ colOf x ≠ colOf y ∨ rowOf x ≠ rowOf y ∧ colOf x = colOf y) := by
  decide

/-- `𝔖₃ × 𝔖₃` acting on the rows and the columns of the pavé. -/
def act9 (q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) (x : Fin 9) : Fin 9 :=
  cell (q.1 (rowOf x)) (q.2 (colOf x))

theorem act9_mul (q r : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) (x : Fin 9) :
    act9 (q * r) x = act9 q (act9 r x) := by
  rw [act9, act9, act9, (cell_spec.2 _ _).1, (cell_spec.2 _ _).2]
  rfl

theorem act9_one (x : Fin 9) : act9 1 x = x := cell_spec.1 x

theorem act9_adj (q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) (x y : Fin 9) :
    radj (act9 q x) (act9 q y) = true ↔ radj x y = true := by
  rw [radj_iff, radj_iff, act9, act9, (cell_spec.2 _ _).1, (cell_spec.2 _ _).2,
    (cell_spec.2 _ _).1, (cell_spec.2 _ _).2, q.1.injective.eq_iff, q.2.injective.eq_iff,
    q.1.injective.ne_iff, q.2.injective.ne_iff]

/-- `𝔖₃ × 𝔖₃` as automorphisms of the pavé. -/
def Ψ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) →* (rook ≃g rook) where
  toFun q :=
    { toFun := act9 q
      invFun := act9 q⁻¹
      left_inv := fun v => by rw [← act9_mul, inv_mul_cancel, act9_one]
      right_inv := fun v => by rw [← act9_mul, mul_inv_cancel, act9_one]
      map_rel_iff' := fun {a b} => act9_adj q a b }
  map_one' := RelIso.ext act9_one
  map_mul' q r := RelIso.ext (act9_mul q r)

theorem Ψ_injective : Injective Ψ := by
  rw [injective_iff_map_eq_one]
  intro q h
  have hv : ∀ x, act9 q x = x := fun v => DFunLike.congr_fun h v
  refine Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
  · have := congrArg rowOf (hv (cell i 0))
    rwa [act9, (cell_spec.2 _ _).1, (cell_spec.2 _ _).1] at this
  · have := congrArg colOf (hv (cell 0 j))
    rwa [act9, (cell_spec.2 _ _).2, (cell_spec.2 _ _).2] at this

/-- The group `G°` of the pavé. -/
def innerRook : Subgroup (rook ≃g rook) := inner rook_axioms.1 rook_axioms.2

theorem tri9 : ∀ a b c : Fin 9, radj a b = true → radj b c = true → radj a c = true →
    ∃ i j : Fin 3, (∀ x, symB radj a b c x = act9 (Equiv.swap i j, 1) x) ∨
      ∀ x, symB radj a b c x = act9 (1, Equiv.swap i j) x := by
  decide +kernel

theorem tri9' : ∀ i j : Fin 3, i ≠ j →
    (∃ a b c : Fin 9, radj a b = true ∧ radj b c = true ∧ radj a c = true ∧
      ∀ x, symB radj a b c x = act9 (Equiv.swap i j, 1) x) ∧
    ∃ a b c : Fin 9, radj a b = true ∧ radj b c = true ∧ radj a c = true ∧
      ∀ x, symB radj a b c x = act9 (1, Equiv.swap i j) x := by
  decide +kernel

/-- `G°` is the image of `𝔖₃ × 𝔖₃`. -/
theorem innerRook_eq : innerRook = Ψ.range := by
  have s : ∀ {a b c : Fin 9} (hab : rook.Adj a b) (hbc : rook.Adj b c) (hac : rook.Adj a c) (v),
      sg rook_axioms.1 rook_axioms.2 hab hbc hac v = symB radj a b c v := fun hab hbc hac v =>
    congrFun (sym_eq_symB9 (cfg rook_axioms.1 rook_axioms.2 hab hbc hac) rfl) v
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ ⟨a, b, c, hab, hbc, hac, rfl⟩
    obtain ⟨i, j, h | h⟩ := tri9 a b c hab hbc hac
    exacts [⟨_, RelIso.ext fun x => ((s hab hbc hac x).trans (h x)).symm⟩,
      ⟨_, RelIso.ext fun x => ((s hab hbc hac x).trans (h x)).symm⟩]
  · have mem : ∀ {a b c : Fin 9} {q}, radj a b = true → radj b c = true → radj a c = true →
        (∀ x, symB radj a b c x = act9 q x) → Ψ q ∈ innerRook := by
      intro a b c q hab hbc hac h
      rw [show Ψ q = sg rook_axioms.1 rook_axioms.2 hab hbc hac from
        RelIso.ext fun x => ((s hab hbc hac x).trans (h x)).symm]
      exact IsSymm.mem _ _ ⟨_, _, _, hab, hbc, hac, rfl⟩
    have h1 : (innerRook.comap (Ψ.comp (MonoidHom.inl _ _))) = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, rfl⟩
      obtain ⟨a, b, c, hab, hbc, hac, h⟩ := (tri9' i j hij).1
      exact mem hab hbc hac h
    have h2 : (innerRook.comap (Ψ.comp (MonoidHom.inr _ _))) = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, rfl⟩
      obtain ⟨a, b, c, hab, hbc, hac, h⟩ := (tri9' i j hij).2
      exact mem hab hbc hac h
    rintro _ ⟨⟨p, q⟩, rfl⟩
    have hp : p ∈ innerRook.comap (Ψ.comp (MonoidHom.inl _ _)) := h1 ▸ Subgroup.mem_top p
    have hq : q ∈ innerRook.comap (Ψ.comp (MonoidHom.inr _ _)) := h2 ▸ Subgroup.mem_top q
    have e : (p, q) = (p, 1) * (1, q) := by rw [Prod.mk_mul_mk, mul_one, one_mul]
    rw [e, map_mul]
    exact mul_mem hp hq

/-- The transpose of the pavé, as an automorphism. -/
noncomputable def tr : rook ≃g rook := isoOfFun rook rt (Involutive.injective rt_facts.2.1)
  fun u v => by change radj _ _ = true ↔ radj _ _ = true; rw [rt_facts.1]

theorem rook_frames : ∀ x y z : Fin 9, radj x y = true → radj x z = true → radj y z = false →
    y ≠ z → ∃ p q : Equiv.Perm (Fin 3),
      (act9 (p, q) 0 = x ∧ act9 (p, q) 1 = y ∧ act9 (p, q) 3 = z) ∨
        act9 (p, q) (rt 0) = x ∧ act9 (p, q) (rt 1) = y ∧ act9 (p, q) (rt 3) = z := by
  decide +kernel

theorem rook_det : ∀ y z : Fin 9, radj y 0 = radj z 0 → radj y 1 = radj z 1 →
    radj y 3 = radj z 3 → radj y 2 = radj z 2 → radj y 6 = radj z 6 → (y = 0 ↔ z = 0) →
      y = z := by
  decide +kernel

/-- An automorphism of the pavé fixing the cells `0, 1, 3` is the identity. -/
theorem rook_fix (m : rook ≃g rook) (h0 : m 0 = 0) (h1 : m 1 = 1) (h3 : m 3 = 3) : m = 1 := by
  obtain ⟨a01, a03, -, -, -, a02, a12, a06, a36, -⟩ := radj_vals
  have a : ∀ {u v}, radj u v = true → rook.Adj (m u) (m v) := fun h => m.map_adj_iff.2 h
  have h2 : m 2 = 2 := ax_eq rook_axioms.1 (show rook.Adj 0 1 from a01) (h0 ▸ a a02)
    (h1 ▸ a a12) a02 a12
  have h6 : m 6 = 6 := ax_eq rook_axioms.1 (show rook.Adj 0 3 from a03) (h0 ▸ a a06)
    (h3 ▸ a a36) a06 a36
  have k : ∀ {u} y, m u = u → radj (m y) u = radj y u := fun {u} y hu => by
    have := m.map_adj_iff (v := y) (w := u)
    rw [hu] at this
    exact Bool.eq_iff_iff.2 this
  refine RelIso.ext fun y => rook_det _ _ (k y h0) (k y h1) (k y h3) (k y h2) (k y h6) ?_
  refine ⟨fun h => m.injective (h.trans h0.symm), fun h => ?_⟩
  rw [show y = 0 from h, h0]

theorem rook_cases (g : rook ≃g rook) : g ∈ innerRook ∨ g * tr ∈ innerRook := by
  obtain ⟨a01, a03, a13, -⟩ := radj_vals
  obtain ⟨p, q, h⟩ := rook_frames (g 0) (g 1) (g 3) (g.map_adj_iff.2 a01) (g.map_adj_iff.2 a03)
    (Bool.eq_false_iff.2 fun h => by
      have : radj 1 3 = true := g.map_adj_iff.1 h
      rw [a13] at this
      exact Bool.false_ne_true this)
    (g.injective.ne (by decide))
  rw [innerRook_eq]
  have trr : ∀ x, tr x = rt x := fun _ => rfl
  rcases h with ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩
  · refine Or.inl ⟨(p, q), ?_⟩
    have := rook_fix (g⁻¹ * Ψ (p, q)) (by change g.symm (act9 _ 0) = 0; rw [h0, g.symm_apply_apply])
      (by change g.symm (act9 _ 1) = 1; rw [h1, g.symm_apply_apply])
      (by change g.symm (act9 _ 3) = 3; rw [h3, g.symm_apply_apply])
    exact (inv_mul_eq_one.1 this).symm
  · refine Or.inr ⟨(p, q), ?_⟩
    have := rook_fix (g⁻¹ * (Ψ (p, q) * tr))
      (by change g.symm (act9 _ (rt 0)) = 0; rw [h0, g.symm_apply_apply])
      (by change g.symm (act9 _ (rt 1)) = 1; rw [h1, g.symm_apply_apply])
      (by change g.symm (act9 _ (rt 3)) = 3; rw [h3, g.symm_apply_apply])
    have t2 : tr * tr = 1 := RelIso.ext rt_facts.2.1
    rw [inv_mul_eq_one.1 this, mul_assoc, t2, mul_one]

theorem tr_not_mem : tr ∉ innerRook := by
  rw [innerRook_eq]
  rintro ⟨q, h⟩
  have h0 : act9 q 0 = rt 0 := DFunLike.congr_fun h 0
  have h1 : act9 q 1 = rt 1 := DFunLike.congr_fun h 1
  have r0 := congrArg rowOf h0
  have r1 := congrArg rowOf h1
  rw [act9, (cell_spec.2 _ _).1] at r0 r1
  have : rowOf (rt 0) = rowOf (rt 1) := r0.symm.trans r1
  exact absurd this (by decide)

/-- **Page 107, margin, and page 115, NB, for `c = 1`.** `G° ≃ 𝔖₃ × 𝔖₃`, of index `2` in the
group `G` of the automorphisms of the pavé, which is of order `72`. -/
@[montpellier "74, 107, 115"]
theorem page115_c1 : Nonempty (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ≃* innerRook) ∧
    innerRook.index = 2 ∧ Nat.card (rook ≃g rook) = 72 := by
  let e : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ≃* innerRook :=
    (MonoidHom.ofInjective Ψ_injective).trans (MulEquiv.subgroupCongr innerRook_eq.symm)
  have hi : innerRook.index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨tr, fun g => ?_⟩
    rcases rook_cases g with h | h
    · exact Or.inr ⟨h, fun h' => tr_not_mem ((Subgroup.mul_mem_cancel_left _ h).1 h')⟩
    · refine Or.inl ⟨h, fun h' => tr_not_mem ((Subgroup.mul_mem_cancel_left _ h').1 h)⟩
  refine ⟨⟨e⟩, hi, ?_⟩
  rw [← innerRook.card_mul_index, hi, ← Nat.card_congr e.toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

end Grothendieck.Folder74Orders
