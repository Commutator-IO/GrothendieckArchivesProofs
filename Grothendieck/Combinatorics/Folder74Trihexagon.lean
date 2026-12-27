/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Positions
public import Grothendieck.Combinatorics.Folder74Stabilisers
import Grothendieck.Attr

/-!
# Folder 74: the stabiliser of a trihexagon (pages 25, 52)

A trihexagon is a set of three mutually disjoint pavés of the cubic graph `Folder69.C`
(`Folder74Hexagons.trihexagons`, forty in number); that of `X₀` is `T0 = {X₀, X₁, X₂}`.

## Main results

* `card_stabT`: the stabiliser of `T0` has order `1296 = 3⁴ · 2⁴` (« 3⁴ 2⁴ », p. 52; the
  `𝔖₃ · (𝔖₃ × 𝔖₃ × 𝔖₃)` of order `6⁴` of p. 25 and p. 52), and it is transitive on the three
  pavés (`stabT_trans`).
* `page25_bit9`: the « système distingué » of the nine bitriads `τ ∪ τ̄` of a trihexagon (the
  three diagonals of each of its pavés, `card_bit9`): the stabiliser permutes them by triples
  (`bit9_perm`) and acts faithfully on them, an automorphism fixing each of them being the
  identity.
* `page25_bit9_struct`: the action on the nine bitriads is an isomorphism of the stabiliser onto
  the group `wr` of the nine-set with its partition into three triples (order `1296 = 6 · 6³`).

## Implementation notes

The stabiliser of `X₀` (order `432`, `Folder74Orders.page25_pave`) fixes `T0`, because the pavés
disjoint from `X₀` are `X₁` and `X₂` (`disj_X₀`); an explicit automorphism `c3` permutes
`X₀ → X₁ → X₂ → X₀`, and the stabiliser of `T0` is the union of three cosets. Faithfulness: a
line is determined by the numbers of its neighbours in the nine bitriads (`cb_sep`, a kernel
computation).

## Not formalised

The orbits on the triads (p. 60) are in `Folder74Orbits`.

## References

* A. Grothendieck, folder 74, pp. 25, 52; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74Trihexagon

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons
  Folder74 Folder74Orders Folder74Groups Folder74Positions

/-- The trihexagon of `X₀`. -/
def T0 : Finset (Finset (Fin 27)) := {X₀, X₁, X₂}

/-- The stabiliser of the trihexagon `T0`. -/
def stabT : Subgroup (C ≃g C) where
  carrier := {g | ∀ Z, Z ∈ T0 ↔ Z.image g ∈ T0}
  mul_mem' {a b} ha hb Z := by
    change Z ∈ T0 ↔ Z.image (a ∘ b) ∈ T0
    rw [← Finset.image_image]
    exact (hb Z).trans (ha _)
  one_mem' Z := by
    change Z ∈ T0 ↔ Z.image id ∈ T0
    rw [Finset.image_id]
  inv_mem' {a} ha Z := by
    change Z ∈ T0 ↔ Z.image a.symm ∈ T0
    have h := ha (Z.image a.symm)
    rw [symm_image] at h
    exact h.symm

theorem mem_stabT {g : C ≃g C} (h1 : ∀ Z ∈ T0, Z.image g ∈ T0)
    (h2 : ∀ Z ∈ T0, Z.image g.symm ∈ T0) : g ∈ stabT := fun Z =>
  ⟨h1 Z, fun h => by
    have h' := h2 _ h
    rwa [image_symm] at h'⟩

theorem disj_01 : Disjoint X₀ X₁ ∧ Disjoint X₀ X₂ := by
  decide

theorem stabOf_fwd {g : C ≃g C} (hg : g ∈ stabOf X₀) : ∀ Z ∈ T0, Z.image g ∈ T0 := by
  intro Z hZ
  have hg' : X₀.image g = X₀ := hg
  have side : ∀ V : Finset (Fin 27), V ∈ paves → Disjoint X₀ V → V.image g ∈ T0 := by
    intro V hW hd
    have hd' : Disjoint X₀ (V.image g) := by
      rw [← hg', Finset.disjoint_image g.injective]
      exact hd
    rcases disj_X₀ (mem_paves.2 (image_isPave g (mem_paves.1 hW))) hd' with e | e <;> rw [e] <;>
      decide
  simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hZ
  rcases hZ with rfl | rfl | rfl
  · rw [hg']
    decide
  · exact side _ X₁₂_mem.1 disj_01.1
  · exact side _ X₁₂_mem.2 disj_01.2

theorem stabOf_le : stabOf X₀ ≤ stabT := fun _ hg =>
  mem_stabT (stabOf_fwd hg) (stabOf_fwd (inv_mem hg))

/-- An automorphism sending `X₀` to `X₁`, `X₁` to `X₂` and `X₂` to `X₀`. -/
def ctab : Fin 27 → Fin 27 :=
  ![3, 9, 26, 15, 19, 22, 4, 10, 25, 14, 18, 21, 24, 11, 6, 7, 8, 5, 0, 1, 2, 17, 13, 12, 23, 20,
    16]

theorem ctab_spec : Injective ctab ∧ ∀ u v, mt (ctab u) (ctab v) = mt u v := by
  refine ⟨fun u v h => ?_, ?_⟩
  · revert u v
    decide
  · decide +kernel

/-- The automorphism `ctab`. -/
noncomputable def c3 : C ≃g C :=
  isoOfFun C ctab ctab_spec.1 fun u v => by
    rw [adj_iff, adj_iff, ctab_spec.2]

theorem c3_img : X₀.image c3 = X₁ ∧ X₁.image c3 = X₂ ∧ X₂.image c3 = X₀ := by
  change X₀.image ctab = X₁ ∧ X₁.image ctab = X₂ ∧ X₂.image ctab = X₀
  decide

theorem c3_mem : c3 ∈ stabT := by
  have inj := Finset.image_injective (f := c3) c3.injective
  intro Z
  have e0 : X₀ ∈ T0 := by decide
  have e1 : X₁ ∈ T0 := by decide
  have e2 : X₂ ∈ T0 := by decide
  constructor
  · intro hZ
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl
    exacts [c3_img.1 ▸ e1, c3_img.2.1 ▸ e2, c3_img.2.2 ▸ e0]
  · intro hZ
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with e | e | e
    · rw [inj (e.trans c3_img.2.2.symm)]
      exact e2
    · rw [inj (e.trans c3_img.1.symm)]
      exact e0
    · rw [inj (e.trans c3_img.2.1.symm)]
      exact e1

/-- Every pavé of `T0` is the image of `X₀` by an element of the stabiliser of `T0`. -/
theorem stabT_trans {Z : Finset (Fin 27)} (hZ : Z ∈ T0) : ∃ k ∈ stabT, X₀.image k = Z := by
  simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hZ
  rcases hZ with rfl | rfl | rfl
  · exact ⟨1, one_mem _, Finset.image_id⟩
  · exact ⟨c3, c3_mem, c3_img.1⟩
  · refine ⟨c3 * c3, mul_mem c3_mem c3_mem, ?_⟩
    change X₀.image (c3 ∘ c3) = X₂
    rw [← Finset.image_image, c3_img.1, c3_img.2.1]

/-- **Pages 25 and 52.** The stabiliser of a trihexagon (three mutually disjoint bitriangles)
has order `1296 = 3⁴ · 2⁴` (« d'ordre 3⁴ 2⁴ », p. 52). -/
@[montpellier "74, 25, 52"]
theorem card_stabT : Nat.card stabT = 1296 := by
  let im : stabT → {Z // Z ∈ T0} := fun g => ⟨X₀.image g.val, (g.property X₀).1 (by decide)⟩
  have fib : ∀ Z : {Z // Z ∈ T0}, Nat.card {g // im g = Z} = Nat.card (stabOf X₀) := by
    rintro ⟨Z, hZ⟩
    obtain ⟨k, hk, rfl⟩ := stabT_trans hZ
    refine Nat.card_congr ⟨fun g => ⟨k⁻¹ * g.val.val, ?_⟩,
      fun s => ⟨⟨k * s.val, mul_mem hk (stabOf_le s.property)⟩, ?_⟩, fun g => ?_, fun s => ?_⟩
    · have e : X₀.image g.val.val = X₀.image k := congrArg Subtype.val g.property
      change X₀.image (k.symm ∘ g.val.val) = X₀
      rw [← Finset.image_image, e, image_symm]
    · have hs : X₀.image s.val = X₀ := s.property
      refine Subtype.ext ?_
      change X₀.image (k ∘ s.val) = X₀.image k
      rw [← Finset.image_image, hs]
    · refine Subtype.ext (Subtype.ext ?_)
      change k * (k⁻¹ * g.val.val) = g.val.val
      group
    · refine Subtype.ext ?_
      change k⁻¹ * (k * s.val) = s.val
      group
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv im)
  rw [Nat.card_sigma, Finset.sum_congr rfl fun Z _ => fib Z, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, show Nat.card (stabOf X₀) = 432 from page25_pave X₀_mem] at h
  rw [← h, Fintype.card_coe]
  decide

/-! ## The system of nine bitriads -/

/-- The nine bitriads `τ ∪ τ̄` of the trihexagon `T0`: the three diagonals of each of its pavés. -/
def bit9 : Finset (Finset (Fin 27)) := diagT X₀ ∪ diagT X₁ ∪ diagT X₂

/-- The diagonals of `X₀`, `X₁ = c3 X₀`, `X₂ = c3² X₀`, as explicit sets. -/
def cb : Fin 3 → Fin 3 → Finset (Fin 27)
  | 0, j => diagM j
  | 1, j => (diagM j).image ctab
  | 2, j => ((diagM j).image ctab).image ctab

theorem cb_mem : ∀ k j, cb k j ∈ bit9 := by
  have d0 : ∀ j, diagM j ∈ diagT X₀ := fun j => (mem_diagT_X₀ _).2 ⟨j, rfl⟩
  intro k j
  simp only [bit9, Finset.mem_union]
  match k with
  | 0 => exact Or.inl (Or.inl (d0 j))
  | 1 =>
    refine Or.inl (Or.inr ?_)
    rw [← c3_img.1, diagT_image]
    exact Finset.mem_image_of_mem (Finset.image c3) (d0 j)
  | 2 =>
    refine Or.inr ?_
    rw [← c3_img.2.1, diagT_image, ← c3_img.1, diagT_image]
    exact Finset.mem_image_of_mem (Finset.image c3)
      (Finset.mem_image_of_mem (Finset.image c3) (d0 j))

/-- A line is determined by the numbers of lines it meets in each of the nine bitriads. -/
theorem cb_sep : ∀ x y : Fin 27, (∀ k j, ((cb k j).filter fun z => mt x z = true).card =
    ((cb k j).filter fun z => mt y z = true).card) → x = y := by
  decide +kernel

/-- The stabiliser of `T0` permutes the nine bitriads, sending the three diagonals of a pavé `Z`
of `T0` to the three diagonals of the pavé `g Z`. -/
theorem bit9_perm {g : C ≃g C} (hg : g ∈ stabT) {Z : Finset (Fin 27)} (hZ : Z ∈ T0) :
    (diagT Z).image (Finset.image g) = diagT (Z.image g) ∧ Z.image g ∈ T0 :=
  ⟨(diagT_image g Z).symm, (hg Z).1 hZ⟩

theorem cb_inj : ∀ p q : Fin 3 × Fin 3, cb p.1 p.2 = cb q.1 q.2 → p = q := by
  decide +kernel

theorem diagT_X₀_eq : diagT X₀ = Finset.univ.image diagM := by
  ext d
  rw [mem_diagT_X₀, Finset.mem_image]
  exact ⟨fun ⟨j, e⟩ => ⟨j, Finset.mem_univ j, e.symm⟩, fun ⟨j, _, e⟩ => ⟨j, e.symm⟩⟩

/-- The trihexagon has nine bitriads. -/
theorem card_bit9 : bit9.card = 9 := by
  have h0 : (diagT X₀).card ≤ 3 := by
    rw [diagT_X₀_eq]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h1 : (diagT X₁).card ≤ 3 := by
    rw [← c3_img.1, diagT_image]
    exact Finset.card_image_le.trans h0
  have h2 : (diagT X₂).card ≤ 3 := by
    rw [← c3_img.2.1, diagT_image]
    exact Finset.card_image_le.trans h1
  have up : bit9.card ≤ 9 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) h2) |>.trans
      (by omega)
  have sub : (Finset.univ.image fun p : Fin 3 × Fin 3 => cb p.1 p.2) ⊆ bit9 := fun b hb => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
    exact cb_mem p.1 p.2
  have low := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ fun p q => cb_inj p q, Finset.card_univ] at low
  exact le_antisymm up (by simpa only [Fintype.card_prod, Fintype.card_fin] using low)

/-- **Page 25.** The « système distingué » of nine bitriads of a trihexagon: the stabiliser of
the trihexagon `T0` (of order `1296`, `card_stabT`) acts faithfully on its nine bitriads (an
element fixing each of them is the identity). The nine bitriads come in three triples, the
diagonals of the three pavés (`bit9_perm`), and `1296 = 6³ · 6` is the order of the group of
permutations of nine elements keeping a partition into three parts of three. -/
@[montpellier "74, 25"]
theorem page25_bit9 {g : C ≃g C} (hg : ∀ b ∈ bit9, b.image g = b) : g = 1 := by
  refine RelIso.ext fun x => cb_sep (g x) x fun k j => ?_
  exact cnt_map (A := cb k j) (hg _ (cb_mem k j)) x

/-! ## The image: the group of the partitioned nine-set -/

/-- The three pavés of `T0`, indexed. -/
def Zk : Fin 3 → Finset (Fin 27) := ![X₀, X₁, X₂]

theorem Zk_inj : Injective Zk := fun k l h => by
  revert k l
  decide

theorem mem_T0 {Z : Finset (Fin 27)} : Z ∈ T0 ↔ ∃ k, Zk k = Z := by
  constructor
  · intro hZ
    simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨k, rfl⟩
    revert k
    decide

theorem cb_mem' : ∀ k j, cb k j ∈ diagT (Zk k) := by
  have d0 : ∀ j, diagM j ∈ diagT X₀ := fun j => (mem_diagT_X₀ _).2 ⟨j, rfl⟩
  intro k j
  match k with
  | 0 => exact d0 j
  | 1 =>
    change (diagM j).image c3 ∈ diagT X₁
    rw [← c3_img.1, diagT_image]
    exact Finset.mem_image_of_mem (Finset.image c3) (d0 j)
  | 2 =>
    change ((diagM j).image c3).image c3 ∈ diagT X₂
    rw [← c3_img.2.1, diagT_image, ← c3_img.1, diagT_image]
    exact Finset.mem_image_of_mem (Finset.image c3)
      (Finset.mem_image_of_mem (Finset.image c3) (d0 j))

theorem card_diagT_le : ∀ k, (diagT (Zk k)).card ≤ 3 := by
  have h0 : (diagT X₀).card ≤ 3 := by
    rw [diagT_X₀_eq]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have h1 : (diagT X₁).card ≤ 3 := by
    rw [← c3_img.1, diagT_image]
    exact Finset.card_image_le.trans h0
  have h2 : (diagT X₂).card ≤ 3 := by
    rw [← c3_img.2.1, diagT_image]
    exact Finset.card_image_le.trans h1
  intro k
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

/-- The three diagonals of the pavé `Zk k` are the `cb k j`. -/
theorem diagT_Zk (k : Fin 3) : diagT (Zk k) = Finset.univ.image (cb k) := by
  have inj : Injective (cb k) := fun j l h => congrArg Prod.snd (cb_inj (k, j) (k, l) h)
  refine (Finset.eq_of_subset_of_card_le (fun d hd => ?_) ?_).symm
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact cb_mem' k j
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    exact card_diagT_le k

/-- The bitriad of index `p`. -/
def cbf (p : Fin 3 × Fin 3) : Finset (Fin 27) := cb p.1 p.2

theorem cbf_inj : Injective cbf := fun p q h => cb_inj p q h

/-- The index of the pavé `(Zk k).image g`. -/
noncomputable def πf (g : C ≃g C) (k : Fin 3) : Fin 3 := invFun Zk ((Zk k).image g)

theorem πf_spec {g : C ≃g C} (hg : g ∈ stabT) (k : Fin 3) : Zk (πf g k) = (Zk k).image g :=
  invFun_eq (mem_T0.1 ((hg _).1 (mem_T0.2 ⟨k, rfl⟩)))

theorem πf_inj {g : C ≃g C} (hg : g ∈ stabT) : Injective (πf g) := fun k l h => by
  have e := congrArg Zk h
  rw [πf_spec hg, πf_spec hg] at e
  exact Zk_inj (Finset.image_injective g.injective e)

theorem img_cbf {g : C ≃g C} (hg : g ∈ stabT) (p : Fin 3 × Fin 3) :
    ∃ j, cbf (πf g p.1, j) = (cbf p).image g := by
  have h := Finset.mem_image_of_mem (Finset.image g) (cb_mem' p.1 p.2)
  rw [← diagT_image, ← πf_spec hg, diagT_Zk] at h
  obtain ⟨j, -, e⟩ := Finset.mem_image.1 h
  exact ⟨j, e⟩

/-- The action of `g` on the indices of the nine bitriads. -/
noncomputable def act (g : C ≃g C) (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  invFun cbf ((cbf p).image g)

theorem act_spec {g : C ≃g C} (hg : g ∈ stabT) (p : Fin 3 × Fin 3) :
    cbf (act g p) = (cbf p).image g :=
  invFun_eq ⟨_, (img_cbf hg p).choose_spec⟩

theorem act_fst {g : C ≃g C} (hg : g ∈ stabT) (p : Fin 3 × Fin 3) : (act g p).1 = πf g p.1 := by
  obtain ⟨j, e⟩ := img_cbf hg p
  rw [← act_spec hg] at e
  rw [← cbf_inj e]

theorem act_inj {g : C ≃g C} (hg : g ∈ stabT) : Injective (act g) := fun p q h => by
  have e := congrArg cbf h
  rw [act_spec hg, act_spec hg] at e
  exact cbf_inj (Finset.image_injective g.injective e)

/-- The permutation of the nine bitriads (indexed by `Fin 3 × Fin 3`, the first coordinate being
the pavé of `T0`) induced by an element of the stabiliser of `T0`. -/
noncomputable def bitHom : stabT →* Equiv.Perm (Fin 3 × Fin 3) where
  toFun g := Equiv.ofBijective (act g.val) (Finite.injective_iff_bijective.mp (act_inj g.property))
  map_one' := Equiv.ext fun p => cbf_inj (by
    change cbf (act 1 p) = cbf p
    rw [act_spec (one_mem stabT)]
    change (cbf p).image id = cbf p
    exact Finset.image_id)
  map_mul' g h := Equiv.ext fun p => cbf_inj (by
    change cbf (act (g.val * h.val) p) = cbf (act g.val (act h.val p))
    rw [act_spec (mul_mem g.property h.property), act_spec g.property, act_spec h.property]
    change (cbf p).image (g.val ∘ h.val) = _
    rw [← Finset.image_image])

theorem bitHom_apply (g : stabT) (p : Fin 3 × Fin 3) : cbf (bitHom g p) = (cbf p).image g.val :=
  act_spec g.property p

/-- The permutations of `Fin 3 × Fin 3` keeping the partition into the three fibres of the first
projection: the group of a nine-set with a partition into three parts of three. -/
def wr : Subgroup (Equiv.Perm (Fin 3 × Fin 3)) where
  carrier := {σ | ∃ π : Equiv.Perm (Fin 3), ∀ p, (σ p).1 = π p.1}
  mul_mem' {a b} ha hb := by
    obtain ⟨π, hπ⟩ := ha
    obtain ⟨ρ, hρ⟩ := hb
    exact ⟨π * ρ, fun p => by rw [Equiv.Perm.mul_apply, hπ, hρ, Equiv.Perm.mul_apply]⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' {a} ha := by
    obtain ⟨π, hπ⟩ := ha
    refine ⟨π⁻¹, fun p => ?_⟩
    have e := hπ (a⁻¹ p)
    rw [show a (a⁻¹ p) = p from a.apply_symm_apply p] at e
    rw [e]
    exact (π.symm_apply_apply _).symm

theorem bitHom_mem (g : stabT) : bitHom g ∈ wr :=
  ⟨Equiv.ofBijective (πf g.val) (Finite.injective_iff_bijective.mp (πf_inj g.property)),
    fun p => act_fst g.property p⟩

theorem bitHom_injective : Injective bitHom := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have fix : ∀ b ∈ bit9, b.image g.val = b := by
    intro b hb
    have sub : (Finset.univ.image cbf) ⊆ bit9 := fun b hb => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
      exact cb_mem p.1 p.2
    have e : Finset.univ.image cbf = bit9 := Finset.eq_of_subset_of_card_le sub (by
      rw [card_bit9, Finset.card_image_of_injective _ cbf_inj, Finset.card_univ]
      rfl)
    rw [← e] at hb
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
    rw [← bitHom_apply, hg]
    rfl
  exact Subtype.ext (page25_bit9 fix)

theorem fib_inj {σ : Equiv.Perm (Fin 3 × Fin 3)} (hσ : σ ∈ wr) (i : Fin 3) :
    Injective fun j => (σ (i, j)).2 := fun j l h => by
  obtain ⟨π, hπ⟩ := hσ
  have e : σ (i, j) = σ (i, l) := Prod.ext (by rw [hπ, hπ]) h
  exact congrArg Prod.snd (σ.injective e)

/-- A permutation keeping the partition: the permutation of the parts and those of the fibres. -/
noncomputable def wrData (σ : wr) : Equiv.Perm (Fin 3) × (Fin 3 → Equiv.Perm (Fin 3)) :=
  (Classical.choose σ.property, fun i =>
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (fib_inj σ.property i)))

theorem wrData_injective : Injective wrData := fun σ τ e => by
  refine Subtype.ext (Equiv.ext fun p => Prod.ext ?_ ?_)
  · rw [Classical.choose_spec σ.property p, Classical.choose_spec τ.property p]
    exact congrArg (fun x => x.1 p.1) e
  · exact congrArg (fun x => x.2 p.1 p.2) e

theorem card_wr_le : Nat.card wr ≤ 1296 := by
  refine (Nat.card_le_card_of_injective _ wrData_injective).trans ?_
  rw [Nat.card_prod, Nat.card_fun, Folder74Stabilisers.card_perm3, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  decide

/-- **Page 25.** The stabiliser of a trihexagon is the group of its nine bitriads with their
partition into three triples (« 9 éléments munis d'une partition en trois parties équipotentes »):
`bitHom`, its action on the bitriads, is an isomorphism onto the group `wr` of permutations of
`Fin 3 × Fin 3` keeping the fibres of the first projection, of order `1296 = 6 · 6³`. -/
@[montpellier "74, 25"]
theorem page25_bit9_struct :
    Bijective (bitHom.codRestrict wr bitHom_mem) ∧ Nat.card wr = 1296 := by
  have inj : Injective (bitHom.codRestrict wr bitHom_mem) := fun g h e =>
    bitHom_injective (congrArg Subtype.val e)
  have hb := inj.bijective_of_nat_card_le (card_wr_le.trans card_stabT.ge)
  exact ⟨hb, (Nat.card_congr (Equiv.ofBijective _ hb)).symm.trans card_stabT⟩

end Grothendieck.Folder74Trihexagon
