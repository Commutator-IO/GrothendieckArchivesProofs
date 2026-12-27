/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Trihexagon
public import Grothendieck.Combinatorics.Folder74Wreath
import Grothendieck.Attr

/-!
# Folder 74: the symmetries of the triangles of a trihexagon (pages 52, 57)

`Δ` is the cubic graph `Folder69.C`, `S` the set of its 27 vertices, `S = X₀ ⨿ X₁ ⨿ X₂` a
decomposition into three pavés (« bitriangles »), `stabT` the group of the automorphisms of `Δ`
that respect it. By `Folder74Trihexagon.page25_bit9_struct` this group is that of the set
`I = I₀ ⨿ I₁ ⨿ I₂` of the nine bitriads with its partition of type `(3, 3, 3)`, of order `1296`.

## Main results

* `page57_symmetry`: p. 57, for a triangle `t` of `X_α` the symmetry `σ_t` acts on `I` as an
  *exchange*: identity on `I_α`, and `f`, `f⁻¹` between `I_β` and `I_γ`; every bijection `f`
  comes from a triangle of `X_α` (`page56_15`, correspondence (15) of p. 56).
* `page57_group`, `page57_fails`: the page says that these symmetries, for all the triangles of the
  three `X_α`, generate the group of all the automorphisms of `Δ` that respect the partition. They
  generate a subgroup of index 2, of order `648` in `1296`: the product of the signatures of the
  three bijections `I_α → I_{π α}` (all identified with `{0, 1, 2}` in a coherent way) is `1` on it.
* `page57_fixed`, `page57_fixed_fails`: the page says that the `σ_t`, `t` a triangle of `X_α` for a
  fixed `α`, generate the group of the automorphisms that respect the partition, keep `X_α` and act
  trivially on `I_α`. That group is of order `72`; the `σ_t` generate a subgroup of order `36`.
* `page52_sylow`: p. 52, the elements of `stabT` that respect a circular order on each `I_α` and
  on the set of the `X_α` form a Sylow `3`-subgroup of `Aut Δ`, of order `81`.
* `card_normalizer_sylow`, `page52_normalizer_fails`: the margin of p. 52 says that this Sylow
  subgroup is its own normaliser. Its normaliser in `Aut Δ` is of order `324`: it is formed of the
  automorphisms of `stabT` that respect all the circular orders of the `I_α`, or reverse all of
  them. The margin says that the partition is the set of the three orbits of « ce ss-groupe »;
  the Sylow subgroup is transitive on `S` (it permutes the `X_α` circularly), and the subgroup that
  has the `X_α` as orbits is that of the elements that keep each `X_α`, of order `27`.
* `normalizer_stabT`: the group `stabT` of order `1296`, itself, is its own normaliser.

## Sources

The two remarks (index 2, normaliser of order 324) are also in Book IV of the text
aiXiv 261217.000002, Propositions 17.6 and Theorem 17.7, a text produced by an AI and checked by no
person; the proofs here are ours.

## References

* A. Grothendieck, folder 74, pp. 52, 56, 57
-/

@[expose] public section

namespace Grothendieck.Folder74Exchanges

open Function Folder69Skew Folder74Lines Folder74Counts Folder74Hexagons
  Folder74 Folder74Orders Folder74Groups Folder74Positions Folder74Trihexagon
  Folder74Shadows
open Folder69 hiding W
open Folder74Wreath hiding card_perm3

/-! ## The dictionary between `stabT` and the group of the partitioned nine-set -/

theorem wr_eq : wr = W := by
  refine le_antisymm (fun σ hσ => ?_) ?_
  · obtain ⟨π, hπ⟩ := id hσ
    refine ⟨π, fun i => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (fib_inj hσ i)),
      Equiv.ext fun p => Prod.ext (hπ p) rfl⟩
  · rintro _ ⟨π, g, rfl⟩
    exact ⟨π, fun _ => rfl⟩

theorem exists_of_mem_W {σ : Equiv.Perm (Fin 3 × Fin 3)} (h : σ ∈ W) : ∃ g, bitHom g = σ := by
  obtain ⟨g, hg⟩ := page25_bit9_struct.1.2 ⟨σ, wr_eq ▸ h⟩
  exact ⟨g, congrArg Subtype.val hg⟩

/-- The automorphisms of `Δ` in `stabT` whose action on the nine bitriads is in `K`. -/
noncomputable def pull (K : Subgroup (Equiv.Perm (Fin 3 × Fin 3))) : Subgroup (C ≃g C) :=
  (K.comap bitHom).map stabT.subtype

theorem mem_pull {K : Subgroup (Equiv.Perm (Fin 3 × Fin 3))} {g : C ≃g C} :
    g ∈ pull K ↔ ∃ h : g ∈ stabT, bitHom ⟨g, h⟩ ∈ K := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g.property, hg⟩
  · rintro ⟨h, hg⟩
    exact ⟨⟨g, h⟩, hg, rfl⟩

theorem pull_le (K : Subgroup (Equiv.Perm (Fin 3 × Fin 3))) : pull K ≤ stabT :=
  fun _ h => (mem_pull.1 h).choose

theorem card_pull {K : Subgroup (Equiv.Perm (Fin 3 × Fin 3))} (hK : K ≤ W) :
    Nat.card (pull K) = Nat.card K := by
  rw [pull, Subgroup.card_map_of_injective stabT.subtype_injective,
    ← Subgroup.card_map_of_injective bitHom_injective, Subgroup.map_comap_eq_self]
  exact fun σ hσ => exists_of_mem_W (hK hσ)

/-! ## The symmetries `σ_t` -/

/-- The masks of the nine bitriads. -/
def cmask : List ℕ :=
  [3591, 117583872, 504, 69485064, 26282016, 38306832, 245825, 14684420, 1843330]

/-- The membership test for the nine bitriads. -/
def cin (p : Fin 3 × Fin 3) (x : Fin 27) : Bool :=
  (cmask.getD (3 * p.1.val + p.2.val) 0).testBit x.val

theorem cin_iff : ∀ p x, x ∈ cbf p ↔ cin p x = true := by
  decide +kernel

/-- The pavés, as boolean tests. -/
def zin (k : Fin 3) (x : Fin 27) : Bool :=
  (([16629760, 143815, 117444152] : List ℕ).getD k.val 0).testBit x.val

theorem zin_iff : ∀ k x, x ∈ Zk k ↔ zin k x = true := by
  decide +kernel

/-- For every triangle `{a, b, c}` of `X_k` a bijection `f` such that `σ_t` acts as `swf k f`. -/
theorem tri_exch : ∀ k : Fin 3, ∀ a b c : Fin 27, zin k a = true → zin k b = true →
    mt a b = true → zin k c = true → mt b c = true → mt a c = true →
    ∃ f : Equiv.Perm (Fin 3), ∀ x : Fin 27, ∀ p, cin p x = true →
      cin (swf k f p) (symB mt a b c x) = true := by
  decide +kernel

/-- For every bijection `f` a triangle `{a, b, c}` of `X_k` such that `σ_t` acts as `swf k f`. -/
theorem exch_tri : ∀ k : Fin 3, ∀ f : Equiv.Perm (Fin 3), ∃ a : Fin 27, zin k a = true ∧
    ∃ b, zin k b = true ∧ mt a b = true ∧ ∃ c, zin k c = true ∧ mt b c = true ∧ mt a c = true ∧
    ∀ x : Fin 27, ∀ p, cin p x = true → cin (swf k f p) (symB mt a b c x) = true := by
  decide +kernel

theorem card_cbf : ∀ p, (cbf p).card = 6 := by
  decide +kernel

/-- An automorphism that sends each bitriad `p` into the bitriad `σ p` is in `stabT` and acts
as `σ`. -/
theorem bitHom_eq {u : C ≃g C} {σ : Equiv.Perm (Fin 3 × Fin 3)} (hu : u ∈ stabT)
    (h : ∀ p, ∀ x ∈ cbf p, u x ∈ cbf (σ p)) : bitHom ⟨u, hu⟩ = σ := by
  refine Equiv.ext fun p => cbf_inj ?_
  rw [bitHom_apply]
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact h p x hx
  · rw [Finset.card_image_of_injective _ u.injective, card_cbf, card_cbf]

theorem gens_mem {k : Fin 3} {u : C ≃g C} (hu : u ∈ gensOn (Zk k)) : u ∈ stabT := by
  -- transport to `X₀`
  have h0 : ∀ v ∈ gensOn X₀, v ∈ stabT := fun v hv => stabOf_le <| by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact symOn_X₀ (Subgroup.subset_closure hv) hx
    · rw [Finset.card_image_of_injective _ v.injective]
  obtain ⟨h, hh, e⟩ := stabT_trans (mem_T0.2 ⟨k, rfl⟩)
  have h1 := gens_image h⁻¹ hu
  rw [← e] at h1
  have e2 : (X₀.image h).image (h⁻¹ : C ≃g C) = X₀ := image_symm h X₀
  rw [e2] at h1
  have h2 := mul_mem (mul_mem hh (h0 _ h1)) (inv_mem hh)
  have e3 : h * (h⁻¹ * u * h⁻¹⁻¹) * h⁻¹ = u := by group
  rwa [e3] at h2

/-- **Page 57.** For a triangle `t` of `X_α`, `σ_t` is identity on `I_α` and exchanges `I_β`
and `I_γ` by a bijection and its inverse. -/
@[montpellier "74, 57"]
theorem page57_symmetry {k : Fin 3} {u : C ≃g C} (hu : u ∈ gensOn (Zk k)) :
    ∃ f, bitHom ⟨u, gens_mem hu⟩ = swf k f := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, hs⟩ := id hu
  obtain ⟨f, hf⟩ := tri_exch k a b c ((zin_iff _ _).1 ha) ((zin_iff _ _).1 hb)
    ((adj_iff _ _).1 hab) ((zin_iff _ _).1 hc) ((adj_iff _ _).1 hbc) ((adj_iff _ _).1 hac)
  refine ⟨f, bitHom_eq _ fun p x hx => ?_⟩
  rw [isSg_apply hs hab hbc hac, cin_iff]
  exact hf x p ((cin_iff _ _).1 hx)

/-- **Page 56, (15).** Every bijection between `I_β` and `I_γ` comes from a triangle of `X_α`. -/
@[montpellier "74, 56"]
theorem page56_15 (k : Fin 3) (f : Equiv.Perm (Fin 3)) :
    ∃ u, ∃ hu : u ∈ gensOn (Zk k), bitHom ⟨u, gens_mem hu⟩ = swf k f := by
  obtain ⟨a, ha, b, hb, hab, c, hc, hbc, hac, hf⟩ := exch_tri k f
  have hab := (adj_iff _ _).2 hab
  have hbc := (adj_iff _ _).2 hbc
  have hac := (adj_iff _ _).2 hac
  have hs := isSg_sg c27_axioms.1 c27_axioms.2 hab hbc hac
  refine ⟨_, ⟨a, b, c, (zin_iff _ _).2 ha, (zin_iff _ _).2 hb, (zin_iff _ _).2 hc, hab, hbc, hac,
    hs⟩, bitHom_eq _ fun p x hx => ?_⟩
  rw [isSg_apply hs hab hbc hac, cin_iff]
  exact hf x p ((cin_iff _ _).1 hx)

/-- The group generated by the symmetries of the triangles of the three `X_α`. -/
noncomputable def exG : Subgroup (C ≃g C) := Subgroup.closure {u | ∃ k, u ∈ gensOn (Zk k)}

theorem exG_eq : exG = pull Wev := by
  have e1 : (Subgroup.closure {u : stabT | ∃ k, u.val ∈ gensOn (Zk k)}).map bitHom = Wev := by
    rw [MonoidHom.map_closure, ← closure_swf, Ex]
    congr 1
    ext σ
    constructor
    · rintro ⟨u, ⟨k, hu⟩, rfl⟩
      obtain ⟨f, hf⟩ := page57_symmetry hu
      exact ⟨k, f, hf⟩
    · rintro ⟨k, f, rfl⟩
      obtain ⟨u, hu, e⟩ := page56_15 k f
      exact ⟨⟨u, gens_mem hu⟩, ⟨k, hu⟩, e⟩
  rw [pull, ← e1, Subgroup.comap_map_eq_self_of_injective bitHom_injective,
    MonoidHom.map_closure, exG]
  congr 1
  ext u
  constructor
  · rintro ⟨k, hu⟩
    exact ⟨⟨u, gens_mem hu⟩, ⟨k, hu⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu

/-- The group generated by the symmetries of the triangles of the three `X_α` is contained in the
group of the automorphisms that respect the partition; it is of order `648` and of index 2 in it.

This corrects the assertion of p. 57 (`page57_fails`). -/
theorem page57_group : exG ≤ stabT ∧ Nat.card exG = 648 ∧ exG.relIndex stabT = 2 := by
  have h1 : exG ≤ stabT := exG_eq ▸ pull_le _
  have h2 : Nat.card exG = 648 := by rw [exG_eq, card_pull Wev_le, card_Wev]
  refine ⟨h1, h2, ?_⟩
  have h := Subgroup.card_mul_index (exG.subgroupOf stabT)
  rw [card_stabT, Nat.card_congr (Subgroup.subgroupOfEquivOfLe h1).toEquiv, h2] at h
  change (exG.subgroupOf stabT).index = 2
  omega

/-- **Page 57.** The page says that the symmetries of the triangles of the `X_α` generate the group
of all the automorphisms of `Δ` that leave the partition `S = ⋃ X_α` invariant: they do not
(`page57_group`: they generate a subgroup of index 2). -/
@[montpellier "74, 57"]
theorem page57_fails : exG ≠ stabT := fun h => by
  have h1 := page57_group.2.1
  rw [h, card_stabT] at h1
  omega

/-! ## The triangles of one pavé -/

/-- The automorphisms that respect the partition, keep `X₀` and act trivially on the set `I₀` of
the « trois orbites » of `X₀`. -/
def fixG : Subgroup (C ≃g C) where
  carrier := {g | g ∈ stabT ∧ X₀.image g = X₀ ∧ ∀ d ∈ diagT X₀, d.image g = d}
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_, fun d hd => ?_⟩
    · change X₀.image (a ∘ b) = X₀
      rw [← Finset.image_image, hb.2.1, ha.2.1]
    · change d.image (a ∘ b) = d
      rw [← Finset.image_image, hb.2.2 d hd, ha.2.2 d hd]
  one_mem' := ⟨one_mem _, Finset.image_id, fun _ _ => Finset.image_id⟩
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, ?_, fun d hd => ?_⟩
    · have h := image_symm a X₀
      rwa [ha.2.1] at h
    · have h := image_symm a d
      rwa [ha.2.2 d hd] at h

theorem fixG_eq : fixG = pull W0 := by
  ext g
  rw [mem_pull]
  constructor
  · rintro ⟨h, -, hd⟩
    refine ⟨h, wr_eq ▸ bitHom_mem _, fun j => cbf_inj ?_⟩
    rw [bitHom_apply]
    exact hd _ (cb_mem' 0 j)
  · rintro ⟨h, hW, h0⟩
    refine ⟨h, ?_, fun d hd => ?_⟩
    · have e := act_fst h (0, 0)
      have e' : act g (0, 0) = (0, 0) := h0 0
      rw [e'] at e
      have e1 := πf_spec h 0
      have e2 : πf g 0 = 0 := e.symm
      rw [e2] at e1
      exact e1.symm
    · have hd' : d ∈ diagT (Zk 0) := hd
      rw [diagT_Zk] at hd'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd'
      have e := bitHom_apply ⟨g, h⟩ (0, j)
      rw [h0 j] at e
      exact e.symm

/-- The automorphisms that respect the partition, keep `X₀` and act trivially on `I₀` form a group
of order `72`; the symmetries of the triangles of `X₀` generate a subgroup of order `36` of it.

This corrects the second assertion of p. 57 (`page57_fixed_fails`). -/
theorem page57_fixed : Nat.card fixG = 72 ∧ symOn X₀ ≤ fixG ∧ Nat.card (symOn X₀) = 36 := by
  have hW : W0 ≤ W := fun _ h => h.1
  refine ⟨by rw [fixG_eq, card_pull hW, card_W0], ?_, card_symOn⟩
  rw [symOn_eq, Subgroup.closure_le]
  intro u hu
  have hu' : u ∈ gensOn (Zk 0) := hu
  obtain ⟨f, hf⟩ := page57_symmetry hu'
  rw [SetLike.mem_coe, fixG_eq, mem_pull]
  refine ⟨gens_mem hu', ?_⟩
  rw [hf]
  exact ⟨⟨_, _, rfl⟩, fun j => rfl⟩

/-- **Page 57.** The page says that the subgroup generated by the symmetries of the triangles of
`X_α`, `α` fixed, is formed of the automorphisms that leave the partition and `X_α` invariant and
act trivially on `π(X_α) ≃ I_α`: it is a proper subgroup of that group (`page57_fixed`). -/
@[montpellier "74, 57"]
theorem page57_fixed_fails : symOn X₀ ≠ fixG := fun h => by
  have h1 := page57_fixed.2.2
  rw [h, page57_fixed.1] at h1
  omega

/-! ## The Sylow subgroup of page 52 -/

/-- The automorphisms that respect the partition, a circular order on each `I_α` and a circular
order on the set of the `X_α`. -/
noncomputable def cycG : Subgroup (C ≃g C) := pull Wcyc

theorem Wcyc_le : Wcyc ≤ W := fun _ ⟨π, g, e, _⟩ => ⟨π, g, e⟩

theorem Wnor_le : Wnor ≤ W := fun _ ⟨π, g, e, _⟩ => ⟨π, g, e⟩

theorem card_cycG : Nat.card cycG = 81 := (card_pull Wcyc_le).trans card_Wcyc

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem fact_card : 81 = 3 ^ (Nat.card (C ≃g C)).factorization 3 := by
  have h : (51840 : ℕ).factorization 3 = 4 := by
    have h1 : (3 ^ 4 * 640).factorization 3 = 4 := by
      rw [Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        Nat.prime_three.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    exact h1
  rw [card_aut_c27, h]
  norm_num

/-- **Page 52.** The elements of the group of order `3⁴ 2⁴` that respect circular orders on the
`I_α` and on `Λ` form a Sylow `3`-subgroup of `Aut Δ`. -/
@[montpellier "74, 52"]
theorem page52_sylow : ∃ P : Sylow 3 (C ≃g C), (P : Subgroup (C ≃g C)) = cycG :=
  ⟨Sylow.ofCard cycG (card_cycG.trans fact_card), Sylow.coe_ofCard _ _⟩

/-- The number of the lines of the bitriad `p` that meet `x`. -/
def cnt (x : Fin 27) (p : Fin 3 × Fin 3) : ℕ := ((cbf p).filter fun z => mt x z = true).card

/-- The two bitriads that contain three lines meeting `x`, as a mask on the nine bitriads. -/
def hmask : List ℕ :=
  [65, 257, 129, 12, 36, 20, 68, 260, 132, 9, 33, 17, 130, 258, 72, 96, 80, 66, 264, 288, 272, 136,
    160, 144, 18, 34, 10]

/-- The test `cnt x p = 3`, read on `hmask`. -/
def hit (x : Fin 27) (p : Fin 3 × Fin 3) : Bool :=
  (hmask.getD x.val 0).testBit (3 * p.1.val + p.2.val)

theorem cnt_eq : ∀ x p, cnt x p = if hit x p then 3 else 2 := by
  decide +kernel

theorem cnt_act {g : C ≃g C} (hg : g ∈ stabT) (x : Fin 27) (p : Fin 3 × Fin 3) :
    cnt (g x) (bitHom ⟨g, hg⟩ p) = cnt x p := by
  rw [cnt, bitHom_apply, Finset.filter_image, Finset.card_image_of_injective _ g.injective]
  simp only [mt_map]
  rfl

/-- Two elements of `X_k` are exchanged by an element of the form `(i, j) ↦ (i, j + t i)`. -/
theorem rot_trans : ∀ k : Fin 3, ∀ x y : Fin 27, zin k x = true → zin k y = true →
    ∃ t : Fin 3 → Fin 3, ∀ p : Fin 3 × Fin 3,
      hit y (p.1, (finRotate 3 ^ (t p.1 : ℕ)) p.2) = hit x p := by
  decide +kernel

/-- The subgroup of `cycG` that keeps each `X_α`. -/
noncomputable def baseG : Subgroup (C ≃g C) := pull Wbase

theorem baseG_trans {k : Fin 3} {x y : Fin 27} (hx : x ∈ Zk k) (hy : y ∈ Zk k) :
    ∃ q ∈ baseG, q x = y := by
  obtain ⟨t, ht⟩ := rot_trans k x y ((zin_iff _ _).1 hx) ((zin_iff _ _).1 hy)
  have hW : el 1 (fun i => finRotate 3 ^ (t i : ℕ)) ∈ Wbase :=
    ⟨el_mem_Wcyc.2 ⟨Commute.one_left _, fun i => (comm_rot _).2 ⟨_, rfl⟩⟩, fun _ => rfl⟩
  obtain ⟨q, hq⟩ := exists_of_mem_W (Wcyc_le hW.1)
  refine ⟨q.val, mem_pull.2 ⟨q.property, hq ▸ hW⟩, cb_sep _ _ fun i j => ?_⟩
  change cnt (q.val x) (i, j) = cnt y (i, j)
  obtain ⟨p, hp⟩ := (bitHom q).surjective (i, j)
  have e : bitHom q p = (p.1, (finRotate 3 ^ (t p.1 : ℕ)) p.2) := by rw [hq]; rfl
  rw [← hp, cnt_act q.property x p, e, cnt_eq, cnt_eq, ht p]

theorem baseG_keep {q : C ≃g C} (hq : q ∈ baseG) (k : Fin 3) : (Zk k).image q = Zk k := by
  obtain ⟨h, h1⟩ := mem_pull.1 hq
  have e := act_fst h (k, 0)
  have e' : (act q (k, 0)).1 = k := h1.2 (k, 0)
  rw [e'] at e
  have e1 := πf_spec h k
  have e2 : πf q k = k := e.symm
  rw [e2] at e1
  exact e1.symm

theorem Zk_cover : ∀ x : Fin 27, ∃ k, zin k x = true := by
  decide

theorem card_Zk : ∀ k, (Zk k).card = 9 ∧ (Zk k).Nonempty := by
  decide

/-- An automorphism that normalises `baseG` respects the partition, the `X_α` being the orbits of
`baseG`. -/
theorem mem_stabT_of_base {g : C ≃g C} (hg : ∀ q ∈ baseG, g * q * g⁻¹ ∈ baseG) (k : Fin 3) :
    (Zk k).image g ∈ T0 := by
  obtain ⟨x, hx⟩ := (card_Zk k).2
  obtain ⟨l, hl⟩ := Zk_cover (g x)
  have hl := (zin_iff _ _).2 hl
  refine mem_T0.2 ⟨l, (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q, hq, rfl⟩ := baseG_trans hx hz
    have h := baseG_keep (hg q hq) l
    rw [← h, Finset.mem_image]
    refine ⟨g x, hl, ?_⟩
    change g (q (g.symm (g x))) = g (q x)
    rw [g.symm_apply_apply]
  · rw [Finset.card_image_of_injective _ g.injective, (card_Zk k).1, (card_Zk l).1]

theorem baseG_le : baseG ≤ cycG := fun g h => by
  obtain ⟨h1, h2⟩ := mem_pull.1 h
  exact mem_pull.2 ⟨h1, h2.1⟩

/-- `baseG` is formed of the elements of `cycG` that commute with their conjugates in `cycG`. -/
theorem mem_baseG {x : C ≃g C} (hx : x ∈ cycG) :
    x ∈ baseG ↔ ∀ q ∈ cycG, x * (q * x * q⁻¹) = q * x * q⁻¹ * x := by
  obtain ⟨h1, h2⟩ := mem_pull.1 hx
  have key := mem_Wbase_iff h2
  constructor
  · intro h q hq
    obtain ⟨h3, h4⟩ := mem_pull.1 hq
    obtain ⟨_, h5⟩ := mem_pull.1 h
    have e := key.1 h5 _ h4
    have e' : bitHom (⟨x, h1⟩ * (⟨q, h3⟩ * ⟨x, h1⟩ * ⟨q, h3⟩⁻¹)) =
        bitHom (⟨q, h3⟩ * ⟨x, h1⟩ * ⟨q, h3⟩⁻¹ * ⟨x, h1⟩) := by
      simp only [map_mul, map_inv]
      exact e
    exact congrArg Subtype.val (bitHom_injective e')
  · intro h
    refine mem_pull.2 ⟨h1, key.2 fun σ hσ => ?_⟩
    obtain ⟨q, rfl⟩ := exists_of_mem_W (Wcyc_le hσ)
    have e := h q.val (mem_pull.2 ⟨q.property, hσ⟩)
    have e' : (⟨x, h1⟩ : stabT) * (q * ⟨x, h1⟩ * q⁻¹) = q * ⟨x, h1⟩ * q⁻¹ * ⟨x, h1⟩ :=
      Subtype.ext e
    have e2 := congrArg bitHom e'
    simp only [map_mul, map_inv] at e2
    exact e2

theorem normalizer_le_stabT : Subgroup.normalizer (cycG : Set (C ≃g C)) ≤ stabT := by
  have key : ∀ g ∈ Subgroup.normalizer (cycG : Set (C ≃g C)), ∀ Z ∈ T0, Z.image g ∈ T0 := by
    intro g hg Z hZ
    obtain ⟨k, rfl⟩ := mem_T0.1 hZ
    have hn := Subgroup.mem_normalizer_iff.1 hg
    refine mem_stabT_of_base (fun x hx => ?_) k
    have hx' := baseG_le hx
    refine (mem_baseG ((hn x).1 hx')).2 fun q hq => ?_
    have hq' : g⁻¹ * q * g ∈ cycG := by
      refine (hn _).2 ?_
      have e : g * (g⁻¹ * q * g) * g⁻¹ = q := by group
      rwa [e]
    have e := (mem_baseG hx').1 hx _ hq'
    have e1 : g * x * g⁻¹ * (q * (g * x * g⁻¹) * q⁻¹) =
        g * (x * (g⁻¹ * q * g * x * (g⁻¹ * q * g)⁻¹)) * g⁻¹ := by group
    have e2 : q * (g * x * g⁻¹) * q⁻¹ * (g * x * g⁻¹) =
        g * (g⁻¹ * q * g * x * (g⁻¹ * q * g)⁻¹ * x) * g⁻¹ := by group
    rw [e1, e2, e]
  exact fun g hg => mem_stabT (key g hg) (key g⁻¹ (inv_mem hg))

/-- The normaliser of `cycG` in `Aut Δ`: the automorphisms that respect the partition, and respect
all the circular orders of the `I_α` or reverse all of them. -/
theorem normalizer_cycG : Subgroup.normalizer (cycG : Set (C ≃g C)) = pull Wnor := by
  have conj (g x : stabT) : bitHom (g * x * g⁻¹) = bitHom g * bitHom x * (bitHom g)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
  ext g
  rw [mem_pull]
  constructor
  · intro hg
    have h := normalizer_le_stabT hg
    refine ⟨h, (normalizes_iff (wr_eq ▸ bitHom_mem _)).1 fun σ hσ => ?_⟩
    obtain ⟨q, rfl⟩ := exists_of_mem_W (Wcyc_le hσ)
    have h1 := (Subgroup.mem_normalizer_iff.1 hg q.val).1 (mem_pull.2 ⟨q.property, hσ⟩)
    obtain ⟨h2, h3⟩ := mem_pull.1 h1
    rw [← conj]
    exact h3
  · rintro ⟨h, hN⟩
    have key : ∀ k : stabT, bitHom k ∈ Wnor → ∀ x ∈ cycG, k.val * x * k.val⁻¹ ∈ cycG := by
      intro k hk x hx
      obtain ⟨h1, h2⟩ := mem_pull.1 hx
      have h3 := (normalizes_iff (wr_eq ▸ bitHom_mem k)).2 hk _ h2
      rw [← conj] at h3
      exact mem_pull.2 ⟨_, h3⟩
    refine Subgroup.mem_normalizer_iff.2 fun x => ⟨key ⟨g, h⟩ hN x, fun hx => ?_⟩
    have h4 := key (⟨g, h⟩⁻¹) (by rw [map_inv]; exact inv_mem hN) _ hx
    have e : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
    rw [← e]
    exact h4

/-- Every Sylow `3`-subgroup of `Aut Δ` has a normaliser of order `324`. -/
theorem card_normalizer_sylow (P : Sylow 3 (C ≃g C)) :
    Nat.card P = 81 ∧ Nat.card (Subgroup.normalizer (P : Set (C ≃g C))) = 324 := by
  obtain ⟨Q, hQ⟩ := page52_sylow
  have hQ' : (Q : Set (C ≃g C)) = cycG := congrArg SetLike.coe hQ
  constructor
  · rw [Nat.card_congr (P.equiv Q).toEquiv, ← card_cycG, ← hQ]
  · have h1 := P.card_eq_index_normalizer
    rw [Q.card_eq_index_normalizer] at h1
    have h2 := Subgroup.card_mul_index (Subgroup.normalizer (P : Set (C ≃g C)))
    rw [← h1, ← Subgroup.card_mul_index (Subgroup.normalizer (Q : Set (C ≃g C)))] at h2
    rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) h2,
      hQ', normalizer_cycG, card_pull Wnor_le, card_Wnor]

/-- **Page 52, margin.** The page says that this Sylow subgroup is its own normaliser: no Sylow
`3`-subgroup of `Aut Δ` is (`card_normalizer_sylow`: `81` against `324`). -/
@[montpellier "74, 52"]
theorem page52_normalizer_fails (P : Sylow 3 (C ≃g C)) :
    Subgroup.normalizer (P : Set (C ≃g C)) ≠ P := fun h => by
  have h1 := (card_normalizer_sylow P).2
  rw [h] at h1
  have h2 := (card_normalizer_sylow P).1
  rw [h1] at h2
  omega

/-- The group `stabT` of the automorphisms that respect the partition is its own normaliser. -/
theorem normalizer_stabT : Subgroup.normalizer (stabT : Set (C ≃g C)) = stabT := by
  refine le_antisymm (fun g hg => ?_) Subgroup.le_normalizer
  obtain ⟨P, hP⟩ := page52_sylow
  have h1 : (P : Subgroup (C ≃g C)) ≤ stabT := hP ▸ pull_le _
  have h2 : ((g • P : Sylow 3 (C ≃g C)) : Subgroup (C ≃g C)) ≤ stabT := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 hg x).1 (h1 hx)
  obtain ⟨s, hs⟩ := MulAction.exists_smul_eq stabT ((g • P).subtype h2) (P.subtype h1)
  rw [Sylow.smul_subtype] at hs
  have h3 := Sylow.subtype_injective hs
  have h4 : (s.val * g) • P = P := by
    rw [mul_smul]
    exact h3
  have h5 := Sylow.smul_eq_iff_mem_normalizer.1 h4
  have h6 : (P : Set (C ≃g C)) = cycG := congrArg SetLike.coe hP
  rw [h6] at h5
  exact (Subgroup.mul_mem_cancel_left _ s.property).1 (normalizer_le_stabT h5)

end Grothendieck.Folder74Exchanges
