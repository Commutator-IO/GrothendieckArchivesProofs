/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_2Loops
import Grothendieck.Attr

/-!
# Folders 140-2 and 140-3: the automorphisms of a profinite loop group that respect the loops

The groups are the profinite loop groups of type `(g, ν)`, `ν ≥ 1`, `2g + ν ≥ 3`, of
`Folder140_2Loops`; the pages about `Π̂_{0,3}` are the case `(0, 3)`.

## What is defined and proved

* `IsLoopBasis.mem_iff_transporter`, `IsLoopBasis.normalizer_eq`: the transporter of `L_i^d` into
  `L_i` and the normaliser of `L_i` in an extension of the group (140-2, pages 68 and 83).
* `autLac`, `OutLac`: the group of the automorphisms that permute the loop subgroups, and its
  quotient by the inner ones, `Autext_lac` (140-2, page 490). `IsLoopBasis.existsUnique_perm`: such
  an automorphism induces a permutation of the classes `[L_i]`. `autLacFix`: those that fix each
  class.
* `IsLoopBasis.conj_smul_eq_iff`, `IsLoopBasis.stabiliser_quotient`: the stabiliser `M[i]` of `L_i`
  meets the inner automorphisms in `L_i`, and `M[i]/L_i` is `M` modulo the inner automorphisms
  (140-3, pages 210 and 211).
* `powHat`, `IsLoopBasis.multiplier_eq`: powers with exponents in `Ẑ`, and the fact that an
  automorphism that respects the loops has the same multiplier on all of them. Pages 115 and 116
  have it for discrete groups, by the isomorphisms `T_π → L_i`; the proof here is ours.

The homomorphism from the Galois group of `ℚ` to `Autext_lac(Π̂_{0,3})` is not defined here.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-2, pp. 68, 83, 490; cote 140-3, pp. 210, 211;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_2

universe u

variable {π : Type u} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]

/-! ### The transporter of `L_i^d` into `L_i`, pages 68 and 83 -/

section Transporter

variable {E : Type*} [Group E] {g n : ℕ} {x y : Fin g → π} {l : Fin (n + 1) → π}

/-- Page 68, where it is a question. Let `π` be a normal subgroup of `E` (here `ι : π → E` is
injective with normal image), `L_i ⊂ π` a loop subgroup and `E_i ⊂ E` a subgroup that normalises
`L_i`, contains it, and maps onto `E/π`. For every `d ≥ 1`, the elements of `E` that conjugate
`L_i^d` into `L_i` are those of `E_i`. Proved for `π` a profinite loop group of type `(g, ν)`, `ν ≥
1`, `2g + ν ≥ 3`. -/
@[montpellier "140-2, 68"]
theorem IsLoopBasis.mem_iff_transporter [CompactSpace π] [TotallyDisconnectedSpace π]
    (h : IsLoopBasis x y l) (ha : 3 ≤ 2 * g + (n + 1)) (i : Fin (n + 1)) {ι : π →* E}
    (hι : Function.Injective ι) [ι.range.Normal] {Ei : Subgroup E}
    (hL : (closedZpowers (l i)).map ι ≤ Ei)
    (hN : Ei ≤ Subgroup.normalizer ((closedZpowers (l i)).map ι : Set E))
    (hS : Ei ⊔ ι.range = ⊤) {d : ℕ} (hd : d ≠ 0) (e : E) :
    e ∈ Ei ↔ ∀ c ∈ closedZpowers (l i), e * ι c ^ d * e⁻¹ ∈ (closedZpowers (l i)).map ι := by
  constructor
  · intro he c hc
    have := (Subgroup.mem_normalizer_iff.1 (hN he) _).1 (Subgroup.mem_map_of_mem ι hc)
    rw [← conj_pow]
    exact pow_mem this d
  · intro he
    obtain ⟨β, hβ, _, ⟨a, rfl⟩, hβa⟩ : ∃ β ∈ Ei, ∃ a ∈ ι.range, a * β = e := by
      have h1 : e ∈ ι.range ⊔ Ei := by rw [sup_comm, hS]; trivial
      obtain ⟨a, ha, β, hβ, h2⟩ := Subgroup.mem_sup_of_normal_left.1 h1
      exact ⟨β, hβ, a, ha, h2⟩
    -- `β` permutes `L_i`; let `c` be the element of `L_i` with `β c β⁻¹ = l_i`
    have h1 := (Subgroup.mem_normalizer_iff.1 (inv_mem (hN hβ)) _).1
      (Subgroup.mem_map_of_mem ι (mem_closedZpowers (l i)))
    obtain ⟨c, hc, hcβ⟩ := h1
    have h2 : β * ι c ^ d * β⁻¹ = ι (l i ^ d) := by
      rw [← conj_pow, hcβ, map_pow]
      congr 1
      group
    have h3 := he c hc
    rw [← hβa, mul_inv_rev, mul_assoc (ι a), mul_assoc (ι a), ← mul_assoc _ β⁻¹, h2,
      ← mul_assoc] at h3
    obtain ⟨c', hc', h4⟩ := h3
    have h5 : a * l i ^ d * a⁻¹ ∈ closedZpowers (l i) := by
      have : c' = a * l i ^ d * a⁻¹ := hι (by rw [h4, map_mul, map_mul, map_inv])
      rwa [← this]
    have h6 : l i ^ d ≠ 1 := fun h1 => h.loop_ne_one ha i
      (h.isFreeProfinite.eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨d, by omega, h1⟩))
    have h7 := h.mem_of_conj_mem ha i h6 (pow_mem (mem_closedZpowers _) d) h5
    rw [← hβa]
    exact mul_mem (hL (Subgroup.mem_map_of_mem ι h7)) hβ

/-- Page 83 (« probablement » on the page): with the same hypotheses, the normaliser of `L_i` in `E`
is `E_i`. -/
@[montpellier "140-2, 83"]
theorem IsLoopBasis.normalizer_eq [CompactSpace π] [TotallyDisconnectedSpace π]
    (h : IsLoopBasis x y l) (ha : 3 ≤ 2 * g + (n + 1)) (i : Fin (n + 1)) {ι : π →* E}
    (hι : Function.Injective ι) [ι.range.Normal] {Ei : Subgroup E}
    (hL : (closedZpowers (l i)).map ι ≤ Ei)
    (hN : Ei ≤ Subgroup.normalizer ((closedZpowers (l i)).map ι : Set E))
    (hS : Ei ⊔ ι.range = ⊤) :
    Subgroup.normalizer ((closedZpowers (l i)).map ι : Set E) = Ei := by
  refine le_antisymm (fun e he => ?_) hN
  refine (h.mem_iff_transporter ha i hι hL hN hS one_ne_zero e).2 fun c hc => ?_
  rw [pow_one]
  exact (Subgroup.mem_normalizer_iff.1 he _).1 (Subgroup.mem_map_of_mem ι hc)

end Transporter

/-! ### Automorphisms that respect the loops -/

/-- The loop subgroups: all the conjugates of the `L_i`, the closed subgroups generated by the
`l_i`. -/
def loopSubgroups {ν : ℕ} (l : Fin ν → π) : Set (Subgroup π) :=
  {H | ∃ i a, H = (closedZpowers (l i)).map (MulAut.conj a).toMonoidHom}

/-- `Aut_lac(π)`: the automorphisms of the topological group `π` that permute the loop subgroups.
They may permute the classes `[L_i]`. -/
def autLac {ν : ℕ} (l : Fin ν → π) : Subgroup (MulAut π) where
  carrier := {u | (Continuous u ∧ Continuous (u⁻¹ : MulAut π)) ∧
    ∀ H : Subgroup π, H.map u.toMonoidHom ∈ loopSubgroups l ↔ H ∈ loopSubgroups l}
  one_mem' := ⟨⟨continuous_id, continuous_id⟩, fun H => by
    change H.map (MonoidHom.id π) ∈ _ ↔ _
    rw [Subgroup.map_id]⟩
  mul_mem' {u v} hu hv := ⟨⟨hu.1.1.comp hv.1.1, by
      rw [mul_inv_rev]
      exact hv.1.2.comp hu.1.2⟩, fun H => by
    rw [← hv.2 H, ← hu.2 (H.map v.toMonoidHom), Subgroup.map_map]
    rfl⟩
  inv_mem' {u} hu := ⟨⟨hu.1.2, by rw [inv_inv]; exact hu.1.1⟩, fun H => by
    rw [← hu.2, Subgroup.map_map]
    have : u.toMonoidHom.comp (u⁻¹ : MulAut π).toMonoidHom = MonoidHom.id π := by
      ext z
      exact u.apply_symm_apply z
    rw [this, Subgroup.map_id]⟩

lemma map_conj_mem_loopSubgroups {ν : ℕ} {l : Fin ν → π} {H : Subgroup π}
    (hH : H ∈ loopSubgroups l) (a : π) :
    H.map (MulAut.conj a).toMonoidHom ∈ loopSubgroups l := by
  obtain ⟨i, b, rfl⟩ := hH
  refine ⟨i, a * b, ?_⟩
  rw [Subgroup.map_map, map_mul]
  rfl

/-- The inner automorphisms are in `Aut_lac(π)`. -/
lemma conj_mem_autLac {ν : ℕ} (l : Fin ν → π) (a : π) : MulAut.conj a ∈ autLac l := by
  have hc (a : π) : Continuous (MulAut.conj a) := by
    change Continuous fun x => a * x * a⁻¹
    fun_prop
  refine ⟨⟨hc a, by rw [← map_inv]; exact hc _⟩, fun H => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := map_conj_mem_loopSubgroups h a⁻¹
    have h2 : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom = MonoidHom.id π := by
      ext z
      change a⁻¹ * (a * z * a⁻¹) * a⁻¹⁻¹ = z
      group
    rwa [Subgroup.map_map, h2, Subgroup.map_id] at h1
  · exact map_conj_mem_loopSubgroups h a

/-- The inner automorphisms, as a subgroup of `Aut_lac(π)`. -/
def innLac {ν : ℕ} (l : Fin ν → π) : Subgroup (autLac l) :=
  (MulAut.conj (G := π)).range.subgroupOf (autLac l)

instance {ν : ℕ} (l : Fin ν → π) : (innLac l).Normal := by
  refine ⟨?_⟩
  rintro ⟨u, hu⟩ ⟨a, ha⟩ ⟨v, hv⟩
  refine ⟨v a, ?_⟩
  change MulAut.conj (v a) = v * u * v⁻¹
  have ha' : MulAut.conj a = u := ha
  rw [← ha']
  ext z
  change v a * z * (v a)⁻¹ = v (a * v⁻¹ z * a⁻¹)
  rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self]

/-- Page 490: `Autext_lac(π) = Aut_lac(π)/Int(π)`, the group of outer automorphisms that respect the
loop structure. For `(g, ν) = (0, 3)` this is the target of the homomorphism of Théorème 1.
Page 490 does not define the notation; that the classes `[L_i]` may be permuted is our reading. -/
@[montpellier "140-2, 490"]
abbrev OutLac {ν : ℕ} (l : Fin ν → π) : Type u := autLac l ⧸ innLac l

section Perm

variable [CompactSpace π] [TotallyDisconnectedSpace π] {g n : ℕ} {x y : Fin g → π}
  {l : Fin (n + 1) → π}

omit [CompactSpace π] [TotallyDisconnectedSpace π] in
lemma exists_loop_image {u : MulAut π} (hu : u ∈ autLac l) (i : Fin (n + 1)) :
    ∃ j a, (closedZpowers (l i)).map u.toMonoidHom =
      (closedZpowers (l j)).map (MulAut.conj a).toMonoidHom :=
  (hu.2 _).2 ⟨i, 1, by
    rw [map_one]
    exact (Subgroup.map_id _).symm⟩

/-- An element of `Aut_lac(π)` permutes the classes `[L_i]`: there is one and only one permutation
`s` of the set of indices such that `u(L_i)` is conjugate to `L_{s(i)}` for every `i`. -/
theorem IsLoopBasis.existsUnique_perm (h : IsLoopBasis x y l) (ha : 3 ≤ 2 * g + (n + 1))
    {u : MulAut π} (hu : u ∈ autLac l) :
    ∃! s : Equiv.Perm (Fin (n + 1)), ∀ i, ∃ a, (closedZpowers (l i)).map u.toMonoidHom =
      (closedZpowers (l (s i))).map (MulAut.conj a).toMonoidHom := by
  -- two loop subgroups in the same conjugacy class have the same index
  have key {i j : Fin (n + 1)} {a b : π}
      (hij : (closedZpowers (l i)).map (MulAut.conj a).toMonoidHom =
        (closedZpowers (l j)).map (MulAut.conj b).toMonoidHom) : i = j := by
    by_contra hne
    have h1 : a * l i * a⁻¹ ∈ (closedZpowers (l j)).map (MulAut.conj b).toMonoidHom :=
      hij ▸ Subgroup.mem_map_of_mem (MulAut.conj a).toMonoidHom (mem_closedZpowers (l i))
    obtain ⟨c, hc, h2⟩ := h1
    have h3 : b * c * b⁻¹ = a * l i * a⁻¹ := h2
    refine h.loop_ne_one ha i (h.eq_one_of_conj_mem_of_ne ha hne (a := b⁻¹ * a)
      (mem_closedZpowers _) ?_)
    have h4 : b⁻¹ * a * l i * (b⁻¹ * a)⁻¹ = c := by
      rw [show b⁻¹ * a * l i * (b⁻¹ * a)⁻¹ = b⁻¹ * (a * l i * a⁻¹) * b by group, ← h3]
      group
    rwa [h4]
  choose s a hs using exists_loop_image (l := l) hu
  have hinj : Function.Injective s := fun i j hij => by
    have h1 := hs i
    rw [hij] at h1
    -- `u(L_i)` and `u(L_j)` are conjugate, so `L_i` and `L_j` are
    have h2 := congr_arg (Subgroup.map (MulAut.conj (a j * (a i)⁻¹)).toMonoidHom) h1
    rw [Subgroup.map_map, Subgroup.map_map] at h2
    have h3 : (MulAut.conj (a j * (a i)⁻¹)).toMonoidHom.comp (MulAut.conj (a i)).toMonoidHom =
        (MulAut.conj (a j)).toMonoidHom := by
      ext z
      change a j * (a i)⁻¹ * (a i * z * (a i)⁻¹) * (a j * (a i)⁻¹)⁻¹ = a j * z * (a j)⁻¹
      group
    rw [h3, ← hs j] at h2
    have h4 : (MulAut.conj (a j * (a i)⁻¹)).toMonoidHom.comp u.toMonoidHom =
        u.toMonoidHom.comp (MulAut.conj (u⁻¹ (a j * (a i)⁻¹))).toMonoidHom := by
      ext z
      change a j * (a i)⁻¹ * u z * (a j * (a i)⁻¹)⁻¹ =
        u (u⁻¹ (a j * (a i)⁻¹) * z * (u⁻¹ (a j * (a i)⁻¹))⁻¹)
      rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self]
    rw [h4, ← Subgroup.map_map] at h2
    have h5 := Subgroup.map_injective (f := u.toMonoidHom) u.injective h2
    refine key (a := u⁻¹ (a j * (a i)⁻¹)) (b := 1) (h5.trans ?_)
    rw [map_one]
    exact (Subgroup.map_id _).symm
  refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hinj), fun i => ⟨a i, hs i⟩,
    fun t ht => Equiv.ext fun i => ?_⟩
  obtain ⟨b, hb⟩ := ht i
  exact key (hb.symm.trans (hs i))

end Perm

/-! ### The stabiliser of one loop subgroup -/

section Stabiliser

open scoped Pointwise

omit [TopologicalSpace π] [IsTopologicalGroup π] in
lemma mul_conj_eq (u : MulAut π) (a : π) : u * MulAut.conj a = MulAut.conj (u a) * u := by
  ext z
  change u (a * z * a⁻¹) = u a * u z * (u a)⁻¹
  rw [map_mul, map_mul, map_inv]

/-- `Aut_lac^!(π)`: the elements of `Aut_lac(π)` that fix every class `[L_i]`. Here `u • H` is the
image `u(H)`. -/
def autLacFix {ν : ℕ} (l : Fin ν → π) : Subgroup (MulAut π) where
  carrier := {u | u ∈ autLac l ∧
    ∀ i, ∃ a : π, u • closedZpowers (l i) = MulAut.conj a • closedZpowers (l i)}
  one_mem' := ⟨one_mem _, fun i => ⟨1, by rw [map_one]⟩⟩
  mul_mem' {u v} hu hv := ⟨mul_mem hu.1 hv.1, fun i => by
    obtain ⟨a, ha⟩ := hu.2 i
    obtain ⟨b, hb⟩ := hv.2 i
    exact ⟨u b * a, by rw [mul_smul, hb, ← mul_smul, mul_conj_eq, mul_smul, ha, ← mul_smul,
      ← map_mul]⟩⟩
  inv_mem' {u} hu := ⟨inv_mem hu.1, fun i => by
    obtain ⟨a, ha⟩ := hu.2 i
    refine ⟨u⁻¹ a⁻¹, ?_⟩
    rw [inv_smul_eq_iff, ← mul_smul, mul_conj_eq, MulAut.apply_inv_self, mul_smul, ha, ← mul_smul,
      ← map_mul, inv_mul_cancel, map_one, one_smul]⟩

lemma conj_mem_autLacFix {ν : ℕ} (l : Fin ν → π) (a : π) : MulAut.conj a ∈ autLacFix l :=
  ⟨conj_mem_autLac l a, fun _ => ⟨a, rfl⟩⟩

variable [CompactSpace π] [TotallyDisconnectedSpace π] {g n : ℕ} {x y : Fin g → π}
  {l : Fin (n + 1) → π}

/-- The inner automorphism by `a` maps the loop subgroup `L_i` to itself if and only if `a ∈ L_i`.
This is formula (119) of page 210, `M[0] ∩ Π̂ = L_0`, for the loop groups of type `(g, ν)`, `ν ≥ 1`,
`2g + ν ≥ 3`; the page has `(g, ν) = (0, 3)`. -/
@[montpellier "140-3, 210"]
theorem IsLoopBasis.conj_smul_eq_iff (h : IsLoopBasis x y l) (ha : 3 ≤ 2 * g + (n + 1))
    (i : Fin (n + 1)) (a : π) :
    MulAut.conj a • closedZpowers (l i) = closedZpowers (l i) ↔ a ∈ closedZpowers (l i) := by
  refine ⟨fun h1 => ?_, fun h1 => Subgroup.conj_smul_eq_self_of_mem h1⟩
  refine h.mem_of_conj_mem ha i (h.loop_ne_one ha i) (mem_closedZpowers _) ?_
  have h2 := Subgroup.smul_mem_pointwise_smul _ (MulAut.conj a) _ (mem_closedZpowers (l i))
  rwa [h1] at h2

/-- Page 211, the isomorphism `M[0]/L_0 ≃ N` that precedes the corollary. Let `M` be a group of
automorphisms of `π` that contains the inner ones and whose elements fix the class of `L_i`, and let
`M[i]` be the stabiliser of `L_i` in `M`. Then every element of `M` is the product of an inner
automorphism and an element of `M[i]`; and two elements of `M[i]` differ by an inner automorphism if
and only if they differ by the inner automorphism of an element of `L_i`.

The page has `(g, ν) = (0, 3)`, and for `M` the automorphisms that also commute, up to inner
automorphisms, with `𝔖₃`; the group `autLacFix l` is another example. -/
@[montpellier "140-3, 211"]
theorem IsLoopBasis.stabiliser_quotient (h : IsLoopBasis x y l) (ha : 3 ≤ 2 * g + (n + 1))
    (i : Fin (n + 1)) (M : Subgroup (MulAut π)) (hinn : ∀ a, MulAut.conj a ∈ M)
    (hM : ∀ u ∈ M, ∃ a : π, u • closedZpowers (l i) = MulAut.conj a • closedZpowers (l i)) :
    (∀ u ∈ M, ∃ a : π, ∃ v ∈ M, v • closedZpowers (l i) = closedZpowers (l i) ∧
      u = MulAut.conj a * v) ∧
    ∀ v ∈ M, ∀ v' ∈ M, v • closedZpowers (l i) = closedZpowers (l i) →
      v' • closedZpowers (l i) = closedZpowers (l i) → ∀ a, v' = MulAut.conj a * v →
        a ∈ closedZpowers (l i) := by
  refine ⟨fun u hu => ?_, fun v _ v' _ hv hv' a hva => ?_⟩
  · obtain ⟨a, h1⟩ := hM u hu
    refine ⟨a, (MulAut.conj a)⁻¹ * u, mul_mem (inv_mem (hinn a)) hu, ?_, by group⟩
    rw [mul_smul, h1, inv_smul_smul]
  · refine (h.conj_smul_eq_iff ha i a).1 ?_
    rw [hva, mul_smul, hv] at hv'
    exact hv'

end Stabiliser

/-! ### The multiplier -/

section Multiplier

variable {Z : Type u} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] {z : Z}

/-- For a free profinite group `Z` on one generator `z` (a multiplicative copy of `Ẑ`, `z`
corresponding to `1`), the power `x^λ`, `λ ∈ Z`, of an element `x` of a profinite group: the
continuous homomorphism `Z → π` that sends `z` to `x`. -/
noncomputable def powHat (hz : IsFreeProfinite fun _ : Unit => z) [CompactSpace π]
    [TotallyDisconnectedSpace π] (x : π) : Z →ₜ* π :=
  (hz π fun _ => x).choose

variable (hz : IsFreeProfinite fun _ : Unit => z) [CompactSpace π] [TotallyDisconnectedSpace π]

omit [IsTopologicalGroup Z] in
lemma powHat_self (x : π) : powHat hz x z = x :=
  (hz π fun _ => x).choose_spec.1 ()

omit [IsTopologicalGroup Z] in
/-- Homomorphisms commute with powers. -/
lemma map_powHat {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (φ : π →ₜ* P) (x : π) (c : Z) :
    φ (powHat hz x c) = powHat hz (φ x) c := by
  have : φ.comp (powHat hz x) = powHat hz (φ x) := hz.hom_ext fun _ => by
    change φ (powHat hz x z) = _
    rw [powHat_self, powHat_self]
  exact congr($this c)

lemma powHat_generator [CompactSpace Z] [TotallyDisconnectedSpace Z] (c : Z) :
    powHat hz z c = c := by
  have : powHat hz z = ContinuousMonoidHom.id Z := hz.hom_ext fun _ => powHat_self hz z
  exact congr($this c)

include hz in
lemma closedZpowers_generator [CompactSpace Z] [TotallyDisconnectedSpace Z] :
    closedZpowers z = ⊤ :=
  hz.eq_top_of_isClosed _ (Subgroup.isClosed_topologicalClosure _) fun _ => mem_closedZpowers z

/-- The powers of `x` with exponents in the closed subgroup generated by `c` form the closed
subgroup generated by `x^c`. -/
lemma map_powHat_closedZpowers [CompactSpace Z] (x : π) (c : Z) :
    (closedZpowers c).map (powHat hz x).toMonoidHom = closedZpowers (powHat hz x c) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (mem_closedZpowers _)) ?_
    exact (Subgroup.isClosed_topologicalClosure _).preimage (map_continuous (powHat hz x))
  · refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2
      (Subgroup.mem_map_of_mem _ (mem_closedZpowers c))) ?_
    exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image
      (map_continuous (powHat hz x))).isClosed

/-- Every element of the closed subgroup generated by `x` is a power of `x`. -/
lemma exists_powHat [CompactSpace Z] [TotallyDisconnectedSpace Z] {x c : π}
    (hc : c ∈ closedZpowers x) : ∃ k : Z, powHat hz x k = c := by
  have h1 := map_powHat_closedZpowers hz x z
  rw [powHat_self] at h1
  obtain ⟨k, -, hk⟩ := h1.ge hc
  exact ⟨k, hk⟩

variable [CompactSpace Z] [TotallyDisconnectedSpace Z] {g n : ℕ} {x y : Fin g → π}
  {l : Fin (n + 1) → π}

include hz in
/-- An element of `Aut_lac(π)` has one multiplier: if `u(l_i) = a_i l_{s(i)}^{μ_i} a_i⁻¹` for a
permutation `s`, the exponents `μ_i ∈ Ẑ` are all equal. The common value is the multiplier of `u`;
it is the character that page 183 of 140-3 uses for `(g, ν) = (0, 3)`. -/
theorem IsLoopBasis.multiplier_eq (h : IsLoopBasis x y l) (u : π →ₜ* π)
    (s : Equiv.Perm (Fin (n + 1))) (a : Fin (n + 1) → π) (μ : Fin (n + 1) → Z)
    (hu : ∀ i, u (l i) = a i * powHat hz (l (s i)) (μ i) * (a i)⁻¹) (i j : Fin (n + 1)) :
    μ i = μ j := by
  by_cases hij : i = j
  · rw [hij]
  have hcomm (c d : Z) : c * d = d * c :=
    commute_of_mem (x := z) (by rw [closedZpowers_generator hz]; trivial)
      (by rw [closedZpowers_generator hz]; trivial)
  let _ : CommGroup Z := { (inferInstance : Group Z) with mul_comm := hcomm }
  -- the homomorphism to `Ẑ` that sends `l_{s(i)}` to `1`, `l_{s(j)}` to `-1`, the rest to `0`
  let f : Fin (n + 1) → Z := Pi.mulSingle (s i) z * Pi.mulSingle (s j) z⁻¹
  have hrel {G : Type u} [CommGroup G] (x' y' : Fin g → G) (l' : Fin (n + 1) → G) :
      loopWord x' y' l' = ∏ k, l' k := by
    rw [loopWord, List.prod_ofFn, List.prod_ofFn]
    simp [commutatorElement_def]
  obtain ⟨χ, ⟨-, -, hχ⟩, -⟩ := h.lift Z 1 1 f (by
    rw [hrel]
    simp only [f, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', Finset.mem_univ,
      ite_true, mul_inv_cancel])
  have hsum := congr_arg (fun c => χ (u c)) h.rel
  simp only [map_one] at hsum
  rw [map_loopWord, map_loopWord, hrel] at hsum
  have hk (k : Fin (n + 1)) :
      χ (u (l k)) = Pi.mulSingle (M := fun _ => Z) i (μ i) k *
        Pi.mulSingle (M := fun _ => Z) j (μ j)⁻¹ k := by
    rw [hu, map_mul, map_mul, map_inv, mul_inv_cancel_comm, map_powHat, hχ]
    by_cases h1 : k = i
    · subst h1
      have h2 : f (s k) = z := by
        simp only [f, Pi.mul_apply, Pi.mulSingle_eq_same]
        rw [Pi.mulSingle_eq_of_ne (s.injective.ne hij), mul_one]
      rw [h2, powHat_generator, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one]
    by_cases h2 : k = j
    · subst h2
      have h3 : f (s k) = z⁻¹ := by
        simp only [f, Pi.mul_apply, Pi.mulSingle_eq_same]
        rw [Pi.mulSingle_eq_of_ne (s.injective.ne h1), one_mul]
      have h4 : powHat hz z⁻¹ = ⟨invMonoidHom, continuous_inv⟩ := hz.hom_ext fun _ => by
        rw [powHat_self]
        rfl
      rw [h3, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h1, one_mul]
      exact congr($h4 (μ k))
    · have h3 : f (s k) = 1 := by
        simp only [f, Pi.mul_apply]
        rw [Pi.mulSingle_eq_of_ne (s.injective.ne h1), Pi.mulSingle_eq_of_ne (s.injective.ne h2),
          one_mul]
      have h4 : powHat hz (1 : Z) = ⟨1, continuous_const⟩ := hz.hom_ext fun _ => by
        rw [powHat_self]
        rfl
      rw [h3, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, one_mul]
      exact congr($h4 (μ k))
  simp only [Function.comp_apply, hk, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle',
    Finset.mem_univ, ite_true] at hsum
  exact mul_inv_eq_one.1 hsum

end Multiplier

end Grothendieck.Folder140_2
