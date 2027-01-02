/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 133: the group theory of the formal-group pages (pages 35–53)

Folder 133 of the Montpellier archive, pages 35–53 (transcription `transcripts/133/batch-02.fr.tex`
and `batch-03.fr.tex`, second transcription Book I, scan = page + 1, modernised reading
`transcripts/133/133.modern.tex`, sections V–VII). The pages are about formal groups and
algebraic groups, which Mathlib does not have; what is proved here is the group theory under them,
for abstract groups. `Grothendieck/GroupTheory/Folder133.lean` already proves the two criteria of
pp. 46 and 51–52.

## Main results

* `solution_seq_centre`, `solution_seq_derived` (p. 35, « Solution », corrected): with
  `Π₁ = Cent G ∩ D G` and `Π₀ = G / (Cent G · D G)`, the sequences
  `1 → Π₁ → Cent G → G/D G → Π₀ → 1` and `1 → Π₁ → D G → G/Cent G → Π₀ → 1` are exact, and the
  elements of `D G` fixed by conjugation are `Π₁` (« `D₁^{D₀} = Π₁` »).
  `solution_labels_refuted`: with the page's labels, `L₀ = G/Z(G)` beside `L₁ = Z(G)`, no
  homomorphism `L₁ → L₀` has kernel `Π₁` for `G = ℤ/2`, so the bracket and the arrows of p. 35
  cannot both stand. We change the labels: « `D₁^{D₀} = Π₁` » needs `D₀ = G/Z(G)` acting on
  `D(G)`, and the arcs of p. 36 (`L₁` to `G` marked `D₀`, `D₁` to `G` marked `L₀`) agree if read
  with the convention of p. 45 (an arc from a subgroup to `G` marked by the quotient). Against
  it, one phrase of p. 36, « comme `D₀ ≃ G/(G, G)` » in our reading, cut at the edge of the sheet
  and undecided in the second transcription.
* `commutator_prod_inf_left` (p. 35, the « Dém. » of the Corollary of (II)): if `G ≃ T × G/T` with
  `T` commutative, then `D G ∩ T = {e}`.
* `central_ext_of_sup_eq_top` (p. 41): if `Z` is central, `L` normal and `G = Z·L`, then
  `G → G/Z × G/L` is surjective with central kernel `L ∩ Z` (« `G` est une extension centrale de
  `A × M` par `𝔷` »), and `L → G/Z` is surjective (« `L → M` épi »).
* `fibre_product_of_two_normal` (p. 45): `G / (N ∩ N') ≃ G/N' ×_{G/NN'} G/N`: the map
  `G → G/N' × G/N` has kernel `N ∩ N'` and its image is the fibre product (the « cart » square).
* `le_center_iff_conj_trivial`, `commutator_le_iff_comm` (pp. 45–46): `N'` central iff `G`
  acts trivially on it by conjugation; `N ⊃ D G` iff `G/N` is commutative.
* `commPairing_mul_left` (p. 48): the commutator pairing of a group whose commutators are
  central is multiplicative in each variable; it is alternating and trivial exactly when the
  group is commutative by Mathlib's `commutatorElement_self` and
  `commutatorElement_eq_one_iff_mul_comm`.
* `map_eq_map_iff_of_le` (p. 53, « vérifier »): if `D G ⊂ N`, then `d(N) = D(M)` in `M = G/N'`
  if and only if `N/π₁ = D(K)` in `K = G/π₁`, `π₁ = N ∩ N'`.

## Not formalised

Everything specific to formal groups (p-divisible, a-toric, quasi-unipotent, smooth), to algebraic
groups (Chevalley decomposition, anti-affine subgroup, `Ext¹(A, 𝔷)`, Cartier duality, Picard
schemes), and the obstruction in `H³` and indeterminacy in `H²` of pp. 35 and 45.
-/

@[expose] public section

namespace Grothendieck.Folder133

open Subgroup QuotientGroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Page 35: the « Solution » -/

/-- **Page 35, « Solution », corrected.** `1 → Π₁ → Cent G → G/D G → Π₀ → 1` is exact:
the kernel of `Cent G → G/D G` is `Π₁ = Cent G ∩ D G`, and its image is `(Cent G · D G)/D G`,
whose cokernel is `Π₀ = G/(Cent G · D G)`. A correction of the page's labels, so no page
attribute. -/
theorem solution_seq_centre :
    (∀ c ∈ center G, (mk' (commutator G) c = 1 ↔ c ∈ center G ⊓ commutator G)) ∧
      (center G).map (mk' (commutator G)) = (center G ⊔ commutator G).map (mk' (commutator G)) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · rw [mk'_apply, eq_one_iff, mem_inf]
    exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩
  · rw [Subgroup.map_sup, map_mk'_self, sup_bot_eq]

/-- **Page 35, « Solution », corrected.** `1 → Π₁ → D G → G/Cent G → Π₀ → 1` is exact, and the
elements of `D G` fixed by every inner automorphism are `Π₁` (« `D₁^{D₀} = Π₁` », with `D₀` the
quotient `G/Cent G` acting on `D₁ = D G`). -/
@[montpellier "133, 35"]
theorem solution_seq_derived :
    (∀ c ∈ commutator G, (mk' (center G) c = 1 ↔ c ∈ center G ⊓ commutator G)) ∧
      (commutator G).map (mk' (center G)) = (center G ⊔ commutator G).map (mk' (center G)) ∧
      (∀ c ∈ commutator G, ((∀ g : G, g * c * g⁻¹ = c) ↔ c ∈ center G ⊓ commutator G)) := by
  refine ⟨fun c hc => ?_, ?_, fun c hc => ?_⟩
  · rw [mk'_apply, eq_one_iff, mem_inf]
    exact ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩
  · rw [Subgroup.map_sup, map_mk'_self, bot_sup_eq]
  · rw [mem_inf, mem_center_iff]
    constructor
    · intro h
      refine ⟨fun g => ?_, hc⟩
      have := h g
      calc g * c = g * c * g⁻¹ * g := by group
        _ = c * g := by rw [this]
    · intro h g
      rw [h.1 g, mul_inv_cancel_right]

/-- **Page 35, against the labels of the « Solution ».** The bracket names `L₀ = G/Z(G)` and the
diagram has `1 → Π₁ → L₁ → L₀`, `L₁ = Z(G)`: for `G = ℤ/2` (commutative, so `Z(G) = G`,
`D(G) = 1`, `Π₁ = 1`) no homomorphism `Z(G) → G/Z(G)` has kernel `Π₁`, whatever it is. -/
@[montpellier "133, 35"]
theorem solution_labels_refuted :
    ¬ ∃ d : center (Multiplicative (ZMod 2)) →*
        Multiplicative (ZMod 2) ⧸ center (Multiplicative (ZMod 2)),
      d.ker = (center (Multiplicative (ZMod 2)) ⊓
        commutator (Multiplicative (ZMod 2))).subgroupOf (center (Multiplicative (ZMod 2))) := by
  rintro ⟨d, hd⟩
  have htop : center (Multiplicative (ZMod 2)) = ⊤ :=
    eq_top_iff.mpr fun x _ => mem_center_iff.mpr fun y => mul_comm y x
  have hbot : commutator (Multiplicative (ZMod 2)) = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr
    fun x _ => mem_centralizer_iff.mpr fun y _ => mul_comm y x
  have hq : ∀ x : Multiplicative (ZMod 2) ⧸ center (Multiplicative (ZMod 2)), x = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with | H g => ?_
    rw [eq_one_iff, htop]; exact mem_top g
  let a : center (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative.ofAdd 1, by rw [htop]; exact mem_top _⟩
  have ha : a ∈ d.ker := MonoidHom.mem_ker.mpr (hq _)
  rw [hd, hbot, inf_bot_eq, mem_subgroupOf, mem_bot] at ha
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := ha
  exact absurd h1 (by decide)

/-- **Page 35, the « Dém. » of the Corollary of (II).** If `G ≃ T × G/T` with `T` commutative,
then `D G ∩ T = {e}`: here `G = T × H` and `T` is embedded as `T × {e}`. -/
@[montpellier "133, 35"]
theorem commutator_prod_inf_left (T H : Type*) [CommGroup T] [Group H] :
    commutator (T × H) ⊓ (MonoidHom.inl T H).range = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨t, h⟩ ⟨hc, ⟨t', ht'⟩⟩
  rw [_root_.commutator_def, ← top_prod_top, commutator_prod_prod] at hc
  have h1 : t ∈ ⁅(⊤ : Subgroup T), ⊤⁆ := (mem_prod.mp hc).1
  rw [commutator_eq_bot_iff_le_centralizer.mpr
    (fun x _ => mem_centralizer_iff.mpr fun y _ => mul_comm y x), mem_bot] at h1
  have h2 : h = 1 := (congrArg Prod.snd ht').symm
  rw [h1, h2]
  exact one_mem _

/-! ### Page 41: `G` as a central extension of `A × M` -/

/-- **Page 41.** Let `Z` be central and `L` normal with `G = Z·L` (« `Z → A` épi, donc
`G = Z.L` »). Then `L → M = G/Z` is onto (« `L → M` épi »), and `G → A × M = G/L × G/Z` is onto
with kernel `𝔷 = L ∩ Z`, central: `G` is a central extension of `A × M` by `𝔷`. -/
@[montpellier "133, 41"]
theorem central_ext_of_sup_eq_top {L Z : Subgroup G} [L.Normal] [Z.Normal] (hZ : Z ≤ center G)
    (hLZ : L ⊔ Z = ⊤) :
    Function.Surjective ((mk' Z).comp L.subtype) ∧
      Function.Surjective ((mk' L).prod (mk' Z)) ∧
      ((mk' L).prod (mk' Z)).ker = L ⊓ Z ∧ L ⊓ Z ≤ center G := by
  have hmem : ∀ g : G, ∃ l ∈ L, ∃ z ∈ Z, l * z = g := fun g =>
    mem_sup_of_normal_right.mp (hLZ ▸ mem_top g)
  refine ⟨fun x => ?_, fun ⟨x, y⟩ => ?_, ?_, inf_le_right.trans hZ⟩
  · induction x using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨l, hl, z, hz, rfl⟩ := hmem g
    refine ⟨⟨l, hl⟩, ?_⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, coe_subtype, mk'_apply]
    rw [QuotientGroup.eq]
    simpa using inv_mem hz
  · induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    obtain ⟨l₁, hl₁, z₁, hz₁, rfl⟩ := hmem a
    obtain ⟨l₂, hl₂, z₂, hz₂, rfl⟩ := hmem b
    refine ⟨l₂ * z₁, Prod.ext ?_ ?_⟩
    · simp only [MonoidHom.prod_apply, mk'_apply]
      rw [QuotientGroup.eq]
      have : (l₂ * z₁)⁻¹ * (l₁ * z₁) = z₁⁻¹ * (l₂⁻¹ * l₁) * z₁ := by group
      rw [this]
      have hn := ‹L.Normal›.conj_mem _ (mul_mem (inv_mem hl₂) hl₁) z₁⁻¹
      simpa using hn
    · simp only [MonoidHom.prod_apply, mk'_apply]
      rw [QuotientGroup.eq]
      have : (l₂ * z₁)⁻¹ * (l₂ * z₂) = z₁⁻¹ * z₂ := by group
      rw [this]
      exact mul_mem (inv_mem hz₁) hz₂
  · ext g
    simp [MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.ext_iff]

/-! ### Pages 45–46: two crossed modules from one group -/

/-- **Page 45.** `K = G/π₁ ≃ M ×_{π₀} M'`, `π₁ = N ∩ N'`, `M = G/N'`, `M' = G/N`,
`π₀ = G/NN'`: the map `G → M × M'` has kernel `N ∩ N'`, and its image is the fibre product over
`π₀` (the square marked « cart »). -/
@[montpellier "133, 45"]
theorem fibre_product_of_two_normal (N N' : Subgroup G) [N.Normal] [N'.Normal] :
    ((mk' N').prod (mk' N)).ker = N ⊓ N' ∧
      ∀ a b : G, (∃ g : G, (g : G ⧸ N') = a ∧ (g : G ⧸ N) = b) ↔
        ((a : G ⧸ (N ⊔ N')) = (b : G ⧸ (N ⊔ N'))) := by
  refine ⟨?_, fun a b => ⟨?_, fun h => ?_⟩⟩
  · ext g
    simp only [MonoidHom.mem_ker, MonoidHom.prod_apply, mk'_apply, Prod.mk_eq_one, eq_one_iff,
      mem_inf]
    exact And.comm
  · rintro ⟨g, hga, hgb⟩
    rw [QuotientGroup.eq] at hga hgb ⊢
    have : a⁻¹ * b = (a⁻¹ * g) * (g⁻¹ * b) := by group
    rw [this]
    exact mul_mem (Subgroup.mem_sup_right (by simpa using inv_mem hga)) (Subgroup.mem_sup_left hgb)
  · rw [QuotientGroup.eq, sup_comm] at h
    obtain ⟨z, hz, y, hy, hzy⟩ := mem_sup_of_normal_right.mp h
    refine ⟨a * z, ?_, ?_⟩
    · rw [QuotientGroup.eq]
      have : (a * z)⁻¹ * a = z⁻¹ := by group
      rw [this]
      exact inv_mem hz
    · rw [QuotientGroup.eq]
      have : (a * z)⁻¹ * b = y := by
        calc (a * z)⁻¹ * b = z⁻¹ * (a⁻¹ * b) := by group
          _ = y := by rw [← hzy]; group
      rw [this]
      exact hy

/-- **Pages 45–46.** `N'` is central (`N' ⊂ Cent G`) if and only if `G` acts trivially on it by
conjugation (« `Θ'` triviale »). -/
@[montpellier "133, 45"]
theorem le_center_iff_conj_trivial (N' : Subgroup G) :
    N' ≤ center G ↔ ∀ g : G, ∀ n ∈ N', g * n * g⁻¹ = n := by
  constructor
  · intro h g n hn
    rw [mem_center_iff.mp (h hn) g, mul_inv_cancel_right]
  · intro h n hn
    refine mem_center_iff.mpr fun g => ?_
    calc g * n = g * n * g⁻¹ * g := by group
      _ = n * g := by rw [h g n hn]

/-- **Page 45.** `N ⊃ D G` (« `N` cocentral ») if and only if `M' = G/N` is commutative. -/
@[montpellier "133, 45"]
theorem commutator_le_iff_comm (N : Subgroup G) [N.Normal] :
    commutator G ≤ N ↔ ∀ a b : G ⧸ N, a * b = b * a := by
  constructor
  · intro h a b
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    rw [show (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ by simp only [commutatorElement_def]; group]
    exact h (commutator_mem_commutator (mem_top _) (mem_top _))
  · intro h
    rw [_root_.commutator_def, commutator_le]
    intro g₁ _ g₂ _
    rw [← QuotientGroup.eq_one_iff, ← mk'_apply, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (h _ _)

/-! ### Page 48: the commutator pairing -/

section Pairing

variable {E : Type*} [Group E]

/-- **Page 48.** When the commutators are central (as for a central extension of a commutative
`π₀`), `c_E` is multiplicative in the first variable, hence bilinear. -/
@[montpellier "133, 48"]
theorem commPairing_mul_left (hc : ∀ a b : E, ⁅a, b⁆ ∈ center E) (e e' f : E) :
    ⁅e * e', f⁆ = ⁅e, f⁆ * ⁅e', f⁆ := by
  have h := mem_center_iff.mp (hc e' f)
  calc ⁅e * e', f⁆ = e * (⁅e', f⁆ * (f * e⁻¹ * f⁻¹)) := by
        simp only [commutatorElement_def]; group
    _ = ⁅e', f⁆ * (e * f * e⁻¹ * f⁻¹) := by
        rw [← mul_assoc, h e]; group
    _ = ⁅e', f⁆ * ⁅e, f⁆ := by rw [commutatorElement_def e f]
    _ = ⁅e, f⁆ * ⁅e', f⁆ := (h _).symm

end Pairing

/-! ### Page 53: « vérifier » -/

theorem map_mk'_eq_iff (K A B : Subgroup G) [K.Normal] :
    A.map (mk' K) = B.map (mk' K) ↔ A ⊔ K = B ⊔ K := by
  constructor
  · intro h
    have := congrArg (comap (mk' K)) h
    rwa [comap_map_eq, comap_map_eq, ker_mk'] at this
  · intro h
    have := congrArg (map (mk' K)) h
    rwa [Subgroup.map_sup, Subgroup.map_sup, map_mk'_self, sup_bot_eq, sup_bot_eq] at this

/-- **Page 53, « vérifier ».** If `D G ⊂ N`, then « `λ₀` surjective » in its two forms agree:
`d(N) = D(M)` in `M = G/N'` if and only if `N/π₁ = D(K)` in `K = G/π₁`, `π₁ = N ∩ N'` (the
derived group of a quotient is the image of `D G`, `Subgroup.map_commutator`). -/
@[montpellier "133, 53"]
theorem map_eq_map_iff_of_le (N N' : Subgroup G) [N.Normal] [N'.Normal]
    (hD : commutator G ≤ N) :
    N.map (mk' N') = (commutator G).map (mk' N') ↔
      N.map (mk' (N ⊓ N')) = (commutator G).map (mk' (N ⊓ N')) := by
  rw [map_mk'_eq_iff, map_mk'_eq_iff, sup_eq_left.mpr (inf_le_left : N ⊓ N' ≤ N)]
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le hD inf_le_left)
    have hx' : x ∈ commutator G ⊔ N' := h ▸ Subgroup.mem_sup_left hx
    obtain ⟨d, hd, n, hn, rfl⟩ := mem_sup_of_normal_right.mp hx'
    have hnN : n ∈ N := by
      have := mul_mem (inv_mem (hD hd)) hx
      rwa [inv_mul_cancel_left] at this
    exact mul_mem (Subgroup.mem_sup_left hd) (Subgroup.mem_sup_right ⟨hnN, hn⟩)
  · intro h
    apply le_antisymm
    · rw [h]
      exact sup_le (sup_le le_sup_left (inf_le_right.trans le_sup_right)) le_sup_right
    · exact sup_le_sup_right hD _

end Grothendieck.Folder133
