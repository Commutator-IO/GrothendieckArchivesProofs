/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 65–67: extension of automorphisms from a normal subgroup

Pages 65–67 of folder 140-3 (*La Longue Marche à travers la théorie de Galois*) compare the
automorphisms of `Π̂_{0,3}` and those of the group `𝔊̂⁺_{0,3}`, an extension of `𝔖₃` by `Π̂_{0,3}`.
The argument uses only that the centre of `Π̂_{0,3}` is trivial. It is given here for a normal
subgroup `N` with trivial centre of a group `E`; on the pages `E = 𝔊̂⁺_{0,3}`, `N = Π̂_{0,3}`,
`E/N = 𝔖₃`. That the centre of `Π̂_{0,3}` is trivial is `IsFreeProfinite.center_eq_bot` of
`Folder140_2Profinite`.

## What is proved

* `eq_of_eqOn_normal`: an endomorphism of `E` that induces the identity on `E/N` and a bijection of
  `N` is known by its restriction to `N` (page 65, for automorphisms).
* `existsUnique_extension`: an automorphism of `N` that commutes with the outer action of `E/N`
  extends in one and only one way to an automorphism of `E` that induces the identity on `E/N`
  (pages 66 and 67).
* `continuous_of_restrict`: for topological groups with `N` open, the extension is continuous if the
  automorphism of `N` is.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 65–67; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

variable {E : Type*} [Group E] {N : Subgroup E}

/-- An element of `N` that commutes with `N` is `1` if the centre of `N` is trivial. -/
lemma eq_one_of_center (hZ : Subgroup.center N = ⊥) {n : E} (hn : n ∈ N)
    (h : ∀ x ∈ N, n * x = x * n) : n = 1 := by
  have h1 : (⟨n, hn⟩ : N) ∈ Subgroup.center N :=
    Subgroup.mem_center_iff.2 fun x => Subtype.ext (h x x.property).symm
  rw [hZ, Subgroup.mem_bot] at h1
  exact congr_arg Subtype.val h1

variable [hN : N.Normal]

/-- Page 65: if the centre of the normal subgroup `N` of `E` is trivial, two endomorphisms of `E`
that induce the identity on `E/N` and agree on `N`, where they are bijective, are equal. On the page
`E = 𝔊̂⁺_{0,3}` and `N = Π̂_{0,3}`. -/
@[montpellier "140-3, 65"]
theorem eq_of_eqOn_normal (hZ : Subgroup.center N = ⊥) (u : MulAut N) {v w : E →* E}
    (hv : ∀ x : N, v x = u x) (hw : ∀ x : N, w x = u x) (hv' : ∀ e, v e * e⁻¹ ∈ N)
    (hw' : ∀ e, w e * e⁻¹ ∈ N) : v = w := by
  ext e
  refine inv_mul_eq_one.1 (eq_one_of_center hZ ?_ fun x hx => ?_)
  · have h1 : (v e)⁻¹ * w e = e⁻¹ * ((v e * e⁻¹)⁻¹ * (w e * e⁻¹)) * e⁻¹⁻¹ := by group
    rw [h1]
    exact hN.conj_mem _ (mul_mem (inv_mem (hv' e)) (hw' e)) _
  · -- write `x = u y`; `v` and `w` agree on `e y e⁻¹`
    obtain ⟨y, hy⟩ := u.surjective ⟨x, hx⟩
    have h1 := (hv ⟨e * y * e⁻¹, hN.conj_mem _ y.property e⟩).trans
      (hw ⟨e * y * e⁻¹, hN.conj_mem _ y.property e⟩).symm
    simp only [map_mul, map_inv, hv, hw, hy] at h1
    calc (v e)⁻¹ * w e * x = (v e)⁻¹ * (w e * x * (w e)⁻¹) * w e := by group
      _ = x * ((v e)⁻¹ * w e) := by rw [← h1]; group

/-- Pages 66–67, corollary: let `N` be a normal subgroup of `E` with trivial centre. An automorphism
`u` of `N` such that `u ∘ int(e) ∘ u⁻¹` is, for every `e ∈ E`, the restriction of `int(n e)` for
some `n ∈ N`, that is, which commutes up to inner automorphisms with the action of `E/N`, extends in
one and only one way to an automorphism of `E` that induces the identity on `E/N`. On the page
`E = 𝔊̂⁺_{0,3}`, `N = Π̂_{0,3}` and `E/N = 𝔖₃`.

The page states more: restriction is an isomorphism between the group of these automorphisms of `E`
and the group of these automorphisms of `N`; the statement here is its bijectivity on the side of
`N`. The proposition of page 66, on outer automorphisms, is not stated here. -/
@[montpellier "140-3, 66–67"]
theorem existsUnique_extension (hZ : Subgroup.center N = ⊥) (u : MulAut N)
    (hu : ∀ e, ∃ n ∈ N, ∀ x y : N, (y : E) = e * x * e⁻¹ → (u y : E) = n * e * u x * (n * e)⁻¹) :
    ∃! v : MulAut E, (∀ x : N, v x = u x) ∧ ∀ e, v e * e⁻¹ ∈ N := by
  choose n hnN hn using hu
  have hn' (e : E) (x : N) :
      (u ⟨e * x * e⁻¹, hN.conj_mem _ x.property e⟩ : E) = n e * e * u x * (n e * e)⁻¹ :=
    hn e x _ rfl
  -- `n e * e` is the only element of `N e` that acts as `u ∘ int(e) ∘ u⁻¹`
  have key {e m : E} (hm : m * e⁻¹ ∈ N) (h : ∀ x : N,
      (u ⟨e * x * e⁻¹, hN.conj_mem _ x.property e⟩ : E) = m * u x * m⁻¹) : m = n e * e := by
    refine inv_mul_eq_one.1 (eq_one_of_center hZ ?_ fun x hx => ?_)
    · have h1 : m⁻¹ * (n e * e) = e⁻¹ * ((m * e⁻¹)⁻¹ * n e) * e⁻¹⁻¹ := by group
      rw [h1]
      exact hN.conj_mem _ (mul_mem (inv_mem hm) (hnN e)) _
    · obtain ⟨y, hy⟩ := u.surjective ⟨x, hx⟩
      have h1 := (h y).symm.trans (hn' e y)
      rw [hy] at h1
      change m * x * m⁻¹ = n e * e * x * (n e * e)⁻¹ at h1
      calc m⁻¹ * (n e * e) * x = m⁻¹ * (n e * e * x * (n e * e)⁻¹) * (n e * e) := by group
        _ = x * (m⁻¹ * (n e * e)) := by rw [← h1]; group
  let v : E →* E := MonoidHom.mk' (fun e => n e * e) fun a b => by
    refine (key ?_ fun x => ?_).symm
    · have h1 : n a * a * (n b * b) * (a * b)⁻¹ = n a * (a * n b * a⁻¹) := by group
      rw [h1]
      exact mul_mem (hnN a) (hN.conj_mem _ (hnN b) a)
    · have h1 := hn' a ⟨b * x * b⁻¹, hN.conj_mem _ x.property b⟩
      rw [hn' b x] at h1
      have h2 : (⟨a * b * x * (a * b)⁻¹, hN.conj_mem _ x.property (a * b)⟩ : N) =
          ⟨a * (b * x * b⁻¹) * a⁻¹, hN.conj_mem _ (hN.conj_mem _ x.property b) a⟩ :=
        Subtype.ext (by group)
      rw [h2, h1]
      group
  have hvN (x : N) : v x = u x := by
    refine (key ?_ fun y => ?_).symm
    · exact mul_mem (u x).property (inv_mem x.property)
    · have h1 : (⟨x * y * (x : E)⁻¹, hN.conj_mem _ y.property x⟩ : N) = x * y * x⁻¹ := rfl
      rw [h1, map_mul, map_mul, map_inv]
      rfl
  have hv' (e : E) : v e * e⁻¹ ∈ N := by
    change n e * e * e⁻¹ ∈ N
    rw [mul_inv_cancel_right]
    exact hnN e
  have hinj : Function.Injective v := (injective_iff_map_eq_one v).2 fun e he => by
    have h1 := hv' e
    rw [he, one_mul, inv_mem_iff] at h1
    have h2 := (hvN ⟨e, h1⟩).symm.trans he
    have h3 : (⟨e, h1⟩ : N) = 1 := (map_eq_one_iff u u.injective).1 (Subtype.ext h2)
    exact congr_arg Subtype.val h3
  have hsurj : Function.Surjective v := fun e => by
    obtain ⟨y, hy⟩ := u.surjective ⟨(v e * e⁻¹)⁻¹, inv_mem (hv' e)⟩
    refine ⟨y * e, ?_⟩
    rw [map_mul, hvN, hy]
    change (v e * e⁻¹)⁻¹ * v e = e
    group
  refine ⟨MulEquiv.ofBijective v ⟨hinj, hsurj⟩, ⟨hvN, hv'⟩, fun w hw => ?_⟩
  have h1 := eq_of_eqOn_normal hZ u (v := w.toMonoidHom) (w := v) hw.1 hvN hw.2 hv'
  ext e
  exact congr($h1 e)

omit hN in
/-- If `N` is an open subgroup of the topological group `E`, a homomorphism `v` from `E` that is
continuous on `N` is continuous; so the extension above is continuous when `u` is. -/
lemma continuous_of_restrict [TopologicalSpace E] [IsTopologicalGroup E] (hNo : IsOpen (N : Set E))
    (v : E →* E) (hv : Continuous fun x : N => v x) : Continuous v := by
  refine continuous_of_continuousAt_one v ?_
  have h1 : ContinuousOn v (N : Set E) := continuousOn_iff_continuous_domRestrict.2 hv
  exact h1.continuousAt (hNo.mem_nhds N.one_mem)

end Grothendieck.Folder140_3
