/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# Folder 148, pages 1–3: the subgroups given by the markings

The pages define, for a compact oriented surface `X` whose boundary components are torsors under
the circle, a group `SRT(X)` which contains `ℝ^I` and `ℤ^I`, and `SUT(X) = SRT(X)/ℤ^I`, an
extension of the Teichmüller group `T(X)` by `𝕌^I`. A marking `s` of the boundary gives a section
`φ_s` of this extension, and the marked Teichmüller group `S₁T(X, s)` is the inverse image of
`φ_s(T(X))` in `SRT(X)`.

We take the groups as data: `π : E → Q` surjective, with `E = SRT(X)`, `Q = SUT(X)`, and
`ρ : Q → T`, with a section `φ`. The inverse image of `ker ρ`, that is `ker (ρ ∘ π)`, is `ℝ^I`.

* `marked` (p. 2), `marked_mul`, `marked_inf`, `marked_mul_eq_iff` (p. 1): the marked group `S`;
  every element of `E` is a product `sr`, with `s ∈ S` and `r ∈ ℝ^I`, determined up to
  `(s, r) ↦ (sz, z⁻¹r)` with `z ∈ ℤ^I`.
* `marked_conj` (p. 2): the change of marking is an inner automorphism.
* `multimarked_iff` (p. 3): the set `S · ∏ (1/n_i)ℤ` is a subgroup if and only if the orders `n_i`
  are constant on the orbits of the permutations of `I` given by the elements of `S`. The page does
  not state the condition.

The definition of `SRT(X)` from the automorphisms of the surface is not formalised.

## References

* A. Grothendieck, folder 148, pp. 1-3, transcription `transcripts/148/batch-01.fr.tex`. The
  facsimile was read for these pages.
-/

@[expose] public section

open scoped Pointwise

namespace Grothendieck.Folder148

section Marked

variable {E Q T : Type*} [Group E] [Group Q] [Group T] (π : E →* Q) (ρ : Q →* T) (φ : T →* Q)

/-- P. 2: the marked group `S₁T(X, s)`, the inverse image in `SRT(X)` of the image of the section
`φ_s` of the extension `(*)`. -/
@[montpellier "148, 2"]
def marked : Subgroup E := φ.range.comap π

variable {π ρ φ}

/-- P. 1: every element of `SRT(X)` is the product of an element of the marked group and of an
element of `ℝ^I`. -/
@[montpellier "148, 1"]
theorem marked_mul (hπ : Function.Surjective π) (hφ : ρ.comp φ = .id T) (e : E) :
    ∃ s ∈ marked π φ, ∃ r ∈ (ρ.comp π).ker, s * r = e := by
  obtain ⟨s, hs⟩ := hπ (φ (ρ (π e)))
  refine ⟨s, ⟨_, hs.symm⟩, s⁻¹ * e, ?_, mul_inv_cancel_left _ _⟩
  have h : ρ (φ (ρ (π e))) = ρ (π e) := DFunLike.congr_fun hφ _
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_mul, map_mul, map_inv, map_inv, hs, h,
    inv_mul_cancel]

/-- P. 1: the marked group meets `ℝ^I` in `ℤ^I`, the kernel of `SRT(X) → SUT(X)`. -/
@[montpellier "148, 1"]
theorem marked_inf (hφ : ρ.comp φ = .id T) : marked π φ ⊓ (ρ.comp π).ker = π.ker := by
  ext e
  constructor
  · rintro ⟨⟨t, ht⟩, h⟩
    have h1 : ρ (φ t) = t := DFunLike.congr_fun hφ t
    have h2 : ρ (π e) = 1 := h
    rw [← ht, h1] at h2
    rw [MonoidHom.mem_ker, ← ht, h2, map_one]
  · intro h
    have h1 : π e = 1 := h
    exact ⟨⟨1, (map_one φ).trans h1.symm⟩, (congrArg ρ h1).trans (map_one ρ)⟩

/-- P. 1: `S ∧^{ℤ^I} ℝ^I ≃ SRT(X)`, as a statement on the products: two products `sr` and `s'r'`
are equal if and only if `s' = sz`, `r' = z⁻¹r` for an element `z` of `ℤ^I`. -/
@[montpellier "148, 1"]
theorem marked_mul_eq_iff (hφ : ρ.comp φ = .id T) {s s' r r' : E} (hs : s ∈ marked π φ)
    (hs' : s' ∈ marked π φ) (hr : r ∈ (ρ.comp π).ker) (hr' : r' ∈ (ρ.comp π).ker) :
    s * r = s' * r' ↔ ∃ z ∈ π.ker, s' = s * z ∧ r' = z⁻¹ * r := by
  constructor
  · intro h
    have h1 : s⁻¹ * s' = r * r'⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]
    refine ⟨s⁻¹ * s', ?_, (mul_inv_cancel_left _ _).symm, by rw [h1]; group⟩
    have h2 : s⁻¹ * s' ∈ marked π φ ⊓ (ρ.comp π).ker :=
      ⟨(marked π φ).mul_mem ((marked π φ).inv_mem hs) hs',
        h1 ▸ (ρ.comp π).ker.mul_mem hr ((ρ.comp π).ker.inv_mem hr')⟩
    rwa [marked_inf hφ] at h2
  · rintro ⟨z, -, rfl, rfl⟩
    group

/-- P. 2: if `φ_{s'} = int(u) ∘ φ_s`, and if `ũ` lifts `u`, the marked group of `s'` is
`int(ũ) S₁T(X, s)`. -/
@[montpellier "148, 2"]
theorem marked_conj (u : E) : marked π ((MulAut.conj (π u)).toMonoidHom.comp φ) =
    (marked π φ).map (MulAut.conj u).toMonoidHom := by
  ext e
  constructor
  · rintro ⟨t, ht⟩
    have h : π u * φ t * (π u)⁻¹ = π e := ht
    refine ⟨u⁻¹ * e * u, ⟨t, ?_⟩, ?_⟩
    · rw [map_mul, map_mul, ← h, map_inv]
      group
    · change u * (u⁻¹ * e * u) * u⁻¹ = e
      group
  · rintro ⟨e, ⟨t, ht⟩, rfl⟩
    refine ⟨t, ?_⟩
    change π u * φ t * (π u)⁻¹ = π (u * e * u⁻¹)
    rw [ht, map_mul, map_mul, map_inv]

end Marked

/-! ### Multimarkings -/

section Multimarked

variable {E I : Type*} [Group E] (r : Multiplicative (I → ℝ) →* E) (n : I → ℕ)

/-- P. 3: the subgroup `∏ (1/n_i)ℤ` of `ℝ^I`, in `SRT(X)`. -/
@[montpellier "148, 3"]
def fractions : Subgroup E :=
  Subgroup.map r (AddSubgroup.toSubgroup
    { carrier := {x : I → ℝ | ∀ i, ∃ m : ℤ, (n i : ℝ) * x i = m}
      zero_mem' := fun _ => ⟨0, by simp⟩
      add_mem' := fun {x y} hx hy i => by
        obtain ⟨a, ha⟩ := hx i
        obtain ⟨b, hb⟩ := hy i
        exact ⟨a + b, by rw [Pi.add_apply, mul_add, ha, hb, Int.cast_add]⟩
      neg_mem' := fun {x} hx i => by
        obtain ⟨a, ha⟩ := hx i
        exact ⟨-a, by rw [Pi.neg_apply, mul_neg, ha, Int.cast_neg]⟩ })

variable {r n}

theorem mem_fractions {e : E} : e ∈ fractions r n ↔
    ∃ x : I → ℝ, (∀ i, ∃ m : ℤ, (n i : ℝ) * x i = m) ∧ r (.ofAdd x) = e := Iff.rfl

/-- P. 3: the multimarked group `S · ∏ (1/n_i)ℤ`. Here `S` is a subgroup of `SRT(X)` which meets
`ℝ^I` in `ℤ^I`, and an element `s` of `S` acts on `ℝ^I` by a permutation `p s` of the coordinates.
The page calls the product a subgroup; this is so if and only if the order `n` is constant on the
orbits of the permutations `p s`, for instance if `S` does not permute the components. -/
@[montpellier "148, 3"]
theorem multimarked_iff (hn : ∀ i, n i ≠ 0) (S : Subgroup E)
    (hS : ∀ x : I → ℝ, r (.ofAdd x) ∈ S ↔ ∀ i, ∃ m : ℤ, x i = m) (p : S →* Equiv.Perm I)
    (hp : ∀ (s : S) (x : I → ℝ),
      s.val * r (.ofAdd x) * s.val⁻¹ = r (.ofAdd fun i => x ((p s)⁻¹ i))) :
    (∃ H : Subgroup E, (H : Set E) = (S : Set E) * (fractions r n : Set E)) ↔
      ∀ s i, n (p s i) = n i := by
  classical
  constructor
  · rintro ⟨H, hH⟩
    have h1 : ∀ e, e ∈ H ↔ ∃ s ∈ S, ∃ f ∈ fractions r n, s * f = e := fun e => by
      rw [← SetLike.mem_coe, hH, Set.mem_mul]
      rfl
    have h2 : ∀ s i, n i ∣ n (p s i) := by
      intro s j
      have h3 : r (.ofAdd (Pi.single j (n j : ℝ)⁻¹)) ∈ H :=
        (h1 _).2 ⟨1, one_mem _, _, mem_fractions.2 ⟨_, fun i => by
          rcases eq_or_ne i j with rfl | h
          · exact ⟨1, by rw [Pi.single_eq_same, mul_inv_cancel₀ (by exact_mod_cast hn i),
              Int.cast_one]⟩
          · exact ⟨0, by rw [Pi.single_eq_of_ne h, mul_zero, Int.cast_zero]⟩, rfl⟩, one_mul _⟩
      have h4 : s.val ∈ H := (h1 _).2 ⟨_, s.property, 1, one_mem _, mul_one _⟩
      have h5 := mul_mem (mul_mem h4 h3) (inv_mem h4)
      rw [hp] at h5
      obtain ⟨s', hs', f, hf, h6⟩ := (h1 _).1 h5
      obtain ⟨x, hx, rfl⟩ := mem_fractions.1 hf
      have h7 := eq_mul_inv_of_mul_eq h6
      rw [← map_inv r, ← map_mul r] at h7
      rw [h7] at hs'
      obtain ⟨m, hm⟩ := (hS _).1 hs' (p s j)
      obtain ⟨m', hm'⟩ := hx (p s j)
      have h8 : (Pi.single j (n j : ℝ)⁻¹ : I → ℝ) ((p s)⁻¹ (p s j)) - x (p s j) = m :=
        (sub_eq_add_neg _ _).trans hm
      rw [show (p s)⁻¹ (p s j) = j from (p s).symm_apply_apply j, Pi.single_eq_same] at h8
      have h9 : (n j : ℝ) ≠ 0 := by exact_mod_cast hn j
      refine Int.natCast_dvd_natCast.1 ⟨n (p s j) * m + m', ?_⟩
      have h10 : (n (p s j) : ℝ) = n j * (n (p s j) * m + m') := by
        rw [← hm', ← h8]
        field_simp
        ring
      exact_mod_cast h10
    intro s i
    refine Nat.dvd_antisymm ?_ (h2 s i)
    have := h2 s⁻¹ (p s i)
    rwa [map_inv, show (p s)⁻¹ (p s i) = i from (p s).symm_apply_apply i] at this
  · intro h
    have h1 : ∀ s : S, ∀ f ∈ fractions r n, s.val * f * s.val⁻¹ ∈ fractions r n := by
      intro s f hf
      obtain ⟨x, hx, rfl⟩ := mem_fractions.1 hf
      rw [hp]
      refine mem_fractions.2 ⟨_, fun i => ?_, rfl⟩
      obtain ⟨m, hm⟩ := hx ((p s)⁻¹ i)
      refine ⟨m, ?_⟩
      rw [← hm, ← h s ((p s)⁻¹ i), show p s ((p s)⁻¹ i) = i from (p s).apply_symm_apply i]
    refine ⟨S ⊔ fractions r n, Subgroup.coe_mul_of_left_le_normalizer_right S _ ?_⟩
    intro s hs
    refine Subgroup.mem_normalizer_iff.2 fun f => ⟨h1 ⟨s, hs⟩ f, fun hf => ?_⟩
    have h2 := h1 (⟨s, hs⟩⁻¹) _ hf
    have h3 : s⁻¹ * (s * f * s⁻¹) * s⁻¹⁻¹ = f := by group
    exact h3 ▸ h2

end Multimarked

end Grothendieck.Folder148
