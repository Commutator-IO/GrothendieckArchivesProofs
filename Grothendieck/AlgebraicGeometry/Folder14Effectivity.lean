/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Multiset.Bind
public import Mathlib.RingTheory.Adjoin.Tower
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Invariant.Basic
import Grothendieck.Attr

/-!
# Folder 14, pages 2–14: effectivity structures read on the weights of a torus

Statements of the first section of folder 14, « Structure d'effectivité » (transcription
`transcripts/14/batch-01.fr.tex`, second transcription Book II, modernised reading
`transcripts/14/14.modern.tex`). The category of motives `𝓜` and its Galois group `G` are
conjectural; what is formalised is the algebraic core the page reasons with: an object `E` is
read through the weights of `E_ℂ` under a torus, a cocharacter `i` grades `E_ℂ` by the integers
`i(χ)`, `χ` running over the weights.

## The model

`M` is the character group of a torus `T` (on p. 12–14, `M` with `π` acting; on pp. 2–8, the
characters of a maximal torus of `G`). An object is its character, a multiset of weights
`χ ∈ M` (an element of `ℤ(M)^+`, « combinaisons lin. à coeff. ≥ 0 », p. 12). Direct sums add the
multisets, tensor products add the weights pairwise (`tensor`), a subobject has a smaller
multiset. `Λ(-1)` is the weight `ε`, and `E(-n) = E ⊗ Λ(-1)^{⊗ n}` is `tensor E {n • ε}`.
A cocharacter is an additive map `i : M →+ ℤ`, and `⟨i, ε⟩ = i ε`. Conjugating `i` by a Weyl
element or by complex conjugation is `i ∘ σ` for an additive automorphism `σ` of `M`; the class
of objects is stable under `σ` (characters of `G` are Weyl-invariant; `𝓜^+` is defined over `ℚ`).

## Main results

* `zero_mem_Pl`, `add_mem_Pl`, `tensor_mem_Pl`, `mem_Pl_of_le` (p. 4): `Pl(i)` is stable under
  sums, tensor products and subobjects and contains `0`.
* `singleton_mem_Pl_iff` (p. 4): `Λ(-1) ∈ Pl(i)` iff `⟨i, ε⟩ ≥ 0`.
* `exists_twist_mem_Pl` (p. 4, boxed): if `⟨i, ε⟩ > 0`, every object has a twist `E(-n)` in
  `Pl(i)`.
* `isEffective_comp` (p. 4): if the effective objects form a class stable under `σ`, the
  conjugate `i ∘ σ` of an effective cocharacter is effective.
* `isEffectivityStructure_Pl`, `isEffectivityStructure_iInter` (pp. 2, 4): `Pl(i)` for
  `⟨i, ε⟩ > 0`, and finite intersections of such, satisfy the axioms of 4°).
* `cone_add_mem`, `cone_nsmul_mem`, `cone_comp_mem`, `cone_subset_halfSpace`,
  `eff_cone_eff` (p. 8): the cocharacters effective on a class form a cone, stable under the
  automorphisms that preserve the class, in the half-space `ε ≥ 0` when `Λ(-1)` is effective;
  `eff_cone_eff` holds for every family (the formal half of a Galois connection), so the
  structures defined by families of `i` are exactly the closed classes of this connection (our
  reading of his « condition de saturation que nous ne préciserons pas »).
* `cone_eff_ne_even` (p. 8): his « (condition automatiquement satisfaite ?) » has answer no for
  cones: the even multiples of a cocharacter form a cone that is not the cone of the class it
  defines (the saturated cones are the lattice points of closed convex cones; not formalised).
* `exists_twist_mem_eff`, `pos_of_exists_twist_mem_eff` (p. 8, « strictement »): for a finite
  family of cocharacters the twist axiom holds iff `ε` is strictly positive on every non-zero
  member. The margin « ε est intérieur au cône polaire » restates « strictement » in convex
  geometry (for a closed cone); polar cones are not formalised here.
* `finiteType_fixedPoints` (Noether), `finiteType_K` (p. 14): `K(T) = ℤ(M)^π` is a finitely
  generated ring, for a finite group `π` acting on a finitely generated `M`.

## Not formalised

The category of motives, its Galois group, Tannaka duality (the passage from `E` to its weights),
reductive groups, Weyl groups and the scheme `S` of conjugacy classes of cocharacters (p. 6),
the polarisations of p. 12 and the effective characters of p. 14.

## References

* A. Grothendieck, folder 14, pp. 2–14.
-/

@[expose] public section

namespace Grothendieck.Folder14.Effectivity

variable {M : Type*} [AddCommGroup M]

/-- The tensor product of two objects read on their weights: the weights add pairwise. -/
def tensor (E F : Multiset M) : Multiset M :=
  (E ×ˢ F).map fun p => p.1 + p.2

/-- `Pl(i)`: the objects `E` such that `E_ℂ` has `i`-grading in degrees `≥ 0`. -/
def Pl (i : M →+ ℤ) : Set (Multiset M) :=
  {E | ∀ χ ∈ E, 0 ≤ i χ}

theorem mem_tensor {E F : Multiset M} {χ : M} :
    χ ∈ tensor E F ↔ ∃ a ∈ E, ∃ b ∈ F, a + b = χ := by
  simp [tensor, Multiset.mem_product, and_assoc]

@[simp]
theorem tensor_singleton (E : Multiset M) (a : M) : tensor E {a} = E.map (· + a) := by
  induction E using Multiset.induction_on with
  | empty => simp [tensor]
  | cons x s ih => simp_all [tensor, Multiset.cons_product]

/-- `Pl(i)` contains `0` (p. 4). -/
@[montpellier "14, 4"]
theorem zero_mem_Pl (i : M →+ ℤ) : (0 : Multiset M) ∈ Pl i := by
  simp [Pl]

/-- `Pl(i)` is stable under sums (p. 4). -/
@[montpellier "14, 4"]
theorem add_mem_Pl {i : M →+ ℤ} {E F : Multiset M} (hE : E ∈ Pl i) (hF : F ∈ Pl i) :
    E + F ∈ Pl i := by
  intro χ hχ
  rcases Multiset.mem_add.mp hχ with h | h
  exacts [hE χ h, hF χ h]

/-- `Pl(i)` is stable under subobjects (p. 4). -/
@[montpellier "14, 4"]
theorem mem_Pl_of_le {i : M →+ ℤ} {E F : Multiset M} (hFE : F ≤ E) (hE : E ∈ Pl i) :
    F ∈ Pl i :=
  fun χ hχ => hE χ (Multiset.mem_of_le hFE hχ)

/-- `Pl(i)` is stable under `⊗` (p. 4). -/
@[montpellier "14, 4"]
theorem tensor_mem_Pl {i : M →+ ℤ} {E F : Multiset M} (hE : E ∈ Pl i) (hF : F ∈ Pl i) :
    tensor E F ∈ Pl i := by
  intro χ hχ
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_tensor.mp hχ
  rw [map_add]
  exact add_nonneg (hE a ha) (hF b hb)

/-- `Λ(-1) ∈ Pl(i)` iff `⟨i, ε⟩ ≥ 0` (p. 4). -/
@[montpellier "14, 4"]
theorem singleton_mem_Pl_iff {i : M →+ ℤ} {ε : M} : ({ε} : Multiset M) ∈ Pl i ↔ 0 ≤ i ε := by
  simp [Pl]

/-- A larger twist stays in `Pl(i)` when `⟨i, ε⟩ ≥ 0`. -/
theorem twist_mem_Pl_of_le {i : M →+ ℤ} {ε : M} (hε : 0 ≤ i ε) {E : Multiset M} {n m : ℕ}
    (hnm : n ≤ m) (h : tensor E {n • ε} ∈ Pl i) : tensor E {m • ε} ∈ Pl i := by
  intro χ hχ
  simp only [tensor_singleton, Multiset.mem_map] at hχ
  obtain ⟨a, ha, rfl⟩ := hχ
  have h1 := h (a + n • ε) (by simp only [tensor_singleton]; exact Multiset.mem_map_of_mem _ ha)
  simp only [map_add, map_nsmul, nsmul_eq_mul] at h1 ⊢
  have hnm' : (n : ℤ) ≤ m := by exact_mod_cast hnm
  nlinarith [mul_le_mul_of_nonneg_right hnm' hε]

/-- (p. 4, boxed) If `⟨i, ε⟩ > 0`, every object `E` has a twist `E(-n) = E ⊗ Λ(-1)^{⊗ n}` in
`Pl(i)`. -/
@[montpellier "14, 4"]
theorem exists_twist_mem_Pl {i : M →+ ℤ} {ε : M} (hε : 0 < i ε) (E : Multiset M) :
    ∃ n : ℕ, tensor E {n • ε} ∈ Pl i := by
  refine ⟨(E.map fun χ => (i χ).natAbs).sum, ?_⟩
  intro χ hχ
  simp only [tensor_singleton, Multiset.mem_map] at hχ
  obtain ⟨a, ha, rfl⟩ := hχ
  have hle : (i a).natAbs ≤ (E.map fun χ => (i χ).natAbs).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun χ => (i χ).natAbs) ha)
  have hle' : ((i a).natAbs : ℤ) ≤ ((E.map fun χ => (i χ).natAbs).sum : ℕ) := by
    exact_mod_cast hle
  simp only [map_add, map_nsmul, nsmul_eq_mul]
  have habs : -(i a) ≤ ((i a).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]; exact neg_le_abs _
  have hN : (0 : ℤ) ≤ ((E.map fun χ => (i χ).natAbs).sum : ℕ) := Int.natCast_nonneg _
  have hmul : (((E.map fun χ => (i χ).natAbs).sum : ℕ) : ℤ) ≤
      (((E.map fun χ => (i χ).natAbs).sum : ℕ) : ℤ) * i ε :=
    le_mul_of_one_le_right hN hε
  linarith

/-- An object class `S` makes `i` effective if every object of `S` lies in `Pl(i)` (p. 2). -/
def IsEffective (S : Set (Multiset M)) (i : M →+ ℤ) : Prop :=
  S ⊆ Pl i

/-- (p. 4) If the class of effective objects is stable under the automorphism `σ` of the
character group (conjugation by a Weyl element, or complex conjugation for a class defined over
`ℚ`), the conjugate `i ∘ σ` of an effective cocharacter is effective. -/
@[montpellier "14, 4"]
theorem isEffective_comp {S : Set (Multiset M)} {i : M →+ ℤ} (σ : M ≃+ M)
    (hS : ∀ E ∈ S, E.map σ ∈ S) (hi : IsEffective S i) :
    IsEffective S (i.comp σ.toAddMonoidHom) := by
  intro E hE χ hχ
  exact hi (hS E hE) (σ χ) (Multiset.mem_map_of_mem _ hχ)

/-- The axioms of 4°) (p. 2) for a class of effective objects: stable under sums, `⊗`,
subobjects, containing `0` and `Λ(-1)`, and every object has an effective twist `E(-n)`. -/
structure IsEffectivityStructure (ε : M) (S : Set (Multiset M)) : Prop where
  zero_mem : 0 ∈ S
  add_mem : ∀ {E F}, E ∈ S → F ∈ S → E + F ∈ S
  tensor_mem : ∀ {E F}, E ∈ S → F ∈ S → tensor E F ∈ S
  le_mem : ∀ {E F}, F ≤ E → E ∈ S → F ∈ S
  lambda_mem : {ε} ∈ S
  exists_twist : ∀ E, ∃ n : ℕ, tensor E {n • ε} ∈ S

/-- (p. 4) `Pl(i)` satisfies the axioms of 4°) when `⟨i, ε⟩ > 0`. -/
@[montpellier "14, 4"]
theorem isEffectivityStructure_Pl {i : M →+ ℤ} {ε : M} (hε : 0 < i ε) :
    IsEffectivityStructure ε (Pl i) where
  zero_mem := zero_mem_Pl i
  add_mem := add_mem_Pl
  tensor_mem := tensor_mem_Pl
  le_mem := mem_Pl_of_le
  lambda_mem := singleton_mem_Pl_iff.mpr hε.le
  exists_twist := exists_twist_mem_Pl hε

/-- The class `eff C = ⋂_{i ∈ C} Pl(i)` defined by a family `C` of cocharacters. -/
def eff (C : Set (M →+ ℤ)) : Set (Multiset M) :=
  {E | ∀ i ∈ C, E ∈ Pl i}

/-- The cocharacters effective on a class `S`. -/
def cone (S : Set (Multiset M)) : Set (M →+ ℤ) :=
  {i | IsEffective S i}

/-- (p. 8, « strictement ») For a finite family of cocharacters on which `ε` is strictly
positive, every object has a twist in `eff C`. -/
@[montpellier "14, 8"]
theorem exists_twist_mem_eff {C : Set (M →+ ℤ)} (hC : C.Finite) {ε : M}
    (hε : ∀ i ∈ C, 0 < i ε) (E : Multiset M) : ∃ n : ℕ, tensor E {n • ε} ∈ eff C := by
  classical
  choose! n hn using fun i (hi : i ∈ C) => exists_twist_mem_Pl (hε i hi) E
  refine ⟨hC.toFinset.sup n, fun i hi => ?_⟩
  exact twist_mem_Pl_of_le (hε i hi).le
    (Finset.le_sup (f := n) (hC.mem_toFinset.mpr hi)) (hn i hi)

/-- (pp. 2, 4) A finite intersection of `Pl(i)` with `⟨i, ε⟩ > 0` satisfies the axioms of 4°)
(« Prenant des intersections … on trouve des `𝓜^+` satisfaisant aux axiomes »). -/
@[montpellier "14, 4"]
theorem isEffectivityStructure_iInter {C : Set (M →+ ℤ)} (hC : C.Finite) {ε : M}
    (hε : ∀ i ∈ C, 0 < i ε) : IsEffectivityStructure ε (eff C) where
  zero_mem := fun i _ => zero_mem_Pl i
  add_mem := fun hE hF i hi => add_mem_Pl (hE i hi) (hF i hi)
  tensor_mem := fun hE hF i hi => tensor_mem_Pl (hE i hi) (hF i hi)
  le_mem := fun hFE hE i hi => mem_Pl_of_le hFE (hE i hi)
  lambda_mem := fun i hi => singleton_mem_Pl_iff.mpr (hε i hi).le
  exists_twist := exists_twist_mem_eff hC hε

/-- (p. 8, converse) If every object has a twist in `eff C`, then `ε` is strictly positive on
every non-zero member of `C`. -/
@[montpellier "14, 8"]
theorem pos_of_exists_twist_mem_eff {C : Set (M →+ ℤ)} {ε : M}
    (h : ∀ E : Multiset M, ∃ n : ℕ, tensor E {n • ε} ∈ eff C) {i : M →+ ℤ} (hi : i ∈ C)
    (hi0 : i ≠ 0) : 0 < i ε := by
  obtain ⟨χ, hχ⟩ : ∃ χ, i χ < 0 := by
    by_contra! hall
    apply hi0
    ext χ
    have h1 := hall χ
    have h2 := hall (-χ)
    simp only [map_neg, neg_nonneg] at h2
    simp only [AddMonoidHom.zero_apply]
    omega
  obtain ⟨n, hn⟩ := h {χ}
  have := hn i hi (χ + n • ε) (by simp)
  simp only [map_add, map_nsmul, nsmul_eq_mul] at this
  by_contra! hle
  linarith [mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hle]

/-- (p. 8) The cocharacters effective on a class form a cone: they contain `0`… -/
@[montpellier "14, 8"]
theorem zero_mem_cone (S : Set (Multiset M)) : (0 : M →+ ℤ) ∈ cone S :=
  fun _ _ _ _ => le_rfl

/-- … are stable under addition… -/
@[montpellier "14, 8"]
theorem cone_add_mem {S : Set (Multiset M)} {i j : M →+ ℤ} (hi : i ∈ cone S)
    (hj : j ∈ cone S) : i + j ∈ cone S :=
  fun _ hE χ hχ => add_nonneg (hi hE χ hχ) (hj hE χ hχ)

/-- … and under multiplication by integers `n ≥ 0`. -/
@[montpellier "14, 8"]
theorem cone_nsmul_mem {S : Set (Multiset M)} {i : M →+ ℤ} (hi : i ∈ cone S) (n : ℕ) :
    n • i ∈ cone S := by
  intro E hE χ hχ
  simpa [AddMonoidHom.nsmul_apply, smul_eq_mul] using
    mul_nonneg (Int.natCast_nonneg n) (hi hE χ hχ)

/-- (p. 8) The cone is stable under the automorphisms of `M` that preserve the class (the
`π₁`-invariance). -/
@[montpellier "14, 8"]
theorem cone_comp_mem {S : Set (Multiset M)} (σ : M ≃+ M) (hS : ∀ E ∈ S, E.map σ ∈ S)
    {i : M →+ ℤ} (hi : i ∈ cone S) : i.comp σ.toAddMonoidHom ∈ cone S :=
  isEffective_comp σ hS hi

/-- (p. 6, p. 8) When `Λ(-1)` is effective, the cone lies in the half-space `ε ≥ 0`. -/
@[montpellier "14, 6"]
theorem cone_subset_halfSpace {S : Set (Multiset M)} {ε : M} (hε : {ε} ∈ S) :
    cone S ⊆ {i | 0 ≤ i ε} :=
  fun _ hi => singleton_mem_Pl_iff.mp (hi hε)

/-- A family `C` is contained in the cone of the class it defines. -/
theorem subset_cone_eff (C : Set (M →+ ℤ)) : C ⊆ cone (eff C) :=
  fun _ hi _ hE => hE _ hi

/-- A class is contained in the class defined by its cone. -/
theorem subset_eff_cone (S : Set (Multiset M)) : S ⊆ eff (cone S) :=
  fun _ hE _ hi => hi hE

/-- (p. 8) Saturation: the class defined by a family of cocharacters is recovered from its
cone; this holds for every family `C`. The structures of the form `⋂ Pl(i)` correspond to
the cones `cone S` that are closed in this sense. -/
theorem eff_cone_eff (C : Set (M →+ ℤ)) : eff (cone (eff C)) = eff C := by
  apply le_antisymm
  · exact fun E hE i hi => hE i (subset_cone_eff C hi)
  · exact subset_eff_cone _

/-- (p. 8) « condition automatiquement satisfaite ? »: no. On `M = ℤ`, the even non-negative
multiples of the identity form a cone (it contains `0` and is stable under sums and multiples by
`n ≥ 0`), but the cone of the class it defines also contains the identity. -/
@[montpellier "14, 8"]
theorem cone_eff_ne_even :
    cone (eff {i : ℤ →+ ℤ | ∃ n : ℕ, i = (2 * n) • AddMonoidHom.id ℤ}) ≠
      {i : ℤ →+ ℤ | ∃ n : ℕ, i = (2 * n) • AddMonoidHom.id ℤ} := by
  intro h
  have hid : AddMonoidHom.id ℤ ∈
      cone (eff {i : ℤ →+ ℤ | ∃ n : ℕ, i = (2 * n) • AddMonoidHom.id ℤ}) := by
    intro E hE χ hχ
    have h2 := hE (2 • AddMonoidHom.id ℤ) ⟨1, by norm_num⟩ χ hχ
    simp only [AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, nsmul_eq_mul] at h2
    simp only [AddMonoidHom.id_apply]
    omega
  rw [h] at hid
  obtain ⟨n, hn⟩ := hid
  have h1 := congrArg (fun f : ℤ →+ ℤ => f 1) hn
  simp only [AddMonoidHom.id_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h1
  push_cast at h1
  omega

/-- Noether's theorem: the invariants of a finite group of automorphisms of a finitely
generated algebra over a noetherian ring form a finitely generated algebra. -/
theorem finiteType_fixedPoints (A C G : Type*) [CommRing A] [IsNoetherianRing A] [CommRing C]
    [Algebra A C] [Algebra.FiniteType A C] [Group G] [Finite G] [MulSemiringAction G C]
    [SMulCommClass G A C] : Algebra.FiniteType A (FixedPoints.subalgebra A C G) := by
  let B := FixedPoints.subalgebra A C G
  have : Algebra.IsIntegral B C := Algebra.IsInvariant.isIntegral B C G
  have : Algebra.FiniteType B C := Algebra.FiniteType.of_restrictScalars_finiteType A B C
  have : Module.Finite B C := Algebra.IsIntegral.finite
  exact ⟨fg_of_fg_of_fg A B C Algebra.FiniteType.out Module.Finite.fg_top
    Subtype.val_injective⟩

attribute [local instance] AddMonoidAlgebra.comapMulSemiringAction

/-- (p. 14) `K(T) = ℤ(M)^π` is a finitely generated ring (« Anneau de type fini sur `ℤ` »):
for a finitely generated character group `M` and a finite group `π` acting on it, the
invariants of `π` in the ring of virtual characters `ℤ[M]` form a finitely generated
`ℤ`-algebra. -/
@[montpellier "14, 14"]
theorem finiteType_K (π : Type*) [Group π] [Finite π] [DistribMulAction π M] [AddGroup.FG M] :
    Algebra.FiniteType ℤ (FixedPoints.subalgebra ℤ (AddMonoidAlgebra ℤ M) π) := by
  have : SMulCommClass π ℤ (AddMonoidAlgebra ℤ M) := AddMonoidAlgebra.comapSMulCommClass
  have : AddMonoid.FG M := AddGroup.fg_iff_addMonoid_fg.mp inferInstance
  exact finiteType_fixedPoints ℤ (AddMonoidAlgebra ℤ M) π

end Grothendieck.Folder14.Effectivity
