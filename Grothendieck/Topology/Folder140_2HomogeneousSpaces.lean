/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# The groups of a punctured surface and of its points (folder 140-2, pages 211–212, 256, 302–303)

Let `A = A_{g,ν}` be the group of the homeomorphisms of the surface `U = U_{g,ν}`, `A^!` the
subgroup of those which leave each puncture fixed, `A°` the neutral component, and `A^•`,
`A^!_{ν+1}`, `B` the stabilisers of a point `a` of `U` in these groups. Pages 211 and 212 deduce
from the transitivity of `A°` on `U` a description of the discrete groups `Γ = A/A°`,
`Γ^! = A^!/A°`, `𝔖_ν = A/A^!`, and of `π₁(U)`. We have here the part on groups, for any group `A`
which operates on a set `U`, and the part on topological groups, for a homogeneous space. The
surfaces themselves, and the theorem of page 212 (`A°_{g,ν}/A°_{g,ν+1}` is simply connected), are
not treated.

* `quotientStabilizerEquiv`: (32), page 212;
* `homogeneous_bijective`: page 211, the homogeneous spaces of the three groups are the same;
* `pi1Homogeneous`, `pi1Homogeneous_component`: (34), page 212, `B/B° ≃ π₁(U, a)`, under the
  hypothesis that the covering `A°/B°` of `A°/B` is simply connected, the theorem of page 212;
* `quotientQuotient`: (82), page 256: the space `E/A` is the quotient of the Teichmüller space
  `E/A°` by the operation of `Γ = A/A°`;
* `mu_eq`, `delta_pred`: page 256, the two forms of the number `μ`, with the margin;
* `kerEquivQuotient`, `ker_two_punctures`, `ker_one_puncture`: pages 302 and 303, the kernel of
  `π₀(SA_{g,ν}) → Γ^!_{g,ν}` in the abelian cases, from the exact sequence of page 302.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 211, 212, 256, 257, 302, 303, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Homogeneous

open MulAction Topology Pointwise

/-! ### Stabilisers, pages 211 and 212 -/

section Stabilisers

variable {A U : Type*} [Group A] [MulAction A U] (N : Subgroup A)

/-- **Page 212**, (32): let `N` be an invariant subgroup of `A`, transitive on `U`, and let `A_a` be
the stabiliser of a point. Then `A_a/(A_a ∩ N) ≃ A/N`. With `N = A^!` and `N = A°` this gives the
first two lines of (32); the third is the case of `A°` in `A^!`. -/
@[montpellier "140-2, 212"]
def quotientStabilizerEquiv [N.Normal] [IsPretransitive N U] (a : U) :
    stabilizer A a ⧸ N.subgroupOf (stabilizer A a) ≃* A ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rfl)).trans
  (QuotientGroup.quotientKerEquivOfSurjective
    ((QuotientGroup.mk' N).comp (stabilizer A a).subtype) fun g => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      obtain ⟨n, hn⟩ := exists_smul_eq N (g • a) a
      have h1 : (n : A) * g ∈ stabilizer A a := by
        rw [mem_stabilizer_iff, mul_smul]
        exact hn
      refine ⟨⟨n * g, h1⟩, ?_⟩
      change ((n * g : A) : A ⧸ N) = g
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (n : A)).2 n.property, one_mul])

@[simp]
theorem quotientStabilizerEquiv_mk [N.Normal] [IsPretransitive N U] (a : U)
    (g : stabilizer A a) : quotientStabilizerEquiv N a (g : stabilizer A a ⧸ _) = (g : A) := rfl

/-- **Page 211**: if the subgroup `N` of `A` is transitive on `U`, the map of homogeneous spaces
`N/N_a → A/A_a` given by the inclusion is bijective. -/
@[montpellier "140-2, 211"]
theorem homogeneous_bijective [IsPretransitive N U] (a : U) :
    Function.Bijective (Quotient.map' (Subtype.val : N → A) (fun x y h => by
      rw [QuotientGroup.leftRel_apply, mem_stabilizer_iff] at h ⊢
      exact h) : N ⧸ stabilizer N a → A ⧸ stabilizer A a) := by
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    have h1 : (x : A)⁻¹ * y ∈ stabilizer A a := QuotientGroup.eq.1 h
    exact QuotientGroup.eq.2 h1
  · rintro ⟨g⟩
    obtain ⟨n, hn⟩ := exists_smul_eq N a (g • a)
    refine ⟨Quotient.mk'' n, Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)⟩
    rw [mem_stabilizer_iff, mul_smul, ← hn]
    exact inv_smul_smul (n : A) a

end Stabilisers

/-! ### The fundamental group of a homogeneous space, page 212 -/

section Pi1

variable {A : Type*} [Group A] (B : Subgroup A) (N : Subgroup B)

/-- The operation of `B/N` on the right on `A/N`, for an invariant subgroup `N` of `B`. -/
@[reducible]
def rightAction [N.Normal] : MulAction (B ⧸ N)ᵐᵒᵖ (A ⧸ N.map B.subtype) where
  smul b x := Quotient.map₂ (fun (b : B) (x : A) => x * b) (fun b b' hb x x' hx => by
    rw [← Quotient.eq_iff_equiv] at hb hx ⊢
    replace hb : b⁻¹ * b' ∈ N := QuotientGroup.eq.1 hb
    obtain ⟨n, hn, hx⟩ := QuotientGroup.eq.1 hx
    refine QuotientGroup.eq.2 ⟨b⁻¹ * n * b * (b⁻¹ * b'), mul_mem ?_ hb, ?_⟩
    · simpa using (inferInstance : N.Normal).conj_mem n hn b⁻¹
    · replace hx : (n : A) = x⁻¹ * x' := hx
      simp only [map_mul, map_inv, Subgroup.subtype_apply, hx]
      group) b.unop x
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (QuotientGroup.mk (s := N.map B.subtype)) (mul_one x)
  mul_smul := by
    rintro ⟨⟨b⟩⟩ ⟨⟨b'⟩⟩ ⟨x⟩
    exact congrArg (QuotientGroup.mk (s := N.map B.subtype)) (mul_assoc x b' b).symm

/-- The projection `A/N → A/B`. -/
def proj : A ⧸ N.map B.subtype → A ⧸ B :=
  Subgroup.quotientMapOfLE (Subgroup.map_subtype_le N)

variable [TopologicalSpace A] [IsTopologicalGroup A]

/-- **Page 212**: `A/N → A/B` is a Galois covering of group `B/N`, if `N` is an open invariant
subgroup of `B`. -/
@[montpellier "140-2, 212"]
theorem isQuotientCoveringMap_proj [N.Normal] (hN : IsOpen (N : Set B)) :
    letI := rightAction B N
    IsQuotientCoveringMap (proj B N) (B ⧸ N)ᵐᵒᵖ := by
  let _ := rightAction B N
  have hc : Continuous (proj B N) := continuous_quot_lift _ continuous_quotient_mk'
  have hsmul : ∀ (b : B) (x : A), MulOpposite.op (b : B ⧸ N) • (x : A ⧸ N.map B.subtype) =
      ((x * b : A) : A ⧸ N.map B.subtype) := fun _ _ => rfl
  refine ⟨IsQuotientMap.of_comp continuous_quotient_mk' hc
    (isQuotientMap_quotient_mk' (s := QuotientGroup.leftRel B)), ⟨?_⟩, ?_, ?_⟩
  · rintro ⟨⟨b⟩⟩
    exact continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_mul_const (b : A)))
  · rintro ⟨x⟩ ⟨y⟩
    constructor
    · intro h
      have h1 : x⁻¹ * y ∈ B := QuotientGroup.eq.1 h
      refine ⟨MulOpposite.op ((⟨x⁻¹ * y, h1⟩⁻¹ : B) : B ⧸ N), ?_⟩
      refine (hsmul _ y).trans (congrArg _ ?_)
      simp
    · rintro ⟨⟨⟨b⟩⟩, h⟩
      refine (congrArg (proj B N) h).symm.trans (QuotientGroup.eq.2 ?_)
      simp
  · rintro ⟨x⟩
    obtain ⟨W, hW, hWN⟩ := isOpen_induced_iff.1 hN
    have h1 : W ∈ 𝓝 (1 : A) := hW.mem_nhds (by
      have h2 : (1 : B) ∈ Subtype.val ⁻¹' W := hWN ▸ N.one_mem
      exact h2)
    obtain ⟨V, hV, hVW⟩ := exists_nhds_split_inv h1
    let m : A → A ⧸ N.map B.subtype := QuotientGroup.mk
    refine ⟨m '' ((fun v => x * v⁻¹) '' V), ?_, ?_⟩
    · have h2 := ((Homeomorph.inv A).trans (Homeomorph.mulLeft x)).isOpenMap.image_mem_nhds hV
      rw [show ((Homeomorph.inv A).trans (Homeomorph.mulLeft x)) 1 = x by simp] at h2
      exact (QuotientGroup.isOpenMap_coe (N := N.map B.subtype)).image_mem_nhds h2
    · rintro ⟨⟨b⟩⟩ ⟨_, ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩, ⟨_, ⟨w, hw, rfl⟩, h2⟩⟩
      -- `b ∈ B` and `v w⁻¹ ∈ b N` is in `W`
      have h3 : (x * w⁻¹)⁻¹ * (x * v⁻¹ * b) ∈ N.map B.subtype := QuotientGroup.eq.1 h2
      obtain ⟨n, hn, h4⟩ := h3
      replace h4 : (n : A) = (x * w⁻¹)⁻¹ * (x * v⁻¹ * b) := h4
      have h5 : v / w = ((b * n⁻¹ : B) : A) := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, h4, div_eq_mul_inv]
        group
      have h6 : b * n⁻¹ ∈ N := by
        have h7 : b * n⁻¹ ∈ Subtype.val ⁻¹' W := by
          rw [Set.mem_preimage, ← h5]
          exact hVW v hv w hw
        rw [hWN] at h7
        exact h7
      have h7 : b ∈ N := by simpa using mul_mem h6 hn
      exact congrArg MulOpposite.op ((QuotientGroup.eq_one_iff b).2 h7)

/-- **Page 212**, corollaire, (34): `B/N ≃ π₁(A/B)`, if the covering `A/N` of `A/B` is simply
connected. On the page `A = A°_{g,ν}` operates on `U_{g,ν} = A/B`, `N` is the neutral component of
`B`, and the hypothesis is the theorem of the page, for `(g, ν) ≠ (1, 0)`, `(0, 2)`. The theorem is
not proved here. -/
@[montpellier "140-2, 212"]
def pi1Homogeneous [N.Normal] (hN : IsOpen (N : Set B))
    [SimplyConnectedSpace (A ⧸ N.map B.subtype)] :
    FundamentalGroup (A ⧸ B) (1 : A) ≃* B ⧸ N :=
  letI := rightAction B N
  ((isQuotientCoveringMap_proj B N hN).fundamentalGroupEquiv
    ⟨((1 : A) : A ⧸ N.map B.subtype), rfl⟩).trans (MulEquiv.opOp (B ⧸ N)).symm

instance : (Subgroup.connectedComponentOfOne B).Normal where
  conj_mem n hn b := by
    have h1 : Continuous fun x : B => b * x * b⁻¹ := by fun_prop
    have h2 := h1.image_connectedComponent_subset 1 ⟨n, hn, rfl⟩
    rw [mul_one, mul_inv_cancel] at h2
    exact h2

/-- (34) for the neutral component `B°` of `B`, if `B` is locally connected. -/
def pi1Homogeneous_component [LocallyConnectedSpace B]
    [SimplyConnectedSpace (A ⧸ (Subgroup.connectedComponentOfOne B).map B.subtype)] :
    FundamentalGroup (A ⧸ B) (1 : A) ≃* B ⧸ Subgroup.connectedComponentOfOne B :=
  pi1Homogeneous B _ isOpen_connectedComponent

end Pi1

/-! ### The Teichmüller space and the coarse moduli space, page 256 -/

section Quotients

variable {A E : Type*} [Group A] [MulAction A E] (N : Subgroup A) [N.Normal]

/-- **Page 256**: the operation of `Γ = A/A°` on the quotient `E/A°`, deduced from the operation of
`A` on `E`. -/
@[montpellier "140-2, 256", reducible]
def quotientAction : MulAction (A ⧸ N) (orbitRel.Quotient N E) where
  smul g x := Quotient.map₂ (fun (g : A) (x : E) => g • x) (fun g g' hg x x' hx => by
    obtain ⟨n, rfl⟩ := hx
    replace hg : g⁻¹ * g' ∈ N := QuotientGroup.leftRel_apply.1 hg
    refine ⟨⟨g * n * g⁻¹ * (g * (g⁻¹ * g')⁻¹ * g⁻¹), mul_mem
      ((inferInstance : N.Normal).conj_mem _ n.property g)
      ((inferInstance : N.Normal).conj_mem _ (inv_mem hg) g)⟩, ?_⟩
    change (g * n * g⁻¹ * (g * (g⁻¹ * g')⁻¹ * g⁻¹)) • g' • x' = g • (n : A) • x'
    rw [← mul_smul, ← mul_smul]
    congr 1
    group) g x
  one_smul := by
    rintro ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel N E)) (one_smul A x)
  mul_smul := by
    rintro ⟨g⟩ ⟨g'⟩ ⟨x⟩
    exact congrArg (Quotient.mk (orbitRel N E)) (mul_smul g g' x)

variable [TopologicalSpace E]

/-- **Page 256**, (82): `E/A` is the quotient of `E/A°` by the operation of `A/A°`: the coarse
moduli space is the quotient of the Teichmüller space by `Γ_{g,ν}`. Here for any group `A` which
operates on a space `E`, and any invariant subgroup. -/
@[montpellier "140-2, 256"]
def quotientQuotient :
    letI := quotientAction (E := E) N
    orbitRel.Quotient A E ≃ₜ orbitRel.Quotient (A ⧸ N) (orbitRel.Quotient N E) :=
  letI := quotientAction (E := E) N
  { toFun := Quotient.lift (fun x => Quotient.mk _ (Quotient.mk _ x)) (by
      rintro x _ ⟨g, rfl⟩
      exact Quotient.sound ⟨(g : A ⧸ N), rfl⟩)
    invFun := Quotient.lift (Quotient.lift (fun x => Quotient.mk _ x) (by
      rintro _ x ⟨n, rfl⟩
      exact Quotient.sound ⟨(n : A), rfl⟩)) (by
      rintro _ ⟨x⟩ ⟨⟨g⟩, rfl⟩
      exact Quotient.sound ⟨g, rfl⟩)
    left_inv := by
      rintro ⟨x⟩
      rfl
    right_inv := by
      rintro ⟨⟨x⟩⟩
      rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_quot_mk)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_lift _ continuous_quot_mk) }

end Quotients

/-! ### The number `μ`, page 256 -/

/-- **Page 256**: the complex dimension `δ` of the group of automorphisms of a complex curve of type
`(g, ν)`: `3`, `2`, `1` for `(0, 0)`, `(0, 1)`, `(0, 2)`, `1` for `(1, 0)`, and `0` if
`2g + ν ≥ 3`. The numbers are taken from the page, they are not computed from the curves. -/
@[montpellier "140-2, 256"]
def delta (g ν : ℕ) : ℕ := 3 - (2 * g + ν)

/-- **Page 256**: `δ` increases by `1` each time one goes from `ν` to `ν - 1`, if `(g, ν - 1)` is
abelian. -/
@[montpellier "140-2, 256"]
theorem delta_pred (g ν : ℕ) (h : 2 * g + ν < 3) : delta g ν = delta g (ν + 1) + 1 := by
  unfold delta
  omega

/-- **Page 256**, in the margin: `ν + δ` is the smallest integer `ν' ≥ ν` such that `(g, ν')` is
anabelian, `2g + ν' ≥ 3`. So the two expressions `3g - 3 + (ν + δ)` and `3g - 3 + ν'` of `μ`
agree. -/
@[montpellier "140-2, 256"]
theorem mu_eq (g ν : ℕ) : IsLeast {n | ν ≤ n ∧ 3 ≤ 2 * g + n} (ν + delta g ν) := by
  unfold delta
  exact ⟨⟨by omega, by omega⟩, fun n ⟨h1, h2⟩ => by omega⟩

/-- **Page 257**, after (82): `μ = 1` in the case `(1, 0)`, and `μ = 0` in the cases `(0, 2)`,
`(0, 1)`, `(0, 0)`. -/
@[montpellier "140-2, 257"]
theorem mu_values : let μ (g ν : ℕ) : ℤ := 3 * g - 3 + (ν + delta g ν)
    μ 1 0 = 1 ∧ μ 0 2 = 0 ∧ μ 0 1 = 0 ∧ μ 0 0 = 0 := by decide

/-! ### The abelian cases of pages 302 and 303 -/

section Kernel

variable {Q P G T : Type*} [Group Q] [Group P] [Group G] [AddCommGroup T]

/-- **Page 302**: in an exact sequence `Q → V → P → G`, with `Q → V` of image `R`, the kernel of
`P → G` is `V/R`. On the page `V = T^I`, `I` the set of the punctures, `Q = π₁(A°_{g,ν})`,
`P = π₀(SA_{g,ν})` and `G = Γ^{!+}_{g,ν}`. In the anabelian case `Q = 1` and the kernel is `T^I`. -/
@[montpellier "140-2, 302"]
def kerEquivQuotient {V : Type*} [CommGroup V] (κ : Q →* V) (d : V →* P) (p : P →* G)
    (h1 : κ.range = d.ker) (h2 : d.range = p.ker) : V ⧸ κ.range ≃* p.ker :=
  (QuotientGroup.quotientMulEquivOfEq h1).trans
    ((QuotientGroup.quotientKerEquivRange d).trans (MulEquiv.subgroupCongr h2))

/-- **Page 303**, a), the case `g = 0`, `ν = 2`: the map `T → T²` with components `k` and `-k`, for
an isomorphism `k`, is injective, its image is the kernel of the sum, and in the exact sequence of
page 302 the kernel of `π₀(SA_{g,ν}) → Γ^{!+}_{g,ν}` is isomorphic to `T`, a quotient of `T²`. The
exact sequence, which the page deduces from the topology of surfaces, is a hypothesis. -/
@[montpellier "140-2, 303"]
theorem ker_two_punctures {κ : T →+ T × T} {k : T ≃+ T} (hκ : ∀ t, κ t = (k t, -k t)) :
    Function.Injective κ ∧ κ.range = (AddMonoidHom.coprod (.id T) (.id T)).ker ∧
    ∀ (d : Multiplicative (T × T) →* P) (p : P →* G), κ.toMultiplicative.range = d.ker →
      d.range = p.ker → Nonempty (p.ker ≃* Multiplicative T) := by
  have h0 : κ.range = (AddMonoidHom.coprod (.id T) (.id T)).ker := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht, hκ]
      simp
    · intro h
      have h1 : a + b = 0 := h
      refine ⟨k.symm a, ?_⟩
      rw [hκ, k.apply_symm_apply, neg_eq_of_add_eq_zero_right h1]
  refine ⟨fun a b h => ?_, h0, fun d p h1 h2 => ?_⟩
  · rw [hκ, hκ] at h
    exact k.injective (congrArg Prod.fst h)
  · let σ : Multiplicative (T × T) →* Multiplicative T :=
      (AddMonoidHom.coprod (.id T) (.id T)).toMultiplicative
    have h3 : κ.toMultiplicative.range = σ.ker := by
      ext x
      exact (SetLike.ext_iff.1 h0 x.toAdd)
    have h4 : Function.Surjective σ := fun t => ⟨.ofAdd (t.toAdd, 0), by
      change Multiplicative.ofAdd (t.toAdd + 0) = t
      rw [add_zero, ofAdd_toAdd]⟩
    exact ⟨(kerEquivQuotient _ d p h1 h2).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq h3).trans
        (QuotientGroup.quotientKerEquivOfSurjective σ h4))⟩

/-- **Page 303**, b), the case `g = 0`, `ν = 1`: `π₁(A°_{g,ν}) → T^I = T` is an isomorphism, so in
the exact sequence of page 302 the homomorphism `π₀(SA_{g,ν}) → Γ^{!+}_{g,ν}` is injective. -/
@[montpellier "140-2, 303"]
theorem ker_one_puncture {V : Type*} [CommGroup V] {κ : Q →* V} (hκ : Function.Surjective κ)
    (d : V →* P) (p : P →* G) (h1 : κ.range = d.ker) (h2 : d.range = p.ker) :
    Function.Injective p := by
  rw [← MonoidHom.ker_eq_bot_iff, ← h2, MonoidHom.range_eq_bot_iff, ← MonoidHom.ker_eq_top_iff,
    ← h1, MonoidHom.range_eq_top.2 hκ]

end Kernel

end Grothendieck.Folder140_2Homogeneous
