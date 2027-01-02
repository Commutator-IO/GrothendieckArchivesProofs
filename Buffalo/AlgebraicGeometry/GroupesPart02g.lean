/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02f
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Parts 01 and 02 (g): the topological algebra `H = A^∨`

Entries `_lTf_L0yvrU-20536` to `_lTf_L0yvrU-21055` (Part 01) and `_lTf_L0yvrU-27700` (Part 02) of
`docs/buffalo-groupes/index.tex`: the dual `H` of a module `A` which is a direct sum of finitely
generated projective modules, with the topology of pointwise convergence.

## Main results

* `dual_directSum`: `H` is the projective limit of the duals of the finite partial sums.
* `linearEquivContAct`: linear maps `N → M ⊗ A` are the continuous bilinear maps `H × N → M`.
* `comoduleEquivContModule`: comodules over `A` are the continuous left `H`-modules.
* `linearEquivContBil`: linear maps `R → P ⊗ Q` are the continuous bilinear maps
  `P^∨ × Q^∨ → R^∨`.
* `coalgebra_iff_contAlg`: coalgebra structures on `A` are the continuous algebra structures on `H`.

## Implementation notes

Apart from `dual_directSum`, the statements are proved for every projective module `A`; a direct
sum of finitely generated projectives is projective (`Module.Projective` instance on `⨁`). The
topology on `H` is not an instance: it is the definition `ptTop`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section


namespace Buffalo.Groupes.Part02

open TensorProduct WithConv Part01
open scoped Topology

universe u

variable {k : Type u} [CommRing k]

/-! ## The topology of pointwise convergence -/

section Top

variable (A : Type u) [AddCommGroup A] [Module k A]

/-- The topology of pointwise convergence on `H = A^∨` (`k` discrete). -/
@[instance_reducible]
def ptTop : TopologicalSpace (A →ₗ[k] k) :=
  TopologicalSpace.induced (fun s a ↦ s a) (@Pi.topologicalSpace A (fun _ ↦ k) fun _ ↦ ⊥)

variable {A}

/-- The basic open sets: the forms agreeing with `s₀` on a finite set. -/
theorem isOpen_agree (F : Finset A) (s₀ : A →ₗ[k] k) :
    IsOpen[ptTop A] {s : A →ₗ[k] k | ∀ a ∈ F, s a = s₀ a} := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  refine ⟨Set.pi (F : Set A) fun a ↦ {s₀ a}, isOpen_set_pi F.finite_toSet fun a _ ↦
    isOpen_discrete _, ?_⟩
  ext s
  simp [Set.mem_pi]

/-- A set is open iff with `s₀` it contains all forms agreeing with `s₀` on some finite set. -/
theorem isOpen_ptTop_iff (U : Set (A →ₗ[k] k)) : IsOpen[ptTop A] U ↔
    ∀ s₀ ∈ U, ∃ F : Finset A, ∀ s : A →ₗ[k] k, (∀ a ∈ F, s a = s₀ a) → s ∈ U := by
  classical
  constructor
  · rintro ⟨V, hV, rfl⟩ s₀ hs₀
    let : TopologicalSpace k := ⊥
    obtain ⟨I, u, hu, hIV⟩ := isOpen_pi_iff.mp hV _ hs₀
    exact ⟨I, fun s hs ↦ hIV fun a ha ↦ by
      change s a ∈ u a
      rw [hs a ha]
      exact (hu a ha).right⟩
  · intro h
    let := ptTop (k := k) A
    rw [isOpen_iff_forall_mem_open]
    intro s₀ hs₀
    obtain ⟨F, hF⟩ := h s₀ hs₀
    exact ⟨_, fun s hs ↦ hF s hs, isOpen_agree F s₀, fun _ _ ↦ rfl⟩

variable {M : Type u} [AddCommGroup M] [Module k M]

/-- A linear map from `H` to a discrete module is continuous iff it vanishes on the forms that
vanish on some finite set. -/
theorem continuous_iff_finite (g : (A →ₗ[k] k) →ₗ[k] M) :
    @Continuous _ _ (ptTop A) ⊥ g ↔
      ∃ F : Finset A, ∀ s : A →ₗ[k] k, (∀ a ∈ F, s a = 0) → g s = 0 := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := (isOpen_ptTop_iff _).mp
      (@Continuous.isOpen_preimage _ _ (ptTop A) ⊥ g h {0} trivial) 0 (by simp)
    exact ⟨F, fun s hs ↦ hF s (by simpa using hs)⟩
  · rintro ⟨F, hF⟩
    refine @Continuous.mk _ _ (ptTop A) ⊥ g fun U _ ↦ (isOpen_ptTop_iff _).mpr fun s₀ hs₀ ↦
      ⟨F, fun s hs ↦ ?_⟩
    have := hF (s - s₀) fun a ha ↦ by rw [LinearMap.sub_apply, hs a ha, sub_self]
    rw [map_sub, sub_eq_zero] at this
    rwa [Set.mem_preimage, this]

/-- Finite dual bases: if `A` is projective, for every finite `F ⊆ A` there are finitely many
`aᵢ ∈ A`, `φᵢ ∈ A^∨` with `x = ∑ φᵢ(x) aᵢ` for `x ∈ F`. -/
theorem exists_finite_dualBasis [Module.Projective k A] (F : Finset A) :
    ∃ (I : Finset A) (φ : A → A →ₗ[k] k), ∀ x ∈ F, ∑ a ∈ I, φ a x • a = x := by
  classical
  obtain ⟨σ, hσ⟩ := Module.projective_def'.mp (inferInstance : Module.Projective k A)
  refine ⟨F.biUnion fun x ↦ (σ x).support, fun a ↦ FunLike.evalLinearMap k (A →₀ k) a ∘ₗ σ,
    fun x hx ↦ ?_⟩
  have h : Finsupp.linearCombination k _root_.id (σ x) = x := LinearMap.congr_fun hσ x
  conv_rhs => rw [← h, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun x ↦ (σ x).support) hx)
    fun a _ ha ↦ ?_).symm
  change σ x a • a = 0
  rw [Finsupp.notMem_support_iff.mp ha, zero_smul]

/-- If `x = ∑ φₐ(x) a` on `F`, then `s - ∑ s(a) φₐ` vanishes on `F`. -/
theorem sub_vanish {F I : Finset A} {φ : A → A →ₗ[k] k} (h : ∀ x ∈ F, ∑ a ∈ I, φ a x • a = x)
    (s : A →ₗ[k] k) : ∀ x ∈ F, (s - ∑ a ∈ I, s a • φ a) x = 0 := by
  intro x hx
  conv_lhs => rw [LinearMap.sub_apply, ← h x hx, map_sum, h x hx]
  rw [sub_eq_zero, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- A continuous linear map `H → M`, `A` projective, is the evaluation at a unique element of
`M ⊗ A`. -/
theorem exists_tensor_of_continuous [Module.Projective k A] {g : (A →ₗ[k] k) →ₗ[k] M}
    (hg : @Continuous _ _ (ptTop A) ⊥ g) :
    ∃! z : M ⊗[k] A, ∀ s : A →ₗ[k] k, g s = TensorProduct.rid k M (s.lTensor M z) := by
  obtain ⟨F, hF⟩ := (continuous_iff_finite g).mp hg
  obtain ⟨I, φ, h⟩ := exists_finite_dualBasis (k := k) F
  refine ⟨∑ a ∈ I, g (φ a) ⊗ₜ a, fun s ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 := hF _ (sub_vanish h s)
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1, map_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp
  · have h1 : ∀ s, g s = TensorProduct.rid k M (s.lTensor M (∑ a ∈ I, g (φ a) ⊗ₜ[k] a)) := by
      intro s
      have h1 := hF _ (sub_vanish h s)
      rw [map_sub, sub_eq_zero, map_sum] at h1
      rw [h1, map_sum, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_form _ fun s ↦ ?_
    rw [map_sub, map_sub, ← hz, ← h1, sub_self]

/-- Conversely an evaluation is continuous. -/
theorem continuous_of_tensor {g : (A →ₗ[k] k) →ₗ[k] M} (z : M ⊗[k] A)
    (h : ∀ s : A →ₗ[k] k, g s = TensorProduct.rid k M (s.lTensor M z)) :
    @Continuous _ _ (ptTop A) ⊥ g := by
  classical
  rw [continuous_iff_finite]
  suffices ∃ F : Finset A, ∀ s : A →ₗ[k] k, (∀ a ∈ F, s a = 0) →
      TensorProduct.rid k M (s.lTensor M z) = 0 by
    obtain ⟨F, hF⟩ := this
    exact ⟨F, fun s hs ↦ (h s).trans (hF s hs)⟩
  clear h
  induction z using TensorProduct.inductionOn with
  | tmul m a => exact ⟨{a}, fun s hs ↦ by simp [hs a (by simp)]⟩
  | add x y hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    refine ⟨F ∪ G, fun s hs ↦ ?_⟩
    rw [map_add, map_add, hF s fun a ha ↦ hs a (Finset.mem_union_left _ ha),
      hG s fun a ha ↦ hs a (Finset.mem_union_right _ ha), add_zero]

end Top

/-! ## Continuous modules -/

section ContAct

variable {A M N : Type u} [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- _lTf_L0yvrU-20601 (5:43:21) [prop] If `A` is projective (for instance a direct sum of finitely
generated projectives), the linear maps `N → M ⊗ A` correspond bijectively to the bilinear maps
`H × N → M` continuous in `s ∈ H` for the topology of pointwise convergence (`M` discrete). -/
@[buffalo "_lTf_L0yvrU-20601"]
theorem linearEquivContAct [Module.Projective k A] (c : (A →ₗ[k] k) →ₗ[k] N →ₗ[k] M) :
    (∀ x : N, @Continuous _ _ (ptTop A) ⊥ fun s ↦ c s x) ↔
      ∃! δ : N →ₗ[k] M ⊗[k] A, ∀ (s : A →ₗ[k] k) (x : N),
        c s x = TensorProduct.rid k M (s.lTensor M (δ x)) := by
  constructor
  · intro h
    choose z hz hz' using fun x : N ↦ exists_tensor_of_continuous (g := c.flip x) (h x)
    refine ⟨{ toFun := z, map_add' := fun x y ↦ ?_, map_smul' := fun r x ↦ ?_ },
      fun s x ↦ hz x s, fun δ' hδ' ↦ LinearMap.ext fun x ↦ hz' x _ fun s ↦ hδ' s x⟩
    · refine (hz' (x + y) _ fun s ↦ ?_).symm
      rw [map_add, map_add, map_add, LinearMap.add_apply]
      exact congrArg₂ _ (hz x s) (hz y s)
    · refine (hz' (r • x) _ fun s ↦ ?_).symm
      rw [map_smul, map_smul, map_smul, LinearMap.smul_apply]
      exact congrArg (r • ·) (hz x s)
  · rintro ⟨δ, hδ, -⟩ x
    exact continuous_of_tensor (g := c.flip x) (δ x) fun s ↦ hδ s x

/-- _lTf_L0yvrU-20601 (5:43:21) [prop] Continuity means that `s ↦ s x` depends only on the values
of `s` on finitely many elements of `A`, i.e. factors through the dual of a finitely generated
submodule. -/
@[buffalo "_lTf_L0yvrU-20601"]
theorem continuous_iff_fg (g : (A →ₗ[k] k) →ₗ[k] M) :
    @Continuous _ _ (ptTop A) ⊥ g ↔ ∃ B : Submodule k A, B.FG ∧
      ∀ s t : A →ₗ[k] k, s ∘ₗ B.subtype = t ∘ₗ B.subtype → g s = g t := by
  rw [continuous_iff_finite]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨Submodule.span k F, ⟨F, rfl⟩, fun s t h ↦ ?_⟩
    rw [← sub_eq_zero, ← map_sub]
    refine hF _ fun a ha ↦ ?_
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact LinearMap.congr_fun h ⟨a, Submodule.subset_span ha⟩
  · rintro ⟨B, ⟨F, hF⟩, h⟩
    refine ⟨F, fun s hs ↦ (h s 0 (LinearMap.ext fun ⟨b, hb⟩ ↦ ?_)).trans (map_zero g)⟩
    have : B ≤ LinearMap.ker s := by
      rw [← hF, Submodule.span_le]
      exact hs
    exact this hb

/-- _lTf_L0yvrU-20793 (5:46:33) [prop] If `A` is a projective coalgebra, the comodule structures on
the `k`-module `M` correspond bijectively to the continuous left `H`-module structures: morphisms
of algebras `a : H → End_k(M)` such that `s ↦ a(s) x` is continuous for every `x ∈ M` discrete. -/
@[buffalo "_lTf_L0yvrU-20793"]
theorem comoduleEquivContModule [Coalgebra k A] [Module.Projective k A]
    (a : WithConv (A →ₗ[k] k) →ₐ[k] Module.End k M) :
    (∀ x : M, @Continuous _ _ (ptTop A) ⊥ fun s : A →ₗ[k] k ↦ a (toConv s) x) ↔
      ∃! δ : M →ₗ[k] M ⊗[k] A, ∃ hδ : IsComodule k A M δ, dualHom hδ = a := by
  let c : (A →ₗ[k] k) →ₗ[k] M →ₗ[k] M :=
    { toFun s := a (toConv s)
      map_add' s t := by rw [toConv_add, map_add]
      map_smul' r s := by rw [toConv_smul, map_smul]; rfl }
  refine (linearEquivContAct c).trans ⟨?_, ?_⟩
  · rintro ⟨δ, hδ, hu⟩
    have hact : ∀ (s : A →ₗ[k] k) (x : M), act δ s x = a (toConv s) x := fun s x ↦ (hδ s x).symm
    refine ⟨δ, ⟨(isComodule_iff_act δ).mpr ⟨fun x ↦ ?_, fun s t x ↦ ?_⟩, ?_⟩, ?_⟩
    · rw [hact, toConv_ofConv, map_one]
      rfl
    · rw [hact, hact, hact, toConv_ofConv, toConv_ofConv, toConv_ofConv, map_mul]
      rfl
    · exact AlgHom.ext fun s ↦ LinearMap.ext fun x ↦ hact s.ofConv x
    · rintro δ' ⟨hδ', rfl⟩
      exact hu δ' fun s x ↦ rfl
  · rintro ⟨δ, ⟨hδ, rfl⟩, hu⟩
    refine ⟨δ, fun s x ↦ rfl, fun δ' hδ' ↦ ?_⟩
    ext1 x
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_form _ fun s ↦ ?_
    rw [map_sub, map_sub, ← hδ' s x, sub_eq_zero]
    rfl

end ContAct

/-! ## Continuous bilinear maps -/

section ContBil

variable {P Q R : Type u} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup R] [Module k R]

/-- The bilinear map `P^∨ × Q^∨ → R^∨`, `(s, t) ↦ (s ⊠ t) ∘ f`. -/
noncomputable def bilOf (f : R →ₗ[k] P ⊗[k] Q) :
    (P →ₗ[k] k) →ₗ[k] (Q →ₗ[k] k) →ₗ[k] (R →ₗ[k] k) := (VBil.ofLin f).app k

theorem bilOf_apply (f : R →ₗ[k] P ⊗[k] Q) (s : P →ₗ[k] k) (t : Q →ₗ[k] k) (r : R) :
    bilOf f s t r = mulBox s t (f r) := rfl

theorem mulBox_eq_rid (s : P →ₗ[k] k) (t : Q →ₗ[k] k) (z : P ⊗[k] Q) :
    mulBox s t z = s (TensorProduct.rid k P (t.lTensor P z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul p q => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For `P` and `Q` projective, the forms `s ⊠ t` separate the elements of `P ⊗ Q`. -/
theorem eq_of_mulBox [Module.Projective k P] [Module.Projective k Q] {z z' : P ⊗[k] Q}
    (h : ∀ (s : P →ₗ[k] k) (t : Q →ₗ[k] k), mulBox s t z = mulBox s t z') : z = z' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_form _ fun t ↦ ?_
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun s ↦ ?_
  rw [← mulBox_eq_rid, map_sub, h, sub_self]

/-- Continuity of a bilinear map `P^∨ × Q^∨ → R^∨`, for the topologies of pointwise
convergence. -/
def ContBil (c : (P →ₗ[k] k) →ₗ[k] (Q →ₗ[k] k) →ₗ[k] (R →ₗ[k] k)) : Prop :=
  @Continuous _ _ (@instTopologicalSpaceProd _ _ (ptTop P) (ptTop Q)) (ptTop R)
    fun p : (P →ₗ[k] k) × (Q →ₗ[k] k) ↦ c p.1 p.2

theorem contBil_bilOf (f : R →ₗ[k] P ⊗[k] Q) : ContBil (bilOf f) := by
  classical
  let := ptTop (k := k) P
  let := ptTop (k := k) Q
  let := ptTop (k := k) R
  refine continuous_def.mpr fun U hU ↦ isOpen_prod_iff.mpr fun s₀ t₀ hst ↦ ?_
  obtain ⟨F, hF⟩ := (isOpen_ptTop_iff U).mp hU _ hst
  have key : ∀ z : P ⊗[k] Q, ∃ (I : Finset P) (J : Finset Q), ∀ s t,
      (∀ p ∈ I, s p = s₀ p) → (∀ q ∈ J, t q = t₀ q) → mulBox s t z = mulBox s₀ t₀ z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p q => exact ⟨{p}, {q}, fun s t hs ht ↦ by simp [hs p (by simp), ht q (by simp)]⟩
    | add x y hx hy =>
      obtain ⟨I, J, h⟩ := hx
      obtain ⟨I', J', h'⟩ := hy
      refine ⟨I ∪ I', J ∪ J', fun s t hs ht ↦ ?_⟩
      rw [map_add, map_add, h s t (fun p hp ↦ hs p (Finset.mem_union_left _ hp))
        (fun q hq ↦ ht q (Finset.mem_union_left _ hq)),
        h' s t (fun p hp ↦ hs p (Finset.mem_union_right _ hp))
        (fun q hq ↦ ht q (Finset.mem_union_right _ hq))]
  choose I J hIJ using fun r ↦ key (f r)
  refine ⟨_, _, isOpen_agree (F.biUnion I) s₀, isOpen_agree (F.biUnion J) t₀, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  exact hF _ fun r hr ↦ hIJ r s t (fun p hp ↦ hs p (Finset.mem_biUnion.mpr ⟨r, hr, hp⟩))
    fun q hq ↦ ht q (Finset.mem_biUnion.mpr ⟨r, hr, hq⟩)

/-- _lTf_L0yvrU-21055 (5:50:55) [prop] For `P`, `Q` projective (for instance direct sums of finitely
generated projectives) and any `R`, the linear maps `R → P ⊗ Q` correspond bijectively to the
continuous bilinear maps `P^∨ × Q^∨ → R^∨`. -/
@[buffalo "_lTf_L0yvrU-21055"]
theorem linearEquivContBil [Module.Projective k P] [Module.Projective k Q]
    (c : (P →ₗ[k] k) →ₗ[k] (Q →ₗ[k] k) →ₗ[k] (R →ₗ[k] k)) :
    ContBil c ↔ ∃! f : R →ₗ[k] P ⊗[k] Q, bilOf f = c := by
  classical
  refine ⟨fun hc ↦ ?_, fun ⟨f, hf, _⟩ ↦ hf ▸ contBil_bilOf f⟩
  have h1 : ∀ r : R, ∃ (F : Finset P) (G : Finset Q), ∀ s t, (∀ p ∈ F, s p = 0) →
      (∀ q ∈ G, t q = 0) → c s t r = 0 := by
    intro r
    let := ptTop (k := k) P
    let := ptTop (k := k) Q
    let := ptTop (k := k) R
    have h2 : IsOpen ((fun p : (P →ₗ[k] k) × (Q →ₗ[k] k) ↦ c p.1 p.2) ⁻¹'
        {u : R →ₗ[k] k | ∀ a ∈ ({r} : Finset R), u a = (0 : R →ₗ[k] k) a}) :=
      Continuous.isOpen_preimage hc _ (isOpen_agree {r} 0)
    obtain ⟨U, V, hU, hV, h0U, h0V, hUV⟩ := isOpen_prod_iff.mp h2 0 0 (by simp)
    obtain ⟨F, hF⟩ := (isOpen_ptTop_iff U).mp hU 0 h0U
    obtain ⟨G, hG⟩ := (isOpen_ptTop_iff V).mp hV 0 h0V
    refine ⟨F, G, fun s t hs ht ↦ ?_⟩
    have := hUV (Set.mk_mem_prod (hF s (by simpa using hs)) (hG t (by simpa using ht)))
    exact this r (by simp)
  have hleft : ∀ (r : R) (t : Q →ₗ[k] k), ∃ F : Finset P, ∀ s, (∀ p ∈ F, s p = 0) →
      c s t r = 0 := by
    intro r t
    let := ptTop (k := k) P
    let := ptTop (k := k) Q
    let := ptTop (k := k) R
    have h2 : IsOpen ((fun p : (P →ₗ[k] k) × (Q →ₗ[k] k) ↦ c p.1 p.2) ⁻¹'
        {u : R →ₗ[k] k | ∀ a ∈ ({r} : Finset R), u a = (0 : R →ₗ[k] k) a}) :=
      Continuous.isOpen_preimage hc _ (isOpen_agree {r} 0)
    obtain ⟨U, V, hU, hV, h0U, h0V, hUV⟩ := isOpen_prod_iff.mp h2 0 t (by simp)
    obtain ⟨F, hF⟩ := (isOpen_ptTop_iff U).mp hU 0 h0U
    refine ⟨F, fun s hs ↦ ?_⟩
    have := hUV (Set.mk_mem_prod (hF s (by simpa using hs)) h0V)
    exact this r (by simp)
  have hright : ∀ (r : R) (s : P →ₗ[k] k), ∃ G : Finset Q, ∀ t, (∀ q ∈ G, t q = 0) →
      c s t r = 0 := by
    intro r s
    let := ptTop (k := k) P
    let := ptTop (k := k) Q
    let := ptTop (k := k) R
    have h2 : IsOpen ((fun p : (P →ₗ[k] k) × (Q →ₗ[k] k) ↦ c p.1 p.2) ⁻¹'
        {u : R →ₗ[k] k | ∀ a ∈ ({r} : Finset R), u a = (0 : R →ₗ[k] k) a}) :=
      Continuous.isOpen_preimage hc _ (isOpen_agree {r} 0)
    obtain ⟨U, V, hU, hV, h0U, h0V, hUV⟩ := isOpen_prod_iff.mp h2 s 0 (by simp)
    obtain ⟨G, hG⟩ := (isOpen_ptTop_iff V).mp hV 0 h0V
    refine ⟨G, fun t ht ↦ ?_⟩
    have := hUV (Set.mk_mem_prod h0U (hG t (by simpa using ht)))
    exact this r (by simp)
  have h2 : ∀ r : R, ∃ z : P ⊗[k] Q, ∀ s t, c s t r = mulBox s t z := by
    intro r
    obtain ⟨F, G, hFG⟩ := h1 r
    obtain ⟨J, ψ, hψ⟩ := exists_finite_dualBasis (k := k) G
    choose F' hF' using fun q : Q ↦ hleft r (ψ q)
    obtain ⟨I, φ, hφ⟩ := exists_finite_dualBasis (k := k) (F ∪ J.biUnion F')
    have h3 : ∀ s t, (∀ p ∈ F ∪ J.biUnion F', s p = 0) → c s t r = 0 := by
      intro s t hs
      have h4 := hFG s _ (fun p hp ↦ hs p (Finset.mem_union_left _ hp)) (sub_vanish hψ t)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply] at h4
      rw [h4]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [map_smul, LinearMap.smul_apply, hF' q s fun p hp ↦ hs p
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq, hp⟩)), smul_zero]
    have h5 : ∀ p : P, ∃ q : Q, ∀ t, c (φ p) t r = t q := by
      intro p
      let g : (Q →ₗ[k] k) →ₗ[k] k := LinearMap.applyₗ r ∘ₗ c (φ p)
      obtain ⟨z, hz, -⟩ := exists_tensor_of_continuous (g := g)
        ((continuous_iff_finite g).mpr (hright r (φ p)))
      refine ⟨TensorProduct.lid k Q z, fun t ↦ (hz t).trans ?_⟩
      clear hz
      induction z using TensorProduct.inductionOn with
      | tmul x q => simp [mul_comm]
      | add x y hx hy => simp only [map_add, hx, hy]
    choose q hq using h5
    refine ⟨∑ p ∈ I, p ⊗ₜ q p, fun s t ↦ ?_⟩
    have h6 := h3 _ t (sub_vanish hφ s)
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply] at h6
    rw [h6, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hq, mulBox_tmul, smul_eq_mul]
  choose z hz using h2
  refine ⟨{ toFun := z, map_add' := fun r r' ↦ ?_, map_smul' := fun a r ↦ ?_ }, ?_,
    fun f hf ↦ LinearMap.ext fun r ↦ eq_of_mulBox fun s t ↦ ?_⟩
  · refine eq_of_mulBox fun s t ↦ ?_
    rw [map_add, ← hz, ← hz, ← hz, map_add]
  · refine eq_of_mulBox fun s t ↦ ?_
    rw [map_smul, ← hz, ← hz, map_smul]
    rfl
  · ext s t r
    exact (hz r s t).symm
  · rw [← bilOf_apply, hf]
    exact hz r s t

variable {A : Type u} [AddCommGroup A] [Module k A]

/-- _lTf_L0yvrU-20924 (5:48:44) [prop] Let `A` be projective. A continuous bilinear product `c` on
`H = A^∨` comes from a unique `π : A → A ⊗ A` (`linearEquivContBil`); it is associative iff `π` is
coassociative, and `ε ∈ H` is a two-sided unit iff it is a counit of `π`: coalgebra structures on
`A` are the continuous algebra structures on `H`. -/
@[buffalo "_lTf_L0yvrU-20924"]
theorem coalgebra_iff_contAlg [Module.Projective k A] (π : A →ₗ[k] A ⊗[k] A) (ε : A →ₗ[k] k) :
    ((TensorProduct.assoc k A A A).toLinearMap ∘ₗ π.rTensor A ∘ₗ π = π.lTensor A ∘ₗ π ↔
      ∀ s t u, bilOf π (bilOf π s t) u = bilOf π s (bilOf π t u)) ∧
    ((TensorProduct.lid k A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ π = LinearMap.id ↔
      ∀ s, bilOf π ε s = s) ∧
    ((TensorProduct.rid k A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ π = LinearMap.id ↔
      ∀ s, bilOf π s ε = s) := by
  refine ⟨⟨fun h ↦ (coassoc_iff π π).mp h.symm k, fun h ↦ LinearMap.ext fun a ↦ ?_⟩,
    ⟨?_, fun h ↦ LinearMap.ext fun a ↦ ?_⟩, ⟨?_, fun h ↦ LinearMap.ext fun a ↦ ?_⟩⟩
  · refine eq_of_forall_forms fun t u ↦ sub_eq_zero.mp ?_
    refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun s ↦ ?_
    have h1 : bilOf π (bilOf π s t) u a = mulBox s (mulBox t u)
        (TensorProduct.assoc k A A A (π.rTensor A (π a))) := by
      change (mulBox (mulBox s t ∘ₗ π) u ∘ₗ π) a = _
      rw [mulBox_comp_left, ← mulBox_assoc]
      rfl
    have h2 : bilOf π s (bilOf π t u) a = mulBox s (mulBox t u) (π.lTensor A (π a)) := by
      change (mulBox s (mulBox t u ∘ₗ π) ∘ₗ π) a = _
      rw [mulBox_comp_right]
      rfl
    have h3 := LinearMap.congr_fun (h s t u) a
    rw [h1, h2, mulBox_eq_rid, mulBox_eq_rid] at h3
    rw [map_sub, sub_eq_zero]
    exact h3
  · intro h s
    refine Eq.trans ?_ ((left_counit_iff ε π).mp h k s)
    rfl
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun s ↦ ?_)
    rw [map_sub, sub_eq_zero]
    refine Eq.trans ?_ (LinearMap.congr_fun (h s) a)
    rw [bilOf_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    generalize π a = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro h s
    refine Eq.trans ?_ ((counit_iff ε π).mp h k s)
    rfl
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun s ↦ ?_)
    rw [map_sub, sub_eq_zero]
    refine Eq.trans ?_ (LinearMap.congr_fun (h s) a)
    rw [bilOf_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    generalize π a = z
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- _lTf_L0yvrU-27700 (7:41:40) [prop] The product (convolution) of `Dist(G)(k) = A^∨` is
continuous for the topology of pointwise convergence: `A^∨` is a topological algebra. The actions
of `G` on `M` are its continuous module structures (`comoduleEquivContModule`). -/
@[buffalo "_lTf_L0yvrU-27700"]
theorem continuous_conv [Coalgebra k A] :
    ContBil (bilOf (Coalgebra.comul (R := k) (A := A))) ∧
      ∀ s t : A →ₗ[k] k, bilOf Coalgebra.comul s t = (toConv s * toConv t).ofConv :=
  ⟨contBil_bilOf _, fun _ _ ↦ rfl⟩

end ContBil

/-! ## `H` as a projective limit -/

section Lim

variable {ι A : Type u} [AddCommGroup A] [Module k A] (E : ι → Submodule k A)

/-- The finite partial sum `A_S = ⨆_{i ∈ S} E i`. -/
def partSum (S : Finset ι) : Submodule k A := ⨆ i ∈ S, E i

theorem partSum_mono {S T : Finset ι} (h : S ⊆ T) : partSum E S ≤ partSum E T :=
  iSup₂_le fun i hi ↦ le_iSup₂_of_le i (h hi) le_rfl

variable {E}

theorem exists_mem_partSum (hE : ⨆ i, E i = ⊤) (a : A) : ∃ S : Finset ι, a ∈ partSum E S := by
  have : a ∈ ⨆ i, E i := hE ▸ Submodule.mem_top
  exact (Submodule.mem_iSup_iff_exists_finset).mp this

/-- _lTf_L0yvrU-20536 (5:42:16) [prop] Let `A = ⨁ E i` with `E i` finitely generated projective.
Then (1) restriction identifies `H = A^∨` with the projective limit of the duals of the finite
partial sums `A_S`; (2) the restrictions `H → A_S^∨` are surjective, and so are the transition maps
`A_T^∨ → A_S^∨`; (3) the topology of pointwise convergence on `H` is the projective limit topology,
the `A_S^∨` being discrete. Projectivity of the `E i` is not needed. -/
@[buffalo "_lTf_L0yvrU-20536"]
theorem dual_directSum [DecidableEq ι] (hE : DirectSum.IsInternal E) [∀ i, Module.Finite k (E i)] :
    (∀ ℓ : ∀ S : Finset ι, partSum E S →ₗ[k] k,
      (∀ S T (h : S ⊆ T), ℓ T ∘ₗ Submodule.inclusion (partSum_mono E h) = ℓ S) →
        ∃! s : A →ₗ[k] k, ∀ S, s ∘ₗ (partSum E S).subtype = ℓ S) ∧
    (∀ (S : Finset ι) (f : partSum E S →ₗ[k] k), ∃ s : A →ₗ[k] k,
      s ∘ₗ (partSum E S).subtype = f) ∧
    (∀ (S T : Finset ι) (h : S ⊆ T) (f : partSum E S →ₗ[k] k), ∃ g : partSum E T →ₗ[k] k,
      g ∘ₗ Submodule.inclusion (partSum_mono E h) = f) ∧
    ptTop (k := k) A = ⨅ S : Finset ι,
      TopologicalSpace.induced (fun s ↦ s ∘ₗ (partSum E S).subtype) ⊥ := by
  have htop : ⨆ i, E i = ⊤ := hE.submodule_iSup_eq_top
  have hsurj : ∀ (S : Finset ι) (f : partSum E S →ₗ[k] k), ∃ s : A →ₗ[k] k,
      s ∘ₗ (partSum E S).subtype = f := by
    intro S f
    have hc : IsCompl (partSum E S) (⨆ i ∈ (↑S : Set ι)ᶜ, E i) := by
      refine ⟨?_, ?_⟩
      · exact hE.submodule_iSupIndep.disjoint_biSup_biSup (s := (S : Set ι)) (t := (↑S : Set ι)ᶜ)
          disjoint_compl_right
      · rw [codisjoint_iff, eq_top_iff, ← htop]
        refine iSup_le fun i ↦ ?_
        by_cases hi : i ∈ S
        · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
        · exact le_sup_of_le_right (le_iSup₂_of_le i (by simpa using hi) le_rfl)
    refine ⟨f ∘ₗ Submodule.projectionOnto _ _ hc, LinearMap.ext fun x ↦ congrArg f ?_⟩
    exact Submodule.projectionOnto_apply_left hc x
  refine ⟨fun ℓ hℓ ↦ ?_, hsurj, fun S T h f ↦ ?_, ?_⟩
  · choose σ hσ using exists_mem_partSum htop
    have key : ∀ (a : A) (S : Finset ι) (ha : a ∈ partSum E S),
        ℓ (σ a) ⟨a, hσ a⟩ = ℓ S ⟨a, ha⟩ := by
      intro a S ha
      rw [← hℓ (σ a) (σ a ∪ S) Finset.subset_union_left, ← hℓ S (σ a ∪ S) Finset.subset_union_right]
      rfl
    refine ⟨{ toFun := fun a ↦ ℓ (σ a) ⟨a, hσ a⟩, map_add' := fun a b ↦ ?_,
              map_smul' := fun c a ↦ ?_ }, fun S ↦ LinearMap.ext fun a ↦ key a.val S a.property,
      fun s hs ↦ LinearMap.ext fun a ↦ ?_⟩
    · have ha := partSum_mono E (Finset.subset_union_left (s₂ := σ b)) (hσ a)
      have hb := partSum_mono E (Finset.subset_union_right (s₁ := σ a)) (hσ b)
      rw [key a _ ha, key b _ hb, key (a + b) _ (add_mem ha hb), ← map_add]
      rfl
    · rw [key (c • a) _ (Submodule.smul_mem _ c (hσ a)), RingHom.id_apply, ← map_smul]
      rfl
    · change s a = ℓ (σ a) ⟨a, hσ a⟩
      rw [← hs]
      rfl
  · obtain ⟨s, hs⟩ := hsurj S f
    exact ⟨s ∘ₗ (partSum E T).subtype, hs⟩
  · refine le_antisymm (le_iInf fun S ↦ ?_) ?_
    · rintro U ⟨V, -, rfl⟩
      refine (isOpen_ptTop_iff _).mpr fun s₀ hs₀ ↦ ?_
      have hfg : (partSum E S).FG := Submodule.fg_biSup S E fun i _ ↦ Module.Finite.iff_fg.mp
        inferInstance
      obtain ⟨F, hF⟩ := hfg
      refine ⟨F, fun s hs ↦ ?_⟩
      have : s ∘ₗ (partSum E S).subtype = s₀ ∘ₗ (partSum E S).subtype := by
        ext ⟨x, hx⟩
        have hle : partSum E S ≤ LinearMap.ker (s - s₀) := by
          rw [← hF, Submodule.span_le]
          intro y hy
          simpa [sub_eq_zero] using hs y hy
        simpa [sub_eq_zero] using hle hx
      rwa [Set.mem_preimage, this]
    · intro U hU
      let t : TopologicalSpace (A →ₗ[k] k) := ⨅ S : Finset ι,
        TopologicalSpace.induced (fun s ↦ s ∘ₗ (partSum E S).subtype) ⊥
      change IsOpen U
      rw [isOpen_iff_forall_mem_open]
      intro s₀ hs₀
      obtain ⟨F, hF⟩ := (isOpen_ptTop_iff U).mp hU s₀ hs₀
      choose σ hσ using exists_mem_partSum htop
      let S := F.biUnion σ
      refine ⟨(fun s : A →ₗ[k] k ↦ s ∘ₗ (partSum E S).subtype) ⁻¹'
        {s₀ ∘ₗ (partSum E S).subtype}, fun s hs ↦ hF s fun a ha ↦ ?_,
        (iInf_le (fun S : Finset ι ↦ TopologicalSpace.induced
          (fun s : A →ₗ[k] k ↦ s ∘ₗ (partSum E S).subtype) ⊥) S) _ ⟨_, trivial, rfl⟩, rfl⟩
      exact LinearMap.congr_fun (Set.mem_singleton_iff.mp hs)
        ⟨a, partSum_mono E (Finset.subset_biUnion_of_mem σ ha) (hσ a)⟩

end Lim

end Buffalo.Groupes.Part02
