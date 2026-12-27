/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2FiniteTopological
public import Grothendieck.Topology.Folder140_2SplittingsSurfaces
import Grothendieck.Attr

/-!
# Finite groups of homeomorphisms of a surface (folder 140-2, pages 147–149, 193–198)

The « Conséquence du lemme fondamental » of pages 147 to 149, for operations which are any
homeomorphisms, as on the page. `Folder140_2SplittingsSurfaces` has it for conformal operations.
Here `Γ` is a finite group which operates faithfully on `U`, `q : D → U` is a covering with `D`
homeomorphic to `ℂ`, and `ℰ` is the group of the liftings to `D` of the operations of `Γ`, an
extension of `Γ` by `π = Aut_U(D)`. That the universal covering of a surface is homeomorphic to `ℂ`
when it is not compact is not proved here: it is the hypothesis `φ : D ≃ₜ ℂ`.

* `theoreme_p148_top`: the theorem of pages 147 and 148;
* `corollaire_p149_top`: the corollary of page 149, when all the liftings respect the orientation;
* `eq_one_of_centralises_top`: page 193;
* `normalizer_eq_top`: the beginning of the theorem struck out on page 197;
* `linear_iff_conformal`: what is left of the « Lemme fondamental » of page 140. The operations are
  linear in a coordinate of `D` on `ℂ` if and only if they are holomorphic or antiholomorphic for a
  conformal structure of `D` which makes it the plane or the disc.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 140–149, 193–198, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Splittings

open Function MulAction Folder140_2FiniteDisc Folder140_2Newman Folder140_2AntiInvolutions
open scoped Complex.UnitDisc

variable {D : Type*} [TopologicalSpace D] (φ : D ≃ₜ ℂ)

/-- The « Lemme fondamental » a) of page 140, for groups of homeomorphisms. -/
theorem fixLemma_top {E : Type*} [Group E] [MulAction E D] [ContinuousConstSMul E D]
    [FaithfulSMul E D] : FixLemma (D := D) E (IsDir φ) :=
  fun S _ ⟨e, he, h1, h2⟩ => by
    have : ContinuousConstSMul S D := ⟨fun g => continuous_const_smul (g : E)⟩
    have h3 := (lemme_fondamental_top φ (Γ := S)
      ⟨⟨e, he⟩, fun h => h1 (congrArg Subtype.val h), h2⟩).1
    simpa only [Subtype.forall, Subgroup.mk_smul] using h3

/-- **Page 193**, corollaire of the « lemme fondamental » on the loop groups, in the realisable
case. Let `E` operate faithfully by homeomorphisms on a space homeomorphic to `ℂ`. An element `u`
of finite order which respects the orientation and which commutes with an operation `l` without
fixed points is `1`. On the page `u` is a direct automorphism of finite order of a loop group `π`
which centralises a loop subgroup, `u` is not supposed to come from an operation on a surface, and
the page admits that it does. -/
@[montpellier "140-2, 193"]
theorem eq_one_of_centralises_top {E : Type*} [Group E] [MulAction E D] [ContinuousConstSMul E D]
    [FaithfulSMul E D] {u l : E} (hu : IsDir φ (u • ·)) (hf : IsOfFinOrder u)
    (hl : ∀ x : D, l • x ≠ x) (hc : Commute u l) : u = 1 :=
  eq_one_of_centralises (fixLemma_top φ) hu hf hl hc

section Surfaces

variable {U Γ : Type*} [Group Γ] [MulAction Γ U]

instance {q : D → U} : ContinuousConstSMul (Lifts q Γ) D := ⟨fun a => a.val.fst.continuous⟩

/-- Each lifting respects or reverses the orientation. -/
theorem lifts_isDir_or {q : D → U} (e : Lifts q Γ) : IsDir φ (e • ·) ∨ IsInd φ (e • ·) :=
  isDir_or_isInd φ e.val.fst

theorem uniqueFix_top [Finite Γ] [FaithfulSMul Γ U] {q : D → U} (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsDir φ (e • ·)) : UniqueFix (pr q Γ) D :=
  have := lifts_faithful (Γ := Γ) hs
  uniqueFix_of _ hE (fixLemma_top φ)

variable [TopologicalSpace U] [ContinuousConstSMul Γ U]

include φ in
/-- **Page 139**: `ℰ` is an extension of `Γ` by `π`, and `π` operates freely on `D`. -/
theorem isExtAction_top {q : D → U} (hq : IsCoveringMap q) (hs : Surjective q) :
    IsExtAction (pr q Γ) q :=
  have : ContractibleSpace D := φ.contractibleSpace
  have : LocallyPathConnectedSpace D := φ.isOpenEmbedding.locallyPathConnectedSpace
  isExtAction hq hs

variable [Finite Γ] [FaithfulSMul Γ U]

/-- **Pages 147–148**, théorème, for a finite group `Γ` which operates faithfully by homeomorphisms
on a space `U` with a covering `q : D → U`, `D` homeomorphic to `ℂ`. If `card Γ ≥ 3`, or if all the
liftings of some `γ ≠ 1` respect the orientation: a) the fixed points of `Γ` correspond bijectively
to the classes of `π`-conjugation of splittings of `ℰ → Γ`; b) we have `π^{Γ'} = 1` for each
subgroup `Γ'` section of the extension; c) if `Γ` has a fixed point, it is cyclic or dihedral, and
the subgroup of the operations with liftings in `Γ'` which respect the orientation is cyclic. -/
@[montpellier "140-2, 148"]
theorem theoreme_p148_top {q : D → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hΓ : 3 ≤ Nat.card Γ ∨ ∃ γ : Γ, γ ≠ 1 ∧ ∀ e : Lifts q Γ, pr q Γ e = γ → IsDir φ (e • ·)) :
    Bijective (classOf (isExtAction_top (Γ := Γ) φ hq hs)) ∧
    (∀ s : Splitting (pr q Γ), ∀ n ∈ (pr q Γ).ker, (∀ γ, Commute n (s.val γ)) → n = 1) ∧
    ((fixedPoints Γ U).Nonempty → IsCyclic Γ ∨ ∃ n, Nonempty (Γ ≃* DihedralGroup n)) ∧
    ∀ s : Splitting (pr q Γ), ∃ Γ₀ : Subgroup Γ,
      (∀ γ, γ ∈ Γ₀ ↔ IsDir φ (s.val γ • ·)) ∧ IsCyclic Γ₀ := by
  have := lifts_faithful (Γ := Γ) hs
  have hE := lifts_isDir_or φ (Γ := Γ) (q := q)
  have h1 := core (isExtAction_top (Γ := Γ) φ hq hs) (parity_top φ) hE (fixLemma_top φ) hΓ
  have h2 : ∀ s : Splitting (pr q Γ), ∃ Γ₀ : Subgroup Γ, (∀ γ, γ ∈ Γ₀ ↔ IsDir φ (s.val γ • ·)) ∧
      IsCyclic Γ₀ ∧ (Γ₀ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card Γ₀))) := fun s => by
    let : MulAction Γ D := MulAction.compHom D s.val
    have : FaithfulSMul Γ D := ⟨fun h => splitting_injective s (eq_of_smul_eq_smul (α := D) h)⟩
    have : ContinuousConstSMul Γ D := ⟨fun γ => continuous_const_smul (s.val γ)⟩
    exact (lemme_fondamental_top φ (Γ := Γ) (exists_hol (parity_top φ) hE hΓ s)).2
  refine ⟨h1.1, h1.2, fun ⟨u, hu⟩ => ?_, fun s => (h2 s).imp fun _ h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨s, -⟩ := Quotient.exists_rep (classOf (isExtAction_top (Γ := Γ) φ hq hs) ⟨u, hu⟩)
  obtain ⟨Γ₀, -, h4, h5⟩ := h2 s
  by_cases h6 : Γ₀ = ⊤
  · subst h6
    exact Or.inl (isCyclic_of_surjective _ (Subgroup.topEquiv (G := Γ)).surjective)
  · exact Or.inr ⟨_, h5 h6⟩

/-- **Page 149**, corollaire, for a finite group `Γ` which operates faithfully by homeomorphisms on
a space `U` with a covering `q : D → U`, `D` homeomorphic to `ℂ`, all the liftings respecting the
orientation. Let `U^!` be the set of the `x` with `Γ_x ≠ 1`. a) The partial section attached to such
an `x`, the stabiliser of a point above `x`, is maximal among those other than `1`; b) `U^!`
corresponds bijectively to the classes of `π`-conjugation of these maximal partial sections;
c) `π^{Γ'} = 1` for each partial section `Γ' ≠ 1`. -/
@[montpellier "140-2, 149"]
theorem corollaire_p149_top {q : D → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsDir φ (e • ·)) :
    (∀ x : D, stabilizer Γ (q x) ≠ ⊥ →
      Maximal (IsPartial (pr q Γ)) (stabilizer (Lifts q Γ) x)) ∧
    Bijective (pointClass (isExtAction_top (Γ := Γ) φ hq hs) (uniqueFix_top φ hs hE)) ∧
    ∀ S, IsPartial (pr q Γ) S → ∀ n ∈ (pr q Γ).ker, (∀ e ∈ S, Commute n e) → n = 1 :=
  have h := isExtAction_top (Γ := Γ) φ hq hs
  have H := uniqueFix_top φ hs hE
  ⟨fun _ => stab_maximal h H, pointClass_bijective h H, fun _ hS _ => eq_one_of_commute h H hS⟩

/-- The normaliser in `ℰ` of a finite subgroup `Γ₀ ≠ 1` which meets `π` only in `1` is its
centraliser, if all the liftings respect the orientation. The statement of page 197, on the finite
subgroups of `Aut_lac(π)⁰`, is struck out there. -/
theorem normalizer_eq_top {q : D → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsDir φ (e • ·)) {S : Subgroup (Lifts q Γ)}
    (hS : IsPartial (pr q Γ) S) :
    Subgroup.normalizer (S : Set (Lifts q Γ)) = Subgroup.centralizer (S : Set (Lifts q Γ)) := by
  have := lifts_faithful (Γ := Γ) hs
  have h := isExtAction_top (Γ := Γ) φ hq hs
  refine normalizer_eq (uniqueFix_top φ hs hE) (fun x e he f hf => ?_) hS
  by_cases he1 : e = 1
  · rw [he1]
    exact Commute.one_left f
  have hfin : Finite (stabilizer (Lifts q Γ) x) :=
    Finite.of_injective (fun e : stabilizer (Lifts q Γ) x => pr q Γ e) fun a b hab =>
      Subtype.ext (mul_inv_eq_one.1 (Subgroup.disjoint_def.1 (h.stab x).1
        (mul_mem a.property (inv_mem b.property)) (by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          exact mul_inv_eq_one.2 hab)))
  have : ContinuousConstSMul (stabilizer (Lifts q Γ) x) D :=
    ⟨fun g => continuous_const_smul (g : Lifts q Γ)⟩
  obtain ⟨-, Γ₀, h1, h2, -⟩ := lemme_fondamental_top φ (Γ := stabilizer (Lifts q Γ) x)
    ⟨⟨e, he⟩, fun h3 => he1 (congrArg Subtype.val h3), hE e⟩
  let _ := h2.commGroup
  have h3 := mul_comm (G := Γ₀) ⟨⟨e, he⟩, (h1 _).2 (hE e)⟩ ⟨⟨f, hf⟩, (h1 _).2 (hE f)⟩
  exact congrArg (fun z : Γ₀ => (z.val.val : Lifts q Γ)) h3

end Surfaces

/-! ### The invariant conformal structure -/

section Conformal

variable {Γ X : Type*} [Group Γ] [MulAction Γ D] [TopologicalSpace X]

/-- The action on `X` transported from `D` by a homeomorphism. -/
@[reducible]
def transport (Γ : Type*) [Group Γ] [MulAction Γ D] (ψ : D ≃ₜ X) : MulAction Γ X where
  smul g x := ψ (g • ψ.symm x)
  one_smul x := by
    change ψ ((1 : Γ) • ψ.symm x) = x
    rw [one_smul, ψ.apply_symm_apply]
  mul_smul g k x := by
    change ψ ((g * k) • ψ.symm x) = ψ (g • ψ.symm (ψ (k • ψ.symm x)))
    rw [ψ.symm_apply_apply, mul_smul]

omit φ in
/-- **Pages 142–147**, the reduction. Let a finite group `Γ` operate on `D`. There is a
homeomorphism of `D` on `ℂ` which makes each operation a rotation `z ↦ ζz` or a reflection
`z ↦ ζz̄`, `|ζ| = 1`, if and only if `D` has a conformal structure invariant under `Γ` which makes
it the plane or the disc: a homeomorphism on `ℂ` or on the unit disc in which the operations are
holomorphic or antiholomorphic. The page uses the implication from right to left, and gives reasons
for the existence of the structure, which is not proved here. -/
@[montpellier "140-2, 144"]
theorem linear_iff_conformal [Finite Γ] :
    (∃ ψ : D ≃ₜ ℂ, ∀ g : Γ, ∃ ζ, IsRot ψ g ζ ∨ IsRefl ψ g ζ) ↔
    (∃ ψ : D ≃ₜ ℂ, ∀ g : Γ, Differentiable ℂ (fun z => ψ (g • ψ.symm z)) ∨
      IsAntiholP fun z => ψ (g • ψ.symm z)) ∨
    ∃ ψ : D ≃ₜ 𝔻, ∀ g : Γ, IsHolD (fun z => ψ (g • ψ.symm z)) ∨
      IsAntiholD fun z => ψ (g • ψ.symm z) := by
  constructor
  · rintro ⟨ψ, h⟩
    refine Or.inl ⟨ψ, fun g => ?_⟩
    obtain ⟨ζ, h1 | h1⟩ := h g
    · refine Or.inl ?_
      simp only [h1.2, ψ.apply_symm_apply]
      fun_prop
    · refine Or.inr ?_
      simp only [IsAntiholP, h1.2, ψ.apply_symm_apply, map_mul, Complex.conj_conj]
      fun_prop
  · rintro (⟨ψ, h⟩ | ⟨ψ, h⟩)
    · let _ : MulAction Γ ℂ := transport Γ ψ
      obtain ⟨χ, hχ⟩ := exists_linear_plane (Γ := Γ) h
      have h2 : ∀ (g : Γ) x, χ (ψ (g • x)) = χ (g • ψ x) := fun g x => by
        change _ = χ (ψ (g • ψ.symm (ψ x)))
        rw [ψ.symm_apply_apply]
      refine ⟨ψ.trans χ, fun g => ?_⟩
      rcases h g with h1 | h1
      · obtain ⟨ζ, h3⟩ := (hχ g).1 h1
        exact ⟨ζ, Or.inl ⟨h3.1, fun x => (h2 g x).trans (h3.2 _)⟩⟩
      · obtain ⟨ζ, h3⟩ := (hχ g).2 h1
        exact ⟨ζ, Or.inr ⟨h3.1, fun x => (h2 g x).trans (h3.2 _)⟩⟩
    · let _ : MulAction Γ 𝔻 := transport Γ ψ
      obtain ⟨χ, hχ⟩ := exists_linear_disc (Γ := Γ) h
      have h2 : ∀ (g : Γ) x, χ (ψ (g • x)) = χ (g • ψ x) := fun g x => by
        change _ = χ (ψ (g • ψ.symm (ψ x)))
        rw [ψ.symm_apply_apply]
      refine ⟨ψ.trans χ, fun g => ?_⟩
      rcases h g with h1 | h1
      · obtain ⟨ζ, h3⟩ := (hχ g).1 h1
        exact ⟨ζ, Or.inl ⟨h3.1, fun x => (h2 g x).trans (h3.2 _)⟩⟩
      · obtain ⟨ζ, h3⟩ := (hχ g).2 h1
        exact ⟨ζ, Or.inr ⟨h3.1, fun x => (h2 g x).trans (h3.2 _)⟩⟩

end Conformal

end Grothendieck.Folder140_2Splittings
