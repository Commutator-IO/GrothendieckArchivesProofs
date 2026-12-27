/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2FiniteDisc
public import Grothendieck.Topology.Folder140_2FinitePlane
public import Grothendieck.Topology.Folder140_2RealLociSurfaces
public import Grothendieck.Topology.Folder140_2SplittingsCovering
import Grothendieck.Attr

/-!
# Finite groups of conformal operations on a surface (folder 140-2, pages 147–149, 193–198)

« Conséquence du lemme fondamental »: let `Γ` be a finite group which operates faithfully on a
surface `U`, whose universal covering `Ũ` is not compact, and let `ℰ` be the extension of `Γ` by
`π = Aut_U(Ũ)`. If `U` is orientable the page supposes that an operation other than `1` preserves
the orientation; if not, that `Γ` has at least three elements. Then the fixed points of `Γ`
correspond to the classes of splittings of `ℰ`.

On the page the operations are homeomorphisms. We suppose that `Ũ` is the unit disc or `ℂ` and that
the elements of `ℰ` are holomorphic or antiholomorphic on it, so that `Γ` operates by conformal
maps on `U` with the structure of a quotient; this is the case to which pages 142 to 148 reduce the
theorem. The two hypotheses of the page become `3 ≤ card Γ`, or: the liftings to `Ũ` of some
`γ ≠ 1` are all holomorphic.

* `theoreme_p148_disc`, `theoreme_p148_plane`: the theorem of pages 147 and 148;
* `corollaire_p149_disc`, `corollaire_p149_plane`: the corollary of page 149, when all the
  operations preserve the orientation;
* `eq_one_of_centralises_disc`: page 193, the corollary of the second « lemme fondamental », in the
  case which the page calls « réalisable », and with any `l ≠ 1` in `π` in place of a loop;
* `normalizer_eq_disc`: the beginning of the theorem struck out on page 197, in the same case.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 147–149, 193–198, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Splittings

open Complex Function MulAction Folder140_2FiniteDisc Folder140_2AntiInvolutions
open scoped UnitDisc

section Core

variable {E Γ D U : Type*} [Group E] [Group Γ] [MulAction E D] [MulAction Γ U]
  {p : E →* Γ} {q : D → U} {H A : (D → D) → Prop}

/-- The conclusion a) of the « Lemme fondamental » of page 140 for the finite subgroups of `ℰ`: if
one of their elements other than `1` is of the kind `H`, they have exactly one fixed point. -/
def FixLemma (E : Type*) [Group E] [MulAction E D] (H : (D → D) → Prop) : Prop :=
  ∀ S : Subgroup E, Finite S → (∃ e ∈ S, e ≠ 1 ∧ H (e • ·)) → ∃! x : D, ∀ e ∈ S, e • x = x

omit [MulAction Γ U] in
theorem splitting_injective (s : Splitting p) : Injective s.val := fun a b h => by
  rw [← s.property a, h, s.property]

omit [MulAction Γ U] in
/-- The image of a splitting contains an element other than `1` of the kind `H`. -/
theorem exists_hol (P : Parity H A) (hE : ∀ e : E, H (e • ·) ∨ A (e • ·))
    (hΓ : 3 ≤ Nat.card Γ ∨ ∃ γ : Γ, γ ≠ 1 ∧ ∀ e, p e = γ → H (e • ·)) (s : Splitting p) :
    ∃ γ : Γ, γ ≠ 1 ∧ H (s.val γ • ·) := by
  rcases hΓ with h | ⟨γ, h1, h2⟩
  · by_contra hn
    have h2 : ∀ γ : Γ, γ ≠ 1 → A (s.val γ • ·) := fun γ hγ =>
      (hE _).resolve_left fun h3 => hn ⟨γ, hγ, h3⟩
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Γ, a ≠ b ∧ a ≠ 1 ∧ b ≠ 1 := by
      by_contra h3
      have h4 : Finite Γ := Nat.finite_of_card_ne_zero (by omega)
      have h5 : ∀ a b : {γ : Γ // γ ≠ 1}, a = b := fun a b => by_contra fun h6 =>
        h3 ⟨a, b, fun h7 => h6 (Subtype.ext h7), a.property, b.property⟩
      have h6 : Nat.card {γ : Γ // γ ≠ 1} ≤ 1 :=
        have : Subsingleton {γ : Γ // γ ≠ 1} := ⟨h5⟩
        Finite.card_le_one_iff_subsingleton.2 this
      have h7 := Set.ncard_add_ncard_compl ({1} : Set Γ)
      rw [Set.ncard_singleton] at h7
      have h8 : Nat.card {γ : Γ // γ ≠ 1} = ({1}ᶜ : Set Γ).ncard := rfl
      omega
    refine hn ⟨a * b⁻¹, fun h3 => hab (mul_inv_eq_one.1 h3), ?_⟩
    have h3 := P.anti_anti _ _ (h2 a ha) (h2 b⁻¹ (inv_ne_one.2 hb))
    rwa [show ((s.val a • ·) ∘ (s.val b⁻¹ • ·) : D → D) = (s.val (a * b⁻¹) • ·) from
      funext fun x => by rw [map_mul, mul_smul, comp_apply]] at h3
  · exact ⟨γ, h1, h2 _ (s.property γ)⟩

/-- Pages 147 and 148, a) and b), from the « Lemme fondamental ». -/
theorem core (h : IsExtAction p q) [Finite Γ] (P : Parity H A)
    (hE : ∀ e : E, H (e • ·) ∨ A (e • ·)) (hL : FixLemma (D := D) E H)
    (hΓ : 3 ≤ Nat.card Γ ∨ ∃ γ : Γ, γ ≠ 1 ∧ ∀ e, p e = γ → H (e • ·)) :
    Bijective (classOf h) ∧
      ∀ s : Splitting p, ∀ n ∈ p.ker, (∀ γ, Commute n (s.val γ)) → n = 1 := by
  refine (bijective_iff h).2 fun s => ?_
  obtain ⟨γ, hγ, hH⟩ := exists_hol P hE hΓ s
  have h1 := hL s.val.range (Set.finite_range s.val)
    ⟨s.val γ, ⟨γ, rfl⟩, fun h2 => hγ (splitting_injective s (h2.trans (map_one _).symm)), hH⟩
  simpa only [Fixes, MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using h1

omit [MulAction Γ U] in
/-- Page 149: if all the operations preserve the orientation, each nontrivial partial section has
exactly one fixed point. -/
theorem uniqueFix_of (p : E →* Γ) [Finite Γ] (hE : ∀ e : E, H (e • ·))
    (hL : FixLemma (D := D) E H) : UniqueFix p D := fun S hS => by
  refine hL S ?_ ?_
  · refine Finite.of_injective (fun e : S => p e) fun a b hab => Subtype.ext ?_
    replace hab : p a = p b := hab
    have h1 : (a : E) * (b : E)⁻¹ = 1 := Subgroup.disjoint_def.1 hS.1
      (mul_mem a.property (inv_mem b.property)) (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel])
    exact mul_inv_eq_one.1 h1
  · obtain ⟨e, he⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hS.2
    exact ⟨e, e.property, fun h => he (Subtype.ext h), hE _⟩

/-- Page 193: an element `u ≠ 1` of finite order of the kind `H` which commutes with an operation
without fixed points does not exist. -/
theorem eq_one_of_centralises (hL : FixLemma (D := D) E H) {u : E}
    (hu : H (u • ·)) (hf : IsOfFinOrder u) {l : E} (hl : ∀ x : D, l • x ≠ x)
    (hc : Commute u l) : u = 1 := by
  by_contra h
  obtain ⟨x, hx, hx'⟩ := hL (Subgroup.zpowers u) (hf.finite_zpowers)
    ⟨u, Subgroup.mem_zpowers u, h, hu⟩
  refine hl x (hx' _ fun e he => ?_)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
  rw [← mul_smul, (hc.zpow_left n).eq, mul_smul, hx _ he]

end Core

section Surfaces

variable {U Γ : Type*} [Group Γ] [MulAction Γ U]

theorem fixLemma_disc {E : Type*} [Group E] [MulAction E 𝔻] [FaithfulSMul E 𝔻]
    (hE : ∀ e : E, IsHolD (e • ·) ∨ IsAntiholD (e • ·)) : FixLemma (D := 𝔻) E IsHolD :=
  fun S _ ⟨e, he, h1, h2⟩ => by
    have h3 := (lemme_fondamental_disc (Γ := S) (fun g => hE g)
      ⟨⟨e, he⟩, fun h => h1 (congrArg Subtype.val h), h2⟩).1
    simpa only [Subtype.forall, Subgroup.mk_smul] using h3

theorem fixLemma_plane {E : Type*} [Group E] [MulAction E ℂ] [FaithfulSMul E ℂ]
    (hE : ∀ e : E, Differentiable ℂ (e • · : ℂ → ℂ) ∨ IsAntiholP (e • ·)) :
    FixLemma (D := ℂ) E fun f => Differentiable ℂ f :=
  fun S _ ⟨e, he, h1, h2⟩ => by
    have h3 := (lemme_fondamental_plane (Γ := S) (fun g => hE g)
      ⟨⟨e, he⟩, fun h => h1 (congrArg Subtype.val h), h2⟩).1
    simpa only [Subtype.forall, Subgroup.mk_smul] using h3

variable [TopologicalSpace U] [ContinuousConstSMul Γ U] [Finite Γ] [FaithfulSMul Γ U]

/-- **Pages 147–148**, théorème, for a surface `U` whose universal covering is the disc and a
finite group `Γ` which operates faithfully, by operations with holomorphic or antiholomorphic
liftings. If `card Γ ≥ 3`, or if some `γ ≠ 1` has only holomorphic liftings: a) the fixed points of
`Γ` correspond bijectively to the classes of `π`-conjugation of splittings of `ℰ → Γ`; b) we have
`π^{Γ'} = 1` for each subgroup `Γ'` section of the extension; c) if `Γ` has a fixed point, it is
cyclic or dihedral, and the subgroup of the operations with holomorphic liftings in `Γ'` is
cyclic. -/
@[montpellier "140-2, 148"]
theorem theoreme_p148_disc {q : 𝔻 → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsHolD (e • ·) ∨ IsAntiholD (e • ·))
    (hΓ : 3 ≤ Nat.card Γ ∨ ∃ γ : Γ, γ ≠ 1 ∧ ∀ e : Lifts q Γ, pr q Γ e = γ → IsHolD (e • ·)) :
    Bijective (classOf (isExtAction (Γ := Γ) hq hs)) ∧
    (∀ s : Splitting (pr q Γ), ∀ n ∈ (pr q Γ).ker, (∀ γ, Commute n (s.val γ)) → n = 1) ∧
    ((fixedPoints Γ U).Nonempty → IsCyclic Γ ∨ ∃ n, Nonempty (Γ ≃* DihedralGroup n)) ∧
    ∀ s : Splitting (pr q Γ), ∃ Γ₀ : Subgroup Γ,
      (∀ γ, γ ∈ Γ₀ ↔ IsHolD (s.val γ • ·)) ∧ IsCyclic Γ₀ := by
  have := lifts_faithful (Γ := Γ) hs
  have h1 := core (isExtAction (Γ := Γ) hq hs) parityD hE (fixLemma_disc hE) hΓ
  have h2 : ∀ s : Splitting (pr q Γ), ∃ Γ₀ : Subgroup Γ, (∀ γ, γ ∈ Γ₀ ↔ IsHolD (s.val γ • ·)) ∧
      IsCyclic Γ₀ ∧ (Γ₀ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card Γ₀))) := fun s => by
    let : MulAction Γ 𝔻 := MulAction.compHom 𝔻 s.val
    have : FaithfulSMul Γ 𝔻 := ⟨fun h => splitting_injective s (eq_of_smul_eq_smul (α := 𝔻) h)⟩
    obtain ⟨-, Γ₀, h3, h4, h5, -⟩ := lemme_fondamental_disc (Γ := Γ) (fun γ => hE (s.val γ))
      (exists_hol parityD hE hΓ s)
    exact ⟨Γ₀, h3, h4, h5⟩
  refine ⟨h1.1, h1.2, fun ⟨u, hu⟩ => ?_, fun s => (h2 s).imp fun _ h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨s, -⟩ := Quotient.exists_rep (classOf (isExtAction (Γ := Γ) hq hs) ⟨u, hu⟩)
  obtain ⟨Γ₀, -, h4, h5⟩ := h2 s
  by_cases h6 : Γ₀ = ⊤
  · subst h6
    exact Or.inl (isCyclic_of_surjective _ (Subgroup.topEquiv (G := Γ)).surjective)
  · exact Or.inr ⟨_, h5 h6⟩

/-- **Pages 147–148**, théorème, for a surface `U` whose universal covering is `ℂ`, as in
`theoreme_p148_disc`. -/
@[montpellier "140-2, 148"]
theorem theoreme_p148_plane {q : ℂ → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, Differentiable ℂ (e • · : ℂ → ℂ) ∨ IsAntiholP (e • ·))
    (hΓ : 3 ≤ Nat.card Γ ∨ ∃ γ : Γ, γ ≠ 1 ∧ ∀ e : Lifts q Γ, pr q Γ e = γ →
      Differentiable ℂ (e • · : ℂ → ℂ)) :
    Bijective (classOf (isExtAction (Γ := Γ) hq hs)) ∧
    (∀ s : Splitting (pr q Γ), ∀ n ∈ (pr q Γ).ker, (∀ γ, Commute n (s.val γ)) → n = 1) ∧
    ((fixedPoints Γ U).Nonempty → IsCyclic Γ ∨ ∃ n, Nonempty (Γ ≃* DihedralGroup n)) ∧
    ∀ s : Splitting (pr q Γ), ∃ Γ₀ : Subgroup Γ,
      (∀ γ, γ ∈ Γ₀ ↔ Differentiable ℂ (s.val γ • · : ℂ → ℂ)) ∧ IsCyclic Γ₀ := by
  have := lifts_faithful (Γ := Γ) hs
  have h1 := core (isExtAction (Γ := Γ) hq hs) parityP hE (fixLemma_plane hE) hΓ
  have h2 : ∀ s : Splitting (pr q Γ), ∃ Γ₀ : Subgroup Γ,
      (∀ γ, γ ∈ Γ₀ ↔ Differentiable ℂ (s.val γ • · : ℂ → ℂ)) ∧
      IsCyclic Γ₀ ∧ (Γ₀ ≠ ⊤ → Nonempty (Γ ≃* DihedralGroup (Nat.card Γ₀))) := fun s => by
    let : MulAction Γ ℂ := MulAction.compHom ℂ s.val
    have : FaithfulSMul Γ ℂ := ⟨fun h => splitting_injective s (eq_of_smul_eq_smul (α := ℂ) h)⟩
    obtain ⟨-, Γ₀, h3, h4, h5, -⟩ := lemme_fondamental_plane (Γ := Γ) (fun γ => hE (s.val γ))
      (exists_hol parityP hE hΓ s)
    exact ⟨Γ₀, h3, h4, h5⟩
  refine ⟨h1.1, h1.2, fun ⟨u, hu⟩ => ?_, fun s => (h2 s).imp fun _ h => ⟨h.1, h.2.1⟩⟩
  obtain ⟨s, -⟩ := Quotient.exists_rep (classOf (isExtAction (Γ := Γ) hq hs) ⟨u, hu⟩)
  obtain ⟨Γ₀, -, h4, h5⟩ := h2 s
  by_cases h6 : Γ₀ = ⊤
  · subst h6
    exact Or.inl (isCyclic_of_surjective _ (Subgroup.topEquiv (G := Γ)).surjective)
  · exact Or.inr ⟨_, h5 h6⟩

omit [TopologicalSpace U] [ContinuousConstSMul Γ U] in
/-- Each nontrivial partial section of `ℰ` has exactly one fixed point in the disc, if all the
liftings are holomorphic. -/
theorem uniqueFix_disc {q : 𝔻 → U} (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsHolD (e • ·)) : UniqueFix (pr q Γ) 𝔻 :=
  have := lifts_faithful (Γ := Γ) hs
  uniqueFix_of _ hE (fixLemma_disc fun e => Or.inl (hE e))

omit [TopologicalSpace U] [ContinuousConstSMul Γ U] in
theorem uniqueFix_plane {q : ℂ → U} (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, Differentiable ℂ (e • · : ℂ → ℂ)) : UniqueFix (pr q Γ) ℂ :=
  have := lifts_faithful (Γ := Γ) hs
  uniqueFix_of (H := fun f : ℂ → ℂ => Differentiable ℂ f) _ hE
    (fixLemma_plane fun e => Or.inl (hE e))

/-- **Page 149**, corollaire, for a surface `U` whose universal covering is the disc and a finite
group `Γ` which operates faithfully, all the liftings being holomorphic. Let `U^!` be the set of
the `x` with `Γ_x ≠ 1`. a) The partial section attached to such an `x`, the stabiliser of a point
above `x`, is maximal among those other than `1`; b) `U^!` corresponds bijectively to the classes of
`π`-conjugation of these maximal partial sections; c) `π^{Γ'} = 1` for each partial section
`Γ' ≠ 1`. -/
@[montpellier "140-2, 149"]
theorem corollaire_p149_disc {q : 𝔻 → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsHolD (e • ·)) :
    (∀ x : 𝔻, stabilizer Γ (q x) ≠ ⊥ →
      Maximal (IsPartial (pr q Γ)) (stabilizer (Lifts q Γ) x)) ∧
    Bijective (pointClass (isExtAction (Γ := Γ) hq hs) (uniqueFix_disc hs hE)) ∧
    ∀ S, IsPartial (pr q Γ) S → ∀ n ∈ (pr q Γ).ker, (∀ e ∈ S, Commute n e) → n = 1 :=
  have h := isExtAction (Γ := Γ) hq hs
  have H := uniqueFix_disc hs hE
  ⟨fun _ => stab_maximal h H, pointClass_bijective h H, fun _ hS _ => eq_one_of_commute h H hS⟩

/-- **Page 149**, corollaire, for a surface `U` whose universal covering is `ℂ`, as in
`corollaire_p149_disc`. -/
@[montpellier "140-2, 149"]
theorem corollaire_p149_plane {q : ℂ → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, Differentiable ℂ (e • · : ℂ → ℂ)) :
    (∀ x : ℂ, stabilizer Γ (q x) ≠ ⊥ →
      Maximal (IsPartial (pr q Γ)) (stabilizer (Lifts q Γ) x)) ∧
    Bijective (pointClass (isExtAction (Γ := Γ) hq hs) (uniqueFix_plane hs hE)) ∧
    ∀ S, IsPartial (pr q Γ) S → ∀ n ∈ (pr q Γ).ker, (∀ e ∈ S, Commute n e) → n = 1 :=
  have h := isExtAction (Γ := Γ) hq hs
  have H := uniqueFix_plane hs hE
  ⟨fun _ => stab_maximal h H, pointClass_bijective h H, fun _ hS _ => eq_one_of_commute h H hS⟩

omit [TopologicalSpace U] [ContinuousConstSMul Γ U] [Finite Γ] [FaithfulSMul Γ U] in
/-- **Page 193**, corollaire of the « lemme fondamental » on the loop groups, in the realisable
case. Let `E` operate faithfully on the disc by holomorphic maps. An element `u` of `E` of finite
order which commutes with an operation `l` without fixed points is `1`. On the page `u` is a direct
automorphism of finite order of a loop group `π` which centralises a loop subgroup, `u` is not
supposed to come from an operation on a surface, and the page admits that it does. -/
@[montpellier "140-2, 193"]
theorem eq_one_of_centralises_disc {E : Type*} [Group E] [MulAction E 𝔻] [FaithfulSMul E 𝔻]
    (hE : ∀ e : E, IsHolD (e • ·)) {u l : E} (hf : IsOfFinOrder u) (hl : ∀ x : 𝔻, l • x ≠ x)
    (hc : Commute u l) : u = 1 :=
  eq_one_of_centralises (fixLemma_disc fun e => Or.inl (hE e)) (hE u) hf hl hc

/-- The normaliser in `ℰ` of a finite subgroup `Γ₀ ≠ 1` which meets `π` only in `1` is its
centraliser, for the disc and holomorphic liftings. The statement of page 197, on the finite
subgroups of `Aut_lac(π)⁰`, is struck out there. -/
theorem normalizer_eq_disc {q : 𝔻 → U} (hq : IsCoveringMap q) (hs : Surjective q)
    (hE : ∀ e : Lifts q Γ, IsHolD (e • ·)) {S : Subgroup (Lifts q Γ)}
    (hS : IsPartial (pr q Γ) S) :
    Subgroup.normalizer (S : Set (Lifts q Γ)) = Subgroup.centralizer (S : Set (Lifts q Γ)) := by
  have := lifts_faithful (Γ := Γ) hs
  have h := isExtAction (Γ := Γ) hq hs
  refine normalizer_eq (uniqueFix_disc hs hE) (fun x e he f hf => ?_) hS
  by_cases he1 : e = 1
  · rw [he1]
    exact Commute.one_left f
  have hfin : Finite (stabilizer (Lifts q Γ) x) :=
    Finite.of_injective (fun e : stabilizer (Lifts q Γ) x => pr q Γ e) fun a b hab =>
      Subtype.ext (mul_inv_eq_one.1 (Subgroup.disjoint_def.1 (h.stab x).1
        (mul_mem a.property (inv_mem b.property)) (by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          exact mul_inv_eq_one.2 hab)))
  obtain ⟨-, Γ₀, h1, h2, -⟩ := lemme_fondamental_disc (Γ := stabilizer (Lifts q Γ) x)
    (fun g => Or.inl (hE g)) ⟨⟨e, he⟩, fun h3 => he1 (congrArg Subtype.val h3), hE e⟩
  let _ := h2.commGroup
  have h3 := mul_comm (G := Γ₀) ⟨⟨e, he⟩, (h1 _).2 (hE e)⟩ ⟨⟨f, hf⟩, (h1 _).2 (hE f)⟩
  exact congrArg (fun z : Γ₀ => (z.val.val : Lifts q Γ)) h3

end Surfaces

end Grothendieck.Folder140_2Splittings
