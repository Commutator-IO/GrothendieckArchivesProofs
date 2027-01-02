/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Group
import Grothendieck.Attr

/-!
# Folder 140-4, pages 202, 203, 221, 222: Lie approximations

**The smallest subgroup, pages 202 and 203.** Condition 4°) on a homomorphism `M → G(𝔸)`, `G` an
affine group scheme over `ℚ` and `𝔸` the ring of adeles, asks that `G` have no closed subgroup
`G' ≠ G` such that the homomorphism factors through `G'(𝔸)`. The « NB » of page 203 states that
otherwise there is a unique smallest `G'` through which it factors, and that it satisfies 4°). We
prove this in terms of the Hopf algebra `H` of `G`: the closed subgroups correspond to the Hopf
ideals of `H`, and the points of `G'` are those which vanish on the ideal. The argument works for
any set of points of `G` with values in any algebra.

**The group `M^φ`, pages 221 and 222.** For a group scheme `𝒢` over `ℚ`, the subgroup `Π` and
exterior homomorphisms `kᵢ : 𝔾_a → 𝒢`, page 221 considers the pairs `(u, μ)` of an automorphism of
`𝒢` and a `μ` of `𝔾_m` such that locally, for each `i`, (69) `u(kᵢ(λ)) = f⁻¹kᵢ(μλ)f` for a section
`f` of `Π`; the page omits `kᵢ` on the right. It uses the homomorphism from `𝒢` to this group by
the inner automorphisms, on which `μ = 1`; page 222, it is injective when the centre of `𝒢` is
trivial. We treat the points with values in one ring, without localisation.

* With `f` in `𝒢` the pairs form a group, `pairGroup`, which contains the inner automorphisms, and
  the statements of the pages hold: `inn`, `multiplier`, `multiplier_inn`, `chiGamma`,
  `inn_injective_iff`.
* With `f` in `Π`, as (69) is written, an inner automorphism of `𝒢` need not define such a pair:
  `inner_mem_pairs_fails`, when `𝒢` permutes the classes of the `kᵢ` under `Π`.

## Not formalised

The homomorphism (71) `M → M^φ` and the approximation of page 222, which need group schemes.

## References

* A. Grothendieck, cote 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 202, 203,
  220–222, facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4LieApproximation

/-! ## The smallest closed subgroup -/

section Smallest

variable {k H A : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- The sum of a family of Hopf ideals is a Hopf ideal: the intersection of a family of closed
subgroups is a closed subgroup. -/
lemma isHopfIdeal_sSup {S : Set (Ideal H)} (hS : ∀ I ∈ S, I.IsHopfIdeal k) :
    (sSup S).IsHopfIdeal k where
  counit_eq_zero x hx := by
    have h : sSup S ≤ RingHom.ker (Bialgebra.counitAlgHom k H).toRingHom :=
      sSup_le fun I hI y hy => (hS I hI).counit_eq_zero hy
    exact h hx
  map_mkQ_comul_eq_zero x hx := by
    let J := sSup S
    let ψ : H →ₐ[k] TensorProduct k (H ⧸ J) (H ⧸ J) :=
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k J) (Ideal.Quotient.mkₐ k J)).comp
        (Bialgebra.comulAlgHom k H)
    have h : sSup S ≤ RingHom.ker ψ.toRingHom := by
      refine sSup_le fun I hI y hy => ?_
      let q : H ⧸ I →ₐ[k] H ⧸ J := Ideal.Quotient.factorₐ k (le_sSup hI)
      have h1 : TensorProduct.map (Ideal.Quotient.mkₐ k I).toLinearMap
          (Ideal.Quotient.mkₐ k I).toLinearMap (Coalgebra.comul (R := k) y) = 0 :=
        (hS I hI).map_mkQ_comul_eq_zero hy
      have h2 := congrArg (TensorProduct.map q.toLinearMap q.toLinearMap) h1
      rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp] at h2
      exact h2
    exact h hx
  antipode_mem x hx := by
    have h : sSup S ≤ (sSup S).comap (HopfAlgebra.antipodeAlgHom k H) :=
      sSup_le fun I hI y hy => le_sSup hI ((hS I hI).antipode_mem hy)
    exact h hx

/-- The points `x` of `G` with values in `A` belong to the closed subgroup of ideal `I`: they
vanish on `I`. -/
def FactorsThrough {X : Type*} (x : X → H →ₐ[k] A) (I : Ideal H) : Prop :=
  ∀ m, I ≤ RingHom.ker (x m).toRingHom

variable (k) in
/-- Page 203, « NB »: among the closed subgroups `G'` of `G`, that is, the Hopf ideals `I` of its
algebra `H`, such that the homomorphism `x : M → G(A)` factors through `G'(A)`, there is a unique
smallest one, of greatest ideal; and it satisfies condition 4°): the only closed subgroup of `G'`
through which `x` factors is `G'`. The proof does not use that `x` is a homomorphism. -/
@[montpellier "140-4, 203"]
theorem existsUnique_smallest {X : Type*} (x : X → H →ₐ[k] A) :
    ∃! I : Ideal H, I.IsHopfIdeal k ∧ FactorsThrough x I ∧
      (∀ J : Ideal H, J.IsHopfIdeal k → FactorsThrough x J → J ≤ I) ∧
      ∀ J : Ideal H, J.IsHopfIdeal k → FactorsThrough x J → I ≤ J → J = I := by
  let S : Set (Ideal H) := {I | I.IsHopfIdeal k ∧ FactorsThrough x I}
  have h1 : ∀ J : Ideal H, J.IsHopfIdeal k → FactorsThrough x J → J ≤ sSup S :=
    fun J hJ hJ' => le_sSup ⟨hJ, hJ'⟩
  refine ⟨sSup S, ⟨isHopfIdeal_sSup fun I hI => hI.1, fun m => sSup_le fun I hI => hI.2 m, h1,
    fun J hJ hJ' hle => le_antisymm (h1 J hJ hJ') hle⟩, ?_⟩
  rintro I ⟨hI, hI', hI2, -⟩
  exact le_antisymm (h1 I hI hI') (hI2 _ (isHopfIdeal_sSup fun I hI => hI.1)
    fun m => sSup_le fun I hI => hI.2 m)

end Smallest

/-! ## The group `M^φ` -/

section Pairs

variable {R G I : Type*} [CommRing R] [Group G] (P : Subgroup G) (κ : I → Multiplicative R →* G)

/-- Page 221, (69), on the points with values in `R`: the pairs `(u, μ)` such that, for each `i`,
`u(kᵢ(λ)) = f⁻¹kᵢ(μλ)f` for some `f` of the subgroup `P`. -/
@[montpellier "140-4, 221"]
def pairs : Set (MulAut G × Rˣ) :=
  {p | ∀ i, ∃ f ∈ P, ∀ c : R,
    p.1 (κ i (.ofAdd c)) = f⁻¹ * κ i (.ofAdd ((p.2 : R) * c)) * f}

/-- Page 221: the pairs form a group, for `f` in the whole group `𝒢`. -/
@[montpellier "140-4, 221"]
def pairGroup : Subgroup (MulAut G × Rˣ) where
  carrier := pairs ⊤ κ
  one_mem' i := ⟨1, Subgroup.mem_top _, fun c => by
    rw [inv_one, one_mul, mul_one, Prod.snd_one, Units.val_one, one_mul]
    rfl⟩
  mul_mem' := by
    rintro ⟨u, μ⟩ ⟨v, ν⟩ hu hv i
    obtain ⟨f, -, hf⟩ := hu i
    obtain ⟨g, -, hg⟩ := hv i
    refine ⟨f * u g, Subgroup.mem_top _, fun c => ?_⟩
    change u (v (κ i (.ofAdd c))) = (f * u g)⁻¹ * κ i (.ofAdd ((μ : R) * ν * c)) * (f * u g)
    have h1 : v (κ i (.ofAdd c)) = _ := hg c
    have h2 : u (κ i (.ofAdd ((ν : R) * c))) = _ := hf _
    rw [h1, map_mul, map_mul, map_inv, h2, mul_assoc (μ : R)]
    group
  inv_mem' := by
    rintro ⟨u, μ⟩ hu i
    obtain ⟨f, -, hf⟩ := hu i
    refine ⟨u⁻¹ f⁻¹, Subgroup.mem_top _, fun c => ?_⟩
    change u⁻¹ (κ i (.ofAdd c)) = _
    have h1 : u (κ i (.ofAdd (((μ⁻¹ : Rˣ) : R) * c))) = _ := hf _
    rw [Units.mul_inv_cancel_left] at h1
    apply u.injective
    rw [MulAut.apply_inv_self]
    change _ = u ((u⁻¹ f⁻¹)⁻¹ * κ i (.ofAdd (((μ⁻¹ : Rˣ) : R) * c)) * u⁻¹ f⁻¹)
    rw [map_mul, map_mul, map_inv, MulAut.apply_inv_self, h1]
    group

/-- Page 221: the homomorphism `(u, μ) ↦ μ`. -/
@[montpellier "140-4, 221"]
def multiplier : pairGroup κ →* Rˣ := (MonoidHom.snd _ _).comp (pairGroup κ).subtype

/-- Pages 221 and 222: the homomorphism from `𝒢` to the group of the pairs by the inner
automorphisms. -/
@[montpellier "140-4, 221"]
def inn : G →* pairGroup κ where
  toFun g := ⟨(MulAut.conj g, 1), fun i => ⟨g⁻¹, Subgroup.mem_top _, fun c => by
    rw [inv_inv, Units.val_one, one_mul]
    rfl⟩⟩
  map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
  map_mul' g h := Subtype.ext (Prod.ext (map_mul _ g h) (one_mul 1).symm)

/-- Page 221: the multiplier is trivial on the image of `𝒢`. -/
@[montpellier "140-4, 221"]
theorem multiplier_inn (g : G) : multiplier κ (inn κ g) = 1 := rfl

/-- The image of `𝒢` is a normal subgroup of the group of the pairs. -/
instance normal_range_inn : (inn κ).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ ⟨⟨u, μ⟩, hu⟩
    refine ⟨u g, Subtype.ext (Prod.ext (MulEquiv.ext fun x => ?_) ?_)⟩
    · change u g * x * (u g)⁻¹ = u (g * u⁻¹ x * g⁻¹)
      rw [map_mul, map_mul, MulAut.apply_inv_self, map_inv]
    · change 1 = μ * 1 * μ⁻¹
      rw [mul_one, mul_inv_cancel]

/-- Page 221, (70): the multiplier factors through `Γ^φ = M^φ/Im 𝒢`. -/
@[montpellier "140-4, 221"]
def chiGamma : pairGroup κ ⧸ (inn κ).range →* Rˣ :=
  QuotientGroup.lift _ (multiplier κ) fun x hx => by
    obtain ⟨g, rfl⟩ := hx
    exact multiplier_inn κ g

/-- Page 222: `𝒢 → M^φ` is injective when the centre of `𝒢` is trivial, and only then. -/
@[montpellier "140-4, 222"]
theorem inn_injective_iff : Function.Injective (inn κ) ↔ Subgroup.center G = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, show (inn κ).ker = Subgroup.center G by
    ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h x
      have h1 : g * x * g⁻¹ = x := DFunLike.congr_fun (congrArg (fun y => y.val.1) h) x
      exact (mul_inv_eq_iff_eq_mul.1 h1).symm
    · intro h
      refine Subtype.ext (Prod.ext (MulEquiv.ext fun x => ?_) rfl)
      change g * x * g⁻¹ = x
      rw [← h x, mul_inv_cancel_right]]

end Pairs

/-! ## The condition with `f` in `Π` -/

section Example

/-- The action of the permutations of the three coordinates on `ℚ³`. -/
def permAct : Equiv.Perm (Fin 3) →* MulAut (Multiplicative (Fin 3 → ℚ)) where
  toFun s := AddEquiv.toMultiplicative
    { toFun := fun v i => v (s⁻¹ i)
      invFun := fun v i => v (s i)
      left_inv := fun v => funext fun i => congrArg v (s.symm_apply_apply i)
      right_inv := fun v => funext fun i => congrArg v (s.apply_symm_apply i)
      map_add' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Page 221 takes the section `f` of (69) in the subgroup `Π`, and uses the homomorphism from `𝒢`
to the group of the pairs by the inner automorphisms. With `f` in `Π` such a pair `(int(g), μ)`
need not exist: in `𝒢 = ℚ³ ⋊ 𝔖₃`, with `Π = ℚ³` and the `kᵢ` given by the three coordinates, there
is a `g` for which it does not, whatever `μ`. The groups of page 32 have this form, up to the
quotient of `ℚ³` by the diagonal: `Π` is commutative and `𝔖₃` permutes the `kᵢ`. With `f` in `𝒢` it
always exists, by `inn`. The example is ours. -/
@[montpellier "140-4, 221"]
theorem inner_mem_pairs_fails : ∃ (G : Type) (_ : Group G) (P : Subgroup G)
    (κ : Fin 3 → Multiplicative ℚ →* G), P.Normal ∧ (∀ i c, κ i c ∈ P) ∧
      ∃ g : G, ∀ μ : ℚˣ, (MulAut.conj g, μ) ∉ pairs P κ := by
  let κ : Fin 3 → Multiplicative ℚ →* Multiplicative (Fin 3 → ℚ) ⋊[permAct] Equiv.Perm (Fin 3) :=
    fun i => SemidirectProduct.inl.comp
      (AddMonoidHom.toMultiplicative (AddMonoidHom.single (fun _ => ℚ) i))
  refine ⟨_, inferInstance, (SemidirectProduct.inl : _ →* _ ⋊[permAct] Equiv.Perm (Fin 3)).range,
    κ, ?_, fun i c => ⟨_, rfl⟩, SemidirectProduct.inr (Equiv.swap 0 1), fun μ h => ?_⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · obtain ⟨_, ⟨v, rfl⟩, h1⟩ := h 0
    let a : Multiplicative (Fin 3 → ℚ) := .ofAdd (Pi.single 0 1)
    let b : Multiplicative (Fin 3 → ℚ) := .ofAdd (Pi.single 0 ((μ : ℚ) * 1))
    have h2 : (SemidirectProduct.inr (Equiv.swap 0 1) : _ ⋊[permAct] _) * SemidirectProduct.inl a *
        (SemidirectProduct.inr (Equiv.swap 0 1))⁻¹ =
        (SemidirectProduct.inl v)⁻¹ * SemidirectProduct.inl b * SemidirectProduct.inl v := h1 1
    rw [← map_inv, ← SemidirectProduct.inl_aut, ← map_inv, ← map_mul, ← map_mul] at h2
    have h3 := congrFun (congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective h2)) 1
    change (Pi.single (0 : Fin 3) (1 : ℚ) : Fin 3 → ℚ) ((Equiv.swap (0 : Fin 3) 1)⁻¹ 1) =
      -v.toAdd 1 + (Pi.single (0 : Fin 3) ((μ : ℚ) * 1) : Fin 3 → ℚ) 1 + v.toAdd 1 at h3
    rw [Equiv.swap_inv, Equiv.swap_apply_right, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide), add_zero, neg_add_cancel] at h3
    exact one_ne_zero h3

end Example

end Grothendieck.Folder140_4LieApproximation
