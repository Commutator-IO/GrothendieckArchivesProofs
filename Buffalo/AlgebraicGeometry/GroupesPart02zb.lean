/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart02za
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 2: monomorphic endomorphisms and monoids in groups

Entries `_lTf_L0yvrU-24998` and `_lTf_L0yvrU-25126` of `docs/buffalo-groupes/index.tex`
(session of 11 July 1973).

A monomorphism `f : X → X` of an affine scheme of finite presentation over a ring `R` is given by
finitely many polynomials. That `f` is defined and that it is a monomorphism are finitely many
polynomial identities, so `f` comes from a monomorphism over a finitely generated subring of `R`,
which is an isomorphism by `GroupesPart02za`.

## Main definitions

* `EndoDatum R σ ι`: an endomorphism of an algebra of finite presentation, with the identities
  which prove that it is an epimorphism.

## Main results

* `bijective_of_isRingEpi`: an epimorphism of an `R`-algebra of finite presentation into itself is
  an isomorphism.
* `isIso_of_mono_endo`: the statement for affine schemes.
* `exists_grpObj_of_mono`: an affine monoid scheme of finite presentation over a ring which embeds
  in a group is a group.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02

open MvPolynomial

universe u

/-- The relations in the variables `x, y` which express that `x` and `y` are two points of the
scheme of equations `f` with the same image by the endomorphism of components `g`. -/
noncomputable def pairRel {R : Type*} [CommRing R] {σ ι : Type*} (f : ι → MvPolynomial σ R)
    (g : σ → MvPolynomial σ R) : ι ⊕ ι ⊕ σ → MvPolynomial (σ ⊕ σ) R :=
  Sum.elim (fun j ↦ rename Sum.inl (f j)) (Sum.elim (fun j ↦ rename Sum.inr (f j))
    fun i ↦ rename Sum.inl (g i) - rename Sum.inr (g i))

theorem map_aeval_eq {R S σ τ : Type*} [CommRing R] [CommRing S] (j : R →+* S)
    (g : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    MvPolynomial.map j (aeval g p) =
      aeval (fun i ↦ MvPolynomial.map j (g i)) (MvPolynomial.map j p) := by
  have : (MvPolynomial.map j).comp (aeval g : MvPolynomial σ R →ₐ[R] _).toRingHom =
      (aeval fun i ↦ MvPolynomial.map j (g i) : MvPolynomial σ S →ₐ[S] _).toRingHom.comp
        (MvPolynomial.map j) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ by simp
  exact DFunLike.congr_fun this p

theorem map_pairRel {R S σ ι : Type*} [CommRing R] [CommRing S] (j : R →+* S)
    (f : ι → MvPolynomial σ R) (g : σ → MvPolynomial σ R) (l : ι ⊕ ι ⊕ σ) :
    MvPolynomial.map j (pairRel f g l) =
      pairRel (fun l ↦ MvPolynomial.map j (f l)) (fun i ↦ MvPolynomial.map j (g i)) l := by
  rcases l with l | l | l <;> simp [pairRel, map_rename]

/-- An endomorphism `x ↦ g(x)` of the scheme of equations `f`, with the polynomial identities which
prove that it is defined and that it is a monomorphism. -/
@[ext]
structure EndoDatum (R : Type*) [CommRing R] (σ ι : Type*) [Fintype σ] [Fintype ι] where
  /-- The equations. -/
  f : ι → MvPolynomial σ R
  /-- The components of the endomorphism. -/
  g : σ → MvPolynomial σ R
  /-- The coefficients of the first identity. -/
  a : ι → ι → MvPolynomial σ R
  /-- The coefficients of the second identity. -/
  b : σ → ι ⊕ ι ⊕ σ → MvPolynomial (σ ⊕ σ) R
  eq_f (j : ι) : aeval g (f j) = ∑ l, a j l * f l
  eq_X (i : σ) : X (Sum.inl i) - X (Sum.inr i) = ∑ l, b i l * pairRel f g l

namespace EndoDatum

variable {R S : Type u} [CommRing R] [CommRing S] {σ ι : Type} [Fintype σ] [Fintype ι]
  (D : EndoDatum R σ ι)

/-- The algebra of the scheme of equations `f`. -/
abbrev Quot := MvPolynomial σ R ⧸ Ideal.span (Set.range D.f)

theorem mk_f (j : ι) : Ideal.Quotient.mk (Ideal.span (Set.range D.f)) (D.f j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩)

/-- The endomorphism of the algebra. -/
noncomputable def endo : D.Quot →ₐ[R] D.Quot :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ R _).comp (aeval D.g)) fun p hp ↦ by
    have h1 : Ideal.span (Set.range D.f) ≤
        RingHom.ker
          ((Ideal.Quotient.mkₐ R (Ideal.span (Set.range D.f))).comp (aeval D.g)).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      change Ideal.Quotient.mk (Ideal.span (Set.range D.f)) (aeval D.g (D.f j)) = 0
      rw [D.eq_f, map_sum]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [map_mul, mk_f, mul_zero]
    exact h1 hp

theorem endo_mk (p : MvPolynomial σ R) : D.endo (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (aeval D.g p) := rfl

theorem endo_X (i : σ) : D.endo (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (D.g i) := by
  rw [endo_mk, aeval_X]

theorem isRingEpi_endo : IsRingEpi D.endo.toRingHom := by
  intro T _ u v huv
  have h1 : ∀ x, u (D.endo x) = v (D.endo x) := fun x ↦ DFunLike.congr_fun huv x
  let q := Ideal.Quotient.mk (Ideal.span (Set.range D.f))
  have hC : ∀ r, v (q (C r)) = u (q (C r)) := fun r ↦ by
    have h2 := h1 (q (C r))
    rw [show D.endo (q (C r)) = q (C r) from D.endo.commutes r] at h2
    exact h2.symm
  let e : MvPolynomial (σ ⊕ σ) R →+* T := eval₂Hom ((u.comp q).comp C)
    (Sum.elim (fun i ↦ u (q (X i))) fun i ↦ v (q (X i)))
  have hl : ∀ p, e (rename Sum.inl p) = u (q p) := fun p ↦ by
    have : e.comp (rename Sum.inl : MvPolynomial σ R →ₐ[R] _).toRingHom = u.comp q :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [e]) fun i ↦ by simp [e]
    exact DFunLike.congr_fun this p
  have hr : ∀ p, e (rename Sum.inr p) = v (q p) := fun p ↦ by
    have : e.comp (rename Sum.inr : MvPolynomial σ R →ₐ[R] _).toRingHom = v.comp q :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [e, hC]) fun i ↦ by simp [e]
    exact DFunLike.congr_fun this p
  have hrel : ∀ l, e (pairRel D.f D.g l) = 0 := by
    rintro (j | j | i)
    · exact (hl _).trans ((congrArg u (D.mk_f j)).trans (map_zero u))
    · exact (hr _).trans ((congrArg v (D.mk_f j)).trans (map_zero v))
    · change e (rename Sum.inl (D.g i) - rename Sum.inr (D.g i)) = 0
      rw [map_sub, hl, hr, sub_eq_zero]
      have h3 := h1 (q (X i))
      rwa [endo_X] at h3
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r ↦ (hC r).symm) fun i ↦ ?_)
  have h4 := congrArg e (D.eq_X i)
  rw [map_sub, map_sum, Finset.sum_eq_zero fun l _ ↦ by rw [map_mul, hrel, mul_zero]] at h4
  have h5 : e (X (Sum.inl i)) = u (q (X i)) := by rw [← hl, rename_X]
  have h6 : e (X (Sum.inr i)) = v (q (X i)) := by rw [← hr, rename_X]
  rw [h5, h6, sub_eq_zero] at h4
  exact h4

/-- The extension of scalars of an endomorphism. -/
noncomputable def map (j : R →+* S) : EndoDatum S σ ι where
  f l := MvPolynomial.map j (D.f l)
  g i := MvPolynomial.map j (D.g i)
  a l l' := MvPolynomial.map j (D.a l l')
  b i l := MvPolynomial.map j (D.b i l)
  eq_f l := by
    have h1 := congrArg (MvPolynomial.map j) (D.eq_f l)
    rw [map_sum] at h1
    simp only [map_mul] at h1
    rw [← h1, map_aeval_eq]
  eq_X i := by
    have h1 := congrArg (MvPolynomial.map j) (D.eq_X i)
    rw [map_sum, map_sub, map_X, map_X] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, map_pairRel]

/-- If an endomorphism is an isomorphism, it is so after an extension of scalars. -/
theorem bijective_map (j : R →+* S) (h : Function.Bijective D.endo) :
    Function.Bijective (D.map j).endo := by
  let q := Ideal.Quotient.mk (Ideal.span (Set.range D.f))
  let q' := Ideal.Quotient.mk (Ideal.span (Set.range (D.map j).f))
  -- the homomorphism between the two algebras
  let θ : D.Quot →+* (D.map j).Quot := Ideal.Quotient.lift _ (q'.comp (MvPolynomial.map j))
    fun p hp ↦ by
      have h1 : Ideal.span (Set.range D.f) ≤ RingHom.ker (q'.comp (MvPolynomial.map j)) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact (D.map j).mk_f l
      exact h1 hp
  have hθ : ∀ p, θ (q p) = q' (MvPolynomial.map j p) := fun p ↦ rfl
  have hθe : ∀ x, (D.map j).endo (θ x) = θ (D.endo x) := fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [endo_mk]
    refine ((D.map j).endo_mk _).trans ?_
    exact congrArg q' (map_aeval_eq j D.g p).symm
  -- the components of the inverse
  have hex : ∀ i, ∃ p, D.endo (q p) = q (X i) := fun i ↦ by
    obtain ⟨x, hx⟩ := h.2 (q (X i))
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨p, hx⟩
  choose t ht using hex
  have hq : ∀ p : MvPolynomial σ R, D.endo (q (aeval t p)) = q p := fun p ↦ by
    have : D.endo.toRingHom.comp (q.comp (aeval t : MvPolynomial σ R →ₐ[R] _).toRingHom) = q :=
      MvPolynomial.ringHom_ext (fun r ↦ by
        change D.endo (q (aeval t (C r))) = _
        rw [aeval_C]
        exact D.endo.commutes r) fun i ↦ by
        change D.endo (q (aeval t (X i))) = _
        rw [aeval_X, ht]
    exact DFunLike.congr_fun this p
  have hinv : ∀ i, q (aeval t (D.g i)) = q (X i) := fun i ↦
    h.1 ((hq _).trans (D.endo_X i).symm)
  have hrel : ∀ l, q (aeval t (D.f l)) = 0 := fun l ↦
    h.1 ((hq _).trans ((D.mk_f l).trans (map_zero D.endo).symm))
  let t' : σ → MvPolynomial σ S := fun i ↦ MvPolynomial.map j (t i)
  constructor
  · let ψ : (D.map j).Quot →ₐ[S] (D.map j).Quot :=
      Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ S _).comp (aeval t')) fun p hp ↦ by
        have h1 : Ideal.span (Set.range (D.map j).f) ≤ RingHom.ker
            ((Ideal.Quotient.mkₐ S (Ideal.span (Set.range (D.map j).f))).comp
              (aeval t')).toRingHom := by
          refine Ideal.span_le.2 ?_
          rintro _ ⟨l, rfl⟩
          change q' (aeval t' (MvPolynomial.map j (D.f l))) = 0
          rw [← map_aeval_eq, ← hθ, hrel, map_zero]
        exact h1 hp
    have hψ : ψ.comp (D.map j).endo = AlgHom.id S _ := by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
      change ψ ((D.map j).endo (q' (X i))) = q' (X i)
      rw [show (D.map j).endo (q' (X i)) = q' (MvPolynomial.map j (D.g i)) from endo_X _ i]
      change q' (aeval t' (MvPolynomial.map j (D.g i))) = _
      rw [← map_aeval_eq, ← hθ, hinv, hθ, map_X]
    exact Function.LeftInverse.injective (g := ψ) fun x ↦ DFunLike.congr_fun hψ x
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨q' (aeval t' p), ?_⟩
    have h2 : (D.map j).endo.comp ((Ideal.Quotient.mkₐ S _).comp (aeval t')) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (D.map j).f)) :=
      MvPolynomial.algHom_ext fun i ↦ by
        change (D.map j).endo (q' (aeval t' (X i))) = q' (X i)
        rw [aeval_X, ← hθ, hθe, ht, hθ, map_X]
    exact DFunLike.congr_fun h2 p

/-- Every endomorphism comes from a finitely generated subring. -/
theorem exists_map_eq : ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : Algebra.FiniteType ℤ R₀)
    (j : R₀ →+* R) (D₀ : EndoDatum R₀ σ ι), D₀.map j = D := by
  let s : Set R := (⋃ l, ((D.f l).coeffs : Set R)) ∪ (⋃ i, ((D.g i).coeffs : Set R)) ∪
    (⋃ l, ⋃ l', ((D.a l l').coeffs : Set R)) ∪ ⋃ i, ⋃ l, ((D.b i l).coeffs : Set R)
  have hs : s.Finite := (((Set.finite_iUnion fun _ ↦ Finset.finite_toSet _).union
    (Set.finite_iUnion fun _ ↦ Finset.finite_toSet _)).union (Set.finite_iUnion fun _ ↦
      Set.finite_iUnion fun _ ↦ Finset.finite_toSet _)).union (Set.finite_iUnion fun _ ↦
      Set.finite_iUnion fun _ ↦ Finset.finite_toSet _)
  let R₀ := Algebra.adjoin ℤ s
  let j : R₀ →+* R := R₀.val.toRingHom
  have hj : Function.Injective j := Subtype.val_injective
  have hlift : ∀ {τ : Type} (p : MvPolynomial τ R), (p.coeffs : Set R) ⊆ s →
      ∃ p₀, MvPolynomial.map j p₀ = p := fun p hp ↦
    mem_range_map_iff_coeffs_subset.2 fun x hx ↦ ⟨⟨x, Algebra.subset_adjoin (hp hx)⟩, rfl⟩
  have hf := fun l ↦ hlift (D.f l) fun x hx ↦ .inl (.inl (.inl (Set.mem_iUnion.2 ⟨l, hx⟩)))
  have hg := fun i ↦ hlift (D.g i) fun x hx ↦ .inl (.inl (.inr (Set.mem_iUnion.2 ⟨i, hx⟩)))
  have ha := fun l l' ↦ hlift (D.a l l') fun x hx ↦
    .inl (.inr (Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨l', hx⟩⟩))
  have hb := fun i l ↦ hlift (D.b i l) fun x hx ↦
    .inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨l, hx⟩⟩)
  choose f hf using hf
  choose g hg using hg
  choose a ha using ha
  choose b hb using hb
  have hf' : (fun l ↦ MvPolynomial.map j (f l)) = D.f := funext hf
  have hg' : (fun i ↦ MvPolynomial.map j (g i)) = D.g := funext hg
  refine ⟨R₀, inferInstance, ?_, j, ⟨f, g, a, b, fun l ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · exact (Subalgebra.fg_iff_finiteType _).1 ⟨hs.toFinset, by rw [hs.coe_toFinset]⟩
  · apply MvPolynomial.map_injective j hj
    rw [map_aeval_eq, map_sum, hf, hg', D.eq_f]
    exact Finset.sum_congr rfl fun l' _ ↦ by rw [map_mul, ha, hf]
  · apply MvPolynomial.map_injective j hj
    rw [map_sub, map_X, map_X, D.eq_X, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, hb, map_pairRel, hf', hg']
  · exact EndoDatum.ext hf' hg' (funext fun l ↦ funext (ha l)) (funext fun i ↦ funext (hb i))

theorem bijective_endo : Function.Bijective D.endo := by
  obtain ⟨R₀, _, _, j, D₀, rfl⟩ := D.exists_map_eq
  have h1 : Algebra.FiniteType R₀ D₀.Quot :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R₀ _) Ideal.Quotient.mk_surjective
  have h2 : @Algebra.FiniteType ℤ D₀.Quot _ _ (Ring.toIntAlgebra _) :=
    @Algebra.FiniteType.trans ℤ R₀ D₀.Quot _ _ _ _ (Ring.toIntAlgebra _) _
      (IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)) ‹_› h1
  exact D₀.bijective_map j (bijective_of_isRingEpi_int D₀.isRingEpi_endo)

end EndoDatum

/-- **An epimorphism of an algebra of finite presentation over a ring into itself is an
isomorphism.** -/
theorem bijective_of_isRingEpi {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] (φ : A →ₐ[R] A) (hφ : IsRingEpi φ.toRingHom) :
    Function.Bijective φ := by
  obtain ⟨n, π, hπ, m, hm⟩ := (inferInstance : Algebra.FinitePresentation R A).out
  let ι := Fin m.card
  let f : ι → MvPolynomial (Fin n) R := fun l ↦ (m.equivFin.symm l : MvPolynomial (Fin n) R)
  have hf : Ideal.span (Set.range f) = RingHom.ker π.toRingHom := by
    rw [← hm]
    congr 1
    ext x
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (m.equivFin.symm l).property,
      fun hx ↦ ⟨m.equivFin ⟨x, hx⟩, by simp [f]⟩⟩
  have hf0 : ∀ l, π (f l) = 0 := fun l ↦ by
    have h1 : f l ∈ RingHom.ker π.toRingHom := hf ▸ Ideal.subset_span ⟨l, rfl⟩
    exact h1
  have hg : ∀ i, ∃ p, π p = φ (π (X i)) := fun i ↦ hπ _
  choose g hg using hg
  have hgφ : ∀ p, π (aeval g p) = φ (π p) := fun p ↦ by
    have : π.comp (aeval g) = φ.comp π := MvPolynomial.algHom_ext fun i ↦ by
      change π (aeval g (X i)) = _
      rw [aeval_X, hg]
      rfl
    exact DFunLike.congr_fun this p
  have ha : ∀ l, ∃ c : ι → MvPolynomial (Fin n) R, ∑ l', c l' • f l' = aeval g (f l) := fun l ↦
    (Submodule.mem_span_range_iff_exists_fun _).1 <| by
      change _ ∈ Ideal.span (Set.range f)
      rw [hf]
      exact (hgφ _).trans (by rw [hf0, map_zero])
  choose a ha using ha
  have hb : ∀ i, ∃ c : ι ⊕ ι ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) R,
      ∑ l, c l • pairRel f g l = X (Sum.inl i) - X (Sum.inr i) := fun i ↦
    (Submodule.mem_span_range_iff_exists_fun _).1 <| by
      let J := Ideal.span (Set.range (pairRel f g))
      let q := Ideal.Quotient.mk J
      have hq : ∀ l, q (pairRel f g l) = 0 := fun l ↦
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨l, rfl⟩)
      have hker : ∀ r : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n ⊕ Fin n) R,
          (∀ l, q (r (f l)) = 0) → RingHom.ker π.toRingHom ≤ RingHom.ker (q.comp r.toRingHom) := by
        intro r hr
        rw [← hf]
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact hr l
      let u : A →+* _ := π.toRingHom.liftOfSurjective hπ
        ⟨q.comp (rename Sum.inl : MvPolynomial (Fin n) R →ₐ[R] _).toRingHom,
          hker _ fun l ↦ hq (.inl l)⟩
      let v : A →+* _ := π.toRingHom.liftOfSurjective hπ
        ⟨q.comp (rename Sum.inr : MvPolynomial (Fin n) R →ₐ[R] _).toRingHom,
          hker _ fun l ↦ hq (.inr (.inl l))⟩
      have hu : ∀ p, u (π p) = q (rename Sum.inl p) :=
        RingHom.liftOfRightInverse_comp_apply _ _ _ _
      have hv : ∀ p, v (π p) = q (rename Sum.inr p) :=
        RingHom.liftOfRightInverse_comp_apply _ _ _ _
      have huv : u = v := by
        refine hφ _ u v (RingHom.ext fun x ↦ ?_)
        obtain ⟨p, rfl⟩ := hπ x
        change u (φ (π p)) = v (φ (π p))
        rw [← hgφ, hu, hv]
        have h1 : (q.comp (rename Sum.inl : MvPolynomial (Fin n) R →ₐ[R] _).toRingHom).comp
            (aeval g : _ →ₐ[R] _).toRingHom =
            (q.comp (rename Sum.inr : MvPolynomial (Fin n) R →ₐ[R] _).toRingHom).comp
              (aeval g : _ →ₐ[R] _).toRingHom :=
          MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ by
            change q (rename Sum.inl (aeval g (X i))) = q (rename Sum.inr (aeval g (X i)))
            rw [aeval_X, ← sub_eq_zero, ← map_sub]
            exact hq (.inr (.inr i))
        exact DFunLike.congr_fun h1 p
      change _ ∈ J
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have h2 := DFunLike.congr_fun huv (π (X i))
      rwa [hu, hv, rename_X, rename_X] at h2
  choose b hb using hb
  let D : EndoDatum R (Fin n) ι := ⟨f, g, a, b, fun l ↦ (ha l).symm, fun i ↦ (hb i).symm⟩
  -- `A` is the algebra of `D`
  let κ : D.Quot →+* A := Ideal.Quotient.lift _ π.toRingHom fun p hp ↦ by
    have h1 : p ∈ RingHom.ker π.toRingHom := hf ▸ hp
    exact h1
  have hκ : Function.Bijective κ := by
    constructor
    · refine (injective_iff_map_eq_zero κ).2 fun x hx ↦ ?_
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      change p ∈ Ideal.span (Set.range f)
      rw [hf]
      exact hx
    · intro x
      obtain ⟨p, rfl⟩ := hπ x
      exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have h3 : φ ∘ κ = κ ∘ D.endo := funext fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hgφ p).symm
  have h4 : Function.Bijective (φ ∘ κ) := h3 ▸ hκ.comp D.bijective_endo
  exact (Function.Bijective.of_comp_iff _ hκ).1 h4

section Schemes

open CategoryTheory AlgebraicGeometry Limits

/-- _lTf_L0yvrU-24998 (6:56:38) [prop] **A monomorphism of an affine scheme of finite presentation
over a ring into itself is an isomorphism.** -/
@[buffalo "_lTf_L0yvrU-24998"]
theorem isIso_of_mono_endo {R : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec R) [IsAffine X]
    [LocallyOfFinitePresentation p] (f : X ⟶ X) (hf : f ≫ p = p) [Mono f] : IsIso f := by
  let _ : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ p.appTop).hom.toAlgebra
  have h1 : Algebra.FinitePresentation R Γ(X, ⊤) :=
    (HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) p inferInstance).comp
      (RingHom.FinitePresentation.of_bijective (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso R).inv))
  let φ : Γ(X, ⊤) →ₐ[R] Γ(X, ⊤) :=
    { f.appTop.hom with
      commutes' := fun r ↦ by
        have h2 : p.appTop ≫ f.appTop = p.appTop := by rw [← Scheme.Hom.comp_appTop, hf]
        exact congr($h2 ((Scheme.ΓSpecIso R).inv r)) }
  have h3 : Function.Bijective φ := bijective_of_isRingEpi φ fun T _ u v huv ↦ by
    let a : Spec (.of T) ⟶ X := Spec.map (CommRingCat.ofHom u) ≫ X.isoSpec.inv
    let b : Spec (.of T) ⟶ X := Spec.map (CommRingCat.ofHom v) ≫ X.isoSpec.inv
    have h4 : a ≫ f = b ≫ f := by
      rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Spec.map_comp_assoc,
        ← Spec.map_comp_assoc]
      congr 2
      exact congrArg CommRingCat.ofHom huv
    have h5 := (cancel_mono f).1 h4
    exact congrArg CommRingCat.Hom.hom
      (Spec.map_injective ((cancel_mono X.isoSpec.inv).1 h5))
  have h6 : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective _).2 h3
  have h7 : f = X.isoSpec.hom ≫ Spec.map f.appTop ≫ X.isoSpec.inv := by
    rw [Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]
  rw [h7]
  infer_instance

open MonoidalCategory CartesianMonoidalCategory MonObj

variable {R : CommRingCat.{u}} (M : Over (Spec R)) [MonObj M] [IsAffine M.left]
  [LocallyOfFinitePresentation M.hom]

/-- _lTf_L0yvrU-25126 (6:58:46) [prop] **An affine monoid scheme of finite presentation over a ring
which embeds in a group is a group.** The map `(x, y) ↦ (x, xy)` is a monomorphism of `M × M` into
itself, so it is an isomorphism. -/
@[buffalo "_lTf_L0yvrU-25126"]
theorem exists_grpObj_of_mono {G : Over (Spec R)} [GrpObj G] (i : M ⟶ G) [IsMonHom i] [Mono i] :
    ∃ g : GrpObj M, g.toMonObj = ‹MonObj M› := by
  let s : M ⊗ M ⟶ M ⊗ M := lift (fst M M) μ[M]
  have hs : ∀ {T : Over (Spec R)} (z : T ⟶ M ⊗ M),
      z ≫ s = lift (z ≫ fst M M) ((z ≫ fst M M) * (z ≫ snd M M)) := fun z ↦ by
    rw [comp_lift, Hom.mul_def]
    congr 1
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have h1 : Mono s := ⟨fun {T} z w h ↦ by
    rw [hs, hs] at h
    have h2 : z ≫ fst M M = w ≫ fst M M := by simpa using congr($h ≫ fst M M)
    have h3 : (z ≫ fst M M) * (z ≫ snd M M) = (w ≫ fst M M) * (w ≫ snd M M) := by
      simpa using congr($h ≫ snd M M)
    have h4 := congr($h3 ≫ i)
    rw [mul_comp, mul_comp, h2] at h4
    exact CartesianMonoidalCategory.hom_ext _ _ h2 ((cancel_mono i).1 (mul_left_cancel h4))⟩
  have h5 : IsIso s := by
    have : IsAffine (M ⊗ M).left := inferInstanceAs (IsAffine (pullback M.hom M.hom))
    have : LocallyOfFinitePresentation (M ⊗ M).hom :=
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst M.hom M.hom ≫ M.hom))
    have : Mono s.left := inferInstance
    have : IsIso ((Over.forget _).map s) := isIso_of_mono_endo (M ⊗ M).hom s.left (Over.w s)
    exact isIso_of_reflects_iso s (Over.forget _)
  let ν : M ⟶ M := lift (𝟙 M) 1 ≫ inv s ≫ snd M M
  have h6 : ∀ {T : Over (Spec R)} (x : T ⟶ M), x * (x ≫ ν) = 1 := fun {T} x ↦ by
    let z : T ⟶ M ⊗ M := lift x 1 ≫ inv s
    have h7 : z ≫ s = lift x 1 := by simp [z]
    rw [hs] at h7
    have h8 : z ≫ fst M M = x := by simpa using congr($h7 ≫ fst M M)
    have h9 : (z ≫ fst M M) * (z ≫ snd M M) = 1 := by simpa using congr($h7 ≫ snd M M)
    have h10 : x ≫ ν = z ≫ snd M M := by
      simp only [ν, z, ← Category.assoc, comp_lift, Category.comp_id, MonObj.comp_one]
    rw [h10]
    rwa [h8] at h9
  have h11 : ν * 𝟙 M = 1 := by
    have h12 : 𝟙 M * ν = 1 := by simpa using h6 (𝟙 M)
    have h13 := h6 ν
    calc ν * 𝟙 M = ν * (𝟙 M * (ν * (ν ≫ ν))) := by rw [h13, _root_.mul_one]
      _ = 1 := by rw [← _root_.mul_assoc (𝟙 M), h12, _root_.one_mul, h13]
  refine ⟨{ inv := ν, left_inv := ?_, right_inv := ?_ }, rfl⟩
  · exact h11
  · exact (h6 (𝟙 M) :)

end Schemes

end Buffalo.Groupes.Part02
