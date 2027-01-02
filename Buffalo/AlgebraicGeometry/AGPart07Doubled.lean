/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: a limit of connected schemes which is not connected

Entry `Oqhr-Gt66es-21188` of `docs/buffalo-ag/index.tex`. A filtered projective limit of connected
schemes affine over a quasi-compact and quasi-separated scheme `X` is connected
(`Buffalo.AG.Part07.prop_21188_scheme`). If `X` is only quasi-compact, this is false.

For an open subset `U` of a scheme `S`, let `doubled U` be the scheme obtained by gluing two copies
of `S` along `U`. Let `S` be the affine space with coordinates `x_0, x_1, …` over a field, `o` the
origin, `U` the complement of `o`, and `q_n` the point of `U` which is generic in the closed subset
`x_0 = ⋯ = x_{n-1} = 0`. The closures `Z_n` of the points `q_n` in `X = doubled U` are irreducible
closed subsets, and their intersection is the set of the two origins, which is discrete. This
intersection is the limit of the reduced subschemes `Z_n`.

## Main definitions

* `Buffalo.AG.Part07.doubled`: two copies of a scheme, glued along an open subset.

## Main results

* `Buffalo.AG.Part07.cex_21188`: the counterexample.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (5:53:08)
* Stacks Project, tags 01KL and 0CUF
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace Buffalo.AG.Part07

section Doubled

variable {S : Scheme.{u}} (U : S.Opens)

instance {i j : WalkingSpan} (f : i ⟶ j) : IsOpenImmersion ((span U.ι U.ι).map f) := by
  rcases f with _ | (_ | _)
  · rw [show WidePushoutShape.Hom.id i = 𝟙 i from rfl, CategoryTheory.Functor.map_id]
    infer_instance
  · exact inferInstanceAs (IsOpenImmersion U.ι)
  · exact inferInstanceAs (IsOpenImmersion U.ι)

/-- Two copies of the scheme `S`, glued along the open subset `U`. -/
noncomputable def doubled : Scheme.{u} := pushout U.ι U.ι

/-- The first copy. -/
noncomputable def inl : S ⟶ doubled U := pushout.inl U.ι U.ι

/-- The second copy. -/
noncomputable def inr : S ⟶ doubled U := pushout.inr U.ι U.ι

/-- The projection to `S`. -/
noncomputable def fold : doubled U ⟶ S := pushout.desc (𝟙 S) (𝟙 S) rfl

@[reassoc (attr := simp)]
theorem inl_fold : inl U ≫ fold U = 𝟙 S := pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem inr_fold : inr U ≫ fold U = 𝟙 S := pushout.inr_desc _ _ _

@[simp]
theorem fold_inl (x : S) : fold U (inl U x) = x := by
  rw [← Scheme.Hom.comp_apply, inl_fold]; rfl

@[simp]
theorem fold_inr (x : S) : fold U (inr U x) = x := by
  rw [← Scheme.Hom.comp_apply, inr_fold]; rfl

instance : IsOpenImmersion (inl U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span U.ι U.ι) WalkingSpan.left))

instance : IsOpenImmersion (inr U) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span U.ι U.ι) WalkingSpan.right))

theorem inl_eq_inr {x : S} (hx : x ∈ U) : inl U x = inr U x := by
  have h := congrArg (fun f : U.toScheme ⟶ doubled U ↦ f ⟨x, hx⟩) (pushout.condition (f := U.ι)
    (g := U.ι))
  exact h

theorem doubled_cases (z : doubled U) : (∃ x, inl U x = z) ∨ ∃ x, inr U x = z := by
  obtain ⟨i, x, h⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span U.ι U.ι) z
  match i, x, h with
  | none, x, h =>
    refine Or.inl ⟨U.ι x, ?_⟩
    rw [← h, ← Scheme.Hom.comp_apply]
    exact congrArg (fun f : U.toScheme ⟶ doubled U ↦ f x)
      (colimit.w (span U.ι U.ι) WalkingSpan.Hom.fst)
  | some .left, x, h => exact Or.inl ⟨x, h⟩
  | some .right, x, h => exact Or.inr ⟨x, h⟩

theorem mem_of_inl_eq_inr {x y : S} (h : inl U x = inr U y) : x ∈ U := by
  obtain ⟨k, fi, fj, z, hz, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span U.ι U.ι)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).1 h
  match k, fi, fj, z, hz with
  | none, .init _, .init _, z, hz => exact hz ▸ z.property

instance [CompactSpace S] : CompactSpace (doubled U) := by
  refine ⟨?_⟩
  have h : (Set.univ : Set (doubled U)) = Set.range (inl U) ∪ Set.range (inr U) :=
    (Set.eq_univ_of_forall fun z ↦ doubled_cases U z).symm
  rw [h]
  exact (isCompact_range (inl U).continuous).union (isCompact_range (inr U).continuous)

/-- The two copies of a point outside `U` are not in a connected subset of the fibre. -/
theorem not_isPreconnected {x : S} (hx : x ∉ U) {T : Set (doubled U)}
    (hT : ∀ z ∈ T, fold U z = x) (h1 : inl U x ∈ T) (h2 : inr U x ∈ T) :
    ¬ _root_.IsPreconnected T := by
  intro h
  obtain ⟨z, hz, ⟨y, hy⟩, ⟨y', hy'⟩⟩ := h _ _ (inl U).isOpenEmbedding.isOpen_range
    (inr U).isOpenEmbedding.isOpen_range (fun z _ ↦ doubled_cases U z)
    ⟨_, h1, x, rfl⟩ ⟨_, h2, x, rfl⟩
  have h3 := hT z hz
  rw [← hy, fold_inl] at h3
  exact hx (h3 ▸ mem_of_inl_eq_inr U (hy.trans hy'.symm))

end Doubled

namespace LimitCex

variable (k : Type u) [Field k]

/-- The polynomial ring in the variables `x_0, x_1, …`. -/
abbrev R : Type u := MvPolynomial ℕ k

/-- The substitution `x_i = 0` for `i < n`. -/
noncomputable def φ (n : ℕ) : R k →ₐ[k] R k :=
  MvPolynomial.aeval fun i ↦ if i < n then 0 else MvPolynomial.X i

theorem φ_comp {m n : ℕ} (h : m ≤ n) : (φ k n).comp (φ k m) = φ k n := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [φ, AlgHom.comp_apply, MvPolynomial.aeval_X]
  split_ifs with h1 h2 h2
  · simp
  · omega
  · simp [h2]
  · simp [h2]

theorem exists_φ_eq (a : R k) : ∃ N, ∀ n, N ≤ n →
    φ k n a = MvPolynomial.C (MvPolynomial.constantCoeff a) := by
  induction a using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun n _ ↦ by simp [φ]⟩
  | add a b ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨N', hN'⟩ := hb
    refine ⟨max N N', fun n hn ↦ ?_⟩
    rw [map_add, hN n (by omega), hN' n (by omega), map_add, map_add]
  | mul_X a i _ =>
    refine ⟨i + 1, fun n hn ↦ ?_⟩
    rw [map_mul, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, φ,
      MvPolynomial.aeval_X, ite_eq_left (by omega), mul_zero]

/-- The affine space. -/
noncomputable abbrev S : Scheme.{u} := Spec (.of (R k))

/-- The generic point of `x_0 = ⋯ = x_{n-1} = 0`. -/
noncomputable def q (n : ℕ) : PrimeSpectrum (R k) := PrimeSpectrum.comap (φ k n).toRingHom ⊥

/-- The origin. -/
noncomputable def o : PrimeSpectrum (R k) :=
  PrimeSpectrum.comap (MvPolynomial.constantCoeff (R := k) (σ := ℕ)) ⊥

theorem mem_q {n : ℕ} {a : R k} : a ∈ (q k n).asIdeal ↔ φ k n a = 0 := Iff.rfl

theorem mem_o {a : R k} : a ∈ (o k).asIdeal ↔ MvPolynomial.constantCoeff a = 0 := Iff.rfl

theorem q_le {m n : ℕ} (h : m ≤ n) : q k m ≤ q k n := fun a ha ↦ by
  rw [mem_q] at ha ⊢
  rw [← φ_comp k h, AlgHom.comp_apply, ha, map_zero]

theorem q_le_o (n : ℕ) : q k n ≤ o k := fun a ha ↦ by
  rw [mem_q] at ha
  rw [mem_o]
  obtain ⟨N, hN⟩ := exists_φ_eq k a
  have h1 := hN (max N n) (by omega)
  rw [← φ_comp k (le_max_right N n), AlgHom.comp_apply, ha, map_zero] at h1
  exact MvPolynomial.C_injective _ _ (h1.symm.trans (map_zero _).symm)

theorem eq_o {p : PrimeSpectrum (R k)} (h : ∀ n, q k n ≤ p) : p = o k := by
  have h1 : (o k).asIdeal ≤ p.asIdeal := fun a ha ↦ by
    obtain ⟨N, hN⟩ := exists_φ_eq k a
    refine h N ?_
    rw [mem_q, hN N le_rfl, (mem_o k).1 ha, map_zero]
  have h2 : (o k).asIdeal.IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective (MvPolynomial.constantCoeff (R := k) (σ := ℕ)) ?_
    exact fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ _⟩
  exact PrimeSpectrum.ext (h2.eq_of_le p.isPrime.ne_top h1).symm

theorem q_ne_o (n : ℕ) : q k n ≠ o k := fun h ↦ by
  have h1 : MvPolynomial.X n ∈ (q k n).asIdeal := by
    rw [h, mem_o, MvPolynomial.constantCoeff_X]
  rw [mem_q, φ, MvPolynomial.aeval_X, ite_eq_right (lt_irrefl n)] at h1
  exact MvPolynomial.X_ne_zero n h1

/-- The point of the affine space defined by a point of the spectrum. -/
noncomputable def pt (p : PrimeSpectrum (R k)) : S k := p

theorem specializes_iff {x y : PrimeSpectrum (R k)} : pt k x ⤳ pt k y ↔ x ≤ y :=
  (PrimeSpectrum.le_iff_specializes _ _).symm

theorem isClosed_o : IsClosed ({pt k (o k)} : Set (S k)) := by
  refine closure_subset_iff_isClosed.1 fun p hp ↦ ?_
  exact eq_o k fun n ↦ (q_le_o k n).trans
    ((specializes_iff k).1 (specializes_iff_mem_closure.2 hp))

/-- The complement of the origin. -/
noncomputable def U : (S k).Opens := ⟨{pt k (o k)}ᶜ, (isClosed_o k).isOpen_compl⟩

/-- The affine space with two origins. -/
noncomputable abbrev X : Scheme.{u} := doubled (U k)

/-- The closure of the point `q_n` of the affine space with two origins. -/
noncomputable def Z (n : ℕ) : Closeds (X k) :=
  ⟨closure {inl (U k) (pt k (q k n))}, isClosed_closure⟩

theorem Z_anti {m n : ℕ} (h : m ≤ n) : Z k n ≤ Z k m := by
  refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure
  exact specializes_iff_mem_closure.1 (((specializes_iff k).2 (q_le k h)).map
    (inl (U k)).continuous)

theorem mem_Z_iff (z : X k) : (∀ n, z ∈ Z k n) ↔
    fold (U k) z = pt k (o k) := by
  have hq (n : ℕ) : pt k (q k n) ⤳ pt k (o k) :=
    (specializes_iff k).2 (q_le_o k n)
  refine ⟨fun h ↦ eq_o k fun n ↦ ?_, fun h n ↦ specializes_iff_mem_closure.1 ?_⟩
  · have h1 := (specializes_iff_mem_closure.2 (h n)).map (fold (U k)).continuous
    rw [fold_inl] at h1
    exact (specializes_iff k).1 h1
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := doubled_cases (U k) z
    · rw [fold_inl] at h
      exact h ▸ (hq n).map (inl (U k)).continuous
    · rw [fold_inr] at h
      rw [inl_eq_inr (U k) (x := pt k (q k n)) (q_ne_o k n)]
      exact h ▸ (hq n).map (inr (U k)).continuous

/-- The ideal of the reduced subscheme `Z_n`. -/
noncomputable def J (n : ℕ) : (X k).IdealSheafData := .vanishingIdeal (Z k n)

theorem J_mono : Monotone (J k) := fun _ _ h ↦
  Scheme.IdealSheafData.vanishingIdeal_antimono (Z_anti k h)

theorem range_ι (n : ℕ) : Set.range (J k n).subschemeι = Z k n := by
  rw [Scheme.IdealSheafData.range_subschemeι, J, Scheme.IdealSheafData.coe_support_vanishingIdeal]

section Limit

variable {X : Scheme.{u}} {J : ℕ → X.IdealSheafData} (hJ : Monotone J)

open Scheme (IdealSheafData)

/-- The projective system of the closed subschemes defined by an increasing sequence of ideals. -/
noncomputable def D : ℕᵒᵖ ⥤ Scheme.{u} :=
  hJ.functor.op ⋙ IdealSheafData.subschemeFunctor X ⋙ Over.forget _

/-- The projection of the system to `X`. -/
noncomputable def p : D hJ ⟶ (Functor.const _).obj X where
  app n := (J n.unop).subschemeι
  naturality _ _ _ := (IdealSheafData.inclusion_subschemeι _).trans (Category.comp_id _).symm

/-- The intersection of the subschemes of the system. -/
noncomputable def cone : Cone (D hJ) where
  pt := (⨆ n, J n).subscheme
  π := {
    app n := IdealSheafData.inclusion (le_iSup J n.unop)
    naturality m _ f := (Category.id_comp _).trans
      (IdealSheafData.inclusion_comp (hJ (leOfHom f.unop)) (le_iSup J m.unop)).symm }

/-- The morphism to `X` defined by a cone. -/
noncomputable def toX (s : Cone (D hJ)) (n : ℕ) : s.pt ⟶ X :=
  s.π.app (op n) ≫ (p hJ).app (op n)

theorem toX_eq (s : Cone (D hJ)) (n : ℕ) : toX hJ s n = toX hJ s 0 := by
  have h := s.w (homOfLE (Nat.zero_le n)).op
  have h1 := (p hJ).naturality (homOfLE (Nat.zero_le n)).op
  rw [toX, toX, ← h, Category.assoc, h1]
  exact congrArg _ (Category.comp_id _).symm

theorem le_ker (s : Cone (D hJ)) : (⨆ n, J n) ≤ (toX hJ s 0).ker := by
  refine iSup_le fun n ↦ ?_
  rw [← toX_eq hJ s n]
  exact (IdealSheafData.ker_subschemeι _).ge.trans (Scheme.Hom.le_ker_comp _ _)

theorem ker_le (s : Cone (D hJ)) : (⨆ n, J n).subschemeι.ker ≤ (toX hJ s 0).ker :=
  (IdealSheafData.ker_subschemeι _).le.trans (le_ker hJ s)

/-- The morphism to the intersection defined by a cone. -/
noncomputable def toInf (s : Cone (D hJ)) : s.pt ⟶ (⨆ n, J n).subscheme :=
  IsClosedImmersion.lift (⨆ n, J n).subschemeι (toX hJ s 0) (ker_le hJ s)

theorem toInf_ι (s : Cone (D hJ)) : toInf hJ s ≫ (⨆ n, J n).subschemeι = toX hJ s 0 :=
  IsClosedImmersion.lift_fac _ _ _

/-- The intersection is the limit of the system. -/
noncomputable def isLimitCone : IsLimit (cone hJ) where
  lift s := toInf hJ s
  fac s n := by
    refine (cancel_mono (J n.unop).subschemeι).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg _ (IdealSheafData.inclusion_subschemeι _)).trans ?_
    exact (toInf_ι hJ s).trans (toX_eq hJ s n.unop).symm
  uniq s m hm := by
    refine (cancel_mono (⨆ n, J n).subschemeι).1 ?_
    refine Eq.trans ?_ (toInf_ι hJ s).symm
    rw [toX, ← hm]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg _ (IdealSheafData.inclusion_subschemeι (le_iSup J 0)).symm

end Limit

theorem connectedSpace (n : ℕ) : ConnectedSpace (J k n).subscheme := by
  have h1 : _root_.IsConnected (Set.range (J k n).subschemeι) := by
    rw [range_ι]
    exact isConnected_singleton.closure
  rw [← Set.image_univ] at h1
  exact connectedSpace_iff_univ.2 ⟨h1.nonempty.of_image,
    (J k n).subschemeι.isEmbedding.isInducing.isPreconnected_image.1 h1.isPreconnected⟩

theorem not_connectedSpace : ¬ ConnectedSpace (⨆ n, J k n).subscheme := fun h ↦ by
  have h1 : Set.range (⨆ n, J k n).subschemeι = {z | fold (U k) z = pt k (o k)} := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    ext z
    refine Iff.trans ?_ (mem_Z_iff k z)
    simp [J]
  refine not_isPreconnected (U k) (x := pt k (o k)) (fun h ↦ h rfl)
    (T := {z | fold (U k) z = pt k (o k)})
    (fun _ h ↦ h) (fold_inl _ _) (fold_inr _ _) ?_
  rw [← h1]
  exact isPreconnected_range (⨆ n, J k n).subschemeι.continuous

end LimitCex

open LimitCex in
/-- Oqhr-Gt66es-21188 (5:53:08) [cex] **A filtered projective limit of connected schemes affine over
a quasi-compact scheme `X` need not be connected**. Here `X` is an affine space of infinite
dimension with two origins, and the schemes are closed subschemes of `X`. -/
@[buffalo "Oqhr-Gt66es-21188"]
theorem cex_21188 : ∃ (X : Scheme.{u}) (D : ℕᵒᵖ ⥤ Scheme.{u}) (p : D ⟶ (Functor.const _).obj X)
    (c : Cone D) (_ : IsLimit c), CompactSpace X ∧ (∀ i, IsAffineHom (p.app i)) ∧
      (∀ i, ConnectedSpace (D.obj i)) ∧ ¬ ConnectedSpace c.pt :=
  let k := ULift.{u} ℚ
  ⟨X k, D (J_mono k), p (J_mono k), cone (J_mono k), isLimitCone (J_mono k), inferInstance,
    fun i ↦ inferInstanceAs (IsAffineHom (J k i.unop).subschemeι),
    fun i ↦ connectedSpace k i.unop, not_connectedSpace k⟩

end Buffalo.AG.Part07
