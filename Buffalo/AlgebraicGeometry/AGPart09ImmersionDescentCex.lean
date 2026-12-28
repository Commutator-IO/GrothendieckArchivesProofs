/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: immersions do not descend without quasi-compactness

Entry `3ULFIl_2Wis-21606` of `docs/buffalo-ag/index.tex`. For a faithfully flat and quasi-compact
base change `S' ⟶ S`, a quasi-compact morphism `f` which becomes an immersion is an immersion
(`Buffalo.AG.Part09.prop_21606_all`). Here is an example with `f` not quasi-compact for which this
is false.

Let `A` be the ring of the sequences of rational numbers which are eventually constant, with an
integer as limit. Let `w` be the ideal of the sequences of limit `0` and `x` the ideal of the
sequences of even limit, `S = Spec A`, and `O` the open complement of the closed subset `V(w)`. Then
`O` is the union of the open subsets `D(e_n)`, `e_n` the characteristic function of `n`; the point
`w` is in the closure of `O`, and `w` specializes to `x`. Hence `{x} ∪ O` is not locally closed in
`S`, and the morphism `f : {x} ⨿ O ⟶ S` is not an immersion. The rings `A / w = ℤ` and `A[1/2]` are
localizations of `A`, and `S' = Spec ℤ ⨿ Spec A[1/2] ⟶ S` is surjective. Over `Spec ℤ`, `f` becomes
a closed immersion, over `Spec A[1/2]` an open immersion.

## Main results

* `cex_21606`: the counterexample.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (6:00:06)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace Buffalo.AG.Part09

namespace ImmersionCex

/-- The sequences of rational numbers which are eventually constant, with an integer as limit; the
limit is the second component. -/
def A : Subring ((ℕ → ℚ) × ℤ) where
  carrier := {a | ∃ N, ∀ n, N ≤ n → a.1 n = a.2}
  mul_mem' := by
    rintro a b ⟨N, h⟩ ⟨N', h'⟩
    refine ⟨max N N', fun n hn ↦ ?_⟩
    simp [h n (by omega), h' n (by omega)]
  one_mem' := ⟨0, fun n _ ↦ by simp⟩
  add_mem' := by
    rintro a b ⟨N, h⟩ ⟨N', h'⟩
    refine ⟨max N N', fun n hn ↦ ?_⟩
    simp [h n (by omega), h' n (by omega)]
  zero_mem' := ⟨0, fun n _ ↦ by simp⟩
  neg_mem' := by
    rintro a ⟨N, h⟩
    exact ⟨N, fun n hn ↦ by simp [h n hn]⟩

/-- The limit. -/
def lim : A →+* ℤ := (RingHom.snd _ _).comp A.subtype

/-- The value at `n`. -/
def ev (n : ℕ) : A →+* ℚ := ((Pi.evalRingHom _ n).comp (RingHom.fst _ _)).comp A.subtype

theorem ext' {a b : A} (h : ∀ n, ev n a = ev n b) (h' : lim a = lim b) : a = b :=
  Subtype.ext (Prod.ext (funext h) h')

theorem exists_ev_eq (a : A) : ∃ N, ∀ n, N ≤ n → ev n a = lim a := a.property

/-- The sequence with value `q` at `n` and `0` elsewhere. -/
def e (n : ℕ) (q : ℚ) : A := ⟨(Pi.single n q, 0), n + 1, fun m hm ↦ by
  simp [show m ≠ n by omega]⟩

theorem ev_e (m n : ℕ) (q : ℚ) : ev m (e n q) = if m = n then q else 0 := Pi.single_apply ..

theorem lim_e (n : ℕ) (q : ℚ) : lim (e n q) = 0 := rfl

theorem lim_surjective : Function.Surjective lim := fun z ↦ ⟨(z : A), map_intCast lim z⟩

/-- The sequences of limit `1`. -/
def M : Submonoid A := (Submonoid.powers (1 : ℤ)).comap lim

theorem mem_M {a : A} : a ∈ M ↔ lim a = 1 := by
  simp [M, eq_comm]

/-- `ℤ`, with the limit as structure morphism. -/
noncomputable abbrev algZ : Algebra A ℤ := lim.toAlgebra

theorem isLocalization_M : letI := algZ; IsLocalization M ℤ := by
  let := algZ
  have hM : ∀ a : A, algebraMap A ℤ a = lim a := fun _ ↦ rfl
  refine ⟨fun y ↦ ?_, fun z ↦ ?_, fun {a b} h ↦ ?_⟩
  · rw [hM, mem_M.1 y.property]
    exact isUnit_one
  · obtain ⟨a, ha⟩ := lim_surjective z
    exact ⟨(a, 1), by simp [hM, ha]⟩
  · obtain ⟨N, hN⟩ := exists_ev_eq a
    obtain ⟨N', hN'⟩ := exists_ev_eq b
    refine ⟨⟨1 - ∑ n ∈ Finset.range (max N N'), e n 1, mem_M.2 (by
      rw [map_sub, map_one, map_sum, Finset.sum_eq_zero fun n _ ↦ lim_e n 1, sub_zero])⟩, ?_⟩
    refine ext' (fun n ↦ ?_) (by rw [map_mul, map_mul]; exact congrArg _ h)
    by_cases hn : n < max N N'
    · simp [ev_e, hn]
    · have h1 : ev n a = ev n b := by
        rw [hN n (by omega), hN' n (by omega)]
        exact congrArg _ h
      rw [map_mul, map_mul, h1]

/-- The base. -/
noncomputable abbrev S : Scheme := Spec (.of A)

/-- The closed point `x`. -/
noncomputable def c : Spec (.of (ZMod 2)) ⟶ S :=
  Spec.map (CommRingCat.ofHom ((Int.castRingHom (ZMod 2)).comp lim))

instance : IsClosedImmersion c :=
  IsClosedImmersion.spec_of_surjective _ 
    (ZMod.intCast_surjective.comp lim_surjective :
      Function.Surjective ((Int.castRingHom (ZMod 2)).comp lim))

/-- The open subset `O`. -/
noncomputable def O : S.Opens := ⨆ n : ℕ, PrimeSpectrum.basicOpen (e n 1)

theorem mem_O {p : S} : p ∈ O ↔ ∃ n, e n 1 ∉ (show PrimeSpectrum A from p).asIdeal :=
  Opens.mem_iSup

/-- The morphism `{x} ⨿ O ⟶ S`. -/
noncomputable def f : Spec (.of (ZMod 2)) ⨿ O.toScheme ⟶ S := coprod.desc c O.ι

/-- `Spec ℤ ⟶ S`. -/
noncomputable def g₁ : Spec (.of ℤ) ⟶ S := Spec.map (CommRingCat.ofHom lim)

/-- `Spec A[1/2] ⟶ S`. -/
noncomputable def g₂ : Spec (.of (Localization.Away (2 : A))) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (2 : A))))

/-- The morphism `S' ⟶ S`. -/
noncomputable def g : Spec (.of ℤ) ⨿ Spec (.of (Localization.Away (2 : A))) ⟶ S :=
  coprod.desc g₁ g₂

instance : Flat g₁ := by
  let := algZ
  have := isLocalization_M
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).2 (IsLocalization.flat ℤ M)

instance : IsOpenImmersion g₂ := IsOpenImmersion.of_isLocalization (2 : A)

theorem range_g₁ {p : S} : p ∈ Set.range g₁ ↔ p ∉ O := by
  have h : p ∈ Set.range g₁ ↔
      (RingHom.ker lim : Set A) ⊆ (show PrimeSpectrum A from p).asIdeal := by
    have h1 := range_comap_of_surjective _ lim lim_surjective
    exact (Set.ext_iff.1 h1 p).trans (PrimeSpectrum.mem_zeroLocus _ _)
  rw [h, mem_O]
  push Not
  refine ⟨fun h n ↦ h (lim_e n 1), fun h a ha ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_ev_eq a
  have ha' : lim a = 0 := ha
  have h1 : a = (∑ n ∈ Finset.range N, e n 1) * a := by
    refine ext' (fun n ↦ ?_) (by rw [map_mul, ha', mul_zero])
    rw [map_mul, map_sum]
    by_cases hn : n < N
    · simp [ev_e, hn]
    · rw [hN n (by omega), ha', Int.cast_zero, mul_zero]
  rw [h1]
  exact Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun n _ ↦ h n)

theorem range_g₂ {p : S} :
    p ∈ Set.range g₂ ↔ (2 : A) ∉ (show PrimeSpectrum A from p).asIdeal := by
  have h1 := PrimeSpectrum.localization_away_comap_range (Localization.Away (2 : A)) (2 : A)
  exact Set.ext_iff.1 h1 p

theorem two_notMem {p : S} (h : p ∈ O) : (2 : A) ∉ (show PrimeSpectrum A from p).asIdeal := by
  obtain ⟨n, hn⟩ := mem_O.1 h
  refine fun h2 ↦ hn ?_
  have h1 : e n 1 = e n (1 / 2) * 2 := by
    refine ext' (fun m ↦ ?_) (by rw [map_mul, lim_e, lim_e, zero_mul])
    rw [map_mul, ev_e, ev_e, map_ofNat]
    split_ifs <;> norm_num
  rw [h1]
  exact Ideal.mul_mem_left _ _ h2

theorem coprod_cases {X Y : Scheme} (z : ↥(X ⨿ Y)) :
    (∃ x, (coprod.inl : X ⟶ X ⨿ Y) x = z) ∨ ∃ y, (coprod.inr : Y ⟶ X ⨿ Y) y = z := by
  have h := (isCompl_range_inl_inr X Y).codisjoint
  exact (codisjoint_iff.1 h).ge (Set.mem_univ z)

instance : Flat g := by
  have : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @Flat) (coprodOpenCover.{0, 0} _ _) ?_
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · exact (coprod.inl_desc g₁ g₂).symm ▸ inferInstanceAs (Flat g₁)
  · exact (coprod.inr_desc g₁ g₂).symm ▸ inferInstanceAs (Flat g₂)

instance : Surjective g := by
  refine ⟨fun p ↦ ?_⟩
  by_cases h : p ∈ O
  · obtain ⟨q, rfl⟩ := range_g₂.2 (two_notMem h)
    exact ⟨(coprod.inr : _ ⟶ Spec (.of ℤ) ⨿ _) q, by
      rw [← Scheme.Hom.comp_apply, g, coprod.inr_desc]⟩
  · obtain ⟨q, rfl⟩ := range_g₁.2 h
    exact ⟨(coprod.inl : _ ⟶ _ ⨿ Spec (.of (Localization.Away (2 : A)))) q, by
      rw [← Scheme.Hom.comp_apply, g, coprod.inl_desc]⟩

theorem f_inl (y : Spec (.of (ZMod 2))) : f ((coprod.inl : _ ⟶ _ ⨿ O.toScheme) y) = c y := by
  rw [← Scheme.Hom.comp_apply, f, coprod.inl_desc]

theorem f_inr (y : O.toScheme) :
    f ((coprod.inr : _ ⟶ Spec (.of (ZMod 2)) ⨿ O.toScheme) y) = O.ι y := by
  rw [← Scheme.Hom.comp_apply, f, coprod.inr_desc]

theorem two_mem (y : Spec (.of (ZMod 2))) :
    (2 : A) ∈ (show PrimeSpectrum A from c y).asIdeal := by
  change ((Int.castRingHom (ZMod 2)).comp lim) 2 ∈ (show PrimeSpectrum (ZMod 2) from y).asIdeal
  have : ((Int.castRingHom (ZMod 2)).comp lim) 2 = 0 := by rw [map_ofNat]; rfl
  rw [this]
  exact zero_mem _

/-- The point `w`. -/
noncomputable def w : PrimeSpectrum A := PrimeSpectrum.comap lim ⊥

theorem w_notMem : (show S from w) ∉ O := fun h ↦ by
  obtain ⟨n, hn⟩ := mem_O.1 h
  exact hn (lim_e n 1)

theorem w_mem_closure : w ∈ closure (O : Set S) := by
  refine PrimeSpectrum.isTopologicalBasis_basic_opens.mem_closure_iff.2 ?_
  rintro _ ⟨a, rfl⟩ ha
  have ha' : lim a ≠ 0 := ha
  obtain ⟨N, hN⟩ := exists_ev_eq a
  refine ⟨PrimeSpectrum.comap (ev N) ⊥, ?_, mem_O.2 ⟨N, ?_⟩⟩
  · change ev N a ≠ 0
    rw [hN N le_rfl]
    exact_mod_cast ha'
  · change ev N (e N 1) ≠ 0
    simp [ev_e]

theorem not_isImmersion : ¬ IsImmersion f := fun h ↦ by
  obtain ⟨U, Z, hU, hZ, h⟩ := f.isLocallyClosed_range
  let y : Spec (.of (ZMod 2)) := (⊥ : PrimeSpectrum (ZMod 2))
  have h1 : (show S from w) ⤳ c y := by
    refine (PrimeSpectrum.le_iff_specializes w _).1 ?_
    intro a ha
    have ha' : lim a = 0 := ha
    change ((Int.castRingHom (ZMod 2)).comp lim) a ∈ (⊥ : PrimeSpectrum (ZMod 2)).asIdeal
    rw [RingHom.comp_apply, ha', map_zero]
    exact zero_mem _
  have h2 : c y ∈ U := (h.le ⟨_, f_inl y⟩).1
  have h3 : (O : Set S) ⊆ Z := fun p hp ↦ (h.le ⟨_, f_inr ⟨p, hp⟩⟩).2
  have h4 : (show S from w) ∈ Set.range f :=
    h.ge ⟨h1.mem_open hU h2, closure_minimal h3 hZ w_mem_closure⟩
  obtain ⟨z, hz⟩ := h4
  obtain ⟨y', rfl⟩ | ⟨y', rfl⟩ := coprod_cases z
  · rw [f_inl] at hz
    have h5 := two_mem y'
    rw [hz] at h5
    have h6 : lim (2 : A) = 0 := h5
    rw [map_ofNat] at h6
    exact two_ne_zero h6
  · rw [f_inr] at hz
    exact w_notMem (hz ▸ y'.property)

/-- A property of `X₁ ×_S T` passes to `X ×_S T` if this fibre product lies over `X₁`. -/
theorem snd_of_range {X X₁ S T : Scheme} (j : X₁ ⟶ X) [IsOpenImmersion j] (f : X ⟶ S) (g : T ⟶ S)
    (h : ∀ z : ↥(pullback f g), pullback.fst f g z ∈ Set.range j)
    (h' : IsImmersion (pullback.snd (j ≫ f) g)) : IsImmersion (pullback.snd f g) := by
  let φ : pullback (j ≫ f) g ⟶ pullback f g :=
    pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hφ : φ ≫ pullback.snd f g = pullback.snd (j ≫ f) g := by simp [φ]
  have h1 : IsPullback φ (pullback.fst (j ≫ f) g) (pullback.fst f g) j := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f g) (h₂₂ := f) (v₁₃ := g) ?_
      (by simp [φ]) (IsPullback.of_hasPullback f g).flip
    rw [hφ]
    exact (IsPullback.of_hasPullback (j ≫ f) g).flip
  have h2 : IsOpenImmersion φ := MorphismProperty.of_isPullback h1.flip inferInstance
  have h3 : Set.range φ = Set.univ := by
    rw [← h1.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      h1.isoPullback.hom.surjective.range_comp, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall h
  have h4 : IsIso φ := isIso_of_isOpenImmersion_of_opensRange_eq_top φ
    (Opens.ext h3)
  rw [show pullback.snd f g = inv φ ≫ pullback.snd (j ≫ f) g by rw [← hφ, IsIso.inv_hom_id_assoc]]
  infer_instance

theorem isImmersion_snd₁ : IsImmersion (pullback.snd f g₁) := by
  refine snd_of_range (coprod.inl : _ ⟶ _ ⨿ O.toScheme) f g₁ (fun z ↦ ?_) ?_
  · obtain h | ⟨y, hy⟩ := coprod_cases (pullback.fst f g₁ z)
    · exact h
    · have h1 : f (pullback.fst f g₁ z) = g₁ (pullback.snd f g₁ z) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      rw [← hy, f_inr] at h1
      exact absurd y.property (range_g₁.1 ⟨_, h1.symm⟩)
  · have : (coprod.inl : _ ⟶ _ ⨿ O.toScheme) ≫ f = c := coprod.inl_desc _ _
    rw [this]
    infer_instance

theorem isImmersion_snd₂ : IsImmersion (pullback.snd f g₂) := by
  refine snd_of_range (coprod.inr : _ ⟶ Spec (.of (ZMod 2)) ⨿ O.toScheme) f g₂ (fun z ↦ ?_) ?_
  · obtain ⟨y, hy⟩ | h := coprod_cases (pullback.fst f g₂ z)
    · have h1 : f (pullback.fst f g₂ z) = g₂ (pullback.snd f g₂ z) := by
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      rw [← hy, f_inl] at h1
      exact absurd (two_mem y) (range_g₂.1 ⟨_, h1.symm⟩)
    · exact h
  · have : (coprod.inr : _ ⟶ Spec (.of (ZMod 2)) ⨿ O.toScheme) ≫ f = O.ι := coprod.inr_desc _ _
    rw [this]
    infer_instance

theorem isImmersion_snd_comp {T T' : Scheme} (g : T ⟶ S) (i : T' ⟶ T)
    (h : IsImmersion (pullback.snd f (i ≫ g))) :
    IsImmersion (pullback.snd (pullback.snd f g) i) := by
  rw [← pullbackLeftPullbackSndIso_hom_snd]
  infer_instance

theorem isImmersion_snd : IsImmersion (pullback.snd f g) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsImmersion) (coprodOpenCover.{0, 0} _ _) ?_
  rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
  · refine isImmersion_snd_comp g coprod.inl ?_
    rw [g, coprod.inl_desc]
    exact isImmersion_snd₁
  · refine isImmersion_snd_comp g coprod.inr ?_
    rw [g, coprod.inr_desc]
    exact isImmersion_snd₂

end ImmersionCex

open ImmersionCex in
/-- 3ULFIl_2Wis-21606 (6:00:06) [cex] **The property of being an immersion does not descend along
faithfully flat quasi-compact morphisms**, if the morphism is not quasi-compact. -/
@[buffalo "3ULFIl_2Wis-21606"]
theorem cex_21606 : ∃ (X S S' : Scheme.{0}) (f : X ⟶ S) (g : S' ⟶ S), Flat g ∧ Surjective g ∧
    QuasiCompact g ∧ IsImmersion (pullback.snd f g) ∧ ¬ IsImmersion f :=
  ⟨_, _, _, f, g, inferInstance, inferInstance, inferInstance, isImmersion_snd, not_isImmersion⟩

end Buffalo.AG.Part09
