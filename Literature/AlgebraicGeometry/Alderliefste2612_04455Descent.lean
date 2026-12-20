/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.AlgebraicGeometry.Alderliefste2612_04455ColumnFilter

/-!
# Alderliefste, hexagon:2612.04455: the descent datum on the column filter is not effective

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04455,
version 2 (19 December 2026, https://hexagonmath.org/2612.04455v2), *Adding at least `ℵ₂` Cohen
reals makes every free ultrafilter cover of `Spec ℤ` effective for quasi-coherent descent*.
Continuation of `Alderliefste2612_04455ColumnFilter`, whose header says how the labels of the
working paper used here correspond to version 2 (Theorem `fubini` is the Column example,
Proposition `main`, with the datum of Proposition `effect`).

For a family `g = (g_A)_{A ∈ F}`, `g_A ∈ ∏_p ℤ/p`, the Buffalo note on
quasi-coherent descent (hexagon:2612.00854, Proposition 5.3) builds the descent datum

  `N_A = ℤ_A ⊕ ⊕_{p ∉ A} ℤ/p`,  `φ_{A,B}(r, t) = (r, t + r t_{A,B})` over `ℤ_{A ∪ B}`,

with `t_{A,B} = (g_A - g_B)|_{Aᶜ ∩ Bᶜ}`, along the family `{Spec ℤ_A → Spec ℤ}_{A ∈ F}`, and shows
that it is effective iff `g` is trivial. This file proves the direction « effective ⇒ trivial »
for any filter containing the cofinite filter, and concludes with the family of
hexagon:2612.04455 on the Fubini filter.

## Model

All `N_A` sit in `Amb = ℚ × ∏_p ℤ/p`: `N A` is the subgroup of pairs `(r, t)` with `r ∈ ℤ_A`
(`locSet A`, the denominators with prime factors in `A`) and `t` of finite support in `Aᶜ`.
Base change from `N_A` to `N_{A ∪ B}` is `res B`, which kills the components at the primes of `B`;
`r ∈ ℤ_{(p)}` acts on `ℤ/p` through `num · den⁻¹` (`qsmul`). The datum is a datum: `t_{A,B}` has
finite support (`tAB_finite`, from coherence), satisfies the cocycle condition (`tAB_cocycle`),
`φ_{A,B}` preserves `N_{A ∪ B}` (`phi_mem`) and `φ_{B,A}` is its inverse (`phi_phi`).

`IsEffective F g`: there are a group `M` and maps `f_A : M → N_A`, each a localisation at `S_A`
(`IsLocalizedModule`, so `M_A ≃ N_A`), with `φ_{A,B} ∘ res_B ∘ f_A = res_A ∘ f_B`. This is the
usual effectivity, the isomorphisms `M_A ≃ N_A` being determined by their values on `M`.

## Main results

* `isTrivial_of_isEffective`: if `{p}ᶜ ∈ F` for every `p` and the datum is effective, `g` is
  trivial. The first coordinates of the `f_A` glue to `c : M → ℚ`; the integers `n` with `n ∈ c(M)`
  form an ideal containing, for each `p`, an element prime to `p` (surjectivity of the
  localisation `f_{{p}ᶜ}`), hence `1`; for `c(m) = 1`, `f_A(m) = (1, h_A)` and the compatibility
  with `{p}ᶜ` gives `g_A + h_A = k` on `Aᶜ` for `k(p) = g_{{p}ᶜ}(p) + h_{{p}ᶜ}(p)`. The note
  argues through the equalizer (Lemma I) and needs condition (F2) there; the ideal avoids it.
* `not_isEffective_primesFamily` (hexagon:2612.04455, Theorem `fubini`(2)): on the Fubini filter
  the datum of `primesFamily` is not effective.

## Not formalised

That the family `{Spec ℤ_A → Spec ℤ}_{A ∈ F}` is a universal effective epimorphism of schemes for
the Fubini filter (Theorem `filter-char`), and the passage from modules to quasi-coherent sheaves
on `Spec ℤ`. With them, `¬ QcohDescentEffective` would follow.

## References

* M. Hua, hexagon:2612.00854, § 5, Proposition 5.3
* Alderliefste, hexagon:2612.04455v2 (AI-produced, checked by no person), Propositions `effect`
  and `main`; Theorem `fubini` of the working paper of Gemini 4 Neon
-/

@[expose] public section

namespace Literature.Alderliefste2612_04455

open Set

/-- The ambient group `ℚ × ∏_p ℤ/p`, in which every `N_A` sits. -/
abbrev Amb : Type := ℚ × ∀ p : Nat.Primes, ZMod (p : ℕ)

/-- `ℤ_A = ℤ[p⁻¹ : p ∈ A]`, as the rationals whose denominator has its prime factors in `A`. -/
def locSet (A : Set Nat.Primes) : Set ℚ :=
  {r | ∀ p : Nat.Primes, (p : ℕ) ∣ r.den → p ∈ A}

theorem zero_mem_locSet (A : Set Nat.Primes) : (0 : ℚ) ∈ locSet A := fun p hp =>
  absurd (Nat.le_of_dvd one_pos (by simpa using hp)) (not_le.2 p.prop.one_lt)

theorem add_mem_locSet {A : Set Nat.Primes} {r s : ℚ} (hr : r ∈ locSet A) (hs : s ∈ locSet A) :
    r + s ∈ locSet A := fun p hp =>
  ((p.prop.dvd_mul).1 (hp.trans (Rat.add_den_dvd r s))).elim (hr p) (hs p)

theorem intCast_mul_mem_locSet {A : Set Nat.Primes} (n : ℤ) {r : ℚ} (hr : r ∈ locSet A) :
    (n : ℚ) * r ∈ locSet A := fun p hp => by
  refine hr p (hp.trans ?_)
  simpa using Rat.mul_den_dvd (n : ℚ) r

/-- The module `N_A = ℤ_A ⊕ ⊕_{p ∉ A} ℤ/p` of the descent datum, inside `Amb`. -/
def N (A : Set Nat.Primes) : Submodule ℤ Amb where
  carrier := {v | v.fst ∈ locSet A ∧ {p | v.snd p ≠ 0}.Finite ∧ ∀ p ∈ A, v.snd p = 0}
  add_mem' {v w} hv hw := by
    refine ⟨add_mem_locSet hv.1 hw.1, (hv.2.1.union hw.2.1).subset fun p hp => ?_,
      fun p hpA => ?_⟩
    · by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
      exact hp (by simp [h.1, h.2])
    · simp [hv.2.2 p hpA, hw.2.2 p hpA]
  zero_mem' := ⟨zero_mem_locSet A, by simp, fun _ _ => rfl⟩
  smul_mem' n v hv := by
    refine ⟨?_, hv.2.1.subset fun p hp => ?_, fun p hpA => ?_⟩
    · simpa [zsmul_eq_mul] using intCast_mul_mem_locSet n hv.1
    · intro h0
      exact hp (by simp [h0])
    · simp [hv.2.2 p hpA]

/-- `S_A`, the multiplicative subset of `ℤ` generated by the primes of `A`. -/
def S (A : Set Nat.Primes) : Submonoid ℤ :=
  Submonoid.closure ((fun p : Nat.Primes => (p : ℤ)) '' A)

theorem not_dvd_of_mem_S {p : Nat.Primes} {s : ℤ} (hs : s ∈ S ({p}ᶜ)) : ¬ (p : ℤ) ∣ s := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp p.prop
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    intro h
    have h' : (p : ℕ) ∣ (q : ℕ) := Int.natCast_dvd_natCast.mp h
    exact hq (mem_singleton_iff.2
      (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).1 h')).symm)
  | one => exact hp.not_dvd_one
  | mul x y _ _ hx hy => exact fun h => (hp.dvd_or_dvd h).elim hx hy

open Classical in
/-- Base change of `N_A` to `N_{A ∪ B}`: the components at the primes of `B` are killed. -/
noncomputable def res (B : Set Nat.Primes) (v : Amb) : Amb :=
  (v.fst, fun p => if p ∈ B then 0 else v.snd p)

/-- The action of `r ∈ ℤ_{(p)}` on `ℤ/p`, through `r = num / den`. -/
noncomputable def qsmul {p : Nat.Primes} (r : ℚ) (x : ZMod (p : ℕ)) : ZMod (p : ℕ) :=
  (r.num : ZMod (p : ℕ)) * ((r.den : ZMod (p : ℕ))⁻¹) * x

theorem qsmul_one {p : Nat.Primes} (x : ZMod (p : ℕ)) : qsmul (1 : ℚ) x = x := by
  simp [qsmul]

open Classical in
/-- The cocycle `t_{A,B} = (g_A - g_B)|_{Aᶜ ∩ Bᶜ}`. -/
noncomputable def tAB (g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ))
    (A B : Set Nat.Primes) (p : Nat.Primes) : ZMod (p : ℕ) :=
  if p ∈ A ∪ B then 0 else g A p - g B p

/-- The gluing `φ_{A,B}(r, t) = (r, t + r t_{A,B})` over `ℤ_{A ∪ B}`. -/
noncomputable def phi (g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ))
    (A B : Set Nat.Primes) (v : Amb) : Amb :=
  (v.fst, fun p => v.snd p + qsmul v.fst (tAB g A B p))

theorem qsmul_zero {p : Nat.Primes} (r : ℚ) : qsmul r (0 : ZMod (p : ℕ)) = 0 := by
  simp [qsmul]

theorem qsmul_neg {p : Nat.Primes} (r : ℚ) (x : ZMod (p : ℕ)) : qsmul r (-x) = -qsmul r x := by
  simp [qsmul]

theorem tAB_swap (g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ)) (A B : Set Nat.Primes)
    (p : Nat.Primes) : tAB g B A p = -tAB g A B p := by
  by_cases h : p ∈ A ∪ B
  · simp [tAB, h, union_comm B A]
  · simp [tAB, h, union_comm B A]

/-- The cocycle condition `t_{A,B} + t_{B,C} = t_{A,C}` on `Aᶜ ∩ Bᶜ ∩ Cᶜ`. -/
theorem tAB_cocycle (g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ))
    {A B C : Set Nat.Primes} {p : Nat.Primes} (hA : p ∉ A) (hB : p ∉ B) (hC : p ∉ C) :
    tAB g A B p + tAB g B C p = tAB g A C p := by
  simp [tAB, hA, hB, hC]

/-- For a coherent family, `t_{A,B}` has finite support. -/
theorem tAB_finite {F : Filter Nat.Primes} {g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ)}
    (hg : Coherent F g) {A B : Set Nat.Primes} (hA : A ∈ F) (hB : B ∈ F) :
    {p | tAB g A B p ≠ 0}.Finite := by
  refine (hg A hA B hB).subset fun p hp => ?_
  by_cases h : p ∈ A ∪ B
  · simp only [tAB, h, ↓reduceIte, mem_ofPred_eq, ne_eq, not_true_eq_false] at hp
  · simp only [mem_union, not_or] at h
    simp only [tAB, mem_union, h, or_self, ↓reduceIte, mem_ofPred_eq, ne_eq,
      sub_eq_zero] at hp
    exact ⟨h, hp⟩

/-- `φ_{A,B}` maps `N_{A ∪ B}` to itself, for a coherent family. -/
theorem phi_mem {F : Filter Nat.Primes} {g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ)}
    (hg : Coherent F g) {A B : Set Nat.Primes} (hA : A ∈ F) (hB : B ∈ F) {v : Amb}
    (hv : v ∈ N (A ∪ B)) : phi g A B v ∈ N (A ∪ B) := by
  refine ⟨hv.1, (hv.2.1.union (tAB_finite hg hA hB)).subset fun p hp => ?_, fun p hp => ?_⟩
  · by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hp (by simp [phi, h.1, h.2, qsmul_zero])
  · simp [phi, hv.2.2 p hp, tAB, hp, qsmul_zero]

/-- `φ_{B,A}` is inverse to `φ_{A,B}`. -/
theorem phi_phi (g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ)) (A B : Set Nat.Primes)
    (v : Amb) : phi g B A (phi g A B v) = v := by
  ext p
  · rfl
  · simp [phi, tAB_swap g A B p, qsmul_neg]

/-- A family `(N_A, φ_{A,B})_{A ∈ F}` is effective if there are a group `M` and maps
`f_A : M → N_A`, each a localisation at `S_A` (so that `N_A ≃ M_A`), compatible with the
gluings. -/
def IsEffective (F : Filter Nat.Primes) (g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ)) :
    Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (f : ∀ A : Set Nat.Primes, M →ₗ[ℤ] N A),
    (∀ A ∈ F, IsLocalizedModule (S A) (f A)) ∧
      ∀ A ∈ F, ∀ B ∈ F, ∀ m, phi g A B (res B (f A m)) = res A (f B m)

/-- Proposition 5.3 of hexagon:2612.00854 (one direction), for a filter containing the cofinite
filter: if the descent datum of `g` is effective, then `g` is trivial. -/
theorem isTrivial_of_isEffective {F : Filter Nat.Primes}
    (hF : ∀ p : Nat.Primes, ({p}ᶜ : Set Nat.Primes) ∈ F)
    {g : Set Nat.Primes → ∀ p : Nat.Primes, ZMod (p : ℕ)} (h : IsEffective F g) :
    IsTrivial F g := by
  obtain ⟨M, _, f, hloc, hcomp⟩ := h
  -- the first coordinates agree
  have hfst : ∀ A ∈ F, ∀ m, (f A m : Amb).fst = (f univ m : Amb).fst := fun A hA m => by
    simpa [phi, res] using congrArg Prod.fst (hcomp A hA univ Filter.univ_mem m)
  -- some `m` has first coordinate `1`
  let c : M →ₗ[ℤ] ℚ := LinearMap.fst ℤ ℚ _ ∘ₗ (N univ).subtype ∘ₗ f univ
  let I : Ideal ℤ := (LinearMap.range c).comap (Algebra.linearMap ℤ ℚ)
  have hsp : ∀ p : Nat.Primes, ∃ s : ℤ, s ∈ I ∧ ¬ (p : ℤ) ∣ s := fun p => by
    have hy : ((1 : ℚ), (0 : ∀ q : Nat.Primes, ZMod (q : ℕ))) ∈ N {p}ᶜ := by
      refine ⟨fun q hq => ?_, by simp, fun _ _ => rfl⟩
      exact absurd (Nat.le_of_dvd one_pos (by simpa using hq)) (not_le.2 q.prop.one_lt)
    have := hloc _ (hF p)
    obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj (S {p}ᶜ) (f {p}ᶜ) ⟨_, hy⟩
    refine ⟨s, ⟨m, ?_⟩, not_dvd_of_mem_S s.prop⟩
    have h1 := congrArg (fun v : N {p}ᶜ => (v : Amb).fst) hs
    simp only [Submonoid.smul_def, Submodule.coe_smul, Prod.smul_fst] at h1
    rw [zsmul_eq_mul, mul_one] at h1
    simp only [c, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.fst_apply, Algebra.linearMap_apply, eq_intCast]
    rw [← hfst _ (hF p) m, ← h1]
  have hone : (1 : ℤ) ∈ I := by
    have hu : IsUnit (Submodule.IsPrincipal.generator I) := by
      rw [Int.isUnit_iff_natAbs_eq]
      refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun q hq hqd => ?_
      obtain ⟨s, hsI, hns⟩ := hsp ⟨q, hq⟩
      exact hns ((Int.natCast_dvd.2 hqd).trans
        ((Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hsI))
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd I).2 (isUnit_iff_dvd_one.1 hu)
  obtain ⟨m, hm⟩ := hone
  have hm1 : ∀ A ∈ F, (f A m : Amb).fst = 1 := fun A hA => by
    rw [hfst A hA m]
    simpa [c] using hm
  -- the trivialising family
  refine ⟨fun p => g {p}ᶜ p + (f {p}ᶜ m : Amb).snd p, fun A hA => ?_⟩
  refine (f A m).prop.2.1.subset fun p ⟨hpA, hne⟩ hz => hne ?_
  have h2 := congrFun (congrArg Prod.snd (hcomp A hA {p}ᶜ (hF p) m)) p
  have hpB : p ∉ ({p}ᶜ : Set Nat.Primes) := by simp
  have hpA' : p ∉ A := hpA
  have hpAB : p ∉ A ∪ {p}ᶜ := by simp [hpA']
  simp only [phi, res, tAB, hpB, hpAB, hpA', ↓reduceIte, hm1 A hA, qsmul_one] at h2
  rw [hz] at h2
  linear_combination h2

/-- hexagon:2612.04455, Theorem `fubini`(2): the descent datum of the family `primesFamily` on the
Fubini filter is not effective. -/
theorem not_isEffective_primesFamily : ¬ IsEffective (fubini primesCol) primesFamily :=
  fun h => primes_fubini.2.2.2.2 (isTrivial_of_isEffective
    (fun p => fubini_le_cofinite primesCol (finite_singleton p).compl_mem_cofinite) h)

end Literature.Alderliefste2612_04455
