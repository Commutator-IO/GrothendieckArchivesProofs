/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 91, page 11: Corollaire 3, flat factorisation through a monomorphism

Corollaire 3 of page 11: for `f : X → S` of finite presentation, the conditions (i) `f`
factors as `X → S' → S` with `X → S'` faithfully flat and `S' → S` a monomorphism (« `f'` *mon* »,
underlined on the page), (i bis) the same with `X → S'` only flat, and (ii) `pr₁ : X ×_S X → X`
flat, are equivalent; page 12 adds that the factorisation (i) is unique up to isomorphism and
that `S'` is of finite presentation over `S`.

Both transcriptions first read « `f'` *imm.* » (immersion), and earlier versions of this file
took the corollary to be false as written. The facsimile, read again on 27 December 2026 (a machine
reading, checked by no person), has « mon » in both lines, as the « mono » of page 13. The page is
not contradicted by anything below.

What is proved, for arbitrary schemes:

* `page11_ii_of_i_bis`: (i bis) ⇒ (ii), and so (i) ⇒ (ii), (i) ⇒ (i bis) being trivial;
* `page12_unique`: two factorisations (i) are isomorphic, by a unique isomorphism compatible with
  the maps from `X` and to `S`, when `f` is quasi-compact (a faithfully flat quasi-compact
  morphism is an effective epimorphism);
* `page12_quasiCompact`: in (i), `S' → S` is quasi-compact when `f` is (the N.B. of page 12).

Not formalised: (ii) ⇒ (i), that is, the representability of `X/R` for `R = X ×_S X`, and the
finite presentation of `S'` over `S`.

The example `X = 𝔾_m ⊔ {0} → 𝔸¹` over a field `k`, which is the edition's and not on the page,
shows that « monomorphism » cannot be strengthened to « immersion ».
`X = Spec(k[t, t⁻¹] × k[t]/(t))` (which is `𝔾_m ⊔ {0}`, Mathlib's `coprodSpec`) and
`S = Spec k[t] = 𝔸¹`, with `f` induced by `k[t] → k[t, t⁻¹] × k[t]/(t)`:

* `page11_lofp`: `f` is of finite presentation (the hypothesis of the corollary).
* `page11_mono`, `page11_ii`: `k[t] → k[t, t⁻¹] × k[t]/(t)` is an epimorphism of rings
  (`page11_isEpi`), so `f` is a monomorphism and `pr₁ : X ×_S X → X` is an isomorphism, hence
  flat: (ii) holds, and so does (i), with `S' = X`.
* `page11_not_i_bis`, `page11_not_i`: there is no factorisation `X → S' → S` with `X → S'` flat
  and `S' → S` an immersion. These two statements concern immersions, which the page does not
  assert; their names are those of the earlier reading.
  The proof: the closed point `0` of `X` has no generalisation but itself, a flat morphism lifts
  generalisations (Mathlib's `Flat.generalizingMap`), and an immersion reflects them; the
  generic point of `𝔾_m` would have to go to the same point of `S'` as `0`, while `f` sends them
  to the generic point and to the origin of `𝔸¹`.

## References

* A. Grothendieck, folder 91, pages 11–12 (Corollaire 3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Polynomial TensorProduct

namespace Grothendieck.Folder91FlatFactorisation

universe u

/-! ### The corollary, with a monomorphism -/

/-- **Corollaire 3, (i bis) ⇒ (ii), page 11** (« trivial », page 12): if `f = f' ∘ f''` with `f''`
flat and `f'` a monomorphism, then `pr₁ : X ×_S X → X` is flat, since `X ×_S X = X ×_{S'} X`. -/
@[montpellier "91, 11–12"]
theorem page11_ii_of_i_bis {X S' S : Scheme.{u}} (f'' : X ⟶ S') (f' : S' ⟶ S) [Flat f'']
    [Mono f'] : Flat (pullback.fst (f'' ≫ f') (f'' ≫ f')) := by
  have h : IsPullback (pullback.fst (f'' ≫ f') (f'' ≫ f')) (pullback.snd (f'' ≫ f') (f'' ≫ f'))
      f'' f'' :=
    ⟨⟨by rw [← cancel_mono f', Category.assoc, Category.assoc, pullback.condition]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift s.fst s.snd (by
          rw [← Category.assoc, s.condition, Category.assoc]))
        (fun s => pullback.lift_fst _ _ _) (fun s => pullback.lift_snd _ _ _)
        (fun s m h₁ h₂ => pullback.hom_ext (by rw [h₁, pullback.lift_fst])
          (by rw [h₂, pullback.lift_snd]))⟩⟩
  exact MorphismProperty.of_isPullback h.flip ‹Flat f''›

/-- If `f = h₁ ∘ g₁ = h₂ ∘ g₂` is quasi-compact, with `g₁` faithfully flat and `h₁`, `h₂`
monomorphisms, then `S₁ → S` factors through `S₂ → S`, compatibly with the maps from `X`. -/
theorem page12_lift {X S₁ S₂ S : Scheme.{u}} (g₁ : X ⟶ S₁) (h₁ : S₁ ⟶ S) (g₂ : X ⟶ S₂)
    (h₂ : S₂ ⟶ S) [QuasiCompact (g₁ ≫ h₁)] [Flat g₁] [Surjective g₁] [Mono h₁] [Mono h₂]
    (w : g₁ ≫ h₁ = g₂ ≫ h₂) : ∃ e : S₁ ⟶ S₂, g₁ ≫ e = g₂ ∧ e ≫ h₂ = h₁ := by
  have : QuasiCompact g₁ := QuasiCompact.of_comp g₁ h₁
  have hw {Z : Scheme.{u}} (a b : Z ⟶ X) (hab : a ≫ g₁ = b ≫ g₁) : a ≫ g₂ = b ≫ g₂ := by
    rw [← cancel_mono h₂, Category.assoc, Category.assoc, ← w, reassoc_of% hab]
  refine ⟨EffectiveEpi.desc g₁ g₂ hw, EffectiveEpi.fac g₁ g₂ hw, ?_⟩
  rw [← cancel_epi g₁, ← Category.assoc, EffectiveEpi.fac, w]

/-- **Page 12: the factorisation (i) is unique up to isomorphism**: two factorisations of a
quasi-compact `f` through a faithfully flat morphism and a monomorphism are isomorphic, by a unique
isomorphism. (The page's `f` is of finite presentation, hence quasi-compact.) -/
@[montpellier "91, 12"]
theorem page12_unique {X S₁ S₂ S : Scheme.{u}} (g₁ : X ⟶ S₁) (h₁ : S₁ ⟶ S) (g₂ : X ⟶ S₂)
    (h₂ : S₂ ⟶ S) [QuasiCompact (g₁ ≫ h₁)] [Flat g₁] [Surjective g₁] [Flat g₂] [Surjective g₂]
    [Mono h₁] [Mono h₂] (w : g₁ ≫ h₁ = g₂ ≫ h₂) :
    ∃! e : S₁ ≅ S₂, g₁ ≫ e.hom = g₂ ∧ e.hom ≫ h₂ = h₁ := by
  have : QuasiCompact (g₂ ≫ h₂) := w ▸ inferInstance
  obtain ⟨a, ha, ha'⟩ := page12_lift g₁ h₁ g₂ h₂ w
  obtain ⟨b, hb, hb'⟩ := page12_lift g₂ h₂ g₁ h₁ w.symm
  refine ⟨⟨a, b, by rw [← cancel_mono h₁, Category.assoc, hb', ha', Category.id_comp],
    by rw [← cancel_mono h₂, Category.assoc, ha', hb', Category.id_comp]⟩, ⟨ha, ha'⟩, ?_⟩
  rintro e ⟨-, he⟩
  ext1
  rw [← cancel_mono h₂, he, ha']

/-- **Page 12, N.B.**: in (i), `S' → S` is quasi-compact when `f` is. Only the surjectivity of
`X → S'` is used. -/
@[montpellier "91, 12"]
theorem page12_quasiCompact {X S' S : Scheme.{u}} (f'' : X ⟶ S') (f' : S' ⟶ S)
    [QuasiCompact (f'' ≫ f')] [Surjective f''] : QuasiCompact f' := by
  refine ⟨fun U hU hU' => ?_⟩
  have h := QuasiCompact.isCompact_preimage (f := f'' ≫ f') U hU hU'
  have := h.image f''.continuous
  rwa [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
    Set.image_preimage_eq _ f''.surjective] at this

/-! ### The example `𝔾_m ⊔ {0} → 𝔸¹` -/

variable (k : Type u) [Field k]

/-- `k[t, t⁻¹]`, the ring of `𝔾_m`. -/
abbrev L := Localization.Away (X : k[X])

/-- `k[t]/(t)`, the ring of the origin `{0}`. -/
abbrev Q := k[X] ⧸ Ideal.span {(X : k[X])}

/-- `k[t, t⁻¹] × k[t]/(t)`, the ring of `X = 𝔾_m ⊔ {0}`. -/
abbrev B := L k × Q k

/-- `k[t] → k[t, t⁻¹] × k[t]/(t)` is an epimorphism of rings: `b ⊗ 1 = 1 ⊗ b` in `B ⊗_{k[t]} B`.
-/
theorem page11_isEpi : Algebra.IsEpi k[X] (B k) := by
  rw [Algebra.isEpi_iff_forall_one_tmul_eq]
  let E := AlgHom.equalizer (Algebra.TensorProduct.includeLeft (S := k[X]) (A := B k) (B := B k))
    Algebra.TensorProduct.includeRight
  have mem : ∀ b : B k, b ∈ E ↔ b ⊗ₜ[k[X]] (1 : B k) = 1 ⊗ₜ b := fun b => Iff.rfl
  set e : B k := (1, 0)
  set e' : B k := (0, 1)
  set u : B k := (IsLocalization.Away.invSelf (X : k[X]), 0)
  have hX : (X : k[X]) • (1 : Q k) = 0 := by
    rw [show (1 : Q k) = Submodule.Quotient.mk 1 from rfl, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self _
  have h1 : (X : k[X]) • e' = 0 := Prod.ext (smul_zero _) hX
  have h2 : (X : k[X]) • u = e := by
    simp [u, e, Algebra.smul_def]
  have he1 : e + e' = 1 := by simp [e, e']
  have hee' : e ⊗ₜ[k[X]] e' = 0 := by rw [← h2, smul_tmul, h1, tmul_zero]
  have he'e : e' ⊗ₜ[k[X]] e = 0 := by rw [← h2, ← smul_tmul, h1, zero_tmul]
  have hue : u * e = u := by simp [u, e]
  have hue' : u ⊗ₜ[k[X]] e' = 0 := by
    rw [← hue, ← h2, mul_smul_comm, smul_tmul, h1, tmul_zero]
  have he'u : e' ⊗ₜ[k[X]] u = 0 := by
    rw [← hue, ← h2, mul_smul_comm, ← smul_tmul, h1, zero_tmul]
  have hE : e ∈ E := by
    rw [mem, ← he1, tmul_add, add_tmul, hee', he'e]
  have hE' : e' ∈ E := by
    rw [mem, ← he1, tmul_add, add_tmul, hee', he'e]
  have hU : u ∈ E := by
    rw [mem, ← he1, tmul_add, add_tmul, hue', he'u, add_zero, add_zero]
    conv_lhs => rw [← h2]
    conv_rhs => rw [← h2]
    rw [← smul_tmul]
  intro b
  obtain ⟨l, q⟩ := b
  obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨⟨a₁, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (X : k[X])) l
  obtain ⟨n, hn⟩ := s.property
  simp only at hs hn
  have hb : ((l, Ideal.Quotient.mk _ a₂) : B k) =
      algebraMap k[X] (B k) a₁ * u ^ n * e + algebraMap k[X] (B k) a₂ * e' := by
    refine Prod.ext ?_ ?_
    · have hl : l = algebraMap k[X] (L k) a₁ * IsLocalization.Away.invSelf (X : k[X]) ^ n := by
        calc l = l * (algebraMap k[X] (L k) X * IsLocalization.Away.invSelf (X : k[X])) ^ n := by
              rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
          _ = l * algebraMap k[X] (L k) (s : k[X]) *
              IsLocalization.Away.invSelf (X : k[X]) ^ n := by
              rw [mul_pow, ← map_pow, hn, mul_assoc]
          _ = _ := by rw [hs]
      simp [u, e, e', hl]
    · simp [u, e, e']
  have : ((l, Ideal.Quotient.mk _ a₂) : B k) ∈ E := by
    rw [hb]
    exact E.add_mem (E.mul_mem (E.mul_mem (E.algebraMap_mem a₁) (E.pow_mem hU n)) hE)
      (E.mul_mem (E.algebraMap_mem a₂) hE')
  exact ((mem _).1 this).symm

/-- `f : X = 𝔾_m ⊔ {0} → S = 𝔸¹`. -/
noncomputable def f : Spec (.of (B k)) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] (B k)))

instance epi_algebraMap : Epi (CommRingCat.ofHom (algebraMap k[X] (B k))) :=
  CommRingCat.epi_iff_epi.2 (page11_isEpi k)

/-- `f` is a monomorphism: (i) of the page holds with `S' = X`. -/
instance page11_mono : Mono (f k) := by
  have : Mono (CommRingCat.ofHom (algebraMap k[X] (B k))).op := inferInstance
  have := Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap k[X] (B k))).op
  simpa [Scheme.Spec_map, f] using this

/-- **Corollaire 3 (ii), page 11**, holds for `f`: `pr₁ : X ×_S X → X` is flat (an
isomorphism, `f` being a monomorphism). -/
@[montpellier "91, 11"]
theorem page11_ii : Flat (pullback.fst (f k) (f k)) := inferInstance

/-- `f` is of finite presentation, the hypothesis of Corollaire 3. -/
theorem page11_lofp : LocallyOfFinitePresentation (f k) := by
  rw [f, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  change RingHom.FinitePresentation (algebraMap k[X] (B k))
  rw [← RingHom.FinitePresentation.of_finiteType, RingHom.finiteType_algebraMap]
  infer_instance

instance isPrime_span_X : (Ideal.span {(X : k[X])}).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).2 prime_X

instance isDomain_L : IsDomain (L k) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)

/-- The point `0` of `X`. -/
noncomputable def x₀ : Spec (.of (B k)) := ⟨(⊤ : Ideal (L k)).prod ⊥, Ideal.isPrime_ideal_prod_top'⟩
/-- The generic point of `𝔾_m ⊆ X`. -/
noncomputable def x₁ : Spec (.of (B k)) := ⟨(⊥ : Ideal (L k)).prod ⊤, Ideal.isPrime_ideal_prod_top⟩

/-- `0` has no generalisation in `X` but itself (`{0}` is open in `X`). -/
theorem eq_x₀ {y : Spec (.of (B k))} (hy : y ⤳ x₀ k) : y = x₀ k := by
  have hy : y.asIdeal ≤ (x₀ k).asIdeal :=
    (PrimeSpectrum.le_iff_specializes (R := B k) y (x₀ k)).2 hy
  refine PrimeSpectrum.ext (le_antisymm hy ?_)
  have h01 : ((0 : L k), (1 : Q k)) ∉ y.asIdeal := fun h => by
    have := (Ideal.mem_prod _ _).1 (hy h)
    simp at this
  have h10 : ((1 : L k), (0 : Q k)) ∈ y.asIdeal := by
    refine (y.isPrime.mem_or_mem (by
      rw [show ((1 : L k), (0 : Q k)) * (0, 1) = 0 from Prod.ext (by simp) (by simp)]
      exact y.asIdeal.zero_mem)).resolve_right
      h01
  intro b hb
  have hb2 : b.2 = 0 := by simpa [x₀] using ((Ideal.mem_prod _ _).1 hb).2
  have : b = ((1 : L k), (0 : Q k)) * b := Prod.ext (by simp) (by simp [hb2])
  rw [this]
  exact y.asIdeal.mul_mem_right _ h10

/-- `f(0)` is the origin of `𝔸¹`. -/
theorem f_x₀ : X ∈ (f k (x₀ k)).asIdeal := by
  rw [f, Spec.map_apply]
  change algebraMap k[X] (B k) X ∈ (⊤ : Ideal (L k)).prod ⊥
  refine (Ideal.mem_prod _ _).2 ⟨Submodule.mem_top, (Submodule.mem_bot _).2 ?_⟩
  change algebraMap k[X] (Q k) X = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- `f` sends the generic point of `𝔾_m` to the generic point of `𝔸¹`. -/
theorem f_x₁ : (f k (x₁ k)).asIdeal = ⊥ := by
  rw [f, Spec.map_apply, eq_bot_iff]
  intro a ha
  change algebraMap k[X] (B k) a ∈ (⊥ : Ideal (L k)).prod ⊤ at ha
  have h := (Submodule.mem_bot _).1 ((Ideal.mem_prod _ _).1 ha).1
  refine (Submodule.mem_bot _).2 (IsLocalization.injective (L k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero) ?_)
  rw [map_zero]
  exact h

/-- There is no factorisation `X → S' → S` of `f` with `X → S'` flat and `S' → S` an *immersion*.
The page does not assert this: its (i bis) asks for a monomorphism (« mon »), and `f` has such a
factorisation, with `S' = X`. The name comes from an earlier misreading, « imm. ». -/
theorem page11_not_i_bis :
    ¬ ∃ (S' : Scheme) (f'' : Spec (.of (B k)) ⟶ S') (f' : S' ⟶ Spec (.of k[X])),
      f'' ≫ f' = f k ∧ Flat f'' ∧ IsImmersion f' := by
  rintro ⟨S', g, h, hgh, hg, hh⟩
  have hf : ∀ x, h (g x) = f k x := fun x => by rw [← Scheme.Hom.comp_apply, hgh]
  have hsp : f k (x₁ k) ⤳ f k (x₀ k) := by
    refine (PrimeSpectrum.le_iff_specializes (R := k[X]) _ _).1 ?_
    change (f k (x₁ k)).asIdeal ≤ _
    rw [f_x₁]
    exact bot_le
  have hsp' : g (x₁ k) ⤳ g (x₀ k) := by
    rw [← (IsPreimmersion.isEmbedding h).isInducing.specializes_iff, hf, hf]
    exact hsp
  obtain ⟨y, hy, hgy⟩ := Flat.generalizingMap g hsp'
  rw [eq_x₀ k hy] at hgy
  have h1 := congrArg h hgy
  rw [hf, hf] at h1
  have := f_x₀ k
  rw [h1, f_x₁] at this
  exact X_ne_zero ((Submodule.mem_bot _).1 this)

/-- There is no factorisation `X → S' → S` of `f` with `X → S'` faithfully flat (flat and
surjective) and `S' → S` an *immersion*, although `f` is of finite presentation and satisfies (ii).
The page does not assert this: its (i) asks for a monomorphism (« mon »), and `f` has such a
factorisation, with `S' = X`. The name comes from an earlier misreading, « imm. ». -/
theorem page11_not_i : LocallyOfFinitePresentation (f k) ∧ Flat (pullback.fst (f k) (f k)) ∧
    ¬ ∃ (S' : Scheme) (f'' : Spec (.of (B k)) ⟶ S') (f' : S' ⟶ Spec (.of k[X])),
      f'' ≫ f' = f k ∧ Flat f'' ∧ Surjective f'' ∧ IsImmersion f' :=
  ⟨page11_lofp k, page11_ii k, fun ⟨S', f'', f', h, hfl, _, him⟩ =>
    page11_not_i_bis k ⟨S', f'', f', h, hfl, him⟩⟩

end Grothendieck.Folder91FlatFactorisation
