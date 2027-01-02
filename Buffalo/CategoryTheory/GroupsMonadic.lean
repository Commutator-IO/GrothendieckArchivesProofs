/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Monad.Monadicity
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Buffalo.CategoryTheory.TheoryExamples
import Grothendieck.Attr

/-!
# Buffalo, topos theory: groups are monadic over sets

We prove, by Beck's theorem (Mathlib), that the forgetful functor from groups to sets is monadic.
As the category of groups is a reflective full subcategory of that of monoids which is not stable
under submonoids, this gives an example of a reflective full subcategory, monadic over sets, which
is not a Birkhoff subcategory: entry 4gynb9uTEE4-25649 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 7:07:29
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

section Split

variable {M N : Type u} [Group M] [Group N] (f g : M →* N) {Z : Type u} (e : N → Z) (s : Z → N)
  (t : N → M) (hfg : ∀ x, e (f x) = e (g x)) (hg : ∀ y, g (t y) = y) (hf : ∀ y, f (t y) = s (e y))

include hfg hg hf in
theorem split_mul (x y : N) : e (x * y) = e (s (e x) * s (e y)) := by
  have h := hfg (t x * t y)
  rw [map_mul, map_mul, hf, hf, hg, hg] at h
  exact h.symm

/-- The kernel of the coequalizer of a split pair of homomorphisms of groups. -/
def splitKer : Subgroup N where
  carrier := {x | e x = e 1}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change e (x * y) = e 1
    change e x = e 1 at hx
    change e y = e 1 at hy
    rw [split_mul f g e s t hfg hg hf, hx, hy, ← split_mul f g e s t hfg hg hf, mul_one]
  inv_mem' {x} hx := by
    change e x⁻¹ = e 1
    change e x = e 1 at hx
    have h := split_mul f g e s t hfg hg hf x x⁻¹
    rw [hx, ← split_mul f g e s t hfg hg hf, mul_inv_cancel, one_mul] at h
    exact h.symm

theorem mem_splitKer {x : N} : x ∈ splitKer f g e s t hfg hg hf ↔ e x = e 1 := Iff.rfl

instance : (splitKer f g e s t hfg hg hf).Normal where
  conj_mem x hx y := by
    rw [mem_splitKer] at hx ⊢
    rw [split_mul f g e s t hfg hg hf, split_mul f g e s t hfg hg hf y, hx,
      ← split_mul f g e s t hfg hg hf y, ← split_mul f g e s t hfg hg hf, mul_one, mul_inv_cancel]

theorem splitKer_eq {x y : N} (h : (x : N ⧸ splitKer f g e s t hfg hg hf) = y) : e x = e y := by
  have h' : e (x⁻¹ * y) = e 1 := QuotientGroup.eq.1 h
  have := split_mul f g e s t hfg hg hf x (x⁻¹ * y)
  rw [h', ← split_mul f g e s t hfg hg hf, mul_one, mul_inv_cancel_left] at this
  exact this.symm

theorem splitKer_condition (x : M) : (f x : N ⧸ splitKer f g e s t hfg hg hf) = g x := by
  have h : e ((f x)⁻¹ * g x) = e 1 := by
    rw [split_mul f g e s t hfg hg hf, ← hfg x, ← split_mul f g e s t hfg hg hf, inv_mul_cancel]
  exact QuotientGroup.eq.2 h

end Split

/-- The forgetful functor from groups to sets is monadic. -/
theorem forget_grp_monadic : Nonempty (MonadicRightAdjoint (forget GrpCat.{u})) := by
  have key {M N : GrpCat.{u}} (f g : M ⟶ N) [(forget GrpCat.{u}).IsSplitPair f g] :
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) (forget GrpCat.{u}) := by
    have hs : HasSplitCoequalizer ((forget GrpCat.{u}).map f) ((forget GrpCat.{u}).map g) :=
      inferInstance
    obtain ⟨Z, e, ⟨σ⟩⟩ := hs.splittable
    have hfg (x : M) : e (f.hom x) = e (g.hom x) := ConcreteCategory.congr_hom σ.condition x
    have hg (y : N) : g.hom (σ.leftSection y) = y :=
      ConcreteCategory.congr_hom σ.leftSection_bottom y
    have hf (y : N) : f.hom (σ.leftSection y) = σ.rightSection (e y) :=
      ConcreteCategory.congr_hom σ.leftSection_top y
    let K := splitKer f.hom g.hom e σ.rightSection σ.leftSection hfg hg hf
    let Q : GrpCat.{u} := GrpCat.of (N ⧸ K)
    let π : N ⟶ Q := GrpCat.ofHom (QuotientGroup.mk' K)
    have w : f ≫ π = g ≫ π := by
      ext x
      exact splitKer_condition f.hom g.hom e σ.rightSection σ.leftSection hfg hg hf x
    have hker (c : Cofork f g) : K ≤ c.π.hom.ker := fun x hx => by
      have h (y : N) : c.π.hom y = c.π.hom (σ.rightSection (e y)) := by
        have := ConcreteCategory.congr_hom c.condition (σ.leftSection y)
        change c.π.hom (f.hom _) = c.π.hom (g.hom _) at this
        rw [hf, hg] at this
        exact this.symm
      have hx' : e x = e 1 := hx
      rw [MonoidHom.mem_ker, h, hx', ← h, map_one]
    have hc : IsColimit (Cofork.ofπ π w) := by
      refine Cofork.IsColimit.mk _ (fun c => GrpCat.ofHom (QuotientGroup.lift K c.π.hom (hker c)))
        (fun c => ?_) (fun c m hm => ?_)
      · ext x
        rfl
      · ext x
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K x
        exact ConcreteCategory.congr_hom hm x
    let r : (N ⧸ K) → N := fun q => Quotient.liftOn' q (fun x => σ.rightSection (e x))
      (fun x y h => congrArg _ (splitKer_eq f.hom g.hom e σ.rightSection σ.leftSection hfg hg hf
        (Quotient.sound' h)))
    let σ' : IsSplitCoequalizer ((forget GrpCat.{u}).map f) ((forget GrpCat.{u}).map g)
        ((forget GrpCat.{u}).map π) :=
      { rightSection := ↾r
        leftSection := σ.leftSection
        condition := by rw [← Functor.map_comp, w, Functor.map_comp]
        rightSection_π := by
          ext q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
          have := splitKer_condition f.hom g.hom e σ.rightSection σ.leftSection hfg hg hf
            (σ.leftSection x)
          rw [hf, hg] at this
          exact this
        leftSection_bottom := σ.leftSection_bottom
        leftSection_top := σ.leftSection_top }
    have : PreservesColimit (parallelPair f g) (forget GrpCat.{u}) :=
      preservesColimit_of_preserves_colimit_cocone hc
        ((isColimitMapCoconeCoforkEquiv (forget GrpCat.{u}) w).symm σ'.isCoequalizer)
    exact ⟨⟨_, hc⟩, this⟩
  have h₁ : Monad.HasCoequalizerOfIsSplitPair (forget GrpCat.{u}) := ⟨fun f g _ => (key f g).1⟩
  have h₂ : Monad.PreservesColimitOfIsSplitPair (forget GrpCat.{u}) :=
    ⟨fun f g _ => (key f g).2⟩
  exact ⟨Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms GrpCat.adj⟩

/-- 4gynb9uTEE4-25649 (7:07:29) [prop] The category of groups is a reflective full subcategory of
the category of monoids (the reflection is the enveloping group), whose forgetful functor to sets
is monadic, but it is not a Birkhoff subcategory of that of monoids: it is not stable under
submonoids (`ℕ ⊂ ℤ`). -/
@[buffalo "4gynb9uTEE4-25649"]
theorem groups_reflective_monadic_not_birkhoff :
    (forget₂ GrpCat.{0} MonCat.{0}).Full ∧ (forget₂ GrpCat.{0} MonCat.{0}).Faithful ∧
    (forget₂ GrpCat.{0} MonCat.{0}).IsRightAdjoint ∧
    Nonempty (MonadicRightAdjoint (forget₂ GrpCat.{0} MonCat.{0} ⋙ forget MonCat.{0})) ∧
    ∃ (G : GrpCat.{0}) (N : MonCat.{0}) (j : N ⟶ (forget₂ GrpCat.{0} MonCat.{0}).obj G),
      Function.Injective j ∧ ¬ (forget₂ GrpCat.{0} MonCat.{0}).essImage N := by
  refine ⟨inferInstance, inferInstance, ⟨_, ⟨envelopingGroupAdj⟩⟩, forget_grp_monadic,
    GrpCat.of (Multiplicative ℤ), MonCat.of (Multiplicative ℕ),
    MonCat.ofHom (Y := Multiplicative ℤ)
      (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)), ?_, ?_⟩
  · intro a b h
    exact Int.ofNat_injective h
  · rintro ⟨G, ⟨e⟩⟩
    let p : (G : Type) →* Multiplicative ℕ := e.hom.hom
    let q : Multiplicative ℕ →* (G : Type) := e.inv.hom
    have h₁ (x : Multiplicative ℕ) : p (q x) = x := ConcreteCategory.congr_hom e.inv_hom_id x
    have h₂ : p (q (.ofAdd 1)) * p (q (.ofAdd 1))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    rw [h₁] at h₂
    have h₃ : 1 + (p (q (.ofAdd 1))⁻¹).toAdd = 0 := congrArg Multiplicative.toAdd h₂
    omega

end

end Buffalo.Topos.Envelope
