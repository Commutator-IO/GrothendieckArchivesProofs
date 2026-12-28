/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03b
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03 (t): local rings of products over a field

A property of local rings holds on a product `X ×_k Y` as soon as it holds for the rings `A ⊗ B`,
`Spec A` and `Spec B` running through charts of `X` and `Y`. This is used for regularity and
normality of products in the next file.

## Main results

* `stalks_pullback`: from the tensor products of charts to the product.
* `localizations_tensor`: from the product to the tensor products of charts.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u

/-- A property of commutative rings is invariant under isomorphism. -/
def RingInvariant (P : ∀ (R : Type u) [CommRing R], Prop) : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S], R ≃+* S → P R → P S

variable {P : ∀ (R : Type u) [CommRing R], Prop}

/-- The local rings of an affine open subscheme are localizations. -/
theorem stalk_iff (hP : RingInvariant P) {A : Type u} [CommRing A] {Z : Scheme.{u}}
    (j : Spec (.of A) ⟶ Z) [IsOpenImmersion j] (p : PrimeSpectrum A) :
    P (Z.presheaf.stalk (j p)) ↔ P (Localization.AtPrime p.asIdeal) := by
  let e₁ : Z.presheaf.stalk (j p) ≃+* (Spec (.of A)).presheaf.stalk p :=
    (asIso (j.stalkMap (show Spec (.of A) from p))).commRingCatIsoToRingEquiv
  let e₂ : (Spec (.of A)).presheaf.stalk (show Spec (.of A) from p) ≃+*
      Localization.AtPrime p.asIdeal := (StructureSheaf.stalkIso A p).symm.toRingEquiv
  exact ⟨hP _ _ (e₁.trans e₂), hP _ _ (e₁.trans e₂).symm⟩

variable {k : Type u} [Field k]

/-- An affine chart of a `k`-scheme: a `k`-algebra `A` with an open immersion `Spec A → X`. -/
structure Chart {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) where
  /-- The algebra. -/
  A : Type u
  /-- Its ring structure. -/
  [ring : CommRing A]
  /-- Its algebra structure. -/
  [algebra : Algebra k A]
  /-- The open immersion. -/
  i : Spec (.of A) ⟶ X
  [isOpenImmersion : IsOpenImmersion i]
  comp : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k A))

attribute [instance] Chart.ring Chart.algebra Chart.isOpenImmersion

/-- Every point of a `k`-scheme lies in a chart. -/
theorem exists_chart {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    ∃ c : Chart f, x ∈ Set.range c.i := by
  obtain ⟨R, i, hi, hx⟩ := X.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) trivial
  let φ : CommRingCat.of k ⟶ R := Spec.preimage (i ≫ f)
  let : Algebra k R := φ.hom.toAlgebra
  exact ⟨{ A := R, i := i, comp := (Spec.map_preimage (i ≫ f)).symm }, hx.1⟩

variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}

/-- The chart `Spec (A ⊗ B)` of a product. -/
noncomputable def Chart.prod (c : Chart f) (d : Chart g) :
    Spec (.of (c.A ⊗[k] d.A)) ⟶ pullback f g :=
  (pullbackSpecIso k c.A d.A).inv ≫ pullback.map _ _ f g c.i d.i (𝟙 _)
    (by rw [Category.comp_id, c.comp]) (by rw [Category.comp_id, d.comp])

instance (c : Chart f) (d : Chart g) : IsOpenImmersion (c.prod d) := by
  unfold Chart.prod
  infer_instance

theorem Chart.mem_range_prod (c : Chart f) (d : Chart g) (z : (pullback f g : Scheme.{u}))
    (h₁ : pullback.fst f g z ∈ Set.range c.i) (h₂ : pullback.snd f g z ∈ Set.range d.i) :
    z ∈ Set.range (c.prod d) := by
  have h : z ∈ Set.range (pullback.map _ _ f g c.i d.i (𝟙 _)
      (by rw [Category.comp_id, c.comp]) (by rw [Category.comp_id, d.comp])) := by
    rw [Scheme.Pullback.range_map]
    exact ⟨h₁, h₂⟩
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v, rfl⟩ := (pullbackSpecIso k c.A d.A).inv.surjective w
  exact ⟨v, rfl⟩

/-- **A property of local rings on a product, from charts.** -/
theorem stalks_pullback (hP : RingInvariant P)
    (h : ∀ (x : X) (y : Y), ∃ (c : Chart f) (d : Chart g), x ∈ Set.range c.i ∧
      y ∈ Set.range d.i ∧ ∀ (p : Ideal (c.A ⊗[k] d.A)) [p.IsPrime], P (Localization.AtPrime p))
    (z : (pullback f g : Scheme.{u})) : P ((pullback f g : Scheme.{u}).presheaf.stalk z) := by
  obtain ⟨c, d, hc, hd, H⟩ := h (pullback.fst f g z) (pullback.snd f g z)
  obtain ⟨p, rfl⟩ := c.mem_range_prod d z hc hd
  let q : PrimeSpectrum (c.A ⊗[k] d.A) := p
  exact (stalk_iff hP (c.prod d) q).2 (H q.asIdeal)

/-- Conversely, the property passes from the product to the charts. -/
theorem localizations_tensor (hP : RingInvariant P)
    (h : ∀ z : (pullback f g : Scheme.{u}), P ((pullback f g : Scheme.{u}).presheaf.stalk z))
    (c : Chart f) (d : Chart g) (p : Ideal (c.A ⊗[k] d.A)) [hp : p.IsPrime] :
    P (Localization.AtPrime p) :=
  (stalk_iff hP (c.prod d) ⟨p, hp⟩).1 (h _)

/-- The property passes from `X` to its charts. -/
theorem Chart.localizations (hP : RingInvariant P) (h : ∀ x : X, P (X.presheaf.stalk x))
    (c : Chart f) (p : Ideal c.A) [hp : p.IsPrime] : P (Localization.AtPrime p) :=
  (stalk_iff hP c.i ⟨p, hp⟩).1 (h _)

theorem ringInvariant_regular : RingInvariant.{u} fun R _ ↦ IsRegularLocalRing R :=
  fun _ _ _ _ e h ↦ @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e

theorem ringInvariant_normal : RingInvariant.{u} fun R _ ↦ IsDomain R ∧ IsIntegrallyClosed R :=
  fun _ _ _ _ e h ↦ by
    have := h.1
    have := h.2
    exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

/-- A chart of a locally noetherian scheme is noetherian. -/
theorem Chart.isNoetherianRing [IsLocallyNoetherian X] (c : Chart f) : IsNoetherianRing c.A := by
  have : IsLocallyNoetherian (Spec (.of c.A)) := isLocallyNoetherian_of_isOpenImmersion c.i
  exact (isLocallyNoetherian_Spec (R := .of c.A)).1 this

/-- A chart of a regular locally noetherian scheme is regular. -/
theorem Chart.isRegularRing [IsLocallyNoetherian X] (h : IsRegularScheme X) (c : Chart f) :
    IsRegularRing c.A := by
  have := c.isNoetherianRing
  exact isRegularRing_iff.2 fun p _ ↦ c.localizations ringInvariant_regular h p

/-- The chart `Spec A` of `Spec A`. -/
noncomputable def Chart.self (A : Type u) [CommRing A] [Algebra k A] :
    Chart (Spec.map (CommRingCat.ofHom (algebraMap k A))) where
  A := A
  i := 𝟙 _
  comp := Category.id_comp _

end Buffalo.Groupes.Part03
