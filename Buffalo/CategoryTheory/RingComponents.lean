/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.NotAlgebraicTheories
import Grothendieck.Attr

/-!
# Buffalo, topos theory: rings whose spectrum has `n` connected components

“The spectrum of `A` is connected” is expressed by the axioms: `1 ≠ 0`, and an element `e` with
`e² = e` is `0` or `1`. For `n ≥ 2`, no topos represents a theory whose models in `Set` are the
rings whose spectrum has exactly `n` connected components, with all their morphisms
(`components_not_algebraic`). Indeed the idempotents would split in the category of these rings;
but the endomorphism of `k ^ n` which replaces the second coordinate by the first has the
image `k ^ (n - 1)`.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 8:58:56
-/

@[expose] public section

universe v w

open CategoryTheory hiding ConnectedComponents
open TopologicalSpace

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

noncomputable section

/-- If a space has finitely many connected components, its open and closed subsets are the unions of
connected components. -/
def clopensEquivSet (X : Type*) [TopologicalSpace X] [Finite (ConnectedComponents X)] :
    Clopens X ≃ Set (ConnectedComponents X) where
  toFun U := ConnectedComponents.mk '' U
  invFun s := ⟨ConnectedComponents.mk ⁻¹' s, by
    have h1 : ∀ s : Set (ConnectedComponents X),
        IsClosed (ConnectedComponents.mk ⁻¹' s : Set X) := fun s => by
      rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
      refine (Set.toFinite s).isClosed_biUnion fun c _ => ?_
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      exact isClosed_connectedComponent
    exact ⟨h1 s, isClosed_compl_iff.1 (h1 sᶜ)⟩⟩
  left_inv U := Clopens.ext (by
    change ConnectedComponents.mk ⁻¹' (ConnectedComponents.mk '' (U : Set X)) = U
    rw [connectedComponents_preimage_image, U.isClopen.biUnion_connectedComponent_eq])
  right_inv s := Set.image_preimage_eq s ConnectedComponents.surjective_coe

lemma card_idempotents {n : ℕ} (hn : n ≠ 0) (A : Type*) [CommRing A]
    (hA : Nat.card (ConnectedComponents (PrimeSpectrum A)) = n) :
    Nat.card {e : A // IsIdempotentElem e} = 2 ^ n := by
  have : Finite (ConnectedComponents (PrimeSpectrum A)) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; exact hn)
  have := Fintype.ofFinite (ConnectedComponents (PrimeSpectrum A))
  rw [Nat.card_congr (PrimeSpectrum.isIdempotentElemEquivClopens.toEquiv.trans
    (clopensEquivSet _)), Nat.card_eq_fintype_card, Fintype.card_set, ← hA,
    Nat.card_eq_fintype_card]

/-- The commutative rings whose spectrum has exactly `n` connected components. -/
def HasComponents (n : ℕ) : ObjectProperty CommRingCat.{v} := fun A =>
  Nat.card (ConnectedComponents (PrimeSpectrum A)) = n

lemma hasComponents_pow (n : ℕ) (k : Type v) [Field k] :
    HasComponents n (CommRingCat.of (Fin n → k)) := by
  change Nat.card (ConnectedComponents (PrimeSpectrum (Fin n → k))) = n
  have h1 : Function.Bijective (ConnectedComponents.mk : PrimeSpectrum (Fin n → k) → _) := by
    refine ⟨fun x y hxy => ?_, ConnectedComponents.surjective_coe⟩
    have := ConnectedComponents.coe_eq_coe'.1 hxy
    rwa [connectedComponent_eq_singleton, Set.mem_singleton_iff] at this
  rw [← Nat.card_eq_of_bijective _ h1,
    ← Nat.card_eq_of_bijective _ (PrimeSpectrum.sigmaToPi_bijective fun _ : Fin n => k)]
  simp

/-- PqCQM3Pcl6Q-32336 (8:58:56) [cex] For `n ≥ 2`, “the spectrum has exactly `n` connected
components” cannot be expressed by a theory represented by a topos `R`: the category of the inverse
images `R ⥤ Set` is not equivalent to that of the commutative rings with this property, with all
their morphisms, since the idempotents split in the former and not in the latter. (For `n = 1`,
the property is expressed by axioms: `Buffalo.Topos.Part04.primeSpectrum_connected_iff`.) -/
@[buffalo "PqCQM3Pcl6Q-32336"]
theorem components_not_algebraic {n : ℕ} (hn : 2 ≤ n) {R : Type w} [Category.{v} R]
    (hR : IsGiraudTopos R) :
    IsEmpty (InvIm R (Type v) ≌ (HasComponents.{v} n).FullSubcategory) := by
  classical
  refine ⟨fun e => ?_⟩
  have h1 := invIm_isIdempotentComplete hR point_isGiraudTopos.{v}
  have h2 : IsIdempotentComplete (HasComponents.{v} n).FullSubcategory :=
    (Idempotents.isIdempotentComplete_iff_of_equivalence e).1 h1
  let k : Type v := ULift.{v} ℚ
  let X : (HasComponents.{v} n).FullSubcategory := ⟨_, hasComponents_pow n k⟩
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := fun h => absurd (congrArg Fin.val h) (by simp [z, o])
  let s : Fin n → Fin n := fun j => if j = o then z else j
  have hs : ∀ j, s (s j) = s j := fun j => by
    by_cases hj : j = o <;> simp [s, hj]
  let q : (Fin n → k) →+* (Fin n → k) := RingHom.pi fun j => Pi.evalRingHom _ (s j)
  let p : X ⟶ X := ObjectProperty.homMk (CommRingCat.ofHom q)
  obtain ⟨Y, i, r, hir, hri⟩ := h2.idempotents_split X p
    (ObjectProperty.hom_ext _ (CommRingCat.hom_ext (RingHom.ext fun x => funext fun j =>
      congrArg x (hs j))))
  have h3 : ∀ y : Y.obj, r.hom (i.hom y) = y := fun y => congrArg (fun k => k.hom y) hir
  have h4 : ∀ x : Fin n → k, i.hom (r.hom x) = q x := fun x => congrArg (fun k => k.hom x) hri
  have hX := card_idempotents (by omega) X.obj X.property
  have hY := card_idempotents (by omega) Y.obj Y.property
  have : Finite {e : X.obj // IsIdempotentElem e} :=
    Nat.finite_of_card_ne_zero (by rw [hX]; positivity)
  let f : {e : Y.obj // IsIdempotentElem e} → {e : X.obj // IsIdempotentElem e} := fun e =>
    ⟨i.hom e.val, e.property.map i.hom.hom⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (by
    rw [← h3 a.val, ← h3 b.val]
    exact congrArg r.hom (congrArg Subtype.val hab))
  have hf' : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).2 ⟨hf, hY.trans hX.symm⟩
  let u : Fin n → k := Pi.single o 1
  have hu : IsIdempotentElem u := by
    change u * u = u
    rw [← Pi.single_mul, one_mul]
  obtain ⟨y, hy⟩ := hf'.2 ⟨u, hu⟩
  have hy' : i.hom y.val = u := congrArg Subtype.val hy
  have h5 : q u = u := by rw [← h4, ← hy', h3]
  have h6 := congrFun h5 o
  have h7 : q u o = 0 := by
    change u (s o) = 0
    simp [u, s, hzo]
  rw [h7] at h6
  simp [u] at h6

end

end Buffalo.Topos.Classify
