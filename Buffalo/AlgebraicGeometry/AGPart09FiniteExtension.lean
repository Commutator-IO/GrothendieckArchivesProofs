/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Limit
public import StacksFrontier.AlgebraicGeometry.Gluing.IsoDescent
public import StacksFrontier.AlgebraicGeometry.ObjectDescent.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 07 and 09: finite presentation and passage to the limit

## Main results

* `Buffalo.AG.Part07.prop_24432_scheme`: a scheme of finite presentation over a filtered inductive
  limit of rings comes from one of the rings.
* `Buffalo.AG.Part09.prop_19843`: the principle of the finite extension.
* `Buffalo.AG.Part09.prop_19909`: two `k`-schemes of finite presentation which are isomorphic over
  an extension of `k` are isomorphic over a finite extension.

## Implementation notes

An extension `K` of `k` is the filtered union of its `k`-subalgebras `A` of finite type, and such an
`A` has a quotient which is a finite extension of `k` (Nullstellensatz). A property of `k`-algebras
which is stable under `A ⟶ B` and which passes to a subalgebra of finite type when it holds for `K`
is therefore true for a finite extension.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `Oqhr-Gt66es` (6:47:12) and
  `vuys5SNs2eQ` (5:30:43, 5:31:49)
* Stacks Project, tag 01ZM
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

namespace Buffalo.AG

/-- Oqhr-Gt66es-24432 (6:47:12) [prop] Let `A` be the inductive limit of a filtered system of rings
`A_i`. A scheme of finite presentation (in particular quasi-compact and quasi-separated) over `A`
comes by base change from a scheme of finite presentation over some `A_i`. -/
@[buffalo "Oqhr-Gt66es-24432"]
theorem Part07.prop_24432_scheme {I : Type u} [Category.{u} I] [IsFiltered I]
    (A : I ⥤ CommRingCat.{u}) (c : Cocone A) (hc : IsColimit c) (X : Over (Spec c.pt))
    (hX : FinitePresentation X.hom) :
    ∃ (i : I) (Y : Over (Spec (A.obj i))), FinitePresentation Y.hom ∧
      Nonempty (X ≅ (Over.pullback (Spec.map (c.ι.app i))).obj Y) := by
  have : ∀ i : Iᵒᵖ, CompactSpace ((A.op ⋙ Scheme.Spec).obj i) := fun i =>
    inferInstanceAs (CompactSpace (Spec (A.obj i.unop)))
  have : ∀ i : Iᵒᵖ, QuasiSeparatedSpace ((A.op ⋙ Scheme.Spec).obj i) := fun i =>
    inferInstanceAs (QuasiSeparatedSpace (Spec (A.obj i.unop)))
  have : ∀ {i j : Iᵒᵖ} (f : i ⟶ j), IsAffineHom ((A.op ⋙ Scheme.Spec).map f) := fun f =>
    inferInstanceAs (IsAffineHom (Spec.map (A.map f.unop)))
  obtain ⟨i, Y, hY, e⟩ := LimitFPObjectDescent.exists_model_of_finitePresentation
    (A.op ⋙ Scheme.Spec) (Scheme.Spec.mapCone c.op) (isLimitOfPreserves Scheme.Spec hc.op) X hX
  exact ⟨i.unop, Y, hY, e⟩

namespace Part09

/-- vuys5SNs2eQ-19843 (5:30:43) [prop] Principle of the finite extension. Let `P` be a property of
the `k`-algebras which is stable under base change (`P A` and `A ⟶ B` imply `P B`) and passes to
the limit: if it holds for an extension `K` of `k`, it holds for a `k`-subalgebra of finite type of
`K`. If `P` is true for some extension of `k`, it is true for a finite extension of `k`. -/
@[buffalo "vuys5SNs2eQ-19843"]
theorem prop_19843 (k : Type u) [Field k] (P : ∀ (A : Type u) [CommRing A] [Algebra k A], Prop)
    (hbc : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B],
      (A →ₐ[k] B) → P A → P B)
    (hlim : ∀ (K : Type u) [Field K] [Algebra k K], P K → ∃ A : Subalgebra k K, A.FG ∧ P A)
    (h : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), P K) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k'), Module.Finite k k' ∧ P k' := by
  obtain ⟨K, _, _, hK⟩ := h
  obtain ⟨A, hA, hPA⟩ := hlim K hK
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  exact ⟨A ⧸ m, Ideal.Quotient.field m, inferInstance,
    FieldExtensionDescent.finite_quotient_of_isMaximal k K ⟨A, hA⟩ m,
    hbc A (A ⧸ m) (Ideal.Quotient.mkₐ k m) hPA⟩

/-- The scheme over `A` deduced from a `k`-scheme `X` by the extension of scalars `k ⟶ A`. -/
noncomputable abbrev extScheme {k : Type u} [Field k] (X : Over (Spec (.of k))) (A : Type u)
    [CommRing A] [Algebra k A] : Over (Spec (.of A)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))).obj X

/-- Transitivity of the extension of scalars. -/
noncomputable def extSchemeComp {k : Type u} [Field k] (X : Over (Spec (.of k))) {A B : Type u}
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    (Over.pullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj (extScheme X A) ≅
      extScheme X B :=
  overPullbackCompIso _ _ _ (by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact φ.commutes x) X

/-- vuys5SNs2eQ-19909 (5:31:49) [prop] Two `k`-schemes of finite presentation which become
isomorphic over an extension of `k` are isomorphic over a finite extension of `k`. -/
@[buffalo "vuys5SNs2eQ-19909"]
theorem prop_19909 (k : Type u) [Field k] (X Y : Over (Spec (.of k)))
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom)
    (h : ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), Nonempty (extScheme X K ≅ extScheme Y K)) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k'), Module.Finite k k' ∧
      Nonempty (extScheme X k' ≅ extScheme Y k') := by
  refine prop_19843 k (fun A _ _ => Nonempty (extScheme X A ≅ extScheme Y A)) ?_ ?_ h
  · rintro A B _ _ _ _ φ ⟨e⟩
    exact ⟨(extSchemeComp X φ).symm ≪≫ (Over.pullback _).mapIso e ≪≫ extSchemeComp Y φ⟩
  · rintro K _ _ ⟨e⟩
    let D := FieldExtensionDescent.specDiagram k K ⋙ Over.forget _
    let c := (Over.forget _).mapCone (FieldExtensionDescent.specLimitCone k K).cone
    have hc : IsLimit c := isLimitOfPreserves _ (FieldExtensionDescent.specLimitCone k K).isLimit
    have : ∀ i, CompactSpace (D.obj i) := fun i =>
      inferInstanceAs (CompactSpace (Spec (.of (i.unop : Subalgebra k K))))
    have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i =>
      inferInstanceAs (QuasiSeparatedSpace (Spec (.of (i.unop : Subalgebra k K))))
    have : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f) := fun {i j} f => by
      change IsAffineHom (Spec.map _)
      infer_instance
    let i : (FieldExtensionDescent.FGSubalgebra k K)ᵒᵖ := op ⟨⊥, Subalgebra.fg_bot⟩
    let ι : (⊥ : Subalgebra k K) →ₐ[k] K := Subalgebra.val _
    let φ : (Over.pullback (c.π.app i)).obj (extScheme X (⊥ : Subalgebra k K)) ≅
        (Over.pullback (c.π.app i)).obj (extScheme Y (⊥ : Subalgebra k K)) :=
      extSchemeComp X ι ≪≫ e ≪≫ (extSchemeComp Y ι).symm
    obtain ⟨j, a, ⟨ψ⟩⟩ := exists_iso_after_baseChange D c hc i
      (extScheme X (⊥ : Subalgebra k K)) (extScheme Y (⊥ : Subalgebra k K))
      (LimitFPObjectDescent.finitePresentation_overPullback _ X hX)
      (LimitFPObjectDescent.finitePresentation_overPullback _ Y hY) φ
    let κ : (⊥ : Subalgebra k K) →ₐ[k] (j.unop : Subalgebra k K) := Subalgebra.inclusion bot_le
    exact ⟨j.unop.val, j.unop.property,
      ⟨(extSchemeComp X κ).symm ≪≫ ψ ≪≫ extSchemeComp Y κ⟩⟩

end Part09

end Buffalo.AG
