/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.AGPart06m
public import StacksFrontier.AlgebraicGeometry.LimitDescent.Faithfulness
public import StacksFrontier.AlgebraicGeometry.LimitDescentFull.Fullness
public import StacksFrontier.AlgebraicGeometry.ObjectDescent.Basic
public import StacksFrontier.Algebra.Category.Ring.FiniteSubalgebras
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic geometry, part 6: monomorphic endomorphisms

Entry `Oqhr-Gt66es-8653` of `docs/buffalo-ag/index.tex` and entry `_lTf_L0yvrU-25126` of
`docs/buffalo-groupes/index.tex`.

A monomorphism of a scheme of finite presentation over a base `S` into itself is an isomorphism
(EGA IV 17.9.6). The question is local on `S`, and the scheme, the morphism and the fact that it is
a monomorphism are defined over a finitely generated ring, the case of `AGPart06m`. It follows that
a monoid scheme of finite presentation whose left translations are monomorphisms is a group.

## Main results

* `exists_mono_stage`: a morphism which is a monomorphism in the limit is so at a finite stage.
* `isIso_of_mono_endo`: a monomorphic endomorphism of a scheme of finite presentation is an
  isomorphism.
* `exists_grpObj_of_leftCancel`: a left cancellative monoid scheme of finite presentation is a
  group.
* `exists_grpObj_of_mono_group`: a monoid scheme of finite presentation which embeds in a group is a
  group.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV, 17.9.6
* the Buffalo lectures (1973), videos `Oqhr-Gt66es` and `_lTf_L0yvrU`
-/

@[expose] public section

namespace Buffalo.AG.Part06

open CategoryTheory Limits AlgebraicGeometry Opposite

universe u

section Descent

/-- Monomorphisms descend to a finite stage of a limit. -/
theorem exists_mono_stage {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : Iᵒᵖ ⥤ Scheme.{u}) [∀ {a b : Iᵒᵖ} (t : a ⟶ b), IsAffineHom (D.map t)] (c : Cone D)
    (hc : IsLimit c) (i : I) [IsLocallyNoetherian (D.obj (op i))] {X Y : Over (D.obj (op i))}
    [CompactSpace X.left] [CompactSpace Y.left] [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] (g : X ⟶ Y) [Mono ((Over.pullback (c.π.app (op i))).map g)] :
    ∃ (j : I) (hij : i ≤ j), Mono ((Over.pullback (D.map (homOfLE hij).op)).map g) := by
  have hX : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hY : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  let W : Over (D.obj (op i)) := pullback g g
  let e : W.left ≅ pullback g.left g.left := PreservesPullback.iso (Over.forget _) g g
  have hg : LocallyOfFiniteType g.left := by
    have : LocallyOfFiniteType (g.left ≫ Y.hom) := by rwa [Over.w]
    exact locallyOfFiniteType_of_comp g.left Y.hom
  have h1 : W.hom = e.hom ≫ pullback.fst g.left g.left ≫ X.hom := by
    have : e.hom ≫ pullback.fst g.left g.left = (pullback.fst g g).left :=
      PreservesPullback.iso_hom_fst (Over.forget _) g g
    rw [reassoc_of% this, Over.w]
  have hW1 : LocallyOfFiniteType W.hom := by
    rw [h1]
    infer_instance
  have hW : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  have hW2 : CompactSpace W.left := by
    have : CompactSpace (pullback g.left g.left : Scheme.{u}) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst g.left g.left)
    exact QuasiCompact.compactSpace_of_compactSpace e.hom
  obtain ⟨j, hij, h⟩ := LimitDescent.eventually_eq_of_baseChange_eq_of_small D c hc i W X
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (pullback.fst g g) (pullback.snd g g) (by
      rw [← cancel_mono ((Over.pullback (c.π.app (op i))).map g), ← Functor.map_comp,
        ← Functor.map_comp, pullback.condition])
  refine ⟨j, hij, ?_⟩
  have : (Over.pullback (D.map (homOfLE hij).op)).IsRightAdjoint :=
    (Over.mapPullbackAdj _).isRightAdjoint
  have h2 : IsKernelPair ((Over.pullback (D.map (homOfLE hij).op)).map g) _ _ :=
    (IsPullback.of_hasPullback g g).map (Over.pullback (D.map (homOfLE hij).op))
  exact h2.mono_of_eq_fst_snd h

end Descent

section Affine

variable (R : CommRingCat.{u})

/-- The spectra of the finitely generated subrings of `R`. -/
noncomputable abbrev subringDiagram : (Finset R)ᵒᵖ ⥤ Scheme.{u} :=
  R.finiteSubalgebras.op ⋙ Scheme.Spec

/-- The cone with vertex `Spec R` on the spectra of the finitely generated subrings. -/
noncomputable abbrev subringCone : Cone (subringDiagram R) :=
  Scheme.Spec.mapCone R.finiteSubalgebrasCocone.op

/-- `Spec R` is the limit of the spectra of the finitely generated subrings. -/
noncomputable def isLimitSubringCone : IsLimit (subringCone R) :=
  isLimitOfPreserves Scheme.Spec R.finiteSubalgebrasIsColimit.op

variable {R}

/-- The case of an affine base, written as the vertex of the cone `subringCone R`. -/
theorem isIso_of_mono_endo_cone (X : Over (subringCone R).pt) [LocallyOfFinitePresentation X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom] (f : X ⟶ X) [Mono f] : IsIso f := by
  classical
  let D := subringDiagram R
  let c := subringCone R
  have hc : IsLimit c := isLimitSubringCone R
  have hft (i : (Finset R)ᵒᵖ) : Algebra.FiniteType ℤ (R.finiteSubalgebras.obj i.unop) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  have hnr (i : (Finset R)ᵒᵖ) : IsNoetherianRing (R.finiteSubalgebras.obj i.unop) :=
    Algebra.FiniteType.isNoetherianRing ℤ _
  have hn (i : (Finset R)ᵒᵖ) : IsLocallyNoetherian (D.obj i) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (R.finiteSubalgebras.obj i.unop)))
  have hqc (i : (Finset R)ᵒᵖ) : CompactSpace (D.obj i) :=
    inferInstanceAs (CompactSpace (Spec (R.finiteSubalgebras.obj i.unop)))
  have hqs (i : (Finset R)ᵒᵖ) : QuasiSeparatedSpace (D.obj i) := inferInstance
  have haff {i j : (Finset R)ᵒᵖ} (t : i ⟶ j) : IsAffineHom (D.map t) :=
    inferInstanceAs (IsAffineHom (Spec.map (R.finiteSubalgebras.map t.unop)))
  -- the scheme, then the morphism, then its injectivity are defined at a finite stage
  obtain ⟨⟨i⟩, X₀, hX₀, ⟨e⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D c hc X
    ⟨inferInstance, inferInstance, inferInstance⟩
  have := hX₀.1
  have := hX₀.2.1
  have := hX₀.2.2
  have hX₀n : IsLocallyNoetherian X₀.left := LocallyOfFiniteType.isLocallyNoetherian X₀.hom
  have : CompactSpace X₀.left := QuasiCompact.compactSpace_of_compactSpace X₀.hom
  let f' := e.inv ≫ f ≫ e.hom
  obtain ⟨j, hij, g, α, β, -, -, hg⟩ :=
    LimitDescent.exists_morphism_after_baseChange_of_small D c hc i X₀ X₀
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance f'
  let X₁ := (Over.pullback (D.map (homOfLE hij).op)).obj X₀
  have hg' : (Over.pullback (c.π.app (op j))).map g = α.hom ≫ f' ≫ β.inv := by
    rw [reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]
  have : Mono ((Over.pullback (c.π.app (op j))).map g) := by
    rw [hg']
    infer_instance
  have h1 : LocallyOfFiniteType X₁.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X₀.hom _))
  have h2 : CompactSpace X₁.left := by
    have : QuasiCompact X₁.hom := inferInstanceAs (QuasiCompact (pullback.snd X₀.hom _))
    exact QuasiCompact.compactSpace_of_compactSpace X₁.hom
  obtain ⟨k, hjk, hk⟩ := exists_mono_stage D c hc j (X := X₁) (Y := X₁) g
  let P := Over.pullback (D.map (homOfLE hjk).op)
  have h3 : LocallyOfFiniteType (P.obj X₁).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X₁.hom _))
  have h4 : CompactSpace (P.obj X₁).left := by
    have : QuasiCompact X₁.hom := inferInstanceAs (QuasiCompact (pullback.snd X₀.hom _))
    have : QuasiCompact (P.obj X₁).hom := inferInstanceAs (QuasiCompact (pullback.snd X₁.hom _))
    exact QuasiCompact.compactSpace_of_compactSpace (P.obj X₁).hom
  have h5 : IsIso (P.map g).left := by
    have : Mono (P.map g).left := inferInstance
    exact isIso_of_mono_endo_int (R := R.finiteSubalgebras.obj k) (P.obj X₁).hom (P.map g).left
      (Over.w (P.map g))
  have h6 : IsIso (P.map g) := by
    have : IsIso ((Over.forget _).map (P.map g)) := h5
    exact isIso_of_reflects_iso (P.map g) (Over.forget _)
  have h7 : IsIso ((Over.pullback (c.π.app (op j))).map g) := by
    have h8 := c.w (homOfLE hjk).op
    rw [← h8]
    exact ((NatIso.isIso_map_iff (Over.pullbackComp _ _) g).2
      (inferInstanceAs (IsIso ((Over.pullback (c.π.app (op k))).map (P.map g)))))
  have h9 : f' = α.inv ≫ (Over.pullback (c.π.app (op j))).map g ≫ β.hom := by
    rw [hg']
    simp
  have h10 : IsIso f' := by
    rw [h9]
    infer_instance
  have h11 : f = e.hom ≫ f' ≫ e.inv := by simp [f']
  rw [h11]
  infer_instance

/-- The case of an affine base. -/
theorem isIso_of_mono_endo_spec (X : Over (Spec R)) [h1 : LocallyOfFinitePresentation X.hom]
    [h2 : QuasiCompact X.hom] [h3 : QuasiSeparated X.hom] (f : X ⟶ X) [h4 : Mono f] : IsIso f :=
  @isIso_of_mono_endo_cone R X h1 h2 h3 f h4

end Affine

section General

variable {S : Scheme.{u}}

/-- Oqhr-Gt66es-8653 (2:24:13) [prop] **An endomorphism of a scheme of finite presentation over a
base `S` which is a monomorphism is an isomorphism** (EGA IV 17.9.6). -/
@[buffalo "Oqhr-Gt66es-8653"]
theorem isIso_of_mono_endo (X : Over S) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] (f : X ⟶ X) [Mono f] : IsIso f := by
  suffices h : IsIso f.left by
    have : IsIso ((Over.forget _).map f) := h
    exact isIso_of_reflects_iso f (Over.forget _)
  let 𝒰 : X.left.OpenCover := S.affineOpenCover.openCover.pullback₁ X.hom
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme.{u})
    𝒰).2 fun i ↦ ?_
  let v : Spec (S.affineOpenCover.X i) ⟶ S := S.affineOpenCover.f i
  let F := Over.pullback v
  have : F.IsRightAdjoint := (Over.mapPullbackAdj v).isRightAdjoint
  have h1 : LocallyOfFinitePresentation (F.obj X).hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd X.hom v))
  have h2 : QuasiCompact (F.obj X).hom := inferInstanceAs (QuasiCompact (pullback.snd X.hom v))
  have h3 : QuasiSeparated (F.obj X).hom := inferInstanceAs (QuasiSeparated (pullback.snd X.hom v))
  have h4 : IsIso (F.map f) := isIso_of_mono_endo_spec (F.obj X) (F.map f)
  have h5 : IsPullback (pullback.fst X.hom v) (F.map f).left f.left (pullback.fst X.hom v) := by
    refine IsPullback.of_bot (h₃₁ := v) (v₂₁ := pullback.snd X.hom v) (v₂₂ := X.hom) ?_ ?_
      (IsPullback.of_hasPullback X.hom v)
    · have h : (F.map f).left ≫ pullback.snd X.hom v = pullback.snd X.hom v := Over.w (F.map f)
      rw [h, Over.w]
      exact IsPullback.of_hasPullback X.hom v
    · exact (pullback.lift_fst _ _ _).symm
  have h6 : (F.map f).left = h5.isoPullback.hom ≫ pullback.snd f.left (𝒰.f i) :=
    h5.isoPullback_hom_snd.symm
  have h7 : IsIso (h5.isoPullback.hom ≫ pullback.snd f.left (𝒰.f i)) := by
    rw [← h6]
    exact inferInstanceAs (IsIso ((Over.forget _).map (F.map f)))
  exact IsIso.of_isIso_comp_left h5.isoPullback.hom (pullback.snd f.left (𝒰.f i))

open MonoidalCategory CartesianMonoidalCategory MonObj

variable (M : Over S) [MonObj M] [LocallyOfFinitePresentation M.hom] [QuasiCompact M.hom]
  [QuasiSeparated M.hom]

/-- Oqhr-Gt66es-8653 (2:24:13) [prop] **A monoid scheme of finite presentation over `S` whose left
translations are monomorphisms, that is with left cancellation on all points, is a group.** The map
`(x, y) ↦ (x, xy)` is a monomorphism of `M × M` into itself, so it is an isomorphism. -/
@[buffalo "Oqhr-Gt66es-8653"]
theorem exists_grpObj_of_leftCancel
    (hM : ∀ {T : Over S} (x y z : T ⟶ M), x * y = x * z → y = z) :
    ∃ g : GrpObj M, g.toMonObj = ‹MonObj M› := by
  let s : M ⊗ M ⟶ M ⊗ M := lift (fst M M) μ[M]
  have hs : ∀ {T : Over S} (z : T ⟶ M ⊗ M),
      z ≫ s = lift (z ≫ fst M M) ((z ≫ fst M M) * (z ≫ snd M M)) := fun z ↦ by
    rw [comp_lift, Hom.mul_def]
    congr 1
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have h1 : Mono s := ⟨fun {T} z w h ↦ by
    rw [hs, hs] at h
    have h2 : z ≫ fst M M = w ≫ fst M M := by simpa using congr($h ≫ fst M M)
    have h3 : (z ≫ fst M M) * (z ≫ snd M M) = (w ≫ fst M M) * (w ≫ snd M M) := by
      simpa using congr($h ≫ snd M M)
    rw [h2] at h3
    exact CartesianMonoidalCategory.hom_ext _ _ h2 (hM _ _ _ h3)⟩
  have h5 : IsIso s := by
    have : LocallyOfFinitePresentation (M ⊗ M).hom :=
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst M.hom M.hom ≫ M.hom))
    have : QuasiCompact (M ⊗ M).hom :=
      inferInstanceAs (QuasiCompact (pullback.fst M.hom M.hom ≫ M.hom))
    have : QuasiSeparated (M ⊗ M).hom :=
      inferInstanceAs (QuasiSeparated (pullback.fst M.hom M.hom ≫ M.hom))
    exact isIso_of_mono_endo (M ⊗ M) s
  let ν : M ⟶ M := lift (𝟙 M) 1 ≫ inv s ≫ snd M M
  have h6 : ∀ {T : Over S} (x : T ⟶ M), x * (x ≫ ν) = 1 := fun {T} x ↦ by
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

/-- _lTf_L0yvrU-25126 (6:58:46) [prop] **A monoid scheme of finite presentation over `S` which
embeds in a group is a group.** -/
@[buffalo "_lTf_L0yvrU-25126"]
theorem exists_grpObj_of_mono_group {G : Over S} [GrpObj G] (i : M ⟶ G) [IsMonHom i] [Mono i] :
    ∃ g : GrpObj M, g.toMonObj = ‹MonObj M› :=
  exists_grpObj_of_leftCancel M fun x y z h ↦ by
    have h4 := congr($h ≫ i)
    rw [mul_comp, mul_comp] at h4
    exact (cancel_mono i).1 (mul_left_cancel h4)

end General

end Buffalo.AG.Part06
