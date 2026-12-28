/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08FaithfullyFlatStacks
public import Buffalo.AlgebraicGeometry.AGPart08ModuleDescentStacks
public import Buffalo.AlgebraicGeometry.AGPart08QuotientDescent
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of submodules and of quotient modules

Let `g : S' ⟶ S` be faithfully flat and quasi-compact and `M` a quasi-coherent module on `S`.

## Main results

* `Buffalo.AG.Part08.prop_14094_quotient`: a quasi-coherent quotient of `M' = g^* M` comes from a
  quotient of `M` if and only if its two inverse images on `S' ×_S S'` are the same quotient.
* `Buffalo.AG.Part08.quotient_iso_of_pullback`: this quotient of `M` is unique.
* `Buffalo.AG.Part08.prop_10195_exact`: a quasi-coherent submodule of `M'` comes from a submodule of
  `M` if and only if its two inverse images on `S' ×_S S'` are the same submodule.

## Implementation notes

The quasi-coherent modules are the fibres of the pseudofunctor of the Stacks development. The
quotients of `M'` descend with their descent datum, and a submodule descends with the quotient that
it defines.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (2:49:55 and 3:54:54)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace Buffalo.AG.Part08

variable {S S' : Scheme.{u}}

/-- The module underlying an object of the fibred category of quasi-coherent modules. -/
noncomputable def toMod (M : QCohOn S) : S.Modules := M.obj

/-- The morphism of modules underlying a morphism of quasi-coherent modules. -/
noncomputable def toModHom {M N : QCohOn S} (f : M ⟶ N) : toMod M ⟶ toMod N := f.hom

/-- The object of the fibred category defined by a quasi-coherent module. -/
noncomputable def ofMod (M : S.Modules) (h : M.IsQuasicoherent) : QCohOn S := ⟨M, h⟩

/-- The morphism of the fibred category defined by a morphism of modules. -/
noncomputable def ofModHom {M N : QCohOn S} (f : toMod M ⟶ toMod N) : M ⟶ N := ⟨f⟩

theorem isQuasicoherent_toMod (M : QCohOn S) : (toMod M).IsQuasicoherent := M.property

theorem toModHom_injective {M N : QCohOn S} {f f' : M ⟶ N} (h : toModHom f = toModHom f') :
    f = f' := InducedCategory.Hom.ext h

theorem toModHom_ofModHom {M N : QCohOn S} (f : toMod M ⟶ toMod N) :
    toModHom (ofModHom f) = f := rfl

theorem toModHom_comp {M N P : QCohOn S} (f : M ⟶ N) (f' : N ⟶ P) :
    toModHom (f ≫ f') = toModHom f ≫ toModHom f' := rfl

theorem toModHom_id (M : QCohOn S) : toModHom (𝟙 M) = 𝟙 (toMod M) := rfl

theorem toMod_pullback {Y : Scheme.{u}} (p : Y ⟶ S) (M : QCohOn S) :
    toMod ((qcohPullback p).obj M) = (Scheme.Modules.pullback p).obj (toMod M) := rfl

theorem toModHom_pullback {Y : Scheme.{u}} (p : Y ⟶ S) {M N : QCohOn S} (f : M ⟶ N) :
    toModHom ((qcohPullback p).map f) = (Scheme.Modules.pullback p).map (toModHom f) := rfl

theorem epi_of_epi_toModHom {M N : QCohOn S} (f : M ⟶ N) (h : Epi (toModHom f)) : Epi f :=
  ⟨fun _ _ hab => toModHom_injective (h.left_cancellation _ _ (congrArg toModHom hab))⟩

theorem epi_pullback {Y : Scheme.{u}} (p : Y ⟶ S) {M N : S.Modules} (f : M ⟶ N) (h : Epi f) :
    Epi ((Scheme.Modules.pullback p).map f) := by
  have : (Scheme.Modules.pullback p).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).isLeftAdjoint
  exact inferInstanceAs (Epi ((Scheme.Modules.pullback p).map f))

variable (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g]

/-- The canonical isomorphism between the two inverse images of `g^* M` on `S' ×_S S'`. -/
noncomputable abbrev canonicalIsoPullback (M : QCohOn S) :
    (qcohPullback (pullback.fst g g)).obj ((qcohPullback g).obj M) ⟶
      (qcohPullback (pullback.snd g g)).obj ((qcohPullback g).obj M) :=
  canonicalIso (F := qcohPseudofunctor.{u}) g M (pullback.fst g g ≫ g) (pullback.fst g g)
    (pullback.snd g g) rfl pullback.condition.symm

/-- A quasi-coherent quotient `Q'` of `g^* M` comes from a quotient of `M` if the canonical
isomorphism of the inverse images of `g^* M` on `S' ×_S S'` passes to `Q'`. -/
theorem exists_descended_module (M : QCohOn S) {Q' : QCohOn S'} (π : (qcohPullback g).obj M ⟶ Q')
    (hπ : Epi (toModHom π)) (φ : (qcohPullback (pullback.fst g g)).obj Q' ⟶
      (qcohPullback (pullback.snd g g)).obj Q')
    (hφ : (qcohPullback (pullback.fst g g)).map π ≫ φ =
      canonicalIsoPullback g M ≫ (qcohPullback (pullback.snd g g)).map π) :
    ∃ (Q : QCohOn S) (a : M ⟶ Q) (e : (qcohPullback g).obj Q ≅ Q'),
      Epi (toModHom a) ∧ (qcohPullback g).map a ≫ e.hom = π := by
  have := thm_7970_scheme g
  obtain ⟨Q, a, e, h⟩ := exists_descended_quotient (F := qcohPseudofunctor.{u}) g M π
    (fun p => epi_of_epi_toModHom _ (epi_pullback p _ hπ)) (fun Y q p₁ p₂ h₁ h₂ => by
      let k : Y ⟶ pullback g g := pullback.lift p₁ p₂ (h₁.trans h₂.symm)
      have hk₁ : k ≫ pullback.fst g g = p₁ := pullback.lift_fst _ _ _
      have hk₂ : k ≫ pullback.snd g g = p₂ := pullback.lift_snd _ _ _
      refine ⟨pullHom φ k p₁ p₂ hk₁ hk₂, ?_⟩
      refine (pullHom_comm (F := qcohPseudofunctor.{u}) _ φ π π hφ k p₁ p₂ hk₁ hk₂).trans ?_
      refine congrArg (· ≫ _) ?_
      exact ((descentFunctor g).obj M).pullHom_hom k (pullback.fst g g ≫ g) q
        (by rw [← Category.assoc, hk₁, h₁]) (i₁ := ⟨⟩) (i₂ := ⟨⟩)
        (pullback.fst g g) (pullback.snd g g) rfl pullback.condition.symm p₁ p₂ hk₁ hk₂)
  refine ⟨Q, a, e, ?_, h⟩
  have hM := isQuasicoherent_toMod M
  have hQ := isQuasicoherent_toMod Q
  have hc : (cokernel (toModHom a)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_cokernel (toModHom a) hM hQ
  refine Preadditive.epi_of_cokernel_zero (eq_zero_of_pullback_map_eq_zero g _ ?_)
  let u : (Scheme.Modules.pullback g).obj (toMod Q) ⟶ toMod Q' := toModHom e.hom
  let v : toMod Q' ⟶ (Scheme.Modules.pullback g).obj (toMod Q) := toModHom e.inv
  let w : (Scheme.Modules.pullback g).obj (toMod M) ⟶ toMod Q' := toModHom π
  have hw : Epi w := hπ
  have h₁ : (Scheme.Modules.pullback g).map (toModHom a) ≫ u = w := congrArg toModHom h
  have h₂ : u ≫ v = 𝟙 _ := congrArg toModHom e.hom_inv_id
  have h₃ : (Scheme.Modules.pullback g).map (toModHom a) = w ≫ v := by
    rw [← h₁, Category.assoc, h₂, Category.comp_id]
  have h₄ : v ≫ u = 𝟙 _ := congrArg toModHom e.inv_hom_id
  have h₅ : IsIso v := ⟨u, h₄, h₂⟩
  have h₆ : Epi ((Scheme.Modules.pullback g).map (toModHom a)) := by
    rw [h₃]
    exact epi_comp _ _
  rw [← cancel_epi ((Scheme.Modules.pullback g).map (toModHom a)), ← Functor.map_comp,
    cokernel.condition, Functor.map_zero, comp_zero]

omit [Flat g] [Surjective g] [QuasiCompact g] in
/-- The canonical isomorphisms are compatible with the inverse images of a morphism `M ⟶ N`. -/
theorem canonicalIsoPullback_natural {M N : QCohOn S} (f : M ⟶ N) :
    (qcohPullback (pullback.fst g g)).map ((qcohPullback g).map f) ≫ canonicalIsoPullback g N =
      canonicalIsoPullback g M ≫
        (qcohPullback (pullback.snd g g)).map ((qcohPullback g).map f) :=
  ((descentFunctor g).map f).comm (i₁ := ⟨⟩) (i₂ := ⟨⟩) (pullback.fst g g ≫ g) (pullback.fst g g)
    (pullback.snd g g) rfl pullback.condition.symm

omit [Flat g] [Surjective g] [QuasiCompact g] in
theorem isIso_canonicalIsoPullback (M : QCohOn S) : IsIso (canonicalIsoPullback g M) :=
  (((descentFunctor g).obj M).iso (i₁ := ⟨⟩) (i₂ := ⟨⟩) (pullback.fst g g ≫ g) (pullback.fst g g)
    (pullback.snd g g) rfl pullback.condition.symm).isIso_hom

/-- vuys5SNs2eQ-14094 (3:54:54) [prop] (quotients) Let `g : S' ⟶ S` be faithfully flat and
quasi-compact, `M` a quasi-coherent module on `S` and `Q'` a quasi-coherent quotient of
`M' = g^* M`. Then `Q'` is the inverse image of a quotient of `M` if and only if the two inverse
images of `Q'` on `S' ×_S S'` are isomorphic as quotients of `M''`. -/
@[buffalo "vuys5SNs2eQ-14094"]
theorem prop_14094_quotient (M : QCohOn S) {Q' : QCohOn S'} (π : (qcohPullback g).obj M ⟶ Q')
    (hπ : Epi (toModHom π)) :
    (∃ (Q : QCohOn S) (a : M ⟶ Q) (e : (qcohPullback g).obj Q ≅ Q'),
      Epi (toModHom a) ∧ (qcohPullback g).map a ≫ e.hom = π) ↔
    ∃ φ : (qcohPullback (pullback.fst g g)).obj Q' ≅ (qcohPullback (pullback.snd g g)).obj Q',
      (qcohPullback (pullback.fst g g)).map π ≫ φ.hom =
        canonicalIsoPullback g M ≫ (qcohPullback (pullback.snd g g)).map π := by
  constructor
  · rintro ⟨Q, a, e, -, h⟩
    have := isIso_canonicalIsoPullback g Q
    have h' : π ≫ e.inv = (qcohPullback g).map a := by
      rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]
    refine ⟨(qcohPullback (pullback.fst g g)).mapIso e.symm ≪≫ asIso (canonicalIsoPullback g Q) ≪≫
      (qcohPullback (pullback.snd g g)).mapIso e, ?_⟩
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, h', ← Category.assoc, canonicalIsoPullback_natural,
      Category.assoc, ← Functor.map_comp, h]
  · rintro ⟨φ, hφ⟩
    exact exists_descended_module g M π hπ φ.hom hφ

omit [QuasiCompact g] in
/-- The quotient of `M` in `prop_14094_quotient` is unique: two quasi-coherent quotients of `M`
with the same inverse image on `S'` are the same quotient. -/
theorem quotient_iso_of_pullback {M Q₁ Q₂ : S.Modules} [M.IsQuasicoherent] [Q₁.IsQuasicoherent]
    [Q₂.IsQuasicoherent] (a₁ : M ⟶ Q₁) (a₂ : M ⟶ Q₂) [Epi a₁] [Epi a₂]
    (e : (Scheme.Modules.pullback g).obj Q₁ ≅ (Scheme.Modules.pullback g).obj Q₂)
    (he : (Scheme.Modules.pullback g).map a₁ ≫ e.hom = (Scheme.Modules.pullback g).map a₂) :
    ∃ k : Q₁ ≅ Q₂, a₁ ≫ k.hom = a₂ := by
  have key {P₁ P₂ : S.Modules} [P₁.IsQuasicoherent] [P₂.IsQuasicoherent] (b₁ : M ⟶ P₁)
      (b₂ : M ⟶ P₂) [Epi b₁] (l : (Scheme.Modules.pullback g).obj P₁ ⟶
        (Scheme.Modules.pullback g).obj P₂)
      (hl : (Scheme.Modules.pullback g).map b₁ ≫ l = (Scheme.Modules.pullback g).map b₂) :
      ∃ k, b₁ ≫ k = b₂ := by
    have hk : (kernel b₁).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_kernel b₁ ‹_› ‹_›
    have h : kernel.ι b₁ ≫ b₂ = 0 := by
      refine eq_zero_of_pullback_map_eq_zero g _ ?_
      rw [Functor.map_comp, ← hl, ← Category.assoc, ← Functor.map_comp, kernel.condition,
        Functor.map_zero, zero_comp]
    exact ⟨Abelian.epiDesc b₁ b₂ h, Abelian.comp_epiDesc b₁ b₂ h⟩
  obtain ⟨k, hk⟩ := key a₁ a₂ e.hom he
  obtain ⟨l, hl⟩ := key a₂ a₁ e.inv (by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id])
  refine ⟨⟨k, l, ?_, ?_⟩, hk⟩
  · rw [← cancel_epi a₁, reassoc_of% hk, hl, Category.comp_id]
  · rw [← cancel_epi a₂, reassoc_of% hl, hk, Category.comp_id]

/-- vuys5SNs2eQ-10195 (2:49:55) [prop] (second assertion) Let `g : S' ⟶ S` be faithfully flat and
quasi-compact, `M` a quasi-coherent module on `S` and `N'` a quasi-coherent submodule of
`M' = g^* M`. Then `N'` is the inverse image of a submodule of `M` if and only if its two inverse
images on `S' ×_S S'` are the same submodule of `M''`. -/
@[buffalo "vuys5SNs2eQ-10195"]
theorem prop_10195_exact (M : QCohOn S) {N' : QCohOn S'} (i : N' ⟶ (qcohPullback g).obj M)
    (hi : Mono (toModHom i)) :
    (∃ (N : QCohOn S) (j : N ⟶ M) (e : (qcohPullback g).obj N ≅ N'),
      Mono (toModHom j) ∧ e.hom ≫ i = (qcohPullback g).map j) ↔
    ∃ φ : (qcohPullback (pullback.fst g g)).obj N' ≅ (qcohPullback (pullback.snd g g)).obj N',
      φ.hom ≫ (qcohPullback (pullback.snd g g)).map i =
        (qcohPullback (pullback.fst g g)).map i ≫ canonicalIsoPullback g M := by
  constructor
  · rintro ⟨N, j, e, -, h⟩
    have := isIso_canonicalIsoPullback g N
    have h' : i = e.inv ≫ (qcohPullback g).map j := by rw [← h, e.inv_hom_id_assoc]
    refine ⟨(qcohPullback (pullback.fst g g)).mapIso e.symm ≪≫ asIso (canonicalIsoPullback g N) ≪≫
      (qcohPullback (pullback.snd g g)).mapIso e, ?_⟩
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Category.assoc]
    rw [← Functor.map_comp, h, h', Functor.map_comp, Category.assoc, canonicalIsoPullback_natural]
  · rintro ⟨φ, hφ⟩
    have hN' := isQuasicoherent_toMod N'
    have hM := isQuasicoherent_toMod M
    have hM' := isQuasicoherent_toMod ((qcohPullback g).obj M)
    let Q' : QCohOn S' := ofMod (cokernel (toModHom i))
      ((SheafOfModules.isQuasicoherent S'.ringCatSheaf).prop_cokernel (toModHom i) hN' hM')
    let π : (qcohPullback g).obj M ⟶ Q' := ofModHom (N := Q') (cokernel.π (toModHom i))
    have hπ : Epi (toModHom π) := inferInstanceAs (Epi (cokernel.π (toModHom i)))
    let P₁ := Scheme.Modules.pullback (pullback.fst g g)
    let P₂ := Scheme.Modules.pullback (pullback.snd g g)
    let G := Scheme.Modules.pullback g
    let i₀ : toMod N' ⟶ G.obj (toMod M) := toModHom i
    let π₀ : G.obj (toMod M) ⟶ toMod Q' := toModHom π
    let c : P₁.obj (G.obj (toMod M)) ⟶ P₂.obj (G.obj (toMod M)) :=
      toModHom (canonicalIsoPullback g M)
    let f : P₁.obj (toMod N') ⟶ P₂.obj (toMod N') := toModHom φ.hom
    have hi₀ : Mono i₀ := hi
    have hiπ : i₀ ≫ π₀ = 0 := cokernel.condition (toModHom i)
    have hP₁ : PreservesColimitsOfSize.{0, 0} P₁ :=
      (Scheme.Modules.pullbackPushforwardAdjunction
        (pullback.fst g g)).leftAdjoint_preservesColimits
    have hlim := CokernelCofork.mapIsColimit _ (cokernelIsCokernel i₀) P₁
    have hw : P₁.map i₀ ≫ c ≫ P₂.map π₀ = 0 := by
      have h₁ : f ≫ P₂.map i₀ = P₁.map i₀ ≫ c := congrArg toModHom hφ
      rw [← Category.assoc, ← h₁, Category.assoc, ← Functor.map_comp, hiπ, Functor.map_zero,
        comp_zero]
    obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hlim _ hw
    have hψ : P₁.map π₀ ≫ ψ = c ≫ P₂.map π₀ := hψ
    obtain ⟨Q, a, e, -, hae⟩ := exists_descended_module g M π hπ (ofModHom ψ)
      (toModHom_injective hψ)
    have hQ := isQuasicoherent_toMod Q
    have hG : PreservesFiniteLimits G := (prop_6217_scheme g).1.1
    let u : G.obj (toMod Q) ⟶ toMod Q' := toModHom e.hom
    let v : toMod Q' ⟶ G.obj (toMod Q) := toModHom e.inv
    have hae : G.map (toModHom a) ≫ u = π₀ := congrArg toModHom hae
    have he : u ≫ v = 𝟙 _ := congrArg toModHom e.hom_inv_id
    let N : QCohOn S := ofMod (kernel (toModHom a))
      ((SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_kernel (toModHom a) hM hQ)
    let j : N ⟶ M := ofModHom (M := N) (kernel.ι (toModHom a))
    let j₀ : G.obj (toMod N) ⟶ G.obj (toMod M) := G.map (toModHom j)
    have hj : Mono (toModHom j) := inferInstanceAs (Mono (kernel.ι (toModHom a)))
    have hja : toModHom j ≫ toModHom a = 0 := kernel.condition (toModHom a)
    have hGj : Mono j₀ := inferInstanceAs (Mono (G.map (toModHom j)))
    have h₀ : j₀ ≫ G.map (toModHom a) = 0 :=
      (G.map_comp _ _).symm.trans ((congrArg G.map hja).trans (G.map_zero _ _))
    have h₁ : j₀ ≫ cokernel.π i₀ = 0 := by
      change j₀ ≫ π₀ = 0
      rw [← hae, ← Category.assoc, h₀, zero_comp]
    have h₂ : i₀ ≫ G.map (toModHom a) = 0 := by
      have h₃ : G.map (toModHom a) = π₀ ≫ v := by
        rw [← hae, Category.assoc, he, Category.comp_id]
      rw [h₃, ← Category.assoc, hiπ, zero_comp]
    have hker := KernelFork.mapIsLimit _ (kernelIsKernel (toModHom a)) G
    obtain ⟨l₀, hl₀⟩ := KernelFork.IsLimit.lift' hker _ h₂
    let l : toMod N' ⟶ G.obj (toMod N) := l₀
    have hl : l ≫ j₀ = i₀ := hl₀
    let k : G.obj (toMod N) ⟶ toMod N' := Abelian.monoLift i₀ j₀ h₁
    have hk : k ≫ i₀ = j₀ := Abelian.monoLift_comp _ _ h₁
    have hkl : k ≫ l = 𝟙 (G.obj (toMod N)) := by
      refine (cancel_mono j₀).1 ?_
      rw [Category.assoc, hl, hk, Category.id_comp]
    have hlk : l ≫ k = 𝟙 (toMod N') := by
      refine (cancel_mono i₀).1 ?_
      rw [Category.assoc, hk, hl, Category.id_comp]
    exact ⟨N, j, ⟨ofModHom k, ofModHom l, toModHom_injective hkl, toModHom_injective hlk⟩, hj,
      toModHom_injective hk⟩

end Buffalo.AG.Part08
