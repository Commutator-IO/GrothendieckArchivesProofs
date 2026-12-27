/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.GaloisTorsors
import Grothendieck.Attr

/-!
# Buffalo, topos theory: coverings are the locally constant sheaves

An étale space `E` over `X` is a covering if and only if there are open sets `U_i` covering `X` and
sets `S_i` with `U_i × E ≃ ∐_{S_i} U_i` in the category of étale spaces over `X`, which is that of
the sheaves of sets (`Etale.etaleEquivSheaf`).

## Main results

* `covering_iff_locallyConstant`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Topology

noncomputable section

universe u

namespace Buffalo.Topos.Torsor

open Buffalo.Topos Buffalo.Topos.Etale

variable {X : TopCat.{u}}

/-- An open subset `U` of `X`, as an étale space over `X`. -/
def opEt (U : Opens X) : Et X :=
  Et.mk (Subtype.val : U → X) U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- The disjoint sum of copies of `U` indexed by a discrete space `S` is the product `U × S`. -/
def sigmaHomeo (S : Type u) [TopologicalSpace S] [DiscreteTopology S] (U : Opens X) :
    (sigmaEt fun _ : S => opEt U).Tot ≃ₜ U × S where
  toFun z := (z.2, z.1)
  invFun z := ⟨z.2, z.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_id.prodMk continuous_const
  continuous_invFun := continuous_prod_of_discrete_right.2 fun s =>
    continuous_sigmaMk (σ := fun _ : S => (opEt U).Tot) (i := s)

lemma proj_snd_mem {E : Et X} {U : Opens X} (z : (opEt U ⊗ E : Et X).Tot) :
    E.proj (Et.fn (snd (opEt U) E) z) ∈ (U : Set X) := by
  rw [← proj_fst z]
  exact Subtype.property (Et.fn (fst (opEt U) E) z : U)

/-- The part of `E` over `U` is `U × E`. -/
def partHomeo (E : Et X) (U : Opens X) :
    (E.proj ⁻¹' (U : Set X) : Set E.Tot) ≃ₜ (opEt U ⊗ E : Et X).Tot where
  toFun e := pair (E := opEt U) (⟨E.proj e, e.property⟩ : U) e.val rfl
  invFun z := ⟨Et.fn (snd _ _) z, proj_snd_mem z⟩
  left_inv _ := rfl
  right_inv z := tensor_ext (Subtype.ext (proj_fst z).symm) rfl
  continuous_toFun := continuous_pullMk (projTop (opEt U)) E
    ((E.continuous_proj.comp continuous_subtypeVal).subtype_mk _) continuous_subtypeVal _
  continuous_invFun := (Et.continuous_fn _).subtype_mk _

/-- URU5jgTvjhU-26716 (7:25:16) [prop] The coverings of `X` are the locally constant objects of the
category of étale spaces over `X`, that is of `Sh(X)`: an étale space `E` over `X` is a covering if
and only if there are open sets `U_i` covering `X` and sets `S_i` with `U_i × E ≃ ∐_{S_i} U_i`. -/
@[buffalo "URU5jgTvjhU-26716"]
theorem covering_iff_locallyConstant (E : Et X) :
    IsCoveringMap E.proj ↔ ∃ (ι : Type u) (U : ι → Opens X) (S : ι → Type u),
      (∀ x : X, ∃ i, x ∈ U i) ∧
        ∀ i, Nonempty (opEt (U i) ⊗ E ≅ sigmaEt fun _ : S i => opEt (U i)) := by
  constructor
  · intro h
    choose hd U hxU hU _ H hH using h
    refine ⟨X, fun x => ⟨U x, hU x⟩, fun x => (E.proj ⁻¹' {x} : Set _), fun x => ⟨x, hxU x⟩,
      fun x => ?_⟩
    let V : Opens X := ⟨U x, hU x⟩
    let k := (partHomeo E V).symm.trans ((H x).trans (sigmaHomeo _ V).symm)
    let φ : opEt V ⊗ E ⟶ sigmaEt fun _ : (E.proj ⁻¹' {x} : Set _) => opEt V :=
      Et.homMk k k.continuous fun z => by
        obtain ⟨e, rfl⟩ := (partHomeo E V).surjective z
        change ((sigmaEt fun _ : (E.proj ⁻¹' {x} : Set _) => opEt V).proj
          ((sigmaHomeo _ V).symm (H x ((partHomeo E V).symm (partHomeo E V e))))) = _
        rw [Homeomorph.symm_apply_apply]
        exact hH x e
    have : IsIso φ := Et.isIso_of_bijective φ k.bijective
    exact ⟨asIso φ⟩
  · rintro ⟨ι, U, S, hU, φ⟩ x
    obtain ⟨i, hx⟩ := hU x
    obtain ⟨φ⟩ := φ i
    let _ : TopologicalSpace (S i) := ⊥
    have : DiscreteTopology (S i) := ⟨rfl⟩
    let k := (Et.isLocalHomeomorph_fn φ.hom).toHomeomorphOfBijective
      ((Et.isIso_iff_bijective φ.hom).1 inferInstance)
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := S i) ⟨inferInstance, U i, hx,
      (U i).isOpen, (U i).isOpen.preimage E.continuous_proj,
      (partHomeo E (U i)).trans (k.trans (sigmaHomeo (S i) (U i))), fun e => ?_⟩
    exact Et.proj_fn φ.hom (partHomeo E (U i) e)

end Buffalo.Topos.Torsor
