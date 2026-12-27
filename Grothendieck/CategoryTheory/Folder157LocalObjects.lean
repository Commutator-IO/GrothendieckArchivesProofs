/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Tactic.TFAE
import Grothendieck.Attr

/-!
# Folder 157-2, chapter V: Proposition 1 of p. 38

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

Page 37 sets up « quelques rappels catégoriques »: an adjunction `φ ⊣ ψ`, `φ : C → C'`, with
`ψ` fully faithful (`φ` « un foncteur localisation »), and `W = W_φ` the arrows of `C` that `φ`
sends to isomorphisms. **Proposition 1** (p. 38): for `K ∈ C`, the following are equivalent:

* (i) `X ↦ Hom_C(X, K)` sends the arrows of `W` to bijections;
* (i') the same for the adjunction arrows `X → ψφX`;
* (i'') the same for the adjunction arrow `K → ψφK`;
* (i''') (margin) `K → ψφK` has a retraction (« NB Celle-ci sera même un iso »);
* (ii) `K` is in the essential image of `ψ`;
* (ii') `K → ψφK` is an isomorphism;
* (ii'') `Hom_C(X, K) → Hom_C'(φX, φK)` is bijective for every `X`.

This is `prop1` (with `List.TFAE`), and `prop1_retraction` for the NB of the margin.

**Corollaire** (pp. 40–41): for `H : Cᵒᵖ → Ens`, `H' : C'ᵒᵖ → Ens` with `H ≅ H' ∘ φ`, `H` is
representable iff `H'` is; then the object `K` representing `H` satisfies the conditions of the
Proposition, and `K' ≅ φ K`, `K ≅ ψ K'` (`cor_isRepresentable_iff`, `cor_repr`). The two
categories are taken with the same universe of morphisms, so that `H` and `H'` take values in
the same `Type`.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Functor

universe v v' u u'

section Prop1

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {φ : C ⥤ C'}
  {ψ : C' ⥤ C} (adj : φ ⊣ ψ) [ψ.Full] [ψ.Faithful]

omit [ψ.Faithful] in
/-- Two maps out of `ψφK` into an object of the image of `ψ` agreeing after the adjunction
arrow `K → ψφK` are equal. -/
lemma unit_comp_cancel {K : C} {Y : C'} {a b : ψ.obj (φ.obj K) ⟶ ψ.obj Y}
    (h : adj.unit.app K ≫ a = adj.unit.app K ≫ b) : a = b := by
  obtain ⟨a', rfl⟩ := ψ.map_surjective a
  obtain ⟨b', rfl⟩ := ψ.map_surjective b
  have h' : adj.homEquiv K Y a' = adj.homEquiv K Y b' := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact h
  rw [(adj.homEquiv K Y).injective h']

omit [ψ.Faithful] in
include adj in
/-- The NB of the margin of p. 38: a retraction of `K → ψφK` is an inverse of it. -/
@[montpellier "157-2, 38"]
theorem prop1_retraction {K : C} {r : ψ.obj (φ.obj K) ⟶ K} (hr : adj.unit.app K ≫ r = 𝟙 K) :
    r ≫ adj.unit.app K = 𝟙 _ :=
  unit_comp_cancel adj (by rw [reassoc_of% hr]; simp)

/-- **Proposition 1** (p. 38). -/
@[montpellier "157-2, 38"]
theorem prop1 (K : C) : List.TFAE
    [∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (φ.map f) → Function.Bijective fun g : Y ⟶ K => f ≫ g,
     ∀ X : C, Function.Bijective fun g : ψ.obj (φ.obj X) ⟶ K => adj.unit.app X ≫ g,
     Function.Bijective fun g : ψ.obj (φ.obj K) ⟶ K => adj.unit.app K ≫ g,
     ∃ r : ψ.obj (φ.obj K) ⟶ K, adj.unit.app K ≫ r = 𝟙 K,
     ψ.essImage K,
     IsIso (adj.unit.app K),
     ∀ X : C, Function.Bijective fun g : X ⟶ K => φ.map g] := by
  tfae_have 5 ↔ 6 := (adj.isIso_unit_app_iff_mem_essImage).symm
  tfae_have 6 → 1 := by
    intro hK X Y f hf
    have e : ∀ {Z : C} (g : Z ⟶ K),
        g = adj.homEquiv Z (φ.obj K) (φ.map g) ≫ inv (adj.unit.app K) := by
      intro Z g
      rw [Adjunction.homEquiv_unit]
      simp
    constructor
    · intro g g' hgg
      have h1 : φ.map g = φ.map g' := by
        have := congrArg φ.map hgg
        rw [φ.map_comp, φ.map_comp] at this
        exact (cancel_epi _).1 this
      rw [e g, e g', h1]
    · intro g
      refine ⟨adj.homEquiv Y (φ.obj K) (inv (φ.map f) ≫ φ.map g) ≫ inv (adj.unit.app K), ?_⟩
      change f ≫ _ = g
      rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left, IsIso.hom_inv_id_assoc]
      exact (e g).symm
  tfae_have 1 → 2 := fun h X => h (adj.unit.app X) inferInstance
  tfae_have 2 → 3 := fun h => h K
  tfae_have 3 → 4 := fun h => h.2 (𝟙 K)
  tfae_have 4 → 6 := by
    rintro ⟨r, hr⟩
    exact ⟨⟨r, hr, prop1_retraction adj hr⟩⟩
  tfae_have 6 → 7 := by
    intro hK X
    have e : ∀ g : X ⟶ K,
        φ.map g = (adj.homEquiv X (φ.obj K)).symm (g ≫ adj.unit.app K) := by
      intro g
      rw [Adjunction.homEquiv_counit]
      simp
    rw [show (fun g : X ⟶ K => φ.map g) =
        (adj.homEquiv X (φ.obj K)).symm ∘ fun g => g ≫ adj.unit.app K from funext e]
    refine (adj.homEquiv X (φ.obj K)).symm.bijective.comp ⟨?_, ?_⟩
    · intro g g' h
      exact (cancel_mono _).1 h
    · intro g
      exact ⟨g ≫ inv (adj.unit.app K), by simp⟩
  tfae_have 7 → 6 := by
    intro h
    have e : ∀ {X : C} (g : X ⟶ K),
        g ≫ adj.unit.app K = adj.homEquiv X (φ.obj K) (φ.map g) := by
      intro X g
      rw [Adjunction.homEquiv_unit]
      simp
    obtain ⟨r, hr⟩ := (h (ψ.obj (φ.obj K))).2
      ((adj.homEquiv (ψ.obj (φ.obj K)) (φ.obj K)).symm (𝟙 _))
    have hr0 : φ.map r = (adj.homEquiv (ψ.obj (φ.obj K)) (φ.obj K)).symm (𝟙 _) := hr
    have hr' : r ≫ adj.unit.app K = 𝟙 _ := by
      rw [e r, hr0, Equiv.apply_symm_apply]
    refine ⟨⟨r, ?_, hr'⟩⟩
    apply (h K).1
    have : (adj.unit.app K ≫ r) ≫ adj.unit.app K = 𝟙 K ≫ adj.unit.app K := by
      rw [Category.assoc, hr']
      simp
    rw [e, e] at this
    exact (adj.homEquiv _ _).injective this
  tfae_finish

end Prop1

section Cor

variable {D : Type u} [Category.{v} D] {D' : Type u'} [Category.{v} D'] {φ : D ⥤ D'}
  {ψ : D' ⥤ D} (adj : φ ⊣ ψ) [ψ.Full] [ψ.Faithful] {H : Dᵒᵖ ⥤ Type v} {H' : D'ᵒᵖ ⥤ Type v}

/-- If `H ≅ H' ∘ φ` and `K'` represents `H'`, then `ψ K'` represents `H` (p. 41). -/
def reprOfRight (e : H ≅ φ.op ⋙ H') {K' : D'} (hK' : H'.RepresentableBy K') :
    H.RepresentableBy (ψ.obj K') :=
  ((adj.representableBy K').ofIso (isoWhiskerLeft φ.op (representableByEquiv hK'))).ofIso e.symm

/-- A representing object of `H ≅ H' ∘ φ` satisfies condition (i) of Proposition 1. -/
lemma cond_i_of_repr (e : H ≅ φ.op ⋙ H') {K : D} (hK : H.RepresentableBy K) ⦃X Y : D⦄
    (f : X ⟶ Y) (hf : IsIso (φ.map f)) : Function.Bijective fun g : Y ⟶ K => f ≫ g := by
  have hH : IsIso (H.map f.op) := by
    rw [NatIso.isIso_map_iff e]
    change IsIso (H'.map (φ.map f).op)
    infer_instance
  have hb : Function.Bijective (H.map f.op) := (isIso_iff_bijective _).1 hH
  have eq : (fun g : Y ⟶ K => f ≫ g) = hK.homEquiv.symm ∘ H.map f.op ∘ hK.homEquiv := by
    funext g
    apply hK.homEquiv.injective
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, hK.homEquiv_comp]
  rw [eq]
  exact hK.homEquiv.symm.bijective.comp (hb.comp hK.homEquiv.bijective)

/-- Functors on `D'` agreeing after composition with `φ` are isomorphic (`φ ψ ≅ id`). -/
noncomputable def unwhisker {A B : D'ᵒᵖ ⥤ Type v} (j : φ.op ⋙ A ≅ φ.op ⋙ B) : A ≅ B :=
  (isoWhiskerRight (NatIso.op (asIso adj.counit)) A : A ≅ ψ.op ⋙ φ.op ⋙ A) ≪≫
    isoWhiskerLeft ψ.op j ≪≫
    (isoWhiskerRight (NatIso.op (asIso adj.counit)) B : B ≅ ψ.op ⋙ φ.op ⋙ B).symm

/-- If `H ≅ H' ∘ φ` and `K` represents `H`, then `φ K` represents `H'` (p. 41). -/
noncomputable def reprOfLeft (e : H ≅ φ.op ⋙ H') {K : D} (hK : H.RepresentableBy K) :
    H'.RepresentableBy (φ.obj K) :=
  haveI : IsIso (adj.unit.app K) := ((prop1 adj K).out 1 6).1 (cond_i_of_repr e hK)
  representableByEquiv.symm <| unwhisker adj <|
    (representableByEquiv (adj.representableBy (φ.obj K))).symm ≪≫
      (yoneda.mapIso (asIso (adj.unit.app K))).symm ≪≫ representableByEquiv hK ≪≫ e

include adj in
/-- **Corollaire** (pp. 40–41): if `H ≅ H' ∘ φ`, then `H` is representable iff `H'` is. -/
@[montpellier "157-2, 40"]
theorem cor_isRepresentable_iff (e : H ≅ φ.op ⋙ H') : H.IsRepresentable ↔ H'.IsRepresentable :=
  ⟨fun ⟨_, ⟨hK⟩⟩ => (reprOfLeft adj e hK).isRepresentable,
    fun ⟨_, ⟨hK'⟩⟩ => (reprOfRight adj e hK').isRepresentable⟩

include adj in
/-- **Corollaire**, second half: the object `K` representing `H` satisfies the equivalent
conditions of Proposition 1, and if `K, K'` represent `H, H'`, then `K' ≅ φ K`, `K ≅ ψ K'`. -/
@[montpellier "157-2, 40"]
theorem cor_repr (e : H ≅ φ.op ⋙ H') {K : D} (hK : H.RepresentableBy K) :
    ψ.essImage K ∧ ∀ {K' : D'}, H'.RepresentableBy K' →
      Nonempty (K' ≅ φ.obj K) ∧ Nonempty (K ≅ ψ.obj K') :=
  ⟨((prop1 adj K).out 1 5).1 (cond_i_of_repr e hK), fun hK' =>
    ⟨⟨hK'.uniqueUpToIso (reprOfLeft adj e hK)⟩, ⟨hK.uniqueUpToIso (reprOfRight adj e hK')⟩⟩⟩

end Cor

end Grothendieck.Folder157
