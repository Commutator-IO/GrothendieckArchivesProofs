/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.04464: a left exact functor bijective on subobjects is full

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04464,
version 2 (19 December 2026, https://hexagonmath.org/2612.04464v2), *Morphisms from
ramification domains defined by finite group actions correspond to torsors lifting clopen
partitions*. The file follows the machine note HUA-Q11 behind it, whose numbering it keeps; in
version 2 its Lemma 2.3 is the first part of the proof of Theorem `full` (« Grothendieck's
criterion … can be seen directly from graphs »), and its Theorem 2.4 is Theorem `full`.

Let `F : C ⥤ D` preserve finite limits, `C` having finite limits (nothing is assumed on `D`).
Since `F` preserves monomorphisms, it induces for every `X` a map
`F_* : Subobject X → Subobject (F X)`, `[m] ↦ [F m]`. If every `F_*` is injective, `F` is
faithful and reflects isomorphisms; if every `F_*` is moreover surjective, `F` is full.

## Source

This is Lemma 2.3 (`lem:subobject-ff`, the direct implication) of the machine note HUA-Q11,
published as hexagon:2612.04464 (AI-produced, checked by no person). The note uses it as the step
behind the corollary « nécessairement pleinement fidèle » of Proposition 6 of folder 29, p. 197
(*Groupe fondamental [autour de SGA 4 et SGA 7]*; problem `p:domram` of the edition's article on
open problems): a morphism of ramification domains is, fibre by fibre, a left exact functor
which, through the axiom R2 and the compatibility with the realisations, is bijective on
subobjects, hence fully faithful by this lemma.

Grothendieck states the criterion himself, on p. 216 of the same folder (a Proposition for an
exact functor `u : C → C'` between multigaloisian categories): (ii) « `u` pleinement fidèle ⟺
pour tout objet `X` de `C`, l'application `Y ↦ u(Y)` est une bijection de l'ensemble des
sous-objets de `X` » sur ceux de `u(X)`. `full_of_bijective` is the direction ⇐ of (ii), for any
finite-limit-preserving functor out of a category with finite limits, and carries the page. The
rest (faithfulness and conservativity from injectivity alone, the composition step) is the
edition's complement; (i) of p. 216 (« fidèle ⟺ conservatif ⟺ `u(X) = ∅ ⟹ X = ∅` ») is a
different criterion and is not formalised.

## Main results

* `Literature.Alderliefste2612_04464.subobjectMap`: the map `F_*` on subobjects, for `F`
  preserving monomorphisms (Mathlib has `Subobject.lower` for functors `MonoOver X ⥤ MonoOver Y`,
  but no map induced by a functor `C ⥤ D`);
* `faithful_of_injective`: `F_*` injective for all `X` ⟹ `F` faithful (through equalizers);
* `reflectsIsomorphisms_of_injective`: `F_*` injective for all `X` ⟹ `F` reflects isomorphisms;
* `full_of_bijective`, `fullyFaithful_of_bijective`: `F_*` bijective for all `X` ⟹ `F` full,
  hence fully faithful (through graphs in `X ⨯ Y`);
* `subobjectMap_comp`, `bijective_of_comp`: the abstract skeleton of the note's Theorem 2.4: if
  `(F ⋙ G)_*` is bijective at `X` and `G_*` is injective at `F X`, then `F_*` is bijective at `X`.

The note proves conservativity through the diagonal `Γ → Γ ×_X Γ`; here a faithful functor
reflects monomorphisms (Mathlib's `reflectsMonomorphisms_of_faithful`), which gives the same step
without pullbacks.

## Not formalised

The converse of the note's Lemma 2.3 (Class A multigaloisian categories), and the note's
Theorem 2.4 itself: ramification domains, the axiom R2, the realisation functors into schemes and
the isomorphism `λ : r' ∘ φ ≅ r` are not formalised; only the composition step is, for a strict
equality `G ∘ F = G` of functors rather than an isomorphism of realisations.

## References

* Alderliefste, hexagon:2612.04464v2 (AI-produced, checked by no person), Theorem `full` and
  its proof
* machine note HUA-Q11 (AI-produced, checked by no person), Lemma 2.3 and Theorem 2.4
-/

@[expose] public section

namespace Literature.Alderliefste2612_04464

open CategoryTheory Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The map `Subobject X → Subobject (F.obj X)`, `[m] ↦ [F.map m]`, induced by a functor
preserving monomorphisms. -/
noncomputable def subobjectMap (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C) :
    Subobject X → Subobject (F.obj X) :=
  Subobject.lift (fun _ f _ => Subobject.mk (F.map f)) (fun _ _ f g _ _ i w =>
    Subobject.mk_eq_mk_of_comm _ _ (F.mapIso i) (by rw [Functor.mapIso_hom, ← F.map_comp, w]))

@[simp]
theorem subobjectMap_mk (F : C ⥤ D) [F.PreservesMonomorphisms] {X A : C} (f : A ⟶ X) [Mono f] :
    subobjectMap F X (Subobject.mk f) = Subobject.mk (F.map f) :=
  rfl

theorem subobjectMap_top (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C) :
    subobjectMap F X ⊤ = ⊤ := by
  rw [Subobject.top_eq_id, subobjectMap_mk]
  exact Subobject.mk_eq_top_of_isIso _

/-- If `F_*` is injective at `X`, a monomorphism `m` into `X` with `F.map m` an isomorphism is an
isomorphism. -/
theorem isIso_of_injective (F : C ⥤ D) [F.PreservesMonomorphisms] {X A : C}
    (hF : Function.Injective (subobjectMap F X)) (m : A ⟶ X) [Mono m] [IsIso (F.map m)] :
    IsIso m := by
  rw [Subobject.isIso_iff_mk_eq_top]
  apply hF
  rw [subobjectMap_mk, subobjectMap_top, Subobject.mk_eq_top_of_isIso]

section

variable [HasFiniteLimits C] (F : C ⥤ D) [PreservesFiniteLimits F]

/-- Faithfulness, through equalizers: if `F.map f = F.map g`, the equalizer `e` of `f, g` is sent
to an isomorphism, so `[e] = ⊤` by injectivity of `F_*`, and `f = g`. -/
theorem faithful_of_injective (hF : ∀ X, Function.Injective (subobjectMap F X)) :
    F.Faithful where
  map_injective {X Y} f g hfg := by
    have l := isLimitForkMapOfIsLimit F (equalizer.condition f g) (equalizerIsEqualizer f g)
    obtain ⟨s, hs⟩ := Fork.IsLimit.lift' l (𝟙 (F.obj X)) (by rw [hfg])
    have : IsSplitEpi (F.map (equalizer.ι f g)) := ⟨⟨s, hs⟩⟩
    have : IsIso (F.map (equalizer.ι f g)) := isIso_of_mono_of_isSplitEpi _
    have := isIso_of_injective F (hF X) (equalizer.ι f g)
    rw [← cancel_epi (equalizer.ι f g)]
    exact equalizer.condition f g

/-- Conservativity: a faithful functor reflects monomorphisms, so `p` with `F.map p` invertible
is a monomorphism, and `[p] = ⊤` by injectivity of `F_*`. -/
theorem reflectsIsomorphisms_of_injective (hF : ∀ X, Function.Injective (subobjectMap F X)) :
    F.ReflectsIsomorphisms where
  reflects {Γ X} p _ := by
    have := faithful_of_injective F hF
    have : Mono p := F.mono_of_mono_map inferInstance
    exact isIso_of_injective F (hF X) p

/-- Fullness, through graphs: the graph of `h : F X ⟶ F Y` is a subobject of
`F (X ⨯ Y) ≅ F X ⨯ F Y`, hence the image of a subobject `Γ ⊆ X ⨯ Y` whose first projection
`Γ → X` is invertible; `h` is the image of `Γ → X ⨯ Y → Y` composed with the inverse of
`Γ → X`. -/
@[montpellier "29, 216"]
theorem full_of_bijective (hF : ∀ X, Function.Bijective (subobjectMap F X)) : F.Full where
  map_surjective {X Y} h := by
    have := reflectsIsomorphisms_of_injective F (fun X => (hF X).injective)
    let l := isLimitOfHasBinaryProductOfPreservesLimit F X Y
    let γ' := BinaryFan.IsLimit.lift' l (𝟙 (F.obj X)) h
    let γ : F.obj X ⟶ F.obj (X ⨯ Y) := γ'.val
    have hγ₁ : γ ≫ F.map prod.fst = 𝟙 _ := γ'.prop.left
    have hγ₂ : γ ≫ F.map prod.snd = h := γ'.prop.right
    have : IsSplitMono γ := ⟨⟨⟨F.map prod.fst, hγ₁⟩⟩⟩
    obtain ⟨P, hP⟩ := (hF (X ⨯ Y)).surjective (Subobject.mk γ)
    rw [← Subobject.mk_arrow P, subobjectMap_mk] at hP
    let θ := Subobject.isoOfMkEqMk _ _ hP
    have hθ : θ.hom ≫ γ = F.map P.arrow := by
      rw [Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]
    have h₁ : F.map (P.arrow ≫ prod.fst) = θ.hom := by
      rw [F.map_comp, ← hθ, Category.assoc, hγ₁, Category.comp_id]
    have : IsIso (F.map (P.arrow ≫ prod.fst)) := by rw [h₁]; infer_instance
    have : IsIso (P.arrow ≫ prod.fst) := isIso_of_reflects_iso _ F
    refine ⟨inv (P.arrow ≫ prod.fst) ≫ P.arrow ≫ prod.snd, ?_⟩
    rw [F.map_comp, F.map_inv, F.map_comp P.arrow prod.snd, ← hθ, Category.assoc, hγ₂,
      IsIso.inv_comp_eq, h₁]

/-- A finite-limit-preserving functor inducing bijections on all subobject posets is fully
faithful (the note's Lemma 2.3, direct implication). -/
noncomputable def fullyFaithful_of_bijective
    (hF : ∀ X, Function.Bijective (subobjectMap F X)) : F.FullyFaithful :=
  have := faithful_of_injective F (fun X => (hF X).injective)
  have := full_of_bijective F hF
  Functor.FullyFaithful.ofFullyFaithful F

end

/-- The map induced on subobjects by a composite is the composite of the induced maps. -/
theorem subobjectMap_comp (F : C ⥤ D) (G : D ⥤ E) [F.PreservesMonomorphisms]
    [G.PreservesMonomorphisms] (X : C) :
    subobjectMap (F ⋙ G) X = subobjectMap G (F.obj X) ∘ subobjectMap F X := by
  funext P
  induction P using Subobject.ind with
  | h f => rfl

/-- The composition step of the note's Theorem 2.4, abstractly: if `(F ⋙ G)_*` is bijective at
`X` (the realisation `r` on the source) and `G_*` is injective at `F X` (the realisation `r'` on
the target), then `F_*` is bijective at `X`. -/
theorem bijective_of_comp (F : C ⥤ D) (G : D ⥤ E) [F.PreservesMonomorphisms]
    [G.PreservesMonomorphisms] (X : C) (hFG : Function.Bijective (subobjectMap (F ⋙ G) X))
    (hG : Function.Injective (subobjectMap G (F.obj X))) :
    Function.Bijective (subobjectMap F X) := by
  rw [subobjectMap_comp] at hFG
  refine ⟨hFG.injective.of_comp, fun Q => ?_⟩
  obtain ⟨P, hP⟩ := hFG.surjective (subobjectMap G (F.obj X) Q)
  exact ⟨P, hG hP⟩

end Literature.Alderliefste2612_04464
