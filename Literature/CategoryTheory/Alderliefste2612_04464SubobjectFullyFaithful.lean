/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import LeanPool.CategoryTheoryToolkit.SubobjectMapFullyFaithful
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

The general part of this file was moved to lean-pool, for a functor preserving monomorphisms,
equalizers and binary products (`LeanPool.CategoryTheoryToolkit.SubobjectMapFullyFaithful`,
LeanPool/lean-pool#1431, adapted from this file), and is imported from there; the names above are
kept, `subobjectMap` as an abbreviation of `CategoryTheory.Functor.subobjectMap` and the theorems
as restatements of its lemmas, with their page attribute.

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
preserving monomorphisms (lean-pool's `CategoryTheory.Functor.subobjectMap`). -/
noncomputable abbrev subobjectMap (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C) :
    Subobject X → Subobject (F.obj X) :=
  F.subobjectMap X

section

variable [HasFiniteLimits C] (F : C ⥤ D) [PreservesFiniteLimits F]

/-- Faithfulness, through equalizers: if `F.map f = F.map g`, the equalizer `e` of `f, g` is sent
to an isomorphism, so `[e] = ⊤` by injectivity of `F_*`, and `f = g`. -/
theorem faithful_of_injective (hF : ∀ X, Function.Injective (subobjectMap F X)) :
    F.Faithful :=
  F.faithful_of_injective_subobjectMap hF

/-- Conservativity: a faithful functor reflects monomorphisms, so `p` with `F.map p` invertible
is a monomorphism, and `[p] = ⊤` by injectivity of `F_*`. -/
theorem reflectsIsomorphisms_of_injective (hF : ∀ X, Function.Injective (subobjectMap F X)) :
    F.ReflectsIsomorphisms :=
  F.reflectsIsomorphisms_of_injective_subobjectMap hF

/-- Fullness, through graphs: the graph of `h : F X ⟶ F Y` is a subobject of
`F (X ⨯ Y) ≅ F X ⨯ F Y`, hence the image of a subobject `Γ ⊆ X ⨯ Y` whose first projection
`Γ → X` is invertible; `h` is the image of `Γ → X ⨯ Y → Y` composed with the inverse of
`Γ → X`. -/
@[montpellier "29, 216"]
theorem full_of_bijective (hF : ∀ X, Function.Bijective (subobjectMap F X)) : F.Full :=
  F.full_of_bijective_subobjectMap hF

/-- A finite-limit-preserving functor inducing bijections on all subobject posets is fully
faithful (the note's Lemma 2.3, direct implication). -/
noncomputable def fullyFaithful_of_bijective
    (hF : ∀ X, Function.Bijective (subobjectMap F X)) : F.FullyFaithful :=
  F.fullyFaithfulOfBijectiveSubobjectMap hF

end

/-- The map induced on subobjects by a composite is the composite of the induced maps. -/
theorem subobjectMap_comp (F : C ⥤ D) (G : D ⥤ E) [F.PreservesMonomorphisms]
    [G.PreservesMonomorphisms] (X : C) :
    subobjectMap (F ⋙ G) X = subobjectMap G (F.obj X) ∘ subobjectMap F X :=
  Functor.subobjectMap_comp F G X

/-- The composition step of the note's Theorem 2.4, abstractly: if `(F ⋙ G)_*` is bijective at
`X` (the realisation `r` on the source) and `G_*` is injective at `F X` (the realisation `r'` on
the target), then `F_*` is bijective at `X`. -/
theorem bijective_of_comp (F : C ⥤ D) (G : D ⥤ E) [F.PreservesMonomorphisms]
    [G.PreservesMonomorphisms] (X : C) (hFG : Function.Bijective (subobjectMap (F ⋙ G) X))
    (hG : Function.Injective (subobjectMap G (F.obj X))) :
    Function.Bijective (subobjectMap F X) :=
  Functor.bijective_subobjectMap_of_comp F G X hFG hG

end Literature.Alderliefste2612_04464
