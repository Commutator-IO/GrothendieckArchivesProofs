/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2AntiInvolutionsDisc
public import Grothendieck.Topology.Folder140_2AntiInvolutionsSphere
public import Grothendieck.Topology.Folder140_2RealLociTheorem
public import Mathlib.Analysis.Convex.Contractible
import Grothendieck.Attr

/-!
# Real loci of the quotients of the disc and of the plane (folder 140-2, pages 439–445)

The « Théorème » of page 439 and the parts a) and b) of the corollaire 1, without the hypothesis
taken from the « Lemme », when the universal covering is the disc or `ℂ` and the anti-involution
is antiholomorphic: the « Lemme » is then `fixed_disc` or `fixed_plane`.

That `σ` is antiholomorphic is said of its liftings with square `1` to the covering: this is the
meaning of the word for the complex structure which `U` receives from the covering. The page has a
topological `σ`. That every surface other than the sphere has the disc or `ℂ` as its universal
covering is not proved.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 439–445, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2RealLoci

open Complex Set Topology Folder140_2AntiInvolutions
open scoped ComplexConjugate UnitDisc

instance : ContractibleSpace 𝔻 := cayley.symm.contractibleSpace

instance : LocallyPathConnectedSpace 𝔻 :=
  cayley.symm.isOpenEmbedding.locallyPathConnectedSpace

variable {U : Type*} [TopologicalSpace U] [T2Space U] {σ : U → U}

/-- **Pages 439–441**, théorème, for a surface `U` whose universal covering is the disc and for an
antiholomorphic involution `σ`: the liftings of `σ` to the disc with square `1` are
antiholomorphic (`ha`). Then the hypothesis taken from the « Lemme » of page 439 holds, and we have
b) the bijection (6) of the components of `U^σ` on the classes of splittings, c) the components
with `π^s = 1` are the lines, d) the other ones are circles, and there `π^s` is infinite cyclic. -/
@[montpellier "140-2, 440"]
theorem theoreme_disc {p : 𝔻 → U} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hc : Continuous σ) (hσ : ∀ x, σ (σ x) = x) (ha : ∀ s : InvLift p σ, IsAntiholD s.val) :
    Function.Bijective (componentClass hp hs hc hσ) ∧ ∀ s : InvLift p σ,
      (cent s = ⊥ ↔ Nonempty (comp s ≃ₜ ℝ)) ∧
      (cent s ≠ ⊥ → Nonempty (comp s ≃ₜ Circle) ∧
        ∃ g : cent s, Function.Bijective fun n : ℤ => g ^ n) := by
  have H : ∀ s : InvLift p σ, Nonempty (FixS s ≃ₜ ℝ) := fun s =>
    fixed_disc (fun z => congrArg (fun f : 𝔻 ≃ₜ 𝔻 => f z) s.property.2) (ha s)
  exact ⟨componentClass_bijective hp hs hc hσ fun s =>
    (H s).some.symm.surjective.connectedSpace (H s).some.symm.continuous,
    fun s => ⟨component_line_iff hp s (H s), component_circle hp s (H s)⟩⟩

/-- **Pages 439–441**, théorème, for a surface `U` whose universal covering is `ℂ` and for an
antiholomorphic involution `σ`, as in `theoreme_disc`. -/
@[montpellier "140-2, 440"]
theorem theoreme_plane {p : ℂ → U} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hc : Continuous σ) (hσ : ∀ x, σ (σ x) = x)
    (ha : ∀ s : InvLift p σ, Differentiable ℂ fun z => conj (s.val z)) :
    Function.Bijective (componentClass hp hs hc hσ) ∧ ∀ s : InvLift p σ,
      (cent s = ⊥ ↔ Nonempty (comp s ≃ₜ ℝ)) ∧
      (cent s ≠ ⊥ → Nonempty (comp s ≃ₜ Circle) ∧
        ∃ g : cent s, Function.Bijective fun n : ℤ => g ^ n) := by
  have H : ∀ s : InvLift p σ, Nonempty (FixS s ≃ₜ ℝ) := fun s =>
    fixed_plane (fun z => congrArg (fun f : ℂ ≃ₜ ℂ => f z) s.property.2) (ha s)
  exact ⟨componentClass_bijective hp hs hc hσ fun s =>
    (H s).some.symm.surjective.connectedSpace (H s).some.symm.continuous,
    fun s => ⟨component_line_iff hp s (H s), component_circle hp s (H s)⟩⟩

/-- **Page 445**, corollaire 1, a) and b), for a compact quotient `U` of the disc and an
antiholomorphic involution: there are as many classes of splittings as components of `U^σ`, and
each `π^s` is infinite cyclic. -/
@[montpellier "140-2, 445"]
theorem corollaire1_disc [CompactSpace U] {p : 𝔻 → U} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hc : Continuous σ) (hσ : ∀ x, σ (σ x) = x)
    (ha : ∀ s : InvLift p σ, IsAntiholD s.val) :
    Nat.card (Sc p σ) = Nat.card (ConnectedComponents (Fixed σ)) ∧
      ∀ s : InvLift p σ, ∃ g : cent s, Function.Bijective fun n : ℤ => g ^ n := by
  have H : ∀ s : InvLift p σ, Nonempty (FixS s ≃ₜ ℝ) := fun s =>
    fixed_disc (fun z => congrArg (fun f : 𝔻 ≃ₜ 𝔻 => f z) s.property.2) (ha s)
  exact ⟨card_classes hp hs hc hσ fun s =>
    (H s).some.symm.surjective.connectedSpace (H s).some.symm.continuous,
    fun s => (component_compact hp s hc hσ hs H).2⟩

end Grothendieck.Folder140_2RealLoci
