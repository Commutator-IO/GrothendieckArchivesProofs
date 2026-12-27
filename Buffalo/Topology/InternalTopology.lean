/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.IsLocalHomeomorph
import Grothendieck.Attr

/-!
# Buffalo, topos theory: topologies on a sheaf

Let `F` be a sheaf on a space `X`, seen as an étalé space `p : E → X`. The sections of the sheaf
`𝒫(F)` over an open subset `U` are the subsheaves of `F|_U`, that is the open subsets of `E`
contained in `p⁻¹(U)`. A topology on `F` is a subsheaf of `𝒫(F)` which contains the empty and the
total subsheaves, and is stable under the finite intersections and under the unions, read in
`Sh(X)`.

## Main definitions

* `SheafTopology p`: the topologies on the sheaf of sections of `p`;
* `SheafTopology.discrete`: the whole of `𝒫(F)`.

## Main results

* `SheafTopology.equivTopology`: these are the topologies on the set `E` which are coarser than its
  topology of étalé space and for which `p` is continuous. (This comparison is ours.)

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open TopologicalSpace Topology

namespace Buffalo.Topos.Etale

variable {X E : Type*} [TopologicalSpace X] [tE : TopologicalSpace E]

/-- URU5jgTvjhU-24395 (6:46:35) [def] A topology on a sheaf, given by its étalé space `p : E → X`: a
subsheaf of the sheaf of the subsheaves (`IsOpenOver U W` says that the subsheaf `W` of the
restriction to `U` is open; `restrict` and `glue` say that this is a sheaf), which contains the
empty subsheaf and the total one, and which is stable under finite intersections and under unions.
The unions are those of `Sh(X)`: the members `W` of the family are given over open subsets `V`
of `U`. -/
@[ext, buffalo "URU5jgTvjhU-24395"]
structure SheafTopology (p : E → X) where
  /-- The open subsheaves of the restriction to `U`. -/
  IsOpenOver : Opens X → Set E → Prop
  isOpen {U : Opens X} {W : Set E} : IsOpenOver U W → IsOpen W
  subset {U : Opens X} {W : Set E} : IsOpenOver U W → W ⊆ p ⁻¹' U
  restrict {U V : Opens X} {W : Set E} : V ≤ U → IsOpenOver U W → IsOpenOver V (W ∩ p ⁻¹' V)
  glue (𝒱 : Set (Opens X)) {W : Set E} : W ⊆ p ⁻¹' (sSup 𝒱 : Opens X) →
    (∀ V ∈ 𝒱, IsOpenOver V (W ∩ p ⁻¹' V)) → IsOpenOver (sSup 𝒱) W
  empty (U : Opens X) : IsOpenOver U ∅
  total (U : Opens X) : IsOpenOver U (p ⁻¹' U)
  inter {U : Opens X} {W W' : Set E} : IsOpenOver U W → IsOpenOver U W' → IsOpenOver U (W ∩ W')
  union {U : Opens X} (𝒜 : Set (Opens X × Set E)) :
    (∀ A ∈ 𝒜, A.1 ≤ U ∧ IsOpenOver A.1 A.2) → IsOpenOver U (⋃ A ∈ 𝒜, A.2)

namespace SheafTopology

variable {p : E → X}

/-- An open subsheaf over `V` is one over every larger open subset (union, in `Sh(X)`, of a family
with one member given over `V`). -/
lemma mono (T : SheafTopology p) {U V : Opens X} (h : V ≤ U) {W : Set E} (hW : T.IsOpenOver V W) :
    T.IsOpenOver U W := by
  have := T.union (U := U) {(V, W)} fun A hA => by
    obtain rfl : A = (V, W) := hA
    exact ⟨h, hW⟩
  simpa using this

lemma isOpenOver_iff (T : SheafTopology p) (U : Opens X) (W : Set E) :
    T.IsOpenOver U W ↔ T.IsOpenOver ⊤ W ∧ W ⊆ p ⁻¹' U := by
  refine ⟨fun h => ⟨T.mono le_top h, T.subset h⟩, fun h => ?_⟩
  have := T.restrict (le_top : U ≤ ⊤) h.1
  rwa [Set.inter_eq_left.2 h.2] at this

/-- The topology of the étalé space given by a topology on a sheaf. -/
@[implicit_reducible]
def toTopology (T : SheafTopology p) : TopologicalSpace E where
  IsOpen := T.IsOpenOver ⊤
  isOpen_univ := T.total ⊤
  isOpen_inter _ _ := T.inter
  isOpen_sUnion S hS := by
    have := T.union (U := ⊤) ((fun W => (⊤, W)) '' S) fun A hA => by
      obtain ⟨W, hW, rfl⟩ := hA
      exact ⟨le_rfl, hS W hW⟩
    rwa [Set.biUnion_image, ← Set.sUnion_eq_biUnion] at this

/-- The topology on a sheaf given by a topology of the étalé space. -/
def ofTopology (t : {t : TopologicalSpace E // tE ≤ t ∧ @Continuous E X t _ p}) :
    SheafTopology p where
  IsOpenOver U W := IsOpen[t.val] W ∧ W ⊆ p ⁻¹' U
  isOpen hW := t.property.1 _ hW.1
  subset hW := hW.2
  restrict {_ V _} _ hW := ⟨@IsOpen.inter _ t.val _ _ hW.1
    (@IsOpen.preimage _ _ t.val _ _ t.property.2 _ V.isOpen), Set.inter_subset_right⟩
  glue 𝒱 W h1 h2 := by
    refine ⟨?_, h1⟩
    have : W = ⋃ V ∈ 𝒱, W ∩ p ⁻¹' V := by
      ext e
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_left, exists_prop]
      refine ⟨fun he => ⟨he, ?_⟩, fun he => he.1⟩
      obtain ⟨V, hV, hV'⟩ := Opens.mem_sSup.1 (h1 he)
      exact ⟨V, hV, hV'⟩
    rw [this]
    exact @isOpen_biUnion _ _ t.val _ _ fun V hV => (h2 V hV).1
  empty U := ⟨@isOpen_empty _ t.val, Set.empty_subset _⟩
  total U := ⟨@IsOpen.preimage _ _ t.val _ _ t.property.2 _ U.isOpen, le_rfl⟩
  inter h1 h2 := ⟨@IsOpen.inter _ t.val _ _ h1.1 h2.1, Set.inter_subset_left.trans h1.2⟩
  union 𝒜 hA := ⟨@isOpen_biUnion _ _ t.val _ _ fun A h => (hA A h).2.1,
    Set.iUnion₂_subset fun A h => (hA A h).2.2.trans (Set.preimage_mono (hA A h).1)⟩

variable (p) in
/-- The topologies on the sheaf of sections of `p : E → X` are the topologies on the set `E` which
are coarser than the topology of étalé space and for which `p` is continuous. (This comparison is
ours.) -/
def equivTopology : SheafTopology p ≃
    {t : TopologicalSpace E // tE ≤ t ∧ @Continuous E X t _ p} where
  toFun T := ⟨T.toTopology, fun _ => T.isOpen,
    @Continuous.mk _ _ T.toTopology _ _ fun U hU => T.mono le_top (T.total ⟨U, hU⟩)⟩
  invFun := ofTopology
  left_inv T := SheafTopology.ext (funext fun U => funext fun W =>
    propext (T.isOpenOver_iff U W).symm)
  right_inv t := Subtype.ext (TopologicalSpace.ext (funext fun _ =>
    propext ⟨fun h => h.1, fun h => ⟨h, Set.subset_univ _⟩⟩))

/-- The discrete topology on a sheaf: all the subsheaves are open. -/
def discrete (hp : Continuous p) : SheafTopology p := ofTopology ⟨tE, le_rfl, hp⟩

/-- For the discrete topology, the open subsheaves over `U` are all the subsheaves. -/
theorem discrete_isOpenOver (hp : Continuous p) (U : Opens X) (W : Set E) :
    (discrete hp).IsOpenOver U W ↔ IsOpen W ∧ W ⊆ p ⁻¹' U := Iff.rfl

end SheafTopology

end Buffalo.Topos.Etale
