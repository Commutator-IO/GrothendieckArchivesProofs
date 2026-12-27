/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposPart03c

/-!
# Hessler, hexagon:2612.07760, Proposition 3.26: presheaf topoi that come from spaces

*Reading Grothendieck's Buffalo Lectures on Topoi*, J. Hessler, hexagon:2612.07760, version 1
(25 December 2026, https://hexagonmath.org/2612.07760v1), a commentary on the lectures on topoi
of 1973; its author says that it is not refereed. Proposition 3.26: `Ĉ` is equivalent to `Sh(X)`
for some space `X` if and only if `C` has at most one arrow between any two objects.

Both halves are already in this repository, from the lectures themselves (4 June 1973):
`Buffalo.Topos.Part03.thin_of_presheaf_equiv_sheaf` and, for a preordered set,
`Buffalo.Topos.Part03.alexandrovSheafEquiv`. This file only puts them together, for a small
category with at most one arrow between any two objects.
-/

@[expose] public section

namespace Literature.Hessler2612_07760

open CategoryTheory TopologicalSpace Opposite Topology Buffalo.Topos.Part03

universe u

/-- The preorder on the objects of a category: `x ≤ y` if there is an arrow `x → y`. -/
abbrev objPreorder (C : Type u) [SmallCategory C] : Preorder C where
  le x y := Nonempty (x ⟶ y)
  le_refl x := ⟨𝟙 x⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩

/-- **Proposition 3.26.** For a small category `C`, the topos of presheaves `Ĉ` is equivalent to
`Sh(X)` for some space `X` if and only if there is at most one arrow between any two objects of
`C`. -/
theorem exists_space_iff_thin (C : Type u) [SmallCategory C] :
    (∃ X : TopCat.{u}, Nonempty ((Cᵒᵖ ⥤ Type u) ≌
      Sheaf (Opens.grothendieckTopology X) (Type u))) ↔ ∀ c d : C, Subsingleton (c ⟶ d) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩ c d
    exact thin_of_presheaf_equiv_sheaf e c d
  · intro h
    let _ : Preorder C := objPreorder C
    let G : C ⥤ Opens (WithLowerSet C) :=
      { obj := basicOpen C
        map := fun f => homOfLE ((basicOpen_le_iff _ _).2 ⟨f⟩) }
    have : G.Full := ⟨fun f => ⟨((basicOpen_le_iff _ _).1 (leOfHom f)).some,
      Subsingleton.elim _ _⟩⟩
    have : G.Faithful := ⟨fun _ => (h _ _).elim _ _⟩
    exact ⟨TopCat.of (WithLowerSet C), ⟨(sheafEquivPresheafOfMinimalBasis G
      (fun x => WithLowerSet.toLowerSet x) (fun x => (basicOpen_smallest x).1)
      (fun x => (basicOpen_smallest x).2)
      (fun U x hx => ⟨WithLowerSet.ofLowerSet x, (basicOpen_smallest _).1,
        (basicOpen_smallest (WithLowerSet.ofLowerSet x)).2 U hx⟩)).symm⟩⟩

end Literature.Hessler2612_07760
