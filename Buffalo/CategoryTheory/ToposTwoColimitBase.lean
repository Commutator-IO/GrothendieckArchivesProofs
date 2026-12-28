/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.GrothendieckTwoColimit
public import Buffalo.CategoryTheory.ToposSketches

/-!
# Buffalo, topos theory: small generating categories for a diagram of topoi

Let `F` be a pseudofunctor from a small category `K` to the topoi and the inverse image functors.
There are small sets of objects `S k` of the topoi `F(k)` which generate, are stable under finite
limits, and are stable (up to isomorphism) under the transition functors.

## Main results

* `SmallBase`: the data of the `S k`;
* `nonempty_smallBase`: they exist.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Bicategory

namespace Buffalo.Topos.TwoColim

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness Buffalo.Topos.Classify

variable {K : Type v} [SmallCategory K] (F : LocallyDiscrete K ⥤ᵖ Cat.{v, u})

/-- The transition functor of an arrow of `K`. -/
abbrev trans {i j : K} (f : i ⟶ j) : F.obj ⟨i⟩ ⥤ F.obj ⟨j⟩ := (F.map f.toLoc).toFunctor

/-- Small sets of objects of the topoi `F(k)`, stable under the transition functors, stable under
finite limits and generating. -/
structure SmallBase where
  /-- The indices of the objects. -/
  S : K → Type v
  /-- The objects. -/
  G (k : K) : S k → F.obj ⟨k⟩
  /-- The action of the transition functors on the indices. -/
  tr {i j : K} (f : i ⟶ j) : S i → S j
  /-- The set is stable under the transition functors. -/
  trIso {i j : K} (f : i ⟶ j) (s : S i) : G j (tr f s) ≅ (trans F f).obj (G i s)
  hasFiniteLimits (k : K) : HasFiniteLimits (InducedCategory (F.obj ⟨k⟩) (G k))
  generates (k : K) : Generates (inducedFunctor (G k))

section Closure

variable {F}

/-- A set of objects stable under fibre products and which contains a final object defines a full
subcategory with finite limits. -/
lemma hasFiniteLimits_induced {R : Type*} [Category* R] [HasFiniteLimits R] {S : Type*} (G : S → R)
    (h1 : ∃ s, Nonempty (G s ≅ ⊤_ R))
    (h2 : ∀ (a b c : S) (f : G a ⟶ G c) (g : G b ⟶ G c), ∃ s, Nonempty (G s ≅ pullback f g)) :
    HasFiniteLimits (InducedCategory R G) := by
  have h3 : HasTerminal (InducedCategory R G) := by
    obtain ⟨s, ⟨e⟩⟩ := h1
    have (X : InducedCategory R G) : Unique (X ⟶ (s : InducedCategory R G)) :=
      { default := InducedCategory.homMk (terminal.from _ ≫ e.inv)
        uniq := fun f => by
          ext
          exact (cancel_mono e.hom).1 (Subsingleton.elim _ _) }
    exact hasTerminal_of_unique (s : InducedCategory R G)
  have h4 : HasPullbacks (InducedCategory R G) := by
    refine ⟨fun D => ?_⟩
    obtain ⟨s, ⟨e⟩⟩ := h2 _ _ _ (D.map WalkingCospan.Hom.inl).hom (D.map WalkingCospan.Hom.inr).hom
    have : CreatesLimit D (inducedFunctor G) := createsLimitOfFullyFaithfulOfIso
      (s : InducedCategory R G)
        (e ≪≫ (HasLimit.isoOfNatIso (diagramIsoCospan (D ⋙ inducedFunctor G))).symm)
    exact hasLimit_of_created D (inducedFunctor G)
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

variable [∀ k, HasFiniteLimits (F.obj ⟨k⟩)]

variable (F) in
/-- The families of objects. -/
abbrev Fam := ∀ k : K, Σ S : Type v, (S → F.obj ⟨k⟩)

/-- The indices of the next step: the old objects, a final object, the fibre products, and the
images by the transition functors. -/
inductive Next (A : Fam F) (k : K) : Type v
  | old (s : (A k).1) : Next A k
  | term : Next A k
  | pull (a b c : (A k).1) (f : (A k).2 a ⟶ (A k).2 c) (g : (A k).2 b ⟶ (A k).2 c) : Next A k
  | img (l : K) (f : l ⟶ k) (s : (A l).1) : Next A k

/-- The objects of the next step. -/
noncomputable def Next.obj (A : Fam F) (k : K) : Next A k → F.obj ⟨k⟩
  | old s => (A k).2 s
  | term => ⊤_ _
  | pull _ _ _ f g => pullback f g
  | img _ f s => (trans F f).obj ((A _).2 s)

/-- The successive steps. -/
noncomputable def step (A : Fam F) : ℕ → Fam F
  | 0 => A
  | n + 1 => fun k => ⟨Next (step A n) k, Next.obj (step A n) k⟩

lemma step_mono (A : Fam F) (k : K) {n m : ℕ} (h : n ≤ m) (s : (step A n k).1) :
    ∃ s' : (step A m k).1, (step A m k).2 s' = (step A n k).2 s := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨s, rfl⟩
  | succ m _ ih =>
    obtain ⟨s', hs'⟩ := ih
    exact ⟨Next.old s', hs'⟩

lemma exists_pull (A : Fam F) (k : K) (a b c : Σ n, (step A n k).1)
    (f : (step A a.1 k).2 a.2 ⟶ (step A c.1 k).2 c.2)
    (g : (step A b.1 k).2 b.2 ⟶ (step A c.1 k).2 c.2) :
    ∃ s : Σ n, (step A n k).1, Nonempty ((step A s.1 k).2 s.2 ≅ pullback f g) := by
  let m := max a.1 (max b.1 c.1)
  obtain ⟨a', ha⟩ := step_mono A k (le_max_left _ _ : a.1 ≤ m) a.2
  obtain ⟨b', hb⟩ := step_mono A k ((le_max_left _ _).trans (le_max_right _ _) : b.1 ≤ m) b.2
  obtain ⟨c', hc⟩ := step_mono A k ((le_max_right _ _).trans (le_max_right _ _) : c.1 ≤ m) c.2
  revert f g
  rw [← ha, ← hb, ← hc]
  exact fun f g => ⟨⟨m + 1, Next.pull a' b' c' f g⟩, ⟨Iso.refl _⟩⟩

end Closure

/-- A diagram of topoi has a small base. -/
theorem nonempty_smallBase (hF : ∀ k, IsGiraudTopos (F.obj ⟨k⟩)) : Nonempty (SmallBase F) := by
  have := fun k => (hF k).finiteLimits
  choose ι G hG using fun k => (hF k).generator
  let A : Fam F := fun k => ⟨ι k, G k⟩
  exact ⟨{
    S k := Σ n, (step A n k).1
    G k s := (step A s.1 k).2 s.2
    tr {i j} f s := ⟨s.1 + 1, Next.img i f s.2⟩
    trIso f s := Iso.refl _
    hasFiniteLimits k := hasFiniteLimits_induced _ ⟨⟨1, Next.term⟩, ⟨Iso.refl _⟩⟩
      (exists_pull A k)
    generates k := fun X Y f g h => hG k f g fun c t => h (⟨0, c⟩ : Σ n, (step A n k).1) t }⟩

end Buffalo.Topos.TwoColim
