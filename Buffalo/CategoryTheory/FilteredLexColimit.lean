/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Buffalo, topos theory: filtered 2-colimits of categories with finite limits

Let `A(k)` be categories with finite limits, indexed by the objects of a filtered category `K`, with
left exact transition functors, and let `C` be a category which receives compatible functors
`U(k) : A(k) ⥤ C`, such that every object and every arrow of `C` comes from some `A(k)`, and such
that two arrows of `A(k)` with the same image in `C` become equal at a further stage. Then `C` has
finite limits, and a functor out of `C` is left exact as soon as its restrictions to the `A(k)`
are left exact.

## Main definitions

* `IsStage`: the data and the conditions above.

## Main results

* `IsStage.hasFiniteLimits`, `IsStage.preservesFiniteLimits`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory Limits

namespace Buffalo.Topos.TwoColim

variable {K : Type u₁} [Category.{v₁} K] {A : K → Type u₂} [∀ k, Category.{v₂} (A k)]
  {C : Type u₃} [Category.{v₃} C]

/-- A functor which sends a final object and the fibre products to a final object and to fibre
products is left exact. -/
lemma preservesFiniteLimits_of_isPullback {B : Type*} [Category* B] [HasFiniteLimits B]
    {E : Type*} [Category* E] (G : B ⥤ E) {t : B} (ht : IsTerminal t)
    (h1 : Nonempty (IsTerminal (G.obj t)))
    (h2 : ∀ {x y z : B} (f : x ⟶ z) (g : y ⟶ z), Nonempty (PreservesLimit (cospan f g) G)) :
    PreservesFiniteLimits G := by
  have h3 : PreservesLimit (Functor.empty.{0} B) G :=
    preservesLimit_of_preserves_limit_cone ht (isLimitChangeEmptyCone _ h1.some _ (Iso.refl _))
  have h4 : PreservesLimitsOfShape (Discrete PEmpty.{1}) G :=
    preservesLimitsOfShape_pempty_of_preservesTerminal G
  have h5 : PreservesLimitsOfShape WalkingCospan G := ⟨fun {D} =>
    have := (h2 (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr)).some
    preservesLimit_of_iso_diagram G (diagramIsoCospan D).symm⟩
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks G

/-- The functors `U(k) : A(k) ⥤ C`, compatible with the transition functors `T`, present `C` as a
filtered 2-colimit: the objects and the arrows of `C`, and the equalities between arrows, come from
the stages. -/
structure IsStage (T : ∀ i j : K, (i ⟶ j) → (A i ⥤ A j)) (U : ∀ k, A k ⥤ C)
    (τ : ∀ (i j : K) (g : i ⟶ j), U i ≅ T i j g ⋙ U j) : Prop where
  obj (c : C) (k : K) : ∃ (j : K) (_ : k ⟶ j) (x : A j), Nonempty (c ≅ (U j).obj x)
  hom {k : K} {x y : A k} (h : (U k).obj x ⟶ (U k).obj y) : ∃ (j : K) (g : k ⟶ j)
    (v : (T k j g).obj x ⟶ (T k j g).obj y),
      h ≫ (τ k j g).hom.app y = (τ k j g).hom.app x ≫ (U j).map v
  eq {k : K} {x y : A k} (v w : x ⟶ y) (h : (U k).map v = (U k).map w) :
    ∃ (j : K) (g : k ⟶ j), (T k j g).map v = (T k j g).map w

namespace IsStage

variable {T : ∀ i j : K, (i ⟶ j) → (A i ⥤ A j)} {U : ∀ k, A k ⥤ C}
  {τ : ∀ (i j : K) (g : i ⟶ j), U i ≅ T i j g ⋙ U j}

/-! ## Passing to a further stage -/

variable (τ) in
/-- An arrow between images of objects of `A(i)`, seen at a further stage. -/
def push {i j : K} (g : i ⟶ j) {x y : A i} (h : (U i).obj x ⟶ (U i).obj y) :
    (U j).obj ((T i j g).obj x) ⟶ (U j).obj ((T i j g).obj y) :=
  (τ i j g).inv.app x ≫ h ≫ (τ i j g).hom.app y

lemma push_comp {i j : K} (g : i ⟶ j) {x y z : A i} (h : (U i).obj x ⟶ (U i).obj y)
    (h' : (U i).obj y ⟶ (U i).obj z) : push τ g (h ≫ h') = push τ g h ≫ push τ g h' := by
  simp [push]

lemma push_map {i j : K} (g : i ⟶ j) {x y : A i} (v : x ⟶ y) :
    push τ g ((U i).map v) = (U j).map ((T i j g).map v) := by
  refine (congrArg (_ ≫ ·) ((τ i j g).hom.naturality v)).trans ?_
  exact Iso.inv_hom_id_app_assoc (τ i j g) x _

lemma push_comp_map {i j : K} (g : i ⟶ j) {x y z : A i} (h : (U i).obj x ⟶ (U i).obj y)
    (v : y ⟶ z) : push τ g (h ≫ (U i).map v) = push τ g h ≫ (U j).map ((T i j g).map v) :=
  (push_comp g h _).trans (congrArg (_ ≫ ·) (push_map g v))

lemma push_injective {i j : K} (g : i ⟶ j) {x y : A i} {h h' : (U i).obj x ⟶ (U i).obj y}
    (H : push τ g h = push τ g h') : h = h' := by
  simpa [push] using H

lemma push_surjective {i j : K} (g : i ⟶ j) {x y : A i}
    (h : (U j).obj ((T i j g).obj x) ⟶ (U j).obj ((T i j g).obj y)) :
    ∃ h', push τ g h' = h :=
  ⟨(τ i j g).hom.app x ≫ h ≫ (τ i j g).inv.app y, by simp [push]⟩

variable (hS : IsStage T U τ)

include hS

lemma exists_push {k : K} {x y : A k} (h : (U k).obj x ⟶ (U k).obj y) : ∃ (j : K) (g : k ⟶ j)
    (v : (T k j g).obj x ⟶ (T k j g).obj y), push τ g h = (U j).map v := by
  obtain ⟨j, g, v, hv⟩ := hS.hom h
  exact ⟨j, g, v, (congrArg (_ ≫ ·) hv).trans (Iso.inv_hom_id_app_assoc (τ k j g) x _)⟩

/-- Two arrows of `C` between images of objects of `A(k)` come from a further stage. -/
lemma exists_push₂ {k : K} {x y x' y' : A k} (h : (U k).obj x ⟶ (U k).obj y)
    (h' : (U k).obj x' ⟶ (U k).obj y') : ∃ (j l : K) (g : k ⟶ j) (g' : j ⟶ l)
    (v : (T j l g').obj ((T k j g).obj x) ⟶ (T j l g').obj ((T k j g).obj y))
    (v' : (T j l g').obj ((T k j g).obj x') ⟶ (T j l g').obj ((T k j g).obj y')),
      push τ g' (push τ g h) = (U l).map v ∧ push τ g' (push τ g h') = (U l).map v' := by
  obtain ⟨j, g, v, hv⟩ := hS.exists_push h
  obtain ⟨l, g', v', hv'⟩ := hS.exists_push (push τ g h')
  exact ⟨j, l, g, g', _, v', (congrArg (push τ g') hv).trans (push_map g' v), hv'⟩

/-! ## The finite limits -/

variable [∀ (i j : K) (g : i ⟶ j), PreservesFiniteLimits (T i j g)]

/-- The functors `U(k)` send final objects to final objects. -/
lemma nonempty_isTerminal {k : K} {x : A k} (hx : IsTerminal x) :
    Nonempty (IsTerminal ((U k).obj x)) := by
  have h1 {l : K} {z : A l} (hz : IsTerminal z) (y : A l) (h h' : (U l).obj y ⟶ (U l).obj z) :
      h = h' := by
    obtain ⟨j, m, g, g', v, v', hv, hv'⟩ := hS.exists_push₂ h h'
    refine push_injective (τ := τ) g (push_injective (τ := τ) g' ?_)
    rw [hv, hv']
    exact congrArg _
      (((hz.isTerminalObj (T l j g)).isTerminalObj (T j m g')).hom_ext _ _)
  have h2 (c : C) : Nonempty (Unique (c ⟶ (U k).obj x)) := by
    obtain ⟨j, g, y, ⟨e⟩⟩ := hS.obj c k
    have hz := hx.isTerminalObj (T k j g)
    refine ⟨⟨⟨e.hom ≫ (U j).map (hz.from y) ≫ (τ k j g).inv.app x⟩, fun a => ?_⟩⟩
    rw [← cancel_mono ((τ k j g).hom.app x), ← cancel_epi e.inv]
    exact h1 hz y _ _
  have h3 (c : C) : Unique (c ⟶ (U k).obj x) := (h2 c).some
  exact ⟨IsTerminal.ofUnique _⟩

section Pullback

variable {k : K} {p a b c : A k} {p₁ : p ⟶ a} {p₂ : p ⟶ b} {f : a ⟶ c} {g : b ⟶ c}

lemma isPullback_unique_aux (h : IsPullback p₁ p₂ f g) {y : A k} (v v' : y ⟶ p)
    (h1 : (U k).map (v ≫ p₁) = (U k).map (v' ≫ p₁))
    (h2 : (U k).map (v ≫ p₂) = (U k).map (v' ≫ p₂)) : (U k).map v = (U k).map v' := by
  obtain ⟨j, r, h3⟩ := hS.eq _ _ h1
  have h4 : (U j).map ((T k j r).map (v ≫ p₂)) = (U j).map ((T k j r).map (v' ≫ p₂)) :=
    (push_map (τ := τ) r _).symm.trans ((congrArg (push τ r) h2).trans (push_map r _))
  obtain ⟨l, s, h5⟩ := hS.eq _ _ h4
  refine push_injective (τ := τ) r (push_injective (τ := τ) s ?_)
  simp only [push_map]
  refine congrArg _ ((h.map (T k j r ⋙ T j l s)).hom_ext ?_ ?_)
  · simpa only [Functor.comp_map, Functor.map_comp] using congrArg (T j l s).map h3
  · simpa only [Functor.comp_map, Functor.map_comp] using h5

lemma isPullback_unique (h : IsPullback p₁ p₂ f g) {y : A k} (l l' : (U k).obj y ⟶ (U k).obj p)
    (h1 : l ≫ (U k).map p₁ = l' ≫ (U k).map p₁) (h2 : l ≫ (U k).map p₂ = l' ≫ (U k).map p₂) :
    l = l' := by
  obtain ⟨j, m, r, s, v, v', hv, hv'⟩ := hS.exists_push₂ l l'
  refine push_injective (τ := τ) r (push_injective (τ := τ) s ?_)
  have h3 := congrArg (fun z => push τ s (push τ r z)) h1
  have h4 := congrArg (fun z => push τ s (push τ r z)) h2
  simp only [push_comp_map, hv, hv', ← Functor.map_comp] at h3 h4
  rw [hv, hv']
  exact hS.isPullback_unique_aux (h.map (T k j r ⋙ T j m s)) v v' h3 h4

lemma isPullback_exists (h : IsPullback p₁ p₂ f g) {y : A k} (h₁ : (U k).obj y ⟶ (U k).obj a)
    (h₂ : (U k).obj y ⟶ (U k).obj b) (H : h₁ ≫ (U k).map f = h₂ ≫ (U k).map g) :
    ∃ l : (U k).obj y ⟶ (U k).obj p, l ≫ (U k).map p₁ = h₁ ∧ l ≫ (U k).map p₂ = h₂ := by
  obtain ⟨j, m, r, s, v, v', hv, hv'⟩ := hS.exists_push₂ h₁ h₂
  have h3 := congrArg (fun z => push τ s (push τ r z)) H
  simp only [push_comp_map, hv, hv', ← Functor.map_comp] at h3
  obtain ⟨n, t, h4⟩ := hS.eq _ _ h3
  rw [Functor.map_comp, Functor.map_comp] at h4
  have h5 := h.map (T k j r ⋙ T j m s ⋙ T m n t)
  obtain ⟨l₁, hl₁⟩ := push_surjective (τ := τ) t ((U n).map (h5.lift _ _ h4))
  obtain ⟨l₂, hl₂⟩ := push_surjective (τ := τ) s l₁
  obtain ⟨l₃, hl₃⟩ := push_surjective (τ := τ) r l₂
  refine ⟨l₃, ?_, ?_⟩
  all_goals
    refine push_injective (τ := τ) r (push_injective (τ := τ) s (push_injective (τ := τ) t ?_))
    simp only [push_comp_map, hl₁, hl₂, hl₃, hv, hv', push_map]
    refine ((U n).map_comp _ _).symm.trans (congrArg _ ?_)
  · exact h5.lift_fst _ _ h4
  · exact h5.lift_snd _ _ h4

/-- The functors `U(k)` commute with fibre products. -/
lemma isPullback_map (h : IsPullback p₁ p₂ f g) :
    IsPullback ((U k).map p₁) ((U k).map p₂) ((U k).map f) ((U k).map g) := by
  have key (z : C) (h₁ : z ⟶ (U k).obj a) (h₂ : z ⟶ (U k).obj b)
      (H : h₁ ≫ (U k).map f = h₂ ≫ (U k).map g) :
      ∃ l : z ⟶ (U k).obj p, l ≫ (U k).map p₁ = h₁ ∧ l ≫ (U k).map p₂ = h₂ := by
    obtain ⟨j, r, y, ⟨e⟩⟩ := hS.obj z k
    have n {u w : A k} (q : u ⟶ w) := (τ k j r).hom.naturality q
    have n' {u w : A k} (q : u ⟶ w) := (τ k j r).inv.naturality q
    obtain ⟨l, h1, h2⟩ := hS.isPullback_exists (h.map (T k j r))
      (e.inv ≫ h₁ ≫ (τ k j r).hom.app a) (e.inv ≫ h₂ ≫ (τ k j r).hom.app b) (by
        simpa only [Category.assoc, ← Functor.comp_map, ← n] using
          congrArg (fun q => e.inv ≫ q ≫ (τ k j r).hom.app c) H)
    refine ⟨e.hom ≫ l ≫ (τ k j r).inv.app p, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, ← n', Functor.comp_map, reassoc_of% h1]
      simp
    · rw [Category.assoc, Category.assoc, ← n', Functor.comp_map, reassoc_of% h2]
      simp
  have huniq (z : C) (l l' : z ⟶ (U k).obj p) (h1 : l ≫ (U k).map p₁ = l' ≫ (U k).map p₁)
      (h2 : l ≫ (U k).map p₂ = l' ≫ (U k).map p₂) : l = l' := by
    obtain ⟨j, r, y, ⟨e⟩⟩ := hS.obj z k
    have n {u w : A k} (q : u ⟶ w) := (τ k j r).hom.naturality q
    rw [← cancel_mono ((τ k j r).hom.app p), ← cancel_epi e.inv]
    refine hS.isPullback_unique (h.map (T k j r)) _ _ ?_ ?_
    · simpa only [Category.assoc, ← Functor.comp_map, ← n] using
        congrArg (fun q => e.inv ≫ q ≫ (τ k j r).hom.app a) h1
    · simpa only [Category.assoc, ← Functor.comp_map, ← n] using
        congrArg (fun q => e.inv ≫ q ≫ (τ k j r).hom.app b) h2
  refine ⟨⟨by rw [← Functor.map_comp, h.w, Functor.map_comp]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (key _ s.fst s.snd s.condition).choose)
    (fun s => (key _ s.fst s.snd s.condition).choose_spec.1)
    (fun s => (key _ s.fst s.snd s.condition).choose_spec.2) fun s m h1 h2 => ?_⟩⟩
  exact huniq _ _ _ (h1.trans (key _ s.fst s.snd s.condition).choose_spec.1.symm)
    (h2.trans (key _ s.fst s.snd s.condition).choose_spec.2.symm)

end Pullback

omit [∀ (i j : K) (g : i ⟶ j), PreservesFiniteLimits (T i j g)] in
/-- Every cospan of `C` comes, up to isomorphism, from a stage. -/
lemma exists_cospan {x y z : C} (f : x ⟶ z) (g : y ⟶ z) (k₀ : K) :
    ∃ (k : K) (a b c : A k) (f' : a ⟶ c) (g' : b ⟶ c),
      Nonempty (cospan ((U k).map f') ((U k).map g') ≅ cospan f g) := by
  obtain ⟨k₁, r₁, x₁, ⟨e₁⟩⟩ := hS.obj x k₀
  obtain ⟨k₂, r₂, y₂, ⟨e₂⟩⟩ := hS.obj y k₁
  obtain ⟨k₃, r₃, z₃, ⟨e₃⟩⟩ := hS.obj z k₂
  let ex : x ≅ (U k₃).obj ((T k₂ k₃ r₃).obj ((T k₁ k₂ r₂).obj x₁)) :=
    e₁ ≪≫ (τ k₁ k₂ r₂).app _ ≪≫ (τ k₂ k₃ r₃).app _
  let ey : y ≅ (U k₃).obj ((T k₂ k₃ r₃).obj y₂) := e₂ ≪≫ (τ k₂ k₃ r₃).app _
  obtain ⟨j, l, r, s, v, v', hv, hv'⟩ := hS.exists_push₂ (ex.inv ≫ f ≫ e₃.hom)
    (ey.inv ≫ g ≫ e₃.hom)
  let σ (w : A k₃) : (U k₃).obj w ≅ (U l).obj ((T j l s).obj ((T k₃ j r).obj w)) :=
    (τ k₃ j r).app w ≪≫ (τ j l s).app _
  have hσ {w w' : A k₃} (q : (U k₃).obj w ⟶ (U k₃).obj w') :
      push τ s (push τ r q) = (σ w).inv ≫ q ≫ (σ w').hom := by simp [push, σ]
  refine ⟨l, _, _, _, v, v', ⟨cospanExt (ex ≪≫ σ _).symm (ey ≪≫ σ _).symm (e₃ ≪≫ σ _).symm ?_ ?_⟩⟩
  · rw [← hv, hσ]
    simp
  · rw [← hv', hσ]
    simp

variable [∀ k, HasFiniteLimits (A k)]

/-- A filtered 2-colimit of categories with finite limits, with left exact transition functors, has
finite limits. -/
theorem hasFiniteLimits [Nonempty K] : HasFiniteLimits C := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h1 : HasTerminal C := (hS.nonempty_isTerminal (k := k₀) terminalIsTerminal).some.hasTerminal
  have h2 : HasPullbacks C := by
    suffices ∀ {x y z : C} {f : x ⟶ z} {g : y ⟶ z}, HasLimit (cospan f g) from
      hasPullbacks_of_hasLimit_cospan _
    intro x y z f g
    obtain ⟨k, a, b, c, f', g', ⟨e⟩⟩ := hS.exists_cospan f g k₀
    have := (hS.isPullback_map (IsPullback.of_hasPullback f' g')).hasPullback
    exact hasLimit_of_iso e
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The functors `U(k)` are left exact. -/
theorem preservesFiniteLimits_stage (k : K) : PreservesFiniteLimits (U k) :=
  preservesFiniteLimits_of_isPullback _ terminalIsTerminal
    (hS.nonempty_isTerminal terminalIsTerminal) fun f g =>
      ⟨(IsPullback.of_hasPullback f g).preservesLimit_cospan_iff.2
        (hS.isPullback_map (IsPullback.of_hasPullback f g))⟩

/-- A functor out of a filtered 2-colimit is left exact if its restrictions to the stages are left
exact. -/
theorem preservesFiniteLimits [Nonempty K] {E : Type u₄} [Category.{v₄} E] (G : C ⥤ E)
    (hG : ∀ k, PreservesFiniteLimits (U k ⋙ G)) : PreservesFiniteLimits G := by
  have := hS.hasFiniteLimits
  obtain ⟨k₀⟩ := ‹Nonempty K›
  refine preservesFiniteLimits_of_isPullback G
    (hS.nonempty_isTerminal (k := k₀) terminalIsTerminal).some
    ⟨terminalIsTerminal.isTerminalObj (U k₀ ⋙ G)⟩ fun {x y z} f g => ?_
  obtain ⟨k, a, b, c, f', g', ⟨e⟩⟩ := hS.exists_cospan f g k₀
  have h1 := IsPullback.of_hasPullback f' g'
  have := ((hS.isPullback_map h1).preservesLimit_cospan_iff (F := G)).2 (h1.map (U k ⋙ G))
  exact ⟨preservesLimit_of_iso_diagram G e⟩

end IsStage

end Buffalo.Topos.TwoColim
