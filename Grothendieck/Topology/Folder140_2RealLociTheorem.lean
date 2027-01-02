/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_2RealLoci
public import Mathlib.Topology.LocallyConstant.Basic
import Grothendieck.Attr

/-!
# The fixed points of an anti-involution and the splittings of the group (140-2, pages 439–447)

The « Théorème » of page 439. Let `U` be a surface which is not a sphere, `σ` an anti-involution of
`U`, `Ũ → U` the universal covering, `π` its group, and `ℰ` the extension of `ℤ/2` by `π` formed of
the automorphisms of `Ũ` above `id` and `σ`.

* b), page 440: (5) and (6), the components of `U^σ` correspond to the classes of splittings of
  `ℰ`, up to conjugation by `π` (`componentClass_bijective`).
* c), page 440: `π^s = 1` if and only if the component is a line (`component_line_iff`).
* d), pages 440–441: if not, the component is a circle and `π^s` is infinite cyclic
  (`component_circle`).
* Corollaire 1, pages 444–445: a) `card_classes`; b) `component_compact`.
* Corollaire 2, page 446: `index_centralizer`, as a statement on groups.

**What is assumed.** The page admits a « Lemme »: an anti-involution of `Ũ` is conjugate to
`z ↦ z̄`. We take its consequence as a hypothesis `H`, written in each statement: the space of the
fixed points of a lifting `s` of `σ` with `s² = 1` is homeomorphic to `ℝ`, or only connected and
not empty for b). With it, `U` can be any space with a simply connected and locally path connected
covering `Ũ`: we do not use that `U` is a surface, nor that `σ` reverses the orientation.
`Folder140_2RealLociSurfaces` proves `H` when `Ũ` is the disc or `ℂ` and `σ` is antiholomorphic.

**What is not done.** The part a) of the theorem, that `U^σ` is a closed submanifold of dimension
`1`, which the page recalls. The part c) of the corollaire 1: two automorphisms of order `2` in
the class of `σ` are conjugate; the page deduces it from the fact that the homeomorphisms of a
surface with boundary permute the components of the boundary transitively. That the group of the
automorphisms of `Π_g` is the one of the surface. The page identifies `g` with the class of the
circle in `π₁(U)`; here `g` is a generator of `π^s`. The corollaire 3, page 447, is struck out on
the page.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 439–447, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2RealLoci

open Set Topology

variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace U] {p : E → U} {σ : U → U}

/-- The space `Ũ^s` of the fixed points of a lifting. -/
abbrev FixS (s : InvLift p σ) : Type _ := {e // s.val e = e}

/-- The subgroup `π^s` of the elements of `π` which commute with `s`. -/
def cent (s : InvLift p σ) : Subgroup (E ≃ₜ E) := deck p ⊓ Subgroup.centralizer {s.val}

omit [TopologicalSpace U] in
theorem mem_cent {s : InvLift p σ} {g : E ≃ₜ E} :
    g ∈ cent s ↔ (∀ e, p (g e) = p e) ∧ s.val * g = g * s.val :=
  and_congr Iff.rfl (Subgroup.mem_centralizer_singleton_iff.trans eq_comm)

/-- A point of `Ũ^s` lies above a point of `U^σ`. -/
def proj (s : InvLift p σ) (e : FixS s) : Fixed σ :=
  ⟨p e.val, by rw [← s.property.1, e.property]⟩

theorem continuous_proj (hp : Continuous p) (s : InvLift p σ) : Continuous (proj s) :=
  (hp.comp continuous_subtypeVal).subtype_mk _

/-- `e` has a neighbourhood `W` such that every point of `W` above a point of `U^σ` is fixed by
`s`. -/
theorem exists_nhds (hp : IsCoveringMap p) (s : InvLift p σ) (e : FixS s) :
    ∃ W : Set E, IsOpen W ∧ e.val ∈ W ∧ ∀ e' ∈ W, σ (p e') = p e' → s.val e' = e' := by
  obtain ⟨V, hV, heV, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective e.val
  refine ⟨V ∩ s.val ⁻¹' V, hV.inter (hV.preimage s.val.continuous),
    ⟨heV, by rw [mem_preimage, e.property]; exact heV⟩, fun e' he' h => ?_⟩
  exact hinj he'.2 he'.1 (by rw [s.property.1, h])

/-- The map `Ũ^s → U^σ` is open. -/
theorem isOpenMap_proj (hp : IsCoveringMap p) (s : InvLift p σ) : IsOpenMap (proj s) := by
  refine fun O hO => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨W, hW, heW, h⟩ := exists_nhds hp s e
  have h1 : IsOpen (p '' (W ∩ O')) := hp.isOpenMap _ (hW.inter hO')
  refine Filter.mem_of_superset ((h1.preimage continuous_subtypeVal).mem_nhds
    ⟨e, ⟨heW, he⟩, rfl⟩) ?_
  rintro ⟨x, hx⟩ ⟨e', ⟨he', heO⟩, rfl⟩
  exact ⟨⟨e', h e' he' hx⟩, heO, rfl⟩

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

section Classes

variable (hp : IsCoveringMap p) (hs : Function.Surjective p) (hc : Continuous σ)
  (hσ : ∀ x, σ (σ x) = x)

/-- The map (5) of page 440: the class of the liftings of `σ` which fix a point above `x`. -/
def classOf (x : Fixed σ) : Sc p σ :=
  Quotient.mk (conjSetoid p σ) (exists_invLift hp hc hσ (e := (hs x.val).choose)
    (by rw [(hs x.val).choose_spec, x.property])).choose

/-- The class does not depend on the point above `x`. -/
theorem classOf_eq (s : InvLift p σ) (e : FixS s) :
    classOf hp hs hc hσ (proj s e) = Quotient.mk (conjSetoid p σ) s := by
  refine Quotient.sound ?_
  have h1 := (hs (proj s e).val).choose_spec
  have h2 := (exists_invLift hp hc hσ (e := (hs (proj s e).val).choose)
    (by rw [h1, (proj s e).property])).choose_spec
  set t := (exists_invLift hp hc hσ (e := (hs (proj s e).val).choose)
    (by rw [h1, (proj s e).property])).choose
  set e₀ := (hs (proj s e).val).choose
  obtain ⟨g, hg, hge⟩ := exists_deck hp (e := e₀) (e' := e.val) h1.symm
  refine ⟨g, hg, Homeomorph.ext (congrFun (lift_unique hp (g * t.val).continuous
    (s.val * g).continuous (e := e₀) (fun x => ?_) ?_))⟩
  · change p (g (t.val x)) = p (s.val (g x))
    rw [hg, t.property.1, s.property.1, hg]
  · change g (t.val e₀) = s.val (g e₀)
    rw [h2, hge, e.property]

/-- The points of class `s` are the images of the points of `Ũ^s`. -/
theorem classOf_eq_iff (s : InvLift p σ) (x : Fixed σ) :
    classOf hp hs hc hσ x = Quotient.mk (conjSetoid p σ) s ↔ ∃ e, proj s e = x := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg, hgs⟩ := Quotient.exact h
    have h1 := (hs x.val).choose_spec
    have h2 := (exists_invLift hp hc hσ (e := (hs x.val).choose)
      (by rw [h1, x.property])).choose_spec
    set e₀ := (hs x.val).choose
    refine ⟨⟨g e₀, ?_⟩, Subtype.ext ((hg _).trans h1)⟩
    have h3 := congrArg (fun f : E ≃ₜ E => f e₀) hgs
    refine h3.symm.trans ?_
    exact congrArg g h2
  · rintro ⟨e, rfl⟩
    exact classOf_eq hp hs hc hσ s e

theorem isLocallyConstant_classOf : IsLocallyConstant (classOf hp hs hc hσ) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  obtain ⟨s, hsx⟩ := Quotient.exists_rep (classOf hp hs hc hσ x)
  refine ⟨range (proj s), (isOpenMap_proj hp s).isOpen_range,
    (classOf_eq_iff hp hs hc hσ s x).1 hsx.symm, ?_⟩
  rintro _ ⟨e, rfl⟩
  rw [classOf_eq]
  exact hsx

/-- The map (6) of page 440, `π₀(U^σ) → Sc(ℰ, ℤ/2)`. -/
def componentClass : ConnectedComponents (Fixed σ) → Sc p σ :=
  Quotient.lift (classOf hp hs hc hσ) fun x y h =>
    (isLocallyConstant_classOf hp hs hc hσ).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent mem_connectedComponent
      ((show connectedComponent x = connectedComponent y from h) ▸ mem_connectedComponent)

/-- The class of a point determines its component. -/
theorem same_component (H : ∀ s : InvLift p σ, ConnectedSpace (FixS s)) {x y : Fixed σ}
    (h : classOf hp hs hc hσ x = classOf hp hs hc hσ y) : y ∈ connectedComponent x := by
  obtain ⟨s, hsx⟩ := Quotient.exists_rep (classOf hp hs hc hσ x)
  have := H s
  exact (isPreconnected_range (continuous_proj hp.continuous s)).subset_connectedComponent
    ((classOf_eq_iff hp hs hc hσ s x).1 hsx.symm)
    ((classOf_eq_iff hp hs hc hσ s y).1 (h.symm.trans hsx.symm))

/-- **Page 440**, théorème b): the map (6), `π₀(U^σ) → Sc(ℰ, ℤ/2)`, is bijective. The hypothesis
`H` is what the proof takes from the « Lemme » of page 439: the fixed points of a lifting of `σ`
with square `1` form a connected space, which is not empty. -/
@[montpellier "140-2, 440"]
theorem componentClass_bijective (H : ∀ s : InvLift p σ, ConnectedSpace (FixS s)) :
    Function.Bijective (componentClass hp hs hc hσ) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    intro h
    exact Quotient.sound (connectedComponent_eq (same_component hp hs hc hσ H h))
  · intro c
    obtain ⟨s, rfl⟩ := Quotient.exists_rep c
    obtain ⟨e⟩ := (H s).toNonempty
    exact ⟨Quotient.mk _ (proj s e), classOf_eq hp hs hc hσ s e⟩

include hp hs hc hσ in
/-- **Pages 444–445**, corollaire 1, a): there are as many classes of splittings of `ℰ`, up to
conjugation by `π`, as components of `U^σ`. The page says it of the automorphisms of order `2` of
the group `Π_g` of a compact surface which are in the class of `σ`; we say it in the group `ℰ` of
the automorphisms of the covering. -/
@[montpellier "140-2, 445"]
theorem card_classes (H : ∀ s : InvLift p σ, ConnectedSpace (FixS s)) :
    Nat.card (Sc p σ) = Nat.card (ConnectedComponents (Fixed σ)) :=
  (Nat.card_congr (Equiv.ofBijective _ (componentClass_bijective hp hs hc hσ H))).symm

end Classes

/-! ### The components -/

section Component

variable (hp : IsCoveringMap p) (hs : Function.Surjective p) (hc : Continuous σ)
  (hσ : ∀ x, σ (σ x) = x) (s : InvLift p σ) (φ : FixS s ≃ₜ ℝ)

/-- The component `Z` of `U^σ` which belongs to the class of `s`: the image of `Ũ^s`. -/
def comp (s : InvLift p σ) : Set (Fixed σ) := range (proj s)

include hp hs hc hσ in
/-- The image of `Ũ^s` is a connected component of `U^σ`. -/
theorem comp_eq (H : ∀ s : InvLift p σ, ConnectedSpace (FixS s)) (e : FixS s) :
    comp s = connectedComponent (proj s e) := by
  have := H s
  refine (isPreconnected_range (continuous_proj hp.continuous s)).subset_connectedComponent
    ⟨e, rfl⟩ |>.antisymm fun y hy => (classOf_eq_iff hp hs hc hσ s y).1 ?_
  rw [← classOf_eq hp hs hc hσ s e]
  exact (isLocallyConstant_classOf hp hs hc hσ).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hy mem_connectedComponent

omit [TopologicalSpace U] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem fix_iff (g : cent s) (e : E) : s.val e = e ↔ s.val (g.val e) = g.val e := by
  have h : s.val (g.val e) = g.val (s.val e) :=
    congrArg (fun f : E ≃ₜ E => f e) (mem_cent.1 g.property).2
  rw [h, g.val.injective.eq_iff]

/-- The action of `π^s` on `Ũ^s`, read on the line by a homeomorphism `φ : Ũ^s ≃ ℝ`. -/
def lineAction : cent s →* (ℝ ≃ₜ ℝ) where
  toFun g := (φ.symm.trans (g.val.subtype (fix_iff s g))).trans φ
  map_one' := Homeomorph.ext fun t => φ.apply_symm_apply t
  map_mul' g h := Homeomorph.ext fun t => by
    change φ _ = φ (g.val.subtype (fix_iff s g) (φ.symm (φ (h.val.subtype (fix_iff s h) _))))
    rw [φ.symm_apply_apply]
    rfl

omit [TopologicalSpace U] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem lineAction_apply (g : cent s) (t : ℝ) :
    ((φ.symm (lineAction s φ g t)).val : E) = g.val (φ.symm t).val := by
  change (φ.symm (φ _)).val = _
  rw [φ.symm_apply_apply]
  rfl

include hp

omit [LocallyPathConnectedSpace E] in
theorem lineAction_free (g : cent s) (t : ℝ) (h : lineAction s φ g t = t) : g = 1 := by
  have h1 := lineAction_apply s φ g t
  rw [h] at h1
  exact Subtype.ext (Homeomorph.ext (congrFun (lift_unique hp g.val.continuous continuous_id
    (mem_cent.1 g.property).1 h1.symm)))

omit [LocallyPathConnectedSpace E] in
theorem lineAction_discrete (t : ℝ) : ∃ V ∈ 𝓝 t, ∀ g h, lineAction s φ g 0 ∈ V →
    lineAction s φ h 0 ∈ V → g = h := by
  obtain ⟨V, hV, heV, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective (φ.symm t).val
  refine ⟨{u | (φ.symm u).val ∈ V},
    (hV.preimage (continuous_subtypeVal.comp φ.symm.continuous)).mem_nhds heV,
    fun g h hg hh => ?_⟩
  have h1 : g.val (φ.symm 0).val = h.val (φ.symm 0).val := by
    rw [← lineAction_apply, ← lineAction_apply]
    refine hinj hg hh ?_
    rw [lineAction_apply, lineAction_apply, (mem_cent.1 g.property).1, (mem_cent.1 h.property).1]
  exact Subtype.ext (Homeomorph.ext (congrFun (lift_unique hp g.val.continuous h.val.continuous
    (fun e => ((mem_cent.1 g.property).1 e).trans ((mem_cent.1 h.property).1 e).symm) h1)))

/-- Two points of `Ũ^s` have the same image if and only if `π^s` exchanges them. -/
theorem proj_eq_iff (e e' : FixS s) : proj s e = proj s e' ↔ ∃ g : cent s, g.val e.val = e' := by
  constructor
  · intro h
    obtain ⟨g, hg, hge⟩ := exists_deck hp (e := e.val) (e' := e'.val)
      (congrArg Subtype.val h).symm
    refine ⟨⟨g, mem_cent.2 ⟨hg, Homeomorph.ext (congrFun (lift_unique hp
      (s.val * g).continuous (g * s.val).continuous (e := e.val) (fun x => ?_) ?_))⟩⟩, hge⟩
    · change p (s.val (g x)) = p (g (s.val x))
      rw [hg, s.property.1, s.property.1, hg]
    · change s.val (g e.val) = g (s.val e.val)
      rw [hge, e.property, e'.property, hge]
  · rintro ⟨g, hg⟩
    refine Subtype.ext ?_
    change p e.val = p e'.val
    rw [← hg, (mem_cent.1 g.property).1]

/-- The parametrisation `ℝ → Z`. -/
theorem param_eq_iff (t u : ℝ) :
    rangeFactorization (proj s) (φ.symm t) = rangeFactorization (proj s) (φ.symm u) ↔
      ∃ g : cent s, lineAction s φ g t = u := by
  rw [Subtype.ext_iff, subtypeVal_rangeFactorization, subtypeVal_rangeFactorization, proj_eq_iff hp]
  refine exists_congr fun g => ?_
  rw [← lineAction_apply]
  exact Subtype.val_injective.eq_iff.trans φ.symm.injective.eq_iff

/-- **Pages 440–441**, théorème d), 1°), 2°) and (8): if `π^s ≠ 1`, then the component `Z` is a
circle, and `n ↦ gⁿ` is an isomorphism of `ℤ` on `π^s`, for an element `g` of `π^s`. The hypothesis
`H` is the « Lemme » of page 439 for the lifting `s`. -/
@[montpellier "140-2, 441"]
theorem component_circle [T2Space U] (H : Nonempty (FixS s ≃ₜ ℝ)) (h : cent s ≠ ⊥) :
    Nonempty (comp s ≃ₜ Circle) ∧
      ∃ g : cent s, Function.Bijective fun n : ℤ => g ^ n := by
  obtain ⟨φ⟩ := H
  obtain ⟨⟨g₀, hg₀⟩, hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
  obtain ⟨g, hg, hgen⟩ := exists_generator (lineAction s φ) (lineAction_free hp s φ)
    (lineAction_discrete hp s φ) hne
  refine ⟨nonempty_circle (lineAction s φ)
    (q := fun t => rangeFactorization (proj s) (φ.symm t))
    ((continuous_proj hp.continuous s).rangeFactorization.comp φ.symm.continuous)
    (rangeFactorization_surjective.comp φ.symm.surjective)
    (fun t u => param_eq_iff hp s φ t u) hg hgen, g, ?_, fun k => ?_⟩
  · intro m n hmn
    refine (strictMono_orbit hg 0).injective ?_
    change (lineAction s φ g ^ m) 0 = (lineAction s φ g ^ n) 0
    rw [← map_zpow, ← map_zpow]
    exact congrArg (fun k => lineAction s φ k 0) hmn
  · obtain ⟨n, hn⟩ := hgen k
    exact ⟨n, hn.symm⟩

/-- **Page 440**, théorème c), (7): `π^s = 1` if and only if the component `Z` is homeomorphic to
the line. -/
@[montpellier "140-2, 440"]
theorem component_line_iff [T2Space U] (H : Nonempty (FixS s ≃ₜ ℝ)) :
    cent s = ⊥ ↔ Nonempty (comp s ≃ₜ ℝ) := by
  constructor
  · intro h
    obtain ⟨φ⟩ := H
    have hinj : Function.Injective (rangeFactorization (proj s)) := by
      intro e e' hee
      obtain ⟨g, hg⟩ := (proj_eq_iff hp s e e').1 (congrArg Subtype.val hee)
      have h1 : g.val = 1 := (Subgroup.mem_bot).1 (h ▸ g.property)
      rw [h1] at hg
      exact Subtype.ext hg
    have ho : IsOpenMap (rangeFactorization (proj s)) := fun O hO => by
      refine isOpen_induced_iff.2 ⟨_, isOpenMap_proj hp s O hO, ?_⟩
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_image, Subtype.ext_iff, subtypeVal_rangeFactorization]
    exact ⟨((Equiv.ofBijective _ ⟨hinj, rangeFactorization_surjective⟩).toHomeomorphOfContinuousOpen
      (continuous_proj hp.continuous s).rangeFactorization ho).symm.trans φ⟩
  · rintro ⟨ψ⟩
    by_contra h
    obtain ⟨⟨χ⟩, -⟩ := component_circle hp s H h
    have : CompactSpace ℝ := (χ.symm.trans ψ).compactSpace
    exact not_compactSpace_iff.2 inferInstance this

/-- **Page 445**, corollaire 1, b), (14): if `U` is compact, then the component is a circle and
`π^s` is infinite cyclic. (The page takes for `U` a compact oriented surface of genus `g ≥ 1`.) -/
@[montpellier "140-2, 445"]
theorem component_compact [T2Space U] [CompactSpace U] (hc : Continuous σ)
    (hσ : ∀ x, σ (σ x) = x) (hs : Function.Surjective p)
    (H : ∀ s : InvLift p σ, Nonempty (FixS s ≃ₜ ℝ)) :
    Nonempty (comp s ≃ₜ Circle) ∧
      ∃ g : cent s, Function.Bijective fun n : ℤ => g ^ n := by
  have H' : ∀ s : InvLift p σ, ConnectedSpace (FixS s) := fun s =>
    (H s).some.symm.surjective.connectedSpace (H s).some.symm.continuous
  refine component_circle hp s (H s) fun h => ?_
  obtain ⟨ψ⟩ := (component_line_iff hp s (H s)).1 h
  have h1 : CompactSpace (Fixed σ) :=
    isCompact_iff_compactSpace.1 (isClosed_eq hc continuous_id).isCompact
  obtain ⟨e⟩ := (H' s).toNonempty
  have h2 : CompactSpace (comp s) := isCompact_iff_compactSpace.1 (by
    rw [comp_eq hp hs hc hσ s H' e]
    exact isClosed_connectedComponent.isCompact)
  exact not_compactSpace_iff.2 inferInstance ψ.compactSpace

end Component

/-! ### The corollary 2, for groups -/

section Index

variable {G : Type*} [Group G] (N : Subgroup G) (u : G)

/-- The elements `v` with `v² = 1` which have the same class as `u` modulo `N`. -/
abbrev Splitting : Type _ := {v : G // v * v = 1 ∧ (v : G ⧸ N) = u}

/-- Their conjugation by `N`. -/
def splittingSetoid : Setoid (Splitting N u) where
  r v w := ∃ n ∈ N, n * v.val = w.val * n
  iseqv :=
    { refl := fun v => ⟨1, one_mem _, by rw [one_mul, mul_one]⟩
      symm := by
        rintro v w ⟨g, hg, h⟩
        exact ⟨g⁻¹, inv_mem hg, by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]⟩
      trans := by
        rintro v w x ⟨g, hg, h⟩ ⟨k, hk, h'⟩
        exact ⟨k * g, mul_mem hk hg, by rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]⟩ }

variable [N.Normal]

/-- **Page 446**, corollaire 2, (16), as a statement on groups. Let `u` be an element of `G` with
`u² = 1`, and `σ` its class modulo `N`. The kernel of `G^u → (G/N)^σ` is `N^u`; the index of its
image is the number of the `N`-classes of the `v` of class `σ` with `v² = 1`. The hypothesis `ht`,
that these `v` are conjugate to `u` in `G`, is c) of the corollaire 1 of the page. There `G` is the
group `𝔊_g` of the automorphisms of `Π_g`, and `N` that of the inner ones; we do not prove `ht` for
that group. The page also writes the sequence for the subgroups `𝔊_g⁺` and `𝒯_g⁺` of index `2`,
to which `u` does not belong; we do not treat it. -/
@[montpellier "140-2, 446"]
theorem index_centralizer (hu : u * u = 1)
    (ht : ∀ v : G, v * v = 1 → (v : G ⧸ N) = u → ∃ h, h * u = v * h) :
    (QuotientGroup.mk' N).ker ⊓ Subgroup.centralizer {u} = N ⊓ Subgroup.centralizer {u} ∧
      (Subgroup.centralizer {u}).map (QuotientGroup.mk' N) ≤ Subgroup.centralizer {(u : G ⧸ N)} ∧
      ((Subgroup.centralizer {u}).map (QuotientGroup.mk' N)).relIndex
        (Subgroup.centralizer {(u : G ⧸ N)}) = Nat.card (Quotient (splittingSetoid N u)) := by
  refine ⟨by rw [QuotientGroup.ker_mk'], ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    exact congrArg (QuotientGroup.mk' N) (Subgroup.mem_centralizer_singleton_iff.1 hg).eq
  have hcl : ∀ x : Subgroup.centralizer {(u : G ⧸ N)}, ∀ g : G, (g : G ⧸ N) = x.val →
      (g * u * g⁻¹) * (g * u * g⁻¹) = 1 ∧ ((g * u * g⁻¹ : G) : G ⧸ N) = u := by
    intro x g hg
    constructor
    · rw [show g * u * g⁻¹ * (g * u * g⁻¹) = g * (u * u) * g⁻¹ by group, hu, mul_one,
        mul_inv_cancel]
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg,
        (Subgroup.mem_centralizer_singleton_iff.1 x.property).eq, mul_inv_cancel_right]
  let f : Subgroup.centralizer {(u : G ⧸ N)} → Quotient (splittingSetoid N u) := fun x =>
    Quotient.mk _ ⟨_, hcl x x.val.out (QuotientGroup.out_eq' _)⟩
  have hf : ∀ x y, f x = f y ↔ x⁻¹ * y ∈ ((Subgroup.centralizer {u}).map
      (QuotientGroup.mk' N)).subgroupOf (Subgroup.centralizer {(u : G ⧸ N)}) := by
    intro x y
    rw [Quotient.eq, Subgroup.mem_subgroupOf]
    have hx : ((x.val.out : G) : G ⧸ N) = x.val := QuotientGroup.out_eq' _
    have hy : ((y.val.out : G) : G ⧸ N) = y.val := QuotientGroup.out_eq' _
    constructor
    · rintro ⟨n, hn, h⟩
      refine ⟨x.val.out⁻¹ * n⁻¹ * y.val.out, Subgroup.mem_centralizer_singleton_iff.2 ?_, ?_⟩
      · change n * (x.val.out * u * x.val.out⁻¹) = y.val.out * u * y.val.out⁻¹ * n at h
        have h2 : Commute (y.val.out⁻¹ * n * x.val.out) u := by
          change y.val.out⁻¹ * n * x.val.out * u = u * (y.val.out⁻¹ * n * x.val.out)
          calc _ = y.val.out⁻¹ * (n * (x.val.out * u * x.val.out⁻¹)) * x.val.out := by group
            _ = _ := by rw [h]; group
        rw [show x.val.out⁻¹ * n⁻¹ * y.val.out = (y.val.out⁻¹ * n * x.val.out)⁻¹ by group]
        exact h2.inv_left
      · change ((x.val.out⁻¹ * n⁻¹ * y.val.out : G) : G ⧸ N) = x.val⁻¹ * y.val
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hx, hy,
          (QuotientGroup.eq_one_iff _).2 (inv_mem hn), mul_one]
    · rintro ⟨c, hc, h⟩
      have hc' : c * u = u * c := (Subgroup.mem_centralizer_singleton_iff.1 hc).eq
      change (c : G ⧸ N) = x.val⁻¹ * y.val at h
      refine ⟨y.val.out * c⁻¹ * x.val.out⁻¹, (QuotientGroup.eq_one_iff _).1 ?_, ?_⟩
      · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.mk_inv, hx, hy, h]
        group
      · change y.val.out * c⁻¹ * x.val.out⁻¹ * (x.val.out * u * x.val.out⁻¹) =
          y.val.out * u * y.val.out⁻¹ * (y.val.out * c⁻¹ * x.val.out⁻¹)
        have h1 : c⁻¹ * u = u * c⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc',
          mul_inv_cancel_right]
        calc _ = y.val.out * (c⁻¹ * u) * x.val.out⁻¹ := by group
          _ = _ := by rw [h1]; group
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨⟨v, hv, hvu⟩, rfl⟩ := Quotient.exists_rep c
    obtain ⟨h, hh⟩ := ht v hv hvu
    have h1 : (h : G ⧸ N) ∈ Subgroup.centralizer {(u : G ⧸ N)} := by
      refine Subgroup.mem_centralizer_singleton_iff.2 ?_
      have h2 := congrArg (fun g : G => (g : G ⧸ N)) hh
      change (h : G ⧸ N) * u = v * h at h2
      rw [hvu] at h2
      exact h2
    have h3 : (((h : G ⧸ N).out : G) : G ⧸ N) = h := QuotientGroup.out_eq' _
    refine ⟨⟨h, h1⟩, Quotient.sound ⟨h * (h : G ⧸ N).out⁻¹, (QuotientGroup.eq_one_iff _).1 ?_, ?_⟩⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, h3, mul_inv_cancel]
    · change h * (h : G ⧸ N).out⁻¹ * ((h : G ⧸ N).out * u * (h : G ⧸ N).out⁻¹) =
        v * (h * (h : G ⧸ N).out⁻¹)
      rw [← mul_assoc v, ← hh]
      group
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift f fun x y h => (hf x y).2 (QuotientGroup.leftRel_apply.1 h)) ⟨?_, fun c => ?_⟩)
  · intro a b
    induction a using Quotient.inductionOn with | h x => ?_
    induction b using Quotient.inductionOn with | h y => ?_
    exact fun h => Quotient.sound (QuotientGroup.leftRel_apply.2 ((hf x y).1 h))
  · obtain ⟨x, hx⟩ := hs c
    exact ⟨Quotient.mk _ x, hx⟩

end Index

end Grothendieck.Folder140_2RealLoci
