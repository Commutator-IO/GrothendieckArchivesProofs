/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder76Orientations
import Grothendieck.Attr

/-!
# Folder 89, pages 19–20: a connected combinatorial polygon has exactly two orientations

Pages 19 and 20 of folder 89 define combinatorial polygons in three ways; in the first, a polygon
is an ordered set `S ⊔ A` of vertices and edges, each vertex below exactly two edges and each edge
above exactly two vertices (`Polygon`, with the order as an incidence relation). Orienting an edge
is choosing its origin; an orientation of the polygon is an orientation of each edge such that at
each vertex the two induced orientations are opposite, one edge arriving and the other leaving
(`Polygon.IsOrientation`: at each vertex exactly one of its two edges has it as origin). The
theorem of page 20, part a): a connected polygon has exactly two orientations
(`Polygon.ncard_orientations`).

## Proof

Not the page's (« l'orientation d'une arête se propage de proche en proche »), but the same idea
seen on flags. A flag is an incident pair (vertex, edge); `σ₀` changes the vertex and `σ₁` the
edge, two fixed-point-free involutions. Orientations of the polygon are the labellings of the flags
that both `σᵢ` exchange (`orientationEquiv`), that is, the balanced labellings of the flag graph
with every edge negative. Such a labelling exists, by Harary's theorem on signed graphs and the
dihedral argument of `Folder76Orientations.exists_isOrientation_of_involutions`; it is unique up to
exchange on a connected flag graph (`Folder76Orientations.ncard_setOf_isOrientation`, from
lean-pool's `LeanPool.SignedGraphBalance`, lean-pool #1489). The polygon being connected, so is its
flag graph (`flag_reflTransGen`).

The page assumes nothing for a) (its N.B. asks for components with at least three vertices, needed
for c)); connectedness and a vertex are assumed here, without which the count is `2ᶜ` for `c`
components. Digons and infinite polygons are included.

## Not formalised

Parts b) and c) of the theorem (the automorphism `f_ω` attached to an orientation), the second and
third points of view, and the topological realisation of page 19.

## References

* A. Grothendieck, folder 89, pp. 19–20; modernised reading `transcripts/89/89.modern.tex`,
  « Polygones combinatoires (pages 19 et 20) »
-/

@[expose] public section


namespace Grothendieck.Folder89

open Grothendieck.Folder76Orientations

/-- A combinatorial polygon, first point of view of page 19: vertices `S`, edges `A` and an
incidence relation (the order of `S ⊔ A`), each vertex on exactly two edges and each edge with
exactly two vertices. -/
structure Polygon (S A : Type) where
  /-- `inc s a`: the vertex `s` is below the edge `a`. -/
  inc : S → A → Prop
  /-- Each vertex is below exactly two edges. -/
  two_edges : ∀ s, ∃ a b, a ≠ b ∧ inc s a ∧ inc s b ∧ ∀ c, inc s c → c = a ∨ c = b
  /-- Each edge is above exactly two vertices. -/
  two_vertices : ∀ a, ∃ s t, s ≠ t ∧ inc s a ∧ inc t a ∧ ∀ u, inc u a → u = s ∨ u = t

namespace Polygon

variable {S A : Type} (P : Polygon S A)

/-- The comparability relation of the ordered set `S ⊔ A`. -/
def Linked : S ⊕ A → S ⊕ A → Prop
  | .inl s, .inr a => P.inc s a
  | .inr a, .inl s => P.inc s a
  | _, _ => False

/-- A polygon is connected when it has a vertex and any two of its elements are joined by a chain
of incidences. -/
def Connected : Prop :=
  Nonempty S ∧ ∀ z z', Relation.ReflTransGen P.Linked z z'

/-- An orientation: an origin `o a` for each edge `a`, one of its vertices, such that at every
vertex `s` exactly one of the edges through `s` has origin `s`. -/
def IsOrientation (o : A → S) : Prop :=
  (∀ a, P.inc (o a) a) ∧ ∀ s, ∃! a, P.inc s a ∧ o a = s

variable {P}

theorem eq_or_eq_of_inc_vertex {s t u : S} {a : A} (hs : P.inc s a) (ht : P.inc t a)
    (hst : s ≠ t) (hu : P.inc u a) : u = s ∨ u = t := by
  obtain ⟨s₀, t₀, -, -, -, h⟩ := P.two_vertices a
  rcases h s hs with rfl | rfl <;> rcases h t ht with rfl | rfl <;> rcases h u hu with rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hst

theorem eq_or_eq_of_inc_edge {s : S} {a b c : A} (ha : P.inc s a) (hb : P.inc s b)
    (hab : a ≠ b) (hc : P.inc s c) : c = a ∨ c = b := by
  obtain ⟨a₀, b₀, -, -, -, h⟩ := P.two_edges s
  rcases h a ha with rfl | rfl <;> rcases h b hb with rfl | rfl <;> rcases h c hc with rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hab

theorem exists_other_vertex (s : S) (a : A) : ∃ t, t ≠ s ∧ P.inc t a := by
  obtain ⟨s₀, t₀, hne, h₀, h₁, -⟩ := P.two_vertices a
  by_cases h : s = s₀
  · exact ⟨t₀, fun e => hne (h ▸ e).symm, h₁⟩
  · exact ⟨s₀, fun e => h e.symm, h₀⟩

theorem exists_other_edge (s : S) (a : A) : ∃ b, b ≠ a ∧ P.inc s b := by
  obtain ⟨a₀, b₀, hne, h₀, h₁, -⟩ := P.two_edges s
  by_cases h : a = a₀
  · exact ⟨b₀, fun e => hne (h ▸ e).symm, h₁⟩
  · exact ⟨a₀, fun e => h e.symm, h₀⟩

variable (P)

/-- The flags: incident pairs (vertex, edge). -/
abbrev Flag : Type := {p : S × A // P.inc p.1 p.2}

/-- `σ₀`: the flag with the same edge and the other vertex. -/
noncomputable def σ₀ (x : P.Flag) : P.Flag :=
  ⟨(Classical.choose (exists_other_vertex x.val.1 x.val.2), x.val.2),
    (Classical.choose_spec (exists_other_vertex x.val.1 x.val.2)).2⟩

/-- `σ₁`: the flag with the same vertex and the other edge. -/
noncomputable def σ₁ (x : P.Flag) : P.Flag :=
  ⟨(x.val.1, Classical.choose (exists_other_edge x.val.1 x.val.2)),
    (Classical.choose_spec (exists_other_edge x.val.1 x.val.2)).2⟩

variable {P}

theorem σ₀_ne (x : P.Flag) : (P.σ₀ x).val.1 ≠ x.val.1 :=
  (Classical.choose_spec (exists_other_vertex x.val.1 x.val.2)).1

theorem σ₁_ne (x : P.Flag) : (P.σ₁ x).val.2 ≠ x.val.2 :=
  (Classical.choose_spec (exists_other_edge x.val.1 x.val.2)).1

/-- A flag with the same edge as `x` and another vertex is `σ₀ x`. -/
theorem eq_σ₀ {x y : P.Flag} (h₂ : y.val.2 = x.val.2) (h₁ : y.val.1 ≠ x.val.1) :
    y = P.σ₀ x := by
  have hy : P.inc y.val.1 x.val.2 := h₂ ▸ y.property
  rcases eq_or_eq_of_inc_vertex x.property (P.σ₀ x).property (σ₀_ne x).symm hy with h | h
  · exact absurd h h₁
  · exact Subtype.ext (Prod.ext h h₂)

/-- A flag with the same vertex as `x` and another edge is `σ₁ x`. -/
theorem eq_σ₁ {x y : P.Flag} (h₁ : y.val.1 = x.val.1) (h₂ : y.val.2 ≠ x.val.2) :
    y = P.σ₁ x := by
  have hy : P.inc x.val.1 y.val.2 := h₁ ▸ y.property
  rcases eq_or_eq_of_inc_edge x.property (P.σ₁ x).property (σ₁_ne x).symm hy with h | h
  · exact absurd h h₂
  · exact Subtype.ext (Prod.ext h₁ h)

theorem σ₀_σ₀ (x : P.Flag) : P.σ₀ (P.σ₀ x) = x :=
  (eq_σ₀ (x := P.σ₀ x) (y := x) rfl (σ₀_ne x).symm).symm

theorem σ₁_σ₁ (x : P.Flag) : P.σ₁ (P.σ₁ x) = x :=
  (eq_σ₁ (x := P.σ₁ x) (y := x) rfl (σ₁_ne x).symm).symm

variable (P)

/-- `σ₀` as a permutation of the flags. -/
noncomputable def perm₀ : Equiv.Perm P.Flag := Function.Involutive.toPerm _ σ₀_σ₀

/-- `σ₁` as a permutation of the flags. -/
noncomputable def perm₁ : Equiv.Perm P.Flag := Function.Involutive.toPerm _ σ₁_σ₁

variable {P}

theorem perm₀_mul_self : P.perm₀ * P.perm₀ = 1 := Equiv.ext σ₀_σ₀

theorem perm₁_mul_self : P.perm₁ * P.perm₁ = 1 := Equiv.ext σ₁_σ₁

theorem perm₀_apply_ne (x : P.Flag) : P.perm₀ x ≠ x := fun h =>
  σ₀_ne x (congrArg (fun y : P.Flag => y.val.1) h)

theorem perm₁_apply_ne (x : P.Flag) : P.perm₁ x ≠ x := fun h =>
  σ₁_ne x (congrArg (fun y : P.Flag => y.val.2) h)

open scoped Classical in
/-- The labelling of the flags by an orientation `o`: is the flag's vertex the origin of its
edge? -/
noncomputable def flagLabel (o : A → S) (x : P.Flag) : Bool :=
  decide (o x.val.2 = x.val.1)

open scoped Classical in
theorem isOrientation_flagLabel {o : A → S} (ho : P.IsOrientation o) :
    Folder76Orientations.IsOrientation (pair P.perm₀ P.perm₁) (flagLabel o) := by
  intro i x
  cases i
  · change decide (o x.val.2 = (P.σ₀ x).val.1) ≠ decide (o x.val.2 = x.val.1)
    rcases eq_or_eq_of_inc_vertex x.property (P.σ₀ x).property (σ₀_ne x).symm
      (ho.1 x.val.2) with h | h
    · simp [h, (σ₀_ne x).symm]
    · simp [h, σ₀_ne x]
  · change decide (o (P.σ₁ x).val.2 = x.val.1) ≠ decide (o x.val.2 = x.val.1)
    obtain ⟨c, ⟨hc, hoc⟩, huniq⟩ := ho.2 x.val.1
    rcases eq_or_eq_of_inc_edge x.property (P.σ₁ x).property (σ₁_ne x).symm hc with rfl | rfl
    · have : o (P.σ₁ x).val.2 ≠ x.val.1 := fun h =>
        σ₁_ne x (huniq _ ⟨(P.σ₁ x).property, h⟩)
      simp [this, hoc]
    · have : o x.val.2 ≠ x.val.1 := fun h => σ₁_ne x (huniq _ ⟨x.property, h⟩).symm
      simp [this, hoc]

/-- For a labelling that `σ₀` reverses, each edge carries a flag labelled `true`. -/
theorem exists_flag_true {f : P.Flag → Bool} (hf : ∀ x, f (P.σ₀ x) ≠ f x) (a : A) :
    ∃ x : P.Flag, x.val.2 = a ∧ f x = true := by
  obtain ⟨s, _, -, hs, -, -⟩ := P.two_vertices a
  cases hx : f ⟨(s, a), hs⟩
  · refine ⟨P.σ₀ ⟨(s, a), hs⟩, rfl, ?_⟩
    have h := hf ⟨(s, a), hs⟩
    rw [hx] at h
    simpa using h
  · exact ⟨_, rfl, hx⟩

/-- The orientation of the polygon read off a labelling of the flags that `σ₀` reverses: the
origin of an edge is its vertex whose flag is labelled `true`. -/
noncomputable def originOf {f : P.Flag → Bool} (hf : ∀ x, f (P.σ₀ x) ≠ f x) (a : A) : S :=
  (Classical.choose (exists_flag_true hf a)).val.1

theorem inc_originOf {f : P.Flag → Bool} (hf : ∀ x, f (P.σ₀ x) ≠ f x) (a : A) :
    P.inc (originOf hf a) a := by
  have h := (Classical.choose_spec (exists_flag_true hf a)).1
  have hp := (Classical.choose (exists_flag_true hf a)).property
  rw [h] at hp
  exact hp

/-- The origin of the edge of a flag `x` is the vertex of `x` exactly when `x` is labelled
`true`. -/
theorem originOf_eq_iff {f : P.Flag → Bool} (hf : ∀ x, f (P.σ₀ x) ≠ f x) (x : P.Flag) :
    originOf hf x.val.2 = x.val.1 ↔ f x = true := by
  obtain ⟨h₂, ht⟩ := Classical.choose_spec (exists_flag_true hf x.val.2)
  constructor
  · intro e
    have hx : Classical.choose (exists_flag_true hf x.val.2) = x := Subtype.ext (Prod.ext e h₂)
    rw [← hx]
    exact ht
  · intro hx
    by_contra hne
    have hσ := eq_σ₀ h₂ hne
    have := hf x
    rw [← hσ, hx] at this
    exact this ht

theorem isOrientation_originOf {f : P.Flag → Bool}
    (hf : Folder76Orientations.IsOrientation (pair P.perm₀ P.perm₁) f) :
    P.IsOrientation (originOf (fun x => hf false x)) := by
  have hf₀ : ∀ x, f (P.σ₀ x) ≠ f x := fun x => hf false x
  have hf₁ : ∀ x, f (P.σ₁ x) ≠ f x := fun x => hf true x
  refine ⟨inc_originOf hf₀, fun s => ?_⟩
  obtain ⟨a, b, hab, ha, hb, -⟩ := P.two_edges s
  have hy : (⟨(s, b), hb⟩ : P.Flag) = P.σ₁ ⟨(s, a), ha⟩ := eq_σ₁ rfl (Ne.symm hab)
  have key : ∀ (c : A) (hc : P.inc s c), originOf hf₀ c = s ↔ f ⟨(s, c), hc⟩ = true :=
    fun c hc => originOf_eq_iff hf₀ ⟨(s, c), hc⟩
  have hab' : f ⟨(s, b), hb⟩ ≠ f ⟨(s, a), ha⟩ := by
    rw [hy]
    exact hf₁ _
  have flag_eq : ∀ (c d : A) (hc : P.inc s c) (hd : P.inc s d), c = d →
      (⟨(s, c), hc⟩ : P.Flag) = ⟨(s, d), hd⟩ := fun c d _ _ h => Subtype.ext (Prod.ext rfl h)
  cases hfa : f ⟨(s, a), ha⟩
  · have hfb : f ⟨(s, b), hb⟩ = true := by
      rw [hfa] at hab'
      simpa using hab'
    refine ⟨b, ⟨hb, (key b hb).2 hfb⟩, ?_⟩
    rintro c ⟨hc, hoc⟩
    have h₁ := (key c hc).1 hoc
    rcases eq_or_eq_of_inc_edge ha hb hab hc with h | h
    · rw [flag_eq c a hc ha h, hfa] at h₁
      exact absurd h₁ Bool.false_ne_true
    · exact h
  · refine ⟨a, ⟨ha, (key a ha).2 hfa⟩, ?_⟩
    rintro c ⟨hc, hoc⟩
    have h₁ := (key c hc).1 hoc
    rcases eq_or_eq_of_inc_edge ha hb hab hc with h | h
    · exact h
    · have hfb : f ⟨(s, b), hb⟩ = false := by
        rw [hfa] at hab'
        simpa using hab'
      rw [flag_eq c b hc hb h, hfb] at h₁
      exact absurd h₁ Bool.false_ne_true

open scoped Classical in
/-- Orientations of the polygon are the labellings of its flags that `σ₀` and `σ₁` reverse. -/
noncomputable def orientationEquiv :
    {o : A → S // P.IsOrientation o} ≃
      {f : P.Flag → Bool // Folder76Orientations.IsOrientation (pair P.perm₀ P.perm₁) f} where
  toFun o := ⟨flagLabel o.val, isOrientation_flagLabel o.property⟩
  invFun f := ⟨originOf (fun x => f.property false x), isOrientation_originOf f.property⟩
  left_inv o := by
    apply Subtype.ext
    funext a
    exact (originOf_eq_iff (fun x => (isOrientation_flagLabel o.property) false x)
      ⟨(o.val a, a), o.property.1 a⟩).2 (decide_eq_true rfl)
  right_inv f := by
    apply Subtype.ext
    funext x
    change decide (originOf (fun y => f.property false y) x.val.2 = x.val.1) = f.val x
    exact Bool.eq_iff_iff.2
      (decide_eq_true_iff.trans (originOf_eq_iff (fun y => f.property false y) x))

/-- Two flags at the same vertex, or on the same edge, are joined by at most one step. -/
theorem reflTransGen_of_same {x y : P.Flag}
    (h : x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) :
    Relation.ReflTransGen (Step (pair P.perm₀ P.perm₁)) x y := by
  by_cases hxy : x = y
  · exact hxy ▸ .refl
  · refine .single ?_
    rcases h with h | h
    · have h₂ : y.val.2 ≠ x.val.2 := fun e => hxy (Subtype.ext (Prod.ext h e.symm))
      exact Exists.intro true (Or.inl (eq_σ₁ h.symm h₂))
    · have h₁ : y.val.1 ≠ x.val.1 := fun e => hxy (Subtype.ext (Prod.ext e.symm h))
      exact Exists.intro false (Or.inl (eq_σ₀ h.symm h₁))

/-- A flag lies at an element of `S ⊔ A`: its vertex, or its edge. -/
def At : S ⊕ A → P.Flag → Prop
  | .inl s, x => x.val.1 = s
  | .inr a, x => x.val.2 = a

theorem reflTransGen_of_at {z : S ⊕ A} {x y : P.Flag} (hx : At z x) (hy : At z y) :
    Relation.ReflTransGen (Step (pair P.perm₀ P.perm₁)) x y := by
  cases z with
  | inl s => exact reflTransGen_of_same (Or.inl ((hx : x.val.1 = s).trans (hy : y.val.1 = s).symm))
  | inr a => exact reflTransGen_of_same (Or.inr ((hx : x.val.2 = a).trans (hy : y.val.2 = a).symm))

/-- Two linked elements of `S ⊔ A` carry a common flag. -/
theorem exists_at_of_linked {z z' : S ⊕ A} (h : P.Linked z z') :
    ∃ m : P.Flag, At z m ∧ At z' m := by
  cases z with
  | inl s =>
    cases z' with
    | inl t => exact (h : False).elim
    | inr a => exact ⟨⟨(s, a), h⟩, rfl, rfl⟩
  | inr a =>
    cases z' with
    | inl s => exact ⟨⟨(s, a), h⟩, rfl, rfl⟩
    | inr b => exact (h : False).elim

/-- In a connected polygon, the flag graph is connected. -/
theorem flag_reflTransGen (hP : P.Connected) (x y : P.Flag) :
    Relation.ReflTransGen (Step (pair P.perm₀ P.perm₁)) x y := by
  have key : ∀ z z', Relation.ReflTransGen P.Linked z z' → ∀ x y : P.Flag, At z x → At z' y →
      Relation.ReflTransGen (Step (pair P.perm₀ P.perm₁)) x y := by
    intro z z' h
    induction h with
    | refl => exact fun x y hx hy => reflTransGen_of_at hx hy
    | tail _ hl ih =>
      intro x y hx hy
      obtain ⟨m, hm, hm'⟩ := exists_at_of_linked hl
      exact (ih x m hx hm).trans (reflTransGen_of_at hm' hy)
  exact key (.inl x.val.1) (.inl y.val.1) (hP.2 _ _) x y rfl rfl

/-- **Folder 89, page 20, theorem a).** A connected combinatorial polygon has exactly two
orientations. -/
@[montpellier "89, 19–20"]
theorem ncard_orientations (hP : P.Connected) : Nat.card {o : A → S // P.IsOrientation o} = 2 := by
  obtain ⟨s⟩ := hP.1
  obtain ⟨a, -, -, ha, -, -⟩ := P.two_edges s
  have : Nonempty P.Flag := ⟨⟨(s, a), ha⟩⟩
  obtain ⟨f₀, hf₀⟩ := exists_isOrientation_of_involutions perm₀_mul_self perm₁_mul_self
    perm₀_apply_ne perm₁_apply_ne
  rw [Nat.card_congr orientationEquiv]
  exact (Nat.card_coe_set_eq _).trans (ncard_setOf_isOrientation (flag_reflTransGen hP) hf₀)

end Polygon

end Grothendieck.Folder89
