/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TransfiniteFunctors
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.SetTheory.Ordinal.Family
import Grothendieck.Attr

/-!
# Transfinite sequences and their extensions

Let `P j F c` be a condition on a functor `F` defined on the ordinals `< j` and on a cocone `c` of
`F`. A state is a functor on the ordinals `≤ α`, for a small ordinal `α`, which satisfies the
conditions at every `j ≤ α`. The states are ordered by extension, and the last value of a state is a
functor of the state.

If the condition can be satisfied at the limit ordinals, a small family of tasks, each of which can
be done by extending a state, can be done all at once by one extension. This replaces the
concatenation of transfinite sequences.

## Main results

* `State`, `State.hom`: the states, their order, and the last value;
* `State.exists_succ`: one more step;
* `State.exists_bound`: a small chain of states has an upper bound;
* `State.exists_tasks`: the tasks.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe w v u

open CategoryTheory Limits

namespace Buffalo.TransfiniteFunctors

noncomputable section

variable {C : Type u} [Category.{v} C]

/-- A functor on the ordinals `≤ len` which satisfies the condition `P` at every ordinal
`≤ len`. -/
structure State (P : ∀ (j : Ordinal.{w}) (F : Set.Iio j ⥤ C), Cocone F → Prop) where
  /-- The length. -/
  len : Ordinal.{w}
  /-- The functor. -/
  Φ : Set.Iic len ⥤ C
  cond (i : Ordinal.{w}) (hi : i ≤ len) : P i (lt (resLE hi Φ)) (top (resLE hi Φ))

namespace State

variable {P : ∀ (j : Ordinal.{w}) (F : Set.Iio j ⥤ C), Cocone F → Prop}

/-- The last value. -/
abbrev pt (s : State P) : C := s.Φ.obj ⟨s.len, Set.self_mem_Iic⟩

theorem mk_eq {l : Ordinal.{w}} {Φ Ψ : Set.Iic l ⥤ C} (hΦ hΨ) (h : Φ = Ψ) :
    (⟨l, Φ, hΦ⟩ : State P) = ⟨l, Ψ, hΨ⟩ := by
  subst h
  rfl

/-- The restriction. -/
def res (s : State P) (i : Ordinal.{w}) (hi : i ≤ s.len) : State P :=
  ⟨i, resLE hi s.Φ, fun k hk => s.cond k (hk.trans hi)⟩

instance : Preorder (State P) where
  le s t := ∃ (i : _) (h : i ≤ t.len), t.res i h = s
  le_refl s := ⟨s.len, le_rfl, rfl⟩
  le_trans := by
    rintro _ _ w ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    exact ⟨i, hi.trans hj, rfl⟩

theorem len_le {s t : State P} (h : s ≤ t) : s.len ≤ t.len := by
  obtain ⟨i, hi, rfl⟩ := h
  exact hi

theorem res_len {s t : State P} (h : s ≤ t) : t.res s.len (len_le h) = s := by
  obtain ⟨i, hi, rfl⟩ := h
  rfl

theorem res_le (s : State P) (i : Ordinal.{w}) (hi : i ≤ s.len) : s.res i hi ≤ s := ⟨i, hi, rfl⟩

theorem obj_eq {s t : State P} (h : s ≤ t) : s.pt = t.Φ.obj ⟨s.len, Set.mem_Iic.2 (len_le h)⟩ := by
  obtain ⟨i, hi, rfl⟩ := h
  rfl

/-- The morphism between the last values. -/
def hom {s t : State P} (h : s ≤ t) : s.pt ⟶ t.pt :=
  eqToHom (obj_eq h) ≫ t.Φ.map (homOfLE (len_le h) :
    (⟨s.len, Set.mem_Iic.2 (len_le h)⟩ : Set.Iic t.len) ⟶ ⟨t.len, Set.self_mem_Iic⟩)

theorem hom_res (s : State P) (i : Ordinal.{w}) (hi : i ≤ s.len) :
    hom (s.res_le i hi) = s.Φ.map (homOfLE hi : (⟨i, Set.mem_Iic.2 hi⟩ : Set.Iic s.len) ⟶
      ⟨s.len, Set.self_mem_Iic⟩) := Category.id_comp _

theorem hom_refl (s : State P) : hom (le_refl s) = 𝟙 s.pt :=
  (Category.id_comp _).trans (s.Φ.map_id _)

theorem hom_trans {s t r : State P} (h : s ≤ t) (h' : t ≤ r) :
    hom (h.trans h') = hom h ≫ hom h' := by
  obtain ⟨j, hj, rfl⟩ := h'
  obtain ⟨i, hi, rfl⟩ := h
  refine (hom_res r i (hi.trans hj)).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (hom_res (r.res j hj) i hi) (hom_res r j hj)).symm
  exact r.Φ.map_comp (homOfLE hi : (⟨i, _⟩ : Set.Iic r.len) ⟶ ⟨j, hj⟩) (homOfLE hj)

/-! ## One more step -/

theorem le_len (s : State P) (k : Set.Iio (Order.succ s.len)) : k.val ≤ s.len :=
  Order.lt_succ_iff.1 k.property

/-- The functor on the ordinals `< len + 1`. -/
abbrev below (s : State P) : Set.Iio (Order.succ s.len) ⥤ C :=
  Monotone.functor (f := fun k : Set.Iio (Order.succ s.len) =>
    (⟨k.val, s.le_len k⟩ : Set.Iic s.len)) (fun _ _ h => h) ⋙ s.Φ

/-- The cocone defined by a morphism from the last value. -/
def cocone (s : State P) {Y : C} (m : s.pt ⟶ Y) : Cocone s.below where
  pt := Y
  ι :=
    { app := fun k => s.Φ.map (homOfLE (s.le_len k) :
        (⟨k.val, s.le_len k⟩ : Set.Iic s.len) ⟶ ⟨s.len, Set.self_mem_Iic⟩) ≫ m
      naturality := fun k l f => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (Category.assoc _ _ _).symm.trans ?_
        exact congrArg (· ≫ m) (s.Φ.map_comp _ _).symm }

theorem cocone_app_len (s : State P) {Y : C} (m : s.pt ⟶ Y) :
    (s.cocone m).ι.app ⟨s.len, Set.mem_Iio.2 (Order.lt_succ _)⟩ = m :=
  (congrArg (· ≫ m) (s.Φ.map_id _)).trans (Category.id_comp m)

/-- One more step: every property of the morphism `m` is a property of the morphism between the last
values. -/
theorem exists_succ (s : State P) {Y : C} (m : s.pt ⟶ Y)
    (h : P (Order.succ s.len) s.below (s.cocone m)) :
    ∃ (t : State P) (ht : s ≤ t), t.len = Order.succ s.len ∧
      ∀ Q : ∀ Z, (s.pt ⟶ Z) → Prop, Q Y m → Q t.pt (hom ht) := by
  obtain ⟨Ψ, hΨ⟩ := exists_extension s.below (s.cocone m)
  have h₀ : lt Ψ = s.below := congrArg Sigma.fst hΨ
  let t : State P := ⟨Order.succ s.len, Ψ, fun i hi => by
    obtain rfl | hi := hi.eq_or_lt
    · exact (congrArg (fun p : Σ F : Set.Iio (Order.succ s.len) ⥤ C, Cocone F => P _ p.1 p.2)
        hΨ).mpr h
    · have h₁ : resLE hi.le Ψ = resLE (Order.lt_succ_iff.1 hi) s.Φ := congrArg (resIio hi) h₀
      change P i (lt (resLE hi.le Ψ)) (top (resLE hi.le Ψ))
      rw [h₁]
      exact s.cond i _⟩
  have hs : t.res s.len (Order.le_succ _) = s := by
    have h₁ : resLE (Order.le_succ s.len) Ψ = s.Φ := congrArg (resIio (Order.lt_succ s.len)) h₀
    exact mk_eq _ s.cond h₁
  refine ⟨t, ⟨s.len, Order.le_succ _, hs⟩, rfl, fun Q hQ => ?_⟩
  let M (p : Σ F : Set.Iio (Order.succ s.len) ⥤ C, Cocone F) : Prop :=
    ∀ e : s.pt = p.1.obj ⟨s.len, Set.mem_Iio.2 (Order.lt_succ _)⟩,
      Q p.2.pt (eqToHom e ≫ p.2.ι.app ⟨s.len, Set.mem_Iio.2 (Order.lt_succ _)⟩)
  have hM : M ⟨s.below, s.cocone m⟩ := fun e => by
    have : eqToHom e ≫ (s.cocone m).ι.app ⟨s.len, Set.mem_Iio.2 (Order.lt_succ _)⟩ = m :=
      (Category.id_comp _).trans (s.cocone_app_len m)
    exact this.symm ▸ hQ
  exact (hΨ ▸ hM : M ⟨lt Ψ, top Ψ⟩) _

/-! ## Chains of states -/

theorem res_eq {s t : State P} (h : s ≤ t ∨ t ≤ s) (i : Ordinal.{w}) (hs : i ≤ s.len)
    (ht : i ≤ t.len) : resLE hs s.Φ = resLE ht t.Φ := by
  obtain ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ := h <;> rfl

/-- A small nonempty chain of states has an upper bound, whose length is the upper bound of the
lengths, if the condition can be satisfied at the limit ordinals. -/
theorem exists_bound (hlim : ∀ (j : Ordinal.{w}) (F : Set.Iio j ⥤ C), Order.IsSuccLimit j →
      (∀ i (hi : i < j), P i (lt (resIio hi F)) (top (resIio hi F))) → ∃ c, P j F c)
    {ι : Type w} [Nonempty ι] (s : ι → State P) (hs : ∀ a b, s a ≤ s b ∨ s b ≤ s a) :
    ∃ t : State P, t.len = ⨆ a, (s a).len ∧ ∀ a, s a ≤ t := by
  let l := ⨆ a, (s a).len
  have hl (a : ι) : (s a).len ≤ l := Ordinal.le_iSup (fun a => (s a).len) a
  by_cases h : ∃ a, (s a).len = l
  · obtain ⟨a, ha⟩ := h
    refine ⟨s a, ha, fun b => ?_⟩
    obtain h | h := hs a b
    · have : (s a).len = (s b).len := le_antisymm (len_le h) ((hl b).trans ha.ge)
      obtain ⟨i, hi, e⟩ := h
      have hi' : i = (s b).len := by rw [← this, ← e]; rfl
      subst hi'
      exact ⟨(s a).len, le_rfl, e.symm⟩
    · exact h
  · have h' (a : ι) : (s a).len < l := (hl a).lt_of_ne fun e => h ⟨a, e⟩
    have hx (i : Ordinal.{w}) (hi : i < l) : ∃ a, i < (s a).len := (Ordinal.lt_iSup_iff).1 hi
    have hlim' : Order.IsSuccLimit l := by
      refine ⟨fun hm => ?_, fun i hi => ?_⟩
      · obtain ⟨a⟩ := ‹Nonempty ι›
        exact (hm.not_lt) (h' a)
      · obtain ⟨a, ha⟩ := hx i hi.lt
        exact hi.2 ha (h' a)
    choose f hf using hx
    obtain ⟨F, hF⟩ := exists_glue (fun i hi => resLE (hf i hi).le (s (f i hi)).Φ)
      fun i k hi hk => res_eq (hs _ _) k (hk.trans (hf i hi).le) (hf k (hk.trans_lt hi)).le
    obtain ⟨c, hc⟩ := hlim l F hlim' fun i hi => by
      rw [hF i hi]
      exact (s (f i hi)).cond i _
    obtain ⟨Ψ, hΨ⟩ := exists_extension F c
    have h₀ : lt Ψ = F := congrArg Sigma.fst hΨ
    have h₁ (i) (hi : i < l) : resLE hi.le Ψ = resLE (hf i hi).le (s (f i hi)).Φ :=
      (congrArg (resIio hi) h₀).trans (hF i hi)
    let t : State P := ⟨l, Ψ, fun i hi => by
      obtain rfl | hi := hi.eq_or_lt
      · exact (congrArg (fun p : Σ F : Set.Iio l ⥤ C, Cocone F => P _ p.1 p.2) hΨ).mpr hc
      · change P i (lt (resLE hi.le Ψ)) (top (resLE hi.le Ψ))
        rw [h₁ i hi]
        exact (s (f i hi)).cond i _⟩
    refine ⟨t, rfl, fun a => ⟨(s a).len, hl a, ?_⟩⟩
    have h₂ : resLE (hl a) Ψ = (s a).Φ := (h₁ _ (h' a)).trans (res_eq (hs _ _) _ _ le_rfl)
    exact mk_eq _ (s a).cond h₂

/-! ## Tasks -/

/-- **The tasks.** Let `A` be a small well-ordered set of tasks. Suppose that every extension of the
state `s₀` in which the tasks before `a` are done has an extension in which `a` is done, and that
a task which is done in a state is done in its extensions. Then `s₀` has an extension in which all
the tasks are done. -/
theorem exists_tasks (hlim : ∀ (j : Ordinal.{w}) (F : Set.Iio j ⥤ C), Order.IsSuccLimit j →
      (∀ i (hi : i < j), P i (lt (resIio hi F)) (top (resIio hi F))) → ∃ c, P j F c)
    {A : Type w} [LinearOrder A] [WellFoundedLT A] (s₀ : State P) (T : A → ∀ s, s₀ ≤ s → Prop)
    (mono : ∀ a s t (h : s₀ ≤ s) (h' : s ≤ t), T a s h → T a t (h.trans h'))
    (hT : ∀ a s (h : s₀ ≤ s), (∀ b < a, T b s h) → ∃ (t : State P) (h' : s ≤ t),
      T a t (h.trans h')) :
    ∃ (t : State P) (h : s₀ ≤ t), ∀ a, T a t h := by
  let X := {p : LowerSet A × State P // ∃ h : s₀ ≤ p.2, ∀ a ∈ p.1, T a p.2 h}
  let r (x y : X) : Prop := x = y ∨ (x.val.1 < y.val.1 ∧ x.val.2 ≤ y.val.2)
  have hr {x y z : X} : r x y → r y z → r x z := by
    rintro (rfl | ⟨h₁, h₂⟩) (rfl | ⟨h₃, h₄⟩)
    exacts [.inl rfl, .inr ⟨h₃, h₄⟩, .inr ⟨h₁, h₂⟩, .inr ⟨h₁.trans h₃, h₂.trans h₄⟩]
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := r) (fun c hc => by
    by_cases hx : ∃ x ∈ c, ∀ y ∈ c, y.val.1 ≤ x.val.1
    · obtain ⟨x, hx, h⟩ := hx
      refine ⟨x, fun y hy => ?_⟩
      by_cases e : y = x
      · exact .inl e
      · obtain h' | h' := hc hy hx e
        · exact h'
        · obtain h' | h' := h'
          exacts [.inl h'.symm, (h'.1.not_ge (h y hy)).elim]
    · push Not at hx
      by_cases hn : c.Nonempty
      · have hc₀ : Nonempty c := hn.to_subtype
        have hinj : Function.Injective (fun x : c => x.val.val.1) := fun x y e => by
          by_contra hne
          obtain h | h := hc x.property y.property fun h => hne (Subtype.ext h)
          · obtain h | h := h
            exacts [hne (Subtype.ext h), h.1.ne e]
          · obtain h | h := h
            exacts [hne (Subtype.ext h.symm), h.1.ne e.symm]
        have : Small.{w} c := small_of_injective hinj
        have : Nonempty (Shrink.{w} c) := (equivShrink.{w} c).nonempty_congr.1 hc₀
        let e := (equivShrink.{w} c).symm
        obtain ⟨t, -, ht⟩ := exists_bound hlim (fun a : Shrink.{w} c => (e a).val.val.2)
          fun a b => by
            by_cases hab : (e a).val = (e b).val
            · exact .inl (by rw [hab])
            · obtain h | h := hc (e a).property (e b).property hab
              · obtain h | h := h
                exacts [(hab h).elim, .inl h.2]
              · obtain h | h := h
                exacts [(hab h.symm).elim, .inr h.2]
        have ht' (x : X) (hx : x ∈ c) : x.val.2 ≤ t := by
          have := ht (equivShrink _ ⟨x, hx⟩)
          rwa [show e (equivShrink _ ⟨x, hx⟩) = ⟨x, hx⟩ from
            (equivShrink _).symm_apply_apply _] at this
        obtain ⟨x₀, hx₀⟩ := hn
        refine ⟨⟨(⨆ x : c, x.val.val.1, t), x₀.property.1.trans (ht' x₀ hx₀), fun a ha => ?_⟩,
          fun y hy => .inr ⟨?_, ht' y hy⟩⟩
        · obtain ⟨x, hx⟩ := LowerSet.mem_iSup_iff.1 ha
          obtain ⟨h, h'⟩ := x.val.property
          exact mono a _ _ h (ht' x.val x.property) (h' a hx)
        · obtain ⟨z, hz, hz'⟩ := hx y hy
          exact lt_of_le_not_ge (le_iSup (fun x : c => x.val.val.1) ⟨y, hy⟩) fun h =>
            hz'.not_ge ((le_iSup (fun x : c => x.val.val.1) ⟨z, hz⟩).trans h)
      · exact ⟨⟨(⊥, s₀), le_rfl, fun a ha => (LowerSet.notMem_bot ha).elim⟩, fun y hy =>
          (hn ⟨y, hy⟩).elim⟩) hr
  obtain ⟨⟨B, s⟩, hs, hB⟩ := m
  by_cases h : ∀ a, a ∈ B
  · exact ⟨s, hs, fun a => hB a (h a)⟩
  · push Not at h
    obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := A)) {a | a ∉ B} h
    have hb (b : A) (hb : b < a) : b ∈ B := by
      by_contra h
      exact hmin b h hb
    obtain ⟨t, ht, hT'⟩ := hT a s hs fun b h => hB b (hb b h)
    let x : X := ⟨(B ⊔ LowerSet.Iic a, t), hs.trans ht, fun b h => by
      obtain h | h := h
      · exact mono b _ _ hs ht (hB b h)
      · obtain h | rfl := (LowerSet.mem_Iic_iff.1 h).lt_or_eq
        exacts [mono b _ _ hs ht (hB b (hb b h)), hT']⟩
    have hlt : B < B ⊔ LowerSet.Iic a := lt_of_le_not_ge le_sup_left fun h =>
      ha (h (.inr (LowerSet.mem_Iic_iff.2 le_rfl)))
    obtain h | h := hm x (.inr ⟨hlt, ht⟩)
    · exact (hlt.ne (congrArg (fun x : X => x.val.1) h).symm).elim
    · exact (hlt.not_gt h.1).elim

end State

end

end Buffalo.TransfiniteFunctors
