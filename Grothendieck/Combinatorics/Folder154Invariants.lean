/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder154Moves
import Grothendieck.Attr

/-!
# Folder 154, page 8: what the moves of maps keep

`Folder154Moves` joins the maps `𝒳₀, 𝒳₁, 𝒳₁'`, and the maps `𝒳₂, 𝒳₃`, by elementary moves. Here each
of the moves is shown to keep the Euler characteristic, orientability and connectedness of finite
maps, so that `SameSurface` distinguishes surfaces.

## Main results

* `Contract.euler_eq`, `Contract.orientable_iff`, `Contract.connected_iff`: contraction of edges;
  there is one vertex less for each edge (`Contract.card_vtx`) and the faces are kept. The erasure
  of edges is the contraction in the dual map (`euler_dual`, `orientable_dual`, `connected_dual`);
* `Collapse.euler_eq`, `Collapse.orientable_iff`, `Collapse.connected_iff`: two-sided faces;
* `star_euler`, `star_orientable_iff`, `star_connected_iff`: a vertex inside faces;
* `SameSurface.invariants`: these invariants are the same for two maps joined by moves, if one of
  the two is finite, and then so is the other;
* `not_sameSurface_X₀_X₂`: with a supersingular position, `𝒳₀` and `𝒳₂` are not joined by moves.

## What is not proved

That the moves keep the surface up to homeomorphism, and that two connected maps with the same
invariants are joined by moves (the classification of surfaces).

## References

* A. Grothendieck, Folder 154, p. 8 (reading `transcripts/154/154.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder154Moves

open Folder80Maps2 Folder154Surfaces Function

universe u

/-! ## Orbits -/

/-- All the orbits, as the orbits of the flags with an empty condition. -/
theorem card_true {T : Type*} (g h : T → T) :
    Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ True} = Nat.card (Orb g h) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q; exact ⟨x, rfl, trivial⟩)

/-- The orbits formed of flags which satisfy a condition are those of the involutions on the set of
these flags. -/
theorem card_quot {T U : Type*} {g h : T → T} {P : T → Prop} (hg : ∀ x, P (g x) ↔ P x)
    (hh : ∀ x, P (h x) ↔ P x) {k l : U → U} {Q : U → Prop} (hk : ∀ x, Q (k x) ↔ Q x)
    (hl : ∀ x, Q (l x) ↔ Q x) (i : {x // P x} ≃ {x // Q x})
    (ik : ∀ x : {x // P x}, (i ⟨g x, (hg x).2 x.property⟩).val = k (i x))
    (il : ∀ x : {x // P x}, (i ⟨h x, (hh x).2 x.property⟩).val = l (i x)) :
    Nat.card (Quot fun x y : {x // P x} => y.val = g x ∨ y.val = h x) =
      Nat.card {q : Orb k l // ∃ x, Quot.mk _ x = q ∧ Q x} := by
  let R : {x // P x} → {x // P x} → Prop := fun x y => y.val = g x ∨ y.val = h x
  let G : Quot R → Orb k l := Quot.lift (fun x => Quot.mk _ (i x).val) (by
    rintro x ⟨y, hy⟩ (e | e) <;> change y = _ at e <;> subst e
    · exact Quot.sound (.inl (ik x))
    · exact Quot.sound (.inr (il x)))
  refine Nat.card_eq_of_bijective (fun q => ⟨G q, by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q; exact ⟨_, rfl, (i x).property⟩⟩) ⟨?_, ?_⟩
  · intro p q e
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    have e' : (Quot.mk _ (i x).val : Orb k l) = Quot.mk _ (i y).val := congrArg Subtype.val e
    have := (eqvGen_iff (fun t => ∃ ht : Q t, Quot.mk R (i.symm ⟨t, ht⟩) = Quot.mk R y) ?_
      (Quot.eqvGen_exact e')).2 ⟨(i y).property, by simp⟩
    · obtain ⟨_, h⟩ := this; simpa using h
    · have s : ∀ {m : T → T} {n : U → U} (hm : ∀ x, P (m x) ↔ P x) (hn : ∀ x, Q (n x) ↔ Q x)
          (_ : ∀ x : {x // P x}, (i ⟨m x, (hm x).2 x.property⟩).val = n (i x))
          (_ : ∀ x y : {x // P x}, y.val = m x → R x y) (t : U) (ht : Q t),
          Quot.mk R (i.symm ⟨n t, (hn t).2 ht⟩) = Quot.mk R (i.symm ⟨t, ht⟩) := by
        intro m n hm hn im w t ht
        have : i.symm ⟨n t, (hn t).2 ht⟩ =
            ⟨m (i.symm ⟨t, ht⟩), (hm _).2 (i.symm ⟨t, ht⟩).property⟩ := by
          rw [Equiv.symm_apply_eq]; exact Subtype.ext (by rw [im, Equiv.apply_symm_apply])
        rw [this]; exact (Quot.sound (w _ _ rfl)).symm
      have s1 := s hg hk ik fun _ _ => .inl
      have s2 := s hh hl il fun _ _ => .inr
      rintro t u (rfl | rfl)
      · exact ⟨fun ⟨ht, h⟩ => ⟨(hk t).2 ht, (s1 t ht).trans h⟩,
          fun ⟨ht, h⟩ => ⟨(hk t).1 ht, (s1 t ((hk t).1 ht)).symm.trans h⟩⟩
      · exact ⟨fun ⟨ht, h⟩ => ⟨(hl t).2 ht, (s2 t ht).trans h⟩,
          fun ⟨ht, h⟩ => ⟨(hl t).1 ht, (s2 t ((hl t).1 ht)).symm.trans h⟩⟩
  · rintro ⟨q, x, rfl, hx⟩
    exact ⟨Quot.mk _ (i.symm ⟨x, hx⟩), Subtype.ext (by
      change Quot.mk _ (i (i.symm ⟨x, hx⟩)).val = _; rw [Equiv.apply_symm_apply])⟩

/-- Orbits in two sets with the same involutions on the flags which satisfy `P` and `P'`. -/
theorem card_part {T T' : Type*} {g h : T → T} {g' h' : T' → T'} {P : T → Prop} {P' : T' → Prop}
    (hg : ∀ x, P (g x) ↔ P x) (hh : ∀ x, P (h x) ↔ P x) (hg' : ∀ x, P' (g' x) ↔ P' x)
    (hh' : ∀ x, P' (h' x) ↔ P' x) (e : {x // P x} ≃ {x // P' x})
    (eg : ∀ x : {x // P x}, (e ⟨g x, (hg x).2 x.property⟩).val = g' (e x))
    (eh : ∀ x : {x // P x}, (e ⟨h x, (hh x).2 x.property⟩).val = h' (e x)) :
    Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ P x} =
      Nat.card {q : Orb g' h' // ∃ x, Quot.mk _ x = q ∧ P' x} :=
  (card_quot hg hh hg hh (Equiv.refl _) (fun _ => rfl) fun _ => rfl).symm.trans
    (card_quot hg hh hg' hh' e eg eh)

theorem card_split {T : Type*} [Finite T] (P : T → Prop) :
    Nat.card T = Nat.card {x // P x} + Nat.card {x // ¬ P x} := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P)]

theorem card_compl {T T' : Type*} {P : T → Prop} {f : T' → T} (hf : Injective f)
    (hr : ∀ x, ¬ P x ↔ ∃ d, f d = x) : Nat.card T' = Nat.card {x // ¬ P x} :=
  Nat.card_congr ((Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun x => (hr x).symm))

/-! ## Contraction of edges -/

section Contraction

variable {D D' : Type*} {M : GMap D} {N : GMap D'}

theorem Through.not_mem {E : D → Prop} {x y : D} (h : Through M E x y) : ¬ E y := by
  induction h with
  | stop _ h => exact h
  | next _ _ _ _ ih => exact ih

theorem Through.unique {E : D → Prop} {x y z : D} (h : Through M E x y) (h' : Through M E x z) :
    y = z := by
  induction h with
  | stop x h => cases h' with
    | stop => rfl
    | next _ _ hx => exact absurd hx h
  | next x y hx _ ih => cases h' with
    | stop _ h => exact absurd hx h
    | next _ _ _ h' => exact ih h'

namespace Contract

variable (C : Contract M N)

theorem exists_through (x : D) : ∃ d, Through M C.E x (C.f d) := by
  by_cases h : C.E x
  · obtain ⟨y, hy⟩ := C.stops x h
    obtain ⟨d, rfl⟩ := (C.f_range y).1 hy.not_mem
    exact ⟨d, hy⟩
  · obtain ⟨d, rfl⟩ := (C.f_range x).1 h
    exact ⟨d, .stop _ h⟩

/-- The flag of `N` where one arrives from a flag of `M`. -/
noncomputable def proj (x : D) : D' := (C.exists_through x).choose

theorem through_proj (x : D) : Through M C.E x (C.f (C.proj x)) := (C.exists_through x).choose_spec

theorem proj_eq {x : D} {d : D'} (h : Through M C.E x (C.f d)) : C.proj x = d :=
  C.f_inj ((C.through_proj x).unique h)

theorem not_mem_f (d : D') : ¬ C.E (C.f d) := (C.f_range _).2 ⟨d, rfl⟩

theorem proj_f (d : D') : C.proj (C.f d) = d := C.proj_eq (.stop _ (C.not_mem_f d))

theorem proj_next {x : D} (h : C.E x) : C.proj (M.a1 (M.a0 x)) = C.proj x :=
  (C.proj_eq (.next _ _ h (C.through_proj _))).symm

theorem through_a1 {x : D} {d e : D'} (h : Through M C.E x (C.f d))
    (h' : Through M C.E (M.a1 x) (C.f e)) : N.a1 e = d := by
  generalize hx : M.a1 x = w at h'
  generalize hu : C.f e = u at h'
  induction h' generalizing x with
  | stop w hw =>
    have := C.f_a1 e
    rw [hu, ← hx, M.a1_a1] at this
    exact C.f_inj (this.unique h)
  | next w u hw _ ih =>
    subst hx
    refine ih (x := M.a0 (M.a1 x)) (.next _ _ ((C.E_a0 _).2 hw) ?_) rfl hu
    rwa [M.a0_a0, M.a1_a1]

theorem proj_a1 (x : D) : C.proj (M.a1 x) = N.a1 (C.proj x) := by
  have := C.through_a1 (C.through_proj x) (C.through_proj (M.a1 x))
  rw [← this, N.a1_a1]

theorem proj_a0 {x : D} (h : ¬ C.E x) : C.proj (M.a0 x) = N.a0 (C.proj x) := by
  obtain ⟨d, rfl⟩ := (C.f_range x).1 h
  rw [← C.f_a0, C.proj_f, C.proj_f]

theorem proj_a0' {x : D} (h : C.E x) : C.proj (M.a0 x) = N.a1 (C.proj x) := by
  rw [← C.proj_next h, C.proj_a1, N.a1_a1]

/-- A function on `N` which `a1` and `a2` change by an involution extends to `M`. The point is a
contracted edge: one goes from `z` to `a2 z` the other way around its leaf. -/
theorem ext_a2 [Finite D] {A : Type*} (G : D' → A) (i : A → A) (hi : ∀ a, i (i a) = a)
    (h1 : ∀ d, G (N.a1 d) = i (G d)) (h2 : ∀ d, G (N.a2 d) = i (G d)) (x : D) :
    G (C.proj (M.a2 x)) = i (G (C.proj x)) := by
  have h2' : ∀ {x}, ¬ C.E x → G (C.proj (M.a2 x)) = i (G (C.proj x)) := by
    intro x h
    obtain ⟨d, rfl⟩ := (C.f_range x).1 h
    rw [← C.f_a2, C.proj_f, C.proj_f, h2]
  by_cases h : C.E x
  · obtain ⟨z, hz, -, hu⟩ := C.leaf x h
    have key : G (C.proj (M.a2 z)) = i (G (C.proj z)) := by
      have I := invols_vtx M
      have hp := ord_pos M z
      have hv : ∀ k, M.vtx (M.a1 ((rot M.a1 M.a2)^[k] z)) = M.vtx z := by
        intro k
        induction k with
        | zero => exact GMap.vtx_a1 z
        | succ k ih => rw [iterate_succ_apply', GMap.vtx_a1, rot, GMap.vtx_a2, ih]
      have hk : ∀ k < ord M z, G (C.proj ((rot M.a1 M.a2)^[k] z)) = G (C.proj z) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          have hE : ¬ C.E (M.a1 ((rot M.a1 M.a2)^[k] z)) := by
            intro hE
            rcases hu _ hE (hv k) with e | e
            · exact I.g_rot_ne k z e
            · have : IsPeriodicPt (rot M.a1 M.a2) (k + 1) z := by
                rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply', rot, e, M.a2_a2]
              exact not_le.2 hk (this.minimalPeriod_le k.succ_pos)
          rw [iterate_succ_apply', rot, h2' hE, C.proj_a1, h1, hi, ih (by omega)]
      have e : M.a2 z = M.a1 ((rot M.a1 M.a2)^[ord M z - 1] z) := by
        have : rot M.a1 M.a2 ((rot M.a1 M.a2)^[ord M z - 1] z) = z := by
          rw [← iterate_succ_apply' (rot M.a1 M.a2), show (ord M z - 1).succ = ord M z by omega]
          exact iterate_minimalPeriod
        rw [← GMap.a2_eq_iff.1 this]
      rw [e, C.proj_a1, h1, hk _ (by omega)]
    rcases hz with rfl | rfl
    · exact key
    · have hx' := (C.E_a2 x).2 h
      rw [← M.a0_a2, C.proj_a0' hx', C.proj_a0' h, h1, h1] at key
      exact (hi _).symm.trans ((congrArg i key).trans (hi _))
  · exact h2' h

theorem joined_through {x y : D} (h : Through M C.E x y) : Joined M x y := by
  induction h with
  | stop => exact .refl _
  | next x y _ _ ih =>
    exact (Relation.EqvGen.rel _ _ (.inl rfl)).trans _ _ _
      ((Relation.EqvGen.rel _ _ (.inr (.inl rfl))).trans _ _ _ ih)

include C in
theorem connected_iff [Finite D] : Connected M ↔ Connected N := by
  constructor
  · intro hM
    refine connected_of (N := N) C.proj C.f hM ?_ ?_ ?_ ?_
    · intro x
      by_cases h : C.E x
      · rw [C.proj_a0' h]; exact .rel _ _ (.inr (.inl rfl))
      · rw [C.proj_a0 h]; exact .rel _ _ (.inl rfl)
    · intro x; rw [C.proj_a1]; exact .rel _ _ (.inr (.inl rfl))
    · intro x
      have := C.ext_a2 (Quot.mk fun x y => y = N.a0 x ∨ y = N.a1 x ∨ y = N.a2 x) id (fun _ => rfl)
        (fun d => (Quot.sound (.inr (.inl rfl))).symm)
        (fun d => (Quot.sound (.inr (.inr rfl))).symm) x
      exact Quot.eqvGen_exact this.symm
    · intro t; rw [C.proj_f]; exact .refl _
  · intro hN
    refine connected_of (N := M) C.f C.proj hN ?_ ?_ ?_ fun t => C.joined_through (C.through_proj t)
    · intro d; rw [C.f_a0]; exact .rel _ _ (.inl rfl)
    · exact fun d => (Relation.EqvGen.rel _ _ (.inr (.inl rfl))).trans _ _ _
        (C.joined_through (C.f_a1 d))
    · intro d; rw [C.f_a2]; exact .rel _ _ (.inr (.inr rfl))

include C in
theorem orientable_iff [Finite D] : Orientable M ↔ Orientable N := by
  constructor
  · rintro ⟨s, hs⟩
    have hT : ∀ {x y}, Through M C.E x y → s y = s x := by
      intro x y h
      induction h with
      | stop => rfl
      | next x y _ _ ih => rw [ih, (hs _).2.1, (hs _).1, Bool.not_not]
    refine ⟨fun d => s (C.f d), fun d => ?_⟩
    beta_reduce
    rw [C.f_a0, hT (C.f_a1 d), C.f_a2]; exact hs _
  · rintro ⟨s, hs⟩
    refine ⟨fun x => s (C.proj x), fun x => ⟨?_, by beta_reduce; rw [C.proj_a1, (hs _).2.1],
      C.ext_a2 s not Bool.not_not (fun d => (hs d).2.1) (fun d => (hs d).2.2) x⟩⟩
    beta_reduce
    by_cases h : C.E x
    · rw [C.proj_a0' h, (hs _).2.1]
    · rw [C.proj_a0 h, (hs _).1]

include C in
/-- The flags met until one leaves `E` are finite in number. -/
theorem finite_iff : Finite D ↔ Finite D' := by
  refine ⟨fun _ => Finite.of_injective C.f C.f_inj, fun _ => ?_⟩
  have h1 : ∀ {x y}, Through M C.E x y → ∃ s : Set D, s.Finite ∧ x ∈ s ∧
      ∀ w ∈ s, C.E w → M.a1 (M.a0 w) ∈ s := by
    intro x y h
    induction h with
    | stop x h => exact ⟨{x}, Set.finite_singleton x, rfl, by rintro w rfl hw; exact absurd hw h⟩
    | next x y _ _ ih =>
      obtain ⟨s, hs, hx, hc⟩ := ih
      refine ⟨insert x s, hs.insert x, .inl rfl, ?_⟩
      rintro w (rfl | hw) hE
      exacts [.inr hx, .inr (hc w hw hE)]
  have h2 : ∀ {w u}, Through M C.E w u → ∀ s : Set D, M.a1 u ∈ s →
      (∀ w ∈ s, C.E w → M.a1 (M.a0 w) ∈ s) → M.a1 w ∈ s := by
    intro w u h
    induction h with
    | stop => exact fun _ h _ => h
    | next w u hw _ ih =>
      intro s hu hc
      have := hc _ (ih s hu hc)
      rw [M.a1_a1, M.a0_a0] at this
      exact this ((C.E_a0 w).2 hw)
  choose s hs hm hc using fun d => h1 (C.f_a1 d)
  refine Set.finite_univ_iff.1 ((Set.finite_iUnion hs).subset fun x _ => Set.mem_iUnion.2
    ⟨C.proj (M.a1 x), ?_⟩)
  have := h2 (C.through_proj (M.a1 x)) (s (C.proj (M.a1 x))) (hm _) (hc _)
  rwa [M.a1_a1] at this

theorem face_through {x y : D} (h : Through M C.E x y) : M.face y = M.face x := by
  induction h with
  | stop => rfl
  | next x y _ _ ih => rw [ih, GMap.face_a1, GMap.face_a0]

include C in
/-- The faces are kept. -/
theorem card_face : Nat.card M.Face = Nat.card N.Face := by
  refine (card_true _ _).symm.trans (card_orb_congr (fun _ => True) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) C.f C.proj (fun _ => trivial) C.proj_f
    (fun x _ => C.face_through (C.through_proj x)) ?_ ?_ ?_ ?_)
  · intro d; rw [C.f_a0]; exact GMap.face_a0 _
  · exact fun d => (C.face_through (C.f_a1 d)).trans (GMap.face_a1 _)
  · intro x _
    by_cases h : C.E x
    · rw [C.proj_a0' h]; exact GMap.face_a1 _
    · rw [C.proj_a0 h]; exact GMap.face_a0 _
  · intro x _; rw [C.proj_a1]; exact GMap.face_a1 _

/-- The contracted edges. -/
abbrev Edges : Type _ := {q : M.Edge // ∃ x, Quot.mk _ x = q ∧ C.E x}

theorem card_edge [Finite D] : Nat.card M.Edge = Nat.card N.Edge + Nat.card C.Edges := by
  have := C.finite_iff.1 ‹_›
  have h1 := Folder154Surfaces.card_edge M
  have h2 := Folder154Surfaces.card_edge N
  have h3 := card_orb_const (invols_edge M) C.E C.E_a0 C.E_a2 (k := 2) (by decide) fun d _ =>
    minimalPeriod_eq_prime (by
      change M.a2 (M.a0 (M.a2 (M.a0 d))) = d
      rw [M.a0_a2, M.a2_a2, M.a0_a0]) fun h => M.a02_ne d ((M.a0_a2 d).trans h)
  have h4 := card_split C.E
  have h5 := card_compl C.f_inj C.f_range
  change _ = _ + Nat.card {q : Orb M.a0 M.a2 // ∃ x, Quot.mk _ x = q ∧ C.E x}
  omega

theorem exists_leaf (e : C.Edges) : ∃ z, M.edge z = e.val ∧ C.E z ∧
    M.vtx (M.a0 z) ≠ M.vtx z ∧ ∀ y, C.E y → M.vtx y = M.vtx z → y = z ∨ y = M.a2 z := by
  obtain ⟨q, x, rfl, hx⟩ := e
  obtain ⟨z, rfl | rfl, h⟩ := C.leaf x hx
  exacts [⟨_, rfl, hx, h⟩, ⟨_, GMap.edge_a0 x, (C.E_a0 x).2 hx, h⟩]

/-- **One vertex less for each contracted edge**: the vertices of `N` are those of `M` which are not
the chosen leaf of an edge. -/
theorem card_vtx [Finite D] : Nat.card M.Vtx = Nat.card N.Vtx + Nat.card C.Edges := by
  classical
  choose l hl hE hne hu using C.exists_leaf
  have hinj : Injective fun e => M.vtx (l e) := by
    intro e e' h
    refine Subtype.ext ?_
    rw [← hl, ← hl]
    rcases hu e' _ (hE e) h with h | h <;> rw [h]
    exact GMap.edge_a2 _
  let R : M.Vtx → M.Vtx := fun v =>
    if h : ∃ e, M.vtx (l e) = v then M.vtx (M.a0 (l h.choose)) else v
  have R1 : ∀ e, R (M.vtx (l e)) = M.vtx (M.a0 (l e)) := by
    intro e
    have h : ∃ e', M.vtx (l e') = M.vtx (l e) := ⟨e, rfl⟩
    change (if h : _ then _ else _) = _
    rw [dite_eq_left h, hinj h.choose_spec]
  have N1 : ∀ e, ¬ ∃ e', M.vtx (l e') = M.vtx (M.a0 (l e)) := by
    rintro e ⟨e', h⟩
    have hE' := (C.E_a0 _).2 (hE e)
    have : e = e' := Subtype.ext (by
      rw [← hl, ← hl]
      rcases hu e' _ hE' h.symm with h | h
      · rw [← h, GMap.edge_a0]
      · rw [← GMap.edge_a2 (l e'), ← h, GMap.edge_a0])
    subst this; exact hne e h.symm
  have R2 : ∀ v, (¬ ∃ e, M.vtx (l e) = v) → R v = v := fun v h => dite_eq_right h
  have R3 : ∀ v, ¬ ∃ e, M.vtx (l e) = R v := by
    intro v
    by_cases h : ∃ e, M.vtx (l e) = v
    · obtain ⟨e, rfl⟩ := h; rw [R1]; exact N1 e
    · rwa [R2 v h]
  have Ra0 : ∀ x, C.E x → R (M.vtx (M.a0 x)) = R (M.vtx x) := by
    intro x hx
    generalize he : (⟨M.edge x, x, rfl, hx⟩ : C.Edges) = e
    have : M.edge x = M.edge (l e) := by rw [hl, ← he]
    have hR := (R2 _ (N1 e)).trans (R1 e).symm
    rcases GMap.edge_eq.1 this with h | h | h | h <;> rw [h] <;>
      simp only [M.a0_a2, M.a0_a0, GMap.vtx_a2, hR]
  have Rt : ∀ {x y}, Through M C.E x y → R (M.vtx y) = R (M.vtx x) := by
    intro x y h
    induction h with
    | stop => rfl
    | next x y hx _ ih => rw [ih, GMap.vtx_a1, Ra0 x hx]
  let F : M.Vtx → N.Vtx := Quot.lift (fun x => N.vtx (C.proj x)) (by
    rintro x y (rfl | rfl)
    · rw [C.proj_a1, GMap.vtx_a1]
    · exact (C.ext_a2 N.vtx id (fun _ => rfl) GMap.vtx_a1 GMap.vtx_a2 x).symm)
  let H : N.Vtx → M.Vtx := Quot.lift (fun d => R (M.vtx (C.f d))) (by
    rintro d e (rfl | rfl)
    · rw [Rt (C.f_a1 d), GMap.vtx_a1]
    · rw [C.f_a2, GMap.vtx_a2])
  have HF : ∀ v, H (F v) = R v := by
    intro v; obtain ⟨x, rfl⟩ := Quot.exists_rep v; exact Rt (C.through_proj x)
  have Fa0 : ∀ x, C.E x → F (M.vtx (M.a0 x)) = F (M.vtx x) := by
    intro x hx
    change N.vtx (C.proj (M.a0 x)) = N.vtx (C.proj x)
    rw [C.proj_a0' hx, GMap.vtx_a1]
  have FR : ∀ v, F (R v) = F v := by
    intro v
    by_cases h : ∃ e, M.vtx (l e) = v
    · obtain ⟨e, rfl⟩ := h; rw [R1, Fa0 _ (hE e)]
    · rw [R2 v h]
  have FH : ∀ v, F (H v) = v := by
    intro v; obtain ⟨d, rfl⟩ := Quot.exists_rep v
    exact (FR _).trans (congrArg N.vtx (C.proj_f d))
  have c1 : Nat.card {v // ¬ ∃ e, M.vtx (l e) = v} = Nat.card N.Vtx :=
    Nat.card_congr
      { toFun := fun v => F v.val
        invFun := fun v => ⟨R (H v), R3 _⟩
        left_inv := fun v => Subtype.ext (by
          change R (H (F v.val)) = v.val
          rw [HF, R2 _ (R3 _), R2 _ v.property])
        right_inv := fun v => by change F (R (H v)) = v; rw [FR, FH] }
  rw [← c1, Nat.card_congr (Equiv.ofInjective _ hinj), add_comm]
  exact card_split _

include C in
/-- **A contraction keeps the Euler characteristic.** -/
theorem euler_eq [Finite D] : M.euler = N.euler := by
  rw [GMap.euler, GMap.euler, C.card_vtx, C.card_edge, C.card_face]; push_cast; ring

end Contract

end Contraction

/-! ## The dual map -/

section Dual

variable {D : Type*} (M : GMap D)

theorem card_orb_swap {T : Type*} (g h : T → T) : Nat.card (Orb g h) = Nat.card (Orb h g) :=
  Nat.card_congr (Quot.congrRight fun _ _ => or_comm)

theorem euler_dual : (dual M).euler = M.euler := by
  have h1 : Nat.card (dual M).Vtx = Nat.card M.Face := card_orb_swap M.a1 M.a0
  have h2 : Nat.card (dual M).Edge = Nat.card M.Edge := card_orb_swap M.a2 M.a0
  have h3 : Nat.card (dual M).Face = Nat.card M.Vtx := card_orb_swap M.a2 M.a1
  rw [GMap.euler, GMap.euler, h1, h2, h3]; ring

theorem orientable_dual : Orientable (dual M) ↔ Orientable M :=
  ⟨fun ⟨s, hs⟩ => ⟨s, fun d => ⟨(hs d).2.2, (hs d).2.1, (hs d).1⟩⟩,
    fun ⟨s, hs⟩ => ⟨s, fun d => ⟨(hs d).2.2, (hs d).2.1, (hs d).1⟩⟩⟩

theorem connected_dual : Connected (dual M) ↔ Connected M := by
  have h : (fun x y => y = (dual M).a0 x ∨ y = (dual M).a1 x ∨ y = (dual M).a2 x) =
      fun x y => y = M.a0 x ∨ y = M.a1 x ∨ y = M.a2 x := by
    ext x y; change (y = M.a2 x ∨ y = M.a1 x ∨ y = M.a0 x) ↔ _; tauto
  rw [Connected, Connected, h]

end Dual

/-! ## Flattening of two-sided faces -/

namespace Collapse

variable {D D' : Type*} {M : GMap D} {N : GMap D'} (C : Collapse M N)

theorem not_mem_f (d : D') : ¬ C.B (C.f d) := (C.f_range _).2 ⟨d, rfl⟩

theorem exists_proj (x : D) : ∃ d, (C.B x → C.f d = M.a2 x) ∧ (¬ C.B x → C.f d = x) := by
  by_cases h : C.B x
  · obtain ⟨d, hd⟩ := (C.f_range _).1 (C.B_a2 x h)
    exact ⟨d, fun _ => hd, fun h' => absurd h h'⟩
  · obtain ⟨d, hd⟩ := (C.f_range _).1 h
    exact ⟨d, fun h' => absurd h' h, fun _ => hd⟩

/-- The flag of `N` which comes from a flag of `M`, across the edge for a flattened face. -/
noncomputable def proj (x : D) : D' := (C.exists_proj x).choose

theorem f_proj {x : D} (h : C.B x) : C.f (C.proj x) = M.a2 x := (C.exists_proj x).choose_spec.1 h
theorem f_proj' {x : D} (h : ¬ C.B x) : C.f (C.proj x) = x := (C.exists_proj x).choose_spec.2 h
theorem proj_f (d : D') : C.proj (C.f d) = d := C.f_inj (C.f_proj' (C.not_mem_f d))

theorem proj_a0 (x : D) : C.proj (M.a0 x) = N.a0 (C.proj x) := by
  refine C.f_inj ?_
  rw [C.f_a0]
  by_cases h : C.B x
  · rw [C.f_proj h, C.f_proj ((C.B_a0 x).2 h), M.a0_a2]
  · rw [C.f_proj' h, C.f_proj' (mt (C.B_a0 x).1 h)]

theorem proj_a1 {x : D} (h : ¬ C.B x) : C.proj (M.a1 x) = N.a1 (C.proj x) := by
  refine C.f_inj ?_
  rw [C.f_a1, C.f_proj' h, C.f_proj' (mt (C.B_a1 x).1 h)]

theorem proj_a1' {x : D} (h : C.B x) : C.proj (M.a1 x) = N.a2 (C.proj x) := by
  refine C.f_inj ?_
  have e : M.a2 (C.f (C.proj x)) = x := by rw [C.f_proj h, M.a2_a2]
  rw [C.f_a2' _ (by rwa [e]), e, C.f_proj ((C.B_a1 x).2 h)]

theorem proj_a2 (x : D) : C.proj (M.a2 x) = N.a2 (C.proj x) ∨ C.proj (M.a2 x) = C.proj x := by
  by_cases h : C.B x
  · exact .inr (C.f_inj (by rw [C.f_proj h, C.f_proj' (C.B_a2 x h)]))
  · by_cases h' : C.B (M.a2 x)
    · exact .inr (C.f_inj (by rw [C.f_proj h', C.f_proj' h, M.a2_a2]))
    · exact .inl (C.f_inj (by
        rw [C.f_a2 _ (by rwa [C.f_proj' h]), C.f_proj' h, C.f_proj' h']))

include C in
theorem finite_iff : Finite D ↔ Finite D' := by
  refine ⟨fun _ => Finite.of_injective C.f C.f_inj, fun _ => ?_⟩
  refine Set.finite_univ_iff.1 (((Set.finite_range C.f).union
    (Set.finite_range fun d => M.a2 (C.f d))).subset fun x _ => ?_)
  by_cases h : C.B x
  · exact .inr ⟨C.proj x, by change M.a2 _ = _; rw [C.f_proj h, M.a2_a2]⟩
  · exact .inl ⟨C.proj x, C.f_proj' h⟩

include C in
theorem connected_iff : Connected M ↔ Connected N := by
  constructor
  · intro hM
    refine connected_of (N := N) C.proj C.f hM ?_ ?_ ?_ fun t => by rw [C.proj_f]; exact .refl _
    · intro x; rw [C.proj_a0]; exact .rel _ _ (.inl rfl)
    · intro x
      by_cases h : C.B x
      · rw [C.proj_a1' h]; exact .rel _ _ (.inr (.inr rfl))
      · rw [C.proj_a1 h]; exact .rel _ _ (.inr (.inl rfl))
    · intro x
      rcases C.proj_a2 x with h | h <;> rw [h]
      exacts [.rel _ _ (.inr (.inr rfl)), .refl _]
  · intro hN
    refine connected_of (N := M) C.f C.proj hN ?_ ?_ ?_ ?_
    · intro d; rw [C.f_a0]; exact .rel _ _ (.inl rfl)
    · intro d; rw [C.f_a1]; exact .rel _ _ (.inr (.inl rfl))
    · intro d
      by_cases h : C.B (M.a2 (C.f d))
      · rw [C.f_a2' d h]
        exact (Relation.EqvGen.rel _ _ (.inr (.inr rfl))).trans _ _ _
          ((Relation.EqvGen.rel _ _ (.inr (.inl rfl))).trans _ _ _ (.rel _ _ (.inr (.inr rfl))))
      · rw [C.f_a2 d h]; exact .rel _ _ (.inr (.inr rfl))
    · intro x
      by_cases h : C.B x
      · rw [C.f_proj h]; exact .rel _ _ (.inr (.inr rfl))
      · rw [C.f_proj' h]; exact .refl _

include C in
theorem orientable_iff : Orientable M ↔ Orientable N := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun d => s (C.f d), fun d => ?_⟩
    beta_reduce
    rw [C.f_a0, C.f_a1]
    refine ⟨(hs _).1, (hs _).2.1, ?_⟩
    by_cases h : C.B (M.a2 (C.f d))
    · rw [C.f_a2' d h, (hs _).2.2, (hs _).2.1, (hs _).2.2, Bool.not_not]
    · rw [C.f_a2 d h, (hs _).2.2]
  · rintro ⟨s, hs⟩
    refine ⟨fun x => if C.B x then !s (C.proj x) else s (C.proj x), fun x => ?_⟩
    by_cases h : C.B x
    · have e : C.proj (M.a2 x) = C.proj x := C.f_inj (by rw [C.f_proj h, C.f_proj' (C.B_a2 x h)])
      simp [h, C.B_a0, C.B_a1, C.B_a2 x h, C.proj_a0, C.proj_a1' h, (hs _).1, (hs _).2.2, e]
    · refine ⟨by simp [h, C.B_a0, C.proj_a0, (hs _).1],
        by simp [h, C.B_a1, C.proj_a1 h, (hs _).2.1], ?_⟩
      by_cases h' : C.B (M.a2 x)
      · have e : C.proj (M.a2 x) = C.proj x := C.f_inj (by rw [C.f_proj h', C.f_proj' h, M.a2_a2])
        simp [h, h', e]
      · have e : C.proj (M.a2 x) = N.a2 (C.proj x) := C.f_inj (by
          rw [C.f_a2 _ (by rwa [C.f_proj' h]), C.f_proj' h, C.f_proj' h'])
        simp [h, h', e, (hs _).2.2]

include C in
/-- The vertices are kept. -/
theorem card_vtx : Nat.card M.Vtx = Nat.card N.Vtx := by
  refine (card_true _ _).symm.trans (card_orb_congr (fun _ => True) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) C.f C.proj (fun _ => trivial) C.proj_f ?_ ?_ ?_ ?_ ?_)
  · intro x _
    by_cases h : C.B x
    · rw [C.f_proj h]; exact GMap.vtx_a2 _
    · rw [C.f_proj' h]
  · intro d; rw [C.f_a1]; exact GMap.vtx_a1 _
  · intro d
    by_cases h : C.B (M.a2 (C.f d))
    · rw [C.f_a2' d h]
      exact (GMap.vtx_a2 _).trans ((GMap.vtx_a1 _).trans (GMap.vtx_a2 _))
    · rw [C.f_a2 d h]; exact GMap.vtx_a2 _
  · intro x _
    by_cases h : C.B x
    · rw [C.proj_a1' h]; exact GMap.vtx_a2 _
    · rw [C.proj_a1 h]; exact GMap.vtx_a1 _
  · intro x _
    rcases C.proj_a2 x with h | h <;> rw [h]
    exact GMap.vtx_a2 _

include C in
/-- **The flattening of two-sided faces keeps the Euler characteristic**: each of them has four
flags, the number lost with an edge. -/
theorem euler_eq [Finite D] : M.euler = N.euler := by
  have := C.finite_iff.1 ‹_›
  have h1 := Folder154Surfaces.card_edge M
  have h2 := Folder154Surfaces.card_edge N
  have h3 := card_orb_const (invols_face M) C.B C.B_a0 C.B_a1 (k := 2) (by decide) fun x hx =>
    minimalPeriod_eq_prime (by
      change M.a1 (M.a0 (M.a1 (M.a0 x))) = x
      rw [(C.two _ ((C.B_a0 x).2 hx)).1, M.a0_a0, M.a1_a1]) fun h => (C.two x hx).2 (by
        change M.a1 (M.a0 x) = x at h
        exact (GMap.a1_eq_iff.1 h).symm)
  have h4 := card_split C.B
  have h5 := card_compl C.f_inj C.f_range
  have h6 : Nat.card M.Face = _ + _ := card_orb_split C.B C.B_a0 C.B_a1
  have h7 : Nat.card {q : M.Face // ∃ x, Quot.mk _ x = q ∧ ¬ C.B x} = Nat.card N.Face := by
    refine card_orb_congr (fun x => ¬ C.B x) (fun x => not_congr (C.B_a0 x))
      (fun x => not_congr (C.B_a1 x)) C.f C.proj C.not_mem_f C.proj_f
      (fun x hx => by rw [C.f_proj' hx]) ?_ ?_ ?_ ?_
    · intro d; rw [C.f_a0]; exact GMap.face_a0 _
    · intro d; rw [C.f_a1]; exact GMap.face_a1 _
    · intro x _; rw [C.proj_a0]; exact GMap.face_a0 _
    · intro x hx; rw [C.proj_a1 hx]; exact GMap.face_a1 _
  rw [GMap.euler, GMap.euler, C.card_vtx]
  change Nat.card M.Face = Nat.card {q : Orb M.a0 M.a1 // _} + Nat.card {q : M.Face // _} at h6
  rw [h7] at h6
  omega

end Collapse

/-! ## A vertex inside faces -/

section Star

variable {D : Type*} (M : GMap D) (F : D → Prop) (h0 : ∀ d, F (M.a0 d) ↔ F d)
  (h1 : ∀ d, F (M.a1 d) ↔ F d)

theorem star_a1_pos {d : D} (h : F d) : (star M F h0 h1).a1 (.old d) = .sp d h := dite_eq_left h
theorem star_a1_neg {d : D} (h : ¬ F d) : (star M F h0 h1).a1 (.old d) = .old (M.a1 d) :=
  dite_eq_right h

/-- The flag of `M` from which a flag of `star M F` comes. -/
def StarFlag.base {F : D → Prop} : StarFlag F → D
  | .old d => d
  | .sp d _ => d
  | .ce d _ => d

/-- The flags at the new vertices. -/
def StarFlag.New {F : D → Prop} : StarFlag F → Prop
  | .ce _ _ => True
  | _ => False

/-- The flags of `star M F`. -/
def starEquiv : StarFlag F ≃ D ⊕ {d // F d} ⊕ {d // F d} where
  toFun
    | .old d => .inl d
    | .sp d h => .inr (.inl ⟨d, h⟩)
    | .ce d h => .inr (.inr ⟨d, h⟩)
  invFun
    | .inl d => .old d
    | .inr (.inl d) => .sp d.val d.property
    | .inr (.inr d) => .ce d.val d.property
  left_inv := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  right_inv := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl

theorem star_finite_iff : Finite D ↔ Finite (StarFlag F) :=
  ⟨fun _ => Finite.of_equiv _ (starEquiv F).symm,
    fun _ => Finite.of_injective (StarFlag.old (F := F)) fun _ _ h => by injection h⟩

theorem star_connected_iff : Connected M ↔ Connected (star M F h0 h1) := by
  have a0 : ∀ t, Joined (star M F h0 h1) t ((star M F h0 h1).a0 t) := fun t => .rel _ _ (.inl rfl)
  have a1 : ∀ t, Joined (star M F h0 h1) t ((star M F h0 h1).a1 t) :=
    fun t => .rel _ _ (.inr (.inl rfl))
  have a2 : ∀ t, Joined (star M F h0 h1) t ((star M F h0 h1).a2 t) :=
    fun t => .rel _ _ (.inr (.inr rfl))
  constructor
  · intro hM
    refine connected_of (N := star M F h0 h1) .old StarFlag.base hM (fun d => a0 _) ?_
      (fun d => a2 _) ?_
    · intro d
      by_cases h : F d
      · exact (a1 (.sp d h)).symm.trans _ _ _ ((a2 (.sp d h)).trans _ _ _ (a1 _))
      · rw [← star_a1_neg M F h0 h1 h]; exact a1 _
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
      exacts [.refl _, a1 _, (a0 (.ce d h)).trans _ _ _ (a1 _)]
  · intro hN
    refine connected_of (N := M) StarFlag.base .old hN ?_ ?_ ?_ fun d => .refl _
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
      exacts [.rel _ _ (.inl rfl), .refl _, .refl _]
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
      · by_cases h : F d
        · rw [star_a1_pos M F h0 h1 h]; exact .refl _
        · rw [star_a1_neg M F h0 h1 h]; exact .rel _ _ (.inr (.inl rfl))
      exacts [.refl _, .rel _ _ (.inl rfl)]
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
      exacts [.rel _ _ (.inr (.inr rfl)), .rel _ _ (.inr (.inl rfl)), .rel _ _ (.inr (.inl rfl))]

theorem star_orientable_iff : Orientable M ↔ Orientable (star M F h0 h1) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun
      | .old d => s d
      | .sp d _ => !s d
      | .ce d _ => s d, ?_⟩
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · refine ⟨(hs d).1, ?_, (hs d).2.2⟩
      by_cases h : F d
      · rw [star_a1_pos M F h0 h1 h]
      · rw [star_a1_neg M F h0 h1 h]; exact (hs d).2.1
    · exact ⟨(Bool.not_not _).symm, (Bool.not_not _).symm, congrArg not (hs d).2.1⟩
    · exact ⟨rfl, (hs d).1, (hs d).2.1⟩
  · rintro ⟨s, hs⟩
    refine ⟨fun d => s (.old d), fun d => ⟨(hs (.old d)).1, ?_, (hs (.old d)).2.2⟩⟩
    by_cases h : F d
    · have h' := (h1 d).2 h
      exact (hs (.sp _ h')).2.1.trans (congrArg not
        ((hs (.sp d h)).2.2.trans (hs (.sp d h)).2.1.symm))
    · have := (hs (.old d)).2.1
      rwa [star_a1_neg M F h0 h1 h] at this

/-- **A vertex inside faces keeps the Euler characteristic**: for each of these faces there is one
vertex more, and as many edges and faces as it has sides. -/
theorem star_euler [Finite D] : M.euler = (star M F h0 h1).euler := by
  have : Finite (StarFlag F) := (star_finite_iff F).1 ‹_›
  let N := star M F h0 h1
  let P : StarFlag F → Prop := fun t => F t.base
  have n1 : ∀ t, StarFlag.New (N.a1 t) ↔ StarFlag.New t := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : F d
      · rw [star_a1_pos M F h0 h1 h]; rfl
      · rw [star_a1_neg M F h0 h1 h]; rfl
    all_goals rfl
  have n2 : ∀ t, StarFlag.New (N.a2 t) ↔ StarFlag.New t := by rintro (d | d | d) <;> rfl
  have p0 : ∀ t, P (N.a0 t) ↔ P t := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    exacts [h0 d, Iff.rfl, Iff.rfl]
  have p1 : ∀ t, P (N.a1 t) ↔ P t := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : F d
      · rw [star_a1_pos M F h0 h1 h]; rfl
      · rw [star_a1_neg M F h0 h1 h]; exact h1 d
    exacts [Iff.rfl, h0 d]
  have v : Nat.card N.Vtx = Nat.card {q : N.Vtx // ∃ x, Quot.mk _ x = q ∧ StarFlag.New x} +
    Nat.card {q : N.Vtx // ∃ x, Quot.mk _ x = q ∧ ¬ StarFlag.New x} := card_orb_split _ n1 n2
  have f : Nat.card N.Face = Nat.card {q : N.Face // ∃ x, Quot.mk _ x = q ∧ P x} +
    Nat.card {q : N.Face // ∃ x, Quot.mk _ x = q ∧ ¬ P x} := card_orb_split _ p0 p1
  have g : Nat.card M.Face = Nat.card {q : M.Face // ∃ x, Quot.mk _ x = q ∧ F x} +
    Nat.card {q : M.Face // ∃ x, Quot.mk _ x = q ∧ ¬ F x} := card_orb_split _ h0 h1
  have v1 : Nat.card {q : M.Face // ∃ x, Quot.mk _ x = q ∧ F x} =
      Nat.card {q : N.Vtx // ∃ x, Quot.mk _ x = q ∧ StarFlag.New x} :=
    card_part h0 h1 n1 n2
      { toFun := fun d => ⟨.ce d.val d.property, trivial⟩
        invFun := fun
          | ⟨.old _, h⟩ => h.elim
          | ⟨.sp _ _, h⟩ => h.elim
          | ⟨.ce d h, _⟩ => ⟨d, h⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨d | ⟨d, h⟩ | ⟨d, h⟩, h'⟩
          exacts [h'.elim, h'.elim, rfl] } (fun _ => rfl) fun _ => rfl
  have v2 : Nat.card {q : N.Vtx // ∃ x, Quot.mk _ x = q ∧ ¬ StarFlag.New x} = Nat.card M.Vtx := by
    have so : ∀ d (h : F d), N.vtx (.sp d h) = N.vtx (.old d) := fun d h =>
      (N.vtx_a1 (.sp d h)).symm
    refine card_orb_congr (fun t => ¬ StarFlag.New t) (fun t => not_congr (n1 t))
      (fun t => not_congr (n2 t)) .old StarFlag.base (fun _ => id) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
      exacts [rfl, (so d h).symm, absurd trivial hd]
    · intro d
      by_cases h : F d
      · exact (so _ ((h1 d).2 h)).symm.trans ((N.vtx_a2 (.sp d h)).trans (so d h))
      · have := N.vtx_a1 (.old d)
        rwa [star_a1_neg M F h0 h1 h] at this
    · exact fun d => N.vtx_a2 (.old d)
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
      · by_cases h : F d
        · rw [star_a1_pos M F h0 h1 h]; rfl
        · rw [star_a1_neg M F h0 h1 h]; exact M.vtx_a1 d
      exacts [rfl, absurd trivial hd]
    · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
      exacts [M.vtx_a2 d, M.vtx_a1 d, absurd trivial hd]
  have f1 : Nat.card {q : M.Face // ∃ x, Quot.mk _ x = q ∧ ¬ F x} =
      Nat.card {q : N.Face // ∃ x, Quot.mk _ x = q ∧ ¬ P x} :=
    card_part (fun d => not_congr (h0 d)) (fun d => not_congr (h1 d)) (fun t => not_congr (p0 t))
      (fun t => not_congr (p1 t))
      { toFun := fun d => ⟨.old d.val, d.property⟩
        invFun := fun t => ⟨t.val.base, t.property⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨d | ⟨d, h⟩ | ⟨d, h⟩, h'⟩
          exacts [rfl, absurd h h', absurd h h'] } (fun _ => rfl)
      fun d => (star_a1_neg M F h0 h1 d.property).symm
  have f2 := card_orb_const (invols_face N) P p0 p1 (k := 3) (by decide) (by
    have r1 : ∀ d (h : F d), rot N.a0 N.a1 (.old d) = .sp (M.a0 d) ((h0 d).2 h) :=
      fun d h => star_a1_pos M F h0 h1 ((h0 d).2 h)
    have r2 : ∀ d (h : F d), rot N.a0 N.a1 (.sp d h) = .ce (M.a0 d) ((h0 d).2 h) := fun _ _ => rfl
    have r3 : ∀ d (h : F d), rot N.a0 N.a1 (.ce d h) = .old d := fun _ _ => rfl
    have e : ∀ d, M.a0 (M.a0 d) = d := M.a0_a0
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    · have h : F d := hd
      refine minimalPeriod_eq_prime ?_ ?_
      · change rot N.a0 N.a1 (rot N.a0 N.a1 (rot N.a0 N.a1 (.old d))) = _
        rw [r1 d h, r2, r3, e]
      · rw [IsFixedPt, r1 d h]; simp
    · refine minimalPeriod_eq_prime ?_ ?_
      · change rot N.a0 N.a1 (rot N.a0 N.a1 (rot N.a0 N.a1 (.sp d h))) = _
        rw [r2, r3, r1 _ ((h0 d).2 h)]; exact (StarFlag.sp.injEq _ _ _ _).mpr (e d)
      · rw [IsFixedPt, r2]; simp
    · refine minimalPeriod_eq_prime ?_ ?_
      · change rot N.a0 N.a1 (rot N.a0 N.a1 (rot N.a0 N.a1 (.ce d h))) = _
        rw [r3, r1 d h, r2]; exact (StarFlag.ce.injEq _ _ _ _).mpr (e d)
      · rw [IsFixedPt, r3]; simp)
  have f3 : Nat.card {t // P t} = 3 * Nat.card {d // F d} := by
    let e : {t // P t} ≃ {d // F d} ⊕ {d // F d} ⊕ {d // F d} :=
      { toFun := fun
          | ⟨.old d, h⟩ => .inl ⟨d, h⟩
          | ⟨.sp d _, h⟩ => .inr (.inl ⟨d, h⟩)
          | ⟨.ce d _, h⟩ => .inr (.inr ⟨d, h⟩)
        invFun := fun
          | .inl d => ⟨.old d.val, d.property⟩
          | .inr (.inl d) => ⟨.sp d.val d.property, d.property⟩
          | .inr (.inr d) => ⟨.ce d.val d.property, d.property⟩
        left_inv := by rintro ⟨d | ⟨d, h⟩ | ⟨d, h⟩, h'⟩ <;> rfl
        right_inv := by rintro (d | d | d) <;> rfl }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum]; ring
  have e1 := card_edge M
  have e2 := card_edge N
  rw [Nat.card_congr (starEquiv F), Nat.card_sum, Nat.card_sum] at e2
  change M.euler = N.euler
  change 2 * 3 * Nat.card {q : N.Face // ∃ x, Quot.mk _ x = q ∧ P x} = _ at f2
  rw [GMap.euler, GMap.euler]
  omega

end Star

/-! ## The relation `SameSurface` -/

/-- **What the moves keep**: finiteness, and for finite maps the Euler characteristic, orientability
and connectedness, in the two directions. -/
@[montpellier "154, 8"]
theorem SameSurface.invariants {D D' : Type u} {M : GMap D} {N : GMap D'} (h : SameSurface M N) :
    (Finite D ↔ Finite D') ∧ (Finite D → M.euler = N.euler ∧ (Orientable M ↔ Orientable N) ∧
      (Connected M ↔ Connected N)) := by
  have key : ∀ {p q : Σ D : Type u, GMap D}, Relation.EqvGen Step p q →
      (Finite p.1 ↔ Finite q.1) ∧ (Finite p.1 → p.2.euler = q.2.euler ∧
        (Orientable p.2 ↔ Orientable q.2) ∧ (Connected p.2 ↔ Connected q.2)) := by
    intro p q h
    induction h with
    | rel p q h =>
      cases h with
      | contract c => exact ⟨c.finite_iff, fun _ => ⟨c.euler_eq, c.orientable_iff, c.connected_iff⟩⟩
      | erase c =>
        refine ⟨c.finite_iff, fun _ => ⟨?_, ?_, ?_⟩⟩
        · have := c.euler_eq; rwa [euler_dual, euler_dual] at this
        · have := c.orientable_iff; rwa [orientable_dual, orientable_dual] at this
        · have := c.connected_iff; rwa [connected_dual, connected_dual] at this
      | collapse c => exact ⟨c.finite_iff, fun _ => ⟨c.euler_eq, c.orientable_iff, c.connected_iff⟩⟩
      | star M F h0 h1 => exact ⟨star_finite_iff F, fun _ => ⟨star_euler M F h0 h1,
          star_orientable_iff M F h0 h1, star_connected_iff M F h0 h1⟩⟩
    | refl p => exact ⟨Iff.rfl, fun _ => ⟨rfl, Iff.rfl, Iff.rfl⟩⟩
    | symm p q _ ih =>
      refine ⟨ih.1.symm, fun hq => ?_⟩
      obtain ⟨a, b, c⟩ := ih.2 (ih.1.2 hq)
      exact ⟨a.symm, b.symm, c.symm⟩
    | trans p q r _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hp => ?_⟩
      obtain ⟨a, b, c⟩ := ih.2 hp
      obtain ⟨a', b', c'⟩ := ih'.2 (ih.1.1 hp)
      exact ⟨a.trans a', b.trans b', c.trans c'⟩
  exact key h

/-- **The two families of page 8 are different**: with a supersingular position, no moves join `𝒳₀`
to `𝒳₂`; the Euler characteristics differ by the number of these positions. -/
@[montpellier "154, 8"]
theorem not_sameSurface_X₀_X₂ {D : Type u} [Finite D] {M : GMap D} (K : Marking M) {d : D}
    (hd : K.S d) : ¬ SameSurface M K.X₂ := by
  intro h
  have h1 := (h.invariants.2 ‹_›).1
  rw [K.euler_X₂] at h1
  have : 0 < K.nb := Nat.card_pos_iff.2 ⟨⟨⟨M.vtx d, d, rfl, hd⟩⟩, inferInstance⟩
  omega

end Grothendieck.Folder154Moves
