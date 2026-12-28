/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.Combinatorics.Folder80Maps2
public import Grothendieck.Combinatorics.Folder154Positions
import Grothendieck.Attr

/-!
# Folder 154, pages 1 to 9: the five variants of the unfolding surface

Pages 1 to 9 describe five surfaces `𝒳₀, 𝒳₁, 𝒳₁', 𝒳₂, 𝒳₃` attached to a system of pseudo-lines.
Their faces are the relative positions, and they differ by the treatment of the supersingular
positions, one for each pseudo-line `D_i`: a point (`𝒳₀`), a face with one side for each sub-stable
neighbour (`𝒳₁`), a face with one side for each neighbour (`𝒳₁'`), a hole with opposite points of
its boundary identified (`𝒳₂`), a Möbius band cut into squares (`𝒳₃`).

## The model

A surface with a map is a set of flags with three involutions (`GMap`, from `Folder80Maps2`, for
folder 80). `𝒳₀` is any such map `M` with marked vertices, each of an order `4m`, around which two
sorts of faces alternate (`Marking`); `m` may depend on the vertex and is the number `n_i` of
vertices of `D_i`. The four other surfaces are constructed from `M` and the marking (`X₁`, `X₁'`,
`X₂`, `X₃`). The hypothesis comes from the count of `Folder154Positions`, and `starMarking` shows
that it can be satisfied for every `m ≥ 1`, the faces being the positions of that file.

## Main results

* orders of the new vertices: `ord_X₁` (`4`), `ord_X₁'` (`3`), `ord_X₂` (`4`), `ord_X₃` (`4`);
* `card_vertices_over`: for one `D_i` they are `2m`, `4m`, `2m`, `4m` in number;
* sides of the new faces: `faceOrd_X₁` (`2m`), `faceOrd_X₁'` (`4m`), `faceOrd_X₃` (squares), and
  `card_squares_over`: `2m` squares for one `D_i`;
* `a2_X₂_eq`: `𝒳₂` is deduced from `𝒳₁'` by identifying opposite points of the boundary of the
  supersingular faces;
* `euler_X₁`, `euler_X₁'`: the Euler characteristic of `𝒳₀`; `euler_X₂`, `euler_X₃`: that of `𝒳₀`
  less `1` for each `D_i`;
* `orientable_X₁_X₁'`, `not_orientable_X₂`, `not_orientable_X₃`, and `X₂_X₃`: `𝒳₂` and `𝒳₃` are
  connected if `𝒳₀` is, not orientable, and have the same Euler characteristic.

## What is not proved

* That a system of pseudo-lines gives a map `𝒳₀` with such a marking: this is the hypothesis.
* That the underlying surfaces are homeomorphic, as page 8 says of `𝒳₂, 𝒳₃` and of `𝒳₀, 𝒳₁, 𝒳₁'`.
  The invariants which decide it for compact connected surfaces are shown to agree; the
  classification of surfaces is not used, and no homeomorphism is constructed.
* The local system of the polygons on `𝒳₂`, the number `4n` of sides given to its faces on page 6,
  the applications to the plane `X`, the free ends drawn on the faces, and the coverings of page 9.

## References

* A. Grothendieck, Folder 154, pp. 1–9 (reading `transcripts/154/154.modern.tex`)
* J. Hessler, *The Workshop behind the Sketch*, December 2026: the numbers of new vertices and
  squares, and the Euler characteristic of the two families of surfaces
-/

@[expose] public section

namespace Grothendieck.Folder154Surfaces

open Function Folder80Maps2

/-! ## Orbits of two involutions -/

section Orbits

variable {T : Type*}

/-- The orbits of two maps `g`, `h`. The vertices, edges and faces of a `GMap` are of this form. -/
abbrev Orb (g h : T → T) := Quot fun x y : T => y = g x ∨ y = h x

/-- Two involutions without fixed points. -/
structure Invols (g h : T → T) : Prop where
  gg : ∀ x, g (g x) = x
  hh : ∀ x, h (h x) = x
  g_ne : ∀ x, g x ≠ x
  h_ne : ∀ x, h x ≠ x

/-- The rotation `h ∘ g`. -/
def rot (g h : T → T) (x : T) : T := h (g x)

namespace Invols

variable {g h : T → T} (I : Invols g h)
include I

theorem rot_g_rot (k : ℕ) (x : T) : (rot g h)^[k] (g ((rot g h)^[k] x)) = g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply', rot, rot, I.gg, I.hh]; exact ih

/-- A reflection of the orbit has no fixed point. -/
theorem g_rot_ne (k : ℕ) (x : T) : g ((rot g h)^[k] x) ≠ x := by
  intro hx
  obtain ⟨i, rfl | rfl⟩ := k.even_or_odd'
  · have := I.rot_g_rot i ((rot g h)^[i] x)
    rw [← iterate_add_apply, ← two_mul, hx] at this
    exact I.g_ne _ this.symm
  · have := I.rot_g_rot i (rot g h ((rot g h)^[i] x))
    have e : (rot g h)^[i] (rot g h ((rot g h)^[i] x)) = (rot g h)^[2 * i + 1] x := by
      rw [← iterate_succ_apply (rot g h) i, ← iterate_add_apply]; congr 1; omega
    rw [e, hx, rot] at this
    have := congrArg g this
    rw [I.gg] at this
    exact I.h_ne _ this.symm

theorem rot_injective : Injective (rot g h) := by
  intro x y hxy
  have := congrArg h hxy
  rw [rot, rot, I.hh, I.hh] at this
  have := congrArg g this
  rwa [I.gg, I.gg] at this

theorem periodic_g {k : ℕ} {x : T} (hx : IsPeriodicPt (rot g h) k x) :
    IsPeriodicPt (rot g h) k (g x) := by
  have := I.rot_g_rot k x
  rwa [hx] at this

theorem period_g (x : T) : minimalPeriod (rot g h) (g x) = minimalPeriod (rot g h) x :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun _ =>
    ⟨fun hx => by have := I.periodic_g hx; rwa [I.gg] at this, I.periodic_g⟩

theorem period_rot (x : T) :
    minimalPeriod (rot g h) (rot g h x) = minimalPeriod (rot g h) x :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
    rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, ← iterate_succ_apply,
      iterate_succ_apply', I.rot_injective.eq_iff]

theorem period_h (x : T) : minimalPeriod (rot g h) (h x) = minimalPeriod (rot g h) x := by
  have : h x = rot g h (g x) := by rw [rot, I.gg]
  rw [this, I.period_rot, I.period_g]

theorem period_iterate (k : ℕ) (x : T) :
    minimalPeriod (rot g h) ((rot g h)^[k] x) = minimalPeriod (rot g h) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', I.period_rot, ih]

/-- The orbit of `x` is formed of the `ρ^i x` and the `g ρ^i x`. -/
theorem mk_eq_iff {x y : T} (hx : 0 < minimalPeriod (rot g h) x) :
    (Quot.mk _ y : Orb g h) = Quot.mk _ x ↔
      ∃ i < minimalPeriod (rot g h) x, y = (rot g h)^[i] x ∨ y = g ((rot g h)^[i] x) := by
  set k := minimalPeriod (rot g h) x
  have hk : ∀ j, ∃ i < k, (rot g h)^[j] x = (rot g h)^[i] x := fun j =>
    ⟨j % k, Nat.mod_lt _ hx, (iterate_mod_minimalPeriod_eq).symm⟩
  constructor
  · intro hq
    have := eqvGen_iff (fun y => ∃ j, y = (rot g h)^[j] x ∨ y = g ((rot g h)^[j] x)) ?_
      (Quot.eqvGen_exact hq)
    · obtain ⟨j, hj⟩ := this.2 ⟨0, .inl rfl⟩
      obtain ⟨i, hi, e⟩ := hk j
      exact ⟨i, hi, by rwa [e] at hj⟩
    · have hg : ∀ y, (∃ j, y = (rot g h)^[j] x ∨ y = g ((rot g h)^[j] x)) →
          ∃ j, g y = (rot g h)^[j] x ∨ g y = g ((rot g h)^[j] x) := by
        rintro y ⟨j, rfl | rfl⟩
        · exact ⟨j, .inr rfl⟩
        · exact ⟨j, .inl (I.gg _)⟩
      have hh : ∀ y, (∃ j, y = (rot g h)^[j] x ∨ y = g ((rot g h)^[j] x)) →
          ∃ j, h y = (rot g h)^[j] x ∨ h y = g ((rot g h)^[j] x) := by
        rintro y ⟨j, rfl | rfl⟩
        · refine ⟨j + (k - 1), .inr ?_⟩
          have e : (rot g h)^[j] x = rot g h ((rot g h)^[j + (k - 1)] x) := by
            rw [← iterate_succ_apply' (rot g h), show (j + (k - 1)).succ = j + k by omega,
              iterate_add_minimalPeriod_eq]
          rw [e, rot, I.hh]
        · exact ⟨j + 1, .inl (by rw [iterate_succ_apply', rot])⟩
      rintro y z (rfl | rfl)
      · exact ⟨hg y, fun hz => by have := hg _ hz; rwa [I.gg] at this⟩
      · exact ⟨hh y, fun hz => by have := hh _ hz; rwa [I.hh] at this⟩
  · have hi : ∀ i, (Quot.mk _ ((rot g h)^[i] x) : Orb g h) = Quot.mk _ x := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [iterate_succ_apply', rot, ← ih]
        exact ((Quot.sound (.inl rfl)).trans (Quot.sound (.inr rfl))).symm
    rintro ⟨i, -, rfl | rfl⟩
    · exact hi i
    · rw [← hi i]; exact (Quot.sound (.inl rfl)).symm

/-- An orbit has twice as many elements as the period of the rotation. -/
theorem card_orbit {x : T} (hx : 0 < minimalPeriod (rot g h) x) :
    Nat.card {y // (Quot.mk _ y : Orb g h) = Quot.mk _ x} = 2 * minimalPeriod (rot g h) x := by
  set k := minimalPeriod (rot g h) x with hk
  let f : Fin k × Bool → {y // (Quot.mk _ y : Orb g h) = Quot.mk _ x} := fun p =>
    ⟨cond p.2 ((rot g h)^[p.1] x) (g ((rot g h)^[p.1] x)), (I.mk_eq_iff hx).2
      ⟨p.1, p.1.isLt, by rcases p with ⟨i, _ | _⟩ <;> simp⟩⟩
  have hf : Bijective f := by
    have inj : ∀ i j : Fin k, (rot g h)^[i] x = (rot g h)^[j] x → i = j := fun i j e =>
      Fin.ext (iterate_injOn_Iio_minimalPeriod (f := rot g h) i.isLt j.isLt e)
    have cross : ∀ i j : ℕ, (rot g h)^[i] x ≠ g ((rot g h)^[j] x) := by
      intro i j e
      have := congrArg (rot g h)^[j] e
      rw [I.rot_g_rot, ← iterate_add_apply] at this
      exact I.g_rot_ne (j + i) x (by rw [this, I.gg])
    constructor
    · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ e <;> have e := congrArg Subtype.val e <;>
        simp only [f, Bool.cond_true, Bool.cond_false] at e
      · have := congrArg g e
        rw [I.gg, I.gg] at this
        rw [inj i j this]
      · exact absurd e.symm (cross _ _)
      · exact absurd e (cross _ _)
      · rw [inj i j e]
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi, rfl | rfl⟩ := (I.mk_eq_iff hx).1 hy
      · exact ⟨(⟨i, hi⟩, true), rfl⟩
      · exact ⟨(⟨i, hi⟩, false), rfl⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp [mul_comm]

open Classical in
/-- The number of orbits whose elements satisfy an invariant condition `P`, as a sum over the
elements of the inverses of the sizes of their orbits. -/
theorem card_orb [Fintype T] (P : T → Prop) (hPg : ∀ x, P (g x) ↔ P x)
    (hPh : ∀ x, P (h x) ↔ P x) :
    (Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ P x} : ℚ) =
      ∑ x, if P x then (1 : ℚ) / (2 * minimalPeriod (rot g h) x) else 0 := by
  have : Fintype (Orb g h) := Fintype.ofFinite _
  have pos : ∀ x, 0 < minimalPeriod (rot g h) x := fun x =>
    minimalPeriod_pos_of_mem_periodicPts (I.rot_injective.mem_periodicPts x)
  have hP : ∀ {x y : T}, (Quot.mk _ y : Orb g h) = Quot.mk _ x → (P y ↔ P x) := fun e =>
    eqvGen_iff P (by rintro x y (rfl | rfl); exacts [(hPg x).symm, (hPh x).symm])
      (Quot.eqvGen_exact e)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
    ← Finset.sum_fiberwise (s := Finset.univ) (g := fun x => (Quot.mk _ x : Orb g h))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  have hper : ∀ y, (Quot.mk _ y : Orb g h) = Quot.mk _ x →
      minimalPeriod (rot g h) y = minimalPeriod (rot g h) x := by
    intro y hy
    obtain ⟨i, -, rfl | rfl⟩ := (I.mk_eq_iff (pos x)).1 hy
    · exact I.period_iterate i x
    · rw [I.period_g, I.period_iterate]
  have hc : (Finset.univ.filter fun y => (Quot.mk _ y : Orb g h) = Quot.mk _ x).card =
      2 * minimalPeriod (rot g h) x := by
    rw [← I.card_orbit (pos x), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0 : (minimalPeriod (rot g h) x : ℚ) ≠ 0 := by exact_mod_cast (pos x).ne'
  rw [Finset.sum_congr rfl (g := fun _ => if P x then
    (1 : ℚ) / (2 * minimalPeriod (rot g h) x) else 0)]
  · rw [Finset.sum_const, hc]
    by_cases hx : P x
    · rw [ite_eq_left hx, ite_eq_left ⟨x, rfl, hx⟩, nsmul_eq_mul]
      push_cast; field_simp
    · rw [ite_eq_right hx, ite_eq_right]
      · simp
      · rintro ⟨y, e, hy⟩; exact hx ((hP e).1 hy)
  · intro y hy
    have e := (Finset.mem_filter.1 hy).2
    simp only [hP e, hper y e]

end Invols

/-- Orbits on which an invariant condition holds, and the others. -/
theorem card_orb_split [Finite T] {g h : T → T} (P : T → Prop) (hPg : ∀ x, P (g x) ↔ P x)
    (hPh : ∀ x, P (h x) ↔ P x) :
    Nat.card (Orb g h) = Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ P x} +
      Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ ¬ P x} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl fun q : Orb g h => ∃ x, Quot.mk _ x = q ∧ P x),
    Nat.card_sum]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := Quot.exists_rep q
    exact ⟨x, rfl, fun hx => hq ⟨x, rfl, hx⟩⟩
  · rintro ⟨x, rfl, hx⟩ ⟨y, e, hy⟩
    exact hx ((eqvGen_iff P (by rintro x y (rfl | rfl); exacts [(hPg x).symm, (hPh x).symm])
      (Quot.eqvGen_exact e)).1 hy)

/-- Comparison of orbits through a section `s` and a retraction `π`. -/
theorem card_orb_congr {T' : Type*} {g h : T → T} {g' h' : T' → T'} (P : T' → Prop)
    (hPg : ∀ x, P (g' x) ↔ P x) (hPh : ∀ x, P (h' x) ↔ P x) (s : T → T') (π : T' → T)
    (hPs : ∀ x, P (s x)) (hπs : ∀ x, π (s x) = x)
    (hsπ : ∀ x, P x → (Quot.mk _ (s (π x)) : Orb g' h') = Quot.mk _ x)
    (hsg : ∀ x, (Quot.mk _ (s (g x)) : Orb g' h') = Quot.mk _ (s x))
    (hsh : ∀ x, (Quot.mk _ (s (h x)) : Orb g' h') = Quot.mk _ (s x))
    (hπg : ∀ x, P x → (Quot.mk _ (π (g' x)) : Orb g h) = Quot.mk _ (π x))
    (hπh : ∀ x, P x → (Quot.mk _ (π (h' x)) : Orb g h) = Quot.mk _ (π x)) :
    Nat.card {q : Orb g' h' // ∃ x, Quot.mk _ x = q ∧ P x} = Nat.card (Orb g h) := by
  symm
  let F : Orb g h → Orb g' h' := Quot.lift (fun x => Quot.mk _ (s x)) (by
    rintro x y (rfl | rfl); exacts [(hsg x).symm, (hsh x).symm])
  have hF : ∀ q, ∃ x, Quot.mk _ x = F q ∧ P x := by
    intro q; obtain ⟨x, rfl⟩ := Quot.exists_rep q; exact ⟨s x, rfl, hPs x⟩
  refine Nat.card_eq_of_bijective (fun q => ⟨F q, hF q⟩) ⟨?_, ?_⟩
  · intro p q e
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    have e' : (Quot.mk _ (s x) : Orb g' h') = Quot.mk _ (s y) := congrArg Subtype.val e
    have := (eqvGen_iff (fun t => P t ∧ (Quot.mk _ (π t) : Orb g h) = Quot.mk _ y) ?_
      (Quot.eqvGen_exact e')).2 ⟨hPs y, by rw [hπs]⟩
    · rw [← this.2, hπs]
    · rintro t u (rfl | rfl)
      · exact ⟨fun ht => ⟨(hPg t).2 ht.1, by rw [hπg t ht.1, ht.2]⟩,
          fun ht => ⟨(hPg t).1 ht.1, by rw [← hπg t ((hPg t).1 ht.1), ht.2]⟩⟩
      · exact ⟨fun ht => ⟨(hPh t).2 ht.1, by rw [hπh t ht.1, ht.2]⟩,
          fun ht => ⟨(hPh t).1 ht.1, by rw [← hπh t ((hPh t).1 ht.1), ht.2]⟩⟩
  · rintro ⟨q, x, rfl, hx⟩
    exact ⟨Quot.mk _ (π x), Subtype.ext (hsπ x hx)⟩

end Orbits

/-! ## Orders, orientability, connectedness of a map -/

section Maps

variable {D : Type*} (M : GMap D)

theorem invols_vtx : Invols M.a1 M.a2 := ⟨M.a1_a1, M.a2_a2, M.a1_ne, M.a2_ne⟩
theorem invols_face : Invols M.a0 M.a1 := ⟨M.a0_a0, M.a1_a1, M.a0_ne, M.a1_ne⟩
theorem invols_edge : Invols M.a0 M.a2 := ⟨M.a0_a0, M.a2_a2, M.a0_ne, M.a2_ne⟩

/-- The order of the vertex of a flag: the number of edge ends around it. -/
noncomputable def ord (d : D) : ℕ := minimalPeriod (rot M.a1 M.a2) d

/-- The order of the face of a flag: its number of sides. -/
noncomputable def faceOrd (d : D) : ℕ := minimalPeriod (rot M.a0 M.a1) d

/-- A vertex of finite order `k` has `2k` flags. -/
theorem card_vtx_flags {d : D} (hd : 0 < ord M d) :
    Nat.card {e // M.vtx e = M.vtx d} = 2 * ord M d := (invols_vtx M).card_orbit hd

theorem ord_pos [Finite D] (d : D) : 0 < ord M d :=
  minimalPeriod_pos_of_mem_periodicPts ((invols_vtx M).rot_injective.mem_periodicPts d)

theorem ord_vtx [Finite D] {d e : D} (h : M.vtx e = M.vtx d) : ord M e = ord M d := by
  obtain ⟨i, -, rfl | rfl⟩ := ((invols_vtx M).mk_eq_iff (ord_pos M d)).1 h
  · exact (invols_vtx M).period_iterate i d
  · exact ((invols_vtx M).period_g _).trans ((invols_vtx M).period_iterate i d)

/-- A map is orientable when its flags can be given two signs, each involution changing the sign. -/
def Orientable : Prop :=
  ∃ s : D → Bool, ∀ d, s (M.a0 d) = !s d ∧ s (M.a1 d) = !s d ∧ s (M.a2 d) = !s d

/-- A map is connected when the three involutions join any two flags. -/
def Connected : Prop :=
  ∀ d e : D, Relation.EqvGen (fun x y => y = M.a0 x ∨ y = M.a1 x ∨ y = M.a2 x) d e

/-- Two flags are joined by the three involutions. -/
abbrev Joined : D → D → Prop :=
  Relation.EqvGen (fun x y => y = M.a0 x ∨ y = M.a1 x ∨ y = M.a2 x)

variable {M} in
/-- The three edge flags met in turning along a new edge from `a1 t` to `a1 (a0 t)`. -/
theorem joined_corner {t u v : D} (hu : M.a1 t = u) (hv : M.a1 (M.a0 t) = v) :
    Joined M u v :=
  (Relation.EqvGen.rel t u (.inr (.inl hu.symm))).symm.trans _ _ _
    ((Relation.EqvGen.rel t _ (.inl rfl)).trans _ _ _ (.rel _ v (.inr (.inl hv.symm))))

variable {M} in
/-- A criterion for the connectedness of a map obtained from a connected one. -/
theorem connected_of {T : Type*} {N : GMap T} (old : D → T) (base : T → D) (hM : Connected M)
    (h0 : ∀ d, Joined N (old d) (old (M.a0 d))) (h1 : ∀ d, Joined N (old d) (old (M.a1 d)))
    (h2 : ∀ d, Joined N (old d) (old (M.a2 d))) (hb : ∀ t, Joined N t (old (base t))) :
    Connected N := by
  have hold : ∀ d e, Joined M d e → Joined N (old d) (old e) := by
    intro d e h
    induction h with
    | rel d e h => rcases h with rfl | rfl | rfl; exacts [h0 d, h1 d, h2 d]
    | refl d => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  exact fun t u => (hb t).trans _ _ _ ((hold _ _ (hM _ _)).trans _ _ _ (hb u).symm)

/-- Four flags for each edge. -/
theorem card_edge [Finite D] : 4 * Nat.card M.Edge = Nat.card D := by
  classical
  have := Fintype.ofFinite D
  have h2 : ∀ d, minimalPeriod (rot M.a0 M.a2) d = 2 := fun d =>
    minimalPeriod_eq_prime (by
      change M.a2 (M.a0 (M.a2 (M.a0 d))) = d
      rw [M.a0_a2, M.a2_a2, M.a0_a0]) (by
      intro h
      exact M.a02_ne d ((M.a0_a2 d).trans h))
  have h := (invols_edge M).card_orb (fun _ => True) (by simp) (by simp)
  have e : Nat.card {q : Orb M.a0 M.a2 // ∃ x, Quot.mk _ x = q ∧ True} = Nat.card M.Edge :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun q => by
      obtain ⟨x, rfl⟩ := Quot.exists_rep q; exact ⟨x, rfl, trivial⟩)
  rw [e] at h
  simp only [ite_true, h2, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h
  have : (4 * Nat.card M.Edge : ℚ) = Nat.card D := by rw [h]; push_cast; ring
  exact_mod_cast this

end Maps

/-- If all the elements satisfying `P` have period `k`, there are `2k` of them in each orbit. -/
theorem card_orb_const {T : Type*} [Finite T] {g h : T → T} (I : Invols g h) (P : T → Prop)
    (hPg : ∀ x, P (g x) ↔ P x) (hPh : ∀ x, P (h x) ↔ P x) {k : ℕ} (hk : 0 < k)
    (hP : ∀ x, P x → minimalPeriod (rot g h) x = k) :
    2 * k * Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ P x} = Nat.card {x // P x} := by
  classical
  have := Fintype.ofFinite T
  have hc := I.card_orb P hPg hPh
  have h' : ∀ x, (if P x then (1 : ℚ) / (2 * minimalPeriod (rot g h) x) else 0) =
      (if P x then 1 else 0) * (1 / (2 * k)) := by
    intro x
    by_cases hx : P x
    · simp [hx, hP x hx]
    · simp [hx]
  simp only [h', ← Finset.sum_mul, Finset.sum_boole] at hc
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hc
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (2 * k * Nat.card {q : Orb g h // ∃ x, Quot.mk _ x = q ∧ P x} : ℚ) =
      Nat.card {x // P x} := by rw [hc]; field_simp
  exact_mod_cast this

/-! ## The surface `𝒳₀` and its marked vertices -/

/-- The surface `𝒳₀`: a map with some marked vertices, the supersingular ones, of orders `4m`,
around which two sorts of faces alternate, the sub-stable (`sub`) and the stable ones. -/
@[montpellier "154, 1"]
structure Marking {D : Type*} (M : GMap D) where
  /-- The flags at the supersingular vertices. -/
  S : D → Prop
  S_a1 : ∀ d, S (M.a1 d) ↔ S d
  S_a2 : ∀ d, S (M.a2 d) ↔ S d
  /-- The flags of the sub-stable faces. -/
  sub : D → Prop
  sub_a1 : ∀ d, S d → (sub (M.a1 d) ↔ sub d)
  sub_a2 : ∀ d, S d → (sub (M.a2 d) ↔ ¬ sub d)
  ord4 : ∀ d, S d → ∃ m, 0 < m ∧ ord M d = 4 * m

namespace Marking

variable {D : Type*} {M : GMap D} (K : Marking M)

/-- The opposite flag at the same vertex: half a turn, `2m` steps for a vertex of order `4m`. -/
@[montpellier "154, 6"]
noncomputable def opp (_K : Marking M) (d : D) : D := (rot M.a1 M.a2)^[ord M d / 2] d

/-- The number of marked vertices: the number of pseudo-lines. -/
noncomputable def nb : ℕ := Nat.card {q : M.Vtx // ∃ d, Quot.mk _ d = q ∧ K.S d}

open Classical in
theorem nb_eq_sum [Fintype D] :
    (K.nb : ℚ) = ∑ d, if K.S d then (1 : ℚ) / (2 * ord M d) else 0 :=
  (invols_vtx M).card_orb K.S K.S_a1 K.S_a2

variable {K}

theorem S_iterate (k : ℕ) (d : D) : K.S ((rot M.a1 M.a2)^[k] d) ↔ K.S d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', rot, K.S_a2, K.S_a1, ih]

theorem S_opp (d : D) : K.S (K.opp d) ↔ K.S d := S_iterate _ d

theorem S_of_vtx {d e : D} (h : M.vtx e = M.vtx d) : K.S e ↔ K.S d :=
  eqvGen_iff K.S (by rintro x y (rfl | rfl); exacts [(K.S_a1 x).symm, (K.S_a2 x).symm])
    (Quot.eqvGen_exact h)

theorem vtx_opp (d : D) : M.vtx (K.opp d) = M.vtx d := by
  rw [opp]
  generalize ord M d / 2 = k
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', rot, GMap.vtx_a2, GMap.vtx_a1, ih]

theorem ord_opp (d : D) : ord M (K.opp d) = ord M d := (invols_vtx M).period_iterate _ _

theorem opp_opp {d : D} (hd : K.S d) : K.opp (K.opp d) = d := by
  obtain ⟨m, -, hm⟩ := K.ord4 d hd
  rw [opp, ord_opp, opp, ← iterate_add_apply, show ord M d / 2 + ord M d / 2 = ord M d by omega]
  exact iterate_minimalPeriod

theorem opp_a1 {d : D} (hd : K.S d) : K.opp (M.a1 d) = M.a1 (K.opp d) := by
  have h := (invols_vtx M).rot_g_rot (ord M d / 2) (K.opp d)
  have e : (rot M.a1 M.a2)^[ord M d / 2] (K.opp d) = d := by
    have := opp_opp hd
    rwa [opp, ord_opp] at this
  rw [e] at h
  rw [← h, opp, show ord M (M.a1 d) = ord M d from (invols_vtx M).period_g d]

theorem opp_rot {d : D} : K.opp (rot M.a1 M.a2 d) = rot M.a1 M.a2 (K.opp d) := by
  rw [opp, show ord M (rot M.a1 M.a2 d) = ord M d from (invols_vtx M).period_rot d,
    ← iterate_succ_apply, iterate_succ_apply', opp]

theorem opp_a2 {d : D} (hd : K.S d) : K.opp (M.a2 d) = M.a2 (K.opp d) := by
  have h : M.a2 d = rot M.a1 M.a2 (M.a1 d) := by rw [rot, M.a1_a1]
  rw [h, opp_rot, opp_a1 hd, rot, M.a1_a1]

theorem opp_ne {d : D} (hd : K.S d) : K.opp d ≠ d := by
  obtain ⟨m, h0, hm⟩ := K.ord4 d hd
  exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (n := ord M d / 2) (by omega)
    (show ord M d / 2 < ord M d by omega)

theorem opp_a1_ne (d : D) : K.opp d ≠ M.a1 d := fun h =>
  (invols_vtx M).g_rot_ne (ord M d / 2) d (by
    change M.a1 (K.opp d) = d; rw [h, M.a1_a1])

theorem opp_a2_ne {d : D} (hd : K.S d) : K.opp d ≠ M.a2 d := by
  intro h
  obtain ⟨m, h0, hm⟩ := K.ord4 d hd
  rw [opp, show ord M d / 2 = (2 * m - 1) + 1 by omega, iterate_succ_apply', rot] at h
  have := congrArg M.a2 h
  rw [M.a2_a2, M.a2_a2] at this
  exact (invols_vtx M).g_rot_ne _ _ this

end Marking

/-! ## Maps obtained by modifying `𝒳₀` at the marked vertices -/

section Over

variable {D T : Type*} {M : GMap D} (K : Marking M) (N : GMap T)

/-- `N` coincides with `M` away from the marked vertices, and its vertices over them have
order `k`. -/
structure Over (k : ℕ) where
  /-- The flag of `𝒳₀` from which a flag comes. -/
  base : T → D
  /-- The flags of `𝒳₀` are kept. -/
  old : D → T
  base_old : ∀ d, base (old d) = d
  old_base : ∀ t, ¬ K.S (base t) → old (base t) = t
  a1_old : ∀ d, ¬ K.S d → N.a1 (old d) = old (M.a1 d)
  a2_old : ∀ d, ¬ K.S d → N.a2 (old d) = old (M.a2 d)
  vtx_a1 : ∀ t, M.vtx (base (N.a1 t)) = M.vtx (base t)
  vtx_a2 : ∀ t, M.vtx (base (N.a2 t)) = M.vtx (base t)
  ord_eq : ∀ t, K.S (base t) → ord N t = k

namespace Over

variable {K N} {k : ℕ} (O : Over K N k)
include O

theorem ord_old (d : D) (hd : ¬ K.S d) : ord N (O.old d) = ord M d := by
  have h : ∀ i, (rot N.a1 N.a2)^[i] (O.old d) = O.old ((rot M.a1 M.a2)^[i] d) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi : ¬ K.S ((rot M.a1 M.a2)^[i] d) := fun hs => hd ((Marking.S_iterate i d).1 hs)
      rw [iterate_succ_apply', ih, iterate_succ_apply', rot, O.a1_old _ hi,
        O.a2_old _ (fun hs => hi ((K.S_a1 _).1 hs)), rot]
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun i => ?_
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, h]
  exact (LeftInverse.injective O.base_old).eq_iff

/-- The number of vertices, those over the marked ones being counted by their flags. -/
theorem card_vtx [Finite D] [Finite T] (hk : 0 < k) :
    (Nat.card N.Vtx : ℚ) + K.nb =
      Nat.card M.Vtx + Nat.card {t // K.S (O.base t)} / (2 * k) := by
  classical
  have := Fintype.ofFinite T
  have := Fintype.ofFinite D
  have h1 := card_orb_split (g := N.a1) (h := N.a2) (fun t => K.S (O.base t))
    (fun t => Marking.S_of_vtx (O.vtx_a1 t)) (fun t => Marking.S_of_vtx (O.vtx_a2 t))
  have h2 := card_orb_split (g := M.a1) (h := M.a2) K.S K.S_a1 K.S_a2
  have h3 := card_orb_const (invols_vtx N) (fun t => K.S (O.base t))
    (fun t => Marking.S_of_vtx (O.vtx_a1 t)) (fun t => Marking.S_of_vtx (O.vtx_a2 t)) hk O.ord_eq
  have h4 := (invols_vtx N).card_orb (fun t => ¬ K.S (O.base t))
    (fun t => not_congr (Marking.S_of_vtx (O.vtx_a1 t)))
    (fun t => not_congr (Marking.S_of_vtx (O.vtx_a2 t)))
  have h5 := (invols_vtx M).card_orb (fun d => ¬ K.S d) (fun d => not_congr (K.S_a1 d))
    (fun d => not_congr (K.S_a2 d))
  have h6 : (∑ t, if ¬ K.S (O.base t) then (1 : ℚ) / (2 * minimalPeriod (rot N.a1 N.a2) t)
      else 0) = ∑ d, if ¬ K.S d then (1 : ℚ) / (2 * minimalPeriod (rot M.a1 M.a2) d) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun t _ => O.base t) (fun d _ => O.old d) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simpa using ht
    · intro d hd; simpa [O.base_old] using hd
    · intro t ht; exact O.old_base t (by simpa using ht)
    · intro d _; exact O.base_old d
    · intro t ht
      have ht : ¬ K.S (O.base t) := by simpa using ht
      have := O.ord_old _ ht
      rw [O.old_base t ht] at this
      simp only [ord] at this
      rw [this]
  have h7 : (Nat.card {q : Orb N.a1 N.a2 // ∃ x, Quot.mk _ x = q ∧ ¬ K.S (O.base x)} : ℚ) =
      Nat.card {q : Orb M.a1 M.a2 // ∃ x, Quot.mk _ x = q ∧ ¬ K.S x} := by
    rw [h4, h5]; convert h6
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have h3' : (Nat.card {q : Orb N.a1 N.a2 // ∃ x, Quot.mk _ x = q ∧ K.S (O.base x)} : ℚ) =
      Nat.card {t // K.S (O.base t)} / (2 * k) := by
    rw [← h3]; push_cast; field_simp
  have h1' := congrArg (Nat.cast : ℕ → ℚ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℚ) h2
  rw [Nat.cast_add] at h1' h2'
  rw [h3', h7] at h1'
  have h8 : (Nat.card M.Vtx : ℚ) = K.nb +
      Nat.card {q : Orb M.a1 M.a2 // ∃ x, Quot.mk _ x = q ∧ ¬ K.S x} := h2'
  have h9 : (Nat.card N.Vtx : ℚ) = _ := h1'
  rw [h9, h8]; ring

/-- The vertices over one marked vertex. -/
theorem card_over [Finite T] (hk : 0 < k) (d : D) (hd : K.S d) :
    2 * k * Nat.card {q : N.Vtx // ∃ t, Quot.mk _ t = q ∧ M.vtx (O.base t) = M.vtx d} =
      Nat.card {t // M.vtx (O.base t) = M.vtx d} :=
  card_orb_const (invols_vtx N) (fun t => M.vtx (O.base t) = M.vtx d)
    (fun t => by rw [O.vtx_a1]) (fun t => by rw [O.vtx_a2]) hk
    fun t ht => O.ord_eq t ((Marking.S_of_vtx ht).2 hd)

end Over

end Over

/-! ## `𝒳₁` and `𝒳₁'`: a face in the place of a vertex -/

section Cut

/-- The flags of `𝒳₁` and `𝒳₁'`: those of `𝒳₀`, and, for each flag of `Q`, two flags of a new
edge, one on the side of the old face (`out`), one on the side of the new face (`inn`). -/
inductive Flag3 {D : Type*} (Q : D → Prop)
  | old (d : D)
  | out (d : D) (h : Q d)
  | inn (d : D) (h : Q d)

/-- The data for cutting the corners `Q` of a map by new edges: `nu` goes from one end of a new edge
to the neighbouring end of the next one along the new face. -/
structure Cut {D : Type*} (M : GMap D) where
  /-- The corners which are cut. -/
  Q : D → Prop
  Q_a1 : ∀ d, Q (M.a1 d) ↔ Q d
  /-- The next end of a new edge. -/
  nu : D → D
  Q_nu : ∀ d, Q d → Q (nu d)
  nu_nu : ∀ d, nu (nu d) = d
  nu_ne : ∀ d, nu d ≠ d

variable {D : Type*} {M : GMap D}

namespace Cut

variable (C : Cut M)

open Classical in
/-- The map with the corners cut. -/
noncomputable def map : GMap (Flag3 C.Q) where
  a0
    | .old d => .old (M.a0 d)
    | .out d h => .out (M.a1 d) ((C.Q_a1 d).2 h)
    | .inn d h => .inn (M.a1 d) ((C.Q_a1 d).2 h)
  a1
    | .old d => if h : C.Q d then .out d h else .old (M.a1 d)
    | .out d _ => .old d
    | .inn d h => .inn (C.nu d) (C.Q_nu d h)
  a2
    | .old d => .old (M.a2 d)
    | .out d h => .inn d h
    | .inn d h => .out d h
  a0_a0 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a0_a0, M.a1_a1]
  a1_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : C.Q d
      · simp [h]
      · simp [h, C.Q_a1, M.a1_a1]
    · simp [h]
    · simp [C.nu_nu]
  a2_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a2_a2]
  a0_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a0_ne, M.a1_ne]
  a1_ne := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : C.Q d <;> simp [h, M.a1_ne]
    · simp
    · simp [C.nu_ne]
  a2_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a2_ne]
  a0_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a0_a2]
  a02_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a02_ne]

theorem a1_old_pos {d : D} (h : C.Q d) : C.map.a1 (.old d) = .out d h := dite_eq_left h
theorem a1_old_neg {d : D} (h : ¬ C.Q d) : C.map.a1 (.old d) = .old (M.a1 d) := dite_eq_right h

/-- The flag of `𝒳₀` from which a flag comes. -/
def base {Q : D → Prop} : Flag3 Q → D
  | .old d => d
  | .out d _ => d
  | .inn d _ => d

/-- The flags of the new faces. -/
def Inner {Q : D → Prop} : Flag3 Q → Prop
  | .inn _ _ => True
  | _ => False

/-- The flags of the cut map: one for each old flag, two more for each flag of `Q`. -/
def flagEquiv (Q : D → Prop) : Flag3 Q ≃ D ⊕ {d // Q d} ⊕ {d // Q d} where
  toFun
    | .old d => .inl d
    | .out d h => .inr (.inl ⟨d, h⟩)
    | .inn d h => .inr (.inr ⟨d, h⟩)
  invFun
    | .inl d => .old d
    | .inr (.inl d) => .out d.val d.property
    | .inr (.inr d) => .inn d.val d.property
  left_inv := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  right_inv := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl

instance [Finite D] (Q : D → Prop) : Finite (Flag3 Q) := Finite.of_equiv _ (flagEquiv Q).symm

theorem card_flag [Finite D] (Q : D → Prop) :
    Nat.card (Flag3 Q) = Nat.card D + 2 * Nat.card {d // Q d} := by
  rw [Nat.card_congr (flagEquiv Q), Nat.card_sum, Nat.card_sum]; ring

/-- The flags which come from flags satisfying `R`. -/
theorem card_base [Finite D] (Q R : D → Prop) :
    Nat.card {t : Flag3 Q // R (base t)} =
      Nat.card {d // R d} + 2 * Nat.card {d // R d ∧ Q d} := by
  let e : {t : Flag3 Q // R (base t)} ≃ {d // R d} ⊕ {d // R d ∧ Q d} ⊕ {d // R d ∧ Q d} :=
    { toFun := fun
        | ⟨.old d, h⟩ => .inl ⟨d, h⟩
        | ⟨.out d h, h'⟩ => .inr (.inl ⟨d, h', h⟩)
        | ⟨.inn d h, h'⟩ => .inr (.inr ⟨d, h', h⟩)
      invFun := fun
        | .inl d => ⟨.old d.val, d.property⟩
        | .inr (.inl d) => ⟨.out d.val d.property.2, d.property.1⟩
        | .inr (.inr d) => ⟨.inn d.val d.property.2, d.property.1⟩
      left_inv := by rintro ⟨d | ⟨d, h⟩ | ⟨d, h⟩, h'⟩ <;> rfl
      right_inv := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum]; ring

/-- The faces of `𝒳₀` are kept. -/
theorem card_outer [Finite D] :
    Nat.card {q : C.map.Face // ∃ t, Quot.mk _ t = q ∧ ¬ Inner t} = Nat.card M.Face := by
  refine card_orb_congr (fun t => ¬ Inner t) ?_ ?_ Flag3.old base (fun _ => id) (fun _ => rfl)
    ?_ ?_ ?_ ?_ ?_
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : C.Q d
      · rw [C.a1_old_pos h]; rfl
      · rw [C.a1_old_neg h]; rfl
    · rfl
    · rfl
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) ht
    · rfl
    · exact (C.map.face_a1 (.out d h) :)
    · exact absurd trivial ht
  · exact fun d => C.map.face_a0 (.old d)
  · intro d
    by_cases h : C.Q d
    · have h1 : C.map.face (.old (M.a1 d)) = C.map.face (.out (M.a1 d) ((C.Q_a1 d).2 h)) :=
        C.map.face_a1 (.out _ _)
      have h2 : C.map.face (.out (M.a1 d) ((C.Q_a1 d).2 h)) = C.map.face (.out d h) :=
        C.map.face_a0 (.out d h)
      have h3 : C.map.face (.old d) = C.map.face (.out d h) := C.map.face_a1 (.out d h)
      exact h1.trans (h2.trans h3.symm)
    · have := C.map.face_a1 (.old d)
      rwa [C.a1_old_neg h] at this
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) ht
    · exact M.face_a0 d
    · exact M.face_a1 d
    · exact absurd trivial ht
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) ht
    · by_cases h : C.Q d
      · rw [C.a1_old_pos h]; rfl
      · rw [C.a1_old_neg h]; exact M.face_a1 d
    · rfl
    · exact absurd trivial ht

/-- The rotation around a new face. -/
theorem face_iterate (d : D) (h : C.Q d) (k : ℕ) :
    ∃ h', (rot C.map.a0 C.map.a1)^[k] (.inn d h) =
      .inn ((fun e => C.nu (M.a1 e))^[k] d) h' := by
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    obtain ⟨h', e⟩ := ih
    refine ⟨by rw [iterate_succ_apply']; exact C.Q_nu _ ((C.Q_a1 _).2 h'), ?_⟩
    rw [iterate_succ_apply', e]
    simp only [iterate_succ_apply']
    rfl

theorem faceOrd_inn (d : D) (h : C.Q d) :
    faceOrd C.map (.inn d h) = minimalPeriod (fun e => C.nu (M.a1 e)) d := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  obtain ⟨h', e⟩ := C.face_iterate d h k
  rw [IsPeriodicPt, IsPeriodicPt, IsFixedPt, IsFixedPt, e, Flag3.inn.injEq]

open Classical in
/-- The number of faces: the old ones, and the new ones counted by their flags. -/
theorem card_face [Fintype D] :
    (Nat.card C.map.Face : ℚ) = Nat.card M.Face +
      ∑ d, if C.Q d then (1 : ℚ) / (2 * minimalPeriod (fun e => C.nu (M.a1 e)) d) else 0 := by
  have := Fintype.ofFinite (Flag3 C.Q)
  have hP0 : ∀ t, Inner (C.map.a0 t) ↔ Inner t := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  have hP1 : ∀ t, Inner (C.map.a1 t) ↔ Inner t := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : C.Q d
      · rw [C.a1_old_pos h]; rfl
      · rw [C.a1_old_neg h]; rfl
    · rfl
    · rfl
  have h1 := card_orb_split (g := C.map.a0) (h := C.map.a1) Inner hP0 hP1
  have h2 := (invols_face C.map).card_orb Inner hP0 hP1
  have h3 := C.card_outer
  have h4 : (Nat.card C.map.Face : ℚ) = _ := congrArg (Nat.cast : ℕ → ℚ) h1
  rw [Nat.cast_add] at h4
  change _ = _ + (Nat.card {q : C.map.Face // ∃ t, Quot.mk _ t = q ∧ ¬ Inner t} : ℚ) at h4
  rw [h3, h2] at h4
  rw [h4, add_comm, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  symm
  refine Finset.sum_bij (fun d hd => Flag3.inn d (Finset.mem_filter.1 hd).2) ?_ ?_ ?_ ?_
  · intro d hd; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, trivial⟩
  · intro d _ e _ h; exact (Flag3.inn.injEq _ _ _ _ ▸ h :)
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩) ht
    · exact absurd (Finset.mem_filter.1 ht).2 id
    · exact absurd (Finset.mem_filter.1 ht).2 id
    · exact ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
  · intro d hd
    have := C.faceOrd_inn d (Finset.mem_filter.1 hd).2
    simp only [faceOrd] at this
    rw [this]

theorem rot_old {d : D} (h : C.Q d) : rot C.map.a1 C.map.a2 (.old d) = .inn d h := by
  rw [rot, C.a1_old_pos h]; rfl
theorem rot_old_neg {d : D} (h : ¬ C.Q d) :
    rot C.map.a1 C.map.a2 (.old d) = .old (M.a2 (M.a1 d)) := by
  rw [rot, C.a1_old_neg h]; rfl
theorem rot_out {d : D} (h : C.Q d) :
    rot C.map.a1 C.map.a2 (.out d h) = .old (M.a2 d) := rfl
theorem rot_inn {d : D} (h : C.Q d) :
    rot C.map.a1 C.map.a2 (.inn d h) = .out (C.nu d) (C.Q_nu d h) := rfl

/-- The cut map over `𝒳₀`. -/
noncomputable def toOver (K : Marking M) (k : ℕ) (hQ : ∀ d, C.Q d → K.S d)
    (hnu : ∀ d, M.vtx (C.nu d) = M.vtx d) (hk : ∀ t, K.S (base t) → ord C.map t = k) :
    Over K C.map k where
  base := base
  old := .old
  base_old _ := rfl
  old_base := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩) hd
    exacts [rfl, absurd (hQ d h) hd, absurd (hQ d h) hd]
  a1_old d hd := C.a1_old_neg fun h => hd (hQ d h)
  a2_old _ _ := rfl
  vtx_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : C.Q d
      · rw [C.a1_old_pos h]; rfl
      · rw [C.a1_old_neg h]; exact GMap.vtx_a1 d
    · rfl
    · exact hnu d
  vtx_a2 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    exacts [GMap.vtx_a2 d, rfl, rfl]
  ord_eq := hk

/-- The cut map is connected if the map is. -/
theorem connected (hM : Connected M) : Connected C.map := by
  have hs : ∀ t u, u = C.map.a0 t ∨ u = C.map.a1 t ∨ u = C.map.a2 t → Joined C.map t u :=
    fun t u h => .rel _ _ h
  refine connected_of (N := C.map) .old base hM (fun d => hs _ _ (.inl rfl)) ?_
    (fun d => hs _ _ (.inr (.inr rfl))) ?_
  · intro d
    by_cases h : C.Q d
    · exact joined_corner (t := .out d h) rfl rfl
    · exact hs _ _ (.inr (.inl (C.a1_old_neg h).symm))
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · exact .refl _
    · exact hs _ _ (.inr (.inl rfl))
    · exact (hs (.inn d h) (.out d h) (.inr (.inr rfl))).trans _ _ _
        (hs _ _ (.inr (.inl rfl)))

/-- The number of edges. -/
theorem card_edge_map [Finite D] :
    4 * Nat.card C.map.Edge = 4 * Nat.card M.Edge + 2 * Nat.card {d // C.Q d} := by
  rw [card_edge, card_edge, card_flag]

/-- Cutting corners by new faces keeps orientability, when `nu` is a product of an odd number of
the involutions. -/
theorem orientable_iff (hnu : ∀ s : D → Bool, (∀ d, s (M.a1 d) = !s d ∧ s (M.a2 d) = !s d) →
    ∀ d, s (C.nu d) = !s d) : Orientable C.map ↔ Orientable M := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun d => s (.old d), fun d => ⟨(hs (.old d)).1, ?_, (hs (.old d)).2.2⟩⟩
    by_cases h : C.Q d
    · have h1 := (hs (.out d h)).2.1
      have h2 := (hs (.out (M.a1 d) ((C.Q_a1 d).2 h))).2.1
      have h3 := (hs (.out d h)).1
      change s (.old d) = _ at h1
      change s (.old (M.a1 d)) = _ at h2
      change s (.out (M.a1 d) _) = _ at h3
      change s (.old (M.a1 d)) = !s (.old d)
      rw [h2, h3, h1]
    · have := (hs (.old d)).2.1
      rwa [C.a1_old_neg h] at this
  · rintro ⟨s, hs⟩
    refine ⟨fun | .old d => s d | .out d _ => !s d | .inn d _ => s d, ?_⟩
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩)
    · refine ⟨(hs d).1, ?_, (hs d).2.2⟩
      by_cases h : C.Q d
      · rw [C.a1_old_pos h]
      · rw [C.a1_old_neg h]; exact (hs d).2.1
    · exact ⟨congrArg _ (hs d).2.1, (Bool.not_not _).symm, (Bool.not_not _).symm⟩
    · exact ⟨(hs d).2.1, hnu s (fun d => (hs d).2) d, rfl⟩

end Cut

end Cut

/-! ### The surface `𝒳₁'` -/

section Disc

variable {D : Type*} {M : GMap D} (K : Marking M)

theorem ord_four {T : Type*} {N : GMap T} {t : T}
    (h4 : rot N.a1 N.a2 (rot N.a1 N.a2 (rot N.a1 N.a2 (rot N.a1 N.a2 t))) = t)
    (h2 : rot N.a1 N.a2 (rot N.a1 N.a2 t) ≠ t) : ord N t = 4 :=
  minimalPeriod_eq_prime_pow (p := 2) (k := 1) h2 h4

namespace Marking

/-- Every supersingular vertex is replaced by a face, each of the faces around it getting one
side. -/
@[montpellier "154, 2"]
def cut₁' : Cut M where
  Q := K.S
  Q_a1 := K.S_a1
  nu := M.a2
  Q_nu d h := (K.S_a2 d).2 h
  nu_nu := M.a2_a2
  nu_ne := M.a2_ne

/-- **The surface `𝒳₁'`**: « remplaçant chaque sommet supercritique `s` par un petit disque ». -/
@[montpellier "154, 2"]
noncomputable def X₁' : GMap (Flag3 K.cut₁'.Q) := K.cut₁'.map

/-- **Page 3**: the vertices on the supersingular faces of `𝒳₁'` are of order `3`. -/
@[montpellier "154, 3"]
theorem ord_X₁' (t : Flag3 K.cut₁'.Q) (ht : K.S (Cut.base t)) : ord K.X₁' t = 3 := by
  have h2 : ∀ d, K.S d → K.S (M.a2 d) := fun d h => (K.S_a2 d).2 h
  apply minimalPeriod_eq_prime
  · let f := rot K.cut₁'.map.a1 K.cut₁'.map.a2
    change f (f (f t)) = t
    simp only [f]
    rcases t with d | ⟨d, h⟩ | ⟨d, h⟩
    · rw [Cut.rot_old _ (show K.cut₁'.Q d from ht), Cut.rot_inn, Cut.rot_out]
      exact congrArg _ (M.a2_a2 d)
    · rw [Cut.rot_out, Cut.rot_old _ (show K.cut₁'.Q (M.a2 d) from h2 d h), Cut.rot_inn]
      exact (Flag3.out.injEq _ _ _ _).mpr (M.a2_a2 d)
    · rw [Cut.rot_inn, Cut.rot_out]
      have : M.a2 (K.cut₁'.nu d) = d := M.a2_a2 d
      rw [this, Cut.rot_old _ h]
  · change rot K.cut₁'.map.a1 K.cut₁'.map.a2 t ≠ t
    rcases t with d | ⟨d, h⟩ | ⟨d, h⟩
    · rw [Cut.rot_old _ (show K.cut₁'.Q d from ht)]; simp
    · rw [Cut.rot_out]; simp
    · rw [Cut.rot_inn]; simp

/-- `𝒳₁'` over `𝒳₀`. -/
noncomputable def over₁' : Over K K.X₁' 3 :=
  K.cut₁'.toOver K 3 (fun _ => id) (fun d => GMap.vtx_a2 d) K.ord_X₁'

/-- The new face at a supersingular vertex of order `4m` has `4m` sides. -/
@[montpellier "154, 2"]
theorem faceOrd_X₁' (d : D) (h : K.S d) : faceOrd K.X₁' (.inn d h) = ord M d :=
  K.cut₁'.faceOrd_inn d h

end Marking

/-! ### The surface `𝒳₁` -/

namespace Marking

/-- Every supersingular vertex is replaced by a face which has a side on each sub-stable face and
a vertex on each stable one. -/
@[montpellier "154, 1"]
def cut₁ : Cut M where
  Q d := K.S d ∧ K.sub d
  Q_a1 d := by rw [K.S_a1]; exact and_congr_right fun h => K.sub_a1 d h
  nu d := M.a2 (M.a1 (M.a2 d))
  Q_nu := by
    rintro d ⟨h, h'⟩
    have h1 := (K.S_a2 d).2 h
    have h2 := (K.S_a1 _).2 h1
    exact ⟨(K.S_a2 _).2 h2, by rw [K.sub_a2 _ h2, K.sub_a1 _ h1, K.sub_a2 _ h]; simpa⟩
  nu_nu d := by rw [M.a2_a2, M.a1_a1, M.a2_a2]
  nu_ne d h := M.a1_ne (M.a2 d) (by rw [← GMap.a2_eq_iff, h])

/-- **The surface `𝒳₁`**, where the supersingular positions are faces and « autour de la face
supersingulière `F_i` » come the sub-stable faces, two consecutive ones having between them a
stable face which touches `F_i` at a vertex. -/
@[montpellier "154, 1"]
noncomputable def X₁ : GMap (Flag3 K.cut₁.Q) := K.cut₁.map

theorem not_sub_a2 {d : D} (h : K.S d) (h' : K.sub d) : ¬ K.cut₁.Q (M.a2 d) :=
  fun h1 => (K.sub_a2 d h).1 h1.2 h'

/-- **Page 2**: the vertices on the supersingular faces of `𝒳₁` are of order `4`. -/
@[montpellier "154, 2"]
theorem ord_X₁ (t : Flag3 K.cut₁.Q) (ht : K.S (Cut.base t)) : ord K.X₁ t = 4 := by
  have h2 : ∀ d, K.S d → K.S (M.a2 d) := fun d h => (K.S_a2 d).2 h
  have h1 : ∀ d, K.S d → K.S (M.a1 d) := fun d h => (K.S_a1 d).2 h
  have key : ∀ d, M.a2 (K.cut₁.nu d) = M.a1 (M.a2 d) := fun d => M.a2_a2 _
  have neg : ∀ {d}, K.cut₁.Q d → ¬ K.cut₁.Q (M.a2 d) := fun h => K.not_sub_a2 h.1 h.2
  have neg' : ∀ {d}, K.cut₁.Q d → ¬ K.cut₁.Q (M.a1 (M.a2 d)) := fun h h' =>
    neg h ((K.cut₁.Q_a1 _).1 h')
  have back : ∀ d, M.a2 (M.a1 (M.a1 (M.a2 d))) = d := fun d => by rw [M.a1_a1, M.a2_a2]
  have main : ∀ d, K.cut₁.Q d → ord K.X₁ (.old d) = 4 := by
    intro d hd
    refine ord_four ?_ ?_
    · let f := rot K.cut₁.map.a1 K.cut₁.map.a2
      change f (f (f (f (.old d)))) = _
      simp only [f]
      rw [Cut.rot_old _ hd, Cut.rot_inn, Cut.rot_out, key, Cut.rot_old_neg _ (neg' hd), back]
    · let f := rot K.cut₁.map.a1 K.cut₁.map.a2
      change f (f (.old d)) ≠ _
      simp only [f]
      rw [Cut.rot_old _ hd, Cut.rot_inn]; simp
  have hrot := fun t => (invols_vtx K.X₁).period_rot t
  have hinn : ∀ d h, ord K.X₁ (.inn d h) = 4 := fun d h => by
    rw [← main d h, ord, ord, ← hrot (.old d)]
    exact congrArg _ (Cut.rot_old _ h).symm
  have hold : ∀ d, K.S d → ord K.X₁ (.old d) = 4 := by
    intro d hd
    by_cases h : K.cut₁.Q d
    · exact main d h
    · have hq : K.cut₁.Q (M.a2 (M.a1 d)) := by
        refine ⟨h2 _ (h1 _ hd), ?_⟩
        rw [K.sub_a2 _ (h1 _ hd), K.sub_a1 _ hd]; exact fun h' => h ⟨hd, h'⟩
      rw [← main _ hq, ord, ord, ← hrot (.old d)]
      exact congrArg _ (Cut.rot_old_neg _ h)
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩
  · exact hold d ht
  · rw [← hold (M.a2 d) (h2 d h.1), ord, ord, ← hrot (.out d h)]; rfl
  · exact hinn d h

/-- `𝒳₁` over `𝒳₀`. -/
noncomputable def over₁ : Over K K.X₁ 4 :=
  K.cut₁.toOver K 4 (fun _ => And.left)
    (fun d => (GMap.vtx_a2 _).trans ((GMap.vtx_a1 _).trans (GMap.vtx_a2 d))) K.ord_X₁

/-- The new face at a supersingular vertex of order `4m` has `2m` sides. -/
@[montpellier "154, 1"]
theorem faceOrd_X₁ (d : D) (h : K.cut₁.Q d) : 2 * faceOrd K.X₁ (.inn d h) = ord M d := by
  obtain ⟨m, h0, hm⟩ := K.ord4 d h.1
  have h1 : faceOrd K.X₁ (.inn d h) = minimalPeriod (rot M.a1 M.a2)^[2] d :=
    K.cut₁.faceOrd_inn d h
  rw [h1, minimalPeriod_iterate_eq_div_gcd two_ne_zero]
  change 2 * (ord M d / Nat.gcd (ord M d) 2) = ord M d
  rw [hm, Nat.gcd_eq_right (by omega)]; omega

/-- Half of the flags at the marked vertices are in sub-stable faces. -/
theorem two_mul_card_sub (R : D → Prop) (hR : ∀ d, R (M.a2 d) ↔ R d) (hS : ∀ d, R d → K.S d)
    [Finite D] : Nat.card {d // R d} = 2 * Nat.card {d // R d ∧ K.cut₁.Q d} := by
  classical
  have e1 : {d // R d} ≃ {d // R d ∧ K.sub d} ⊕ {d // R d ∧ ¬ K.sub d} :=
    ((Equiv.sumCompl fun x : {d // R d} => K.sub x.val).symm).trans
      (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter R K.sub)
        (Equiv.subtypeSubtypeEquivSubtypeInter R fun d => ¬ K.sub d))
  have e2 : {d // R d ∧ K.sub d} ≃ {d // R d ∧ ¬ K.sub d} :=
    (Equiv.mk M.a2 M.a2 M.a2_a2 M.a2_a2).subtypeEquiv fun d => by
      change _ ↔ R (M.a2 d) ∧ ¬ K.sub (M.a2 d)
      rw [hR]
      exact and_congr_right fun h => by rw [K.sub_a2 d (hS d h), not_not]
  have e3 : {d // R d ∧ K.cut₁.Q d} ≃ {d // R d ∧ K.sub d} :=
    Equiv.subtypeEquivRight fun d => and_congr_right fun h => and_iff_right (hS d h)
  rw [Nat.card_congr e1, Nat.card_sum, ← Nat.card_congr e2, Nat.card_congr e3]; ring

end Marking

end Disc

/-! ## `𝒳₂`: opposite points of the boundary identified -/

section CrossCap

/-- The flags of `𝒳₂`: those of `𝒳₀`, and one more for each flag at a marked vertex. -/
inductive Flag2 {D : Type*} (S : D → Prop)
  | old (d : D)
  | out (d : D) (h : S d)

variable {D : Type*} {M : GMap D} (K : Marking M)

namespace Marking

open Classical in
/-- **The surface `𝒳₂`**, deduced from `𝒳₁'` « en découpant l'int. des faces supersingulières et en
identifiant des pts antipodiques sur leurs bords »: across a side of the hole one arrives in the
opposite face (`a2_X₂_eq`). -/
@[montpellier "154, 6"]
noncomputable def X₂ : GMap (Flag2 K.S) where
  a0
    | .old d => .old (M.a0 d)
    | .out d h => .out (M.a1 d) ((K.S_a1 d).2 h)
  a1
    | .old d => if h : K.S d then .out d h else .old (M.a1 d)
    | .out d _ => .old d
  a2
    | .old d => .old (M.a2 d)
    | .out d h => .out (K.opp d) ((S_opp d).2 h)
  a0_a0 := by rintro (d | ⟨d, h⟩) <;> simp [M.a0_a0, M.a1_a1]
  a1_a1 := by
    rintro (d | ⟨d, h⟩)
    · by_cases h : K.S d
      · simp [h]
      · simp [h, K.S_a1, M.a1_a1]
    · simp [h]
  a2_a2 := by
    rintro (d | ⟨d, h⟩)
    · simp [M.a2_a2]
    · simp [opp_opp h]
  a0_ne := by rintro (d | ⟨d, h⟩) <;> simp [M.a0_ne, M.a1_ne]
  a1_ne := by
    rintro (d | ⟨d, h⟩)
    · by_cases h : K.S d <;> simp [h, M.a1_ne]
    · simp
  a2_ne := by
    rintro (d | ⟨d, h⟩)
    · simp [M.a2_ne]
    · simp [opp_ne h]
  a0_a2 := by
    rintro (d | ⟨d, h⟩)
    · simp [M.a0_a2]
    · simp [opp_a1 h]
  a02_ne := by
    rintro (d | ⟨d, h⟩)
    · simp [M.a02_ne]
    · simp only [ne_eq, Flag2.out.injEq]
      exact fun e => opp_a1_ne d (GMap.a1_eq_iff.1 e)

theorem X₂_a1_pos {d : D} (h : K.S d) : K.X₂.a1 (.old d) = .out d h := dite_eq_left h
theorem X₂_a1_neg {d : D} (h : ¬ K.S d) : K.X₂.a1 (.old d) = .old (M.a1 d) := dite_eq_right h

/-- The flags of `𝒳₂` are flags of `𝒳₁'`: those which are not on the supersingular faces. -/
@[montpellier "154, 6"]
def toX₁' : Flag2 K.S → Flag3 K.cut₁'.Q
  | .old d => .old d
  | .out d h => .out d h

/-- **Page 6, `𝒳₂` from `𝒳₁'`**: the involutions `a0`, `a1` of `𝒳₂` are those of `𝒳₁'`, and so is
`a2` on the old edges. On a side of a supersingular face with `4m` sides, `a2` crosses the side of
`𝒳₁'`, makes half a tour of this face, and crosses back: this is the identification of opposite
points of the boundary. -/
@[montpellier "154, 6"]
theorem a2_X₂_eq (t : Flag2 K.S) :
    K.toX₁' (K.X₂.a0 t) = K.X₁'.a0 (K.toX₁' t) ∧ K.toX₁' (K.X₂.a1 t) = K.X₁'.a1 (K.toX₁' t) ∧
      (∀ d, t = .old d → K.toX₁' (K.X₂.a2 t) = K.X₁'.a2 (K.toX₁' t)) ∧
      ∀ d h, t = .out d h → K.toX₁' (K.X₂.a2 t) = K.X₁'.a2
        ((rot K.X₁'.a0 K.X₁'.a1)^[faceOrd K.X₁' (.inn d h) / 2] (K.X₁'.a2 (K.toX₁' t))) := by
  refine ⟨by rcases t with d | ⟨d, h⟩ <;> rfl, ?_, by rintro d rfl; rfl, ?_⟩
  · rcases t with d | ⟨d, h⟩
    · by_cases h : K.S d
      · rw [X₂_a1_pos K h]; exact (K.cut₁'.a1_old_pos h).symm
      · rw [X₂_a1_neg K h]; exact (K.cut₁'.a1_old_neg h).symm
    · rfl
  · rintro d h rfl
    obtain ⟨h', e⟩ := K.cut₁'.face_iterate d h (faceOrd K.X₁' (.inn d h) / 2)
    change _ = K.cut₁'.map.a2 ((rot K.cut₁'.map.a0 K.cut₁'.map.a1)^[_] (.inn d h))
    rw [e]
    exact (Flag3.out.injEq _ _ _ _).mpr (by rw [K.faceOrd_X₁' d h]; rfl)

/-- The flag of `𝒳₀` from which a flag of `𝒳₂` comes. -/
def base₂ : Flag2 K.S → D
  | .old d => d
  | .out d _ => d

/-- **Pages 4 and 6**: the vertices of `𝒳₂` on the pseudo-lines `D_i` are of order `4`. -/
@[montpellier "154, 4"]
theorem ord_X₂ (t : Flag2 K.S) (ht : K.S (K.base₂ t)) : ord K.X₂ t = 4 := by
  have h2 : ∀ d, K.S d → K.S (M.a2 d) := fun d h => (K.S_a2 d).2 h
  have r1 : ∀ d (h : K.S d), rot K.X₂.a1 K.X₂.a2 (.old d) = .out (K.opp d) ((S_opp d).2 h) :=
    fun d h => by rw [rot, X₂_a1_pos K h]; rfl
  have r2 : ∀ d (h : K.S d), rot K.X₂.a1 K.X₂.a2 (.out d h) = .old (M.a2 d) := fun _ _ => rfl
  have e : ∀ {d}, K.S d → K.opp (M.a2 (K.opp d)) = M.a2 d := fun h => by
    rw [← opp_a2 h, opp_opp (h2 _ h)]
  rcases t with d | ⟨d, h⟩
  · refine ord_four ?_ ?_
    · rw [r1 d ht, r2, r1 _ (h2 _ ((S_opp d).2 ht)), r2, e (d := d) ht, M.a2_a2]
    · rw [r1 d ht, r2]
      simp only [ne_eq, Flag2.old.injEq]
      exact fun h => opp_a2_ne ht (GMap.a2_eq_iff.1 h)
  · refine ord_four ?_ ?_
    · rw [r2, r1 _ (h2 _ h), r2, r1 _ (h2 _ ((S_opp _).2 (h2 _ h)))]
      simp only [Flag2.out.injEq]
      rw [opp_a2 h, M.a2_a2, opp_opp h]
    · rw [r2, r1 _ (h2 _ h)]
      simp only [ne_eq, Flag2.out.injEq]
      rw [opp_a2 h]
      exact fun h' => opp_a2_ne h (GMap.a2_eq_iff.1 h')

/-- `𝒳₂` over `𝒳₀`. -/
noncomputable def over₂ : Over K K.X₂ 4 where
  base := K.base₂
  old := .old
  base_old _ := rfl
  old_base := by
    rintro (d | ⟨d, h⟩) hd
    exacts [rfl, absurd h hd]
  a1_old _ hd := X₂_a1_neg K hd
  a2_old _ _ := rfl
  vtx_a1 := by
    rintro (d | ⟨d, h⟩)
    · by_cases h : K.S d
      · rw [X₂_a1_pos K h]; rfl
      · rw [X₂_a1_neg K h]; exact GMap.vtx_a1 d
    · rfl
  vtx_a2 := by
    rintro (d | ⟨d, h⟩)
    exacts [GMap.vtx_a2 d, vtx_opp (K := K) d]
  ord_eq := K.ord_X₂

/-- The flags of `𝒳₂`. -/
def flagEquiv₂ : Flag2 K.S ≃ D ⊕ {d // K.S d} where
  toFun
    | .old d => .inl d
    | .out d h => .inr ⟨d, h⟩
  invFun
    | .inl d => .old d
    | .inr d => .out d.val d.property
  left_inv := by rintro (d | ⟨d, h⟩) <;> rfl
  right_inv := by rintro (d | ⟨d, h⟩) <;> rfl

instance [Finite D] : Finite (Flag2 K.S) := Finite.of_equiv _ (K.flagEquiv₂).symm

theorem card_base₂ [Finite D] (R : D → Prop) (hR : ∀ d, R d → K.S d) :
    Nat.card {t // R (K.base₂ t)} = 2 * Nat.card {d // R d} := by
  let e : {t // R (K.base₂ t)} ≃ {d // R d} ⊕ {d // R d} :=
    { toFun := fun
        | ⟨.old d, h⟩ => .inl ⟨d, h⟩
        | ⟨.out d _, h⟩ => .inr ⟨d, h⟩
      invFun := fun
        | .inl d => ⟨.old d.val, d.property⟩
        | .inr d => ⟨.out d.val (hR _ d.property), d.property⟩
      left_inv := by rintro ⟨d | ⟨d, h⟩, h'⟩ <;> rfl
      right_inv := by rintro (d | ⟨d, h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]; ring

/-- `𝒳₂` has the faces of `𝒳₀`. -/
@[montpellier "154, 6"]
theorem card_face_X₂ [Finite D] : Nat.card K.X₂.Face = Nat.card M.Face := by
  have hu : Nat.card {q : K.X₂.Face // ∃ t : Flag2 K.S, Quot.mk _ t = q ∧ True} =
      Nat.card K.X₂.Face := Nat.card_congr (Equiv.subtypeUnivEquiv fun q => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep q; exact ⟨x, rfl, trivial⟩)
  rw [← hu]
  refine card_orb_congr (fun _ => True) (fun _ => Iff.rfl) (fun _ => Iff.rfl) Flag2.old K.base₂
    (fun _ => trivial) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_
  · rintro (d | ⟨d, h⟩) -
    · rfl
    · exact (K.X₂.face_a1 (.out d h) :)
  · exact fun d => K.X₂.face_a0 (.old d)
  · intro d
    by_cases h : K.S d
    · have h1 : K.X₂.face (.old (M.a1 d)) = K.X₂.face (.out (M.a1 d) ((K.S_a1 d).2 h)) :=
        K.X₂.face_a1 (.out _ _)
      have h2 : K.X₂.face (.out (M.a1 d) ((K.S_a1 d).2 h)) = K.X₂.face (.out d h) :=
        K.X₂.face_a0 (.out d h)
      have h3 : K.X₂.face (.old d) = K.X₂.face (.out d h) := K.X₂.face_a1 (.out d h)
      exact h1.trans (h2.trans h3.symm)
    · have := K.X₂.face_a1 (.old d)
      rwa [X₂_a1_neg K h] at this
  · rintro (d | ⟨d, h⟩) -
    · exact M.face_a0 d
    · exact M.face_a1 d
  · rintro (d | ⟨d, h⟩) -
    · by_cases h : K.S d
      · rw [X₂_a1_pos K h]; rfl
      · rw [X₂_a1_neg K h]; exact M.face_a1 d
    · rfl

/-- **`𝒳₂` is not orientable** as soon as there is a supersingular position. -/
@[montpellier "154, 6"]
theorem not_orientable_X₂ {d : D} (hd : K.S d) : ¬ Orientable K.X₂ := by
  rintro ⟨s, hs⟩
  have h1 : ∀ e, K.S e → s (.old (rot M.a1 M.a2 e)) = s (.old e) := by
    intro e he
    have he' := (K.S_a1 e).2 he
    have a := (hs (.out e he)).2.1
    have b := (hs (.out (M.a1 e) he')).2.1
    have c := (hs (.out e he)).1
    have d := (hs (.old (M.a1 e))).2.2
    change s (.old e) = _ at a
    change s (.old (M.a1 e)) = _ at b
    change s (.out (M.a1 e) _) = _ at c
    change s (.old (rot M.a1 M.a2 e)) = _ at d
    rw [d, b, c, a, Bool.not_not]
  have h2 : ∀ k, s (.old ((rot M.a1 M.a2)^[k] d)) = s (.old d) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', h1 _ ((S_iterate k d).2 hd), ih]
  have a := (hs (.out d hd)).2.1
  have b := (hs (.out (K.opp d) ((S_opp d).2 hd))).2.1
  have c := (hs (.out d hd)).2.2
  change s (.old d) = _ at a
  change s (.old (K.opp d)) = _ at b
  change s (.out (K.opp d) _) = _ at c
  have e : s (.old (K.opp d)) = s (.old d) := h2 _
  rw [b, c, a] at e
  revert e; cases s (.out d hd) <;> decide

/-- `𝒳₂` is connected if `𝒳₀` is. -/
theorem connected_X₂ (hM : Connected M) : Connected K.X₂ := by
  refine connected_of (N := K.X₂) .old K.base₂ hM (fun d => .rel _ _ (.inl rfl)) ?_
    (fun d => .rel _ _ (.inr (.inr rfl))) ?_
  · intro d
    by_cases h : K.S d
    · exact joined_corner (t := .out d h) rfl rfl
    · exact .rel _ _ (.inr (.inl (X₂_a1_neg K h).symm))
  · rintro (d | ⟨d, h⟩)
    · exact .refl _
    · exact .rel _ _ (.inr (.inl rfl))

end Marking

end CrossCap

/-! ## `𝒳₃`: a Möbius band of squares -/

section Band

/-- The flags of `𝒳₃`: those of `𝒳₀`; for each flag at a marked vertex, two flags of the side of
the hole, outside (`out`) and inside the band (`inn`), and one of the edge across the band
(`tr`). -/
inductive Flag4 {D : Type*} (S : D → Prop)
  | old (d : D)
  | out (d : D) (h : S d)
  | inn (d : D) (h : S d)
  | tr (d : D) (h : S d)

variable {D : Type*} {M : GMap D} (K : Marking M)

namespace Marking

open Classical in
/-- **The surface `𝒳₃`**, where `D_i` is replaced by a « bande (de Möbius) »: each square of the
band is glued to two opposite sides of the hole, and the edge across the band which starts from a
corner of the hole ends at the opposite corner. -/
@[montpellier "154, 8"]
noncomputable def X₃ : GMap (Flag4 K.S) where
  a0
    | .old d => .old (M.a0 d)
    | .out d h => .out (M.a1 d) ((K.S_a1 d).2 h)
    | .inn d h => .inn (M.a1 d) ((K.S_a1 d).2 h)
    | .tr d h => .tr (K.opp d) ((S_opp d).2 h)
  a1
    | .old d => if h : K.S d then .out d h else .old (M.a1 d)
    | .out d _ => .old d
    | .inn d h => .tr d h
    | .tr d h => .inn d h
  a2
    | .old d => .old (M.a2 d)
    | .out d h => .inn d h
    | .inn d h => .out d h
    | .tr d h => .tr (M.a2 d) ((K.S_a2 d).2 h)
  a0_a0 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · simp [M.a0_a0]
    · simp [M.a1_a1]
    · simp [M.a1_a1]
    · simp [opp_opp h]
  a1_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : K.S d
      · simp [h]
      · simp [h, K.S_a1, M.a1_a1]
    · simp [h]
    · simp
    · simp
  a2_a2 := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a2_a2]
  a0_ne := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · simp [M.a0_ne]
    · simp [M.a1_ne]
    · simp [M.a1_ne]
    · simp [opp_ne h]
  a1_ne := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : K.S d <;> simp [h, M.a1_ne]
    · simp
    · simp
    · simp
  a2_ne := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) <;> simp [M.a2_ne]
  a0_a2 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · simp [M.a0_a2]
    · simp
    · simp
    · simp [opp_a2 h]
  a02_ne := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · simp [M.a02_ne]
    · simp
    · simp
    · simp only [ne_eq, Flag4.tr.injEq]
      rw [opp_a2 h]
      exact fun e => opp_a2_ne h (GMap.a2_eq_iff.1 e)

theorem X₃_a1_pos {d : D} (h : K.S d) : K.X₃.a1 (.old d) = .out d h := dite_eq_left h
theorem X₃_a1_neg {d : D} (h : ¬ K.S d) : K.X₃.a1 (.old d) = .old (M.a1 d) := dite_eq_right h

/-- The flag of `𝒳₀` from which a flag of `𝒳₃` comes. -/
def base₃ : Flag4 K.S → D
  | .old d => d
  | .out d _ => d
  | .inn d _ => d
  | .tr d _ => d

/-- The flags of the band. -/
def InBand : Flag4 K.S → Prop
  | .inn _ _ => True
  | .tr _ _ => True
  | _ => False

/-- **Page 8**: the vertices of `𝒳₃` on the boundary of the bands are of order `4`. -/
@[montpellier "154, 8"]
theorem ord_X₃ (t : Flag4 K.S) (ht : K.S (K.base₃ t)) : ord K.X₃ t = 4 := by
  have h2 : ∀ {d}, K.S d → K.S (M.a2 d) := fun h => (K.S_a2 _).2 h
  have r1 : ∀ d (h : K.S d), rot K.X₃.a1 K.X₃.a2 (.old d) = .inn d h :=
    fun d h => by rw [rot, X₃_a1_pos K h]; rfl
  have r2 : ∀ d (h : K.S d), rot K.X₃.a1 K.X₃.a2 (.inn d h) = .tr (M.a2 d) (h2 h) :=
    fun _ _ => rfl
  have r3 : ∀ d (h : K.S d), rot K.X₃.a1 K.X₃.a2 (.tr d h) = .out d h := fun _ _ => rfl
  have r4 : ∀ d (h : K.S d), rot K.X₃.a1 K.X₃.a2 (.out d h) = .old (M.a2 d) := fun _ _ => rfl
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
  · have h : K.S d := ht
    exact ord_four (by rw [r1 d h, r2, r3, r4, M.a2_a2]) (by rw [r1 d h, r2]; simp)
  · refine ord_four ?_ ?_
    · rw [r4, r1 _ (h2 h), r2, r3]; exact (Flag4.out.injEq _ _ _ _).mpr (M.a2_a2 d)
    · rw [r4, r1 _ (h2 h)]; simp
  · refine ord_four ?_ ?_
    · rw [r2, r3, r4, r1 _ (h2 (h2 h))]; exact (Flag4.inn.injEq _ _ _ _).mpr (M.a2_a2 d)
    · rw [r2, r3]; simp
  · refine ord_four ?_ ?_
    · rw [r3, r4, r1 _ (h2 h), r2]; exact (Flag4.tr.injEq _ _ _ _).mpr (M.a2_a2 d)
    · rw [r3, r4]; simp

/-- **Page 8**: the faces of the bands are squares, « les faces supersingulières n'ont pas le `=`
ordre que les autres ». -/
@[montpellier "154, 8"]
theorem faceOrd_X₃ (t : Flag4 K.S) (ht : K.InBand t) : faceOrd K.X₃ t = 4 := by
  have h1 : ∀ {d}, K.S d → K.S (M.a1 d) := fun h => (K.S_a1 _).2 h
  have ho : ∀ {d}, K.S d → K.S (K.opp d) := fun h => (S_opp _).2 h
  have r1 : ∀ d (h : K.S d), rot K.X₃.a0 K.X₃.a1 (.inn d h) = .tr (M.a1 d) (h1 h) :=
    fun _ _ => rfl
  have r2 : ∀ d (h : K.S d), rot K.X₃.a0 K.X₃.a1 (.tr d h) = .inn (K.opp d) (ho h) :=
    fun _ _ => rfl
  have e : ∀ {d}, K.S d → K.opp (M.a1 (K.opp (M.a1 d))) = d := fun h => by
    rw [opp_a1 (ho (h1 h)), opp_opp (h1 h), M.a1_a1]
  have e' : ∀ {d}, K.S d → M.a1 (K.opp (M.a1 (K.opp d))) = d := fun h => by
    rw [← opp_a1 (h1 (ho h)), M.a1_a1, opp_opp h]
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
  · exact absurd ht id
  · exact absurd ht id
  · refine minimalPeriod_eq_prime_pow (p := 2) (k := 1) ?_ ?_
    · change rot K.X₃.a0 K.X₃.a1 (rot K.X₃.a0 K.X₃.a1 _) ≠ _
      rw [r1, r2]
      simp only [ne_eq, Flag4.inn.injEq]
      rw [opp_a1 h]
      exact fun h' => opp_a1_ne d (GMap.a1_eq_iff.1 h')
    · let f := rot K.X₃.a0 K.X₃.a1
      change f (f (f (f _))) = _
      simp only [f]
      rw [r1, r2, r1, r2]; exact (Flag4.inn.injEq _ _ _ _).mpr (e h)
  · refine minimalPeriod_eq_prime_pow (p := 2) (k := 1) ?_ ?_
    · change rot K.X₃.a0 K.X₃.a1 (rot K.X₃.a0 K.X₃.a1 _) ≠ _
      rw [r2, r1]
      simp only [ne_eq, Flag4.tr.injEq]
      exact fun h' => opp_a1_ne d (GMap.a1_eq_iff.1 h')
    · let f := rot K.X₃.a0 K.X₃.a1
      change f (f (f (f _))) = _
      simp only [f]
      rw [r2, r1, r2, r1]; exact (Flag4.tr.injEq _ _ _ _).mpr (e' h)

/-- `𝒳₃` over `𝒳₀`. -/
noncomputable def over₃ : Over K K.X₃ 4 where
  base := K.base₃
  old := .old
  base_old _ := rfl
  old_base := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) hd
    exacts [rfl, absurd h hd, absurd h hd, absurd h hd]
  a1_old _ hd := X₃_a1_neg K hd
  a2_old _ _ := rfl
  vtx_a1 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · by_cases h : K.S d
      · rw [X₃_a1_pos K h]; rfl
      · rw [X₃_a1_neg K h]; exact GMap.vtx_a1 d
    · rfl
    · rfl
    · rfl
  vtx_a2 := by
    rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    exacts [GMap.vtx_a2 d, rfl, rfl, GMap.vtx_a2 d]
  ord_eq := K.ord_X₃

/-- The flags of `𝒳₃`. -/
def flagEquiv₃ : Flag4 K.S ≃ (D ⊕ {d // K.S d}) ⊕ {d // K.S d} ⊕ {d // K.S d} where
  toFun
    | .old d => .inl (.inl d)
    | .out d h => .inl (.inr ⟨d, h⟩)
    | .inn d h => .inr (.inl ⟨d, h⟩)
    | .tr d h => .inr (.inr ⟨d, h⟩)
  invFun
    | .inl (.inl d) => .old d
    | .inl (.inr d) => .out d.val d.property
    | .inr (.inl d) => .inn d.val d.property
    | .inr (.inr d) => .tr d.val d.property
  left_inv := by rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) <;> rfl
  right_inv := by rintro ((d | ⟨d, h⟩) | (⟨d, h⟩ | ⟨d, h⟩)) <;> rfl

instance [Finite D] : Finite (Flag4 K.S) := Finite.of_equiv _ (K.flagEquiv₃).symm

theorem card_base₃ [Finite D] (R : D → Prop) (hR : ∀ d, R d → K.S d) :
    Nat.card {t // R (K.base₃ t)} = 4 * Nat.card {d // R d} := by
  let e : {t // R (K.base₃ t)} ≃ ({d // R d} ⊕ {d // R d}) ⊕ {d // R d} ⊕ {d // R d} :=
    { toFun := fun
        | ⟨.old d, h⟩ => .inl (.inl ⟨d, h⟩)
        | ⟨.out d _, h⟩ => .inl (.inr ⟨d, h⟩)
        | ⟨.inn d _, h⟩ => .inr (.inl ⟨d, h⟩)
        | ⟨.tr d _, h⟩ => .inr (.inr ⟨d, h⟩)
      invFun := fun
        | .inl (.inl d) => ⟨.old d.val, d.property⟩
        | .inl (.inr d) => ⟨.out d.val (hR _ d.property), d.property⟩
        | .inr (.inl d) => ⟨.inn d.val (hR _ d.property), d.property⟩
        | .inr (.inr d) => ⟨.tr d.val (hR _ d.property), d.property⟩
      left_inv := by rintro ⟨d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩, h'⟩ <;> rfl
      right_inv := by rintro ((d | ⟨d, h⟩) | (⟨d, h⟩ | ⟨d, h⟩)) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum]; ring

theorem card_band [Finite D] (R : D → Prop) (hR : ∀ d, R d → K.S d) :
    Nat.card {t // K.InBand t ∧ R (K.base₃ t)} = 2 * Nat.card {d // R d} := by
  let e : {t // K.InBand t ∧ R (K.base₃ t)} ≃ {d // R d} ⊕ {d // R d} :=
    { toFun := fun
        | ⟨.old _, h⟩ => absurd h.1 id
        | ⟨.out _ _, h⟩ => absurd h.1 id
        | ⟨.inn d _, h⟩ => .inl ⟨d, h.2⟩
        | ⟨.tr d _, h⟩ => .inr ⟨d, h.2⟩
      invFun := fun
        | .inl d => ⟨.inn d.val (hR _ d.property), trivial, d.property⟩
        | .inr d => ⟨.tr d.val (hR _ d.property), trivial, d.property⟩
      left_inv := by
        rintro ⟨d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩, h'⟩
        exacts [absurd h'.1 id, absurd h'.1 id, rfl, rfl]
      right_inv := by rintro (d | ⟨d, h⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum]; ring

theorem inBand_a0 (t : Flag4 K.S) : K.InBand (K.X₃.a0 t) ↔ K.InBand t := by
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩ <;> rfl

theorem inBand_a1 (t : Flag4 K.S) : K.InBand (K.X₃.a1 t) ↔ K.InBand t := by
  rcases t with d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
  · by_cases h : K.S d
    · rw [X₃_a1_pos K h]; rfl
    · rw [X₃_a1_neg K h]; rfl
  all_goals rfl

/-- The faces of `𝒳₃` outside the bands are those of `𝒳₀`. -/
theorem card_outer_X₃ [Finite D] :
    Nat.card {q : K.X₃.Face // ∃ t, Quot.mk _ t = q ∧ ¬ K.InBand t} = Nat.card M.Face := by
  refine card_orb_congr (fun t => ¬ K.InBand t) (fun t => not_congr (K.inBand_a0 t))
    (fun t => not_congr (K.inBand_a1 t)) Flag4.old K.base₃ (fun _ => id) (fun _ => rfl)
    ?_ ?_ ?_ ?_ ?_
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) ht
    · rfl
    · exact (K.X₃.face_a1 (.out d h) :)
    · exact absurd trivial ht
    · exact absurd trivial ht
  · exact fun d => K.X₃.face_a0 (.old d)
  · intro d
    by_cases h : K.S d
    · have h1 : K.X₃.face (.old (M.a1 d)) = K.X₃.face (.out (M.a1 d) ((K.S_a1 d).2 h)) :=
        K.X₃.face_a1 (.out _ _)
      have h2 : K.X₃.face (.out (M.a1 d) ((K.S_a1 d).2 h)) = K.X₃.face (.out d h) :=
        K.X₃.face_a0 (.out d h)
      have h3 : K.X₃.face (.old d) = K.X₃.face (.out d h) := K.X₃.face_a1 (.out d h)
      exact h1.trans (h2.trans h3.symm)
    · have := K.X₃.face_a1 (.old d)
      rwa [X₃_a1_neg K h] at this
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) ht
    · exact M.face_a0 d
    · exact M.face_a1 d
    · exact absurd trivial ht
    · exact absurd trivial ht
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩) ht
    · by_cases h : K.S d
      · rw [X₃_a1_pos K h]; rfl
      · rw [X₃_a1_neg K h]; exact M.face_a1 d
    · rfl
    · exact absurd trivial ht
    · exact absurd trivial ht

/-- **`𝒳₃` is not orientable** as soon as there is a supersingular position. -/
@[montpellier "154, 8"]
theorem not_orientable_X₃ {d : D} (hd : K.S d) : ¬ Orientable K.X₃ := by
  rintro ⟨s, hs⟩
  have h1 : ∀ e (he : K.S e) (he' : K.S (rot M.a1 M.a2 e)),
      s (.tr (rot M.a1 M.a2 e) he') = s (.tr e he) := by
    intro e he he'
    have ha := (K.S_a1 e).2 he
    have a := (hs (.tr (M.a1 e) ha)).2.2
    have b := (hs (.tr (M.a1 e) ha)).2.1
    have c := (hs (.tr e he)).2.1
    have d := (hs (.inn e he)).1
    change s (.tr (rot M.a1 M.a2 e) _) = _ at a
    change s (.inn (M.a1 e) _) = _ at b
    change s (.inn e _) = _ at c
    change s (.inn (M.a1 e) _) = _ at d
    rw [a, ← b, d, c, Bool.not_not]
  have h2 : ∀ k (h : K.S ((rot M.a1 M.a2)^[k] d)),
      s (.tr ((rot M.a1 M.a2)^[k] d) h) = s (.tr d hd) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      simp only [iterate_succ_apply']
      exact fun h => (h1 _ ((S_iterate k d).2 hd) h).trans (ih _)
  have a := (hs (.tr d hd)).1
  have b : s (.tr (K.opp d) ((S_opp d).2 hd)) = s (.tr d hd) := h2 _ _
  change s (.tr (K.opp d) _) = _ at a
  rw [b] at a
  revert a; cases s (.tr d hd) <;> decide

/-- `𝒳₃` is connected if `𝒳₀` is. -/
theorem connected_X₃ (hM : Connected M) : Connected K.X₃ := by
  have hout : ∀ d (h : K.S d), Joined K.X₃ (.out d h) (.old d) :=
    fun d h => .rel _ _ (.inr (.inl rfl))
  have hinn : ∀ d (h : K.S d), Joined K.X₃ (.inn d h) (.old d) := fun d h =>
    (Relation.EqvGen.rel (r := fun x y => y = K.X₃.a0 x ∨ y = K.X₃.a1 x ∨ y = K.X₃.a2 x)
      (.inn d h) (.out d h) (.inr (.inr rfl))).trans _ _ _ (hout d h)
  refine connected_of (N := K.X₃) .old K.base₃ hM (fun d => .rel _ _ (.inl rfl)) ?_
    (fun d => .rel _ _ (.inr (.inr rfl))) ?_
  · intro d
    by_cases h : K.S d
    · exact joined_corner (t := .out d h) rfl rfl
    · exact .rel _ _ (.inr (.inl (X₃_a1_neg K h).symm))
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · exact .refl _
    · exact hout d h
    · exact hinn d h
    · exact (Relation.EqvGen.rel (r := fun x y => y = K.X₃.a0 x ∨ y = K.X₃.a1 x ∨ y = K.X₃.a2 x)
        (.tr d h) (.inn d h) (.inr (.inl rfl))).trans _ _ _ (hinn d h)

end Marking

end Band

/-! ## Euler characteristics, and the numbers over one pseudo-line -/

section Euler

variable {D : Type*} [Finite D] {M : GMap D} (K : Marking M)

namespace Marking

omit [Finite D] in
theorem card_and_self (R : D → Prop) : Nat.card {d // R d ∧ R d} = Nat.card {d // R d} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_self_iff)

theorem euler_cast {T : Type*} (N : GMap T) :
    (N.euler : ℚ) = Nat.card N.Vtx - Nat.card N.Edge + Nat.card N.Face := by
  rw [GMap.euler]; push_cast; rfl

/-- **`𝒳₁'` has the Euler characteristic of `𝒳₀`.** -/
@[montpellier "154, 8"]
theorem euler_X₁' : K.X₁'.euler = M.euler := by
  classical
  have := Fintype.ofFinite D
  have hV := K.over₁'.card_vtx (by decide)
  have hE := K.cut₁'.card_edge_map
  have hF : (Nat.card K.X₁'.Face : ℚ) = Nat.card M.Face + K.nb := by
    rw [nb_eq_sum]; exact (K.cut₁'.card_face).trans (by congr)
  have hb : Nat.card {t // K.S (K.over₁'.base t)} = 3 * Nat.card {d // K.S d} := by
    refine (Cut.card_base K.S K.S).trans ?_
    rw [card_and_self]; ring
  rw [hb] at hV
  have hE' : (4 * Nat.card K.X₁'.Edge : ℚ) = 4 * Nat.card M.Edge + 2 * Nat.card {d // K.S d} := by
    exact_mod_cast hE
  push_cast at hV
  have : (K.X₁'.euler : ℚ) = M.euler := by
    rw [euler_cast, euler_cast]; linear_combination hV - hE' / 4 + hF
  exact_mod_cast this

/-- **`𝒳₁` has the Euler characteristic of `𝒳₀`.** -/
@[montpellier "154, 8"]
theorem euler_X₁ : K.X₁.euler = M.euler := by
  classical
  have := Fintype.ofFinite D
  have hV := K.over₁.card_vtx (by decide)
  have hE := K.cut₁.card_edge_map
  have h2 := K.two_mul_card_sub K.S K.S_a2 (fun _ => id)
  have hQ : Nat.card {d // K.S d ∧ K.cut₁.Q d} = Nat.card {d // K.cut₁.Q d} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_right_of_imp And.left)
  have hF : (Nat.card K.X₁.Face : ℚ) = Nat.card M.Face + K.nb := by
    refine (K.cut₁.card_face).trans (congrArg _ ?_)
    have hp : ∀ d, (if K.cut₁.Q d then (1 : ℚ) /
        (2 * minimalPeriod (fun e => K.cut₁.nu (M.a1 e)) d) else 0) =
        2 * if K.cut₁.Q d then (1 : ℚ) / (2 * ord M d) else 0 := by
      intro d
      by_cases h : K.cut₁.Q d
      · have := K.faceOrd_X₁ d h
        have e : faceOrd K.X₁ (.inn d h) = minimalPeriod (fun e => K.cut₁.nu (M.a1 e)) d :=
          K.cut₁.faceOrd_inn d h
        rw [← e, ite_eq_left h, ite_eq_left h, ← this]
        have h0 : (faceOrd K.X₁ (.inn d h) : ℚ) ≠ 0 := by
          have := ord_pos M d
          exact_mod_cast (show faceOrd K.X₁ (.inn d h) ≠ 0 by omega)
        push_cast; field_simp
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    simp only [hp]
    rw [← Finset.mul_sum, nb_eq_sum, two_mul]
    have hs : ∑ d, (if K.cut₁.Q (M.a2 d) then (1 : ℚ) / (2 * ord M (M.a2 d)) else 0) =
        ∑ d, if K.cut₁.Q d then (1 : ℚ) / (2 * ord M d) else 0 :=
      (Equiv.mk M.a2 M.a2 M.a2_a2 M.a2_a2).sum_comp
        fun d => if K.cut₁.Q d then (1 : ℚ) / (2 * ord M d) else 0
    nth_rewrite 1 [← hs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have ho : ord M (M.a2 d) = ord M d := (invols_vtx M).period_h d
    have hq : K.S d → (K.cut₁.Q (M.a2 d) ↔ ¬ K.cut₁.Q d) := fun h => by
      change K.S (M.a2 d) ∧ K.sub (M.a2 d) ↔ ¬ (K.S d ∧ K.sub d)
      rw [K.S_a2, K.sub_a2 d h]; tauto
    rw [ho]
    by_cases h : K.S d
    · by_cases h' : K.cut₁.Q d
      · simp [h, h', hq h]
      · simp [h, h', hq h]
    · rw [ite_eq_right (fun h' => h ((K.S_a2 d).1 h'.1)), ite_eq_right (fun h' => h h'.1),
        ite_eq_right h, add_zero]
  have hb : Nat.card {t // K.S (K.over₁.base t)} = 2 * Nat.card {d // K.S d} := by
    refine (Cut.card_base K.cut₁.Q K.S).trans ?_
    rw [← h2]; ring
  rw [hb] at hV
  rw [hQ] at h2
  rw [← h2] at hE
  have hE' : (4 * Nat.card K.X₁.Edge : ℚ) = 4 * Nat.card M.Edge + Nat.card {d // K.S d} := by
    exact_mod_cast hE
  push_cast at hV
  have : (K.X₁.euler : ℚ) = M.euler := by
    rw [euler_cast, euler_cast]; linear_combination hV - hE' / 4 + hF
  exact_mod_cast this

/-- **The Euler characteristic of `𝒳₂`** is that of `𝒳₀` less `1` for each supersingular
position. -/
@[montpellier "154, 6"]
theorem euler_X₂ : K.X₂.euler = M.euler - K.nb := by
  have hV := K.over₂.card_vtx (by decide)
  have hE := card_edge K.X₂
  have hE0 := card_edge M
  have hF := K.card_face_X₂
  have hb : Nat.card {t // K.S (K.over₂.base t)} = 2 * Nat.card {d // K.S d} :=
    K.card_base₂ K.S fun _ => id
  rw [hb] at hV
  rw [Nat.card_congr K.flagEquiv₂, Nat.card_sum, ← hE0] at hE
  have hE' : (4 * Nat.card K.X₂.Edge : ℚ) = 4 * Nat.card M.Edge + Nat.card {d // K.S d} := by
    exact_mod_cast hE
  push_cast at hV
  have : (K.X₂.euler : ℚ) = M.euler - K.nb := by
    rw [euler_cast, euler_cast, hF]; linear_combination hV - hE' / 4
  exact_mod_cast this

/-- **The Euler characteristic of `𝒳₃`** is that of `𝒳₀` less `1` for each supersingular
position. -/
@[montpellier "154, 8"]
theorem euler_X₃ : K.X₃.euler = M.euler - K.nb := by
  have hV := K.over₃.card_vtx (by decide)
  have hE := card_edge K.X₃
  have hE0 := card_edge M
  have h1 := card_orb_split (g := K.X₃.a0) (h := K.X₃.a1) K.InBand K.inBand_a0 K.inBand_a1
  have h2 := card_orb_const (invols_face K.X₃) K.InBand K.inBand_a0 K.inBand_a1 (k := 4)
    (by decide) K.faceOrd_X₃
  have h3 : Nat.card {t // K.InBand t} = 2 * Nat.card {d // K.S d} := by
    rw [← K.card_band K.S fun _ => id]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ⟨fun h => ⟨h, ?_⟩, And.left⟩)
    rcases t with d | ⟨d, h'⟩ | ⟨d, h'⟩ | ⟨d, h'⟩
    exacts [absurd h id, h', h', h']
  have hF : 4 * Nat.card K.X₃.Face = 4 * Nat.card M.Face + Nat.card {d // K.S d} := by
    have h4 : Nat.card K.X₃.Face = _ + Nat.card _ := h1
    have h5 := K.card_outer_X₃
    rw [h3] at h2
    rw [h4]
    change 4 * (_ + Nat.card {q : K.X₃.Face // ∃ t, Quot.mk _ t = q ∧ ¬ K.InBand t}) = _
    rw [h5]; omega
  have hb : Nat.card {t // K.S (K.over₃.base t)} = 4 * Nat.card {d // K.S d} :=
    K.card_base₃ K.S fun _ => id
  rw [hb] at hV
  rw [Nat.card_congr K.flagEquiv₃, Nat.card_sum, Nat.card_sum, Nat.card_sum, ← hE0] at hE
  have hE' : (4 * Nat.card K.X₃.Edge : ℚ) = 4 * Nat.card M.Edge + 3 * Nat.card {d // K.S d} := by
    exact_mod_cast hE.trans (by ring)
  have hF' : (4 * Nat.card K.X₃.Face : ℚ) = 4 * Nat.card M.Face + Nat.card {d // K.S d} := by
    exact_mod_cast hF
  push_cast at hV
  have : (K.X₃.euler : ℚ) = M.euler - K.nb := by
    rw [euler_cast, euler_cast]; linear_combination hV - hE' / 4 + hF' / 4
  exact_mod_cast this

/-- **Page 8, « les surfaces sous-jacentes sont homéomorphes »**, as far as it is proved here: over
a connected `𝒳₀` with a supersingular vertex, `𝒳₂` and `𝒳₃` are connected, not orientable, and of
the same Euler characteristic. -/
@[montpellier "154, 8"]
theorem X₂_X₃ (hM : Connected M) {d : D} (hd : K.S d) :
    K.X₂.euler = K.X₃.euler ∧ (Connected K.X₂ ∧ Connected K.X₃) ∧
      ¬ Orientable K.X₂ ∧ ¬ Orientable K.X₃ :=
  ⟨by rw [euler_X₂, euler_X₃], ⟨K.connected_X₂ hM, K.connected_X₃ hM⟩,
    K.not_orientable_X₂ hd, K.not_orientable_X₃ hd⟩

omit [Finite D] in
/-- `𝒳₁` and `𝒳₁'` are orientable exactly when `𝒳₀` is. -/
@[montpellier "154, 8"]
theorem orientable_X₁_X₁' :
    (Orientable K.X₁ ↔ Orientable M) ∧ (Orientable K.X₁' ↔ Orientable M) :=
  ⟨K.cut₁.orientable_iff fun s hs d => by
      change s (M.a2 (M.a1 (M.a2 d))) = _
      rw [(hs _).2, (hs _).1, (hs _).2, Bool.not_not],
    K.cut₁'.orientable_iff fun s hs d => (hs d).2⟩

/-- **The vertices over one pseudo-line `D_i`**, whose vertex in `𝒳₀` has order `4m`: they are `2m`
in `𝒳₁` (page 2), `4m` in `𝒳₁'` (page 3), `2m` in `𝒳₂` (page 4, one for each flag of `D_i`) and
`4m` in `𝒳₃`. -/
@[montpellier "154, 4"]
theorem card_vertices_over {d : D} (hd : K.S d) {m : ℕ} (hm : ord M d = 4 * m) :
    Nat.card {q : K.X₁.Vtx // ∃ t, Quot.mk _ t = q ∧ M.vtx (K.over₁.base t) = M.vtx d} = 2 * m ∧
    Nat.card {q : K.X₁'.Vtx // ∃ t, Quot.mk _ t = q ∧ M.vtx (K.over₁'.base t) = M.vtx d} =
      4 * m ∧
    Nat.card {q : K.X₂.Vtx // ∃ t, Quot.mk _ t = q ∧ M.vtx (K.over₂.base t) = M.vtx d} = 2 * m ∧
    Nat.card {q : K.X₃.Vtx // ∃ t, Quot.mk _ t = q ∧ M.vtx (K.over₃.base t) = M.vtx d} =
      4 * m := by
  have hS : ∀ e, M.vtx e = M.vtx d → K.S e := fun e h => (S_of_vtx h).2 hd
  have hc : Nat.card {e // M.vtx e = M.vtx d} = 8 * m := by
    rw [card_vtx_flags M (ord_pos M d), hm]; ring
  have b1 : Nat.card {t // M.vtx (K.over₁.base t) = M.vtx d} = 16 * m := by
    refine (Cut.card_base K.cut₁.Q fun e => M.vtx e = M.vtx d).trans ?_
    rw [← K.two_mul_card_sub _ (fun e => by rw [GMap.vtx_a2]) hS, hc]; ring
  have b1' : Nat.card {t // M.vtx (K.over₁'.base t) = M.vtx d} = 24 * m := by
    refine (Cut.card_base K.S fun e => M.vtx e = M.vtx d).trans ?_
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun e => and_iff_left_of_imp (hS e)), hc]; ring
  have b2 : Nat.card {t // M.vtx (K.over₂.base t) = M.vtx d} = 16 * m :=
    (K.card_base₂ (fun e => M.vtx e = M.vtx d) hS).trans (by rw [hc]; ring)
  have b3 : Nat.card {t // M.vtx (K.over₃.base t) = M.vtx d} = 32 * m :=
    (K.card_base₃ (fun e => M.vtx e = M.vtx d) hS).trans (by rw [hc]; ring)
  have c1 := K.over₁.card_over (by decide) d hd
  have c1' := K.over₁'.card_over (by decide) d hd
  have c2 := K.over₂.card_over (by decide) d hd
  have c3 := K.over₃.card_over (by decide) d hd
  rw [b1] at c1
  rw [b1'] at c1'
  rw [b2] at c2
  rw [b3] at c3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Page 8**: the band of `𝒳₃` which replaces `D_i` is formed of `2m` squares, « `2n_i` positions
relatives supercritiques correspondantes ». -/
@[montpellier "154, 8"]
theorem card_squares_over {d : D} (hd : K.S d) {m : ℕ} (hm : ord M d = 4 * m) :
    Nat.card {q : K.X₃.Face // ∃ t, Quot.mk _ t = q ∧
      (K.InBand t ∧ M.vtx (K.base₃ t) = M.vtx d)} = 2 * m := by
  have hS : ∀ e, M.vtx e = M.vtx d → K.S e := fun e h => (S_of_vtx h).2 hd
  have h := card_orb_const (invols_face K.X₃)
    (fun t => K.InBand t ∧ M.vtx (K.base₃ t) = M.vtx d) ?_ ?_ (k := 4) (by decide)
    (fun t ht => K.faceOrd_X₃ t ht.1)
  · rw [K.card_band (fun e => M.vtx e = M.vtx d) hS, card_vtx_flags M (ord_pos M d), hm] at h
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 * 4 by decide) (h.trans (by ring))
  · rintro (d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩)
    · exact and_congr_left' Iff.rfl |>.trans (by constructor <;> exact fun h => absurd h.1 id)
    · constructor <;> exact fun h => absurd h.1 id
    · exact and_congr_right fun _ => by
        change M.vtx (M.a1 d) = _ ↔ M.vtx d = _
        rw [GMap.vtx_a1]
    · exact and_congr_right fun _ => by
        change M.vtx (K.opp d) = _ ↔ M.vtx d = _
        rw [vtx_opp (K := K)]
  · intro t
    rw [K.inBand_a1]
    refine and_congr_right fun ht => ?_
    rcases t with d | ⟨d, h⟩ | ⟨d, h⟩ | ⟨d, h⟩
    exacts [absurd ht id, absurd ht id, Iff.rfl, Iff.rfl]

end Marking

end Euler

/-! ## An example: `4m` faces around a point -/

section Star

open Folder154Positions

/-- Two points joined by `4m` edges on a sphere, cut into `4m` faces which are the positions close
to `D_i` (`Folder154Positions`): the flag `(j, c, p)` is at the point `p`, on the edge `j`, in the
face `j` if `c` is `true` and in the face `j - 1` if it is `false`. -/
@[montpellier "154, 1"]
def star (m : ℕ) [Fact (1 < 4 * m)] : GMap (ZMod (4 * m) × Bool × Bool) where
  a0 x := (x.1, x.2.1, !x.2.2)
  a1 x := (cond x.2.1 (x.1 + 1) (x.1 - 1), !x.2.1, x.2.2)
  a2 x := (x.1, !x.2.1, x.2.2)
  a0_a0 := by rintro ⟨j, c, p⟩; simp
  a1_a1 := by rintro ⟨j, _ | _, p⟩ <;> simp
  a2_a2 := by rintro ⟨j, c, p⟩; simp
  a0_ne := by rintro ⟨j, c, p⟩; simp
  a1_ne := by rintro ⟨j, c, p⟩; simp
  a2_ne := by rintro ⟨j, c, p⟩; simp
  a0_a2 := by rintro ⟨j, c, p⟩; simp
  a02_ne := by rintro ⟨j, c, p⟩; simp

theorem star_rot (m : ℕ) [Fact (1 < 4 * m)] (j : ZMod (4 * m)) (c p : Bool) (k : ℕ) :
    (rot (star m).a1 (star m).a2)^[k] (j, c, p) = (cond c (j + k) (j - k), c, p) := by
  induction k with
  | zero => cases c <;> simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    cases c <;> simp only [rot, star, Bool.cond_true, Bool.cond_false,
      Bool.not_true, Bool.not_false, Nat.cast_add, Nat.cast_one] <;> congr 1 <;> ring

/-- The vertex of the star has order `4m`. -/
@[montpellier "154, 1"]
theorem ord_star (m : ℕ) [Fact (1 < 4 * m)] (x : ZMod (4 * m) × Bool × Bool) :
    ord (star m) x = 4 * m := by
  obtain ⟨j, c, p⟩ := x
  refine Nat.dvd_antisymm ?_ ?_
  · refine IsPeriodicPt.minimalPeriod_dvd ?_
    rw [IsPeriodicPt, IsFixedPt, star_rot, ZMod.natCast_self]; cases c <;> simp
  · have h := iterate_minimalPeriod (f := rot (star m).a1 (star m).a2) (x := (j, c, p))
    rw [star_rot] at h
    rw [← ZMod.natCast_eq_zero_iff]
    cases c <;> simpa [ord] using h

/-- One of the two points is marked, the sub-stable faces being those of the sub-stable positions.
So a marked vertex of order `4m`, with faces alternately stable and sub-stable, exists for every
`m ≥ 1`. -/
@[montpellier "154, 1"]
def starMarking (m : ℕ) [Fact (1 < 4 * m)] : Marking (star m) where
  S x := x.2.2 = true
  S_a1 _ := Iff.rfl
  S_a2 _ := Iff.rfl
  sub x := kind m (cond x.2.1 x.1 (x.1 - 1)) = 1
  sub_a1 := by rintro ⟨j, _ | _, p⟩ - <;> simp [star]
  sub_a2 := by
    have h : ∀ c : ZMod 2, (c = 1 ↔ ¬ c - 1 = 1) ∧ (c - 1 = 1 ↔ ¬ c = 1) := by decide
    rintro ⟨j, _ | _, p⟩ -
    · simpa [star] using (h (kind m j)).1
    · simpa [star] using (h (kind m j)).2
  ord4 x _ := ⟨m, by have := Fact.out (p := 1 < 4 * m); omega, ord_star m x⟩

end Star

end Grothendieck.Folder154Surfaces
