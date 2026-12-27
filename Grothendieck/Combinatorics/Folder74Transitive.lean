/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Symmetries
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Set.Card
import Grothendieck.Attr

/-!
# Folder 74: transitivity of the group of the symmetries `σ_t` (pages 106–114)

Let a graph satisfy axioms 1 and 2 of p. 92. `sg` is the symmetry `σ_t` of a triangle, as an
automorphism, and `inner` the group `G°` they generate (p. 106).

## Main results

* (p. 106) `int(g) σ_t = σ_{g(t)}` (`page106_int`), so `G°` is normal (`inner_normal`).
* (p. 107, Theorem) with at least three triangles at every vertex (the page's `c ≠ 1`), `G°` is
  transitive on the ordered edges, the vertices and the triangles (`page107`); the symmetries form
  one conjugacy class (`page107_cor`). The proof is his: Lemma 1 (`page107_lemma1a`,
  `page107_lemma1b`) and Lemma 2 of pp. 107–109, a product of two commuting symmetries
  (`page107_lemma2`). The graph may be infinite. The duad graph and the graph of the 27 lines
  satisfy the hypothesis (`duad_three`, `c27_three`).
* (pp. 111, 113, Lemma 1) for `c ≥ 3` (`Config.page111_lemma1`), with its failure for `c = 1, 2`
  that the margin records (`page111_c1_c2`), and the Corollary of pp. 113–114, transitivity on `Ẽ_a`
  by products of four symmetries (`Config.page113_cor`).
* (p. 110, Corollary) the group `𝓗°` of the even products of vertical symmetries is transitive on
  the upper triangles: false for `c = 2` (`page110_fails_c2`), true for `c ≥ 3`
  (`Config.page110`).

## Implementation notes

`c` is the cardinal of the sets `E_α`; « `c ≥ 3` » is written as an embedding of `Fin 3` in each
`E_α`, « `c ≥ 2` » as `3 ≤ encard` of the set of the triangles at each vertex.

## Not formalised

Lemma 2 of p. 113 on `π = σ_{v₁} σ_{v₂}` (its indices are overwritten and its conclusion rewritten),
and that `G_b` is an `𝔽₂`-vector space.

## References

* A. Grothendieck, folder 74, pp. 106–114; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74

open Function

section Inner

variable {V : Type*} {G : SimpleGraph V}

/-- `u` is the symmetry of the triangle `{a, b, c}`: it fixes `a, b, c` and moves every other
vertex to a vertex linked to it (`Config.eq_sym_of_fix_adj`). -/
structure IsSg (u : G ≃g G) (a b c : V) : Prop where
  fa : u a = a
  fb : u b = b
  fc : u c = c
  mv : ∀ x, x ≠ a → x ≠ b → x ≠ c → G.Adj x (u x)

theorem ax_eq (h1 : Axiom1 G) {x y z w : V} (h : G.Adj x y) (hz : G.Adj x z) (hz' : G.Adj y z)
    (hw : G.Adj x w) (hw' : G.Adj y w) : z = w :=
  (h1 x y h).unique ⟨hz, hz'⟩ ⟨hw, hw'⟩

namespace IsSg

variable {u : G ≃g G} {a b c : V}

theorem rot (h : IsSg u a b c) : IsSg u b c a :=
  ⟨h.fb, h.fc, h.fa, fun x h1 h2 h3 => h.mv x h3 h1 h2⟩

theorem swap (h : IsSg u a b c) : IsSg u a c b :=
  ⟨h.fa, h.fc, h.fb, fun x h1 h2 h3 => h.mv x h1 h3 h2⟩

/-- `u x` is the third vertex of the triangle on `x` and the vertex of `t` linked to `x`. -/
theorem third (h : IsSg u a b c) (h1 : Axiom1 G) {x z : V} (ha : x ≠ a) (hb : x ≠ b)
    (hc : x ≠ c) (hxa : G.Adj x a) (hxz : G.Adj x z) (haz : G.Adj a z) : u x = z := by
  have h2 : G.Adj a (u x) := by
    have := u.map_adj_iff.2 hxa.symm
    rwa [h.fa] at this
  exact ax_eq h1 hxa (h.mv x ha hb hc) h2 hxz haz

theorem conj (h : IsSg u a b c) (g : G ≃g G) : IsSg (g * u * g⁻¹) (g a) (g b) (g c) := by
  have e : ∀ x, (g * u * g⁻¹) (g x) = g (u x) := fun x => by
    change g (u (g.symm (g x))) = _
    rw [g.symm_apply_apply]
  refine ⟨by rw [e, h.fa], by rw [e, h.fb], by rw [e, h.fc], fun y ha hb hc => ?_⟩
  obtain ⟨x, rfl⟩ := g.surjective y
  rw [e, g.map_adj_iff]
  exact h.mv x (fun k => ha (k ▸ rfl)) (fun k => hb (k ▸ rfl)) fun k => hc (k ▸ rfl)

end IsSg

variable (h1 : Axiom1 G) (h2 : Axiom2 G)

/-- The configuration given by a triangle `{a, b, c}` of the graph. -/
@[reducible] def cfg {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    Config V where
  G := G
  t := ![a, b, c]
  ht := by
    intro α β h
    fin_cases α <;> fin_cases β
    exacts [absurd rfl h, hab, hac, hab.symm, absurd rfl h, hbc, hac.symm, hbc.symm, absurd rfl h]
  ax1 := h1
  ax2 := h2

/-- **Page 106.** The symmetry `σ_t` of a triangle `t = {a, b, c}`, as an automorphism of the
graph. -/
noncomputable def sg {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    G ≃g G := (cfg h1 h2 hab hbc hac).symIso

theorem isSg_sg {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    IsSg (sg h1 h2 hab hbc hac) a b c where
  fa := (cfg h1 h2 hab hbc hac).sym_t 0
  fb := (cfg h1 h2 hab hbc hac).sym_t 1
  fc := (cfg h1 h2 hab hbc hac).sym_t 2
  mv x ha hb hc := (cfg h1 h2 hab hbc hac).adj_sym (by
    rintro ⟨i, rfl⟩
    fin_cases i
    exacts [ha rfl, hb rfl, hc rfl])

theorem IsSg.eq_sg {u : G ≃g G} {a b c : V} (h : IsSg u a b c) (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : G.Adj a c) : u = sg h1 h2 hab hbc hac := by
  refine RelIso.ext fun x => (cfg h1 h2 hab hbc hac).eq_sym_of_fix_adj u (fun α => ?_)
    (fun x hx => ?_) x
  · fin_cases α
    exacts [h.fa, h.fb, h.fc]
  · exact h.mv x (fun e => hx ⟨0, e.symm⟩) (fun e => hx ⟨1, e.symm⟩) fun e => hx ⟨2, e.symm⟩

/-- `u` is one of the symmetries `σ_t`. -/
def IsSymm (u : G ≃g G) : Prop :=
  ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c), u = sg h1 h2 hab hbc hac

theorem isSymm_iff {u : G ≃g G} : IsSymm h1 h2 u ↔
    ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ IsSg u a b c := by
  constructor
  · rintro ⟨a, b, c, hab, hbc, hac, rfl⟩
    exact ⟨a, b, c, hab, hbc, hac, isSg_sg h1 h2 hab hbc hac⟩
  · rintro ⟨a, b, c, hab, hbc, hac, h⟩
    exact ⟨a, b, c, hab, hbc, hac, h.eq_sg h1 h2 hab hbc hac⟩

/-- **Page 106.** `G°`, the group generated by the symmetries `σ_t`. -/
def inner : Subgroup (G ≃g G) := Subgroup.closure {u | IsSymm h1 h2 u}

theorem IsSymm.mem {u : G ≃g G} (h : IsSymm h1 h2 u) : u ∈ inner h1 h2 :=
  Subgroup.subset_closure h

/-- **Page 106.** `int(g) σ_t = σ_{g(t)}` for every automorphism `g`. -/
@[montpellier "74, 106"]
theorem page106_int (g : G ≃g G) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hac : G.Adj a c) : g * sg h1 h2 hab hbc hac * g⁻¹ =
      sg h1 h2 (g.map_adj_iff.2 hab) (g.map_adj_iff.2 hbc) (g.map_adj_iff.2 hac) :=
  ((isSg_sg h1 h2 hab hbc hac).conj g).eq_sg h1 h2 _ _ _

theorem IsSymm.conj {u : G ≃g G} (h : IsSymm h1 h2 u) (g : G ≃g G) :
    IsSymm h1 h2 (g * u * g⁻¹) := by
  obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, page106_int h1 h2 g hab hbc hac⟩

/-- **Page 106.** Hence `G°` is a normal subgroup of the group of automorphisms. -/
@[montpellier "74, 106"]
theorem inner_normal : (inner h1 h2).Normal := by
  refine ⟨fun n hn g => ?_⟩
  induction hn using Subgroup.closure_induction with
  | mem x hx => exact Subgroup.subset_closure (IsSymm.conj h1 h2 hx g)
  | one => rw [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy => rw [← conj_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [← conj_inv]; exact inv_mem hx

/-- The triangles with vertex `a`, as sets. -/
def trianglesAt (G : SimpleGraph V) (a : V) : Set (Set V) :=
  {T | ∃ b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧ T = {a, b, c}}

variable {h1 h2}

theorem exists_triangle (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) (a : V) :
    ∃ b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  have hne : (trianglesAt G a).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro e
    have := h3 a
    rw [e, Set.encard_empty] at this
    exact absurd this (by norm_num)
  obtain ⟨T, b, c, hab, hbc, hac, -⟩ := hne
  exact ⟨b, c, hab, hbc, hac⟩

/-- Page 108: if `a` lies in at least three triangles, some triangle with vertex `a` contains
neither `s` nor `t`. -/
theorem exists_other (h1 : Axiom1 G) (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) {a s t : V}
    (hs : G.Adj a s) (ht : G.Adj a t) : ∃ b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c ∧
      b ≠ s ∧ c ≠ s ∧ b ≠ t ∧ c ≠ t := by
  obtain ⟨s', hs1, hs2⟩ := (h1 a s hs).exists
  obtain ⟨t', ht1, ht2⟩ := (h1 a t ht).exists
  by_contra H
  have key : ∀ {b c r r' : V}, G.Adj a b → G.Adj b c → G.Adj a c → G.Adj a r → G.Adj a r' →
      G.Adj r r' → b = r ∨ c = r → ({a, b, c} : Set V) = {a, r, r'} := by
    rintro b c r r' hab hbc hac hr hr' hrr' (rfl | rfl)
    · rw [ax_eq h1 hab hac hbc hr' hrr']
    · rw [ax_eq h1 hac hab hbc.symm hr' hrr', Set.pair_comm]
  have hsub : trianglesAt G a ⊆ {{a, s, s'}, {a, t, t'}} := by
    rintro T ⟨b, c, hab, hbc, hac, rfl⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases e1 : b = s ∨ c = s
    · exact Or.inl (key hab hbc hac hs hs1 hs2 e1)
    · by_cases e2 : b = t ∨ c = t
      · exact Or.inr (key hab hbc hac ht ht1 ht2 e2)
      · rw [not_or] at e1 e2
        exact (H ⟨b, c, hab, hbc, hac, e1.1, e1.2, e2.1, e2.2⟩).elim
  have h4 := ((h3 a).trans (Set.encard_le_encard hsub)).trans (Set.encard_insert_le _ _)
  rw [Set.encard_singleton] at h4
  exact absurd h4 (by norm_num)

/-- **Page 107, Lemma 1 a).** If `s, t` are linked, some symmetry `σ_t` sends `s` to `t`. Page
107 takes the third vertex of the triangle on `{s, t}` and another triangle through it. -/
@[montpellier "74, 107"]
theorem page107_lemma1a (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) {s t : V} (hst : G.Adj s t) :
    ∃ u, IsSymm h1 h2 u ∧ u s = t := by
  obtain ⟨r, hsr, htr⟩ := (h1 s t hst).exists
  obtain ⟨x, y, hx, hxy, hy, hxs, hys, -, -⟩ := exists_other h1 h3 hsr.symm hsr.symm
  exact ⟨sg h1 h2 hx hxy hy, ⟨_, _, _, _, _, _, rfl⟩,
    (isSg_sg h1 h2 hx hxy hy).third h1 hsr.ne hxs.symm hys.symm hsr hst htr.symm⟩

/-- **Page 107, Lemma 1 b).** In all cases some `u` is linked to `s` and to `t`; hence
`t = σ_{t'} σ_t s` for two triangles. -/
@[montpellier "74, 107"]
theorem page107_lemma1b (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) (s t : V) :
    (∃ u, G.Adj s u ∧ G.Adj u t) ∧
      ∃ u v, IsSymm h1 h2 u ∧ IsSymm h1 h2 v ∧ v (u s) = t := by
  have hu : ∃ u, G.Adj s u ∧ G.Adj u t := by
    obtain ⟨x, y, hx, hxy, hy⟩ := exists_triangle h3 s
    by_cases e : t = s
    · exact ⟨x, hx, e ▸ hx.symm⟩
    by_cases h : G.Adj s t
    · obtain ⟨r, hsr, htr⟩ := (h1 s t h).exists
      exact ⟨r, hsr, htr.symm⟩
    · rcases h2 s x y hx hxy hy t e (fun e => h (e ▸ hx)) (fun e => h (e ▸ hy)) with k | k | k
      exacts [(h k.symm).elim, ⟨x, hx, k.symm⟩, ⟨y, hy, k.symm⟩]
  refine ⟨hu, ?_⟩
  obtain ⟨r, hsr, hrt⟩ := hu
  obtain ⟨u, hu, eu⟩ := page107_lemma1a (h1 := h1) (h2 := h2) h3 hsr
  obtain ⟨v, hv, ev⟩ := page107_lemma1a (h1 := h1) (h2 := h2) h3 hrt
  exact ⟨u, v, hu, hv, by rw [eu, ev]⟩

/-- Page 109, the construction, once `u` is linked to `b`. -/
theorem lemma2_core {a b c s t u : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hs : G.Adj a s) (ht : G.Adj a t) (hbs : ¬ G.Adj b s) (hcs : ¬ G.Adj c s)
    (hbt : ¬ G.Adj b t) (hct : ¬ G.Adj c t) (hsb : s ≠ b) (hsc : s ≠ c) (htb : t ≠ b)
    (htc : t ≠ c) (hne : s ≠ t) (hst : ¬ G.Adj s t) (hau : ¬ G.Adj a u) (hua : u ≠ a)
    (hus : G.Adj u s) (hut : G.Adj u t) (hub : G.Adj u b) :
    ∃ g k, IsSymm h1 h2 g ∧ IsSymm h1 h2 k ∧ Commute k g ∧ (k * g) a = a ∧ (k * g) b = b ∧
      (k * g) c = c ∧ (k * g) s = t ∧ (k * g) t = s := by
  have huc : ¬ G.Adj u c := fun h => hua (ax_eq h1 hbc hub.symm h.symm hab.symm hac.symm)
  have hucne : u ≠ c := fun e => hcs (e ▸ hus)
  -- the third vertex of `{r, u}`, for `r = s, t`
  have tv : ∀ {r v}, G.Adj a r → ¬ G.Adj b r → ¬ G.Adj c r → r ≠ b → G.Adj u r → G.Adj u v →
      G.Adj r v → G.Adj v c ∧ ¬ G.Adj v a ∧ ¬ G.Adj v b := by
    intro r v har hbr hcr hrb hur huv hrv
    have n1 : ¬ G.Adj v a := fun h => hua (ax_eq h1 hrv hur.symm huv.symm har.symm h)
    have n2 : ¬ G.Adj v b := fun h => hrb (ax_eq h1 huv hur hrv.symm hub h)
    refine ⟨?_, n1, n2⟩
    rcases h2 a b c hab hbc hac v (fun e => hau (e ▸ huv.symm)) (fun e => hbr (e ▸ hrv.symm))
      (fun e => hcr (e ▸ hrv.symm)) with h | h | h
    exacts [(n1 h).elim, (n2 h).elim, h]
  obtain ⟨v, huv, hsv⟩ := (h1 u s hus).exists
  obtain ⟨w, huw, htw⟩ := (h1 u t hut).exists
  obtain ⟨hvc, hva, hvb⟩ := tv hs hbs hcs hsb hus huv hsv
  obtain ⟨hwc, hwa, hwb⟩ := tv ht hbt hct htb hut huw htw
  obtain ⟨v', hcv', hvv'⟩ := (h1 c v hvc.symm).exists
  obtain ⟨w', hcw', hww'⟩ := (h1 c w hwc.symm).exists
  -- `σ` of a triangle `{c, v, v'}` exchanges `r` and `u`, `a` and `b`
  have act : ∀ {r v v' : V} (hvc : G.Adj c v) (hvv' : G.Adj v v') (hcv' : G.Adj c v'),
      ¬ G.Adj b r → ¬ G.Adj c r → r ≠ c → G.Adj u r → G.Adj u v → G.Adj r v → ¬ G.Adj v a →
      ¬ G.Adj v b →
      (sg h1 h2 hvc hvv' hcv') r = u ∧ (sg h1 h2 hvc hvv' hcv') u = r ∧
        (sg h1 h2 hvc hvv' hcv') a = b ∧ (sg h1 h2 hvc hvv' hcv') b = a := by
    intro r v v' hvc hvv' hcv' hbr hcr hrc hur huv hrv hva hvb
    have hg := isSg_sg h1 h2 hvc hvv' hcv'
    refine ⟨hg.rot.third h1 hrv.ne (fun e => hcr (e ▸ hcv')) hrc hrv hur.symm huv.symm,
      hg.rot.third h1 huv.ne (fun e => huc (e ▸ hcv'.symm)) hucne huv hur hrv.symm, ?_, ?_⟩
    · exact hg.third h1 hac.ne (fun e => hau (e ▸ huv.symm)) (fun e => hva (e ▸ hvv'))
        hac hab hbc.symm
    · exact hg.third h1 hbc.ne (fun e => hbr (e ▸ hrv.symm)) (fun e => hvb (e ▸ hvv'))
        hbc hab.symm hac.symm
  obtain ⟨g1, g2, g3, g4⟩ := act hvc.symm hvv' hcv' hbs hcs hsc hus huv hsv hva hvb
  obtain ⟨k1, k2, k3, k4⟩ := act hwc.symm hww' hcw' hbt hct htc hut huw htw hwa hwb
  have hg := isSg_sg h1 h2 hvc.symm hvv' hcv'
  have hk := isSg_sg h1 h2 hwc.symm hww' hcw'
  set g := sg h1 h2 hvc.symm hvv' hcv' with hgdef
  set k := sg h1 h2 hwc.symm hww' hcw' with hkdef
  have hvw : v ≠ w := fun e => hne (ax_eq h1 huv hus hsv.symm hut (e ▸ htw.symm))
  have hnvw : ¬ G.Adj v w := fun h => hst (by
    rw [ax_eq h1 huv hus hsv.symm huw h]
    exact htw.symm)
  have gw : g w = w' := hg.third h1 hwc.ne hvw.symm (fun e => hnvw (e ▸ hvv')) hwc hww' hcw'
  have gw' : g w' = w := hg.third h1 hcw'.ne.symm (fun e => hnvw (e ▸ hww'.symm))
    (fun e => hvw (ax_eq h1 hcv' hvc.symm hvv'.symm hwc.symm (e ▸ hww'.symm))) hcw'.symm
    hww'.symm hwc.symm
  have hcomm : g * k * g⁻¹ = k := by
    have := hk.conj g
    rw [hg.fa, gw, gw'] at this
    exact this.swap.eq_sg h1 h2 hwc.symm hww' hcw'
  have hc : g * k = k * g := by
    rw [mul_inv_eq_iff_eq_mul] at hcomm
    exact hcomm
  refine ⟨g, k, ⟨_, _, _, _, _, _, hgdef⟩, ⟨_, _, _, _, _, _, hkdef⟩, hc.symm, ?_, ?_, ?_, ?_,
    ?_⟩
  · change k (g a) = a
    rw [g3, k4]
  · change k (g b) = b
    rw [g4, k3]
  · change k (g c) = c
    rw [hg.fa, hk.fa]
  · change k (g s) = t
    rw [g1, k2]
  · rw [← hc]
    change g (k t) = s
    rw [k1, g2]

/-- **Pages 107–109, Lemma 2.** Let `s ≠ t` be two vertices linked to `a` and not linked to each
other, and `t₀ = {a, b, c}` a triangle with vertex `a` containing neither `s` nor `t`. Then the
product of two commuting symmetries fixes `a, b, c` and exchanges `s` and `t`. The page supposes
`c ≠ 1` (at least three triangles at each vertex), which gives the triangle `t₀` when it is not
chosen; it also gives the vertex `u ≠ a` linked to `s` and `t`. -/
@[montpellier "74, 107, 108, 109"]
theorem page107_lemma2 (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) {a b c s t : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) (hs : G.Adj a s) (ht : G.Adj a t)
    (hsb : s ≠ b) (hsc : s ≠ c) (htb : t ≠ b) (htc : t ≠ c) (hne : s ≠ t) (hst : ¬ G.Adj s t) :
    ∃ g k, IsSymm h1 h2 g ∧ IsSymm h1 h2 k ∧ Commute k g ∧ (k * g) a = a ∧ (k * g) b = b ∧
      (k * g) c = c ∧ (k * g) s = t ∧ (k * g) t = s := by
  have nb : ∀ {r}, G.Adj a r → r ≠ c → ¬ G.Adj b r := fun h e k =>
    e (ax_eq h1 hab h k hac hbc)
  have nc : ∀ {r}, G.Adj a r → r ≠ b → ¬ G.Adj c r := fun h e k =>
    e (ax_eq h1 hac h k hab hbc.symm)
  obtain ⟨u, hua, hus, hut⟩ : ∃ u, u ≠ a ∧ G.Adj u s ∧ G.Adj u t := by
    obtain ⟨x, y, hx, hxy, hy, hxa, hya, -, -⟩ := exists_other h1 h3 hs.symm hs.symm
    rcases h2 s x y hx hxy hy t hne.symm (fun e => hst (e ▸ hx)) (fun e => hst (e ▸ hy)) with
      k | k | k
    exacts [(hst k.symm).elim, ⟨x, hxa, hx.symm, k.symm⟩, ⟨y, hya, hy.symm, k.symm⟩]
  have hau : ¬ G.Adj a u := fun h => hne (ax_eq h1 h hs hus ht hut)
  rcases h2 a b c hab hbc hac u hua (fun e => nb hs hsc (e ▸ hus))
    (fun e => nc hs hsb (e ▸ hus)) with h | h | h
  · exact (hau h.symm).elim
  · exact lemma2_core hab hbc hac hs ht (nb hs hsc) (nc hs hsb) (nb ht htc) (nc ht htb) hsb hsc
      htb htc hne hst hau hua hus hut h
  · obtain ⟨g, k, hg, hk, hcm, ea, ec, eb, es, et⟩ := lemma2_core (h1 := h1) (h2 := h2) hac
      hbc.symm hab hs ht (nc hs hsb) (nb hs hsc) (nc ht htb) (nb ht htc) hsc hsb htc htb hne hst
      hau hua hus hut h
    exact ⟨g, k, hg, hk, hcm, ea, eb, ec, es, et⟩

theorem inner_fix_transitive (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) {a s t : V}
    (hs : G.Adj a s) (ht : G.Adj a t) : ∃ g ∈ inner h1 h2, g a = a ∧ g s = t := by
  have step : ∀ {s t}, G.Adj a s → G.Adj a t → s ≠ t → ¬ G.Adj s t →
      ∃ g ∈ inner h1 h2, g a = a ∧ g s = t := by
    intro s t hs ht hne hst
    obtain ⟨b, c, hab, hbc, hac, e1, e2, e3, e4⟩ := exists_other h1 h3 hs ht
    obtain ⟨g, k, hg, hk, -, ea, -, -, es, -⟩ := page107_lemma2 (h1 := h1) (h2 := h2) h3 hab hbc
      hac hs ht e1.symm e2.symm e3.symm e4.symm hne hst
    exact ⟨k * g, mul_mem (hk.mem h1 h2) (hg.mem h1 h2), ea, es⟩
  by_cases hne : s = t
  · exact ⟨1, one_mem _, rfl, hne⟩
  by_cases hst : G.Adj s t
  · obtain ⟨b, c, hab, hbc, hac, e1, e2, e3, e4⟩ := exists_other h1 h3 hs ht
    obtain ⟨g, hg, ga, gs⟩ := step hs hab e1.symm fun k => e2 (ax_eq h1 hab hac hbc hs k.symm)
    obtain ⟨k, hk, ka, kb⟩ := step hab ht e3 fun k => e4 (ax_eq h1 hab hac hbc ht k)
    exact ⟨k * g, mul_mem hk hg, by change k (g a) = a; rw [ga, ka],
      by change k (g s) = t; rw [gs, kb]⟩
  · exact step hs ht hne hst

/-- **Page 107, Theorem.** Let the graph satisfy axioms 1 and 2, with at least three triangles at
every vertex (the page's `c ≠ 1`; the graph may be infinite). Then `G°`, the group generated by
the symmetries `σ_t`, is transitive on the ordered edges, hence on the vertices and on the
triangles (here even on the ordered triangles). His proof, by Lemmas 1 and 2. -/
@[montpellier "74, 107"]
theorem page107 (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) :
    (∀ {s t s' t' : V}, G.Adj s t → G.Adj s' t' → ∃ g ∈ inner h1 h2, g s = s' ∧ g t = t') ∧
    (∀ s s' : V, ∃ g ∈ inner h1 h2, g s = s') ∧
    ∀ {a b c a' b' c' : V}, G.Adj a b → G.Adj b c → G.Adj a c → G.Adj a' b' → G.Adj b' c' →
      G.Adj a' c' → ∃ g ∈ inner h1 h2, g a = a' ∧ g b = b' ∧ g c = c' := by
  have hv : ∀ s s' : V, ∃ g ∈ inner h1 h2, g s = s' := fun s s' => by
    obtain ⟨-, u, v, hu, hv, e⟩ := page107_lemma1b (h1 := h1) (h2 := h2) h3 s s'
    exact ⟨v * u, mul_mem (hv.mem h1 h2) (hu.mem h1 h2), e⟩
  have he : ∀ {s t s' t' : V}, G.Adj s t → G.Adj s' t' →
      ∃ g ∈ inner h1 h2, g s = s' ∧ g t = t' := by
    intro s t s' t' h h'
    obtain ⟨g, hg, rfl⟩ := hv s s'
    obtain ⟨k, hk, ks, kt⟩ := inner_fix_transitive (h1 := h1) (h2 := h2) h3
      (g.map_adj_iff.2 h) h'
    exact ⟨k * g, mul_mem hk hg, ks, kt⟩
  refine ⟨he, hv, fun hab hbc hac hab' hbc' hac' => ?_⟩
  obtain ⟨g, hg, rfl, rfl⟩ := he hab hab'
  exact ⟨g, hg, rfl, rfl, ax_eq h1 hab' (g.map_adj_iff.2 hac) (g.map_adj_iff.2 hbc) hac' hbc'⟩

/-- **Page 107, Corollary.** The symmetries `σ_t` are conjugate, and form exactly one conjugacy
class of `G°`, and of the whole group of automorphisms. -/
@[montpellier "74, 107"]
theorem page107_cor (h3 : ∀ a, 3 ≤ (trianglesAt G a).encard) {u : G ≃g G}
    (hu : IsSymm h1 h2 u) (v : G ≃g G) :
    (IsSymm h1 h2 v ↔ ∃ g ∈ inner h1 h2, v = g * u * g⁻¹) ∧
      (IsSymm h1 h2 v ↔ ∃ g, v = g * u * g⁻¹) := by
  have key : IsSymm h1 h2 v → ∃ g ∈ inner h1 h2, v = g * u * g⁻¹ := by
    intro hv
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := hu
    obtain ⟨a', b', c', hab', hbc', hac', rfl⟩ := hv
    obtain ⟨g, hg, rfl, rfl, rfl⟩ := (page107 h3).2.2 hab hbc hac hab' hbc' hac'
    exact ⟨g, hg, (page106_int h1 h2 g hab hbc hac).symm⟩
  exact ⟨⟨key, fun ⟨g, _, e⟩ => e ▸ hu.conj h1 h2 g⟩,
    ⟨fun h => let ⟨g, _, e⟩ := key h; ⟨g, e⟩, fun ⟨g, e⟩ => e ▸ hu.conj h1 h2 g⟩⟩

end Inner

/-! ## Pages 109–114: vertical symmetries -/

namespace Config

variable {V : Type*} (C : Config V)

/-- `σ_w`, `w ∈ Ẽ_γ`: the symmetry of the vertical triangle on `t γ` and `w`. -/
noncomputable def vsym {γ : Fin 3} (w : C.Et γ) : C.G ≃g C.G :=
  sg C.ax1 C.ax2 w.property.2.symm (C.adj_sig w) (C.apex_spec w).1

theorem vsym_isSg {γ : Fin 3} (w : C.Et γ) :
    IsSg (C.vsym w) (C.t γ) w.val (C.sig w).val := isSg_sg _ _ _ _ _

theorem t_ne {α γ : Fin 3} (w : C.Et γ) : C.t α ≠ w.val := fun e => w.property.1 ⟨α, e⟩

/-- `σ_w` fixes the vertex of `t₀` under `w` and exchanges the two others. -/
theorem vsym_t {α β γ : Fin 3} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ) (w : C.Et γ) :
    C.vsym w (C.t α) = C.t β :=
  (C.vsym_isSg w).third C.ax1 (C.t_injective.ne hac) (C.t_ne w) (C.t_ne (C.sig w))
    (C.ht α γ hac) (C.ht α β hab) (C.ht γ β hbc.symm)

/-- `σ_w` sends `s`, linked to `w`, to the third vertex of the triangle on `s` and `w`. -/
theorem vsym_third {α γ : Fin 3} (hac : α ≠ γ) (s : C.Et α) (w : C.Et γ) {z : V}
    (hsw : C.G.Adj s.val w.val) (hsz : C.G.Adj s.val z) (hwz : C.G.Adj w.val z) :
    C.vsym w s.val = z :=
  (C.vsym_isSg w).rot.third C.ax1 (fun e => hac (C.et_disjoint s w e))
    (fun e => hac (C.et_disjoint s (C.sig w) e)) (C.t_ne s).symm hsw hsz hwz

/-- `σ_w` acts on `Ẽ_γ` off `w, σ w` as the involution. -/
theorem vsym_own {γ : Fin 3} (s w : C.Et γ) (h1 : s ≠ w) (h2 : s ≠ C.sig w) :
    C.vsym w s.val = (C.sig s).val :=
  (C.vsym_isSg w).third C.ax1 (C.t_ne s).symm (fun e => h1 (Subtype.ext e))
    (fun e => h2 (Subtype.ext e)) s.property.2 (C.adj_sig s) (C.apex_spec s).1

/-- The product of two symmetries `σ_v, σ_w`, `v, w ∈ Ẽ_γ`, fixes `t₀` pointwise. -/
theorem vsym_mul_t {γ : Fin 3} (v w : C.Et γ) (δ : Fin 3) :
    (C.vsym w * C.vsym v) (C.t δ) = C.t δ := by
  change C.vsym w (C.vsym v (C.t δ)) = _
  by_cases h : δ = γ
  · subst h
    rw [(C.vsym_isSg v).fa, (C.vsym_isSg w).fa]
  · obtain ⟨h1, h2, -⟩ := third_spec δ γ h
    rw [C.vsym_t h1.symm h h2 v, C.vsym_t h1 h2 h w]

/-- The third vertex of the triangle on `s ∈ Ẽ_α` and `u ∈ Ẽ_β`, in `Ẽ_γ`. -/
theorem exists_third {α β γ : Fin 3} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ) (s : C.Et α)
    (u : C.Et β) (h : C.G.Adj s.val u.val) :
    ∃ v : C.Et γ, C.G.Adj s.val v.val ∧ C.G.Adj u.val v.val := by
  obtain ⟨x, hs, hu⟩ := C.ut_exists hab s u h
  exact ⟨C.pr x γ, hs ▸ x.property.2 α γ hac, hu ▸ x.property.2 β γ hbc⟩

/-- **Page 110** (the construction of p. 109 over `t₀`). If `u ∈ Ẽ_β` is linked to `s` and `t` in
`Ẽ_α`, a product of two symmetries `σ_v, σ_w` with `v, w ∈ Ẽ_γ` sends `s` to `t`. -/
theorem vsym_two {α β γ : Fin 3} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ) (s t : C.Et α)
    (u : C.Et β) (hs : C.G.Adj u.val s.val) (ht : C.G.Adj u.val t.val) :
    ∃ v w : C.Et γ, (C.vsym w * C.vsym v) s.val = t.val := by
  obtain ⟨v, hsv, huv⟩ := C.exists_third hab hac hbc s u hs.symm
  obtain ⟨w, htw, huw⟩ := C.exists_third hab hac hbc t u ht.symm
  refine ⟨v, w, ?_⟩
  change C.vsym w (C.vsym v s.val) = t.val
  rw [C.vsym_third hac s v hsv hs.symm huv.symm, C.vsym_third hbc u w huw ht htw.symm]

theorem flip {α β : Fin 3} (hab : α ≠ β) (s : C.Et α) (u : C.Et β) :
    C.G.Adj (C.sig u).val s.val ↔ ¬ C.G.Adj u.val s.val := by
  rw [C.G.adj_comm, C.adj_sig_iff hab.symm u s, C.G.adj_comm]

/-- Three elements of `Ẽ_α` over three different points of `E_α`. -/
theorem exists_reps {α : Fin 3} (h : Nonempty (Fin 3 ↪ C.E α)) :
    ∃ r : Fin 3 → C.Et α, ∀ i j, i ≠ j → r i ≠ r j ∧ r i ≠ C.sig (r j) := by
  obtain ⟨f⟩ := h
  have e : ∀ i, C.mkE (Quotient.out (f i)) = f i := fun i => Quotient.out_eq _
  refine ⟨fun i => Quotient.out (f i), fun i j hij => ⟨fun h => hij (f.injective ?_),
    fun h => hij (f.injective ?_)⟩⟩
  · rw [← e i, ← e j]
    exact congrArg C.mkE h
  · rw [← e i, ← e j]
    exact (congrArg C.mkE h).trans (inv_mk_f _ _ _)

/-- Of three distinct elements, for each `r i`, `q i` being `r i` or `σ (r i)`. -/
theorem reps_ne {α : Fin 3} {r q : Fin 3 → C.Et α}
    (hr : ∀ i j, i ≠ j → r i ≠ r j ∧ r i ≠ C.sig (r j))
    (hq : ∀ i, q i = r i ∨ q i = C.sig (r i)) {i j : Fin 3} (hij : i ≠ j) : q i ≠ q j := by
  intro e
  obtain ⟨h1, h2⟩ := hr i j hij
  rcases hq i with hi | hi <;> rcases hq j with hj | hj <;> rw [hi, hj] at e
  · exact h1 e
  · exact h2 e
  · exact h2 (by rw [← e, C.sig_sig])
  · exact h1 (by rw [← C.sig_sig (r i), e, C.sig_sig])

/-- **Pages 111 and 113, Lemma 1.** Suppose the sets `E_α` have at least three elements (the page:
`c` finite and `c ≠ 1, 2`; finiteness is not needed). For `s, t ∈ Ẽ_α` there are `s₁ ∈ Ẽ_α` and
`u, v ∈ Ẽ_β` with `u` linked to `s` and `s₁`, and `v` linked to `s₁` and `t`. His proof: otherwise
the sections `Ẽ_β(r)` take two complementary values, and `Ẽ_γ(r₁)`, `Ẽ_γ(r₂)` are complementary
for `r₁ ≠ r₂` with the same section, which is absurd for three such `r`. -/
@[montpellier "74, 111, 113"]
theorem page111_lemma1 {α β γ : Fin 3} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ)
    (h3 : ∀ δ, Nonempty (Fin 3 ↪ C.E δ)) (s t : C.Et α) :
    ∃ (s₁ : C.Et α) (u v : C.Et β), C.G.Adj u.val s.val ∧ C.G.Adj u.val s₁.val ∧
      C.G.Adj v.val s₁.val ∧ C.G.Adj v.val t.val := by
  by_contra H
  have H' : ∀ (s₁ : C.Et α) (u v : C.Et β), C.G.Adj u.val s.val → C.G.Adj u.val s₁.val →
      C.G.Adj v.val s₁.val → C.G.Adj v.val t.val → False :=
    fun s₁ u v a b c d => H ⟨s₁, u, v, a, b, c, d⟩
  have hst : ∀ u : C.Et β, C.G.Adj u.val t.val ↔ ¬ C.G.Adj u.val s.val := by
    refine fun u => ⟨fun h h' => H' s u u h' h' h' h, fun h => ?_⟩
    by_contra h'
    have a := (C.flip hab s u).2 h
    exact H' s _ _ a a a ((C.flip hab t u).2 h')
  let P : C.Et α → Prop := fun r => ∀ u : C.Et β, C.G.Adj u.val r.val ↔ C.G.Adj u.val s.val
  have hP : ∀ r, P r ∨ P (C.sig r) := by
    intro r
    by_cases h : ∃ u : C.Et β, C.G.Adj u.val r.val ∧ C.G.Adj u.val s.val
    · obtain ⟨u₀, h1, h2⟩ := h
      have a : ∀ u : C.Et β, C.G.Adj u.val r.val → C.G.Adj u.val s.val := fun u hu => by
        by_contra h'
        exact H' r u₀ u h2 h1 hu ((hst u).2 h')
      refine Or.inl fun u => ⟨a u, fun hu => ?_⟩
      by_contra h'
      exact (C.flip hab s u).1 (a _ ((C.flip hab r u).2 h')) hu
    · refine Or.inr fun u => ?_
      rw [C.adj_sig_iff hab r u]
      refine ⟨fun hu => ?_, fun hu h' => h ⟨u, h', hu⟩⟩
      by_contra h'
      exact h ⟨C.sig u, (C.flip hab r u).2 hu, (C.flip hab s u).2 h'⟩
  have key : ∀ r₁ r₂, P r₁ → P r₂ → r₁ ≠ r₂ → ∀ w : C.Et γ, C.G.Adj w.val r₁.val →
      ¬ C.G.Adj w.val r₂.val := by
    intro r₁ r₂ h1 h2 hne w hw hw'
    obtain ⟨p, hp1, hpw⟩ := C.exists_third hac hab hbc.symm r₁ w hw.symm
    exact hne (Subtype.ext (C.eq_of_adj hpw hw hp1.symm hw' ((h2 p).2 ((h1 p).1 hp1.symm))))
  obtain ⟨r, hr⟩ := C.exists_reps (h3 α)
  have hq : ∀ i, ∃ q, P q ∧ (q = r i ∨ q = C.sig (r i)) := fun i =>
    (hP (r i)).elim (fun h => ⟨_, h, Or.inl rfl⟩) fun h => ⟨_, h, Or.inr rfl⟩
  choose q hqP hqr using hq
  have hne : ∀ {i j}, i ≠ j → q i ≠ q j := fun hij => C.reps_ne hr hqr hij
  obtain ⟨w₀, -⟩ := C.exists_reps (h3 γ)
  have two : ∀ i j, i ≠ j → C.G.Adj (w₀ 0).val (q i).val ∨ C.G.Adj (w₀ 0).val (q j).val := by
    intro i j hij
    by_contra h
    rw [not_or] at h
    exact key _ _ (hqP i) (hqP j) (hne hij) (C.sig (w₀ 0)) ((C.flip hac _ _).2 h.1)
      ((C.flip hac _ _).2 h.2)
  have one : ∀ i j, i ≠ j → C.G.Adj (w₀ 0).val (q i).val → ¬ C.G.Adj (w₀ 0).val (q j).val :=
    fun i j hij => key _ _ (hqP i) (hqP j) (hne hij) _
  rcases two 0 1 (by decide) with h | h
  · rcases two 1 2 (by decide) with h' | h'
    exacts [one 0 1 (by decide) h h', one 0 2 (by decide) h h']
  · rcases two 0 2 (by decide) with h' | h'
    exacts [one 1 0 (by decide) h h', one 1 2 (by decide) h h']

/-- **Pages 113–114, Corollary.** Suppose the sets `E_α` have at least three elements (`c ≠ 1, 2`).
For `s, t ∈ Ẽ_α` and `β ≠ α`, a product of four symmetries `σ_v`, `v ∈ Ẽ_β`, sends `s` to `t`: the
group `G_b` generated by the products `σ_{v₁} σ_{v₂}` is transitive on `Ẽ_a`. -/
@[montpellier "74, 113, 114"]
theorem page113_cor {α β : Fin 3} (hab : α ≠ β) (h3 : ∀ δ, Nonempty (Fin 3 ↪ C.E δ))
    (s t : C.Et α) : ∃ v₁ v₂ v₃ v₄ : C.Et β,
      ((C.vsym v₄ * C.vsym v₃) * (C.vsym v₂ * C.vsym v₁)) s.val = t.val := by
  obtain ⟨h1, h2, -⟩ := third_spec α β hab
  obtain ⟨s₁, u, v, a, b, c, d⟩ := C.page111_lemma1 h1.symm hab h2 h3 s t
  obtain ⟨v₁, v₂, e⟩ := C.vsym_two h1.symm hab h2 s s₁ u a b
  obtain ⟨v₃, v₄, e'⟩ := C.vsym_two h1.symm hab h2 s₁ t v c d
  refine ⟨v₁, v₂, v₃, v₄, ?_⟩
  change (C.vsym v₄ * C.vsym v₃) ((C.vsym v₂ * C.vsym v₁) s.val) = _
  rw [e, e']

/-- The automorphisms fixing `t₀` pointwise: the group `𝓗 = Aut(S, A; a, b, c)` of p. 110. -/
def fixer : Subgroup (C.G ≃g C.G) where
  carrier := {g | ∀ δ, g (C.t δ) = C.t δ}
  one_mem' := fun _ => rfl
  mul_mem' {g k} hg hk δ := by
    change g (k (C.t δ)) = _
    rw [hk δ, hg δ]
  inv_mem' {g} hg δ := by
    change g.symm (C.t δ) = _
    rw [g.symm_apply_eq, hg δ]

/-- The products of an even number of symmetries relative to vertical triangles. -/
def evenVert : Subgroup (C.G ≃g C.G) :=
  Subgroup.closure {g | ∃ (δ ε : Fin 3) (v : C.Et δ) (w : C.Et ε), g = C.vsym w * C.vsym v}

/-- **Page 110.** `𝓗°`: the elements of `𝓗 = Aut(S, A; a, b, c)` that are products of an even
number of symmetries relative to vertical triangles. -/
def hzero : Subgroup (C.G ≃g C.G) := C.fixer ⊓ C.evenVert

theorem mul_mem_hzero {γ : Fin 3} (v w : C.Et γ) : C.vsym w * C.vsym v ∈ C.hzero :=
  ⟨C.vsym_mul_t v w, Subgroup.subset_closure ⟨γ, γ, v, w, rfl⟩⟩

/-- If `m ∈ Ẽ_γ` is linked to `z ≠ y` in `Ẽ_β`, both linked to `s ∈ Ẽ_α`, a product of two
symmetries `σ_v, σ_w`, `v, w ∈ Ẽ_α`, sends `z` to `y` and fixes `s`. -/
theorem vsym_fix {α β γ : Fin 3} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ) {s : C.Et α}
    {z y : C.Et β} {m : C.Et γ} (hz : C.G.Adj z.val s.val) (hy : C.G.Adj y.val s.val)
    (hne : z ≠ y) (hmz : C.G.Adj m.val z.val) (hmy : C.G.Adj m.val y.val) :
    ∃ g ∈ C.hzero, g z.val = y.val ∧ g s.val = s.val := by
  obtain ⟨v, hzv, hmv⟩ := C.exists_third hbc hab.symm hac.symm z m hmz.symm
  obtain ⟨w, hyw, hmw⟩ := C.exists_third hbc hab.symm hac.symm y m hmy.symm
  refine ⟨C.vsym w * C.vsym v, C.mul_mem_hzero v w, ?_, ?_⟩
  · change C.vsym w (C.vsym v z.val) = _
    rw [C.vsym_third hab.symm z v hzv hmz.symm hmv.symm,
      C.vsym_third hac.symm m w hmw hmy hyw.symm]
  · have sv : s ≠ v := fun e => hne (Subtype.ext (C.eq_of_adj (e ▸ hmv) hmz (e ▸ hzv.symm)
      hmy hy.symm))
    have sw : s ≠ w := fun e => hne (Subtype.ext (C.eq_of_adj (e ▸ hmw) hmz hz.symm hmy
      (e ▸ hyw.symm)))
    have sv' : s ≠ C.sig v := fun e => C.prop2 v z ⟨hzv, e ▸ hz⟩
    have sw' : s ≠ C.sig w := fun e => C.prop2 w y ⟨hyw, e ▸ hy⟩
    change C.vsym w (C.vsym v s.val) = _
    rw [C.vsym_own s v sv sv', C.vsym_own (C.sig s) w (fun e => sw' (by rw [← e, C.sig_sig]))
      (fun e => sw (by rw [← C.sig_sig s, e, C.sig_sig])), C.sig_sig]

/-- `𝓗°` moves an element of `Ẽ_β` linked to `s ∈ Ẽ_α` to any other, fixing `s`, if the `E_α`
have at least three elements. -/
theorem hzero_fix {α β γ : Fin 3} (hab : α ≠ β) (hac : α ≠ γ) (hbc : β ≠ γ)
    (h3 : ∀ δ, Nonempty (Fin 3 ↪ C.E δ)) {s : C.Et α} {z y : C.Et β}
    (hz : C.G.Adj z.val s.val) (hy : C.G.Adj y.val s.val) :
    ∃ g ∈ C.hzero, g z.val = y.val ∧ g s.val = s.val := by
  by_cases hne : z = y
  · exact ⟨1, one_mem _, congrArg Subtype.val hne, rfl⟩
  by_cases hm : ∃ m : C.Et γ, C.G.Adj m.val z.val ∧ C.G.Adj m.val y.val
  · obtain ⟨m, h1, h2⟩ := hm
    exact C.vsym_fix hab hac hbc hz hy hne h1 h2
  -- some `p ∈ Ẽ_β`, linked to `s`, differs from `z` and `y`
  obtain ⟨p, hps, hpz, hpy⟩ : ∃ p : C.Et β, C.G.Adj p.val s.val ∧ p ≠ z ∧ p ≠ y := by
    obtain ⟨r, hr⟩ := C.exists_reps (h3 β)
    have hq : ∀ i, ∃ q : C.Et β, C.G.Adj q.val s.val ∧ (q = r i ∨ q = C.sig (r i)) := fun i => by
      by_cases h : C.G.Adj (r i).val s.val
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, (C.flip hab s (r i)).2 h, Or.inr rfl⟩
    choose q hqs hqr using hq
    have hqne : ∀ {i j}, i ≠ j → q i ≠ q j := fun hij => C.reps_ne hr hqr hij
    by_contra H
    have H' : ∀ i, q i = z ∨ q i = y := fun i => by
      by_contra h
      rw [not_or] at h
      exact H ⟨q i, hqs i, h.1, h.2⟩
    rcases H' 0 with h0 | h0 <;> rcases H' 1 with h1 | h1 <;> rcases H' 2 with h2 | h2
    exacts [hqne (i := 0) (j := 1) (by decide) (h0.trans h1.symm),
      hqne (i := 0) (j := 1) (by decide) (h0.trans h1.symm),
      hqne (i := 0) (j := 2) (by decide) (h0.trans h2.symm),
      hqne (i := 1) (j := 2) (by decide) (h1.trans h2.symm),
      hqne (i := 1) (j := 2) (by decide) (h1.trans h2.symm),
      hqne (i := 0) (j := 2) (by decide) (h0.trans h2.symm),
      hqne (i := 0) (j := 1) (by decide) (h0.trans h1.symm),
      hqne (i := 0) (j := 1) (by decide) (h0.trans h1.symm)]
  -- and `p` has a common neighbour in `Ẽ_γ` with each of them
  have com : ∀ {z y : C.Et β}, C.G.Adj y.val s.val → p ≠ y →
      (¬ ∃ m : C.Et γ, C.G.Adj m.val z.val ∧ C.G.Adj m.val y.val) →
      ∃ m : C.Et γ, C.G.Adj m.val z.val ∧ C.G.Adj m.val p.val := by
    intro z y hy hpy hzy
    by_contra hzp
    obtain ⟨q, hsq, hpq⟩ := C.exists_third hab hac hbc s p hps.symm
    have hqz : ¬ C.G.Adj q.val z.val := fun h => hzp ⟨q, h, hpq.symm⟩
    have hqy : C.G.Adj q.val y.val := by
      by_contra h
      exact hzy ⟨C.sig q, (C.flip hbc z q).2 hqz, (C.flip hbc y q).2 h⟩
    exact hpy (Subtype.ext (C.eq_of_adj hsq hps.symm hpq.symm hy.symm hqy))
  obtain ⟨m, m1, m2⟩ := com hy hpy hm
  obtain ⟨n, n1, n2⟩ := com hz hpz fun ⟨m, h1, h2⟩ => hm ⟨m, h2, h1⟩
  obtain ⟨g, hg, g1, g2⟩ := C.vsym_fix hab hac hbc hz hps hpz.symm m1 m2
  obtain ⟨k, hk, k1, k2⟩ := C.vsym_fix hab hac hbc hps hy hpy n2 n1
  exact ⟨k * g, mul_mem hk hg, by change k (g z.val) = _; rw [g1, k1],
    by change k (g s.val) = _; rw [g2, k2]⟩

/-- **Page 110, Corollary, corrected**: `c ≥ 3`. If the sets `E_α` have at least three elements,
`𝓗°` is transitive on the set `Γ̃` of the upper triangles. On the page the standing hypothesis is
`c ≠ 1` only; for `c = 2` the statement fails (`page110_fails_c2`), and he adds « `c ≠ 1, 2` »
to the lemmas that follow (pp. 111, 113). -/
theorem page110 (h3 : ∀ δ, Nonempty (Fin 3 ↪ C.E δ)) (x y : C.UT) :
    ∃ g ∈ C.hzero, ∀ δ, g (x.val δ) = y.val δ := by
  obtain ⟨v₁, v₂, v₃, v₄, e⟩ := C.page113_cor (α := 0) (β := 1) (by decide) h3 (C.pr x 0)
    (C.pr y 0)
  set g := (C.vsym v₄ * C.vsym v₃) * (C.vsym v₂ * C.vsym v₁) with hgd
  have hg : g ∈ C.hzero := mul_mem (C.mul_mem_hzero v₃ v₄) (C.mul_mem_hzero v₁ v₂)
  change g (x.val 0) = y.val 0 at e
  have hz : g (x.val 1) ∉ Set.range C.t ∧ C.G.Adj (g (x.val 1)) (C.t 1) := by
    refine ⟨fun ⟨δ, hδ⟩ => (x.property.1 1).1 ⟨δ, ?_⟩, ?_⟩
    · rw [← hg.1 δ] at hδ
      exact g.injective hδ
    · rw [← hg.1 1]
      exact g.map_adj_iff.2 (x.property.1 1).2
  have hzs : C.G.Adj (g (x.val 1)) (y.val 0) := by
    rw [← e]
    exact g.map_adj_iff.2 (x.property.2 1 0 (by decide))
  obtain ⟨k, hk, k1, k0⟩ := C.hzero_fix (α := 0) (β := 1) (γ := 2) (by decide) (by decide)
    (by decide) h3 (s := C.pr y 0) (z := ⟨g (x.val 1), hz⟩) (y := C.pr y 1) hzs
    (y.property.2 1 0 (by decide))
  change k (g (x.val 1)) = y.val 1 at k1
  change k (y.val 0) = y.val 0 at k0
  have e0 : (k * g) (x.val 0) = y.val 0 := by
    change k (g (x.val 0)) = _
    rw [e, k0]
  have e1 : (k * g) (x.val 1) = y.val 1 := k1
  have h02 := (k * g).map_adj_iff.2 (x.property.2 0 2 (by decide))
  have h12 := (k * g).map_adj_iff.2 (x.property.2 1 2 (by decide))
  rw [e0] at h02
  rw [e1] at h12
  have e2 : (k * g) (x.val 2) = y.val 2 := C.eq_of_adj (y.property.2 0 1 (by decide)) h02 h12
    (y.property.2 0 2 (by decide)) (y.property.2 1 2 (by decide))
  refine ⟨k * g, mul_mem hk hg, fun δ => ?_⟩
  fin_cases δ
  exacts [e0, e1, e2]

end Config

/-! ## The hypotheses on the graphs of the folder; `c = 1` and `c = 2` -/

/-- Three neighbours of `a`, pairwise distinct and not linked, give three triangles at `a`. -/
theorem three_le_of {V : Type*} {G : SimpleGraph V} (h1 : Axiom1 G) {a x y z : V}
    (hx : G.Adj a x) (hy : G.Adj a y) (hz : G.Adj a z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (nxy : ¬ G.Adj x y) (nxz : ¬ G.Adj x z) (nyz : ¬ G.Adj y z) :
    3 ≤ (trianglesAt G a).encard := by
  obtain ⟨x', hx1, hx2⟩ := (h1 a x hx).exists
  obtain ⟨y', hy1, hy2⟩ := (h1 a y hy).exists
  obtain ⟨z', hz1, hz2⟩ := (h1 a z hz).exists
  have ne : ∀ {r r' s s' : V}, G.Adj a s → G.Adj r r' → r ≠ s → ¬ G.Adj r s →
      ({a, r, r'} : Set V) ≠ {a, s, s'} := by
    intro r r' s s' hs hr hrs nrs e
    have : s ∈ ({a, r, r'} : Set V) := e ▸ by simp
    rcases this with h | h | h
    exacts [hs.ne h.symm, hrs h.symm, nrs (h ▸ hr)]
  rw [← Set.encard_eq_three.2 ⟨{a, x, x'}, {a, y, y'}, {a, z, z'}, ne hy hx2 hxy nxy,
    ne hz hx2 hxz nxz, ne hz hy2 hyz nyz, rfl⟩]
  refine Set.encard_le_encard ?_
  rintro T (rfl | rfl | rfl)
  exacts [⟨_, _, hx, hx2, hx1, rfl⟩, ⟨_, _, hy, hy2, hy1, rfl⟩, ⟨_, _, hz, hz2, hz1, rfl⟩]

theorem duad_three_aux : ∀ a : Fin 15, ∃ x y z, (dadj a x = true ∧ dadj a y = true ∧
    dadj a z = true) ∧ (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ dadj x y = false ∧ dadj x z = false ∧
      dadj y z = false := by
  decide +kernel

/-- The duad graph (`c = 2`) has at least three triangles at every vertex: `page107` applies. -/
theorem duad_three (a : Fin 15) : 3 ≤ (trianglesAt duad a).encard := by
  obtain ⟨x, y, z, ⟨h1, h2, h3⟩, ⟨n1, n2, n3⟩, m1, m2, m3⟩ := duad_three_aux a
  exact three_le_of duad_axioms.1 h1 h2 h3 n1 n2 n3 (Bool.ne_true_of_eq_false m1)
    (Bool.ne_true_of_eq_false m2) (Bool.ne_true_of_eq_false m3)

theorem c27_three_aux : ∀ a : Fin 27, ∃ x y z, (Folder69Skew.mt a x = true ∧
    Folder69Skew.mt a y = true ∧ Folder69Skew.mt a z = true) ∧ (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      Folder69Skew.mt x y = false ∧ Folder69Skew.mt x z = false ∧
        Folder69Skew.mt y z = false := by
  decide +kernel

/-- The graph of the twenty-seven lines (`c = 4`) has at least three triangles at every vertex:
`page107` applies. -/
theorem c27_three (a : Fin 27) : 3 ≤ (trianglesAt Folder69.C a).encard := by
  obtain ⟨x, y, z, ⟨h1, h2, h3⟩, ⟨n1, n2, n3⟩, m1, m2, m3⟩ := c27_three_aux a
  have f : ∀ {u v}, Folder69Skew.mt u v = false → ¬ Folder69.C.Adj u v := fun h h' =>
    Bool.ne_true_of_eq_false h ((Folder69Skew.adj_iff _ _).1 h')
  exact three_le_of c27_axioms.1 ((Folder69Skew.adj_iff _ _).2 h1)
    ((Folder69Skew.adj_iff _ _).2 h2) ((Folder69Skew.adj_iff _ _).2 h3) n1 n2 n3 (f m1) (f m2)
    (f m3)

/-- The duad graph with the triangle `t₀ = {01, 23, 45}`. -/
def duadConfig : Config (Fin 15) where
  G := duad
  t := ![0, 9, 14]
  ht := by decide +kernel
  ax1 := duad_axioms.1
  ax2 := duad_axioms.2

/-- Four of the eight upper triangles of the duad graph over `{01, 23, 45}`: `{24, 05, 13}` and
its images by the vertical symmetries. -/
def upA : Finset (Finset (Fin 15)) := {{10, 4, 6}, {12, 8, 1}, {13, 3, 5}, {11, 7, 2}}

theorem up_stab : ∀ i : Fin 3, ∀ v w : Fin 15, dadj (duadConfig.t i) v = true → dadj v w = true →
    dadj (duadConfig.t i) w = true → v ≠ 0 → v ≠ 9 → v ≠ 14 →
      upA.image (fun S => S.image (symB dadj (duadConfig.t i) v w)) ⊆ upA := by
  decide +kernel

theorem up_vsym {γ : Fin 3} (w : duadConfig.Et γ) :
    ∀ S ∈ upA, S.image (duadConfig.vsym w) ∈ upA := by
  have hs := sym_eq_symB15 (cfg duadConfig.ax1 duadConfig.ax2 w.property.2.symm
    (duadConfig.adj_sig w) (duadConfig.apex_spec w).1) rfl
  have h := up_stab γ w.val (duadConfig.sig w).val w.property.2.symm (duadConfig.adj_sig w)
    (duadConfig.apex_spec w).1 (fun e => w.property.1 ⟨0, e.symm⟩)
    (fun e => w.property.1 ⟨1, e.symm⟩) (fun e => w.property.1 ⟨2, e.symm⟩)
  have e : ⇑(duadConfig.vsym w) = symB dadj (duadConfig.t γ) w.val (duadConfig.sig w).val := hs
  rw [e]
  exact fun S hS => h (Finset.mem_image_of_mem _ hS)

theorem evenVert_up {g : duadConfig.G ≃g duadConfig.G} (hg : g ∈ duadConfig.evenVert) :
    ∀ S : Finset (Fin 15), S.image g ∈ upA ↔ S ∈ upA := by
  have inv : ∀ {γ : Fin 3} (w : duadConfig.Et γ) (S : Finset (Fin 15)),
      (S.image (duadConfig.vsym w)).image (duadConfig.vsym w) = S := fun w S => by
    rw [Finset.image_image]
    refine (Finset.image_congr fun x _ => ?_).trans Finset.image_id
    exact (cfg duadConfig.ax1 duadConfig.ax2 w.property.2.symm (duadConfig.adj_sig w)
      (duadConfig.apex_spec w).1).sym_sym x
  have one : ∀ {γ : Fin 3} (w : duadConfig.Et γ) (S : Finset (Fin 15)),
      S.image (duadConfig.vsym w) ∈ upA ↔ S ∈ upA := fun w S =>
    ⟨fun h => by have := up_vsym w _ h; rwa [inv] at this, up_vsym w S⟩
  have mulim : ∀ (g k : duadConfig.G ≃g duadConfig.G) (S : Finset (Fin 15)),
      S.image ⇑(g * k) = (S.image k).image g := fun g k S => by
    rw [Finset.image_image]
    rfl
  have oneim : ∀ S : Finset (Fin 15), S.image ⇑(1 : duadConfig.G ≃g duadConfig.G) = S :=
    fun S => Finset.image_id
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨δ, ε, v, w, rfl⟩ := hx
    intro S
    rw [mulim, one, one]
  | one =>
    intro S
    rw [oneim]
  | mul x y _ _ hx hy =>
    intro S
    rw [mulim, hx, hy]
  | inv x _ hx =>
    intro S
    rw [← hx (S.image ⇑(x⁻¹)), ← mulim, mul_inv_cancel, oneim]

theorem up_xy : (∀ i : Fin 3, (![10, 4, 6] : Fin 3 → Fin 15) i ∉ ({0, 9, 14} : Finset (Fin 15)) ∧
    dadj ((![10, 4, 6] : Fin 3 → Fin 15) i) (duadConfig.t i) = true ∧
    (![13, 7, 1] : Fin 3 → Fin 15) i ∉ ({0, 9, 14} : Finset (Fin 15)) ∧
    dadj ((![13, 7, 1] : Fin 3 → Fin 15) i) (duadConfig.t i) = true) ∧
    ∀ i j : Fin 3, i ≠ j → dadj ((![10, 4, 6] : Fin 3 → Fin 15) i) ((![10, 4, 6] :
      Fin 3 → Fin 15) j) = true ∧ dadj ((![13, 7, 1] : Fin 3 → Fin 15) i) ((![13, 7, 1] :
        Fin 3 → Fin 15) j) = true := by
  decide +kernel

/-- **Page 110, Corollary, for `c = 2`.** On the duad graph with `t₀ = {01, 23, 45}` the group
`𝓗°` (even products of vertical symmetries, fixing `t₀` pointwise) is not transitive on the
upper triangles: four of the eight are stable under every vertical symmetry (`up_stab`), and no
element sends `{24, 05, 13}` to `{35, 14, 02}`. The statement of p. 110, under the standing
hypothesis `c ≠ 1` of pp. 107–108, is not struck (its second half is); `page110` proves it for
`c ≥ 3`. -/
@[montpellier "74, 110"]
theorem page110_fails_c2 : ∃ x y : duadConfig.UT, ¬ ∃ g ∈ duadConfig.hzero,
    ∀ δ, g (x.val δ) = y.val δ := by
  have off : ∀ x : Fin 15, x ∉ ({0, 9, 14} : Finset (Fin 15)) → x ∉ Set.range duadConfig.t := by
    rintro x hx ⟨i, rfl⟩
    fin_cases i
    exacts [hx (by decide), hx (by decide), hx (by decide)]
  refine ⟨⟨![10, 4, 6], fun i => ⟨off _ (up_xy.1 i).1, (up_xy.1 i).2.1⟩,
    fun i j h => (up_xy.2 i j h).1⟩, ⟨![13, 7, 1], fun i => ⟨off _ (up_xy.1 i).2.2.1,
      (up_xy.1 i).2.2.2⟩, fun i j h => (up_xy.2 i j h).2⟩, ?_⟩
  rintro ⟨g, hg, h⟩
  have h0 : g 10 = 13 := h 0
  have h1 : g 4 = 7 := h 1
  have h2 : g 6 = 1 := h 2
  have e := (evenVert_up hg.2 {10, 4, 6}).2 (by decide)
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, h0, h1, h2] at e
  exact absurd e (by decide)

/-- **Page 111, margin** (« c'est faux si `c = 1, 2` »). Lemma 1 fails for the pavé (`c = 1`) with
`t₀` a row and for the duad graph (`c = 2`) with `t₀ = {01, 23, 45}`: the first with `s = 3`,
`t = 6`, the second with `s = 24`, `t = 25`. -/
@[montpellier "74, 111"]
theorem page111_c1_c2 :
    (∃ s t : rookConfig.Et 0, ¬ ∃ (s₁ : rookConfig.Et 0) (u v : rookConfig.Et 1),
      rook.Adj u.val s.val ∧ rook.Adj u.val s₁.val ∧ rook.Adj v.val s₁.val ∧
        rook.Adj v.val t.val) ∧
    ∃ s t : duadConfig.Et 0, ¬ ∃ (s₁ : duadConfig.Et 0) (u v : duadConfig.Et 1),
      duad.Adj u.val s.val ∧ duad.Adj u.val s₁.val ∧ duad.Adj v.val s₁.val ∧
        duad.Adj v.val t.val := by
  have a9 : ∀ s₁ u v : Fin 9, s₁ ∉ ({0, 1, 2} : Finset (Fin 9)) → radj s₁ 0 = true →
      radj u 1 = true → radj v 1 = true → u ∉ ({0, 1, 2} : Finset (Fin 9)) →
      v ∉ ({0, 1, 2} : Finset (Fin 9)) →
      ¬ (radj u 3 = true ∧ radj u s₁ = true ∧ radj v s₁ = true ∧ radj v 6 = true) := by
    decide +kernel
  have a15 : ∀ s₁ u v : Fin 15, s₁ ∉ ({0, 9, 14} : Finset (Fin 15)) → dadj s₁ 0 = true →
      dadj u 9 = true → dadj v 9 = true → u ∉ ({0, 9, 14} : Finset (Fin 15)) →
      v ∉ ({0, 9, 14} : Finset (Fin 15)) →
      ¬ (dadj u 10 = true ∧ dadj u s₁ = true ∧ dadj v s₁ = true ∧ dadj v 11 = true) := by
    decide +kernel
  have o9 : ∀ x : Fin 9, x ∉ Set.range rookConfig.t ↔ x ∉ ({0, 1, 2} : Finset (Fin 9)) := by
    intro x
    rw [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_two]
    simp [rookConfig, eq_comm]
  have o15 : ∀ x : Fin 15, x ∉ Set.range duadConfig.t ↔ x ∉ ({0, 9, 14} : Finset (Fin 15)) := by
    intro x
    rw [Set.mem_range, Fin.exists_fin_succ, Fin.exists_fin_two]
    simp [duadConfig, eq_comm]
  have r3 : radj 3 0 = true := by decide
  have r6 : radj 6 0 = true := by decide
  have d10 : dadj 10 0 = true := by decide +kernel
  have d11 : dadj 11 0 = true := by decide +kernel
  refine ⟨⟨⟨3, (o9 3).2 (by decide), r3⟩, ⟨6, (o9 6).2 (by decide), r6⟩, ?_⟩,
    ⟨⟨10, (o15 10).2 (by decide), d10⟩,
      ⟨11, (o15 11).2 (by decide), d11⟩, ?_⟩⟩
  · rintro ⟨⟨s₁, h1, h2⟩, ⟨u, u1, u2⟩, ⟨v, v1, v2⟩, h⟩
    exact a9 s₁ u v ((o9 _).1 h1) h2 u2 v2 ((o9 _).1 u1) ((o9 _).1 v1) h
  · rintro ⟨⟨s₁, h1, h2⟩, ⟨u, u1, u2⟩, ⟨v, v1, v2⟩, h⟩
    exact a15 s₁ u v ((o15 _).1 h1) h2 u2 v2 ((o15 _).1 u1) ((o15 _).1 v1) h

end Grothendieck.Folder74
