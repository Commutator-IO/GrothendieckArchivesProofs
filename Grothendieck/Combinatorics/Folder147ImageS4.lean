/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder147DimensionOne
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Grothendieck.Attr

/-!
# Folder 147, page 57: the image of `Γ` in `𝔖₄`

For an MD-graph `G` of modular dimension `1` whose distinguished vertex `α₀` has genus `0` and total
weight `4`, the group `Γ = Aut(G)` acts on the four half-edges at `α₀`, homomorphism (72). P. 57
says that the image must be able to be any subgroup of `𝔖₄`, « sauf erreur ». It cannot be the
alternating group: if the image contains `𝔄₄`, it is `𝔖₄` (`range_starHom_eq_top`,
`range_starHom_ne_alternatingGroup`). The page puts no bound on the number of edges at this point,
and neither does the statement.

The proof is ours. The half-edges are divided into the classes obtained by cutting `G` at `α₀`
(`branch`). An automorphism whose action on the half-edges at `α₀` is of order `3` fixes one of
them, `d`, and, the other vertices being trivalent, a power of it of exponent `2 ^ N` fixes any
given half-edge of the branch of `d`; so this branch contains no other half-edge at `α₀`. If the
image contains `𝔄₄`, the four branches are therefore distinct, an automorphism carries any one to
any other, and one can exchange two branches and leave the two others in place.

The remark « sauf erreur » is the author's own; which of the other subgroups of `𝔖₄` occur is not
treated here (see `Folder147DimensionOne` for three of them).

## References

* A. Grothendieck, folder 147, p. 57, transcription `transcripts/147/batch-03.fr.tex` (the page was
  read on the facsimile).
-/

@[expose] public section

open Finset

namespace Grothendieck.Folder147

namespace WeightedGraph

variable {S H : Type*} (G : WeightedGraph S H)

/-- Two half-edges are in the same branch at `α₀` if one goes from one to the other by reversals
and by passing through vertices other than `α₀`. -/
def branch (α₀ : S) : Setoid H :=
  Relation.EqvGen.setoid fun h k => k = G.inv h ∨ G.origin h = G.origin k ∧ G.origin h ≠ α₀

variable {G} {α₀ : S}

theorem branch_inv (h : H) : G.branch α₀ h (G.inv h) := .rel _ _ (.inl rfl)

theorem branch_origin {h k : H} (e : G.origin h = G.origin k) (hh : G.origin h ≠ α₀) :
    G.branch α₀ h k := .rel _ _ (.inr ⟨e, hh⟩)

/-- An automorphism which fixes `α₀` respects the branches. -/
theorem branch_map {p : Equiv.Perm S × Equiv.Perm H} (hp : p ∈ G.autGroup) (hα : p.1 α₀ = α₀)
    {h k : H} (e : G.branch α₀ h k) : G.branch α₀ (p.2 h) (p.2 k) := by
  induction e with
  | rel h k e =>
    rcases e with rfl | ⟨e1, e2⟩
    · rw [← hp.2.1]
      exact branch_inv _
    · refine branch_origin (by rw [hp.1, hp.1, e1]) fun e3 => e2 ?_
      rw [hp.1] at e3
      exact p.1.injective (e3.trans hα.symm)
  | refl h => exact .refl _
  | symm h k _ ih => exact ih.symm
  | trans h k l _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

variable [Fintype H] [DecidableEq S]

/-- At a trivalent vertex, the square of an automorphism which fixes one half-edge fixes the two
others. -/
theorem sq_fixes {p : Equiv.Perm S × Equiv.Perm H} (hp : p ∈ G.autGroup) {h k : H}
    (e : G.origin h = G.origin k) (h3 : G.valence (G.origin h) = 3) (hh : p.2 h = h) :
    p.2 (p.2 k) = k := by
  classical
  have h1 : ∀ l, G.origin l = G.origin h → G.origin (p.2 l) = G.origin h := fun l hl => by
    rw [hp.1, hl, ← hp.1, hh]
  obtain ⟨x, y, z, -, -, -, h2⟩ := card_eq_three.1 h3
  have h4 : ∀ l, G.origin l = G.origin h ↔ l = x ∨ l = y ∨ l = z := fun l => by
    simpa using Finset.ext_iff.1 h2 l
  have hk := h1 k e.symm
  have hk' := h1 _ hk
  by_contra hne
  have a1 : p.2 k ≠ k := fun c => hne (by rw [c, c])
  have a2 : p.2 (p.2 k) ≠ p.2 k := fun c => a1 (p.2.injective c)
  have b1 : k ≠ h := fun c => a1 (by rw [c, hh])
  have b2 : p.2 k ≠ h := fun c => b1 (p.2.injective (c.trans hh.symm))
  have b3 : p.2 (p.2 k) ≠ h := fun c => b2 (p.2.injective (c.trans hh.symm))
  have h5 : ({h, k, p.2 k, p.2 (p.2 k)} : Finset H).card = 4 := by
    rw [card_insert_of_notMem, card_eq_three.2 ⟨_, _, _, a1.symm, Ne.symm hne, a2.symm, rfl⟩]
    simp [b1.symm, b2.symm, b3.symm]
  have h6 : ({h, k, p.2 k, p.2 (p.2 k)} : Finset H) ⊆
      univ.filter fun l => G.origin l = G.origin h := by
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [*]
  have h7 := card_le_card h6
  rw [h5] at h7
  change 4 ≤ G.valence (G.origin h) at h7
  lia

/-- If the vertices other than `α₀` are trivalent, a power of exponent `2 ^ N` of an automorphism
which fixes a half-edge `d` fixes a given half-edge of the branch of `d`. -/
theorem exists_pow_fixes (h3 : ∀ β, β ≠ α₀ → G.valence β = 3)
    {p : Equiv.Perm S × Equiv.Perm H} (hp : p ∈ G.autGroup) {h k : H} (e : G.branch α₀ h k) :
    (∃ N, (p ^ 2 ^ N).2 h = h) ↔ ∃ N, (p ^ 2 ^ N).2 k = k := by
  have key : ∀ {h k : H}, G.origin h = G.origin k → G.origin h ≠ α₀ →
      (∃ N, (p ^ 2 ^ N).2 h = h) → ∃ N, (p ^ 2 ^ N).2 k = k := by
    rintro h k e1 e2 ⟨N, hN⟩
    refine ⟨N + 1, ?_⟩
    rw [pow_succ, pow_mul, pow_two]
    exact sq_fixes (G.autGroup.pow_mem hp _) e1 (h3 _ e2) hN
  induction e with
  | rel h k e =>
    rcases e with rfl | ⟨e1, e2⟩
    · refine exists_congr fun N => ?_
      rw [← (G.autGroup.pow_mem hp _).2.1, inv_inj]
    · exact ⟨key e1 e2, key e1.symm (e1 ▸ e2)⟩
  | refl h => rfl
  | symm h k _ ih => exact ih.symm
  | trans h k l _ _ ih1 ih2 => exact ih1.trans ih2

omit [Fintype H] [DecidableEq S] in
/-- A permutation of order `3` moves a point which one of its powers of exponent `2 ^ N` fixes only
if it fixes it. -/
theorem fixes_of_pow {T : Type*} {c : Equiv.Perm T} (hc : c ^ 3 = 1) {N : ℕ} {t : T}
    (h : (c ^ 2 ^ N) t = t) : c t = t := by
  have h1 : ∀ m : ℕ, (c ^ (3 * m)) = 1 := fun m => by rw [pow_mul, hc, one_pow]
  have h2 : (2 ^ N) % 3 = 1 ∨ (2 ^ N) % 3 = 2 := by
    clear h
    induction N with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      lia
  rcases h2 with h2 | h2
  · rwa [← Nat.div_add_mod (2 ^ N) 3, h2, pow_add, h1, one_mul, pow_one] at h
  · rw [← Nat.div_add_mod (2 ^ N) 3, h2, pow_add, h1, one_mul] at h
    calc c t = c ((c ^ 2) t) := by rw [h]
      _ = (c ^ 3) t := by rw [pow_succ' c 2]; rfl
      _ = t := by rw [hc]; rfl

omit [Fintype H] [DecidableEq S] in
/-- Two half-edges at `α₀` exchanged by an automorphism, whose branches contain no other half-edge
at `α₀`, are exchanged by an automorphism which fixes the other half-edges at `α₀`. -/
theorem exists_swap (hS : Function.Surjective G.origin)
    (hα : ∀ p ∈ G.autGroup, p.1 α₀ = α₀) {a b : H} (ha : G.origin a = α₀) (hb : G.origin b = α₀)
    (hab : a ≠ b)
    (h1 : ∀ d e, G.origin d = α₀ → G.origin e = α₀ → G.branch α₀ d e → d = e)
    {p : Equiv.Perm S × Equiv.Perm H} (hp : p ∈ G.autGroup) (hpa : p.2 a = b) :
    ∃ q ∈ G.autGroup, q.2 a = b ∧ q.2 b = a ∧ ∀ h, G.origin h = α₀ → h ≠ a → h ≠ b → q.2 h = h := by
  classical
  have hp' := G.autGroup.inv_mem hp
  have hpb : p.2⁻¹ b = a := by rw [← hpa]; exact p.2.symm_apply_apply a
  have hnab : ∀ h, G.branch α₀ a h → ¬G.branch α₀ b h := fun h e e' =>
    hab (h1 a b ha hb (e.trans _ _ _ e'.symm))
  have m1 : ∀ h, G.branch α₀ a h → G.branch α₀ b (p.2 h) := fun h e => by
    have := branch_map hp (hα p hp) e
    rwa [hpa] at this
  have m2 : ∀ h, G.branch α₀ b h → G.branch α₀ a (p.2⁻¹ h) := fun h e => by
    have := branch_map hp' (hα _ hp') e
    change G.branch α₀ (p.2⁻¹ b) (p.2⁻¹ h) at this
    rwa [hpb] at this
  let f : H → H := fun h => if G.branch α₀ a h then p.2 h else
    if G.branch α₀ b h then p.2⁻¹ h else h
  have fa : ∀ h, G.branch α₀ a h → f h = p.2 h := fun h e => ite_eq_left e
  have fb : ∀ h, G.branch α₀ b h → f h = p.2⁻¹ h := fun h e =>
    (ite_eq_right fun e' => hnab h e' e).trans (ite_eq_left e)
  have fc : ∀ h, ¬G.branch α₀ a h → ¬G.branch α₀ b h → f h = h := fun h e e' =>
    (ite_eq_right e).trans (ite_eq_right e')
  have hf : Function.Involutive f := fun h => by
    by_cases e : G.branch α₀ a h
    · rw [fa h e, fb _ (m1 h e)]
      exact p.2.symm_apply_apply h
    by_cases e' : G.branch α₀ b h
    · rw [fb h e', fa _ (m2 h e')]
      exact p.2.apply_symm_apply h
    · rw [fc h e e', fc h e e']
  have hinv : ∀ h, G.inv (f h) = f (G.inv h) := fun h => by
    have t : ∀ d, G.branch α₀ d h ↔ G.branch α₀ d (G.inv h) := fun d =>
      ⟨fun e => e.trans _ _ _ (branch_inv h), fun e => e.trans _ _ _ (branch_inv h).symm⟩
    by_cases e : G.branch α₀ a h
    · rw [fa h e, fa _ ((t a).1 e)]
      exact hp.2.1 h
    by_cases e' : G.branch α₀ b h
    · rw [fb h e', fb _ ((t b).1 e')]
      exact hp'.2.1 h
    · rw [fc h e e', fc _ (fun c => e ((t a).2 c)) fun c => e' ((t b).2 c)]
  have hfa : f a = b := by rw [fa a (.refl _), hpa]
  have hfb : f b = a := by rw [fb b (.refl _), hpb]
  have hfc : ∀ h, G.origin h = α₀ → h ≠ a → h ≠ b → f h = h := fun h hh n1 n2 =>
    fc h (fun c => n1 (h1 a h ha hh c).symm) fun c => n2 (h1 b h hb hh c).symm
  have hor : ∀ h k, G.origin h = G.origin k → G.origin (f h) = G.origin (f k) := fun h k e => by
    by_cases hh : G.origin h = α₀
    · have t : ∀ h, G.origin h = α₀ → G.origin (f h) = α₀ := fun h hh => by
        by_cases n1 : h = a
        · rw [n1, hfa, hb]
        by_cases n2 : h = b
        · rw [n2, hfb, ha]
        · rw [hfc h hh n1 n2, hh]
      rw [t h hh, t k (e ▸ hh)]
    · have t : ∀ d, G.branch α₀ d h ↔ G.branch α₀ d k := fun d =>
        ⟨fun c => c.trans _ _ _ (branch_origin e hh), fun c =>
          c.trans _ _ _ (branch_origin e hh).symm⟩
      by_cases c : G.branch α₀ a h
      · rw [fa h c, fa _ ((t a).1 c), hp.1, hp.1, e]
      by_cases c' : G.branch α₀ b h
      · rw [fb h c', fb _ ((t b).1 c')]
        exact (hp'.1 h).trans ((congrArg _ e).trans (hp'.1 k).symm)
      · rw [fc h c c', fc _ (fun d => c ((t a).2 d)) fun d => c' ((t b).2 d), e]
  have hgen : ∀ h, G.genus (G.origin (f h)) = G.genus (G.origin h) := fun h => by
    by_cases e : G.branch α₀ a h
    · rw [fa h e, hp.1, hp.2.2]
    by_cases e' : G.branch α₀ b h
    · rw [fb h e']
      exact (congrArg G.genus (hp'.1 h)).trans (hp'.2.2 _)
    · rw [fc h e e']
  choose s hs using hS
  let v : S → S := fun β => G.origin (f (s β))
  have hv : ∀ h, v (G.origin h) = G.origin (f h) := fun h => hor _ _ (hs _)
  have hv' : Function.Involutive v := fun β => by
    change v (G.origin (f (s β))) = β
    rw [hv, hf, hs]
  refine ⟨(hv'.toPerm, hf.toPerm), ⟨fun h => (hv h).symm, hinv, fun β => ?_⟩, hfa, hfb, hfc⟩
  change G.genus (G.origin (f (s β))) = _
  rw [hgen, hs]

/-- P. 57: in a graph whose vertices other than `α₀` are trivalent, `α₀` having four half-edges, an
image of `Γ` in `𝔖₄` which contains `𝔄₄` is `𝔖₄`. Ours. -/
theorem range_starHom_eq_top (h4 : G.valence α₀ = 4) (h3 : ∀ β, β ≠ α₀ → G.valence β = 3)
    (hα : ∀ p ∈ G.autGroup, p.1 α₀ = α₀) [DecidableEq H]
    (h : alternatingGroup {h // G.origin h = α₀} ≤ (G.starHom hα).range) :
    (G.starHom hα).range = ⊤ := by
  have hcard : Fintype.card {h // G.origin h = α₀} = 4 := by
    rw [Fintype.card_subtype]
    exact h4
  let ε := Fintype.equivFinOfCardEq hcard
  have hS : Function.Surjective G.origin := fun β => by
    have : 0 < G.valence β := by
      by_cases hβ : β = α₀
      · rw [hβ, h4]
        norm_num
      · rw [h3 β hβ]
        norm_num
    obtain ⟨k, hk⟩ := card_pos.1 this
    exact ⟨k, (mem_filter.1 hk).2⟩
  have key : ∀ c : Equiv.Perm (Fin 4), Equiv.Perm.sign c = 1 →
      ∃ p : G.autGroup, G.starHom hα p = ε.symm.permCongr c := fun c hc =>
    h (by rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr, hc])
  have h1 : ∀ d e, G.origin d = α₀ → G.origin e = α₀ → G.branch α₀ d e → d = e := by
    intro d e hd he hde
    by_contra hne
    obtain ⟨c, c1, c2, c3, c4⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ c : Equiv.Perm (Fin 4),
      Equiv.Perm.sign c = 1 ∧ c ^ 3 = 1 ∧ c i = i ∧ c j ≠ j) (ε ⟨d, hd⟩) (ε ⟨e, he⟩)
      fun c => hne (congrArg Subtype.val (ε.injective c))
    obtain ⟨p, hp⟩ := key c c1
    have hp3 : G.starHom hα p ^ 3 = 1 := by
      rw [hp]
      ext1 t
      have := DFunLike.congr_fun c2 (ε t)
      simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.permCongr_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.Perm.one_apply] at this ⊢
      rw [this, Equiv.symm_apply_apply]
    have hd' : p.val.2 d = d := by
      have := congrArg Subtype.val (DFunLike.congr_fun hp ⟨d, hd⟩)
      rw [Equiv.permCongr_apply, Equiv.symm_symm, c3, Equiv.symm_apply_apply] at this
      exact this
    obtain ⟨N, hN⟩ := (exists_pow_fixes h3 p.property hde).1 ⟨0, by simpa using hd'⟩
    have := fixes_of_pow hp3 (N := N) (t := ⟨e, he⟩) (by
      rw [← map_pow]
      exact Subtype.ext hN)
    rw [hp, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.symm_apply_eq] at this
    exact c4 this
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro _ ⟨a, b, hab, rfl⟩
  obtain ⟨c, c1, c2⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ c : Equiv.Perm (Fin 4),
      Equiv.Perm.sign c = 1 ∧ c i = j) (ε a) (ε b) fun c => hab (ε.injective c)
  obtain ⟨p, hp⟩ := key c c1
  have hpa : p.val.2 a = b := by
    have := congrArg Subtype.val (DFunLike.congr_fun hp a)
    rw [Equiv.permCongr_apply, Equiv.symm_symm, c2, Equiv.symm_apply_apply] at this
    exact this
  obtain ⟨q, hq, q1, q2, q3⟩ := exists_swap hS hα a.property b.property
    (fun c => hab (Subtype.ext c)) h1 p.property hpa
  refine ⟨⟨q, hq⟩, Equiv.ext fun t => ?_⟩
  by_cases t1 : t = a
  · rw [t1, Equiv.swap_apply_left]
    exact Subtype.ext q1
  by_cases t2 : t = b
  · rw [t2, Equiv.swap_apply_right]
    exact Subtype.ext q2
  · rw [Equiv.swap_apply_of_ne_of_ne t1 t2]
    exact Subtype.ext (q3 t t.property (fun c => t1 (Subtype.ext c)) fun c => t2 (Subtype.ext c))

/-- P. 57, « sauf erreur »: in modular dimension `1`, when `α₀` has genus `0` and total weight `4`,
the image of (72) is not the alternating group `𝔄₄`. So it is not any subgroup of `𝔖₄`. The graph
need not be connected. -/
@[montpellier "147, 57"]
theorem range_starHom_ne_alternatingGroup [Fintype S] [DecidableEq H] (hG : G.Stable)
    (hdim : G.modularDim = 1) (h4 : G.valence α₀ = 4) (hα : ∀ p ∈ G.autGroup, p.1 α₀ = α₀) :
    (G.starHom hα).range ≠ alternatingGroup {h // G.origin h = α₀} := by
  intro h
  have h3 : ∀ β, β ≠ α₀ → G.valence β = 3 := by
    obtain ⟨α₁, -, h2⟩ := hG.modularDim_eq_one_iff.1 hdim
    have : α₀ = α₁ := by
      by_contra hne
      have := (h2 α₀ hne).2
      lia
    rw [this]
    exact fun β hβ => (h2 β hβ).2
  have hcard : Fintype.card {h // G.origin h = α₀} = 4 := by
    rw [Fintype.card_subtype]
    exact h4
  have : Nontrivial {h // G.origin h = α₀} := Fintype.one_lt_card_iff_nontrivial.1 (by lia)
  have h5 := alternatingGroup.index_eq_two (α := {h // G.origin h = α₀})
  rw [← h, range_starHom_eq_top h4 h3 hα h.ge, Subgroup.index_top] at h5
  lia

end WeightedGraph

end Grothendieck.Folder147
