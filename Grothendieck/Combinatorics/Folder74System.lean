/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder74Positions
public import Grothendieck.Combinatorics.Folder74Symmetries
import Grothendieck.Attr

/-!
# Folder 74: triangles as bijections, bitriangles of type III as transitive systems (pp. 56, 63)

The lines are labelled by the model of p. 52 (`Folder74.page52`): the line `x` is the pair
`pair52 x = (p, q)` of a nine-set `I = I₀ ⊔ I₁ ⊔ I₂` (`i ∈ I_{i / 3}`), with `p`, `q` in different
fibres. `Xm α` is the set of the pairs avoiding `I_α`, a pavé (`Xm_mem`). A triangle of `Xm 2`
is a bijection `I₀ → I₁`, of `Xm 0` a bijection `I₁ → I₂`, of `Xm 1` a bijection `I₀ → I₂`;
`sysSet u v w` is the set of the nine lines given by three bijections `u`, `v`, `w`.

## Main results

* `page63_system`: `sysSet u v w` is a pavé iff the system is transitive, `w = v ∘ u`.
* `page63_typeIII_sys`: a pavé meeting each `Xm α` in a triangle is of this form.
* `page56_triangles`: the triangles of `Xm α` are the graphs of the bijections `I_β → I_γ`.

Six of them meet `Xm α` in a given triangle (`Folder74Positions.page63_triangle`): `v` is free.

## Implementation notes

The permutations of `Fin 3` are listed as `pm`; the statements on `pm` are checked by the
kernel, comparing with the list `pv` of the 120 pavés.

## References

* A. Grothendieck, folder 74, pp. 52, 56, 63; modernised reading `transcripts/74/74.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder74System

open Function Folder69 Folder69Skew Folder74Lines Folder74Counts Folder74 Folder74Positions

/-- The pair of the model of p. 52 labelling the line `x`. -/
def pair52 (x : Fin 27) : ℕ × ℕ := s52.getD (f52 x).val (0, 0)

/-- The lines whose pair avoids the fibre `I_α`. -/
def Xm (α : Fin 3) : Finset (Fin 27) :=
  Finset.univ.filter fun x => (pair52 x).1 / 3 ≠ α.val ∧ (pair52 x).2 / 3 ≠ α.val

/-- The nine lines `(i, u i)`, `(j, v j)`, `(i, w i)` (`i ∈ I₀`, `j ∈ I₁`) of three bijections
`u : I₀ → I₁`, `v : I₁ → I₂`, `w : I₀ → I₂`. -/
def sysSet (u v w : Fin 3 → Fin 3) : Finset (Fin 27) :=
  Finset.univ.filter fun x =>
    let q := pair52 x
    (q.1 < 3 ∧ q.2 / 3 = 1 ∧ q.2 = 3 + (u (Fin.ofNat 3 q.1)).val) ∨
    (q.1 / 3 = 1 ∧ q.2 / 3 = 2 ∧ q.2 = 6 + (v (Fin.ofNat 3 q.1)).val) ∨
    (q.1 < 3 ∧ q.2 / 3 = 2 ∧ q.2 = 6 + (w (Fin.ofNat 3 q.1)).val)

/-- The six permutations of `Fin 3`. -/
def pm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

theorem pm_all : ∀ σ : Equiv.Perm (Fin 3), ∃ k, ∀ i, σ i = pm k i := by
  decide

theorem Xm_pv : ∀ α : Fin 3, ∃ j : Fin 120, ∀ x, x ∈ pv j ↔ x ∈ Xm α := by
  decide +kernel

theorem sys_yes : ∀ a b c : Fin 6, (∀ i, pm c i = pm b (pm a i)) →
    ∃ j : Fin 120, ∀ x, x ∈ pv j ↔ x ∈ sysSet (pm a) (pm b) (pm c) := by
  decide +kernel

theorem sys_no : ∀ a b c : Fin 6, ¬ (∀ i, pm c i = pm b (pm a i)) →
    ∀ j : Fin 120, ∃ x, ¬ (x ∈ pv j ↔ x ∈ sysSet (pm a) (pm b) (pm c)) := by
  decide +kernel

theorem sys_all : ∀ j : Fin 120, (∀ α, (pv j ∩ Xm α).card = 3 ∧
    ∀ x ∈ pv j ∩ Xm α, ∀ y ∈ pv j ∩ Xm α, x ≠ y → mt x y = true) →
    ∃ a b : Fin 6, ∀ x, x ∈ pv j ↔ x ∈ sysSet (pm a) (pm b) fun i => pm b (pm a i) := by
  decide +kernel

theorem mem_paves_iff {S : Finset (Fin 27)} : S ∈ paves ↔ ∃ j : Fin 120, ∀ x, x ∈ pv j ↔ x ∈ S := by
  rw [paves_eq, Finset.mem_image]
  exact ⟨fun ⟨j, _, e⟩ => ⟨j, fun x => by rw [e]⟩,
    fun ⟨j, e⟩ => ⟨j, Finset.mem_univ _, Finset.ext e⟩⟩

/-- The three `Xm α` are pavés, pairwise disjoint: the decomposition of p. 52. -/
theorem Xm_mem (α : Fin 3) : Xm α ∈ paves :=
  mem_paves_iff.2 (Xm_pv α)

/-- **Page 63.** Three bijections `u : I₀ → I₁`, `v : I₁ → I₂`, `w : I₀ → I₂`, that is a
triangle in each `Xm α`, form a bitriangle iff they form « un système transitif d'isomorphismes
entre les `I_α` »: `w = v ∘ u`. -/
@[montpellier "74, 63"]
theorem page63_system (u v w : Equiv.Perm (Fin 3)) :
    sysSet u v w ∈ paves ↔ ∀ i, w i = v (u i) := by
  obtain ⟨a, ha⟩ := pm_all u
  obtain ⟨b, hb⟩ := pm_all v
  obtain ⟨c, hc⟩ := pm_all w
  have e : sysSet u v w = sysSet (pm a) (pm b) (pm c) := by
    rw [show (u : Fin 3 → Fin 3) = pm a from funext ha, show (v : Fin 3 → Fin 3) = pm b from
      funext hb, show (w : Fin 3 → Fin 3) = pm c from funext hc]
  have e' : (∀ i, w i = v (u i)) ↔ ∀ i, pm c i = pm b (pm a i) := by
    simp only [ha, hb, hc]
  rw [e, e', mem_paves_iff]
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => sys_yes a b c h⟩
  by_contra h
  obtain ⟨x, hx⟩ := sys_no a b c h j
  exact hx (hj x)

/-- **Page 63.** Conversely, every bitriangle meeting each `Xm α` in a triangle (type III) is
given by a transitive system: `Y = sysSet u v (v ∘ u)`. -/
@[montpellier "74, 63"]
theorem page63_typeIII_sys {Y : Finset (Fin 27)} (hY : Y ∈ paves)
    (h : ∀ α, Y ∩ Xm α ∈ triangles) :
    ∃ u v : Equiv.Perm (Fin 3), Y = sysSet u v (u.trans v) := by
  obtain ⟨j, hj⟩ := mem_paves_iff.1 hY
  have hY' : Y = pv j := (Finset.ext hj).symm
  subst hY'
  obtain ⟨a, b, hab⟩ := sys_all j fun α => by
    obtain ⟨h3, h2⟩ := mem_triangles_iff.1 (h α)
    exact ⟨h3, fun x hx y hy hxy => (adj_iff x y).1 (h2 x hx y hy hxy)⟩
  have hp : ∀ k : Fin 6, Bijective (pm k) := by decide
  refine ⟨Equiv.ofBijective _ (hp a), Equiv.ofBijective _ (hp b), Finset.ext fun x => ?_⟩
  rw [hab x]
  rfl

/-! ## Page 56: the triangles of `X_α` are the bijections `I_β → I_γ` -/

/-- The fibres `β < γ` other than `α = k`. -/
def be : Fin 3 → ℕ := ![1, 0, 0]

/-- The fibres `β < γ` other than `α = k`. -/
def ga : Fin 3 → ℕ := ![2, 2, 1]

/-- The graph `{x_β, φ(x_β)}` of a bijection `φ : I_β → I_γ`, as lines of `Xm k`. -/
def graphT (k : Fin 3) (φ : Fin 3 → Fin 3) : Finset (Fin 27) :=
  Finset.univ.filter fun x =>
    let q := pair52 x
    q.1 / 3 = be k ∧ q.2 / 3 = ga k ∧ q.2 = 3 * ga k + (φ (Fin.ofNat 3 q.1)).val

set_option synthInstance.maxSize 1024 in
theorem tri_core : ∀ k, ∀ a ∈ Xm k, ∀ b ∈ Xm k, ∀ c ∈ Xm k,
    ({a, b, c} : Finset (Fin 27)).card = 3 →
    (∀ x ∈ ({a, b, c} : Finset (Fin 27)), ∀ y ∈ ({a, b, c} : Finset (Fin 27)), x ≠ y →
      mt x y = true) → ∃ m, ({a, b, c} : Finset (Fin 27)) = graphT k (pm m) := by
  decide +kernel

theorem graphT_tri : ∀ k m, (graphT k (pm m)).card = 3 ∧ graphT k (pm m) ⊆ Xm k ∧
    ∀ x ∈ graphT k (pm m), ∀ y ∈ graphT k (pm m), x ≠ y → mt x y = true := by
  decide +kernel

theorem graphT_inj : ∀ k m m', graphT k (pm m) = graphT k (pm m') → m = m' := by
  decide +kernel

/-- **Page 56, (15).** The triangles of `X_α` correspond to the bijections `φ : I_β → I_γ`
(`Λ = {α, β, γ}`), by `φ ↦ {x_β, φ(x_β)}`. -/
@[montpellier "74, 56"]
theorem page56_triangles (k : Fin 3) : Bijective fun φ : Equiv.Perm (Fin 3) =>
    (⟨graphT k φ, by
      obtain ⟨m, hm⟩ := pm_all φ
      rw [show (φ : Fin 3 → Fin 3) = pm m from funext hm]
      obtain ⟨h3, hs, ha⟩ := graphT_tri k m
      exact ⟨mem_triangles_iff.2 ⟨h3, fun x hx y hy hxy => (adj_iff x y).2 (ha x hx y hy hxy)⟩,
        hs⟩⟩ : {t // t ∈ triangles ∧ t ⊆ Xm k}) := by
  refine ⟨fun φ ψ e => ?_, fun t => ?_⟩
  · obtain ⟨m, hm⟩ := pm_all φ
    obtain ⟨m', hm'⟩ := pm_all ψ
    have e' := congrArg Subtype.val e
    simp only at e'
    rw [show (φ : Fin 3 → Fin 3) = pm m from funext hm,
      show (ψ : Fin 3 → Fin 3) = pm m' from funext hm'] at e'
    obtain rfl := graphT_inj k m m' e'
    exact Equiv.ext fun i => (hm i).trans (hm' i).symm
  · obtain ⟨t, ht, hs⟩ := t
    obtain ⟨h3, hadj⟩ := mem_triangles_iff.1 ht
    obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h3
    have mem : ∀ x ∈ ({a, b, c} : Finset (Fin 27)), x ∈ Xm k := fun x hx => hs hx
    obtain ⟨m, e⟩ := tri_core k a (mem a (Finset.mem_insert_self _ _))
      b (mem b (by simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]))
      c (mem c (by simp only [Finset.mem_insert, Finset.mem_singleton, or_true])) h3
      fun x hx y hy hxy => (adj_iff x y).1 (hadj x hx y hy hxy)
    have hp : ∀ k : Fin 6, Bijective (pm k) := by decide
    exact ⟨Equiv.ofBijective _ (hp m), Subtype.ext e.symm⟩

end Grothendieck.Folder74System
