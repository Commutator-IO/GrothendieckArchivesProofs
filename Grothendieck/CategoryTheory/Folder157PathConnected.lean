/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157PathCategory
public import Mathlib.CategoryTheory.IsConnected
import Grothendieck.Attr

/-!
# Folder 157-2, chapter V: the connectedness Lemma of p. 18

Issue #414. Pages are our numbering of folder 157-2 (Montpellier PDF page − 1), checked on
the facsimile.

The Lemme of p. 18 says that the full subcategory of `Hom(Φ_k, Φ_l)` formed by the functors
sending source to source and target to target is connected. A margin note says that the
functors are tacitly taken increasing on the vertices (for the order of their numbering), and
that `Hom_cr` should be written in the statements, the connectedness lemma included. We prove
that version (`srcTgtHom_isConnected`).

Pp. 19–22 code such a functor by the set `E` of the arrows of `Φ_k` it contracts. We code it by
the integers it takes on the vertices: a function `g` on a segment `[a, b]` of `ℤ`, increasing by
`0` or `1` at each arrow, and increasing by `1` at the arrow `j → j + 1` only if `g j ≡ j`
mod `2` (`Adm`); the contracted arrows are those where `g` is constant.

* **Lemme 1** (p. 21): two such functors with the same contracted arrows up to the `j`-th one
  agree on the vertices up to its target (`lemma1`), and dually (`lemma1_dual`).
* **Lemme 2** (p. 21–22): moving an even segment `I = [r, s]` of `E` one step to the left, with
  `r` not the first arrow and `r - 1 ∉ E`, gives an admissible `E'` and a morphism between the
  two functors, in one direction or the other (`lemma2`). **Cor.** (p. 22): the same for a move
  to the right, `s` not the last arrow and `s + 1 ∉ E` (`lemma2_cor`).
* The page concludes by pushing the components of `E` to a normal form. We argue by induction on
  the length of the segment instead, splitting on the first arrow, and use the move of the
  Cor. to join the two cases (`adm_connected`).

In our numbering an arrow is named by its source vertex `j` (the arrow `j → j + 1`, or `j + 1 → j`);
the page numbers the arrows of `Φ_k` from `1` to `2k`, so its arrow `u_i` is our `i - k - 1`.
-/

@[expose] public section

namespace Grothendieck.Folder157

namespace Phi

open CategoryTheory

/-! ### Admissible functions -/

/-- `g` gives a functor from the segment `[a, b]` of `Φ` to `Φ`, increasing on the vertices,
with `g a = c` and `g b = d`: at each arrow it stays constant (the arrow is contracted) or goes
up by `1`, the latter only when `g j ≡ j` mod `2`. -/
def Adm (a b c d : ℤ) (g : ℤ → ℤ) : Prop :=
  g a = c ∧ g b = d ∧ ∀ j, a ≤ j → j < b →
    g (j + 1) = g j ∨ (g (j + 1) = g j + 1 ∧ (g j - j) % 2 = 0)

/-- The order of `Φ`, vertex by vertex on `[a, b]`: `g j ≤ h j` in `Φ`. -/
def LeOn (a b : ℤ) (g h : ℤ → ℤ) : Prop :=
  ∀ j, a ≤ j → j ≤ b → h j = g j ∨ (g j % 2 = 0 ∧ (h j = g j + 1 ∨ h j = g j - 1))

/-- Two admissible functions with a morphism between them. -/
def Link (a b c d : ℤ) (g h : ℤ → ℤ) : Prop :=
  Adm a b c d g ∧ Adm a b c d h ∧ (LeOn a b g h ∨ LeOn a b h g)

variable {a b c d : ℤ} {g h : ℤ → ℤ}

lemma Adm.mono (hg : Adm a b c d g) {i j : ℤ} (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) :
    g i ≤ g j := by
  have key : ∀ t : ℕ, i + t ≤ b → g i ≤ g (i + t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hg.2.2 (i + t) (by omega) (by omega)
      rw [show i + ((t + 1 : ℕ) : ℤ) = i + t + 1 by push_cast; omega]
      omega
  have := key (j - i).toNat (by omega)
  rwa [show i + ((j - i).toNat : ℤ) = j by omega] at this

lemma Adm.range (hg : Adm a b c d g) {j : ℤ} (hj : a ≤ j) (hj' : j ≤ b) : c ≤ g j ∧ g j ≤ d := by
  have h1 := hg.mono le_rfl hj hj'
  have h2 := hg.mono hj hj' le_rfl
  rw [hg.1] at h1
  rw [hg.2.1] at h2
  exact ⟨h1, h2⟩

/-! ### Lemme 1 (p. 21) -/

/-- **Lemme 1** (p. 21): two admissible functions with the same source value and the same
contracted arrows before `j` agree on the vertices up to `j`. -/
@[montpellier "157-2, 21"]
theorem lemma1 {d' : ℤ} {g' : ℤ → ℤ} (hg : Adm a b c d g) (hg' : Adm a b c d' g')
    {j : ℤ} (hj : j ≤ b)
    (hE : ∀ i, a ≤ i → i < j → (g (i + 1) = g i ↔ g' (i + 1) = g' i)) :
    ∀ i, a ≤ i → i ≤ j → g i = g' i := by
  intro i hi hij
  have key : ∀ t : ℕ, a + t ≤ j → g (a + t) = g' (a + t) := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.cast_zero, add_zero]; rw [hg.1, hg'.1]
    | succ t ih =>
      intro ht
      have h0 := ih (by omega)
      have s := hg.2.2 (a + t) (by omega) (by omega)
      have s' := hg'.2.2 (a + t) (by omega) (by omega)
      have e := hE (a + t) (by omega) (by omega)
      rw [show a + ((t + 1 : ℕ) : ℤ) = a + t + 1 by push_cast; omega]
      by_cases h1 : g (a + t + 1) = g (a + t)
      · have := e.1 h1
        omega
      · have : ¬ g' (a + t + 1) = g' (a + t) := fun h => h1 (e.2 h)
        omega
  have := key (i - a).toNat (by omega)
  rwa [show a + ((i - a).toNat : ℤ) = i by omega] at this

/-- **Lemme 1** (p. 21), dual: the same target value and the same contracted arrows from `j`
on give the same values on the vertices from `j` on. -/
@[montpellier "157-2, 21"]
theorem lemma1_dual {c' : ℤ} {g' : ℤ → ℤ} (hg : Adm a b c d g) (hg' : Adm a b c' d g')
    {j : ℤ} (hj : a ≤ j)
    (hE : ∀ i, j ≤ i → i < b → (g (i + 1) = g i ↔ g' (i + 1) = g' i)) :
    ∀ i, j ≤ i → i ≤ b → g i = g' i := by
  intro i hi hib
  have key : ∀ t : ℕ, j ≤ b - t → g (b - t) = g' (b - t) := by
    intro t
    induction t with
    | zero => intro _; simp only [Nat.cast_zero, sub_zero]; rw [hg.2.1, hg'.2.1]
    | succ t ih =>
      intro ht
      have h0 := ih (by omega)
      have s := hg.2.2 (b - t - 1) (by omega) (by omega)
      have s' := hg'.2.2 (b - t - 1) (by omega) (by omega)
      have e := hE (b - t - 1) (by omega) (by omega)
      rw [show b - t - 1 + 1 = b - t by omega] at s s' e
      rw [show b - ((t + 1 : ℕ) : ℤ) = b - t - 1 by push_cast; omega]
      by_cases h1 : g (b - t) = g (b - t - 1)
      · have := e.1 h1
        omega
      · have : ¬ g' (b - t) = g' (b - t - 1) := fun h => h1 (e.2 h)
        omega
  have := key (b - i).toNat (by omega)
  rwa [show b - ((b - i).toNat : ℤ) = i by omega] at this

/-! ### Lemme 2 and its corollary (pp. 21–22) -/

/-- **Lemme 2** (pp. 21–22). The arrows `r, …, s` are contracted (`I = [r, s] ⊆ E`, of even
cardinality), `r` is not the first arrow and `r - 1` is not contracted. Moving `I` one step to
the left, `E' = (E ∖ {s}) ∪ {r - 1}`, lowers `g` by `1` on the vertices `r, …, s`; the result is
admissible and there is a morphism between the two functors. -/
@[montpellier "157-2, 22"]
theorem lemma2 (hg : Adm a b c d g) {r s : ℤ} (hr : a < r) (hrs : r ≤ s) (hs : s < b)
    (hI : ∀ j, r ≤ j → j ≤ s → g (j + 1) = g j) (hodd : (s - r) % 2 = 1)
    (hr1 : g r ≠ g (r - 1)) :
    Link a b c d g (fun j => if r ≤ j ∧ j ≤ s then g j - 1 else g j) := by
  have st := hg.2.2 (r - 1) (by omega) (by omega)
  rw [show r - 1 + 1 = r by omega] at st
  have hv : ∀ j, r ≤ j → j ≤ s + 1 → g j = g r := by
    intro j hj hj'
    have key : ∀ t : ℕ, r + t ≤ s + 1 → g (r + t) = g r := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [show r + ((t + 1 : ℕ) : ℤ) = r + t + 1 by push_cast; omega,
          hI (r + t) (by omega) (by omega)]
        exact ih (by omega)
    have := key (j - r).toNat (by omega)
    rwa [show r + ((j - r).toNat : ℤ) = j by omega] at this
  have hvr := hv (s + 1) (by omega) le_rfl
  have hst : g r = g (r - 1) + 1 ∧ (g (r - 1) - (r - 1)) % 2 = 0 := by
    rcases st with st | st
    · exact absurd st hr1
    · exact st
  generalize hT : (fun j => if r ≤ j ∧ j ≤ s then g j - 1 else g j) = T
  have tin : ∀ j, r ≤ j → j ≤ s → T j = g j - 1 := fun j h1 h2 => by
    rw [← hT]; exact ite_eq_left ⟨h1, h2⟩
  have tout : ∀ j, ¬ (r ≤ j ∧ j ≤ s) → T j = g j := fun j h => by
    rw [← hT]; exact ite_eq_right h
  refine ⟨hg, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [tout a (by omega)]; exact hg.1
  · rw [tout b (by omega)]; exact hg.2.1
  · intro j hj hjb
    have sj := hg.2.2 j hj hjb
    by_cases h2 : r ≤ j ∧ j ≤ s
    · rw [tin j h2.1 h2.2]
      by_cases h1 : j + 1 ≤ s
      · rw [tin (j + 1) (by omega) h1]
        have := hI j h2.1 h2.2
        omega
      · have e : j = s := by omega
        subst e
        rw [tout (j + 1) (by omega)]
        have := hI j h2.1 le_rfl
        have := hv j h2.1 (by omega)
        right
        constructor <;> omega
    · rw [tout j h2]
      by_cases h1 : r ≤ j + 1 ∧ j + 1 ≤ s
      · rw [tin (j + 1) h1.1 h1.2]
        have e : j = r - 1 := by omega
        subst e
        rw [show r - 1 + 1 = r by omega] at *
        omega
      · rw [tout (j + 1) h1]
        exact sj
  · by_cases hp : g (r - 1) % 2 = 0
    · right
      intro j hj hjb
      by_cases h2 : r ≤ j ∧ j ≤ s
      · rw [tin j h2.1 h2.2]
        have := hv j h2.1 (by omega)
        right
        exact ⟨by omega, Or.inl (by omega)⟩
      · rw [tout j h2]
        exact Or.inl rfl
    · left
      intro j hj hjb
      by_cases h2 : r ≤ j ∧ j ≤ s
      · rw [tin j h2.1 h2.2]
        have := hv j h2.1 (by omega)
        right
        exact ⟨by omega, Or.inr rfl⟩
      · rw [tout j h2]
        exact Or.inl rfl

/-- **Cor.** of Lemme 2 (p. 22): moving an even segment `I = [r, s] ⊆ E` one step to the right,
`s` not the last arrow and `s + 1 ∉ E`, raises `g` by `1` on the vertices `r + 1, …, s + 1`; the
result is admissible and there is a morphism between the two functors. -/
@[montpellier "157-2, 22"]
theorem lemma2_cor (hg : Adm a b c d g) {r s : ℤ} (hr : a ≤ r) (hrs : r ≤ s) (hs : s + 1 < b)
    (hI : ∀ j, r ≤ j → j ≤ s → g (j + 1) = g j) (hodd : (s - r) % 2 = 1)
    (hs1 : g (s + 2) ≠ g (s + 1)) :
    Link a b c d g (fun j => if r + 1 ≤ j ∧ j ≤ s + 1 then g j + 1 else g j) := by
  have st := hg.2.2 (s + 1) (by omega) (by omega)
  rw [show s + 1 + 1 = s + 2 by omega] at st
  have hv : ∀ j, r ≤ j → j ≤ s + 1 → g j = g r := by
    intro j hj hj'
    have key : ∀ t : ℕ, r + t ≤ s + 1 → g (r + t) = g r := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [show r + ((t + 1 : ℕ) : ℤ) = r + t + 1 by push_cast; omega,
          hI (r + t) (by omega) (by omega)]
        exact ih (by omega)
    have := key (j - r).toNat (by omega)
    rwa [show r + ((j - r).toNat : ℤ) = j by omega] at this
  have hvs := hv (s + 1) (by omega) le_rfl
  have hst : g (s + 2) = g (s + 1) + 1 ∧ (g (s + 1) - (s + 1)) % 2 = 0 := by
    rcases st with st | st
    · exact absurd st hs1
    · exact st
  generalize hT : (fun j => if r + 1 ≤ j ∧ j ≤ s + 1 then g j + 1 else g j) = T
  have tin : ∀ j, r + 1 ≤ j → j ≤ s + 1 → T j = g j + 1 := fun j h1 h2 => by
    rw [← hT]; exact ite_eq_left ⟨h1, h2⟩
  have tout : ∀ j, ¬ (r + 1 ≤ j ∧ j ≤ s + 1) → T j = g j := fun j h => by
    rw [← hT]; exact ite_eq_right h
  refine ⟨hg, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [tout a (by omega)]; exact hg.1
  · rw [tout b (by omega)]; exact hg.2.1
  · intro j hj hjb
    have sj := hg.2.2 j hj hjb
    by_cases h2 : r + 1 ≤ j ∧ j ≤ s + 1
    · rw [tin j h2.1 h2.2]
      by_cases h1 : j + 1 ≤ s + 1
      · rw [tin (j + 1) (by omega) h1]
        have := hI j (by omega) (by omega)
        omega
      · have e : j = s + 1 := by omega
        subst e
        rw [tout (s + 1 + 1) (by omega)]
        rw [show s + 1 + 1 = s + 2 by omega]
        omega
    · rw [tout j h2]
      by_cases h1 : r + 1 ≤ j + 1 ∧ j + 1 ≤ s + 1
      · rw [tin (j + 1) h1.1 h1.2]
        have e : j = r := by omega
        subst e
        have := hI j le_rfl hrs
        have := hv j le_rfl (by omega)
        right
        constructor <;> omega
      · rw [tout (j + 1) h1]
        exact sj
  · by_cases hp : g r % 2 = 0
    · left
      intro j hj hjb
      by_cases h2 : r + 1 ≤ j ∧ j ≤ s + 1
      · rw [tin j h2.1 h2.2]
        have := hv j (by omega) h2.2
        right
        exact ⟨by omega, Or.inl rfl⟩
      · rw [tout j h2]
        exact Or.inl rfl
    · right
      intro j hj hjb
      by_cases h2 : r + 1 ≤ j ∧ j ≤ s + 1
      · rw [tin j h2.1 h2.2]
        have := hv j (by omega) h2.2
        right
        exact ⟨by omega, Or.inr (by omega)⟩
      · rw [tout j h2]
        exact Or.inl rfl

/-! ### Connectedness -/

lemma Adm.restrict (hg : Adm a b c d g) : Adm (a + 1) b (g (a + 1)) d g :=
  ⟨rfl, hg.2.1, fun j hj hjb => hg.2.2 j (by omega) hjb⟩

lemma link_of_eqOn (hab : a ≤ b) (hg : Adm a b c d g) (e : ∀ j, a ≤ j → j ≤ b → h j = g j) :
    Link a b c d g h := by
  refine ⟨hg, ⟨?_, ?_, ?_⟩, Or.inl fun j hj hjb => Or.inl (e j hj hjb)⟩
  · rw [e a le_rfl hab]; exact hg.1
  · rw [e b hab le_rfl]; exact hg.2.1
  · intro j hj hjb
    rw [e j hj (by omega), e (j + 1) (by omega) (by omega)]
    exact hg.2.2 j hj hjb

/-- Extend `f` by `c` on the vertices up to `a`. -/
def extAt (a c : ℤ) (f : ℤ → ℤ) : ℤ → ℤ := fun j => if j ≤ a then c else f j

lemma extAt_lo {f : ℤ → ℤ} {j : ℤ} (h : j ≤ a) : extAt a c f j = c := ite_eq_left h

lemma extAt_hi {f : ℤ → ℤ} {j : ℤ} (h : ¬ j ≤ a) : extAt a c f j = f j := ite_eq_right h

lemma adm_extAt {c' : ℤ} {f : ℤ → ℤ} (hab : a < b) (hf : Adm (a + 1) b c' d f)
    (hc : c' = c ∨ (c' = c + 1 ∧ (c - a) % 2 = 0)) : Adm a b c d (extAt a c f) := by
  refine ⟨extAt_lo le_rfl, by rw [extAt_hi (by omega)]; exact hf.2.1, ?_⟩
  intro j hj hjb
  by_cases hja : j = a
  · rw [hja, extAt_lo le_rfl, extAt_hi (by omega), hf.1]
    rcases hc with hc | hc
    · exact Or.inl hc
    · exact Or.inr ⟨hc.1, hc.2⟩
  · rw [extAt_hi (by omega), extAt_hi (by omega)]
    exact hf.2.2 j (by omega) hjb

lemma link_extAt {c' : ℤ} {f f' : ℤ → ℤ} (hab : a < b)
    (hc : c' = c ∨ (c' = c + 1 ∧ (c - a) % 2 = 0)) (hl : Link (a + 1) b c' d f f') :
    Link a b c d (extAt a c f) (extAt a c f') := by
  refine ⟨adm_extAt hab hl.1 hc, adm_extAt hab hl.2.1 hc, ?_⟩
  have key : ∀ {u v : ℤ → ℤ}, LeOn (a + 1) b u v → LeOn a b (extAt a c u) (extAt a c v) := by
    intro u v huv j hj hjb
    by_cases hja : j ≤ a
    · rw [extAt_lo hja, extAt_lo hja]
      exact Or.inl rfl
    · rw [extAt_hi hja, extAt_hi hja]
      exact huv j (by omega) hjb
  rcases hl.2.2 with h | h
  · exact Or.inl (key h)
  · exact Or.inr (key h)

lemma eqvGen_extAt {c' : ℤ} {f f' : ℤ → ℤ} (hab : a < b)
    (hc : c' = c ∨ (c' = c + 1 ∧ (c - a) % 2 = 0))
    (e : Relation.EqvGen (Link (a + 1) b c' d) f f') :
    Relation.EqvGen (Link a b c d) (extAt a c f) (extAt a c f') := by
  induction e with
  | rel x y hxy => exact .rel _ _ (link_extAt hab hc hxy)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

lemma eqvGen_same_start (hab : a < b)
    (IH : ∀ c' u v, Adm (a + 1) b c' d u → Adm (a + 1) b c' d v →
      Relation.EqvGen (Link (a + 1) b c' d) u v)
    (hg : Adm a b c d g) (hh : Adm a b c d h) (e : g (a + 1) = h (a + 1)) :
    Relation.EqvGen (Link a b c d) g h := by
  have sg := hg.2.2 a le_rfl hab
  rw [hg.1] at sg
  have hc : g (a + 1) = c ∨ (g (a + 1) = c + 1 ∧ (c - a) % 2 = 0) := sg
  have hh' : Adm (a + 1) b (g (a + 1)) d h := by rw [e]; exact hh.restrict
  have m := eqvGen_extAt hab hc (IH _ g h hg.restrict hh')
  have lg : Link a b c d g (extAt a c g) := link_of_eqOn hab.le hg fun j hj _ => by
    by_cases hja : j ≤ a
    · rw [extAt_lo hja, show j = a by omega, hg.1]
    · rw [extAt_hi hja]
  have lh : Link a b c d h (extAt a c h) := link_of_eqOn hab.le hh fun j hj _ => by
    by_cases hja : j ≤ a
    · rw [extAt_lo hja, show j = a by omega, hh.1]
    · rw [extAt_hi hja]
  exact .trans _ _ _ (.rel _ _ lg) (.trans _ _ _ m (.symm _ _ (.rel _ _ lh)))

/-- Raise the first plateau of `g` (value `c`, after the vertex `a`) by `1`: the move of the
Cor. of Lemme 2 applied to the component of `E` containing the first arrow. -/
def raise (a c : ℤ) (g : ℤ → ℤ) : ℤ → ℤ := fun j => if a < j ∧ g j = c then c + 1 else g j

lemma link_raise (hg : Adm a b c d g) (e1 : g (a + 1) = c)
    (hp : (c - a) % 2 = 0) (hd : c + 1 ≤ d) :
    Link a b c d g (raise a c g) ∧ raise a c g (a + 1) = c + 1 := by
  have rin : ∀ j, a < j → g j = c → raise a c g j = c + 1 := fun j h1 h2 =>
    ite_eq_left ⟨h1, h2⟩
  have rout : ∀ j, ¬ (a < j ∧ g j = c) → raise a c g j = g j := fun j h => ite_eq_right h
  refine ⟨⟨hg, ⟨?_, ?_, ?_⟩, ?_⟩, rin (a + 1) (by omega) e1⟩
  · rw [rout a (by omega)]; exact hg.1
  · rw [rout b (by rw [hg.2.1]; omega)]; exact hg.2.1
  · intro j hj hjb
    have sj := hg.2.2 j hj hjb
    by_cases hja : j = a
    · rw [hja, rout a (by omega), rin (a + 1) (by omega) e1, hg.1]
      exact Or.inr ⟨rfl, hp⟩
    · have r1 := (hg.range (j := j) hj hjb.le).1
      by_cases hgj : g j = c
      · rw [rin j (by omega) hgj]
        rcases sj with sj | sj
        · rw [rin (j + 1) (by omega) (by omega)]; exact Or.inl rfl
        · rw [rout (j + 1) (by omega)]; exact Or.inl (by omega)
      · rw [rout j (by omega), rout (j + 1) (by omega)]
        exact sj
  · by_cases hc2 : c % 2 = 0
    · left
      intro j hj hjb
      by_cases h : a < j ∧ g j = c
      · rw [rin j h.1 h.2]
        exact Or.inr ⟨by omega, Or.inl (by omega)⟩
      · rw [rout j h]
        exact Or.inl rfl
    · right
      intro j hj hjb
      by_cases h : a < j ∧ g j = c
      · rw [rin j h.1 h.2]
        exact Or.inr ⟨by omega, Or.inr (by omega)⟩
      · rw [rout j h]
        exact Or.inl rfl

/-- Any two admissible functions on `[a, b]` with the same end values are joined by a chain of
morphisms: the category of functors of the Lemme of p. 18, coded by their values, is
connected. -/
theorem adm_connected : ∀ n : ℕ, ∀ a b c d : ℤ, b - a = n → ∀ g h,
    Adm a b c d g → Adm a b c d h → Relation.EqvGen (Link a b c d) g h := by
  intro n
  induction n with
  | zero =>
    intro a b c d hn g h hg hh
    refine .rel _ _ ⟨hg, hh, Or.inl fun j hj hjb => Or.inl ?_⟩
    rw [show j = a by omega, hg.1, hh.1]
  | succ n ih =>
    intro a b c d hn g h hg hh
    have hab : a < b := by omega
    have IH : ∀ c' u v, Adm (a + 1) b c' d u → Adm (a + 1) b c' d v →
        Relation.EqvGen (Link (a + 1) b c' d) u v :=
      fun c' u v => ih (a + 1) b c' d (by omega) u v
    have cross : ∀ u v, Adm a b c d u → Adm a b c d v → u (a + 1) = c →
        v (a + 1) = c + 1 → (c - a) % 2 = 0 → Relation.EqvGen (Link a b c d) u v := by
      intro u v hu hv e1 e2 hp
      have hd : c + 1 ≤ d := by
        have := hv.mono (i := a + 1) (j := b) (by omega) (by omega) le_rfl
        rw [e2, hv.2.1] at this
        exact this
      obtain ⟨hl, hr⟩ := link_raise hu e1 hp hd
      exact .trans _ _ _ (.rel _ _ hl)
        (eqvGen_same_start hab IH hl.2.1 hv (by rw [hr, e2]))
    have sg := hg.2.2 a le_rfl hab
    have sh := hh.2.2 a le_rfl hab
    rw [hg.1] at sg
    rw [hh.1] at sh
    rcases sg with sg | sg <;> rcases sh with sh | sh
    · exact eqvGen_same_start hab IH hg hh (by rw [sg, sh])
    · exact cross g h hg hh sg sh.1 sh.2
    · exact .symm _ _ (cross h g hh hg sh sg.1 sg.2)
    · exact eqvGen_same_start hab IH hg hh (by rw [sg.1, sh.1])

/-! ### The category of the Lemme of p. 18 -/

/-- `Hom_cr^!(Φ_k, Φ_l)` (pp. 18 and 21): the functors `Φ_k → Φ_l` sending source to source and
target to target, increasing on the vertices; ordered as functors (`f ≤ f'` iff there is a
morphism of functors `f → f'`). -/
@[montpellier "157-2, 18"]
abbrev SrcTgtHom (k l : ℕ) : Type :=
  {f : Sub k →o Sub l // f (src k) = src l ∧ f (tgt k) = tgt l ∧ Monotone (trace f)}

variable {k l : ℕ}

lemma trace_adm (f : SrcTgtHom k l) : Adm (-(k : ℤ)) k (-(l : ℤ)) l (trace f.val) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold trace
    rw [show pt k (-(k : ℤ)) = src k from pt_eq_of_toInt_eq _ _ (by
      change _ = -(k : ℤ); omega), f.property.1]
    rfl
  · unfold trace
    rw [show pt k (k : ℤ) = tgt k from pt_eq_of_toInt_eq _ _ (by
      change _ = (k : ℤ); omega), f.property.2.1]
    rfl
  · intro j hj hjk
    have st := trace_step f.val.monotone j
    have mono := f.property.2.2 (show j ≤ j + 1 by omega)
    by_cases e : trace f.val (j + 1) = trace f.val j
    · exact Or.inl e
    · have e' : trace f.val (j + 1) = trace f.val j + 1 := by omega
      refine Or.inr ⟨e', ?_⟩
      unfold trace at e' ⊢
      rcases Int.emod_two_eq_zero_or_one j with hj2 | hj2
      · have hle : pt k j ≤ pt k (j + 1) := by
          change (pt k j).val ≤ (pt k (j + 1)).val
          rw [le_def, toInt_pt, toInt_pt]
          exact Or.inr ⟨⟨j / 2, by omega⟩, Or.inl (by omega)⟩
        have := f.val.monotone hle
        change (f.val (pt k j)).val ≤ (f.val (pt k (j + 1))).val at this
        rw [le_def] at this
        rcases this with h | ⟨⟨r, hr⟩, _⟩ <;> omega
      · have hle : pt k (j + 1) ≤ pt k j := by
          change (pt k (j + 1)).val ≤ (pt k j).val
          rw [le_def, toInt_pt, toInt_pt]
          exact Or.inr ⟨⟨(j + 1) / 2, by omega⟩, Or.inr (by omega)⟩
        have := f.val.monotone hle
        change (f.val (pt k (j + 1))).val ≤ (f.val (pt k j)).val at this
        rw [le_def] at this
        rcases this with h | ⟨⟨r, hr⟩, _⟩ <;> omega

lemma pt_le_pt {v w : ℤ} (hv : -(l : ℤ) ≤ v ∧ v ≤ l) (hw : -(l : ℤ) ≤ w ∧ w ≤ l)
    (h : w = v ∨ (v % 2 = 0 ∧ (w = v + 1 ∨ w = v - 1))) : pt l v ≤ pt l w := by
  change (pt l v).val ≤ (pt l w).val
  rw [le_def, toInt_pt, toInt_pt, show max (-(l : ℤ)) (min l v) = v by omega,
    show max (-(l : ℤ)) (min l w) = w by omega]
  rcases h with h | ⟨hv2, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨⟨v / 2, by omega⟩, h⟩

lemma ofAdm_monotone {g : ℤ → ℤ} (hg : Adm (-(k : ℤ)) k (-(l : ℤ)) l g) :
    Monotone fun x : Sub k => pt l (g (toInt x.val)) := by
  intro x y hxy
  have hx := x.property
  have hy := y.property
  change x.val ≤ y.val at hxy
  rw [le_def] at hxy
  have rx := hg.range (j := toInt x.val) hx.1 hx.2
  have ry := hg.range (j := toInt y.val) hy.1 hy.2
  refine pt_le_pt rx ry ?_
  rcases hxy with h | ⟨⟨r, hr⟩, h | h⟩
  · exact Or.inl (by rw [h])
  · have sj := hg.2.2 (toInt x.val) hx.1 (by omega)
    rw [← h] at sj
    rcases sj with sj | sj
    · exact Or.inl sj
    · exact Or.inr ⟨by omega, Or.inl sj.1⟩
  · have sj := hg.2.2 (toInt y.val) hy.1 (by omega)
    rw [show toInt y.val + 1 = toInt x.val by omega] at sj
    rcases sj with sj | sj
    · exact Or.inl sj.symm
    · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

/-- The functor coded by an admissible `g`. -/
def ofAdm {g : ℤ → ℤ} (hg : Adm (-(k : ℤ)) k (-(l : ℤ)) l g) : SrcTgtHom k l :=
  ⟨⟨fun x => pt l (g (toInt x.val)), ofAdm_monotone hg⟩,
    by
      change pt l (g (-(k : ℤ))) = src l
      rw [hg.1]
      exact pt_eq_of_toInt_eq _ _ (by change _ = -(l : ℤ); omega),
    by
      change pt l (g (k : ℤ)) = tgt l
      rw [hg.2.1]
      exact pt_eq_of_toInt_eq _ _ (by change _ = (l : ℤ); omega),
    by
      intro i j hij
      change max (-(l : ℤ)) (min l (g (max (-(k : ℤ)) (min k i)))) ≤
        max (-(l : ℤ)) (min l (g (max (-(k : ℤ)) (min k j))))
      have := hg.mono (i := max (-(k : ℤ)) (min k i)) (j := max (-(k : ℤ)) (min k j))
        (by omega) (by omega) (by omega)
      omega⟩

lemma ofAdm_trace (f : SrcTgtHom k l) : ofAdm (trace_adm f) = f := by
  apply Subtype.ext
  apply OrderHom.ext
  funext x
  change pt l (toInt (f.val (pt k (toInt x.val))).val) = f.val x
  rw [pt_val, pt_val]

lemma ofAdm_le {g h : ℤ → ℤ} (hg : Adm (-(k : ℤ)) k (-(l : ℤ)) l g)
    (hh : Adm (-(k : ℤ)) k (-(l : ℤ)) l h) (hle : LeOn (-(k : ℤ)) k g h) :
    ofAdm hg ≤ ofAdm hh := by
  intro x
  have hx := x.property
  exact pt_le_pt (hg.range hx.1 hx.2) (hh.range hx.1 hx.2) (hle _ hx.1 hx.2)

lemma adm_base (hlk : l ≤ k) :
    Adm (-(k : ℤ)) k (-(l : ℤ)) l (fun j => max (-(l : ℤ)) (min l j)) := by
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun j _ _ => ?_⟩
  dsimp only
  by_cases h : -(l : ℤ) ≤ j ∧ j < l
  · right
    constructor <;> omega
  · left
    omega

open Classical in
/-- The functor coded by `g` if `g` is admissible, a fixed one otherwise. -/
noncomputable def ofAdm' (hlk : l ≤ k) (g : ℤ → ℤ) : SrcTgtHom k l :=
  if hg : Adm (-(k : ℤ)) k (-(l : ℤ)) l g then ofAdm hg else ofAdm (adm_base hlk)

lemma ofAdm'_of_adm (hlk : l ≤ k) {g : ℤ → ℤ} (hg : Adm (-(k : ℤ)) k (-(l : ℤ)) l g) :
    ofAdm' hlk g = ofAdm hg :=
  dite_eq_left hg

lemma zigzag_of_eqvGen (hlk : l ≤ k) {g h : ℤ → ℤ}
    (e : Relation.EqvGen (Link (-(k : ℤ)) k (-(l : ℤ)) l) g h) :
    Zigzag (ofAdm' hlk g) (ofAdm' hlk h) := by
  induction e with
  | rel x y hxy =>
    rw [ofAdm'_of_adm hlk hxy.1, ofAdm'_of_adm hlk hxy.2.1]
    rcases hxy.2.2 with hle | hle
    · exact Zigzag.of_hom (homOfLE (ofAdm_le hxy.1 hxy.2.1 hle))
    · exact Zigzag.of_inv (homOfLE (ofAdm_le hxy.2.1 hxy.1 hle))
  | refl x => exact Relation.ReflTransGen.refl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Lemme** of p. 18, in the form of the margin (functors increasing on the vertices): for
`k ≥ l`, the category of the functors `Φ_k → Φ_l` sending source to source and target to target
is connected. (For `k < l` it is empty, `exists_srcTgt_iff`.) -/
@[montpellier "157-2, 18"]
theorem srcTgtHom_isConnected (hlk : l ≤ k) : IsConnected (SrcTgtHom k l) := by
  have : Nonempty (SrcTgtHom k l) := ⟨ofAdm (adm_base hlk)⟩
  refine zigzag_isConnected fun f f' => ?_
  have e := adm_connected (2 * k) (-(k : ℤ)) k (-(l : ℤ)) l (by omega) _ _ (trace_adm f)
    (trace_adm f')
  have z := zigzag_of_eqvGen hlk e
  rwa [ofAdm'_of_adm hlk (trace_adm f), ofAdm'_of_adm hlk (trace_adm f'), ofAdm_trace,
    ofAdm_trace] at z

end Phi

end Grothendieck.Folder157
