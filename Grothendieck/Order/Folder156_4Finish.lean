/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_4Completions
public import Mathlib.Data.Set.Finite.Lattice
import Grothendieck.Attr

/-!
# Folder 156-4: the open rows of the fourth and fifth starts

The last open rows of chapter IV (`docs/registers/geometrie-des-formes/chapter-4-contrees.md`).

## Main results

Fifth start (`Depart5`, `(𝔉, ≤, ≼)` with C 1 to C 8):

* 4.45, p. 58, Cor: for compatible `F`, `G`, `H` is compatible with `F ∪ G` iff with `F` and
  with `G`. The « if » direction does not follow from C 1 to C 3: the ten-element ordered set
  `Ex445` (three diamonds `M₃` sharing atoms) satisfies C 1, C 2, C 3, and there `h` is
  compatible with `a` and with `b` but not with `a ∨ b`, whose third stratum `c` is incompatible
  with `h` (`Depart5.Ex445.not_cor2_p58`). Under C 3 and sup-primeness the version for a
  configuration `(Fᵢ)` holds (`Depart5.cor2_p58_family`), extending `cor2_p58`.
* 4.24, p. 62, Corollaire 1, the clause `F = F₀ ⊔ F₁` (« `⊔ H` » struck): false for three
  components, in the finite parts of `{0, 1, 2}` (`Depart5.not_cor1_p62`); true when `F₀ ≠ F₁`
  are the only components (`Depart5.cor1_p62_two`), by the Proposition of pp. 62–63.
* 4.25, p. 64, Corollaires 1–3, and 4.26, p. 65, Lemme, on the decomposition of a figure along
  the connected components `𝓜_q` of `𝓜` (`F_q` the supremum of the strata of `F` in `𝓜_q`,
  `Depart5.IsCompFamily`): under C 1 to C 4 and sup-primeness, every family `(G_q) ∈ ∏ 𝔉_q`
  with almost all `G_q` empty comes from a figure (`Depart5.cor1_p64`), `F ↦ (F_q)` is injective
  (`Depart5.eq_of_compFamily`), bijective when there are finitely many components
  (`Depart5.cor2_p64`), and for figures of finite type its image is the families with almost all
  `G_q` empty (`Depart5.cor3_p64`); `F` is of finite type iff its `F_q` are and almost all are
  empty (`Depart5.lemme_p65`). « Of finite type » is read as finitely many strata. The page's
  proof of Cor. 1 is C 4 itself (« c'est nécessaire et suffisant »); ours: C 4 and C 3 bound a
  finite family, sup-primeness computes the strata of the supremum.
* 4.27, p. 70, Corollaire, « c'est donc une sous-contrée », with the sous-contrée of
  Définition 1, p. 71 (closed for `≤`, stable under suprema, closed for `≼`): true under C 2, C 3
  and sup-primeness (`Depart5.cor_p70_sousContree`); false in `M₃` with `≼` the equality, a
  contrée of the fifth start, where the cosupport of `c` contains `a`, `b` and not
  `a ∨ b ≥ c` (`Depart5.not_cor_p70_sousContree`).
* 4.30, p. 86, Cor.: for `F = ∐ Fᵢ` (a supremum of pairwise disjoint figures),
  `Subdiv(F) ≃ ∏ Subdiv(Fᵢ)` (`Depart5.subdivEquiv`): restriction by C 6 (a), gluing by C 8,
  inverse to each other by the uniqueness in C 6 (a). On disjoint figures the condition of C 8
  is empty: a subdivision of the empty figure is empty (C 5).

Fourth start (`Depart4`, `(𝓜, 𝔉, Σ)` with C 1 to C 7):

* 4.21, p. 47, Cor. 2, « `≪` is an order »: false as stated, `Σ` having no property of its own.
  In the contrée `Depart4.Swap` (two incompatible points, `Σ` exchanging them), C 1 to C 7 hold
  and `{0} ≪ {0}` fails (`Depart4.Swap.not_cor2_p47`). With `Σ` reflexive and transitive, `≪` is
  reflexive and transitive (`Depart4.raff_refl`, `Depart4.raff_trans`, by the corrected C 4, as
  the page announces); antisymmetry is not settled.
* 4.41, p. 49, Cor: for disjoint `F`, `G` and `F' ≪ F`, `G' ≪ G`, `F'` and `G'` are disjoint and
  `F' ∪ G' ≪ F ∪ G` (`Depart4.cor_p49`, by C 5 and C 7); for subdivisions `F' ≼ F`, `G' ≼ G`,
  the glued subdivision of `F ∪ G` contains `F' ∪ G'` and induces `F'`, `G'`
  (`Depart4.cor_p49_sd`). That it is `F' ∪ G'` itself rests on C 4 as first written
  (« `G' ∪ (F ∖ G)` est une subdivision »), replaced by the corrected C 4, and it is false under
  C 1 to C 7: in the contrée `Depart4.Glue` (three points, six figures, `Σ` a function sending
  `{2, 1}` to `{2}`), `{0} ∪ {2}` does not subdivide `{0} ∪ {2, 1}` (`Depart4.Glue.not_cor_p49_sd`,
  `Depart4.cor_p49_sd_union_false`).
* 4.42, p. 50, Cor: two subdivisions of `F` are equal iff they induce the same subdivision on
  every elementary sub-figure `F_X` (`Depart4.cor_p50`), from the uniqueness in C 7, with C 3,
  C 4, C 6 for the agreement of the induced subdivisions on the `F_X ∩ F_Y`.

## References

* A. Grothendieck, Folder 156-4, pp. 47–50, 58, 62–65, 70–71, 86 (reading
  `transcripts/156-4/156-4.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_4

namespace Depart5

/-! ### Page 58 (4.45) -/

section Page58

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Cor** (page 58), for a configuration `(Fᵢ)`, under C 3 and sup-primeness: `H` is
compatible with `Sup Fᵢ` iff with every `Fᵢ`. -/
@[montpellier "156-4, 58"]
theorem cor2_p58_family (h3 : C3 𝔉) (hp : SupPrime 𝔉) {S : Set 𝔉} {K H : 𝔉} (hK : IsLUB S K) :
    Compat H K ↔ ∀ F ∈ S, Compat H F := by
  constructor
  · intro h F hF
    obtain ⟨U, hHU, hKU⟩ := compat_iff.1 h
    exact compat_iff.2 ⟨U, hHU, (hK.1 hF).trans hKU⟩
  · intro h
    refine h3 H K fun X hX Y hY => ?_
    obtain ⟨F, hF, hYF⟩ := hp S K hK Y hY
    exact (cor_p58_compat h3 H F).1 (h F hF) X hX Y ⟨hY.1, hYF⟩

/-- Ten figures: `0`; `a, b, c` under `top = a ∨ b`; `a, h, d` under `u = a ∨ h`; `b, h, e`
under `v = b ∨ h`. Pairs not under a common element are incompatible. -/
def Ex445 : Type := Fin 10

namespace Ex445

instance : DecidableEq Ex445 := inferInstanceAs (DecidableEq (Fin 10))
instance : Fintype Ex445 := inferInstanceAs (Fintype (Fin 10))

/-- The order: `0` least; `a, b, c ≤ top`; `a, h, d ≤ u`; `b, h, e ≤ v`, with
`a, b, c, top, h, d, u, e, v` numbered `1, …, 9`. -/
def le (x y : Fin 10) : Prop :=
  x = y ∨ x = 0 ∨ (y = 4 ∧ (x = 1 ∨ x = 2 ∨ x = 3)) ∨ (y = 7 ∧ (x = 1 ∨ x = 5 ∨ x = 6)) ∨
    (y = 9 ∧ (x = 2 ∨ x = 5 ∨ x = 8))

instance (x y : Fin 10) : Decidable (le x y) := by unfold le; infer_instance

instance : PartialOrder Ex445 where
  le := le
  le_refl _ := Or.inl rfl
  le_trans := by
    change ∀ a b c : Fin 10, le a b → le b c → le a c
    decide
  le_antisymm := by
    change ∀ a b : Fin 10, le a b → le b a → a = b
    decide

instance : DecidableRel (α := Ex445) (· ≤ ·) :=
  fun (a b : Fin 10) => (inferInstance : Decidable (le a b))

/-- The atom `a`. -/
def a : Ex445 := (1 : Fin 10)
/-- The atom `b`. -/
def b : Ex445 := (2 : Fin 10)
/-- The atom `c`. -/
def c : Ex445 := (3 : Fin 10)
/-- `a ∨ b`. -/
def top : Ex445 := (4 : Fin 10)
/-- The atom `h`. -/
def h : Ex445 := (5 : Fin 10)

/-- `a ∨ h`. -/
def u : Ex445 := (7 : Fin 10)
/-- `b ∨ h`. -/
def v : Ex445 := (9 : Fin 10)

/-- The atom `d`. -/
def d : Ex445 := (6 : Fin 10)
/-- The atom `e`. -/
def e : Ex445 := (8 : Fin 10)

/-- The irreducible figures are the six atoms. -/
def IsAtom (X : Ex445) : Prop := X = a ∨ X = b ∨ X = c ∨ X = h ∨ X = d ∨ X = e

instance (X : Ex445) : Decidable (IsAtom X) :=
  inferInstanceAs (Decidable (X = a ∨ X = b ∨ X = c ∨ X = h ∨ X = d ∨ X = e))

theorem irred_iff (X : Ex445) : Irred X ↔ IsAtom X := by
  rw [irred_iff_finset]
  simp only [isLUB_coe_iff]
  revert X
  decide +kernel

theorem mem_strates (X F : Ex445) : X ∈ strates F ↔ IsAtom X ∧ X ≤ F := by
  rw [strates, Set.mem_ofPred_eq, irred_iff]

/-- `Ex445` satisfies C 1, C 2 and C 3. -/
theorem axioms : C1 Ex445 ∧ C2 Ex445 ∧ C3 Ex445 := by
  have hs : ∀ F : Ex445, strates F = ((Finset.univ.filter fun X : Ex445 =>
      IsAtom X ∧ X ≤ F : Finset Ex445) : Set Ex445) := fun F => by
    ext X
    simp [mem_strates]
  refine ⟨⟨⟨a⟩, ?_⟩, fun F => ?_, fun F G => ?_⟩
  · rw [forall_set_iff_finset (P := fun S => BddAbove S → ∃ F, IsLUB S F)]
    simp only [bddAbove_coe_iff, isLUB_coe_iff]
    decide +kernel
  · rw [hs F, isLUB_coe_iff]
    revert F
    decide +kernel
  · rw [hs F, hs G]
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, compat_iff]
    revert F G
    decide +kernel

/-- **The « if » of the Cor of page 58 fails under C 1–C 3** (4.45): in `Ex445`, `top = a ∨ b`,
`h` is compatible with `a` and with `b`, but not with `top`. -/
theorem not_cor2_p58 :
    ¬ ∀ F G K H : Ex445, IsLUB {F, G} K → Compat H F → Compat H G → Compat H K := by
  intro hc
  have hK : IsLUB ({a, b} : Set Ex445) top := by
    rw [isLUB_pair_iff]
    decide
  have := hc a b top h hK (compat_iff.2 ⟨u, by decide⟩) (compat_iff.2 ⟨v, by decide⟩)
  revert this
  rw [compat_iff]
  decide

end Ex445

end Page58

/-! ### Page 62 (4.24) -/

section Page62

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Corollaire 1** (page 62) (4.24), the clause `F = F₀ ⊔ F₁`, corrected: when `F₀ ≠ F₁` are
the only connected components of `F`, `F = F₀ ⊔ F₁` (C 1, C 2, sup-primeness, by the
Proposition of pages 62–63). -/
theorem cor1_p62_two (h1 : C1 𝔉) (h2 : C2 𝔉) (hp : SupPrime 𝔉) {F F₀ F₁ : 𝔉}
    (hc : ∀ G, IsComponent G F ↔ G = F₀ ∨ G = F₁) : IsLUB {F₀, F₁} F := by
  have := ((prop_p62 h2 hp h1).2 F).2
  have e : {G | IsComponent G F} = {F₀, F₁} := by
    ext G
    simp [hc]
  rwa [e] at this

/-- **Corollaire 1** (page 62) (4.24), the clause `F = F₀ ⊔ F₁` as read (« `⊔ H` » struck):
false for three components. In the finite parts of `{0, 1, 2}`, `{0}` and `{1}` are distinct
components of `{0, 1, 2}`, whose supremum is `{0, 1}`. -/
theorem not_cor1_p62 : ¬ ∀ F F₀ F₁ : Finset (Fin 3), IsComponent F₀ F → IsComponent F₁ F →
    F₀ ≠ F₁ → IsLUB {F₀, F₁} F := by
  intro h
  have k1 : ∀ i : Fin 3, ∀ F' F'' : Finset (Fin 3),
      (∀ H : Finset (Fin 3), H ≤ F' → H ≤ F'' → ∀ K : Finset (Fin 3), H ≤ K) →
      (F' ≤ {i} ∧ F'' ≤ {i}) ∧ (∀ d : Finset (Fin 3), F' ≤ d → F'' ≤ d → {i} ≤ d) →
      F' = {i} ∨ F'' = {i} := by
    decide +kernel
  have k2 : ∀ i : Fin 3, ∀ H : Finset (Fin 3), H ≤ {i} → H ≤ Finset.univ \ {i} →
      ∀ K : Finset (Fin 3), H ≤ K := by
    decide +kernel
  have k3 : ∀ i : Fin 3, ({i} ≤ Finset.univ ∧ Finset.univ \ {i} ≤ Finset.univ) ∧
      ∀ d : Finset (Fin 3), {i} ≤ d → Finset.univ \ {i} ≤ d → Finset.univ ≤ d := by
    decide +kernel
  have hc : ∀ i : Fin 3, IsComponent ({i} : Finset (Fin 3)) Finset.univ := by
    intro i
    refine ⟨fun hb => by simpa using hb ∅, fun F' F'' hd hl => ?_, ⟨Finset.univ \ {i}, ?_, ?_⟩⟩
    · rw [isLUB_pair_iff] at hl
      exact k1 i F' F'' hd.2 hl
    · exact ⟨compat_iff.2 ⟨Finset.univ, Finset.subset_univ _, Finset.subset_univ _⟩, k2 i⟩
    · rw [isLUB_pair_iff]
      exact k3 i
  have := h Finset.univ {0} {1} (hc 0) (hc 1) (by decide)
  rw [isLUB_pair_iff] at this
  revert this
  decide +kernel

end Page62

/-! ### Page 65, Lemme (4.26) -/

section Page65

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- The connected component of `𝓜` of a figure, as an element of the quotient by `SameComp`. -/
def comp (X : 𝔉) : Quot (Adj (𝔉 := 𝔉)) := Quot.mk _ X

/-- The strata of `F` in the component `q` of `𝓜`. -/
def stratesIn (F : 𝔉) (q : Quot (Adj (𝔉 := 𝔉))) : Set 𝔉 := {X | X ∈ strates F ∧ comp X = q}

/-- The `q`-component `F_q` of `F` (page 63): the supremum of its strata in `𝓜_q`. Under
sup-primeness, its strata are exactly those strata. -/
theorem strates_comp (hp : SupPrime 𝔉) {F F_q : 𝔉} {q : Quot (Adj (𝔉 := 𝔉))}
    (h : IsLUB (stratesIn F q) F_q) : strates F_q = stratesIn F q := by
  have hle : F_q ≤ F := h.2 fun X hX => hX.1.2
  ext X
  constructor
  · intro hX
    obtain ⟨Y, hY, hXY⟩ := hp _ F_q h X hX
    refine ⟨⟨hX.1, hX.2.trans hle⟩, ?_⟩
    rw [← hY.2]
    exact Quot.sound ⟨hX.1, hY.1.1, Or.inl hXY⟩
  · intro hX
    exact ⟨hX.1.1, h.1 hX⟩

/-- **Lemme** (page 65) (4.26): `F` is of finite type (finitely many strata) iff its components
`F_q` along the connected components of `𝓜` are, and all but finitely many are empty (C 2,
sup-primeness). -/
@[montpellier "156-4, 65"]
theorem lemme_p65 (h2 : C2 𝔉) (hp : SupPrime 𝔉) {F : 𝔉} {Fq : Quot (Adj (𝔉 := 𝔉)) → 𝔉}
    (hFq : ∀ q, IsLUB (stratesIn F q) (Fq q)) :
    (strates F).Finite ↔ (∀ q, (strates (Fq q)).Finite) ∧ {q | ¬ IsBot (Fq q)}.Finite := by
  have hs : ∀ q, strates (Fq q) = stratesIn F q := fun q => strates_comp hp (hFq q)
  have hbot : ∀ q, ¬ IsBot (Fq q) ↔ (stratesIn F q).Nonempty := fun q => by
    rw [← hs q]
    exact ⟨strates_nonempty_of_not_isBot h2, fun ⟨X, hX⟩ hb =>
      not_isBot_of_irred hX.1 fun b => hX.2.trans (hb b)⟩
  have e1 : {q | ¬ IsBot (Fq q)} = {q | (stratesIn F q).Nonempty} := Set.ext hbot
  rw [e1]
  constructor
  · intro hfin
    refine ⟨fun q => (hs q).symm ▸ hfin.subset fun X hX => hX.1, (hfin.image comp).subset ?_⟩
    rintro q ⟨X, hX, rfl⟩
    exact ⟨X, hX, rfl⟩
  · rintro ⟨hq, hfin⟩
    refine (hfin.biUnion fun q _ => (hs q) ▸ hq q).subset fun X hX => ?_
    exact Set.mem_biUnion (x := comp X) ⟨X, hX, rfl⟩ ⟨hX, rfl⟩

/-! ### Page 64, Corollaires 1–3 (4.25) -/

/-- `G` is the family of the components of `F` along the connected components of `𝓜`
(page 63): `G q` is the supremum of the strata of `F` in `𝓜_q`. -/
def IsCompFamily (F : 𝔉) (G : Quot (Adj (𝔉 := 𝔉)) → 𝔉) : Prop :=
  ∀ q, IsLUB (stratesIn F q) (G q)

/-- `G q ∈ 𝔉_q` for every `q`: the strata of `G q` lie in `𝓜_q`. -/
def InComps (G : Quot (Adj (𝔉 := 𝔉)) → 𝔉) : Prop := ∀ q, ∀ X ∈ strates (G q), comp X = q

/-- Page 63: `F ↦ (F_q)` is injective (C 2, sup-primeness). -/
@[montpellier "156-4, 63"]
theorem eq_of_compFamily (h2 : C2 𝔉) (hp : SupPrime 𝔉) {F F' : 𝔉}
    {G : Quot (Adj (𝔉 := 𝔉)) → 𝔉} (hF : IsCompFamily F G) (hF' : IsCompFamily F' G) :
    F = F' := by
  refine strates_injective h2 (Set.ext fun X => ?_)
  have e : stratesIn F (comp X) = stratesIn F' (comp X) :=
    (strates_comp hp (hF (comp X))).symm.trans (strates_comp hp (hF' (comp X)))
  constructor
  · intro hX
    have h : X ∈ stratesIn F (comp X) := ⟨hX, rfl⟩
    rw [e] at h
    exact h.1
  · intro hX
    have h : X ∈ stratesIn F' (comp X) := ⟨hX, rfl⟩
    rw [← e] at h
    exact h.1

theorem compat_of_inComps (h4 : C4 𝔉) {G : Quot (Adj (𝔉 := 𝔉)) → 𝔉} (hG : InComps G)
    {q q' : Quot (Adj (𝔉 := 𝔉))} {X Y : 𝔉} (hX : X ∈ strates (G q)) (hY : Y ∈ strates (G q')) :
    Compat X Y := by
  by_cases e : q = q'
  · subst e
    exact compat_iff.2 ⟨G q, hX.2, hY.2⟩
  · refine h4 X Y hX.1 hY.1 fun hs => e ?_
    rw [← hG q X hX, ← hG q' Y hY]
    exact Quot.eqvGen_sound hs

/-- **Corollaire 1** (page 64) (4.25): under C 1 to C 4 and sup-primeness, every family
`(G_q) ∈ ∏ 𝔉_q` with `G_q` empty for all but finitely many `q` is the family of components of
a figure. -/
@[montpellier "156-4, 64"]
theorem cor1_p64 (h1 : C1 𝔉) (h2 : C2 𝔉) (h3 : C3 𝔉) (h4 : C4 𝔉) (hp : SupPrime 𝔉)
    {G : Quot (Adj (𝔉 := 𝔉)) → 𝔉} (hG : InComps G) (hfin : {q | ¬ IsBot (G q)}.Finite) :
    ∃ F, IsCompFamily F G := by
  set T := {q | ¬ IsBot (G q)}
  have hb : ∀ U : Set (Quot (Adj (𝔉 := 𝔉))), U.Finite → BddAbove (G '' U) := by
    intro U hU
    refine Set.Finite.induction_on (motive := fun U _ => BddAbove (G '' U)) U hU ?_ ?_
    · obtain ⟨b⟩ := h1.1
      exact ⟨b, by simp⟩
    · intro q U _ _ ih
      obtain ⟨s, hs⟩ := h1.2 _ ih
      have hc : Compat s (G q) := h3 s (G q) fun X hX Y hY => by
        obtain ⟨_, ⟨q', -, rfl⟩, hXq'⟩ := hp _ s hs X hX
        exact compat_of_inComps h4 hG ⟨hX.1, hXq'⟩ hY
      obtain ⟨u, hsu, hGu⟩ := compat_iff.1 hc
      refine ⟨u, ?_⟩
      rintro _ ⟨q', hq', rfl⟩
      rcases hq' with rfl | hq'
      · exact hGu
      · exact (hs.1 ⟨q', hq', rfl⟩).trans hsu
  obtain ⟨F, hF⟩ := h1.2 _ (hb T hfin)
  refine ⟨F, fun q => ?_⟩
  have e : stratesIn F q = strates (G q) := by
    ext X
    constructor
    · rintro ⟨hX, hXq⟩
      obtain ⟨_, ⟨q', -, rfl⟩, hXq'⟩ := hp _ F hF X hX
      have hq' := hG q' X ⟨hX.1, hXq'⟩
      rw [hXq] at hq'
      subst hq'
      exact ⟨hX.1, hXq'⟩
    · intro hX
      have hq : q ∈ T := fun hbq => not_isBot_of_irred hX.1 fun b => hX.2.trans (hbq b)
      exact ⟨⟨hX.1, hX.2.trans (hF.1 ⟨q, hq, rfl⟩)⟩, hG q X hX⟩
  rw [e]
  exact h2 (G q)

/-- **Cor. 2** (page 64) (4.25): when `𝓜` has finitely many connected components,
`F ↦ (F_q)` is a bijection `𝔉 → ∏ 𝔉_q` (C 1 to C 4, sup-primeness): every family is the family
of components of exactly one figure. -/
@[montpellier "156-4, 64"]
theorem cor2_p64 [Finite (Quot (Adj (𝔉 := 𝔉)))] (h1 : C1 𝔉) (h2 : C2 𝔉) (h3 : C3 𝔉)
    (h4 : C4 𝔉) (hp : SupPrime 𝔉) {G : Quot (Adj (𝔉 := 𝔉)) → 𝔉} (hG : InComps G) :
    ∃! F, IsCompFamily F G := by
  obtain ⟨F, hF⟩ := cor1_p64 h1 h2 h3 h4 hp hG (Set.toFinite _)
  exact ⟨F, hF, fun F' hF' => eq_of_compFamily h2 hp hF' hF⟩

/-- **Cor 3** (page 64) (4.25): if all figures are of finite type (finitely many strata), the
families of components of figures are exactly the `(G_q) ∈ ∏ 𝔉_q` with `G_q` empty for all but
finitely many `q` (Corollaire 1 and the Lemme of page 65). -/
@[montpellier "156-4, 64–65"]
theorem cor3_p64 (h1 : C1 𝔉) (h2 : C2 𝔉) (h3 : C3 𝔉) (h4 : C4 𝔉) (hp : SupPrime 𝔉)
    (htf : ∀ F : 𝔉, (strates F).Finite) {G : Quot (Adj (𝔉 := 𝔉)) → 𝔉} :
    (∃ F, IsCompFamily F G) ↔ InComps G ∧ {q | ¬ IsBot (G q)}.Finite := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun q X hX => ?_, ((lemme_p65 h2 hp hF).1 (htf F)).2⟩
    rw [strates_comp hp (hF q)] at hX
    exact hX.2
  · rintro ⟨hG, hfin⟩
    exact cor1_p64 h1 h2 h3 h4 hp hG hfin

end Page65

/-! ### Page 70 (4.27) -/

section Page70

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- **Définition 1** (page 71): a *sous-contrée* of `(𝔉, ≤, ≼)`: a part closed for `≤`, stable
under suprema, and closed for `≼` (both ways). -/
@[montpellier "156-4, 71"]
def IsSousContree (sd : 𝔉 → 𝔉 → Prop) (P : Set 𝔉) : Prop :=
  (∀ F ∈ P, ∀ G, G ≤ F → G ∈ P) ∧ (∀ S ⊆ P, ∀ F, IsLUB S F → F ∈ P) ∧
    ∀ F F', sd F' F → (F ∈ P ↔ F' ∈ P)

/-- **Corollaire** (page 70) (4.27), « hence a sub-contrée », under C 3 and sup-primeness: the
cosupport of `G` is a sous-contrée (C 5 for `≼`, `cor_p70`). -/
@[montpellier "156-4, 70"]
theorem cor_p70_sousContree (h2 : C2 𝔉) (h3 : C3 𝔉) (hp : SupPrime 𝔉) {sd : 𝔉 → 𝔉 → Prop}
    (h5 : C5 sd) (G : 𝔉) : IsSousContree sd {F | Disj G F} := by
  refine ⟨fun F hF F' hle => (cor_p70 h5 G).1 F F' hle hF, fun S hS F hF => ?_,
    fun F F' h => (cor_p70 h5 G).2 F F' h⟩
  refine ⟨h3 G F fun X hX Y hY => ?_, fun H hHG hHF K => ?_⟩
  · obtain ⟨F₁, hF₁, hYF₁⟩ := hp S F hF Y hY
    obtain ⟨U, hGU, hF₁U⟩ := compat_iff.1 (hS hF₁).1
    exact compat_iff.2 ⟨U, hX.2.trans hGU, hYF₁.trans hF₁U⟩
  · refine isBot_of_strates_empty h2 (Set.eq_empty_iff_forall_notMem.2 fun X hX => ?_) K
    obtain ⟨F₁, hF₁, hXF₁⟩ := hp S F hF X ⟨hX.1, hX.2.trans hHF⟩
    exact not_isBot_of_irred hX.1 ((hS hF₁).2 X (hX.2.trans hHG) hXF₁)

open DiamondM3 in
/-- **Corollaire** (page 70) (4.27), « hence a sub-contrée », fails without sup-primeness: in
`M₃` with `≼` the equality (C 1 to C 8 hold, `DiamondM3.axioms`, `eq_axioms`), `a` and `b` are
disjoint from `c` but their supremum `top ≥ c` is not, so the cosupport of `c` is not stable
under suprema. -/
theorem not_cor_p70_sousContree :
    ¬ IsSousContree (· = · : DiamondM3 → DiamondM3 → Prop) {F | Disj c F} := by
  rintro ⟨-, hsup, -⟩
  have hK : IsLUB ({a, b} : Set DiamondM3) top := by
    rw [isLUB_pair_iff]
    decide
  have hd : ∀ F ∈ ({a, b} : Set DiamondM3), Disj c F := by
    rintro F (rfl | rfl) <;> exact ⟨compat _ _, by decide⟩
  have := (hsup {a, b} hd top hK).2 c le_rfl (by decide) a
  revert this
  decide

end Page70

/-! ### Page 86 (4.30) -/

section Page86

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Contree 𝔉)

/-- A subdivision of a least figure is least (C 5). -/
theorem isLeast_of_sd {K K' : 𝔉} (hK : ∀ L, K ≤ L) (h : A.sd K' K) : ∀ L, K' ≤ L := by
  have hd : Disj K' K := ⟨compat_iff.2 ⟨K', le_rfl, hK K'⟩, fun H _ hHK L => hHK.trans (hK L)⟩
  exact ((A.c5 K' K h K').1 hd).2 K' le_rfl le_rfl

open Classical in
/-- The family `H ↦ φ H` on `S`, extended by `H ↦ H` outside `S`. -/
noncomputable def extend {S : Set 𝔉} (φ : (H : S) → {H' // A.sd H' H}) (H : 𝔉) : 𝔉 :=
  if h : H ∈ S then (φ ⟨H, h⟩).val else H

theorem extend_of_mem {S : Set 𝔉} (φ : (H : S) → {H' // A.sd H' H}) {H : 𝔉} (h : H ∈ S) :
    extend A φ H = (φ ⟨H, h⟩).val := by
  simp [extend, h]

/-- The condition of C 8 holds for any family on pairwise disjoint figures. -/
theorem glue_cond {S : Set 𝔉} (hdisj : ∀ H ∈ S, ∀ H' ∈ S, H ≠ H' → Disj H H') (sub : 𝔉 → 𝔉) :
    ∀ H ∈ S, ∀ H' ∈ S, ∀ K, IsGLB {H, H'} K →
      ∀ K', (A.sd K' K ∧ K' ≤ sub H) ↔ (A.sd K' K ∧ K' ≤ sub H') := by
  intro H hH H' hH' K hK K'
  by_cases e : H = H'
  · rw [e]
  have hKb : ∀ L, K ≤ L := (hdisj H hH H' hH' e).2 K (hK.1 (by simp)) (hK.1 (by simp))
  exact ⟨fun h => ⟨h.1, isLeast_of_sd A hKb h.1 _⟩, fun h => ⟨h.1, isLeast_of_sd A hKb h.1 _⟩⟩

/-- **Cor.** (page 86) (4.30): for `F = ∐ Fᵢ` (the supremum of pairwise disjoint `Fᵢ ∈ S`),
`Subdiv(F) ≃ ∏ Subdiv(Fᵢ)`: `F' ↦ (F'|Fᵢ)` (C 6 (a)), inverse the gluing of C 8. -/
@[montpellier "156-4, 86"]
noncomputable def subdivEquiv {S : Set 𝔉} {F : 𝔉} (hS : IsLUB S F)
    (hdisj : ∀ H ∈ S, ∀ H' ∈ S, H ≠ H' → Disj H H') :
    {F' // A.sd F' F} ≃ ((H : S) → {H' // A.sd H' H}) where
  toFun F' H := ⟨(A.c6a F'.val F H F'.property (hS.1 H.property)).choose,
    (A.c6a F'.val F H F'.property (hS.1 H.property)).choose_spec.1.1⟩
  invFun φ := ⟨(A.c8 S (extend A φ) F hS
      (fun H hH => by rw [extend_of_mem A φ hH]; exact (φ ⟨H, hH⟩).property)
      (glue_cond A hdisj _)).choose,
    (A.c8 S (extend A φ) F hS
      (fun H hH => by rw [extend_of_mem A φ hH]; exact (φ ⟨H, hH⟩).property)
      (glue_cond A hdisj _)).choose_spec.2⟩
  left_inv F' := by
    apply Subtype.ext
    set φ : (H : S) → {H' // A.sd H' H} := fun H =>
      ⟨(A.c6a F'.val F H F'.property (hS.1 H.property)).choose,
        (A.c6a F'.val F H F'.property (hS.1 H.property)).choose_spec.1.1⟩ with hφ
    have hc := (A.c8 S (extend A φ) F hS
      (fun H hH => by rw [extend_of_mem A φ hH]; exact (φ ⟨H, hH⟩).property)
      (glue_cond A hdisj _)).choose_spec
    have hle : (A.c8 S (extend A φ) F hS
        (fun H hH => by rw [extend_of_mem A φ hH]; exact (φ ⟨H, hH⟩).property)
        (glue_cond A hdisj _)).choose ≤ F'.val := hc.1.2 fun _ ⟨H, hH, e⟩ => by
      rw [← e, extend_of_mem A φ hH]
      exact (A.c6a F'.val F H F'.property (hS.1 hH)).choose_spec.1.2
    exact (A.c6a F'.val F F F'.property le_rfl).unique ⟨hc.2, hle⟩ ⟨F'.property, le_rfl⟩
  right_inv φ := by
    funext H
    apply Subtype.ext
    have hc := (A.c8 S (extend A φ) F hS
      (fun H hH => by rw [extend_of_mem A φ hH]; exact (φ ⟨H, hH⟩).property)
      (glue_cond A hdisj _)).choose_spec
    have hHle : (φ H).val ≤ (A.c8 S (extend A φ) F hS
        (fun H hH => by rw [extend_of_mem A φ hH]; exact (φ ⟨H, hH⟩).property)
        (glue_cond A hdisj _)).choose := by
      have := hc.1.1 ⟨H.val, H.property, rfl⟩
      rwa [extend_of_mem A φ H.property] at this
    exact (A.c6a _ F H hc.2 (hS.1 H.property)).unique
      (A.c6a _ F H hc.2 (hS.1 H.property)).choose_spec.1 ⟨(φ H).property, hHle⟩

end Page86

end Depart5

namespace Depart4

variable {M : Type*} (C : Contree M)

/-! ### Pages 49–50 (4.41, 4.42) -/

section Page49

theorem disj_symm {F G : Set M} (h : Disj C.fig F G) : Disj C.fig G F :=
  ⟨by rw [Compat, Set.union_comm]; exact h.1, by rw [Set.inter_comm]; exact h.2⟩

/-- A subdivision of the empty figure is empty (C 5). -/
theorem eq_empty_of_sd_empty {K' : Set M} (h : C.Sd K' ∅) : K' = ∅ := by
  have hK' := (C.onFig _ _ h).1
  have hd : Disj C.fig K' ∅ := ⟨by rw [Compat, Set.union_empty]; exact hK', Set.inter_empty _⟩
  have := ((C.c5 K' ∅ h K' hK').1 hd).2
  rwa [Set.inter_self] at this

/-- The intersection of two figures is a figure (C 3, figures being closed for `≤`). -/
theorem inter_mem {H H' : Set M} (hH : H ∈ C.fig) (hH' : H' ∈ C.fig) : H ∩ H' ∈ C.fig :=
  C.c3 H hH _ Set.inter_subset_left fun _ hX _ hY =>
    ⟨mem_of_le hH hX.1 hY, mem_of_le hH' hX.2 hY⟩

/-- Gluing two subdivisions of disjoint figures (C 7). -/
theorem exists_glue_disj {F G F₁ G₁ : Set M} (hFG : Disj C.fig F G) (hF : F ∈ C.fig)
    (hG : G ∈ C.fig) (hF₁ : C.Sd F₁ F) (hG₁ : C.Sd G₁ G) :
    ∃ H, C.Sd H (F ∪ G) ∧ F₁ ⊆ H ∧ G₁ ⊆ H := by
  classical
  by_cases e : F = G
  · subst e
    have hF0 : F = ∅ := by simpa using hFG.2
    subst hF0
    rw [eq_empty_of_sd_empty C hF₁, eq_empty_of_sd_empty C hG₁]
    obtain ⟨H, hH, -⟩ := C.c7 (∅ ∪ ∅) (by rw [Set.union_empty]; exact hF) ∅ id (by simp)
      (by simp) (by simp) (by simp)
    exact ⟨H, hH.1, Set.empty_subset _, Set.empty_subset _⟩
  set sub : Set M → Set M := fun H => if H = F then F₁ else G₁ with hsub
  have hsF : sub F = F₁ := by simp [hsub]
  have hsG : sub G = G₁ := by simp [hsub, Ne.symm e]
  obtain ⟨H, hH, -⟩ := C.c7 (F ∪ G) hFG.1 {F, G} sub
    (by rintro _ (rfl | rfl) <;> assumption) (by simp)
    (by rintro _ (rfl | rfl) <;> simp only [hsF, hsG] <;> assumption)
    (by
      rintro H₁ hH₁ H₂ hH₂ K' hK'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hH₁ hH₂
      rcases hH₁ with rfl | rfl <;> rcases hH₂ with rfl | rfl
      · exact Iff.rfl
      · rw [hFG.2] at hK'
        rw [eq_empty_of_sd_empty C hK']
        simp
      · rw [Set.inter_comm, hFG.2] at hK'
        rw [eq_empty_of_sd_empty C hK']
        simp
      · exact Iff.rfl)
  exact ⟨H, hH.1, hsF ▸ hH.2 F (by simp), hsG ▸ hH.2 G (by simp)⟩

/-- **Cor** (page 49) (4.41): for disjoint figures `F`, `G` and figures `F' ≪ F`, `G' ≪ G`,
`F'` and `G'` are disjoint and `F' ∪ G' ≪ F ∪ G` (the page writes `G' ≪ F`). -/
@[montpellier "156-4, 49"]
theorem cor_p49 {F G F' G' : Set M} (hFG : Disj C.fig F G) (hF : F ∈ C.fig) (hG : G ∈ C.fig)
    (hF'f : F' ∈ C.fig) (hG'f : G' ∈ C.fig) (hF' : Raff C.Sd F' F) (hG' : Raff C.Sd G' G) :
    Disj C.fig F' G' ∧ Raff C.Sd (F' ∪ G') (F ∪ G) := by
  obtain ⟨F₁, hF₁, hF'F₁⟩ := hF'
  obtain ⟨G₁, hG₁, hG'G₁⟩ := hG'
  have hF₁f := (C.onFig _ _ hF₁).1
  have h1 : Disj C.fig G F₁ := (C.c5 F₁ F hF₁ G hG).1 (disj_symm C hFG)
  have h2 : Disj C.fig F₁ G₁ := (C.c5 G₁ G hG₁ F₁ hF₁f).1 (disj_symm C h1)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine C.c3 _ h2.1 _ (Set.union_subset_union hF'F₁ hG'G₁) fun X hX Y hY => ?_
    rcases hX with hX | hX
    · exact Or.inl (mem_of_le hF'f hX hY)
    · exact Or.inr (mem_of_le hG'f hX hY)
  · exact Set.eq_empty_of_subset_empty (h2.2 ▸ Set.inter_subset_inter hF'F₁ hG'G₁)
  · obtain ⟨H, hH, hF₁H, hG₁H⟩ := exists_glue_disj C hFG hF hG hF₁ hG₁
    exact ⟨H, hH, Set.union_subset (hF'F₁.trans hF₁H) (hG'G₁.trans hG₁H)⟩

/-- **Cor** (page 49) (4.41), for subdivisions: for disjoint `F`, `G`, `F' ≼ F` and `G' ≼ G`,
some subdivision of `F ∪ G` contains `F' ∪ G'` and induces `F'` on `F` and `G'` on `G` (C 6, C 7).
That it is `F' ∪ G'` is false under C 1 to C 7 (`Glue.not_cor_p49_sd`). -/
@[montpellier "156-4, 49"]
theorem cor_p49_sd {F G F' G' : Set M} (hFG : Disj C.fig F G) (hF : F ∈ C.fig) (hG : G ∈ C.fig)
    (hF' : C.Sd F' F) (hG' : C.Sd G' G) :
    ∃ H, C.Sd H (F ∪ G) ∧ F' ∪ G' ⊆ H ∧ (∀ K, C.Sd K F → K ⊆ H → K = F') ∧
      ∀ K, C.Sd K G → K ⊆ H → K = G' := by
  obtain ⟨H, hH, hF'H, hG'H⟩ := exists_glue_disj C hFG hF hG hF' hG'
  refine ⟨H, hH, Set.union_subset hF'H hG'H, fun K hK hKH => ?_, fun K hK hKH => ?_⟩
  · exact ((C.c6 H _ F hH hF Set.subset_union_left).1).unique ⟨hK, hKH⟩ ⟨hF', hF'H⟩
  · exact ((C.c6 H _ G hH hG Set.subset_union_right).1).unique ⟨hK, hKH⟩ ⟨hG', hG'H⟩

end Page49

section Page50

/-- **Cor** (page 50) (4.42): two subdivisions `F'`, `F''` of `F` are equal iff they induce the
same subdivision on every elementary sub-figure `F_X` (C 7, uniqueness). -/
@[montpellier "156-4, 50"]
theorem cor_p50 {F F' F'' : Set M} (hF : F ∈ C.fig) (h' : C.Sd F' F) (h'' : C.Sd F'' F) :
    F' = F'' ↔ ∀ X ∈ F, ∀ E, IsElem C.fig X E → ∀ G', C.Sd G' E → (G' ⊆ F' ↔ G' ⊆ F'') := by
  classical
  refine ⟨fun e _ _ _ _ _ _ => e ▸ Iff.rfl, fun hsame => ?_⟩
  set S : Set (Set M) := {E | ∃ X ∈ F, IsElem C.fig X E} with hS
  have hSfig : S ⊆ C.fig := fun _ ⟨_, _, hE⟩ => hE.1
  have hSsub : ∀ E ∈ S, E ⊆ F := fun _ ⟨_, hX, hE⟩ => hE.2.2 F hF hX
  have hU : ⋃₀ S = F := by
    refine Set.Subset.antisymm (Set.sUnion_subset hSsub) fun X hX => ?_
    obtain ⟨E, hE⟩ := C.c1.1 X
    exact ⟨E, ⟨X, hX, hE⟩, hE.2.1⟩
  -- the subdivision induced by `F'` on a sub-figure
  have hind : ∀ E, ∃ G', E ∈ C.fig → E ⊆ F → C.Sd G' E ∧ G' ⊆ F' := by
    intro E
    by_cases hE : E ∈ C.fig ∧ E ⊆ F
    · obtain ⟨G', hG', -⟩ := (C.c6 F' F E h' hE.1 hE.2).1
      exact ⟨G', fun _ _ => hG'⟩
    · exact ⟨E, fun h1 h2 => absurd ⟨h1, h2⟩ hE⟩
  choose sub hsub using hind
  have hsubS : ∀ E ∈ S, C.Sd (sub E) E ∧ sub E ⊆ F' := fun E hE =>
    hsub E (hSfig hE) (hSsub E hE)
  -- the induced subdivisions agree on intersections
  have key : ∀ H ∈ S, ∀ H' ∈ S, ∀ K', C.Sd K' (H ∩ H') → K' ⊆ sub H → K' ⊆ sub H' := by
    intro H hH H' hH' K' hK' hKH
    have hHf := hSfig hH
    have hH'f := hSfig hH'
    have hI := inter_mem C hHf hH'f
    have hIF : H ∩ H' ⊆ F := Set.inter_subset_left.trans (hSsub H hH)
    obtain ⟨K₂, ⟨hK₂, hK₂H'⟩, -⟩ :=
      (C.c6 (sub H') H' (H ∩ H') (hsubS H' hH').1 hI Set.inter_subset_right).1
    have hu := (C.c6 F' F (H ∩ H') h' hI hIF).1
    have e : K' = K₂ := hu.unique ⟨hK', hKH.trans (hsubS H hH).2⟩
      ⟨hK₂, hK₂H'.trans (hsubS H' hH').2⟩
    exact e ▸ hK₂H'
  obtain ⟨F₀, -, hu⟩ := C.c7 F hF S sub hSfig hU (fun E hE => (hsubS E hE).1)
    fun H hH H' hH' K' hK' =>
      ⟨key H hH H' hH' K' hK', key H' hH' H hH K' (Set.inter_comm H H' ▸ hK')⟩
  have e1 := hu F' ⟨h', fun E hE => (hsubS E hE).2⟩
  have e2 := hu F'' ⟨h'', fun E hE => by
    obtain ⟨X, hX, hEX⟩ := hE
    exact (hsame X hX E hEX (sub E) (hsubS E ⟨X, hX, hEX⟩).1).1 (hsubS E ⟨X, hX, hEX⟩).2⟩
  exact e1.trans e2.symm

end Page50

/-! ### Page 47, Cor. 2 (4.21) -/

section Page47

variable {M : Type*} {fig : Set (Set M)} {Sd : Set M → Set M → Prop}

/-- **Cor. 2** (page 47) (4.21), reflexivity, when `Σ` is reflexive on figures. -/
theorem raff_refl (hrefl : ∀ F ∈ fig, Sd F F) {F : Set M} (hF : F ∈ fig) : Raff Sd F F :=
  ⟨F, hrefl F hF, le_rfl⟩

/-- **Cor. 2** (page 47) (4.21), transitivity, when `Σ` is transitive: by C 4 (the corrected
form), as the page announces (« pour ceci on va poser C 4 »). -/
theorem raff_trans (hon : OnFig fig Sd) (h4 : C4 fig Sd)
    (htrans : ∀ F G H, Sd F G → Sd G H → Sd F H) {G F K : Set M} (hGF : Raff Sd G F)
    (hFK : Raff Sd F K) : Raff Sd G K := by
  obtain ⟨F₁, hF₁, hGF₁⟩ := hGF
  obtain ⟨K₁, hK₁, hFK₁⟩ := hFK
  obtain ⟨K₂, hK₂, hF₁K₂⟩ :=
    (h4 K₁ (hon _ _ hK₁).1 F (hon _ _ hF₁).2 hFK₁ F₁ hF₁).1
  exact ⟨K₂, htrans _ _ _ hK₂ hK₁, hGF₁.trans hF₁K₂⟩

end Page47

/-! ### The contrée `Swap`

Two points `0`, `1`, three figures `∅`, `{0}`, `{1}` (the points are not compatible), and
`Σ = {(∅, ∅), ({0}, {1}), ({1}, {0})}`: each point « subdivides » the other. -/

namespace Swap

/-- The three figures, by index. -/
def figIdx : Fin 3 → Finset (Fin 2) := ![∅, {0}, {1}]

/-- The figure of an index. -/
def figOf (i : Fin 3) : Set (Fin 2) := (figIdx i : Set (Fin 2))

/-- The figures. -/
def fig : Set (Set (Fin 2)) := Set.range figOf

/-- The subdivision on indices: `∅ ≼ ∅`, `{0} ≼ {1}`, `{1} ≼ {0}`. -/
def partner : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The subdivision on figures. -/
def Sd (S T : Set (Fin 2)) : Prop := ∃ i j, i = partner j ∧ S = figOf i ∧ T = figOf j

/-- The elementary figure of each point, by index. -/
def elem : Fin 2 → Fin 3 := ![1, 2]

theorem figOf_inj {i j : Fin 3} : figOf i = figOf j ↔ i = j := by
  rw [figOf, figOf, Finset.coe_inj]
  revert i j
  decide +kernel

theorem figOf_subset {i j : Fin 3} : figOf i ⊆ figOf j ↔ figIdx i ⊆ figIdx j :=
  Finset.coe_subset

theorem sd_right {S : Set (Fin 2)} {j : Fin 3} : Sd S (figOf j) ↔ S = figOf (partner j) :=
  ⟨fun ⟨_, _, h, hS, hj⟩ => figOf_inj.1 hj ▸ h ▸ hS, fun h => ⟨_, j, rfl, h, rfl⟩⟩

theorem isElem_iff (X : Fin 2) (E : Set (Fin 2)) : IsElem fig X E ↔ E = figOf (elem X) := by
  have hmin : ∀ (X : Fin 2) (j : Fin 3), X ∈ figIdx j → figIdx (elem X) ⊆ figIdx j := by
    decide +kernel
  have hmem : ∀ X : Fin 2, X ∈ figIdx (elem X) := by decide +kernel
  constructor
  · rintro ⟨⟨i, rfl⟩, hX, h⟩
    refine Set.Subset.antisymm (h _ ⟨elem X, rfl⟩ (hmem X)) ?_
    exact figOf_subset.2 (hmin X i hX)
  · rintro rfl
    refine ⟨⟨elem X, rfl⟩, hmem X, ?_⟩
    rintro G ⟨j, rfl⟩ hX
    exact figOf_subset.2 (hmin X j hX)

theorem le_iff (Y X : Fin 2) : Le fig Y X ↔ Y ∈ figIdx (elem X) :=
  ⟨fun ⟨_, hE, hY⟩ => by rw [isElem_iff] at hE; subst hE; exact hY,
    fun h => ⟨_, (isElem_iff X _).2 rfl, h⟩⟩

theorem mem_fig_coe (s : Finset (Fin 2)) : (s : Set (Fin 2)) ∈ fig ↔ ∃ k, figIdx k = s := by
  simp only [fig, Set.mem_range, figOf, Finset.coe_inj]

theorem compat_iff (i j : Fin 3) :
    Compat fig (figOf i) (figOf j) ↔ ∃ k, figIdx k = figIdx i ∪ figIdx j := by
  rw [Compat, figOf, figOf, ← Finset.coe_union, mem_fig_coe]

theorem compatM_iff (X Y : Fin 2) :
    CompatM fig X Y ↔ ∃ k, figIdx k = figIdx (elem X) ∪ figIdx (elem Y) := by
  rw [← compat_iff]
  constructor
  · rintro ⟨E, E', hE, hE', h⟩
    rw [isElem_iff] at hE hE'
    exact hE ▸ hE' ▸ h
  · exact fun h => ⟨_, _, (isElem_iff X _).2 rfl, (isElem_iff Y _).2 rfl, h⟩

theorem raff_iff (i j : Fin 3) :
    Raff Sd (figOf i) (figOf j) ↔ figIdx i ⊆ figIdx (partner j) := by
  constructor
  · rintro ⟨F', hF', h⟩
    rw [sd_right.1 hF'] at h
    exact figOf_subset.1 h
  · exact fun h => ⟨_, sd_right.2 rfl, figOf_subset.2 h⟩

theorem raffM_iff (X : Fin 2) (j : Fin 3) :
    RaffM fig Sd X (figOf j) ↔ figIdx (elem X) ⊆ figIdx (partner j) := by
  rw [← raff_iff]
  constructor
  · rintro ⟨E, hE, h⟩
    rw [isElem_iff] at hE
    exact hE ▸ h
  · exact fun h => ⟨_, (isElem_iff X _).2 rfl, h⟩

theorem disj_iff (i j : Fin 3) :
    Disj fig (figOf i) (figOf j) ↔ (∃ k, figIdx k = figIdx i ∪ figIdx j) ∧
      figIdx i ∩ figIdx j = ∅ := by
  rw [Disj, compat_iff, figOf, figOf, ← Finset.coe_inter, Finset.coe_eq_empty]

/-- The model is a contrée of the fourth start: C 1 to C 7 hold. -/
def contree : Contree (Fin 2) where
  fig := fig
  Sd := Sd
  onFig := fun _ _ ⟨i, j, _, hi, hj⟩ => ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩
  c1 := by
    refine ⟨fun X => ⟨_, (isElem_iff X _).2 rfl⟩, fun X Y E hX hY => ?_⟩
    rw [isElem_iff] at hX hY
    have := figOf_inj.1 (hX.symm.trans hY)
    clear hX hY
    revert this
    revert X Y
    decide +kernel
  c2 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [compat_iff]
    simp only [compatM_iff, figOf, Finset.mem_coe]
    revert i j
    decide +kernel
  c3 := by
    rintro _ ⟨i, rfl⟩ F' hF' hcl
    obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 2), (s : Set (Fin 2)) = F' :=
      ⟨F'.toFinite.toFinset, by simp⟩
    rw [mem_fig_coe]
    have hs : s ⊆ figIdx i := Finset.coe_subset.1 hF'
    have hc : ∀ X ∈ s, ∀ Y, Y ∈ figIdx (elem X) → Y ∈ s :=
      fun X hX Y hY => hcl X hX Y ((le_iff Y X).2 hY)
    clear hF' hcl
    revert hs hc
    revert i s
    decide +kernel
  c4 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hji G' hG'
    rw [sd_right] at hG'
    subst hG'
    have key : ∀ i j : Fin 3, figIdx j ⊆ figIdx i →
        figIdx (partner j) ⊆ figIdx (partner i) ∧ figIdx (partner j) ∩ figIdx i ⊆ figIdx j := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key i j (figOf_subset.1 hji)
    refine ⟨⟨_, sd_right.2 rfl, figOf_subset.2 h1⟩, ?_⟩
    rw [figOf, figOf, figOf, ← Finset.coe_inter]
    exact Finset.coe_subset.2 h2
  c5 := by
    rintro F' F ⟨i, j, rfl, rfl, rfl⟩ _ ⟨k, rfl⟩
    rw [disj_iff, disj_iff]
    revert j k
    decide +kernel
  c6 := by
    rintro F' F G ⟨_, j, rfl, rfl, rfl⟩ ⟨k, rfl⟩ hkj
    have key : ∀ j k : Fin 3, figIdx k ⊆ figIdx j →
        figIdx (partner k) ⊆ figIdx (partner j) ∧
          figIdx (partner k) = (figIdx (partner j)).filter fun X =>
            figIdx (elem X) ⊆ figIdx (partner k) := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key j k (figOf_subset.1 hkj)
    refine ⟨⟨figOf (partner k), ⟨sd_right.2 rfl, figOf_subset.2 h1⟩, ?_⟩, ?_⟩
    · rintro G' ⟨hG', -⟩
      exact sd_right.1 hG'
    · intro G' hG' _
      rw [sd_right.1 hG']
      ext X
      rw [Set.mem_sep_iff, raffM_iff]
      simp only [figOf, Finset.mem_coe]
      rw [Finset.ext_iff] at h2
      rw [h2 X, Finset.mem_filter]
  c7 := by
    rintro _ ⟨i, rfl⟩ S sub hSfig hU hsub -
    have key : ∀ i j : Fin 3, figIdx j ⊆ figIdx i → figIdx (partner j) ⊆ figIdx (partner i) := by
      decide +kernel
    refine ⟨figOf (partner i), ⟨sd_right.2 rfl, fun H hH => ?_⟩, fun F' hF' => sd_right.1 hF'.1⟩
    obtain ⟨j, rfl⟩ := hSfig hH
    rw [sd_right.1 (hsub _ hH)]
    exact figOf_subset.2 (key i j (figOf_subset.1 (hU ▸ Set.subset_sUnion_of_mem hH)))

/-- **Cor. 2 of page 47 fails as stated** (4.21): in the contrée `Swap` of the fourth start
(C 1 to C 7 hold, `Σ` is not reflexive), the figure `{0}` does not refine itself, so `≪` is not
reflexive. -/
theorem not_cor2_p47 : ¬ ∀ F ∈ contree.fig, Raff contree.Sd F F := by
  intro h
  have := (raff_iff 1 1).1 (h (figOf 1) ⟨1, rfl⟩)
  revert this
  decide

end Swap

/-! ### The contrée `Glue`

Three points `0`, `1`, `2` with `2 < 1`, `0` compatible with `1` and `2`; six figures `∅`, `{0}`,
`{2}`, `{0, 2}`, `{2, 1}`, `{0, 2, 1}` (the parts closed for `≤`), and `Σ` the function
`{2, 1} ↦ {2}`, every other figure ↦ itself. The figures `{0}` and `{2, 1}` are disjoint, with
subdivisions `{0}` and `{2}`, but `{0} ∪ {2}` is not a subdivision of `{0, 2, 1}`. -/

namespace Glue

/-- The six figures, by index. -/
def figIdx : Fin 6 → Finset (Fin 3) := ![∅, {0}, {2}, {0, 2}, {2, 1}, {0, 2, 1}]

/-- The figure of an index. -/
def figOf (i : Fin 6) : Set (Fin 3) := (figIdx i : Set (Fin 3))

/-- The figures. -/
def fig : Set (Set (Fin 3)) := Set.range figOf

/-- The subdivision on indices: `{2} ≼ {2, 1}`, and every other figure subdivides only itself. -/
def partner : Fin 6 → Fin 6 := ![0, 1, 2, 3, 2, 5]

/-- The subdivision on figures. -/
def Sd (S T : Set (Fin 3)) : Prop := ∃ i j, i = partner j ∧ S = figOf i ∧ T = figOf j

/-- The elementary figure of each point, by index. -/
def elem : Fin 3 → Fin 6 := ![1, 4, 2]

theorem figOf_inj {i j : Fin 6} : figOf i = figOf j ↔ i = j := by
  rw [figOf, figOf, Finset.coe_inj]
  revert i j
  decide +kernel

theorem figOf_subset {i j : Fin 6} : figOf i ⊆ figOf j ↔ figIdx i ⊆ figIdx j :=
  Finset.coe_subset

theorem sd_right {S : Set (Fin 3)} {j : Fin 6} : Sd S (figOf j) ↔ S = figOf (partner j) :=
  ⟨fun ⟨_, _, h, hS, hj⟩ => figOf_inj.1 hj ▸ h ▸ hS, fun h => ⟨_, j, rfl, h, rfl⟩⟩

theorem isElem_iff (X : Fin 3) (E : Set (Fin 3)) : IsElem fig X E ↔ E = figOf (elem X) := by
  have hmin : ∀ (X : Fin 3) (j : Fin 6), X ∈ figIdx j → figIdx (elem X) ⊆ figIdx j := by
    decide +kernel
  have hmem : ∀ X : Fin 3, X ∈ figIdx (elem X) := by decide +kernel
  constructor
  · rintro ⟨⟨i, rfl⟩, hX, h⟩
    refine Set.Subset.antisymm (h _ ⟨elem X, rfl⟩ (hmem X)) ?_
    exact figOf_subset.2 (hmin X i hX)
  · rintro rfl
    refine ⟨⟨elem X, rfl⟩, hmem X, ?_⟩
    rintro G ⟨j, rfl⟩ hX
    exact figOf_subset.2 (hmin X j hX)

theorem le_iff (Y X : Fin 3) : Le fig Y X ↔ Y ∈ figIdx (elem X) :=
  ⟨fun ⟨_, hE, hY⟩ => by rw [isElem_iff] at hE; subst hE; exact hY,
    fun h => ⟨_, (isElem_iff X _).2 rfl, h⟩⟩

theorem mem_fig_coe (s : Finset (Fin 3)) : (s : Set (Fin 3)) ∈ fig ↔ ∃ k, figIdx k = s := by
  simp only [fig, Set.mem_range, figOf, Finset.coe_inj]

theorem compat_iff (i j : Fin 6) :
    Compat fig (figOf i) (figOf j) ↔ ∃ k, figIdx k = figIdx i ∪ figIdx j := by
  rw [Compat, figOf, figOf, ← Finset.coe_union, mem_fig_coe]

theorem compatM_iff (X Y : Fin 3) :
    CompatM fig X Y ↔ ∃ k, figIdx k = figIdx (elem X) ∪ figIdx (elem Y) := by
  rw [← compat_iff]
  constructor
  · rintro ⟨E, E', hE, hE', h⟩
    rw [isElem_iff] at hE hE'
    exact hE ▸ hE' ▸ h
  · exact fun h => ⟨_, _, (isElem_iff X _).2 rfl, (isElem_iff Y _).2 rfl, h⟩

theorem raff_iff (i j : Fin 6) :
    Raff Sd (figOf i) (figOf j) ↔ figIdx i ⊆ figIdx (partner j) := by
  constructor
  · rintro ⟨F', hF', h⟩
    rw [sd_right.1 hF'] at h
    exact figOf_subset.1 h
  · exact fun h => ⟨_, sd_right.2 rfl, figOf_subset.2 h⟩

theorem raffM_iff (X : Fin 3) (j : Fin 6) :
    RaffM fig Sd X (figOf j) ↔ figIdx (elem X) ⊆ figIdx (partner j) := by
  rw [← raff_iff]
  constructor
  · rintro ⟨E, hE, h⟩
    rw [isElem_iff] at hE
    exact hE ▸ h
  · exact fun h => ⟨_, (isElem_iff X _).2 rfl, h⟩

theorem disj_iff (i j : Fin 6) :
    Disj fig (figOf i) (figOf j) ↔ (∃ k, figIdx k = figIdx i ∪ figIdx j) ∧
      figIdx i ∩ figIdx j = ∅ := by
  rw [Disj, compat_iff, figOf, figOf, ← Finset.coe_inter, Finset.coe_eq_empty]

/-- The model is a contrée of the fourth start: C 1 to C 7 hold, C 4 in its corrected form. -/
def contree : Contree (Fin 3) where
  fig := fig
  Sd := Sd
  onFig := fun _ _ ⟨i, j, _, hi, hj⟩ => ⟨⟨i, hi.symm⟩, ⟨j, hj.symm⟩⟩
  c1 := by
    refine ⟨fun X => ⟨_, (isElem_iff X _).2 rfl⟩, fun X Y E hX hY => ?_⟩
    rw [isElem_iff] at hX hY
    have := figOf_inj.1 (hX.symm.trans hY)
    clear hX hY
    revert this
    revert X Y
    decide +kernel
  c2 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [compat_iff]
    simp only [compatM_iff, figOf, Finset.mem_coe]
    revert i j
    decide +kernel
  c3 := by
    rintro _ ⟨i, rfl⟩ F' hF' hcl
    obtain ⟨s, rfl⟩ : ∃ s : Finset (Fin 3), (s : Set (Fin 3)) = F' :=
      ⟨F'.toFinite.toFinset, by simp⟩
    rw [mem_fig_coe]
    have hs : s ⊆ figIdx i := Finset.coe_subset.1 hF'
    have hc : ∀ X ∈ s, ∀ Y, Y ∈ figIdx (elem X) → Y ∈ s :=
      fun X hX Y hY => hcl X hX Y ((le_iff Y X).2 hY)
    clear hF' hcl
    revert hs hc
    revert i s
    decide +kernel
  c4 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hji G' hG'
    rw [sd_right] at hG'
    subst hG'
    have key : ∀ i j : Fin 6, figIdx j ⊆ figIdx i →
        figIdx (partner j) ⊆ figIdx (partner i) ∧ figIdx (partner j) ∩ figIdx i ⊆ figIdx j := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key i j (figOf_subset.1 hji)
    refine ⟨⟨_, sd_right.2 rfl, figOf_subset.2 h1⟩, ?_⟩
    rw [figOf, figOf, figOf, ← Finset.coe_inter]
    exact Finset.coe_subset.2 h2
  c5 := by
    rintro F' F ⟨i, j, rfl, rfl, rfl⟩ _ ⟨k, rfl⟩
    rw [disj_iff, disj_iff]
    revert j k
    decide +kernel
  c6 := by
    rintro F' F G ⟨_, j, rfl, rfl, rfl⟩ ⟨k, rfl⟩ hkj
    have key : ∀ j k : Fin 6, figIdx k ⊆ figIdx j →
        figIdx (partner k) ⊆ figIdx (partner j) ∧
          figIdx (partner k) = (figIdx (partner j)).filter fun X =>
            figIdx (elem X) ⊆ figIdx (partner k) := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key j k (figOf_subset.1 hkj)
    refine ⟨⟨figOf (partner k), ⟨sd_right.2 rfl, figOf_subset.2 h1⟩, ?_⟩, ?_⟩
    · rintro G' ⟨hG', -⟩
      exact sd_right.1 hG'
    · intro G' hG' _
      rw [sd_right.1 hG']
      ext X
      rw [Set.mem_sep_iff, raffM_iff]
      simp only [figOf, Finset.mem_coe]
      rw [Finset.ext_iff] at h2
      rw [h2 X, Finset.mem_filter]
  c7 := by
    rintro _ ⟨i, rfl⟩ S sub hSfig hU hsub -
    have key : ∀ i j : Fin 6, figIdx j ⊆ figIdx i → figIdx (partner j) ⊆ figIdx (partner i) := by
      decide +kernel
    refine ⟨figOf (partner i), ⟨sd_right.2 rfl, fun H hH => ?_⟩, fun F' hF' => sd_right.1 hF'.1⟩
    obtain ⟨j, rfl⟩ := hSfig hH
    rw [sd_right.1 (hsub _ hH)]
    exact figOf_subset.2 (key i j (figOf_subset.1 (hU ▸ Set.subset_sUnion_of_mem hH)))

/-- `{0}` and `{2, 1}` are disjoint figures. -/
theorem disj_1_4 : Disj contree.fig (figOf 1) (figOf 4) :=
  (disj_iff 1 4).2 (by decide +kernel)

theorem union_1_4 : figOf 1 ∪ figOf 4 = figOf 5 := by
  rw [figOf, figOf, figOf, ← Finset.coe_union]
  exact Finset.coe_inj.2 (by decide +kernel)

theorem union_1_2 : figOf 1 ∪ figOf 2 = figOf 3 := by
  rw [figOf, figOf, figOf, ← Finset.coe_union]
  exact Finset.coe_inj.2 (by decide +kernel)

/-- **Cor (page 49) (4.41), for subdivisions, fails in its last clause** under C 1 to C 7, C 4 in
its corrected form: in `Glue`, `{0} ≼ {0}` and `{2} ≼ {2, 1}` for the disjoint figures `{0}`,
`{2, 1}`, and `{0} ∪ {2}` is not a subdivision of `{0} ∪ {2, 1}`. The page draws it from C 4 as
first written (« `G' ∪ (F ∖ G)` est une subdivision »), which fails here: `{2} ∪ {0}` does not
subdivide `{0, 2, 1}`. -/
@[montpellier "156-4, 49"]
theorem not_cor_p49_sd : Disj contree.fig (figOf 1) (figOf 4) ∧ contree.Sd (figOf 1) (figOf 1) ∧
    contree.Sd (figOf 2) (figOf 4) ∧ ¬ contree.Sd (figOf 1 ∪ figOf 2) (figOf 1 ∪ figOf 4) := by
  refine ⟨disj_1_4, sd_right.2 rfl, sd_right.2 rfl, ?_⟩
  rw [union_1_2, union_1_4]
  intro h
  exact absurd (figOf_inj.1 (sd_right.1 h)) (by decide)

end Glue

/-- **Cor (page 49) (4.41)**: under C 1 to C 7 (C 4 corrected), for disjoint `F`, `G` and
subdivisions `F' ≼ F`, `G' ≼ G`, `F' ∪ G'` need not be a subdivision of `F ∪ G`
(`Glue.not_cor_p49_sd`); the glued subdivision contains it (`cor_p49_sd`). -/
theorem cor_p49_sd_union_false :
    ¬ ∀ (M : Type) (C : Contree M) (F G F' G' : Set M), Disj C.fig F G → F ∈ C.fig →
      G ∈ C.fig → C.Sd F' F → C.Sd G' G → C.Sd (F' ∪ G') (F ∪ G) := fun h =>
  Glue.not_cor_p49_sd.2.2.2 (h (Fin 3) Glue.contree _ _ _ _ Glue.disj_1_4 ⟨1, rfl⟩ ⟨4, rfl⟩
    Glue.not_cor_p49_sd.2.1 Glue.not_cor_p49_sd.2.2.1)

end Depart4

end Grothendieck.Folder156_4
