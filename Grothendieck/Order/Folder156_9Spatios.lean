/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Order.Closure
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.TFAE
import Grothendieck.Attr

/-!
# Folder 156-9, pages 71–110: dispositions, spatios, and the orthomodular law

Chapter IX of *Vers une géométrie des formes* (July 1986). A *disposition* (page 75) is a set `E`
with a symmetric relation `x |o| y` such that an element disjoint from itself is disjoint from
everything; its *supports* are the parts `A = supp° A`, where `supp° = cosupp° ∘ cosupp°` and
`cosupp° A` is the set of elements disjoint from all of `A`. A *spatios* (page 77) is a complete
lattice with an order-reversing involution `∁` such that `x ∧ ∁ x = 0`: in current terms, a
complete ortholattice; a disposition is an orthogonality space, and its supports are the closed
sets of the polarity. The statements are formalised in the order of the pages, with the
numbering of the register `docs/geometrie-des-formes/chapter-9-spatios.md`.

## Main results

* 9.9, page 71. `lemme_p71`, `lemme_p71_injective`: a map `Σ_E → Σ_E'` commuting with arbitrary
  Sup is `S ↦ Sup_{x ∈ S} α(x)` with `α = α_* ∘ σ_E`, hence is determined by `α`.
  `P71Bijection` is the bijection the page announces between such maps and all maps
  `E → Σ_E'`; `lemme_p71_not_bijective` refutes it (`σ_E` need not be injective).
* Page 78. `Disposition.instSpatios`: `(Σ_E, ⊆, cosupp°)` is a spatios.
* 9.10, page 79. `prop1`: for a spatios with its canonical disposition `x |o| y ↔ x ≤ ∁ y`,
  `σ : x ↦ supp° {x} = {y | y ≤ x}` is an isomorphism of spatios `Σ ≃ Σ_Σ` (`prop1Iso`), with
  inverse `S ↦ Sup S`.
* 9.11, pages 80–83. `prop2`: a map `α : E → Σ` induces an isomorphism of spatios `Σ_E ≃ Σ`
  extending it iff a) `α` respects the disjunction exactly and b) `α(E)` is dense for the Sup;
  `prop2_unique`: the isomorphism is `A ↦ Sup_{x ∈ A} α(x)`. The page writes `σ` for `α` in the
  diagram and in a) (both transcriptions); the proof of `β ∘ α̃ = id` is done directly, by the
  same inequalities as the page's appeal to its lemma of page 82.
* 9.12, page 82. `lemme_p82`.
* 9.14, page 85. `lemme_p85`: `ξ = Sup S'` tested on a dense part.
* 9.15, page 86. `cor2_p86`: under a), b) iff `β : S ↦ {x | α(x) ≤ S}` maps `Σ` into `Σ_E`
  injectively.
* 9.24, page 108. `lemme2`: for `b ≤ c` in a non-trivial spatios, the four conditions are
  equivalent, (iv) being the relations `∁(α ∨ β) = γ`, `∁(β ∨ γ) = α`, `∁(γ ∨ α) = β` with
  `α = b`, `β = c ∧ ∁ b`, `γ = ∁ c`. Condition (ii) needs `Σ` non-trivial: `lemme2_ii_unit`.
  The last line of (iv), `Lemme2ivPage`, as our transcription reads it (`∁ α ∧ (γ ∨ α) = γ`,
  `∁ β ∧ (γ ∨ α) = α`, the second `∧` missing on the page), holds iff Lemme 1 holds and `c = 1`
  (`lemme2_iv_page_iff`), so it is not equivalent to (i) (`lemme2_iv_page_false`, `b = c = 0`).
  The second transcription (Book V) reads `∁ γ` instead of `∁ β` in the second equation; that
  line is equivalent to (iii) (`lemme2_iv_variant_iff`).
* 9.25, pages 108–110. `corollaire_p108`: the orthomodular law, « every `b ≤ c` generates a
  Boolean subalgebra », « any two disjoint elements do », « any finite family of pairwise
  disjoint elements does » are equivalent.

« Generates a Boolean subalgebra » (`GeneratesBoolean`) is formalised as: the elements generated
by `∨`, `∧`, `∁` form a distributive lattice; `∁` is then a complement there by Spat 3.

## Not formalised here

* 9.8 (page 49, the atelier axioms Atspat 1–3), 9.13 (Corollaire 1, five forms of density; its
  condition (ii) is unfinished on the page), 9.16–9.19.
* The NB of Lemme 2 on the value of `n`, and the cardinals in parentheses in (iii) of the
  corollary of page 108.

## The two transcriptions

They agree on the statements treated here, except: page 108, (iv), where our transcription has
`∁(β)` and the second one `∁(β|γ)` with `γ` as first reading, and « engendrent une sous-alg. de
Boole … satisfaisant aux relations » against « … ou encore, on a les relations » (the second makes
the relations the whole of (iv), as formalised here); the label (iiii) of the corollary is
« (iii!) » in the second. Throughout pages 76–87 the second transcription reads « disjoncteur »,
« structure de disjonction » where ours reads « disposition ».

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter IX (July 1986), Folder 156-9,
  pp. 71–110 (reading `transcripts/156-9/156-9.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_9

/-! ### Dispositions (pages 60–61 and 75) -/

/-- A *disposition* (page 75): a set `E` with a relation `x |o| y` (« disjoint ») that is
symmetric (Disp 1) and such that an element disjoint from itself is disjoint from everything
(Disp 2). The current name of the antireflexive ones is *orthogonality space*. -/
structure Disposition (E : Type*) where
  /-- The disjunction `x |o| y`. -/
  disj : E → E → Prop
  /-- Disp 1: `x |o| y → y |o| x`. -/
  disp1 : ∀ {x y}, disj x y → disj y x
  /-- Disp 2: `x |o| x → x |o| y` for all `y`. -/
  disp2 : ∀ {x y}, disj x x → disj x y

namespace Disposition

variable {E : Type*} (D : Disposition E)

/-- `cosupp° A`: the elements disjoint from every element of `A`. -/
def cosupp (A : Set E) : Set E := {x | ∀ y ∈ A, D.disj x y}

/-- `supp° A = cosupp° (cosupp° A)`, the support of `A`. -/
def supp (A : Set E) : Set E := D.cosupp (D.cosupp A)

variable {D}

lemma cosupp_anti {A B : Set E} (h : A ⊆ B) : D.cosupp B ⊆ D.cosupp A :=
  fun _ hx y hy => hx y (h hy)

lemma subset_supp (A : Set E) : A ⊆ D.supp A :=
  fun x hx _ hy => D.disp1 (hy x hx)

lemma cosupp_supp (A : Set E) : D.cosupp (D.supp A) = D.cosupp A :=
  Set.Subset.antisymm (cosupp_anti (subset_supp A)) (subset_supp _)

lemma supp_supp (A : Set E) : D.supp (D.supp A) = D.supp A :=
  congrArg D.cosupp (cosupp_supp A)

lemma supp_cosupp (A : Set E) : D.supp (D.cosupp A) = D.cosupp A :=
  cosupp_supp A

variable (D)

/-- `supp°` as a closure operator on the parts of `E`. -/
def closure : ClosureOperator (Set E) :=
  ClosureOperator.mk' D.supp (fun _ _ h => cosupp_anti (cosupp_anti h)) subset_supp
    (fun A => (supp_supp A).le)

/-- `Σ_E`, the supports of `E`: the parts `S` with `supp° S = S`, ordered by inclusion. -/
abbrev Supports : Type _ := D.closure.Closeds

instance : CompleteLattice D.Supports := D.closure.gi.liftCompleteLattice

/-- `σ_E(x) = supp° {x}`, as a support. -/
def sigma (x : E) : D.Supports := ⟨D.supp {x}, supp_supp _⟩

variable {D}

lemma supp_val (A : D.Supports) : D.supp A.val = A.val := A.property

lemma le_iff_subset {A B : D.Supports} : A ≤ B ↔ A.val ⊆ B.val := Iff.rfl

lemma supp_subset {A : Set E} {B : D.Supports} (h : A ⊆ B.val) : D.supp A ⊆ B.val := by
  rw [← supp_val B]; exact cosupp_anti (cosupp_anti h)

lemma sigma_val (x : E) : (D.sigma x).val = D.supp {x} := rfl

lemma mem_sigma (x : E) : x ∈ (D.sigma x).val := subset_supp _ rfl

/-- Every support is the Sup of the `σ_E(x)`, `x ∈ A` (page 71). -/
lemma iSup_sigma (A : D.Supports) : A = ⨆ x ∈ A.val, D.sigma x := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun x hx => supp_subset ?_)
  · exact (le_iSup₂ (f := fun x (_ : x ∈ A.val) => D.sigma x) x hx : _) (mem_sigma x)
  · simpa using hx

lemma sigma_le_iff {x : E} {A : D.Supports} : D.sigma x ≤ A ↔ x ∈ A.val :=
  ⟨fun h => h (mem_sigma x), fun h => supp_subset (by simpa using h)⟩

end Disposition

/-! ### The lemma of page 71: maps commuting with Sup -/

section Page71

variable {E E' : Type*} {D : Disposition E} {D' : Disposition E'}

/-- **Lemme (page 71), the formula.** A map `α_* : Σ_E → Σ_E'` commuting with arbitrary Sup is
`α_*(S) = Sup_{x ∈ S} α(x)`, with `α = α_* ∘ σ_E`. -/
@[montpellier "156-9, 71"]
theorem lemme_p71 (φ : D.Supports → D'.Supports) (hφ : ∀ F, φ (sSup F) = sSup (φ '' F))
    (A : D.Supports) : φ A = ⨆ x ∈ A.val, φ (D.sigma x) := by
  conv_lhs => rw [Disposition.iSup_sigma A, ← sSup_image, hφ, Set.image_image]
  rw [sSup_image]

/-- **Lemme (page 71), the injection.** A map `Σ_E → Σ_E'` commuting with arbitrary Sup is
determined by its composite with `σ_E`. -/
@[montpellier "156-9, 71"]
theorem lemme_p71_injective (φ ψ : D.Supports → D'.Supports)
    (hφ : ∀ F, φ (sSup F) = sSup (φ '' F)) (hψ : ∀ F, ψ (sSup F) = sSup (ψ '' F))
    (h : ∀ x, φ (D.sigma x) = ψ (D.sigma x)) : φ = ψ := by
  funext A
  rw [lemme_p71 φ hφ, lemme_p71 ψ hψ]
  simp only [h]

/-- The bijection announced on page 71: every map `α : E → Σ_E'` is `α_* ∘ σ_E` for exactly one
`α_* : Σ_E → Σ_E'` commuting with arbitrary Sup. -/
@[montpellier "156-9, 71"]
def P71Bijection (D : Disposition E) (D' : Disposition E') : Prop :=
  ∀ α : E → D'.Supports, ∃! φ : D.Supports → D'.Supports,
    (∀ F, φ (sSup F) = sSup (φ '' F)) ∧ ∀ x, φ (D.sigma x) = α x

/-- The disposition where no two elements are disjoint. -/
def noDisj (E : Type*) : Disposition E where
  disj _ _ := False
  disp1 h := h
  disp2 h := h

/-- The *trivial* disposition (page 75): `x |o| y` iff `x ≠ y`; its supports are all the parts. -/
def trivialDisp (E : Type*) : Disposition E where
  disj x y := x ≠ y
  disp1 h := Ne.symm h
  disp2 h := absurd rfl h

lemma trivialDisp_supp {E : Type*} (A : Set E) : (trivialDisp E).supp A = A := by
  have h : ∀ B : Set E, (trivialDisp E).cosupp B = Bᶜ := fun B => by
    ext x
    simp only [Disposition.cosupp, trivialDisp, Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact ⟨fun h hx => h x hx rfl, fun h y hy hxy => h (hxy ▸ hy)⟩
  rw [Disposition.supp, h, h, compl_compl]

/-- **The bijection of page 71 is false.** With `E` a two-point set where nothing is disjoint,
`σ_E` is constant (`Σ_E = {∅, E}`), so the non-constant map `α : E → Σ_E'` into the trivial
disposition on two points is `α_* ∘ σ_E` for no map `α_*` at all. Only the injection holds. -/
theorem lemme_p71_not_bijective : ¬ P71Bijection (noDisj Bool) (trivialDisp Bool) := by
  intro h
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := h fun b => ⟨{b}, trivialDisp_supp _⟩
  have hσ : (noDisj Bool).sigma true = (noDisj Bool).sigma false := by
    have : ∀ b, ((noDisj Bool).sigma b).val = Set.univ := fun b => by
      ext x
      simp [Disposition.sigma, Disposition.supp, Disposition.cosupp, noDisj]
    exact Subtype.ext ((this true).trans (this false).symm)
  have := (hφ true).symm.trans ((congrArg φ hσ).trans (hφ false))
  have := congrArg (fun A : (trivialDisp Bool).Supports => true ∈ A.val) this
  simp at this

end Page71

/-! ### Spatios (pages 49–50 and 77) -/

/-- A *spatios* (page 77, Définition 1): Spat 1, a complete lattice (the instance); Spat 2, an
involution `∁` reversing the order; Spat 3, `x ∧ ∁ x = 0`. The current name is *complete
ortholattice*. -/
class Spatios (S : Type*) [CompleteLattice S] where
  /-- The complement `∁`. -/
  cpl : S → S
  /-- Spat 2: `∁` is an involution. -/
  spat2_invol : ∀ x, cpl (cpl x) = x
  /-- Spat 2: `∁` reverses the order. -/
  spat2_le : ∀ x y, x ≤ y ↔ cpl y ≤ cpl x
  /-- Spat 3: `x ∧ ∁ x = 0`. -/
  spat3 : ∀ x, x ⊓ cpl x = ⊥

namespace Spatios

variable {S : Type*} [CompleteLattice S] [Spatios S]

@[simp] lemma cpl_cpl (x : S) : cpl (cpl x) = x := spat2_invol x

lemma cpl_le_cpl {x y : S} (h : x ≤ y) : cpl y ≤ cpl x := (spat2_le x y).1 h

@[simp] lemma cpl_le_cpl_iff {x y : S} : cpl y ≤ cpl x ↔ x ≤ y := (spat2_le x y).symm

lemma le_cpl_comm {x y : S} : x ≤ cpl y ↔ y ≤ cpl x := by
  rw [← cpl_le_cpl_iff, cpl_cpl]

lemma cpl_injective : Function.Injective (cpl : S → S) := fun x y h => by
  rw [← cpl_cpl x, h, cpl_cpl]

@[simp] lemma cpl_inj {x y : S} : cpl x = cpl y ↔ x = y := cpl_injective.eq_iff

lemma cpl_sup (x y : S) : cpl (x ⊔ y) = cpl x ⊓ cpl y :=
  le_antisymm (le_inf (cpl_le_cpl le_sup_left) (cpl_le_cpl le_sup_right))
    (le_cpl_comm.1 (sup_le (le_cpl_comm.1 inf_le_left) (le_cpl_comm.1 inf_le_right)))

lemma cpl_inf (x y : S) : cpl (x ⊓ y) = cpl x ⊔ cpl y := by
  rw [← cpl_cpl (cpl x ⊔ cpl y), cpl_sup, cpl_cpl, cpl_cpl]

lemma cpl_sSup (A : Set S) : cpl (sSup A) = ⨅ a ∈ A, cpl a :=
  le_antisymm (le_iInf₂ fun _ ha => cpl_le_cpl (le_sSup ha))
    (le_cpl_comm.1 (sSup_le fun a ha => le_cpl_comm.1 (iInf₂_le a ha)))

@[simp] lemma cpl_bot : cpl (⊥ : S) = ⊤ := top_unique (le_cpl_comm.1 bot_le)

@[simp] lemma cpl_top : cpl (⊤ : S) = ⊥ := by rw [← cpl_bot, cpl_cpl]

lemma sup_cpl (x : S) : x ⊔ cpl x = ⊤ := by
  rw [← cpl_bot, ← spat3 x, cpl_inf, cpl_cpl, sup_comm]

variable (S) in
/-- The canonical disposition of a spatios (page 78): `x |o| y` when `x ≤ ∁ y`. -/
def disposition : Disposition S where
  disj x y := x ≤ cpl y
  disp1 h := le_cpl_comm.1 h
  disp2 {x y} h := by
    have : x = ⊥ := by simpa [inf_eq_left.2 h] using spat3 x
    simp [this]

end Spatios

open Spatios

namespace Disposition

variable {E : Type*} {D : Disposition E}

/-- `∁ = cosupp°` on `Σ_E`. -/
def cplS (A : D.Supports) : D.Supports := ⟨D.cosupp A.val, supp_cosupp _⟩

/-- **The spatios of a disposition (page 78).** `(Σ_E, ⊆, cosupp°)` is a spatios: Spat 1 and
Spat 2 use Disp 1 only, Spat 3 uses Disp 2. -/
@[montpellier "156-9, 78"]
instance instSpatios : Spatios D.Supports where
  cpl := cplS
  spat2_invol A := Subtype.ext (supp_val A)
  spat2_le A B := by
    refine ⟨fun h => cosupp_anti h, fun h => ?_⟩
    have h' : D.supp A.val ⊆ D.supp B.val := cosupp_anti h
    rw [supp_val, supp_val] at h'
    exact h'
  spat3 A := by
    refine le_antisymm (fun x hx => ?_) bot_le
    have h1 : x ∈ A.val := (inf_le_left : A ⊓ cplS A ≤ A) hx
    have h2 : x ∈ D.cosupp A.val := (inf_le_right : A ⊓ cplS A ≤ cplS A) hx
    have hxx : D.disj x x := h2 x h1
    exact (show x ∈ D.supp ∅ from fun y _ => D.disp2 hxx)

lemma cpl_val (A : D.Supports) : (cpl A).val = D.cosupp A.val := rfl

end Disposition

/-! ### Proposition 1 (page 79): a spatios is the spatios of its own disposition -/

section Prop1

variable {S : Type*} [CompleteLattice S] [Spatios S]

lemma cosupp_canonical (A : Set S) :
    (disposition S).cosupp A = Set.Iic (cpl (sSup A)) := by
  ext x
  simp only [Disposition.cosupp, disposition, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [le_cpl_comm, sSup_le_iff]
  exact forall₂_congr fun _ _ => le_cpl_comm

lemma supp_canonical (A : Set S) : (disposition S).supp A = Set.Iic (sSup A) := by
  rw [Disposition.supp, cosupp_canonical, cosupp_canonical, isLUB_Iic.sSup_eq, cpl_cpl]

/-- `σ(x) = supp° {x} = {y | y ≤ x}` (page 79). -/
lemma sigma_canonical (x : S) : ((disposition S).sigma x).val = Set.Iic x := by
  rw [Disposition.sigma_val, supp_canonical, sSup_singleton]

/-- The canonical map `σ : Σ → Σ_Σ` of Proposition 1 (page 79), as an order isomorphism with
inverse `S ↦ Sup S`. -/
def prop1Iso : S ≃o (disposition S).Supports where
  toFun x := (disposition S).sigma x
  invFun A := sSup A.val
  left_inv x := by
    simp only [sigma_canonical, isLUB_Iic.sSup_eq]
  right_inv A := Subtype.ext <| by
    rw [sigma_canonical, ← supp_canonical, Disposition.supp_val]
  map_rel_iff' {x y} := by
    rw [Equiv.coe_fn_mk, Disposition.le_iff_subset, sigma_canonical, sigma_canonical]
    exact Set.Iic_subset_Iic

/-- **Proposition 1 (page 79).** For a spatios `Σ` with its canonical disposition, the canonical
map `σ : Σ → Σ_Σ`, `x ↦ supp° {x}`, is an isomorphism of spatios: an order isomorphism commuting
with `∁`, whose inverse is `S ↦ Sup S`. -/
@[montpellier "156-9, 79"]
theorem prop1 :
    (∀ x : S, prop1Iso x = (disposition S).sigma x) ∧
      (∀ x : S, prop1Iso (cpl x) = cpl (prop1Iso x)) ∧
      ∀ A : (disposition S).Supports, prop1Iso.symm A = sSup A.val := by
  refine ⟨fun _ => rfl, fun x => Subtype.ext ?_, fun _ => rfl⟩
  change ((disposition S).sigma (cpl x)).val = (disposition S).cosupp ((disposition S).sigma x).val
  rw [sigma_canonical, sigma_canonical, cosupp_canonical, isLUB_Iic.sSup_eq]

end Prop1

/-! ### Proposition 2 (pages 80–83): the spatios of a disposition, characterised -/

section Prop2

variable {E S : Type*} [CompleteLattice S] [Spatios S] {D : Disposition E} {α : E → S}

/-- **Lemme (page 82).** In a spatios, if `A ≤ B`, `A' ≤ B'`, `B |o| B'` and `A' = ∁ A`, then
`A = B` and `A' = B'`. -/
@[montpellier "156-9, 82"]
theorem lemme_p82 {A B A' B' : S} (hAB : A ≤ B) (hA'B' : A' ≤ B') (hBB' : B ≤ cpl B')
    (hA' : A' = cpl A) : A = B ∧ A' = B' := by
  have h1 : cpl B' ≤ A := (cpl_le_cpl hA'B').trans (by rw [hA', cpl_cpl])
  have hB : A = B := le_antisymm hAB (hBB'.trans h1)
  refine ⟨hB, le_antisymm hA'B' ?_⟩
  rw [hA', ← cpl_le_cpl_iff, cpl_cpl]
  exact hAB.trans hBB'

/-- Condition a) of Proposition 2: `α` respects the disjunction exactly. -/
def CondA (D : Disposition E) (α : E → S) : Prop := ∀ x y, D.disj x y ↔ α x ≤ cpl (α y)

/-- Condition b) of Proposition 2: every `S` is the Sup of the `α(x) ≤ S` (`α(E)` is « dense »). -/
def CondB (α : E → S) : Prop := ∀ s : S, s = ⨆ (x) (_ : x ∈ {x | α x ≤ s}), α x

/-- `β(S) = {x | α(x) ≤ S}` (page 81). -/
def betaP (α : E → S) (s : S) : Set E := {x | α x ≤ s}

lemma betaP_eq_cosupp (ha : CondA D α) (hb : CondB α) (s : S) :
    betaP α s = D.cosupp (betaP α (cpl s)) := by
  ext x
  simp only [betaP, Disposition.cosupp, Set.mem_ofPred_eq]
  refine ⟨fun h y hy => (ha x y).2 (le_cpl_comm.1 (hy.trans (cpl_le_cpl h))), fun h => ?_⟩
  rw [← cpl_le_cpl_iff, hb (cpl s)]
  exact iSup₂_le fun y hy => le_cpl_comm.1 ((ha x y).1 (h y hy))

lemma mem_of_le_iSup (ha : CondA D α) (A : D.Supports) {x : E}
    (hx : α x ≤ ⨆ z ∈ A.val, α z) : x ∈ A.val := by
  rw [← Disposition.supp_val A]
  intro y hy
  exact (ha x y).2 (hx.trans (iSup₂_le fun z hz => (ha z y).1 (D.disp1 (hy z hz))))

/-- The isomorphism `α̃ : Σ_E → Σ` of Proposition 2, `α̃(A) = Sup_{x ∈ A} α(x)`, with inverse
`β`. -/
def prop2Iso (ha : CondA D α) (hb : CondB α) : D.Supports ≃o S where
  toFun A := ⨆ x ∈ A.val, α x
  invFun s := ⟨betaP α s, by
    change D.supp _ = _
    rw [betaP_eq_cosupp ha hb s]
    exact Disposition.supp_cosupp _⟩
  left_inv A := Subtype.ext <| Set.Subset.antisymm (fun _ hx => mem_of_le_iSup ha A hx)
    fun x hx => le_iSup₂ (f := fun x (_ : x ∈ A.val) => α x) x hx
  right_inv s := (hb s).symm
  map_rel_iff' {A B} := by
    refine ⟨fun h x hx => mem_of_le_iSup ha B ((le_iSup₂ (f := fun x (_ : x ∈ A.val) => α x)
      x hx).trans h), fun h => biSup_mono fun x hx => h hx⟩

lemma prop2Iso_symm_val (ha : CondA D α) (hb : CondB α) (s : S) :
    ((prop2Iso ha hb).symm s).val = betaP α s := rfl

/-- **Proposition 2 (pages 80–83).** For a disposition `E`, a spatios `Σ` and a map
`α : E → Σ`, there is an isomorphism of spatios `α̃ : Σ_E ≃ Σ` with `α̃ ∘ σ_E = α` if and only
if a) `α` respects the disjunction exactly and b) every element of `Σ` is the Sup of the
`α(x)` below it. -/
@[montpellier "156-9, 80–83"]
theorem prop2 :
    (∃ Φ : D.Supports ≃o S, (∀ A, Φ (cpl A) = cpl (Φ A)) ∧ ∀ x, Φ (D.sigma x) = α x) ↔
      CondA D α ∧ CondB α := by
  constructor
  · rintro ⟨Φ, hcpl, hσ⟩
    have key : ∀ s x, α x ≤ s ↔ x ∈ (Φ.symm s).val := fun s x => by
      rw [← hσ x, ← OrderIso.le_symm_apply, Disposition.sigma_le_iff]
    refine ⟨fun x y => ?_, fun s => ?_⟩
    · rw [← hσ x, ← hσ y, ← hcpl, Φ.le_iff_le, Disposition.sigma_le_iff, Disposition.cpl_val]
      change _ ↔ x ∈ D.cosupp (D.supp {y})
      rw [Disposition.cosupp_supp]
      simp [Disposition.cosupp]
    · conv_lhs => rw [← Φ.apply_symm_apply s, Disposition.iSup_sigma (Φ.symm s)]
      simp only [OrderIso.map_iSup, hσ]
      exact iSup_congr fun x => iSup_congr_Prop (key s x).symm fun _ => rfl
  · rintro ⟨ha, hb⟩
    refine ⟨prop2Iso ha hb, fun A => ?_, fun x => ?_⟩
    · symm
      rw [← OrderIso.symm_apply_eq]
      apply Subtype.ext
      rw [prop2Iso_symm_val, betaP_eq_cosupp ha hb, cpl_cpl, ← prop2Iso_symm_val ha hb,
        OrderIso.symm_apply_apply]
      rfl
    · refine le_antisymm (iSup₂_le fun y hy => ?_) (le_iSup₂ (f := fun y (_ : y ∈ _) => α y) x
        (Disposition.mem_sigma x))
      have : D.sigma x ≤ (prop2Iso ha hb).symm (α x) :=
        Disposition.sigma_le_iff.2 (show α x ≤ α x from le_rfl)
      exact this hy

omit [Spatios S] in
/-- **Proposition 2 (page 83), uniqueness.** Such an isomorphism is `A ↦ Sup_{x ∈ A} α(x)`. -/
@[montpellier "156-9, 83"]
theorem prop2_unique (Φ : D.Supports ≃o S) (hσ : ∀ x, Φ (D.sigma x) = α x) (A : D.Supports) :
    Φ A = ⨆ x ∈ A.val, α x := by
  conv_lhs => rw [Disposition.iSup_sigma A]
  simp only [OrderIso.map_iSup, hσ]

/-- **Lemme (page 85).** Let `E` be a part of a spatios `Σ`, dense for the Sup, `S'` a part of
`Σ` and `ξ ≥ Sup S'`. Then `ξ = Sup S'` iff every `η ∈ E` disjoint from `S'` is disjoint
from `ξ`. -/
@[montpellier "156-9, 85"]
theorem lemme_p85 {Ed : Set S} (hd : ∀ s : S, s = sSup {e | e ∈ Ed ∧ e ≤ s}) {S' : Set S}
    {ξ : S} (hξ : sSup S' ≤ ξ) :
    ξ = sSup S' ↔ ∀ η ∈ Ed, (∀ ξ' ∈ S', ξ' ≤ cpl η) → ξ ≤ cpl η := by
  refine ⟨fun h η _ hη => h ▸ sSup_le hη, fun H => le_antisymm ?_ hξ⟩
  rw [← cpl_le_cpl_iff, hd (cpl (sSup S'))]
  refine sSup_le fun e ⟨he, hle⟩ => le_cpl_comm.1 (H e he fun ξ' h => ?_)
  exact le_cpl_comm.1 (hle.trans (cpl_le_cpl (le_sSup h)))

/-- **Corollaire 2 (page 86).** Under a), condition b) of Proposition 2 is equivalent to b'):
`β` maps `Σ` into `Σ_E` and is injective. (The implication b') ⇒ b) does not use a), nor the
first half of b').) -/
@[montpellier "156-9, 86"]
theorem cor2_p86 (ha : CondA D α) :
    CondB α ↔ (∀ s, D.supp (betaP α s) = betaP α s) ∧ Function.Injective (betaP α) := by
  refine ⟨fun hb => ⟨fun s => ?_, fun s t h => ?_⟩, fun ⟨_, hinj⟩ s => ?_⟩
  · rw [betaP_eq_cosupp ha hb s]
    exact Disposition.supp_cosupp _
  · have hb' : ∀ s, s = ⨆ x ∈ betaP α s, α x := hb
    rw [hb' s, hb' t, h]
  · exact hinj (Set.ext fun x => ⟨fun hx => le_iSup₂ (f := fun x (_ : α x ≤ s) => α x) x hx,
      fun hx => le_trans hx (iSup₂_le fun _ h => h)⟩)

end Prop2

/-! ### Pages 108–110: Lemme 2 and the orthomodular law -/

section Orthomodular

variable {S : Type*} [CompleteLattice S] [Spatios S]

/-- The elements generated by `G` for `∨`, `∧`, `∁`. -/
inductive Gen (G : Set S) : S → Prop
  | base {x : S} : x ∈ G → Gen G x
  | sup {x y : S} : Gen G x → Gen G y → Gen G (x ⊔ y)
  | inf {x y : S} : Gen G x → Gen G y → Gen G (x ⊓ y)
  | compl {x : S} : Gen G x → Gen G (cpl x)

/-- « `G` generates a Boolean subalgebra » (page 108): the part generated by `G` for `∨`, `∧`,
`∁` is distributive. It is then a Boolean algebra, `∁` being a complement by Spat 3. -/
def GeneratesBoolean (G : Set S) : Prop :=
  ∀ x y z, Gen G x → Gen G y → Gen G z → x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z

/-- The condition of Lemme 1 (page 108) for `b ≤ c`: `b ∨ (∁ b ∧ c) = c`
(`Grothendieck.Folder156_9.lemme1`). -/
def L1 (b c : S) : Prop := b ⊔ (cpl b ⊓ c) = c

lemma gen_mono {G G' : Set S} (h : ∀ x ∈ G, Gen G' x) {x : S} (hx : Gen G x) : Gen G' x := by
  induction hx with
  | base hx => exact h _ hx
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | compl _ ih => exact .compl ih

lemma generatesBoolean_mono {G G' : Set S} (h : ∀ x ∈ G, Gen G' x) (hG : GeneratesBoolean G') :
    GeneratesBoolean G := fun x y z hx hy hz =>
  hG x y z (gen_mono h hx) (gen_mono h hy) (gen_mono h hz)

/-! #### A finite family whose partial Sups are closed under `∁` -/

section Partition

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → S)

/-- The Sups of the subfamilies of `e`. -/
def partRange : Set S := Set.range fun s : Finset ι => s.sup e

variable {e}
variable (hc : ∀ s : Finset ι, cpl (s.sup e) = sᶜ.sup e)
include hc

lemma part_inf (s t : Finset ι) : (s ∩ t).sup e = s.sup e ⊓ t.sup e := by
  apply cpl_injective
  rw [hc, cpl_inf, hc, hc, Finset.compl_inter, Finset.sup_union]

lemma gen_subset_part {G : Set S} (hG : G ⊆ partRange e) {x : S} (hx : Gen G x) :
    x ∈ partRange e := by
  induction hx with
  | base h => exact hG h
  | sup _ _ ih1 ih2 =>
    obtain ⟨s, rfl⟩ := ih1
    obtain ⟨t, rfl⟩ := ih2
    exact ⟨s ∪ t, Finset.sup_union⟩
  | inf _ _ ih1 ih2 =>
    obtain ⟨s, rfl⟩ := ih1
    obtain ⟨t, rfl⟩ := ih2
    exact ⟨s ∩ t, part_inf hc s t⟩
  | compl _ ih =>
    obtain ⟨s, rfl⟩ := ih
    exact ⟨sᶜ, (hc s).symm⟩

/-- A family whose partial Sups are closed under `∁` generates a Boolean subalgebra. -/
lemma part_boolean {G : Set S} (hG : G ⊆ partRange e) : GeneratesBoolean G := by
  intro x y z hx hy hz
  obtain ⟨s, rfl⟩ := gen_subset_part hc hG hx
  obtain ⟨t, rfl⟩ := gen_subset_part hc hG hy
  obtain ⟨u, rfl⟩ := gen_subset_part hc hG hz
  rw [← Finset.sup_union, ← part_inf hc, ← part_inf hc, ← part_inf hc, ← Finset.sup_union,
    Finset.inter_union_distrib_left]

/-- Its cardinal is `2 ^ n`, `n` the number of non-zero members of the family. -/
lemma part_ncard : ∃ N : Finset ι, (∀ i, i ∈ N ↔ e i ≠ ⊥) ∧ (partRange e).ncard = 2 ^ N.card := by
  classical
  set N := Finset.univ.filter fun i => e i ≠ ⊥
  refine ⟨N, fun i => by simp [N], ?_⟩
  have hN : ∀ s : Finset ι, s.sup e = (s ∩ N).sup e := fun s => by
    refine le_antisymm (Finset.sup_le fun i hi => ?_) (Finset.sup_mono Finset.inter_subset_left)
    by_cases h : e i = ⊥
    · simp [h]
    · exact Finset.le_sup (Finset.mem_inter.2 ⟨hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
  have hinj : Set.InjOn (fun s : Finset ι => s.sup e) N.powerset := by
    have key : ∀ s t : Finset ι, s ⊆ N → s.sup e = t.sup e → s ⊆ t := fun s t hs hst i hi => by
      by_contra hit
      have h1 : e i ⊓ t.sup e = e i := inf_eq_left.2 (hst ▸ Finset.le_sup hi)
      have h2 : e i ⊓ t.sup e = ⊥ := by
        rw [← Finset.sup_singleton (f := e) (b := i), ← part_inf hc,
          Finset.singleton_inter_of_notMem hit, Finset.sup_empty]
      exact (Finset.mem_filter.1 (hs hi)).2 (h1.symm.trans h2)
    intro s hs t ht hst
    exact Finset.Subset.antisymm (key s t (Finset.mem_powerset.1 hs) hst)
      (key t s (Finset.mem_powerset.1 ht) hst.symm)
  have hrange : partRange e = ↑(N.powerset.image fun s => s.sup e) := by
    ext x
    simp only [partRange, Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_powerset]
    exact ⟨fun ⟨s, hs⟩ => ⟨s ∩ N, Finset.inter_subset_right, (hN s).symm.trans hs⟩,
      fun ⟨s, _, hs⟩ => ⟨s, hs⟩⟩
  rw [hrange, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_powerset]

end Partition

/-! #### Lemme 2 (page 108) -/

/-- The three elements `α = b`, `β = c ∧ ∁ b`, `γ = ∁ c` of Lemme 2 (iv). -/
def abc (b c : S) : Fin 3 → S := ![b, c ⊓ cpl b, cpl c]

/-- Lemme 2 (iv), restored: `∁(α ∨ β) = γ`, `∁(β ∨ γ) = α`, `∁(γ ∨ α) = β`. -/
def Lemme2iv (b c : S) : Prop :=
  cpl (b ⊔ c ⊓ cpl b) = cpl c ∧ cpl (c ⊓ cpl b ⊔ cpl c) = b ∧ cpl (cpl c ⊔ b) = c ⊓ cpl b

/-- The last line of Lemme 2 (iv) as on the page, the missing `∧` restored:
`∁ α ∧ (γ ∨ α) = γ` and `∁ β ∧ (γ ∨ α) = α`. -/
@[montpellier "156-9, 108"]
def Lemme2ivPage (b c : S) : Prop :=
  cpl b ⊓ (cpl c ⊔ b) = cpl c ∧ cpl (c ⊓ cpl b) ⊓ (cpl c ⊔ b) = b

/-- The same line as the second transcription (Book V) reads it, with `∁ γ` in the second
equation: `∁ α ∧ (γ ∨ α) = γ` and `∁ γ ∧ (γ ∨ α) = α`. -/
def Lemme2ivVariant (b c : S) : Prop :=
  cpl b ⊓ (cpl c ⊔ b) = cpl c ∧ cpl (cpl c) ⊓ (cpl c ⊔ b) = b

/-- Condition (ii) of Lemme 2: `b, c` generate a finite Boolean subalgebra of cardinal `2 ^ n`,
`n ∈ {1, 2, 3}`. -/
def Lemme2ii (b c : S) : Prop :=
  {x | Gen {b, c} x}.Finite ∧ GeneratesBoolean ({b, c} : Set S) ∧
    ∃ n ∈ ({1, 2, 3} : Finset ℕ), {x | Gen {b, c} x}.ncard = 2 ^ n

variable {b c : S}

lemma cpl_sup_eq_iff {x y : S} : cpl x = y ↔ x = cpl y := by
  rw [← cpl_inj, cpl_cpl]

lemma iii_of_generatesBoolean (hbc : b ≤ c) (h : GeneratesBoolean ({b, c} : Set S)) :
    L1 b c ∧ L1 (cpl c) (cpl b) := by
  have gb : Gen {b, c} b := .base (by simp)
  have gc : Gen {b, c} c := .base (by simp)
  have hcb : cpl c ≤ cpl b := cpl_le_cpl hbc
  constructor
  · have := h (cpl b) b (cpl c) gb.compl gb gc.compl
    rw [inf_comm (cpl b) b, spat3, bot_sup_eq, inf_eq_right.2 hcb] at this
    rw [L1, ← cpl_inj, cpl_sup, cpl_inf, cpl_cpl]
    exact this
  · have := h c (cpl c) b gc gc.compl gb
    rw [spat3, bot_sup_eq, inf_eq_right.2 hbc] at this
    rw [L1, cpl_cpl, ← cpl_inj, cpl_sup, cpl_inf, cpl_cpl, cpl_cpl]
    exact this

lemma abc_compl (h1 : L1 b c) (h2 : L1 (cpl c) (cpl b)) (s : Finset (Fin 3)) :
    cpl (s.sup (abc b c)) = sᶜ.sup (abc b c) := by
  have hβ : b ⊔ c ⊓ cpl b = c := by rw [inf_comm]; exact h1
  have hβ' : c ⊓ cpl b ⊔ cpl c = cpl b := by
    rw [sup_comm]; unfold L1 at h2; rwa [cpl_cpl] at h2
  have base : ∀ t : Finset (Fin 3), t = ∅ ∨ t = {0} ∨ t = {1} ∨ t = {2} →
      cpl (t.sup (abc b c)) = tᶜ.sup (abc b c) := by
    rintro t (rfl | rfl | rfl | rfl)
    · rw [show (∅ : Finset (Fin 3))ᶜ = {0, 1, 2} by decide]
      simp [abc, ← sup_assoc, hβ, sup_cpl]
    · rw [show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide]
      simp [abc, hβ']
    · rw [show ({1} : Finset (Fin 3))ᶜ = {0, 2} by decide]
      simp [abc, cpl_inf, sup_comm]
    · rw [show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide]
      simp [abc, hβ]
  have hcases : ∀ t : Finset (Fin 3), (t = ∅ ∨ t = {0} ∨ t = {1} ∨ t = {2}) ∨
      (tᶜ = ∅ ∨ tᶜ = {0} ∨ tᶜ = {1} ∨ tᶜ = {2}) := by decide
  rcases hcases s with hs | hs
  · exact base s hs
  · have := base sᶜ hs
    rw [compl_compl] at this
    rw [← this, cpl_cpl]

lemma gen_abc (h1 : L1 b c) :
    ({b, c} : Set S) ⊆ partRange (abc b c) := by
  rintro x (rfl | rfl)
  · exact ⟨{0}, by simp [abc]⟩
  · refine ⟨{0, 1}, ?_⟩
    simp only [abc, Finset.sup_insert, Finset.sup_singleton]
    rw [inf_comm]
    exact h1

lemma part_abc_subset_gen (s : Finset (Fin 3)) : Gen {b, c} (s.sup (abc b c)) := by
  have gb : Gen {b, c} b := .base (by simp)
  have gc : Gen {b, c} c := .base (by simp)
  refine Finset.sup_induction ?_ (fun _ h1 _ h2 => .sup h1 h2) fun i _ => ?_
  · rw [← spat3 b]; exact .inf gb gb.compl
  · fin_cases i
    · exact gb
    · exact .inf gc gb.compl
    · exact gc.compl

/-- **Lemme 2 (page 108).** For `b ≤ c` in a non-trivial spatios, the following are equivalent:
(i) `b, c` generate a Boolean subalgebra; (ii) they generate a finite one, of cardinal `2 ^ n`
with `n ∈ {1, 2, 3}`; (iii) `(b, c)` and `(∁ c, ∁ b)` satisfy the condition of Lemme 1;
(iv) `α = b`, `β = c ∧ ∁ b`, `γ = ∁ c` satisfy `∁(α ∨ β) = γ`, `∁(β ∨ γ) = α`,
`∁(γ ∨ α) = β` (the relations as restored by the reading). -/
@[montpellier "156-9, 108"]
theorem lemme2 [Nontrivial S] (hbc : b ≤ c) :
    List.TFAE [GeneratesBoolean ({b, c} : Set S), Lemme2ii b c, L1 b c ∧ L1 (cpl c) (cpl b),
      Lemme2iv b c] := by
  tfae_have 1 → 3 := iii_of_generatesBoolean hbc
  tfae_have 2 → 1 := fun h => h.2.1
  tfae_have 3 → 2 := by
    rintro ⟨h1, h2⟩
    have hc := abc_compl h1 h2
    have hG := gen_abc h1
    have heq : {x | Gen {b, c} x} = partRange (abc b c) := Set.Subset.antisymm
      (fun x hx => gen_subset_part hc hG hx) (by rintro _ ⟨s, rfl⟩; exact part_abc_subset_gen s)
    obtain ⟨N, hNmem, hcard⟩ := part_ncard hc
    refine ⟨heq ▸ Set.finite_range _, part_boolean hc hG, _, ?_, heq ▸ hcard⟩
    have hle : N.card ≤ 3 := (Finset.card_le_univ N).trans (by simp)
    have hpos : N.card ≠ 0 := by
      intro h0
      have hN : N = ∅ := Finset.card_eq_zero.1 h0
      have : (Finset.univ : Finset (Fin 3)).sup (abc b c) = ⊥ :=
        (Finset.sup_eq_bot_iff _ _).2 fun i _ => by
          by_contra hi
          exact Finset.notMem_empty i (hN ▸ (hNmem i).2 hi)
      have htop := hc ∅
      rw [Finset.sup_empty, cpl_bot, Finset.compl_empty, this] at htop
      exact top_ne_bot htop
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  tfae_have 3 ↔ 4 := by
    unfold Lemme2iv L1
    rw [cpl_sup_eq_iff, ← cpl_cpl b, cpl_sup_eq_iff, cpl_cpl, cpl_cpl, cpl_sup, cpl_cpl]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [inf_comm]; exact h1, by rw [sup_comm]; exact h2, rfl⟩
    · rintro ⟨h1, h2, -⟩
      exact ⟨by rw [inf_comm]; exact h1, by rw [sup_comm]; exact h2⟩
  tfae_finish

/-- **Lemme 2 (iv), the line of the page.** For `b ≤ c`, the last line of (iv) as written,
`∁ α ∧ (γ ∨ α) = γ` and `∁ β ∧ (γ ∨ α) = α`, holds iff `(b, c)` satisfies Lemme 1 *and*
`c = 1`: its second equation forces `γ = 0`. -/
theorem lemme2_iv_page_iff (hbc : b ≤ c) : Lemme2ivPage b c ↔ L1 b c ∧ c = ⊤ := by
  have hx1 : cpl (b ⊔ cpl b ⊓ c) = cpl b ⊓ (cpl c ⊔ b) := by
    rw [cpl_sup, cpl_inf, cpl_cpl, sup_comm]
  have e1 : cpl b ⊓ (cpl c ⊔ b) = cpl c ↔ L1 b c := by
    rw [← hx1, cpl_inj]
    rfl
  have hle : cpl c ⊔ b ≤ cpl (c ⊓ cpl b) := by
    rw [cpl_inf, cpl_cpl]
  have e2 : cpl (c ⊓ cpl b) ⊓ (cpl c ⊔ b) = b ↔ c = ⊤ := by
    rw [inf_eq_right.2 hle]
    constructor
    · intro h
      have h1 : cpl c ≤ b := h ▸ le_sup_left
      have : cpl c = ⊥ := by
        rw [← spat3 c]
        exact le_antisymm (le_inf (h1.trans hbc) le_rfl) inf_le_right
      rw [← cpl_cpl c, this, cpl_bot]
    · rintro rfl
      simp
  rw [Lemme2ivPage, e1, e2]

/-- The one-element spatios. -/
instance spatiosUnit : Spatios Unit where
  cpl := id
  spat2_invol _ := rfl
  spat2_le _ _ := ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  spat3 _ := Subsingleton.elim _ _

/-- **Lemme 2 (ii) needs `Σ` non-trivial.** In the one-element spatios, `b = c = 0 = 1` generate
a Boolean algebra of cardinal `1 = 2 ^ 0`, so (ii), with `n ∈ {1, 2, 3}`, fails while (i)
holds. -/
theorem lemme2_ii_unit : GeneratesBoolean ({(), ()} : Set Unit) ∧ ¬ Lemme2ii () () := by
  refine ⟨fun _ _ _ _ _ _ => Subsingleton.elim _ _, ?_⟩
  rintro ⟨-, -, n, hn, h⟩
  have huniv : {x : Unit | Gen {(), ()} x} = Set.univ :=
    Set.eq_univ_of_forall fun x => .base (by simp)
  rw [huniv, Set.ncard_univ, Nat.card_unique] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;> simp at h

/-- **The line of the page is wrong.** In any non-trivial spatios, `b = c = 0` generate a
Boolean subalgebra (Lemme 2 (i)), but fail the last line of (iv) as written. -/
theorem lemme2_iv_page_false [Nontrivial S] :
    GeneratesBoolean ({⊥, ⊥} : Set S) ∧ ¬ Lemme2ivPage (⊥ : S) ⊥ := by
  have h3 : L1 (⊥ : S) ⊥ ∧ L1 (cpl (⊥ : S)) (cpl ⊥) := ⟨by simp [L1], by simp [L1]⟩
  refine ⟨((lemme2 (le_refl (⊥ : S))).out 1 3).2 h3, fun h => ?_⟩
  exact bot_ne_top ((lemme2_iv_page_iff le_rfl).1 h).2

/-- **Lemme 2 (iv), the line as the second transcription reads it** (`∁ γ` for `∁ β`): it is
equivalent to (iii), hence to the other conditions. -/
theorem lemme2_iv_variant_iff : Lemme2ivVariant b c ↔ L1 b c ∧ L1 (cpl c) (cpl b) := by
  have hx1 : cpl (b ⊔ cpl b ⊓ c) = cpl b ⊓ (cpl c ⊔ b) := by
    rw [cpl_sup, cpl_inf, cpl_cpl, sup_comm]
  have hx2 : cpl (cpl c ⊔ cpl (cpl c) ⊓ cpl b) = cpl (cpl c) ⊓ (cpl c ⊔ b) := by
    simp only [cpl_sup, cpl_inf, cpl_cpl]
  unfold Lemme2ivVariant L1
  rw [← hx1, ← hx2, cpl_inj, cpl_sup_eq_iff]

/-! #### The corollary of page 108: four forms of orthomodularity -/

lemma boolean_of_orthomodular (hOM : ∀ b c : S, b ≤ c → L1 b c) {n : ℕ} (a : Fin n → S)
    (ha : ∀ i j, i ≠ j → a i ≤ cpl (a j)) : GeneratesBoolean (Set.range a) := by
  classical
  let e : Option (Fin n) → S := fun o => o.elim (cpl (Finset.univ.sup a)) a
  have hdisj : ∀ i j, i ≠ j → e i ≤ cpl (e j) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact cpl_le_cpl (Finset.le_sup (f := a) (Finset.mem_univ j))
    · exact (Finset.le_sup (f := a) (Finset.mem_univ i)).trans_eq (cpl_cpl _).symm
    · exact ha i j fun h => hij (congrArg some h)
  have hst : ∀ s t : Finset (Option (Fin n)), Disjoint s t → s.sup e ≤ cpl (t.sup e) :=
    fun s t hst => Finset.sup_le fun i hi => le_cpl_comm.1 <| Finset.sup_le fun j hj =>
      le_cpl_comm.1 (hdisj i j fun h => Finset.disjoint_left.1 hst hi (h ▸ hj)) |>
      fun h => le_cpl_comm.1 h |> fun h => le_cpl_comm.1 h
  have htop : (Finset.univ : Finset (Option (Fin n))).sup e = ⊤ := by
    refine top_unique ?_
    rw [← sup_cpl (Finset.univ.sup a), sup_comm]
    refine sup_le (Finset.le_sup (f := e) (Finset.mem_univ none)) (Finset.sup_le fun i _ => ?_)
    exact Finset.le_sup (f := e) (Finset.mem_univ (some i))
  have hc : ∀ s : Finset (Option (Fin n)), cpl (s.sup e) = sᶜ.sup e := fun s => by
    have hxy := hst s sᶜ disjoint_compl_right
    have hsup : s.sup e ⊔ sᶜ.sup e = ⊤ := by
      rw [← Finset.sup_union, Finset.union_compl, htop]
    have h1 := hOM _ _ hxy
    rw [L1, ← cpl_sup, hsup, cpl_top, sup_bot_eq] at h1
    rw [h1, cpl_cpl]
  refine part_boolean hc ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨{some i}, Finset.sup_singleton⟩

/-- **Corollaire (pages 108–110): four forms of orthomodularity.** For a spatios `Σ`, the
following are equivalent: (i) every `b ≤ c` satisfies Lemme 1, `b ∨ (∁ b ∧ c) = c` (the
orthomodular law); (ii) every `b ≤ c` satisfies Lemme 2, i.e. generates a Boolean subalgebra;
(iii) two disjoint elements always generate a Boolean subalgebra; (iiii) so does every finite
family of pairwise disjoint elements. -/
@[montpellier "156-9, 108–110"]
theorem corollaire_p108 :
    List.TFAE [∀ b c : S, b ≤ c → L1 b c,
      ∀ b c : S, b ≤ c → GeneratesBoolean ({b, c} : Set S),
      ∀ a b : S, a ≤ cpl b → GeneratesBoolean ({a, b} : Set S),
      ∀ (n : ℕ) (a : Fin n → S), (∀ i j, i ≠ j → a i ≤ cpl (a j)) →
        GeneratesBoolean (Set.range a)] := by
  tfae_have 1 → 4 := fun h n a ha => boolean_of_orthomodular h a ha
  tfae_have 4 → 3 := by
    intro h a b hab
    refine generatesBoolean_mono ?_ (h 2 ![a, b] ?_)
    · rintro x (rfl | rfl)
      · exact .base ⟨0, rfl⟩
      · exact .base ⟨1, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hab
      · exact le_cpl_comm.1 hab
      · exact absurd rfl hij
  tfae_have 3 → 2 := by
    intro h b c hbc
    refine generatesBoolean_mono ?_ (h b (cpl c) (by rwa [cpl_cpl]))
    rintro x (rfl | rfl)
    · exact .base (by simp)
    · rw [← cpl_cpl x]; exact .compl (.base (by simp))
  tfae_have 2 → 1 := fun h b c hbc => (iii_of_generatesBoolean hbc (h b c hbc)).1
  tfae_finish

end Orthomodular

end Grothendieck.Folder156_9
