/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_2
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma
import Grothendieck.Attr

/-!
# Folder 156-2, page 15: the map `Riv(A, X) → Comp(Ã)` is bijective for `X` paracompact

Page 15 says that the canonical map `(*) Riv(A, X) → Comp(Ã)` is « injective, et bijective si
`X` paracompact ». The injectivity is `toComp_injective` (`Folder156_2.lean`). This file proves
the other half, with the encoding of `Folder156_2.lean`: rives as germs along `A` of functions
`X → 𝔽₂` locally constant on `V ∖ A`, and `Ã` as the pairs `(x, χ)`, `χ` a point of the spectrum
of the stalk of `j_* 𝔽₂` at `x ∈ A`.

## Main results

* `toComp_surjective` — for `A` closed in `X` paracompact and Hausdorff, every open and closed
  part of `Ã` is the image of a rive.
* `toComp_bijective` — page 15: `(*)` is bijective under the same hypotheses.

## Hypotheses

« Paracompact » is read as Godement and Bourbaki read it, Hausdorff included (`T2Space`); the
page's `A` is the closed subset of the paragraph (`IsClosed A`). Hausdorff is only used to get a
normal space (shrinking lemma); `IsClosed A` makes `X ∖ A` open, so that a function locally
constant on `V ∖ A` is locally constant near each point of it.

## Proof

Two steps, as in Godement's theorem (`Γ(A, F|_A) = lim_{V ⊇ A} F(V)`, II.3.3.1), which the page
quotes in its point 2).

1. *Local* (`exists_local_rep`): over `x ∈ A` the fibre of `Ã` is compact (`isCompact_fiber`,
   ultrafilters), and the sets `Bas A W f = {(y, χ) : y ∈ W, χ(f_y) = 1}` form a basis of `Ã`
   closed under finite intersections and, fibre by fibre, finite unions. A clopen `K` is then of
   the form `Bas A W g` over a neighbourhood `W` of `x`.
2. *Global*: a locally finite precise refinement of the cover `{W_x} ∪ {X ∖ A}`, shrunk to closed
   sets `F_i`, lets one glue the local `g`'s on a neighbourhood of `A`: on the open set where any
   two of them meeting at a point agree there.

## References

* A. Grothendieck, Folder 156-2, pp. 14–15 (reading `transcripts/156-2/156-2.modern.tex`)
* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, II, Théorème
  3.3.1
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Springer GTM 170, 1997, Theorem II.9.5
-/

@[expose] public section

namespace Grothendieck.Folder156_2

open Filter Topology Set

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-! ### Basic open sets of `Ã` -/

theorem germ_mem_stalk {W : Set X} (hW : IsOpen W) {y : X} (hy : y ∈ W) {f : X → ZMod 2}
    (hf : LocConst f (W ∩ Aᶜ)) : ((f : Germ (𝓝 y ⊓ 𝓟 Aᶜ) (ZMod 2))) ∈ Stalk A y :=
  ⟨W, hW.mem_nhds hy, f, hf, rfl⟩

variable (A) in
/-- The generating open sets of `Ã`: `{(y, χ) : y ∈ W, χ(f_y) = 1}`. -/
def Bas (W : Set X) (f : X → ZMod 2) : Set (Spec A) :=
  {p | (p.1 : X) ∈ W ∧ ∃ h, p.2 ⟨(f : Germ _ _), h⟩ = 1}

theorem isOpen_bas {W : Set X} (hW : IsOpen W) {f : X → ZMod 2} (hf : LocConst f (W ∩ Aᶜ)) :
    IsOpen (Bas A W f) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨W, hW, f, hf, rfl⟩

theorem mem_bas_iff {W : Set X} (hW : IsOpen W) {f : X → ZMod 2} (hf : LocConst f (W ∩ Aᶜ))
    {p : Spec A} (hp : (p.1 : X) ∈ W) :
    p ∈ Bas A W f ↔ p.2 ⟨(f : Germ _ _), germ_mem_stalk hW hp hf⟩ = 1 :=
  ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨hp, _, e⟩⟩

theorem zmod2_mul_eq_one {a b : ZMod 2} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

theorem zmod2_or_eq_one {a b : ZMod 2} : a + b + a * b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

theorem bas_inter {W W' : Set X} (hW : IsOpen W) (hW' : IsOpen W') {f f' : X → ZMod 2}
    (hf : LocConst f (W ∩ Aᶜ)) (hf' : LocConst f' (W' ∩ Aᶜ)) :
    Bas A W f ∩ Bas A W' f' = Bas A (W ∩ W') (f * f') := by
  ext p
  constructor
  · rintro ⟨⟨hp, h1, e1⟩, ⟨hp', h2, e2⟩⟩
    refine ⟨⟨hp, hp'⟩, mul_mem h1 h2, ?_⟩
    have : (⟨((f * f' : X → ZMod 2) : Germ _ _), mul_mem h1 h2⟩ : Stalk A p.1) =
        ⟨(f : Germ _ _), h1⟩ * ⟨(f' : Germ _ _), h2⟩ := rfl
    rw [this, map_mul, e1, e2, mul_one]
  · rintro ⟨⟨hp, hp'⟩, h, e⟩
    have : (⟨((f * f' : X → ZMod 2) : Germ _ _), h⟩ : Stalk A p.1) =
        ⟨(f : Germ _ _), germ_mem_stalk hW hp hf⟩ *
          ⟨(f' : Germ _ _), germ_mem_stalk hW' hp' hf'⟩ := rfl
    rw [this, map_mul, zmod2_mul_eq_one] at e
    exact ⟨⟨hp, _, e.1⟩, ⟨hp', _, e.2⟩⟩

theorem LocConst.bor {f f' : X → ZMod 2} {S : Set X} (hf : LocConst f S) (hf' : LocConst f' S) :
    LocConst (f + f' + f * f') S :=
  (hf.add hf').add (hf.mul hf')

/-- Over `W ∩ W'`, the generating set of `f ∨ f' = f + f' + f f'` is the union of those of `f`
and `f'`. -/
theorem mem_bas_bor {W W' : Set X} (hW : IsOpen W) (hW' : IsOpen W') {f f' : X → ZMod 2}
    (hf : LocConst f (W ∩ Aᶜ)) (hf' : LocConst f' (W' ∩ Aᶜ)) {p : Spec A}
    (hp : (p.1 : X) ∈ W ∩ W') :
    p ∈ Bas A (W ∩ W') (f + f' + f * f') ↔ p ∈ Bas A W f ∨ p ∈ Bas A W' f' := by
  have hf₁ : LocConst f ((W ∩ W') ∩ Aᶜ) := hf.mono (inter_subset_inter_left _ inter_subset_left)
  have hf₂ : LocConst f' ((W ∩ W') ∩ Aᶜ) :=
    hf'.mono (inter_subset_inter_left _ inter_subset_right)
  rw [mem_bas_iff (hW.inter hW') (hf₁.bor hf₂) hp, mem_bas_iff hW hf hp.1,
    mem_bas_iff hW' hf' hp.2, ← zmod2_or_eq_one, ← map_mul, ← map_add, ← map_add]
  rfl

/-- The sets `Bas A W f` form a basis of `Ã`. -/
theorem exists_bas_of_isOpen {K : Set (Spec A)} (hK : IsOpen K) {p : Spec A} (hp : p ∈ K) :
    ∃ W, IsOpen W ∧ ∃ f, LocConst f (W ∩ Aᶜ) ∧ p ∈ Bas A W f ∧ Bas A W f ⊆ K := by
  change TopologicalSpace.GenerateOpen _ K at hK
  revert hp
  induction hK with
  | basic s hs =>
    obtain ⟨W, hW, f, hf, rfl⟩ := hs
    exact fun hp => ⟨W, hW, f, hf, hp, subset_rfl⟩
  | univ =>
    intro _
    refine ⟨univ, isOpen_univ, 1, LocConst.const 1 _, ⟨trivial, ?_⟩, subset_univ _⟩
    exact ⟨germ_mem_stalk isOpen_univ trivial (LocConst.const 1 _), map_one p.2⟩
  | inter s t _ _ ihs iht =>
    rintro ⟨hs, ht⟩
    obtain ⟨W, hW, f, hf, hpW, hWs⟩ := ihs hs
    obtain ⟨W', hW', f', hf', hpW', hWt⟩ := iht ht
    refine ⟨W ∩ W', hW.inter hW', f * f',
      (hf.mono (inter_subset_inter_left _ inter_subset_left)).mul
        (hf'.mono (inter_subset_inter_left _ inter_subset_right)), ?_, ?_⟩
    · rw [← bas_inter hW hW' hf hf']
      exact ⟨hpW, hpW'⟩
    · rw [← bas_inter hW hW' hf hf']
      exact inter_subset_inter hWs hWt
  | sUnion S _ ih =>
    rintro ⟨s, hs, hps⟩
    obtain ⟨W, hW, f, hf, hpW, hWs⟩ := ih s hs hps
    exact ⟨W, hW, f, hf, hpW, hWs.trans (subset_sUnion_of_mem hs)⟩

/-! ### The fibres of `Ã → A` are compact -/

/-- The fibre of `Ã` over `x ∈ A`, as a map from the spectrum of the stalk. -/
def fiberMap {x : X} (hx : x ∈ A) (χ : Stalk A x →+* ZMod 2) : Spec A := ⟨⟨x, hx⟩, χ⟩

theorem fiberMap_injective {x : X} (hx : x ∈ A) : Function.Injective (fiberMap hx) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- The fibre of `Ã` over a point of `A` is compact: a limit of an ultrafilter of points of the
spectrum of the stalk is the evaluation along it. -/
theorem isCompact_fiber {x : X} (hx : x ∈ A) : IsCompact (range (fiberMap hx)) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro 𝒰 h𝒰
  set 𝒱 := 𝒰.comap (fiberMap_injective hx) (h𝒰 (mem_principal_self _))
  let χ₀ : Stalk A x →+* ZMod 2 :=
    { toFun := fun s => evU 𝒱 (fun χ => χ s)
      map_one' := evU_eq 𝒱 (univ_mem' fun χ => map_one χ)
      map_mul' := fun s t => by
        refine evU_eq 𝒱 ?_
        filter_upwards [evU_spec 𝒱 (fun χ => χ s), evU_spec 𝒱 (fun χ => χ t)] with χ h1 h2
        change χ (s * t) = _
        rw [map_mul]
        exact congrArg₂ (· * ·) h1 h2
      map_zero' := evU_eq 𝒱 (univ_mem' fun χ => map_zero χ)
      map_add' := fun s t => by
        refine evU_eq 𝒱 ?_
        filter_upwards [evU_spec 𝒱 (fun χ => χ s), evU_spec 𝒱 (fun χ => χ t)] with χ h1 h2
        change χ (s + t) = _
        rw [map_add]
        exact congrArg₂ (· + ·) h1 h2 }
  refine ⟨fiberMap hx χ₀, mem_range_self _, ?_⟩
  rw [le_nhds_iff]
  intro K hpK hK
  obtain ⟨W, hW, f, hf, ⟨hxW, h, e⟩, hWK⟩ := exists_bas_of_isOpen hK hpK
  refine mem_of_superset ?_ hWK
  have h1 : {χ : Stalk A x →+* ZMod 2 | χ ⟨(f : Germ _ _), h⟩ = 1} ∈ 𝒱 := by
    have := evU_spec 𝒱 (fun χ : Stalk A x →+* ZMod 2 => χ ⟨(f : Germ _ _), h⟩)
    have e' : evU 𝒱 (fun χ : Stalk A x →+* ZMod 2 => χ ⟨(f : Germ _ _), h⟩) = 1 := e
    rwa [e'] at this
  have h2 := (Ultrafilter.mem_comap 𝒰 (fiberMap_injective hx) _).1 h1
  refine mem_of_superset h2 ?_
  rintro _ ⟨χ, hχ, rfl⟩
  exact ⟨hxW, h, hχ⟩

/-! ### Separation in a stalk -/

/-- An element of the stalk at `x` on which every point of the spectrum takes the value `1` is
`1`: the germ of `h` is `1` along `X ∖ A` near `x`. -/
theorem eventually_eq_one_of_forall {x : X} {h : X → ZMod 2}
    (hh : (h : Germ (𝓝 x ⊓ 𝓟 Aᶜ) (ZMod 2)) ∈ Stalk A x)
    (H : ∀ χ : Stalk A x →+* ZMod 2, χ ⟨_, hh⟩ = 1) : ∀ᶠ z in 𝓝 x ⊓ 𝓟 Aᶜ, h z = 1 := by
  by_contra hne
  have hnb : NeBot (𝓝 x ⊓ 𝓟 Aᶜ ⊓ 𝓟 {z | h z ≠ 1}) := by
    rw [neBot_iff, Ne, inf_principal_eq_bot]
    intro h'
    exact hne (mem_of_superset h' fun z hz => not_not.1 hz)
  set 𝒰 := Ultrafilter.of (𝓝 x ⊓ 𝓟 Aᶜ ⊓ 𝓟 {z | h z ≠ 1})
  have h𝒰 : (𝒰 : Filter X) ≤ 𝓝 x ⊓ 𝓟 Aᶜ := (Ultrafilter.of_le _).trans inf_le_left
  have hne𝒰 : {z | h z ≠ 1} ∈ 𝒰 := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have e : evU 𝒰 h = 1 := H ((evGerm 𝒰 h𝒰).comp (Stalk A x).subtype)
  obtain ⟨z, h1, h2⟩ := 𝒰.nonempty_of_mem (inter_mem (evU_spec 𝒰 h) hne𝒰)
  exact h2 ((show h z = evU 𝒰 h from h1).trans e)

/-! ### The local step -/

/-- A compact part `C` of the fibre over `x`, inside an open `U`, lies in one generating set
`Bas A W f ⊆ U` with `x ∈ W`. -/
theorem exists_bas_between {x : X} {C U : Set (Spec A)} (hC : IsCompact C)
    (hCx : ∀ p ∈ C, (p.1 : X) = x) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ f, LocConst f (W ∩ Aᶜ) ∧ C ⊆ Bas A W f ∧ Bas A W f ⊆ U := by
  suffices H : ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ f, LocConst f (W ∩ Aᶜ) ∧
      (∀ p ∈ C, (p.1 : X) = x → p ∈ Bas A W f) ∧ Bas A W f ⊆ U by
    obtain ⟨W, hW, hxW, f, hf, h1, h2⟩ := H
    exact ⟨W, hW, hxW, f, hf, fun p hp => h1 p hp (hCx p hp), h2⟩
  refine hC.induction_on (p := fun S => ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ f, LocConst f (W ∩ Aᶜ) ∧
      (∀ p ∈ S, (p.1 : X) = x → p ∈ Bas A W f) ∧ Bas A W f ⊆ U) ?_ ?_ ?_ ?_
  · refine ⟨univ, isOpen_univ, trivial, 0, LocConst.const 0 _, fun _ h => h.elim, ?_⟩
    rintro p ⟨-, h, e⟩
    have : (⟨((0 : X → ZMod 2) : Germ _ _), h⟩ : Stalk A p.1) = 0 := rfl
    rw [this, map_zero] at e
    exact absurd e (by decide)
  · rintro S T hST ⟨W, hW, hxW, f, hf, h1, h2⟩
    exact ⟨W, hW, hxW, f, hf, fun p hp => h1 p (hST hp), h2⟩
  · rintro S T ⟨W, hW, hxW, f, hf, h1, h2⟩ ⟨W', hW', hxW', f', hf', h1', h2'⟩
    refine ⟨W ∩ W', hW.inter hW', ⟨hxW, hxW'⟩, f + f' + f * f',
      (hf.mono (inter_subset_inter_left _ inter_subset_left)).bor
        (hf'.mono (inter_subset_inter_left _ inter_subset_right)), ?_, ?_⟩
    · rintro p hp rfl
      have hpW : (p.1 : X) ∈ W ∩ W' := ⟨hxW, hxW'⟩
      rw [mem_bas_bor hW hW' hf hf' hpW]
      rcases hp with hp | hp
      · exact Or.inl (h1 p hp rfl)
      · exact Or.inr (h1' p hp rfl)
    · intro p hp
      have hpW : (p.1 : X) ∈ W ∩ W' := hp.1
      rcases (mem_bas_bor hW hW' hf hf' hpW).1 hp with hp | hp
      exacts [h2 hp, h2' hp]
  · intro p hp
    obtain ⟨W, hW, f, hf, hpW, hWU⟩ := exists_bas_of_isOpen hU (hCU hp)
    refine ⟨Bas A W f, mem_nhdsWithin_of_mem_nhds ((isOpen_bas hW hf).mem_nhds hpW),
      W, hW, hCx p hp ▸ hpW.1, f, hf, fun q hq _ => hq, hWU⟩

/-- The local step of Godement's theorem: near each point `x ∈ A`, an open and closed part `K`
of `Ã` is the generating set of a single function `g`. -/
theorem exists_local_rep (K : TopologicalSpace.Clopens (Spec A)) {x : X} (hx : x ∈ A) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ g, LocConst g (W ∩ Aᶜ) ∧
      ∀ p : Spec A, (p.1 : X) ∈ W → (p ∈ K ↔ p ∈ Bas A W g) := by
  have hFx : ∀ p ∈ range (fiberMap hx), (p.1 : X) = x := by
    rintro _ ⟨χ, rfl⟩
    rfl
  obtain ⟨W₁, hW₁, hx₁, f₁, hf₁, hC₁, hB₁⟩ :=
    exists_bas_between ((isCompact_fiber hx).inter_right K.isClosed)
      (fun p hp => hFx p hp.1) K.isOpen inter_subset_right
  obtain ⟨W₂, hW₂, hx₂, f₂, hf₂, hC₂, hB₂⟩ :=
    exists_bas_between ((isCompact_fiber hx).inter_right K.isOpen.isClosed_compl)
      (fun p hp => hFx p hp.1) K.isClosed.isOpen_compl inter_subset_right
  have hx₁₂ : x ∈ W₁ ∩ W₂ := ⟨hx₁, hx₂⟩
  have hb : LocConst (f₁ + f₂ + f₁ * f₂) ((W₁ ∩ W₂) ∩ Aᶜ) :=
    (hf₁.mono (inter_subset_inter_left _ inter_subset_left)).bor
      (hf₂.mono (inter_subset_inter_left _ inter_subset_right))
  have hall := eventually_eq_one_of_forall (germ_mem_stalk (hW₁.inter hW₂) hx₁₂ hb)
    fun χ => by
      have hmem : fiberMap hx χ ∈ Bas A (W₁ ∩ W₂) (f₁ + f₂ + f₁ * f₂) := by
        rw [mem_bas_bor hW₁ hW₂ hf₁ hf₂ hx₁₂]
        by_cases hK : fiberMap hx χ ∈ K
        · exact Or.inl (hC₁ ⟨mem_range_self _, hK⟩)
        · exact Or.inr (hC₂ ⟨mem_range_self _, hK⟩)
      exact (mem_bas_iff (hW₁.inter hW₂) hb hx₁₂).1 hmem
  rw [Filter.Eventually, mem_inf_principal] at hall
  obtain ⟨W₃, hW₃s, hW₃, hx₃⟩ := mem_nhds_iff.1 hall
  refine ⟨W₁ ∩ W₂ ∩ W₃, (hW₁.inter hW₂).inter hW₃, ⟨hx₁₂, hx₃⟩, f₁,
    hf₁.mono (inter_subset_inter_left _ (inter_subset_left.trans inter_subset_left)), ?_⟩
  intro p hp
  have hB : p ∈ Bas A (W₁ ∩ W₂ ∩ W₃) f₁ ↔ p ∈ Bas A W₁ f₁ :=
    ⟨fun ⟨_, h, e⟩ => ⟨hp.1.1, h, e⟩, fun ⟨_, h, e⟩ => ⟨hp, h, e⟩⟩
  rw [hB]
  constructor
  · intro hpK
    have h1 : p ∈ Bas A (W₁ ∩ W₂) (f₁ + f₂ + f₁ * f₂) := by
      refine ⟨hp.1, germ_mem_stalk (hW₁.inter hW₂) hp.1 hb, ?_⟩
      have : (⟨((f₁ + f₂ + f₁ * f₂ : X → ZMod 2) : Germ _ _),
          germ_mem_stalk (hW₁.inter hW₂) hp.1 hb⟩ : Stalk A p.1) = 1 := by
        refine Subtype.ext (Germ.coe_eq.2 ?_)
        rw [EventuallyEq, Filter.Eventually, mem_inf_principal]
        exact mem_of_superset (hW₃.mem_nhds hp.2) fun z hz hzA => hW₃s hz hzA
      rw [this, map_one]
    rcases (mem_bas_bor hW₁ hW₂ hf₁ hf₂ hp.1).1 h1 with h | h
    · exact h
    · exact absurd hpK (hB₂ h)
  · exact fun h => hB₁ h

/-! ### Godement's theorem -/

/-- Page 15, the half of « bijective si `X` paracompact » not covered by `toComp_injective`:
for `A` closed in `X` paracompact (and Hausdorff, as « paracompact » includes in Godement), every
open and closed part of `Ã` comes from a rive. This is Godement's theorem
`Γ(A, F|_A) = lim_{V ⊇ A} F(V)`, page 14, point 2), for `F = j_* 𝔽₂`. -/
@[montpellier "156-2, 15"]
theorem toComp_surjective [ParacompactSpace X] [T2Space X] (hA : IsClosed A) :
    Function.Surjective (toComp (A := A)) := by
  classical
  intro K
  choose W hW hxW g hg hK using fun x : A => exists_local_rep K x.property
  -- two local representatives agree near any point of `A` where both are defined
  have hagree : ∀ x x' : A, ∀ y (hy : y ∈ A), y ∈ W x → y ∈ W x' →
      ∀ᶠ z in 𝓝 y, z ∉ A → g x z = g x' z := by
    intro x x' y hy h1 h2
    have hl : LocConst (1 + g x + g x') ((W x ∩ W x') ∩ Aᶜ) :=
      ((LocConst.const 1 _).add ((hg x).mono (inter_subset_inter_left _ inter_subset_left))).add
        ((hg x').mono (inter_subset_inter_left _ inter_subset_right))
    have hall := eventually_eq_one_of_forall (germ_mem_stalk ((hW x).inter (hW x'))
      ⟨h1, h2⟩ hl) fun χ => by
        have e1 := (mem_bas_iff (hW x) (hg x) (p := ⟨⟨y, hy⟩, χ⟩) h1).symm.trans
          (hK x ⟨⟨y, hy⟩, χ⟩ h1).symm
        have e2 := (mem_bas_iff (hW x') (hg x') (p := ⟨⟨y, hy⟩, χ⟩) h2).symm.trans
          (hK x' ⟨⟨y, hy⟩, χ⟩ h2).symm
        have e3 := e1.trans e2.symm
        have : (⟨((1 + g x + g x' : X → ZMod 2) : Germ _ _),
            germ_mem_stalk ((hW x).inter (hW x')) ⟨h1, h2⟩ hl⟩ : Stalk A y) =
            1 + ⟨(g x : Germ _ _), germ_mem_stalk (hW x) h1 (hg x)⟩ +
              ⟨(g x' : Germ _ _), germ_mem_stalk (hW x') h2 (hg x')⟩ := rfl
        rw [this, map_add, map_add, map_one]
        revert e3
        rcases zmod2_cases (χ ⟨(g x : Germ _ _), germ_mem_stalk (hW x) h1 (hg x)⟩) with e | e <;>
          rcases zmod2_cases (χ ⟨(g x' : Germ _ _), germ_mem_stalk (hW x') h2 (hg x')⟩)
            with e' | e' <;> rw [e, e'] <;> decide
    rw [Filter.Eventually, mem_inf_principal] at hall
    filter_upwards [hall] with z hz hzA
    have e : 1 + g x z + g x' z = 1 := hz hzA
    revert e
    rcases zmod2_cases (g x z) with e | e <;> rcases zmod2_cases (g x' z) with e' | e' <;>
      rw [e, e'] <;> decide
  -- the cover `{X ∖ A} ∪ {W x}`, refined and shrunk
  let u : Option A → Set X := fun i => Option.elim i Aᶜ W
  have uo : ∀ i, IsOpen (u i) := fun i => by
    cases i with
    | none => exact hA.isOpen_compl
    | some x => exact hW x
  have uc : ⋃ i, u i = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ A
    · exact mem_iUnion.2 ⟨some ⟨z, hz⟩, hxW ⟨z, hz⟩⟩
    · exact mem_iUnion.2 ⟨none, hz⟩
  obtain ⟨v, hvo, hvc, hvlf, hvu⟩ := precise_refinement u uo uc
  obtain ⟨v', hv'c, -, hv'cl⟩ := exists_iUnion_eq_closure_subset hvo hvlf.point_finite hvc
  set F : Option A → Set X := fun i => closure (v' i) with hFdef
  have hFlf : LocallyFinite F := hvlf.subset hv'cl
  have hFc : ∀ i, IsClosed (F i) := fun _ => isClosed_closure
  have hFu : ∀ i, F i ⊆ u i := fun i => (hv'cl i).trans (hvu i)
  have hFcov : ∀ z, z ∉ F none → ∃ x : A, z ∈ F (some x) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hv'c ▸ mem_univ z : z ∈ ⋃ i, v' i)
    cases i with
    | none => exact absurd (subset_closure hi) hz
    | some x => exact ⟨x, subset_closure hi⟩
  have hfin : ∀ z, {x : A | z ∈ F (some x)}.Finite := fun z =>
    (hFlf.point_finite z).preimage (Option.some_injective _).injOn
  -- the glued function
  let f : X → ZMod 2 := fun z => if h : ∃ x : A, z ∈ F (some x) then g h.choose z else 0
  let Good : Set X := {z | z ∉ F none ∧
    (z ∉ A → ∀ x x' : A, z ∈ F (some x) → z ∈ F (some x') → g x z = g x' z)}
  have hf_eq : ∀ z ∈ Good, z ∉ A → ∀ x : A, z ∈ F (some x) → f z = g x z := by
    intro z hz hzA x hx
    have hex : ∃ x : A, z ∈ F (some x) := ⟨x, hx⟩
    change (if h : ∃ x : A, z ∈ F (some x) then g h.choose z else 0) = g x z
    split_ifs
    exact hz.2 hzA _ _ hex.choose_spec hx
  have hnear : ∀ y (hy : y ∈ A), ∀ᶠ z in 𝓝 y, z ∉ F none ∧ (∀ i, z ∈ F i → y ∈ F i) ∧
      ∀ x ∈ {x : A | y ∈ F (some x)}, z ∉ A → g x z = g ⟨y, hy⟩ z := by
    intro y hy
    have hyF : y ∉ F none := fun h => hFu none h hy
    filter_upwards [(hFc none).isOpen_compl.mem_nhds hyF, hFlf.eventually_subset hFc y,
      (hfin y).eventually_all.2 fun x hx =>
        hagree x ⟨y, hy⟩ y hy (hFu (some x) hx) (hxW ⟨y, hy⟩)] with z h1 h2 h3
    exact ⟨h1, fun i hi => h2 hi, h3⟩
  have hgood : ∀ y ∈ A, Good ∈ 𝓝 y := by
    intro y hy
    filter_upwards [hnear y hy] with z ⟨h1, h2, h3⟩
    exact ⟨h1, fun hzA x x' hx hx' =>
      (h3 x (h2 _ hx) hzA).trans (h3 x' (h2 _ hx') hzA).symm⟩
  set V := interior Good
  have hV : V ∈ 𝓝ˢ A := mem_nhdsSet_iff_forall.2 fun y hy => interior_mem_nhds.2 (hgood y hy)
  have hfV : LocConst f (V ∩ Aᶜ) := by
    rintro z ⟨hzV, hzA⟩
    have hzG : z ∈ Good := interior_subset hzV
    obtain ⟨x₀, hx₀⟩ := hFcov z hzG.1
    have hloc : ∀ x ∈ {x : A | z ∈ F (some x)}, ∀ᶠ w in 𝓝 z, g x w = g x z := by
      intro x hx
      have hzW : z ∈ W x ∩ Aᶜ := ⟨hFu (some x) hx, hzA⟩
      have := hg x z hzW
      rwa [((hW x).inter hA.isOpen_compl).nhdsWithin_eq hzW] at this
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [isOpen_interior.mem_nhds hzV, hA.isOpen_compl.mem_nhds hzA,
      hFlf.eventually_subset hFc z, (hfin z).eventually_all.2 hloc] with w hwV hwA hsub hw
    have hwG : w ∈ Good := interior_subset hwV
    obtain ⟨x₁, hx₁⟩ := hFcov w hwG.1
    have hzx₁ : z ∈ F (some x₁) := hsub hx₁
    rw [hf_eq w hwG hwA x₁ hx₁, hw x₁ hzx₁, hf_eq z hzG hzA x₁ hzx₁]
  have hfy : ∀ y (hy : y ∈ A), ∀ᶠ z in 𝓝 y ⊓ 𝓟 Aᶜ, f z = g ⟨y, hy⟩ z := by
    intro y hy
    rw [Filter.Eventually, mem_inf_principal]
    filter_upwards [hnear y hy, hgood y hy] with z ⟨h1, h2, h3⟩ hzG hzA
    obtain ⟨x, hx⟩ := hFcov z h1
    rw [hf_eq z hzG hzA x hx]
    exact h3 x (h2 _ hx) hzA
  -- the rive and its image
  refine ⟨⟨(f : Germ _ _), V, hV, f, hfV, rfl⟩, ?_⟩
  apply TopologicalSpace.Clopens.ext
  ext ⟨⟨y, hy⟩, χ⟩
  change χ (res hy ⟨(f : Germ _ _), V, hV, f, hfV, rfl⟩) = 1 ↔ _
  have hres : res hy ⟨(f : Germ _ _), V, hV, f, hfV, rfl⟩ =
      ⟨(g ⟨y, hy⟩ : Germ _ _), germ_mem_stalk (hW _) (hxW ⟨y, hy⟩) (hg _)⟩ :=
    Subtype.ext ((res_coe hy rfl).trans (Germ.coe_eq.2 (hfy y hy)))
  rw [hres]
  exact (mem_bas_iff (hW _) (hg _) (p := ⟨⟨y, hy⟩, χ⟩) (hxW ⟨y, hy⟩)).symm.trans
    (hK ⟨y, hy⟩ ⟨⟨y, hy⟩, χ⟩ (hxW ⟨y, hy⟩)).symm

/-- Page 15: « `(*)` … injective, et bijective si `X` paracompact », for `A` closed and
`X` paracompact Hausdorff. -/
@[montpellier "156-2, 15"]
theorem toComp_bijective [ParacompactSpace X] [T2Space X] (hA : IsClosed A) :
    Function.Bijective (toComp (A := A)) :=
  ⟨toComp_injective, toComp_surjective hA⟩

end Grothendieck.Folder156_2
