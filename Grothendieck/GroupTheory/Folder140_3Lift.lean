/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_3Torsion
public import Grothendieck.GroupTheory.Folder140_3Extension
import Grothendieck.Attr

/-!
# Folder 140-3, pp. 74, 128–130, 209–211: the lifts of the outer automorphisms of `Π̂_{0,3}`

`E` is the profinite group presented by `σ² = ρ³ = 1`, the `𝔊̂⁺_{0,3}` of *La Longue Marche à
travers la théorie de Galois*, `θ : E → 𝔖₃` its projection and `Π̂_{0,3}` the kernel of `θ`. The
file completes `Folder140_3Lacets`: no hypothesis on centralisers is left, and `Π̂_{0,3}` is a
subgroup of `E` by construction (`Folder140_3PiHat`).

## What is proved

* `existsUnique_conj_sigma`, `existsUnique_alpha`: the solutions in `Π̂_{0,3}` of `h σ(h) = 1` are
  the `β σ(β)⁻¹`, and those of `g ρ(g) ρ²(g) = 1` are the `α ρ(α)⁻¹`, `α ∈ Π̂_{0,3} · {1, τ_∞}`,
  with uniqueness. Pages 128–130 have it for the discrete groups and admit it for the profinite
  ones.
* `eq_one_of_commute_tau`, `eq_one_of_commute_sigma`: formulas (33) and (38), which the same pages
  admit: `1` is the only element of `Π̂_{0,3} · {1, τ_∞}` that commutes with `ρ`, and the only
  element of `Π̂_{0,3}` that commutes with `σ`.
* `existsUnique_fix_sigma`, `existsUnique_commute_sigma`: page 74, the existence and the uniqueness
  of the representative that commutes with `σ_∞`.
* `map_loop_eq_iff`: an automorphism `u` that induces the identity on `𝔖₃` normalises `L_0` if and
  only if `u(ε_0) = c ε_0` with `c ∈ L_0` (page 209).
* `existsUnique_solution`, `IsSolution.existsUnique_hom`: the automorphisms `u` that normalise `L_0`
  correspond to the solutions `(α, β)` of the « relation des lacets » whose endomorphism is
  bijective (pages 209–210).
* `exists_solution_of_class`, `IsSolution.eq_mul_left_iff`: their outer classes modulo `Π̂_{0,3}`
  correspond to these solutions modulo `(α, β) ↦ (d α, d β)`, `d ∈ L_0` (page 211). The group law
  (125) is in `Folder140_3Lacets`.

As on pages 209–211, the couples `(α, β)` describe only the `u` that normalise `L_0`; every class
that respects the loops contains one. The convention is that of (116) and (117), `u(ρ) = α ρ α⁻¹`
and `u(σ) = β σ β⁻¹`; (118) has `α` and `β` exchanged.

The « u » of these pages are the automorphisms of `𝔊̂⁺_{0,3}` that respect the loops and induce the
identity on `𝔖₃`, the group `ℳ^{!∼}_{0,3}` of (1), (5) and (8), pages 181 and 182.

That the endomorphism of a solution is bijective is proved in `Folder140_3Generation`
(`IsSolution.bijective`). A margin of page 210 leaves aside the « condition
liminaire » on the generating relations; page 74, b) asks that `σ_∞` and `g ρ` generate `𝔊̂⁺_{0,3}`
topologically. `Folder140_3Hopf` proves that this is a criterion, and `Folder140_3Datum` has the
parametrisation of page 74 by an element of `Π̂_{0,3}/L_0` and a multiplier.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, cote 140-3, pp. 74, 128–130, 181–182, 209–211;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_3

open Folder140_2 Equiv

universe u

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E] {σ ρ : E} {θ : E →* Perm (ZMod 3)}

/-! ### Solutions of `h σ(h) = 1` and centralisers -/

/-- Page 130, formula (38): an element of `Π̂_{0,3}` that commutes with `σ` is `1`. The page
admits it, as the extension to `Π̂_{0,3}` of the statement `Π_{0,3}^{σ_∞} = {1}` made just before.
Formula (38) itself is left unfinished: only `Π̂_{0,3}` is written, without exponent or right-hand
side. The statement is read from the sentence that introduces it. -/
@[montpellier "140-3, 130"]
theorem eq_one_of_commute_sigma (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {n : E}
    (hn : θ n = 1) (hc : Commute n σ) : n = 1 :=
  hE.eq_one_of_ker h two_ne_zero (pow_eq_one_of_mem hE.sq (hE.mem_of_commute_sigma hc)) hn

/-- An endomorphism of `E` induces the identity on `𝔖₃` if it does so on `σ` and `ρ`. -/
lemma theta_comp (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (u : E →ₜ* E)
    (h1 : θ (u σ) = θ σ) (h2 : θ (u ρ) = θ ρ) (e : E) : θ (u e) = θ e := by
  let H : Subgroup E := (θ.comp u.toMonoidHom).eqLocus θ
  have hH : IsOpen (H : Set E) := by
    refine Subgroup.isOpen_mono (H₁ := θ.ker ⊓ θ.ker.comap u.toMonoidHom) ?_
      (h.isOpen.inter (h.isOpen.preimage (map_continuous u)))
    rintro z ⟨h1, h2⟩
    exact (show θ (u z) = 1 from h2).trans (show θ z = 1 from h1).symm
  exact (hE.eq_top_of_isClosed H (Subgroup.isClosed_of_isOpen _ hH) h1 h2).ge
    (Subgroup.mem_top e)

/-- An element of `Π̂_{0,3}` that commutes with `ρ` is `1`. -/
lemma eq_one_of_commute_rho (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {n : E}
    (hn : θ n = 1) (hc : Commute n ρ) : n = 1 :=
  hE.eq_one_of_ker h three_ne_zero (pow_eq_one_of_mem hE.cube (hE.mem_of_commute_rho hc)) hn

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- `ρ` is not conjugate to `ρ⁻¹`. -/
lemma not_conj_inv (hE : IsModularBasis σ ρ) (g : E) : g * ρ⁻¹ * g⁻¹ ≠ ρ := by
  intro h1
  have h3 : (.ofAdd 1 : Multiplicative (ZMod 3)) ^ 3 = 1 := by decide
  have h4 : (.ofAdd 1 : Multiplicative (ZMod 3))⁻¹ ≠ .ofAdd 1 := by decide
  obtain ⟨φ, -, -, h2⟩ := hE.exists_hom (ULift.{u} (Multiplicative (ZMod 3))) 1 ⟨.ofAdd 1⟩
    (one_pow _) (congr_arg ULift.up h3)
  have h5 := congr_arg φ h1
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, h2] at h5
  exact h4 (congr_arg ULift.down h5)

/-- Page 129, formulas (35) and (36), in the profinite group, where page 130 admits them: every
`h ∈ Π̂_{0,3}` with `h σ(h) = 1` is `β σ(β)⁻¹` for one and only one `β ∈ Π̂_{0,3}`. The statement is
for `e = h σ`: an element `e` with `e² = 1` that lies over the image of `σ` in `𝔖₃` is
`β σ β⁻¹`. -/
@[montpellier "140-3, 129", montpellier "140-3, 130"]
theorem existsUnique_conj_sigma (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {e : E}
    (he : e ^ 2 = 1) (heθ : θ e = θ σ) : ∃! β, θ β = 1 ∧ e = β * σ * β⁻¹ := by
  have h1 : e ≠ 1 := by
    rintro rfl
    rw [map_one, h.sigma] at heθ
    exact absurd heθ (by decide)
  obtain ⟨g, rfl⟩ := hE.conj_of_sq he h1
  have h2 : ∀ x : Perm (ZMod 3), x * Equiv.neg _ * x⁻¹ = Equiv.neg _ → x = 1 ∨ x = Equiv.neg _ := by
    decide
  have h3 : ∃ β, θ β = 1 ∧ g * σ * g⁻¹ = β * σ * β⁻¹ := by
    rw [map_mul, map_mul, map_inv, h.sigma] at heθ
    rcases h2 _ heθ with h4 | h4
    · exact ⟨g, h4, rfl⟩
    · refine ⟨g * σ, ?_, by group⟩
      rw [map_mul, h4, h.sigma]
      decide
  obtain ⟨β, hβ, h4⟩ := h3
  refine ⟨β, ⟨hβ, h4⟩, fun γ ⟨hγ, h5⟩ => ?_⟩
  refine (inv_mul_eq_one.1 (eq_one_of_commute_sigma hE h (n := β⁻¹ * γ) ?_ ?_)).symm
  · rw [map_mul, map_inv, hβ, hγ, inv_one, one_mul]
  · rw [h4] at h5
    calc β⁻¹ * γ * σ = β⁻¹ * (γ * σ * γ⁻¹) * γ := by group
      _ = σ * (β⁻¹ * γ) := by rw [← h5]; group

/-! ### The theorem of page 74 -/

/-- Page 74, theorem, on `𝔊̂⁺_{0,3}`: if `u` induces the identity on `𝔖₃`, there is one and only one
`n ∈ Π̂_{0,3}` such that `int(n) ∘ u` fixes `σ`. -/
@[montpellier "140-3, 74"]
theorem existsUnique_fix_sigma (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (u : E →* E)
    (hu : ∀ e, θ (u e) = θ e) : ∃! n, θ n = 1 ∧ n * u σ * n⁻¹ = σ := by
  obtain ⟨β, ⟨hβ, h1⟩, h2⟩ := existsUnique_conj_sigma hE h (e := u σ)
    (by rw [← map_pow, hE.sq, map_one]) (hu σ)
  refine ⟨β⁻¹, ⟨by rw [map_inv, hβ, inv_one], by rw [h1]; group⟩, fun n ⟨hn, h3⟩ => ?_⟩
  have h4 : u σ = n⁻¹ * σ * n⁻¹⁻¹ := by
    calc u σ = n⁻¹ * (n * u σ * n⁻¹) * n⁻¹⁻¹ := by group
      _ = _ := by rw [h3]
  rw [← h2 n⁻¹ ⟨by rw [map_inv, hn, inv_one], h4⟩, inv_inv]

/-- Page 74, theorem, the existence and the uniqueness, on `Π̂_{0,3}`: let `v` be an automorphism of
`Π̂_{0,3}` that commutes with the action of `𝔖₃` up to inner automorphisms. There is one and only
one `n ∈ Π̂_{0,3}` such that `int(n) ∘ v` commutes with the action of `σ`.

The page has `v` that respects the loops; this is not used. It goes on with a description of these
automorphisms by an element of `Π̂_{0,3}/L_0` and a multiplier, which is not proved here. -/
@[montpellier "140-3, 74"]
theorem existsUnique_commute_sigma (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ)
    (v : MulAut θ.ker) (hv : ∀ e, ∃ n ∈ θ.ker, ∀ x y : θ.ker, (y : E) = e * x * e⁻¹ →
      (v y : E) = n * e * v x * (n * e)⁻¹) :
    ∃! n : θ.ker, ∀ x y : θ.ker, (y : E) = σ * x * σ⁻¹ →
      ((n * v y * n⁻¹ : θ.ker) : E) = σ * (n * v x * n⁻¹ : θ.ker) * σ⁻¹ := by
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  have hZ : Subgroup.center θ.ker = ⊥ := by
    have h1 := (h.isLoopBasis hE).centralizer_eq_bot_of_isOpen (by omega) ⊤ isOpen_univ
    rwa [Subgroup.coe_top, Subgroup.centralizer_univ] at h1
  obtain ⟨V, ⟨hV, hVN⟩, -⟩ := existsUnique_extension hZ v hv
  have hVθ (e : E) : θ (V.toMonoidHom e) = θ e := by
    have h1 : θ (V e * e⁻¹) = 1 := hVN e
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  have key (n : θ.ker) : (∀ x y : θ.ker, (y : E) = σ * x * σ⁻¹ →
      ((n * v y * n⁻¹ : θ.ker) : E) = σ * (n * v x * n⁻¹ : θ.ker) * σ⁻¹) ↔
      (n : E) * V σ * (n : E)⁻¹ = σ := by
    constructor
    · intro h1
      -- `σ⁻¹ (n V(σ) n⁻¹)` is in `Π̂_{0,3}` and centralises it
      refine (inv_mul_eq_one.1 (eq_one_of_center hZ (N := θ.ker) ?_ fun z hz => ?_)).symm
      · rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hVθ σ |>.symm]
        rw [show θ n = 1 from n.property]
        simp
      · obtain ⟨x, hx⟩ := v.surjective (n⁻¹ * ⟨z, hz⟩ * n)
        have h2 : (v x : E) = (n : E)⁻¹ * z * n := congr_arg Subtype.val hx
        have h3 := h1 x ⟨σ * x * σ⁻¹, θ.normal_ker.conj_mem _ x.property σ⟩ rfl
        change (n : E) * v _ * (n : E)⁻¹ = σ * (n * v x * (n : E)⁻¹) * σ⁻¹ at h3
        rw [← hV, map_mul, map_mul, map_inv, hV, h2] at h3
        calc σ⁻¹ * (n * V σ * (n : E)⁻¹) * z =
            σ⁻¹ * (n * (V σ * ((n : E)⁻¹ * z * n) * (V σ)⁻¹) * (n : E)⁻¹) *
              (n * V σ * (n : E)⁻¹) := by group
          _ = z * (σ⁻¹ * (n * V σ * (n : E)⁻¹)) := by rw [h3]; group
    · intro h1 x y hy
      change (n : E) * v y * (n : E)⁻¹ = σ * (n * v x * (n : E)⁻¹) * σ⁻¹
      have h2 : V σ = (n : E)⁻¹ * σ * n := by
        calc V σ = (n : E)⁻¹ * (n * V σ * (n : E)⁻¹) * n := by group
          _ = _ := by rw [h1]
      rw [← hV, hy, map_mul, map_mul, map_inv, hV, h2]
      group
  obtain ⟨n, ⟨hn, h1⟩, h2⟩ := existsUnique_fix_sigma hE h V.toMonoidHom hVθ
  exact ⟨⟨n, hn⟩, (key _).2 h1, fun m hm => Subtype.ext (h2 m ⟨m.property, (key m).1 hm⟩)⟩

/-! ### The stabiliser of `L_0` -/

section Stabiliser

omit [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- The closed subgroup generated by an element of `Π̂_{0,3}` is the same in `Π̂_{0,3}` and in
`E`. -/
lemma mem_closedZpowers_ker (h : IsProj σ ρ θ) (a c : θ.ker) :
    c ∈ closedZpowers a ↔ (c : E) ∈ closedZpowers (a : E) := by
  have h0 : IsClosed (closedZpowers a : Set θ.ker) := Subgroup.isClosed_topologicalClosure _
  have h1 : IsClosed (((closedZpowers a).map θ.ker.subtype : Subgroup E) : Set E) :=
    (Subgroup.isClosed_of_isOpen _ h.isOpen).isClosedEmbedding_subtypeVal.isClosedMap _ h0
  constructor
  · intro hc
    have h2 : closedZpowers a ≤ (closedZpowers (a : E)).comap θ.ker.subtype :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (mem_closedZpowers (a : E)))
        ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtypeVal)
    exact h2 hc
  · intro hc
    have h2 : closedZpowers (a : E) ≤ (closedZpowers a).map θ.ker.subtype :=
      Subgroup.topologicalClosure_minimal _
        (Subgroup.zpowers_le.2 ⟨a, mem_closedZpowers a, rfl⟩) h1
    obtain ⟨c', hc', h3⟩ := h2 hc
    have h4 : c' = c := Subtype.ext h3
    exact h4 ▸ hc'

omit [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- The elements of `L_0` are in `Π̂_{0,3}`. -/
lemma theta_eq_one (h : IsProj σ ρ θ) {c : E} (hc : c ∈ closedZpowers ((σ * ρ) ^ 2)) : θ c = 1 := by
  have h1 : closedZpowers ((σ * ρ) ^ 2) ≤ θ.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h.mem_ker.1)
      (Subgroup.isClosed_of_isOpen _ h.isOpen)
  exact h1 hc

/-- `L_0` is malnormal in `Π̂_{0,3}`. -/
lemma mem_loop_of_conj_mem (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {d c : E} (hd : θ d = 1)
    (hc1 : c ≠ 1) (hc : c ∈ closedZpowers ((σ * ρ) ^ 2))
    (hdc : d * c * d⁻¹ ∈ closedZpowers ((σ * ρ) ^ 2)) : d ∈ closedZpowers ((σ * ρ) ^ 2) := by
  have : CompactSpace θ.ker :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ h.isOpen).isCompact
  refine (mem_closedZpowers_ker h (h.loops 0) ⟨d, hd⟩).1 ?_
  refine (h.isLoopBasis hE).mem_of_conj_mem (by omega) 0 (c := ⟨c, theta_eq_one h hc⟩)
    (fun h1 => hc1 (congr_arg Subtype.val h1)) ?_ ?_
  · exact (mem_closedZpowers_ker h _ _).2 hc
  · exact (mem_closedZpowers_ker h _ _).2 hdc

omit [CompactSpace E] in
/-- `ε_0 = σ ρ` commutes with `L_0`. -/
lemma commute_eps {c : E} (hc : c ∈ closedZpowers ((σ * ρ) ^ 2)) : Commute c (σ * ρ) := by
  have h1 : closedZpowers ((σ * ρ) ^ 2) ≤ Subgroup.centralizer {σ * ρ} := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_)
      (Set.isClosed_centralizer _)
    exact Subgroup.mem_centralizer_singleton_iff.2 ((Commute.refl (σ * ρ)).pow_left 2)
  exact Subgroup.mem_centralizer_singleton_iff.1 (h1 hc)

omit [CompactSpace E] in
lemma mul_eps_sq {c : E} (hc : c ∈ closedZpowers ((σ * ρ) ^ 2)) :
    (c * (σ * ρ)) ^ 2 = c ^ 2 * (σ * ρ) ^ 2 := (commute_eps hc).mul_pow 2

/-- `c² l_0 ≠ 1` for `c ∈ L_0`: the multiplier `2ν + 1` is not `0`. -/
lemma sq_mul_ne_one (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) {c : E}
    (hc : c ∈ closedZpowers ((σ * ρ) ^ 2)) : c ^ 2 * (σ * ρ) ^ 2 ≠ 1 := fun h1 =>
  sq_mul_loop_ne_one (h.isLoopBasis hE) ⟨c, theta_eq_one h hc⟩ (Subtype.ext h1)

/-- Page 209, formula (114): let `u` be a continuous automorphism of the profinite group presented
by `σ² = ρ³ = 1` that induces the identity on `𝔖₃`. It maps `L_0` onto itself if and only if
`u(ε_0) = c ε_0` with `c ∈ L_0`; on the page `c = l_0^ν` and `u(ε_0) = ε_0^μ`, `μ = 2 ν + 1`. -/
@[montpellier "140-3, 209"]
theorem map_loop_eq_iff (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (u : MulAut E)
    (huc : Continuous u) (hu : ∀ e, θ (u e) = θ e) :
    (closedZpowers ((σ * ρ) ^ 2)).map u.toMonoidHom = closedZpowers ((σ * ρ) ^ 2) ↔
      ∃ c ∈ closedZpowers ((σ * ρ) ^ 2), u (σ * ρ) = c * (σ * ρ) := by
  have hl := mem_closedZpowers ((σ * ρ) ^ 2)
  have hl1 : (σ * ρ) ^ 2 ≠ 1 := by simpa using sq_mul_ne_one hE h (one_mem _)
  constructor
  · intro h1
    refine ⟨u (σ * ρ) * (σ * ρ)⁻¹, ?_, by group⟩
    obtain ⟨y, hy, hy'⟩ : (σ * ρ) ^ 2 ∈ (closedZpowers ((σ * ρ) ^ 2)).map u.toMonoidHom := by
      rw [h1]
      exact hl
    have h2 : Commute ((σ * ρ) ^ 2) (u (σ * ρ)) := by
      have h3 := (commute_eps hy).map u.toMonoidHom
      rw [hy'] at h3
      exact h3
    have h4 : Commute (u (σ * ρ) * (σ * ρ)⁻¹) ((σ * ρ) ^ 2) :=
      (h2.symm.mul_left ((commute_eps hl).symm.inv_left))
    refine mem_loop_of_conj_mem hE h ?_ hl1 hl ?_
    · rw [map_mul, map_inv, hu, mul_inv_cancel]
    · rw [h4.eq, mul_inv_cancel_right]
      exact hl
  · rintro ⟨c, hc, h1⟩
    have h2 : u ((σ * ρ) ^ 2) = c ^ 2 * (σ * ρ) ^ 2 := by rw [map_pow, h1, mul_eps_sq hc]
    have h3 : u ((σ * ρ) ^ 2) ∈ closedZpowers ((σ * ρ) ^ 2) := by
      rw [h2]
      exact mul_mem (pow_mem hc 2) hl
    refine le_antisymm (Subgroup.map_le_iff_le_comap.2 ?_) ?_
    · exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h3)
        ((Subgroup.isClosed_topologicalClosure _).preimage huc)
    · refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_)
        (((Subgroup.isClosed_topologicalClosure _).isCompact.image huc).isClosed)
      obtain ⟨y, hy⟩ := u.surjective ((σ * ρ) ^ 2)
      refine ⟨y, ?_, hy⟩
      have h4 : Commute y ((σ * ρ) ^ 2) := by
        have h5 : Commute (u y) (u ((σ * ρ) ^ 2)) := by
          rw [hy]
          exact commute_of_mem hl h3
        have h6 : u (y * (σ * ρ) ^ 2) = u ((σ * ρ) ^ 2 * y) := by
          rw [map_mul, map_mul]
          exact h5
        exact u.injective h6
      refine mem_loop_of_conj_mem hE h ?_ hl1 hl ?_
      · rw [← hu, hy]
        exact h.mem_ker.1
      · rw [h4.eq, mul_inv_cancel_right]
        exact hl

end Stabiliser

/-! ### The corollary of page 211

`F` is a group that contains `E`, by `j`, and an element `τ`, the `τ_∞` of the pages, that acts on
`E` by `σ ↦ σ` and `ρ ↦ σ ρ⁻¹ σ⁻¹ = l_1⁻¹ ρ` (page 129, (34)). -/

section Corollary

variable {F : Type*} [Group F]

/-- The group `F` generated by `E` and `τ_∞`: the relations used. -/
structure IsTau (σ ρ : E) (j : E →* F) (τ : F) : Prop where
  /-- `E` is a subgroup -/
  injective : Function.Injective j
  /-- `τ_∞² = 1` -/
  sq : τ ^ 2 = 1
  /-- `τ_∞` commutes with `σ_∞` -/
  sigma : τ * j σ * τ⁻¹ = j σ
  /-- the action on `ρ` -/
  rho : τ * j ρ * τ⁻¹ = j (σ * ρ⁻¹ * σ⁻¹)

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
/-- Page 129, formula (34): `τ_∞ ρ(τ_∞)⁻¹ = l_1⁻¹`. -/
lemma IsTau.eq_inv (hE : IsModularBasis σ ρ) {j : E →* F} {τ : F} (ht : IsTau σ ρ j τ) :
    τ * (j ρ * τ * (j ρ)⁻¹)⁻¹ = j (((ρ * σ) ^ 2)⁻¹) := by
  have h1 : τ * (j ρ * τ * (j ρ)⁻¹)⁻¹ = τ * j ρ * τ⁻¹ * (j ρ)⁻¹ := by group
  have h2 : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← _root_.sq, hE.sq])
  rw [h1, ht.rho, ← map_inv, ← map_mul]
  congr 1
  rw [_root_.sq, mul_inv_rev, mul_inv_rev, h2]
  simp only [mul_assoc]

/-- Such a group exists. -/
theorem IsModularBasis.exists_isTau (hE : IsModularBasis σ ρ) :
    ∃ (F : Type u) (_ : Group F) (j : E →* F) (τ : F), IsTau σ ρ j τ := by
  have hσ : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right (by rw [← _root_.sq, hE.sq])
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := hE.lift E σ (σ * ρ⁻¹ * σ⁻¹) hE.sq
    (by rw [conj_pow, inv_pow, hE.cube, inv_one, mul_one, mul_inv_cancel])
  have h3 : T.comp T = ContinuousMonoidHom.id E := by
    refine (hE.lift E σ ρ hE.sq hE.cube).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · change T (T σ) = σ
      rw [h1, h1]
    · change T (T ρ) = ρ
      rw [h2, map_mul, map_mul, map_inv, map_inv, h1, h2, hσ]
      calc σ * (σ * ρ⁻¹ * σ)⁻¹ * σ = σ * σ⁻¹ * ρ * (σ⁻¹ * σ) := by group
        _ = ρ := by group
  have h4 (e : E) : T (T e) = e := congr($h3 e)
  let T' : MulAut E := MulEquiv.ofBijective T
    ⟨fun a b hab => by rw [← h4 a, hab, h4], fun e => ⟨T e, h4 e⟩⟩
  refine ⟨E ⋊[MonoidHom.id (MulAut E)] MulAut E, inferInstance, SemidirectProduct.inl,
    SemidirectProduct.inr T', SemidirectProduct.inl_injective, ?_, ?_, ?_⟩
  · rw [← map_pow]
    have h5 : T' ^ 2 = 1 := by
      ext e
      exact h4 e
    rw [h5, map_one]
  · rw [← map_inv, ← SemidirectProduct.inl_aut]
    exact congr_arg _ h1
  · rw [← map_inv, ← SemidirectProduct.inl_aut]
    exact congr_arg _ h2

/-- A solution `(α, β)` of the « relation des lacets » on page 210: `α ∈ Π̂_{0,3} · {1, τ_∞}`,
`β ∈ Π̂_{0,3}`, and `α ρ(α)⁻¹ = (β σ(β)⁻¹) σ(c)` for some `c ∈ L_0`; on the page `c = l_0^ν`. -/
structure IsSolution (σ ρ : E) (θ : E →* Perm (ZMod 3)) (j : E →* F) (τ : F) (α : F) (β : E) :
    Prop where
  /-- `α ∈ Π̂_{0,3} · {1, τ_∞}` -/
  left : ∃ a, θ a = 1 ∧ (α = j a ∨ α = j a * τ)
  /-- `β ∈ Π̂_{0,3}` -/
  right : θ β = 1
  /-- the relation -/
  rel : ∃ c ∈ closedZpowers ((σ * ρ) ^ 2), LoopRelation (j σ) (j ρ) α (j β) (j c)

/-- The couple `(α, β)` describes `u`: `u(ρ) = α ρ α⁻¹` and `u(σ) = β σ β⁻¹`. -/
def Describes (σ ρ : E) (j : E →* F) (α : F) (β : E) (u : E → E) : Prop :=
  j (u ρ) = α * j ρ * α⁻¹ ∧ u σ = β * σ * β⁻¹

variable {j : E →* F} {τ : F}

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
lemma conj_mul_tau (a : E) (hr : τ * j ρ * τ⁻¹ = j (σ * ρ⁻¹ * σ⁻¹)) :
    j a * τ * j ρ * (j a * τ)⁻¹ = j (a * σ * ρ⁻¹ * (a * σ)⁻¹) := by
  calc _ = j a * (τ * j ρ * τ⁻¹) * (j a)⁻¹ := by group
    _ = _ := by
      rw [hr, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group

/-- Page 129, formula (33), announced there as « à vérifier ultérieurement »: `1` is the only
element of `Π̂_{0,3} · {1, τ_∞}` that commutes with `ρ`. -/
@[montpellier "140-3, 129"]
theorem eq_one_of_commute_tau (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ)
    {α : F} (hα : ∃ a, θ a = 1 ∧ (α = j a ∨ α = j a * τ)) (hc : Commute α (j ρ)) : α = 1 := by
  obtain ⟨a, ha, rfl | rfl⟩ := hα
  · have h1 : Commute a ρ := ht.injective (by rw [map_mul, map_mul]; exact hc)
    rw [eq_one_of_commute_rho hE h ha h1, map_one]
  · exfalso
    refine not_conj_inv hE (a * σ) (ht.injective ?_)
    rw [← conj_mul_tau a ht.rho, hc.eq, mul_inv_cancel_right]

/-- An endomorphism is described by at most one couple. -/
lemma Describes.unique (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ)
    {u : E → E} {α α' : F} {β β' : E} (hα : ∃ a, θ a = 1 ∧ (α = j a ∨ α = j a * τ))
    (hα' : ∃ a, θ a = 1 ∧ (α' = j a ∨ α' = j a * τ)) (hβ : θ β = 1) (hβ' : θ β' = 1)
    (hu : Describes σ ρ j α β u) (hu' : Describes σ ρ j α' β' u) : α' = α ∧ β' = β := by
  constructor
  · -- the classes of `α` and `α'` modulo `Π̂_{0,3}` are the same, as `ρ` is not conjugate to `ρ⁻¹`
    have h0 := hu.1.symm.trans hu'.1
    have hτi : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (by rw [← _root_.sq, ht.sq])
    have h1 : Commute (α⁻¹ * α') (j ρ) := by
      calc α⁻¹ * α' * j ρ = α⁻¹ * (α' * j ρ * α'⁻¹) * α' := by group
        _ = j ρ * (α⁻¹ * α') := by rw [← h0]; group
    obtain ⟨a, ha, h2⟩ := hα
    obtain ⟨b, hb, h3⟩ := hα'
    have mixed {a b : E} (h4 : j b * j ρ * (j b)⁻¹ = j a * τ * j ρ * (j a * τ)⁻¹) : False := by
      rw [conj_mul_tau a ht.rho, ← map_inv, ← map_mul, ← map_mul] at h4
      have h5 := ht.injective h4
      refine not_conj_inv hE (b⁻¹ * (a * σ)) ?_
      calc _ = b⁻¹ * (a * σ * ρ⁻¹ * (a * σ)⁻¹) * b := by group
        _ = ρ := by rw [← h5]; group
    have done {a b : E} (ha : θ a = 1) (hb : θ b = 1) (hc : j b * j ρ * (j b)⁻¹ =
        j a * j ρ * (j a)⁻¹) : b = a := by
      refine (inv_mul_eq_one.1 (eq_one_of_commute_rho hE h (n := a⁻¹ * b) ?_ ?_)).symm
      · rw [map_mul, map_inv, ha, hb, inv_one, one_mul]
      · have h4 : b * ρ * b⁻¹ = a * ρ * a⁻¹ := ht.injective (by
          simpa only [map_mul, map_inv] using hc)
        calc a⁻¹ * b * ρ = a⁻¹ * (b * ρ * b⁻¹) * b := by group
          _ = ρ * (a⁻¹ * b) := by rw [h4]; group
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
    · rw [done ha hb h0.symm]
    · exact (mixed h0).elim
    · exact (mixed h0.symm).elim
    · rw [conj_mul_tau a ht.rho, conj_mul_tau b ht.rho] at h0
      have h4 : a * σ * ρ * (a * σ)⁻¹ = b * σ * ρ * (b * σ)⁻¹ := by
        have h5 := congr_arg (·⁻¹) (ht.injective h0)
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using h5
      -- `σ⁻¹ a⁻¹ b σ` is in `Π̂_{0,3}` and commutes with `ρ`
      have h5 : σ⁻¹ * (a⁻¹ * b) * σ = 1 := by
        refine eq_one_of_commute_rho hE h ?_ ?_
        · rw [map_mul, map_mul, map_mul, map_inv, map_inv, ha, hb]
          simp
        · calc σ⁻¹ * (a⁻¹ * b) * σ * ρ = σ⁻¹ * a⁻¹ * (b * σ * ρ * (b * σ)⁻¹) * b * σ := by group
            _ = ρ * (σ⁻¹ * (a⁻¹ * b) * σ) := by rw [← h4]; group
      have h6 : a = b := by
        refine inv_mul_eq_one.1 ?_
        calc a⁻¹ * b = σ * (σ⁻¹ * (a⁻¹ * b) * σ) * σ⁻¹ := by group
          _ = 1 := by rw [h5]; group
      rw [h6]
  · have h1 := hu.2.symm.trans hu'.2
    refine (inv_mul_eq_one.1 (eq_one_of_commute_sigma hE h (n := β⁻¹ * β') ?_ ?_)).symm
    · rw [map_mul, map_inv, hβ, hβ', inv_one, one_mul]
    · calc β⁻¹ * β' * σ = β⁻¹ * (β' * σ * β'⁻¹) * β' := by group
        _ = σ * (β⁻¹ * β') := by rw [← h1]; group

/-- Every endomorphism that induces the identity on `𝔖₃` is described by a couple `(α, β)`, with
`α ∈ Π̂_{0,3} · {1, τ_∞}` and `β ∈ Π̂_{0,3}`. -/
lemma exists_describes (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ)
    (u : E →* E) (hu : ∀ e, θ (u e) = θ e) : ∃ (α : F) (β : E),
      (∃ a, θ a = 1 ∧ (α = j a ∨ α = j a * τ)) ∧ θ β = 1 ∧ Describes σ ρ j α β u := by
  obtain ⟨β, ⟨hβ, h1⟩, -⟩ := existsUnique_conj_sigma hE h (e := u σ)
    (by rw [← map_pow, hE.sq, map_one]) (hu σ)
  have h2 : u ρ ≠ 1 := by
    intro h3
    have h4 := hu ρ
    rw [h3, map_one, h.rho] at h4
    exact absurd h4 (by decide)
  obtain ⟨g, hg⟩ := hE.conj_of_cube (e := u ρ) (by rw [← map_pow, hE.cube, map_one]) h2
  have h5 := hu ρ
  rcases hg with hg | hg
  · -- `g` may be changed by a power of `ρ`
    have key : ∀ x : Perm (ZMod 3), x * Equiv.addRight 1 * x⁻¹ = Equiv.addRight 1 →
        ∃ k : Fin 3, x * Equiv.addRight 1 ^ (k : ℕ) = 1 := by decide
    rw [hg, map_mul, map_mul, map_inv, h.rho] at h5
    obtain ⟨k, hk⟩ := key _ h5
    refine ⟨j (g * ρ ^ (k : ℕ)), β, ⟨_, ?_, .inl rfl⟩, hβ, ?_, h1⟩
    · rw [map_mul, map_pow, h.rho, hk]
    · rw [hg, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
  · have key : ∀ x : Perm (ZMod 3), x * (Equiv.addRight 1)⁻¹ * x⁻¹ = Equiv.addRight 1 →
        ∃ k : Fin 3, x * Equiv.addRight 1 ^ (k : ℕ) * (Equiv.neg _)⁻¹ = 1 := by decide
    rw [hg, map_mul, map_mul, map_inv, map_inv, h.rho] at h5
    obtain ⟨k, hk⟩ := key _ h5
    refine ⟨j (g * ρ ^ (k : ℕ) * σ⁻¹) * τ, β, ⟨_, ?_, .inr rfl⟩, hβ, ?_, h1⟩
    · rw [map_mul, map_mul, map_pow, map_inv, h.rho, h.sigma, hk]
    · rw [conj_mul_tau _ ht.rho, hg]
      congr 1
      group

/-- Pages 128–129, for the profinite group, where page 129 admits it: every `g ∈ Π̂_{0,3}` with
`g ρ(g) ρ²(g) = 1`, that is `(g ρ)³ = 1`, is `α ρ(α)⁻¹` for one and only one
`α ∈ Π̂_{0,3} · {1, τ_∞}`. -/
@[montpellier "140-3, 128–129"]
theorem existsUnique_alpha (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ) {g : E}
    (hg : θ g = 1) (hg3 : (g * ρ) ^ 3 = 1) :
    ∃! α : F, (∃ a, θ a = 1 ∧ (α = j a ∨ α = j a * τ)) ∧ j g = α * (j ρ * α * (j ρ)⁻¹)⁻¹ := by
  obtain ⟨u, ⟨h1, h2⟩, -⟩ := hE.lift E σ (g * ρ) hE.sq hg3
  have hu (e : E) : θ (u e) = θ e := theta_comp hE h u (by rw [h1])
    (by rw [h2, map_mul, hg, one_mul]) e
  obtain ⟨α, β, hα, hβ, h3⟩ := exists_describes hE h ht u.toMonoidHom hu
  have key (α : F) : j g = α * (j ρ * α * (j ρ)⁻¹)⁻¹ ↔ j (u ρ) = α * j ρ * α⁻¹ := by
    have h4 : α * (j ρ * α * (j ρ)⁻¹)⁻¹ = α * j ρ * α⁻¹ * (j ρ)⁻¹ := by group
    rw [h4, h2, map_mul, eq_mul_inv_iff_mul_eq]
  refine ⟨α, ⟨hα, (key α).2 h3.1⟩, fun α' ⟨hα', h4⟩ => ?_⟩
  exact (Describes.unique hE h ht hα hα' hβ hβ h3 ⟨(key α').1 h4, h3.2⟩).1

omit [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] in
lemma Describes.loopRelation_iff (hE : IsModularBasis σ ρ) (ht : IsTau σ ρ j τ) {u : E →* E}
    {α : F} {β c : E} (hu : Describes σ ρ j α β u) :
    LoopRelation (j σ) (j ρ) α (j β) (j c) ↔ u (σ * ρ) = c * (σ * ρ) := by
  rw [Folder140_3.loopRelation_iff (by rw [← map_pow, hE.sq, map_one]), ← hu.1, ← map_inv,
    ← map_mul, ← map_mul, ← hu.2, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ht.injective.eq_iff]

/-- Pages 209–210, proposition: let `u` be a continuous automorphism of the profinite group `E`
presented by `σ² = ρ³ = 1` that induces the identity on `𝔖₃` and maps `L_0` onto itself. There is
one and only one couple `(α, β)`, `α ∈ Π̂_{0,3} · {1, τ_∞}`, `β ∈ Π̂_{0,3}`, that satisfies the
« relation des lacets » and describes `u`: `u(ρ) = α ρ α⁻¹`, `u(σ) = β σ β⁻¹`. -/
@[montpellier "140-3, 209–210"]
theorem existsUnique_solution (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ) (ht : IsTau σ ρ j τ)
    (u : MulAut E) (huc : Continuous u) (hu : ∀ e, θ (u e) = θ e)
    (hL : (closedZpowers ((σ * ρ) ^ 2)).map u.toMonoidHom = closedZpowers ((σ * ρ) ^ 2)) :
    ∃! p : F × E, IsSolution σ ρ θ j τ p.1 p.2 ∧ Describes σ ρ j p.1 p.2 u := by
  obtain ⟨c, hc, h1⟩ := (map_loop_eq_iff hE h u huc hu).1 hL
  obtain ⟨α, β, hα, hβ, h2⟩ := exists_describes hE h ht u.toMonoidHom hu
  refine ⟨(α, β), ⟨⟨hα, hβ, c, hc, (h2.loopRelation_iff hE ht).2 h1⟩, h2⟩, ?_⟩
  rintro ⟨α', β'⟩ ⟨h3, h4⟩
  obtain ⟨h5, h6⟩ := Describes.unique hE h ht hα h3.left hβ h3.right h2 h4
  exact Prod.ext h5 h6

/-- Pages 209–210, the converse: a solution `(α, β)` describes one and only one continuous
endomorphism `u` of `E`. It induces the identity on `𝔖₃`, and if it is bijective it maps `L_0` onto
itself. The proposition states a bijection with all the solutions, but a margin of page 210 says
that the « condition liminaire » on the generating relations is left aside; page 74, b) asks that
`σ_∞` and `u(ρ)` generate topologically. -/
@[montpellier "140-3, 209–210"]
theorem IsSolution.existsUnique_hom (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ)
    (ht : IsTau σ ρ j τ) {α : F} {β : E} (hs : IsSolution σ ρ θ j τ α β) :
    ∃! u : E →ₜ* E, Describes σ ρ j α β u ∧ (∀ e, θ (u e) = θ e) ∧
      ∀ v : MulAut E, (∀ e, v e = u e) →
        (closedZpowers ((σ * ρ) ^ 2)).map v.toMonoidHom = closedZpowers ((σ * ρ) ^ 2) := by
  -- the image of `ρ`
  obtain ⟨r, hr, hr3, hrθ⟩ : ∃ r, j r = α * j ρ * α⁻¹ ∧ r ^ 3 = 1 ∧ θ r = θ ρ := by
    obtain ⟨a, ha, rfl | rfl⟩ := hs.left
    · refine ⟨a * ρ * a⁻¹, by rw [map_mul, map_mul, map_inv], ?_, ?_⟩
      · rw [conj_pow, hE.cube, mul_one, mul_inv_cancel]
      · rw [map_mul, map_mul, map_inv, ha, one_mul, inv_one, mul_one]
    · refine ⟨_, (conj_mul_tau a ht.rho).symm, ?_, ?_⟩
      · rw [conj_pow, inv_pow, hE.cube, inv_one, mul_one, mul_inv_cancel]
      · rw [map_mul, map_mul, map_inv, map_inv, map_mul, ha, h.sigma, h.rho]
        decide
  obtain ⟨u, ⟨hu1, hu2⟩, huu⟩ := hE.lift E (β * σ * β⁻¹) r
    (by rw [conj_pow, hE.sq, mul_one, mul_inv_cancel]) hr3
  have hd : Describes σ ρ j α β u := ⟨by rw [hu2, hr], hu1⟩
  have huθ (e : E) : θ (u e) = θ e := theta_comp hE h u
    (by rw [hu1, map_mul, map_mul, map_inv, hs.right, one_mul, inv_one, mul_one])
    (by rw [hu2, hrθ]) e
  refine ⟨u, ⟨hd, huθ, fun v hv => ?_⟩, fun v ⟨hv, _⟩ => huu v ⟨hv.2, ?_⟩⟩
  · have hvu : (v : E → E) = u := funext hv
    refine (map_loop_eq_iff hE h v (by rw [hvu]; exact map_continuous u)
      fun e => by rw [hv, huθ]).2 ?_
    obtain ⟨c, hc, h1⟩ := hs.rel
    refine ⟨c, hc, ?_⟩
    rw [hv]
    exact (hd.loopRelation_iff (u := u.toMonoidHom) hE ht).1 h1
  · exact ht.injective (hv.1.trans hr.symm)

/-- Page 211, corollary: let `(α, β)`, `(α', β')` be two solutions of the « relation des lacets »,
and `u`, `u'` the endomorphisms that they describe. The outer classes of `u` and `u'` modulo
`Π̂_{0,3}` are equal if and only if `(α', β') = (d α, d β)` for an element `d` of `L_0`. -/
@[montpellier "140-3, 211"]
theorem IsSolution.eq_mul_left_iff (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ)
    (ht : IsTau σ ρ j τ) {α α' : F} {β β' : E} (hs : IsSolution σ ρ θ j τ α β)
    (hs' : IsSolution σ ρ θ j τ α' β') {u u' : E →ₜ* E} (hu : Describes σ ρ j α β u)
    (hu' : Describes σ ρ j α' β' u') :
    (∃ d, θ d = 1 ∧ ∀ e, u' e = d * u e * d⁻¹) ↔
      ∃ d ∈ closedZpowers ((σ * ρ) ^ 2), α' = j d * α ∧ β' = d * β := by
  have key (d : E) : Describes σ ρ j (j d * α) (d * β) fun e => d * u e * d⁻¹ := by
    refine ⟨?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, hu.1]
      group
    · change d * u σ * d⁻¹ = _
      rw [hu.2]
      group
  constructor
  · rintro ⟨d, hd, h1⟩
    have h2 : (u' : E → E) = fun e => d * u e * d⁻¹ := funext h1
    have h3 : ∃ a, θ a = 1 ∧ (j d * α = j a ∨ j d * α = j a * τ) := by
      obtain ⟨a, ha, rfl | rfl⟩ := hs.left
      · exact ⟨d * a, by rw [map_mul, hd, ha, one_mul], .inl (map_mul ..).symm⟩
      · exact ⟨d * a, by rw [map_mul, hd, ha, one_mul], .inr (by rw [map_mul, mul_assoc])⟩
    obtain ⟨h4, h5⟩ := Describes.unique hE h ht h3 hs'.left
      (by rw [map_mul, hd, hs.right, one_mul]) hs'.right (h2 ▸ key d) hu'
    refine ⟨d, ?_, h4, h5⟩
    obtain ⟨c, hc, h6⟩ := hs.rel
    obtain ⟨c', hc', h7⟩ := hs'.rel
    have h8 : u (σ * ρ) = c * (σ * ρ) := (hu.loopRelation_iff (u := u.toMonoidHom) hE ht).1 h6
    have h9 : u' (σ * ρ) = c' * (σ * ρ) := (hu'.loopRelation_iff (u := u'.toMonoidHom) hE ht).1 h7
    refine mem_loop_of_conj_mem hE h hd (sq_mul_ne_one hE h hc)
      (mul_mem (pow_mem hc 2) (mem_closedZpowers _)) ?_
    rw [← mul_eps_sq hc, ← conj_pow, ← h8, ← h1, h9, mul_eps_sq hc']
    exact mul_mem (pow_mem hc' 2) (mem_closedZpowers _)
  · rintro ⟨d, hd, rfl, rfl⟩
    refine ⟨d, theta_eq_one h hd, fun e => ?_⟩
    let v : E →ₜ* E := ⟨(MulAut.conj d).toMonoidHom.comp u.toMonoidHom, by
      change Continuous fun e => d * u e * d⁻¹
      exact (continuous_const.mul (map_continuous u)).mul continuous_const⟩
    have h1 : u' = v := by
      refine (hE.lift E (u' σ) (u' ρ) ?_ ?_).unique ⟨rfl, rfl⟩ ⟨?_, ?_⟩
      · rw [← map_pow, hE.sq, map_one]
      · rw [← map_pow, hE.cube, map_one]
      · exact (key d).2.trans hu'.2.symm
      · exact ht.injective ((key d).1.trans hu'.1.symm)
    exact congr($h1 e)

/-- Page 211, corollary, the surjectivity: let `u` be a continuous automorphism of `E` that induces
the identity on `𝔖₃` and maps `L_0` onto a conjugate `int(a)(L_0)`, `a ∈ Π̂_{0,3}`. The outer class
of `u` modulo `Π̂_{0,3}` contains an automorphism described by a solution `(α, β)`. -/
@[montpellier "140-3, 211"]
theorem exists_solution_of_class (hE : IsModularBasis σ ρ) (h : IsProj σ ρ θ)
    (ht : IsTau σ ρ j τ) (u : MulAut E) (huc : Continuous u) (hu : ∀ e, θ (u e) = θ e) {a : E}
    (ha : θ a = 1) (hL : (closedZpowers ((σ * ρ) ^ 2)).map u.toMonoidHom =
      (closedZpowers ((σ * ρ) ^ 2)).map (MulAut.conj a).toMonoidHom) :
    ∃ d, θ d = 1 ∧ ∃ α β, IsSolution σ ρ θ j τ α β ∧
      Describes σ ρ j α β fun e => d * u e * d⁻¹ := by
  have h1 : θ a⁻¹ = 1 := by rw [map_inv, ha, inv_one]
  obtain ⟨⟨α, β⟩, ⟨h2, h3⟩, -⟩ := existsUnique_solution hE h ht (MulAut.conj a⁻¹ * u)
    (by
      change Continuous fun e => a⁻¹ * u e * a⁻¹⁻¹
      exact (continuous_const.mul huc).mul continuous_const)
    (fun e => by
      change θ (a⁻¹ * u e * a⁻¹⁻¹) = θ e
      rw [map_mul, map_mul, map_inv θ a⁻¹, h1, hu]
      simp)
    (by
      have h4 : (MulAut.conj a⁻¹ * u).toMonoidHom =
          (MulAut.conj a⁻¹).toMonoidHom.comp u.toMonoidHom := rfl
      have h5 : (MulAut.conj a⁻¹).toMonoidHom.comp (MulAut.conj a).toMonoidHom =
          MonoidHom.id E := by
        ext z
        change a⁻¹ * (a * z * a⁻¹) * a⁻¹⁻¹ = z
        group
      rw [h4, ← Subgroup.map_map, hL, Subgroup.map_map, h5, Subgroup.map_id])
  exact ⟨a⁻¹, h1, α, β, h2, h3⟩

end Corollary

end Grothendieck.Folder140_3
