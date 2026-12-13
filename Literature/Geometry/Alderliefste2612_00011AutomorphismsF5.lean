/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Geometry.Alderliefste2612_00011IncidenceF5
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00011: `G` is the full automorphism group of the `𝔽₅` configuration

*Grothendieck's regular affine figures over rings…*, Alderliefste (AI-produced research
programme; not checked by a human), hexagon:2612.00011, version 3, Lemma 3.1 and
Proposition 12.3. It bears on folder 70, pages 117–118.

Version 4 (10 December 2026, https://hexagonmath.org/2612.00011v4), retitled « Odd-level Farey
polyhedra have distinct face planes exactly at levels 3, 5, 7 », keeps only the support theorem (the
point, line and plane stabilisers over `ℤ/N`, the count `C(N)` of `r² + 3s² = 1`, the Farey-covering
degree); it no longer contains Theorems A and C nor any statement checked in this file, which are
those of version 3, still posted at https://hexagonmath.org/2612.00011v3.

Lemma 3.1 says that in a thin, flag-connected incidence structure whose partial flags extend, an
automorphism fixing a full flag is the identity, so a group regular on the full flags is the
whole automorphism group. Here it is proved for the configuration of Theorem C.

## Main results

* `existsUnique_of_incidence` (Lemma 3.1 for this configuration): every map of the selected
  points, lines and planes to themselves, injective on each and preserving the incidences, is
  induced by a unique element of `G`. The proof is the paper's: `σ` agrees with some `g ∈ G` on
  the base flag (flag transitivity), and agreement propagates along the generators `s₀, s₁, s₂`
  by the thinness conditions.
* `mem_G_of_affine` (Proposition 12.3, « affine automorphisms inject into it »): an affine
  bijection of `𝔽₅³` permuting the selected points, lines and planes lies in `G`, because the
  selected points contain the frame `0, e₁, e₂, e₃`.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00011

open Grothendieck.Folder70 (V5)
open scoped Pointwise
open MulAction Set

/-- The generator `sₖ` as an element of `G`. -/
def gen (k : Fin 3) : G := ⟨gens3 k, Subgroup.subset_closure ⟨k, rfl⟩⟩

theorem gen_smul (k : Fin 3) (p : V5) : gen k • p = gens3 k p := rfl

theorem gen_smul_set (k : Fin 3) (S : Set V5) : gen k • S = gens3 k '' S := by
  rw [← Set.image_smul]; rfl

theorem smul_mem_vertices {v : V5} (h : G) (hv : v ∈ vertices) : h • v ∈ vertices :=
  smul_mem_orbit' h hv

theorem smul_mem_edges {e : Set V5} (h : G) (he : e ∈ edges) : h • e ∈ edges :=
  smul_mem_orbit' h he

theorem smul_mem_faces {f : Set V5} (h : G) (hf : f ∈ faces) : h • f ∈ faces :=
  smul_mem_orbit' h hf

/-! ### The generators change one member of the base flag each -/

theorem gen0_xAxis : gen 0 • xAxis = xAxis :=
  (smul_set_eq_iff _ _).2 fun _ h => h

theorem gen0_plane : gen 0 • plane = plane :=
  (smul_set_eq_iff _ _).2 fun _ hz => hz

theorem gen0_zero_ne : gen 0 • (0 : V5) ≠ 0 := by decide

theorem gen0_zero_mem : gen 0 • (0 : V5) ∈ xAxis := ⟨rfl, rfl⟩

theorem gen1_zero : gen 1 • (0 : V5) = 0 := rfl

theorem gen1_plane : gen 1 • plane = plane :=
  (smul_set_eq_iff _ _).2 fun _ hz => hz

theorem gen1_xAxis_ne : gen 1 • xAxis ≠ xAxis := by
  intro h
  have : ((0, 1, 0) : V5) ∈ gen 1 • xAxis := ⟨(1, 0, 0), ⟨rfl, rfl⟩, rfl⟩
  rw [h] at this
  exact (by decide : ((0, 1, 0) : V5).2.1 ≠ 0) this.1

theorem gen1_xAxis_subset : gen 1 • xAxis ⊆ plane := by
  rintro _ ⟨_, ⟨-, hz⟩, rfl⟩; exact hz

theorem gen2_zero : gen 2 • (0 : V5) = 0 := rfl

theorem gen2_xAxis : gen 2 • xAxis = xAxis :=
  (smul_set_eq_iff _ _).2 fun _ h => ⟨h.2, h.1⟩

theorem gen2_plane_ne : gen 2 • plane ≠ plane := by
  intro h
  have : ((0, 0, 1) : V5) ∈ gen 2 • plane := ⟨(0, 1, 0), rfl, rfl⟩
  rw [h] at this
  exact (by decide : ((0, 0, 1) : V5).2.2 ≠ 0) this

theorem xAxis_subset_gen2 : xAxis ⊆ gen 2 • plane := by
  rw [← gen2_xAxis]
  exact Set.smul_set_mono fun _ h => h.2

/-- In a set with two elements `x ≠ y`, an element other than `x` is `y`. -/
theorem eq_of_ncard_eq_two {α : Type*} {S : Set α} (h : S.ncard = 2) {x y z : α} (hx : x ∈ S)
    (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hzx : z ≠ x) : z = y := by
  obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 h
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all

/-- **Lemma 3.1** for the configuration of Theorem C: every incidence-preserving self-map of the
selected points, lines and planes, injective on each, is induced by a unique element of `G`.
(Thinness, flag connectivity and the regularity of `G` on flags give rigidity.) -/
@[montpellier "70, 117–118"]
theorem existsUnique_of_incidence {σV : V5 → V5} {σE σF : Set V5 → Set V5}
    (hV : MapsTo σV vertices vertices) (hV' : InjOn σV vertices)
    (hE : MapsTo σE edges edges) (hE' : InjOn σE edges)
    (hF : MapsTo σF faces faces) (hF' : InjOn σF faces)
    (hVE : ∀ v ∈ vertices, ∀ e ∈ edges, v ∈ e → σV v ∈ σE e)
    (hEF : ∀ e ∈ edges, ∀ f ∈ faces, e ⊆ f → σE e ⊆ σF f) :
    ∃! g : G, (∀ v ∈ vertices, σV v = g • v) ∧ (∀ e ∈ edges, σE e = g • e) ∧
      ∀ f ∈ faces, σF f = g • f := by
  have hb := isFlag_base
  have hσb : IsFlag (σV 0) (σE xAxis) (σF plane) :=
    ⟨hV hb.1, hE hb.2.1, hF hb.2.2.1, hVE _ hb.1 _ hb.2.1 hb.2.2.2.1,
      hEF _ hb.2.1 _ hb.2.2.1 hb.2.2.2.2⟩
  obtain ⟨g, hg⟩ := exists_smul_eq_flag hσb
  obtain ⟨hg0, hgx, hgp⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.smul_mk, Prod.mk.injEq] using hg
  -- `P h`: `σ` agrees with `g` on the flag `h • φ₀`.
  let P : G → Prop := fun h => σV (h • (0 : V5)) = g • h • (0 : V5) ∧
    σE (h • xAxis) = g • h • xAxis ∧ σF (h • plane) = g • h • plane
  have step : ∀ (k : Fin 3) (h : G), P h → P (h * gen k) := by
    intro k h ih
    obtain ⟨ih0, ih1, ih2⟩ := ih
    have hv : h • (0 : V5) ∈ vertices := smul_mem_vertices h hb.1
    have he : h • xAxis ∈ edges := smul_mem_edges h hb.2.1
    have hf : h • plane ∈ faces := smul_mem_faces h hb.2.2.1
    have hve : h • (0 : V5) ∈ h • xAxis := Set.smul_mem_smul_set hb.2.2.2.1
    have hef : h • xAxis ⊆ h • plane := Set.smul_set_mono hb.2.2.2.2
    simp only [P, mul_smul]
    fin_cases k
    · simp only [Fin.zero_eta, gen0_xAxis, gen0_plane]
      refine ⟨?_, ih1, ih2⟩
      have hv' : h • gen 0 • (0 : V5) ∈ vertices :=
        smul_mem_vertices h (smul_mem_vertices _ hb.1)
      have hve' : h • gen 0 • (0 : V5) ∈ h • xAxis := Set.smul_mem_smul_set gen0_zero_mem
      have hne : h • (0 : V5) ≠ h • gen 0 • (0 : V5) :=
        fun h' => gen0_zero_ne (MulAction.injective h h').symm
      refine eq_of_ncard_eq_two (ncard_vertices_on_edge (smul_mem_edges g he))
        (x := g • h • (0 : V5)) ⟨smul_mem_vertices g hv, Set.smul_mem_smul_set hve⟩
        ⟨smul_mem_vertices g hv', Set.smul_mem_smul_set hve'⟩
        ⟨hV hv', ih1 ▸ hVE _ hv' _ he hve'⟩
        (fun h' => hne (MulAction.injective g h')) fun h' => hne (hV' hv hv' ?_)
      rw [ih0, h']
    · simp only [Fin.mk_one, gen1_zero, gen1_plane]
      refine ⟨ih0, ?_, ih2⟩
      have he' : h • gen 1 • xAxis ∈ edges := smul_mem_edges h (smul_mem_edges _ hb.2.1)
      have hve' : h • (0 : V5) ∈ h • gen 1 • xAxis :=
        Set.smul_mem_smul_set (gen1_zero ▸ Set.smul_mem_smul_set hb.2.2.2.1)
      have hef' : h • gen 1 • xAxis ⊆ h • plane := Set.smul_set_mono gen1_xAxis_subset
      have hne : h • xAxis ≠ h • gen 1 • xAxis :=
        fun h' => gen1_xAxis_ne (MulAction.injective h h').symm
      refine eq_of_ncard_eq_two (ncard_edges_between (smul_mem_vertices g hv)
          (smul_mem_faces g hf) (Set.smul_mem_smul_set (hef hve)))
        (x := g • h • xAxis)
        ⟨smul_mem_edges g he, Set.smul_mem_smul_set hve, Set.smul_set_mono hef⟩
        ⟨smul_mem_edges g he', Set.smul_mem_smul_set hve', Set.smul_set_mono hef'⟩
        ⟨hE he', ih0 ▸ hVE _ hv _ he' hve', ih2 ▸ hEF _ he' _ hf hef'⟩
        (fun h' => hne (MulAction.injective g h')) fun h' => hne (hE' he he' ?_)
      rw [ih1, h']
    · simp only [Fin.reduceFinMk, gen2_zero, gen2_xAxis]
      refine ⟨ih0, ih1, ?_⟩
      have hf' : h • gen 2 • plane ∈ faces := smul_mem_faces h (smul_mem_faces _ hb.2.2.1)
      have hef' : h • xAxis ⊆ h • gen 2 • plane := Set.smul_set_mono xAxis_subset_gen2
      have hne : h • plane ≠ h • gen 2 • plane :=
        fun h' => gen2_plane_ne (MulAction.injective h h').symm
      refine eq_of_ncard_eq_two (ncard_faces_on_edge (smul_mem_edges g he))
        (x := g • h • plane) ⟨smul_mem_faces g hf, Set.smul_set_mono hef⟩
        ⟨smul_mem_faces g hf', Set.smul_set_mono hef'⟩
        ⟨hF hf', ih1 ▸ hEF _ he _ hf' hef'⟩
        (fun h' => hne (MulAction.injective g h')) fun h' => hne (hF' hf hf' ?_)
      rw [ih2, h']
  have key : ∀ h : G, P h := by
    rintro ⟨h, hh⟩
    induction hh using Subgroup.closure_induction_right with
    | one => exact ⟨by simpa using hg0.symm, by simpa using hgx.symm, by simpa using hgp.symm⟩
    | mul_right x hx y hy ih => obtain ⟨k, rfl⟩ := hy; exact step k ⟨x, hx⟩ ih
    | mul_inv_cancel x hx y hy ih =>
      obtain ⟨k, rfl⟩ := hy
      have e : (⟨x * (gens3 k)⁻¹, mul_mem hx (inv_mem (Subgroup.subset_closure ⟨k, rfl⟩))⟩ :
          G) = ⟨x, hx⟩ * gen k := Subtype.ext <| by
        change x * (gens3 k)⁻¹ = x * gens3 k
        rw [show (gens3 k)⁻¹ = gens3 k from tG.inv k]
      rw [e]
      exact step k ⟨x, hx⟩ ih
  refine ⟨g, ⟨fun v hv => ?_, fun e he => ?_, fun f hf => ?_⟩, fun g' ⟨h0, h1, h2⟩ => ?_⟩
  · obtain ⟨h, rfl⟩ := hv; exact (key h).1
  · obtain ⟨h, rfl⟩ := he; exact (key h).2.1
  · obtain ⟨h, rfl⟩ := hf; exact (key h).2.2
  · refine (existsUnique_smul_eq_flag hσb).unique ?_ hg
    rw [Prod.smul_mk, Prod.smul_mk, ← h0 _ hb.1, ← h1 _ hb.2.1, ← h2 _ hb.2.2.1]

/-- **Proposition 12.3** (« affine automorphisms inject into it »): an affine bijection of `𝔽₅³`
permuting the selected points, lines and planes lies in `G`. -/
@[montpellier "70, 117–118"]
theorem mem_G_of_affine (g : Equiv.Perm V5) {d : Fin 12 → ZMod 5} (hg : ⇑g = evd d)
    (hV : ∀ v ∈ vertices, g v ∈ vertices) (hE : ∀ e ∈ edges, g '' e ∈ edges)
    (hF : ∀ f ∈ faces, g '' f ∈ faces) : g ∈ G := by
  have hinj : Function.Injective (g '' · : Set V5 → Set V5) := Set.image_injective.2 g.injective
  obtain ⟨⟨h, hh⟩, hV', -, -⟩ := (existsUnique_of_incidence (σV := g) (σE := (g '' ·))
    (σF := (g '' ·)) hV g.injective.injOn hE hinj.injOn hF hinj.injOn
    (fun _ _ _ _ hve => Set.mem_image_of_mem _ hve)
    fun _ _ _ _ hef => Set.image_mono hef).exists
  obtain ⟨i, hi⟩ := exists_equiv ⟨h, hh⟩
  have hfr : ∀ p ∈ vertices, g p = tG.f i p := fun p hp => by
    rw [hV' p hp, ← hi, equiv_smul]
  have hd : d = dec (tabGCode i) := by
    rw [← recover_evd d, ← recover_evd (dec (tabGCode i)), ← hg]
    have h0 := hfr 0 (mem_vertices.2 ⟨0, rfl⟩)
    have h1 := hfr (1, 0, 0) (mem_vertices.2 ⟨6, rfl⟩)
    have h2 := hfr (0, 1, 0) (mem_vertices.2 ⟨2, rfl⟩)
    have h3 := hfr (0, 0, 1) (mem_vertices.2 ⟨1, rfl⟩)
    change recover g = recover (tG.f i)
    simp only [recover, h0, h1, h2, h3]
  have : g = h := Equiv.ext fun p => by
    rw [hg, hd]
    exact (equiv_smul i p).symm.trans (congrArg (fun x : G => (x : Equiv.Perm V5) p) hi)
  exact this ▸ hh

end Grothendieck.Alderliefste2612_00011
