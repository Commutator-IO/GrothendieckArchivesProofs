/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.Geometry.Alderliefste2612_00011AutomorphismsF5
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00011: the `𝔽₅` configuration over every nonzero `𝔽₅`-algebra

*Grothendieck's regular affine figures over rings…*, Alderliefste (AI-produced research
programme; not checked by a human), hexagon:2612.00011, version 3, Theorem C (« over every
nonzero `𝔽₅`-algebra ») and Lemma 12.4. It bears on folder 70, pages 117–118.

Version 4 (10 December 2026, https://hexagonmath.org/2612.00011v4), retitled « Odd-level Farey
polyhedra have distinct face planes exactly at levels 3, 5, 7 », keeps only the support theorem (the
point, line and plane stabilisers over `ℤ/N`, the count `C(N)` of `r² + 3s² = 1`, the Farey-covering
degree); it no longer contains Theorems A and C nor any statement checked in this file, which are
those of version 3, still posted at https://hexagonmath.org/2612.00011v3.

Let `R` be a commutative ring with an `𝔽₅`-algebra structure and `1 ≠ 0`. Over `R` the paper's
configuration is made of the orbits, under `G_R = ⟨s₀, s₁, s₂⟩ ≤ Perm(R³)`, of the origin, of
the `R`-points of the `x`-axis and of the plane `z = 0` (`verticesR`, `edgesR`, `facesR`).

## Main results

* `card_GR`: `|G_R| = 300` (the table of `G` is reused, its entries base-changed).
* `baseChange` (Lemma 12.4, first part): base change is a bijection from the selected points,
  lines and planes over `𝔽₅` onto those over `R`; a base-changed line or plane meets `𝔽₅³` in the
  original one, and containments persist and are reflected.
* `ncard_verticesR`, `ncard_edgesR`, `ncard_facesR`: `25`, `75`, `25`.
* `ncard_verticesR_on_edge`, `ncard_facesR_on_edge`, `ncard_edgesR_between`, `exists_isFlagR`,
  `affineSpan_verticesR`: the thinness and extension conditions over `R`.
* `existsUnique_smul_eq_flagR`: `G_R` is regular on the full flags over `R`.
* `residue_two_hexagonsR`: the vertex residues over `R` are two six-cycles.
* `exists_evdR_of_affine` (Lemma 12.4, second part): an affine map of `R³` sending selected
  points to selected points is defined over `𝔽₅`.
* `mem_GR_of_affine`: an affine bijection of `R³` permuting the selected points, lines and planes
  over `R` lies in `G_R`.

## Method

The key point is `bc_mem_lineSetR`: a point of `𝔽₅³` lies on the `R`-points of a line over `𝔽₅`
only if it lies on the line, since a coordinate form `n` with `n · D = 1` on the direction `D`
recovers the parameter in the image of `𝔽₅`; `algebraMap 𝔽₅ R` is injective since `𝔽₅` is a
field and `R ≠ 0`.
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_00011

open Grothendieck.Folder70 (V5)
open scoped Pointwise
open MulAction Set

/-- The frame values `(A, c)` of an affine map, read off its values at `0, e₁, e₂, e₃`. -/
def recover4 {S : Type*} [Ring S] (q0 q1 q2 q3 : S × S × S) : Fin 12 → S :=
  ![q1.1 - q0.1, q2.1 - q0.1, q3.1 - q0.1, q1.2.1 - q0.2.1, q2.2.1 - q0.2.1, q3.2.1 - q0.2.1,
    q1.2.2 - q0.2.2, q2.2.2 - q0.2.2, q3.2.2 - q0.2.2, q0.1, q0.2.1, q0.2.2]

/-- An affine map of `S³` given by `(A, c)`. -/
def evdS {S : Type*} [Ring S] (D : Fin 12 → S) (p : S × S × S) : S × S × S :=
  (D 0 * p.1 + D 1 * p.2.1 + D 2 * p.2.2 + D 9, D 3 * p.1 + D 4 * p.2.1 + D 5 * p.2.2 + D 10,
    D 6 * p.1 + D 7 * p.2.1 + D 8 * p.2.2 + D 11)

theorem recover4_evdS {S : Type*} [Ring S] (D : Fin 12 → S) :
    recover4 (evdS D 0) (evdS D (1, 0, 0)) (evdS D (0, 1, 0)) (evdS D (0, 0, 1)) = D := by
  funext j
  fin_cases j <;> simp [recover4, evdS]

theorem evdS_eq_evd (d : Fin 12 → ZMod 5) : evdS d = evd d := rfl

variable {R : Type*} [CommRing R] [Algebra (ZMod 5) R]

/-- The base change `𝔽₅³ → R³`. -/
def bc (p : V5) : R × R × R :=
  (algebraMap (ZMod 5) R p.1, algebraMap (ZMod 5) R p.2.1, algebraMap (ZMod 5) R p.2.2)

theorem bc_add (p q : V5) : bc (R := R) (p + q) = bc p + bc q := by
  simp [bc]

theorem bc_smul (t : ZMod 5) (p : V5) :
    bc (R := R) (t • p) = algebraMap (ZMod 5) R t • bc p := by
  simp [bc, Algebra.smul_def]

theorem bc_zero : bc (R := R) 0 = 0 := by simp [bc]

theorem recover4_bc (a b c d : V5) :
    recover4 (bc (R := R) a) (bc b) (bc c) (bc d) =
      fun j => algebraMap (ZMod 5) R (recover4 a b c d j) := by
  funext j
  fin_cases j <;> simp [recover4, bc]

/-- The pairing `n · p` on `R³`. -/
def dotR (n p : R × R × R) : R := n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2

omit [Algebra (ZMod 5) R] in
theorem dotR_add (n p q : R × R × R) : dotR n (p + q) = dotR n p + dotR n q := by
  simp only [dotR, Prod.fst_add, Prod.snd_add]; ring

omit [Algebra (ZMod 5) R] in
theorem dotR_smul (n p : R × R × R) (t : R) : dotR n (t • p) = t * dotR n p := by
  simp only [dotR, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem dotR_bc (n p : V5) : dotR (bc (R := R) n) (bc p) = algebraMap (ZMod 5) R (dot n p) := by
  simp [dotR, bc, dot]

/-- The base change of the affine map with data `d`. -/
def evdR (d : Fin 12 → ZMod 5) : R × R × R → R × R × R :=
  evdS fun j => algebraMap (ZMod 5) R (d j)

theorem evdR_eq (d : Fin 12 → ZMod 5) (p : R × R × R) :
    evdR d p = bc (cv d) + p.1 • bc (col0 d) + p.2.1 • bc (col1 d) + p.2.2 • bc (col2 d) := by
  simp only [evdR, evdS, bc, cv, col0, col1, col2]
  ext <;> simp <;> ring

theorem evdR_bc (d : Fin 12 → ZMod 5) (p : V5) : evdR (R := R) d (bc p) = bc (evd d p) := by
  simp [evdR, evdS, bc, evd]

/-! ## The group over `R` -/

/-- `s₀` over `R`. -/
def s0R (p : R × R × R) : R × R × R := (1 - p.1 + p.2.1 + p.2.2, p.2.1, p.2.2)

/-- `s₁` over `R`. -/
def s1R (p : R × R × R) : R × R × R := (p.2.1, p.1, p.2.2)

/-- `s₂` over `R`. -/
def s2R (p : R × R × R) : R × R × R := (p.1, p.2.2, p.2.1)

omit [Algebra (ZMod 5) R] in
theorem s0R_s0R (p : R × R × R) : s0R (s0R p) = p := by
  simp only [s0R]; ext <;> simp; ring

/-- The generators `s₀, s₁, s₂` over `R`. -/
def gens3R : Fin 3 → Equiv.Perm (R × R × R) :=
  ![⟨s0R, s0R, s0R_s0R, s0R_s0R⟩, ⟨s1R, s1R, fun _ => rfl, fun _ => rfl⟩,
    ⟨s2R, s2R, fun _ => rfl, fun _ => rfl⟩]

theorem gens3R_evdR (k : Fin 3) (d : Fin 12 → ZMod 5) :
    ⇑(gens3R (R := R) k) ∘ evdR d = evdR (gcmp3 k d) := by
  funext p
  fin_cases k
  · change s0R (evdR d p) = evdR (gc0 d) p
    simp only [s0R, evdR, evdS, gc0]
    ext <;> simp; ring
  · change s1R (evdR d p) = evdR (gc1 d) p
    simp [s1R, evdR, evdS, gc1]
  · change s2R (evdR d p) = evdR (gc2 d) p
    simp [s2R, evdR, evdS, gc2]

variable [Nontrivial R]

theorem algebraMap_injective : Function.Injective (algebraMap (ZMod 5) R) :=
  (algebraMap (ZMod 5) R).injective

theorem bc_injective : Function.Injective (bc (R := R)) := fun p q h => by
  simp only [bc, Prod.mk.injEq] at h
  exact Prod.ext (algebraMap_injective h.1) (Prod.ext (algebraMap_injective h.2.1)
    (algebraMap_injective h.2.2))

theorem evdR_injective : Function.Injective (evdR (R := R)) := fun d d' h => by
  have := congrArg (fun φ : R × R × R → R × R × R =>
    recover4 (φ 0) (φ (1, 0, 0)) (φ (0, 1, 0)) (φ (0, 0, 1))) h
  simp only [evdR, recover4_evdS] at this
  funext j
  exact algebraMap_injective (congrFun this j)

variable (R) in
/-- The table of `G` over `R`: the same codes and the same multiplication table. -/
noncomputable def tGR : GroupTable (R × R × R) 3 300 where
  gens := gens3R
  f i := evdR (dec (tabGCode i))
  next := tabGNext
  parK := tabGParK
  parJ := tabGParJ
  dep := tabGDep
  i₀ := 5
  inv k := by fin_cases k <;> rfl
  f_next k i := by rw [gens3R_evdR, tabG_next]
  f_i₀ := by
    rw [show tabGCode 5 = 391251 from rfl, dec_id]
    funext p
    simp [evdR, evdS]
  par := tabG_par
  inj i j h := tabG_strictMono.injective (by rw [← tabG_enc i, evdR_injective h, tabG_enc])

variable (R) in
/-- The group `G_R = ⟨s₀, s₁, s₂⟩ ≤ Perm(R³)`. -/
abbrev GR : Subgroup (Equiv.Perm (R × R × R)) := Subgroup.closure (Set.range (gens3R (R := R)))

/-- **Theorem C** over `R`: `|G_R| = 300`. -/
@[montpellier "70, 117–118"]
theorem card_GR : Nat.card (GR R) = 300 := (tGR R).card

variable (R) in
/-- The `i`-th element of `G_R`. -/
noncomputable def eqvR (i : Fin 300) : GR R := (tGR R).equiv i

theorem exists_eqvR (g : GR R) : ∃ i, eqvR R i = g := (tGR R).equiv.surjective g

theorem eqvR_injective : Function.Injective (eqvR R) := (tGR R).equiv.injective

theorem eqvR_smul (i : Fin 300) (p : R × R × R) : eqvR R i • p = (tGR R).f i p :=
  congrFun ((tGR R).coe_equiv i) p

theorem eqvR_smul_set (i : Fin 300) (S : Set (R × R × R)) :
    eqvR R i • S = (tGR R).f i '' S := by
  rw [← Set.image_smul]; exact Set.image_congr fun p _ => eqvR_smul i p

theorem mem_orbit_iffR {α : Type*} [MulAction (GR R) α] {x y : α} :
    y ∈ orbit (GR R) x ↔ ∃ i, eqvR R i • x = y := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨i, rfl⟩ := exists_eqvR g; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact mem_orbit _ _

/-! ## The configuration over `R` -/

variable (R) in
/-- The `x`-axis over `R`. -/
def xAxisR : Set (R × R × R) := {p | p.2.1 = 0 ∧ p.2.2 = 0}

variable (R) in
/-- The plane `z = 0` over `R`. -/
def planeR : Set (R × R × R) := {p | p.2.2 = 0}

variable (R) in
/-- The selected points over `R`: the orbit of the origin under `G_R`. -/
def verticesR : Set (R × R × R) := orbit (GR R) 0

variable (R) in
/-- The selected lines over `R`. -/
def edgesR : Set (Set (R × R × R)) := orbit (GR R) (xAxisR R)

variable (R) in
/-- The selected planes over `R`. -/
def facesR : Set (Set (R × R × R)) := orbit (GR R) (planeR R)

/-- The base change of the `j`-th selected line: the `R`-points of the same affine line. -/
def lineSetR (j : Fin 75) : Set (R × R × R) := range fun t : R => bc (lP j) + t • bc (lD j)

/-- The base change of the `k`-th selected plane: the `R`-points of the same equation. -/
def planeSetR (k : Fin 25) : Set (R × R × R) :=
  {p | dotR (bc (pn k)) p = algebraMap (ZMod 5) R (pb k)}

theorem f_zeroR (i : Fin 300) : (tGR R).f i 0 = bc (vtx (vI i)) := by
  change evdR _ 0 = _
  rw [evdR_eq, ← cert_v]; simp

theorem f_image_xAxisR (i : Fin 300) : (tGR R).f i '' xAxisR R = lineSetR (lI i) := by
  obtain ⟨hc, ha, hl⟩ := cert_l i
  have hu : algebraMap (ZMod 5) R (lL i)⁻¹ * algebraMap (ZMod 5) R (lL i) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hl, map_one]
  ext p
  constructor
  · rintro ⟨⟨t, y, z⟩, ⟨hy, hz⟩, rfl⟩
    refine ⟨algebraMap (ZMod 5) R (lS i) + t * algebraMap (ZMod 5) R (lL i), ?_⟩
    change _ = evdR _ _
    rw [evdR_eq, hc, ha, bc_add, bc_smul, bc_smul]
    simp only at hy hz
    simp only [hy, hz, zero_smul, add_zero, smul_smul]
    module
  · rintro ⟨s, rfl⟩
    refine ⟨((s - algebraMap (ZMod 5) R (lS i)) * algebraMap (ZMod 5) R (lL i)⁻¹, 0, 0),
      ⟨rfl, rfl⟩, ?_⟩
    change evdR _ _ = _
    have hs : (s - algebraMap (ZMod 5) R (lS i)) * algebraMap (ZMod 5) R (lL i)⁻¹ *
        algebraMap (ZMod 5) R (lL i) = s - algebraMap (ZMod 5) R (lS i) := by
      linear_combination (s - algebraMap (ZMod 5) R (lS i)) * hu
    rw [evdR_eq, hc, ha, bc_add, bc_smul, bc_smul, smul_smul, hs]
    simp only [zero_smul, add_zero]
    module

theorem f_image_planeR (i : Fin 300) : (tGR R).f i '' planeR R = planeSetR (pI i) := by
  obtain ⟨hc, h0, h1, h2⟩ := cert_p i
  have hu : algebraMap (ZMod 5) R (dot (pn (pI i)) (col2 (dec (tabGCode i)))) *
      algebraMap (ZMod 5) R (dot (pn (pI i)) (col2 (dec (tabGCode i))))⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h2, map_one]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change dotR _ (evdR _ _) = _
    change p.2.2 = 0 at hp
    rw [evdR_eq, dotR_add, dotR_add, dotR_add, dotR_smul, dotR_smul, dotR_smul, dotR_bc,
      dotR_bc, dotR_bc, dotR_bc, hc, h0, h1, hp]
    simp
  · intro hq
    have hfq : (tGR R).f i (((eqvR R i : GR R) : Equiv.Perm _).symm q) = q := by
      rw [← (tGR R).coe_equiv i]; exact Equiv.apply_symm_apply _ _
    refine ⟨((eqvR R i : GR R) : Equiv.Perm _).symm q, ?_, hfq⟩
    set p := ((eqvR R i : GR R) : Equiv.Perm _).symm q
    have hq' : dotR (bc (pn (pI i))) ((tGR R).f i p) = algebraMap (ZMod 5) R (pb (pI i)) :=
      hfq ▸ hq
    change dotR _ (evdR _ p) = _ at hq'
    rw [evdR_eq, dotR_add, dotR_add, dotR_add, dotR_smul, dotR_smul, dotR_smul, dotR_bc,
      dotR_bc, dotR_bc, dotR_bc, hc, h0, h1] at hq'
    have h3 : p.2.2 * algebraMap (ZMod 5) R (dot (pn (pI i)) (col2 (dec (tabGCode i)))) = 0 := by
      simp only [map_zero, mul_zero, add_zero] at hq'
      linear_combination hq'
    change p.2.2 = 0
    linear_combination (algebraMap (ZMod 5) R
      (dot (pn (pI i)) (col2 (dec (tabGCode i))))⁻¹) * h3 - p.2.2 * hu

theorem mem_verticesR {v : R × R × R} : v ∈ verticesR R ↔ ∃ j, bc (vtx j) = v := by
  rw [verticesR, mem_orbit_iffR]
  exact ⟨fun ⟨i, h⟩ => ⟨vI i, by rw [← h, eqvR_smul, f_zeroR]⟩,
    fun ⟨j, h⟩ => ⟨vW j, by rw [← h, eqvR_smul, f_zeroR, cert_vW]⟩⟩

theorem mem_edgesR {e : Set (R × R × R)} : e ∈ edgesR R ↔ ∃ j, lineSetR j = e := by
  rw [edgesR, mem_orbit_iffR]
  exact ⟨fun ⟨i, h⟩ => ⟨lI i, by rw [← h, eqvR_smul_set, f_image_xAxisR]⟩,
    fun ⟨j, h⟩ => ⟨lW j, by rw [← h, eqvR_smul_set, f_image_xAxisR, cert_lW]⟩⟩

theorem mem_facesR {f : Set (R × R × R)} : f ∈ facesR R ↔ ∃ k, planeSetR k = f := by
  rw [facesR, mem_orbit_iffR]
  exact ⟨fun ⟨i, h⟩ => ⟨pI i, by rw [← h, eqvR_smul_set, f_image_planeR]⟩,
    fun ⟨k, h⟩ => ⟨pW k, by rw [← h, eqvR_smul_set, f_image_planeR, cert_pW]⟩⟩

/-! ## Incidences are unchanged by base change (Lemma 12.4) -/

theorem exists_dot_one : ∀ D : V5, D ≠ 0 → ∃ n, dot n D = 1 := by decide +kernel

theorem lD_ne_zero : ∀ j, lD j ≠ 0 := by decide +kernel

theorem bc_mem_lineSetR {j : Fin 75} {p : V5} : bc (R := R) p ∈ lineSetR j ↔ p ∈ lineSet j := by
  constructor
  · rintro ⟨t, ht⟩
    simp only at ht
    obtain ⟨n, hn⟩ := exists_dot_one _ (lD_ne_zero j)
    have h := congrArg (dotR (bc n)) ht
    rw [dotR_add, dotR_smul, dotR_bc, dotR_bc, dotR_bc, hn, map_one, mul_one] at h
    have ht' : t = algebraMap (ZMod 5) R (dot n p - dot n (lP j)) := by
      rw [map_sub]; linear_combination h
    refine ⟨dot n p - dot n (lP j), bc_injective (R := R) ?_⟩
    rw [bc_add, bc_smul, ← ht', ht]
  · rintro ⟨t, rfl⟩
    exact ⟨algebraMap (ZMod 5) R t, by simp only [bc_add, bc_smul]⟩

theorem bc_mem_planeSetR {k : Fin 25} {p : V5} : bc (R := R) p ∈ planeSetR k ↔ p ∈ planeSet k := by
  change dotR _ _ = _ ↔ dot _ _ = _
  rw [dotR_bc, algebraMap_injective.eq_iff]

theorem lineSetR_subset_planeSetR {j : Fin 75} {k : Fin 25} :
    lineSetR (R := R) j ⊆ planeSetR k ↔ LineIn j k := by
  constructor
  · intro h
    have h0 : dotR (bc (pn k)) (bc (lP j) + (0 : R) • bc (lD j)) =
        algebraMap (ZMod 5) R (pb k) := h ⟨0, rfl⟩
    have h1 : dotR (bc (pn k)) (bc (lP j) + (1 : R) • bc (lD j)) =
        algebraMap (ZMod 5) R (pb k) := h ⟨1, rfl⟩
    rw [dotR_add, dotR_smul, dotR_bc, dotR_bc, zero_mul, add_zero] at h0
    rw [dotR_add, dotR_smul, dotR_bc, dotR_bc, one_mul, h0, add_eq_left] at h1
    exact ⟨algebraMap_injective h0, algebraMap_injective (h1.trans (map_zero _).symm)⟩
  · rintro ⟨h0, h1⟩ _ ⟨t, rfl⟩
    change dotR _ _ = _
    rw [dotR_add, dotR_smul, dotR_bc, dotR_bc, h0, h1, map_zero, mul_zero, add_zero]

theorem sig_eq_of_iff {S T : Set V5} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    (h : ∀ v, vtx v ∈ S ↔ vtx v ∈ T) : sig S = sig T := by
  unfold sig
  congr 1
  funext v acc
  by_cases hv : vtx v ∈ S
  · simp [hv, (h v).1 hv]
  · simp [hv, mt (h v).2 hv]

theorem lineSetR_injective : Function.Injective (lineSetR (R := R)) := fun j j' h =>
  sig_line_strictMono.injective <| sig_eq_of_iff fun v => by
    rw [← bc_mem_lineSetR (R := R), h, bc_mem_lineSetR]

theorem planeSetR_injective : Function.Injective (planeSetR (R := R)) := fun k k' h =>
  sig_plane_strictMono.injective <| sig_eq_of_iff fun v => by
    rw [← bc_mem_planeSetR (R := R), h, bc_mem_planeSetR]

/-- The base change of a selected line. -/
noncomputable def edgeBC (e : Set V5) : Set (R × R × R) := lineSetR (Function.invFun lineSet e)

/-- The base change of a selected plane. -/
noncomputable def faceBC (f : Set V5) : Set (R × R × R) := planeSetR (Function.invFun planeSet f)

omit [Nontrivial R] in
theorem edgeBC_lineSet (j : Fin 75) : edgeBC (R := R) (lineSet j) = lineSetR j := by
  rw [edgeBC, Function.leftInverse_invFun lineSet_injective j]

omit [Nontrivial R] in
theorem faceBC_planeSet (k : Fin 25) : faceBC (R := R) (planeSet k) = planeSetR k := by
  rw [faceBC, Function.leftInverse_invFun planeSet_injective k]

/-- **Lemma 12.4** (first part): base change to a nonzero `𝔽₅`-algebra `R` is a bijection from
the selected points, lines and planes over `𝔽₅` onto those over `R` (the orbits under `G_R`);
a base-changed line or plane meets `𝔽₅³` in the original one, and all containments persist and
are reflected. -/
@[montpellier "70, 117–118"]
theorem baseChange :
    BijOn bc vertices (verticesR R) ∧ BijOn edgeBC edges (edgesR R) ∧
      BijOn faceBC faces (facesR R) ∧
      (∀ e ∈ edges, ∀ p : V5, bc p ∈ edgeBC (R := R) e ↔ p ∈ e) ∧
      (∀ f ∈ faces, ∀ p : V5, bc p ∈ faceBC (R := R) f ↔ p ∈ f) ∧
      ∀ e ∈ edges, ∀ f ∈ faces, edgeBC (R := R) e ⊆ faceBC f ↔ e ⊆ f := by
  refine ⟨⟨fun v hv => ?_, bc_injective.injOn, fun v hv => ?_⟩,
    ⟨fun e he => ?_, fun e he e' he' h => ?_, fun e he => ?_⟩,
    ⟨fun f hf => ?_, fun f hf f' hf' h => ?_, fun f hf => ?_⟩,
    fun e he p => ?_, fun f hf p => ?_, fun e he f hf => ?_⟩
  · obtain ⟨j, rfl⟩ := mem_vertices.1 hv; exact mem_verticesR.2 ⟨j, rfl⟩
  · obtain ⟨j, rfl⟩ := mem_verticesR.1 hv; exact ⟨_, mem_vertices.2 ⟨j, rfl⟩, rfl⟩
  · obtain ⟨j, rfl⟩ := mem_edges.1 he; exact mem_edgesR.2 ⟨j, (edgeBC_lineSet j).symm⟩
  · obtain ⟨j, rfl⟩ := mem_edges.1 he
    obtain ⟨j', rfl⟩ := mem_edges.1 he'
    rw [edgeBC_lineSet, edgeBC_lineSet] at h
    rw [lineSetR_injective h]
  · obtain ⟨j, rfl⟩ := mem_edgesR.1 he; exact ⟨_, mem_edges.2 ⟨j, rfl⟩, edgeBC_lineSet j⟩
  · obtain ⟨k, rfl⟩ := mem_faces.1 hf; exact mem_facesR.2 ⟨k, (faceBC_planeSet k).symm⟩
  · obtain ⟨k, rfl⟩ := mem_faces.1 hf
    obtain ⟨k', rfl⟩ := mem_faces.1 hf'
    rw [faceBC_planeSet, faceBC_planeSet] at h
    rw [planeSetR_injective h]
  · obtain ⟨k, rfl⟩ := mem_facesR.1 hf; exact ⟨_, mem_faces.2 ⟨k, rfl⟩, faceBC_planeSet k⟩
  · obtain ⟨j, rfl⟩ := mem_edges.1 he; rw [edgeBC_lineSet, bc_mem_lineSetR]
  · obtain ⟨k, rfl⟩ := mem_faces.1 hf; rw [faceBC_planeSet, bc_mem_planeSetR]
  · obtain ⟨j, rfl⟩ := mem_edges.1 he
    obtain ⟨k, rfl⟩ := mem_faces.1 hf
    rw [edgeBC_lineSet, faceBC_planeSet, lineSetR_subset_planeSetR, lineSet_subset_planeSet]

/-! ## Theorem C over `R` -/

/-- **Theorem C** over `R`: `25` selected points. -/
@[montpellier "70, 117–118"]
theorem ncard_verticesR : (verticesR R).ncard = 25 := by
  rw [ncard_eq_card ((bc_injective (R := R)).comp vtx_injective) (fun _ => True)
    fun x => by simp [mem_verticesR]]
  simp

/-- **Theorem C** over `R`: `75` selected lines. -/
@[montpellier "70, 117–118"]
theorem ncard_edgesR : (edgesR R).ncard = 75 := by
  rw [ncard_eq_card (lineSetR_injective (R := R)) (fun _ => True)
    fun x => by simp [mem_edgesR]]
  simp

/-- **Theorem C** over `R`: `25` selected planes. -/
@[montpellier "70, 117–118"]
theorem ncard_facesR : (facesR R).ncard = 25 := by
  rw [ncard_eq_card (planeSetR_injective (R := R)) (fun _ => True)
    fun x => by simp [mem_facesR]]
  simp

/-- **Lemma 12.2** over `R`: each selected line contains exactly two selected points. -/
@[montpellier "70, 117–118"]
theorem ncard_verticesR_on_edge {e : Set (R × R × R)} (he : e ∈ edgesR R) :
    {v | v ∈ verticesR R ∧ v ∈ e}.ncard = 2 := by
  obtain ⟨j, rfl⟩ := mem_edgesR.1 he
  rw [ncard_eq_card ((bc_injective (R := R)).comp vtx_injective) (fun v => vtx v ∈ lineSet j)
    fun x => ?_, card_vtx_on_line]
  simp only [mem_ofPred_eq, mem_verticesR, Function.comp_apply]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, bc_mem_lineSetR.1 h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, bc_mem_lineSetR.2 h⟩

/-- **Lemma 12.2** over `R`: each selected line lies in exactly two selected planes. -/
@[montpellier "70, 117–118"]
theorem ncard_facesR_on_edge {e : Set (R × R × R)} (he : e ∈ edgesR R) :
    {f | f ∈ facesR R ∧ e ⊆ f}.ncard = 2 := by
  obtain ⟨j, rfl⟩ := mem_edgesR.1 he
  rw [ncard_eq_card (planeSetR_injective (R := R)) (LineIn j) fun x => ?_, card_planes_on_line]
  simp only [mem_ofPred_eq, mem_facesR]
  constructor
  · rintro ⟨⟨k, rfl⟩, h⟩; exact ⟨k, lineSetR_subset_planeSetR.1 h, rfl⟩
  · rintro ⟨k, h, rfl⟩; exact ⟨⟨k, rfl⟩, lineSetR_subset_planeSetR.2 h⟩

/-- **Lemma 12.2** over `R`: between an incident selected point and plane lie exactly two
selected lines. -/
@[montpellier "70, 117–118"]
theorem ncard_edgesR_between {v : R × R × R} {f : Set (R × R × R)} (hv : v ∈ verticesR R)
    (hf : f ∈ facesR R) (hvf : v ∈ f) : {e | e ∈ edgesR R ∧ v ∈ e ∧ e ⊆ f}.ncard = 2 := by
  obtain ⟨a, rfl⟩ := mem_verticesR.1 hv
  obtain ⟨k, rfl⟩ := mem_facesR.1 hf
  rw [ncard_eq_card (lineSetR_injective (R := R)) (fun j => LineIn j k ∧ vtx a ∈ lineSet j)
    fun x => ?_, card_lines_between a k (bc_mem_planeSetR.1 hvf)]
  simp only [mem_ofPred_eq, mem_edgesR]
  constructor
  · rintro ⟨⟨j, rfl⟩, h, h'⟩; exact ⟨j, ⟨lineSetR_subset_planeSetR.1 h', bc_mem_lineSetR.1 h⟩, rfl⟩
  · rintro ⟨j, ⟨h, h'⟩, rfl⟩; exact ⟨⟨j, rfl⟩, bc_mem_lineSetR.2 h', lineSetR_subset_planeSetR.2 h⟩

/-- A full flag of selected members over `R`. -/
def IsFlagR (v : R × R × R) (e f : Set (R × R × R)) : Prop :=
  v ∈ verticesR R ∧ e ∈ edgesR R ∧ f ∈ facesR R ∧ v ∈ e ∧ e ⊆ f

theorem eqvR_smul_base (i : Fin 300) :
    eqvR R i • ((0 : R × R × R), xAxisR R, planeR R) =
      (bc (vtx (vI i)), lineSetR (lI i), planeSetR (pI i)) := by
  simp only [Prod.smul_mk, eqvR_smul, eqvR_smul_set, f_zeroR, f_image_xAxisR, f_image_planeR]

omit [Nontrivial R] in
theorem eqv_smul_base (i : Fin 300) :
    eqv i • ((0 : V5), xAxis, plane) = (vtx (vI i), lineSet (lI i), planeSet (pI i)) := by
  simp only [Prod.smul_mk, equiv_smul, equiv_smul_set, f_zero, f_image_xAxis, f_image_plane]

/-- **Theorem C** over `R`: `G_R` is regular on the full flags. -/
@[montpellier "70, 117–118"]
theorem existsUnique_smul_eq_flagR {v : R × R × R} {e f : Set (R × R × R)} (h : IsFlagR v e f) :
    ∃! g : GR R, g • ((0 : R × R × R), xAxisR R, planeR R) = (v, e, f) := by
  obtain ⟨hv, he, hf, hve, hef⟩ := h
  obtain ⟨a, rfl⟩ := mem_verticesR.1 hv
  obtain ⟨j, rfl⟩ := mem_edgesR.1 he
  obtain ⟨k, rfl⟩ := mem_facesR.1 hf
  obtain ⟨m, rfl⟩ := cert_flag_line k j (lineSetR_subset_planeSetR.1 hef)
  obtain ⟨e, rfl⟩ := cert_flag_point _ a (bc_mem_lineSetR.1 hve)
  obtain ⟨h1, h2, h3⟩ := cert_flag k m e
  set i := fI k m e
  have hgi : eqvR R i • ((0 : R × R × R), xAxisR R, planeR R) =
      (bc (vtx (lEp (pL k m) e)), lineSetR (pL k m), planeSetR k) := by
    rw [eqvR_smul_base, h1, h2, h3]
  refine ⟨eqvR R i, hgi, fun g' hg' => ?_⟩
  obtain ⟨i', rfl⟩ := exists_eqvR g'
  have h := (eqvR_smul_base i').symm.trans (hg'.trans (hgi.symm.trans (eqvR_smul_base i)))
  simp only [Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  replace e1 := vtx_injective (bc_injective e1)
  replace e2 := lineSetR_injective e2
  replace e3 := planeSetR_injective e3
  have hfl : IsFlag (vtx (vI i)) (lineSet (lI i)) (planeSet (pI i)) := by
    have := isFlag_base.smul (eqv i)
    rwa [equiv_smul, equiv_smul_set, equiv_smul_set, f_zero, f_image_xAxis, f_image_plane] at this
  have : eqv i' = eqv i :=
    (existsUnique_smul_eq_flag hfl).unique (by rw [eqv_smul_base, e1, e2, e3]) (eqv_smul_base i)
  rw [tG.equiv.injective this]

omit [Algebra (ZMod 5) R] [Nontrivial R] in
theorem smul_mem_orbitR {α : Type*} [MulAction (GR R) α] {x y : α} (g : GR R)
    (h : y ∈ orbit (GR R) x) : g • y ∈ orbit (GR R) x := by
  obtain ⟨h, rfl⟩ := h; exact ⟨g * h, mul_smul _ _ _⟩

omit [Algebra (ZMod 5) R] [Nontrivial R] in
theorem isFlagR_base : IsFlagR (0 : R × R × R) (xAxisR R) (planeR R) :=
  ⟨mem_orbit_self _, mem_orbit_self _, mem_orbit_self _, ⟨rfl, rfl⟩, fun _ h => h.2⟩

omit [Algebra (ZMod 5) R] [Nontrivial R] in
theorem IsFlagR.smul {v : R × R × R} {e f : Set (R × R × R)} (h : IsFlagR v e f) (g : GR R) :
    IsFlagR (g • v) (g • e) (g • f) :=
  ⟨smul_mem_orbitR g h.1, smul_mem_orbitR g h.2.1, smul_mem_orbitR g h.2.2.1,
    Set.smul_mem_smul_set h.2.2.2.1, Set.smul_set_mono h.2.2.2.2⟩

/-- **Lemma 12.2** over `R`: every incident partial flag extends to a full flag. -/
@[montpellier "70, 117–118"]
theorem exists_isFlagR :
    (∀ v ∈ verticesR R, ∃ e f, IsFlagR v e f) ∧ (∀ e ∈ edgesR R, ∃ v f, IsFlagR v e f) ∧
    (∀ f ∈ facesR R, ∃ v e, IsFlagR v e f) ∧
    (∀ v ∈ verticesR R, ∀ e ∈ edgesR R, v ∈ e → ∃ f, IsFlagR v e f) ∧
    (∀ v ∈ verticesR R, ∀ f ∈ facesR R, v ∈ f → ∃ e, IsFlagR v e f) ∧
    (∀ e ∈ edgesR R, ∀ f ∈ facesR R, e ⊆ f → ∃ v, IsFlagR v e f) := by
  refine ⟨fun v hv => ?_, fun e he => ?_, fun f hf => ?_, fun v hv e he hve => ?_,
    fun v hv f hf hvf => ?_, fun e he f hf hef => ?_⟩
  · obtain ⟨g, rfl⟩ := hv; exact ⟨_, _, isFlagR_base.smul g⟩
  · obtain ⟨g, rfl⟩ := he; exact ⟨_, _, isFlagR_base.smul g⟩
  · obtain ⟨g, rfl⟩ := hf; exact ⟨_, _, isFlagR_base.smul g⟩
  · obtain ⟨f, hf, hef⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_facesR_on_edge he]; decide : {f | f ∈ facesR R ∧ e ⊆ f}.ncard ≠ 0)
    exact ⟨f, hv, he, hf, hve, hef⟩
  · obtain ⟨e, he, hve, hef⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_edgesR_between hv hf hvf]; decide :
        {e | e ∈ edgesR R ∧ v ∈ e ∧ e ⊆ f}.ncard ≠ 0)
    exact ⟨e, hv, he, hf, hve, hef⟩
  · obtain ⟨v, hv, hve⟩ := Set.nonempty_of_ncard_ne_zero
      (by rw [ncard_verticesR_on_edge he]; decide : {v | v ∈ verticesR R ∧ v ∈ e}.ncard ≠ 0)
    exact ⟨v, hv, he, hf, hve, hef⟩

/-- The selected points over `R` span `𝔸³_R`. -/
@[montpellier "70, 117–118"]
theorem affineSpan_verticesR : affineSpan R (verticesR R) = ⊤ := by
  have h0 : (0 : R × R × R) ∈ verticesR R := mem_orbit_self _
  have hd : ∀ j, bc (vtx j) ∈ vectorSpan R (verticesR R) := fun j => by
    simpa using vsub_mem_vectorSpan R (mem_verticesR.2 ⟨j, rfl⟩) h0
  refine eq_top_iff.2 fun p _ => ?_
  have hp : p = (p.1 • bc (vtx 6) + p.2.1 • bc (vtx 2) + p.2.2 • bc (vtx 1) : R × R × R) +ᵥ
      (0 : R × R × R) := by
    ext <;> simp [vtx, bc]
  rw [hp]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan _ h0)
  rw [direction_affineSpan]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (hd 6)) (Submodule.smul_mem _ _ (hd 2)))
    (Submodule.smul_mem _ _ (hd 1))

/-- **Theorem C** over `R`: every vertex residue is two disjoint six-cycles. -/
@[montpellier "70, 117–118"]
theorem residue_two_hexagonsR {v : R × R × R} (hv : v ∈ verticesR R) :
    ∃ (ℓ π : Fin 2 × ZMod 3 → Set (R × R × R)), Function.Injective ℓ ∧ Function.Injective π ∧
      (∀ e, e ∈ edgesR R ∧ v ∈ e ↔ e ∈ range ℓ) ∧ (∀ f, f ∈ facesR R ∧ v ∈ f ↔ f ∈ range π) ∧
      ∀ a b, ℓ a ⊆ π b ↔ a.1 = b.1 ∧ (b.2 = a.2 ∨ b.2 = a.2 + 1) := by
  obtain ⟨x, rfl⟩ := mem_verticesR.1 hv
  refine ⟨fun a => lineSetR (rL x a.1 a.2), fun a => planeSetR (rP x a.1 a.2),
    lineSetR_injective.comp (cert_res_inj x).1, planeSetR_injective.comp (cert_res_inj x).2,
    fun e => ?_, fun f => ?_, fun a b => ?_⟩
  · refine ⟨fun ⟨he, hxe⟩ => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := mem_edgesR.1 he
      obtain ⟨a, b, rfl⟩ := (cert_res_lines x j).1 (bc_mem_lineSetR.1 hxe)
      exact ⟨(a, b), rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨mem_edgesR.2 ⟨_, rfl⟩, bc_mem_lineSetR.2 ((cert_res_lines x _).2 ⟨a.1, a.2, rfl⟩)⟩
  · refine ⟨fun ⟨hf, hxf⟩ => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := mem_facesR.1 hf
      obtain ⟨a, b, rfl⟩ := (cert_res_planes x k).1 (bc_mem_planeSetR.1 hxf)
      exact ⟨(a, b), rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨mem_facesR.2 ⟨_, rfl⟩, bc_mem_planeSetR.2 ((cert_res_planes x _).2 ⟨a.1, a.2, rfl⟩)⟩
  · exact lineSetR_subset_planeSetR.trans (cert_res_inc x _ _ _ _)

/-! ## Automorphisms over `R` (Lemma 12.4, second part) -/

omit [Nontrivial R] in
theorem bc_vtx_zero : bc (R := R) (vtx 0) = 0 := by simp [bc, vtx]

omit [Nontrivial R] in
theorem bc_vtx_six : bc (R := R) (vtx 6) = (1, 0, 0) := by simp [bc, vtx]

omit [Nontrivial R] in
theorem bc_vtx_two : bc (R := R) (vtx 2) = (0, 1, 0) := by simp [bc, vtx]

omit [Nontrivial R] in
theorem bc_vtx_one : bc (R := R) (vtx 1) = (0, 0, 1) := by simp [bc, vtx]

/-- **Lemma 12.4** (second part): an affine map of `R³` sending the selected points to selected
points is defined over `𝔽₅`. -/
@[montpellier "70, 117–118"]
theorem exists_evdR_of_affine {D : Fin 12 → R} (hV : ∀ v ∈ verticesR R, evdS D v ∈ verticesR R) :
    ∃ d : Fin 12 → ZMod 5, evdS D = evdR d := by
  obtain ⟨a0, h0⟩ := mem_verticesR.1 (hV _ (mem_verticesR.2 ⟨0, rfl⟩))
  obtain ⟨a1, h1⟩ := mem_verticesR.1 (hV _ (mem_verticesR.2 ⟨6, rfl⟩))
  obtain ⟨a2, h2⟩ := mem_verticesR.1 (hV _ (mem_verticesR.2 ⟨2, rfl⟩))
  obtain ⟨a3, h3⟩ := mem_verticesR.1 (hV _ (mem_verticesR.2 ⟨1, rfl⟩))
  rw [bc_vtx_zero] at h0
  rw [bc_vtx_six] at h1
  rw [bc_vtx_two] at h2
  rw [bc_vtx_one] at h3
  refine ⟨recover4 (vtx a0) (vtx a1) (vtx a2) (vtx a3), ?_⟩
  rw [evdR, ← recover4_bc, h0, h1, h2, h3, recover4_evdS]

/-- **Proposition 12.3** over `R`: an affine bijection of `R³` permuting the selected points,
lines and planes over `R` lies in `G_R`, which is therefore the full group of Definition 1.3
over `R`. -/
@[montpellier "70, 117–118"]
theorem mem_GR_of_affine (Φ : Equiv.Perm (R × R × R)) {D : Fin 12 → R} (hΦ : ⇑Φ = evdS D)
    (hV : ∀ v ∈ verticesR R, Φ v ∈ verticesR R) (hE : ∀ e ∈ edgesR R, Φ '' e ∈ edgesR R)
    (hF : ∀ f ∈ facesR R, Φ '' f ∈ facesR R) : Φ ∈ GR R := by
  obtain ⟨d, hd⟩ := exists_evdR_of_affine fun v hv => hΦ ▸ hV v hv
  have hΦd : ∀ p : V5, Φ (bc p) = bc (evd d p) := fun p => by rw [hΦ, hd, evdR_bc]
  choose σL hσL using fun j => mem_edgesR.1 (hE _ (mem_edgesR.2 ⟨j, rfl⟩))
  choose σP hσP using fun k => mem_facesR.1 (hF _ (mem_facesR.2 ⟨k, rfl⟩))
  have himg : Function.Injective (Φ '' · : Set (R × R × R) → Set (R × R × R)) :=
    Set.image_injective.2 Φ.injective
  have hσL_inj : Function.Injective σL := fun j j' h =>
    lineSetR_injective (R := R) (himg (show Φ '' _ = Φ '' _ by rw [← hσL, ← hσL, h]))
  have hσP_inj : Function.Injective σP := fun k k' h =>
    planeSetR_injective (R := R) (himg (show Φ '' _ = Φ '' _ by rw [← hσP, ← hσP, h]))
  have hinvL (j : Fin 75) : Function.invFun lineSet (lineSet j) = j :=
    Function.leftInverse_invFun lineSet_injective j
  have hinvP (k : Fin 25) : Function.invFun planeSet (planeSet k) = k :=
    Function.leftInverse_invFun planeSet_injective k
  obtain ⟨g, ⟨hg, -, -⟩, -⟩ := existsUnique_of_incidence (σV := evd d)
    (σE := fun e => lineSet (σL (Function.invFun lineSet e)))
    (σF := fun f => planeSet (σP (Function.invFun planeSet f)))
    (fun v hv => by
      obtain ⟨a, rfl⟩ := mem_vertices.1 hv
      obtain ⟨b, hb⟩ := mem_verticesR.1 (hV _ (mem_verticesR.2 ⟨a, rfl⟩))
      rw [hΦd] at hb
      exact mem_vertices.2 ⟨b, bc_injective hb⟩)
    (fun v _ w _ h => bc_injective (Φ.injective (by rw [hΦd, hΦd, h])))
    (fun _ _ => mem_edges.2 ⟨_, rfl⟩)
    (fun e he e' he' h => by
      obtain ⟨j, rfl⟩ := mem_edges.1 he
      obtain ⟨j', rfl⟩ := mem_edges.1 he'
      simp only [hinvL] at h
      rw [hσL_inj (lineSet_injective h)])
    (fun _ _ => mem_faces.2 ⟨_, rfl⟩)
    (fun f hf f' hf' h => by
      obtain ⟨k, rfl⟩ := mem_faces.1 hf
      obtain ⟨k', rfl⟩ := mem_faces.1 hf'
      simp only [hinvP] at h
      rw [hσP_inj (planeSet_injective h)])
    (fun v hv e he hve => by
      obtain ⟨j, rfl⟩ := mem_edges.1 he
      simp only [hinvL]
      rw [← bc_mem_lineSetR (R := R), hσL, ← hΦd]
      exact Set.mem_image_of_mem _ (bc_mem_lineSetR.2 hve))
    (fun e he f hf hef => by
      obtain ⟨j, rfl⟩ := mem_edges.1 he
      obtain ⟨k, rfl⟩ := mem_faces.1 hf
      simp only [hinvL, hinvP]
      rw [lineSet_subset_planeSet, ← lineSetR_subset_planeSetR (R := R), hσL, hσP]
      exact Set.image_mono (lineSetR_subset_planeSetR.2 (lineSet_subset_planeSet.1 hef)))
  obtain ⟨i, rfl⟩ := exists_equiv g
  have hfr : ∀ p ∈ vertices, evd d p = tG.f i p := fun p hp => by rw [hg p hp, equiv_smul]
  have hdi : d = dec (tabGCode i) := by
    rw [← recover4_evdS d, ← recover4_evdS (dec (tabGCode i)), evdS_eq_evd, evdS_eq_evd,
      hfr 0 (mem_vertices.2 ⟨0, rfl⟩), hfr (1, 0, 0) (mem_vertices.2 ⟨6, rfl⟩),
      hfr (0, 1, 0) (mem_vertices.2 ⟨2, rfl⟩), hfr (0, 0, 1) (mem_vertices.2 ⟨1, rfl⟩)]
    rfl
  have : Φ = eqvR R i := Equiv.ext fun p => by rw [hΦ, hd, hdi]; exact (eqvR_smul i p).symm
  exact this ▸ (eqvR R i).property

end Grothendieck.Alderliefste2612_00011
