/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# *La Longue Marche* and the Grothendieck–Teichmüller group (Drinfeld, Ihara, Lochak–Schneps)

Step 5 of issue 413: the statements of folders 140-1 to 140-4 and 141 compared with the
published literature on the Grothendieck–Teichmüller group, and the checks of the outside
claims that steps 1–4 relied on. The comparison is in this docstring; the Lean part checks the
combinatorial half of the one place where the two meet on the nose, the element `(−1, 1)` of
`GT̂` and the substitution of folder 141, page 11.

## Drinfeld's group and Grothendieck's `Γ_{0,3}`

V. G. Drinfeld (*On quasitriangular quasi-Hopf algebras and on a group that is closely connected
with `Gal(ℚ̄/ℚ)`*, Leningrad Math. J. 2, 1991; Russian original 1990) defines `GT̂` as the
pairs `(λ, f) ∈ Ẑ^* × F̂₂′` satisfying (I) `f(x, y) f(y, x) = 1`, (II)
`f(z, x) z^m f(y, z) y^m f(x, y) x^m = 1` for `xyz = 1`, `m = (λ − 1)/2`, and the pentagon (III)
in the pure braid group on five strands; `(λ, f)` acts on `F̂₂ = π̂₁(ℙ¹ − {0, 1, ∞})` by
`x ↦ x^λ`, `y ↦ f⁻¹ y^λ f`. Y. Ihara (*Braids, Galois groups, and some arithmetic functions*,
ICM 1990, and later papers) proves that the outer Galois action factors through an injection
`Gal(ℚ̄/ℚ) → GT̂`. Its injectivity is Belyi's theorem (G. V. Belyi, 1979), which is
Théorème 1 of folder 140-2, p. 490 (`OpenProblems/LongueMarche.lean`).

In *La Longue Marche*, Grothendieck's `Γ_{0,3}` is the group of outer automorphisms of
`Π̂_{0,3}` that respect the loop structure (`Autext_lac`), and the « conjecture fondamentale »
(140-2, pp. 340, 355; and the expectation of p. 478 that `Γ_ℚ → Γ_{0,3}` is an isomorphism)
asks that it be `Gal(ℚ̄/ℚ)`. Drinfeld's (I) and (II) are conditions of the kind folder 140-3
looks for (« conditions nécessaires » for an outer automorphism to come from `Γ_ℚ`, with the
congruence relations of its § 39); (III) is a condition coming from `M_{0,5}`, the next level of
the genus-0 Teichmüller tower. Whether
`Gal(ℚ̄/ℚ) → GT̂` is onto is open, as is the « conjecture fondamentale » (Ihara's question).

P. Lochak and L. Schneps (*The Grothendieck–Teichmüller group and automorphisms of braid
groups*, in *The Grothendieck theory of dessins d'enfants*, LMS Lecture Notes 200, 1994; *A
cohomological interpretation of the Grothendieck–Teichmüller group*, Invent. Math. 127, 1997)
identify `GT̂` with groups of automorphisms of profinite braid and mapping class groups, the form
in which the Teichmüller tower of *La Longue Marche* and of the *Esquisse d'un programme*
appears in the literature; D. Harbater and L. Schneps (*Fundamental groups of moduli and the
Grothendieck–Teichmüller group*, Trans. AMS 352, 2000) describe `GT̂` as a group of outer
automorphisms of the genus-0 tower `π̂₁(M_{0,n})`.

| *La Longue Marche* | literature |
|---|---|
| 140-2 p. 490, Th. 1: `Γ_ℚ → Autext_lac(Π̂_{0,3})` injective | Belyi (1979); Ihara: `Γ_ℚ ↪ GT̂` |
| 140-2 pp. 340, 355, 478: `Γ_{g,ν} = Γ_ℚ`, `Γ_ℚ ≃ Γ_{0,3}` | open; `Γ_ℚ = GT̂`? is open (Ihara) |
| 140-2 p. 496: faithfulness on `π₁(X)` presumed | Matsumoto (affine), Hoshi–Mochizuki (proper) |
| 140-2 p. 22: anabelian conjecture | Nakamura, Tamagawa, Mochizuki |
| 140-3: necessary conditions on `Autext_lac` | Drinfeld's relations (I), (II), (III) |
| 141 p. 11: `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹` | `(λ, f) = (−1, 1) ∈ GT̂` (complex conjugation) |

## Checks of outside claims

* Kokuno's `notes/RESEARCH_TOPICS.md` (AI-produced, checked by no person), as used in steps 2–4:
  - « the expectation that `Γ_Q → Γ_{0,3}` is an isomorphism, with a result transmitted by
    Deligne (479) »: checked on the facsimile, our p. 478 (scan 479): the page hopes to show
    `Γ_ℚ → Γ_{0,3}` iso from « le résultat du russe » that Deligne pointed out. Correct.
  - « the conjecture that the arithmetic groups `Γ_{g,ν}` are canonically isomorphic to
    `Gal(ℚ̄/ℚ)` (341, 356, …) »: checked on p. 340 (scan 341), where the « conjecture
    fondamentale » would identify the abelianised group with `Ẑ^*`. Correct.
  - « Faithfulness of Galois actions. For an anabelian curve over a number field (497, 502) »:
    checked on p. 496 (scan 497): Corollaire 1 proves faithfulness on `π₁(V)` for some open
    `V ⊂ X` only, and presumes it for `X` (« à défaut de pouvoir le prouver »). Kokuno's line,
    and the inventory line built on it, overstated the page; the inventory and
    `OpenProblems/LongueMarche.lean` are corrected.
  - the faithfulness on `Π̂′_{0,3}` (Kokuno's « Type (1,1) », 505): checked on p. 505; `Π̂′_{0,3}`
    is the completion of `Π_{0,3}/⟨ℓ₁², ℓ_∞³⟩`, the cartographic group of oriented maps.
  - the pointers « Belyi (1979); Drinfeld and Ihara », « Nielsen realisation (Kerckhoff, 1983) »
    are pointers, not claims about the manuscript; the first two are used above.
* The status claims of `OpenProblems/LongueMarche.lean` rest on the papers cited there; none is
  checked in Lean (they need the étale fundamental group).
* Serre's presentation of `SL(2, ℤ)` (J.-P. Serre, *Cours d'arithmétique*, ch. VII), used for
  the stabilisers `ℤ/4`, `ℤ/6` of 140-2 p. 542 and the groups of 140-1 p. 7: its relations
  `S⁴ = 1`, `S² = (ST)³` hold in Mathlib's `ModularGroup.S`, `ModularGroup.T` (`serre_relations`).

## Main results

* `drinfeldAct`: the action `x ↦ x^λ`, `y ↦ f⁻¹ y^λ f` of `(λ, f)` on the free group `F₂` on
  `x = ρ₀` (`false`) and `y = ρ_∞` (`true`), with `λ ∈ ℤ`, `f ∈ F₂`; `RelI`, `RelII`: Drinfeld's
  relations (I) and (II) in the discrete free group, with `z = (xy)⁻¹`.
* `relI_one`, `relII_neg_one`: `(−1, 1)` satisfies (I) and (II) (`m = −1`).
* `drinfeldAct_neg_one`: `F_{(−1, 1)}` is `FreeGroup.lift (fun b => (of b)⁻¹)`, the substitution
  `Grothendieck.Folder141.conj` of folder 141, page 11 (same definition); `drinfeldAct_neg_one_z`:
  it sends `z` to the conjugate `x⁻¹ z⁻¹ x` of `z^λ = z⁻¹`, as a loop-preserving automorphism
  with multiplier `λ = −1` must.
* `serre_relations`: `S⁴ = 1` and `S² = (ST)³` in `SL(2, ℤ)`.

## Not formalised

`GT̂` itself (free profinite groups are in `Grothendieck/GroupTheory/Folder140_2Profinite.lean`; the
group of the pairs `(λ, f)` is not defined), the relation (III), Ihara's embedding, and the
identification of `(−1, 1)` with the image of complex conjugation (it needs the comparison of the
étale and topological `π₁`).
-/

@[expose] public section

namespace Grothendieck.Drinfeld1990

open FreeGroup

/-- `x = ρ₀`. -/
def x : FreeGroup Bool := of false

/-- `y = ρ_∞`. -/
def y : FreeGroup Bool := of true

/-- `z = (xy)⁻¹`, so `xyz = 1`. -/
def z : FreeGroup Bool := (x * y)⁻¹

/-- The automorphism `x ↔ y`, giving `f(y, x)` from `f = f(x, y)`. -/
def swapXY : FreeGroup Bool →* FreeGroup Bool := lift fun b => of (!b)

/-- `x ↦ y`, `y ↦ z`, giving `f(y, z)`; applied twice, `f(z, x)`. -/
def cyc : FreeGroup Bool →* FreeGroup Bool := lift fun b => if b then z else y

/-- Drinfeld's relation (I): `f(x, y) f(y, x) = 1`. -/
def RelI (f : FreeGroup Bool) : Prop := f * swapXY f = 1

/-- Drinfeld's relation (II): `f(z, x) z^m f(y, z) y^m f(x, y) x^m = 1`. -/
def RelII (m : ℤ) (f : FreeGroup Bool) : Prop :=
  cyc (cyc f) * z ^ m * cyc f * y ^ m * f * x ^ m = 1

/-- The action of `(λ, f)`: `x ↦ x^λ`, `y ↦ f⁻¹ y^λ f`. -/
def drinfeldAct (l : ℤ) (f : FreeGroup Bool) : FreeGroup Bool →* FreeGroup Bool :=
  lift fun b => if b then f⁻¹ * y ^ l * f else x ^ l

/-- `(λ, f) = (−1, 1)` satisfies (I). -/
theorem relI_one : RelI 1 := by simp [RelI]

/-- `(λ, f) = (−1, 1)` satisfies (II), with `m = (λ − 1)/2 = −1`. -/
theorem relII_neg_one : RelII (-1) 1 := by
  rw [RelII, MonoidHom.map_one, MonoidHom.map_one, z]
  group

/-- `F_{(−1, 1)}` is the substitution `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹` of folder 141, page 11
(`Grothendieck.Folder141.conj`, defined as `FreeGroup.lift fun b => (FreeGroup.of b)⁻¹`). -/
@[montpellier "141, 11"]
theorem drinfeldAct_neg_one : drinfeldAct (-1) 1 = lift fun b => (of b)⁻¹ := by
  ext b
  cases b <;> simp [drinfeldAct, x, y]

/-- `F_{(−1, 1)}` sends `z` to `x⁻¹ z⁻¹ x`, a conjugate of `z^λ = z⁻¹`. -/
@[montpellier "141, 11"]
theorem drinfeldAct_neg_one_z : drinfeldAct (-1) 1 z = x⁻¹ * z⁻¹ * x := by
  simp [drinfeldAct, z, x, y]

/-- Serre's relations: `S⁴ = 1` and `S² = (ST)³` in `SL(2, ℤ)`. -/
theorem serre_relations :
    ModularGroup.S ^ 4 = 1 ∧ ModularGroup.S ^ 2 = (ModularGroup.S * ModularGroup.T) ^ 3 := by
  decide

end Grothendieck.Drinfeld1990
