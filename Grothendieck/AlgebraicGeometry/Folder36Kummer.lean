/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder36InvariantCycleH1
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.CohomologySequence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology
import Grothendieck.Attr

/-!
# Folder 36: the Kummer identification `H¹(X, μₙ) ≃ ₙH¹(X, 𝐆ₘ)`

`Grothendieck/AlgebraicGeometry/Folder36InvariantCycleH1.lean` proves the sequence (6) of folder 36
from an abstract identification `α : H ≃ ₙPic X`. This file builds `α` from the Kummer theory of
the Stacks project (tag 03PK), as formalised in `StacksFrontier`: for `n ≠ 0` invertible on `X`
and `H⁰(X, 𝐆ₘ) → H⁰(X, 𝐆ₘ)`, `x ↦ xⁿ` surjective, the map `H¹(X, μₙ) → H¹(X, 𝐆ₘ)` is injective
with image the `n`-torsion (`kummerEquiv`). The corollary `exact_sequence_six_kummer` is
`exact_sequence_six` with `H = H¹(X, μₙ)` and `P = H¹(X, 𝐆ₘ)` (étale cohomology).

With the étale identification `H¹(X, 𝐆ₘ) = Pic X` (Hilbert 90, tag 03P8, also in
`StacksFrontier`), `kummerPicardEquiv` is `H¹(X, μₙ) ≃ ₙPic X`, the identification `α` exactly as
page 64 writes it, and `exact_sequence_six_picard` is `exact_sequence_six` with `P = Pic X`.

## References

* A. Grothendieck, folder 36, pp. 60–70 (finding `36-h1-invariant-cycle-defect`)
* The Stacks project, tags 03PK, 03P8
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Function

namespace Grothendieck.Folder36

universe w u v

variable (X : Scheme.{u}) {n : ℕ}
  [haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X;
    HasExt.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v})]

/-- The Kummer identification `H¹(X, μₙ) ≃ ₙH¹(X, 𝐆ₘ)`, for `n ≠ 0` invertible on `X` and `n`-th
powers surjective on `H⁰(X, 𝐆ₘ)`. -/
noncomputable def kummerEquiv (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    (hsurj : haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Surjective (Sheaf.H.map.{w} (Stacks.Kummer.powMap.{u, v} X n) 0)) :
    haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
    Sheaf.H.{w} (Stacks.Kummer.rootsOfUnitySheaf.{u, v} X n) 1 ≃+
      tors n (Sheaf.H.{w} (Stacks.Kummer.multiplicativeSheaf.{u, v} X) 1) :=
  haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
  (AddMonoidHom.ofInjective
    (Stacks.Kummer.injective_sheafH_map_rootsOfUnityι_one X hn0 hX hsurj)).trans
    (AddEquiv.addSubgroupCongr (by
      ext x
      rw [AddMonoidHom.mem_range, ← AddMonoidHom.mem_range,
        Stacks.Kummer.mem_range_sheafH_map_rootsOfUnityι_iff X hn0 hX 1 x,
        Stacks.Kummer.sheafH_map_powMap, mem_tors]))

theorem kummerEquiv_apply (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    (hsurj : haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Surjective (Sheaf.H.map.{w} (Stacks.Kummer.powMap.{u, v} X n) 0))
    (x : haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Sheaf.H.{w} (Stacks.Kummer.rootsOfUnitySheaf.{u, v} X n) 1) :
    haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
    (kummerEquiv X hn0 hX hsurj x : Sheaf.H.{w} (Stacks.Kummer.multiplicativeSheaf.{u, v} X) 1) =
      Sheaf.H.map (Stacks.Kummer.rootsOfUnityι.{u, v} X n) 1 x :=
  rfl

/-- `36-h1-invariant-cycle-defect` (folder 36, pp. 64–66): `exact_sequence_six` with the Kummer
identification `kummerEquiv` for `α`, i.e. `H = H¹(X, μₙ)` and `P = H¹(X, 𝐆ₘ)`. -/
@[montpellier "36, 61, 64, 66"]
theorem exact_sequence_six_kummer (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    (hsurj : haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Surjective (Sheaf.H.map.{w} (Stacks.Kummer.powMap.{u, v} X n) 0))
    {G Q P₀ N H' : Type*} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup P₀] [AddCommGroup N]
    [AddCommGroup H']
    {i : G →+ (haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Sheaf.H.{w} (Stacks.Kummer.multiplicativeSheaf.{u, v} X) 1)}
    {v : (haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Sheaf.H.{w} (Stacks.Kummer.multiplicativeSheaf.{u, v} X) 1) →+ Q}
    (h : ShortExact i v)
    (u : (haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Sheaf.H.{w} (Stacks.Kummer.rootsOfUnitySheaf.{u, v} X n) 1) →+ H')
    (α' : H' ≃+ tors n Q)
    (hu : ∀ x, α' (u x) = torsMap n v (kummerEquiv X hn0 hX hsurj x))
    (r : (haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Sheaf.H.{w} (Stacks.Kummer.multiplicativeSheaf.{u, v} X) 1) →+ P₀)
    (hr : Injective (modMap n r))
    (s : P₀ →+ N) (hs : Surjective s) (hdiv : ∀ x, s x = 0 → ∃ y, s y = 0 ∧ n • y = x) :
    Injective ((kummerEquiv X hn0 hX hsurj).symm.toAddMonoidHom.comp (torsMap n i)) ∧
      Exact ((kummerEquiv X hn0 hX hsurj).symm.toAddMonoidHom.comp (torsMap n i)) u ∧
      Exact u ((h.delta n).comp α'.toAddMonoidHom) ∧
      ((h.delta n).comp α'.toAddMonoidHom).range = (modMap n (s.comp (r.comp i))).ker :=
  exact_sequence_six h u (kummerEquiv X hn0 hX hsurj) α' hu r hr s hs hdiv

/-- An additive isomorphism restricts to the `n`-torsion. -/
def torsEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    tors n A ≃+ tors n B where
  toFun x := ⟨e (x : A), by rw [mem_tors, ← map_nsmul, mem_tors.1 x.property, map_zero]⟩
  invFun y := ⟨e.symm (y : B), by rw [mem_tors, ← map_nsmul, mem_tors.1 y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : A))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : B))
  map_add' x y := Subtype.ext (map_add e (x : A) (y : A))

/-- The Kummer identification `H¹(X, μₙ) ≃ ₙPic X` of page 64: `kummerEquiv` followed by the
étale identification `H¹(X, 𝐆ₘ) ≃ Pic X` of `StacksFrontier` (tag 03P8). -/
@[montpellier "36, 64"]
noncomputable def kummerPicardEquiv (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    (hsurj : haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Surjective (Sheaf.H.map.{w} (Stacks.Kummer.powMap.{u, v} X n) 0)) :
    haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
    Sheaf.H.{w} (Stacks.Kummer.rootsOfUnitySheaf.{u, v} X n) 1 ≃+
      tors n (Stacks.Picard.ofScheme X) :=
  haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
  (kummerEquiv X hn0 hX hsurj).trans
    (torsEquiv (Stacks.Kummer.etaleH1MultiplicativeAddEquivPicard.{w, v, u} X))

/-- `36-h1-invariant-cycle-defect` (folder 36, pp. 64–66): `exact_sequence_six` with
`P = Pic X` and the Kummer identification `kummerPicardEquiv` for `α`. Still hypotheses: `α′`,
the exact sequence `0 → Γ → Pic X → Pic X_η → 0` (`h`), the lemma `Pic(X)ₙ ↪ Pic(X₀)ₙ` (`hr`)
and the `n`-divisibility of `Pic⁰(X₀)` (`hdiv`). -/
@[montpellier "36, 61, 64, 66"]
theorem exact_sequence_six_picard (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    (hsurj : haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Surjective (Sheaf.H.map.{w} (Stacks.Kummer.powMap.{u, v} X n) 0))
    {G Q P₀ N H' : Type*} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup P₀] [AddCommGroup N]
    [AddCommGroup H'] {i : G →+ Stacks.Picard.ofScheme X} {v : Stacks.Picard.ofScheme X →+ Q}
    (h : ShortExact i v)
    (u : (haveI := Scheme.hasSheafify_smallEtaleTopology.{u, max (u + 1) v} X
      Sheaf.H.{w} (Stacks.Kummer.rootsOfUnitySheaf.{u, v} X n) 1) →+ H')
    (α' : H' ≃+ tors n Q)
    (hu : ∀ x, α' (u x) = torsMap n v (kummerPicardEquiv X hn0 hX hsurj x))
    (r : Stacks.Picard.ofScheme X →+ P₀) (hr : Injective (modMap n r))
    (s : P₀ →+ N) (hs : Surjective s) (hdiv : ∀ x, s x = 0 → ∃ y, s y = 0 ∧ n • y = x) :
    Injective ((kummerPicardEquiv X hn0 hX hsurj).symm.toAddMonoidHom.comp (torsMap n i)) ∧
      Exact ((kummerPicardEquiv X hn0 hX hsurj).symm.toAddMonoidHom.comp (torsMap n i)) u ∧
      Exact u ((h.delta n).comp α'.toAddMonoidHom) ∧
      ((h.delta n).comp α'.toAddMonoidHom).range = (modMap n (s.comp (r.comp i))).ker :=
  exact_sequence_six h u (kummerPicardEquiv X hn0 hX hsurj) α' hu r hr s hs hdiv

end Grothendieck.Folder36
