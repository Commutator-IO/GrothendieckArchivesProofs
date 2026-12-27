/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermOneConnected
public import Grothendieck.Topology.Folder140_4GermPullback
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex
import Grothendieck.Attr

/-!
# Folder 140-4, page 247: the fundamental group of the punctured germ of a surface

For a point `x` of a surface `X`, the germ `D_x*` is the residual germ of `X` at `x`. By (56), page
247, the category of its coverings is galoisian, and its fundamental group is the module of
orientation `T_x` of `X` at `x`, which is isomorphic to `ℤ`.

This file takes for universal covering of the punctured germ of `ℂ` at `0` the exponential
`ℂ → ℂ ∖ {0}`, with the filter of the half-planes `Re z < r`.

## Main results

* `oneConnected_expCov`: the germ `D~` defined by the exponential is `1`-connected;
* `autExpEquiv`: its automorphisms are the translations by the multiples of `2πi`;
* `piOnePunctured`: `π₁(D*, D~) ≃ ℤ`, for the punctured germ `D*` of `ℂ` at `0`;
* `residualIso`: a chart defines an isomorphism of the residual germs;
* `exists_piOne_surface`: for a point `x` of a surface, `D_x*` has a `1`-connected germ `T` over it
  such that `π₁(D_x*, T) ≃ ℤ`.

The equivalence of the category of the coverings with that of the sets with an action of the group
is in `Folder140_4GermSurface`. Not formalised: the module of orientation `T_x` and the canonical
isomorphism with it.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), p. 247,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set

universe u

namespace Cov

open SpaceGerm

/-! ## The exponential -/

/-- The punctured germ of `ℂ` at `0`. -/
abbrev punctured : SpaceGerm.{0} := residual ℂ {0}

/-- The exponential, as a covering of the punctured germ of `ℂ` at `0`. -/
def expCov : Cov punctured where
  base := univ
  base_mem := univ_mem
  E := ℂ
  p z := ⟨⟨Complex.exp z, Complex.exp_ne_zero z⟩, mem_univ _⟩
  covering := Complex.isCoveringMap_exp.homeomorph_comp (Homeomorph.Set.univ _).symm

lemma mem_expCov (U : Set ℂ) :
    U ∈ expCov.germ.filter ↔ ∃ r : ℝ, {z : ℂ | z.re < r} ⊆ U := by
  have h : expCov.germ.filter = comap Complex.re atBot := by
    change comap (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : ↥({0}ᶜ : Set ℂ)))
      (comap Subtype.val (𝓝ˢ {0})) = _
    rw [nhdsSet_singleton, comap_comap, ← Complex.comap_exp_nhds_zero]
    rfl
  rw [h]
  constructor
  · rintro ⟨V, hV, hU⟩
    obtain ⟨r, hr⟩ := mem_atBot_sets.1 hV
    exact ⟨r, fun z hz => hU (hr _ (le_of_lt hz))⟩
  · rintro ⟨r, hr⟩
    exact ⟨Iio r, Iio_mem_atBot r, hr⟩

lemma halfPlane_mem (r : ℝ) : {z : ℂ | z.re < r} ∈ expCov.germ.filter :=
  (mem_expCov _).2 ⟨r, Subset.rfl⟩

lemma convex_halfPlane (r : ℝ) : Convex ℝ {z : ℂ | z.re < r} := convex_halfSpace_re_lt r

lemma isOpen_halfPlane (r : ℝ) : IsOpen {z : ℂ | z.re < r} :=
  isOpen_lt Complex.continuous_re continuous_const

lemma nonempty_halfPlane (r : ℝ) : {z : ℂ | z.re < r}.Nonempty :=
  ⟨((r - 1 : ℝ) : ℂ), by simp⟩

lemma homotopic_halfPlane (r : ℝ) (x : ↥{z : ℂ | z.re < r}) (γ : Path x x) :
    γ.Homotopic (Path.refl x) := by
  have : ContractibleSpace ↥{z : ℂ | z.re < r} :=
    (convex_halfPlane r).contractibleSpace (nonempty_halfPlane r)
  exact SimplyConnectedSpace.paths_homotopic _ _

/-- The germ `D~` of the universal covering of the punctured germ is `1`-connected. -/
@[montpellier "140-4, 247"]
theorem oneConnected_expCov : OneConnected expCov.germ := by
  have : LocallyPathConnectedSpace expCov.germ := inferInstanceAs (LocallyPathConnectedSpace ℂ)
  refine oneConnected_of (fun U hU => ?_) (zeroConnected_of fun U hU => ?_) fun U hU => ?_
  · obtain ⟨r, hr⟩ := (mem_expCov U).1 hU
    exact (mem_expCov _).2 ⟨r, interior_maximal hr (isOpen_halfPlane r)⟩
  · obtain ⟨r, hr⟩ := (mem_expCov U).1 hU
    refine ⟨_, halfPlane_mem r, hr, nonempty_halfPlane r, fun x hx y hy => ?_⟩
    exact connectedComponentIn_eq ((convex_halfPlane r).isPreconnected.subset_connectedComponentIn
      hx hr hy)
  · obtain ⟨r, hr⟩ := (mem_expCov U).1 hU
    refine ⟨_, halfPlane_mem r, hr, fun x => (range_map_eq_bot_iff _ _).2 fun γ => ?_⟩
    have h : γ.Homotopic (Path.refl x) := homotopic_halfPlane r x γ
    exact h.map ⟨inclusion hr, continuous_inclusion hr⟩

/-! ## The automorphisms -/

/-- The translation by `2πin`. -/
def tr (n : ℤ) (z : ℂ) : ℂ := z + n * (2 * Real.pi * Complex.I)

lemma continuous_tr (n : ℤ) : Continuous (tr n) := continuous_id.add continuous_const

lemma exp_tr (n : ℤ) (z : ℂ) : Complex.exp (tr n z) = Complex.exp z :=
  Complex.exp_periodic.int_mul n z

lemma tr_tr (m n : ℤ) (z : ℂ) : tr n (tr m z) = tr (m + n) z := by
  simp only [tr]
  push_cast
  ring

lemma tr_zero (z : ℂ) : tr 0 z = z := by simp [tr]

/-- The translation by `2πin`, as a morphism of coverings. -/
def shiftRep (n : ℤ) : RevRep expCov expCov where
  W := univ
  W_mem := univ_mem
  toFun z := tr n z.val
  continuous_toFun := (continuous_tr n).comp continuous_subtypeVal
  proj_toFun z := Subtype.ext (exp_tr n z.val)

lemma shiftRep_comp (m n : ℤ) :
    (shiftRep m).hom ≫ (shiftRep n).hom = (shiftRep (m + n)).hom :=
  (RevRep.hom_eq_iff (f := (shiftRep m).comp (shiftRep n))).2 ⟨univ, univ_mem, fun z _ =>
    ⟨⟨mem_univ _, mem_univ _⟩, mem_univ (expCov.proj z), tr_tr m n z⟩⟩

lemma shiftRep_zero : (shiftRep 0).hom = 𝟙 expCov :=
  (RevRep.hom_eq_iff (g := RevRep.id expCov)).2 ⟨univ, univ_mem, fun z _ =>
    ⟨mem_univ (expCov.proj z), mem_univ _, tr_zero z⟩⟩

/-- The homomorphism from `ℤ` to the automorphisms of the exponential. -/
def shift : Multiplicative ℤ →* Aut expCov :=
  MonoidHom.mk' (fun n => .of ⟨(shiftRep n.toAdd).hom, (shiftRep (-n.toAdd)).hom,
    by rw [shiftRep_comp, add_neg_cancel, shiftRep_zero],
    by rw [shiftRep_comp, neg_add_cancel, shiftRep_zero]⟩) fun m n => by
      refine Aut.ext (Iso.ext ?_)
      change (shiftRep (m * n).toAdd).hom = (shiftRep n.toAdd).hom ≫ (shiftRep m.toAdd).hom
      rw [shiftRep_comp, toAdd_mul, add_comm]

lemma exists_shiftRep (f : expCov ⟶ expCov) : ∃ n : ℤ, (shiftRep n).hom = f := by
  obtain ⟨f, rfl⟩ := exists_revRep f
  have h1 : expCov.proj ⁻¹' f.W ∈ expCov.germ.filter := preimage_mem_comap f.W_mem
  obtain ⟨r, hr⟩ := (mem_expCov _).1 h1
  obtain ⟨z₀, hz₀⟩ := nonempty_halfPlane r
  let g : ↥{z : ℂ | z.re < r} → ℂ := fun z => f.toFun ⟨z.val, hr z.property⟩
  have hg : Continuous g := f.continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _)
  have hg' : ∀ z, Complex.exp (g z) = Complex.exp z := fun z =>
    congrArg Subtype.val (f.proj_toFun ⟨z.val, hr z.property⟩)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hg' ⟨z₀, hz₀⟩)
  have : PreconnectedSpace ↥{z : ℂ | z.re < r} :=
    isPreconnected_iff_preconnectedSpace.1 (convex_halfPlane r).isPreconnected
  have h2 : g = fun z => tr n z.val :=
    Complex.isCoveringMap_exp.eq_of_comp_eq hg ((continuous_tr n).comp continuous_subtypeVal)
      (funext fun z => Subtype.ext ((hg' z).trans (exp_tr n z.val).symm)) ⟨z₀, hz₀⟩ hn
  obtain ⟨T, hT, hT'⟩ := (halfPlane_mem r : {z : ℂ | z.re < r} ∈ comap expCov.proj _)
  exact ⟨n, RevRep.hom_eq_iff.2 ⟨T, hT, fun z hz =>
    ⟨mem_univ (expCov.proj z), hr (hT' hz),
    (congrFun h2 ⟨z, hT' hz⟩).symm⟩⟩⟩

lemma shiftRep_injective {m n : ℤ} (h : (shiftRep m).hom = (shiftRep n).hom) : m = n := by
  obtain ⟨T, hT, h⟩ := RevRep.hom_eq_iff.1 h
  obtain ⟨r, hr⟩ := (mem_expCov _).1 (preimage_mem_comap hT)
  obtain ⟨z, hz⟩ := nonempty_halfPlane r
  obtain ⟨_, _, h⟩ := h z (hr hz)
  have h1 : tr m z = tr n z := h
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel h1)

/-- The automorphisms of the exponential, as a covering of the punctured germ, form the group `ℤ`
of the translations by the multiples of `2πi`. -/
def autExpEquiv : Multiplicative ℤ ≃* Aut expCov :=
  MulEquiv.ofBijective shift <| by
    constructor
    · intro m n h
      exact Multiplicative.toAdd.injective
        (shiftRep_injective (congrArg (fun a : Aut expCov => a.asIso.hom) h))
    · intro a
      obtain ⟨n, hn⟩ := exists_shiftRep a.asIso.hom
      exact ⟨.ofAdd n, Aut.ext (Iso.ext hn)⟩

/-- (56), page 247, for the punctured germ `D*` of `ℂ` at `0`: its fundamental group, for the
universal covering defined by the exponential, is `ℤ`. By `oneConnected_expCov` and `piOneIso`, this
is the group defined by the fibre functor (49). The page has the module of orientation in place of
`ℤ`. -/
@[montpellier "140-4, 247"]
def piOnePunctured : piOne (toOver.obj expCov) ≃* Multiplicative ℤ :=
  (piOneEquiv expCov).symm.trans autExpEquiv.symm

end Cov

/-! ## The points of a surface -/

namespace SpaceGerm

section Chart

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map between the residual germs defined by a homeomorphism `e` of open sets. -/
def chartRep (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) {y : Y} (hy : e x = y) :
    Rep (residual X {x}) (residual Y {y}) where
  dom := {z : ↥({x}ᶜ : Set X) | z.val ∈ e.source}
  toFun z := ⟨e z.val.val, fun h => z.val.property (e.injOn z.property hx (h.trans hy.symm))⟩
  continuous_toFun := Continuous.subtype_mk (e.continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal) fun z => z.property) _
  preimage_mem := by
    rintro V ⟨U, hU, hV⟩
    rw [nhdsSet_singleton, ← hy] at hU
    have h1 : e.source ∩ e ⁻¹' U ∈ 𝓝 x :=
      inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hU)
    rw [← nhdsSet_singleton] at h1
    exact ⟨_, h1, fun z hz => ⟨hz.1, hV hz.2⟩⟩

lemma chartRep_comp (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) {y : Y}
    (hy : e x = y) (hy' : y ∈ e.symm.source) (hx' : e.symm y = x) :
    (chartRep e hx hy).hom ≫ (chartRep e.symm hy' hx').hom = 𝟙 _ :=
  (Rep.hom_eq_iff (f := (chartRep e hx hy).comp (chartRep e.symm hy' hx')) (g := Rep.id _)).2
    ⟨_, (chartRep e hx hy).dom_mem, fun _ hz => ⟨⟨hz, e.map_source hz⟩, mem_univ _,
      Subtype.ext (e.left_inv hz)⟩⟩

/-- A homeomorphism of open sets defines an isomorphism of residual germs. -/
def residualIso (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) {y : Y}
    (hy : e x = y) : residual X {x} ≅ residual Y {y} where
  hom := (chartRep e hx hy).hom
  inv := (chartRep e.symm (hy ▸ e.map_source hx) (hy ▸ e.left_inv hx)).hom
  hom_inv_id := chartRep_comp e hx hy _ _
  inv_hom_id := chartRep_comp e.symm (hy ▸ e.map_source hx) (hy ▸ e.left_inv hx) hx hy

end Chart

end SpaceGerm

open SpaceGerm in
/-- (56), page 247: for a point `x` of a surface `X`, the punctured germ `D_x*` has a `1`-connected
germ `T` over it such that the group `π₁(D_x*, T)` is isomorphic to `ℤ`. The page gives the
canonical isomorphism with the module of orientation. -/
@[montpellier "140-4, 247"]
theorem exists_piOne_surface (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (x : X) :
    ∃ T : Over (residual X {x}), Cov.OneConnected T.left ∧
      Nonempty (Cov.piOne T ≃* Multiplicative ℤ) := by
  let e := (chartAt ℂ x).trans (Homeomorph.addRight (-chartAt ℂ x x)).toOpenPartialHomeomorph
  let i : residual X {x} ≅ residual ℂ {0} := residualIso e (x := x) (by simp [e]) (by simp [e])
  exact ⟨(Over.map i.inv).obj (Cov.toOver.obj Cov.expCov), Cov.oneConnected_expCov,
    ⟨(Cov.piOneOfIso i.inv _).trans Cov.piOnePunctured⟩⟩

end Grothendieck.Folder140_4Germs
