/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Grothendieck.Attr

/-!
# Folder 147, pages 180 to 189: global stratifications, flags, and the topological category

* `Stratification` (p. 180): a partition of a space `X` in locally closed strata, the family of the
  closures being locally finite and every closure being a union of strata: conditions a) and b).
  The conditions c), d), e) on the connected components and the local triviality are not used, as
  the page says for e) (p. 189, « NB »).
* `Stratification.closure_injective`: a stratum is determined by its closure (ours).
* `Stratification.finite_of_compact`, `Stratification.locallyCompact` (p. 183, a)).
* `Flag`, `D`, `Dstar` (pp. 184, 186): the flags of length `r`, and the spaces `D_{Δ_r}`,
  `D*_{Δ_r}` of the flags with an origin in the closure of the first stratum, or in the first
  stratum; the flag is discrete, the origin varies in the first closure.
* `Stratification.proj_local_embedding`, `Stratification.dstar_zero_bijective`,
  `Stratification.isOpen_dstar` (pp. 182, 185, 186): `D_{Δ_r} → X` is a local immersion,
  `D*_{Δ_0} → X` is bijective, `D*_{Δ_r}` is open in `D_{Δ_r}`, and it is the inverse image of
  `D*_{Δ_0}` (p. 188).
* `Stratification.simplicial` (p. 186): the `D_{Δ_r}` form a simplicial space.
* `Stratification.segal` (p. 187, (303)): `D_{Δ_2} ≃ D_{Δ_1} ×_{D_{Δ_0}} D_{Δ_1}`, a homeomorphism.
* `Stratification.first_isCoveringMap` (p. 188, (304)): `σ : D_{Δ_r} → D_{Δ_0}` is a finite
  covering. The page asserts it over `D*_{Δ_0}`, and says that it holds over the whole of `D_{Δ_0}`
  for normal crossings by a « fait très spécial »; with the definitions of pp. 184 to 186 it holds
  over `D_{Δ_0}` for every global stratification.
* `coordinate`, `coordinate_le_iff`, `coordinate_up` (pp. 188, 189): for the coordinate hyperplanes
  of `ℂⁿ`, the strata whose closure contains a given stratum form the ordered set of the subsets of
  a finite set.
* `tripodStratification`, `tripod_card` (p. 189): for three half lines of the plane with
  the same origin, there are 7 of them, which is not a power of two.

The local stratifications, the sheaf of p. 181, and the comparison with the spaces attached to a
divisor with normal crossings (pp. 183, 185) are not formalised.

## References

* A. Grothendieck, folder 147, pp. 180-189, transcription `transcripts/147/batch-09.fr.tex` and
  `batch-10.fr.tex`. The facsimile was read.
-/

@[expose] public section

open Set Topology

namespace Grothendieck.Folder147

universe u v

/-- P. 180, a) and b): a global stratification of `X`. -/
@[montpellier "147, 180"]
structure Stratification (X : Type u) [TopologicalSpace X] (I : Type v) where
  /-- The strata. -/
  stratum : I → Set X
  nonempty : ∀ i, (stratum i).Nonempty
  disjoint : ∀ i j x, x ∈ stratum i → x ∈ stratum j → i = j
  cover : ∀ x, ∃ i, x ∈ stratum i
  locallyClosed : ∀ i, IsLocallyClosed (stratum i)
  locallyFinite : LocallyFinite fun i => closure (stratum i)
  union : ∀ i j x, x ∈ closure (stratum i) → x ∈ stratum j → stratum j ⊆ closure (stratum i)

namespace Stratification

variable {X : Type u} [TopologicalSpace X] {I : Type v} (S : Stratification X I)

/-- A stratum is determined by its closure: two strata with the same closure are open and dense in
it, hence they meet. -/
theorem closure_injective : Function.Injective fun i => closure (S.stratum i) := by
  intro i j h
  change closure (S.stratum i) = closure (S.stratum j) at h
  obtain ⟨x, hx⟩ := S.nonempty i
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := S.locallyClosed i
  have h1 : x ∈ closure (S.stratum j) := h ▸ subset_closure hx
  have hxU : x ∈ U := (hUZ ▸ hx : x ∈ U ∩ Z).1
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 h1 U hU hxU
  have h2 : closure (S.stratum i) ⊆ Z :=
    closure_minimal (hUZ ▸ inter_subset_right) hZ
  have h3 : y ∈ S.stratum i := hUZ ▸ ⟨hyU, h2 (h ▸ subset_closure hy)⟩
  exact S.disjoint i j y h3 hy

include S in
/-- P. 183, a): on a compact space there are finitely many strata. -/
@[montpellier "147, 183"]
theorem finite_of_compact [CompactSpace X] : Finite I :=
  finite_univ_iff.1 (Set.Finite.subset S.locallyFinite.finite_nonempty_of_compact fun i _ =>
    (S.nonempty i).mono subset_closure)

/-- P. 183, a): the strata of a compact (Hausdorff) space are locally compact. -/
@[montpellier "147, 183"]
theorem locallyCompact [T2Space X] [CompactSpace X] (i : I) : LocallyCompactSpace (S.stratum i) :=
  (S.locallyClosed i).locallyCompactSpace

/-- Finitely many strata have a closure which contains a given stratum. -/
theorem finite_up (i : I) : {j | closure (S.stratum i) ⊆ closure (S.stratum j)}.Finite := by
  obtain ⟨x, hx⟩ := S.nonempty i
  exact (S.locallyFinite.point_finite x).subset fun j hj => hj (subset_closure hx)

/-! ### Flags -/

/-- P. 184, (299): a flag of length `r`: strata `X_{i₀}, …, X_{i_r}` whose closures increase. -/
@[montpellier "147, 184"]
def Flag (r : ℕ) : Type v :=
  {c : Fin (r + 1) → I // ∀ a b, a ≤ b → closure (S.stratum (c a)) ⊆ closure (S.stratum (c b))}

/-- P. 186: the space `D_{Δ_r}` of the flags of length `r` with an origin in the closure of the
first stratum. A basis of open sets is given by a fixed flag and an origin which varies in an open
set of this closure (p. 184). -/
@[montpellier "147, 186"]
abbrev D (r : ℕ) : Type (max u v) := Σ c : S.Flag r, closure (S.stratum (c.val 0))

/-- Two points of `D_{Δ_r}` with the same flag and the same origin are equal. -/
theorem d_ext {r : ℕ} {p q : S.D r} (h1 : p.1.val = q.1.val) (h2 : p.2.val = q.2.val) : p = q := by
  obtain ⟨⟨c, hc⟩, x, hx⟩ := p
  obtain ⟨⟨c', hc'⟩, x', hx'⟩ := q
  obtain rfl : c = c' := h1
  obtain rfl : x = x' := h2
  rfl

/-- P. 184: the space `D*_{Δ_r}` of the strict local flags, with an origin in the first stratum,
as a part of `D_{Δ_r}`. -/
@[montpellier "147, 184"]
def Dstar (r : ℕ) : Set (S.D r) := {p | p.2.val ∈ S.stratum (p.1.val 0)}

/-- Pp. 185, 186, (301), (302): the map `D_{Δ_r} → X`. -/
@[montpellier "147, 185", montpellier "147, 186"]
def proj (r : ℕ) (p : S.D r) : X := p.2.val

theorem continuous_proj (r : ℕ) : Continuous (S.proj r) :=
  continuous_sigma fun _ => continuous_subtypeVal

/-- P. 186: `D_{Δ_r} → X` is a local immersion: every point has an open neighbourhood on which it is
an embedding. The same holds then for `D*_{Δ_r}` (p. 185), which is open. -/
@[montpellier "147, 185", montpellier "147, 186"]
theorem proj_local_embedding (r : ℕ) (p : S.D r) :
    ∃ U : Set (S.D r), p ∈ U ∧ IsOpen U ∧ IsEmbedding (U.domRestrict (S.proj r)) := by
  obtain ⟨c, x⟩ := p
  refine ⟨range (Sigma.mk c), ⟨x, rfl⟩, isOpen_range_sigmaMk, ?_⟩
  have h1 : IsEmbedding fun x : closure (S.stratum (c.val 0)) => (⟨c, x⟩ : S.D r) :=
    IsEmbedding.sigmaMk (ι := S.Flag r) (σ := fun c => closure (S.stratum (c.val 0))) (i := c)
  have h2 : (range (Sigma.mk c)).domRestrict (S.proj r) ∘ h1.toHomeomorph = Subtype.val := rfl
  have h3 : (range (Sigma.mk c)).domRestrict (S.proj r) = Subtype.val ∘ h1.toHomeomorph.symm := by
    rw [← h2, Function.comp_assoc, h1.toHomeomorph.self_comp_symm, Function.comp_id]
  rw [h3]
  exact IsEmbedding.subtypeVal.comp h1.toHomeomorph.symm.isEmbedding

/-- P. 186: `D*_{Δ_r}` is open in `D_{Δ_r}`. -/
@[montpellier "147, 186"]
theorem isOpen_dstar (r : ℕ) : IsOpen (S.Dstar r) :=
  isOpen_sigma_iff.2 fun c => (S.locallyClosed (c.val 0)).isOpen_preimage_val_closure

/-- P. 182, (297): `D*_{Δ_0} → X` is bijective. -/
@[montpellier "147, 182"]
theorem dstar_zero_bijective : Function.Bijective fun p : S.Dstar 0 => S.proj 0 p.val := by
  constructor
  · rintro ⟨p, h1⟩ ⟨q, h2⟩ h
    refine Subtype.ext (S.d_ext (funext fun a => ?_) h)
    obtain rfl : a = 0 := Fin.eq_zero a
    have h : p.2.val = q.2.val := h
    refine S.disjoint _ _ p.2.val h1 ?_
    rw [h]
    exact h2
  · intro x
    obtain ⟨i, hi⟩ := S.cover x
    exact ⟨⟨⟨⟨fun _ => i, fun _ _ _ => Subset.rfl⟩, x, subset_closure hi⟩, hi⟩, rfl⟩

/-! ### The simplicial space -/

/-- The flag deduced from a flag by an increasing map `Δ_r' → Δ_r`. -/
def flagFace {r r' : ℕ} (φ : Fin (r' + 1) →o Fin (r + 1)) (c : S.Flag r) : S.Flag r' :=
  ⟨fun a => c.val (φ a), fun _ _ h => c.property _ _ (φ.monotone h)⟩

/-- P. 186: the map `D_{Δ_r} → D_{Δ_r'}` for an increasing map `Δ_r' → Δ_r`. The origin does not
change. -/
@[montpellier "147, 186"]
def face {r r' : ℕ} (φ : Fin (r' + 1) →o Fin (r + 1)) (p : S.D r) : S.D r' :=
  ⟨S.flagFace φ p.1, ⟨p.2.val, p.1.property _ _ (Fin.zero_le _) p.2.property⟩⟩

theorem continuous_face {r r' : ℕ} (φ : Fin (r' + 1) →o Fin (r + 1)) : Continuous (S.face φ) :=
  continuous_sigma fun c => (continuous_sigmaMk (ι := S.Flag r')
    (σ := fun c => closure (S.stratum (c.val 0))) (i := S.flagFace φ c)).comp
      (continuous_subtypeVal.subtype_mk fun x => c.property _ _ (Fin.zero_le (φ 0)) x.property)

/-- P. 186: « les `D_{Δ_r}` forment un système ½ simplicial d'espaces ». -/
@[montpellier "147, 186"]
def simplicial : CategoryTheory.SimplicialObject TopCat.{max u v} where
  obj n := TopCat.of (S.D n.unop.len)
  map φ := TopCat.ofHom ⟨S.face φ.unop.toOrderHom, S.continuous_face _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- P. 187: the source of an arrow `x ∈ X̄_{i₀} ⊂ X̄_{i₁}`. -/
@[montpellier "147, 187"]
def source : S.D 1 → S.D 0 := S.face ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- P. 187: the target of an arrow `x ∈ X̄_{i₀} ⊂ X̄_{i₁}`. -/
@[montpellier "147, 187"]
def target : S.D 1 → S.D 0 := S.face ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

/-- P. 187: the first arrow of a flag of length `2`. -/
@[montpellier "147, 187"]
def front : S.D 2 → S.D 1 := S.face ⟨![0, 1], by decide⟩

/-- P. 187: the second arrow of a flag of length `2`. -/
@[montpellier "147, 187"]
def back : S.D 2 → S.D 1 := S.face ⟨![1, 2], by decide⟩

/-- P. 187: the composite of the two arrows of a flag of length `2`. -/
@[montpellier "147, 187"]
def composite : S.D 2 → S.D 1 := S.face ⟨![0, 2], by decide⟩

/-- P. 187: the map of (303). -/
@[montpellier "147, 187"]
def segalMap (p : S.D 2) : {q : S.D 1 × S.D 1 // S.target q.1 = S.source q.2} :=
  ⟨(S.front p, S.back p), rfl⟩

theorem segalMap_bijective : Function.Bijective S.segalMap := by
  constructor
  · intro p q h
    have h1 := congrArg (fun q => q.val.1) h
    have h2 := congrArg (fun q => q.val.2) h
    have e1 := congrArg (fun p : S.D 1 => p.1.val) h1
    have e2 := congrArg (fun p : S.D 1 => p.1.val) h2
    refine S.d_ext (funext fun a => ?_) (congrArg (S.proj 1) h1)
    fin_cases a
    exacts [congrFun e1 0, congrFun e1 1, congrFun e2 1]
  · rintro ⟨⟨⟨⟨c, hc⟩, x, hx⟩, ⟨⟨d, hd⟩, y, hy⟩⟩, h⟩
    have hxy : x = y := congrArg (S.proj 0) h
    subst hxy
    have e : c 1 = d 0 := congrFun (congrArg (fun p : S.D 0 => p.1.val) h) 0
    have h01 := hc 0 1 (by decide)
    have h12 := hd 0 1 (by decide)
    rw [← e] at h12
    refine ⟨⟨⟨![c 0, c 1, d 1], ?_⟩, x, hx⟩, Subtype.ext (Prod.ext
      (S.d_ext (funext fun a => ?_) rfl) (S.d_ext (funext fun a => ?_) rfl))⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      exacts [Subset.rfl, h01, h01.trans h12, absurd hab (by decide), Subset.rfl, h12,
        absurd hab (by decide), absurd hab (by decide), Subset.rfl]
    · fin_cases a <;> rfl
    · fin_cases a
      exacts [e, rfl]

theorem continuous_segalMap : Continuous S.segalMap :=
  ((S.continuous_face _).prodMk (S.continuous_face _)).subtype_mk _

/-- P. 184: the open sets of the basis: a fixed flag, and an origin which varies in an open set. -/
theorem isOpen_fixed {r : ℕ} (c : S.Flag r) {V : Set X} (hV : IsOpen V) :
    IsOpen {p : S.D r | p.1 = c ∧ p.2.val ∈ V} := by
  refine isOpen_sigma_iff.2 fun c' => ?_
  by_cases h : c' = c
  · subst h
    convert hV.preimage (continuous_subtypeVal (p := (· ∈ closure (S.stratum (c'.val 0)))))
      using 1
    ext x
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · convert isOpen_empty
    ext x
    exact ⟨fun h' => h h'.1, fun h' => h'.elim⟩

theorem isOpenMap_segalMap : IsOpenMap S.segalMap := by
  refine isOpenMap_sigma.2 fun c U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  let f : S.Flag 1 := S.flagFace ⟨![0, 1], by decide⟩ c
  let g : S.Flag 1 := S.flagFace ⟨![1, 2], by decide⟩ c
  convert (((S.isOpen_fixed f hV).prod (S.isOpen_fixed g isOpen_univ)).preimage
    continuous_subtypeVal) using 1
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨rfl, hx⟩, rfl, mem_univ _⟩
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    obtain ⟨⟨c', x⟩, rfl⟩ := S.segalMap_bijective.2 q
    have e : c' = c := by
      have e1 := congrArg Subtype.val h1
      have e2 := congrArg Subtype.val h3
      refine Subtype.ext (funext fun a => ?_)
      fin_cases a
      exacts [congrFun e1 0, congrFun e1 1, congrFun e2 1]
    subst e
    exact ⟨x, h2, rfl⟩

/-- P. 187, (303): the map `D_{Δ_2} → D_{Δ_1} ×_{D_{Δ_0}} D_{Δ_1}` is an isomorphism: the `D_{Δ_r}`
come from « une catégorie dans (Top) ». -/
@[montpellier "147, 187"]
noncomputable def segal : S.D 2 ≃ₜ {q : S.D 1 × S.D 1 // S.target q.1 = S.source q.2} :=
  (Equiv.ofBijective _ S.segalMap_bijective).toHomeomorphOfContinuousOpen S.continuous_segalMap
    S.isOpenMap_segalMap

/-! ### The first vertex -/

/-- P. 188, (304): the map « premier sommet ». -/
@[montpellier "147, 188"]
def first (r : ℕ) : S.D r → S.D 0 := S.face ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- P. 188, « NB »: `D*_{Δ_r}` is the inverse image of `D*_{Δ_0}`. -/
@[montpellier "147, 188"]
theorem dstar_eq_preimage (r : ℕ) : S.Dstar r = S.first r ⁻¹' S.Dstar 0 := rfl

/-- The flags of length `r` which begin at `i`. -/
abbrev FlagFrom (r : ℕ) (i : I) : Type v := {d : S.Flag r // d.val 0 = i}

theorem finite_flagFrom (r : ℕ) (i : I) : Finite (S.FlagFrom r i) := by
  have := (S.finite_up i).to_subtype
  refine Finite.of_injective (β := Fin (r + 1) →
      {j | closure (S.stratum i) ⊆ closure (S.stratum j)})
    (fun d a => ⟨d.val.val a, by
      have := d.val.property 0 a (Fin.zero_le _)
      rwa [d.property] at this⟩) fun d d' h => ?_
  exact Subtype.ext (Subtype.ext (funext fun a => congrArg Subtype.val (congrFun h a)))

/-- P. 188: the map « premier sommet » is a covering map with finite fibres. The page says « une
application finie étale au-dessus de `D*_{Δ_0}` », and that for normal crossings this holds over
`D_{Δ_0}`; it holds here over `D_{Δ_0}` in all cases. Over the component of `D_{Δ_0}` given by a
stratum `X_i`, the fibre is the set of the flags which begin at `X_i`. -/
@[montpellier "147, 188"]
theorem first_isCoveringMap (r : ℕ) :
    IsCoveringMap (S.first r) ∧ ∀ p, (S.first r ⁻¹' {p}).Finite := by
  have hfib : ∀ p : S.D 0, ∀ q : S.D r, (S.first r q).1 = p.1 → q.1.val 0 = p.1.val 0 :=
    fun p q h => congrFun (congrArg Subtype.val h) 0
  refine ⟨fun p => ?_, fun p => ?_⟩
  · let _ : TopologicalSpace (S.FlagFrom r (p.1.val 0)) := ⊥
    have hd : DiscreteTopology (S.FlagFrom r (p.1.val 0)) := ⟨rfl⟩
    refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := S.FlagFrom r (p.1.val 0)) ?_
    have hU := S.isOpen_fixed p.1 isOpen_univ
    have h2 : ∀ (d : S.FlagFrom r (p.1.val 0)) (q : S.D 0), q.1 = p.1 →
        q.2.val ∈ closure (S.stratum (d.val.val 0)) := fun d q h => by
      rw [d.property.trans (congrFun (congrArg Subtype.val h) 0).symm]
      exact q.2.property
    have h3 : ∀ (d : S.FlagFrom r (p.1.val 0)) (q : S.D 0) (h : q.1 = p.1),
        S.first r ⟨d.val, q.2.val, h2 d q h⟩ = q := fun d q h =>
      S.d_ext (funext fun a => by
        obtain rfl : a = 0 := Fin.eq_zero a
        exact d.property.trans (congrFun (congrArg Subtype.val h) 0).symm) rfl
    refine ⟨hd, {q | q.1 = p.1 ∧ q.2.val ∈ univ}, ⟨rfl, mem_univ _⟩, hU,
      hU.preimage (S.continuous_face _), ?_, ?_⟩
    · refine
        { toFun := fun q => (⟨S.first r q.val, q.property⟩, ⟨q.val.1, hfib p _ q.property.1⟩)
          invFun := fun q => ⟨⟨q.2.val, q.1.val.2.val, h2 q.2 q.1.val q.1.property.1⟩,
            (congrArg Sigma.fst (h3 q.2 q.1.val q.1.property.1)).trans q.1.property.1, mem_univ _⟩
          left_inv := fun q => Subtype.ext (S.d_ext rfl rfl)
          right_inv := fun q => Prod.ext (Subtype.ext (h3 q.2 q.1.val q.1.property.1)) rfl
          continuous_toFun := ?_
          continuous_invFun := ?_ }
      · refine ((S.continuous_face _).comp continuous_subtypeVal).subtype_mk _ |>.prodMk ?_
        refine continuous_discrete_rng.2 fun d => ?_
        convert (S.isOpen_fixed d.val isOpen_univ).preimage continuous_subtypeVal using 1
        ext q
        exact ⟨fun h => ⟨congrArg Subtype.val h, mem_univ _⟩, fun h => Subtype.ext h.1⟩
      · refine continuous_prod_of_discrete_right.2 fun d => ?_
        refine Continuous.subtype_mk ((continuous_sigmaMk (ι := S.Flag r)
          (σ := fun c => closure (S.stratum (c.val 0))) (i := d.val)).comp
            (Continuous.subtype_mk ?_ _)) _
        exact (S.continuous_proj 0).comp continuous_subtypeVal
    · exact fun _ => rfl
  · have := S.finite_flagFrom r (p.1.val 0)
    refine Set.Finite.of_injOn (f := Sigma.fst) (t := {d : S.Flag r | d.val 0 = p.1.val 0}) ?_ ?_
      (Set.toFinite _)
    · exact fun q hq => hfib p q (congrArg Sigma.fst hq)
    · intro q hq q' hq' h
      have e1 : q.2.val = p.2.val := congrArg (S.proj 0) hq
      have e2 : q'.2.val = p.2.val := congrArg (S.proj 0) hq'
      exact S.d_ext (congrArg Subtype.val h) (e1.trans e2.symm)

end Stratification

/-! ### Two examples (pp. 188, 189) -/

/-- If `p + ε q` is in `s` for all `ε > 0`, then `p` is adherent to `s`. -/
theorem mem_closure_of_add_smul {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Set E} (p q : E)
    (h : ∀ ε : ℝ, 0 < ε → p + ε • q ∈ s) : p ∈ closure s := by
  have h1 : Filter.Tendsto (fun ε : ℝ => p + ε • q) (𝓝[>] 0) (𝓝 p) := by
    have : Continuous fun ε : ℝ => p + ε • q := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h1 (Filter.eventually_of_mem self_mem_nhdsWithin h)

/-- The points of `ℂⁿ` whose coordinates of index in `A`, and only these, vanish. -/
def coordStratum {n : ℕ} (A : Finset (Fin n)) : Set (Fin n → ℂ) := {x | ∀ i, x i = 0 ↔ i ∈ A}

theorem closure_coordStratum {n : ℕ} (A : Finset (Fin n)) :
    closure (coordStratum A) = {x | ∀ i ∈ A, x i = 0} := by
  refine Subset.antisymm (closure_minimal (fun x hx i hi => (hx i).2 hi) ?_) fun x hx => ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  · classical
    -- a direction along which the coordinates outside `A` become different from zero
    refine mem_closure_of_add_smul x
      (fun i => if i ∈ A then 0 else if x i = 0 then 1 else x i) fun ε hε i => ?_
    have h1 : (x + ε • fun i => if i ∈ A then 0 else if x i = 0 then 1 else x i) i =
        x i + ε • (if i ∈ A then 0 else if x i = 0 then 1 else x i) := rfl
    rw [h1]
    by_cases hi : i ∈ A
    · simp [hi, hx i hi]
    · by_cases h0 : x i = 0
      · simp [hi, h0, hε.ne']
      · have h2 : x i + ε • x i = ((1 + ε : ℝ) : ℂ) * x i := by
          rw [Complex.real_smul]; push_cast; ring
        have h3 : ((1 + ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        simp only [hi, h0, ite_false, iff_false]
        rw [h2]
        exact mul_ne_zero h3 h0

/-- Pp. 188, 189: the stratification of `ℂⁿ` by the coordinate hyperplanes, the local model of a
divisor with normal crossings. The stratum of `A` is the set of the points where the coordinates
of index in `A`, and only these, vanish. -/
@[montpellier "147, 188–189"]
def coordinate (n : ℕ) : Stratification (Fin n → ℂ) (Finset (Fin n)) where
  stratum := coordStratum
  nonempty A := by
    classical
    exact ⟨fun i => if i ∈ A then 0 else 1, fun i => by by_cases h : i ∈ A <;> simp [h]⟩
  disjoint A B x hA hB := Finset.ext fun i => (hA i).symm.trans (hB i)
  cover x := by
    classical
    exact ⟨Finset.univ.filter fun i => x i = 0, fun i => by simp⟩
  locallyClosed A := by
    have h : coordStratum A = (⋂ i ∉ A, {x : Fin n → ℂ | x i ≠ 0}) ∩ closure (coordStratum A) := by
      rw [closure_coordStratum]
      ext x
      simp only [coordStratum, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun h => ⟨fun i hi h0 => hi ((h i).1 h0), fun i hi => (h i).2 hi⟩,
        fun h i => ⟨fun h0 => by_contra fun hi => h.1 i hi h0, h.2 i⟩⟩
    refine ⟨_, _, ?_, isClosed_closure, h⟩
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (continuous_apply i) continuous_const
  locallyFinite := locallyFinite_of_finite _
  union A B x hA hB := by
    rw [closure_coordStratum] at hA ⊢
    exact fun y hy i hi => (hy i).2 ((hB i).1 (hA i hi))

/-- Pp. 188, 189: for normal crossings, the closure of the stratum of `B` contains the stratum of
`A` if and only if `B ⊆ A`. So the strata which contain the stratum of `A` in their closure form,
with the inclusion of the closures, the ordered set of the parts of `A`, for the opposite order. -/
@[montpellier "147, 188–189"]
theorem coordinate_le_iff {n : ℕ} (A B : Finset (Fin n)) :
    closure ((coordinate n).stratum A) ⊆ closure ((coordinate n).stratum B) ↔ B ⊆ A := by
  change closure (coordStratum A) ⊆ closure (coordStratum B) ↔ _
  constructor
  · intro h i hi
    obtain ⟨x, hx⟩ := (coordinate n).nonempty A
    have h1 := h (subset_closure hx)
    rw [closure_coordStratum] at h1
    exact (hx i).1 (h1 i hi)
  · intro h
    rw [closure_coordStratum, closure_coordStratum]
    exact fun x hx i hi => hx i (h hi)

/-- P. 189: their number is a power of two. -/
@[montpellier "147, 189"]
theorem coordinate_up {n : ℕ} (A : Finset (Fin n)) :
    {B | closure ((coordinate n).stratum A) ⊆ closure ((coordinate n).stratum B)}.ncard =
      2 ^ A.card := by
  simp only [coordinate_le_iff]
  rw [← Finset.card_powerset, ← ncard_coe_finset]
  congr 1
  ext B
  simp

/-- Three linear forms on the plane, `x`, `y` and `0`. -/
def form (p : ℝ × ℝ) : Fin 3 → ℝ := ![p.1, p.2, 0]

theorem continuous_form (i : Fin 3) : Continuous fun p => form p i := by
  fin_cases i
  exacts [continuous_fst, continuous_snd, continuous_const]

/-- The points of the plane where the greatest of the three forms is reached by those of `A`, and
only these. -/
def tripodStratum (A : Finset (Fin 3)) : Set (ℝ × ℝ) :=
  {p | ∀ i, (∀ j, form p j ≤ form p i) ↔ i ∈ A}

theorem closure_tripodStratum {A : Finset (Fin 3)} (hA : A.Nonempty) :
    closure (tripodStratum A) = {p | ∀ i ∈ A, ∀ j, form p j ≤ form p i} := by
  refine Subset.antisymm (closure_minimal (fun x hx i hi => (hx i).2 hi) ?_) fun p hp => ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
      isClosed_le (continuous_form j) (continuous_form i)
  · classical
    let c : Fin 3 → ℝ := fun i => if i ∈ A then 1 else 0
    refine mem_closure_of_add_smul p (c 0 - c 2, c 1 - c 2) fun ε hε i => ?_
    have h1 : ∀ i, form (p + ε • (c 0 - c 2, c 1 - c 2)) i = form p i + ε * c i - ε * c 2 := by
      intro i
      fin_cases i <;> simp [form] <;> ring
    have hc : ∀ i, c i = if i ∈ A then 1 else 0 := fun _ => rfl
    constructor
    · intro h
      by_contra hi
      obtain ⟨k, hk⟩ := hA
      have h2 := h k
      rw [h1, h1, hc i, hc k, ite_eq_right hi, ite_eq_left hk] at h2
      have h3 := hp k hk i
      linarith
    · intro hi j
      rw [h1, h1, hc i, hc j, ite_eq_left hi]
      have h3 := hp i hi j
      split_ifs <;> linarith

/-- P. 189: the stratification of the plane defined by three half lines with the same origin: the
origin, the three half lines and the three sectors, see `tripod_strata`. The strata are indexed by
the non-empty parts of a set with three elements. -/
@[montpellier "147, 189"]
def tripodStratification : Stratification (ℝ × ℝ) {A : Finset (Fin 3) // A.Nonempty} where
  stratum A := tripodStratum A.val
  nonempty A := by
    classical
    let c : Fin 3 → ℝ := fun i => if i ∈ A.val then 1 else 0
    have h0 : (0 : ℝ × ℝ) ∈ closure (tripodStratum A.val) := by
      rw [closure_tripodStratum A.property]
      intro i _ j
      fin_cases i <;> fin_cases j <;> simp [form]
    exact closure_nonempty_iff.1 ⟨0, h0⟩
  disjoint A B x hA hB := Subtype.ext (Finset.ext fun i => (hA i).symm.trans (hB i))
  cover p := by
    classical
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (form p) Finset.univ_nonempty
    exact ⟨⟨Finset.univ.filter fun i => ∀ j, form p j ≤ form p i,
      ⟨i, by simpa using fun j => hi j (Finset.mem_univ j)⟩⟩, fun i => by simp⟩
  locallyClosed A := by
    have h : tripodStratum A.val = (⋂ i ∉ A.val, ⋂ k ∈ A.val, {p | form p i < form p k}) ∩
        closure (tripodStratum A.val) := by
      rw [closure_tripodStratum A.property]
      ext p
      simp only [tripodStratum, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · refine fun h => ⟨fun i hi k hk => lt_of_not_ge fun h1 => hi ((h i).1 fun j => ?_),
          fun i hi => (h i).2 hi⟩
        exact ((h k).2 hk j).trans h1
      · refine fun h i => ⟨fun h1 => by_contra fun hi => ?_, h.2 i⟩
        obtain ⟨k, hk⟩ := A.property
        exact absurd (h1 k) (h.1 i hi k hk).not_ge
    refine ⟨_, _, ?_, isClosed_closure, h⟩
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_form i) (continuous_form k)
  locallyFinite := locallyFinite_of_finite _
  union A B x hA hB := by
    rw [closure_tripodStratum A.property] at hA ⊢
    exact fun y hy i hi => (hy i).2 ((hB i).1 (hA i hi))

/-- P. 189: the origin and the three half lines of the drawing are strata. -/
@[montpellier "147, 189"]
theorem tripod_strata : tripodStratum {0, 1, 2} = {0} ∧
    tripodStratum {0, 1} = {p | p.1 = p.2 ∧ 0 < p.1} ∧
    tripodStratum {0, 2} = {p | p.1 = 0 ∧ p.2 < 0} ∧
    tripodStratum {1, 2} = {p | p.2 = 0 ∧ p.1 < 0} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ⟨x, y⟩ <;>
    simp [tripodStratum, form, Fin.forall_fin_succ] <;> grind

/-- P. 189: for the three half lines, the number of the strata which contain the origin in their
closure is 7, the origin included; it is not a power of two, and these strata are not in bijection
with the parts of a finite set. -/
@[montpellier "147, 189"]
theorem tripod_card :
    {B | (0 : ℝ × ℝ) ∈ closure (tripodStratification.stratum B)}.ncard = 7 ∧ (∀ k : ℕ, 7 ≠ 2 ^ k) ∧
      ∀ T : Type, Finite T →
        IsEmpty ({B | (0 : ℝ × ℝ) ∈ closure (tripodStratification.stratum B)} ≃ Set T) := by
  have h : {B | (0 : ℝ × ℝ) ∈ closure (tripodStratification.stratum B)} = univ := by
    refine eq_univ_of_forall fun B => ?_
    change (0 : ℝ × ℝ) ∈ closure (tripodStratum B.val)
    rw [closure_tripodStratum B.property]
    intro i _ j
    fin_cases i <;> fin_cases j <;> simp [form]
  have h1 : {B | (0 : ℝ × ℝ) ∈ closure (tripodStratification.stratum B)}.ncard = 7 := by
    rw [h, ncard_univ, Nat.card_eq_fintype_card]
    rfl
  have h2 : ∀ k : ℕ, 7 ≠ 2 ^ k := fun k e => by
    rcases k with _ | k
    · norm_num at e
    · rw [pow_succ] at e; lia
  refine ⟨h1, h2, fun T _ => ⟨fun e => ?_⟩⟩
  have := Fintype.ofFinite T
  refine h2 (Fintype.card T) ?_
  rw [← Fintype.card_set, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  exact h1.symm

end Grothendieck.Folder147
