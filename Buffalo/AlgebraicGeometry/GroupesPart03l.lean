/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart03c
public import Buffalo.AlgebraicGeometry.GroupesPart03j
public import Buffalo.AlgebraicGeometry.GroupesPart03k
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: the action of the neutral component

Entries `3ULFIl_2Wis-14584`, `-14648`, `-14734`, `-14802`, `-14933`, `-15781` of
`docs/buffalo-groupes/index.tex` (session of 9 July 1973), for an arbitrary group scheme over a
field.

## Main definitions

* `neutral G`: the connected component of the neutral element, which is irreducible.
* `orbitMap G x`: the orbit map `G_{κ(x)} → X`, `g ↦ g x`, of a point `x` of `X`.
* `IsTorsor G X`: `X` is non-empty and `(g, x) ↦ (g x, x)` is an isomorphism.

## Main results

* `smulSet_neutral_subset`: a subset stable under specialization and generalization is stable
  under `G⁰`.
* `neutral_stable_iff`: the converse, when the orbit maps are generalizing.
* `neutral_smulSet_subset`: `U V` is stable under `G⁰`.
* `isClosed_smulSet`, `isClosed_smulSet_of_locallyOfFiniteType`, `torsor_exists_clopen_compact`,
  `torsor_component_isCompact`: products of open sets in torsors.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
  MonoidalCategory MonObj Topology Part02.EtalePi

universe u

variable {k : Type u} [Field k]

section Neutral

variable (G : Over (Spec (.of k))) [GrpObj G]

/-- The connected component `G⁰` of the neutral element of a group scheme over a field. -/
noncomputable def neutral : Set G.left :=
  connectedComponent (pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G))

/-- The component `G⁰` is the image of a geometrically irreducible scheme, which contains the
neutral element. -/
theorem exists_neutral : ∃ (H : Over (Spec (.of k))) (i : H ⟶ G) (e : 𝟙_ _ ⟶ H),
    Set.range i.left = neutral G ∧ GeometricallyIrreducible H.hom ∧ IsClosedImmersion i.left ∧
      e ≫ i = 1 := by
  obtain ⟨H, h1, -, h2⟩ := identity_subgroup (k := k) ⟨G⟩
  refine ⟨H.carrier.X, H.ι.hom.hom, 1, ?_, h2, H.isClosedImmersion, one_comp _⟩
  rw [h1, identityPoint_eq_pt]
  rfl

theorem isIrreducible_neutral : IsIrreducible (neutral G) := by
  have := (identity_irreducible_compact (k := k) ⟨G⟩).1
  rwa [identityPoint_eq_pt] at this

theorem mem_neutral_of_specializes {x y : G.left} (h : x ⤳ y) (hy : y ∈ neutral G) :
    x ∈ neutral G := by
  have h1 : closure {x} ⊆ connectedComponent y :=
    (isPreconnected_singleton.closure).subset_connectedComponent h.mem_closure
  rw [neutral, connectedComponent_eq hy]
  exact h1 (subset_closure rfl)

theorem mem_neutral_of_specializes' {x y : G.left} (h : x ⤳ y) (hx : x ∈ neutral G) :
    y ∈ neutral G := h.mem_closed isClosed_connectedComponent hx

theorem inv_mem_neutral {x : G.left} (hx : x ∈ neutral G) : (ι[G]).left x ∈ neutral G := by
  refine (isPreconnected_connectedComponent.image _
    (ι[G]).left.continuous.continuousOn).subset_connectedComponent ?_ ⟨x, hx, rfl⟩
  refine ⟨_, mem_connectedComponent, ?_⟩
  rw [← pt_comp, ← Hom.inv_def, inv_one]

end Neutral

section Action

variable (G : Over (Spec (.of k))) [GrpObj G] {X : Over (Spec (.of k))} [ModObj G X]

/-- The image of `U × V` under the action of `G` on `X`. -/
noncomputable abbrev smulSet (U : Set G.left) (V : Set X.left) : Set X.left :=
  actImage (γ[G, X] : G ⊗ X ⟶ X) U V

variable (X) in
/-- The section `x ↦ (1, x)` of `G × X → X`. -/
noncomputable def unitSection : X ⟶ G ⊗ X := lift 1 (𝟙 X)

omit [ModObj G X] in
theorem fst_unitSection (x : X.left) :
    (fst G X).left ((unitSection G X).left x) = pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G) := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, unitSection, lift_fst,
    ← comp_one (X := X) (Y := 𝟙_ _) (toUnit X), Over.comp_left, Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _)

omit [ModObj G X] in
theorem snd_unitSection (x : X.left) : (snd G X).left ((unitSection G X).left x) = x := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, unitSection, lift_snd]
  rfl

theorem smul_unitSection (x : X.left) :
    (γ[G, X] : G ⊗ X ⟶ X).left ((unitSection G X).left x) = x := by
  have h : unitSection G X ≫ γ[G, X] = 𝟙 X := one_smul (X ⟶ G) (𝟙 X)
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]
  rfl

/-- The orbit of a point `x` under `G⁰` has a generic point: a point `p` which specializes to `x`
and to all the points `g x`, `g` in `G⁰`. -/
theorem exists_orbit_generic (x : X.left) : ∃ p : X.left, p ⤳ x ∧
    ∀ z : (G ⊗ X).left, (fst G X).left z ∈ neutral G → (snd G X).left z = x →
      p ⤳ (γ[G, X] : G ⊗ X ⟶ X).left z := by
  obtain ⟨H, i, e, hi, hH, -, he⟩ := exists_neutral G
  have h3 : IsPullback (fst H X).left (i ▷ X).left i.left (fst G X).left :=
    (isPullback_whiskerRight i X).map (Over.forget _)
  let s : X ⟶ H ⊗ X := lift (toUnit X ≫ e) (𝟙 X)
  have hs1 : s ≫ snd H X = 𝟙 X := lift_snd _ _
  have hs2 : s ≫ (i ▷ X) = unitSection G X := by
    ext1
    · simp [s, unitSection, he]
    · simp [s, unitSection]
  have hs3 : (snd H X).left (s.left x) = x := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs1]
    rfl
  have : GeometricallyIrreducible (snd H X).left :=
    inferInstanceAs (GeometricallyIrreducible (pullback.snd H.hom X.hom))
  let ξ : ((snd H X).left.fiber x : Scheme.{u}) := genericPoint _
  let j := (snd H X).left.fiberι x
  have hgen : ∀ b, (snd H X).left b = x → j ξ ⤳ b := fun b hb ↦ by
    have : b ∈ Set.range j := by rw [Scheme.Hom.range_fiberι]; exact hb
    obtain ⟨b', rfl⟩ := this
    exact (genericPoint_specializes b').map j.continuous
  let a := (i ▷ X ≫ γ[G, X]).left
  have ha : a (s.left x) = x := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Category.assoc, hs2, Over.comp_left,
      Scheme.Hom.comp_apply, smul_unitSection]
  have hx' : a (j ξ) ⤳ x := by
    have := (hgen _ hs3).map a.continuous
    rwa [ha] at this
  refine ⟨a (j ξ), hx', fun z hz1 hz2 ↦ ?_⟩
  rw [← hi] at hz1
  obtain ⟨b, hb⟩ := hz1
  obtain ⟨w, -, rfl⟩ := exists_point_of_isPullback h3 b z hb
  have hx : (snd H X).left w = x := by
    rw [← hz2, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerRight_snd]
  rw [show (γ[G, X] : G ⊗ X ⟶ X).left ((i ▷ X).left w) = a w from by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left]]
  exact (hgen w hx).map a.continuous

/-- A subset of `X` stable under specialization and generalization is stable under `G⁰`. -/
theorem smulSet_neutral_subset {W : Set X.left} (h1 : StableUnderSpecialization W)
    (h2 : StableUnderGeneralization W) : smulSet G (neutral G) W ⊆ W := by
  rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
  obtain ⟨p, hp, hp'⟩ := exists_orbit_generic G ((snd G X).left z)
  exact h1 (hp' z hz1 rfl) (h2 hp hz2)

/-- The orbit map of a point `x` of `X`: the morphism `g ↦ g x` from the fibre `G_{κ(x)}` of
`G × X → X` at `x` to `X`. -/
noncomputable def orbitMap (x : X.left) : ((snd G X).left.fiber x : Scheme.{u}) ⟶ X.left :=
  (snd G X).left.fiberι x ≫ (γ[G, X] : G ⊗ X ⟶ X).left

/-- If the orbit map of `x` is generalizing, the generalizations of `x` are in the orbit of `x`
under `G⁰`. -/
theorem exists_smul_of_specializes {x y : X.left} (h : GeneralizingMap (orbitMap G x))
    (hyx : y ⤳ x) : ∃ z : (G ⊗ X).left, (fst G X).left z ∈ neutral G ∧
      (snd G X).left z = x ∧ (γ[G, X] : G ⊗ X ⟶ X).left z = y := by
  have : (unitSection G X).left x ∈ Set.range ((snd G X).left.fiberι x) := by
    rw [Scheme.Hom.range_fiberι]
    exact snd_unitSection G x
  obtain ⟨e, he⟩ := this
  have he' : orbitMap G x e = x := by
    rw [orbitMap, Scheme.Hom.comp_apply, he, smul_unitSection]
  obtain ⟨w, hw, rfl⟩ := h (he'.symm ▸ hyx : y ⤳ orbitMap G x e)
  refine ⟨(snd G X).left.fiberι x w, ?_, ?_, ?_⟩
  · refine mem_neutral_of_specializes G
      ((hw.map ((snd G X).left.fiberι x).continuous).map (fst G X).left.continuous) ?_
    rw [he, fst_unitSection]
    exact mem_connectedComponent
  · exact ((snd G X).left.range_fiberι x).le ⟨w, rfl⟩
  · rw [orbitMap, Scheme.Hom.comp_apply]

/-- 3ULFIl_2Wis-15781 (4:23:01) [prop] If the orbit maps `g ↦ g x` are generalizing, a subset `W` of
`X` is stable under the component `G⁰` of the neutral element if and only if it is stable under
specialization and generalization. -/
@[buffalo "3ULFIl_2Wis-15781"]
theorem neutral_stable_iff (h : ∀ x : X.left, GeneralizingMap (orbitMap G x)) (W : Set X.left) :
    smulSet G (neutral G) W ⊆ W ↔
      StableUnderSpecialization W ∧ StableUnderGeneralization W := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ smulSet_neutral_subset G hW.1 hW.2⟩
  have key := fun x y ↦ exists_smul_of_specializes G (h x) (y := y)
  refine ⟨fun x y hxy hx ↦ ?_, fun x y hyx hx ↦ ?_⟩
  · obtain ⟨z, hz1, hz2, hz3⟩ := key y x hxy
    let σ : G ⊗ X ⟶ G ⊗ X := lift (fst G X ≫ ι) γ[G, X]
    have hγ : γ[G, X] = fst G X • snd G X := by simp [Hom.smul_def]
    have h1 : σ ≫ γ[G, X] = snd G X := by
      change (fst G X)⁻¹ • γ[G, X] = snd G X
      rw [hγ, inv_smul_smul]
    refine hW ⟨σ.left z, ⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact inv_mem_neutral G hz1
    · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, hz3]
      exact hx
    · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h1, hz2]
  · obtain ⟨z, hz1, hz2, rfl⟩ := key x y hyx
    exact hW ⟨z, ⟨hz1, by rwa [Set.mem_preimage, hz2]⟩, rfl⟩

/-- 3ULFIl_2Wis-14584 (4:03:04) [prop] If `G` acts on `X`, for all open sets `U` of `G` and `V` of
`X` the set `U V` is stable under the irreducible component `G⁰` of the neutral element. -/
@[buffalo "3ULFIl_2Wis-14584"]
theorem neutral_smulSet_subset {U : Set G.left} {V : Set X.left} (hU : IsOpen U) (hV : IsOpen V) :
    smulSet G (neutral G) (smulSet G U V) ⊆ smulSet G U V := by
  rintro _ ⟨z, ⟨hz1, w, ⟨hw1, hw2⟩, hw3⟩, rfl⟩
  obtain ⟨H, i, e, hi, hH, -, he⟩ := exists_neutral G
  rw [← hi] at hz1
  obtain ⟨a, ha⟩ := hz1
  -- a field-valued point `(h, g, x)` of `H × G × X` above `z` and `w`
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_point_of_isPullback
    (isPullback_whiskerLeft G (γ[G, X] : G ⊗ X ⟶ X)) w z hw3
  obtain ⟨q₂, hq₂, hq₂'⟩ := Scheme.Pullback.exists_preimage_pullback (f := i.left)
    (g := (fst G (G ⊗ X)).left) a q₁ (by
      rw [ha, ← hq₁', ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_fst]
      rfl)
  let Q : Over (Spec (.of k)) := Over.mk (pullback.fst i.left (fst G (G ⊗ X)).left ≫ H.hom)
  let p₁ : Q ⟶ H := Over.homMk (pullback.fst _ _)
  let p₂ : Q ⟶ G ⊗ (G ⊗ X) := Over.homMk (pullback.snd _ _) (by
    have h1 : i.left ≫ G.hom = H.hom := Over.w i
    have h2 : (fst G (G ⊗ X)).left ≫ G.hom = (G ⊗ (G ⊗ X)).hom := Over.w _
    change _ = pullback.fst i.left (fst G (G ⊗ X)).left ≫ H.hom
    rw [← h1, ← h2, pullback.condition_assoc])
  have hp : p₁ ≫ i = p₂ ≫ fst G (G ⊗ X) := Over.OverMorphism.ext pullback.condition
  obtain ⟨F, _, _, r, hr⟩ := exists_residue_point Q q₂
  let o : Spec (.of F) := (default : PrimeSpectrum F)
  let hF : sp k F ⟶ H := r ≫ p₁
  let g : sp k F ⟶ G := r ≫ p₂ ≫ snd _ _ ≫ fst _ _
  let v : sp k F ⟶ X := r ≫ p₂ ≫ snd _ _ ≫ snd _ _
  have hz : (hF ≫ i) • g • v = r ≫ p₂ ≫ (G ◁ γ[G, X]) ≫ γ[G, X] := by
    have : lift g v = r ≫ p₂ ≫ snd _ _ := by ext1 <;> simp [g, v]
    simp only [Hom.smul_def]
    rw [this, show hF ≫ i = r ≫ p₂ ≫ fst _ _ by rw [← hp]; simp [hF]]
    simp only [← Category.assoc]
    congr 1
    ext1 <;> simp
  have hz' : ((hF ≫ i) • g • v).left o = (γ[G, X] : G ⊗ X ⟶ X).left z := by
    rw [hz, ← hq₁', ← hq₂']
    simp only [Over.comp_left, Scheme.Hom.comp_apply]
    rw [hr]
    rfl
  have hgo : g.left o ∈ U := by
    have : g.left o = (fst G X).left w := by
      rw [← hq₁, ← hq₂']
      simp only [g, Over.comp_left, Scheme.Hom.comp_apply]
      rw [hr]
      rfl
    rwa [this]
  have hvo : v.left o ∈ V := by
    have : v.left o = (snd G X).left w := by
      rw [← hq₁, ← hq₂']
      simp only [v, Over.comp_left, Scheme.Hom.comp_apply]
      rw [hr]
      rfl
    rwa [this]
  -- two open subsets of the irreducible scheme `H_F`
  let T := H ⊗ sp k F
  let m : T ⟶ G := (fst _ _ ≫ i) * (snd _ _ ≫ g)
  let x : sp k F ⟶ X := (hF ≫ i) • g • v
  let n : T ⟶ X := m⁻¹ • (snd _ _ ≫ x)
  have hT : IrreducibleSpace T.left := by
    have : UniversallyOpen H.hom := Part02.universallyOpen_over_field H.hom
    have : IrreducibleSpace (sp k F).left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum F))
    exact inferInstanceAs (IrreducibleSpace (pullback H.hom (sp k F).hom : Scheme.{u}))
  have h1 : lift (toUnit _ ≫ e) (𝟙 (sp k F)) ≫ m = g := by
    simp [m, comp_mul, he]
  have h2 : lift hF (𝟙 (sp k F)) ≫ n = v := by
    simp [n, m, x, ModObj.comp_smul, GrpObj.comp_inv, mul_inv_rev, mul_smul]
  obtain ⟨t, htU, htV⟩ := nonempty_preirreducible_inter (hU.preimage m.left.continuous)
    (hV.preimage n.left.continuous)
    ⟨(lift (toUnit _ ≫ e) (𝟙 (sp k F))).left o, by
      rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, h1]⟩
    ⟨(lift hF (𝟙 (sp k F))).left o, by
      rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, h2]⟩
  refine ⟨(lift m n).left t, ⟨?_, ?_⟩, ?_⟩
  · rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
  · rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
  · have h3 : lift m n ≫ γ[G, X] = snd _ _ ≫ x := by
      change m • n = _
      rw [smul_inv_smul]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h3, Over.comp_left, Scheme.Hom.comp_apply,
      ← hz']
    exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum F) _ _)

section Fibre

/-- The factorization of the orbit map: `g ↦ (g x, x)`, from the fibre of `G × X → X` to the fibre
of `X × X → X`. -/
theorem orbitMap_factor (x : X.left) :
    ∃ φ : ((snd G X).left.fiber x : Scheme.{u}) ⟶ (snd X X).left.fiber x,
      φ ≫ (snd X X).left.fiberι x ≫ (fst X X).left = orbitMap G x ∧
      IsPullback ((snd G X).left.fiberι x) φ (ModObj.leftSMul G X).left
        ((snd X X).left.fiberι x) := by
  let i := X.left.fromSpecResidueField x
  have hB : IsPullback ((snd X X).left.fiberι x) ((snd X X).left.fiberToSpecResidueField x)
      (snd X X).left i := .of_hasPullback _ _
  have hA : IsPullback ((snd G X).left.fiberι x) ((snd G X).left.fiberToSpecResidueField x)
      (snd G X).left i := .of_hasPullback _ _
  have h1 : (ModObj.leftSMul G X).left ≫ (snd X X).left = (snd G X).left := by
    rw [← Over.comp_left, ModObj.leftSMul_snd]
  have h2 : (ModObj.leftSMul G X).left ≫ (fst X X).left = (γ[G, X] : G ⊗ X ⟶ X).left := by
    rw [← Over.comp_left, ModObj.leftSMul_fst]
  let φ := hB.lift ((snd G X).left.fiberι x ≫ (ModObj.leftSMul G X).left)
    ((snd G X).left.fiberToSpecResidueField x) (by rw [Category.assoc, h1, hA.w])
  have h3 : φ ≫ (snd X X).left.fiberι x = _ := hB.lift_fst _ _ _
  refine ⟨φ, by rw [reassoc_of% h3, h2, orbitMap], ?_⟩
  refine IsPullback.of_bot ?_ h3.symm hB
  rw [h1, hB.lift_snd]
  exact hA

/-- The projection from the fibre of `X × X → X` at `x` to `X` is a base change of
`Spec κ(x) → Spec k`. -/
theorem fibre_fst_mem (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] (x : X.left)
    (h : P (X.left.fromSpecResidueField x ≫ X.hom)) :
    P ((snd X X).left.fiberι x ≫ (fst X X).left) := by
  have hB : IsPullback ((snd X X).left.fiberι x) ((snd X X).left.fiberToSpecResidueField x)
      (snd X X).left (X.left.fromSpecResidueField x) := .of_hasPullback _ _
  have h1 : IsPullback (fst X X).left (snd X X).left X.hom X.hom := .of_hasPullback _ _
  exact P.of_isPullback (hB.paste_horiz h1).flip h

/-- If `(g, x) ↦ (g x, x)` is universally generalizing, the orbit maps are universally
generalizing. -/
theorem orbitMap_univGen (h : ∀ z, UnivGenAt (ModObj.leftSMul G X).left z) (x : X.left) :
    (topologically @GeneralizingMap).universally (orbitMap G x) := by
  obtain ⟨φ, h1, h2⟩ := orbitMap_factor G x
  have h3 : Flat ((snd X X).left.fiberι x ≫ (fst X X).left) :=
    fibre_fst_mem @Flat x inferInstance
  rw [← h1]
  have hc : (topologically @GeneralizingMap).IsStableUnderComposition :=
    ⟨fun f g hf hg ↦ by
      have := GeneralizingMap.comp hf hg
      simpa [topologically] using this⟩
  refine MorphismProperty.comp_mem _ _ _ ?_ ?_
  · exact (universally_generalizing_iff _).2 fun w ↦ (h _).baseChange h2
  · exact (universally_generalizing_iff _).2 fun w ↦ univGenAt_of_flat _ _

theorem orbitMap_generalizing (h : ∀ z, UnivGenAt (ModObj.leftSMul G X).left z) (x : X.left) :
    GeneralizingMap (orbitMap G x) :=
  (MorphismProperty.universally_le _) _ (orbitMap_univGen G h x)

end Fibre

section Torsor

variable (X) in
/-- `X` is a torsor under `G`: it is non-empty and `(g, x) ↦ (g x, x)` is an isomorphism. -/
def IsTorsor : Prop := Nonempty X.left ∧ IsIso (ModObj.leftSMul G X)

/-- The orbit maps of a torsor are faithfully flat, universally open and affine. -/
theorem IsTorsor.orbitMap (h : IsTorsor G X) (x : X.left) :
    Flat (orbitMap G x) ∧ Surjective (orbitMap G x) ∧ UniversallyOpen (orbitMap G x) ∧
      IsAffineHom (orbitMap G x) := by
  obtain ⟨φ, h1, h2⟩ := orbitMap_factor G x
  have := h.2
  have h3 : IsIso (ModObj.leftSMul G X).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (ModObj.leftSMul G X)))
  have h4 : IsIso φ :=
    (MorphismProperty.isomorphisms Scheme.{u}).of_isPullback h2 h3
  let j := X.left.fromSpecResidueField x ≫ X.hom
  have h5 : Surjective j := ⟨fun y ↦ ⟨(default : PrimeSpectrum _),
    Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h6 : UniversallyOpen j := Part02.universallyOpen_over_field j
  have h7 := fibre_fst_mem @Flat x inferInstance
  have h8 := fibre_fst_mem @Surjective x h5
  have h9 := fibre_fst_mem @UniversallyOpen x h6
  have h10 := fibre_fst_mem @IsAffineHom x inferInstance
  rw [← h1]
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The orbit maps of a torsor are generalizing. -/
theorem IsTorsor.generalizing (h : IsTorsor G X) (x : X.left) :
    GeneralizingMap (Part03.orbitMap G x) :=
  have := (h.orbitMap G x).1
  Flat.generalizingMap _

/-- 3ULFIl_2Wis-14648 (4:04:08) [prop] For a torsor `X` under a group scheme `G` over a field, `U`
open in `G` and `V` open in `X`, the set `U V` is stable under specialization. -/
@[buffalo "3ULFIl_2Wis-14648"]
theorem smulSet_specializes (h : IsTorsor G X) {U : Set G.left} {V : Set X.left} (hU : IsOpen U)
    (hV : IsOpen V) : StableUnderSpecialization (smulSet G U V) :=
  ((neutral_stable_iff G (h.generalizing G) _).1 (neutral_smulSet_subset G hU hV)).1

theorem isOpen_smulSet {U : Set G.left} {V : Set X.left} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (smulSet G U V) :=
  have := (flat_smul G X).2
  isOpen_actImage _ (Scheme.Hom.isOpenMap _) hU hV

/-- An open set stable under specialization, with quasi-compact inclusion, is closed. -/
theorem isClosed_of_open_specializes {S : Scheme.{u}} (W : S.Opens) [QuasiCompact W.ι]
    (hW : StableUnderSpecialization (W : Set S)) : IsClosed (W : Set S) := by
  have h : IsClosedMap W.ι := (isClosedMap_iff_specializingMap W.ι).2 fun w y hy ↦ by
    have h1 : y ∈ W := hW hy w.property
    refine ⟨⟨y, h1⟩, ?_, rfl⟩
    exact W.ι.isEmbedding.isInducing.specializes_iff.1 hy
  have := h.isClosed_range
  rwa [Scheme.Opens.range_ι] at this

theorem isCompact_smulSet {U : Set G.left} {V : Set X.left} (hU : IsOpen U) (hV : IsOpen V)
    (hU' : IsCompact U) (hV' : IsCompact V) : IsCompact (smulSet G U V) := by
  refine IsCompact.image ?_ (Scheme.Hom.continuous _)
  let U₁ : G.left.Opens := ⟨U, hU⟩
  let V₁ : X.left.Opens := ⟨V, hV⟩
  have h1 : CompactSpace U₁ := isCompact_iff_compactSpace.mp hU'
  have h2 : CompactSpace V₁ := isCompact_iff_compactSpace.mp hV'
  have h4 : QuasiCompact (U₁.ι ≫ G.hom) := inferInstance
  have h5 := Scheme.Pullback.range_map (U₁.ι ≫ G.hom) (V₁.ι ≫ X.hom) G.hom X.hom U₁.ι V₁.ι (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι] at h5
  change IsCompact (pullback.fst G.hom X.hom ⁻¹' (U₁ : Set G.left) ∩
    pullback.snd G.hom X.hom ⁻¹' (V₁ : Set X.left))
  rw [← h5]
  exact isCompact_range (Scheme.Hom.continuous _)

/-- An open subset of a torsor is closed when it is stable under specialization and its inverse
image under an orbit map has quasi-compact inclusion. -/
theorem IsTorsor.isClosed (h : IsTorsor G X) (x : X.left) (W : X.left.Opens)
    (hW : StableUnderSpecialization (W : Set X.left))
    (hq : QuasiCompact ((Part03.orbitMap G x) ⁻¹ᵁ W).ι) : IsClosed (W : Set X.left) := by
  obtain ⟨-, h1, h2, -⟩ := h.orbitMap G x
  let o := Part03.orbitMap G x
  refine ((o.isOpenMap.isQuotientMap o.continuous o.surjective).isClosed_preimage).1 ?_
  exact isClosed_of_open_specializes (o ⁻¹ᵁ W) fun a b hab ha ↦ hW (hab.map o.continuous) ha

/-- 3ULFIl_2Wis-14734 (4:05:34) [prop] For a torsor `X` under `G`, the set `U V` is closed if the
open sets `U` and `V` are quasi-compact. -/
@[buffalo "3ULFIl_2Wis-14734"]
theorem isClosed_smulSet (h : IsTorsor G X) {U : Set G.left} {V : Set X.left} (hU : IsOpen U)
    (hV : IsOpen V) (hU' : IsCompact U) (hV' : IsCompact V) : IsClosed (smulSet G U V) := by
  obtain ⟨x⟩ := h.1
  let o := Part03.orbitMap G x
  have h1 : IsAffineHom o := (h.orbitMap G x).2.2.2
  let W : X.left.Opens := ⟨smulSet G U V, isOpen_smulSet G hU hV⟩
  have h2 : IsCompact (o ⁻¹' W) :=
    QuasiCompact.isCompact_preimage _ W.isOpen (isCompact_smulSet G hU hV hU' hV')
  have h3 : CompactSpace (o ⁻¹ᵁ W) := isCompact_iff_compactSpace.mp h2
  have h4 : IsSeparated G.hom := isSeparated_over_field G
  have h5 : IsSeparated (snd G X).left := inferInstanceAs (IsSeparated (pullback.snd G.hom X.hom))
  have h6 : IsSeparated ((snd G X).left.fiberToSpecResidueField x) :=
    MorphismProperty.of_isPullback (.of_hasPullback (snd G X).left _) h5
  have h7 : QuasiSeparatedSpace ((snd G X).left.fiber x) :=
    (quasiSeparated_iff_quasiSeparatedSpace ((snd G X).left.fiberToSpecResidueField x)).1
      inferInstance
  exact h.isClosed G x W (smulSet_specializes G h hU hV) inferInstance

/-- 3ULFIl_2Wis-14734 (4:05:34) [prop] For a torsor `X` under `G` locally of finite type, the set
`U V` is closed for all open sets `U` and `V`. -/
@[buffalo "3ULFIl_2Wis-14734"]
theorem isClosed_smulSet_of_locallyOfFiniteType [LocallyOfFiniteType G.hom] (h : IsTorsor G X)
    {U : Set G.left} {V : Set X.left} (hU : IsOpen U) (hV : IsOpen V) :
    IsClosed (smulSet G U V) := by
  obtain ⟨x⟩ := h.1
  have h5 : LocallyOfFiniteType (snd G X).left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom X.hom))
  have h6 : LocallyOfFiniteType ((snd G X).left.fiberToSpecResidueField x) :=
    MorphismProperty.of_isPullback (.of_hasPullback (snd G X).left _) h5
  have h7 : IsLocallyNoetherian ((snd G X).left.fiber x) :=
    LocallyOfFiniteType.isLocallyNoetherian ((snd G X).left.fiberToSpecResidueField x)
  exact h.isClosed G x ⟨smulSet G U V, isOpen_smulSet G hU hV⟩ (smulSet_specializes G h hU hV)
    inferInstance

/-- 3ULFIl_2Wis-14802 (4:06:42) [prop] A torsor under a group scheme over a field is a union of
open sets that are also closed and quasi-compact. -/
@[buffalo "3ULFIl_2Wis-14802"]
theorem torsor_exists_clopen_compact (h : IsTorsor G X) (x : X.left) :
    ∃ W : Set X.left, x ∈ W ∧ IsClopen W ∧ IsCompact W := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  refine ⟨smulSet G U V, ⟨(unitSection G X).left x, ⟨?_, ?_⟩, smul_unitSection G x⟩,
    ⟨isClosed_smulSet G h U.isOpen V.isOpen hU.isCompact hV.isCompact,
      isOpen_smulSet G U.isOpen V.isOpen⟩,
    isCompact_smulSet G U.isOpen V.isOpen hU.isCompact hV.isCompact⟩
  · rwa [Set.mem_preimage, fst_unitSection]
  · rwa [Set.mem_preimage, snd_unitSection]

/-- 3ULFIl_2Wis-14933 (4:08:53) [prop] The connected components of a torsor under a group scheme
over a field are quasi-compact. -/
@[buffalo "3ULFIl_2Wis-14933"]
theorem torsor_component_isCompact (h : IsTorsor G X) (x : X.left) :
    IsCompact (connectedComponent x) := by
  obtain ⟨W, hxW, hW, hW'⟩ := torsor_exists_clopen_compact G h x
  exact hW'.of_isClosed_subset isClosed_connectedComponent (hW.connectedComponent_subset hxW)

/-- A group scheme is a torsor under itself. -/
theorem isTorsor_regular : letI := ModObj.regular G; IsTorsor G G := by
  let := ModObj.regular G
  refine ⟨⟨pt 1⟩, ModObj.isIso_leftSMul_iff.2 fun Z x y ↦ ⟨y * x⁻¹, ?_, fun m hm ↦ ?_⟩⟩
  · change (y * x⁻¹) * x = y
    simp
  · change m * x = y at hm
    simp [← hm]

/-- 3ULFIl_2Wis-14933 (4:08:53) [prop] The connected components of an arbitrary group scheme over a
field are quasi-compact. -/
@[buffalo "3ULFIl_2Wis-14933"]
theorem group_component_isCompact (x : G.left) : IsCompact (connectedComponent x) :=
  let := ModObj.regular G
  torsor_component_isCompact G (isTorsor_regular G) x

end Torsor

end Action

end Buffalo.Groupes.Part03
