/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import LeanPool.GrothendieckElementaryExpansion.Groupoid

/-!
# *Pursuing Stacks*, §§ 8–13: coherators, against lean-pool's `Model.lean`

Step 4 of issue #412. lean-pool's `GrothendieckElementaryExpansion/Model.lean` defines globular
theories, coherators, their models and the weak equivalences of models, in D. Ara's convention
(*On the homotopy theory of Grothendieck ∞-groupoids*, J. Pure Appl. Algebra 217 (2013),
arXiv:1206.2941, cited by paragraph number). A reading of the two texts side by side left three
points open; this file proves what can be proved of each. The comparison with *Pursuing Stacks*
(SMF vol. I, 2022; arXiv:2111.01000v2, §§ 7–13) and the disagreements that remain are recorded in
`Literature/PursuingStacks/coherators.md`.

**1. Stage 0 is `Θ₀`.** lean-pool's category `Shape` has for objects the tables of dimensions and
for maps the maps of globular presheaves between their realisations, the iterated pushouts of
representable globes; this is Ara's `Θ₀` (Ara 1.3, 1.5 (4)), the full subcategory of globular sets
on the globular sums, up to the order in which a table is read (see the notes). We make `Shape` a
globular theory `theta0` and prove that it is initial among globular theories (`theta0_initial`),
which is Ara's 1.6 in lean-pool's setting, where a morphism of theories is a functor under the
shapes. A cellular presentation only asks its stage 0 to be initial; any such theory is
isomorphic to `theta0` (`exists_iso_theta0_of_initial`), so its maps are exactly the maps of
`Θ₀` (`base_bijective_of_initial`). Hence stage 0 of every lean-pool tower is Ara's `C₀ = Θ₀`.

**2. Free extensions and the colimit.** `IsFreeExtension f G pair filler` is the universal
property by which Ara defines `C[h_A]` (Ara 2.9), stated among globular theories. Two free
extensions of the same theory by the same family are isomorphic under it, by an isomorphism that
matches the fillers (`IsFreeExtension.exists_iso`). The `colimit` field of a cellular presentation
is the universal property of `lim C_n` (Ara 2.10); its uniqueness half says that the inclusions
are jointly epimorphic (`CellularPresentation.ext`). Ara adjoins liftings for a *set* `A` of
admissible pairs; lean-pool for a family `G → pairs`, which may repeat a pair. A set `A` is the
family indexed by `A` itself, so every defining tower in Ara's sense is a cellular presentation in
lean-pool's; the converse is not claimed.

**3. Homotopy quotients.** Ara defines `π₀(G) = G₀/∼₀` and, for `n ≥ 1`,
`π_n(G, x)` = the `n`-cells from `1ⁿ⁻¹_x` to itself modulo `∼ₙ` (Ara 4.2, 4.11), where `u ∼ v` iff
there is a cell `u → v`, an equivalence relation (Ara 4.3), and `1_x` is given by a chosen
`κ : D_{n+1} → D_n` with `κσ = κτ = 1` (Ara 3.11). lean-pool's `Components` and
`HomotopyGroup` are `Quot` by the relation `Joined`, which a priori quotients by the equivalence
relation it generates; since `Joined` is an equivalence relation (lean-pool's `joined_refl`,
`joined_symm`, `joined_trans`), two classes are equal iff the cells are joined
(`components_mk_eq_iff`, `homotopyGroup_mk_eq_iff`), as in Ara. lean-pool's unit is a filler of
the pair `(1, 1)` (`unit_fills`), i.e. Ara's `κ`. The index is shifted: lean-pool's
`HomotopyGroup hC x n` is Ara's `π_{n+1}(G, x)` (`homotopyGroup_val_source`,
`homotopyGroup_val_target` say that its elements are classes of `(n + 1)`-cells from `1ⁿ_x` to
`1ⁿ_x`); it is, by definition, the set of endomorphisms of `1ⁿ_x` in lean-pool's groupoid
`CellGroupoid X hC n`, Ara's `Π_{n+1}(G)` (`homotopyGroup_eq_hom`). `WeakEquivalence`
quantifies over every `n : ℕ`, so it asks bijectivity on `π₀` and on every `π_m`, `m ≥ 1`, which
is Ara 4.17 (a bijective homomorphism of groups being an isomorphism).
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits OAI.Grothendieck

universe v

/-! ## 1. Stage 0 is `Θ₀` -/

/-- The category of shapes as theory data: `Θ₀`, with its maps lifted to the universe `v`. -/
noncomputable def theta0Data : TheoryData.{v} where
  Hom S T := ULift.{v} (S ⟶ T)
  id S := ⟨𝟙 S⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp f := ULift.ext (Category.id_comp f.down)
  comp_id f := ULift.ext (Category.comp_id f.down)
  assoc f g h := ULift.ext (Category.assoc f.down g.down h.down)
  base f := ⟨f⟩
  base_id _ := rfl
  base_comp _ _ := rfl

/-- The realisation functor from `Θ₀` to globular presheaves. -/
noncomputable def realizeFunctor : theta0Data.{v}.Obj ⥤ GlobularPresheaf.{0} where
  obj X := X.shape.realize
  map {X Y} f := ULift.down (f : ULift.{v} (X.shape ⟶ Y.shape))
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (realizeFunctor.{v}).Full where
  map_surjective g := ⟨⟨g⟩, rfl⟩

instance : (realizeFunctor.{v}).Faithful where
  map_injective h := ULift.ext h

/-- `Θ₀` sends each globe attachment to a pushout: the realisation is a pushout of presheaves
and the realisation functor is fully faithful. -/
theorem theta0Data_preservesGlobularSums : (theta0Data.{v}).PreservesGlobularSums := by
  intro S b h hl hr
  refine IsPushout.of_map_of_faithful realizeFunctor ?_
  exact IsPushout.of_hasPushout (GlobularPresheaf.face hl true ≫ S.2.lastInclusion)
    (GlobularPresheaf.face hr false)

/-- Ara's `Θ₀` as a lean-pool globular theory. -/
noncomputable def theta0 : GlobularTheory.{v} where
  toTheoryData := theta0Data
  sums := theta0Data_preservesGlobularSums

/-- The morphism of theories out of `Θ₀`: every map of `Θ₀` goes to its image under `base`. -/
noncomputable def theta0Lift (D : GlobularTheory.{v}) : GlobularTheory.Morphism theta0 D where
  map f := D.base f.down
  map_id S := D.base_id S
  map_comp f g := D.base_comp f.down g.down
  map_base _ := rfl

theorem morphism_theta0_eq {D : GlobularTheory.{v}} (m : GlobularTheory.Morphism theta0 D) :
    m = theta0Lift D := by
  obtain ⟨map, map_id, map_comp, map_base⟩ := m
  have h : ∀ {S T} (f : theta0.Hom S T), map f = D.base f.down := fun f => map_base f.down
  have e : @map = fun {S T} (f : theta0.Hom S T) => D.base f.down := by
    funext S T f
    exact h f
  subst e
  rfl

/-- `Θ₀` is the initial globular theory (Ara 1.6, for theories under the shapes). -/
theorem theta0_initial (D : GlobularTheory.{v}) :
    Nonempty (Unique (GlobularTheory.Morphism theta0 D)) :=
  ⟨⟨⟨theta0Lift D⟩, morphism_theta0_eq⟩⟩

theorem morphism_comp_id {C D : GlobularTheory.{v}} (f : GlobularTheory.Morphism C D) :
    f.comp (GlobularTheory.Morphism.id D) = f := rfl

theorem morphism_id_comp {C D : GlobularTheory.{v}} (f : GlobularTheory.Morphism C D) :
    (GlobularTheory.Morphism.id C).comp f = f := rfl

theorem morphism_comp_assoc {B C D E : GlobularTheory.{v}} (f : GlobularTheory.Morphism B C)
    (g : GlobularTheory.Morphism C D) (h : GlobularTheory.Morphism D E) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- An initial globular theory, such as stage 0 of a cellular presentation, is isomorphic to
`Θ₀`. -/
theorem exists_iso_theta0_of_initial {C : GlobularTheory.{v}}
    (hC : ∀ D : GlobularTheory.{v}, Nonempty (Unique (GlobularTheory.Morphism C D))) :
    ∃ (a : GlobularTheory.Morphism C theta0) (b : GlobularTheory.Morphism theta0 C),
      a.comp b = GlobularTheory.Morphism.id C ∧ b.comp a = GlobularTheory.Morphism.id theta0 := by
  obtain ⟨uC⟩ := hC theta0
  obtain ⟨uC'⟩ := hC C
  refine ⟨uC.default, theta0Lift C, uC'.uniq _ |>.trans (uC'.uniq _).symm, ?_⟩
  exact (morphism_theta0_eq _).trans (morphism_theta0_eq _).symm

/-- In an initial globular theory the maps between two shapes are exactly the maps of `Θ₀`:
`base` is a bijection. -/
theorem base_bijective_of_initial {C : GlobularTheory.{v}}
    (hC : ∀ D : GlobularTheory.{v}, Nonempty (Unique (GlobularTheory.Morphism C D)))
    (S T : Shape) : Function.Bijective (C.base : (S ⟶ T) → C.Hom S T) := by
  obtain ⟨a, b, hab, hba⟩ := exists_iso_theta0_of_initial hC
  have hb : b = theta0Lift C := morphism_theta0_eq b
  subst hb
  refine ⟨fun f g hfg => ?_, fun z => ⟨(a.map z).down, ?_⟩⟩
  · have hf := congrArg (fun m : GlobularTheory.Morphism theta0 theta0 => m.map (S := S) (T := T))
      hba
    have h1 : a.map (C.base f) = ⟨f⟩ := congrFun hf ⟨f⟩
    have h2 : a.map (C.base g) = ⟨g⟩ := congrFun hf ⟨g⟩
    have := h1.symm.trans ((congrArg a.map hfg).trans h2)
    exact congrArg ULift.down this
  · have hf := congrArg (fun m : GlobularTheory.Morphism C C => m.map (S := S) (T := T)) hab
    exact congrFun hf z

/-- Stage 0 of a lean-pool cellular presentation is `Θ₀`. -/
theorem CellularPresentation.stage_zero_base_bijective {C : GlobularTheory.{v}}
    (P : C.CellularPresentation) (S T : Shape) :
    Function.Bijective ((P.stage 0).base : (S ⟶ T) → (P.stage 0).Hom S T) :=
  base_bijective_of_initial P.initial S T

/-! ## 2. Free extensions and the colimit of the tower -/

/-- Two free extensions of the same theory by the same family of admissible pairs are isomorphic
under it, by an isomorphism matching the fillers: `C[h_A]` (Ara 2.9) is well defined. -/
theorem IsFreeExtension.exists_iso {C D D' : GlobularTheory.{v}}
    {f : GlobularTheory.Morphism C D} {f' : GlobularTheory.Morphism C D'} {G : Type v}
    {pair : G → C.AdmissiblePair}
    {filler : ∀ g, D.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity}
    {filler' : ∀ g, D'.Hom (Shape.globe ((pair g).n + 1)) (pair g).arity}
    (hf : GlobularTheory.IsFreeExtension f G pair filler)
    (hf' : GlobularTheory.IsFreeExtension f' G pair filler') :
    ∃ (φ : GlobularTheory.Morphism D D') (ψ : GlobularTheory.Morphism D' D),
      f.comp φ = f' ∧ (∀ g, φ.map (filler g) = filler' g) ∧
      φ.comp ψ = GlobularTheory.Morphism.id D ∧ ψ.comp φ = GlobularTheory.Morphism.id D' := by
  obtain ⟨φ, ⟨hφ, hφg⟩, -⟩ := hf.2 D' f' filler' hf'.1
  obtain ⟨ψ, ⟨hψ, hψg⟩, -⟩ := hf'.2 D f filler hf.1
  obtain ⟨c, -, uD⟩ := hf.2 D f filler hf.1
  obtain ⟨c', -, uD'⟩ := hf'.2 D' f' filler' hf'.1
  refine ⟨φ, ψ, hφ, hφg, ?_, ?_⟩
  · refine (uD _ ⟨?_, fun g => ?_⟩).trans (uD _ ⟨rfl, fun _ => rfl⟩).symm
    · rw [← morphism_comp_assoc, hφ, hψ]
    · change ψ.map (φ.map (filler g)) = filler g
      rw [hφg, hψg]
  · refine (uD' _ ⟨?_, fun g => ?_⟩).trans (uD' _ ⟨rfl, fun _ => rfl⟩).symm
    · rw [← morphism_comp_assoc, hψ, hφ]
    · change φ.map (ψ.map (filler' g)) = filler' g
      rw [hψg, hφg]

/-- The inclusions of the stages are jointly epimorphic: two morphisms out of the colimit that
agree on every stage are equal (the uniqueness half of `C = lim C_n`, Ara 2.10). -/
theorem CellularPresentation.ext {C D : GlobularTheory.{v}} (P : C.CellularPresentation)
    {b b' : GlobularTheory.Morphism C D}
    (h : ∀ r, (P.inclusion r).comp b = (P.inclusion r).comp b') : b = b' := by
  obtain ⟨c, -, hc⟩ := P.colimit D (fun r => (P.inclusion r).comp b') fun r => by
    rw [← morphism_comp_assoc, P.compatible]
  exact (hc b h).trans (hc b' fun _ => rfl).symm

/-! ## 3. Homotopy quotients -/

namespace Model

open GlobularTheory GlobularTheory.Model

variable {C : GlobularTheory.{v}} (X : C.Model)

/-- lean-pool's unit is a filler of the pair `(1, 1)`: Ara's `κ`, with `κσ = κτ = 1`. -/
theorem unit_fills (hC : C.IsCoherator) (n : ℕ) :
    Fills (Morphism.id C) (C.unitPair n) (C.unit hC n) :=
  Classical.choose_spec (hC.2 (C.unitPair n))

/-- `Joined` is an equivalence relation on the cells of a model of a coherator (Ara 4.3). -/
theorem joined_equivalence (hC : C.IsCoherator) (n : ℕ) : Equivalence (X.underlying.Joined n) :=
  ⟨X.joined_refl hC n, fun h => X.joined_symm hC h, fun h k => X.joined_trans hC h k⟩

/-- Two objects have the same class in `Components` iff they are joined by a `1`-cell: lean-pool's
`Components` is Ara's `π₀ = G₀/∼₀` (Ara 4.11). -/
theorem components_mk_eq_iff (hC : C.IsCoherator) (a b : X.underlying.Cell 0) :
    (Quot.mk _ a : X.Components) = Quot.mk _ b ↔ X.underlying.Joined 0 a b :=
  ⟨fun h => ((joined_equivalence X hC 0).eqvGen_iff).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Two based loops have the same class in `HomotopyGroup` iff they are joined by a higher cell:
lean-pool's `HomotopyGroup hC x n` is the quotient by Ara's `∼_{n+1}` (Ara 4.2, 4.11). -/
theorem homotopyGroup_mk_eq_iff (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ)
    (a b : X.Loops hC x n) :
    (Quot.mk _ a : X.HomotopyGroup hC x n) = Quot.mk _ b ↔
      X.underlying.Joined (n + 1) a.val b.val :=
  ⟨fun h => ((loops_joined_equivalence X hC x n).eqvGen_iff).1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- The based loops of `HomotopyGroup hC x n` are `(n + 1)`-cells with source `1ⁿ_x`: the index
is Ara's minus one. -/
theorem homotopyGroup_val_source (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ)
    (a : X.Loops hC x n) :
    X.underlying.source n a.val = X.baseCell hC x n := a.property.1

theorem homotopyGroup_val_target (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ)
    (a : X.Loops hC x n) :
    X.underlying.target n a.val = X.baseCell hC x n := a.property.2

/-- lean-pool's `HomotopyGroup hC x n` is, by definition, the set of endomorphisms of `1ⁿ_x` in the
groupoid `CellGroupoid X hC n` of `n`-cells and classes of `(n + 1)`-cells: Ara's
`π_{n+1}(G, x) = Hom_{Π_{n+1}(G)}(1ⁿ_x, 1ⁿ_x)` (Ara 4.4, 4.11). -/
theorem homotopyGroup_eq_hom (hC : C.IsCoherator) (x : X.underlying.Cell 0) (n : ℕ) :
    X.HomotopyGroup hC x n =
      ((⟨X.baseCell hC x n⟩ : CellGroupoid X hC n) ⟶ ⟨X.baseCell hC x n⟩) :=
  rfl

end Model

end Literature.PursuingStacks.Coherators
