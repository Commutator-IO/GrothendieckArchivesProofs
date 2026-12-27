/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.PursuingStacks.CanonicalCoherator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.TopCat.Sphere

/-!
# Gluings of disks, and the globular theory of spaces they span

Step 5 of issue #412, towards a disk realisation of the canonical coherator.

* `diskGlobes : Globe ⥤ TopCat`: the `n`-globe goes to Mathlib's disk `D^n`, a face `m < n` of
  side `ε` to `x ↦ (x, ±√(1 - ‖x‖²), 0, …, 0)` (`chainMap`), the iterated hemisphere inclusion
  (Ara 2013, Examples 1.5.2).
* `diskShapes : Shape ⥤ TopCat`: its extension along the Yoneda embedding (a left Kan extension),
  restricted to lean-pool's shapes: a shape goes to the gluing `D_S` of its disks. It sends
  globular sums to pushouts (`diskShapes_sums`) and globes to disks (`globeIso`, `globeIso_face`).
* `topTheory`: the globular theory whose arrows `S → T` are the continuous maps `D_S → D_T`; its
  attachment squares are pushouts because those of `diskShapes` are.
* `exists_morphism_of_contractible` (Ara 2013, 2.14): a theory with a cellular presentation maps
  to every theory in which every admissible pair has a filler.

So a disk realisation of the canonical coherator follows from the contractibility of `topTheory`,
which is the topological input (see `coherators.md`).
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits OAI.Grothendieck

/-! ## Ara 2.14: free theories map to contractible ones -/

section Contractible

universe v

theorem parallel_map {C D : GlobularTheory.{v}} (a : GlobularTheory.Morphism C D) {S : Shape} :
    ∀ (n : ℕ) (f g : C.Hom (Shape.globe n) S), C.Parallel n f g → D.Parallel n (a.map f) (a.map g)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, ⟨h₁, h₂⟩ =>
    ⟨by rw [← a.map_base, ← a.map_comp, h₁, a.map_comp],
      by rw [← a.map_base, ← a.map_comp, h₂, a.map_comp]⟩

/-- The image of an admissible pair under a morphism of theories. -/
def AdmissiblePair.map {C D : GlobularTheory.{v}} (a : GlobularTheory.Morphism C D)
    (p : C.AdmissiblePair) : D.AdmissiblePair where
  n := p.n
  arity := p.arity
  height := p.height
  source := a.map p.source
  target := a.map p.target
  parallel := parallel_map a p.n p.source p.target p.parallel

/-- A theory in which every admissible pair has a filler. -/
def Contractible (D : GlobularTheory.{v}) : Prop :=
  ∀ p : D.AdmissiblePair, ∃ z, GlobularTheory.Fills (GlobularTheory.Morphism.id D) p z

variable {C D : GlobularTheory.{v}} (P : C.CellularPresentation) (hD : Contractible D)

/-- The maps from the stages of a cellular presentation to a contractible theory. -/
noncomputable def towerMap : ∀ r, GlobularTheory.Morphism (P.stage r) D
  | 0 => (Classical.choice (P.initial D)).default
  | r + 1 => Classical.choose ((P.free r).2 D (towerMap r)
      (fun g => Classical.choose (hD (AdmissiblePair.map (towerMap r) (P.pair r g))))
      (fun g => Classical.choose_spec (hD (AdmissiblePair.map (towerMap r) (P.pair r g))))).exists

theorem towerMap_compatible (r : ℕ) :
    (P.step r).comp (towerMap P hD (r + 1)) = towerMap P hD r :=
  (Classical.choose_spec ((P.free r).2 D (towerMap P hD r)
      (fun g => Classical.choose (hD (AdmissiblePair.map (towerMap P hD r) (P.pair r g))))
      (fun g => Classical.choose_spec
        (hD (AdmissiblePair.map (towerMap P hD r) (P.pair r g))))).exists).1

/-- **Ara 2013, 2.14.** A theory with a cellular presentation maps to every contractible theory. -/
theorem exists_morphism_of_contractible (P : C.CellularPresentation) (hD : Contractible D) :
    Nonempty (GlobularTheory.Morphism C D) :=
  ⟨Classical.choose (P.colimit D (towerMap P hD) (towerMap_compatible P hD)).exists⟩

end Contractible

/-! ## Disks and their face maps -/

namespace Disks

/-- The sign `+1` for `ε = false` (source), `-1` for `ε = true` (target). -/
noncomputable def sgn (ε : Bool) : ℝ := bif ε then -1 else 1

theorem sgn_sq (ε : Bool) : sgn ε ^ 2 = 1 := by
  cases ε
  · change (1 : ℝ) ^ 2 = 1
    norm_num
  · change (-1 : ℝ) ^ 2 = 1
    norm_num

/-- The `j`-th coordinate of `(x, ±√(1 - ‖x‖²), 0, …, 0)`, for `x ∈ ℝ^m`. -/
noncomputable def chainCoord {m : ℕ} (ε : Bool) (x : EuclideanSpace ℝ (Fin m)) (j : ℕ) : ℝ :=
  if h : j < m then x ⟨j, h⟩ else if j = m then sgn ε * Real.sqrt (1 - ‖x‖ ^ 2) else 0

theorem chainCoord_lt {m : ℕ} (ε : Bool) (x : EuclideanSpace ℝ (Fin m)) {j : ℕ} (h : j < m) :
    chainCoord ε x j = x ⟨j, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem chainCoord_self {m : ℕ} (ε : Bool) (x : EuclideanSpace ℝ (Fin m)) :
    chainCoord ε x m = sgn ε * Real.sqrt (1 - ‖x‖ ^ 2) := by
  unfold chainCoord
  rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl m)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]

theorem chainCoord_gt {m : ℕ} (ε : Bool) (x : EuclideanSpace ℝ (Fin m)) {j : ℕ} (h : m < j) :
    chainCoord ε x j = 0 := by
  unfold chainCoord
  rw [dite_eq_right_of_eq_false (eq_false (by omega)),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- The point `(x, ±√(1 - ‖x‖²), 0, …, 0)` of `ℝ^n`, for `x ∈ ℝ^m`. -/
noncomputable def chainPt {m : ℕ} (n : ℕ) (ε : Bool) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => chainCoord ε x i.val

theorem chainPt_apply {m n : ℕ} (ε : Bool) (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    chainPt n ε x i = chainCoord ε x i.val := rfl

theorem continuous_chainPt {m : ℕ} (n : ℕ) (ε : Bool) :
    Continuous (chainPt (m := m) n ε) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  unfold chainCoord
  split_ifs
  · exact (PiLp.continuous_apply 2 _ _).comp continuous_id
  · fun_prop
  · exact continuous_const

theorem norm_sq_chainPt {m n : ℕ} (h : m < n) (ε : Bool) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) : ‖chainPt n ε x‖ ^ 2 = 1 := by
  have h0 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - m - 1, by omega⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin (m + 1 + k), chainCoord ε x i.val ^ 2 = 1
  rw [Fin.sum_univ_eq_sum_range (fun j => chainCoord ε x j ^ 2), Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_one]
  have e1 : ∑ j ∈ Finset.range m, chainCoord ε x j ^ 2 = ‖x‖ ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => chainCoord ε x j ^ 2) m,
      EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [chainCoord_lt ε x i.isLt]
  have e3 : ∑ j ∈ Finset.range k, chainCoord ε x (m + 1 + j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [chainCoord_gt ε x (by omega)]; norm_num
  rw [e1, e3]
  simp only [add_zero]
  rw [chainCoord_self, mul_pow, sgn_sq, one_mul, Real.sq_sqrt h0]
  ring

theorem norm_chainPt_le {m n : ℕ} (h : m < n) (ε : Bool) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) : ‖chainPt n ε x‖ ≤ 1 := by
  have := norm_sq_chainPt h ε hx
  nlinarith [norm_nonneg (chainPt n ε x)]

theorem chainPt_chainPt {m n k : ℕ} (h : m < n) (ε ε' : Bool) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) : chainPt k ε' (chainPt n ε x) = chainPt k ε x := by
  have hn : ‖chainPt n ε x‖ ^ 2 = 1 := norm_sq_chainPt h ε hx
  ext i
  rw [chainPt_apply, chainPt_apply]
  rcases lt_trichotomy i.val n with hi | hi | hi
  · rw [chainCoord_lt ε' _ hi, chainPt_apply]
  · rw [hi, chainCoord_self, hn, sub_self, Real.sqrt_zero, mul_zero, chainCoord_gt ε x h]
  · rw [chainCoord_gt ε' _ hi, chainCoord_gt ε x (h.trans hi)]

/-- The iterated hemisphere inclusion `D^m → D^n`, `m < n`, of side `ε`. -/
noncomputable def chainMap {m n : ℕ} (h : m < n) (ε : Bool) :
    TopCat.disk.{0} m ⟶ TopCat.disk.{0} n :=
  TopCat.ofHom
    ⟨ULift.map (fun p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 =>
        (⟨chainPt n ε p.val, mem_closedBall_zero_iff.2
          (norm_chainPt_le h ε (mem_closedBall_zero_iff.1 p.property))⟩ :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
      continuous_uliftMap _
        (Continuous.subtype_mk ((continuous_chainPt n ε).comp continuous_subtypeVal) _)⟩

theorem chainMap_apply {m n : ℕ} (h : m < n) (ε : Bool) (p : TopCat.disk.{0} m) :
    ((chainMap h ε p).down).val = chainPt n ε p.down.val := rfl

theorem chainMap_comp {m n k : ℕ} (h : m < n) (h' : n < k) (ε ε' : Bool) :
    chainMap h ε ≫ chainMap h' ε' = chainMap (h.trans h') ε := by
  refine TopCat.hom_ext (ContinuousMap.ext fun p => ULift.ext (Subtype.ext ?_))
  exact chainPt_chainPt h ε ε' (mem_closedBall_zero_iff.1 p.down.property)

/-- The image of a face of the globe category. -/
noncomputable def faceMap : {m n : ℕ} → Globe.Face m n → (TopCat.disk.{0} m ⟶ TopCat.disk.{0} n)
  | _, _, .id _ => 𝟙 _
  | _, _, .face h ε => chainMap h ε

theorem faceMap_comp : {m n k : ℕ} → (f : Globe.Face m n) → (g : Globe.Face n k) →
    faceMap (Globe.Face.comp f g) = faceMap f ≫ faceMap g
  | _, _, _, .id _, _ => (Category.id_comp _).symm
  | _, _, _, .face _ _, .id _ => (Category.comp_id _).symm
  | _, _, _, .face h ε, .face h' ε' => (chainMap_comp h h' ε ε').symm

/-- **The disks**, as a functor on the globe category. -/
noncomputable def diskGlobes : Globe ⥤ TopCat.{0} where
  obj g := TopCat.disk.{0} g.dim
  map f := faceMap f
  map_id _ := rfl
  map_comp f g := faceMap_comp f g

/-- The extension of `diskGlobes` to globular presheaves (a left Kan extension along Yoneda). -/
noncomputable abbrev realization : GlobularPresheaf.{0} ⥤ TopCat.{0} :=
  uliftYoneda.{0}.leftKanExtension diskGlobes

/-- Shapes as globular presheaves. -/
noncomputable def shapeRealize : Shape ⥤ GlobularPresheaf.{0} where
  obj S := S.realize
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The gluing `D_S` of the disks of a shape.** -/
noncomputable def diskShapes : Shape ⥤ TopCat.{0} :=
  shapeRealize ⋙ realization

/-- The attachment squares of shapes are pushouts of globular presheaves. -/
theorem shape_sums (S : Shape) (b h : ℕ) (hl : b < S.fst) (hr : b < h) :
    IsPushout (shapeRealize.map (S.seam hl)) (shapeRealize.map (Shape.face hr false))
      (shapeRealize.map (S.inl b h hl hr)) (shapeRealize.map (S.inr b h hl hr)) :=
  IsPushout.of_hasPushout _ _

/-- **`diskShapes` sends globular sums to pushouts.** -/
theorem diskShapes_sums (S : Shape) (b h : ℕ) (hl : b < S.fst) (hr : b < h) :
    IsPushout (diskShapes.map (S.seam hl)) (diskShapes.map (Shape.face hr false))
      (diskShapes.map (S.inl b h hl hr)) (diskShapes.map (S.inr b h hl hr)) :=
  (shape_sums S b h hl hr).map realization

/-- The unit of the Kan extension at a globe. -/
noncomputable def unitApp (n : ℕ) :
    TopCat.disk.{0} n ⟶ diskShapes.obj (Shape.globe n) :=
  (uliftYoneda.{0}.leftKanExtensionUnit diskGlobes).app (Globe.mk n)

instance (n : ℕ) : IsIso (unitApp n) :=
  NatIso.isIso_app_of_isIso (uliftYoneda.{0}.leftKanExtensionUnit diskGlobes) _

/-- **The gluing of the disks of a globe is the disk.** -/
noncomputable def globeIso (n : ℕ) : diskShapes.obj (Shape.globe n) ≅ TopCat.disk.{0} n :=
  (asIso (unitApp n)).symm

/-- The faces of the globes go to the iterated hemisphere inclusions. -/
theorem globeIso_face {m n : ℕ} (h : m < n) (ε : Bool) :
    diskShapes.map (Shape.face h ε) ≫ (globeIso n).hom =
      (globeIso m).hom ≫ chainMap h ε := by
  have e := (uliftYoneda.{0}.leftKanExtensionUnit diskGlobes).naturality (Globe.face h ε)
  change chainMap h ε ≫ unitApp n = unitApp m ≫ diskShapes.map (Shape.face h ε) at e
  change _ ≫ inv (unitApp n) = inv (unitApp m) ≫ _
  rw [IsIso.comp_inv_eq, Category.assoc, e, IsIso.inv_hom_id_assoc]

/-! ## The globular theory of glued disks -/

/-- The theory data of glued disks: arrows `S → T` are continuous maps `D_S → D_T`. -/
noncomputable def topTheoryData : TheoryData.{0} where
  Hom S T := diskShapes.obj S ⟶ diskShapes.obj T
  id _ := 𝟙 _
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc
  base f := diskShapes.map f
  base_id := diskShapes.map_id
  base_comp := diskShapes.map_comp

/-- The inclusion of the theory of glued disks into spaces. -/
noncomputable def topInclusion : topTheoryData.Obj ⥤ TopCat.{0} where
  obj S := diskShapes.obj S.shape
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : topInclusion.Full := ⟨fun f => ⟨f, rfl⟩⟩

instance : topInclusion.Faithful := ⟨fun h => h⟩

/-- **The globular theory of glued disks.** -/
noncomputable def topTheory : GlobularTheory.{0} where
  toTheoryData := topTheoryData
  sums S b h hl hr := IsPushout.of_map topInclusion (diskShapes_sums S b h hl hr).w
    (diskShapes_sums S b h hl hr)

/-- A morphism to `topTheory` gives a functor to spaces. -/
noncomputable def toTop {C : GlobularTheory.{0}} (a : GlobularTheory.Morphism C topTheory) :
    C.Obj ⥤ TopCat.{0} where
  obj S := diskShapes.obj S.shape
  map f := a.map f
  map_id S := a.map_id S.shape
  map_comp f g := a.map_comp f g

theorem toTop_map_base {C : GlobularTheory.{0}} (a : GlobularTheory.Morphism C topTheory)
    {S T : Shape} (f : S ⟶ T) : (toTop a).map (C.toTheoryData.arity.map f) = diskShapes.map f :=
  a.map_base f

end Disks

end Literature.PursuingStacks.Coherators
