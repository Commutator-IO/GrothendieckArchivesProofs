/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.ContractibleModels

/-!
# Weak equivalences of ∞-groupoids and the exact boundary test

For a map `f : X ⟶ Y` of models of a coherator (lean-pool's convention: globular sums, pairs
`D_n → S` with `S` of height at most `n + 1`), the **exact boundary test**, lean-pool's
`GlobularSet.ExactBoundaryTest`, asks that a cell `y` of `Y` whose boundary comes from a boundary
`b` of `X` be joined to the image of a cell of `X` with boundary `b`. lean-pool proves that such
maps are weak equivalences (bijections on components and homotopy groups). We prove the converse,
and two-out-of-three. The equivalence is Ara's (Theorem 3.2 (a) of hexagon:2612.06611 quotes it);
the proof below, through path objects, is ours and uses lean-pool's cylinders.

1. `LiftsFrom f n a`: the cells of `Y` from `f a` to `f c` come from cells from `a` to `c`, up to a
   joining cell. The test is this property at every cell, plus surjectivity on components
   (`exactBoundaryTest_of_liftsFrom`, `liftsFrom_of_exactBoundaryTest`).
2. The property is carried along a path from `a` to `a'` (`LiftsFrom.transport`), for path objects
   whose endpoint maps lift all boundaries. lean-pool's `fullCylinder` gives them for the truncated
   models (`paths`).
3. In a contractible truncated model any two cells of the same dimension are joined by a path
   (`exists_paths`). With the free model on a disk, an arbitrary cell is replaced by an iterated
   unit of a vertex, and the vertex by any other of its component (`liftsFrom_of_vertices`).
4. At the iterated units of a vertex the property follows from the bijections on homotopy groups
   (`liftsFrom_of_weakEquivalence`).

## Main results

* `weakEquivalence_iff_exactBoundaryTest`.
* `ExactBoundaryTest.comp`, `ExactBoundaryTest.of_comp`, `ExactBoundaryTest.of_comp_right`:
  two-out-of-three.

## References

* D. Ara, « On the homotopy theory of Grothendieck ∞-groupoids », J. Pure Appl. Algebra 217 (2013),
  arXiv:1206.2941
* hexagon:2612.06611v1, Section 3 (AI-produced; not checked by a human)
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits Opposite
open OAI.Grothendieck OAI.Grothendieck.GlobularTheory.Model

universe u

/-! ## Transport along paths, on globular sets -/

section Cells

variable {X Y : GlobularSet.{u}}

theorem lift_parallel {p : X.Hom Y} {n : ℕ} (hp : GlobularSet.LiftsBoundary p n) {x : X.Cell n}
    {y : Y.Cell n} (h : Y.Parallel n (p.app n x) y) :
    ∃ x', X.Parallel n x x' ∧ p.app n x' = y := by
  obtain ⟨x', h₁, h₂⟩ := hp (X.boundary n x) y
    (((Y.parallel_iff_boundary_eq n _ _).1 h).symm.trans (p.boundary_app n x).symm)
  exact ⟨x', (X.parallel_iff_boundary_eq n _ _).2 h₁.symm, h₂⟩

theorem lift_between {p : X.Hom Y} {n : ℕ} (hp : GlobularSet.LiftsBoundary p (n + 1))
    {a c : X.Cell n} (h : X.Parallel n a c) {y : Y.Cell (n + 1)} (hs : Y.source n y = p.app n a)
    (ht : Y.target n y = p.app n c) :
    ∃ x, X.source n x = a ∧ X.target n x = c ∧ p.app (n + 1) x = y := by
  obtain ⟨x, h₁, h₂⟩ := hp ⟨(a, c), h⟩ y (Subtype.ext (Prod.ext hs ht))
  have h₁ := congrArg Subtype.val h₁
  exact ⟨x, congrArg Prod.fst h₁, congrArg Prod.snd h₁, h₂⟩

/-- The cells of `Y` from `f a` to `f c` come from cells from `a` to `c`, up to a joining cell. -/
def LiftsFrom (f : X.Hom Y) (n : ℕ) (a : X.Cell n) : Prop :=
  ∀ c, X.Parallel n a c → ∀ y : Y.Cell (n + 1), Y.source n y = f.app n a →
    Y.target n y = f.app n c → ∃ x : X.Cell (n + 1), X.source n x = a ∧ X.target n x = c ∧
      Y.Joined (n + 1) (f.app (n + 1) x) y

/-- Path objects for the source and the target of a map, both of whose endpoints lift
boundaries. -/
structure Paths (f : X.Hom Y) where
  /-- The paths of the source. -/
  P : GlobularSet.{u}
  /-- The paths of the target. -/
  Q : GlobularSet.{u}
  /-- The map on paths. -/
  F : P.Hom Q
  /-- The endpoints in the source. -/
  p : Bool → P.Hom X
  /-- The endpoints in the target. -/
  q : Bool → Q.Hom Y
  comm : ∀ ε n x, (q ε).app n (F.app n x) = f.app n ((p ε).app n x)
  lift_p : ∀ ε n, GlobularSet.LiftsBoundary (p ε) n
  lift_q : ∀ ε n, GlobularSet.LiftsBoundary (q ε) n

/-- **Transport of the lifting property along a path.** -/
theorem LiftsFrom.transport {f : X.Hom Y} (K : Paths f) {n : ℕ} (h : K.P.Cell n)
    (H : LiftsFrom f n ((K.p true).app n h)) : LiftsFrom f n ((K.p false).app n h) := by
  intro c hc y hs ht
  obtain ⟨h', hh, rfl⟩ := lift_parallel (K.lift_p false n) hc
  obtain ⟨g, gs, gt, hg⟩ := lift_between (K.lift_q false (n + 1)) (K.F.map_parallel hh)
    (hs.trans (K.comm false n h).symm) (ht.trans (K.comm false n h').symm)
  obtain ⟨x, xs, xt, hx⟩ := H _ ((K.p true).map_parallel hh) ((K.q true).app _ g)
    (((K.q true).source_app n g).symm.trans ((congrArg _ gs).trans (K.comm true n h)))
    (((K.q true).target_app n g).symm.trans ((congrArg _ gt).trans (K.comm true n h')))
  obtain ⟨z, zs, zt, hz⟩ := lift_between (K.lift_p true (n + 1)) hh xs xt
  have hj : Y.Joined (n + 1) ((K.q true).app _ (K.F.app _ z)) ((K.q true).app _ g) := by
    rw [K.comm, hz]
    exact hx
  obtain ⟨j, js, jt⟩ := hj
  obtain ⟨w, ws, wt, -⟩ := lift_between (K.lift_q true (n + 2))
    (show K.Q.Parallel (n + 1) (K.F.app _ z) g from
      ⟨((K.F.source_app n z).symm.trans (congrArg _ zs)).trans gs.symm,
        ((K.F.target_app n z).symm.trans (congrArg _ zt)).trans gt.symm⟩) js jt
  refine ⟨(K.p false).app _ z, ((K.p false).source_app n z).symm.trans (congrArg _ zs),
    ((K.p false).target_app n z).symm.trans (congrArg _ zt), ?_⟩
  have := (K.q false).map_joined ⟨w, ws, wt⟩
  rwa [K.comm, hg] at this

theorem exactBoundaryTest_of_liftsFrom (f : X.Hom Y)
    (h₀ : ∀ y : Y.Cell 0, ∃ x, Y.Joined 0 (f.app 0 x) y) (h : ∀ n a, LiftsFrom f n a) :
    GlobularSet.ExactBoundaryTest f := by
  intro n b y hy
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := h₀ y
    exact ⟨x, rfl, hx⟩
  | succ n =>
    have hy := congrArg Subtype.val hy
    obtain ⟨x, hs, ht, hx⟩ := h n b.val.1 b.val.2 b.property y
      (congrArg Prod.fst hy) (congrArg Prod.snd hy)
    exact ⟨x, Subtype.ext (Prod.ext hs ht), hx⟩

theorem liftsFrom_of_exactBoundaryTest {f : X.Hom Y} (hf : GlobularSet.ExactBoundaryTest f)
    (n : ℕ) (a : X.Cell n) : LiftsFrom f n a := by
  intro c hc y hs ht
  obtain ⟨x, h₁, h₂⟩ := hf (n + 1) ⟨(a, c), hc⟩ y (Subtype.ext (Prod.ext hs ht))
  have h₁ := congrArg Subtype.val h₁
  exact ⟨x, congrArg Prod.fst h₁, congrArg Prod.snd h₁, h₂⟩

/-- The lifting property descends along a map that is bijective in low dimensions. -/
theorem LiftsFrom.map {X' Y' : GlobularSet.{u}} {f : X.Hom Y} {f' : X'.Hom Y'} (g : X.Hom X')
    (h : Y.Hom Y') (sq : f.comp h = g.comp f') {n : ℕ}
    (hg : ∀ k, k ≤ n → Function.Bijective (g.app k))
    (hh : ∀ k, k ≤ n + 1 → Function.Bijective (h.app k)) {a : X.Cell n}
    (H : LiftsFrom f n a) : LiftsFrom f' n (g.app n a) := by
  have sq' : ∀ k x, h.app k (f.app k x) = f'.app k (g.app k x) := fun k x ↦
    congrFun (congrArg (fun l ↦ l.app k) sq) x
  intro c hc y hs ht
  obtain ⟨c, rfl⟩ := (hg n le_rfl).2 c
  obtain ⟨y, rfl⟩ := (hh (n + 1) le_rfl).2 y
  obtain ⟨x, xs, xt, hx⟩ := H c (g.reflects_parallel_of_low (fun k hk ↦ (hg k hk.le).1) hc) y
    ((hh n n.le_succ).1 ((h.source_app n y).trans (hs.trans (sq' n a).symm)))
    ((hh n n.le_succ).1 ((h.target_app n y).trans (ht.trans (sq' n c).symm)))
  refine ⟨g.app _ x, (g.source_app n x).symm.trans (congrArg _ xs),
    (g.target_app n x).symm.trans (congrArg _ xt), ?_⟩
  rw [← sq']
  exact h.map_joined hx

end Cells

/-! ## Paths of truncated models -/

section Models

variable {C : GlobularTheory.{0}} (hC : C.IsCoherator) (q : ℕ)

/-- The paths of a truncated model: lean-pool's cylinder of the theory, evaluated on it. -/
noncomputable def pathModel (A : CutoffModels C q) : C.Model :=
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  fullCylinder hC q 0 q.zero_le (expansionContraction_all hC q 1) A

/-- The endpoints of the paths. -/
noncomputable def pathEnd (A : CutoffModels C q) (ε : Bool) : pathModel hC q A ⟶ A.obj :=
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  fullCylinderEndpoint hC q 0 q.zero_le (expansionContraction_all hC q 1) A ε

theorem pathEnd_lifts (A : CutoffModels C q) (ε : Bool) (n : ℕ) :
    GlobularSet.LiftsBoundary (underlyingMap (pathEnd hC q A ε)) n :=
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  fullCylinderEndpoint_liftsBoundary hC q 0 q.zero_le (expansionContraction_all hC q 1) A ε n

theorem pathEnd_joint (A : CutoffModels C q) (k : ℕ) (t : (pathModel hC q A).underlying.Cell k)
    (u : Bool → A.obj.underlying.Cell (k + 1))
    (hu : ∀ ε, (underlyingMap (pathEnd hC q A ε)).app k t = A.obj.underlying.source k (u ε)) :
    ∃ l : (pathModel hC q A).underlying.Cell (k + 1),
      (pathModel hC q A).underlying.source k l = t ∧
      ∀ ε, (underlyingMap (pathEnd hC q A ε)).app (k + 1) l = u ε :=
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  fullCylinder_joint hC q 0 q.zero_le (expansionContraction_all hC q 1) A k k.zero_le t u hu

/-- The map on paths. -/
noncomputable def pathMap {A B : CutoffModels C q} (f : A ⟶ B) :
    pathModel hC q A ⟶ pathModel hC q B :=
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  let R := (cylinderRealization hC q 0 q.zero_le (expansionContraction_all hC q 1)).op
  show R ⋙ yoneda.obj A ⟶ R ⋙ yoneda.obj B from
    Functor.whiskerLeft _ (yoneda.map f)

theorem pathMap_end {A B : CutoffModels C q} (f : A ⟶ B) (ε : Bool) :
    pathMap hC q f ≫ pathEnd hC q B ε = pathEnd hC q A ε ≫ f.hom := by
  let := cutoff_hasColimits hC q
  let := cutoff_hasLimits hC q
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro a
  have h := (cutoffAdjunction hC q).homEquiv_naturality_right
    ((cylinderShapeEndpoint hC q 0 ε).app s.unop.shape ≫ a) f
  exact congrArg yonedaEquiv ((congrArg ((cutoffAdjunction hC q).homEquiv _ B)
    (Category.assoc ((cylinderShapeEndpoint hC q 0 ε).app s.unop.shape)
      (show (cylinderRealization hC q 0 q.zero_le (expansionContraction_all hC q 1)).obj s.unop ⟶ A
        from a) f)).symm.trans h)

/-- The path objects of a map of truncated models. -/
noncomputable def paths {A B : CutoffModels C q} (f : A ⟶ B) : Paths (underlyingMap f.hom) where
  P := (pathModel hC q A).underlying
  Q := (pathModel hC q B).underlying
  F := underlyingMap (pathMap hC q f)
  p ε := underlyingMap (pathEnd hC q A ε)
  q ε := underlyingMap (pathEnd hC q B ε)
  comm ε n x := congrFun (congrArg (fun g ↦ (underlyingMap g).app n) (pathMap_end hC q f ε)) x
  lift_p := pathEnd_lifts hC q A
  lift_q := pathEnd_lifts hC q B

/-- In a contractible truncated model, two pairs of parallel cells are the ends of a pair of
parallel paths. -/
theorem exists_paths (T : CutoffModels C q) (hT : T.obj.underlying.HasFillers) (n : ℕ)
    (a a' : Bool → T.obj.underlying.Cell n)
    (h : ∀ ε, T.obj.underlying.Parallel n (a ε) (a' ε)) :
    ∃ t t' : (pathModel hC q T).underlying.Cell n, (pathModel hC q T).underlying.Parallel n t t' ∧
      ∀ ε, (underlyingMap (pathEnd hC q T ε)).app n t = a ε ∧
        (underlyingMap (pathEnd hC q T ε)).app n t' = a' ε := by
  have hP : (pathModel hC q T).underlying.HasFillers := by
    intro n b
    obtain ⟨y, hy⟩ := hT n ((underlyingMap (pathEnd hC q T false)).boundaryMap n b)
    obtain ⟨x, hx, -⟩ := pathEnd_lifts hC q T false n b y hy
    exact ⟨x, hx⟩
  have key : ∀ (n : ℕ) (b : (pathModel hC q T).underlying.Boundary n)
      (a : Bool → T.obj.underlying.Cell n),
      (∀ ε, T.obj.underlying.boundary n (a ε) =
        (underlyingMap (pathEnd hC q T ε)).boundaryMap n b) →
      ∃ t, (pathModel hC q T).underlying.boundary n t = b ∧
        ∀ ε, (underlyingMap (pathEnd hC q T ε)).app n t = a ε := by
    intro n b a hb
    obtain ⟨t, rfl⟩ := hP n b
    have hj : ∀ ε, T.obj.underlying.Joined n ((underlyingMap (pathEnd hC q T ε)).app n t)
        (a ε) := fun ε ↦ hT.joined ((T.obj.underlying.parallel_iff_boundary_eq n _ _).2
      (((underlyingMap (pathEnd hC q T ε)).boundary_app n t).symm.trans (hb ε).symm))
    choose u us ut using hj
    obtain ⟨l, rfl, hl⟩ := pathEnd_joint hC q T n t u fun ε ↦ (us ε).symm
    refine ⟨(pathModel hC q T).underlying.target n l, ?_, fun ε ↦ ?_⟩
    · exact (((pathModel hC q T).underlying.parallel_iff_boundary_eq n _ _).1
        (GlobularSet.Joined.parallel ⟨l, rfl, rfl⟩)).symm
    · rw [GlobularSet.Hom.target_app, hl, ut]
  induction n with
  | zero =>
    obtain ⟨t, -, ht⟩ := key 0 PUnit.unit a fun _ ↦ rfl
    obtain ⟨t', -, ht'⟩ := key 0 PUnit.unit a' fun _ ↦ rfl
    exact ⟨t, t', trivial, fun ε ↦ ⟨ht ε, ht' ε⟩⟩
  | succ n ih =>
    obtain ⟨t, t', hp, ht⟩ := ih (fun ε ↦ T.obj.underlying.source n (a ε))
      (fun ε ↦ T.obj.underlying.target n (a ε))
      fun ε ↦ GlobularSet.Joined.parallel ⟨a ε, rfl, rfl⟩
    obtain ⟨u, hu, hu'⟩ := key (n + 1) ⟨(t, t'), hp⟩ a fun ε ↦
      Subtype.ext (Prod.ext (ht ε).1.symm (ht ε).2.symm)
    obtain ⟨v, hv, hv'⟩ := key (n + 1) ⟨(t, t'), hp⟩ a' fun ε ↦
      Subtype.ext (Prod.ext ((h ε).1.symm.trans (ht ε).1.symm) ((h ε).2.symm.trans (ht ε).2.symm))
    exact ⟨u, v, ((pathModel hC q T).underlying.parallel_iff_boundary_eq (n + 1) _ _).2
      (hu.trans hv.symm), fun ε ↦ ⟨hu' ε, hv' ε⟩⟩

include hC in
/-- The lifting property at a cell of `A` coming from a contractible truncated model `T` only
depends on the map from `T`. -/
theorem LiftsFrom.of_contractible {A B : CutoffModels C q} {f : A ⟶ B} {T : CutoffModels C q}
    (hT : T.obj.underlying.HasFillers) (g : T ⟶ A) {n : ℕ} (a a' : T.obj.underlying.Cell n)
    (H : LiftsFrom (underlyingMap f.hom) n ((underlyingMap g.hom).app n a')) :
    LiftsFrom (underlyingMap f.hom) n ((underlyingMap g.hom).app n a) := by
  obtain ⟨t, _, _, ht⟩ := exists_paths hC q T hT n (fun ε ↦ bif ε then a' else a)
    (fun ε ↦ bif ε then a' else a) fun ε ↦
      (T.obj.underlying.parallel_iff_boundary_eq n _ _).2 rfl
  have h : ∀ ε, (underlyingMap (pathEnd hC q A ε)).app n ((underlyingMap (pathMap hC q g)).app n t)
      = (underlyingMap g.hom).app n (bif ε then a' else a) := fun ε ↦
    ((paths hC q g).comm ε n t).trans (congrArg _ (ht ε).1)
  have := LiftsFrom.transport (paths hC q f) ((underlyingMap (pathMap hC q g)).app n t)
    ((h true).symm ▸ H)
  exact (h false) ▸ this

/-- The map from a truncated disk given by a cell. -/
theorem exists_cutoffCell (A : CutoffModels C q) {n : ℕ} (a : A.obj.underlying.Cell n) :
    ∃ (g : cutoffObject hC q (disk C n) ⟶ A)
      (e : (cutoffObject hC q (disk C n)).obj.underlying.Cell n),
      (underlyingMap g.hom).app n e = a := by
  let u : disk C n ⟶ A.obj := (cellEquiv A.obj n).symm a
  let g := (cutoffEquiv hC q (disk C n) A).symm u
  have hg : cutoffUnit hC q (disk C n) ≫ g.hom = u :=
    (cutoffEquiv hC q (disk C n) A).apply_symm_apply u
  refine ⟨g, (underlyingMap (cutoffUnit hC q (disk C n))).app n (cellEquiv _ n (𝟙 _)), ?_⟩
  refine (congrFun (congrArg (fun l ↦ (underlyingMap l).app n) hg) _).trans ?_
  refine (cellEquiv_comp n (𝟙 _) u).symm.trans ?_
  rw [Category.id_comp]
  exact Equiv.apply_symm_apply _ _

include hC in
/-- The lifting property at all cells follows from the lifting property at the iterated units of
some vertices, one at least in each component. -/
theorem liftsFrom_of_vertices {A B : CutoffModels C q} (f : A ⟶ B)
    (V : A.obj.underlying.Cell 0 → Prop) (hV : ∀ w, ∃ v, V v ∧ A.obj.underlying.Joined 0 w v)
    {n : ℕ} (H : ∀ v, V v → LiftsFrom (underlyingMap f.hom) n (A.obj.baseCell hC v n))
    (a : A.obj.underlying.Cell n) : LiftsFrom (underlyingMap f.hom) n a := by
  have hD : ∀ k, (cutoffObject hC q (disk C k)).obj.underlying.HasFillers := fun k ↦
    cutoff_freeShape_hasFillers C hC _ q
  have hw : ∀ w, LiftsFrom (underlyingMap f.hom) n (A.obj.baseCell hC w n) := by
    intro w
    obtain ⟨v, hv, j, js, jt⟩ := hV w
    obtain ⟨g, e, rfl⟩ := exists_cutoffCell hC q A j
    have hs : (underlyingMap g.hom).app 0 _ = w := ((underlyingMap g.hom).source_app 0 e).trans js
    have ht : (underlyingMap g.hom).app 0 _ = v := ((underlyingMap g.hom).target_app 0 e).trans jt
    rw [← hs, ← map_baseCell]
    refine LiftsFrom.of_contractible hC q (hD 1) g _
      ((cutoffObject hC q (disk C 1)).obj.baseCell hC
        ((cutoffObject hC q (disk C 1)).obj.underlying.target 0 e) n) ?_
    rw [map_baseCell, ht]
    exact H v hv
  obtain ⟨g, e, rfl⟩ := exists_cutoffCell hC q A a
  obtain ⟨w, -⟩ := hD n 0 PUnit.unit
  refine LiftsFrom.of_contractible hC q (hD n) g _
    ((cutoffObject hC q (disk C n)).obj.baseCell hC w n) ?_
  rw [map_baseCell]
  exact hw _

end Models

/-! ## Weak equivalences and the exact boundary test -/

section Weak

variable {C : GlobularTheory.{0}} (hC : C.IsCoherator) {X Y Z : C.Model}

include hC in
/-- **Reduction to vertices**: a map of models that is onto on components and has the lifting
property at the iterated units of vertices in all components passes the exact boundary test. -/
theorem exactBoundaryTest_of_vertices (f : X ⟶ Y)
    (h₀ : ∀ y : Y.underlying.Cell 0, ∃ x, Y.underlying.Joined 0 ((underlyingMap f).app 0 x) y)
    (V : X.underlying.Cell 0 → Prop) (hV : ∀ w, ∃ v, V v ∧ X.underlying.Joined 0 w v)
    (H : ∀ v, V v → ∀ n, LiftsFrom (underlyingMap f) n (X.baseCell hC v n)) :
    GlobularSet.ExactBoundaryTest (underlyingMap f) := by
  refine exactBoundaryTest_of_liftsFrom _ h₀ fun n a c hc y hs ht ↦ ?_
  let q := n + 2
  let F := (cutoffFunctor hC q).map f
  let ηX := underlyingMap (cutoffUnit hC q X)
  let ηY := underlyingMap (cutoffUnit hC q Y)
  have hX : ∀ k, k ≤ q → Function.Bijective (ηX.app k) := cutoffUnit_low_bijective hC q X
  have hY : ∀ k, k ≤ q → Function.Bijective (ηY.app k) := cutoffUnit_low_bijective hC q Y
  have sq : (underlyingMap f).comp ηY = ηX.comp (underlyingMap F.hom) :=
    congrArg underlyingMap ((cutoffAdjunction hC q).unit.naturality f)
  have sq' : ∀ k x, ηY.app k ((underlyingMap f).app k x) =
      (underlyingMap F.hom).app k (ηX.app k x) := fun k x ↦
    congrFun (congrArg (fun l ↦ l.app k) sq) x
  have key := liftsFrom_of_vertices hC q F (fun w ↦ ∃ v, V v ∧ ηX.app 0 v = w) (fun w ↦ by
      obtain ⟨w, rfl⟩ := (hX 0 (by omega)).2 w
      obtain ⟨v, hv, hj⟩ := hV w
      exact ⟨_, ⟨v, hv, rfl⟩, ηX.map_joined hj⟩) (n := n) (by
      rintro _ ⟨v, hv, rfl⟩
      have := LiftsFrom.map ηX ηY sq (fun k hk ↦ hX k (by omega)) (fun k hk ↦ hY k (by omega))
        (H v hv n)
      rwa [map_baseCell] at this) (ηX.app n a)
  obtain ⟨x, xs, xt, z, zs, zt⟩ := key (ηX.app n c) (ηX.map_parallel hc) (ηY.app _ y)
    ((ηY.source_app n y).symm.trans ((congrArg _ hs).trans (sq' n a)))
    ((ηY.target_app n y).symm.trans ((congrArg _ ht).trans (sq' n c)))
  obtain ⟨x, rfl⟩ := (hX (n + 1) (by omega)).2 x
  obtain ⟨z, rfl⟩ := (hY (n + 2) le_rfl).2 z
  refine ⟨x, (hX n (by omega)).1 ((ηX.source_app n x).trans xs),
    (hX n (by omega)).1 ((ηX.target_app n x).trans xt), z, ?_, ?_⟩
  · exact (hY (n + 1) (by omega)).1 ((ηY.source_app _ z).trans (zs.trans (sq' _ x).symm))
  · exact (hY (n + 1) (by omega)).1 ((ηY.target_app _ z).trans zt)

theorem liftsFrom_of_weakEquivalence (f : X ⟶ Y) (hf : WeakEquivalence hC f)
    (w : X.underlying.Cell 0) (n : ℕ) :
    LiftsFrom (underlyingMap f) n (X.baseCell hC w n) := by
  intro c hc y hs ht
  have hb := map_baseCell f hC w
  -- a cell from the base point to `c`
  have hx : X.underlying.Joined n (X.baseCell hC w n) c := by
    cases n with
    | zero =>
      apply (X.components_eq_iff hC _ _).1
      apply hf.1.1
      exact Quot.sound ⟨y, hs, ht⟩
    | succ n =>
      let l : X.Loops hC w n := ⟨X.baseCell hC w (n + 1), X.unitCell_source hC n _,
        X.unitCell_target hC n _⟩
      let l' : X.Loops hC w n := ⟨c, hc.1.symm.trans l.property.1, hc.2.symm.trans l.property.2⟩
      refine (X.loops_joined_equivalence hC w n).eqvGen_iff.1
        (Quot.eqvGen_exact ((hf.2 w n).1 (a₁ := Quot.mk _ l) (a₂ := Quot.mk _ l') ?_))
      exact Quot.sound ⟨y, hs, ht⟩
  obtain ⟨x₀, xs, xt⟩ := hx
  let F := CellGroupoid.map (hC := hC) (n := n) f
  let A : CellGroupoid X hC n := ⟨X.baseCell hC w n⟩
  let B : CellGroupoid X hC n := ⟨c⟩
  let e₀ : A ⟶ B := CellGroupoid.ofEdge ⟨x₀, xs, xt⟩
  let e : F.obj A ⟶ F.obj B := CellGroupoid.ofEdge ⟨y, hs, ht⟩
  obtain ⟨m, hm⟩ : ∃ m : A ⟶ A, F.map m = e ≫ inv (F.map e₀) := by
    generalize e ≫ inv (F.map e₀) = l
    induction l using Quotient.inductionOn with
    | h l =>
      obtain ⟨m, hm⟩ := (hf.2 w n).2 (Quot.mk _ ⟨l.val, l.property.1.trans (hb n),
        l.property.2.trans (hb n)⟩)
      induction m using Quot.inductionOn with
      | h m =>
        refine ⟨CellGroupoid.ofEdge ⟨m.val, m.property.1, m.property.2⟩, ?_⟩
        exact Quotient.sound ((Y.loops_joined_equivalence hC _ n).eqvGen_iff.1
          (Quot.eqvGen_exact hm))
  have hq : F.map (m ≫ e₀) = e := by
    rw [F.map_comp, hm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  generalize m ≫ e₀ = r at hq
  induction r using Quotient.inductionOn with
  | h r => exact ⟨r.val, r.property.1, r.property.2, (CellGroupoid.ofEdge_eq_iff _ _).1 hq⟩

/-- **Weak equivalences are the maps with the exact boundary test** (Theorem 3.2 of
hexagon:2612.06611, after Ara). -/
theorem weakEquivalence_iff_exactBoundaryTest (f : X ⟶ Y) :
    WeakEquivalence hC f ↔ GlobularSet.ExactBoundaryTest (underlyingMap f) := by
  refine ⟨fun hf ↦ ?_, weakEquivalence_of_exactBoundaryTest hC f⟩
  refine exactBoundaryTest_of_vertices hC f (fun y ↦ ?_) (fun _ ↦ True)
    (fun w ↦ ⟨w, trivial, X.joined_refl hC 0 w⟩) fun v _ ↦ liftsFrom_of_weakEquivalence hC f hf v
  obtain ⟨x, hx⟩ := hf.1.2 (Quot.mk _ y)
  induction x using Quot.inductionOn with
  | h x => exact ⟨x, (Y.components_eq_iff hC _ _).1 hx⟩

include hC in
/-- The exact boundary test is stable under composition. -/
theorem ExactBoundaryTest.comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : GlobularSet.ExactBoundaryTest (underlyingMap f))
    (hg : GlobularSet.ExactBoundaryTest (underlyingMap g)) :
    GlobularSet.ExactBoundaryTest (underlyingMap (f ≫ g)) := by
  intro n b z hz
  obtain ⟨y, hy, hj⟩ := hg n ((underlyingMap f).boundaryMap n b) z
    (hz.trans (GlobularSet.Hom.boundaryMap_comp (underlyingMap f) (underlyingMap g) n b))
  obtain ⟨x, hx, hj'⟩ := hf n b y hy
  exact ⟨x, hx, Z.joined_trans hC ((underlyingMap g).map_joined hj') hj⟩

/-- Two out of three, on the left. -/
theorem ExactBoundaryTest.of_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : GlobularSet.ExactBoundaryTest (underlyingMap g))
    (hfg : GlobularSet.ExactBoundaryTest (underlyingMap (f ≫ g))) :
    GlobularSet.ExactBoundaryTest (underlyingMap f) := by
  intro n b y hy
  obtain ⟨x, hx, hj⟩ := hfg n b ((underlyingMap g).app n y)
    (((underlyingMap g).boundary_app n y).symm.trans ((congrArg _ hy).trans
      (GlobularSet.Hom.boundaryMap_comp (underlyingMap f) (underlyingMap g) n b).symm))
  refine ⟨x, hx, hg.reflects_joined ?_ hj⟩
  exact (Y.underlying.parallel_iff_boundary_eq n _ _).2
    (((underlyingMap f).boundary_app n x).symm.trans ((congrArg _ hx).trans hy.symm))

include hC in
/-- Two out of three, on the right. -/
theorem ExactBoundaryTest.of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : GlobularSet.ExactBoundaryTest (underlyingMap f))
    (hfg : GlobularSet.ExactBoundaryTest (underlyingMap (f ≫ g))) :
    GlobularSet.ExactBoundaryTest (underlyingMap g) := by
  refine exactBoundaryTest_of_vertices hC g (fun z ↦ ?_)
    (fun w ↦ ∃ v, (underlyingMap f).app 0 v = w) (fun w ↦ ?_) ?_
  · obtain ⟨x, -, hx⟩ := hfg 0 PUnit.unit z rfl
    exact ⟨(underlyingMap f).app 0 x, hx⟩
  · obtain ⟨x, -, hx⟩ := hf 0 PUnit.unit w rfl
    exact ⟨_, ⟨x, rfl⟩, Y.joined_symm hC hx⟩
  · rintro _ ⟨v, rfl⟩ n
    rw [← map_baseCell]
    generalize X.baseCell hC v n = a
    intro c hc z hs ht
    obtain ⟨c₀, h₀, e, es, et⟩ := hf n (X.underlying.boundary n a) c
      (((Y.underlying.parallel_iff_boundary_eq n _ _).1 hc).symm.trans
        ((underlyingMap f).boundary_app n a).symm)
    let F := CellGroupoid.map (hC := hC) (n := n) g
    let A : CellGroupoid Y hC n := ⟨(underlyingMap f).app n a⟩
    let B : CellGroupoid Y hC n := ⟨(underlyingMap f).app n c₀⟩
    let D : CellGroupoid Y hC n := ⟨c⟩
    let e₀ : B ⟶ D := CellGroupoid.ofEdge ⟨e, es, et⟩
    let z₀ : F.obj A ⟶ F.obj D := CellGroupoid.ofEdge ⟨z, hs, ht⟩
    obtain ⟨m, hm⟩ : ∃ m : A ⟶ B, F.map m = z₀ ≫ inv (F.map e₀) := by
      generalize z₀ ≫ inv (F.map e₀) = l
      induction l using Quotient.inductionOn with
      | h l =>
        obtain ⟨x, xs, xt, hx⟩ := liftsFrom_of_exactBoundaryTest hfg n a c₀
          ((X.underlying.parallel_iff_boundary_eq n _ _).2 h₀.symm) l.val
          l.property.1 l.property.2
        exact ⟨CellGroupoid.ofEdge ⟨(underlyingMap f).app _ x,
          ((underlyingMap f).source_app n x).symm.trans (congrArg _ xs),
          ((underlyingMap f).target_app n x).symm.trans (congrArg _ xt)⟩, Quotient.sound hx⟩
    have hq : F.map (m ≫ e₀) = z₀ := by
      rw [F.map_comp, hm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    generalize m ≫ e₀ = r at hq
    induction r using Quotient.inductionOn with
    | h r => exact ⟨r.val, r.property.1, r.property.2, (CellGroupoid.ofEdge_eq_iff _ _).1 hq⟩

end Weak

end Literature.PursuingStacks.Coherators
