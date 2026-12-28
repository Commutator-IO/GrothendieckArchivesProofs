/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sheaves on the objects of a site form a stack

For a site `(C, J)` and a category `A` with limits, `X ↦ Sh(C/X, A)` is a stack
(`pseudofunctorOver_isStack`), with Mathlib's `Pseudofunctor.IsStack`: morphisms of sheaves glue
and every descent datum along a covering sieve is effective. For `A` the category of sets these
are the sheaves, for `A` the category of groups the sheaves of groups. This gives two of the
examples of URU5jgTvjhU-27167.

A descent datum along a covering sieve `R` is glued to a sheaf on the category of the arrows of
`R` (`gl`, `gl_isSheaf`), a dense subsite of `C/S`, and the comparison lemma concludes.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:32:47 (18 May 1973)
-/

@[expose] public section

universe v' v u' u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Stack

noncomputable section

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type u') [Category.{v'} A]

variable {J A} {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  (D : (J.pseudofunctorOver A).DescentData f)

lemma mapComp_hom_app {Y Y' Z : C} (g : Y' ⟶ Y) (a : Y ⟶ Z) (M : Sheaf (J.over Z) A) (h)
    (T : Over Y') :
    (((J.pseudofunctorOver A).mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc h).hom.toNatTrans.app
      M).hom.app (op T) = M.obj.map (Over.homMk (𝟙 _) (by simp) :
        (Over.map a).obj ((Over.map g).obj T) ⟶ (Over.map (g ≫ a)).obj T).op := by
  refine (congrArg (fun k => ((Iso.hom k).toNatTrans.app M).hom.app (op T))
    (Pseudofunctor.mapComp'_eq_mapComp (J.pseudofunctorOver A) a.op.toLoc g.op.toLoc)).trans ?_
  refine (GrothendieckTopology.overMapPullbackComp_inv_app_hom_app J A g a M (op T)).trans ?_
  refine congrArg (fun k => M.obj.map (Quiver.Hom.op k)) ?_
  ext
  rfl

lemma mapComp_inv_app {Y Y' Z : C} (g : Y' ⟶ Y) (a : Y ⟶ Z) (M : Sheaf (J.over Z) A) (h)
    (T : Over Y') :
    (((J.pseudofunctorOver A).mapComp' a.op.toLoc g.op.toLoc (g ≫ a).op.toLoc h).inv.toNatTrans.app
      M).hom.app (op T) = M.obj.map (Over.homMk (𝟙 _) (by simp) :
        (Over.map (g ≫ a)).obj T ⟶ (Over.map a).obj ((Over.map g).obj T)).op := by
  refine (congrArg (fun k => ((Iso.inv k).toNatTrans.app M).hom.app (op T))
    (Pseudofunctor.mapComp'_eq_mapComp (J.pseudofunctorOver A) a.op.toLoc g.op.toLoc)).trans ?_
  refine (GrothendieckTopology.overMapPullbackComp_hom_app_hom_app J A g a M (op T)).trans ?_
  refine congrArg (fun k => M.obj.map (Quiver.Hom.op k)) ?_
  ext
  rfl

/-- The sheaves of a descent datum. -/
def sh (i : ι) : Sheaf (J.over (X i)) A := D.obj i

/-- The sections. -/
abbrev sec (i : ι) {Y : C} (g : Y ⟶ X i) : A := (sh D i).obj.obj (op (Over.mk g))

/-- The gluing morphism. -/
def raw {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q)
    (hb : b ≫ f j = q) : (Over.map a).op ⋙ (sh D i).obj ⟶ (Over.map b).op ⋙ (sh D j).obj :=
  (D.hom q a b ha hb).hom

lemma raw_pull {Y Y' : C} (g : Y' ⟶ Y) (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (ha' : (g ≫ a) ≫ f i = g ≫ q)
    (hb' : (g ≫ b) ≫ f j = g ≫ q) (T : Over Y') :
    (raw D (g ≫ q) (g ≫ a) (g ≫ b) ha' hb').app (op T) =
      (sh D i).obj.map (Over.homMk (𝟙 _) (by simp) :
        (Over.map a).obj ((Over.map g).obj T) ⟶ (Over.map (g ≫ a)).obj T).op ≫
        (raw D q a b ha hb).app (op ((Over.map g).obj T)) ≫
        (sh D j).obj.map (Over.homMk (𝟙 _) (by simp) :
          (Over.map (g ≫ b)).obj T ⟶ (Over.map b).obj ((Over.map g).obj T)).op := by
  have h := D.pullHom_hom g q (g ≫ q) rfl a b ha hb (g ≫ a) (g ≫ b) rfl rfl
  have h2 := congrArg (fun k => k.hom.app (op T)) h
  refine h2.symm.trans ?_
  refine congrArg₂ (· ≫ ·) (mapComp_hom_app g a (sh D i) _ T) ?_
  exact congrArg₂ (· ≫ ·) rfl (mapComp_inv_app g b (sh D j) _ T)

/-- The isomorphism `(𝟙 ≫ a) ⟶ a` over `X`. -/
def ofId {Y Z : C} (a : Y ⟶ Z) : (Over.map a).obj (Over.mk (𝟙 Y)) ⟶ Over.mk a :=
  Over.homMk (𝟙 Y) (by simp)

/-- The isomorphism `a ⟶ (𝟙 ≫ a)` over `X`. -/
def toId {Y Z : C} (a : Y ⟶ Z) : Over.mk a ⟶ (Over.map a).obj (Over.mk (𝟙 Y)) :=
  Over.homMk (𝟙 Y) (by simp)

/-- The gluing isomorphism on the sections, for `a : Y ⟶ X i` and `b : Y ⟶ X j` over `S`. -/
def tr {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) :
    sec D i a ⟶ sec D j b :=
  (sh D i).obj.map (ofId a).op ≫ (raw D (a ≫ f i) a b rfl h.symm).app (op (Over.mk (𝟙 Y))) ≫
    (sh D j).obj.map (toId b).op

lemma raw_app {Y : C} (q : Y ⟶ S) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (T : Over Y) :
    (raw D q a b ha hb).app (op T) = tr D (T.hom ≫ a) (T.hom ≫ b) (by
      rw [Category.assoc, Category.assoc, ha, hb]) := by
  subst ha
  have h1 := raw_pull D T.hom (a ≫ f i) a b rfl hb (Category.assoc _ _ _) (by
    rw [Category.assoc, hb]) (Over.mk (𝟙 T.left))
  let u : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ⟶ T := Over.homMk (𝟙 _) (by simp)
  let u' : T ⟶ (Over.map T.hom).obj (Over.mk (𝟙 T.left)) := Over.homMk (𝟙 _) (by simp)
  have huu : u' ≫ u = 𝟙 T := by ext; simp [u, u']
  have h2 := (raw D (a ≫ f i) a b rfl hb).naturality u.op
  have h3 : (raw D (a ≫ f i) a b rfl hb).app (op T) =
      (sh D i).obj.map ((Over.map a).map u).op ≫
        (raw D (a ≫ f i) a b rfl hb).app (op ((Over.map T.hom).obj (Over.mk (𝟙 T.left)))) ≫
          (sh D j).obj.map ((Over.map b).map u').op := by
    rw [← Category.assoc]
    refine Eq.trans ?_ (congrArg (· ≫ _) h2.symm)
    change _ = (_ ≫ (sh D j).obj.map ((Over.map b).map u).op) ≫ _
    rw [Category.assoc, ← Functor.map_comp, ← op_comp, ← Functor.map_comp, huu]
    simp
  have key : ∀ (q' : T.left ⟶ S) (hq : q' = (T.hom ≫ a) ≫ f i) (h1' h2'),
      raw D q' (T.hom ≫ a) (T.hom ≫ b) h1' h2' =
        raw D ((T.hom ≫ a) ≫ f i) (T.hom ≫ a) (T.hom ≫ b) rfl (h2'.trans hq) := by
    rintro _ rfl _ _
    rfl
  rw [h3, tr, ← key _ (Category.assoc _ _ _).symm (Category.assoc _ _ _) (by
    rw [Category.assoc, hb]), h1]
  simp only [← Category.assoc, ← Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp, ← op_comp]
  congr 2
  · congr 2
    ext
    simp [u, ofId]
  · congr 3
    ext
    simp [u', toId]

lemma toId_ofId {Y Z : C} (a : Y ⟶ Z) : toId a ≫ ofId a = 𝟙 _ := by
  ext
  simp [toId, ofId]

lemma ofId_toId {Y Z : C} (a : Y ⟶ Z) : ofId a ≫ toId a = 𝟙 _ := by
  ext
  simp [toId, ofId]

lemma tr_self {Y : C} {i : ι} (a : Y ⟶ X i) : tr D a a rfl = 𝟙 _ := by
  have h : raw D (a ≫ f i) a a rfl rfl = 𝟙 _ := congrArg (·.hom) (D.hom_self (a ≫ f i) a rfl)
  rw [tr, h, NatTrans.id_app]
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  rw [← Functor.map_comp, ← op_comp, toId_ofId, op_id, CategoryTheory.Functor.map_id]

lemma tr_trans {Y : C} {i j k : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X k)
    (h : a ≫ f i = b ≫ f j) (h' : b ≫ f j = c ≫ f k) :
    tr D a b h ≫ tr D b c h' = tr D a c (h.trans h') := by
  have key : ∀ (q : Y ⟶ S) (hq : q = b ≫ f j) (h1 h2), raw D (b ≫ f j) b c rfl h'.symm =
      raw D q b c h1 h2 := by
    rintro _ rfl _ _
    rfl
  have h1 : raw D (a ≫ f i) a b rfl h.symm ≫ raw D (a ≫ f i) b c h.symm (h.trans h').symm =
      raw D (a ≫ f i) a c rfl (h.trans h').symm :=
    congrArg (·.hom) (D.hom_comp (a ≫ f i) a b c rfl h.symm (h.trans h').symm)
  rw [tr, tr, tr, key _ h h.symm (h.trans h').symm, ← h1, NatTrans.comp_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← op_comp, ofId_toId, op_id]
  exact congrArg (_ ≫ _ ≫ ·) ((congrArg (· ≫ _) ((sh D j).obj.map_id _)).trans
    (Category.id_comp _))

/-- The restriction of the sections. -/
def res {i : ι} {Y Y' : C} (g : Y' ⟶ Y) (a : Y ⟶ X i) (a' : Y' ⟶ X i) (h : g ≫ a = a') :
    sec D i a ⟶ sec D i a' := (sh D i).obj.map (Over.homMk g h : Over.mk a' ⟶ Over.mk a).op

lemma res_id {i : ι} {Y : C} (a : Y ⟶ X i) (h) : res D (𝟙 Y) a a h = 𝟙 _ :=
  (congrArg (fun k => (sh D i).obj.map (Quiver.Hom.op k)) (by ext; rfl)).trans
    ((sh D i).obj.map_id (op (Over.mk a)))

@[reassoc]
lemma res_comp {i : ι} {Y Y' Y'' : C} (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') (a : Y ⟶ X i) (a' : Y' ⟶ X i)
    (a'' : Y'' ⟶ X i) (h : g ≫ a = a') (h' : g' ≫ a' = a'') :
    res D g a a' h ≫ res D g' a' a'' h' =
      res D (g' ≫ g) a a'' (by rw [Category.assoc, h, h']) := by
  rw [res, res, res, ← Functor.map_comp, ← op_comp]
  congr 2

@[reassoc]
lemma res_tr {Y Y' : C} (g : Y' ⟶ Y) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (h : a ≫ f i = b ≫ f j) (a' : Y' ⟶ X i) (b' : Y' ⟶ X j) (ha : g ≫ a = a') (hb : g ≫ b = b')
    (h' : a' ≫ f i = b' ≫ f j) :
    res D g a a' ha ≫ tr D a' b' h' = tr D a b h ≫ res D g b b' hb := by
  subst ha hb
  let u : Over.mk g ⟶ Over.mk (𝟙 Y) := Over.homMk g
  have h1 := (raw D (a ≫ f i) a b rfl h.symm).naturality u.op
  have h2 := raw_app D (a ≫ f i) a b rfl h.symm (Over.mk g)
  have h3 : (raw D (a ≫ f i) a b rfl h.symm).app (op (Over.mk (𝟙 Y))) =
      (sh D i).obj.map (toId a).op ≫ tr D a b h ≫ (sh D j).obj.map (ofId b).op := by
    rw [tr]
    simp only [Category.assoc]
    rw [← Functor.map_comp, ← op_comp, ofId_toId, ← Functor.map_comp_assoc, ← op_comp, ofId_toId]
    simp
  rw [h2, h3] at h1
  have h4 : res D g a (g ≫ a) rfl = (sh D i).obj.map (ofId a).op ≫
      (sh D i).obj.map ((Over.map a).map u).op := by
    rw [res, ← Functor.map_comp, ← op_comp]
    congr 2
    ext
    simp [u, ofId]
  have h5 : res D g b (g ≫ b) rfl = (sh D j).obj.map (ofId b).op ≫
      (sh D j).obj.map ((Over.map b).map u).op := by
    rw [res, ← Functor.map_comp, ← op_comp]
    congr 2
    ext
    simp [u, ofId]
  rw [h4, h5, Category.assoc]
  refine (congrArg (_ ≫ ·) h1).trans ?_
  change _ ≫ (_ ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, ← op_comp, toId_ofId]
  simp

variable {D} in
/-- The morphisms of sheaves underlying a morphism of descent data. -/
def homSh {D' : (J.pseudofunctorOver A).DescentData f} (φ : D ⟶ D') (i : ι) : sh D i ⟶ sh D' i :=
  φ.hom i

variable {D} in
/-- A morphism of descent data commutes with the gluing isomorphisms. -/
lemma tr_hom {D' : (J.pseudofunctorOver A).DescentData f} (φ : D ⟶ D') {Y : C} {i j : ι}
    (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j) :
    (homSh φ i).hom.app (op (Over.mk a)) ≫ tr D' a b h =
      tr D a b h ≫ (homSh φ j).hom.app (op (Over.mk b)) := by
  have h1 := congrArg (fun k => k.hom.app (op (Over.mk (𝟙 Y)))) (φ.comm (a ≫ f i) a b rfl h.symm)
  have h2 : (homSh φ i).hom.app (op ((Over.map a).obj (Over.mk (𝟙 Y)))) ≫
      (raw D' (a ≫ f i) a b rfl h.symm).app (op (Over.mk (𝟙 Y))) =
    (raw D (a ≫ f i) a b rfl h.symm).app (op (Over.mk (𝟙 Y))) ≫
      (homSh φ j).hom.app (op ((Over.map b).obj (Over.mk (𝟙 Y)))) := h1
  have h3 := (homSh φ i).hom.naturality (ofId a).op
  have h4 := (homSh φ j).hom.naturality (toId b).op
  rw [tr, tr, ← Category.assoc, ← h3, Category.assoc, reassoc_of% h2, Category.assoc,
    Category.assoc, h4]

/-- Conversely, morphisms commuting with the gluing isomorphisms define a morphism of descent
data. -/
def homOfTr {D' : (J.pseudofunctorOver A).DescentData f} (φ : ∀ i, sh D i ⟶ sh D' i)
    (hφ : ∀ {Y : C} {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : a ≫ f i = b ≫ f j),
      (φ i).hom.app (op (Over.mk a)) ≫ tr D' a b h =
        tr D a b h ≫ (φ j).hom.app (op (Over.mk b))) : D ⟶ D' where
  hom i := φ i
  comm Y q i j a b ha hb := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨T⟩ => ?_))
    have h1 := hφ (T.hom ≫ a) (T.hom ≫ b) (by rw [Category.assoc, Category.assoc, ha, hb])
    rw [← raw_app D' q a b ha hb T, ← raw_app D q a b ha hb T] at h1
    exact h1

/-! ## The glued sheaf on the arrows of a covering sieve -/

section Glue

variable (R : Sieve S)

/-- The category of the arrows of a sieve. -/
abbrev Arr := R.arrows.category

/-- The arrows of the sieve, as a family. -/
abbrev arr (i : Arr R) : i.obj.left ⟶ S := i.obj.hom

variable {R}

/-- The morphism of `C` underlying a morphism of arrows. -/
def lft {i j : Arr R} (m : i ⟶ j) : i.obj.left ⟶ j.obj.left := m.hom.left

lemma lft_w {i j : Arr R} (m : i ⟶ j) : lft m ≫ j.obj.hom = i.obj.hom := Over.w m.hom

lemma lft_id (i : Arr R) : lft (𝟙 i) = 𝟙 _ := rfl

lemma lft_comp {i j k : Arr R} (m : i ⟶ j) (n : j ⟶ k) : lft (m ≫ n) = lft m ≫ lft n := rfl

variable (D : (J.pseudofunctorOver A).DescentData (arr R))

/-- The presheaf `i ↦ D_i(id)` on the arrows of the sieve. -/
def gl : (Arr R)ᵒᵖ ⥤ A where
  obj i := sec D i.unop (𝟙 i.unop.obj.left)
  map {i j} m := res D (lft m.unop) (𝟙 _) (lft m.unop) (Category.comp_id _) ≫
    tr D (lft m.unop) (𝟙 _) ((lft_w m.unop).trans (Category.id_comp _).symm)
  map_id i := by
    refine (congrArg₂ (· ≫ ·) (res_id D _ _) (tr_self D _)).trans (Category.id_comp _)
  map_comp {i j k} m n := by
    have h1 := res_tr D (lft n.unop) (lft m.unop) (𝟙 _)
      ((lft_w m.unop).trans (Category.id_comp _).symm) (lft n.unop ≫ lft m.unop) (lft n.unop) rfl
      (Category.comp_id _) (by rw [Category.assoc, lft_w])
    rw [Category.assoc, ← reassoc_of% h1, tr_trans, res_comp_assoc]
    rfl

/-- The comparison `D_i(g) ≅ gl(g ≫ i)`. -/
lemma gl_map {i j : Arr R} (m : i ⟶ j) :
    (gl D).map m.op = res D (lft m) (𝟙 _) (lft m) (Category.comp_id _) ≫
      tr D (lft m) (𝟙 _) ((lft_w m).trans (Category.id_comp _).symm) := rfl

/-- The arrow `g ≫ i`. -/
def cp (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) : Arr R :=
  ⟨Over.mk (g ≫ i.obj.hom), R.downward_closed i.property g⟩

/-- The morphism `g ≫ i ⟶ i`. -/
def cpTo (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) : cp i g ⟶ i :=
  ObjectProperty.homMk (Over.homMk g rfl)

lemma isCoverDense (hR : R ∈ J S) :
    (ObjectProperty.ι _ : Arr R ⥤ Over S).IsCoverDense (J.over S) where
  is_cover U := by
    refine J.superset_covering (S := R.pullback U.hom) (fun Z g hg => ?_) (J.pullback_stable _ hR)
    rw [Sieve.overEquiv_iff]
    exact ⟨⟨(⟨Over.mk (g ≫ U.hom), hg⟩ : Arr R), 𝟙 _, Over.homMk g rfl, Category.id_comp _⟩⟩

variable (R J) in
/-- The topology on the category of the arrows of a covering sieve. -/
abbrev arrTop : GrothendieckTopology (Arr R) :=
  (ObjectProperty.ι _ : Arr R ⥤ Over S).inducedTopology (J.over S)

/-- A covering sieve of `i`, as a sieve on the source of `i`. -/
def srcSieve {i : Arr R} (T : Sieve i) : Sieve i.obj.left where
  arrows _ g := T (cpTo i g)
  downward_closed {Y Z} g hg g' := by
    let k : cp i (g' ≫ g) ⟶ cp i g := ObjectProperty.homMk (Over.homMk g' (by
      change g' ≫ g ≫ i.obj.hom = (g' ≫ g) ≫ i.obj.hom
      rw [Category.assoc]))
    exact T.downward_closed hg k

lemma srcSieve_mem (hR : R ∈ J S) {i : Arr R} (T : Sieve i) (hT : T ∈ arrTop J R i) :
    srcSieve T ∈ J i.obj.left := by
  have := isCoverDense hR
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, GrothendieckTopology.mem_over_iff] at hT
  refine J.superset_covering (fun Z g hg => ?_) hT
  rw [Sieve.overEquiv_iff] at hg
  obtain ⟨i', m, k, hm, hk⟩ := hg
  let k' : cp i g ⟶ i' := ObjectProperty.homMk k
  have h : cpTo i g = k' ≫ m := ObjectProperty.hom_ext _ hk
  change T (cpTo i g)
  rw [h]
  exact T.downward_closed hm k'

lemma cp_tr (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) :
    (𝟙 (cp i g).obj.left) ≫ arr R (cp i g) = g ≫ arr R i := Category.id_comp _

/-- The morphism of `C` `k`, as a morphism of arrows. -/
def cpMap (i : Arr R) {Z Z' : C} (g : Z ⟶ i.obj.left) (k : Z' ⟶ Z) (g' : Z' ⟶ i.obj.left)
    (hk : k ≫ g = g') : cp i g' ⟶ cp i g :=
  ObjectProperty.homMk (Over.homMk k (by
    change k ≫ g ≫ i.obj.hom = g' ≫ i.obj.hom
    rw [← hk, Category.assoc]))

/-- The isomorphism `i' ⟶ m ≫ i`. -/
def toCp {i' i : Arr R} (m : i' ⟶ i) : i' ⟶ cp i (lft m) :=
  ObjectProperty.homMk (Over.homMk (𝟙 _) ((Category.id_comp _).trans (lft_w m)))

/-- The inverse of `toCp`. -/
def fromCp {i' i : Arr R} (m : i' ⟶ i) : cp i (lft m) ⟶ i' :=
  ObjectProperty.homMk (Over.homMk (𝟙 _) ((Category.id_comp _).trans (lft_w m).symm))

lemma fromCp_comp {i' i : Arr R} (m : i' ⟶ i) : fromCp m ≫ m = cpTo i (lft m) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Category.id_comp _))

lemma toCp_comp {i' i : Arr R} (m : i' ⟶ i) : toCp m ≫ cpTo i (lft m) = m :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Category.id_comp _))

/-- The isomorphism `gl(g ≫ i) ⟶ D_i(g)`. -/
def glTr (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) : (gl D).obj (op (cp i g)) ⟶ sec D i g :=
  tr D (i := cp i g) (j := i) (𝟙 Z) g (cp_tr i g)

/-- The inverse of `glTr`. -/
def trGl (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) : sec D i g ⟶ (gl D).obj (op (cp i g)) :=
  tr D (i := i) (j := cp i g) g (𝟙 Z) (cp_tr i g).symm

@[reassoc]
lemma glTr_trGl (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) : glTr D i g ≫ trGl D i g = 𝟙 _ :=
  (tr_trans D (i := cp i g) (j := i) (k := cp i g) _ _ _ _ _).trans (tr_self D (i := cp i g) _)

@[reassoc]
lemma trGl_glTr (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) : trGl D i g ≫ glTr D i g = 𝟙 _ :=
  (tr_trans D (i := i) (j := cp i g) (k := i) _ _ _ _ _).trans (tr_self D _)

lemma glTr_res (i : Arr R) {Z Z' : C} (g : Z ⟶ i.obj.left) (k : Z' ⟶ Z) (g' : Z' ⟶ i.obj.left)
    (hk : k ≫ g = g') :
    glTr D i g ≫ res D k g g' hk = (gl D).map (cpMap i g k g' hk).op ≫ glTr D i g' := by
  have h1 := res_tr D k (i := cp i g) (j := i) (𝟙 Z) g (cp_tr i g) k g' (Category.comp_id _) hk
    ((Category.assoc k g _).symm.trans (congrArg (· ≫ i.obj.hom) hk))
  refine h1.symm.trans ?_
  have h2 : (gl D).map (cpMap i g k g' hk).op =
    res D (i := cp i g) k (𝟙 Z) k (Category.comp_id _) ≫
      tr D (i := cp i g) (j := cp i g') k (𝟙 Z') (lft_w (cpMap i g k g' hk) |>.trans
        (Category.id_comp _).symm) := rfl
  rw [h2]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (tr_trans D (i := cp i g) (j := cp i g') (k := i) _ _ _ _ _).symm

lemma gl_map_cpTo (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) :
    (gl D).map (cpTo i g).op ≫ glTr D i g = res D g (𝟙 _) g (Category.comp_id _) := by
  have h2 : (gl D).map (cpTo i g).op = res D g (𝟙 _) g (Category.comp_id _) ≫ trGl D i g := rfl
  rw [h2]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (trGl_glTr D i g)).trans
    (Category.comp_id _))

lemma cancel_glTr (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) {E : A}
    {a b : E ⟶ (gl D).obj (op (cp i g))} (h : a ≫ glTr D i g = b ≫ glTr D i g) : a = b := by
  have h1 := congrArg (· ≫ trGl D i g) h
  simpa only [Category.assoc, glTr_trGl, Category.comp_id] using h1

lemma res_iff (i : Arr R) {Z : C} (g : Z ⟶ i.obj.left) {E : A}
    (e : E ⟶ sec D i (𝟙 i.obj.left)) (x : E ⟶ (gl D).obj (op (cp i g))) :
    e ≫ res D g (𝟙 _) g (Category.comp_id _) = x ≫ glTr D i g ↔
      CategoryStruct.comp (Y := (gl D).obj (op i)) e ((gl D).map (cpTo i g).op) = x := by
  rw [← gl_map_cpTo]
  refine ⟨fun h => cancel_glTr D i g ((Category.assoc _ _ _).trans h), fun h => ?_⟩
  subst h
  exact (Category.assoc _ _ _).symm

lemma gl_isSheaf (hR : R ∈ J S) : Presheaf.IsSheaf (arrTop J R) (gl D) := by
  intro E i T hT x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  let T' : Sieve (Over.mk (𝟙 i.obj.left)) := (Sieve.overEquiv _).symm (srcSieve T)
  have hT' : T' ∈ J.over i.obj.left (Over.mk (𝟙 _)) :=
    J.overEquiv_symm_mem_over _ _ (srcSieve_mem hR T hT)
  -- the sections of `D_i` attached to the family
  let x' : ∀ {i' : Arr R} (m : i' ⟶ i), T m → (E ⟶ (gl D).obj (op i')) := fun m hm => x m hm
  have hx' : ∀ {i' i'' : Arr R} (m : i' ⟶ i) (n : i'' ⟶ i') (l : i'' ⟶ i) (hl : n ≫ m = l)
      (hm : T m) (hl' : T l), x' l hl' = x' m hm ≫ (gl D).map n.op := by
    rintro i' i'' m n _ rfl hm hl'
    exact hx m n hm
  let y : ∀ {Z : C} (g : Z ⟶ i.obj.left), T (cpTo i g) → (E ⟶ sec D i g) := fun {Z} g hg =>
    x' (cpTo i g) hg ≫ glTr D i g
  have hy : ∀ {Z Z' : C} (g : Z ⟶ i.obj.left) (k : Z' ⟶ Z) (g' : Z' ⟶ i.obj.left) (hk : k ≫ g = g')
      (hg : T (cpTo i g)) (hg'), y g hg ≫ res D k g g' hk = y g' hg' := by
    intro Z Z' g k g' hk hg hg'
    change (_ ≫ _) ≫ _ = _ ≫ _
    rw [Category.assoc, glTr_res, ← Category.assoc, hx' (cpTo i g) (cpMap i g k g' hk) (cpTo i g')
      (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hk)) hg hg']
  have hmem : ∀ {U : Over i.obj.left} (m : U ⟶ Over.mk (𝟙 _)), T' m → T (cpTo i U.hom) := by
    intro U m hm
    have h1 : m.left = U.hom := (Category.comp_id _).symm.trans (Over.w m)
    have h2 := (Sieve.overEquiv_symm_iff _ _).1 hm
    rw [h1] at h2
    exact h2
  let z : Presieve.FamilyOfElements ((sh D i).obj ⋙ coyoneda.obj (op E)) T'.arrows :=
    fun U m hm => y U.hom (hmem m hm)
  have hz : z.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro U V m k hm
    exact (hy U.hom k.left V.hom (Over.w k) _ _).symm
  obtain ⟨e, he, hu⟩ := (sh D i).property E T' hT' z hz
  have hval : ∀ {Z : C} (g : Z ⟶ i.obj.left) (hg : T (cpTo i g)),
      T' (Over.homMk g (Category.comp_id _) : Over.mk g ⟶ Over.mk (𝟙 _)) := fun g hg =>
    (Sieve.overEquiv_symm_iff _ _).2 hg
  refine ⟨e, fun i' m hm => ?_, fun e' he' => hu e' fun U m hm => ?_⟩
  · have hc : T (cpTo i (lft m)) := by
      rw [← fromCp_comp]
      exact T.downward_closed hm _
    let e₀ : E ⟶ (gl D).obj (op i) := e
    have h2 : e₀ ≫ (gl D).map (cpTo i (lft m)).op = x' (cpTo i (lft m)) hc :=
      (res_iff D i (lft m) e _).1 (he _ (hval (lft m) hc))
    have h3 : (gl D).map m.op = (gl D).map (cpTo i (lft m)).op ≫ (gl D).map (toCp m).op := by
      rw [← Functor.map_comp, ← op_comp, toCp_comp]
    change e₀ ≫ (gl D).map m.op = x' m hm
    rw [h3, reassoc_of% h2]
    exact (hx' (cpTo i (lft m)) (toCp m) m (toCp_comp m) hc hm).symm
  · have h2 := (res_iff D i U.hom e' (x' (cpTo i U.hom) (hmem m hm))).2 (he' _ (hmem m hm))
    have h3 : m = Over.homMk U.hom (Category.comp_id _) :=
      Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w m))
    subst h3
    exact h2

variable (R J A) in
/-- The functor from descent data to sheaves on the arrows of the sieve. -/
def glF (hR : R ∈ J S) : (J.pseudofunctorOver A).DescentData (arr R) ⥤ Sheaf (arrTop J R) A where
  obj D := ⟨gl D, gl_isSheaf D hR⟩
  map {D D'} φ := ⟨{
    app i := (homSh φ i.unop).hom.app (op (Over.mk (𝟙 i.unop.obj.left)))
    naturality i j m := by
      have h1 := (homSh φ i.unop).hom.naturality
        (Over.homMk (lft m.unop) (Category.comp_id _) : Over.mk (lft m.unop) ⟶ Over.mk (𝟙 _)).op
      have h2 := tr_hom φ (lft m.unop) (𝟙 _)
        ((lft_w m.unop).trans (Category.id_comp _).symm)
      change (res D _ _ _ _ ≫ tr D _ _ _) ≫ _ = _ ≫ res D' _ _ _ _ ≫ tr D' _ _ _
      rw [Category.assoc, ← h2, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) h1 }⟩
  map_id D := rfl
  map_comp φ ψ := rfl

/-- The components of the morphism of descent data attached to a morphism of glued sheaves. -/
def back {D D' : (J.pseudofunctorOver A).DescentData (arr R)} (ψ : gl D ⟶ gl D') (i : Arr R) :
    sh D i ⟶ sh D' i := ⟨{
  app U := trGl D i U.unop.hom ≫ ψ.app (op (cp i U.unop.hom)) ≫ glTr D' i U.unop.hom
  naturality U V m := by
    have h1 := glTr_res D i U.unop.hom m.unop.left V.unop.hom (Over.w m.unop)
    have h2 := glTr_res D' i U.unop.hom m.unop.left V.unop.hom (Over.w m.unop)
    have h3 := ψ.naturality (cpMap i U.unop.hom m.unop.left V.unop.hom (Over.w m.unop)).op
    have h4 : res D m.unop.left U.unop.hom V.unop.hom (Over.w m.unop) ≫ trGl D i V.unop.hom =
        trGl D i U.unop.hom ≫
          (gl D).map (cpMap i U.unop.hom m.unop.left V.unop.hom (Over.w m.unop)).op := by
      have h5 := congrArg (fun k => trGl D i U.unop.hom ≫ k ≫ trGl D i V.unop.hom) h1
      simpa only [Category.assoc, glTr_trGl, Category.comp_id, trGl_glTr_assoc] using h5
    change res D m.unop.left U.unop.hom V.unop.hom (Over.w m.unop) ≫ _ =
      _ ≫ res D' m.unop.left U.unop.hom V.unop.hom (Over.w m.unop)
    rw [reassoc_of% h4, reassoc_of% h3, Category.assoc, Category.assoc, h2] }⟩

lemma homSh_eq {D D' : (J.pseudofunctorOver A).DescentData (arr R)} (φ : D ⟶ D') (i : Arr R)
    {Z : C} (g : Z ⟶ i.obj.left) : (homSh φ i).hom.app (op (Over.mk g)) =
      trGl D i g ≫ (homSh φ (cp i g)).hom.app (op (Over.mk (𝟙 Z))) ≫ glTr D' i g := by
  have h1 := tr_hom φ (i := cp i g) (j := i) (𝟙 Z) g (cp_tr i g)
  have h2 := congrArg (trGl D i g ≫ ·) h1
  refine Eq.trans ?_ h2.symm
  exact ((congrArg (· ≫ _) (trGl_glTr D i g)).trans (Category.id_comp _)).symm.trans
    (Category.assoc _ _ _)

/-- The isomorphism between two arrows of the sieve with the same composite. -/
def swap {i j : Arr R} {Z : C} (a : Z ⟶ i.obj.left) (b : Z ⟶ j.obj.left)
    (h : a ≫ arr R i = b ≫ arr R j) : cp j b ⟶ cp i a :=
  ObjectProperty.homMk (Over.homMk (𝟙 Z) ((Category.id_comp _).trans h))

lemma gl_map_swap {i j : Arr R} {Z : C} (a : Z ⟶ i.obj.left) (b : Z ⟶ j.obj.left)
    (h : a ≫ arr R i = b ≫ arr R j) :
    (gl D).map (swap a b h).op ≫ glTr D j b = glTr D i a ≫ tr D a b h := by
  have h1 : (gl D).map (swap a b h).op = tr D (i := cp i a) (j := cp j b) (𝟙 Z) (𝟙 Z)
      ((cp_tr i a).trans (h.trans (cp_tr j b).symm)) :=
    (congrArg (· ≫ tr D (i := cp i a) (j := cp j b) (𝟙 Z) (𝟙 Z)
      ((cp_tr i a).trans (h.trans (cp_tr j b).symm))) (res_id D (i := cp i a) (𝟙 Z) _)).trans
      (Category.id_comp _)
  rw [h1]
  exact (tr_trans D (i := cp i a) (j := cp j b) (k := j) _ _ _ _ _).trans
    (tr_trans D (i := cp i a) (j := i) (k := j) _ _ _ _ _).symm

lemma back_tr {D D' : (J.pseudofunctorOver A).DescentData (arr R)} (ψ : gl D ⟶ gl D') {Z : C}
    {i j : Arr R} (a : Z ⟶ i.obj.left) (b : Z ⟶ j.obj.left) (h : a ≫ arr R i = b ≫ arr R j) :
    (back ψ i).hom.app (op (Over.mk a)) ≫ tr D' a b h =
      tr D a b h ≫ (back ψ j).hom.app (op (Over.mk b)) := by
  change (trGl D i a ≫ ψ.app (op (cp i a)) ≫ glTr D' i a) ≫ _ =
    _ ≫ trGl D j b ≫ ψ.app (op (cp j b)) ≫ glTr D' j b
  have h1 := gl_map_swap D a b h
  have h2 := gl_map_swap D' a b h
  have h3 := ψ.naturality (swap a b h).op
  have h4 : tr D a b h ≫ trGl D j b = trGl D i a ≫ (gl D).map (swap a b h).op := by
    have h5 := congrArg (fun k => trGl D i a ≫ k ≫ trGl D j b) h1
    simpa only [Category.assoc, glTr_trGl, Category.comp_id, trGl_glTr_assoc] using h5.symm
  rw [reassoc_of% h4, reassoc_of% h3, Category.assoc, Category.assoc, h2]

/-- The functor `glF` is fully faithful. -/
def glFFullyFaithful (hR : R ∈ J S) : (glF J A R hR).FullyFaithful where
  preimage {D D'} ψ := homOfTr D (fun i => back ψ.hom i) (fun a b h => back_tr ψ.hom a b h)
  map_preimage {D D'} ψ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨i⟩ => ?_))
    change trGl D i (𝟙 _) ≫ ψ.hom.app (op (cp i (𝟙 _))) ≫ glTr D' i (𝟙 _) = ψ.hom.app (op i)
    have h1 : ∀ D : (J.pseudofunctorOver A).DescentData (arr R),
        (gl D).map (cpTo i (𝟙 _)).op ≫ glTr D i (𝟙 _) = 𝟙 _ := fun D =>
      (gl_map_cpTo D i (𝟙 _)).trans (res_id D (𝟙 i.obj.left) _)
    have h2 : trGl D i (𝟙 _) = (gl D).map (cpTo i (𝟙 _)).op := by
      refine cancel_glTr D i (𝟙 _) ((trGl_glTr D i _).trans (h1 D).symm)
    have h3 := ψ.hom.naturality (cpTo i (𝟙 _)).op
    refine (congrArg (· ≫ _) h2).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans
      ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (h1 D')).trans (Category.comp_id _)
  preimage_map {D D'} φ := by
    refine Pseudofunctor.DescentData.hom_ext fun i => ?_
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨U⟩ => ?_))
    exact (homSh_eq φ i U.hom).symm

variable (M : Sheaf (J.over S) A)

/-- The descent datum of a sheaf on `S`. -/
abbrev dd : (J.pseudofunctorOver A).DescentData (arr R) :=
  ((J.pseudofunctorOver A).toDescentData (arr R)).obj M

/-- The morphism of `C/S` given by an identity of `C`. -/
def ide {Y : C} {p q : Y ⟶ S} (h : p = q) : Over.mk p ⟶ Over.mk q :=
  Over.homMk (𝟙 Y) ((Category.id_comp _).trans h.symm)

lemma raw_dd {i j : Arr R} {Y : C} (q : Y ⟶ S) (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left)
    (ha : a ≫ arr R i = q) (hb : b ≫ arr R j = q) (T : Over Y) :
    (raw (dd M) q a b ha hb).app (op T) = M.obj.map (Over.homMk (𝟙 _) (by
        have h1 : (T.hom ≫ b) ≫ arr R j = (T.hom ≫ a) ≫ arr R i := by
          rw [Category.assoc, Category.assoc, ha, hb]
        exact (Category.id_comp _).trans h1.symm) :
      (Over.map (arr R j)).obj ((Over.map b).obj T) ⟶
        (Over.map (arr R i)).obj ((Over.map a).obj T)).op := by
  subst ha
  have h1 : ∀ (q : Y ⟶ S) (hb : b ≫ arr R j = q) (h),
      (((J.pseudofunctorOver A).mapComp' (arr R j).op.toLoc b.op.toLoc q.op.toLoc
        h).hom.toNatTrans.app M).hom.app (op T) = M.obj.map (Over.homMk (𝟙 _) (by
          subst hb; simp) : (Over.map (arr R j)).obj ((Over.map b).obj T) ⟶
            (Over.map q).obj T).op := by
    rintro _ rfl h
    exact mapComp_hom_app b (arr R j) M _ T
  refine (congrArg₂ (· ≫ ·) (mapComp_inv_app a (arr R i) M _ T) (h1 _ hb _)).trans ?_
  refine (M.obj.map_comp _ _).symm.trans (congrArg M.obj.map (congrArg Quiver.Hom.op ?_))
  exact Over.OverMorphism.ext (Category.id_comp _)

lemma tr_dd {i j : Arr R} {Y : C} (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left)
    (h : a ≫ arr R i = b ≫ arr R j) : tr (dd M) a b h = M.obj.map (ide h.symm).op := by
  have h1 := raw_dd M (a ≫ arr R i) a b rfl h.symm (Over.mk (𝟙 Y))
  refine (congrArg (fun k => _ ≫ k ≫ _) h1).trans ?_
  refine (congrArg (_ ≫ ·) (M.obj.map_comp _ _).symm).trans ?_
  refine (M.obj.map_comp _ _).symm.trans (congrArg M.obj.map (congrArg Quiver.Hom.op ?_))
  refine Over.OverMorphism.ext ?_
  change (𝟙 Y ≫ 𝟙 Y) ≫ 𝟙 Y = 𝟙 Y
  simp

lemma res_dd {i : Arr R} {Y Y' : C} (g : Y' ⟶ Y) (a : Y ⟶ i.obj.left) (a' : Y' ⟶ i.obj.left)
    (h : g ≫ a = a') : res (dd M) g a a' h =
      M.obj.map (Over.homMk g (by
        change g ≫ a ≫ _ = a' ≫ _
        rw [← h, Category.assoc]) : Over.mk (a' ≫ arr R i) ⟶ Over.mk (a ≫ arr R i)).op := rfl

/-- The identification `gl(M)(i) = M(i)`. -/
def compApp (i : Arr R) : (gl (dd M)).obj (op i) ≅ M.obj.obj (op i.obj) :=
  M.obj.mapIso (Iso.op (Over.isoMk (Iso.refl _) (by simp) :
    i.obj ≅ Over.mk (𝟙 i.obj.left ≫ arr R i)))

/-- Restricting a sheaf to the arrows of the sieve is the glued sheaf of its descent datum. -/
def compIso (hR : R ∈ J S) : (J.pseudofunctorOver A).toDescentData (arr R) ⋙ glF J A R hR ≅
    (haveI := isCoverDense hR; (ObjectProperty.ι _ : Arr R ⥤ Over S).sheafPushforwardContinuous A
      (arrTop J R) (J.over S)) := by
  haveI := isCoverDense hR
  refine NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun i => compApp M i.unop) ?_)) ?_
  · intro i j m
    change (res (dd M) _ _ _ _ ≫ tr (dd M) _ _ _) ≫ _ = _
    refine (congrArg (· ≫ _) ((congrArg₂ (· ≫ ·) (res_dd M _ _ _ _) (tr_dd M _ _ _)).trans
      (M.obj.map_comp _ _).symm)).trans ?_
    refine (M.obj.map_comp _ _).symm.trans (Eq.trans ?_ (M.obj.map_comp _ _))
    refine congrArg M.obj.map (congrArg Quiver.Hom.op (Over.OverMorphism.ext ?_))
    change 𝟙 _ ≫ 𝟙 _ ≫ lft m.unop = lft m.unop ≫ 𝟙 _
    simp
  · intro M M' φ
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨i⟩ => ?_))
    exact (φ.hom.naturality _).symm

end Glue

variable (J A) in
/-- For a covering sieve, a sheaf on `S` is the same thing as a descent datum of sheaves on the
arrows of the sieve. -/
theorem toDescentData_isEquivalence [HasLimitsOfSize.{v, max u v} A] {S : C} (R : Sieve S)
    (hR : R ∈ J S) : ((J.pseudofunctorOver A).toDescentData (arr R)).IsEquivalence := by
  have := isCoverDense hR
  have h0 (U : (Over S)ᵒᵖ) : HasLimitsOfShape
      (StructuredArrow U (ObjectProperty.ι _ : Arr R ⥤ Over S).op) A := inferInstance
  have hd : (ObjectProperty.ι _ : Arr R ⥤ Over S).IsDenseSubsite (arrTop J R) (J.over S) :=
    inferInstance
  have h0' : ((ObjectProperty.ι _ : Arr R ⥤ Over S).sheafPushforwardContinuous A
      (arrTop J R) (J.over S)).IsEquivalence :=
    (Functor.IsDenseSubsite.sheafEquiv (arrTop J R) (J.over S)
      (ObjectProperty.ι _ : Arr R ⥤ Over S) A).isEquivalence_inverse
  have h1 : ((J.pseudofunctorOver A).toDescentData (arr R) ⋙ glF J A R hR).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (compIso hR).symm h0'
  have h2 : (glF J A R hR).Full := (glFFullyFaithful hR).full
  have h3 : (glF J A R hR).Faithful := (glFFullyFaithful hR).faithful
  have h4 : (glF J A R hR).EssSurj := ⟨fun Y => ⟨_, ⟨((J.pseudofunctorOver
    A).toDescentData (arr R) ⋙ glF J A R hR).objObjPreimageIso Y⟩⟩⟩
  have h5 : (glF J A R hR).IsEquivalence := { }
  exact Functor.isEquivalence_of_comp_right _ (glF J A R hR)

variable (J A) in
/-- The sheaves with values in a category with limits, on the objects of a site, form a stack. -/
theorem pseudofunctorOver_isStack [HasLimitsOfSize.{v, max u v} A] :
    (J.pseudofunctorOver A).IsStack J :=
  .of_isStackFor fun _ R hR =>
    (Pseudofunctor.isStackFor_iff _ _).2 (toDescentData_isEquivalence J A R hR)

end

end Buffalo.Topos.Stack
