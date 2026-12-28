/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.LocallyIsomorphic
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Grothendieck.Attr

/-!
# Buffalo, topos theory: locally free modules of rank `n` and torsors under `GL_n`

Let `O` be a sheaf of commutative rings on a site `(C, J)`. The sheaves of `O|_X`-modules, for `X`
in `C`, form a stack (`modules_isStack`). The automorphisms of `O^n` are the invertible matrices, so
the equivalence `locallyIsoEquivTorsors` identifies the locally free `O|_S`-modules of rank `n`,
with their isomorphisms, with the torsors under `GL_n(O)` on `C/S`. For a ringed space `X`, one
takes the site of its open sets and `S = X`.

## Main results

* `ModStr`: the structures of `O|_X`-module on a sheaf of sets on `C/X`; `modDisp`: the fibred
  category of the sheaves of modules; `modules_isStack`: it is a stack;
* `autFree`: the automorphisms of `O^n` are the matrices of `GL_n(O)`;
* `locallyFreeEquivTorsors`: the equivalence.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-! ## The sheaves of modules -/

/-- The structure of an `O|_X`-module on a sheaf of sets `M` on `C/X`: an addition, a zero and a
multiplication by the sections of `O`, compatible with the restrictions, with the axioms of
modules. -/
@[ext]
structure ModStr (O : Sheaf J CommRingCat.{w}) {X : C} (M : Sheaf (J.over X) (Type w)) where
  /-- The zero section. -/
  zero : ∀ U : Over X, M.obj.obj (op U)
  /-- The addition. -/
  add : ∀ U : Over X, M.obj.obj (op U) → M.obj.obj (op U) → M.obj.obj (op U)
  /-- The multiplication by the sections of `O`. -/
  smul : ∀ U : Over X, O.obj.obj (op U.left) → M.obj.obj (op U) → M.obj.obj (op U)
  add_assoc : ∀ U x y z, add U (add U x y) z = add U x (add U y z)
  zero_add : ∀ U x, add U (zero U) x = x
  add_comm : ∀ U x y, add U x y = add U y x
  one_smul : ∀ U x, smul U 1 x = x
  mul_smul : ∀ U a b x, smul U (a * b) x = smul U a (smul U b x)
  smul_add : ∀ U a x y, smul U a (add U x y) = add U (smul U a x) (smul U a y)
  add_smul : ∀ U a b x, smul U (a + b) x = add U (smul U a x) (smul U b x)
  zero_smul : ∀ U x, smul U 0 x = zero U
  res_add : ∀ {U V : Over X} (m : V ⟶ U) (x y : M.obj.obj (op U)),
    M.obj.map m.op (add U x y) = add V (M.obj.map m.op x) (M.obj.map m.op y)
  res_smul : ∀ {U V : Over X} (m : V ⟶ U) (a : O.obj.obj (op U.left)) (x : M.obj.obj (op U)),
    M.obj.map m.op (smul U a x) = smul V (O.obj.map m.left.op a) (M.obj.map m.op x)

namespace ModStr

variable {O : Sheaf J CommRingCat.{w}} {X : C} {M N P : Sheaf (J.over X) (Type w)}

lemma smul_zero (s : ModStr O M) (U a) : s.smul U a (s.zero U) = s.zero U := by
  rw [← s.zero_smul U (s.zero U), ← s.mul_smul, mul_zero]

lemma neg_add (s : ModStr O M) (U x) : s.add U (s.smul U (-1) x) x = s.zero U := by
  have h := s.add_smul U (-1) 1 x
  rw [s.one_smul, neg_add_cancel, s.zero_smul] at h
  exact h.symm

/-- The sections of a sheaf of modules form a commutative group. -/
abbrev addCommGroup (s : ModStr O M) (U : Over X) : AddCommGroup (M.obj.obj (op U)) :=
  { zero := s.zero U
    add := s.add U
    neg := s.smul U (-1)
    add_assoc := s.add_assoc U
    zero_add := s.zero_add U
    add_zero := fun x => (s.add_comm U x _).trans (s.zero_add U x)
    add_comm := s.add_comm U
    neg_add_cancel := s.neg_add U
    nsmul := letI : Zero (M.obj.obj (op U)) := ⟨s.zero U⟩
      letI : Add (M.obj.obj (op U)) := ⟨s.add U⟩
      nsmulRec
    zsmul := letI : Zero (M.obj.obj (op U)) := ⟨s.zero U⟩
      letI : Add (M.obj.obj (op U)) := ⟨s.add U⟩
      letI : Neg (M.obj.obj (op U)) := ⟨s.smul U (-1)⟩
      zsmulRec }

/-- The sections of a sheaf of modules on `U` form a module over `O(U)`. -/
abbrev toModule (s : ModStr O M) (U : Over X) :
    letI := s.addCommGroup U
    Module (O.obj.obj (op U.left)) (M.obj.obj (op U)) :=
  letI := s.addCommGroup U
  { smul := s.smul U
    one_smul := s.one_smul U
    mul_smul := s.mul_smul U
    smul_zero := s.smul_zero U
    smul_add := s.smul_add U
    add_smul := s.add_smul U
    zero_smul := s.zero_smul U }

/-- The linear morphisms of sheaves. -/
structure Linear (s : ModStr O M) (t : ModStr O N) (φ : M ⟶ N) : Prop where
  add : ∀ (U : Over X) (x y : M.obj.obj (op U)),
    φ.hom.app (op U) (s.add U x y) = t.add U (φ.hom.app (op U) x) (φ.hom.app (op U) y)
  smul : ∀ (U : Over X) (a : O.obj.obj (op U.left)) (x : M.obj.obj (op U)),
    φ.hom.app (op U) (s.smul U a x) = t.smul U a (φ.hom.app (op U) x)

lemma Linear.zero {s : ModStr O M} {t : ModStr O N} {φ : M ⟶ N} (h : s.Linear t φ) (U : Over X) :
    φ.hom.app (op U) (s.zero U) = t.zero U := by
  rw [← s.zero_smul U (s.zero U), h.smul, t.zero_smul]

lemma Linear.comp {s : ModStr O M} {t : ModStr O N} {r : ModStr O P} {φ : M ⟶ N} {ψ : N ⟶ P}
    (h : s.Linear t φ) (h' : t.Linear r ψ) : s.Linear r (φ ≫ ψ) where
  add U x y := (congrArg (fun y => ψ.hom.app (op U) y) (h.add U x y)).trans (h'.add U _ _)
  smul U a x := (congrArg (fun y => ψ.hom.app (op U) y) (h.smul U a x)).trans (h'.smul U a _)

/-- The restriction of a module along `f : Y ⟶ X`. -/
def pull {Y : C} (f : Y ⟶ X) (s : ModStr O M) :
    ModStr O ((J.overMapPullback (Type w) f).obj M) where
  zero U := s.zero ((Over.map f).obj U)
  add U := s.add ((Over.map f).obj U)
  smul U := s.smul ((Over.map f).obj U)
  add_assoc U := s.add_assoc ((Over.map f).obj U)
  zero_add U := s.zero_add ((Over.map f).obj U)
  add_comm U := s.add_comm ((Over.map f).obj U)
  one_smul U := s.one_smul ((Over.map f).obj U)
  mul_smul U := s.mul_smul ((Over.map f).obj U)
  smul_add U := s.smul_add ((Over.map f).obj U)
  add_smul U := s.add_smul ((Over.map f).obj U)
  zero_smul U := s.zero_smul ((Over.map f).obj U)
  res_add m := s.res_add ((Over.map f).map m)
  res_smul m := s.res_smul ((Over.map f).map m)

/-- The operation `(a, x, y) ↦ a x + y`, which determines the structure. -/
def lin (s : ModStr O M) (U : Over X) (a : O.obj.obj (op U.left)) (x y : M.obj.obj (op U)) :
    M.obj.obj (op U) := s.add U (s.smul U a x) y

lemma lin_one (s : ModStr O M) (U : Over X) (x y : M.obj.obj (op U)) :
    s.lin U 1 x y = s.add U x y := by rw [lin, s.one_smul]

lemma lin_zero (s : ModStr O M) (U : Over X) (a : O.obj.obj (op U.left)) (x : M.obj.obj (op U)) :
    s.lin U a x (s.zero U) = s.smul U a x := by rw [lin, s.add_comm, s.zero_add]

lemma lin_neg_one (s : ModStr O M) (U : Over X) (x : M.obj.obj (op U)) :
    s.lin U (-1) x x = s.zero U := s.neg_add U x

lemma res_lin (s : ModStr O M) {U V : Over X} (m : V ⟶ U) (a : O.obj.obj (op U.left))
    (x y : M.obj.obj (op U)) : M.obj.map m.op (s.lin U a x y) =
      s.lin V (O.obj.map m.left.op a) (M.obj.map m.op x) (M.obj.map m.op y) := by
  rw [lin, s.res_add, s.res_smul, lin]

lemma Linear.lin {s : ModStr O M} {t : ModStr O N} {φ : M ⟶ N} (h : s.Linear t φ) (U : Over X)
    (a : O.obj.obj (op U.left)) (x y : M.obj.obj (op U)) : φ.hom.app (op U) (s.lin U a x y) =
      t.lin U a (φ.hom.app (op U) x) (φ.hom.app (op U) y) := by
  rw [ModStr.lin, h.add, h.smul, ModStr.lin]

lemma Linear.of_lin {s : ModStr O M} {t : ModStr O N} {φ : M ⟶ N}
    (h : ∀ (U : Over X) (a : O.obj.obj (op U.left)) (x y : M.obj.obj (op U)),
      φ.hom.app (op U) (s.lin U a x y) = t.lin U a (φ.hom.app (op U) x) (φ.hom.app (op U) y)) :
    s.Linear t φ where
  add U x y := by rw [← s.lin_one, h, t.lin_one]
  smul U a x := by
    have h0 : φ.hom.app (op U) (s.zero U) = t.zero U := by
      rw [← s.lin_neg_one U (s.zero U), h, t.lin_neg_one]
    rw [← s.lin_zero, h, h0, t.lin_zero]

lemma lin_id (s : ModStr O M) {Z : C} {p q : Z ⟶ X} (m : Over.mk p ⟶ Over.mk q)
    (hm : m.left = 𝟙 Z) (a : O.obj.obj (op Z)) (x y : M.obj.obj (op (Over.mk q))) :
    M.obj.map m.op (s.lin (Over.mk q) a x y) =
      s.lin (Over.mk p) a (M.obj.map m.op x) (M.obj.map m.op y) := by
  rw [s.res_lin, hm]
  change s.lin (Over.mk p) (O.obj.map (𝟙 (op Z)) a) _ _ = _
  rw [O.obj.map_id]
  rfl

lemma linear_of_map (s : ModStr O M) {Z : C} {p q : Z ⟶ X} (m : Over.mk p ⟶ Over.mk q)
    (hm : m.left = 𝟙 Z) (a : O.obj.obj (op Z))
    (φ : M.obj.obj (op (Over.mk q)) ⟶ M.obj.obj (op (Over.mk p))) (hφ : φ = M.obj.map m.op)
    (x y : M.obj.obj (op (Over.mk q))) :
    φ (s.lin (Over.mk q) a x y) = s.lin (Over.mk p) a (φ x) (φ y) := by
  subst hφ
  exact s.lin_id m hm a x y

end ModStr

/-- The sheaves of modules over the restrictions of `O`, as sheaves with structure. -/
def modDisp (O : Sheaf J CommRingCat.{w}) : Disp.{max u v w} (J.pseudofunctorOver (Type w)) where
  Str {X} M := ModStr O (X := X.as.unop) (M : Sheaf (J.over X.as.unop) (Type w))
  Hom s t φ := ModStr.Linear s t φ
  id_hom _ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  comp_hom h h' := ModStr.Linear.comp h h'
  pull {_ _} f {_} s := ModStr.pull f.as.unop s
  pull_hom f _ _ _ _ _ h := ⟨fun U => h.add ((Over.map f.as.unop).obj U),
    fun U => h.smul ((Over.map f.as.unop).obj U)⟩
  mapId_hom s := ModStr.Linear.of_lin fun U a x y =>
    ModStr.linear_of_map s _ rfl a _ (ps_mapId_hom _ U) x y
  mapId_inv s := ModStr.Linear.of_lin fun U a x y =>
    ModStr.linear_of_map s _ rfl a _ (ps_mapId_inv _ U) x y
  mapComp_hom f g _ s := ModStr.Linear.of_lin fun U a x y =>
    ModStr.linear_of_map s _ rfl a _ (ps_mapComp_hom f g _ U) x y
  mapComp_inv f g _ s := ModStr.Linear.of_lin fun U a x y =>
    ModStr.linear_of_map s _ rfl a _ (ps_mapComp_inv f g _ U) x y

/-! ## The sheaves of modules form a stack -/

section IsLocal

variable {O : Sheaf J CommRingCat.{w}}

lemma ModStr.transport {X : C} {M N : Sheaf (J.over X) (Type w)} (e : M ≅ N) (t : ModStr O N) :
    ∃ s : ModStr O M, s.Linear t e.hom ∧ t.Linear s e.inv := by
  have h1 : ∀ (U : Over X) (x : M.obj.obj (op U)),
      e.inv.hom.app (op U) (e.hom.hom.app (op U) x) = x := fun U x =>
    ConcreteCategory.congr_hom (congrArg (fun k : M ⟶ M => k.hom.app (op U)) e.hom_inv_id) x
  have h2 : ∀ (U : Over X) (x : N.obj.obj (op U)),
      e.hom.hom.app (op U) (e.inv.hom.app (op U) x) = x := fun U x =>
    ConcreteCategory.congr_hom (congrArg (fun k : N ⟶ N => k.hom.app (op U)) e.inv_hom_id) x
  refine ⟨{
    zero U := e.inv.hom.app (op U) (t.zero U)
    add U x y := e.inv.hom.app (op U) (t.add U (e.hom.hom.app (op U) x) (e.hom.hom.app (op U) y))
    smul U a x := e.inv.hom.app (op U) (t.smul U a (e.hom.hom.app (op U) x))
    add_assoc U x y z := by rw [h2, h2, t.add_assoc]
    zero_add U x := by rw [h2, t.zero_add, h1]
    add_comm U x y := by rw [t.add_comm]
    one_smul U x := by rw [t.one_smul, h1]
    mul_smul U a b x := by rw [t.mul_smul, h2]
    smul_add U a x y := by rw [h2, h2, h2, t.smul_add]
    add_smul U a b x := by rw [h2, h2, t.add_smul]
    zero_smul U x := by rw [t.zero_smul]
    res_add m x y := by
      rw [← NatTrans.naturality_apply, t.res_add, NatTrans.naturality_apply,
        NatTrans.naturality_apply]
    res_smul m a x := by
      rw [← NatTrans.naturality_apply, t.res_smul, NatTrans.naturality_apply] },
    ⟨fun U x y => h2 _ _, fun U a x => h2 _ _⟩, ⟨fun U x y => ?_, fun U a x => ?_⟩⟩
  · exact congrArg₂ (fun x y => e.inv.hom.app (op U) (t.add U x y)) (h2 _ _).symm (h2 _ _).symm
  · exact congrArg (fun y => e.inv.hom.app (op U) (t.smul U a y)) (h2 _ _).symm

lemma ModStr.hom_local {S : C} {R : Sieve S} (hR : R ∈ J S) {M N : Sheaf (J.over S) (Type w)}
    (s : ModStr O M) (t : ModStr O N) (φ : M ⟶ N)
    (h : ∀ i : Arr R, (s.pull i.obj.hom).Linear (t.pull i.obj.hom)
      ((J.overMapPullback (Type w) i.obj.hom).map φ)) : s.Linear t φ := by
  refine Linear.of_lin fun U a x y => ext_loc hR N fun i k => ?_
  have h2 : φ.hom.app (op (arO i)) (s.lin (arO i) (O.obj.map k.left.op a) (M.obj.map k.op x)
      (M.obj.map k.op y)) = t.lin (arO i) (O.obj.map k.left.op a)
        (φ.hom.app (op (arO i)) (M.obj.map k.op x)) (φ.hom.app (op (arO i)) (M.obj.map k.op y)) :=
    (h i).lin (Over.mk (𝟙 _)) (O.obj.map k.left.op a) (M.obj.map k.op x) (M.obj.map k.op y)
  rw [← s.res_lin, NatTrans.naturality_apply, NatTrans.naturality_apply,
    NatTrans.naturality_apply, ← t.res_lin] at h2
  exact h2

lemma ModStr.compat {S : C} {R : Sieve S} {M : Sheaf (J.over S) (Type w)}
    (s : ∀ i : Arr R, ModStr O ((J.overMapPullback (Type w) i.obj.hom).obj M))
    (hs : ∀ {Y : C} (q : Y ⟶ S) {i j : Arr R} (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left)
      (ha : a ≫ arr R i = q) (hb : b ≫ arr R j = q),
      (modDisp O).Hom ((modDisp O).pull a.op.toLoc (s i)) ((modDisp O).pull b.op.toLoc (s j))
        (Disp.can (F := J.pseudofunctorOver (Type w)) (arr R) M q a b ha hb))
    (i j : Arr R) (U : Over i.obj.left) (n : arO j ⟶ (Over.map i.obj.hom).obj U)
    (g : O.obj.obj (op U.left)) (x y : M.obj.obj (op ((Over.map i.obj.hom).obj U))) :
    M.obj.map n.op ((s i).lin U g x y) =
      (s j).lin (Over.mk (𝟙 _)) (O.obj.map n.left.op g) (M.obj.map n.op x) (M.obj.map n.op y) := by
  let l : j.obj.left ⟶ U.left := n.left
  let a : j.obj.left ⟶ i.obj.left := l ≫ U.hom
  have ha : a ≫ arr R i = arr R j := by
    have h1 := Over.w n
    change l ≫ U.hom ≫ i.obj.hom = 𝟙 _ ≫ j.obj.hom at h1
    rw [Category.id_comp] at h1
    exact (Category.assoc _ _ _).trans h1
  have hb : 𝟙 _ ≫ arr R j = arr R j := Category.id_comp _
  let m : (Over.map a).obj (Over.mk (𝟙 _)) ⟶ U := Over.homMk l (by simp [a])
  let m' : Over.mk (𝟙 j.obj.left) ⟶ (Over.map (𝟙 _)).obj (Over.mk (𝟙 _)) :=
    Over.homMk (𝟙 _) (by simp)
  let c : (Over.map (arr R j)).obj ((Over.map (𝟙 _)).obj (Over.mk (𝟙 _))) ⟶
      (Over.map (arr R i)).obj ((Over.map a).obj (Over.mk (𝟙 _))) :=
    Over.homMk (𝟙 _) (by simp [ha])
  have hn : (Over.map (arr R j)).map m' ≫ c ≫ (Over.map (arr R i)).map m = n := by
    refine Over.OverMorphism.ext ?_
    change 𝟙 _ ≫ 𝟙 _ ≫ l = l
    simp
  let act (z t : M.obj.obj (op ((Over.map (arr R j)).obj ((Over.map (𝟙 _)).obj
      (Over.mk (𝟙 _)))))) :
      M.obj.obj (op ((Over.map (arr R j)).obj ((Over.map (𝟙 _)).obj (Over.mk (𝟙 _))))) :=
    (s j).lin ((Over.map (𝟙 _)).obj (Over.mk (𝟙 _))) (O.obj.map l.op g) z t
  let rm (z : M.obj.obj (op ((Over.map i.obj.hom).obj U))) :
      M.obj.obj (op ((Over.map (arr R i)).obj ((Over.map a).obj (Over.mk (𝟙 _))))) :=
    M.obj.map ((Over.map (arr R i)).map m).op z
  have hc : ∀ y, (raw (dd M) (arr R j) a (𝟙 _) ha hb).app (op (Over.mk (𝟙 _))) y =
      M.obj.map c.op y := fun (y : M.obj.obj (op ((Over.map (arr R i)).obj
        ((Over.map a).obj (Over.mk (𝟙 _)))))) =>
    ConcreteCategory.congr_hom (raw_dd M (arr R j) a (𝟙 _) ha hb (Over.mk (𝟙 _))) y
  have h1 := (s i).res_lin m g x y
  have h2 := (hs (arr R j) a (𝟙 _) ha hb).lin (Over.mk (𝟙 _)) (O.obj.map l.op g) (rm x) (rm y)
  have h2' : M.obj.map c.op ((s i).lin ((Over.map a).obj (Over.mk (𝟙 _))) (O.obj.map l.op g)
      (rm x) (rm y)) = act (M.obj.map c.op (rm x)) (M.obj.map c.op (rm y)) :=
    (hc _).symm.trans (h2.trans (congrArg₂ act (hc (rm x)) (hc (rm y))))
  have h3 : M.obj.map ((Over.map (arr R j)).map m').op
      (act (M.obj.map c.op (rm x)) (M.obj.map c.op (rm y))) =
      (s j).lin (Over.mk (𝟙 _)) (O.obj.map l.op g) (M.obj.map ((Over.map (arr R j)).map m').op
        (M.obj.map c.op (rm x))) (M.obj.map ((Over.map (arr R j)).map m').op
          (M.obj.map c.op (rm y))) :=
    (s j).lin_id (p := 𝟙 _) (q := 𝟙 _ ≫ 𝟙 _) m' rfl (O.obj.map l.op g) (M.obj.map c.op (rm x))
      (M.obj.map c.op (rm y))
  have h4 : ∀ z : M.obj.obj (op ((Over.map i.obj.hom).obj U)), M.obj.map n.op z =
      M.obj.map ((Over.map (arr R j)).map m').op (M.obj.map c.op (rm z)) := fun z => by
    rw [map_map, map_map, Category.assoc, hn]
  refine Eq.trans ?_ (congrArg₂ ((s j).lin (Over.mk (𝟙 _)) (O.obj.map l.op g)) (h4 x) (h4 y)).symm
  refine Eq.trans ?_ ((congrArg (M.obj.map ((Over.map (arr R j)).map m').op) h2').trans h3)
  exact (h4 _).trans (congrArg (M.obj.map ((Over.map (arr R j)).map m').op)
    (congrArg (M.obj.map c.op) h1))

lemma ModStr.glue {S : C} {R : Sieve S} (hR : R ∈ J S) {M : Sheaf (J.over S) (Type w)}
    (s : ∀ i : Arr R, ModStr O ((J.overMapPullback (Type w) i.obj.hom).obj M))
    (hs : ∀ (i j : Arr R) (n : arO j ⟶ arO i) (g : O.obj.obj (op i.obj.left))
      (x y : M.obj.obj (op (arO i))), M.obj.map n.op ((s i).lin (Over.mk (𝟙 _)) g x y) =
        (s j).lin (Over.mk (𝟙 _)) (O.obj.map n.left.op g) (M.obj.map n.op x) (M.obj.map n.op y)) :
    ∃ s₀ : ModStr O M, ∀ (i : Arr R) (g : O.obj.obj (op i.obj.left))
      (x y : M.obj.obj (op (arO i))), s₀.lin (arO i) g x y =
        (s i).lin (Over.mk (𝟙 _)) g x y := by
  have hG : ∀ {U V W : C} (a : V ⟶ U) (b : W ⟶ V) (g : O.obj.obj (op U)),
      O.obj.map b.op (O.obj.map a.op g) = O.obj.map (b ≫ a).op g := fun a b g =>
    (ConcreteCategory.congr_hom (O.obj.map_comp a.op b.op) g).symm
  have hG1 : ∀ {U : C} (g : O.obj.obj (op U)), O.obj.map (𝟙 U).op g = g := fun {U} g =>
    ConcreteCategory.congr_hom (O.obj.map_id (op U)) g
  let z₀ : ∀ i : Arr R, M.obj.obj (op (arO i)) := fun i => (s i).zero (Over.mk (𝟙 _))
  have hz : ∀ (i j : Arr R) (n : arO j ⟶ arO i), M.obj.map n.op (z₀ i) = z₀ j := fun i j n => by
    have h1 := hs i j n (-1) (z₀ i) (z₀ i)
    rw [map_neg, _root_.map_one] at h1
    exact (congrArg (M.obj.map n.op) ((s i).lin_neg_one (Over.mk (𝟙 _)) (z₀ i)).symm).trans
      (h1.trans ((s j).lin_neg_one (Over.mk (𝟙 _)) (M.obj.map n.op (z₀ i))))
  have ex₀ : ∀ U : Over S, ∃ z : M.obj.obj (op U), ∀ (i : Arr R) (k : arO i ⟶ U),
      M.obj.map k.op z = z₀ i := fun U => glue_loc hR M _ fun i j _ n => hz i j n
  have ex : ∀ (U : Over S) (g : O.obj.obj (op U.left)) (x y : M.obj.obj (op U)),
      ∃ z : M.obj.obj (op U), ∀ (i : Arr R) (k : arO i ⟶ U), M.obj.map k.op z =
        (s i).lin (Over.mk (𝟙 _)) (O.obj.map k.left.op g) (M.obj.map k.op x) (M.obj.map k.op y) :=
    fun U g x y => by
      refine glue_loc hR M _ fun i j k n => ?_
      refine (hs i j n _ _ _).trans ?_
      rw [hG, map_map, map_map, Over.comp_left]
  choose z hz' using ex₀
  choose act hact using ex
  have ha : ∀ (U : Over S) (x y : M.obj.obj (op U)) (i : Arr R) (k : arO i ⟶ U),
      M.obj.map k.op (act U 1 x y) =
        (s i).add (Over.mk (𝟙 _)) (M.obj.map k.op x) (M.obj.map k.op y) := fun U x y i k => by
    rw [hact, _root_.map_one]
    exact (s i).lin_one _ _ _
  have hm : ∀ (U : Over S) (g : O.obj.obj (op U.left)) (x : M.obj.obj (op U)) (i : Arr R)
      (k : arO i ⟶ U), M.obj.map k.op (act U g x (z U)) =
        (s i).smul (Over.mk (𝟙 _)) (O.obj.map k.left.op g) (M.obj.map k.op x) :=
    fun U g x i k => by
      rw [hact, hz']
      exact (s i).lin_zero _ _ _
  refine ⟨{
    zero := z
    add U x y := act U 1 x y
    smul U g x := act U g x (z U)
    add_assoc U x y z := ext_loc hR M fun i k => by
      rw [ha, ha, ha, ha]
      exact (s i).add_assoc _ _ _ _
    zero_add U x := ext_loc hR M fun i k => by
      rw [ha, hz']
      exact (s i).zero_add _ _
    add_comm U x y := ext_loc hR M fun i k => by
      rw [ha, ha]
      exact (s i).add_comm _ _ _
    one_smul U x := ext_loc hR M fun i k => by
      rw [hm, _root_.map_one]
      exact (s i).one_smul _ _
    mul_smul U g h x := ext_loc hR M fun i k => by
      rw [hm, hm, hm, _root_.map_mul]
      exact (s i).mul_smul _ _ _ _
    smul_add U g x y := ext_loc hR M fun i k => by
      rw [hm, ha, ha, hm, hm]
      exact (s i).smul_add _ _ _ _
    add_smul U g h x := ext_loc hR M fun i k => by
      rw [hm, ha, hm, hm, _root_.map_add]
      exact (s i).add_smul _ _ _ _
    zero_smul U x := ext_loc hR M fun i k => by
      rw [hm, hz', _root_.map_zero]
      exact (s i).zero_smul _ _
    res_add {U V} m x y := ext_loc hR M fun i k => by
      rw [map_map, ha, ha, map_map, map_map]
    res_smul {U V} m g x := ext_loc hR M fun i k => by
      rw [map_map, hm, hm, hG, map_map, Over.comp_left] }, fun i g x y => ?_⟩
  refine ext_loc hR M fun j k => ?_
  refine (ha _ _ _ j k).trans ?_
  rw [hm]
  exact (hs i j k g x y).symm

/-- The structures of module are local. -/
theorem modDisp_isLocal (O : Sheaf J CommRingCat.{w}) : (modDisp O).IsLocal J where
  transport e t := ModStr.transport e t
  hom_local R hR _ _ s t φ h := ModStr.hom_local hR s t φ h
  glue {S} R hR M s hs := by
    obtain ⟨s₀, h₀⟩ := ModStr.glue (M := M) hR s
      (fun i j n g x y => ModStr.compat s hs i j (Over.mk (𝟙 _)) n g x y)
    have h₁ : ∀ (i : Arr R) (U : Over i.obj.left) (g : O.obj.obj (op U.left))
        (x y : ((J.overMapPullback (Type w) i.obj.hom).obj M).obj.obj (op U)),
        (s₀.pull i.obj.hom).lin U g x y = (s i).lin U g x y := fun i U g x y => by
      let j : Arr R := ⟨(Over.map i.obj.hom).obj U, R.downward_closed i.property U.hom⟩
      let c : arO j ≅ (Over.map i.obj.hom).obj U := Over.isoMk (Iso.refl _) (by simp [j])
      have h2 : M.obj.map c.hom.op ((s₀.pull i.obj.hom).lin U g x y) =
          M.obj.map c.hom.op ((s i).lin U g x y) :=
        ((s₀.res_lin c.hom g x y).trans (h₀ j _ _ _)).trans
          (ModStr.compat s hs i j U c.hom g x y).symm
      exact map_iso_inj (ObjectProperty.FullSubcategory.obj M) c h2
    exact ⟨s₀, fun i => ⟨ModStr.Linear.of_lin fun U g x y => (h₁ i U g x y).symm,
      ModStr.Linear.of_lin fun U g x y => h₁ i U g x y⟩⟩

end IsLocal

/-- The sheaves of modules over the restrictions of a sheaf of commutative rings form a stack. -/
theorem modules_isStack (O : Sheaf J CommRingCat.{max u v}) : (modDisp O).total.IsStack J :=
  haveI := pseudofunctorOver_isStack J (Type (max u v))
  (modDisp_isLocal O).isStack

/-! ## The torsors under isomorphic sheaves of groups -/

namespace Tors

variable {S : C} {A B : (Over S)ᵒᵖ ⥤ GrpCat.{w}}

/-- A torsor under `A`, as a torsor under `B`, for an isomorphism `e : A ≅ B`. -/
def ofIso (e : A ≅ B) (P : Tors J A) : Tors J B where
  sheaf := P.sheaf
  smul U g x := P.smul U (e.inv.app (op U) g) x
  one_smul U x := by rw [_root_.map_one, P.one_smul]
  mul_smul U g h x := by rw [_root_.map_mul, P.mul_smul]
  res m g x := by rw [P.res, NatTrans.naturality_apply]
  existsUnique U x y := by
    obtain ⟨g, hg, hg'⟩ := P.existsUnique U x y
    have h1 : ∀ g, e.inv.app (op U) (e.hom.app (op U) g) = g := fun g =>
      ConcreteCategory.congr_hom (e.hom_inv_id_app (op U)) g
    have h2 : ∀ g, e.hom.app (op U) (e.inv.app (op U) g) = g := fun g =>
      ConcreteCategory.congr_hom (e.inv_hom_id_app (op U)) g
    refine ⟨e.hom.app (op U) g, ?_, fun g' h => ?_⟩
    · change P.smul U (e.inv.app (op U) (e.hom.app (op U) g)) x = y
      rw [h1, hg]
    · rw [← hg' _ h, h2]
  nonempty := P.nonempty

/-- The functor `ofIso`. -/
def ofIsoFunctor (e : A ≅ B) : Tors J A ⥤ Tors J B where
  obj P := P.ofIso e
  map a := ⟨a.hom, fun U g x => a.equivariant U (e.inv.app (op U) g) x⟩

/-- Isomorphic sheaves of groups have equivalent categories of torsors. -/
def congr (e : A ≅ B) : Tors J A ≌ Tors J B where
  functor := ofIsoFunctor e
  inverse := ofIsoFunctor e.symm
  unitIso := NatIso.ofComponents fun P =>
    { hom := ⟨𝟙 P.sheaf, fun U g x => congrArg (fun g => P.smul U g x)
        (ConcreteCategory.congr_hom (e.hom_inv_id_app (op U)) g).symm⟩
      inv := ⟨𝟙 P.sheaf, fun U g x => congrArg (fun g => P.smul U g x)
        (ConcreteCategory.congr_hom (e.hom_inv_id_app (op U)) g)⟩
      hom_inv_id := Hom.ext (Category.id_comp _)
      inv_hom_id := Hom.ext (Category.id_comp _) }
  counitIso := NatIso.ofComponents fun P =>
    { hom := ⟨𝟙 P.sheaf, fun U g x => congrArg (fun g => P.smul U g x)
        (ConcreteCategory.congr_hom (e.inv_hom_id_app (op U)) g)⟩
      inv := ⟨𝟙 P.sheaf, fun U g x => congrArg (fun g => P.smul U g x)
        (ConcreteCategory.congr_hom (e.inv_hom_id_app (op U)) g).symm⟩
      hom_inv_id := Hom.ext (Category.id_comp _)
      inv_hom_id := Hom.ext (Category.id_comp _) }

end Tors

/-! ## The free modules and their automorphisms -/

section Free

variable (O : Sheaf J CommRingCat.{max u v}) (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The presheaf of sets `U ↦ O(U)^ι` on `C/X`. -/
def freePresheaf (X : C) : (Over X)ᵒᵖ ⥤ Type (max u v) where
  obj U := ι → O.obj.obj (op U.unop.left)
  map m := ↾(fun x i => O.obj.map m.unop.left.op (x i))
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom (O.obj.map_id _) (x i)
  map_comp m n := ConcreteCategory.hom_ext _ _ fun x => funext fun i =>
    ConcreteCategory.congr_hom (O.obj.map_comp m.unop.left.op n.unop.left.op) (x i)

/-- The sheaf of sets `U ↦ O(U)` on `C/X`. -/
noncomputable def ringOver (X : C) : Sheaf (J.over X) (Type (max u v)) :=
  ((Over.forget X).sheafPushforwardContinuous (Type (max u v)) (J.over X) J).obj
    ((sheafCompose J (forget CommRingCat.{max u v})).obj O)

/-- The sheaf of sets underlying the free module `O^ι` on `C/X`. -/
noncomputable def freeSheaf (X : C) : Sheaf (J.over X) (Type (max u v)) := ⟨freePresheaf O ι X, by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR a ha
  have hO := (isSheaf_iff_isSheaf_of_type _ _).1 (ringOver O X).property R hR
  have h1 : ∀ i : ι, ∃! z : (ringOver O X).obj.obj (op T), ∀ (V : Over X) (m : V ⟶ T)
      (hm : R.arrows m), (ringOver O X).obj.map m.op z = a m hm i := fun i =>
    hO (fun V m hm => a m hm i) fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h =>
      congrFun (ha g₁ g₂ h₁ h₂ h) i
  choose z hz hz' using h1
  exact ⟨z, fun V m hm => funext fun i => hz i V m hm,
    fun y hy => funext fun i => hz' i (y i) fun V m hm => congrFun (hy m hm) i⟩⟩

/-- The structure of module of `O^ι`. -/
noncomputable def freeStr (X : C) : ModStr O (freeSheaf O ι X) where
  zero U := (0 : ι → O.obj.obj (op U.left))
  add U (x y : ι → O.obj.obj (op U.left)) := x + y
  smul U a (x : ι → O.obj.obj (op U.left)) := a • x
  add_assoc U (x y z : ι → O.obj.obj (op U.left)) := _root_.add_assoc x y z
  zero_add U (x : ι → O.obj.obj (op U.left)) := _root_.zero_add x
  add_comm U (x y : ι → O.obj.obj (op U.left)) := _root_.add_comm x y
  one_smul U (x : ι → O.obj.obj (op U.left)) := _root_.one_smul _ x
  mul_smul U a b (x : ι → O.obj.obj (op U.left)) := SemigroupAction.mul_smul a b x
  smul_add U a (x y : ι → O.obj.obj (op U.left)) := _root_.smul_add a x y
  add_smul U a b (x : ι → O.obj.obj (op U.left)) := _root_.add_smul a b x
  zero_smul U (x : ι → O.obj.obj (op U.left)) := _root_.zero_smul _ x
  res_add {U _} m (x y : ι → O.obj.obj (op U.left)) := funext fun i =>
    _root_.map_add (O.obj.map m.left.op).hom (x i) (y i)
  res_smul {U _} m a (x : ι → O.obj.obj (op U.left)) := funext fun i =>
    _root_.map_mul (O.obj.map m.left.op).hom a (x i)

/-- The free module `O^ι` over `C/X`, as an object of the stack of modules. -/
noncomputable def freeObj (X : C) : (modDisp O).total.obj ⟨op X⟩ := ⟨freeSheaf O ι X, freeStr O ι X⟩

variable {O ι} {X : C}

/-- The linear map induced by an endomorphism of `O^ι` on the sections over `U`. -/
def secL (φ : freeObj O ι X ⟶ freeObj O ι X) (U : Over X) :
    (ι → O.obj.obj (op U.left)) →ₗ[O.obj.obj (op U.left)] (ι → O.obj.obj (op U.left)) where
  toFun x := φ.φ.hom.app (op U) x
  map_add' x y := φ.h.add U x y
  map_smul' a x := φ.h.smul U a x

/-- The matrix of an endomorphism of `O^ι`. -/
def mat (φ : freeObj O ι X ⟶ freeObj O ι X) : Matrix ι ι (O.obj.obj (op X)) :=
  LinearMap.toMatrix' (secL φ (Over.mk (𝟙 X)))

/-- The restriction of matrices. -/
abbrev rmat {X Y : C} (f : Y ⟶ X) (A : Matrix ι ι (O.obj.obj (op X))) :
    Matrix ι ι (O.obj.obj (op Y)) := A.map (O.obj.map f.op).hom

/-- An endomorphism of `O^ι` is given on all the sections by its matrix. -/
lemma toMatrix_secL (φ : freeObj O ι X ⟶ freeObj O ι X) (U : Over X) :
    LinearMap.toMatrix' (secL φ U) = rmat U.hom (mat φ) := by
  ext i j
  have h1 := congrFun (NatTrans.naturality_apply φ.φ.hom
    (Over.homMk U.hom (Category.comp_id _) : U ⟶ Over.mk (𝟙 X)).op
      (Pi.single j 1 : ι → O.obj.obj (op X))) i
  have h2 : (fun k => (O.obj.map U.hom.op).hom ((Pi.single j 1 : ι → O.obj.obj (op X)) k)) =
      (Pi.single j 1 : ι → O.obj.obj (op U.left)) := by
    funext k
    rw [Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [LinearMap.toMatrix'_apply]
  refine Eq.trans ?_ (h1.trans ?_)
  · exact congrArg (fun x => secL φ U x i) h2.symm
  · exact congrArg (O.obj.map U.hom.op).hom
      (LinearMap.toMatrix'_apply (secL φ (Over.mk (𝟙 X))) i j).symm

omit [Fintype ι] [DecidableEq ι] in
lemma rmat_rmat {Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (A : Matrix ι ι (O.obj.obj (op X))) :
    rmat g (rmat f A) = rmat (g ≫ f) A := by
  ext i j
  exact (ConcreteCategory.congr_hom (O.obj.map_comp f.op g.op) (A i j)).symm

/-- The morphism of sheaves of sets given by a matrix. -/
def ofMatHom (A : Matrix ι ι (O.obj.obj (op X))) : freePresheaf O ι X ⟶ freePresheaf O ι X where
  app U := ↾(fun x : ι → O.obj.obj (op U.unop.left) => (rmat U.unop.hom A).mulVec x)
  naturality U V m := ConcreteCategory.hom_ext _ _ fun (x : ι → O.obj.obj (op U.unop.left)) => by
    have h1 : rmat V.unop.hom A = rmat m.unop.left (rmat U.unop.hom A) := by
      rw [rmat_rmat, Over.w]
    change (rmat V.unop.hom A).mulVec (fun i => O.obj.map m.unop.left.op (x i)) =
      fun i => O.obj.map m.unop.left.op ((rmat U.unop.hom A).mulVec x i)
    rw [h1]
    funext i
    exact ((O.obj.map m.unop.left.op).hom.map_mulVec (rmat U.unop.hom A) x i).symm

/-- The endomorphism of `O^ι` given by a matrix. -/
def ofMat (A : Matrix ι ι (O.obj.obj (op X))) : freeObj O ι X ⟶ freeObj O ι X where
  φ := ⟨ofMatHom A⟩
  h := ⟨fun U (x y : ι → O.obj.obj (op U.left)) => Matrix.mulVec_add (rmat U.hom A) x y,
    fun U a (x : ι → O.obj.obj (op U.left)) => Matrix.mulVec_smul (rmat U.hom A) a x⟩

lemma secL_ofMat (A : Matrix ι ι (O.obj.obj (op X))) (U : Over X) :
    secL (ofMat A) U = Matrix.toLin' (rmat U.hom A) := LinearMap.ext fun _ => rfl

omit [Fintype ι] [DecidableEq ι] in
lemma rmat_id (A : Matrix ι ι (O.obj.obj (op X))) : rmat (𝟙 X) A = A := by
  ext i j
  exact ConcreteCategory.congr_hom (O.obj.map_id _) (A i j)

lemma mat_ofMat (A : Matrix ι ι (O.obj.obj (op X))) : mat (ofMat A) = A := by
  have h1 : mat (ofMat A) = rmat (𝟙 X) A :=
    (congrArg LinearMap.toMatrix' (secL_ofMat A (Over.mk (𝟙 X)))).trans
      (LinearMap.toMatrix'_toLin' _)
  rw [h1, rmat_id]

lemma end_ext {φ ψ : freeObj O ι X ⟶ freeObj O ι X} (h : mat φ = mat ψ) : φ = ψ := by
  refine Disp.Mor.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_)))
  have h1 : secL φ U.unop = secL ψ U.unop := by
    refine LinearMap.toMatrix'.injective ?_
    rw [toMatrix_secL, toMatrix_secL, h]
  exact ConcreteCategory.hom_ext _ _ fun x => LinearMap.congr_fun h1 x

/-- The endomorphisms of `O^ι` over `C/X` are the matrices with coefficients in `O(X)`. -/
noncomputable def endFree : End (freeObj O ι X) ≃* Matrix ι ι (O.obj.obj (op X)) where
  toFun φ := mat φ.asHom
  invFun A := .of (ofMat A)
  left_inv _ := congrArg End.of (end_ext (mat_ofMat _))
  right_inv A := mat_ofMat A
  map_mul' φ ψ := LinearMap.toMatrix'_comp (secL φ.asHom (Over.mk (𝟙 X)))
    (secL ψ.asHom (Over.mk (𝟙 X)))

/-- The automorphisms of `O^ι` over `C/X` are the invertible matrices with coefficients in
`O(X)`. -/
noncomputable def autFree : Aut (freeObj O ι X) ≃* GL ι (O.obj.obj (op X)) :=
  (Aut.unitsEndEquivAut _).symm.trans (Units.mapEquiv endFree)

lemma autFree_val (g : Aut (freeObj O ι X)) : (autFree g : Matrix ι ι _) = mat g.asIso.hom := rfl

variable (O ι) in
/-- The presheaf of groups `GL_ι(O)` on `C/S`. -/
noncomputable def glPresheaf (S : C) : (Over S)ᵒᵖ ⥤ GrpCat.{max u v} where
  obj T := GrpCat.of (GL ι (O.obj.obj (op T.unop.left)))
  map m := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (O.obj.map m.unop.left.op).hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (rmat_id _))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext (rmat_rmat _ _ _).symm)

omit [Fintype ι] [DecidableEq ι] in
lemma free_map_id {Z : C} {p q : Z ⟶ X} (k : Over.mk p ⟶ Over.mk q) (hk : k.left = 𝟙 Z)
    (f : (freeSheaf O ι X).obj.obj (op (Over.mk q)) ⟶ (freeSheaf O ι X).obj.obj (op (Over.mk p)))
    (hf : f = (freeSheaf O ι X).obj.map k.op) (x : ι → O.obj.obj (op Z)) : f x = x := by
  subst hf
  refine funext fun i => ?_
  change O.obj.map k.left.op (x i) = x i
  rw [hk]
  exact ConcreteCategory.congr_hom (O.obj.map_id _) (x i)

lemma ps_mapComp'_hom {A : Type*} [Category A] {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : Sheaf (J.over X.as.unop) A)
    (U : Over Z.as.unop) :
    (((J.pseudofunctorOver A).mapComp' f g fg h).hom.toNatTrans.app M).hom.app (op U) =
      M.obj.map (Over.homMk (𝟙 _) (by subst h; simp) :
        (Over.map f.as.unop).obj ((Over.map g.as.unop).obj U) ⟶
          (Over.map fg.as.unop).obj U).op := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact ps_mapComp_hom f g M U

lemma ps_mapComp'_inv {A : Type*} [Category A] {X Y Z : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y)
    (g : Y ⟶ Z) (fg : X ⟶ Z) (h : f ≫ g = fg) (M : Sheaf (J.over X.as.unop) A)
    (U : Over Z.as.unop) :
    (((J.pseudofunctorOver A).mapComp' f g fg h).inv.toNatTrans.app M).hom.app (op U) =
      M.obj.map (Over.homMk (𝟙 _) (by subst h; simp) : (Over.map fg.as.unop).obj U ⟶
        (Over.map f.as.unop).obj ((Over.map g.as.unop).obj U)).op := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact ps_mapComp_inv f g M U

/-- The restriction of an endomorphism of `O^ι` has the restricted matrix. -/
lemma mat_rs {S : C} {T V : Over S} (m : V ⟶ T) (φ : freeObj O ι T.left ⟶ freeObj O ι T.left) :
    mat (rs (F := (modDisp O).total) (x := freeObj O ι S) (y := freeObj O ι S) m φ :
      freeObj O ι V.left ⟶ freeObj O ι V.left) = rmat m.left (mat φ) := by
  let U : Over V.left := Over.mk (𝟙 _)
  let ψ : freeObj O ι V.left ⟶ freeObj O ι V.left :=
    rs (F := (modDisp O).total) (x := freeObj O ι S) (y := freeObj O ι S) m φ
  have hw : T.hom.op.toLoc ≫ m.left.op.toLoc = V.hom.op.toLoc := by
    rw [← Over.w m]; rfl
  let a := ((modDisp O).total.mapComp' T.hom.op.toLoc m.left.op.toLoc V.hom.op.toLoc hw).hom
  let b := ((modDisp O).total.mapComp' T.hom.op.toLoc m.left.op.toLoc V.hom.op.toLoc hw).inv
  have ha : ∀ x : ι → O.obj.obj (op V.left),
      (Disp.Mor.φ (a.toNatTrans.app (freeObj O ι S))).hom.app (op U) x = x := fun x =>
    free_map_id (X := S) (Over.homMk (𝟙 _) (by simp) :
      Over.mk ((𝟙 _ ≫ m.left) ≫ T.hom) ⟶ Over.mk (𝟙 _ ≫ V.hom)) rfl _
      ((congrArg (fun k => k.hom.app (op U)) ((modDisp O).total_mapComp'_hom _ _ _ hw
        (freeObj O ι S))).trans (ps_mapComp'_hom _ _ _ hw (freeSheaf O ι S) U)) x
  have hb : ∀ x : ι → O.obj.obj (op V.left),
      (Disp.Mor.φ (b.toNatTrans.app (freeObj O ι S))).hom.app (op U) x = x := fun x =>
    free_map_id (X := S) (Over.homMk (𝟙 _) (by simp) :
      Over.mk (𝟙 _ ≫ V.hom) ⟶ Over.mk ((𝟙 _ ≫ m.left) ≫ T.hom)) rfl _
      ((congrArg (fun k => k.hom.app (op U)) ((modDisp O).total_mapComp'_inv _ _ _ hw
        (freeObj O ι S))).trans (ps_mapComp'_inv _ _ _ hw (freeSheaf O ι S) U)) x
  have h1 : secL ψ U = secL φ (Over.mk (𝟙 _ ≫ m.left)) := LinearMap.ext fun x =>
    (hb _).trans (congrArg (secL φ (Over.mk (𝟙 _ ≫ m.left))) (ha x))
  refine (congrArg LinearMap.toMatrix' h1).trans ((toMatrix_secL φ _).trans ?_)
  change rmat (𝟙 _ ≫ m.left) _ = _
  rw [Category.id_comp]

lemma autFree_naturality {S : C} {T V : (Over S)ᵒᵖ} (m : T ⟶ V) :
    (autPresheaf (freeObj O ι S)).map m ≫ (autFree (X := V.unop.left)).toGrpIso.hom =
      (autFree (X := T.unop.left)).toGrpIso.hom ≫ (glPresheaf O ι S).map m :=
  GrpCat.hom_ext (MonoidHom.ext fun g : Aut (freeObj O ι T.unop.left) =>
    Units.ext (mat_rs m.unop g.asIso.hom))

variable (O ι) in
/-- The sheaf of groups `Aut(O^ι)` is `GL_ι(O)`. -/
noncomputable def autIsoGl (S : C) : autPresheaf (freeObj O ι S) ≅ glPresheaf O ι S :=
  NatIso.ofComponents (fun T => (autFree (X := T.unop.left)).toGrpIso) fun m => autFree_naturality m

variable (O) in
/-- ORG14LNb5gE-13251 (3:40:51) [ex] Let `O` be a sheaf of commutative rings on a site `(C, J)` and
`S` an object of `C`. The category of the locally free `O|_S`-modules of rank `n`, i.e. the sheaves
of modules on `C/S` which are locally isomorphic to `O^n`, with their isomorphisms, is equivalent to
the category of the torsors under the sheaf of groups `GL_n(O)` on `C/S`. For a ringed space, `C` is
the site of the open sets and `S` the whole space. -/
@[buffalo "ORG14LNb5gE-13251"]
noncomputable def locallyFreeEquivTorsors (S : C) (n : ℕ) :
    Core (locallyIso (F := (modDisp O).total) J (freeObj O (Fin n) S)).FullSubcategory ≌
      Tors J (glPresheaf O (Fin n) S) :=
  haveI := modules_isStack O
  (locallyIsoEquivTorsors J (freeObj O (Fin n) S)).trans (Tors.congr (autIsoGl O (Fin n) S))

end Free

end Buffalo.Topos.Stack
