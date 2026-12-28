/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SheavesStack
public import Buffalo.CategoryTheory.StructuredStack
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the torsors under a sheaf of groups form a stack

For a sheaf of groups `G` on a site `(C, J)`, a torsor under `G|_X` is a sheaf of sets on `C/X`
with an action of `G`, simply transitive on the sections and locally nonempty (`TorsorStr`). The
fibred category `X ↦ G|_X`-torsors (`(torsorDisp G).total`) is a stack (`torsors_isStack`). This is
one of the examples of URU5jgTvjhU-27167. The proof glues the underlying sheaves by
`pseudofunctorOver_isStack`, then the actions by `Disp.IsLocal.isStack`.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:32:47 (18 May 1973)
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

lemma map_map {E : Type*} [Category E] (P : Eᵒᵖ ⥤ Type w) {U V W : E} (a : V ⟶ U) (b : W ⟶ V)
    (x : P.obj (op U)) : P.map b.op (P.map a.op x) = P.map (b ≫ a).op x :=
  (ConcreteCategory.congr_hom (P.map_comp a.op b.op) x).symm

lemma map_one {E : Type*} [Category E] (P : Eᵒᵖ ⥤ Type w) {U : E}
    (x : P.obj (op U)) : P.map (𝟙 U).op x = x :=
  ConcreteCategory.congr_hom (P.map_id (op U)) x

lemma map_iso_inj {E : Type*} [Category E] (P : Eᵒᵖ ⥤ Type w) {U V : E} (c : V ≅ U)
    {x y : P.obj (op U)} (h : P.map c.hom.op x = P.map c.hom.op y) : x = y := by
  have h3 := congrArg (P.map c.inv.op) h
  rwa [map_map, map_map, c.inv_hom_id, map_one, map_one] at h3

section Local

variable {S : C} {R : Sieve S} (hR : R ∈ J S) (M : Sheaf (J.over S) (Type w))

/-- An arrow `i` of the sieve, as the object `f_i(𝟙)` over `S`. -/
abbrev arO (i : Arr R) : Over S := (Over.map i.obj.hom).obj (Over.mk (𝟙 i.obj.left))

/-- An object over `S` that belongs to the sieve. -/
def arrOf {V : Over S} (hV : R V.hom) : Arr R := ⟨V, hV⟩

/-- The isomorphism between `V` and the corresponding arrow of the sieve. -/
def arrIso {V : Over S} (hV : R V.hom) : arO (arrOf hV) ≅ V :=
  Over.isoMk (Iso.refl _) (by simp [arrOf])

/-- The covering sieve of `U` made of the objects that belong to `R`. -/
def coverOf (R : Sieve S) (U : Over S) : Sieve U := (Sieve.overEquiv U).symm (R.pullback U.hom)

lemma coverOf_mem (hR : R ∈ J S) (U : Over S) : coverOf R U ∈ J.over S U :=
  J.overEquiv_symm_mem_over _ _ (J.pullback_stable _ hR)

lemma coverOf_iff {U V : Over S} (m : V ⟶ U) : coverOf R U m ↔ R V.hom := by
  refine (Sieve.overEquiv_symm_iff _ _).trans ?_
  change R (m.left ≫ U.hom) ↔ _
  rw [Over.w]

include hR in
lemma ext_loc {U : Over S} {x y : M.obj.obj (op U)}
    (h : ∀ (i : Arr R) (k : arO i ⟶ U), M.obj.map k.op x = M.obj.map k.op y) : x = y := by
  have hM := (isSheaf_iff_isSheaf_of_type _ _).1 M.property
  refine (hM _ (coverOf_mem hR U)).isSeparatedFor.ext fun V m hm => ?_
  have hV := (coverOf_iff m).1 hm
  have h1 := h (arrOf hV) ((arrIso hV).hom ≫ m)
  have h2 := congrArg (M.obj.map (arrIso hV).inv.op) h1
  rw [map_map, map_map, Iso.inv_hom_id_assoc] at h2
  exact h2

include hR in
lemma glue_loc {U : Over S} (y : ∀ (i : Arr R) (_ : arO i ⟶ U), M.obj.obj (op (arO i)))
    (hy : ∀ (i j : Arr R) (k : arO i ⟶ U) (n : arO j ⟶ arO i),
      M.obj.map n.op (y i k) = y j (n ≫ k)) :
    ∃ z : M.obj.obj (op U), ∀ i k, M.obj.map k.op z = y i k := by
  have hM := (isSheaf_iff_isSheaf_of_type _ _).1 M.property
  let x : Presieve.FamilyOfElements M.obj (coverOf R U).arrows := fun V m hm =>
    M.obj.map (arrIso ((coverOf_iff m).1 hm)).inv.op
      (y (arrOf ((coverOf_iff m).1 hm)) ((arrIso ((coverOf_iff m).1 hm)).hom ≫ m))
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V V' m n hm
    have hV := (coverOf_iff m).1 hm
    have hV' : R V'.hom := (coverOf_iff (n ≫ m)).1 ((coverOf R U).downward_closed hm n)
    have h1 := hy (arrOf hV) (arrOf hV') ((arrIso hV).hom ≫ m)
      ((arrIso hV').hom ≫ n ≫ (arrIso hV).inv)
    have h2 : ((arrIso hV').hom ≫ n ≫ (arrIso hV).inv) ≫ (arrIso hV).hom ≫ m =
        (arrIso hV').hom ≫ n ≫ m := by simp
    rw [h2] at h1
    change M.obj.map _ (y (arrOf hV') _) = M.obj.map _ (M.obj.map _ (y (arrOf hV) _))
    rw [← h1, map_map, map_map, Iso.inv_hom_id_assoc]
  obtain ⟨z, hz, -⟩ := hM _ (coverOf_mem hR U) x hx
  refine ⟨z, fun i k => ?_⟩
  have hV : R (arO i).hom := R.downward_closed i.property (𝟙 _)
  have hk : coverOf R U k := (coverOf_iff k).2 hV
  refine (hz k hk).trans ?_
  change M.obj.map _ (y (arrOf hV) _) = _
  rw [hy (arrOf hV) i, Iso.inv_hom_id_assoc]

end Local

variable (G : Sheaf J GrpCat.{w})

/-- The structure of a torsor under the restriction of the sheaf of groups `G` to `X`, on a sheaf
of sets `M` on `C/X`: an action of `G(U)` on `M(U)` for `U` over `X`, compatible with the
restrictions, simply transitive on the sections, with `M` locally nonempty. -/
@[ext]
structure TorsorStr {X : C} (M : Sheaf (J.over X) (Type w)) where
  /-- The action of the sections of `G` on the sections of `M`. -/
  smul : ∀ (U : Over X), G.obj.obj (op U.left) → M.obj.obj (op U) → M.obj.obj (op U)
  one_smul : ∀ (U : Over X) (x : M.obj.obj (op U)), smul U 1 x = x
  mul_smul : ∀ (U : Over X) (g h : G.obj.obj (op U.left)) (x : M.obj.obj (op U)),
    smul U (g * h) x = smul U g (smul U h x)
  res : ∀ {U V : Over X} (m : V ⟶ U) (g : G.obj.obj (op U.left)) (x : M.obj.obj (op U)),
    M.obj.map m.op (smul U g x) = smul V (G.obj.map m.left.op g) (M.obj.map m.op x)
  existsUnique : ∀ (U : Over X) (x y : M.obj.obj (op U)), ∃! g, smul U g x = y
  nonempty : ∀ U : Over X, ∃ T ∈ J U.left, ∀ (V : Over X) (m : V ⟶ U), T m.left →
    Nonempty (M.obj.obj (op V))

namespace TorsorStr

variable {G}

/-- The equivariant morphisms. -/
def Equivariant {X : C} {M N : Sheaf (J.over X) (Type w)} (s : TorsorStr G M) (t : TorsorStr G N)
    (φ : M ⟶ N) : Prop :=
  ∀ (U : Over X) (g : G.obj.obj (op U.left)) (x : M.obj.obj (op U)),
    φ.hom.app (op U) (s.smul U g x) = t.smul U g (φ.hom.app (op U) x)

lemma Equivariant.comp {X : C} {M N P : Sheaf (J.over X) (Type w)} {s : TorsorStr G M}
    {t : TorsorStr G N} {r : TorsorStr G P} {φ : M ⟶ N} {ψ : N ⟶ P} (h : s.Equivariant t φ)
    (h' : t.Equivariant r ψ) : s.Equivariant r (φ ≫ ψ) := fun U g x =>
  (congrArg (fun y => ψ.hom.app (op U) y) (h U g x)).trans (h' U g _)

/-- The restriction of a torsor along `f : Y ⟶ X`. -/
def pull {X Y : C} (f : Y ⟶ X) {M : Sheaf (J.over X) (Type w)} (s : TorsorStr G M) :
    TorsorStr G ((J.overMapPullback (Type w) f).obj M) where
  smul U := s.smul ((Over.map f).obj U)
  one_smul U := s.one_smul ((Over.map f).obj U)
  mul_smul U := s.mul_smul ((Over.map f).obj U)
  res m := s.res ((Over.map f).map m)
  existsUnique U := s.existsUnique ((Over.map f).obj U)
  nonempty U := by
    obtain ⟨T, hT, h⟩ := s.nonempty ((Over.map f).obj U)
    exact ⟨T, hT, fun V m hm => h ((Over.map f).obj V) ((Over.map f).map m) hm⟩

lemma res_id {X : C} {M : Sheaf (J.over X) (Type w)} (s : TorsorStr G M) {Z : C} {p q : Z ⟶ X}
    (m : Over.mk p ⟶ Over.mk q) (hm : m.left = 𝟙 Z) (g : G.obj.obj (op Z))
    (x : M.obj.obj (op (Over.mk q))) :
    M.obj.map m.op (s.smul (Over.mk q) g x) = s.smul (Over.mk p) g (M.obj.map m.op x) := by
  rw [s.res, hm]
  change s.smul (Over.mk p) (G.obj.map (𝟙 (op Z)) g) _ = _
  rw [G.obj.map_id]
  rfl

end TorsorStr

section Coherence

variable {A : Type*} [Category A] {X Y Z : LocallyDiscrete Cᵒᵖ}

lemma ps_mapId_hom (M : Sheaf (J.over X.as.unop) A) (U : Over X.as.unop) :
    (((J.pseudofunctorOver A).mapId X).hom.toNatTrans.app M).hom.app (op U) =
      M.obj.map (Over.homMk (𝟙 _) (by simp) : U ⟶ (Over.map (𝟙 X.as.unop)).obj U).op :=
  (GrothendieckTopology.overMapPullbackId_hom_app_hom_app J A X.as.unop M (op U)).trans
    (congrArg (fun k => M.obj.map (Quiver.Hom.op k)) (Over.OverMorphism.ext rfl))

lemma ps_mapId_inv (M : Sheaf (J.over X.as.unop) A) (U : Over X.as.unop) :
    (((J.pseudofunctorOver A).mapId X).inv.toNatTrans.app M).hom.app (op U) =
      M.obj.map (Over.homMk (𝟙 _) (by simp) : (Over.map (𝟙 X.as.unop)).obj U ⟶ U).op :=
  (GrothendieckTopology.overMapPullbackId_inv_app_hom_app J A X.as.unop M (op U)).trans
    (congrArg (fun k => M.obj.map (Quiver.Hom.op k)) (Over.OverMorphism.ext rfl))

lemma ps_mapComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : Sheaf (J.over X.as.unop) A)
    (U : Over Z.as.unop) :
    (((J.pseudofunctorOver A).mapComp f g).hom.toNatTrans.app M).hom.app (op U) =
      M.obj.map (Over.homMk (𝟙 _) (by simp) :
        (Over.map f.as.unop).obj ((Over.map g.as.unop).obj U) ⟶
          (Over.map (g.as.unop ≫ f.as.unop)).obj U).op :=
  (GrothendieckTopology.overMapPullbackComp_inv_app_hom_app J A g.as.unop f.as.unop M
    (op U)).trans (congrArg (fun k => M.obj.map (Quiver.Hom.op k)) (Over.OverMorphism.ext rfl))

lemma ps_mapComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : Sheaf (J.over X.as.unop) A)
    (U : Over Z.as.unop) :
    (((J.pseudofunctorOver A).mapComp f g).inv.toNatTrans.app M).hom.app (op U) =
      M.obj.map (Over.homMk (𝟙 _) (by simp) : (Over.map (g.as.unop ≫ f.as.unop)).obj U ⟶
        (Over.map f.as.unop).obj ((Over.map g.as.unop).obj U)).op :=
  (GrothendieckTopology.overMapPullbackComp_hom_app_hom_app J A g.as.unop f.as.unop M
    (op U)).trans (congrArg (fun k => M.obj.map (Quiver.Hom.op k)) (Over.OverMorphism.ext rfl))

end Coherence

variable {G} in
lemma TorsorStr.eqv_of_map {X : C} {M : Sheaf (J.over X) (Type w)} (s : TorsorStr G M) {Z : C}
    {p q : Z ⟶ X} (m : Over.mk p ⟶ Over.mk q) (hm : m.left = 𝟙 Z) (g : G.obj.obj (op Z))
    (φ : M.obj.obj (op (Over.mk q)) ⟶ M.obj.obj (op (Over.mk p))) (hφ : φ = M.obj.map m.op)
    (x : M.obj.obj (op (Over.mk q))) :
    φ (s.smul (Over.mk q) g x) = s.smul (Over.mk p) g (φ x) := by
  subst hφ
  exact s.res_id m hm g x

/-- The torsors under the restrictions of `G`, as sheaves with structure. -/
def torsorDisp : Disp.{max u v w} (J.pseudofunctorOver (Type w)) where
  Str {X} M := TorsorStr G (X := X.as.unop) (M : Sheaf (J.over X.as.unop) (Type w))
  Hom s t φ := TorsorStr.Equivariant s t φ
  id_hom _ _ _ _ := rfl
  comp_hom h h' := TorsorStr.Equivariant.comp h h'
  pull {_ _} f {_} s := TorsorStr.pull f.as.unop s
  pull_hom f _ _ _ _ _ h U g x := h ((Over.map f.as.unop).obj U) g x
  mapId_hom s U g x := TorsorStr.eqv_of_map s _ rfl g _ (ps_mapId_hom _ U) x
  mapId_inv s U g x := TorsorStr.eqv_of_map s _ rfl g _ (ps_mapId_inv _ U) x
  mapComp_hom f g _ s U a x := TorsorStr.eqv_of_map s _ rfl a _ (ps_mapComp_hom f g _ U) x
  mapComp_inv f g _ s U a x := TorsorStr.eqv_of_map s _ rfl a _ (ps_mapComp_inv f g _ U) x

variable {G}

lemma TorsorStr.transport {X : C} {M N : Sheaf (J.over X) (Type w)} (e : M ≅ N)
    (t : TorsorStr G N) : ∃ s : TorsorStr G M, s.Equivariant t e.hom ∧ t.Equivariant s e.inv := by
  have h1 : ∀ (U : Over X) (x : M.obj.obj (op U)),
      e.inv.hom.app (op U) (e.hom.hom.app (op U) x) = x := fun U x =>
    ConcreteCategory.congr_hom (congrArg (fun k : M ⟶ M => k.hom.app (op U)) e.hom_inv_id) x
  have h2 : ∀ (U : Over X) (x : N.obj.obj (op U)),
      e.hom.hom.app (op U) (e.inv.hom.app (op U) x) = x := fun U x =>
    ConcreteCategory.congr_hom (congrArg (fun k : N ⟶ N => k.hom.app (op U)) e.inv_hom_id) x
  refine ⟨{
    smul U g x := e.inv.hom.app (op U) (t.smul U g (e.hom.hom.app (op U) x))
    one_smul U x := by rw [t.one_smul, h1]
    mul_smul U g h x := by rw [t.mul_smul, h2]
    res m g x := by
      rw [← NatTrans.naturality_apply, t.res, NatTrans.naturality_apply]
    existsUnique U x y := by
      obtain ⟨g, hg, hg'⟩ := t.existsUnique U (e.hom.hom.app (op U) x) (e.hom.hom.app (op U) y)
      refine ⟨g, ?_, fun g' h => hg' g' ?_⟩
      · change e.inv.hom.app (op U) (t.smul U g (e.hom.hom.app (op U) x)) = y
        rw [hg, h1]
      · change e.inv.hom.app (op U) (t.smul U g' (e.hom.hom.app (op U) x)) = y at h
        rw [← h, h2]
    nonempty U := by
      obtain ⟨T, hT, h⟩ := t.nonempty U
      exact ⟨T, hT, fun V m hm => (h V m hm).map fun x => e.inv.hom.app (op V) x⟩ },
    fun U g x => ?_, fun U g x => ?_⟩
  · exact h2 _ _
  · exact congrArg (fun y => e.inv.hom.app (op U) (t.smul U g y)) (h2 _ _).symm

lemma TorsorStr.hom_local {S : C} {R : Sieve S} (hR : R ∈ J S) {M N : Sheaf (J.over S) (Type w)}
    (s : TorsorStr G M) (t : TorsorStr G N) (φ : M ⟶ N)
    (h : ∀ i : Arr R, (s.pull i.obj.hom).Equivariant (t.pull i.obj.hom)
      ((J.overMapPullback (Type w) i.obj.hom).map φ)) : s.Equivariant t φ := by
  intro U g x
  refine ext_loc hR N fun i k => ?_
  have h1 := h i (Over.mk (𝟙 _)) (G.obj.map k.left.op g) (M.obj.map k.op x)
  have h2 : φ.hom.app (op (arO i)) (s.smul (arO i) (G.obj.map k.left.op g) (M.obj.map k.op x)) =
    t.smul (arO i) (G.obj.map k.left.op g) (φ.hom.app (op (arO i)) (M.obj.map k.op x)) := h1
  rw [← s.res, NatTrans.naturality_apply, NatTrans.naturality_apply, ← t.res] at h2
  exact h2

/-- The sheaf of sets on `C/S` underlying `G`. -/
def underlying (G : Sheaf J GrpCat.{max u v}) (S : C) : Sheaf (J.over S) (Type (max u v)) :=
  ((Over.forget S).sheafPushforwardContinuous (Type (max u v)) (J.over S) J).obj
    ((sheafCompose J (forget GrpCat.{max u v})).obj G)

lemma TorsorStr.compat {S : C} {R : Sieve S} {M : Sheaf (J.over S) (Type w)}
    (s : ∀ i : Arr R, TorsorStr G ((J.overMapPullback (Type w) i.obj.hom).obj M))
    (hs : ∀ {Y : C} (q : Y ⟶ S) {i j : Arr R} (a : Y ⟶ i.obj.left) (b : Y ⟶ j.obj.left)
      (ha : a ≫ arr R i = q) (hb : b ≫ arr R j = q),
      (torsorDisp G).Hom ((torsorDisp G).pull a.op.toLoc (s i))
        ((torsorDisp G).pull b.op.toLoc (s j))
        (Disp.can (F := J.pseudofunctorOver (Type w)) (arr R) M q a b ha hb))
    (i j : Arr R) (U : Over i.obj.left) (n : arO j ⟶ (Over.map i.obj.hom).obj U)
    (g : G.obj.obj (op U.left)) (x : M.obj.obj (op ((Over.map i.obj.hom).obj U))) :
    M.obj.map n.op ((s i).smul U g x) =
      (s j).smul (Over.mk (𝟙 _)) (G.obj.map n.left.op g) (M.obj.map n.op x) := by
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
  let act (z : M.obj.obj (op ((Over.map (arr R j)).obj ((Over.map (𝟙 _)).obj (Over.mk (𝟙 _)))))) :
      M.obj.obj (op ((Over.map (arr R j)).obj ((Over.map (𝟙 _)).obj (Over.mk (𝟙 _))))) :=
    (s j).smul ((Over.map (𝟙 _)).obj (Over.mk (𝟙 _))) (G.obj.map l.op g) z
  let x' : M.obj.obj (op ((Over.map (arr R i)).obj ((Over.map a).obj (Over.mk (𝟙 _))))) :=
    M.obj.map ((Over.map (arr R i)).map m).op x
  have hc : ∀ y, (raw (dd M) (arr R j) a (𝟙 _) ha hb).app (op (Over.mk (𝟙 _))) y =
      M.obj.map c.op y := fun (y : M.obj.obj (op ((Over.map (arr R i)).obj
        ((Over.map a).obj (Over.mk (𝟙 _)))))) =>
    ConcreteCategory.congr_hom (raw_dd M (arr R j) a (𝟙 _) ha hb (Over.mk (𝟙 _))) y
  have h1 := (s i).res m g x
  have h2 := hs (arr R j) a (𝟙 _) ha hb (Over.mk (𝟙 _)) (G.obj.map l.op g) x'
  have h2' : M.obj.map c.op ((s i).smul ((Over.map a).obj (Over.mk (𝟙 _))) (G.obj.map l.op g)
      x') = act (M.obj.map c.op x') :=
    (hc _).symm.trans (h2.trans (congrArg act (hc x')))
  have h3 : M.obj.map ((Over.map (arr R j)).map m').op (act (M.obj.map c.op x')) =
      (s j).smul (Over.mk (𝟙 _)) (G.obj.map l.op g) (M.obj.map ((Over.map (arr R j)).map m').op
        (M.obj.map c.op x')) :=
    (s j).res_id (p := 𝟙 _) (q := 𝟙 _ ≫ 𝟙 _) m' rfl (G.obj.map l.op g) (M.obj.map c.op x')
  have h4 : ∀ z : M.obj.obj (op ((Over.map i.obj.hom).obj U)), M.obj.map n.op z =
      M.obj.map ((Over.map (arr R j)).map m').op
        (M.obj.map c.op (M.obj.map ((Over.map (arr R i)).map m).op z)) := fun z => by
    rw [map_map, map_map, Category.assoc, hn]
  refine Eq.trans ?_ (congrArg ((s j).smul (Over.mk (𝟙 _)) (G.obj.map l.op g)) (h4 x)).symm
  refine Eq.trans ?_ ((congrArg (M.obj.map ((Over.map (arr R j)).map m').op) h2').trans h3)
  exact (h4 _).trans (congrArg (M.obj.map ((Over.map (arr R j)).map m').op)
    (congrArg (M.obj.map c.op) h1))

section Glue

variable {G : Sheaf J GrpCat.{max u v}}

lemma TorsorStr.glue {S : C} {R : Sieve S} (hR : R ∈ J S) {M : Sheaf (J.over S) (Type (max u v))}
    (s : ∀ i : Arr R, TorsorStr G ((J.overMapPullback (Type (max u v)) i.obj.hom).obj M))
    (hs : ∀ (i j : Arr R) (n : arO j ⟶ arO i) (g : G.obj.obj (op i.obj.left))
      (x : M.obj.obj (op (arO i))), M.obj.map n.op ((s i).smul (Over.mk (𝟙 _)) g x) =
        (s j).smul (Over.mk (𝟙 _)) (G.obj.map n.left.op g) (M.obj.map n.op x)) :
    ∃ s₀ : TorsorStr G M, ∀ (i : Arr R) (g : G.obj.obj (op i.obj.left))
      (x : M.obj.obj (op (arO i))), s₀.smul (arO i) g x = (s i).smul (Over.mk (𝟙 _)) g x := by
  have hG : ∀ {U V W : C} (a : V ⟶ U) (b : W ⟶ V) (g : G.obj.obj (op U)),
      G.obj.map b.op (G.obj.map a.op g) = G.obj.map (b ≫ a).op g := fun a b g =>
    (ConcreteCategory.congr_hom (G.obj.map_comp a.op b.op) g).symm
  have hG1 : ∀ {U : C} (g : G.obj.obj (op U)), G.obj.map (𝟙 U).op g = g := fun {U} g =>
    ConcreteCategory.congr_hom (G.obj.map_id (op U)) g
  have ex : ∀ (U : Over S) (g : G.obj.obj (op U.left)) (x : M.obj.obj (op U)),
      ∃ z : M.obj.obj (op U), ∀ (i : Arr R) (k : arO i ⟶ U), M.obj.map k.op z =
        (s i).smul (Over.mk (𝟙 _)) (G.obj.map k.left.op g) (M.obj.map k.op x) := fun U g x => by
    refine glue_loc hR M _ fun i j k n => ?_
    refine (hs i j n _ _).trans ?_
    rw [hG, map_map, Over.comp_left]
  choose act hact using ex
  refine ⟨{
    smul := act
    one_smul U x := ext_loc hR M fun i k => by
      rw [hact, _root_.map_one]
      exact (s i).one_smul _ _
    mul_smul U g h x := ext_loc hR M fun i k => by
      rw [hact, hact, hact, _root_.map_mul]
      exact (s i).mul_smul _ _ _ _
    res {U V} m g x := ext_loc hR M fun i k => by
      rw [map_map, hact, hact, hG, map_map, Over.comp_left]
    existsUnique U x y := by
      have h1 : ∀ (i : Arr R) (k : arO i ⟶ U), ∃! g : G.obj.obj (op i.obj.left),
          (s i).smul (Over.mk (𝟙 _)) g (M.obj.map k.op x) = M.obj.map k.op y := fun i k =>
        (s i).existsUnique (Over.mk (𝟙 _)) _ _
      choose g hg hg' using h1
      obtain ⟨g₀, hg₀⟩ := glue_loc hR (underlying G S) (U := U) g fun i j k n => by
        refine hg' j (n ≫ k) _ ?_
        have h2 := hs i j n (g i k) (M.obj.map k.op x)
        have h3 := (congrArg (M.obj.map n.op) (hg i k)).symm.trans h2
        rw [map_map, map_map] at h3
        exact h3.symm
      have hg₁ : ∀ (i : Arr R) (k : arO i ⟶ U), G.obj.map k.left.op g₀ = g i k := hg₀
      refine ⟨g₀, ext_loc hR M fun i k => ?_, fun g₁ h => ?_⟩
      · exact (hact U g₀ x i k).trans ((congrArg (fun g => (s i).smul (Over.mk (𝟙 _)) g
          (M.obj.map k.op x)) (hg₁ i k)).trans (hg i k))
      · refine ext_loc hR (underlying G S) (U := U) fun i k => ?_
        refine Eq.trans ?_ (hg₁ i k).symm
        refine hg' i k _ ?_
        exact (hact U g₁ x i k).symm.trans (congrArg (M.obj.map k.op) h)
    nonempty U := by
      let T : Sieve U.left :=
        { arrows Z h := Nonempty (M.obj.obj (op (Over.mk (h ≫ U.hom))))
          downward_closed {Z W h} hh l := hh.map fun x =>
            M.obj.map (Over.homMk l (by simp) :
              Over.mk ((l ≫ h) ≫ U.hom) ⟶ Over.mk (h ≫ U.hom)).op x }
      refine ⟨T, J.transitive (J.pullback_stable U.hom hR) _ fun Z h hh => ?_, fun V m hm => ?_⟩
      · obtain ⟨T', hT', H⟩ := (s (arrOf (V := Over.mk (h ≫ U.hom)) hh)).nonempty (Over.mk (𝟙 _))
        refine J.superset_covering (fun W l hl => ?_) hT'
        refine (H (Over.mk l) (Over.homMk l (Category.comp_id _)) hl).map fun x => ?_
        exact M.obj.map (Over.homMk (𝟙 W) (by simp) : Over.mk ((l ≫ h) ≫ U.hom) ⟶
          (Over.map (h ≫ U.hom)).obj (Over.mk l)).op x
      · exact hm.map fun x => M.obj.map (Over.homMk (𝟙 _) (by simp) :
          V ⟶ Over.mk (m.left ≫ U.hom)).op x }, fun i g x => ?_⟩
  have h1 := hact (arO i) g x i (𝟙 _)
  rw [map_one] at h1
  refine h1.trans ?_
  rw [map_one]
  exact congrArg (fun g => (s i).smul (Over.mk (𝟙 _)) g x) (hG1 g)

/-- The structures of torsor are local. -/
theorem torsorDisp_isLocal (G : Sheaf J GrpCat.{max u v}) : (torsorDisp G).IsLocal J where
  transport e t := TorsorStr.transport e t
  hom_local R hR _ _ s t φ h := TorsorStr.hom_local hR s t φ h
  glue {S} R hR M s hs := by
    obtain ⟨s₀, h₀⟩ := TorsorStr.glue (M := M) hR s
      (fun i j n g x => TorsorStr.compat s hs i j (Over.mk (𝟙 _)) n g x)
    have h₁ : ∀ (i : Arr R) (U : Over i.obj.left) (g : G.obj.obj (op U.left))
        (x : ((J.overMapPullback (Type (max u v)) i.obj.hom).obj M).obj.obj (op U)),
        (s₀.pull i.obj.hom).smul U g x = (s i).smul U g x := fun i U g x => by
      let j : Arr R := ⟨(Over.map i.obj.hom).obj U, R.downward_closed i.property U.hom⟩
      let c : arO j ≅ (Over.map i.obj.hom).obj U := Over.isoMk (Iso.refl _) (by simp [j])
      have h2 : M.obj.map c.hom.op ((s₀.pull i.obj.hom).smul U g x) =
          M.obj.map c.hom.op ((s i).smul U g x) :=
        ((s₀.res c.hom g x).trans (h₀ j _ _)).trans (TorsorStr.compat s hs i j U c.hom g x).symm
      exact map_iso_inj (ObjectProperty.FullSubcategory.obj M) c h2
    exact ⟨s₀, fun i => ⟨fun U g x => (h₁ i U g x).symm, fun U g x => h₁ i U g x⟩⟩

/-- URU5jgTvjhU-27167 (7:32:47) [ex] The torsors under the restrictions of a sheaf of groups `G`
on a site, `X ↦ G|_X`-torsors, form a stack: equivariant morphisms glue, and a descent datum of
torsors along a covering sieve comes from a torsor, unique up to unique isomorphism. -/
theorem torsors_isStack (G : Sheaf J GrpCat.{max u v}) : (torsorDisp G).total.IsStack J :=
  haveI := pseudofunctorOver_isStack J (Type (max u v))
  (torsorDisp_isLocal G).isStack

end Glue

end Buffalo.Topos.Stack
