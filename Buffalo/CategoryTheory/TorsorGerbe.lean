/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.NeutralGerbe
public import Buffalo.CategoryTheory.TorsorsStack
public import StacksFrontier.CategoryTheory.Sites.Descent.CoGrothendieckIsStack
import Grothendieck.Attr

/-!
# The gerbe of the torsors under a sheaf of groups

For a sheaf of groups `G` on a site `(C, J)`, the fibred category of the torsors under the
restrictions of `G` is a gerbe, banded by `G`. Its class is a distinguished element of the
set `H2 J G` of the classes of the gerbes banded by `G`, which is thus a pointed set.

The point is defined for the given sheaf of groups `G`. Two sheaves of groups which are not
isomorphic can have isomorphic bands, so nothing is said here of a neutral class
which would depend on the band only.

## Main definitions

* `torsorSections`: the sections of the torsors;
* `torsorGerbe`: the gerbe of the torsors, banded by `G`;
* `neutral`: its class.

## Main results

* `existsUnique_equivariant`: the morphisms from a torsor with a given section;
* `equivariant_bijective`: every morphism of torsors is bijective on the sections.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:39:09
* J. Giraud, *Cohomologie non abélienne*, IV, 3.1
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace Buffalo.Topos.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}

namespace TorsorStr

variable {X : C} {M N : Sheaf (J.over X) (Type w)}

/-- The arrow to the terminal object of `C/X`. -/
abbrev toId (U : Over X) : U ⟶ Over.mk (𝟙 X) := Over.homMk U.hom (by simp)

lemma toId_unique {U : Over X} (a b : U ⟶ Over.mk (𝟙 X)) : a = b := by
  refine Over.OverMorphism.ext ?_
  have h₁ := Over.w a
  have h₂ := Over.w b
  simp only [Over.mk_hom] at h₁ h₂
  exact (Category.comp_id _).symm.trans (h₁.trans (h₂.symm.trans (Category.comp_id _)))

lemma res_toId (P : (Over X)ᵒᵖ ⥤ Type w) {U V : Over X} (k : V ⟶ U)
    (m : P.obj (op (Over.mk (𝟙 X)))) :
    P.map k.op (P.map (toId U).op m) = P.map (toId V).op m := by
  rw [map_map, toId_unique (k ≫ toId U) (toId V)]

/-- For two torsors with a section, there is exactly one morphism between them which transforms the
first section into the second one. -/
theorem existsUnique_equivariant (s : TorsorStr G M) (t : TorsorStr G N)
    (m : M.obj.obj (op (Over.mk (𝟙 X)))) (n : N.obj.obj (op (Over.mk (𝟙 X)))) :
    ∃! φ : M ⟶ N, s.Equivariant t φ ∧ φ.hom.app _ m = n := by
  let mr (U : Over X) := M.obj.map (toId U).op m
  let nr (U : Over X) := N.obj.map (toId U).op n
  choose g hg hg' using fun (U : Over X) (q : M.obj.obj (op U)) => s.existsUnique U (mr U) q
  let φ : M ⟶ N := ⟨
    { app := fun U => ↾fun q => t.smul U.unop (g U.unop q) (nr U.unop)
      naturality := fun U V k => by
        ext q
        change t.smul V.unop (g V.unop (M.obj.map k q)) (nr V.unop) =
          N.obj.map k (t.smul U.unop (g U.unop q) (nr U.unop))
        have h₁ : G.obj.map k.unop.left.op (g U.unop q) = g V.unop (M.obj.map k q) := by
          refine hg' _ _ _ ?_
          have h₂ := s.res k.unop (g U.unop q) (mr U.unop)
          rw [hg, res_toId] at h₂
          exact h₂.symm
        rw [← h₁]
        refine Eq.trans ?_ (t.res k.unop (g U.unop q) (nr U.unop)).symm
        rw [res_toId] }⟩
  have hφ : s.Equivariant t φ := fun U a x => by
    change t.smul U (g U (s.smul U a x)) (nr U) = t.smul U a (t.smul U (g U x) (nr U))
    rw [← t.mul_smul, ← hg' U (s.smul U a x) (a * g U x)
      ((s.mul_smul U a (g U x) _).trans (congrArg (s.smul U a) (hg U x)))]
  refine ⟨φ, ⟨hφ, ?_⟩, fun ψ hψ => ?_⟩
  · have h₁ : g (Over.mk (𝟙 X)) m = 1 := by
      refine (hg' _ _ _ ((s.one_smul _ _).trans ?_)).symm
      exact (congrArg (fun k => M.obj.map (Quiver.Hom.op k) m) (toId_unique _ (𝟙 _))).trans
        (map_one M.obj m)
    change t.smul _ (g _ m) (N.obj.map _ n) = n
    rw [h₁, t.one_smul]
    exact (congrArg (fun k => N.obj.map (Quiver.Hom.op k) n) (toId_unique _ (𝟙 _))).trans
      (map_one N.obj n)
  · refine Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
    ext q
    change ψ.hom.app U q = t.smul U.unop (g U.unop q) (nr U.unop)
    have h₁ : ψ.hom.app U (mr U.unop) = nr U.unop := by
      refine (NatTrans.naturality_apply ψ.hom (toId U.unop).op m).trans ?_
      rw [hψ.2]
    rw [← h₁]
    exact (congrArg (ψ.hom.app U) (hg U.unop q)).symm.trans (hψ.1 U.unop _ _)

/-- A morphism of torsors is bijective on the sections. -/
theorem equivariant_bijective {s : TorsorStr G M} {t : TorsorStr G N} {φ : M ⟶ N}
    (h : s.Equivariant t φ) (U : Over X) : Function.Bijective (φ.hom.app (op U)) := by
  have hinj (U : Over X) : Function.Injective (φ.hom.app (op U)) := fun x y hxy => by
    obtain ⟨g, rfl, -⟩ := s.existsUnique U x y
    have h₁ := h U g x
    rw [← hxy] at h₁
    have : g = 1 := (t.existsUnique U (φ.hom.app (op U) x) (φ.hom.app (op U) x)).unique
      h₁.symm (t.one_smul U _)
    rw [this, s.one_smul]
  refine ⟨hinj U, fun q => ?_⟩
  obtain ⟨T, hT, hne⟩ := s.nonempty U
  have hM := (isSheaf_iff_isSheaf_of_type _ _).1 M.property _
    (J.overEquiv_symm_mem_over U T hT)
  have hex (V : Over X) (k : V ⟶ U) (hk : T k.left) :
      ∃ x, φ.hom.app (op V) x = N.obj.map k.op q := by
    obtain ⟨y⟩ := hne V k hk
    obtain ⟨g, hg, -⟩ := t.existsUnique V (φ.hom.app (op V) y) (N.obj.map k.op q)
    exact ⟨s.smul V g y, (h V g y).trans hg⟩
  choose x hx using hex
  obtain ⟨z, hz, -⟩ := hM (fun V k hk => x V k ((Sieve.overEquiv_symm_iff T k).1 hk))
    ((Presieve.compatible_iff_sieveCompatible _).2 fun V W k l hk => hinj _ (by
      rw [hx]
      refine Eq.trans ?_ (NatTrans.naturality_apply φ.hom l.op _).symm
      rw [hx, map_map]))
  refine ⟨z, ?_⟩
  have hN := (isSheaf_iff_isSheaf_of_type _ _).1 N.property _
    (J.overEquiv_symm_mem_over U T hT)
  refine hN.isSeparatedFor.ext fun V k hk => ?_
  refine (NatTrans.naturality_apply φ.hom k.op z).symm.trans ?_
  rw [← hx V k ((Sieve.overEquiv_symm_iff T k).1 hk)]
  exact congrArg _ (hz k hk)

/-- A morphism of torsors has an inverse, which is a morphism of torsors. -/
theorem Equivariant.exists_inverse {s : TorsorStr G M} {t : TorsorStr G N} {φ : M ⟶ N}
    (h : s.Equivariant t φ) : ∃ ψ : N ⟶ M, t.Equivariant s ψ ∧ φ ≫ ψ = 𝟙 M ∧ ψ ≫ φ = 𝟙 N := by
  have h₀ (U : (Over X)ᵒᵖ) : IsIso (φ.hom.app U) :=
    (isIso_iff_bijective _).2 (equivariant_bijective h U.unop)
  have h₁ : IsIso ((sheafToPresheaf _ _).map φ) :=
    NatIso.isIso_of_isIso_app (F := M.obj) (G := N.obj) φ.hom
  have h₂ : IsIso φ := isIso_of_reflects_iso φ (sheafToPresheaf _ _)
  refine ⟨CategoryTheory.inv φ, fun U g x => ?_, IsIso.hom_inv_id φ, IsIso.inv_hom_id φ⟩
  have h₃ (y : N.obj.obj (op U)) :
      φ.hom.app (op U) ((CategoryTheory.inv φ).hom.app (op U) y) = y :=
    ConcreteCategory.congr_hom (congrArg (fun k : N ⟶ N => k.hom.app (op U))
      (IsIso.inv_hom_id φ)) y
  refine (equivariant_bijective h U).1 ?_
  rw [h₃, h, h₃]

end TorsorStr

end Buffalo.Topos.Stack

namespace Buffalo.Topos.Gerbe

open Buffalo.Topos.Stack Pseudofunctor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Sections

variable (G : Sheaf J GrpCat.{w})

/-- The category of the torsors under the restrictions of `G`. -/
abbrev Tors := CoGrothendieck (torsorDisp G).total

variable {G}

/-- The object of `C` over which a torsor lives. -/
abbrev Tors.sh (x : Tors G) : Sheaf (J.over x.base) (Type w) := Disp.Obj.M x.fiber

/-- The action of `G` on a torsor. -/
abbrev Tors.str (x : Tors G) : TorsorStr G x.sh := Disp.Obj.s x.fiber

/-- The sections of a torsor. -/
abbrev Tors.sec (x : Tors G) : Type w := x.sh.obj.obj (op (Over.mk (𝟙 x.base)))

/-- The restriction of a section of `x` along `f : V ⟶ p(x)`. -/
def Tors.rs (x : Tors G) {V : C} (f : V ⟶ x.base) (e : x.sec) :
    x.sh.obj.obj (op ((Over.map f).obj (Over.mk (𝟙 V)))) :=
  x.sh.obj.map (TorsorStr.toId _).op e

/-- The morphism of sheaves underlying an arrow. -/
abbrev Tors.mor {x y : Tors G} (φ : y ⟶ x) :
    y.sh ⟶ (J.overMapPullback (Type w) φ.base).obj x.sh := Disp.Mor.φ φ.fiber

lemma Tors.mor_equivariant {x y : Tors G} (φ : y ⟶ x) :
    y.str.Equivariant (x.str.pull φ.base) (Tors.mor φ) := Disp.Mor.h φ.fiber

/-- The image of a section. -/
def Tors.ev {x y : Tors G} (φ : y ⟶ x) (e : y.sec) :
    x.sh.obj.obj (op ((Over.map φ.base).obj (Over.mk (𝟙 y.base)))) :=
  (Tors.mor φ).hom.app (op (Over.mk (𝟙 y.base))) e

lemma Tors.ev_bijective {x y : Tors G} (φ : y ⟶ x) : Function.Bijective (Tors.ev φ) :=
  TorsorStr.equivariant_bijective (Tors.mor_equivariant φ) _

/-- The restriction of the sections along an arrow of the category of the torsors. -/
noncomputable def Tors.res {x y : Tors G} (φ : y ⟶ x) (e : x.sec) : y.sec :=
  ((Tors.ev_bijective φ).2 (x.rs φ.base e)).choose

lemma Tors.ev_res {x y : Tors G} (φ : y ⟶ x) (e : x.sec) :
    Tors.ev φ (Tors.res φ e) = x.rs φ.base e :=
  ((Tors.ev_bijective φ).2 (x.rs φ.base e)).choose_spec

lemma Tors.res_eq_iff {x y : Tors G} (φ : y ⟶ x) (e : x.sec) (e' : y.sec) :
    Tors.res φ e = e' ↔ Tors.ev φ e' = x.rs φ.base e := by
  rw [← Tors.ev_res φ e]
  exact ⟨fun h => h ▸ rfl, fun h => ((Tors.ev_bijective φ).1 h).symm⟩

lemma Tors.ev_comp {x y z : Tors G} (φ : y ⟶ x) (ψ : z ⟶ y) (e : z.sec) :
    Tors.ev (ψ ≫ φ) e = x.sh.obj.map (Over.homMk (𝟙 _) (by simp) :
      (Over.map (ψ.base ≫ φ.base)).obj (Over.mk (𝟙 z.base)) ⟶
        (Over.map φ.base).obj ((Over.map ψ.base).obj (Over.mk (𝟙 z.base)))).op
          ((Tors.mor φ).hom.app (op ((Over.map ψ.base).obj (Over.mk (𝟙 z.base))))
            (Tors.ev ψ e)) :=
  ConcreteCategory.congr_hom (ps_mapComp_inv φ.base.op.toLoc ψ.base.op.toLoc x.sh
    (Over.mk (𝟙 z.base))) _

variable (G) in
/-- The sections of the torsors. -/
noncomputable def torsorSections :
    Sections (CoGrothendieck.forget (torsorDisp G).total) G.obj J where
  Γ := Tors.sec
  smul {x} g e := (Tors.str x).smul (Over.mk (𝟙 x.base)) g e
  mul_smul {x} g h e := (Tors.str x).mul_smul _ g h e
  res := Tors.res
  res_comp {x y z} φ ψ e := by
    refine (Tors.res_eq_iff _ _ _).2 ?_
    rw [Tors.ev_comp, Tors.ev_res]
    have h₁ : (Tors.mor φ).hom.app (op ((Over.map ψ.base).obj (Over.mk (𝟙 z.base))))
        (Tors.rs y ψ.base (Tors.res φ e)) = (Tors.sh x).obj.map ((Over.map φ.base).map
          (TorsorStr.toId _)).op (Tors.ev φ (Tors.res φ e)) :=
      NatTrans.naturality_apply (Tors.mor φ).hom _ _
    rw [h₁, Tors.ev_res]
    change (Tors.sh x).obj.map _ ((Tors.sh x).obj.map _ ((Tors.sh x).obj.map _ e)) =
      (Tors.sh x).obj.map _ e
    rw [map_map, map_map, TorsorStr.toId_unique (_ ≫ _) (TorsorStr.toId _)]
    rfl
  res_smul {x y} φ g e := by
    refine (Tors.res_eq_iff _ _ _).2 ?_
    refine (Tors.mor_equivariant φ (Over.mk (𝟙 y.base)) (G.obj.map φ.base.op g) _).trans ?_
    refine (congrArg _ (Tors.ev_res φ e)).trans ?_
    refine Eq.trans ?_ ((Tors.str x).res _ g e).symm
    have h : G.obj.map φ.base.op g =
        G.obj.map (TorsorStr.toId ((Over.map φ.base).obj (Over.mk (𝟙 y.base)))).left.op g :=
      congrArg (fun k => G.obj.map (Quiver.Hom.op k) g) (Category.id_comp φ.base).symm
    exact congrArg (fun k => (Tors.str x).smul ((Over.map φ.base).obj (Over.mk (𝟙 y.base))) k
      (Tors.rs x φ.base e)) h
  torsor {x} e e' := (Tors.str x).existsUnique _ e e'
  hom {x y} f e e' := by
    obtain ⟨φ, ⟨h₁, h₂⟩, h₃⟩ := TorsorStr.existsUnique_equivariant (Tors.str y)
      ((Tors.str x).pull f) e' (Tors.rs x f e)
    refine ⟨⟨f, ⟨φ, h₁⟩⟩, ⟨rfl, (Tors.res_eq_iff _ _ _).2 h₂⟩, ?_⟩
    rintro ⟨f', ψ⟩ ⟨h₄, h₅⟩
    obtain rfl : f' = f := h₄
    have : Disp.Mor.φ ψ = φ := h₃ _ ⟨Disp.Mor.h ψ, (Tors.res_eq_iff _ _ _).1 h₅⟩
    subst this
    rfl
  exists_section x := by
    obtain ⟨T, hT, h⟩ := (Tors.str x).nonempty (Over.mk (𝟙 x.base))
    refine ⟨T, hT, fun y φ hφ => ?_⟩
    obtain ⟨e⟩ := h ((Over.map φ.base).obj (Over.mk (𝟙 y.base))) (TorsorStr.toId _) (by
      change T (𝟙 _ ≫ φ.base)
      rw [Category.id_comp]
      exact hφ)
    exact ⟨((Tors.ev_bijective φ).2 e).choose⟩

end Sections

section Gerbe

variable (G : Sheaf J GrpCat.{w})

/-- The morphisms of torsors are isomorphisms. -/
theorem isGroupoid_torsors (X : LocallyDiscrete Cᵒᵖ) : IsGroupoid ((torsorDisp G).total.obj X) where
  all_isIso {P Q} f := by
    obtain ⟨ψ, h, h₁, h₂⟩ := TorsorStr.Equivariant.exists_inverse (Disp.Mor.h f)
    exact ⟨⟨(⟨ψ, h⟩ : Disp.Mor _ Q P), Disp.Mor.ext h₁, Disp.Mor.ext h₂⟩⟩

end Gerbe

section Neutral

variable (G : Sheaf J GrpCat.{max u v})

/-- The category of the torsors is fibred in groupoids. -/
theorem torsors_isFiberedInGroupoids :
    (CoGrothendieck.forget (torsorDisp G).total).IsFiberedInGroupoids := by
  refine Functor.IsFiberedInGroupoids.mk' fun X => ?_
  have := isGroupoid_torsors G ⟨op X⟩
  have := CoGrothendieck.isEquivalence_fiberFunctor.{v, u, max u v, max u v + 1}
    (torsorDisp G).total X
  exact isGroupoid_of_reflects_iso
    (CoGrothendieck.fiberFunctor (torsorDisp G).total X).asEquivalence.inverse

/-- The trivial torsor over `X`: the sheaf `G` with its left translations. -/
def trivialStr (X : C) : TorsorStr G (underlying G X) where
  smul U (g x : G.obj.obj (op U.left)) := g * x
  one_smul U (x : G.obj.obj (op U.left)) := one_mul x
  mul_smul U g h (x : G.obj.obj (op U.left)) := mul_assoc g h x
  res m g x := map_mul (G.obj.map m.left.op).hom g x
  existsUnique U (x y : G.obj.obj (op U.left)) :=
    ⟨y * x⁻¹, inv_mul_cancel_right y x, fun _ hg => eq_mul_inv_of_mul_eq hg⟩
  nonempty _ := ⟨⊤, J.top_mem _, fun V _ _ => ⟨(1 : G.obj.obj (op V.left))⟩⟩

/-- URU5jgTvjhU-27549 (7:39:09) [def] The gerbe of the torsors under `G`, with its banding by
`G`. -/
@[buffalo "URU5jgTvjhU-27549"]
noncomputable def torsorGerbe : BandedGerbe.{max u v, v, u, max u v, max u v + 1} J G.obj where
  S := Tors G
  p := CoGrothendieck.forget (torsorDisp G).total
  isFiberedInGroupoids := torsors_isFiberedInGroupoids G
  isStack := (CoGrothendieck.isStack_forget_iff.{v, u, max u v, max u v + 1} _ J).2
    (torsors_isStack G)
  locallyNonempty _ := ⟨⊤, J.top_mem _, fun V _ _ =>
    ⟨⟨⟨V, ⟨underlying G V, trivialStr G V⟩⟩, rfl⟩⟩⟩
  locallyConnected := (torsorSections G).locallyConnected (torsors_isFiberedInGroupoids G)
  band := (torsorSections G).banding (torsors_isFiberedInGroupoids G)

/-- The class of the gerbe of the torsors under `G`. The set `H2 J G` with this element is a
pointed set. The element is attached to `G`, not to its band. -/
noncomputable def neutral : H2.{max u v, v, u, max u v} J G.obj := (torsorGerbe G).cl

end Neutral

end Buffalo.Topos.Gerbe
