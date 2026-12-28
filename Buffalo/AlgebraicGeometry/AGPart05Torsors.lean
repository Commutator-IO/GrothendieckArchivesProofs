/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.Topology.Sheaves.Cohomology.Torsors.GeneratorTorsorOfAnInvertibleModule
import Grothendieck.Attr

/-!
# Torsors under the multiplicative group and locally free modules of rank one

Let `X` be a ringed space. To a locally free module `L` of rank one corresponds the sheaf
`Isom(𝒪_X, L)`, whose sections over `U` are the sections `s` of `L` over `U` such that `r ↦ r • s`
is an isomorphism from `𝒪_U` to `L|_U`; it is a torsor under the sheaf `𝒪_Xˣ` of the sections of the
multiplicative group. The Stacks library constructs this torsor and proves that every torsor under
`𝒪_Xˣ` is of this form, if the stalks of `𝒪_X` are local rings.

We prove that a morphism `φ : Isom(𝒪_X, L) ⟶ Isom(𝒪_X, N)` of torsors is induced by a unique
isomorphism `L ≅ N`: locally it sends `r • s` to `r • φ s`, which does not depend on the generator
`s`. Hence `L ↦ Isom(𝒪_X, L)` is an equivalence of categories.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Cohomology Stacks.Cohomology.Generators Stacks.SpaceTorsor

universe u

noncomputable section

namespace Buffalo.AG.Part05

theorem eq_iSup_inf {X : TopCat.{u}} (U : Opens X) {W : X → Opens X} (hW : ∀ x, x ∈ W x) :
    U = ⨆ x, U ⊓ W x := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun x ↦ inf_le_left)
  have h : x ∈ U ⊓ W x := ⟨hx, hW x⟩
  exact Opens.mem_iSup.2 ⟨x, h⟩

/-! ### Morphisms of torsors are bijective -/

section Torsor

variable {X : TopCat.{u}} {H : TopCat.Sheaf AddCommGrpCat.{u} X} {F F' : SheafTorsor.Torsor X H}
  (φ : TorsorHom F.action F'.action)

theorem torsorHom_ext {φ ψ : TorsorHom F.action F'.action}
    (h : ∀ U (s : F.F.obj U), φ.app U s = ψ.app U s) : φ = ψ := by
  obtain ⟨⟨a, _⟩, _⟩ := φ
  obtain ⟨⟨b, _⟩, _⟩ := ψ
  obtain rfl : a = b := funext fun U ↦ funext fun s ↦ h U s
  rfl

theorem torsorHom_injective (U : Opens X) : Function.Injective (φ.app U) := by
  intro s t h
  obtain ⟨g, hg, -⟩ := (F.isTorsor.1 U ⟨s⟩).2 s t
  obtain ⟨g', -, hg'⟩ := (F'.isTorsor.1 U ⟨φ.app U s⟩).2 (φ.app U s) (φ.app U s)
  have h1 : g = g' := hg' g ((φ.map_act g s).symm.trans ((congrArg (φ.app U) hg).trans h.symm))
  have h2 : 1 = g' := hg' 1 (F'.action.one_act _)
  exact ((F.action.one_act s).symm.trans (by rw [h1.trans h2.symm])).trans hg

theorem torsorHom_bijective (U : Opens X) : Function.Bijective (φ.app U) := by
  refine ⟨torsorHom_injective φ U, fun t ↦ ?_⟩
  have hF : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ Nonempty (F.F.obj W) := F.isTorsor.2
  choose W hW s using hF
  let s' : ∀ x, F.F.obj (W x) := fun x ↦ (s x).some
  let V : X → Opens X := fun x ↦ U ⊓ W x
  have hV : ∀ x, V x ≤ U := fun x ↦ inf_le_left
  have hc : U = ⨆ x, V x := eq_iSup_inf U hW
  have h1 : ∀ x, ∃ a : F.F.obj (V x), φ.app _ a = F'.F.res (hV x) t := fun x ↦ by
    let b : F.F.obj (V x) := F.F.res inf_le_right (s' x)
    obtain ⟨g, hg, -⟩ := (F'.isTorsor.1 (V x) ⟨φ.app _ b⟩).2 (φ.app _ b) (F'.F.res (hV x) t)
    exact ⟨F.action.act g b, (φ.map_act g b).trans hg⟩
  choose a ha using h1
  obtain ⟨c, hc'⟩ := (F.F.isSheaf U X V hV hc).2 ⟨a, fun i j Z hi hj ↦ torsorHom_injective φ Z (by
    rw [φ.naturality, φ.naturality, ha, ha, F'.F.res_comp, F'.F.res_comp])⟩
  refine ⟨c, (F'.F.isSheaf U X V hV hc).1 (Subtype.ext (funext fun i ↦ ?_))⟩
  have h2 : F.F.res (hV i) c = a i := congrFun (congrArg Subtype.val hc') i
  exact (φ.naturality (hV i) c).symm.trans ((congrArg _ h2).trans (ha i))

/-- The identity of a torsor. -/
def torsorId (F : SheafTorsor.Torsor X H) : TorsorHom F.action F.action where
  app _ s := s
  naturality _ _ := rfl
  map_act _ _ := rfl

/-- The composition of morphisms of torsors. -/
def torsorComp {F'' : SheafTorsor.Torsor X H} (φ : TorsorHom F.action F'.action)
    (ψ : TorsorHom F'.action F''.action) : TorsorHom F.action F''.action where
  app U s := ψ.app U (φ.app U s)
  naturality h s := (congrArg _ (φ.naturality h s)).trans (ψ.naturality h _)
  map_act g s := (congrArg _ (φ.map_act g s)).trans (ψ.map_act g _)

/-- The inverse of a morphism of torsors. -/
def torsorInv : TorsorHom F'.action F.action where
  app U := (Equiv.ofBijective _ (torsorHom_bijective φ U)).symm
  naturality {U V} h s := by
    obtain ⟨t, rfl⟩ := (torsorHom_bijective φ U).2 s
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_symm_apply_apply]
    exact (φ.naturality h t).symm
  map_act {U} g s := by
    obtain ⟨t, rfl⟩ := (torsorHom_bijective φ U).2 s
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_symm_apply_apply]
    exact (φ.map_act g t).symm

theorem torsorInv_app_app (U : Opens X) (s : F.F.obj U) :
    (torsorInv φ).app U (φ.app U s) = s :=
  Equiv.ofBijective_symm_apply_apply (φ.app U) (torsorHom_bijective φ U) s

theorem app_torsorInv_app (U : Opens X) (s : F'.F.obj U) :
    φ.app U ((torsorInv φ).app U s) = s :=
  Equiv.ofBijective_apply_symm_apply (φ.app U) (torsorHom_bijective φ U) s

end Torsor

/-! ### Modules -/

section Module

variable {X : RingedSpace.{u, u}} {L N : SheafOfModules.{u} (structureSheaf X.sheaf)}


variable (L) in
theorem res_res {U V W : Opens X} (h : V ≤ U) (k : W ≤ V) (m : L.val.obj (op U)) :
    L.val.restrictₛₗ (homOfLE k).op (L.val.restrictₛₗ (homOfLE h).op m) =
      L.val.restrictₛₗ (homOfLE (k.trans h)).op m := by
  change L.val.map (homOfLE k).op (L.val.map (homOfLE h).op m) =
    L.val.map (homOfLE (k.trans h)).op m
  rw [← L.val.map_comp_apply]
  congr 1

variable (L) in
theorem res_self {U : Opens X} (m : L.val.obj (op U)) :
    L.val.restrictₛₗ (homOfLE (le_refl U)).op m = m := by
  rw [PresheafOfModules.restrictₛₗ_apply,
    L.val.congr_map_apply (congrArg Quiver.Hom.op (homOfLE_refl (le_refl U))) m]
  simp

variable (L) in
theorem eq_of_res {W : Opens X} {ι : Type u} {V : ι → Opens X} (hV : ∀ i, V i ≤ W)
    (hc : W = ⨆ i, V i) {m n : L.val.obj (op W)}
    (h : ∀ i, L.val.restrictₛₗ (homOfLE (hV i)).op m = L.val.restrictₛₗ (homOfLE (hV i)).op n) :
    m = n := by
  subst hc
  have hM := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (moduleSectionsAddSheaf X L).obj).1
    (moduleSectionsAddSheaf X L).property
  obtain ⟨_, _, hu⟩ := hM V (fun i ↦ L.val.restrictₛₗ (homOfLE (hV i)).op m) fun i j ↦
    (res_res L (hV i) inf_le_left m).trans (res_res L (hV j) inf_le_right m).symm
  exact (hu m fun _ ↦ rfl).trans (hu n fun i ↦ (h i).symm).symm

variable (L) in
theorem exists_res {W : Opens X} {ι : Type u} {V : ι → Opens X} (hV : ∀ i, V i ≤ W)
    (hc : W = ⨆ i, V i) (m : ∀ i, L.val.obj (op (V i)))
    (h : ∀ i j, L.val.restrictₛₗ (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (m i) =
      L.val.restrictₛₗ (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (m j)) :
    ∃ n : L.val.obj (op W), ∀ i, L.val.restrictₛₗ (homOfLE (hV i)).op n = m i := by
  subst hc
  have hM := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (moduleSectionsAddSheaf X L).obj).1
    (moduleSectionsAddSheaf X L).property
  obtain ⟨n, hn, _⟩ := hM V m h
  exact ⟨n, hn⟩

theorem generator_bijective {V : Opens X} (s : GeneratorSections X L V) :
    Function.Bijective fun r : (structureSheaf X.sheaf).obj.obj (op V) ↦ r • s.val := by
  have h := s.property V le_rfl
  rwa [res_self] at h

theorem hom_res (f : L ⟶ N) {U V : Opens X} (h : V ≤ U) (x : L.val.obj (op U)) :
    f.val.app (op V) (L.val.restrictₛₗ (homOfLE h).op x) =
      N.val.restrictₛₗ (homOfLE h).op (f.val.app (op U) x) :=
  congrArg (fun m ↦ m.hom x) (f.val.naturality (homOfLE h).op)

/-- The morphism of torsors `Isom(𝒪_X, L) ⟶ Isom(𝒪_X, N)` defined by an isomorphism `L ≅ N`. -/
def generatorMap (e : L ≅ N) :
    TorsorHom (generatorSectionsAction X L) (generatorSectionsAction X N) where
  app U s := ⟨e.hom.val.app (op U) s.val, fun V h ↦ by
    have h1 : (fun r : (structureSheaf X.sheaf).obj.obj (op V) ↦
        r • N.val.restrictₛₗ (homOfLE h).op (e.hom.val.app (op U) s.val)) =
        fun r ↦ e.hom.val.app (op V) (r • L.val.restrictₛₗ (homOfLE h).op s.val) := by
      funext r
      rw [(e.hom.val.app (op V)).hom.map_smul, hom_res]
    rw [h1]
    exact (moduleIso_app_bijective X e V).comp (s.property V h)⟩
  naturality h s := Subtype.ext (hom_res e.hom h s.val)
  map_act _ s := Subtype.ext ((e.hom.val.app (op _)).hom.map_smul _ s.val)

variable (φ : TorsorHom (generatorSectionsAction X L) (generatorSectionsAction X N))

/-- The image of a generator by a morphism of torsors. -/
abbrev im {U : Opens X} (s : GeneratorSections X L U) : N.val.obj (op U) :=
  Subtype.val (p := fun s : N.val.obj (op U) ↦ ∀ (V : Opens X) (h : V ≤ U),
    Function.Bijective (fun r : (structureSheaf X.sheaf).obj.obj (op V) =>
      r • N.val.restrictₛₗ (homOfLE h).op s)) (φ.app U s)

theorem im_restrict {U V : Opens X} (h : V ≤ U) (s : GeneratorSections X L U) :
    im φ (generatorSectionsRestrict X L h s) = N.val.restrictₛₗ (homOfLE h).op (im φ s) :=
  congrArg Subtype.val (φ.naturality h s)

theorem im_smul {U : Opens X} (f : ((structureSheaf X.sheaf).obj.obj (op U))ˣ)
    (s : GeneratorSections X L U) :
    im φ (generatorSectionsSmul X L U f s) =
      (f : (structureSheaf X.sheaf).obj.obj (op U)) • im φ s :=
  congrArg Subtype.val (φ.map_act (Multiplicative.ofAdd (Additive.ofMul f)) s)

/-- `r • φ s` only depends on `r • s`. -/
theorem smul_im_eq {U : Opens X} {s t : GeneratorSections X L U}
    {r q : (structureSheaf X.sheaf).obj.obj (op U)} (h : r • s.val = q • t.val) :
    r • im φ s = q • im φ t := by
  obtain ⟨f, hf, -⟩ := generatorSections_unique_unit X L U s t
  subst hf
  have h1 : r = q * f := (generator_bijective s).1 (h.trans (mul_smul q _ s.val).symm)
  rw [im_smul, h1, mul_smul]

/-- The section `y` of `N` is the image of the section `x` of `L` by the morphism of modules which
extends `φ`. -/
def IsExt {U : Opens X} (x : L.val.obj (op U)) (y : N.val.obj (op U)) : Prop :=
  ∀ (V : Opens X) (h : V ≤ U) (s : GeneratorSections X L V)
    (r : (structureSheaf X.sheaf).obj.obj (op V)), L.val.restrictₛₗ (homOfLE h).op x = r • s.val →
    N.val.restrictₛₗ (homOfLE h).op y = r • im φ s

variable {φ}

theorem IsExt.res {U V : Opens X} {x : L.val.obj (op U)} {y : N.val.obj (op U)}
    (h : IsExt φ x y) (hV : V ≤ U) :
    IsExt φ (L.val.restrictₛₗ (homOfLE hV).op x) (N.val.restrictₛₗ (homOfLE hV).op y) := by
  intro W hW s r hr
  rw [res_res] at hr ⊢
  exact h W _ s r hr

theorem IsExt.add {U : Opens X} {x x' : L.val.obj (op U)} {y y' : N.val.obj (op U)}
    (h : IsExt φ x y) (h' : IsExt φ x' y') : IsExt φ (x + x') (y + y') := by
  intro V hV s r hr
  obtain ⟨a, ha⟩ := (generator_bijective s).2 (L.val.restrictₛₗ (homOfLE hV).op x)
  obtain ⟨b, hb⟩ := (generator_bijective s).2 (L.val.restrictₛₗ (homOfLE hV).op x')
  have h1 : r = a + b := (generator_bijective s).1 (by
    refine hr.symm.trans ((map_add _ x x').trans ?_)
    rw [← ha, ← hb]
    exact (add_smul a b s.val).symm)
  rw [map_add, h V hV s a ha.symm, h' V hV s b hb.symm, h1, add_smul]

theorem IsExt.smul {U : Opens X} {x : L.val.obj (op U)} {y : N.val.obj (op U)}
    (h : IsExt φ x y) (c : (structureSheaf X.sheaf).obj.obj (op U)) :
    IsExt φ (c • x) (c • y) := by
  intro V hV s r hr
  obtain ⟨a, ha⟩ := (generator_bijective s).2 (L.val.restrictₛₗ (homOfLE hV).op x)
  have h1 : r = (structureSheaf X.sheaf).obj.map (homOfLE hV).op c * a :=
    (generator_bijective s).1 (by
      refine hr.symm.trans ((LinearMap.map_smulₛₗ _ c x).trans ?_)
      rw [← ha]
      exact (mul_smul _ a s.val).symm)
  refine (LinearMap.map_smulₛₗ _ c y).trans ?_
  rw [h V hV s a ha.symm, h1, mul_smul]

variable (φ)

/-- An open covering of `U` with generators of `L`. -/
theorem exists_cover (hL : ∀ x : X, (generatorSectionsPresheaf X L).StalkNonempty x)
    (U : Opens X) : ∃ (V : X → Opens X) (_ : ∀ i, V i ≤ U) (_ : ∀ i, GeneratorSections X L (V i)),
      U = ⨆ i, V i := by
  have hL' : ∀ x : X, ∃ W : Opens X, x ∈ W ∧ Nonempty (GeneratorSections X L W) := hL
  choose W hW s using hL'
  exact ⟨fun x ↦ U ⊓ W x, fun x ↦ inf_le_left,
    fun x ↦ generatorSectionsRestrict X L inf_le_right (s x).some,
    eq_iSup_inf U hW⟩

theorem existsUnique_isExt (hL : ∀ x : X, (generatorSectionsPresheaf X L).StalkNonempty x)
    {U : Opens X} (x : L.val.obj (op U)) : ∃! y : N.val.obj (op U), IsExt φ x y := by
  obtain ⟨V, hV, s, hc⟩ := exists_cover hL U
  choose r hr using fun i ↦ (generator_bijective (s i)).2 (L.val.restrictₛₗ (homOfLE (hV i)).op x)
  have hr' : ∀ i (W : Opens X) (h : W ≤ V i),
      L.val.restrictₛₗ (homOfLE (h.trans (hV i))).op x =
        (structureSheaf X.sheaf).obj.map (homOfLE h).op (r i) •
          (generatorSectionsRestrict X L h (s i)).val := fun i W h ↦ by
    rw [← res_res L (hV i) h, ← hr i]
    exact LinearMap.map_smulₛₗ _ _ _
  have him : ∀ i (W : Opens X) (h : W ≤ V i),
      N.val.restrictₛₗ (homOfLE h).op (r i • im φ (s i)) =
        (structureSheaf X.sheaf).obj.map (homOfLE h).op (r i) •
          im φ (generatorSectionsRestrict X L h (s i)) := fun i W h ↦ by
    rw [im_restrict]
    exact LinearMap.map_smulₛₗ _ _ _
  obtain ⟨y, hy⟩ := exists_res N hV hc (fun i ↦ r i • im φ (s i)) fun i j ↦ by
    rw [him, him]
    exact smul_im_eq φ ((hr' i _ inf_le_left).symm.trans (hr' j _ inf_le_right))
  refine ⟨y, fun W hW t q hq ↦ ?_, fun y' hy' ↦ eq_of_res N hV hc fun i ↦ ?_⟩
  · refine eq_of_res N (V := fun i ↦ W ⊓ V i) (fun i ↦ inf_le_left) (le_antisymm (fun z hz ↦ ?_)
      (iSup_le fun i ↦ inf_le_left)) fun i ↦ ?_
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hc ▸ hW hz)
      exact Opens.mem_iSup.2 ⟨i, hz, hi⟩
    · rw [res_res, ← res_res N (hV i) inf_le_right, hy, him]
      refine Eq.trans ?_ (LinearMap.map_smulₛₗ _ q (im φ t)).symm
      rw [← im_restrict]
      refine smul_im_eq φ ((hr' i _ inf_le_right).symm.trans ?_)
      rw [← res_res L hW inf_le_left, hq]
      exact LinearMap.map_smulₛₗ _ _ _
  · rw [hy, hy' (V i) (hV i) (s i) (r i) (hr i).symm]

/-- The morphism of modules which extends a morphism of torsors. -/
def extHom (hL : ∀ x : X, (generatorSectionsPresheaf X L).StalkNonempty x) : L ⟶ N where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := fun x ↦ (existsUnique_isExt φ hL x).choose
          map_add' := fun x x' ↦ ((existsUnique_isExt φ hL (x + x')).choose_spec.2 _
            ((existsUnique_isExt φ hL x).choose_spec.1.add
              (existsUnique_isExt φ hL x').choose_spec.1)).symm
          map_smul' := fun c x ↦ ((existsUnique_isExt φ hL (c • x)).choose_spec.2 _
            ((existsUnique_isExt φ hL x).choose_spec.1.smul c)).symm }
      naturality := fun {U V} f ↦ by
        ext x
        exact ((existsUnique_isExt φ hL _).choose_spec.2 _
          ((existsUnique_isExt φ hL x).choose_spec.1.res f.unop.le)).symm }

theorem isExt_extHom (hL : ∀ x : X, (generatorSectionsPresheaf X L).StalkNonempty x)
    {U : Opens X} (x : L.val.obj (op U)) : IsExt φ x ((extHom φ hL).val.app (op U) x) :=
  (existsUnique_isExt φ hL x).choose_spec.1

theorem extHom_generator (hL : ∀ x : X, (generatorSectionsPresheaf X L).StalkNonempty x)
    {U : Opens X} (s : GeneratorSections X L U) :
    (extHom φ hL).val.app (op U) s.val = im φ s := by
  have h := isExt_extHom φ hL s.val U le_rfl s 1 (by rw [res_self, one_smul])
  rwa [res_self, one_smul] at h

/-- Two morphisms of modules are equal if they agree on the generators. -/
theorem hom_ext_generator (hL : ∀ x : X, (generatorSectionsPresheaf X L).StalkNonempty x)
    {f g : L ⟶ N} (h : ∀ (U : Opens X) (s : GeneratorSections X L U),
      f.val.app (op U) s.val = g.val.app (op U) s.val) : f = g := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext
    (LinearMap.ext fun x ↦ ?_))
  obtain ⟨V, hV, s, hc⟩ := exists_cover hL U.unop
  refine eq_of_res N hV hc fun i ↦ ?_
  obtain ⟨r, hr⟩ := (generator_bijective (s i)).2 (L.val.restrictₛₗ (homOfLE (hV i)).op x)
  refine (hom_res f (hV i) x).symm.trans (Eq.trans ?_ (hom_res g (hV i) x))
  rw [← hr, (f.val.app _).hom.map_smul, (g.val.app _).hom.map_smul]
  exact congrArg _ (h _ _)

end Module

/-! ### The equivalence -/

variable (X : RingedSpace.{u, u})

/-- The locally free modules of rank one on a ringed space. -/
structure LineBundle where
  /-- The sheaf of modules. -/
  sheaf : SheafOfModules.{u} (structureSheaf X.sheaf)
  /-- It is locally free of rank one. -/
  isLocallyFree : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (C := Opens X)
    (J := Opens.grothendieckTopology X) sheaf 1

attribute [instance] LineBundle.isLocallyFree

/-- The torsors under the sheaf `𝒪_Xˣ` of the sections of the multiplicative group. -/
structure UnitsTorsor where
  /-- The torsor. -/
  torsor : SheafTorsor.Torsor X (unitsSheaf X)

variable {X}

/-- The locally free modules of rank one and their isomorphisms. -/
instance : Category (LineBundle X) where
  Hom L N := L.sheaf ≅ N.sheaf
  id L := Iso.refl L.sheaf
  comp e f := e ≪≫ f

/-- The torsors under `𝒪_Xˣ` and their morphisms, which are all isomorphisms. -/
instance : Category (UnitsTorsor X) where
  Hom F F' := TorsorHom F.torsor.action F'.torsor.action
  id F := torsorId F.torsor
  comp φ ψ := torsorComp φ ψ

variable (X) in
/-- The functor which sends a locally free module `L` of rank one to the torsor `Isom(𝒪_X, L)`. -/
def isomFunctor : LineBundle X ⥤ UnitsTorsor X where
  obj L := ⟨(generatorTorsor X L.sheaf).toTorsor⟩
  map {L N} e := generatorMap (L := L.sheaf) (N := N.sheaf) e
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (isomFunctor X).Faithful where
  map_injective {L N} e f h := by
    refine Iso.ext (hom_ext_generator (generatorSectionsAction_stalkNonempty X L.sheaf)
      fun U s ↦ ?_)
    exact congrArg (fun φ : TorsorHom (generatorSectionsAction X L.sheaf)
      (generatorSectionsAction X N.sheaf) ↦ im φ s) h

instance : (isomFunctor X).Full where
  map_surjective {L N} φ := by
    let hL := generatorSectionsAction_stalkNonempty X L.sheaf
    let hN := generatorSectionsAction_stalkNonempty X N.sheaf
    let φ' : TorsorHom (generatorSectionsAction X L.sheaf) (generatorSectionsAction X N.sheaf) := φ
    let ψ : TorsorHom (generatorSectionsAction X N.sheaf) (generatorSectionsAction X L.sheaf) :=
      torsorInv (F := (generatorTorsor X L.sheaf).toTorsor)
        (F' := (generatorTorsor X N.sheaf).toTorsor) φ
    let e : L.sheaf ≅ N.sheaf :=
      { hom := extHom φ' hL
        inv := extHom ψ hN
        hom_inv_id := hom_ext_generator hL fun U s ↦ by
          refine (congrArg _ (extHom_generator φ' hL s)).trans
            ((extHom_generator ψ hN (φ'.app U s)).trans ?_)
          exact congrArg Subtype.val (torsorInv_app_app
            (F := (generatorTorsor X L.sheaf).toTorsor)
            (F' := (generatorTorsor X N.sheaf).toTorsor) φ U s)
        inv_hom_id := hom_ext_generator hN fun U s ↦ by
          refine (congrArg _ (extHom_generator ψ hN s)).trans
            ((extHom_generator φ' hL (ψ.app U s)).trans ?_)
          exact congrArg Subtype.val (app_torsorInv_app
            (F := (generatorTorsor X L.sheaf).toTorsor)
            (F' := (generatorTorsor X N.sheaf).toTorsor) φ U s) }
    exact ⟨e, torsorHom_ext fun U s ↦ Subtype.ext (extHom_generator φ' hL s)⟩

instance [∀ x : X, IsLocalRing (X.presheaf.stalk x)] : (isomFunctor X).EssSurj where
  mem_essImage F := by
    let D := torsorCoverData X F.torsor
    let φ := torsorAssociatedGeneratorTorsorHom D
    exact ⟨⟨torsorAssociatedSheafOfModules D, inferInstance⟩,
      ⟨{ hom := φ
         inv := torsorInv φ
         hom_inv_id := torsorHom_ext (torsorInv_app_app φ)
         inv_hom_id := torsorHom_ext (app_torsorInv_app φ) }⟩⟩

/-- **On a ringed space whose stalks are local rings, `L ↦ Isom(𝒪_X, L)` is an equivalence from the
locally free modules of rank one to the torsors under `𝒪_Xˣ`.** -/
theorem isEquivalence_isomFunctor (X : RingedSpace.{u, u})
    [∀ x : X, IsLocalRing (X.presheaf.stalk x)] : (isomFunctor X).IsEquivalence where

/-- thSz9ZHDK9o-30966 (8:36:06) [prop] **The torsors under the multiplicative group over a scheme
`S` are equivalent to the locally free sheaves of rank one on `S`, by `L ↦ Isom(𝒪_S, L)`.** The
torsors are those of the Zariski topology, under the sheaf `U ↦ 𝒪_S(U)ˣ` of the sections of the
multiplicative group, and the morphisms on both sides are the isomorphisms. -/
@[buffalo "thSz9ZHDK9o-30966"]
theorem isEquivalence_isomFunctor_scheme (S : Scheme.{u}) :
    (isomFunctor S.toRingedSpace).IsEquivalence :=
  have (x : S.toRingedSpace) : IsLocalRing (S.toRingedSpace.presheaf.stalk x) :=
    inferInstanceAs (IsLocalRing (S.presheaf.stalk x))
  isEquivalence_isomFunctor _

end Buffalo.AG.Part05
