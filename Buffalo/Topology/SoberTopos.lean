/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EquivariantInverseImage
public import Buffalo.Topology.EquivariantPoints
public import Buffalo.CategoryTheory.ToposRepresentability
import Grothendieck.Attr

/-!
# Buffalo, topos theory: morphisms of topoi between sober spaces are continuous maps

## Main results

* `exists_iso_stalk`: for `Y` quasi-sober, each functor `Sh(Y) → Set` commuting with colimits and
  finite limits is a stalk functor;
* `exists_dir_iso`: for `Y` quasi-sober, the direct image of each morphism of topoi
  `Sh(X) → Sh(Y)` is the direct image by a continuous map, and `exists_unique_pullback_iso`;
* `homtopEquiv`: for `Y` sober, `Homtop(Sh(X), Sh(Y))` is equivalent to the set of continuous maps
  ordered by pointwise specialization.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 8:27:51, 8:33:13, 11:01:29, and
  video `PqCQM3Pcl6Q`, 0:10:40, 0:37:03
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TypeCat

namespace Buffalo.Topos.Sober

open Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Etale
  Buffalo.Topos.Equivariant

noncomputable section

variable {X Y : TopCat.{u}}

instance (Z : Type u) [TopologicalSpace Z] : ContinuousConstSMul PUnit.{u + 1} Z :=
  ⟨fun _ => continuous_id⟩

/-- The stalk functor at `x` on the sheaves of sets. -/
abbrev stalkAt (x : X) : TopCat.Sheaf (Type u) X ⥤ Type u :=
  TopCat.Sheaf.forget (Type u) X ⋙ TopCat.Presheaf.stalkFunctor (Type u) x

/-- For `Y` quasi-sober (every irreducible closed set has a generic point), a functor
`Sh(Y) → Set` commuting with small colimits and finite limits is the stalk functor at some
point of `Y`. -/
theorem exists_iso_stalk [QuasiSober Y] (φ : TopCat.Sheaf (Type u) Y ⥤ Type u)
    [PreservesFiniteLimits φ] [PreservesColimitsOfSize.{u, u} φ] :
    ∃ y : Y, Nonempty (stalkAt y ≅ φ) := by
  let e := (trivialGroupEquiv Y PUnit.{u + 1}).trans (etaleEquivSheaf Y)
  have h1 : PreservesColimitsOfSize.{u, u} e.functor := e.toAdjunction.leftAdjoint_preservesColimits
  have h2 : PreservesFiniteLimits e.functor :=
    ⟨fun _ _ _ => e.symm.toAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have h3 : PreservesFiniteLimits (e.functor ⋙ φ) := comp_preservesFiniteLimits _ _
  obtain ⟨y, ⟨α⟩⟩ := exists_iso_fibre (X := Y) (G := PUnit.{u + 1}) (e.functor ⋙ φ)
  refine ⟨y, ⟨?_⟩⟩
  have β : e.functor ⋙ stalkAt y ≅ e.functor ⋙ φ :=
    Functor.isoWhiskerLeft (forgetAct Y PUnit.{u + 1}) (fibreEtIsoStalk y) ≪≫ α
  exact (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse β ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
    Functor.leftUnitor _

/-! ## Subsheaves of the terminal sheaf -/

/-- The morphism `h_U → h_V` for `U ≤ V`. -/
def opensMap {U V : Opens X} (h : U ≤ V) : opensSheaf U ⟶ opensSheaf V := ⟨yoneda.map (homOfLE h)⟩

/-- The morphism `h_U → S` defined by a section. -/
def ofSection {S : TopCat.Sheaf (Type u) X} {U : Opens X} (s : S.obj.obj (op U)) :
    opensSheaf U ⟶ S := (opensSheaf_hom U S).symm s

lemma opensHom_ext {S : TopCat.Sheaf (Type u) X}
    (hS : ∀ U : Opens X, Subsingleton (S.obj.obj (op U)))
    {F : TopCat.Sheaf (Type u) X} (a b : F ⟶ S) : a = b := by
  apply Sheaf.hom_ext
  ext U s
  exact (hS U.unop).elim _ _

/-- Restriction of sections is composition with `h_U → h_V`. -/
lemma opensSheaf_hom_map {S : TopCat.Sheaf (Type u) X} {U V : Opens X} (h : U ≤ V)
    (a : opensSheaf V ⟶ S) :
    opensSheaf_hom U S (opensMap h ≫ a) = S.obj.map (homOfLE h).op (opensSheaf_hom V S a) :=
  (yonedaEquiv_naturality a.hom (homOfLE h)).symm

lemma subsingleton_opensSheaf (W U : Opens X) : Subsingleton ((opensSheaf W).obj.obj (op U)) :=
  inferInstanceAs (Subsingleton (U ⟶ W))

/-- A sheaf with at most one section on each open set is the sheaf represented by the open set of
the points where its stalk is not empty. -/
def subterminalIso (S : TopCat.Sheaf (Type u) X)
    (hS : ∀ U : Opens X, Subsingleton (S.obj.obj (op U)))
    (W : Opens X) (hW : ∀ x, Nonempty ((stalkAt x).obj S) ↔ x ∈ W) : opensSheaf W ≅ S := by
  have h1 : Nonempty (S.obj.obj (op W)) := by
    have h2 : ∀ x : W, ∃ (U : Opens X) (_ : x.val ∈ U), Nonempty (S.obj.obj (op U)) := fun x => by
      obtain ⟨g⟩ := (hW x.val).2 x.property
      obtain ⟨U, hU, s, -⟩ := S.presheaf.exists_germ_eq g
      exact ⟨U, hU, ⟨s⟩⟩
    choose U hU hs using h2
    have hle : ∀ x, U x ≤ W := fun x y hy =>
      (hW y).1 ⟨S.presheaf.germ (U x) y hy (hs x).some⟩
    obtain ⟨s, -, -⟩ := S.existsUnique_gluing' U W (fun x => homOfLE (hle x))
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hU ⟨x, hx⟩⟩) (fun x => (hs x).some)
      (fun x y => (hS _).elim _ _)
    exact ⟨s⟩
  have h2 : ∀ U : (Opens X)ᵒᵖ, S.obj.obj U → U.unop ≤ W := fun U s x hx =>
    (hW x).1 ⟨S.presheaf.germ U.unop x hx s⟩
  exact
    { hom := ofSection h1.some
      inv := ⟨{ app := fun U => ↾fun s => homOfLE (h2 U s)
                naturality := fun _ _ _ => by ext; exact Subsingleton.elim (α := (_ ⟶ W)) _ _ }⟩
      hom_inv_id := opensHom_ext (subsingleton_opensSheaf W) _ _
      inv_hom_id := opensHom_ext hS _ _ }

/-- A left exact functor sends `h_V` to a sheaf with at most one section on each open set. -/
lemma subsingleton_map (Φ : TopCat.Sheaf (Type u) Y ⥤ TopCat.Sheaf (Type u) X)
    [PreservesFiniteLimits Φ] (V : Opens Y) (U : Opens X) :
    Subsingleton ((Φ.obj (opensSheaf V)).obj.obj (op U)) := by
  let T : Cone (Functor.empty.{0} (TopCat.Sheaf (Type u) Y)) := limit.cone _
  let t : opensSheaf V ⟶ ⊤_ (TopCat.Sheaf (Type u) Y) := terminal.from _
  have : Mono t := ⟨fun a b _ => opensHom_ext (subsingleton_opensSheaf V) _ _⟩
  have hT : IsTerminal (Φ.obj (⊤_ (TopCat.Sheaf (Type u) Y))) := terminalIsTerminal.isTerminalObj Φ
  refine ⟨fun s s' => ?_⟩
  apply (opensSheaf_hom U _).symm.injective
  exact (cancel_mono (Φ.map t)).1 (hT.hom_ext _ _)

/-! ## The continuous map of a morphism of topoi -/

section Morphism

variable [QuasiSober Y] (Φ : TopCat.Sheaf (Type u) Y ⥤ TopCat.Sheaf (Type u) X)
  [PreservesFiniteLimits Φ] [PreservesColimitsOfSize.{u, u} Φ]

lemma exists_iso_stalk_comp (x : X) : ∃ y : Y, Nonempty (stalkAt y ≅ Φ ⋙ stalkAt x) := by
  have h1 : PreservesFiniteLimits (stalkAt x) := stalk_preservesFiniteLimits x
  have h2 : PreservesColimitsOfSize.{u, u} (stalkAt x) := by
    have : PreservesColimitsOfSize.{u, u} (fibreEt x) := inferInstance
    have h3 : PreservesColimitsOfSize.{u, u} (etaleEquivSheaf X).inverse :=
      (etaleEquivSheaf X).symm.toAdjunction.leftAdjoint_preservesColimits
    exact preservesColimits_of_natIso
      (Functor.isoWhiskerLeft (etaleEquivSheaf X).inverse (fibreEtIsoStalk x).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (etaleEquivSheaf X).counitIso _ ≪≫ Functor.leftUnitor _)
  have h4 : PreservesFiniteLimits (Φ ⋙ stalkAt x) := comp_preservesFiniteLimits _ _
  exact exists_iso_stalk _

/-- The point of `Y` attached to a point of `X`. -/
def mapFun (x : X) : Y := (exists_iso_stalk_comp Φ x).choose

/-- The stalk of `Φ(F)` at `x` is the stalk of `F` at `f x`. -/
def mapFunIso (x : X) : stalkAt (mapFun Φ x) ≅ Φ ⋙ stalkAt x :=
  (exists_iso_stalk_comp Φ x).choose_spec.some

omit [QuasiSober Y] in
lemma nonempty_stalk_opensSheaf (V : Opens Y) (y : Y) :
    Nonempty ((stalkAt y).obj (opensSheaf V)) ↔ y ∈ V := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨U, hU, s, -⟩ := (TopCat.Sheaf.presheaf (opensSheaf V)).exists_germ_eq g
    exact leOfHom s hU
  · intro h
    exact ⟨(TopCat.Sheaf.presheaf (opensSheaf V)).germ V y h (𝟙 V)⟩

lemma nonempty_stalk_map (V : Opens Y) (x : X) :
    Nonempty ((stalkAt x).obj (Φ.obj (opensSheaf V))) ↔ mapFun Φ x ∈ V := by
  rw [← nonempty_stalk_opensSheaf]
  exact ((mapFunIso Φ x).app (opensSheaf V)).toEquiv.nonempty_congr.symm

/-- The continuous map `X → Y` attached to a left exact functor `Sh(Y) → Sh(X)` commuting with
colimits. -/
def mapHom : X ⟶ Y := TopCat.ofHom ⟨mapFun Φ, by
  rw [continuous_def]
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨g⟩ := (nonempty_stalk_map Φ ⟨V, hV⟩ x).2 hx
  obtain ⟨U, hU, s, -⟩ := (Φ.obj (opensSheaf ⟨V, hV⟩)).presheaf.exists_germ_eq g
  exact ⟨U, fun x' hx' => (nonempty_stalk_map Φ ⟨V, hV⟩ x').1
    ⟨(Φ.obj (opensSheaf ⟨V, hV⟩)).presheaf.germ U x' hx' s⟩, U.isOpen, hU⟩⟩

/-- `Φ(h_V)` is represented by `f⁻¹ V`. -/
def mapOpens (V : Opens Y) : opensSheaf ((Opens.map (mapHom Φ)).obj V) ≅ Φ.obj (opensSheaf V) :=
  subterminalIso _ (subsingleton_map Φ V) _ fun x => nonempty_stalk_map Φ V x

/-- The sections on `V` of the direct image of `G` are those of `G` on `f⁻¹ V`. -/
def dirSections {Ψ : TopCat.Sheaf (Type u) X ⥤ TopCat.Sheaf (Type u) Y} (adj : Φ ⊣ Ψ)
    (G : TopCat.Sheaf (Type u) X) (V : Opens Y) :
    (Ψ.obj G).obj.obj (op V) ≃ G.obj.obj (op ((Opens.map (mapHom Φ)).obj V)) :=
  (opensSheaf_hom V (Ψ.obj G)).symm.trans ((adj.homEquiv _ _).symm.trans
    ((mapOpens Φ V).symm.homFromEquiv.trans (opensSheaf_hom _ G)))

lemma dirSections_map {Ψ : TopCat.Sheaf (Type u) X ⥤ TopCat.Sheaf (Type u) Y} (adj : Φ ⊣ Ψ)
    (G : TopCat.Sheaf (Type u) X) {V V' : Opens Y} (h : V' ≤ V) (s : (Ψ.obj G).obj.obj (op V)) :
    dirSections Φ adj G V' ((Ψ.obj G).obj.map (homOfLE h).op s) =
      G.obj.map (homOfLE (show (Opens.map (mapHom Φ)).obj V' ≤ (Opens.map (mapHom Φ)).obj V from
        fun _ hx => h hx)).op (dirSections Φ adj G V s) := by
  obtain ⟨a, rfl⟩ := (opensSheaf_hom V (Ψ.obj G)).surjective s
  rw [← opensSheaf_hom_map h a]
  change opensSheaf_hom _ G ((mapOpens Φ V').hom ≫ (adj.homEquiv _ _).symm
      ((opensSheaf_hom V' _).symm (opensSheaf_hom V' _ (opensMap h ≫ a)))) =
    G.obj.map _ (opensSheaf_hom _ G ((mapOpens Φ V).hom ≫ (adj.homEquiv _ _).symm
      ((opensSheaf_hom V _).symm (opensSheaf_hom V _ a))))
  rw [← opensSheaf_hom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Adjunction.homEquiv_naturality_left_symm, ← Category.assoc, ← Category.assoc]
  congr 2
  exact opensHom_ext (subsingleton_map Φ V) _ _

lemma dirSections_comp {Ψ : TopCat.Sheaf (Type u) X ⥤ TopCat.Sheaf (Type u) Y} (adj : Φ ⊣ Ψ)
    {G G' : TopCat.Sheaf (Type u) X} (k : G ⟶ G') (V : Opens Y) (s : (Ψ.obj G).obj.obj (op V)) :
    dirSections Φ adj G' V ((Ψ.map k).hom.app (op V) s) =
      k.hom.app (op ((Opens.map (mapHom Φ)).obj V)) (dirSections Φ adj G V s) := by
  obtain ⟨a, rfl⟩ := (opensSheaf_hom V (Ψ.obj G)).surjective s
  rw [← opensSheaf_hom_comp V a (Ψ.map k)]
  change opensSheaf_hom _ G' ((mapOpens Φ V).hom ≫ (adj.homEquiv _ _).symm
      ((opensSheaf_hom V _).symm (opensSheaf_hom V _ (a ≫ Ψ.map k)))) =
    k.hom.app _ (opensSheaf_hom _ G ((mapOpens Φ V).hom ≫ (adj.homEquiv _ _).symm
      ((opensSheaf_hom V _).symm (opensSheaf_hom V _ a))))
  rw [← opensSheaf_hom_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Adjunction.homEquiv_naturality_right_symm, Category.assoc]

/-- The right adjoint of `Φ` is the direct image by the attached continuous map. -/
def dirIso {Ψ : TopCat.Sheaf (Type u) X ⥤ TopCat.Sheaf (Type u) Y} (adj : Φ ⊣ Ψ) :
    Ψ ≅ TopCat.Sheaf.pushforward (Type u) (mapHom Φ) :=
  NatIso.ofComponents (fun G => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun V => (dirSections Φ adj G V.unop).toIso) fun {V V'} i => by
        ext s
        exact dirSections_map Φ adj G (leOfHom i.unop) s))
    fun {G G'} k => by
      apply Sheaf.hom_ext
      ext V s
      exact dirSections_comp Φ adj k V.unop s

end Morphism

/-! ## `Homtop(Sh(X), Sh(Y))` for `Y` sober -/

/-- The morphism of topoi `Sh(X) → Sh(Y)` defined by a continuous map. -/
def mor (f : X ⟶ Y) : TopMor (TopCat.Sheaf (Type u) X) (TopCat.Sheaf (Type u) Y) where
  inv := TopCat.Sheaf.pullback (Type u) f
  dir := TopCat.Sheaf.pushforward (Type u) f
  adj := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f
  lex := pullback_preservesFiniteLimits f

/-- PqCQM3Pcl6Q-640 (0:10:40) [prop], existence: for `Y` quasi-sober, every morphism of topoi
`Sh(X) → Sh(Y)` comes from a continuous map `X → Y`. No hypothesis on `X` is used. (Uniqueness,
for `Y` a T₀ space: `Part03.eq_of_pushforward_iso`.) -/
@[buffalo "PqCQM3Pcl6Q-640"]
theorem exists_mor_iso [QuasiSober Y]
    (M : TopMor (TopCat.Sheaf (Type u) X) (TopCat.Sheaf (Type u) Y)) :
    ∃ f : X ⟶ Y, Nonempty (M ≅ mor f) := by
  have := M.lex
  have : PreservesColimitsOfSize.{u, u} M.inv := M.adj.leftAdjoint_preservesColimits
  exact ⟨mapHom M.inv, ⟨TopMor.isoMk (dirIso M.inv M.adj)⟩⟩

/-- URU5jgTvjhU-30471 (8:27:51) [thm] For `Y` sober, every functor `Sh(Y) → Sh(X)` which is left
exact and commutes with small colimits is isomorphic to `f^*` for a unique continuous map
`f : X → Y`. (No hypothesis on `X` is used.) -/
@[buffalo "URU5jgTvjhU-30471"]
theorem existsUnique_pullback_iso [QuasiSober Y] [T0Space Y]
    (Φ : TopCat.Sheaf (Type u) Y ⥤ TopCat.Sheaf (Type u) X)
    [PreservesFiniteLimits Φ] [PreservesColimitsOfSize.{u, u} Φ] :
    ∃! f : X ⟶ Y, Nonempty (Φ ≅ TopCat.Sheaf.pullback (Type u) f) := by
  have : Φ.IsLeftAdjoint := Exactness.isLeftAdjoint_of_preservesColimits _ Φ
  let adj := Adjunction.ofIsLeftAdjoint Φ
  have h1 (f : X ⟶ Y) (e : Φ ≅ TopCat.Sheaf.pullback (Type u) f) :
      Φ.rightAdjoint ≅ TopCat.Sheaf.pushforward (Type u) f :=
    (adj.ofNatIsoLeft e).rightAdjointUniq (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f)
  refine ⟨mapHom Φ, ⟨(adj.ofNatIsoRight (dirIso Φ adj)).leftAdjointUniq
    (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) _)⟩, fun g ⟨e⟩ => ?_⟩
  exact eq_of_pushforward_iso g (mapHom Φ) ((h1 g e).symm ≪≫ dirIso Φ adj)

/-- The continuous maps `X → Y`, ordered by pointwise specialization: `f ≤ g` if `g(x)` belongs to
the closure of `f(x)` for all `x`. -/
structure SpecMap (X Y : TopCat.{u}) where
  /-- The continuous map. -/
  map : X ⟶ Y

instance : Preorder (SpecMap X Y) where
  le f g := ∀ x, f.map x ⤳ g.map x
  le_refl _ _ := specializes_rfl
  le_trans _ _ _ h h' x := (h x).trans (h' x)

variable (X Y) in
/-- The functor from the continuous maps, ordered by specialization, to `Homtop(Sh(X), Sh(Y))`. -/
def specFunctor : SpecMap X Y ⥤ TopMor (TopCat.Sheaf (Type u) X) (TopCat.Sheaf (Type u) Y) where
  obj f := mor f.map
  map {f g} h := pushforwardTwoCell f.map g.map (leOfHom h)
  map_id f := (pushforward_hom_subsingleton f.map f.map).elim _ _
  map_comp {f _ h} _ _ := (pushforward_hom_subsingleton f.map h.map).elim _ _

instance : (specFunctor X Y).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : (specFunctor X Y).Full where
  map_surjective {f g} η := ⟨homOfLE ((pushforward_hom_iff f.map g.map).1 ⟨η⟩),
    (pushforward_hom_subsingleton f.map g.map).elim _ _⟩

instance [QuasiSober Y] : (specFunctor X Y).EssSurj where
  mem_essImage M := by
    obtain ⟨f, ⟨e⟩⟩ := exists_mor_iso M
    exact ⟨⟨f⟩, ⟨e.symm⟩⟩

instance [QuasiSober Y] : (specFunctor X Y).IsEquivalence where

variable (X Y) in
/-- URU5jgTvjhU-39689 (11:01:29) [prop] For `Y` quasi-sober (for instance sober), the category
`Homtop(Sh(X), Sh(Y))` is equivalent to the set of continuous maps `X → Y` ordered by `f ≤ g` iff
`g(x)` belongs to the closure of `f(x)` for all `x`. -/
@[buffalo "URU5jgTvjhU-39689"]
def homtopEquiv [QuasiSober Y] :
    SpecMap X Y ≌ TopMor (TopCat.Sheaf (Type u) X) (TopCat.Sheaf (Type u) Y) :=
  (specFunctor X Y).asEquivalence

/-- PqCQM3Pcl6Q-2223 (0:37:03) [prop], functoriality: the direct image of a composite is the
composite of the direct images, and that of the identity is the identity. (The categories of
morphisms: `homtopEquiv`; as they are ordered sets on the side of spaces, no coherence condition
is left.) -/
@[buffalo "PqCQM3Pcl6Q-2223"]
def morComp {Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (mor (f ≫ g) ≅ (mor f).comp (mor g)) × (mor (𝟙 X) ≅ TopMor.id (TopCat.Sheaf (Type u) X)) :=
  ⟨TopMor.isoMk (Iso.refl _), TopMor.isoMk (Iso.refl _)⟩

/-- URU5jgTvjhU-30793 (8:33:13) [def] For `f, g : X → Y` with `Y` separated (T₁ suffices), there is
a morphism `f^* → g^*` only if `f = g`, and it is then the identity. -/
@[buffalo "URU5jgTvjhU-30793"]
theorem pullback_hom_t1 [T1Space Y] (f g : X ⟶ Y)
    (η : TopCat.Sheaf.pullback (Type u) f ⟶ TopCat.Sheaf.pullback (Type u) g) :
    ∃ h : f = g, η = eqToHom (by rw [h]) := by
  have h1 : g = f := (pushforward_hom_iff_eq g f).1
    ⟨conjugateEquiv (mor g).adj (mor f).adj η⟩
  subst h1
  refine ⟨rfl, ?_⟩
  apply (conjugateEquiv (mor g).adj (mor g).adj).injective
  exact (pushforward_hom_subsingleton g g).elim _ _

end

end Buffalo.Topos.Sober
