/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder161_2Characteristic
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.Diaconescu
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Subterminal
import Grothendieck.Attr

/-!
# Folder 161-2, pp. 47–48: geometric morphisms locally in `V` or `W`, and the gluing problem

Issue #336, step 4. On p. 47 of folder 161-2 Grothendieck takes a topos `B`, two subtopoi `V`,
`W`, and the morphisms `f : ε → B` that factor « *localement* » through `V` or `W`: `ε` is
covered by two opens `e'`, `e''` with `f|ε_{/e'}` factoring through `V` and `f|ε_{/e''}`
through `W`. He asks for a subtopos `Z ⊆ B` classifying them, shows that it must be `sup(V, W)`
covered by two opens `Z' ⊆ V`, `Z'' ⊆ W`, and on p. 48 applies this to the rings of definite
characteristic. The edition (grothendieck-project, `docs/bridges/en/n5c-characteristic.tex`,
Theorem « Folder 161-2, p. 48, made precise », the edition's own proof) states the criterion
with subterminals `U'`, `U''` of `B` (`GluingCondition`, `Folder161_2Subtopoi.lean`).

This file adds the geometric morphisms that the criterion is about, for `B = Ĉ` the presheaf
topos and sources the Grothendieck topoi `ε = Sh(D, K)`.

## The layer

* A geometric morphism `f : ε → Ĉ` is given by its inverse image `F = f^*`, a left exact left
  adjoint `Sheaf ⊥ (Type u) ⥤ ε` (`Sheaf ⊥ (Type u)` is the presheaf topos).
* A subtopos of `Ĉ` is a topology `J` on `C` (lean-pool's `subtoposOrderIso`, order reversed),
  and `f` *factors through* it (`FactorsThrough F J`) if `F` is, up to isomorphism, the
  sheafification `Ĉ ⥤ Sh(C, J)` followed by a left exact left adjoint. By the localisation half
  of Diaconescu's theorem in lean-pool (`exists_iso_sheafify_comp_iff`), this holds iff `F`
  inverts the sheafified inclusions of the `J`-covering sieves (`factorsThrough_iff`).
* An open of `ε = Sh(D, K)` is a subterminal `e` of `D̂` (`PresheafSubterminal D`), its open
  subtopos is the topology `K ⊔ openTopology e`, and the restriction `f|ε_{/e}` has inverse image
  `F` followed by the sheafification `resheafify K (K ⊔ openTopology e)`. Two opens cover `ε`
  (`e' ∨ e'' = 1` in `ε`) iff `openTopology (e' ⊔ e'') ≤ K`.
* `LocallyIn F JV JW` is Grothendieck's « se factorise localement par `V` ou `W` », and
  `Classifies JZ JV JW` says that the subtopos `JZ` classifies these morphisms: for every
  Grothendieck topos `Sh(D, K)` (with `D` in the universe of `C`) and every geometric morphism
  `f : Sh(D, K) → Ĉ`, `f` factors through `JZ` iff it is locally in `V` or `W`. Since every
  subtopos of `Ĉ` is the subtopos of a topology (`exists_subtoposOfTopology_eq`), quantifying
  over `JZ` is quantifying over the subtopoi of `Ĉ`.

## Main results

* `isIso_resheafify_map_iff`, `factorsThrough_resheafify_iff`: the inclusion of the subtopos of
  `L` factors through that of `J` iff `J ≤ L` (the subtopos of `L` is contained in that of `J`);
* `W_inf`, `isIso_of_isIso_resheafify_map`: **locality (F3)**: a morphism of `Sh(D, K)` inverted
  on two opens covering `Sh(D, K)` is an isomorphism; more generally a morphism of presheaves
  inverted by the sheafifications for `L₁` and `L₂` is inverted by that for `L₁ ⊓ L₂`;
* `factorsThrough_openTopology_iff`: **factorisation through an open (F2)**: `f` factors
  through `o(U)` iff `f^*U = 1`, i.e. `f^*` inverts `U ⊆ 1`; `FactorsThrough.sup`,
  `FactorsThrough.of_le`: `f` factors through `Y₁ ∧ Y₂` iff through `Y₁` and `Y₂`;
* `openTopology_preimage_sup_le`: if `f` factors through `o(U' ∪ U'')`, the opens `f^*U'`,
  `f^*U''` (`preimage`) cover the source;
* `factorsThrough_inf_of_locallyIn`: a geometric morphism locally in `V` or `W` factors through
  `V ∨ W` (topology `JV ⊓ JW`);
* `exists_cover_of_classifies`, `eq_inf_of_classifies`, `gluingCondition_of_classifies`:
  **Grothendieck's necessity argument (p. 47) and (1) ⇒ (3) of the made-precise criterion**: a
  subtopos classifying the morphisms locally in `V` or `W` contains `V` and `W`, is `V ∨ W`, and
  the gluing condition holds;
* `locallyIn_of_factorsThrough_inf`, `classifies_inf`: **(3) ⇒ (1)**: under the gluing
  condition, `V ∨ W` classifies them, the opens being `f^*U'` and `f^*U''`;
* `exists_classifies_iff`, `classifies_iff`: **statement 1 of the issue (p. 48, made
  precise)**: some subtopos classifies the morphisms locally in `V` or `W` iff the gluing
  condition holds, and the classifying subtopos is then `V ∨ W`;
* `not_classifies_carPos_carZero`: **statement 2 of the issue**, no subtopos of `R̂` classifies
  the rings that are locally of characteristic `p > 0` or of characteristic `0`, against the
  page's « Donc OK » (with `not_gluingCondition` of `Folder161_2Characteristic.lean`).
* `gluingCondition_of_isEmbedding`, `not_isEmbedding_carPos_carZero`: **statement 3 of the issue
  (p. 49), the edition's Corollary**: a geometric embedding (`IsEmbedding`, direct image fully
  faithful) that is locally in `V` or `W` and through which the inclusions of `V` and `W` factor
  (`InclusionFactorsThrough`) forces the gluing condition; so for `R̂` no such morphism is an
  embedding, and the glued topos `R̂_car` of p. 49, which is such a morphism, is not a subtopos.

## Subterminal objects of the source

`LocallyIn` takes the opens of `Sh(D, K)` as subterminal presheaves `e` on `D`, with open subtopos
`K ⊔ openTopology e`. This is justified in the section `Subterminals`:

* `isSubterminal_iff`, `isoSupport`, `nonempty_iso_presheafToSheaf_support`: a subterminal
  object `T` of `Sh(D, K)` (Mathlib's `IsSubterminal`) has at most one section over each object,
  is as a presheaf its support `support T`, and is the sheafification of that subterminal
  presheaf; conversely `isSubterminal_presheafToSheaf`;
* `sup_openTopology_support_le_iff`: `K ⊔ openTopology (support T)` is the largest subtopos of
  `Sh(D, K)` in which `T` becomes terminal, i.e. the open subtopos of `T`; and
  `openTopology_le_iff_W`: `o(U)` is the largest subtopos in which `U` becomes `1`;
* `sup_openTopology_support_presheafToSheaf`, `openTopology_support_sup_le_iff`: a subterminal
  presheaf and its sheafification define the same open and the same covers;
* `LocallyInSubterminal`, `locallyIn_iff_locallyInSubterminal`,
  `classifies_iff_locallyInSubterminal`: « locally in `V` or `W` » with the opens given by
  subterminal objects of `Sh(D, K)` is `LocallyIn`, and `Classifies` is unchanged.

## Scope

The base is a presheaf topos `Ĉ` (as in `Folder161_2Subtopoi.lean`), and the sources are the
Grothendieck topoi `Sh(D, K)` with `D` small in the universe of `C`; Grothendieck's « topos » is
not restricted further on the page. The equivalence of the subtopoi of `Ĉ` with the topologies
is lean-pool's `subtoposOrderIso`. For statement 3, the category `R_car` (the amalgamated sum of
the `R_p` under `∅`, with `R_ℚ` the presentations over `ℚ`, which are not objects of `R`) and the
glued morphism `R̂_car → R̂` are not constructed: `not_isEmbedding_carPos_carZero` is stated for
any geometric morphism with the properties that the page and the edition give it (its opens `V`,
`W` cover it, lie over `X_car>0` and `X_car 0`, and the two inclusions factor through it).

## References

* A. Grothendieck, Folder 161-2, pp. 47–49 (finding
  `161-2-definite-characteristic-join-of-subtopoi`)
* P. T. Johnstone, *Sketches of an Elephant*, §A4.5 (open subtopoi, factorisation through a
  subtopos)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits LeanPool.ClassifyingTopoi

universe u

namespace Grothendieck.Folder161_2

section Sheafification

variable {C : Type u} [SmallCategory C]

/-- For topologies `K`, `L` on `C`, the sheafification for `L` of the underlying presheaf of a
`K`-sheaf. For `K ≤ L` it is the inverse image of the inclusion of the subtopos `Sh(C, L)` into
`Sh(C, K)` (lean-pool's `sheafifyAdjunction`). -/
noncomputable abbrev resheafify (K L : GrothendieckTopology C) :
    Sheaf K (Type u) ⥤ Sheaf L (Type u) :=
  sheafToPresheaf K (Type u) ⋙ presheafToSheaf L (Type u)

/-- For `K ≤ L`, `resheafify K L` is a left adjoint. -/
theorem isLeftAdjoint_resheafify {K L : GrothendieckTopology C} (h : K ≤ L) :
    (resheafify K L).IsLeftAdjoint :=
  (sheafifyAdjunction h).isLeftAdjoint

theorem resheafify_map {K L : GrothendieckTopology C} {F G : Sheaf K (Type u)} (φ : F ⟶ G) :
    (resheafify K L).map φ =
      (presheafToSheaf L (Type u)).map ((sheafToPresheaf K (Type u)).map φ) :=
  rfl

/-- A morphism of presheaves inverted by sheafification for `K` is inverted by sheafification
for every finer topology. -/
theorem W_of_le {K L : GrothendieckTopology C} (h : K ≤ L) {P Q : Cᵒᵖ ⥤ Type u} {f : P ⟶ Q}
    (hf : K.W f) : L.W f :=
  fun Z hZ => hf Z (hZ.of_le h)

theorem W_comp_iff_of_W_left {L : GrothendieckTopology C} {P Q R : Cᵒᵖ ⥤ Type u} {f : P ⟶ Q}
    (g : Q ⟶ R) (hf : L.W f) : L.W (f ≫ g) ↔ L.W g := by
  rw [GrothendieckTopology.W_iff, GrothendieckTopology.W_iff, Functor.map_comp]
  have := (L.W_iff f).1 hf
  exact ⟨fun _ => IsIso.of_isIso_comp_left ((presheafToSheaf L _).map f) _,
    fun _ => inferInstance⟩

theorem W_comp_iff_of_W_right {L : GrothendieckTopology C} {P Q R : Cᵒᵖ ⥤ Type u} (f : P ⟶ Q)
    {g : Q ⟶ R} (hg : L.W g) : L.W (f ≫ g) ↔ L.W f := by
  rw [GrothendieckTopology.W_iff, GrothendieckTopology.W_iff, Functor.map_comp]
  have := (L.W_iff g).1 hg
  exact ⟨fun _ => IsIso.of_isIso_comp_right _ ((presheafToSheaf L _).map g),
    fun _ => inferInstance⟩

/-- For `K ≤ L`, sheafifying first for `K` does not change what sheafification for `L`
inverts. -/
theorem W_sheafToPresheaf_map_presheafToSheaf_map_iff {K L : GrothendieckTopology C}
    (h : K ≤ L) {P Q : Cᵒᵖ ⥤ Type u} (f : P ⟶ Q) :
    L.W ((sheafToPresheaf K (Type u)).map ((presheafToSheaf K (Type u)).map f)) ↔ L.W f := by
  have hQ : L.W (toSheafify K Q) := W_of_le h (K.W_toSheafify Q)
  have hP : L.W (toSheafify K P) := W_of_le h (K.W_toSheafify P)
  rw [← W_comp_iff_of_W_right f hQ, toSheafify_naturality, W_comp_iff_of_W_left _ hP]
  rfl

/-- **A sieve is covering iff sheafification inverts its inclusion.** -/
theorem W_functorInclusion_iff {L : GrothendieckTopology C} {X : C} (S : Sieve X) :
    L.W S.functorInclusion ↔ S ∈ L X := by
  constructor
  · intro h
    have := GrothendieckTopology.W.isLocallySurjective h
    refine L.superset_covering ?_
      (Presheaf.imageSieve_mem L S.functorInclusion (U := Opposite.op X) (𝟙 X))
    rintro Y g ⟨⟨t, ht⟩, e⟩
    have e' : t = g := by simpa using e
    exact e' ▸ ht
  · intro hS Z hZ
    exact (Function.bijective_iff_existsUnique _).2
      (Presieve.isSheafFor_iff_yonedaSheafCondition.1
        ((isSheaf_iff_isSheaf_of_type L Z).1 hZ S hS))

/-- What `resheafify K L` inverts, for `K ≤ L`, in terms of presheaves. -/
theorem isIso_resheafify_map_iff_W {K L : GrothendieckTopology C} {F G : Sheaf K (Type u)}
    (φ : F ⟶ G) : IsIso ((resheafify K L).map φ) ↔ L.W ((sheafToPresheaf K (Type u)).map φ) :=
  (L.W_iff _).symm

/-- **The sheafification `Ĉ ⥤ Sh(C, L)` inverts the sheafified inclusion of a sieve iff the
sieve is `L`-covering.** -/
theorem isIso_resheafify_map_iff {K L : GrothendieckTopology C} (h : K ≤ L) {X : C}
    (S : Sieve X) :
    IsIso ((resheafify K L).map ((presheafToSheaf K (Type u)).map S.functorInclusion)) ↔
      S ∈ L X := by
  rw [isIso_resheafify_map_iff_W, W_sheafToPresheaf_map_presheafToSheaf_map_iff h,
    W_functorInclusion_iff]

/-- The same through an intermediate topology `K ≤ L`: the composite `Ĉ ⥤ Sh(C, K) ⥤ Sh(C, L)`
inverts the sheafified inclusion of `S` iff `S` is `L`-covering. -/
theorem isIso_resheafify_comp_map_iff {K L : GrothendieckTopology C} (h : K ≤ L) {X : C}
    (S : Sieve X) :
    IsIso ((resheafify ⊥ K ⋙ resheafify K L).map
        ((presheafToSheaf ⊥ (Type u)).map S.functorInclusion)) ↔ S ∈ L X := by
  rw [Functor.comp_map, isIso_resheafify_map_iff_W, resheafify_map,
    W_sheafToPresheaf_map_presheafToSheaf_map_iff h, ← isIso_resheafify_map_iff_W,
    isIso_resheafify_map_iff bot_le]

/-- **Locality, on presheaves**: a morphism inverted by sheafification for `L₁` and for `L₂` is
inverted by sheafification for `L₁ ⊓ L₂`. -/
theorem W_inf {L₁ L₂ : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ Type u} {f : P ⟶ Q}
    (h₁ : L₁.W f) (h₂ : L₂.W f) : (L₁ ⊓ L₂).W f := by
  have := GrothendieckTopology.W.isLocallyInjective h₁
  have := GrothendieckTopology.W.isLocallySurjective h₁
  have := GrothendieckTopology.W.isLocallyInjective h₂
  have := GrothendieckTopology.W.isLocallySurjective h₂
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  exact ⟨⟨fun x y hxy => mem_inf_iff.2 ⟨Presheaf.equalizerSieve_mem L₁ f x y hxy,
      Presheaf.equalizerSieve_mem L₂ f x y hxy⟩⟩,
    ⟨fun s => mem_inf_iff.2 ⟨Presheaf.imageSieve_mem L₁ f s, Presheaf.imageSieve_mem L₂ f s⟩⟩⟩

/-- Two opens `e'`, `e''` cover `Sh(C, K)` (`openTopology (e' ⊔ e'') ≤ K`): the open subtopoi
`K ⊔ openTopology e'` and `K ⊔ openTopology e''` have join `K`. -/
theorem sup_openTopology_inf_sup_openTopology {K : GrothendieckTopology C}
    {e' e'' : PresheafSubterminal C} (he : openTopology (e' ⊔ e'') ≤ K) :
    (K ⊔ openTopology e') ⊓ (K ⊔ openTopology e'') = K := by
  rw [← sup_inf_openTopology, ← openTopology_sup]
  exact sup_eq_left.2 he

/-- **Locality (F3)**: a morphism of `Sh(C, K)` whose restrictions to two opens covering
`Sh(C, K)` are isomorphisms is an isomorphism. -/
theorem isIso_of_isIso_resheafify_map {K : GrothendieckTopology C}
    {e' e'' : PresheafSubterminal C} (he : openTopology (e' ⊔ e'') ≤ K)
    {F G : Sheaf K (Type u)} (φ : F ⟶ G)
    (h' : IsIso ((resheafify K (K ⊔ openTopology e')).map φ))
    (h'' : IsIso ((resheafify K (K ⊔ openTopology e'')).map φ)) : IsIso φ := by
  rw [isIso_resheafify_map_iff_W] at h' h''
  have := W_inf h' h''
  rw [sup_openTopology_inf_sup_openTopology he] at this
  exact (K.W_sheafToPresheaf_map_iff_isIso φ).1 this

end Sheafification

section Morphisms

variable {C : Type u} [SmallCategory C]

/-- **A geometric morphism `f : ε → Ĉ` factors through the subtopos of `J`**: its inverse image
`F` is, up to isomorphism, the sheafification `Ĉ ⥤ Sh(C, J)` followed by the inverse image of a
geometric morphism `ε → Sh(C, J)`. -/
def FactorsThrough {E : Type*} [Category E] (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E)
    (J : GrothendieckTopology C) : Prop :=
  ∃ (F' : Sheaf J (Type u) ⥤ E) (_ : PreservesFiniteLimits F'), F'.IsLeftAdjoint ∧
    Nonempty (F ≅ resheafify ⊥ J ⋙ F')

/-- **Factorisation through a subtopos** (lean-pool's localisation half of Diaconescu's theorem):
`f` factors through the subtopos of `J` iff `f^*` inverts the sheafified inclusions of the
`J`-covering sieves. -/
theorem factorsThrough_iff {E : Type*} [Category E]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (J : GrothendieckTopology C) :
    FactorsThrough F J ↔ ∀ (X : C) (S : Sieve X), S ∈ J X →
      IsIso (F.map ((presheafToSheaf ⊥ (Type u)).map S.functorInclusion)) :=
  exists_iso_sheafify_comp_iff bot_le F

/-- **The inclusion of the subtopos of `L` factors through the subtopos of `J` iff `J ≤ L`**,
i.e. iff the first subtopos is contained in the second. -/
theorem factorsThrough_resheafify_iff (J L : GrothendieckTopology C) :
    FactorsThrough (resheafify ⊥ L) J ↔ J ≤ L := by
  have := isLeftAdjoint_resheafify (bot_le : ⊥ ≤ L)
  rw [factorsThrough_iff]
  exact ⟨fun h X S hS => (isIso_resheafify_map_iff bot_le S).1 (h X S hS),
    fun h X S hS => (isIso_resheafify_map_iff bot_le S).2 (h X hS)⟩

/-- The restriction of the inclusion of the subtopos of `K` to the open subtopos of `L ≥ K`
factors through the subtopos of `J` iff `J ≤ L`. -/
theorem factorsThrough_resheafify_comp_iff {K L : GrothendieckTopology C} (h : K ≤ L)
    (J : GrothendieckTopology C) :
    FactorsThrough (resheafify ⊥ K ⋙ resheafify K L) J ↔ J ≤ L := by
  have := isLeftAdjoint_resheafify (bot_le : ⊥ ≤ K)
  have := isLeftAdjoint_resheafify h
  rw [factorsThrough_iff]
  exact ⟨fun h' X S hS => (isIso_resheafify_comp_map_iff h S).1 (h' X S hS),
    fun h' X S hS => (isIso_resheafify_comp_map_iff h S).2 (h' X hS)⟩

/-- **A geometric morphism `f : Sh(D, K) → Ĉ` factors locally through `V` or `W`** (p. 47,
« se factorise *localement* par `V` *ou* `W` »): there are opens `e'`, `e''` of `Sh(D, K)`
covering it, such that `f|_{e'}` factors through `V` and `f|_{e''}` through `W`. -/
@[montpellier "161-2, 47"]
def LocallyIn {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    (JV JW : GrothendieckTopology C) : Prop :=
  ∃ e' e'' : PresheafSubterminal D, openTopology (e' ⊔ e'') ≤ K ∧
    FactorsThrough (F ⋙ resheafify K (K ⊔ openTopology e')) JV ∧
    FactorsThrough (F ⋙ resheafify K (K ⊔ openTopology e'')) JW

/-- **The subtopos of `JZ` classifies the morphisms locally in `V` or `W`** (p. 47, « un topos
classifiant pour `T'` »): for every Grothendieck topos `Sh(D, K)` and every geometric morphism
`f : Sh(D, K) → Ĉ`, `f` factors through `JZ` iff it factors locally through `JV` or `JW`. -/
@[montpellier "161-2, 47"]
def Classifies (JZ JV JW : GrothendieckTopology C) : Prop :=
  ∀ (D : Type u) [SmallCategory D] (K : GrothendieckTopology D)
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F], FactorsThrough F JZ ↔ LocallyIn F JV JW

/-- **A morphism locally in `V` or `W` factors through `V ∨ W`** (facts (F1) and (F3) of the
edition: the join `V ∨ W` is the topology `JV ⊓ JW`, and factorisation is local). -/
@[montpellier "161-2, 48"]
theorem factorsThrough_inf_of_locallyIn {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D}
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] {JV JW : GrothendieckTopology C} (hF : LocallyIn F JV JW) :
    FactorsThrough F (JV ⊓ JW) := by
  obtain ⟨e', e'', he, hV, hW⟩ := hF
  have := isLeftAdjoint_resheafify (le_sup_left : K ≤ K ⊔ openTopology e')
  have := isLeftAdjoint_resheafify (le_sup_left : K ≤ K ⊔ openTopology e'')
  rw [factorsThrough_iff] at hV hW ⊢
  intro X S hS
  rw [mem_inf_iff] at hS
  exact isIso_of_isIso_resheafify_map he _ (hV X S hS.left) (hW X S hS.right)

/-- The whole of `D`, as a subterminal: the open `1` of `Sh(D, K)`. -/
def PresheafSubterminal.univ (D : Type*) [Category D] : PresheafSubterminal D :=
  ⟨Set.univ, fun _ _ => trivial⟩

/-- The empty subterminal: the open `∅` of `Sh(D, K)`. -/
def PresheafSubterminal.empty (D : Type*) [Category D] : PresheafSubterminal D :=
  ⟨∅, fun _ h => h⟩

theorem openTopology_le_of_forall_mem {D : Type*} [Category D] {U : PresheafSubterminal D}
    (hU : ∀ X, X ∈ U.carrier) (K : GrothendieckTopology D) : openTopology U ≤ K := by
  intro X S hS
  rw [mem_openTopology] at hS
  have : S = ⊤ := (Sieve.id_mem_iff_eq_top).1 (hS (𝟙 X) (hU X))
  exact this ▸ K.top_mem X

theorem le_sup_openTopology_empty {D : Type*} [Category D] (J K : GrothendieckTopology D) :
    J ≤ K ⊔ openTopology (PresheafSubterminal.empty D) :=
  le_sup_of_le_right fun _ _ _ _ _ h => h.elim

/-- The inclusion of `V` is locally in `V` or `W` (cover by `e' = 1`, `e'' = ∅`). -/
theorem locallyIn_resheafify_left (JV JW : GrothendieckTopology C) :
    LocallyIn (resheafify ⊥ JV) JV JW :=
  ⟨.univ C, .empty C, openTopology_le_of_forall_mem (fun _ => Or.inl trivial) _,
    (factorsThrough_resheafify_comp_iff le_sup_left JV).2 le_sup_left,
    (factorsThrough_resheafify_comp_iff le_sup_left JW).2 (le_sup_openTopology_empty _ _)⟩

/-- The inclusion of `W` is locally in `V` or `W` (cover by `e' = ∅`, `e'' = 1`). -/
theorem locallyIn_resheafify_right (JV JW : GrothendieckTopology C) :
    LocallyIn (resheafify ⊥ JW) JV JW :=
  ⟨.empty C, .univ C, openTopology_le_of_forall_mem (fun _ => Or.inr trivial) _,
    (factorsThrough_resheafify_comp_iff le_sup_left JV).2 (le_sup_openTopology_empty _ _),
    (factorsThrough_resheafify_comp_iff le_sup_left JW).2 le_sup_left⟩

/-- **The classifying subtopos, if any, contains `V` and `W` and is covered by two opens inside
`V` and `W`** (p. 47, « un sous-topos `Z ⊂ B` … contenant `V` et `W` et ayant des sous-topos
ouverts `Z'`, `Z''` avec `Z' ⊂ V`, `Z'' ⊂ W` »), in topologies. -/
@[montpellier "161-2, 47"]
theorem exists_cover_of_classifies {JZ JV JW : GrothendieckTopology C}
    (h : Classifies JZ JV JW) :
    JZ ≤ JV ∧ JZ ≤ JW ∧ ∃ U' U'' : PresheafSubterminal C, openTopology (U' ⊔ U'') ≤ JZ ∧
      JV ≤ JZ ⊔ openTopology U' ∧ JW ≤ JZ ⊔ openTopology U'' := by
  have := isLeftAdjoint_resheafify (bot_le : ⊥ ≤ JV)
  have := isLeftAdjoint_resheafify (bot_le : ⊥ ≤ JW)
  have := isLeftAdjoint_resheafify (bot_le : ⊥ ≤ JZ)
  refine ⟨(factorsThrough_resheafify_iff _ _).1
      ((h C JV (resheafify ⊥ JV)).2 (locallyIn_resheafify_left JV JW)),
    (factorsThrough_resheafify_iff _ _).1
      ((h C JW (resheafify ⊥ JW)).2 (locallyIn_resheafify_right JV JW)), ?_⟩
  obtain ⟨U', U'', hU, hV, hW⟩ :=
    (h C JZ (resheafify ⊥ JZ)).1 ((factorsThrough_resheafify_iff _ _).2 le_rfl)
  exact ⟨U', U'', hU, (factorsThrough_resheafify_comp_iff le_sup_left _).1 hV,
    (factorsThrough_resheafify_comp_iff le_sup_left _).1 hW⟩

/-- **The classifying subtopos, if any, is `V ∨ W`** (p. 47, « donc `Z = sup(V, W)` »): its
topology is `JV ⊓ JW`. -/
@[montpellier "161-2, 47"]
theorem eq_inf_of_classifies {JZ JV JW : GrothendieckTopology C} (h : Classifies JZ JV JW) :
    JZ = JV ⊓ JW := by
  obtain ⟨hV, hW, U', U'', hU, hV', hW'⟩ := exists_cover_of_classifies h
  refine le_antisymm (le_inf hV hW) ?_
  calc JV ⊓ JW ≤ (JZ ⊔ openTopology U') ⊓ (JZ ⊔ openTopology U'') := inf_le_inf hV' hW'
    _ = JZ := sup_openTopology_inf_sup_openTopology hU

/-- **(1) ⇒ (3) of the gluing criterion (p. 48, made precise)**: if some subtopos classifies the
morphisms locally in `V` or `W`, the gluing condition holds. -/
@[montpellier "161-2, 48"]
theorem gluingCondition_of_classifies {JZ JV JW : GrothendieckTopology C}
    (h : Classifies JZ JV JW) : ∃ U' U'' : PresheafSubterminal C, GluingCondition JV JW U' U'' := by
  obtain ⟨hV, hW, U', U'', hU, hV', hW'⟩ := exists_cover_of_classifies h
  exact ⟨U', U'', hV'.trans (sup_le_sup_right hW _), hW'.trans (sup_le_sup_right hV _),
    hU.trans (le_inf hV hW)⟩

end Morphisms

section Opens

variable {C : Type u} [SmallCategory C]

/-- The terminal presheaf `1` on `C`. -/
abbrev terminalPresheaf (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ Type u :=
  (Functor.const Cᵒᵖ).obj PUnit.{u + 1}

/-- The map from a presheaf to the terminal presheaf. -/
def toTerminalPresheaf (P : Cᵒᵖ ⥤ Type u) : P ⟶ terminalPresheaf C where
  app _ := ↾fun _ => PUnit.unit

theorem isTerminal_terminalPresheaf : Nonempty (IsTerminal (terminalPresheaf C)) :=
  ⟨IsTerminal.ofUniqueHom (fun P => toTerminalPresheaf P) fun _ _ => by ext; rfl⟩

namespace PresheafSubterminal

/-- The subterminal presheaf of `U`: a point over the objects of `U`, empty elsewhere. -/
def toPresheaf (U : PresheafSubterminal C) : Cᵒᵖ ⥤ Type u where
  obj X := {_x : PUnit.{u + 1} // X.unop ∈ U.carrier}
  map f := ↾fun x => ⟨x.val, U.mem_of_hom f.unop x.property⟩

/-- The inclusion `U ⊆ 1`. -/
def ι (U : PresheafSubterminal C) : U.toPresheaf ⟶ terminalPresheaf C :=
  toTerminalPresheaf _

/-- The map from the sieve `U.sieve X` to `U`. -/
def sieveToPresheaf (U : PresheafSubterminal C) (X : C) : (U.sieve X).functor ⟶ U.toPresheaf where
  app _ := ↾fun f => ⟨PUnit.unit, f.property⟩

/-- **The sieve `U.sieve X` is the pullback of `U ⊆ 1` along `yoneda X ⟶ 1`.** -/
theorem isPullback_sieve (U : PresheafSubterminal C) (X : C) :
    IsPullback (U.sieveToPresheaf X) (U.sieve X).functorInclusion U.ι
      (toTerminalPresheaf (yoneda.obj X)) := by
  refine IsPullback.of_forall_isPullback_app fun Y => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, fun x y h => Subtype.ext h.2, fun u g _ => ⟨⟨g, u.property⟩, rfl, rfl⟩⟩

/-- `U ⊆ 1` is inverted by sheafification for the open topology of `U`. -/
theorem W_openTopology_ι (U : PresheafSubterminal C) : (openTopology U).W U.ι := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  refine ⟨Presheaf.isLocallyInjective_of_injective _ _ fun X x y _ =>
    Subtype.ext (Subsingleton.elim _ _), ⟨fun {X} s => ?_⟩⟩
  refine (openTopology U).superset_covering ?_ (sieve_mem_openTopology U X)
  intro Y f hY
  exact ⟨⟨PUnit.unit, hY⟩, rfl⟩

end PresheafSubterminal

/-- A left exact left adjoint factoring through `L` inverts the sheafification of every morphism
of presheaves that sheafification for `L` inverts. -/
theorem isIso_map_of_W {E : Type*} [Category E]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] {L : GrothendieckTopology C} (hF : FactorsThrough F L)
    {P Q : Cᵒᵖ ⥤ Type u} {φ : P ⟶ Q} (hφ : L.W φ) :
    IsIso (F.map ((presheafToSheaf ⊥ (Type u)).map φ)) := by
  rw [factorsThrough_iff] at hF
  have hG := (isSheaf_rightAdjoint_iff bot_le F).2 hF
  refine isIso_of_forall_isOrthogonal _ fun Y => ?_
  rw [LeanPool.ToposTheoreticBridges.isOrthogonal_map_iff_of_adjunction
      (Adjunction.ofIsLeftAdjoint F),
    LeanPool.ToposTheoreticBridges.isOrthogonal_map_iff_of_adjunction
      (sheafificationAdjunction ⊥ (Type u)),
    LeanPool.ToposTheoreticBridges.isOrthogonal_iff_bijective]
  exact hφ _ (hG Y)

/-- **Factorisation through an open subtopos (F2)**: `f` factors through `o(U)` iff
`f^*U = 1`, i.e. `f^*` inverts `U ⊆ 1`. -/
theorem factorsThrough_openTopology_iff {E : Type*} [Category E]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (U : PresheafSubterminal C) :
    FactorsThrough F (openTopology U) ↔
      IsIso (F.map ((presheafToSheaf ⊥ (Type u)).map U.ι)) := by
  refine ⟨fun h => isIso_map_of_W F h U.W_openTopology_ι, fun h => ?_⟩
  rw [factorsThrough_iff]
  intro X S hS
  let Φ := presheafToSheaf ⊥ (Type u) ⋙ F
  have hpb := (U.isPullback_sieve X).map Φ
  have : IsIso (Φ.map U.ι) := h
  have h₁ : IsIso (Φ.map (U.sieve X).functorInclusion) := hpb.isIso_snd_of_isIso
  have hle : U.sieve X ≤ S := fun _ f hY => hS f hY
  rw [← Sieve.natTransOfLe_comm hle, Φ.map_comp] at h₁
  have : IsSplitEpi (Φ.map S.functorInclusion) :=
    IsSplitEpi.mk' ⟨inv (Φ.map (Sieve.natTransOfLe hle) ≫ Φ.map S.functorInclusion) ≫
      Φ.map (Sieve.natTransOfLe hle), by simp⟩
  exact isIso_of_mono_of_isSplitEpi (Φ.map S.functorInclusion)

end Opens

section Converse

variable {C : Type u} [SmallCategory C]

/-- Factorisation through a subtopos, as the sheaf condition on the direct image. -/
theorem factorsThrough_iff_isSheaf {E : Type*} [Category E]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (J : GrothendieckTopology C) :
    FactorsThrough F J ↔ ∀ Y, Presheaf.IsSheaf J (F.rightAdjoint.obj Y).obj := by
  rw [factorsThrough_iff, isSheaf_rightAdjoint_iff bot_le]

/-- Factoring through a subtopos, `f` factors through every larger one. -/
theorem FactorsThrough.of_le {E : Type*} [Category E]
    {F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E} [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] {J J' : GrothendieckTopology C} (hF : FactorsThrough F J)
    (h : J' ≤ J) : FactorsThrough F J' := by
  rw [factorsThrough_iff] at hF ⊢
  exact fun X S hS => hF X S (h X hS)

/-- **`f` factors through `Y₁ ∧ Y₂` iff through `Y₁` and through `Y₂` (F2)**, one direction:
the topology of the meet is the supremum. -/
theorem FactorsThrough.sup {E : Type*} [Category E]
    {F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E} [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] {J₁ J₂ : GrothendieckTopology C} (h₁ : FactorsThrough F J₁)
    (h₂ : FactorsThrough F J₂) : FactorsThrough F (J₁ ⊔ J₂) := by
  rw [factorsThrough_iff_isSheaf] at h₁ h₂ ⊢
  intro Y
  have s₁ := (isSheaf_iff_isSheaf_of_type _ _).1 (h₁ Y)
  have s₂ := (isSheaf_iff_isSheaf_of_type _ _).1 (h₂ Y)
  rw [isSheaf_iff_isSheaf_of_type]
  have hle : J₁ ⊔ J₂ ≤ Sheaf.finestTopology {(F.rightAdjoint.obj Y).obj} :=
    sup_le (Sheaf.le_finestTopology _ _ fun P hP => hP ▸ s₁)
      (Sheaf.le_finestTopology _ _ fun P hP => hP ▸ s₂)
  exact Presieve.isSheaf_of_le _ hle (Sheaf.sheaf_for_finestTopology _ rfl)

/-- Composing with the inverse image of a geometric morphism preserves factorisation. -/
theorem FactorsThrough.comp {E E' : Type*} [Category E] [Category E']
    {F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E} [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (G : E ⥤ E') [(F ⋙ G).IsLeftAdjoint]
    [PreservesFiniteLimits (F ⋙ G)] {J : GrothendieckTopology C} (hF : FactorsThrough F J) :
    FactorsThrough (F ⋙ G) J := by
  rw [factorsThrough_iff] at hF ⊢
  intro X S hS
  have := hF X S hS
  rw [Functor.comp_map]
  infer_instance

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}

/-- **The open `f^*U` of `Sh(D, K)`**: the objects of `D` over which the subterminal sheaf
`f^*U` has a section. -/
def preimage (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    (U : PresheafSubterminal C) : PresheafSubterminal D where
  carrier := {d | Nonempty
    ((F.obj ((presheafToSheaf ⊥ (Type u)).obj U.toPresheaf)).obj.obj (Opposite.op d))}
  mem_of_hom g := fun ⟨x⟩ => ⟨(F.obj _).obj.map g.op x⟩

/-- `f^*1` is terminal: its value at each object of `D` has at most one element. -/
theorem subsingleton_obj_terminal
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    [PreservesFiniteLimits F] (d : D) :
    Subsingleton ((F.obj ((presheafToSheaf ⊥ (Type u)).obj (terminalPresheaf C))).obj.obj
      (Opposite.op d)) :=
  (Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj
    (presheafToSheaf ⊥ (Type u) ⋙ F ⋙ sheafToPresheaf K (Type u) ⋙
      (evaluation _ _).obj (Opposite.op d)) _ isTerminal_terminalPresheaf.some)).instSubsingleton

/-- `f^*1` is terminal: its value at each object of `D` is nonempty. -/
theorem nonempty_obj_terminal
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    [PreservesFiniteLimits F] (d : D) :
    Nonempty ((F.obj ((presheafToSheaf ⊥ (Type u)).obj (terminalPresheaf C))).obj.obj
      (Opposite.op d)) :=
  ⟨(Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj
    (presheafToSheaf ⊥ (Type u) ⋙ F ⋙ sheafToPresheaf K (Type u) ⋙
      (evaluation _ _).obj (Opposite.op d)) _ isTerminal_terminalPresheaf.some)).default⟩

/-- **The restriction of `f` to the open `f^*U` factors through `o(U)`.** -/
theorem factorsThrough_resheafify_preimage
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (U : PresheafSubterminal C)
    [(F ⋙ resheafify K (K ⊔ openTopology (preimage F U))).IsLeftAdjoint] :
    FactorsThrough (F ⋙ resheafify K (K ⊔ openTopology (preimage F U))) (openTopology U) := by
  rw [factorsThrough_openTopology_iff, Functor.comp_map, isIso_resheafify_map_iff_W]
  have hι : Mono U.ι :=
    (NatTrans.mono_iff_mono_app _).2 fun X => (mono_iff_injective _).2 fun x y _ =>
      Subtype.ext (Subsingleton.elim _ _)
  have hφ : Mono ((sheafToPresheaf K (Type u)).map
      (F.map ((presheafToSheaf ⊥ (Type u)).map U.ι))) := inferInstance
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  refine ⟨Presheaf.isLocallyInjective_of_injective _ _ fun X =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hφ X), ⟨fun {d} s => ?_⟩⟩
  refine GrothendieckTopology.superset_covering _ ?_
    ((le_sup_right : openTopology _ ≤ K ⊔ _) d (sieve_mem_openTopology _ d))
  rintro d' g ⟨t⟩
  exact ⟨t, @Subsingleton.elim _ (subsingleton_obj_terminal F d') _ _⟩

/-- The inclusion `U' ⊆ U' ∪ U''`. -/
def PresheafSubterminal.inclLeft (U' U'' : PresheafSubterminal C) :
    U'.toPresheaf ⟶ (U' ⊔ U'').toPresheaf where
  app _ := ↾fun x => ⟨x.val, Or.inl x.property⟩

/-- The inclusion `U'' ⊆ U' ∪ U''`. -/
def PresheafSubterminal.inclRight (U' U'' : PresheafSubterminal C) :
    U''.toPresheaf ⟶ (U' ⊔ U'').toPresheaf where
  app _ := ↾fun x => ⟨x.val, Or.inr x.property⟩

/-- **`f^*` preserves the union of two subterminals, as a cover**: if `f` factors through
`o(U' ∪ U'')`, the opens `f^*U'` and `f^*U''` cover `Sh(D, K)`. -/
theorem openTopology_preimage_sup_le
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (U' U'' : PresheafSubterminal C)
    (h : FactorsThrough F (openTopology (U' ⊔ U''))) :
    openTopology (preimage F U' ⊔ preimage F U'') ≤ K := by
  let a := presheafToSheaf (⊥ : GrothendieckTopology C) (Type u)
  let adj := (sheafificationAdjunction (⊥ : GrothendieckTopology C) (Type u)).comp
    (Adjunction.ofIsLeftAdjoint F)
  let A := (F.obj (a.obj U'.toPresheaf)).obj
  let B := (F.obj (a.obj U''.toPresheaf)).obj
  let T := F.obj (a.obj (U' ⊔ U'').toPresheaf)
  let m : A ⨿ B ⟶ T.obj := coprod.desc (F.map (a.map (U'.inclLeft U''))).hom
    (F.map (a.map (U'.inclRight U''))).hom
  let adjK := sheafificationAdjunction K (Type u)
  let m' : (presheafToSheaf K (Type u)).obj (A ⨿ B) ⟶ T := (adjK.homEquiv _ _).symm m
  have hm : toSheafify K (A ⨿ B) ≫ (sheafToPresheaf K (Type u)).map m' = m := by
    rw [← (adjK.homEquiv _ _).apply_symm_apply m, adjK.homEquiv_unit]
  have hepi : Epi m' := ⟨fun {Z} α β hαβ => by
    have h1 : m ≫ α.hom = m ≫ β.hom := by
      have := congrArg (fun f => toSheafify K (A ⨿ B) ≫ (sheafToPresheaf K (Type u)).map f) hαβ
      simp only [Functor.map_comp, ← Category.assoc, hm] at this
      exact this
    have hl : (a ⋙ F).map (U'.inclLeft U'') ≫ α = (a ⋙ F).map (U'.inclLeft U'') ≫ β :=
      (sheafToPresheaf K (Type u)).map_injective (by
        simpa [m] using congrArg (coprod.inl ≫ ·) h1)
    have hr : (a ⋙ F).map (U'.inclRight U'') ≫ α = (a ⋙ F).map (U'.inclRight U'') ≫ β :=
      (sheafToPresheaf K (Type u)).map_injective (by
        simpa [m] using congrArg (coprod.inr ≫ ·) h1)
    rw [← (adj.homEquiv _ _).injective.eq_iff, adj.homEquiv_naturality_left,
      adj.homEquiv_naturality_left] at hl hr
    refine (adj.homEquiv _ _).injective ?_
    ext X x
    rcases x with ⟨⟨⟩, hx | hx⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hl X) ⟨PUnit.unit, hx⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hr X) ⟨PUnit.unit, hx⟩⟩
  have : Presheaf.IsLocallySurjective K ((sheafToPresheaf K (Type u)).map m') :=
    (Sheaf.isLocallySurjective_iff_epi m').2 hepi
  have hls : Presheaf.IsLocallySurjective K m := by
    rw [← hm]
    infer_instance
  have h2 := (factorsThrough_openTopology_iff F _).1 h
  have hiso : IsIso ((sheafToPresheaf K (Type u)).map (F.map (a.map (U' ⊔ U'').ι))) :=
    inferInstance
  intro d S hS
  obtain ⟨s, -⟩ := ((isIso_iff_bijective _).1
    ((NatTrans.isIso_iff_isIso_app _).1 hiso (Opposite.op d))).2
    (nonempty_obj_terminal F d).some
  refine K.superset_covering ?_ (Presheaf.imageSieve_mem K m (U := Opposite.op d) s)
  rintro d' g ⟨p, -⟩
  apply hS g
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (Opposite.op d')) (coprodIsCoprod A B)) p
  rcases j with ⟨⟨⟩ | ⟨⟩⟩
  · exact Or.inl ⟨y⟩
  · exact Or.inr ⟨y⟩

/-- **(3) ⇒ (1), the other half**: under the gluing condition, a morphism factoring through
`V ∨ W` is locally in `V` or `W`, on the opens `f^*U'`, `f^*U''`. -/
theorem locallyIn_of_factorsThrough_inf
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] {JV JW : GrothendieckTopology C} {U' U'' : PresheafSubterminal C}
    (hc : GluingCondition JV JW U' U'') (hF : FactorsThrough F (JV ⊓ JW)) :
    LocallyIn F JV JW := by
  have := isLeftAdjoint_resheafify (le_sup_left : K ≤ K ⊔ openTopology (preimage F U'))
  have := isLeftAdjoint_resheafify (le_sup_left : K ≤ K ⊔ openTopology (preimage F U''))
  refine ⟨preimage F U', preimage F U'',
    openTopology_preimage_sup_le F U' U'' (hF.of_le hc.2.2), ?_, ?_⟩
  · refine ((hF.comp _).sup (factorsThrough_resheafify_preimage F U')).of_le ?_
    rw [inf_sup_openTopology]
    exact le_inf le_sup_left hc.1
  · refine ((hF.comp _).sup (factorsThrough_resheafify_preimage F U'')).of_le ?_
    rw [inf_sup_openTopology]
    exact le_inf hc.2.1 le_sup_left

/-- **(3) ⇒ (1) of the gluing criterion**: under the gluing condition, `V ∨ W` classifies the
morphisms locally in `V` or `W`. -/
@[montpellier "161-2, 48"]
theorem classifies_inf {JV JW : GrothendieckTopology C} {U' U'' : PresheafSubterminal C}
    (hc : GluingCondition JV JW U' U'') : Classifies (JV ⊓ JW) JV JW :=
  fun _ _ _ F _ _ => ⟨locallyIn_of_factorsThrough_inf F hc, factorsThrough_inf_of_locallyIn F⟩

/-- **Statement 1 (p. 48, made precise)**: some subtopos of `Ĉ` classifies the morphisms
locally in `V` or `W` iff the gluing condition holds for some subterminals `U'`, `U''`. -/
@[montpellier "161-2, 48"]
theorem exists_classifies_iff {JV JW : GrothendieckTopology C} :
    (∃ JZ, Classifies JZ JV JW) ↔ ∃ U' U'' : PresheafSubterminal C, GluingCondition JV JW U' U'' :=
  ⟨fun ⟨_, h⟩ => gluingCondition_of_classifies h, fun ⟨_, _, hc⟩ => ⟨_, classifies_inf hc⟩⟩

/-- **Statement 1, with the solution**: `JZ` classifies the morphisms locally in `V` or `W` iff
`JZ` is `V ∨ W` and the gluing condition holds. -/
@[montpellier "161-2, 48"]
theorem classifies_iff {JZ JV JW : GrothendieckTopology C} :
    Classifies JZ JV JW ↔
      JZ = JV ⊓ JW ∧ ∃ U' U'' : PresheafSubterminal C, GluingCondition JV JW U' U'' :=
  ⟨fun h => ⟨eq_inf_of_classifies h, gluingCondition_of_classifies h⟩,
    fun ⟨h, _, _, hc⟩ => h ▸ classifies_inf hc⟩

end Converse


section Subterminals

/-- `U ⊆ 1` is a monomorphism. -/
theorem PresheafSubterminal.mono_ι {C : Type u} [SmallCategory C] (U : PresheafSubterminal C) :
    Mono U.ι :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ _ =>
    Subtype.ext (Subsingleton.elim _ _)

instance PresheafSubterminal.subsingleton_obj {C : Type u} [SmallCategory C]
    (U : PresheafSubterminal C) (X : Cᵒᵖ) : Subsingleton (U.toPresheaf.obj X) :=
  inferInstanceAs (Subsingleton {_x : PUnit.{u + 1} // X.unop ∈ U.carrier})

variable {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}

/-- **The open `o(U)` is the largest subtopos in which `U` becomes `1`**: for a topology `L`,
`openTopology U ≤ L` iff sheafification for `L` inverts `U ⊆ 1`. -/
theorem openTopology_le_iff_W (U : PresheafSubterminal D) (L : GrothendieckTopology D) :
    openTopology U ≤ L ↔ L.W U.ι := by
  refine ⟨fun h => W_of_le h U.W_openTopology_ι, fun h X S hS => ?_⟩
  have := GrothendieckTopology.W.isLocallySurjective h
  refine L.superset_covering ?_
    (Presheaf.imageSieve_mem L U.ι (U := Opposite.op X) (PUnit.unit : PUnit.{u + 1}))
  rintro Y f ⟨t, -⟩
  exact hS f t.property

/-- The support of a sheaf on `D`: the objects over which it has a section. For a subterminal
sheaf it is the subterminal presheaf that the sheaf is (`isoSupport`). -/
def support (T : Sheaf K (Type u)) : PresheafSubterminal D where
  carrier := {d | Nonempty (T.obj.obj (Opposite.op d))}
  mem_of_hom g := fun ⟨x⟩ => ⟨T.obj.map g.op x⟩

theorem preimage_eq_support
    {C : Type u} [SmallCategory C]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    (U : PresheafSubterminal C) :
    preimage F U = support (F.obj ((presheafToSheaf ⊥ (Type u)).obj U.toPresheaf)) :=
  rfl

/-- A subterminal sheaf has at most one section over each object. -/
theorem subsingleton_of_isSubterminal {T : Sheaf K (Type u)} (hT : IsSubterminal T) (d : D) :
    Subsingleton (T.obj.obj (Opposite.op d)) := ⟨fun x y => by
  let adj := sheafificationAdjunction K (Type u)
  have := hT ((adj.homEquiv _ T).symm (yonedaEquiv.symm x))
    ((adj.homEquiv _ T).symm (yonedaEquiv.symm y))
  exact yonedaEquiv.symm.injective ((adj.homEquiv _ T).symm.injective this)⟩

/-- **Subterminal sheaves are the sheaves with at most one section over each object.** -/
theorem isSubterminal_iff {T : Sheaf K (Type u)} :
    IsSubterminal T ↔ ∀ d : D, Subsingleton (T.obj.obj (Opposite.op d)) := by
  refine ⟨fun hT => subsingleton_of_isSubterminal hT, fun h Z f g => ?_⟩
  refine (sheafToPresheaf K (Type u)).map_injective ?_
  ext d x
  exact @Subsingleton.elim _ (h d.unop) _ _

/-- **A subterminal sheaf is its support, as a presheaf.** -/
noncomputable def isoSupport {T : Sheaf K (Type u)} (hT : IsSubterminal T) :
    T.obj ≅ (support T).toPresheaf :=
  NatIso.ofComponents (fun d => Equiv.toIso
    (@equivOfSubsingletonOfSubsingleton _ _ (subsingleton_of_isSubterminal hT d.unop) _
      (fun x => ⟨PUnit.unit, ⟨x⟩⟩) (fun x => x.property.some)))
    (fun _ => by
      ext x
      exact Subsingleton.elim _ _)

/-- **Every subterminal object of `Sh(D, K)` is the sheafification of a subterminal presheaf**,
namely of its support. -/
theorem nonempty_iso_presheafToSheaf_support {T : Sheaf K (Type u)} (hT : IsSubterminal T) :
    Nonempty (T ≅ (presheafToSheaf K (Type u)).obj (support T).toPresheaf) :=
  ⟨sheafificationIso T ≪≫ (presheafToSheaf K (Type u)).mapIso (isoSupport hT)⟩

/-- Conversely, the sheafification of a subterminal presheaf is subterminal. -/
theorem isSubterminal_presheafToSheaf (U : PresheafSubterminal D) :
    IsSubterminal ((presheafToSheaf K (Type u)).obj U.toPresheaf) := by
  have hT : IsTerminal ((presheafToSheaf K (Type u)).obj (terminalPresheaf D)) :=
    IsTerminal.isTerminalObj _ _ isTerminal_terminalPresheaf.some
  have := U.mono_ι
  have hm : Mono ((presheafToSheaf K (Type u)).map U.ι) := inferInstance
  have : Mono (hT.from ((presheafToSheaf K (Type u)).obj U.toPresheaf)) := by
    rw [← hT.hom_ext ((presheafToSheaf K (Type u)).map U.ι) (hT.from _)]
    exact hm
  exact isSubterminal_of_mono_isTerminal_from hT

/-- A presheaf subterminal is contained in the support of its sheafification. -/
theorem mem_support_presheafToSheaf {U : PresheafSubterminal D} {d : D} (hd : d ∈ U.carrier) :
    d ∈ (support ((presheafToSheaf K (Type u)).obj U.toPresheaf)).carrier :=
  ⟨(toSheafify K U.toPresheaf).app _ ⟨PUnit.unit, hd⟩⟩

/-- Over an object of the support of the sheafification of `U`, the sieve of `U` covers. -/
theorem sieve_mem_of_mem_support {U : PresheafSubterminal D} {d : D}
    (hd : d ∈ (support ((presheafToSheaf K (Type u)).obj U.toPresheaf)).carrier) :
    U.sieve d ∈ K d := by
  obtain ⟨x⟩ := hd
  refine K.superset_covering ?_
    (Presheaf.imageSieve_mem K (toSheafify K U.toPresheaf) (U := Opposite.op d) x)
  rintro Y f ⟨t, -⟩
  exact t.property

/-- **A subterminal presheaf and its sheafification define the same open of `Sh(D, K)`.** -/
theorem sup_openTopology_support_presheafToSheaf (U : PresheafSubterminal D) :
    K ⊔ openTopology (support ((presheafToSheaf K (Type u)).obj U.toPresheaf)) =
      K ⊔ openTopology U := by
  ext X S
  rw [mem_sup_openTopology, mem_sup_openTopology]
  refine ⟨fun h Y f hY => h f (mem_support_presheafToSheaf hY), fun h Y f hY => ?_⟩
  refine K.transitive (sieve_mem_of_mem_support hY) _ fun Z g hg => ?_
  rw [← Sieve.pullback_comp]
  exact h (g ≫ f) hg

/-- Two subterminal presheaves cover `Sh(D, K)` iff their sheafifications do. -/
theorem openTopology_support_sup_le_iff (U' U'' : PresheafSubterminal D) :
    openTopology (support ((presheafToSheaf K (Type u)).obj U'.toPresheaf) ⊔
        support ((presheafToSheaf K (Type u)).obj U''.toPresheaf)) ≤ K ↔
      openTopology (U' ⊔ U'') ≤ K := by
  have key : ∀ V' V'' : PresheafSubterminal D, openTopology (V' ⊔ V'') ≤ K ↔
      (K ⊔ openTopology V') ⊓ (K ⊔ openTopology V'') = K := fun V' V'' => by
    rw [← sup_inf_openTopology, ← openTopology_sup, sup_eq_left]
  rw [key, key, sup_openTopology_support_presheafToSheaf,
    sup_openTopology_support_presheafToSheaf]

/-- **The open subtopos of a subterminal sheaf `T` is the largest subtopos in which `T` becomes
terminal**: for `K ≤ L`, `K ⊔ openTopology (support T) ≤ L` iff sheafification for `L` inverts
`T → 1`. -/
theorem sup_openTopology_support_le_iff {L : GrothendieckTopology D} (hKL : K ≤ L)
    {T : Sheaf K (Type u)} (hT : IsSubterminal T) :
    K ⊔ openTopology (support T) ≤ L ↔
      IsIso ((presheafToSheaf L (Type u)).map (toTerminalPresheaf T.obj)) := by
  rw [sup_le_iff, and_iff_right hKL, openTopology_le_iff_W, ← L.W_iff]
  have e : toTerminalPresheaf T.obj = (isoSupport hT).hom ≫ (support T).ι := by
    ext
    rfl
  rw [e, W_comp_iff_of_W_left _ ((L.W_iff _).2 inferInstance)]

variable {C : Type u} [SmallCategory C]

/-- **`LocallyIn` with the opens of `Sh(D, K)` given by its subterminal objects**: there are
subterminal sheaves `T'`, `T''` whose supports cover `Sh(D, K)`, such that `f` restricted to the
open subtopos of `T'` factors through `V` and restricted to that of `T''` through `W`. -/
@[montpellier "161-2, 47"]
def LocallyInSubterminal
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    (JV JW : GrothendieckTopology C) : Prop :=
  ∃ T' T'' : Sheaf K (Type u), IsSubterminal T' ∧ IsSubterminal T'' ∧
    openTopology (support T' ⊔ support T'') ≤ K ∧
    FactorsThrough (F ⋙ resheafify K (K ⊔ openTopology (support T'))) JV ∧
    FactorsThrough (F ⋙ resheafify K (K ⊔ openTopology (support T''))) JW

/-- **The two forms of « locally in `V` or `W` » agree**: opens given by subterminal presheaves
on `D` (`LocallyIn`) or by subterminal objects of `Sh(D, K)` (`LocallyInSubterminal`). -/
theorem locallyIn_iff_locallyInSubterminal
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u))
    (JV JW : GrothendieckTopology C) :
    LocallyIn F JV JW ↔ LocallyInSubterminal F JV JW := by
  constructor
  · rintro ⟨e', e'', he, hV, hW⟩
    refine ⟨_, _, isSubterminal_presheafToSheaf e', isSubterminal_presheafToSheaf e'',
      (openTopology_support_sup_le_iff e' e'').2 he, ?_, ?_⟩
    · rw [sup_openTopology_support_presheafToSheaf]
      exact hV
    · rw [sup_openTopology_support_presheafToSheaf]
      exact hW
  · rintro ⟨T', T'', -, -, he, hV, hW⟩
    exact ⟨_, _, he, hV, hW⟩

/-- **`Classifies` with the opens of the source given by its subterminal objects.** -/
theorem classifies_iff_locallyInSubterminal {JZ JV JW : GrothendieckTopology C} :
    Classifies JZ JV JW ↔ ∀ (D : Type u) [SmallCategory D] (K : GrothendieckTopology D)
      (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
      [PreservesFiniteLimits F], FactorsThrough F JZ ↔ LocallyInSubterminal F JV JW := by
  unfold Classifies
  simp only [locallyIn_iff_locallyInSubterminal]

end Subterminals

/-- **Statement 2 of the issue (pp. 47–48): no subtopos of `R̂` classifies the rings that are
locally of characteristic `p > 0` or of characteristic `0`.** For every topology `JZ` on `R`
(i.e. every subtopos of `R̂`), `JZ` does not classify the geometric morphisms into `R̂` that are
locally in `V = X_car>0` or `W = X_car 0`. Against the page's « Donc OK ». -/
@[montpellier "161-2, 48"]
theorem not_classifies_carPos_carZero (JZ : GrothendieckTopology AffinePresentation) :
    ¬Classifies JZ carPosTopology carZeroTopology := fun h =>
  let ⟨U', U'', hU⟩ := gluingCondition_of_classifies h
  not_gluingCondition U' U'' hU

section Embedding

variable {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}

/-- A morphism of sheaves carries the support of its source into that of its target. -/
theorem mem_support_of_hom {A B : Sheaf K (Type u)} (φ : A ⟶ B) {d : D}
    (hd : d ∈ (support A).carrier) : d ∈ (support B).carrier :=
  let ⟨x⟩ := hd
  ⟨φ.hom.app _ x⟩

/-- **Restriction to an open is conservative on the objects living over it**: a morphism of
`Sh(D, K)` whose target has support in `e`, inverted on the open `e`, is an isomorphism. -/
theorem isIso_of_isIso_resheafify_map_of_support {e : PresheafSubterminal D}
    {A B : Sheaf K (Type u)} (φ : A ⟶ B) (hB : ∀ d, d ∈ (support B).carrier → d ∈ e.carrier)
    (h : IsIso ((resheafify K (K ⊔ openTopology e)).map φ)) : IsIso φ := by
  rw [isIso_resheafify_map_iff_W, GrothendieckTopology.W_iff_isLocallyBijective] at h
  obtain ⟨_, _⟩ := h
  rw [← K.W_sheafToPresheaf_map_iff_isIso, GrothendieckTopology.W_iff_isLocallyBijective]
  refine ⟨⟨fun {X} x y hxy => ?_⟩, ⟨fun {X} s => ?_⟩⟩
  · have hX : X.unop ∈ e.carrier := hB _ (mem_support_of_hom φ ⟨x⟩)
    have := Presheaf.equalizerSieve_mem (K ⊔ openTopology e) _ x y hxy
    simpa using mem_sup_openTopology.1 this (𝟙 _) hX
  · have hX : X ∈ e.carrier := hB _ ⟨s⟩
    have := Presheaf.imageSieve_mem (K ⊔ openTopology e) ((sheafToPresheaf K _).map φ)
      (U := Opposite.op X) s
    simpa using mem_sup_openTopology.1 this (𝟙 _) hX

/-- **A geometric embedding** (Johnstone, *Elephant*, A4.2.8): its direct image `f_*` is fully
faithful. -/
def IsEmbedding {E : Type*} [Category E]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E) [F.IsLeftAdjoint] : Prop :=
  F.rightAdjoint.Full ∧ F.rightAdjoint.Faithful

/-- **The inclusion of the subtopos of `J` factors through `f`**: `Ĉ ⥤ Sh(C, J)` is `f^*`
followed by the inverse image of a geometric morphism. -/
def InclusionFactorsThrough {E : Type*} [Category E]
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E) (J : GrothendieckTopology C) : Prop :=
  ∃ H : E ⥤ Sheaf J (Type u), H.IsLeftAdjoint ∧ Nonempty (PreservesFiniteLimits H) ∧
    Nonempty (resheafify ⊥ J ≅ F ⋙ H)

/-- If the inclusion of `J` factors through `f`, what `f^*` inverts is inverted by
sheafification for `J`. -/
theorem InclusionFactorsThrough.W {E : Type*} [Category E]
    {F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ E} {J : GrothendieckTopology C}
    (hJ : InclusionFactorsThrough F J) {P Q : Cᵒᵖ ⥤ Type u} (φ : P ⟶ Q)
    (hφ : IsIso (F.map ((presheafToSheaf ⊥ (Type u)).map φ))) : J.W φ := by
  obtain ⟨H, -, -, ⟨e⟩⟩ := hJ
  have : IsIso ((F ⋙ H).map ((presheafToSheaf ⊥ (Type u)).map φ)) := by
    rw [Functor.comp_map]
    infer_instance
  rw [← NatIso.isIso_map_iff e, isIso_resheafify_map_iff_W,
    W_sheafToPresheaf_map_presheafToSheaf_map_iff bot_le] at this
  exact this

/-- The map `yoneda Y ⟶ U` for `Y ∈ U`. -/
def PresheafSubterminal.fromYoneda (U : PresheafSubterminal C) {Y : C} (hY : Y ∈ U.carrier) :
    yoneda.obj Y ⟶ U.toPresheaf where
  app _ := ↾fun g => ⟨PUnit.unit, U.mem_of_hom g hY⟩

/-- **The gluing condition from a geometric embedding (Corollary after p. 48, made precise)**:
if a geometric embedding `f : Sh(D, K) → Ĉ` is locally in `V` or `W`, and the inclusions of `V`
and of `W` factor through `f`, then the gluing condition holds. The subterminals `U'`, `U''` are
the direct images of the two opens of the source. -/
@[montpellier "161-2, 49"]
theorem gluingCondition_of_isEmbedding
    (F : Sheaf (⊥ : GrothendieckTopology C) (Type u) ⥤ Sheaf K (Type u)) [F.IsLeftAdjoint]
    [PreservesFiniteLimits F] (hemb : IsEmbedding F) {JV JW : GrothendieckTopology C}
    (hF : LocallyIn F JV JW) (hV : InclusionFactorsThrough F JV)
    (hW : InclusionFactorsThrough F JW) :
    ∃ U' U'' : PresheafSubterminal C, GluingCondition JV JW U' U'' := by
  have := hemb.1
  have := hemb.2
  obtain ⟨T', T'', hT', hT'', he, hV', hW'⟩ := (locallyIn_iff_locallyInSubterminal F JV JW).1 hF
  let a := presheafToSheaf (⊥ : GrothendieckTopology C) (Type u)
  let adj := Adjunction.ofIsLeftAdjoint F
  -- the direct image of a subterminal object is subterminal, and `f^* f_* T ≅ T`
  have key : ∀ T : Sheaf K (Type u), IsSubterminal T →
      ∃ U : PresheafSubterminal C, Nonempty (F.obj (a.obj U.toPresheaf) ≅ T) := by
    intro T hT
    have hG : IsSubterminal (F.rightAdjoint.obj T) := fun Z f g =>
      (adj.homEquiv _ _).symm.injective (hT _ _)
    exact ⟨support (F.rightAdjoint.obj T),
      ⟨F.mapIso (a.mapIso (isoSupport hG).symm ≪≫ (sheafificationIso _).symm) ≪≫
        asIso (adj.counit.app T)⟩⟩
  obtain ⟨U', ⟨e'⟩⟩ := key T' hT'
  obtain ⟨U'', ⟨e''⟩⟩ := key T'' hT''
  -- (ii): `JV ≤ JW ⊔ o(U')`, and symmetrically
  have side : ∀ {J₁ J₂ : GrothendieckTopology C} {U : PresheafSubterminal C}
      {T : Sheaf K (Type u)}, (F.obj (a.obj U.toPresheaf) ≅ T) →
      FactorsThrough (F ⋙ resheafify K (K ⊔ openTopology (support T))) J₁ →
      InclusionFactorsThrough F J₂ → J₁ ≤ J₂ ⊔ openTopology U := by
    intro J₁ J₂ U T eT h₁ h₂ X S hS
    have := isLeftAdjoint_resheafify (le_sup_left : K ≤ K ⊔ openTopology (support T))
    rw [factorsThrough_iff] at h₁
    rw [mem_sup_openTopology]
    intro Y f hY
    rw [← W_functorInclusion_iff]
    refine h₂.W _ (isIso_of_isIso_resheafify_map_of_support (e := support T) _ (fun d hd => ?_)
      (h₁ _ _ (J₁.pullback_stable f hS)))
    exact mem_support_of_hom (F.map (a.map (U.fromYoneda hY)) ≫ eT.hom) hd
  -- (iii): `f^*(U' ∪ U'') = 1`
  have hU : IsIso (F.map (a.map (U' ⊔ U'').ι)) := by
    have := (U' ⊔ U'').mono_ι
    have hm : Mono ((sheafToPresheaf K (Type u)).map (F.map (a.map (U' ⊔ U'').ι))) :=
      inferInstance
    rw [← K.W_sheafToPresheaf_map_iff_isIso, GrothendieckTopology.W_iff_isLocallyBijective]
    refine ⟨Presheaf.isLocallyInjective_of_injective _ _ fun X =>
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm X), ⟨fun {d} s => ?_⟩⟩
    refine K.superset_covering ?_ (he d (sieve_mem_openTopology _ d))
    rintro d' g (hx | hx)
    · obtain ⟨x⟩ := hx
      exact ⟨(F.map (a.map (U'.inclLeft U''))).hom.app _ (e'.inv.hom.app _ x),
          @Subsingleton.elim _ (subsingleton_obj_terminal F d') _ _⟩
    · obtain ⟨x⟩ := hx
      exact ⟨(F.map (a.map (U'.inclRight U''))).hom.app _ (e''.inv.hom.app _ x),
          @Subsingleton.elim _ (subsingleton_obj_terminal F d') _ _⟩
  exact ⟨U', U'', side e' hV' hW, side e'' hW' hV,
    le_inf ((openTopology_le_iff_W _ _).2 (hV.W _ hU))
      ((openTopology_le_iff_W _ _).2 (hW.W _ hU))⟩

/-- **Statement 3 of the issue (p. 49), in the form of the edition's Corollary**: no geometric
morphism from a Grothendieck topos to `R̂` that is locally in `V = X_car>0` or `W = X_car 0`, and
through which the inclusions of `V` and `W` factor, is an embedding. The glued topos `R̂_car` of
p. 49 with its morphism to `R̂` is such a morphism (its opens `V` and `W` cover it); so it is not
an embedding, and `R̂_car` is not a subtopos of `R̂`. -/
@[montpellier "161-2, 49"]
theorem not_isEmbedding_carPos_carZero {D : Type} [SmallCategory D] {K : GrothendieckTopology D}
    (F : Sheaf (⊥ : GrothendieckTopology AffinePresentation) Type ⥤ Sheaf K Type)
    [F.IsLeftAdjoint] [PreservesFiniteLimits F] (hF : LocallyIn F carPosTopology carZeroTopology)
    (hV : InclusionFactorsThrough F carPosTopology)
    (hW : InclusionFactorsThrough F carZeroTopology) : ¬IsEmbedding F := fun hemb =>
  let ⟨U', U'', h⟩ := gluingCondition_of_isEmbedding F hemb hF hV hW
  not_gluingCondition U' U'' h

end Embedding

end Grothendieck.Folder161_2
