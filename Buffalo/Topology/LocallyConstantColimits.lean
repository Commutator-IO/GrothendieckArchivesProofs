/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.SubtopoiCounterexample
public import Buffalo.CategoryTheory.ToposClassifiedPoints
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the locally constant objects are not stable under colimits

An object `A` of a topos is locally constant if there is a covering of the terminal object by
objects `U i` over each of which `A` becomes isomorphic to a constant object
(`IsLocallyConstant`). In the topos of sheaves on a space `X`, the sheaf represented by an open
set `V` is locally constant if and only if `V` is closed (`isLocallyConstant_opn_iff`). If `X` is
totally disconnected, compact and Hausdorff, every open set is a directed union of open and closed
sets; so, unless `X` is finite, the locally constant sheaves are not stable under filtered colimits
(`not_isClosedUnderColimits`). Hence no topos `R` with an object `Z` represents the theory of the
locally constant objects (`locallyConstant_not_represented`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:47:12
-/

@[expose] public section

universe v u w

open CategoryTheory Limits TopologicalSpace Opposite

namespace Buffalo.Topos.Subtopos

open Buffalo.Topos.Part02 Buffalo.Topos.Classify Buffalo.Topos.Exactness

noncomputable section

/-! ## Locally constant objects -/

section Def

variable {E : Type w} [Category.{v} E] [HasFiniteLimits E]

variable (E) in
/-- The locally constant objects of `E`: there is a covering of the terminal object by a small
family of objects `U i`, and sets `K i`, such that `A` becomes isomorphic over `U i` to the constant
object with value `K i`, the sum of `K i` copies of the terminal object. -/
def IsLocallyConstant [HasCoproducts.{v} E] : ObjectProperty E := fun A =>
  ∃ (ι : Type v) (U : ι → E) (K : ι → Type v),
    (∀ {T : E} (a b : ⊤_ E ⟶ T),
      (∀ i, terminal.from (U i) ≫ a = terminal.from (U i) ≫ b) → a = b) ∧
    ∀ i, Nonempty ((Over.star (U i)).obj A ≅ (Over.star (U i)).obj (∐ fun _ : K i => ⊤_ E))

lemma nonempty_hom_of_star {U A B T : E} (e : (Over.star U).obj A ≅ (Over.star U).obj B)
    (g : T ⟶ U) (a : T ⟶ A) : Nonempty (T ⟶ B) :=
  ⟨((Over.forgetAdjStar U).homEquiv (Over.mk g) B).symm
    ((Over.forgetAdjStar U).homEquiv (Over.mk g) A a ≫ e.hom)⟩

lemma nonempty_star_iso {U A B : E} (hA : ∀ T, Subsingleton (T ⟶ A))
    (hB : ∀ T, Subsingleton (T ⟶ B))
    (h : ∀ (T : E) (_ : T ⟶ U), Nonempty (T ⟶ A) ↔ Nonempty (T ⟶ B)) :
    Nonempty ((Over.star U).obj A ≅ (Over.star U).obj B) := by
  have hs : ∀ {A : E}, (∀ T, Subsingleton (T ⟶ A)) → ∀ Z : Over U,
      Subsingleton (Z ⟶ (Over.star U).obj A) := fun {A} hA Z =>
    @Equiv.subsingleton _ _ ((Over.forgetAdjStar U).homEquiv Z A).symm (hA _)
  have hf : ∀ {A B : E}, (∀ (T : E) (_ : T ⟶ U), Nonempty (T ⟶ A) → Nonempty (T ⟶ B)) →
      Nonempty ((Over.star U).obj A ⟶ (Over.star U).obj B) := fun {A B} h => by
    obtain ⟨b⟩ := h _ ((Over.star U).obj A).hom
      ⟨((Over.forgetAdjStar U).homEquiv ((Over.star U).obj A) A).symm (𝟙 _)⟩
    exact ⟨(Over.forgetAdjStar U).homEquiv ((Over.star U).obj A) B b⟩
  obtain ⟨f⟩ := hf fun T g => (h T g).1
  obtain ⟨g⟩ := hf fun T g => (h T g).2
  exact ⟨⟨f, g, (hs hA _).elim _ _, (hs hB _).elim _ _⟩⟩

end Def

/-! ## Open sets -/

variable {X : TopCat.{u}}

/-- The morphisms from the sheaf represented by `W` are the sections over `W`. -/
abbrev sec {W : Opens X} {F : TopCat.Sheaf (Type u) X} : (opn W ⟶ F) ≃ F.obj.obj (op W) :=
  (Opens.grothendieckTopology X).yonedaEquiv

/-- The morphism defined by an inclusion of open sets. -/
abbrev incl {W W' : Opens X} (h : W ≤ W') : opn W ⟶ opn W' :=
  (Opens.grothendieckTopology X).yoneda.map (homOfLE h)

lemma le_of_hom {W W' : Opens X} (f : opn W ⟶ opn W') : W ≤ W' := leOfHom (sec f)

instance (F : TopCat.Sheaf (Type u) X) (W : Opens X) : Subsingleton (F ⟶ opn W) :=
  ⟨fun f g => by ext U x; exact opens_hom_eq _ _⟩

lemma hom_ext_opn {F G : TopCat.Sheaf (Type u) X} {a b : F ⟶ G}
    (h : ∀ (W : Opens X) (z : opn W ⟶ F), z ≫ a = z ≫ b) : a = b := by
  ext W x
  have h1 : ∀ c : F ⟶ G, sec (sec.symm x ≫ c) = c.hom.app W x := fun c =>
    ((Opens.grothendieckTopology X).yonedaEquiv_comp _ c).trans
      (congrArg (c.hom.app W) (sec.apply_symm_apply x))
  exact (h1 a).symm.trans ((congrArg sec (h W.unop (sec.symm x))).trans (h1 b))

lemma hom_ext_cover {F : TopCat.Sheaf (Type u) X} {W : Opens X} {a b : opn W ⟶ F}
    (h : ∀ p ∈ W, ∃ (W' : Opens X) (h' : W' ≤ W), p ∈ W' ∧ incl h' ≫ a = incl h' ≫ b) : a = b := by
  choose W' h' hp hab using fun p : W => h p.val p.property
  refine sec.injective (TopCat.Sheaf.eq_of_locally_eq' F W' W (fun p => homOfLE (h' p))
    (fun p hp' => Opens.mem_iSup.2 ⟨⟨p, hp'⟩, hp ⟨p, hp'⟩⟩) _ _ fun p => ?_)
  refine ((Opens.grothendieckTopology X).yonedaEquiv_naturality a (homOfLE (h' p))).trans ?_
  exact (congrArg sec (hab p)).trans
    ((Opens.grothendieckTopology X).yonedaEquiv_naturality b (homOfLE (h' p))).symm

/-- The sheaf represented by the empty set is an initial object. -/
def opnBotIsInitial : IsInitial (opn (⊥ : Opens X)) :=
  have h : ∀ F : TopCat.Sheaf (Type u) X, Unique (F.obj.obj (op ⊥)) := fun F =>
    Types.isTerminalEquivUnique _ (TopCat.Sheaf.isTerminalOfEmpty F)
  IsInitial.ofUniqueHom (fun F => sec.symm (h F).default) fun F _ =>
    sec.injective (((h F).uniq _).trans ((h F).uniq _).symm)

lemma isGiraudTopos_sh : IsGiraudTopos (TopCat.Sheaf (Type u) X) := sheaf_isGiraudTopos _

/-- The constant sheaf with value `K`. -/
abbrev cst (X : TopCat.{u}) (K : Type u) : TopCat.Sheaf (Type u) X :=
  ∐ fun _ : K => ⊤_ (TopCat.Sheaf (Type u) X)

lemma le_bot_of_cst {K : Type u} [IsEmpty K] {W : Opens X} (f : opn W ⟶ cst X K) : W ≤ ⊥ :=
  le_of_hom (f ≫ Sigma.desc fun k => isEmptyElim k)

lemma subsingleton_cst {K : Type u} (hK : Subsingleton K) (T : TopCat.Sheaf (Type u) X) :
    Subsingleton (T ⟶ cst X K) := by
  rcases isEmpty_or_nonempty K with _ | ⟨⟨k⟩⟩
  · let i : cst X K ⟶ opn ⊥ := Sigma.desc fun k => isEmptyElim k
    refine ⟨fun a b => ?_⟩
    have h : i ≫ opnBotIsInitial.to _ = 𝟙 _ := Sigma.hom_ext _ _ fun k => isEmptyElim k
    rw [← Category.comp_id a, ← Category.comp_id b, ← h, ← Category.assoc, ← Category.assoc,
      Subsingleton.elim (a ≫ i) (b ≫ i)]
  · have h : terminal.from (cst X K) ≫ Sigma.ι (fun _ : K => ⊤_ (TopCat.Sheaf (Type u) X)) k =
        𝟙 _ := Sigma.hom_ext _ _ fun k' => by
      obtain rfl := Subsingleton.elim k k'
      rw [← Category.assoc, terminal.hom_ext (Sigma.ι _ k ≫ _) (𝟙 _), Category.id_comp,
        Category.comp_id]
    refine ⟨fun a b => ?_⟩
    rw [← Category.comp_id a, ← Category.comp_id b, ← h, ← Category.assoc, ← Category.assoc,
      terminal.hom_ext (a ≫ _) (b ≫ _)]

/-- The sheaf represented by an open and closed set is locally constant: it is the constant sheaf
with one element on this set, and the empty sheaf on its complement. -/
lemma isLocallyConstant_opn {V : Opens X} (hV : IsClosed (V : Set X)) :
    IsLocallyConstant (TopCat.Sheaf (Type u) X) (opn V) := by
  let V' : Opens X := ⟨(V : Set X)ᶜ, hV.isOpen_compl⟩
  refine ⟨ULift.{u} Bool, fun b => cond b.down (opn V) (opn V'),
    fun b => ULift.{u} (PLift (b.down = true)), fun {T} a b h => ?_, ?_⟩
  · refine hom_ext_opn fun W z => hom_ext_cover fun p hp => ?_
    have key : ∀ {W' : Opens X} (h1 : W' ≤ W) (i : ULift.{u} Bool)
        (_ : opn W' ⟶ cond i.down (opn V) (opn V')),
        incl h1 ≫ z ≫ a = incl h1 ≫ z ≫ b := fun h1 i g => by
      rw [← Category.assoc, ← Category.assoc,
        terminal.hom_ext (incl h1 ≫ z) (g ≫ terminal.from _), Category.assoc, Category.assoc, h i]
    by_cases hpV : p ∈ V
    · exact ⟨W ⊓ V, inf_le_left, ⟨hp, hpV⟩, key _ ⟨true⟩ (incl inf_le_right)⟩
    · exact ⟨W ⊓ V', inf_le_left, ⟨hp, hpV⟩, key _ ⟨false⟩ (incl inf_le_right)⟩
  · rintro ⟨b⟩
    refine nonempty_star_iso (fun _ => inferInstance)
      (subsingleton_cst inferInstance) fun T g => ?_
    cases b with
    | true =>
      exact ⟨fun _ => ⟨terminal.from _ ≫ Sigma.ι (fun _ : ULift.{u} (PLift (true = true)) =>
        ⊤_ (TopCat.Sheaf (Type u) X)) ⟨⟨rfl⟩⟩⟩, fun _ => ⟨g⟩⟩
    | false =>
      have h0 : IsEmpty (ULift.{u} (PLift (false = true))) := ⟨fun x => by simpa using x.down.down⟩
      refine ⟨fun ⟨f⟩ => ?_, fun ⟨f⟩ => ⟨f ≫ Sigma.desc fun k => isEmptyElim k⟩⟩
      let q : T ⟶ opn ⊥ := ObjectProperty.homMk
        { app := fun W => ↾fun t => homOfLE fun p hp =>
            (leOfHom ((show T ⟶ opn V' from g).hom.app W t) hp :) (leOfHom (f.hom.app W t) hp) }
      exact ⟨q ≫ opnBotIsInitial.to _⟩

lemma isClosed_of_isLocallyConstant {V : Opens X}
    (h : IsLocallyConstant (TopCat.Sheaf (Type u) X) (opn V)) : IsClosed (V : Set X) := by
  obtain ⟨ι, U, K, hU, he⟩ := h
  let A : Opens X := sSup {W | ∃ i, Nonempty (opn W ⟶ U i)}
  have hA : (⊤ : Opens X) ≤ A := by
    let m : opn A ⟶ ⊤_ _ := terminal.from _
    have hm : Mono m := ⟨fun a b _ => Subsingleton.elim _ _⟩
    have hm' : Epi m := ⟨fun {T} a b hab => hU a b fun i => by
      let q : U i ⟶ opn A := ObjectProperty.homMk
        { app := fun W => ↾fun t => homOfLE (le_sSup ⟨i, ⟨sec.symm t⟩⟩) }
      rw [terminal.hom_ext (terminal.from (U i)) (q ≫ m), Category.assoc, Category.assoc, hab]⟩
    have := (isGiraudTopos_iff.1 (isGiraudTopos_sh (X := X))).balanced m
    exact le_of_hom (terminal.from _ ≫ inv m)
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨W, ⟨i, ⟨g⟩⟩, hxW⟩ := Opens.mem_sSup.1 (hA (show x ∈ ⊤ from trivial))
  obtain ⟨e⟩ := he i
  refine Filter.mem_of_superset (W.isOpen.mem_nhds hxW) fun y hy hyV => ?_
  rcases isEmpty_or_nonempty (K i) with _ | ⟨⟨k⟩⟩
  · obtain ⟨f⟩ := nonempty_hom_of_star e (incl (inf_le_left : W ⊓ V ≤ W) ≫ g) (incl inf_le_right)
    exact le_bot_of_cst f ⟨hy, hyV⟩
  · obtain ⟨f⟩ := nonempty_hom_of_star e.symm g
      (terminal.from _ ≫ Sigma.ι (fun _ : K i => ⊤_ (TopCat.Sheaf (Type u) X)) k)
    exact hx (le_of_hom f hxW)

/-- The sheaf represented by an open set `V` is locally constant if and only if `V` is closed. -/
theorem isLocallyConstant_opn_iff {V : Opens X} :
    IsLocallyConstant (TopCat.Sheaf (Type u) X) (opn V) ↔ IsClosed (V : Set X) :=
  ⟨isClosed_of_isLocallyConstant, isLocallyConstant_opn⟩

/-! ## Directed unions of open and closed sets -/

/-- The open and closed sets contained in `V`, ordered by inclusion. -/
abbrev ClopenIn (V : Opens X) : Type u := {C : Opens X // IsClosed (C : Set X) ∧ C ≤ V}

instance (V : Opens X) : IsFiltered (ClopenIn V) :=
  have : IsDirectedOrder (ClopenIn V) := ⟨fun C D => ⟨⟨C.val ⊔ D.val,
    C.property.1.union D.property.1, sup_le C.property.2 D.property.2⟩,
    (le_sup_left : C.val ≤ _), (le_sup_right : D.val ≤ _)⟩⟩
  have : Nonempty (ClopenIn V) := ⟨⟨⊥, isClosed_empty, bot_le⟩⟩
  inferInstance

/-- The sheaves represented by the open and closed sets contained in `V`. -/
def clopenDiagram (V : Opens X) : ClopenIn V ⥤ TopCat.Sheaf (Type u) X where
  obj C := opn C.val
  map h := incl (leOfHom h)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The cocone of the inclusions in `V`. -/
def clopenCocone (V : Opens X) : Cocone (clopenDiagram V) where
  pt := opn V
  ι := { app := fun C => incl C.property.2
         naturality := fun _ _ _ => Subsingleton.elim (α := _ ⟶ opn V) _ _ }

/-- If the open and closed sets form a basis of the topology, the sheaf represented by an open set
`V` is the colimit of the sheaves represented by the open and closed sets contained in `V`. -/
theorem clopenCocone_isColimit (hX : IsTopologicalBasis {s : Set X | IsClopen s}) (V : Opens X) :
    Nonempty (IsColimit (clopenCocone V)) := by
  have hcov : ∀ p ∈ V, ∃ C : ClopenIn V, p ∈ C.val := fun p hp => by
    obtain ⟨C, hC, hpC, hCV⟩ := hX.exists_subset_of_mem_open hp V.isOpen
    exact ⟨⟨⟨C, hC.isOpen⟩, hC.isClosed, hCV⟩, hpC⟩
  have key : ∀ s : Cocone (clopenDiagram V), ∃ a : opn V ⟶ s.pt, ∀ C : ClopenIn V,
      incl C.property.2 ≫ a = s.ι.app C := fun s => by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' s.pt (fun C : ClopenIn V => C.val) V
      (fun C => homOfLE C.property.2) (fun p hp => Opens.mem_iSup.2 (hcov p hp))
      (fun C => sec (s.ι.app C)) fun C D => by
        let B : ClopenIn V := ⟨C.val ⊓ D.val, C.property.1.inter D.property.1,
          inf_le_left.trans C.property.2⟩
        have h1 := s.w (homOfLE (inf_le_left : B.val ≤ C.val) : B ⟶ C)
        have h2 := s.w (homOfLE (inf_le_right : B.val ≤ D.val) : B ⟶ D)
        exact ((Opens.grothendieckTopology X).yonedaEquiv_naturality (s.ι.app C) _).trans
          ((congrArg sec (h1.trans h2.symm)).trans
            ((Opens.grothendieckTopology X).yonedaEquiv_naturality (s.ι.app D) _).symm)
    refine ⟨sec.symm t, fun C => sec.injective ?_⟩
    refine ((Opens.grothendieckTopology X).yonedaEquiv_naturality (sec.symm t)
      (homOfLE C.property.2)).symm.trans ?_
    rw [Equiv.apply_symm_apply]
    exact ht C
  choose a ha using key
  refine ⟨{ desc := a, fac := ha, uniq := fun s m hm => hom_ext_cover fun p hp => ?_ }⟩
  obtain ⟨C, hC⟩ := hcov p hp
  exact ⟨C.val, C.property.2, hC, (hm C).trans (ha s C).symm⟩

/-- ORG14LNb5gE-13632 (3:47:12) [cex] The locally constant objects of a topos are not stable under
colimits, even filtered: on a compact, Hausdorff and totally disconnected space which is not finite,
the locally constant sheaves are not. The sheaf represented by an open set which is not closed is
not locally constant (`isLocallyConstant_opn_iff`), and it is a filtered colimit of sheaves
represented by open and closed sets (`clopenCocone_isColimit`). -/
@[buffalo "ORG14LNb5gE-13632"]
theorem not_isClosedUnderColimits [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [Infinite X] : ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J),
      ¬ (IsLocallyConstant (TopCat.Sheaf (Type u) X)).IsClosedUnderColimitsOfShape J := by
  obtain ⟨x, hx⟩ : ∃ x : X, ¬ IsOpen {x} := by
    by_contra h
    push Not at h
    have := discreteTopology_iff_isOpen_singleton.2 h
    exact not_finite_iff_infinite.2 ‹Infinite X› finite_of_compact_of_discrete
  let V : Opens X := ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩
  refine ⟨ClopenIn V, inferInstance, inferInstance, fun h => hx ?_⟩
  obtain ⟨hc⟩ := clopenCocone_isColimit
    (zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 inferInstance) V
  have h1 := h.colimitsOfShape_le _ ⟨ObjectProperty.ColimitOfShape.mk
    { diag := clopenDiagram V, ι := (clopenCocone V).ι, isColimit := hc }
      fun C => isLocallyConstant_opn C.property.1⟩
  have h2 : IsOpen (({x}ᶜ : Set X)ᶜ) := (isClosed_of_isLocallyConstant h1).isOpen_compl
  rwa [compl_compl] at h2

/-- The value at an object `Z` of `R` of the inverse images `R ⥤ E`. -/
abbrev evalAt {R : Type w} [Category.{v} R] (Z : R) (E : Type w) [Category.{v} E] :
    InvIm R E ⥤ E :=
  (IsInverseImage R E).ι ⋙ (evaluation R E).obj Z

/-- ORG14LNb5gE-13632 (3:47:12) [cex] The theory of the locally constant objects is not
representable: there is no topos `R` with an object `Z` such that, for every topos `E`, the functor
`G ↦ G(Z)` is an equivalence from the category of the inverse images `R ⥤ E` to the full subcategory
of the locally constant objects of `E`. For such an `R`, the locally constant objects of `E` would
be stable under filtered colimits, which is not the case for the sheaves on the Cantor space. -/
@[buffalo "ORG14LNb5gE-13632"]
theorem locallyConstant_not_represented :
    ¬ ∃ (R : Type (u + 1)) (_ : Category.{u} R) (Z : R), IsGiraudTopos R ∧
      ∀ (E : Type (u + 1)) [Category.{u} E] [HasFiniteLimits E] [HasCoproducts.{u} E],
        IsGiraudTopos E → (evalAt Z E).Full ∧ (evalAt Z E).Faithful ∧
          (evalAt Z E).essImage = IsLocallyConstant E := by
  rintro ⟨R, _, Z, hR, h⟩
  let X : TopCat.{u} := TopCat.of (ULift.{u} ℕ → Bool)
  have : CompactSpace X := inferInstanceAs (CompactSpace (ULift.{u} ℕ → Bool))
  have : T2Space X := inferInstanceAs (T2Space (ULift.{u} ℕ → Bool))
  have : TotallyDisconnectedSpace X :=
    inferInstanceAs (TotallyDisconnectedSpace (ULift.{u} ℕ → Bool))
  have : Infinite X := inferInstanceAs (Infinite (ULift.{u} ℕ → Bool))
  obtain ⟨J, _, _, hJ⟩ := not_isClosedUnderColimits (X := X)
  have hE := isGiraudTopos_sh (X := X)
  obtain ⟨_, _, h3⟩ := h (TopCat.Sheaf (Type u) X) hE
  have := hasColimits_of_isGiraudTopos hE
  obtain ⟨_, _⟩ := filteredColimits_invIm hR hE J
  have : PreservesColimitsOfShape J (evalAt Z (TopCat.Sheaf (Type u) X)) :=
    comp_preservesColimitsOfShape _ _
  exact hJ (h3 ▸ inferInstance)

end

end Buffalo.Topos.Subtopos
