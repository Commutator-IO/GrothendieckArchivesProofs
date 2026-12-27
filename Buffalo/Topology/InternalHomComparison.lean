/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.EtaleSubobjects
public import Mathlib.CategoryTheory.Monoidal.Closed.Functor
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Sites.CartesianClosed
import Grothendieck.Attr

/-!
# Buffalo, topos theory: inverse image and internal Hom

For a continuous map `f : X → Y`, the canonical arrows `f^* 𝓗om(F, G) → 𝓗om(f^* F, f^* G)` and
`f^* 𝓟(F) → 𝓟(f^* F)`.

## Main results

* `homComparison`: the arrow `f^* 𝓗om(F, G) → 𝓗om(f^* F, f^* G)`, characterised by
  `homComparison_ev`: it is compatible with the evaluation arrows;
* `powerComparison`: the arrow `f^* 𝓟(F) → 𝓟(f^* F)`;
* `homComparison_isIso`: `homComparison` is an isomorphism for `f` étale;
* `homComparison_stalk_not_isIso`: it is not one for a fibre functor.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

universe v₁ u₁ u₂ u

namespace Buffalo.Topos.Etale

open Buffalo.Topos Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Torsor

variable {X Y : TopCat.{u}}

-- On sheaves of sets, only the monoidal structure given by finite products is used.
attribute [-instance] ObjectProperty.fullMonoidalSubcategory

instance (f : X ⟶ Y) : PreservesLimitsOfShape (Discrete WalkingPair)
    (TopCat.Sheaf.pullback (Type u) f) :=
  have := pullback_preservesFiniteLimits f
  inferInstance

/-- The category of the sheaves of sets on a space is cartesian closed. -/
instance closedSheaf (X : TopCat.{u}) : MonoidalClosed (TopCat.Sheaf (Type u) X) :=
  cartesianClosedOfReflective' (sheafToPresheaf (Opens.grothendieckTopology X) (Type u))
    { obj F := ⟨F.obj, (Presheaf.isSheaf_of_iso_iff F.property.choose_spec.some).1
        F.property.choose.property⟩
      map f := ⟨f.hom⟩ } (Iso.refl _)

/-- URU5jgTvjhU-24459 (6:47:39) [prop] The canonical arrow
`f^* 𝓗om(F, G) → 𝓗om(f^* F, f^* G)`. -/
@[buffalo "URU5jgTvjhU-24459"]
def homComparison (f : X ⟶ Y) (F G : TopCat.Sheaf (Type u) Y) :
    (TopCat.Sheaf.pullback (Type u) f).obj ((ihom F).obj G) ⟶
      (ihom ((TopCat.Sheaf.pullback (Type u) f).obj F)).obj
        ((TopCat.Sheaf.pullback (Type u) f).obj G) :=
  (expComparison (TopCat.Sheaf.pullback (Type u) f) F).app G

/-- URU5jgTvjhU-24459 (6:47:39) [prop] The arrow `homComparison` is the one which corresponds to the
inverse image of the evaluation `F × 𝓗om(F, G) → G`. -/
@[buffalo "URU5jgTvjhU-24459"]
theorem homComparison_ev (f : X ⟶ Y) (F G : TopCat.Sheaf (Type u) Y) :
    _ ◁ homComparison f F G ≫ (ihom.ev _).app _ =
      inv (CartesianMonoidalCategory.prodComparison (TopCat.Sheaf.pullback (Type u) f) _ _) ≫
        (TopCat.Sheaf.pullback (Type u) f).map ((ihom.ev F).app G) :=
  expComparison_ev _ _ _

/-- URU5jgTvjhU-24459 (6:47:39) [prop] The canonical arrow `f^* 𝓟(F) → 𝓟(f^* F)`: the composite of
`f^* 𝓗om(F, Ω) → 𝓗om(f^* F, f^* Ω)` with the arrow `f^* Ω → Ω` which classifies the image by `f^*`
of the universal subobject. -/
@[buffalo "URU5jgTvjhU-24459"]
def powerComparison (f : X ⟶ Y) (𝒞 : Subobject.Classifier (TopCat.Sheaf (Type u) Y))
    (𝒞' : Subobject.Classifier (TopCat.Sheaf (Type u) X)) (F : TopCat.Sheaf (Type u) Y) :
    (TopCat.Sheaf.pullback (Type u) f).obj (powerObj 𝒞 F) ⟶
      powerObj 𝒞' ((TopCat.Sheaf.pullback (Type u) f).obj F) :=
  homComparison f F 𝒞.Ω ≫
    (ihom _).map (𝒞'.χ ((TopCat.Sheaf.pullback (Type u) f).map 𝒞.truth))

/-! ### The case of an étale map -/

section Frobenius

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  {D : Type u₂} [Category.{v₁} D] [CartesianMonoidalCategory D]

omit [Category.{v₁} D] [CartesianMonoidalCategory D] in
lemma lift_id_whiskerLeft_fst {F Z W G : C} (p : W ⟶ F) (o : W ⟶ Z) (k : F ⟶ G) :
    lift p (𝟙 W) ≫ F ◁ o ≫ fst F Z ≫ k = p ≫ k := by
  simp

lemma frobenius_fst {L : D ⥤ C} {R : C ⥤ D} (h : L ⊣ R) (A : C) (B : D) :
    (frobeniusMorphism R h A).app B ≫ fst A (L.obj B) = L.map (fst (R.obj A) B) ≫
      h.counit.app A := by
  simp [frobeniusMorphism]

lemma frobenius_snd {L : D ⥤ C} {R : C ⥤ D} (h : L ⊣ R) (A : C) (B : D) :
    (frobeniusMorphism R h A).app B ≫ snd A (L.obj B) = L.map (snd (R.obj A) B) := by
  simp [frobeniusMorphism]

/-- Let `D` be equivalent to `C/E`, let `L : D → C/E → C` and let `R` be a right adjoint of `L`. The
canonical arrow `L(R(A) × B) → A × L(B)` is an isomorphism. -/
lemma isIso_frobenius {E : C} (e : D ≌ Over E) {R : C ⥤ D} (h : e.functor ⋙ Over.forget E ⊣ R)
    (A : C) : IsIso (frobeniusMorphism R h A) := by
  let L : D ⥤ C := e.functor ⋙ Over.forget E
  let q (B : D) : L.obj B ⟶ E := (e.functor.obj B).hom
  have hq {B B' : D} (s : B ⟶ B') : L.map s ≫ q B' = q B := Over.w (e.functor.map s)
  have hfull {B B' : D} (k : L.obj B ⟶ L.obj B') (hk : k ≫ q B' = q B) :
      ∃ s : B ⟶ B', L.map s = k := by
    let k' : e.functor.obj B ⟶ e.functor.obj B' := Over.homMk k hk
    exact ⟨e.functor.preimage k', congrArg (Over.forget E).map (e.functor.map_preimage k')⟩
  have hfaithful {B B' : D} (s t : B ⟶ B') (hst : L.map s = L.map t) : s = t := L.map_injective hst
  have hsurj {T : C} (p : T ⟶ E) : ∃ (T' : D) (i : L.obj T' ≅ T), i.hom ≫ p = q T' :=
    ⟨e.inverse.obj (Over.mk p), (Over.forget E).mapIso (e.counitIso.app (Over.mk p)),
      Over.w (e.counitIso.hom.app (Over.mk p))⟩
  have hadj {T' : D} (s t : T' ⟶ R.obj A)
      (hst : L.map s ≫ h.counit.app A = L.map t ≫ h.counit.app A) : s = t :=
    (h.homEquiv T' A).symm.injective (by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]; exact hst)
  suffices ∀ B : D, IsIso ((frobeniusMorphism R h A).app B) from NatIso.isIso_of_isIso_app _
  intro B
  let φ : L.obj (R.obj A ⊗ B) ⟶ A ⊗ L.obj B := (frobeniusMorphism R h A).app B
  have h1 : φ ≫ fst _ _ = L.map (fst _ _) ≫ h.counit.app A :=
    frobenius_fst h A B
  have h2 : φ ≫ snd _ _ = L.map (snd _ _) := frobenius_snd h A B
  change IsIso φ
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  constructor
  · intro t t' (htt : t ≫ φ = t' ≫ φ)
    have h3 : t ≫ L.map (fst _ _) ≫ h.counit.app A = t' ≫ L.map (fst _ _) ≫ h.counit.app A := by
      rw [← h1, ← Category.assoc, htt, Category.assoc]
    have h4 : t ≫ L.map (snd _ _) = t' ≫ L.map (snd _ _) := by
      rw [← h2, ← Category.assoc, htt, Category.assoc]
    obtain ⟨T', i, hi⟩ := hsurj (t ≫ q _)
    have h5 : t ≫ q _ = t' ≫ q _ := by
      rw [← hq (snd _ _), ← Category.assoc, h4, Category.assoc]
    obtain ⟨s, hs⟩ := hfull (i.hom ≫ t) (by rw [Category.assoc, hi])
    obtain ⟨s', hs'⟩ := hfull (i.hom ≫ t') (by rw [Category.assoc, ← h5, hi])
    have h6 : s = s' := by
      apply CartesianMonoidalCategory.hom_ext
      · apply hadj
        rw [L.map_comp, L.map_comp, hs, hs']
        simp only [Category.assoc]
        rw [h3]
      · apply hfaithful
        rw [L.map_comp, L.map_comp, hs, hs', Category.assoc, Category.assoc, h4]
    rw [← cancel_epi i.hom, ← hs, ← hs', h6]
  · intro (t : T ⟶ A ⊗ L.obj B)
    obtain ⟨T', i, hi⟩ := hsurj (t ≫ snd _ _ ≫ q B)
    obtain ⟨β, hβ⟩ := hfull (i.hom ≫ t ≫ snd _ _) (by simpa only [Category.assoc] using hi)
    let α : T' ⟶ R.obj A := h.homEquiv T' A (i.hom ≫ t ≫ fst _ _)
    have hα : L.map α ≫ h.counit.app A = i.hom ≫ t ≫ fst _ _ :=
      (Adjunction.homEquiv_counit h _ _ _).symm.trans ((h.homEquiv T' A).symm_apply_apply _)
    refine ⟨i.inv ≫ L.map (lift α β), ?_⟩
    change (i.inv ≫ L.map (lift α β)) ≫ φ = t
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, h1, ← L.map_comp_assoc, lift_fst, hα, i.inv_hom_id_assoc]
    · rw [Category.assoc, Category.assoc, h2, ← L.map_comp, lift_snd, hβ, i.inv_hom_id_assoc]

end Frobenius

/-- URU5jgTvjhU-24649 (6:50:49) [cex] For `f` étale, that is for the projection of an étale space
`E` over `Y`, the canonical arrow `f^* 𝓗om(F, G) → 𝓗om(f^* F, f^* G)` is an isomorphism. -/
@[buffalo "URU5jgTvjhU-24649"]
theorem homComparison_isIso (E : Et Y) (F G : TopCat.Sheaf (Type u) Y) :
    IsIso (homComparison (projTop E) F G) := by
  have := isIso_frobenius (sheafOverEquiv E) (sheafOverForgetAdj E) F
  have := expComparison_iso_of_frobeniusMorphism_iso (TopCat.Sheaf.pullback (Type u) (projTop E))
    (sheafOverForgetAdj E) F
  exact inferInstanceAs (IsIso ((expComparison _ F).app G))

/-! ### The counterexample of a fibre functor -/

section Fibre

variable {H : TopCat.Sheaf (Type u) X} {x : X}

/-- The inclusion of the sheaf represented by an open set in the final sheaf. -/
def opensι (V : Opens X) : opensSheaf V ⟶ opensSheaf (⊤ : Opens X) :=
  (opensSheaf_hom V _).symm (homOfLE le_top)

lemma opensι_app (V W : Opens X) (i : W ⟶ V) : (opensι V).hom.app (op W) i = homOfLE le_top :=
  Subsingleton.elim (α := (W ⟶ ⊤)) _ _

/-- Two sections of `H` over `X` have the same germ at `x` if and only if they agree near `x`; the
sections are seen as arrows from the final sheaf. -/
lemma stalk_eq_iff (u v : opensSheaf (⊤ : Opens X) ⟶ H) :
    (stalkAt X x).map u = (stalkAt X x).map v ↔
      ∃ V : Opens X, x ∈ V ∧ opensι V ≫ u = opensι V ≫ v := by
  have key (w : opensSheaf (⊤ : Opens X) ⟶ H) (V : Opens X) :
      opensSheaf_hom V H (opensι V ≫ w) = w.hom.app (op V) (homOfLE le_top) := by
    rw [opensSheaf_hom_comp]
    exact congrArg (w.hom.app (op V)) (Subsingleton.elim (α := (V ⟶ ⊤)) _ _)
  have hnat (w : opensSheaf (⊤ : Opens X) ⟶ H) {V W : Opens X} (i : W ⟶ V) :
      H.obj.map i.op (w.hom.app (op V) (homOfLE le_top)) = w.hom.app (op W) (homOfLE le_top) :=
    (NatTrans.naturality_apply w.hom i.op _).symm.trans
      (congrArg (w.hom.app (op W)) (Subsingleton.elim (α := (W ⟶ ⊤)) _ _))
  constructor
  · intro h
    let e : (opensSheaf (⊤ : Opens X)).obj.obj (op ⊤) := 𝟙 (⊤ : Opens X)
    have h1 : (TopCat.Presheaf.stalkFunctor (Type u) x).map u.hom
        (TopCat.Presheaf.germ (opensSheaf (⊤ : Opens X)).obj ⊤ x trivial e) =
        (TopCat.Presheaf.stalkFunctor (Type u) x).map v.hom
        (TopCat.Presheaf.germ (opensSheaf (⊤ : Opens X)).obj ⊤ x trivial e) :=
      ConcreteCategory.congr_hom h _
    have h2 := (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x trivial u.hom e).symm.trans
      (h1.trans (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x trivial v.hom e))
    obtain ⟨W, hW, i, i', h3⟩ := TopCat.Presheaf.germ_eq _ x trivial trivial _ _ h2
    refine ⟨W, hW, (opensSheaf_hom W H).injective ?_⟩
    rw [key, key, ← hnat u i, ← hnat v i]
    obtain rfl : i' = i := Subsingleton.elim _ _
    exact h3
  · rintro ⟨V, hV, h⟩
    ext z
    obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (opensSheaf (⊤ : Opens X)).obj z
    refine (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU u.hom t).trans (Eq.trans ?_
      (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hU v.hom t).symm)
    refine TopCat.Presheaf.germ_ext H.obj (U ⊓ V) ⟨hU, hV⟩ (homOfLE inf_le_left)
      (homOfLE inf_le_left) ?_
    obtain rfl : t = homOfLE le_top := Subsingleton.elim (α := (U ⟶ ⊤)) _ _
    refine (hnat u _).trans (Eq.trans ?_ (hnat v _).symm)
    have h1 := congrArg (fun w => w.hom.app (op (U ⊓ V)) (homOfLE inf_le_right)) h
    have h2 := opensι_app V (U ⊓ V) (homOfLE inf_le_right)
    exact (congrArg (u.hom.app _) h2).symm.trans (h1.trans (congrArg (v.hom.app _) h2))

variable (X) in
/-- The sheaf of all the subsets of the open sets of `X`. -/
def subsetsSheaf : TopCat.Sheaf (Type u) X :=
  ⟨X.presheafToTypes fun _ => Prop, TopCat.Presheaf.toTypes_isSheaf _ _⟩

/-- The arrow from the final sheaf to the sheaf of all subsets defined by a subset of `X`. -/
def subsetHom (P : X → Prop) : opensSheaf (⊤ : Opens X) ⟶ subsetsSheaf X :=
  (opensSheaf_hom ⊤ (subsetsSheaf X)).symm (show (⊤ : Opens X) → Prop from fun y => P y)

lemma opensι_subsetHom (P : X → Prop) (V : Opens X) :
    opensSheaf_hom V (subsetsSheaf X) (opensι V ≫ subsetHom P) =
      (show V → Prop from fun y => P y) := rfl

lemma opensι_subsetHom_eq_iff (P Q : X → Prop) (V : Opens X) :
    opensι V ≫ subsetHom P = opensι V ≫ subsetHom Q ↔ ∀ y ∈ V, (P y ↔ Q y) := by
  rw [← (opensSheaf_hom V (subsetsSheaf X)).injective.eq_iff, opensι_subsetHom, opensι_subsetHom]
  exact ⟨fun h y hy => iff_of_eq (congrFun h ⟨y, hy⟩),
    fun h => funext fun y => propext (h y.val y.property)⟩

/-- URU5jgTvjhU-24649 (6:50:49) [cex] Let `x` be a point of a `T₁` space `X` which is not isolated
(for instance the point `0` of `ℝ`), and let `S` be the fibre functor at `x`. The arrow
`S(𝓗om(F, G)) → Hom(S(F), S(G))` is not an isomorphism in general: for `F` a suitable coproduct of
copies of the final sheaf and `G` the sheaf of all subsets, it is not injective. -/
@[buffalo "URU5jgTvjhU-24649"]
theorem homComparison_stalk_not_isIso [T1Space X] (x : X) (hx : ¬ IsOpen ({x} : Set X)) :
    ∃ F G : TopCat.Sheaf (Type u) X, ¬ IsIso ((expComparison (stalkAt X x) F).app G) := by
  let S := stalkAt X x
  let Z := opensSheaf (⊤ : Opens X)
  let ι := {V : Opens X // x ∈ V}
  let F : TopCat.Sheaf (Type u) X := ∐ fun _ : ι => Z
  let G := subsetsSheaf X
  let s (V : ι) : Z ⟶ G := subsetHom fun y => y ∉ V.val
  let z : Z ⟶ G := subsetHom fun _ => False
  let a : F ⟶ G := Sigma.desc s
  let b : F ⟶ G := Sigma.desc fun _ => z
  refine ⟨F, G, fun hiso => ?_⟩
  have h1 : S.map a = S.map b := by
    refine (isColimitOfPreserves S (coproductIsCoproduct fun _ : ι => Z)).hom_ext fun ⟨V⟩ => ?_
    change S.map (Sigma.ι (fun _ : ι => Z) V) ≫ S.map a =
      S.map (Sigma.ι (fun _ : ι => Z) V) ≫ S.map b
    rw [← S.map_comp, ← S.map_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc]
    exact (stalk_eq_iff _ _).2 ⟨V.val, V.property, (opensι_subsetHom_eq_iff _ _ _).2 fun y hy =>
      ⟨fun h => h hy, False.elim⟩⟩
  have h2 (f : F ⊗ Z ⟶ G) : S.map (MonoidalClosed.curry f) ≫ (expComparison S F).app G =
      MonoidalClosed.curry (inv (CartesianMonoidalCategory.prodComparison S F Z) ≫ S.map f) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, uncurry_expComparison, MonoidalClosed.uncurry_curry,
      ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc, ← S.map_comp,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have h3 : S.map (MonoidalClosed.curry (fst F Z ≫ a)) =
      S.map (MonoidalClosed.curry (fst F Z ≫ b)) := by
    rw [← cancel_mono ((expComparison S F).app G), h2, h2, S.map_comp, S.map_comp, h1]
  obtain ⟨V, hV, h4⟩ := (stalk_eq_iff _ _).1 h3
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left] at h4
  have h5 := MonoidalClosed.curry_injective h4
  have h6 (W : ι) : opensι V ≫ s W = opensι V ≫ z := by
    have h7 := congrArg (fun k => lift (opensι V ≫ Sigma.ι (fun _ : ι => Z) W) (𝟙 _) ≫ k) h5
    rw [lift_id_whiskerLeft_fst, lift_id_whiskerLeft_fst, Category.assoc, Category.assoc] at h7
    exact (congrArg (opensι V ≫ ·) (Sigma.ι_comp_desc s W)).symm.trans
      (h7.trans (congrArg (opensι V ≫ ·) (Sigma.ι_comp_desc (fun _ : ι => z) W)))
  obtain ⟨y, hyV, hy⟩ : ∃ y ∈ V, y ≠ x := by
    by_contra! h
    refine hx ?_
    have h7 : ({x} : Set X) = V :=
      (Set.singleton_subset_iff.2 hV).antisymm fun y hy => h y hy
    rw [h7]
    exact V.isOpen
  exact ((opensι_subsetHom_eq_iff _ _ _).1
    (h6 ⟨⟨{y}ᶜ, isOpen_compl_singleton⟩, fun h => hy h.symm⟩) y hyV).1 fun h => h rfl

end Fibre

end Buffalo.Topos.Etale
