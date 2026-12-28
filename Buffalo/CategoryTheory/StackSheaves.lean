/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.StackEquivalence
public import Buffalo.CategoryTheory.ToposTorsors
public import Buffalo.CategoryTheory.ToposPart02d
public import Mathlib.CategoryTheory.Sites.Subcanonical
import Grothendieck.Attr

/-!
# Stacks over a space and stacks over its topos

Let `(C, J)` be a small site whose topology is subcanonical. We show that `C` is a dense subsite of
the topos of sheaves `Sh(C, J)` for its canonical topology: a sieve on a sheaf `E` is covering if
and only if the sections of `E` come locally from the members of the sieve. Therefore the
restriction gives an equivalence between the stacks over `Sh(C, J)` and the stacks over `(C, J)`.
For the site of the open sets of a topological space `X`, these are the stacks over `Sh(X)` and the
stacks over `𝒪(X)`.

A stack is here a fibred category in which the cartesian sections over the covering sieves, and the
arrows between them, are glued (`IsDescentStack`). The comparison with Mathlib's
`Pseudofunctor.IsStack` is not proved.

## Main definitions

* `LocallyCovers`: the sieves on a sheaf from which every section comes locally.

## Main results

* `mem_canonicalTopology_iff`: the covering sieves of the canonical topology of `Sh(C, J)`;
* `isDenseSubsite_yoneda`: `C` is a dense subsite of `Sh(C, J)`;
* `stackRestriction_dense`: the equivalence for a dense subsite;
* `stackRestriction_opens`: the equivalence for a topological space.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:45:38
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe v u₂ v₂ w

open CategoryTheory Opposite TopologicalSpace

open scoped CategoryTheory.BasedFunctor

namespace Buffalo.Topos.Descent

section Site

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C} [J.Subcanonical]
  {E : Sheaf J (Type v)}

/-- The sections of `E` come locally from the members of the sieve `R`. -/
def LocallyCovers (R : Sieve E) : Prop :=
  ∀ ⦃d : C⦄ (b : J.yoneda.obj d ⟶ E), (R.pullback b).functorPullback J.yoneda ∈ J d

theorem LocallyCovers.pullback {R : Sieve E} (h : LocallyCovers R) {E' : Sheaf J (Type v)}
    (f : E' ⟶ E) : LocallyCovers (R.pullback f) := fun d b => by
  rw [← Sieve.pullback_comp]
  exact h (b ≫ f)

/-- Two arrows from a representable sheaf are equal if they are equal locally. -/
theorem yoneda_hom_ext {T : Sheaf J (Type v)} {d : C} {R : Sieve d} (hR : R ∈ J d)
    {f g : J.yoneda.obj d ⟶ T}
    (h : ∀ ⦃e : C⦄ (k : e ⟶ d), R k → J.yoneda.map k ≫ f = J.yoneda.map k ≫ g) : f = g := by
  refine J.yonedaEquiv.injective ?_
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 T.property) R hR).isSeparatedFor.ext fun e k hk => ?_
  rw [J.yonedaEquiv_naturality, J.yonedaEquiv_naturality, h k hk]

/-- Two arrows from a sheaf are equal if they are equal on the sections. -/
theorem sheaf_hom_ext {T : Sheaf J (Type v)} {f g : E ⟶ T}
    (h : ∀ ⦃d : C⦄ (b : J.yoneda.obj d ⟶ E), b ≫ f = b ≫ g) : f = g := by
  refine ObjectProperty.hom_ext _ ?_
  ext ⟨d⟩ x
  have h1 := congrArg J.yonedaEquiv (h (J.yonedaEquiv.symm x))
  rw [J.yonedaEquiv_comp, J.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

/-- The arrows are glued along a sieve from which every section comes locally. -/
theorem LocallyCovers.isSheafFor {R : Sieve E} (h : LocallyCovers R) (T : Sheaf J (Type v)) :
    Presieve.IsSheafFor (yoneda.obj T) R.arrows := by
  intro x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).1 hx
  have H {d : C} (b : J.yoneda.obj d ⟶ E) : ∃ g : J.yoneda.obj d ⟶ T, ∀ ⦃e : C⦄ (k : e ⟶ d)
      (hk : R (J.yoneda.map k ≫ b)), J.yoneda.map k ≫ g = x _ hk := by
    let y : Presieve.FamilyOfElements T.obj ((R.pullback b).functorPullback J.yoneda).arrows :=
      fun e k hk => J.yonedaEquiv (x _ hk)
    have hy : y.Compatible := by
      refine (Presieve.compatible_iff_sieveCompatible y).2 fun e e' k l hk => ?_
      have h1 := hx' (J.yoneda.map k ≫ b) (J.yoneda.map l) hk
      refine Eq.trans ?_ (J.yonedaEquiv_naturality (x _ hk) l).symm
      refine congrArg J.yonedaEquiv (Eq.trans ?_ h1)
      have h2 : J.yoneda.map (l ≫ k) ≫ b = J.yoneda.map l ≫ J.yoneda.map k ≫ b := by
        rw [J.yoneda.map_comp, Category.assoc]
      congr 1
    obtain ⟨t, ht, -⟩ := ((isSheaf_iff_isSheaf_of_type _ _).1 T.property) _ (h b) y hy
    refine ⟨J.yonedaEquiv.symm t, fun e k hk => J.yonedaEquiv.injective ?_⟩
    rw [← J.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact ht k hk
  choose g hg using @H
  have gw {d d' : C} (k : d' ⟶ d) (b : J.yoneda.obj d ⟶ E) (b' : J.yoneda.obj d' ⟶ E)
      (e : J.yoneda.map k ≫ b = b') : J.yoneda.map k ≫ g b = g b' := by
    subst e
    refine yoneda_hom_ext (h (J.yoneda.map k ≫ b)) fun e l hl => ?_
    have h2 : J.yoneda.map (l ≫ k) ≫ b = J.yoneda.map l ≫ J.yoneda.map k ≫ b := by
      rw [J.yoneda.map_comp, Category.assoc]
    have hl' : R (J.yoneda.map (l ≫ k) ≫ b) := by rw [h2]; exact hl
    rw [hg _ l hl, ← Category.assoc, ← J.yoneda.map_comp, hg b (l ≫ k) hl']
    congr 1
  let φ : E ⟶ T := ⟨{
    app := fun d => ↾fun s => J.yonedaEquiv (g (J.yonedaEquiv.symm s))
    naturality := fun d d' k => by
      ext s
      refine Eq.trans ?_ (J.yonedaEquiv_naturality (g (J.yonedaEquiv.symm s)) k.unop).symm
      refine congrArg J.yonedaEquiv (gw k.unop _ _ ?_).symm
      exact J.yonedaEquiv_symm_naturality_left k.unop E s }⟩
  have hφ {d : C} (b : J.yoneda.obj d ⟶ E) : b ≫ φ = g b := by
    refine J.yonedaEquiv.injective ?_
    rw [J.yonedaEquiv_comp]
    exact congrArg (fun c => J.yonedaEquiv (g c)) (J.yonedaEquiv.symm_apply_apply b)
  refine ⟨φ, fun Y f hf => ?_, fun ψ hψ => ?_⟩
  · refine sheaf_hom_ext fun d b => ?_
    change b ≫ f ≫ φ = b ≫ x f hf
    rw [← Category.assoc, hφ]
    refine Eq.trans ?_ (hx' f b hf)
    have h1 := hg (b ≫ f) (𝟙 d) (by
      rw [J.yoneda.map_id, Category.id_comp]; exact R.downward_closed hf b)
    have h2 : J.yoneda.map (𝟙 d) ≫ g (b ≫ f) = g (b ≫ f) := by
      rw [J.yoneda.map_id, Category.id_comp]
    refine h2.symm.trans (h1.trans ?_)
    congr 1
    rw [J.yoneda.map_id, Category.id_comp]
  · refine sheaf_hom_ext fun d b => ?_
    rw [hφ]
    refine yoneda_hom_ext (h b) fun e k hk => ?_
    rw [hg b k hk, ← Category.assoc]
    exact hψ _ hk

/-- The covering sieves of the canonical topology of a topos of sheaves. -/
theorem mem_canonicalTopology_iff (R : Sieve E) :
    R ∈ Sheaf.canonicalTopology (Sheaf J (Type v)) E ↔ LocallyCovers R := by
  constructor
  · intro hR d b
    let ι := Σ e : C, {c : J.yoneda.obj e ⟶ E // R c}
    obtain ⟨T, hT, h⟩ := Buffalo.Topos.Classify.locally_of_jointlyEpi (ι := ι)
      (Y := fun j => J.yoneda.obj j.1) (fun j => j.2.val) (fun {T} f g h => by
        refine ((Sheaf.isSheaf_yoneda_obj T) R hR).isSeparatedFor.ext fun Y l hl => ?_
        refine sheaf_hom_ext fun e c => ?_
        change c ≫ l ≫ f = c ≫ l ≫ g
        rw [← Category.assoc, ← Category.assoc]
        exact h ⟨e, c ≫ l, R.downward_closed hl c⟩) (J.yonedaEquiv b)
    refine J.superset_covering (fun e k hk => ?_) hT
    obtain ⟨⟨e', c, hc⟩, y, hy⟩ := h k hk
    change R (J.yoneda.map k ≫ b)
    have h1 : J.yoneda.map k ≫ b = J.yonedaEquiv.symm y ≫ c := by
      refine J.yonedaEquiv.injective ?_
      rw [← J.yonedaEquiv_naturality, J.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hy.symm
    rw [h1]
    exact R.downward_closed hc _
  · intro h
    refine Sheaf.mem_finestTopology_of_forall_isSheafFor ?_
    rintro _ ⟨T, rfl⟩ E' f
    exact (h.pullback f).isSheafFor T

variable (J) in
/-- A small subcanonical site is a dense subsite of its topos of sheaves. -/
instance isDenseSubsite_yoneda :
    J.yoneda.IsDenseSubsite J (Sheaf.canonicalTopology (Sheaf J (Type v))) where
  isCoverDense' := ⟨fun E => (mem_canonicalTopology_iff _).2 fun d b => by
    refine J.superset_covering (fun e k _ => ?_) (J.top_mem d)
    exact ⟨⟨e, 𝟙 _, J.yoneda.map k ≫ b, Category.id_comp _⟩⟩⟩
  functorPushforward_mem_iff {U R} := by
    have key {d : C} (k : d ⟶ U) :
        ((R.functorPushforward J.yoneda).pullback (J.yoneda.map k)).functorPullback J.yoneda =
          R.pullback k := by
      ext e l
      change R.functorPushforward J.yoneda (J.yoneda.map l ≫ J.yoneda.map k) ↔ R (l ≫ k)
      constructor
      · rintro ⟨V, a, c, ha, e⟩
        have h1 : l ≫ k = J.yoneda.preimage c ≫ a :=
          J.yoneda.map_injective (by simpa using e)
        rw [h1]
        exact R.downward_closed ha _
      · intro h
        exact ⟨e, l ≫ k, 𝟙 _, h, by simp⟩
    rw [mem_canonicalTopology_iff]
    constructor
    · intro h
      have := h (J.yoneda.map (𝟙 U))
      rwa [key, Sieve.pullback_id] at this
    · intro h d b
      obtain ⟨k, rfl⟩ := J.yoneda.map_surjective b
      rw [key]
      exact J.pullback_stable k h

end Site

/-! ## The equivalence between the stacks -/

/-- The restriction gives an equivalence between the stacks over `S` and the stacks over a dense
subsite `C`: it sends the stacks to stacks, it is an equivalence on the categories of the cartesian
functors between two stacks, and every stack over `C` is equivalent to the restriction of a stack
over `S`. -/
theorem stackRestriction_dense {C : Type w} [SmallCategory C] {S : Type (w + 1)} [LargeCategory S]
    (i : C ⥤ S) [i.Full] [i.Faithful] (J : GrothendieckTopology C) (K : GrothendieckTopology S)
    [i.IsDenseSubsite J K] :
    (∀ X : BasedCategory.{w, w + 1} S, IsDescentStack X.p K →
      IsDescentStack (restrBased i X).p J) ∧
    (∀ (X Y : BasedCategory.{w, w + 1} S) (hX : IsDescentStack X.p K) (hY : IsDescentStack Y.p K),
      haveI := hX.isFibered
      haveI := hY.isFibered
      (restrHom i : CartHom X Y ⥤ CartHom (restrBased i X) (restrBased i Y)).IsEquivalence) ∧
    (∀ Z : BasedCategory.{w, w + 1} C, IsDescentStack Z.p J →
      ∃ X : BasedCategory.{w, w + 1} S, IsDescentStack X.p K ∧
        ∃ Θ : CartHom (restrBased i X) Z, IsEquivOver Θ.obj) := by
  have := Functor.IsDenseSubsite.isCoverDense J K i
  refine ⟨fun X hX => hX.restr, fun X Y hX hY => ?_, fun Z hZ => ?_⟩
  · have := hX.isFibered
    have := hY.isFibered
    exact restrHom_isEquivalence hY
  · have := hZ.isFibered
    exact ⟨BasedCategory.ofFunctor (Extension.proj Z.p i), Extension.isDescentStack (J := J) hZ,
      ⟨Extension.evalBased Z.p i, fun _ _ _ _ _ _ h => Extension.eval_cart h⟩,
      Extension.evalBased_isEquivOver⟩

/-- URU5jgTvjhU-27938 (7:45:38) [prop] The restriction and the extension give an equivalence between
the stacks over `𝒪(X)` and the stacks over `Sh(X)`, with its canonical topology. The restriction of
a stack is a stack; the restriction is an equivalence, that is fully faithful and essentially
surjective, on the categories of the cartesian functors between two stacks; and every stack over
`𝒪(X)` is equivalent over `𝒪(X)` to the restriction of a stack over `Sh(X)`. The stacks are the
fibred categories in which the cartesian sections over the covering sieves, and their arrows, are
glued (`IsDescentStack`); the comparison with Mathlib's `Pseudofunctor.IsStack` is not proved. -/
@[buffalo "URU5jgTvjhU-27938"]
theorem stackRestriction_opens (X : TopCat.{w}) :
    (∀ F : BasedCategory.{w, w + 1} (Sheaf (Opens.grothendieckTopology X) (Type w)),
      IsDescentStack F.p (Sheaf.canonicalTopology _) →
      IsDescentStack (restrBased (Opens.grothendieckTopology X).yoneda F).p
        (Opens.grothendieckTopology X)) ∧
    (∀ (F G : BasedCategory.{w, w + 1} (Sheaf (Opens.grothendieckTopology X) (Type w)))
      (hF : IsDescentStack F.p (Sheaf.canonicalTopology _))
      (hG : IsDescentStack G.p (Sheaf.canonicalTopology _)),
      haveI := hF.isFibered
      haveI := hG.isFibered
      (restrHom (Opens.grothendieckTopology X).yoneda : CartHom F G ⥤
        CartHom (restrBased (Opens.grothendieckTopology X).yoneda F)
          (restrBased (Opens.grothendieckTopology X).yoneda G)).IsEquivalence) ∧
    (∀ Z : BasedCategory.{w, w + 1} (Opens X),
      IsDescentStack Z.p (Opens.grothendieckTopology X) →
      ∃ F : BasedCategory.{w, w + 1} (Sheaf (Opens.grothendieckTopology X) (Type w)),
        IsDescentStack F.p (Sheaf.canonicalTopology _) ∧
        ∃ Θ : CartHom (restrBased (Opens.grothendieckTopology X).yoneda F) Z,
          IsEquivOver Θ.obj) :=
  stackRestriction_dense (Opens.grothendieckTopology X).yoneda (Opens.grothendieckTopology X)
    (Sheaf.canonicalTopology _)

end Buffalo.Topos.Descent
