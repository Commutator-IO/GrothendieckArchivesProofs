/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingsOverSheafIdempotents
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.Ring.Limits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the functor `(I, A₀) ↦ A` in a general topos

A topos is given as the category of the sheaves of sets on a small site `(C, J)`. We consider the
pairs `(I, A₀)` formed of a locally constant sheaf `I` of rank `n` and of a `0`-connected ring `A₀`
of the topos `Sh(C, J)/I`, written on the elements of `I`: it is given by the rings `A₀ (T, x)`, for
`T` an object of `C` and `x` a section of `I` on `T`, with the descent condition for the covering
sieves of `J`. The functor which sends `(I, A₀)` to its direct image is fully faithful, if the
morphisms between the sheaves of rings are those which are bijective on the idempotents, that is on
the sheaves of the connected components.

## Main definitions

* `ConnPair J n`: the category of the pairs `(I, A₀)`;
* `RingSheaf J`: the category of the sheaves of rings, with the homomorphisms bijective on the
  idempotents;
* `ConnPair.toRing`: the direct image functor.

## Main results

* `isSheaf_push`: the direct image is a sheaf;
* `ConnPair.toRing_full`, `ConnPair.toRing_faithful`: the functor is fully faithful.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:00:09
-/

@[expose] public section

universe v

open CategoryTheory Opposite

namespace Buffalo.Topos.RingOver

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-! ## The direct image is a sheaf -/

variable {J} in
/-- The direct image of a ring over `K` is a sheaf of rings. -/
theorem isSheaf_push {K : Cᵒᵖ ⥤ Type v} {A₀ : K.Elements ⥤ CommRingCat.{v}}
    (hA : IsRingOver J A₀) : Presheaf.IsSheaf J (push A₀) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat.{v}),
    isSheaf_iff_isSheaf_of_type]
  intro T S hS y hy
  let y' {T' : C} (g : T' ⟶ T) (hg : S g) : Sec A₀ (op T') := y g hg
  have hy' {T' T'' : C} (g : T' ⟶ T) (hg : S g) (k : T'' ⟶ T') :
      Sec.restrict k.op (y' g hg) = y' (k ≫ g) (S.downward_closed hg k) :=
    ((Presieve.compatible_iff_sieveCompatible y).1 hy g k hg).symm
  have hv {e : K.Elements} {T' : C} (g : T' ⟶ T) (hg : S g) (f : op T' ⟶ e.obj)
      (g' : e.obj.unop ⟶ T) (hg' : S g') (h : f.unop ≫ g = g') :
      Sec.ev e f (y' g hg) = Sec.ev e (𝟙 _) (y' g' hg') := by
    subst h
    have h1 := congrArg (Sec.ev e (𝟙 _)) (hy' g hg f.unop)
    rw [Sec.ev_restrict] at h1
    exact (congrArg (fun f => Sec.ev e f (y' g hg)) (Category.comp_id f).symm).trans h1
  have key (q : Σ e : K.Elements, (op T ⟶ e.obj)) := hA q.1 (S.pullback q.2.unop)
    (J.pullback_stable _ hS) (fun e' ψ h => Sec.ev e' (𝟙 _) (y' (ψ.hom.unop ≫ q.2.unop) h))
    fun e' e'' ψ χ h h' => (Sec.res_ev _ _ χ).trans ((congrArg (fun f => Sec.ev e'' f _)
      (Category.id_comp χ.hom)).trans (hv _ h χ.hom _ h' (Category.assoc _ _ _).symm))
  choose a ha ha' using key
  let a₀ : Sec A₀ (op T) := ⟨a, fun e e' f ψ => ha' ⟨e', f ≫ ψ.hom⟩ _ fun e'' χ h => by
    have h0 : S ((ψ ≫ χ).hom.unop ≫ f.unop) := by
      have h1 : S (χ.hom.unop ≫ (f ≫ ψ.hom).unop) := h
      rwa [unop_comp, ← Category.assoc] at h1
    refine (res_res ψ χ _).trans ((ha ⟨e, f⟩ e'' (ψ ≫ χ) h0).trans ?_)
    have h3 (g g' : e''.obj.unop ⟶ T) (hg : S g) (hg' : S g') (hgg : g = g') :
        Sec.ev e'' (𝟙 _) (y' g hg) = Sec.ev e'' (𝟙 _) (y' g' hg') := by subst hgg; rfl
    exact h3 _ _ _ _ (Category.assoc _ _ _)⟩
  refine ⟨a₀, fun T' g hg => Sec.ext fun e f => ?_, fun b hb => Sec.ext fun e f => ?_⟩
  · have h0 : S ((𝟙 e.obj).unop ≫ (g.op ≫ f).unop) := by
      have h1 : (𝟙 e.obj).unop ≫ (g.op ≫ f).unop = f.unop ≫ g := Category.id_comp _
      rw [h1]
      exact S.downward_closed hg _
    have h1 := ha ⟨e, g.op ≫ f⟩ e (𝟙 e) h0
    exact ((res_id e _).symm.trans h1).trans (hv g hg f _ h0 (Category.id_comp _).symm).symm
  · refine ha' ⟨e, f⟩ _ fun e' ψ h => ?_
    let b' : Sec A₀ (op T) := b
    have h1 : Sec.restrict (ψ.hom.unop ≫ f.unop).op b' = y' _ h := hb _ h
    refine (Sec.res_ev b' f ψ).trans ?_
    rw [← h1, Sec.ev_restrict]
    exact congrArg (fun f => Sec.ev e' f b') (Category.comp_id _).symm

/-! ## The two categories and the functor -/

/-- The composition of the pairs. -/
def PairHom.comp {I L M : Cᵒᵖ ⥤ Type v} {A₀ : I.Elements ⥤ CommRingCat.{v}}
    {B₀ : L.Elements ⥤ CommRingCat.{v}} {D₀ : M.Elements ⥤ CommRingCat.{v}} (p : PairHom A₀ B₀)
    (q : PairHom B₀ D₀) : PairHom A₀ D₀ where
  base := q.base ≫ p.base
  hom :=
    { app := fun e => p.hom.app ((NatTrans.mapElements q.base).obj e) ≫ q.hom.app e
      naturality := fun e e' ψ => by
        have h1 := p.hom.naturality ((NatTrans.mapElements q.base).map ψ)
        have h2 := q.hom.naturality ψ
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q.hom.app e') h1)).trans ?_
        exact (Category.assoc _ _ _).trans ((congrArg (p.hom.app _ ≫ ·) h2).trans
          (Category.assoc _ _ _).symm) }

/-- The identity pair. -/
def PairHom.id {I : Cᵒᵖ ⥤ Type v} (A₀ : I.Elements ⥤ CommRingCat.{v}) : PairHom A₀ A₀ where
  base := 𝟙 I
  hom :=
    { app := fun e => 𝟙 (A₀.obj e)
      naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

/-- The pairs `(I, A₀)`: a locally constant sheaf of sets `I` of rank `n` on the site `(C, J)`, and
a `0`-connected ring `A₀` of the topos over `I`, written on the elements of `I`. -/
structure ConnPair (n : ℕ) : Type (v + 1) where
  /-- The sheaf of sets. -/
  I : Cᵒᵖ ⥤ Type v
  /-- It is a sheaf. -/
  isSheaf : Presieve.IsSheaf J I
  /-- It is locally constant of rank `n`. -/
  rank : LocallyConstRank J I n
  /-- The ring over `I`. -/
  A₀ : I.Elements ⥤ CommRingCat.{v}
  /-- It satisfies the descent condition. -/
  ring : IsRingOver J A₀
  /-- It is `0`-connected. -/
  conn : ZeroConnected J A₀

namespace ConnPair

variable {J} {n : ℕ}

/-- The morphisms: an isomorphism between the sheaves of sets, given by its inverse, and a
homomorphism over it. -/
@[ext]
structure Hom (X Y : ConnPair J n) where
  /-- The pair. -/
  toPair : PairHom X.A₀ Y.A₀
  /-- The morphism between the sheaves of sets is an isomorphism. -/
  isIso : IsIso toPair.base

lemma push_injective (X Y : ConnPair J n) :
    Function.Injective (PairHom.push : PairHom X.A₀ Y.A₀ → _) :=
  (PairHom.push_bijective X.ring Y.ring Y.conn X.rank X.isSheaf).1

instance : Category (ConnPair J n) where
  Hom := Hom
  id X := ⟨PairHom.id X.A₀, inferInstanceAs (IsIso (𝟙 X.I))⟩
  comp a b := ⟨a.toPair.comp b.toPair, by
    have := a.isIso
    have := b.isIso
    exact inferInstanceAs (IsIso (b.toPair.base ≫ a.toPair.base))⟩
  id_comp a := Hom.ext (push_injective _ _ rfl)
  comp_id a := Hom.ext (push_injective _ _ rfl)
  assoc a b c := Hom.ext (push_injective _ _ rfl)

end ConnPair

/-- The sheaves of rings on the site `(C, J)`, with the homomorphisms which are bijective on the
idempotents. -/
structure RingSheaf : Type (v + 1) where
  /-- The presheaf of rings. -/
  A : Cᵒᵖ ⥤ CommRingCat.{v}
  /-- It is a sheaf. -/
  isSheaf : Presheaf.IsSheaf J A

namespace RingSheaf

variable {J}

/-- The homomorphisms which are bijective on the idempotents. -/
@[ext]
structure Hom (X Y : RingSheaf J) where
  /-- The homomorphism. -/
  hom : X.A ⟶ Y.A
  /-- The condition on the idempotents. -/
  bij : IsPiZeroIso hom

instance : Category (RingSheaf J) where
  Hom := Hom
  id X := ⟨𝟙 X.A, fun _ => Set.bijOn_id _⟩
  comp a b := ⟨a.hom ≫ b.hom, fun T => (b.bij T).comp (a.bij T)⟩

end RingSheaf

namespace ConnPair

variable (n : ℕ)

/-- The direct image functor `(I, A₀) ↦ A`. -/
def toRing : ConnPair J n ⥤ RingSheaf J where
  obj X := ⟨push X.A₀, isSheaf_push X.ring⟩
  map {X Y} a := ⟨a.toPair.push, by
    have := a.isIso
    exact a.toPair.isPiZeroIso_of_isIso X.ring X.conn Y.ring Y.conn⟩

/-- ORG14LNb5gE-14409 (4:00:09) [prop]: the functor `(I, A₀) ↦ A` is full. The topos is the
category of the sheaves of sets on a small site `(C, J)`. The objects of the source are the pairs
formed of a locally constant sheaf `I` of rank `n` and of a `0`-connected ring `A₀` of the topos
over `I`, written on the elements of `I`; the morphisms are the isomorphisms between the sheaves of
sets with a homomorphism over them. The morphisms of the target are the homomorphisms of sheaves of
rings which are bijective on the idempotents, that is on the sheaves of the connected components. -/
@[buffalo "ORG14LNb5gE-14409"]
theorem toRing_full : (toRing J n).Full := ⟨fun {X Y} g => by
  obtain ⟨p, hp⟩ := (PairHom.push_bijective X.ring Y.ring Y.conn X.rank X.isSheaf).2 g.hom
  have h : IsPiZeroIso p.push := hp ▸ g.bij
  exact ⟨⟨p, p.isIso_base h X.ring X.conn Y.ring Y.conn X.rank Y.rank X.isSheaf Y.isSheaf⟩,
    RingSheaf.Hom.ext hp⟩⟩

/-- ORG14LNb5gE-14409 (4:00:09) [prop]: the functor `(I, A₀) ↦ A` of `toRing_full` is faithful. -/
@[buffalo "ORG14LNb5gE-14409"]
theorem toRing_faithful : (toRing J n).Faithful :=
  ⟨fun {X Y} _ _ h => Hom.ext (push_injective X Y (congrArg RingSheaf.Hom.hom h))⟩

end ConnPair

end Buffalo.Topos.RingOver
