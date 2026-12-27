/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11Poincare
import Grothendieck.Attr

/-!
# Folder 11 (pages 37 and 41): special simplicial Poincaré algebras with signs

Page 37: a simplicial bivariant algebra is a contravariant functor `I ↦ A(I)` from the finite
non-empty sets to the bivariant algebras; it is *special* if, for `I = I' ⊔ I''`, the
`α^* : A(I') → A(I)`, `β^* : A(I'') → A(I)` define an isomorphism `A(I') ⊗ A(I'') ≅ A(I)`; and,
restricted to those whose value `A(pt)` at a point is a Poincaré algebra, `A ↦ A(pt)` is an
equivalence with the Poincaré algebras. Page 41 repeats it for the gauged algebras.

Here, with the Koszul signs: a simplicial algebra of `𝒫₀` is a functor `NEFinᵒᵖ ⥤ 𝒫₀` (`NEFinᵒᵖ`
the powers `X^I`, `I` finite non-empty; `𝒫₀` the Poincaré algebras of even degree, gauged, with
`f = (f_*, f^*)`). In `𝒫₀` the graded tensor product `A ⊗ B`, with its Koszul signs, is the
product (`GAlg.tensorIsLimit`, page 28); so *special* means that `F` sends the products
`X^{I ⊔ J} = X^I × X^J` to products: the morphism `F(I ⊔ J) → F(I) ⊗ F(J)` with components
`F(α)`, `F(β)` is an isomorphism (`P0.Special`).

## Main results

* `P0.Special`: Künneth isomorphisms `F(I ⊔ J) ≅ F(I) ⊗ F(J)`.
* `P0.eq_of_app_pt` (pages 37 and 41): evaluation at a point is faithful on special objects: two
  natural transformations into a special `G` that agree at the point agree everywhere.
* `P0.exists_natTrans` (pages 37 and 41): it is full: a morphism `F(pt) → G(pt)` of `𝒫₀`, `G`
  special, extends to a natural transformation `F → G`.
* `P0.exists_special` (pages 37 and 41): it is essentially surjective: every `P` of `𝒫₀` is
  `F(pt)` for the special functor `I ↦ P^{⊗ I}`.
* `P0.evaluation_equivalence` (pages 37 and 41): evaluation at a point is an equivalence from the
  full subcategory of special functors `NEFinᵒᵖ ⥤ 𝒫₀` onto `𝒫₀`.

The proof computes no sign. It holds in any category `C` with binary products (no final object
needed): `isPowCone_proj`, a special `G` sends `X^I` to the `I`-th power of `G(pt)`, with
projections `G(pᵢ)` (induction on `|I|` from the binary Künneth isomorphisms, `NEFin.induction`);
`extend`, a morphism `F(pt) → G(pt)` extends uniquely through these powers; `powFunctor`, a
chosen power `P^I` for each `I`, the maps given by the universal property, is special
(`powFunctor_isSpecial`) with value `P` (`powFunctorPt`); `evalPt_isEquivalence`. For `𝒫₀` the
product is the graded tensor product (`GAlg.tensorIsLimit`, page 28), so `P^I` is an iterated
tensor power `P^{⊗ I}` and the maps between the powers carry the Koszul signs of the
permutations; `P0.Special` is `IsSpecial` (`P0.special_iff`).

## Not formalised

That a special simplicial algebra whose value at a point is a Poincaré algebra takes Poincaré
values everywhere, which the page deduces: here the functors land in `𝒫₀` by definition. In the
category of all gauged algebras `A ⊗ B` is the product only for `A`, `B` Poincaré, and the
algebra isomorphism `A(I') ⊗ A(I'') ≅ A(I' ⊔ I'')` of page 37 says nothing by itself on the
gauge of `A(I' ⊔ I'')`; page 41 adds for this the condition `(α ⊔ β)_* = α_* ⊗ β_*`, which is not
formalised. Page 41's second claim, the fully faithful functor `A(·) ↦ (A(pt), Δ)` into algebras
with a diagonal class, whose axioms the page leaves open, is not formalised either.

## References

* A. Grothendieck, cote 11, pp. 37, 41
-/

@[expose] public section

namespace Grothendieck.Folder11.Signed

open CategoryTheory Opposite

attribute [local instance] NEFin.fintype NEFin.nonempty

namespace NEFin

/-- The point, `[1, 1]`. -/
def pt : NEFin := ⟨Unit⟩

/-- A bijection as an isomorphism of `NEFin`. -/
def isoOfEquiv {I J : NEFin} (e : I.carrier ≃ J.carrier) : I ≅ J where
  hom := (e : I.carrier → J.carrier)
  inv := (e.symm : J.carrier → I.carrier)
  hom_inv_id := funext fun x => e.symm_apply_apply x
  inv_hom_id := funext fun x => e.apply_symm_apply x

end NEFin

namespace GAlg.P0

open BinaryProducts

universe u v

variable {k : Type u} [Field k]

/-- **Pages 37 and 41**: a simplicial algebra `F : NEFinᵒᵖ ⥤ 𝒫₀` is *special* if the Künneth
morphisms `F(I ⊔ J) → F(I) ⊗ F(J)`, with components `F(α)` and `F(β)`, are isomorphisms. -/
@[montpellier "11, 37, 41"]
def Special (F : NEFinᵒᵖ ⥤ P0.{u, v} k) : Prop :=
  ∀ X Y : NEFinᵒᵖ, IsIso (lift (F.map (fst X Y)) (F.map (snd X Y)))

/-- **Pages 37 and 41, faithfulness of the evaluation at a point**, graded with signs: two natural
transformations `φ, ψ : F → G`, `G` special, that agree at the point agree everywhere. -/
@[montpellier "11, 37, 41"]
theorem eq_of_app_pt {F G : NEFinᵒᵖ ⥤ P0.{u, v} k} (hG : Special G) (φ ψ : F ⟶ G)
    (h : φ.app (op NEFin.pt) = ψ.app (op NEFin.pt)) : φ = ψ := by
  classical
  have htr : ∀ {X Y : NEFinᵒᵖ} (e : X ≅ Y), φ.app Y = ψ.app Y → φ.app X = ψ.app X := by
    intro X Y e hY
    have h1 : F.map e.hom ≫ φ.app Y ≫ G.map e.inv = φ.app X := by
      rw [← Category.assoc, φ.naturality, Category.assoc, ← G.map_comp, e.hom_inv_id, G.map_id,
        Category.comp_id]
    have h2 : F.map e.hom ≫ ψ.app Y ≫ G.map e.inv = ψ.app X := by
      rw [← Category.assoc, ψ.naturality, Category.assoc, ← G.map_comp, e.hom_inv_id, G.map_id,
        Category.comp_id]
    rw [← h1, ← h2, hY]
  have hprod : ∀ {X Y : NEFinᵒᵖ}, φ.app X = ψ.app X → φ.app Y = ψ.app Y →
      φ.app (X ⊗ Y) = ψ.app (X ⊗ Y) := by
    intro X Y hX hY
    have := hG X Y
    rw [← cancel_mono (lift (G.map (fst X Y)) (G.map (snd X Y)))]
    refine BinaryProducts.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, ← φ.naturality, ← ψ.naturality, hX]
    · rw [Category.assoc, Category.assoc, lift_snd, ← φ.naturality, ← ψ.naturality, hY]
  have H : ∀ (n : ℕ) (I : NEFin), Fintype.card I.carrier = n + 1 → φ.app (op I) = ψ.app (op I) := by
    intro n
    induction n with
    | zero =>
      intro I hI
      let e : I.carrier ≃ Unit := Fintype.equivOfCardEq (by rw [hI, Fintype.card_unit])
      exact htr (NEFin.isoOfEquiv (I := I) (J := NEFin.pt) e).op.symm h
    | succ n ih =>
      intro I hI
      let x : I.carrier := Classical.arbitrary _
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
      let R : NEFin := @NEFin.mk {z : I.carrier // z ≠ x} inferInstance ⟨⟨y, hy⟩⟩
      let e : I.carrier ≃ R.carrier ⊕ Unit :=
        (Equiv.optionSubtypeNe x).symm.trans (Equiv.optionEquivSumPUnit _)
      have hR : Fintype.card R.carrier = n + 1 := by
        have h1 := Fintype.card_congr e
        rw [Fintype.card_sum, Fintype.card_unit] at h1
        omega
      exact htr (NEFin.isoOfEquiv (I := I) (J := NEFin.sum R NEFin.pt) e).op.symm
        (hprod (X := op R) (Y := op NEFin.pt) (ih R hR) h)
  refine NatTrans.ext (funext fun X => ?_)
  have hpos : 0 < Fintype.card X.unop.carrier := Fintype.card_pos
  exact H (Fintype.card X.unop.carrier - 1) X.unop (by omega)

end GAlg.P0

/-! ## Powers of an object, in a category with binary products -/

section Powers

open BinaryProducts

universe w u'

variable {C : Type u'} [Category.{w} C]

/-- `π : ι → (X ⟶ P)` makes `X` the `ι`-th power of `P`: the morphisms `T ⟶ X` are the families
`ι → (T ⟶ P)`. Stated without `Limits` because `C` need not have a final object. -/
structure IsPowCone {ι : Type*} {X P : C} (π : ι → (X ⟶ P)) : Prop where
  ext : ∀ {T : C} (h h' : T ⟶ X), (∀ i, h ≫ π i = h' ≫ π i) → h = h'
  exists_lift : ∀ {T : C} (f : ι → (T ⟶ P)), ∃ h : T ⟶ X, ∀ i, h ≫ π i = f i

namespace IsPowCone

variable {ι ι' : Type*} {X Y P : C} {π : ι → (X ⟶ P)}

/-- The morphism with components `f i`. -/
noncomputable def lift (hπ : IsPowCone π) {T : C} (f : ι → (T ⟶ P)) : T ⟶ X :=
  (hπ.exists_lift f).choose

@[reassoc (attr := simp)]
theorem lift_π (hπ : IsPowCone π) {T : C} (f : ι → (T ⟶ P)) (i : ι) : hπ.lift f ≫ π i = f i :=
  (hπ.exists_lift f).choose_spec i

/-- A morphism between two powers commuting with the projections is an isomorphism. -/
theorem isIso {π' : ι → (Y ⟶ P)} (hπ : IsPowCone π) (hπ' : IsPowCone π') (h : X ⟶ Y)
    (hh : ∀ i, h ≫ π' i = π i) : IsIso h :=
  ⟨⟨hπ.lift π', hπ.ext _ _ fun i => by rw [Category.assoc, lift_π, hh, Category.id_comp],
    hπ'.ext _ _ fun i => by rw [Category.assoc, hh, lift_π, Category.id_comp]⟩⟩

theorem iso_comp (hπ : IsPowCone π) (u : Y ≅ X) : IsPowCone fun i => u.hom ≫ π i where
  ext h h' H := (cancel_mono u.hom).1 (hπ.ext _ _ fun i => by
    rw [Category.assoc, Category.assoc, H])
  exists_lift f := ⟨hπ.lift f ≫ u.inv, fun i => by
    rw [Category.assoc, u.inv_hom_id_assoc, lift_π]⟩

theorem reindex (hπ : IsPowCone π) (e : ι' ≃ ι) : IsPowCone fun j => π (e j) where
  ext h h' H := hπ.ext _ _ fun i => by rw [← e.apply_symm_apply i, H]
  exists_lift f := ⟨hπ.lift fun i => f (e.symm i), fun j => by
    rw [lift_π, e.symm_apply_apply]⟩

theorem unique [Unique ι] (P : C) : IsPowCone fun _ : ι => 𝟙 P where
  ext h h' H := by simpa only [Category.comp_id] using H default
  exists_lift f := ⟨f default, fun i => by rw [Category.comp_id, Subsingleton.elim i default]⟩

/-- `X ⊗ X'` is the `ι ⊕ ι'`-th power of `P`. -/
theorem sum [BinaryProducts C] {X' : C} {π' : ι' → (X' ⟶ P)} (hπ : IsPowCone π)
    (hπ' : IsPowCone π') :
    IsPowCone (Sum.elim (fun i => fst X X' ≫ π i) fun j => snd X X' ≫ π' j) where
  ext h h' H := BinaryProducts.hom_ext _ _
    (hπ.ext _ _ fun i => by simpa only [Category.assoc, Sum.elim_inl] using H (.inl i))
    (hπ'.ext _ _ fun j => by simpa only [Category.assoc, Sum.elim_inr] using H (.inr j))
  exists_lift f := ⟨BinaryProducts.lift (hπ.lift fun i => f (.inl i))
    (hπ'.lift fun j => f (.inr j)), fun
    | .inl i => by rw [Sum.elim_inl, lift_fst_assoc, lift_π]
    | .inr j => by rw [Sum.elim_inr, lift_snd_assoc, lift_π]⟩

end IsPowCone

namespace NEFin

/-- Induction on finite non-empty sets: up to bijection, they are built from the point by
`R ↦ R ⊔ pt`. -/
theorem induction {p : NEFin → Prop} (hiso : ∀ {I J : NEFin}, (I.carrier ≃ J.carrier) → p J → p I)
    (hpt : p pt) (hsum : ∀ R : NEFin, p R → p (sum R pt)) (I : NEFin) : p I := by
  classical
  have H : ∀ (n : ℕ) (I : NEFin), Fintype.card I.carrier = n + 1 → p I := by
    intro n
    induction n with
    | zero =>
      intro I hI
      let e : I.carrier ≃ Unit := Fintype.equivOfCardEq (by rw [hI, Fintype.card_unit])
      exact hiso (J := pt) e hpt
    | succ n ih =>
      intro I hI
      let x : I.carrier := Classical.arbitrary _
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
      let R : NEFin := @NEFin.mk {z : I.carrier // z ≠ x} inferInstance ⟨⟨y, hy⟩⟩
      let e : I.carrier ≃ R.carrier ⊕ Unit :=
        (Equiv.optionSubtypeNe x).symm.trans (Equiv.optionEquivSumPUnit _)
      have hR : Fintype.card R.carrier = n + 1 := by
        have h1 := Fintype.card_congr e
        rw [Fintype.card_sum, Fintype.card_unit] at h1
        omega
      exact hiso (J := sum R pt) e (hsum R (ih R hR))
  have hpos : 0 < Fintype.card I.carrier := Fintype.card_pos
  exact H (Fintype.card I.carrier - 1) I (by omega)

instance : Unique pt.carrier := inferInstanceAs (Unique Unit)

/-- The point `i` of `I`, as a map `pt → I`. -/
def ptHom (I : NEFin) (i : I.carrier) : pt ⟶ I := fun _ => i

theorem ptHom_comp {I J : NEFin} (i : I.carrier) (f : I ⟶ J) : ptHom I i ≫ f = ptHom J (f i) :=
  rfl

theorem ptHom_pt (i : pt.carrier) : ptHom pt i = 𝟙 pt :=
  funext fun _ => Subsingleton.elim _ _

end NEFin

open NEFin

variable (G : NEFinᵒᵖ ⥤ C)

/-- The projection `G(I) → G(pt)` of index `i ∈ I`, `G(pᵢ)` for `pᵢ : X^I → X` (`i : pt → I`). -/
def proj (I : NEFin) (i : I.carrier) : G.obj (op I) ⟶ G.obj (op pt) := G.map (ptHom I i).op

theorem map_proj {X Y : NEFinᵒᵖ} (f : X ⟶ Y) (i : Y.unop.carrier) :
    G.map f ≫ proj G Y.unop i = proj G X.unop (f.unop i) := by
  rw [proj, proj, ← G.map_comp, ← ptHom_comp]
  rfl

theorem proj_pt (i : pt.carrier) : proj G pt i = 𝟙 _ := by
  rw [proj, ptHom_pt, op_id, G.map_id]

variable [BinaryProducts C]

/-- *Special* (page 37, « il transforme sommes en produit tensoriel »), for a functor into any
category with binary products: the Künneth morphisms `G(I ⊔ J) → G(I) × G(J)` are isomorphisms.
For `𝒫₀` this is `GAlg.P0.Special` (`GAlg.P0.special_iff`). -/
def IsSpecial : Prop := ∀ X Y : NEFinᵒᵖ, IsIso (lift (G.map (fst X Y)) (G.map (snd X Y)))

variable {G}

/-- A special `G` sends `X^I` to the `I`-th power of `G(pt)`, with projections `G(pᵢ)`: by
induction on `|I|`, from the Künneth isomorphisms `G(R ⊔ pt) ≅ G(R) × G(pt)`. -/
theorem isPowCone_proj (hG : IsSpecial G) (I : NEFin) : IsPowCone (proj G I) := by
  induction I using NEFin.induction with
  | @hiso I J e hJ =>
    let u : G.obj (op I) ≅ G.obj (op J) := G.mapIso (NEFin.isoOfEquiv e.symm).op
    have h : proj G I = fun i => u.hom ≫ proj G J (e i) := funext fun i => by
      rw [show u.hom = G.map (Quiver.Hom.op (X := J) (Y := I) e.symm) from rfl, map_proj]
      exact congrArg (proj G I) (e.symm_apply_apply i).symm
    rw [h]
    exact (hJ.reindex e).iso_comp u
  | hpt =>
    rw [show proj G pt = fun _ => 𝟙 _ from funext (proj_pt G)]
    exact IsPowCone.unique _
  | hsum R hR =>
    have := hG (op R) (op pt)
    let u := asIso (lift (G.map (fst (op R) (op pt))) (G.map (snd (op R) (op pt))))
    have hpt : IsPowCone (proj G pt) := by
      rw [show proj G pt = fun _ => 𝟙 _ from funext (proj_pt G)]
      exact IsPowCone.unique _
    have h : proj G (sum R pt) = fun s => u.hom ≫
        Sum.elim (fun i => fst _ _ ≫ proj G R i) (fun j => snd _ _ ≫ proj G pt j) s :=
      funext fun
        | .inl i => by rw [Sum.elim_inl, asIso_hom, lift_fst_assoc, map_proj]; rfl
        | .inr j => by rw [Sum.elim_inr, asIso_hom, lift_snd_assoc, map_proj]; rfl
    rw [h]
    exact (hR.sum hpt).iso_comp u

variable {F : NEFinᵒᵖ ⥤ C}

/-- Faithfulness, for any category with binary products. -/
theorem natTrans_ext (hG : IsSpecial G) {φ ψ : F ⟶ G} (h : φ.app (op pt) = ψ.app (op pt)) :
    φ = ψ := by
  refine NatTrans.ext (funext fun X => ?_)
  obtain ⟨I⟩ := X
  refine (isPowCone_proj hG I).ext _ _ fun i => ?_
  rw [proj, ← φ.naturality, ← ψ.naturality, h]

/-- The natural transformation `F → G` extending `g : F(pt) → G(pt)`: at `I`, the morphism into
the power `G(I)` with components `F(pᵢ) ≫ g`. -/
noncomputable def extend (hG : IsSpecial G) (g : F.obj (op pt) ⟶ G.obj (op pt)) : F ⟶ G where
  app X := (isPowCone_proj hG X.unop).lift fun i => proj F X.unop i ≫ g
  naturality X Y f := (isPowCone_proj hG Y.unop).ext _ _ fun i => by
    rw [Category.assoc, Category.assoc, IsPowCone.lift_π, map_proj, IsPowCone.lift_π,
      ← Category.assoc, map_proj]

theorem extend_app_pt (hG : IsSpecial G) (g : F.obj (op pt) ⟶ G.obj (op pt)) :
    (extend hG g).app (op pt) = g :=
  (isPowCone_proj hG pt).ext _ _ fun i => by
    rw [show (extend hG g).app (op pt) = (isPowCone_proj hG pt).lift
      (fun i => proj F pt i ≫ g) from rfl, IsPowCone.lift_π, proj_pt, proj_pt,
      Category.id_comp, Category.comp_id]

/-! ### The power functor `I ↦ P^I` -/

theorem exists_powCone (P : C) (I : NEFin) :
    ∃ (X : C) (π : I.carrier → (X ⟶ P)), IsPowCone π := by
  induction I using NEFin.induction with
  | hiso e h =>
    obtain ⟨X, π, hπ⟩ := h
    exact ⟨X, fun i => π (e i), hπ.reindex e⟩
  | hpt => exact ⟨P, fun _ => 𝟙 P, IsPowCone.unique P⟩
  | hsum R h =>
    obtain ⟨X, π, hπ⟩ := h
    exact ⟨X ⊗ P, _, hπ.sum (IsPowCone.unique (ι := pt.carrier) P)⟩

/-- A chosen power `P^I`. -/
noncomputable def powObj (P : C) (I : NEFin) : C := (exists_powCone P I).choose

/-- Its projections. -/
noncomputable def powπ (P : C) (I : NEFin) : I.carrier → (powObj P I ⟶ P) :=
  (exists_powCone P I).choose_spec.choose

theorem isPowCone_powπ (P : C) (I : NEFin) : IsPowCone (powπ P I) :=
  (exists_powCone P I).choose_spec.choose_spec

/-- The functor `I ↦ P^I`; `f : X^I → X^J` (a map `J → I`) acts by the universal property, so
the Koszul signs of `𝒫₀` come with its products (`GAlg.tensorIsLimit`). -/
noncomputable def powFunctor (P : C) : NEFinᵒᵖ ⥤ C where
  obj X := powObj P X.unop
  map {X Y} f := (isPowCone_powπ P Y.unop).lift fun i => powπ P X.unop (f.unop i)
  map_id X := (isPowCone_powπ P X.unop).ext _ _ fun i => by
    rw [IsPowCone.lift_π, Category.id_comp]
    rfl
  map_comp {X Y Z} f g := (isPowCone_powπ P Z.unop).ext _ _ fun i => by
    rw [IsPowCone.lift_π, Category.assoc, IsPowCone.lift_π, IsPowCone.lift_π]
    rfl

theorem powFunctor_isSpecial (P : C) : IsSpecial (powFunctor P) := fun X Y =>
  IsPowCone.isIso (ι := X.unop.carrier ⊕ Y.unop.carrier) (isPowCone_powπ P (X ⊗ Y).unop)
    ((isPowCone_powπ P X.unop).sum (isPowCone_powπ P Y.unop)) _ fun
      | .inl i => (lift_fst_assoc _ _ _).trans ((isPowCone_powπ P X.unop).lift_π _ i)
      | .inr j => (lift_snd_assoc _ _ _).trans ((isPowCone_powπ P Y.unop).lift_π _ j)

/-- `P^{pt} ≅ P`. -/
noncomputable def powFunctorPt (P : C) : (powFunctor P).obj (op pt) ≅ P := by
  have h : IsIso (powπ P pt ()) := IsPowCone.isIso (isPowCone_powπ P pt)
    (IsPowCone.unique (ι := pt.carrier) P) (powπ P pt ()) fun i => by
      rw [Category.comp_id, Subsingleton.elim i ()]
  exact @asIso _ _ _ _ (powπ P pt ()) h

/-! ### Evaluation at a point -/

variable (C) in
/-- The special functors `NEFinᵒᵖ ⥤ C`, a full subcategory. -/
abbrev SpecialFun : Type _ := ObjectProperty.FullSubcategory fun G : NEFinᵒᵖ ⥤ C => IsSpecial G

variable (C) in
/-- Evaluation at a point, `A ↦ A(pt)`. -/
noncomputable def evalPt : SpecialFun C ⥤ C :=
  ObjectProperty.ι _ ⋙ (evaluation NEFinᵒᵖ C).obj (op pt)

instance : (evalPt C).Faithful where
  map_injective {_ Y} _ _ h := ObjectProperty.hom_ext _ (natTrans_ext Y.property h)

instance : (evalPt C).Full where
  map_surjective {_ Y} g := ⟨ObjectProperty.homMk (extend Y.property g), extend_app_pt Y.property g⟩

instance : (evalPt C).EssSurj where
  mem_essImage P := ⟨⟨powFunctor P, powFunctor_isSpecial P⟩, ⟨powFunctorPt P⟩⟩

/-- For any category with binary products, evaluation at a point is an equivalence from the
special functors `NEFinᵒᵖ ⥤ C` to `C`. -/
theorem evalPt_isEquivalence : (evalPt C).IsEquivalence := { }

end Powers

/-! ## The equivalence for `𝒫₀` (pages 37 and 41) -/

namespace GAlg.P0

universe u v

variable {k : Type u} [Field k]

theorem special_iff (F : NEFinᵒᵖ ⥤ P0.{u, v} k) : Special F ↔ IsSpecial F := Iff.rfl

/-- **Pages 37 and 41, fullness**, graded with signs: if `G` is special, every morphism
`F(pt) → G(pt)` of `𝒫₀` is the value at the point of a natural transformation `F → G`. -/
@[montpellier "11, 37, 41"]
theorem exists_natTrans {F G : NEFinᵒᵖ ⥤ P0.{u, v} k} (hG : Special G)
    (g : F.obj (op NEFin.pt) ⟶ G.obj (op NEFin.pt)) : ∃ φ : F ⟶ G, φ.app (op NEFin.pt) = g :=
  ⟨extend hG g, extend_app_pt hG g⟩

/-- **Pages 37 and 41, essential surjectivity**, graded with signs: every Poincaré algebra `P` of
even degree is the value at the point of a special simplicial algebra, `I ↦ P^{⊗ I}`. -/
@[montpellier "11, 37, 41"]
theorem exists_special (P : P0.{u, v} k) :
    ∃ F : NEFinᵒᵖ ⥤ P0.{u, v} k, Special F ∧ Nonempty (F.obj (op NEFin.pt) ≅ P) :=
  ⟨powFunctor P, powFunctor_isSpecial P, ⟨powFunctorPt P⟩⟩

/-- **Pages 37 and 41**: « on trouve une équivalence de la catégorie des alg. biv. simpliciales
et des alg. de Poincaré », graded with the Koszul signs: evaluation at a point is an equivalence
from the special simplicial algebras of `𝒫₀` to `𝒫₀`. -/
@[montpellier "11, 37, 41"]
theorem evaluation_equivalence : (evalPt (P0.{u, v} k)).IsEquivalence := evalPt_isEquivalence

end GAlg.P0

end Grothendieck.Folder11.Signed
