/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingsLocallyComponents
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the sheaf of the connected idempotents of a ring

Let `A` be a sheaf of rings on a small site `(C, J)`. An idempotent `ε` of `A(T)` is connected if
the ring `ε A` over `T` is `0`-connected. The connected idempotents form a sheaf of sets `I`, and
the rings `ε A(T)` form a `0`-connected ring `A₀` over `I`.

## Main definitions

* `IsConn J A ε`, `connSheaf J A`, `cornerRing J A`.

## Main results

* `isSheaf_connSheaf`, `isRingOver_cornerRing`, `zeroConnected_cornerRing`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:57:59
-/

@[expose] public section

universe v

open CategoryTheory Opposite

namespace Buffalo.Topos.RingOver

variable {C : Type v} [SmallCategory C] (J : GrothendieckTopology C)

/-! ## Local properties on an object -/

/-- The presheaf with one section on every object. -/
abbrev onePt (C : Type v) [SmallCategory C] : Cᵒᵖ ⥤ Type v := (Functor.const _).obj PUnit

/-- The object `T`, as an element of the presheaf with one section. -/
abbrev elt (T : Cᵒᵖ) : (onePt C).Elements := (onePt C).elementsMk T ⟨⟩

/-- The property `Q` holds locally on `T`. -/
def LocOn (T : Cᵒᵖ) (Q : ∀ T' : Cᵒᵖ, (T ⟶ T') → Prop) : Prop :=
  Loc J (elt T) fun e ψ => Q e.obj ψ.hom

variable {J}

lemma LocOn.loc {T : Cᵒᵖ} {Q : ∀ T' : Cᵒᵖ, (T ⟶ T') → Prop} (h : LocOn J T Q)
    {K : Cᵒᵖ ⥤ Type v} (z : K.obj T) : Loc J (K.elementsMk T z) fun e ψ => Q e.obj ψ.hom :=
  Loc.transfer h

lemma LocOn.of_loc {K : Cᵒᵖ ⥤ Type v} {e : K.Elements} {Q : ∀ T' : Cᵒᵖ, (e.obj ⟶ T') → Prop}
    (h : Loc J e fun e' ψ => Q e'.obj ψ.hom) : LocOn J e.obj Q :=
  Loc.of_sieve h fun e' ψ hψ => locSieve_apply (e := e)
    (ψ := (⟨ψ.hom, rfl⟩ : e ⟶ K.elementsMk e'.obj (K.map ψ.hom e.val))) hψ

variable {A : Cᵒᵖ ⥤ CommRingCat.{v}}

variable (A) in
/-- The restriction maps of a presheaf of rings. -/
abbrev rest {T T' : Cᵒᵖ} (f : T ⟶ T') : A.obj T →+* A.obj T' := (A.map f).hom

lemma rest_rest {T T' T'' : Cᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (a : A.obj T) :
    rest A g (rest A f a) = rest A (f ≫ g) a := by simp [rest]

lemma rest_id {T : Cᵒᵖ} (a : A.obj T) : rest A (𝟙 T) a = a := by simp [rest]

/-- A sheaf of rings satisfies the descent condition over the elements of any presheaf. -/
lemma descentOver_rest (hA : Presheaf.IsSheaf J A) {K : Cᵒᵖ ⥤ Type v} :
    DescentOver J (fun e : K.Elements => A.obj e.obj) fun ψ => rest A ψ.hom := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat.{v}),
    isSheaf_iff_isSheaf_of_type] at hA
  exact descentOver_of_isSheaf hA

lemma rest_elt {K : Cᵒᵖ ⥤ Type v} {e e' e'' : K.Elements} (ψ : e ⟶ e') (χ : e' ⟶ e'')
    (a : A.obj e.obj) : rest A χ.hom (rest A ψ.hom a) = rest A (ψ ≫ χ).hom a := rest_rest _ _ _

lemma eq_of_locOn (hA : Presheaf.IsSheaf J A) {T : Cᵒᵖ} {a b : A.obj T}
    (h : LocOn J T fun _ f => rest A f a = rest A f b) : a = b :=
  (descentOver_rest hA (K := onePt C)).ext (e := elt T) rest_elt h

/-! ## Connected idempotents -/

variable (J A) in
/-- The idempotent `ε` of `A(T)` is connected: over every `T'` over `T`, the idempotents of the
ring `ε A(T')` are locally `0` or `ε`, and `ε = 0` only if `T'` is covered by the empty sieve. This
means that the ring `ε A` over `T` is `0`-connected. -/
structure IsConn {T : Cᵒᵖ} (ε : A.obj T) : Prop where
  idem : ε * ε = ε
  split : ∀ (T' : Cᵒᵖ) (f : T ⟶ T') (c : A.obj T'), c * c = c → rest A f ε * c = c →
    LocOn J T' fun _ g => rest A g c = 0 ∨ rest A g c = rest A (f ≫ g) ε
  void : ∀ (T' : Cᵒᵖ) (f : T ⟶ T'), rest A f ε = 0 → (⊥ : Sieve T'.unop) ∈ J T'.unop

lemma IsConn.restrict {T T' : Cᵒᵖ} {ε : A.obj T} (h : IsConn J A ε) (f : T ⟶ T') :
    IsConn J A (rest A f ε) where
  idem := by rw [← map_mul, h.idem]
  split T'' g c hc hc' := (h.split T'' (f ≫ g) c hc (by rwa [rest_rest] at hc')).mono
    fun e ψ h => by
      beta_reduce at h ⊢
      rw [rest_rest, ← Category.assoc]
      exact h
  void T'' g h0 := h.void T'' (f ≫ g) (by rwa [rest_rest] at h0)

lemma IsConn.of_cover (hA : Presheaf.IsSheaf J A) {T : Cᵒᵖ} {ε : A.obj T} {S : Sieve T.unop}
    (hS : S ∈ J T.unop) (h : ∀ (T' : Cᵒᵖ) (f : T ⟶ T'), S f.unop → IsConn J A (rest A f ε)) :
    IsConn J A ε where
  idem := eq_of_locOn hA (Loc.of_sieve hS fun e ψ hψ => by
    beta_reduce
    rw [map_mul, (h _ ψ.hom hψ).idem])
  split T' f c hc hc' := by
    refine Loc.bind (Loc.of_sieve (J.pullback_stable f.unop hS) fun e ψ hψ => ?_)
    refine ((h _ (f ≫ ψ.hom) hψ).split e.obj (𝟙 _) (rest A ψ.hom c) (by rw [← map_mul, hc]) ?_).mono
      fun e' χ h1 => ?_
    · rw [rest_id, ← rest_rest, ← map_mul, hc']
    · beta_reduce at h1
      rw [Category.id_comp, rest_rest, rest_rest, Category.assoc] at h1
      exact h1
  void T' f h0 := by
    refine J.transitive (J.pullback_stable f.unop hS) _ fun T'' g hg => ?_
    refine J.superset_covering bot_le ((h _ (f ≫ g.op) hg).void _ (𝟙 _) ?_)
    rw [rest_id, ← rest_rest, h0, map_zero]

variable (J A) in
/-- The presheaf of the connected idempotents. -/
def connSheaf : Cᵒᵖ ⥤ Type v where
  obj T := {ε : A.obj T // IsConn J A ε}
  map f := ↾fun ε => ⟨rest A f ε.val, ε.property.restrict f⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun (ε : {ε : A.obj T // IsConn J A ε}) =>
    Subtype.ext (rest_id ε.val)
  map_comp {T _ _} f g := ConcreteCategory.hom_ext _ _
    fun (ε : {ε : A.obj T // IsConn J A ε}) => Subtype.ext (rest_rest f g ε.val).symm

/-- The connected idempotents of a sheaf of rings form a sheaf. -/
theorem isSheaf_connSheaf (hA : Presheaf.IsSheaf J A) :
    Presieve.IsSheaf J (connSheaf J A) := by
  have hA' := hA
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat.{v}),
    isSheaf_iff_isSheaf_of_type] at hA'
  intro T S hS x hx
  let y : Presieve.FamilyOfElements (A ⋙ forget CommRingCat.{v}) S.arrows :=
    fun T' g hg => (x g hg).val
  have hy : y.Compatible := fun _ _ _ g₁ g₂ _ _ h₁ h₂ h => congrArg Subtype.val (hx g₁ g₂ h₁ h₂ h)
  obtain ⟨ε, h1, h2⟩ := hA' S hS y hy
  have hε : IsConn J A (T := op T) ε := .of_cover hA hS fun T' f hf => by
    have h3 : rest A f ε = (x f.unop hf).val := h1 f.unop hf
    rw [h3]
    exact (x f.unop hf).property
  exact ⟨⟨ε, hε⟩, fun T' g hg => Subtype.ext (h1 g hg), fun ε' hε' =>
    Subtype.ext (h2 ε'.val fun T' g hg => congrArg Subtype.val (hε' g hg))⟩

/-! ## The ring over the sheaf of the connected idempotents -/

lemma val_map {e e' : (connSheaf J A).Elements} (ψ : e ⟶ e') :
    rest A ψ.hom e.val.val = e'.val.val := congrArg Subtype.val ψ.map_val

/-- The ring `ε A(T)`: the elements of `A(T)` fixed by `ε`. -/
@[ext]
structure Cor (e : (connSheaf J A).Elements) : Type v where
  /-- The element of `A(T)`. -/
  val : A.obj e.obj
  /-- It is fixed by `ε`. -/
  mul_val : e.val.val * val = val

namespace Cor

variable {e : (connSheaf J A).Elements}

instance : Zero (Cor e) := ⟨⟨0, mul_zero _⟩⟩

instance : One (Cor e) := ⟨⟨e.val.val, IsConn.idem e.val.property⟩⟩

instance : Add (Cor e) := ⟨fun c c' => ⟨c.val + c'.val, by rw [mul_add, c.mul_val, c'.mul_val]⟩⟩

instance : Mul (Cor e) := ⟨fun c c' => ⟨c.val * c'.val, by rw [← mul_assoc, c.mul_val]⟩⟩

instance : Neg (Cor e) := ⟨fun c => ⟨-c.val, by rw [mul_neg, c.mul_val]⟩⟩

instance : CommRing (Cor e) where
  add_assoc _ _ _ := Cor.ext (add_assoc _ _ _)
  zero_add _ := Cor.ext (zero_add _)
  add_zero _ := Cor.ext (add_zero _)
  add_comm _ _ := Cor.ext (add_comm _ _)
  mul_assoc _ _ _ := Cor.ext (mul_assoc _ _ _)
  mul_comm _ _ := Cor.ext (mul_comm _ _)
  one_mul c := Cor.ext c.mul_val
  mul_one c := Cor.ext ((mul_comm _ _).trans c.mul_val)
  left_distrib _ _ _ := Cor.ext (mul_add _ _ _)
  right_distrib _ _ _ := Cor.ext (add_mul _ _ _)
  zero_mul _ := Cor.ext (zero_mul _)
  mul_zero _ := Cor.ext (mul_zero _)
  neg_add_cancel _ := Cor.ext (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

end Cor

variable (J A) in
/-- The ring over the sheaf of the connected idempotents with values `ε A(T)`. -/
def cornerRing : (connSheaf J A).Elements ⥤ CommRingCat.{v} where
  obj e := CommRingCat.of (Cor e)
  map {e e'} ψ := CommRingCat.ofHom
    { toFun := fun c => ⟨rest A ψ.hom c.val, by rw [← val_map ψ, ← map_mul, c.mul_val]⟩
      map_one' := Cor.ext (val_map ψ)
      map_mul' := fun c c' => Cor.ext (map_mul (rest A ψ.hom) c.val c'.val)
      map_zero' := Cor.ext (map_zero (rest A ψ.hom))
      map_add' := fun c c' => Cor.ext (map_add (rest A ψ.hom) c.val c'.val) }
  map_id e := CommRingCat.hom_ext (RingHom.ext fun (c : Cor e) => Cor.ext (rest_id c.val))
  map_comp {e _ _} ψ χ := CommRingCat.hom_ext (RingHom.ext fun (c : Cor e) => Cor.ext
    (rest_rest ψ.hom χ.hom c.val).symm)

theorem isRingOver_cornerRing (hA : Presheaf.IsSheaf J A) : IsRingOver J (cornerRing J A) := by
  intro e S hS x hx
  have hD := descentOver_rest hA (K := connSheaf J A)
  obtain ⟨c, h1, h2⟩ := hD e S hS (fun e' ψ h => Cor.val (x e' ψ h))
    fun e' e'' ψ χ h h' => congrArg Cor.val (hx e' e'' ψ χ h h')
  have hc : e.val.val * c = c := hD.ext rest_elt (Loc.of_sieve hS fun e' ψ hψ => by
    have h3 : rest A ψ.hom c = Cor.val (x e' ψ hψ) := h1 e' ψ hψ
    rw [map_mul, h3, val_map]
    exact Cor.mul_val _)
  exact ⟨⟨c, hc⟩, fun e' ψ h => Cor.ext (h1 e' ψ h), fun (c' : Cor e) hc' =>
    Cor.ext (h2 c'.val fun e' ψ h => congrArg Cor.val (hc' e' ψ h))⟩

theorem zeroConnected_cornerRing : ZeroConnected J (cornerRing J A) where
  idem e (c : Cor e) hc := by
    have h := IsConn.split e.val.property e.obj (𝟙 _) c.val (congrArg Cor.val hc)
      (by rw [rest_id]; exact Cor.mul_val c)
    refine (h.loc e.val).mono fun e' ψ h => h.imp (fun h => Cor.ext h) fun h => ?_
    rw [Category.id_comp] at h
    exact Cor.ext (h.trans (val_map ψ))
  void e h := IsConn.void e.val.property e.obj (𝟙 _) (by
    rw [rest_id]
    exact (congrArg Cor.val h).symm)

end Buffalo.Topos.RingOver
