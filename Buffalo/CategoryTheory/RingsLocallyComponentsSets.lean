/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.RingsLocallyComponents
public import Buffalo.CategoryTheory.RingsWithComponents
import Grothendieck.Attr

/-!
# Buffalo, topos theory: rings with components, comparison with the case of sets

The pairs `(I, A₀)` of a topos of sheaves are compared with the finite families of rings with a
connected spectrum. The site has one object and one arrow, and only the maximal sieve is covering:
its topos is that of sets. The category of the pairs of this topos is equivalent to that of the
families, and the direct image becomes the product of the family.

## Main definitions

* `ConnPair.ofFam n`: the functor from the families to the pairs;
* `ConnPair.secEquiv`: the direct image of the pair attached to a family is the product.

## Main results

* `ConnPair.ofFam_isEquivalence`.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:00:09
-/

@[expose] public section

universe v

open CategoryTheory hiding ConnectedComponents
open Opposite Buffalo.Topos.Classify

namespace Buffalo.Topos.RingOver

/-- Every ring over the elements of a presheaf satisfies the descent condition of the topology for
which only the maximal sieves are covering. -/
lemma isRingOver_bot {C : Type v} [SmallCategory C] {K : Cᵒᵖ ⥤ Type v}
    (A₀ : K.Elements ⥤ CommRingCat.{v}) : IsRingOver ⊥ A₀ := by
  intro e S hS x hx
  obtain rfl : S = ⊤ := GrothendieckTopology.bot_covering.1 hS
  refine ⟨x e (𝟙 e) trivial, fun e' ψ h => ?_, fun c hc => ?_⟩
  · refine (hx _ _ (𝟙 e) ψ trivial trivial).trans ?_
    have h1 (χ : e ⟶ e') (h : χ = ψ) : x e' χ trivial = x e' ψ trivial := by rw [h]
    exact h1 _ (Category.id_comp ψ)
  · exact (res_id e c).symm.trans (hc e (𝟙 e) trivial)

namespace ConnPair

/-- The category with one object and one arrow. -/
abbrev Pt : Type v := Discrete PUnit.{v + 1}

/-- The only object. -/
abbrev pt : Pt.{v}ᵒᵖ := op ⟨⟨⟩⟩

variable {n : ℕ} (X : ConnFam.{v} n)

/-- The ring over the constant sheaf attached to a family. -/
def famRing : ((Functor.const Pt.{v}ᵒᵖ).obj X.I).Elements ⥤ CommRingCat.{v} where
  obj e := X.A e.val
  map ψ := eqToHom (congrArg X.A ψ.map_val)
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

lemma exists_isBasis (T : Pt.{v}ᵒᵖ) :
    ∃ b : Fin n → ((Functor.const Pt.{v}ᵒᵖ).obj X.I).obj T,
      IsBasis (⊥ : GrothendieckTopology Pt.{v}) b ∧ Function.Surjective b := by
  let b : Fin n ≃ X.I := (Finite.equivFinOfCardEq X.card).symm
  exact ⟨b, ⟨fun e f => .of_forall fun e' ψ => b.surjective e'.val,
    fun T' f k l hkl h => (hkl (b.injective h)).elim⟩, b.surjective⟩

/-- The pair attached to a family. -/
def ofFamObj : ConnPair (⊥ : GrothendieckTopology Pt.{v}) n where
  I := (Functor.const _).obj X.I
  isSheaf := Presieve.isSheaf_bot
  rank T := ⟨⊤, GrothendieckTopology.top_mem _ _, fun T' _ _ =>
    (exists_isBasis X (op T')).imp fun _ h => h.1⟩
  A₀ := famRing X
  ring := isRingOver_bot _
  conn :=
    { idem := fun e c hc => .of_forall fun e' ψ => by
        have h1 : res (famRing X) ψ c * res (famRing X) ψ c = res (famRing X) ψ c := by
          rw [← map_mul, hc]
        exact idem_of_connected (S := X.A e'.val) h1
      void := fun e h => by
        have : Nontrivial (X.A e.val) := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
        exact (not_subsingleton (X.A e.val) (subsingleton_of_zero_eq_one h)).elim }

/-- The direct image of the pair attached to a family is the product of the family. -/
noncomputable def secEquiv (T : Pt.{v}ᵒᵖ) : Sec (famRing X) T ≃+* ∀ i, X.A i :=
  RingEquiv.ofBijective (RingHom.pi fun i =>
    Sec.ev (((Functor.const Pt.{v}ᵒᵖ).obj X.I).elementsMk T i) (𝟙 T)) <| by
    obtain ⟨b, hb, hs⟩ := exists_isBasis X T
    refine ⟨fun a a' h => Sec.ext_basis (isRingOver_bot _) hb fun k => congrFun h (b k),
      fun c => ?_⟩
    obtain ⟨a, ha⟩ := Sec.exists_basis (isRingOver_bot (famRing X)) hb fun k => c (b k)
    refine ⟨a, funext fun i => ?_⟩
    obtain ⟨k, rfl⟩ := hs i
    exact ha k

/-- The functor from the finite families of rings with a connected spectrum to the pairs. -/
def ofFam (n : ℕ) : ConnFam.{v} n ⥤ ConnPair (⊥ : GrothendieckTopology Pt.{v}) n where
  obj := ofFamObj
  map {X Y} a := ⟨{
      base := { app := fun _ => ↾a.σ }
      hom :=
        { app := fun e => a.f e.val
          naturality := by
            rintro ⟨x⟩ ⟨y⟩ ⟨f, h⟩
            obtain rfl : x = y := h
            exact (Category.id_comp _).trans (Category.comp_id _).symm } }, by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun T => ?_
    exact (isIso_iff_bijective (↾a.σ)).2 a.bij⟩

instance (n : ℕ) : (ofFam.{v} n).Faithful := ⟨fun {X Y} a b h => by
  obtain ⟨σ, hσ, f⟩ := a
  obtain ⟨τ, hτ, g⟩ := b
  have h1 := congrArg Hom.toPair h
  injection h1 with h2 h3
  obtain rfl : σ = τ := funext fun j => ConcreteCategory.congr_hom (NatTrans.congr_app h2 pt) j
  have h4 := eq_of_heq h3
  congr 1
  exact funext fun j => NatTrans.congr_app h4 (((Functor.const _).obj Y.I).elementsMk pt j)⟩

instance (n : ℕ) : (ofFam.{v} n).Full := ⟨fun {X Y} a => by
  have := a.isIso
  exact ⟨⟨a.toPair.base.app pt, (isIso_iff_bijective (a.toPair.base.app pt)).1 inferInstance,
    fun j => a.toPair.hom.app (((Functor.const _).obj Y.I).elementsMk pt j)⟩, rfl⟩⟩

/-! ## Every pair comes from a family -/

lemma loc_bot {C : Type v} [SmallCategory C] {K : Cᵒᵖ ⥤ Type v} {e : K.Elements}
    {Q : ∀ e' : K.Elements, (e ⟶ e') → Prop} (h : Loc ⊥ e Q) : Q e (𝟙 e) := by
  refine locSieve_apply (ψ := 𝟙 e) ?_
  rw [show locSieve e Q = ⊤ from GrothendieckTopology.bot_covering.1 h]
  trivial

/-- The spectrum of a non-zero ring whose idempotents are `0` and `1` is connected. -/
lemma connectedSpace_of_idem {R : Type v} [CommRing R] (h0 : (0 : R) ≠ 1)
    (h : ∀ e : R, e * e = e → e = 0 ∨ e = 1) : ConnectedSpace (PrimeSpectrum R) := by
  have : Nontrivial R := ⟨0, 1, h0⟩
  have : PreconnectedSpace (PrimeSpectrum R) := preconnectedSpace_iff_clopen.2 fun s hs => by
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    rcases h e he with rfl | rfl
    · exact .inl (by simp)
    · exact .inr (by simp)
  exact { toNonempty := inferInstance }

lemma void_bot {C : Type v} [SmallCategory C] {T : C}
    (h : (⊥ : Sieve T) ∈ (⊥ : GrothendieckTopology C) T) : False := by
  have h1 : (⊥ : Sieve T) (𝟙 T) := by
    rw [show (⊥ : Sieve T) = ⊤ from GrothendieckTopology.bot_covering.1 h]
    trivial
  exact h1

lemma pt_eq : ∀ T T' : Pt.{v}ᵒᵖ, T = T'
  | ⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩ => rfl

section EssSurj

variable (Y : ConnPair (⊥ : GrothendieckTopology Pt.{v}) n)

lemma exists_equiv : Nonempty (Fin n ≃ Y.I.obj pt) := by
  obtain ⟨S, hS, h⟩ := Y.rank ⟨⟨⟩⟩
  obtain rfl : S = ⊤ := GrothendieckTopology.bot_covering.1 hS
  obtain ⟨b, hb⟩ := h _ (𝟙 _) trivial
  refine ⟨Equiv.ofBijective b ⟨fun k l hkl => ?_, fun z => ?_⟩⟩
  · by_contra hne
    exact void_bot (hb.void pt (𝟙 _) k l hne (congrArg _ hkl))
  · obtain ⟨k, hk⟩ := loc_bot (hb.exists_eq (Y.I.elementsMk pt z) (𝟙 _))
    refine ⟨k, Eq.trans ?_ hk⟩
    exact (ConcreteCategory.congr_hom (Y.I.map_id _) _).symm

/-- The family of the rings of a pair. -/
def toFam : ConnFam.{v} n where
  I := Y.I.obj pt
  fin := (exists_equiv Y).elim fun e => Finite.of_equiv _ e
  card := (exists_equiv Y).elim fun e => (Nat.card_congr e).symm.trans (Nat.card_fin n)
  A i := Y.A₀.obj (Y.I.elementsMk pt i)
  conn i := connectedSpace_of_idem (fun h => void_bot (Y.conn.void _ h)) fun c hc => by
    have h := loc_bot (Y.conn.idem _ c hc)
    rwa [res_id] at h

lemma map_eq {e e' : Y.I.Elements} (ψ : e ⟶ e') :
    ∃ h : Y.A₀.obj (Y.I.elementsMk pt e.val) = Y.A₀.obj (Y.I.elementsMk pt e'.val),
      Y.A₀.map ψ = eqToHom h := by
  obtain ⟨x⟩ := e
  obtain ⟨y⟩ := e'
  obtain ⟨f, h⟩ := ψ
  rename_i T T'
  obtain rfl := pt_eq T T'
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  have h1 : Y.I.map (𝟙 T) x = x := ConcreteCategory.congr_hom (Y.I.map_id T) x
  obtain rfl : x = y := h1.symm.trans h
  exact ⟨rfl, Y.A₀.map_id _⟩

/-- Every pair is isomorphic to the pair attached to a family. -/
def isoOfFam : (ofFam n).obj (toFam Y) ≅ Y where
  hom := ⟨{
      base :=
        { app := fun T => 𝟙 (Y.I.obj T)
          naturality := fun T T' f => by
            obtain rfl := pt_eq T T'
            obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
            rw [Y.I.map_id]
            rfl }
      hom :=
        { app := fun e => 𝟙 (Y.A₀.obj e)
          naturality := fun e e' ψ => by
            obtain ⟨h, h'⟩ := map_eq Y ψ
            exact (Category.comp_id _).trans (h'.symm.trans (Category.id_comp _).symm) } }, by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun T => ?_
    exact inferInstanceAs (IsIso (𝟙 (Y.I.obj T)))⟩
  inv := ⟨{
      base :=
        { app := fun T => 𝟙 (Y.I.obj T)
          naturality := fun T T' f => by
            obtain rfl := pt_eq T T'
            obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
            rw [Y.I.map_id]
            rfl }
      hom :=
        { app := fun e => 𝟙 (Y.A₀.obj (Y.I.elementsMk pt e.val))
          naturality := fun e e' ψ => by
            obtain ⟨h, h'⟩ := map_eq Y (e := Y.I.elementsMk e.obj e.val)
              (e' := Y.I.elementsMk e'.obj e'.val) ⟨ψ.hom, by
                obtain ⟨x⟩ := e
                obtain ⟨y⟩ := e'
                obtain ⟨f, h⟩ := ψ
                rename_i T T'
                obtain rfl := pt_eq T T'
                obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
                exact (ConcreteCategory.congr_hom (Y.I.map_id _) x).trans h⟩
            exact (Category.comp_id _).trans (h'.trans (Category.id_comp _).symm) } }, by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun T => ?_
    exact inferInstanceAs (IsIso (𝟙 (Y.I.obj T)))⟩
  hom_inv_id := Hom.ext (push_injective _ _ rfl)
  inv_hom_id := Hom.ext (push_injective _ _ rfl)

end EssSurj

/-- For the topos of sets, the pairs `(I, A₀)` are the finite families of rings with a connected
spectrum. -/
theorem ofFam_isEquivalence (n : ℕ) : (ofFam.{v} n).IsEquivalence where
  essSurj := ⟨fun Y => ⟨toFam Y, ⟨isoOfFam Y⟩⟩⟩

/-- The direct images correspond: the homomorphism between the direct images attached to a
morphism of families is the homomorphism between the products. -/
theorem secEquiv_push {X Y : ConnFam.{v} n} (a : X ⟶ Y) (s : Sec (famRing X) pt.{v}) :
    secEquiv Y pt (((ofFam n).map a).toPair.push.app pt s) =
      ConnFam.prodMap a (secEquiv X pt s) := rfl

end ConnPair

end Buffalo.Topos.RingOver
