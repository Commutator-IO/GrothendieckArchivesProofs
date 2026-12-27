/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 146, pages 4 to 7: the groupoid of a commutative extension and a torsor

Let `0 → π → 𝓔 → Γ → 0` be an extension of abelian groups, `q : 𝓔 → Γ` the projection, and `X` a
`Γ`-torsor. Page 4 forms a groupoid `𝓔(X)` whose objects are the elements of `X`, with
`Hom(x, y) = 𝓔_{y−x}`, the fibre of `q` at `y − x`, and the addition of `𝓔` as composition. On the
page the example is the fundamental groupoid of a torsor under a topological group; that example is
not treated here.

## Main results

* `TorsorGroupoid`: the groupoid (9); `arrowEquiv`, `arrowEquiv_comp`: its set of arrows is `𝓔 × X`
  (10), with the composition law of page 5;
* `kernelLoop_comm`, `existsUnique_kernelLoop`, `vertexEquiv`: the structure of `π`-groupoid;
* `pullbackFunctor`, `pullbackFullyFaithful`: page 5, the groupoid induced on a torsor `X'` over
  `X` is that of the extension deduced by pull-back (11);
* `parityExt`, `homEvenEquiv`, `homOddEquiv`: pages 6 and 7, the extension `𝓔_I` of `ℤ/2` by `ℤ^I`
  and (16).
-/

@[expose] public section

open CategoryTheory

namespace Grothendieck.Folder146

variable {E Γ : Type*} [AddCommGroup E] [AddCommGroup Γ]

/-- P. 4: the elements of the torsor `X`, as the objects of the groupoid `𝓔(X)`. -/
@[montpellier "146, 4"]
structure TorsorGroupoid (q : E →+ Γ) (X : Type*) where
  /-- The point of `X`. -/
  pt : X

namespace TorsorGroupoid

variable {q : E →+ Γ} {X : Type*} [AddTorsor Γ X]

/-- P. 4, (9): `Hom(x, y) = 𝓔_{y−x}`, with the addition of `𝓔` as composition. -/
@[montpellier "146, 4"]
instance : Groupoid (TorsorGroupoid q X) where
  Hom x y := {u : E // q u = y.pt -ᵥ x.pt}
  id x := ⟨0, by rw [map_zero, vsub_self]⟩
  comp u v := ⟨u.val + v.val, by
    rw [map_add, u.property, v.property, add_comm, vsub_add_vsub_cancel]⟩
  inv u := ⟨-u.val, by rw [map_neg, u.property, neg_vsub_eq_vsub_rev]⟩
  id_comp u := Subtype.ext (zero_add _)
  comp_id u := Subtype.ext (add_zero _)
  assoc u v w := Subtype.ext (add_assoc _ _ _)
  inv_comp u := Subtype.ext (neg_add_cancel _)
  comp_inv u := Subtype.ext (add_neg_cancel _)

/-- The element of `𝓔` underlying an arrow. -/
def val {x y : TorsorGroupoid q X} (f : x ⟶ y) : E := Subtype.val f

theorem q_val {x y : TorsorGroupoid q X} (f : x ⟶ y) : q (val f) = y.pt -ᵥ x.pt :=
  Subtype.property f

theorem hom_ext {x y : TorsorGroupoid q X} {f g : x ⟶ y} (h : val f = val g) : f = g :=
  Subtype.ext h

/-- The arrow given by an element of the fibre. -/
def mkHom {x y : TorsorGroupoid q X} (u : E) (h : q u = y.pt -ᵥ x.pt) : x ⟶ y := ⟨u, h⟩

@[simp] theorem val_mkHom {x y : TorsorGroupoid q X} (u : E) (h : q u = y.pt -ᵥ x.pt) :
    val (mkHom (x := x) (y := y) u h) = u := rfl

@[simp] theorem val_comp {x y z : TorsorGroupoid q X} (f : x ⟶ y) (g : y ⟶ z) :
    val (f ≫ g) = val f + val g := rfl

@[simp] theorem val_id (x : TorsorGroupoid q X) : val (𝟙 x) = 0 := rfl

/-- P. 4, (10), and p. 5: the set of the arrows is `𝓔 × X`; the source is the second projection and
the target is given by the operation of `𝓔` on `X`. -/
@[montpellier "146, 4"]
def arrowEquiv : (Σ x y : TorsorGroupoid q X, (x ⟶ y)) ≃ E × X where
  toFun a := (val a.2.2, a.1.pt)
  invFun b := ⟨⟨b.2⟩, ⟨q b.1 +ᵥ b.2⟩, mkHom b.1 (vadd_vsub _ _).symm⟩
  left_inv := by
    rintro ⟨⟨x⟩, ⟨y⟩, u, hu⟩
    obtain rfl : y = q u +ᵥ x := by rw [hu, vsub_vadd]
    rfl
  right_inv _ := rfl

/-- P. 5: the target of the arrow `(u, x)` is `u x`. -/
@[montpellier "146, 5"]
theorem target_arrowEquiv_symm (u : E) (x : X) :
    (arrowEquiv (q := q).symm (u, x)).2.1.pt = q u +ᵥ x := rfl

/-- P. 5: the composition law `(u, v x) ∘ (v, x) = (uv, x)`, in additive notation. -/
@[montpellier "146, 5"]
theorem arrowEquiv_comp {x y z : TorsorGroupoid q X} (f : x ⟶ y) (g : y ⟶ z) :
    arrowEquiv ⟨x, z, f ≫ g⟩ =
        ((arrowEquiv ⟨y, z, g⟩).1 + (arrowEquiv ⟨x, y, f⟩).1, (arrowEquiv ⟨x, y, f⟩).2) ∧
      (arrowEquiv ⟨y, z, g⟩).2 = q (arrowEquiv ⟨x, y, f⟩).1 +ᵥ (arrowEquiv ⟨x, y, f⟩).2 := by
  refine ⟨Prod.ext (add_comm _ _) rfl, ?_⟩
  change y.pt = q (val f) +ᵥ x.pt
  rw [q_val, vsub_vadd]

/-- The loop at `x` given by an element of `π`. -/
def kernelLoop (k : q.ker) (x : TorsorGroupoid q X) : x ⟶ x :=
  mkHom k.val (by rw [vsub_self]; exact k.property)

/-- P. 4: `π` operates functorially on the objects of `𝓔(X)`: this is the structure of
`π`-groupoid. -/
@[montpellier "146, 4"]
theorem kernelLoop_comm (k : q.ker) {x y : TorsorGroupoid q X} (f : x ⟶ y) :
    kernelLoop k x ≫ f = f ≫ kernelLoop k y := hom_ext (add_comm _ _)

/-- P. 4: `Hom(x, y)` is a torsor under `π`, when it is not empty. -/
@[montpellier "146, 4"]
theorem existsUnique_kernelLoop {x y : TorsorGroupoid q X} (f g : x ⟶ y) :
    ∃! k : q.ker, kernelLoop k x ≫ f = g := by
  refine ⟨⟨val g - val f, ?_⟩, hom_ext (sub_add_cancel _ _), fun k hk => Subtype.ext ?_⟩
  · rw [AddMonoidHom.mem_ker, map_sub, q_val, q_val, sub_self]
  · have h : k.val + val f = val g := congrArg val hk
    exact eq_sub_of_add_eq h

/-- P. 4: the group of `𝓔(X)` at any object is `π`. -/
@[montpellier "146, 4"]
def vertexEquiv (x : TorsorGroupoid q X) : Multiplicative q.ker ≃* End x where
  toFun k := .of (kernelLoop k.toAdd x)
  invFun f := .ofAdd ⟨val f.asHom, by rw [AddMonoidHom.mem_ker, q_val, vsub_self]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' k l := End.ext (hom_ext (add_comm k.toAdd.val l.toAdd.val))

/-- The groupoid `𝓔(X)` is connected when `𝓔 → Γ` is surjective. -/
theorem nonempty_hom (hq : Function.Surjective q) (x y : TorsorGroupoid q X) :
    Nonempty (x ⟶ y) := by
  obtain ⟨u, hu⟩ := hq (y.pt -ᵥ x.pt)
  exact ⟨mkHom u hu⟩

/-- P. 4: the groupoid `𝓔(X)` is connected; this is so if and only if `𝓔 → Γ` is surjective, as in
the extension (8) of the page. A torsor `X` is not empty. -/
@[montpellier "146, 4"]
theorem surjective_iff_nonempty_hom :
    Function.Surjective q ↔ ∀ x y : TorsorGroupoid q X, Nonempty (x ⟶ y) := by
  refine ⟨nonempty_hom, fun h γ => ?_⟩
  obtain ⟨x⟩ := AddTorsor.nonempty (G := Γ) (P := X)
  obtain ⟨f⟩ := h ⟨x⟩ ⟨γ +ᵥ x⟩
  exact ⟨val f, (q_val f).trans (vadd_vsub γ x)⟩

/-! ### Change of torsor -/

section Pullback

variable {Γ' X' : Type*} [AddCommGroup Γ'] [AddTorsor Γ' X'] (φ : Γ' →+ Γ)

variable (q) in
/-- P. 5, (11): the extension `𝓔'` of `Γ'`, inverse image of `𝓔` by `Γ' → Γ`. -/
@[montpellier "146, 5"]
def pullbackExt : AddSubgroup (E × Γ') :=
  (q.comp (AddMonoidHom.fst E Γ')).eqLocus (φ.comp (AddMonoidHom.snd E Γ'))

variable (q) in
/-- P. 5, (11): the projection `𝓔' → Γ'`. -/
@[montpellier "146, 5"]
def pullbackProj : pullbackExt q φ →+ Γ' := (AddMonoidHom.snd E Γ').comp (pullbackExt q φ).subtype

variable (q) in
/-- P. 5, (11): the kernel of `𝓔' → Γ'` is `π`. -/
@[montpellier "146, 5"]
def pullbackKer : (pullbackProj q φ).ker ≃+ q.ker where
  toFun a := ⟨a.val.val.1, by
    have h1 : q a.val.val.1 = φ a.val.val.2 := a.val.property
    have h2 : a.val.val.2 = 0 := a.property
    rw [AddMonoidHom.mem_ker, h1, h2, map_zero]⟩
  invFun k := ⟨⟨(k.val, 0), by
    change q k.val = φ 0
    rw [map_zero]
    exact k.property⟩, rfl⟩
  left_inv a := Subtype.ext (Subtype.ext (Prod.ext rfl (show 0 = a.val.val.2 from a.property.symm)))
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {φ} {h : X' → X} (hh : ∀ (γ : Γ') (x : X'), h (γ +ᵥ x) = φ γ +ᵥ h x)

include hh in
theorem map_vsub_of_vadd (x y : X') : φ (y -ᵥ x) = h y -ᵥ h x := by
  rw [← vadd_vsub (φ (y -ᵥ x)) (h x), ← hh, vsub_vadd]

/-- P. 5: a homomorphism of torsors `h : X' → X` defines a functor `𝓔'(X') → 𝓔(X)`. -/
@[montpellier "146, 5"]
def pullbackFunctor : TorsorGroupoid (pullbackProj q φ) X' ⥤ TorsorGroupoid q X where
  obj x := ⟨h x.pt⟩
  map {x y} f := mkHom (val f).val.1 <| by
    have h1 : q (val f).val.1 = φ (val f).val.2 := (val f).property
    have h2 : (val f).val.2 = y.pt -ᵥ x.pt := q_val f
    rw [h1, h2, map_vsub_of_vadd hh]
  map_id _ := rfl
  map_comp _ _ := rfl

theorem pullbackFunctor_obj (x : TorsorGroupoid (pullbackProj q φ) X') :
    ((pullbackFunctor (q := q) hh).obj x).pt = h x.pt := rfl

/-- P. 5: the functor `𝓔'(X') → 𝓔(X)` is fully faithful, that is, `𝓔'(X')` is the groupoid induced
by `𝓔(X)` on `X'` as set of objects. -/
@[montpellier "146, 5"]
def pullbackFullyFaithful : (pullbackFunctor (q := q) hh).FullyFaithful where
  preimage {x y} f := mkHom ⟨(val f, y.pt -ᵥ x.pt), by
    change q (val f) = φ (y.pt -ᵥ x.pt)
    rw [q_val, map_vsub_of_vadd hh]
    rfl⟩ rfl
  map_preimage _ := rfl
  preimage_map f := hom_ext (Subtype.ext (Prod.ext rfl (q_val f).symm))

end Pullback

/-! ### The extension `𝓔_I` -/

section Parity

variable (I : Type*)

/-- P. 6: the extension `0 → ℤ^I → ℤ^I → (ℤ/2)^I → 0`, the product of copies of (14). -/
@[montpellier "146, 6"]
def modTwo : (I → ℤ) →+ (I → ZMod 2) :=
  AddMonoidHom.pi fun i => (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom _ i)

/-- P. 6: the diagonal `ℤ/2 → (ℤ/2)^I`. -/
@[montpellier "146, 6"]
def diag : ZMod 2 →+ (I → ZMod 2) := AddMonoidHom.pi fun _ => AddMonoidHom.id _

/-- P. 6, (13): the projection `𝓔_I → ℤ/2`, where `𝓔_I` is the inverse image by the diagonal of the
extension of `(ℤ/2)^I` by `ℤ^I`. -/
@[montpellier "146, 6"]
def parityExt : pullbackExt (modTwo I) (diag I) →+ ZMod 2 := pullbackProj (modTwo I) (diag I)

variable {I} {Y : Type*} [AddTorsor (ZMod 2) Y]

theorem modTwo_eq_iff (n : I → ℤ) (c : ZMod 2) :
    modTwo I n = diag I c ↔ ∀ i, (n i : ZMod 2) = c := funext_iff

/-- The arrows of `𝓔_I(Y)` from `x` to `y` are the families of integers of the class `y − x`. -/
def homParityEquiv (x y : TorsorGroupoid (parityExt I) Y) :
    (x ⟶ y) ≃ {n : I → ℤ // ∀ i, (n i : ZMod 2) = y.pt -ᵥ x.pt} where
  toFun f := ⟨(val f).val.1, by
    have h1 : modTwo I (val f).val.1 = diag I (val f).val.2 := (val f).property
    rw [show (val f).val.2 = y.pt -ᵥ x.pt from q_val f] at h1
    exact (modTwo_eq_iff _ _).1 h1⟩
  invFun n := mkHom ⟨(n.val, y.pt -ᵥ x.pt), (modTwo_eq_iff _ _).2 n.property⟩ rfl
  left_inv f := hom_ext (Subtype.ext (Prod.ext rfl (q_val f).symm))
  right_inv _ := rfl

/-- P. 7, (16), for `x = y`: `Hom(x, x) ≃ ℤ^I`, a family `n` of even integers going to `n/2`. -/
@[montpellier "146, 7"]
def homEvenEquiv (x : TorsorGroupoid (parityExt I) Y) : (x ⟶ x) ≃ (I → ℤ) :=
  (homParityEquiv x x).trans
    { toFun := fun n i => n.val i / 2
      invFun := fun m => ⟨fun i => 2 * m i, fun i => by
        rw [vsub_self, ZMod.intCast_eq_zero_iff_even]
        exact even_two_mul _⟩
      left_inv := fun n => Subtype.ext <| funext fun i => Int.mul_ediv_cancel' <| by
        exact (ZMod.intCast_eq_zero_iff_even.1
          ((n.property i).trans (vsub_self x.pt))).two_dvd
      right_inv := fun m => funext fun i => Int.mul_ediv_cancel_left _ two_ne_zero }

/-- P. 7, (16), for `x ≠ y`: `Hom(x, y)` is the set of the families of odd integers. -/
@[montpellier "146, 7"]
def homOddEquiv {x y : TorsorGroupoid (parityExt I) Y} (hxy : x.pt ≠ y.pt) :
    (x ⟶ y) ≃ {n : I → ℤ // ∀ i, Odd (n i)} :=
  (homParityEquiv x y).trans <| Equiv.subtypeEquivRight fun n => forall_congr' fun i => by
    have h : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    rw [h _ (vsub_ne_zero.2 hxy.symm), ZMod.intCast_eq_one_iff_odd]

/-- P. 7, (16): the composition is the addition of the families of integers. -/
@[montpellier "146, 7"]
theorem homParityEquiv_comp {x y z : TorsorGroupoid (parityExt I) Y} (f : x ⟶ y) (g : y ⟶ z) :
    (homParityEquiv x z (f ≫ g)).val =
      (homParityEquiv x y f).val + (homParityEquiv y z g).val := rfl

end Parity

end TorsorGroupoid

end Grothendieck.Folder146
