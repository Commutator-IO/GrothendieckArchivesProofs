/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.CategoryTheory.Folder146FundamentalGroupoid
import Grothendieck.Attr

/-!
# Folder 146, pages 91 to 98: fibrations with operators

The data are an extension (13), `1 → π → 𝓔 → μ → 1`, a groupoid `C'` with a strict operation of
`μ`, and a functor `f : C' → C`. Page 91 finds, for two objects `x`, `y = z x` of `C'` in the same
fibre, an isomorphism (14) between `Isom(x, y)` and the fibre of `𝓔` over `z`, compatible with the
composition. We write it as an arrow `θ(e, x)` from `p(e) x` to `x`, for `e ∈ 𝓔`. The condition
which page 95 looks for, to pass from a fibre to another, is here the naturality of `θ(e, x)` in
`x`; this is our formulation, and it holds in the example of the torsors.

Pages 95 to 97 build from `C'` the groupoid `C₀` of the torsor `P/μ`. We build first the inverse
image of `C₀` on the objects of `C'`: its arrows from `x` to `y` are the pairs of an operator `α`
and of an arrow `α x → y`. Then we pass to the quotient set of the objects by a choice of
representatives. **The comparison of the result with `Π₁(P/μ)` is not treated.** The pages are read
on the facsimile.

## Main results

* `ExtStructure`: the arrows `θ(e, x)`; `ExtStructure.toMixed`: page 95, the homomorphism from `𝓔`
  to the extension of the fibre; `ExtStructure.toMixed_injective`;
* `PathExtension`, `pathStructure`: page 91, the extension (13) of a homomorphism `μ → U`, and its
  operation on `Π₁(P)`; `pathExtension_commute`: it is commutative if the image of `μ` is central;
* `OrbitGroupoid`: page 96, the inverse image of `C₀` on the objects of `C'`;
* `smash_surjective`, `smash_eq_iff`: page 96, its arrows are those of the contracted product of
  `C'` and `𝓔` over `π`;
* `ExtStructure.act`, `ExtStructure.act_natural`: page 96, (21), the operation of `𝓔` on `C₀`;
* `orbitFibration`: `C₀ → C` is an `𝓔`-fibration, if `C' → C` is a `π`-fibration;
* `QuotientGroupoid`, `isEquivalence_quotient`, `quotientFibration`: page 97, the same on the
  quotient set of the objects;
* `torsorFibration`: the same for a torsor, `C' = Π₁(P)` and `C = Π₁(T)`;
* `exact_ker`: page 98, the exact sequence `1 → π → Ker φ → G → 1`.
-/

@[expose] public section

noncomputable section

namespace Grothendieck.Folder146

open CategoryTheory

universe v v' u u' w w'

variable {μ : Type w} [Group μ] {C' : Type u'} [Groupoid.{v'} C'] [MulAction μ C']
  {𝓔 : Type w'} [Group 𝓔]

/-- P. 91 and 95: the arrows `θ(e, x) : p(e) x → x`, for `e` in an extension `p : 𝓔 → μ`,
multiplicative in `e` and natural in `x`. -/
@[montpellier "146, 91-95"]
structure ExtStructure (T : StrictAction μ C') (p : 𝓔 →* μ) where
  /-- the arrow `θ(e, x)` -/
  hom : ∀ (e : 𝓔) (x : C'), p e • x ⟶ x
  hom_one : ∀ x, hom 1 x = eqToHom (by rw [map_one, one_smul])
  hom_mul : ∀ e e' x, hom (e * e') x =
    eqToHom (by rw [map_mul, mul_smul]) ≫ T.map (p e) (hom e' x) ≫ hom e x
  natural : ∀ e {x y : C'} (g : x ⟶ y), T.map (p e) g ≫ hom e y = hom e x ≫ g

namespace ExtStructure

variable {T : StrictAction μ C'} {p : 𝓔 →* μ} (θ : ExtStructure T p)

theorem hom_congr {e e' : 𝓔} (h : e = e') (x : C') :
    θ.hom e x = eqToHom (by rw [h]) ≫ θ.hom e' x := by
  subst h
  simp

theorem hom_eqToHom (e : 𝓔) {x y : C'} (h : x = y) :
    θ.hom e x = eqToHom (by rw [h]) ≫ θ.hom e y ≫ eqToHom h.symm := by
  subst h
  simp

/-- P. 95: the homomorphism from the extension `𝓔` to the extension of the fibre at `x`, that is
the group of the pairs of an operator `α` and of an arrow `α x → x`. -/
@[montpellier "146, 95"]
def toMixed (x : C') : 𝓔 →* MixedGroup T x where
  toFun e := ⟨p e, θ.hom e x⟩
  map_one' := MixedGroup.ext' (map_one p) (by simp [θ.hom_one, MixedGroup.one_arr])
  map_mul' e e' := MixedGroup.ext' (map_mul p e e') (by
    simp [θ.hom_mul, MixedGroup.mul_arr])

/-- It is a homomorphism of extensions of `μ`. -/
@[montpellier "146, 95"]
theorem proj_toMixed (x : C') (e : 𝓔) : MixedGroup.proj T x (θ.toMixed x e) = p e := rfl

/-- The operation of an element of the kernel of `p` on an object, a loop. -/
@[montpellier "146, 91-92"]
def loop (q : 𝓔) (hq : p q = 1) (x : C') : x ⟶ x :=
  eqToHom (by rw [hq, one_smul]) ≫ θ.hom q x

theorem loop_congr {q q' : 𝓔} (h : q = q') (hq : p q = 1) (hq' : p q' = 1) (x : C') :
    θ.loop q hq x = θ.loop q' hq' x := by
  subst h
  rfl

/-- The loops of the kernel commute with the arrows. -/
theorem loop_natural (q : 𝓔) (hq : p q = 1) {x y : C'} (g : x ⟶ y) :
    θ.loop q hq x ≫ g = g ≫ θ.loop q hq y := by
  have h := θ.natural q g
  rw [T.map_congr hq, T.map_one] at h
  rw [loop, loop, Category.assoc, ← h]
  simp

/-- If the kernel of `p` operates faithfully at `x`, `𝓔` is a part of the extension of the fibre. -/
@[montpellier "146, 95"]
theorem toMixed_injective (x : C') (h : ∀ q (hq : p q = 1), θ.loop q hq x = 𝟙 x → q = 1) :
    Function.Injective (θ.toMixed x) := by
  refine (injective_iff_map_eq_one _).2 fun q hq => ?_
  have h1 : p q = 1 := congrArg (MixedGroup.proj T x) hq
  refine h q h1 ?_
  have h2 : ∀ m : MixedGroup T x, m = 1 → ∀ hm : m.op = 1,
      eqToHom (by rw [hm, one_smul]) ≫ m.arr = 𝟙 x := by
    rintro _ rfl hm
    simp [MixedGroup.one_arr]
  exact h2 _ hq h1

/-- If `p` is surjective, an element of the extension of the fibre is the product of the image of an
element of `𝓔` and of a loop. -/
theorem exists_toMixed (hp : Function.Surjective p) {x : C'} (m : MixedGroup T x) :
    ∃ e : 𝓔, ∃ k : x ⟶ x, p e = m.op ∧ m = θ.toMixed x e * MixedGroup.loop T x (.of k) := by
  obtain ⟨e, he⟩ := hp m.op
  have h : p e • x = m.op • x := by rw [he]
  have h2 : (θ.toMixed x e)⁻¹ * m ∈ (MixedGroup.proj T x).ker := by
    change (p e)⁻¹ * m.op = 1
    rw [he, inv_mul_cancel]
  rw [← MixedGroup.range_loop] at h2
  obtain ⟨k, hk⟩ := h2
  exact ⟨e, k.asHom, he, by rw [show MixedGroup.loop T x (.of k.asHom) = _ from hk,
    mul_inv_cancel_left]⟩

/-- If `𝓔` is commutative and `p` surjective, `θ` is compatible with the operation of `μ`. -/
theorem map_hom (hc : ∀ e e' : 𝓔, e * e' = e' * e) (hp : Function.Surjective p) (α : μ) (e : 𝓔)
    (x : C') (h : α • p e • x = p e • α • x) :
    T.map α (θ.hom e x) = eqToHom h ≫ θ.hom e (α • x) := by
  obtain ⟨e', rfl⟩ := hp α
  have h1 := (θ.hom_mul e' e x).symm.trans ((θ.hom_congr (hc e' e) x).trans
    (congrArg _ (θ.hom_mul e e' x)))
  rw [θ.natural e] at h1
  have h2 := congrArg (fun k => eqToHom (by rw [map_mul, mul_smul]) ≫ k ≫ inv (θ.hom e' x)) h1
  simpa using h2

end ExtStructure

theorem eqToHom_congr_comp {D : Type*} [Category* D] {a b c z : D} (h : a = c) (h₁ : a = b)
    (h₂ : b = c) (k : c ⟶ z) : eqToHom h ≫ k = eqToHom h₁ ≫ eqToHom h₂ ≫ k := by
  simp

/-! ### Page 91: the extension of a homomorphism in a connected group -/

section Path

variable {U : Type u} [Group U] [TopologicalSpace U] {P : Type u'} [TopologicalSpace P]
  [MulAction U P] [ContinuousSMul U P]

/-- The product of an arrow of `Π₁(U)` and of an arrow of `Π₁(P)`. -/
def prodHom {a b : FundamentalGroupoid U} (e : a ⟶ b) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    a.as • x ⟶ b.as • y :=
  smulHom (a := a.as) (b := b.as) e g

theorem prodHom_comp {a b c : FundamentalGroupoid U} (e : a ⟶ b) (e' : b ⟶ c)
    {x y z : FundamentalGroupoid P} (g : x ⟶ y) (g' : y ⟶ z) :
    prodHom (e ≫ e') (g ≫ g') = prodHom e g ≫ prodHom e' g' :=
  smulHom_comp (a := a.as) (b := b.as) (c := c.as) e e' g g'

theorem prodHom_eqToHom {a b : FundamentalGroupoid U} (h : a = b) (x : FundamentalGroupoid P) :
    prodHom (eqToHom h) (𝟙 x) = eqToHom (by rw [h]) := by
  subst h
  exact (smulHom_refl a.as (𝟙 x)).trans (StrictAction.map_id _ _ _)

/-- The path constant at `1` operates trivially. -/
theorem prodHom_one {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    prodHom (𝟙 (FundamentalGroupoid.mk (1 : U))) g =
      eqToHom (one_smul U x) ≫ g ≫ eqToHom (one_smul U y).symm :=
  (smulHom_refl (1 : U) g).trans ((pathAction U P).map_one g)

section

variable [MulAction μ U] [ContinuousConstSMul μ U] [MulAction μ P] [ContinuousConstSMul μ P]
  [IsScalarTower μ U P]

omit [TopologicalSpace U] [TopologicalSpace P] [ContinuousSMul U P] [ContinuousConstSMul μ U]
  [ContinuousConstSMul μ P] in
theorem smul_as [TopologicalSpace U] [TopologicalSpace P] (α : μ) (u : FundamentalGroupoid U)
    (x : FundamentalGroupoid P) : (α • u).as • x = α • u.as • x :=
  congrArg FundamentalGroupoid.mk (smul_assoc α u.as x.as)

/-- The operation of `μ` on the product of two arrows. -/
theorem prodHom_map (α : μ) {a b : FundamentalGroupoid U} (e : a ⟶ b)
    {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    prodHom ((pathAction μ U).map α e) g = eqToHom (smul_as α a x) ≫
      (pathAction μ P).map α (prodHom e g) ≫ eqToHom (smul_as α b y).symm := by
  obtain ⟨e⟩ := e
  obtain ⟨g⟩ := g
  refine Eq.trans ?_ (eqToHom_mk _ (smul_assoc α a.as x.as) (smul_assoc α b.as y.as) _ _).symm
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => smul_assoc α (e t) (g t)))

omit [TopologicalSpace U] [TopologicalSpace P] [ContinuousSMul U P] [ContinuousConstSMul μ U]
  [ContinuousConstSMul μ P] in
variable (U) in
theorem smul_one_as [TopologicalSpace U] [TopologicalSpace P] (α : μ) (x : FundamentalGroupoid P) :
    (α • FundamentalGroupoid.mk (1 : U)).as • x = α • x :=
  congrArg FundamentalGroupoid.mk (smul_one_smul U α x.as)

theorem prodHom_smul_one (α : μ) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    prodHom (𝟙 (α • FundamentalGroupoid.mk (1 : U))) g =
      eqToHom (smul_one_as U α x) ≫ (pathAction μ P).map α g ≫
          eqToHom (smul_one_as U α y).symm := by
  rw [← (pathAction μ U).map_id, prodHom_map, prodHom_one, StrictAction.map_comp,
    StrictAction.map_comp, StrictAction.map_eqToHom, StrictAction.map_eqToHom]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

variable (μ U) in
/-- P. 91, (13): the inverse image by `μ → U` of the extension `1 → π₁(U) → Ũ → U → 1`. An element
is an operator `α` with a class of paths of `U` from `α 1` to `1`. -/
@[montpellier "146, 91"]
abbrev PathExtension : Type _ := MixedGroup (pathAction μ U) (FundamentalGroupoid.mk (1 : U))

variable (μ U) in
/-- P. 91: the projection of (13). Its kernel is `π₁(U, 1)`, by `MixedGroup.range_loop`. -/
@[montpellier "146, 91"]
abbrev pathProj : PathExtension μ U →* μ := MixedGroup.proj _ _

/-- P. 91: the projection of (13) is surjective if `U` is path connected. -/
@[montpellier "146, 91"]
theorem pathProj_surjective [PathConnectedSpace U] : Function.Surjective (pathProj μ U) :=
  MixedGroup.proj_surjective fun x y => ⟨.mk (PathConnectedSpace.somePath x.as y.as)⟩

/-- P. 91, (14): the arrow `θ(e, x)` of the groupoid `Π₁(P)`: the class of the path `s ↦ e(s) x`,
from `α x` to `x`. -/
@[montpellier "146, 91"]
def pathHom (e : PathExtension μ U) (x : FundamentalGroupoid P) : e.op • x ⟶ x :=
  eqToHom (smul_one_as U e.op x).symm ≫ prodHom e.arr (𝟙 x) ≫ eqToHom (one_smul U x)

omit [ContinuousConstSMul μ P] in
theorem pathHom_one (x : FundamentalGroupoid P) :
    pathHom (1 : PathExtension μ U) x = eqToHom (one_smul μ x) := by
  change _ ≫ prodHom (eqToHom (one_smul μ (FundamentalGroupoid.mk (1 : U)))) (𝟙 x) ≫ _ = _
  rw [prodHom_eqToHom, eqToHom_trans, eqToHom_trans]

theorem pathHom_mul (e e' : PathExtension μ U) (x : FundamentalGroupoid P) :
    pathHom (e * e') x = eqToHom (mul_smul e.op e'.op x) ≫
      (pathAction μ P).map e.op (pathHom e' x) ≫ pathHom e x := by
  have h1 : prodHom (eqToHom (mul_smul e.op e'.op (FundamentalGroupoid.mk (1 : U))) ≫
        (pathAction μ U).map e.op e'.arr ≫ e.arr) (𝟙 x) =
      prodHom (eqToHom (mul_smul e.op e'.op (FundamentalGroupoid.mk (1 : U)))) (𝟙 x) ≫
        prodHom ((pathAction μ U).map e.op e'.arr) (𝟙 x) ≫ prodHom e.arr (𝟙 x) := by
    rw [← prodHom_comp, ← prodHom_comp, Category.id_comp, Category.id_comp]
  refine (congrArg (fun k => eqToHom (smul_one_as U (e.op * e'.op) x).symm ≫ k ≫
    eqToHom (one_smul U x)) h1).trans ?_
  rw [prodHom_eqToHom, prodHom_map, pathHom, pathHom, StrictAction.map_comp, StrictAction.map_comp,
    StrictAction.map_eqToHom, StrictAction.map_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]

theorem pathHom_natural (e : PathExtension μ U) {x y : FundamentalGroupoid P} (g : x ⟶ y) :
    (pathAction μ P).map e.op g ≫ pathHom e y = pathHom e x ≫ g := by
  have h1 : prodHom (𝟙 _) g ≫ prodHom e.arr (𝟙 y) = prodHom e.arr (𝟙 x) ≫ prodHom (𝟙 _) g := by
    rw [← prodHom_comp, ← prodHom_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
  rw [prodHom_smul_one, prodHom_one] at h1
  have h2 := congrArg (fun k => eqToHom (smul_one_as U e.op x).symm ≫ k ≫
    eqToHom (one_smul U y)) h1
  rw [pathHom, pathHom]
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h2

variable (μ U P) in
/-- P. 91: the arrows (14) are compatible with the composition, and natural. -/
@[montpellier "146, 91"]
def pathStructure : ExtStructure (pathAction μ P) (pathProj μ U) where
  hom := pathHom
  hom_one := pathHom_one
  hom_mul := pathHom_mul
  natural := pathHom_natural

end

/-- P. 91: the extension (13) is commutative if the operators are the translations by central
elements of `U`. -/
@[montpellier "146, 91"]
theorem pathExtension_commute [ContinuousMul U] [MulAction μ U] [ContinuousConstSMul μ U]
    [IsScalarTower μ U U] (hU : ∀ (α : μ) (u : U), u * α • (1 : U) = α • u)
    (hμ : ∀ α β : μ, α * β = β * α) (m n : PathExtension μ U) : m * n = n * m := by
  have key (β : μ) (c : U) (hc : ∀ u : U, u * c = β • u) (m : PathExtension μ U) :
      prodHom m.arr (𝟙 (FundamentalGroupoid.mk c)) =
        eqToHom (congrArg FundamentalGroupoid.mk (hc _)) ≫ (pathAction μ U).map β m.arr ≫
          eqToHom (congrArg FundamentalGroupoid.mk (hc _)).symm := by
    obtain ⟨α, ⟨a⟩⟩ := m
    refine Eq.trans ?_ (eqToHom_mk _ (hc _) (hc _) _ _).symm
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hc (a t)))
  have h1 := pathHom_natural m n.arr
  have h2 : pathHom m (FundamentalGroupoid.mk (1 : U)) = m.arr := by
    have h := key 1 1 (fun u => by rw [mul_one, one_smul]) m
    rw [StrictAction.map_one] at h
    refine (congrArg (fun k => _ ≫ k ≫ _) h).trans ?_
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact Category.comp_id _
  have h3 : pathHom m (n.op • FundamentalGroupoid.mk (1 : U)) =
      eqToHom (by rw [← mul_smul, ← mul_smul, hμ]) ≫ (pathAction μ U).map n.op m.arr := by
    refine (congrArg (fun k => _ ≫ k ≫ _) (key n.op (n.op • 1) (hU n.op) m)).trans ?_
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl]
    exact congrArg _ (Category.comp_id _)
  rw [h2, h3] at h1
  refine MixedGroup.ext' (hμ _ _) ?_
  rw [MixedGroup.mul_arr, MixedGroup.mul_arr, h1]
  simp only [Category.assoc, eqToHom_trans_assoc]

end Path

/-! ### Pages 96 and 97: the groupoid of the quotient -/

/-- The inverse image on the objects of `C'` of the groupoid `C₀` of page 96. -/
@[montpellier "146, 96", ext (iff := false)]
structure OrbitGroupoid (T : StrictAction μ C') where
  /-- the object of `C'` -/
  pt : C'

namespace OrbitGroupoid

variable {T : StrictAction μ C'}

/-- The arrows from `x` to `y`: an operator `α` and an arrow `α x → y` of `C'`. -/
@[ext (iff := false)]
structure Hom (x y : OrbitGroupoid T) where
  /-- the operator -/
  op : μ
  /-- the arrow -/
  arr : op • x.pt ⟶ y.pt

theorem Hom.ext' {x y : OrbitGroupoid T} {m n : Hom x y} (h : m.op = n.op)
    (h' : m.arr = eqToHom (by rw [h]) ≫ n.arr) : m = n := by
  obtain ⟨α, l⟩ := m
  obtain ⟨β, k⟩ := n
  obtain rfl : α = β := h
  simpa using h'

/-- P. 96: the arrows `(α, f) : x → y` and `(β, g) : y → z` have the composite
`(β α, g ∘ β(f))`. -/
@[montpellier "146, 96"]
instance : Groupoid (OrbitGroupoid T) where
  Hom := Hom
  id x := ⟨1, eqToHom (one_smul _ _)⟩
  comp f g := ⟨g.op * f.op, eqToHom (mul_smul _ _ _) ≫ T.map g.op f.arr ≫ g.arr⟩
  inv f := ⟨f.op⁻¹, T.map f.op⁻¹ (inv f.arr) ≫ eqToHom (inv_smul_smul _ _)⟩
  id_comp f := Hom.ext' (mul_one _) (by simp [T.map_eqToHom])
  comp_id f := Hom.ext' (one_mul _) (by simp [T.map_one])
  assoc f g h := Hom.ext' (mul_assoc _ _ _).symm (by
    simp [T.map_mul, T.map_comp, T.map_eqToHom])
  inv_comp f := Hom.ext' (mul_inv_cancel _) (by
    simp [T.map_comp, T.map_eqToHom, T.map_map_inv])
  comp_inv f := Hom.ext' (inv_mul_cancel _) (by
    change eqToHom _ ≫ T.map f.op⁻¹ f.arr ≫ T.map f.op⁻¹ (inv f.arr) ≫ eqToHom _ = _
    rw [← Category.assoc (T.map _ _), ← T.map_comp, IsIso.hom_inv_id, T.map_id]
    simp)

/-- The arrow of the groupoid with given operator and arrow of `C'`. -/
def homMk {x y : OrbitGroupoid T} (α : μ) (g : α • x.pt ⟶ y.pt) : x ⟶ y := (⟨α, g⟩ : Hom x y)

/-- The operator of an arrow. -/
def op {x y : OrbitGroupoid T} (f : x ⟶ y) : μ := Hom.op f

/-- The arrow of `C'` underlying an arrow. -/
def arr {x y : OrbitGroupoid T} (f : x ⟶ y) : op f • x.pt ⟶ y.pt := Hom.arr f

theorem hom_ext {x y : OrbitGroupoid T} {f g : x ⟶ y} (h : op f = op g)
    (h' : arr f = eqToHom (by rw [h]) ≫ arr g) : f = g := Hom.ext' h h'

theorem homMk_congr {x y : C'} {α β : μ} {g : α • x ⟶ y} {k : β • x ⟶ y} (h : α = β)
    (h' : g = eqToHom (by rw [h]) ≫ k) :
    (homMk α g : (⟨x⟩ : OrbitGroupoid T) ⟶ ⟨y⟩) = homMk β k := Hom.ext' h h'

theorem homMk_comp {x y z : C'} {α β : μ} (f : α • x ⟶ y) (g : β • y ⟶ z) :
    (homMk α f : (⟨x⟩ : OrbitGroupoid T) ⟶ ⟨y⟩) ≫ homMk β g =
      (homMk (β * α) (eqToHom (mul_smul _ _ _) ≫ T.map β f ≫ g) : _ ⟶ ⟨z⟩) := rfl

theorem id_eq (x : C') : 𝟙 (⟨x⟩ : OrbitGroupoid T) = homMk 1 (eqToHom (one_smul μ x)) := rfl

theorem op_comp {x y z : OrbitGroupoid T} (f : x ⟶ y) (g : y ⟶ z) :
    op (f ≫ g) = op g * op f := rfl

theorem arr_comp {x y z : OrbitGroupoid T} (f : x ⟶ y) (g : y ⟶ z) : arr (f ≫ g) =
    eqToHom (mul_smul _ _ _) ≫ T.map (op g) (arr f) ≫ arr g := rfl

theorem op_id (x : OrbitGroupoid T) : op (𝟙 x) = 1 := rfl

theorem arr_id (x : OrbitGroupoid T) : arr (𝟙 x) = eqToHom (one_smul _ _) := rfl

variable (T) in
/-- P. 96: the functor from `C'` to the groupoid. -/
@[montpellier "146, 96"]
def incl : C' ⥤ OrbitGroupoid T where
  obj x := ⟨x⟩
  map g := homMk 1 (eqToHom (one_smul _ _) ≫ g)
  map_id x := homMk_congr rfl (by simp)
  map_comp {x y z} f g := by
    refine Eq.trans (homMk_congr (one_mul 1).symm ?_) (homMk_comp _ _).symm
    rw [T.map_comp, T.map_one, T.map_one]
    simp

/-- P. 97: the objects `x` and `α x` of `C'` are isomorphic in the groupoid. -/
@[montpellier "146, 97"]
def isoSmul (α : μ) (x : C') : (⟨x⟩ : OrbitGroupoid T) ≅ ⟨α • x⟩ := asIso (homMk α (𝟙 _))

end OrbitGroupoid

open OrbitGroupoid

section Quotient

variable {T : StrictAction μ C'} {p : 𝓔 →* μ} (θ : ExtStructure T p)

/-- P. 96: the arrow of `C₀` that a pair of an arrow of `C'` and of an element of `𝓔` defines. -/
@[montpellier "146, 96"]
def smash {x y : C'} (g : x ⟶ y) (e : 𝓔) : (⟨x⟩ : OrbitGroupoid T) ⟶ ⟨y⟩ :=
  homMk (p e) (θ.hom e x ≫ g)

/-- P. 96: all the arrows of `C₀` come from the contracted product of `C'` and `𝓔`. -/
@[montpellier "146, 96"]
theorem smash_surjective (hp : Function.Surjective p) {x y : C'}
    (h : (⟨x⟩ : OrbitGroupoid T) ⟶ ⟨y⟩) : ∃ g : x ⟶ y, ∃ e : 𝓔, smash θ g e = h := by
  obtain ⟨e, he⟩ := hp (op h)
  exact ⟨inv (θ.hom e x) ≫ eqToHom (by rw [he]) ≫ arr h, e, hom_ext he (by
    change θ.hom e x ≫ inv _ ≫ _ = _
    rw [IsIso.hom_inv_id_assoc]
    rfl)⟩

/-- P. 96: the composition of `C₀` in the contracted product. -/
@[montpellier "146, 96"]
theorem smash_comp {x y z : C'} (g : x ⟶ y) (g' : y ⟶ z) (e e' : 𝓔) :
    smash θ g e ≫ smash θ g' e' = smash θ (g ≫ g') (e' * e) := by
  refine (homMk_comp _ _).trans (homMk_congr (map_mul p e' e).symm ?_)
  rw [T.map_comp, Category.assoc, ← Category.assoc (T.map _ g), θ.natural, θ.hom_mul]
  simp

theorem smash_injective {x y : C'} {g g' : x ⟶ y} {e : 𝓔} (h : smash θ g e = smash θ g' e) :
    g = g' :=
  (cancel_epi (θ.hom e x)).1 (eq_of_heq (Hom.mk.inj h).2)

theorem smash_mul {x y : C'} (g : x ⟶ y) (e q : 𝓔) (hq : p q = 1) :
    smash θ g (e * q) = smash θ (θ.loop q hq x ≫ g) e := by
  have h : smash θ (𝟙 x) q = smash θ (θ.loop q hq x) 1 := by
    refine homMk_congr (hq.trans (map_one p).symm) ?_
    rw [θ.hom_one, ExtStructure.loop]
    simp
  rw [← Category.id_comp g, ← smash_comp, h, smash_comp, mul_one, Category.id_comp]

/-- P. 96: two pairs give the same arrow of `C₀` if and only if they are exchanged by an element of
`π = Ker p`: the arrows of `C₀` form the contracted product over `π`. -/
@[montpellier "146, 96"]
theorem smash_eq_iff {x y : C'} (g g' : x ⟶ y) (e e' : 𝓔) : smash θ g e = smash θ g' e' ↔
    ∃ q, ∃ hq : p q = 1, e' = e * q ∧ g = θ.loop q hq x ≫ g' := by
  constructor
  · intro h
    have h1 : p e = p e' := congrArg op h
    have hq : p (e⁻¹ * e') = 1 := by rw [map_mul, map_inv, h1, inv_mul_cancel]
    refine ⟨e⁻¹ * e', hq, (mul_inv_cancel_left _ _).symm, smash_injective θ (e := e) ?_⟩
    rw [h, ← smash_mul, mul_inv_cancel_left]
  · rintro ⟨q, hq, rfl, rfl⟩
    exact (smash_mul θ g' e q hq).symm

/-- P. 96, (21): the operation of `𝓔` on `C₀`. -/
@[montpellier "146, 96"]
def ExtStructure.act (e : 𝓔) (x : OrbitGroupoid T) : x ⟶ x := homMk (p e) (θ.hom e x.pt)

theorem ExtStructure.act_eq (e : 𝓔) (x : C') : θ.act e ⟨x⟩ = smash θ (𝟙 x) e :=
  homMk_congr rfl (by simp)

/-- P. 96, (21): if `𝓔` is commutative and `p` surjective, the operation of `𝓔` on `C₀` is natural:
it is a homomorphism of `𝓔` to the automorphisms of the identity functor. -/
@[montpellier "146, 96"]
theorem ExtStructure.act_natural (hc : ∀ e e' : 𝓔, e * e' = e' * e) (hp : Function.Surjective p)
    (e : 𝓔) {x y : OrbitGroupoid T} (h : x ⟶ y) : θ.act e x ≫ h = h ≫ θ.act e y := by
  obtain ⟨g, e', rfl⟩ := smash_surjective θ hp h
  rw [θ.act_eq, θ.act_eq, smash_comp, smash_comp, hc e e', Category.id_comp, Category.comp_id]

variable {C : Type u} [Groupoid.{v} C] {f : C' ⥤ C}

/-- P. 92: the functor `f` is compatible with the operation of `μ` on `C'` and the trivial operation
on `C`. -/
@[montpellier "146, 90-92"]
structure IsInvariant (T : StrictAction μ C') (f : C' ⥤ C) : Prop where
  obj : ∀ (α : μ) x, f.obj (α • x) = f.obj x
  map : ∀ (α : μ) {x y : C'} (g : x ⟶ y),
    f.map (T.map α g) = eqToHom (obj α x) ≫ f.map g ≫ eqToHom (obj α y).symm

/-- P. 95, in the margin: the functor from `C₀` to `C`. -/
@[montpellier "146, 95"]
def orbitFunctor (hf : IsInvariant T f) : OrbitGroupoid T ⥤ C where
  obj x := f.obj x.pt
  map h := eqToHom (hf.obj _ _).symm ≫ f.map (arr h)
  map_id x := by
    have h : eqToHom (hf.obj 1 x.pt).symm ≫ f.map (eqToHom (one_smul μ x.pt)) = 𝟙 _ := by
      rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
    exact h
  map_comp {x y z} h k := by
    obtain ⟨α, g⟩ := h
    obtain ⟨β, g'⟩ := k
    have h : eqToHom (hf.obj (β * α) x.pt).symm ≫
        f.map (eqToHom (mul_smul _ _ _) ≫ T.map β g ≫ g') =
          (eqToHom (hf.obj _ _).symm ≫ f.map g) ≫ eqToHom (hf.obj _ _).symm ≫ f.map g' := by
      rw [f.map_comp, f.map_comp, eqToHom_map, hf.map]
      simp
    exact h

/-- **P. 95 and 96.** Let `f : C' → C` be a `π`-fibration, `π` the kernel of `𝓔 → μ`, with an
operation of `μ` on `C'` above `C` and arrows `θ(e, x)` above the identities of `C`. If `𝓔` is
commutative, `C₀ → C` is an `𝓔`-fibration. In particular `𝓔` operates freely on the arrows of `C₀`,
and `C` is the quotient of `C₀` by `𝓔`. -/
@[montpellier "146, 95-96"]
def orbitFibration (hc : ∀ e e' : 𝓔, e * e' = e' * e) (hp : Function.Surjective p)
    (F : PiFibration f p.ker) (hf : IsInvariant T f)
    (hθ : ∀ e x, f.map (θ.hom e x) = eqToHom (hf.obj _ _))
    (hF : ∀ q (hq : p q = 1) x, F.act ⟨q, MonoidHom.mem_ker.2 hq⟩ x = θ.loop q hq x) :
    PiFibration (orbitFunctor hf) 𝓔 :=
  have hs {x y : C'} (g : x ⟶ y) (e : 𝓔) : (orbitFunctor hf).map (smash θ g e) = f.map g := by
    have h : eqToHom (hf.obj (p e) x).symm ≫ f.map (θ.hom e x ≫ g) = f.map g := by
      rw [f.map_comp, hθ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact h
  have : (orbitFunctor hf).Full := ⟨fun {x y} u => by
    obtain ⟨g, rfl⟩ := F.map_surjective u
    exact ⟨smash θ g 1, hs g 1⟩⟩
  .ofFull (fun t => by
      obtain ⟨x, hx⟩ := F.surj_obj t
      exact ⟨⟨x⟩, hx⟩) θ.act
    (fun x => homMk_congr (map_one p) (by rw [θ.hom_one, eqToHom_trans]))
    (fun e e' x => by
      rw [θ.act_eq, θ.act_eq, θ.act_eq, smash_comp, Category.id_comp])
    (fun e {_ _} h => θ.act_natural hc hp e h)
    (fun e x => (congrArg _ (θ.act_eq e x.pt)).trans ((hs _ _).trans (f.map_id _)))
    fun {x} h hh => by
      obtain ⟨g, e, rfl⟩ := smash_surjective θ hp h
      obtain ⟨⟨q, hq⟩, rfl, -⟩ := F.existsUnique_act g ((hs g e).symm.trans hh)
      have hq := MonoidHom.mem_ker.1 hq
      have h1 : smash θ (F.act ⟨q, MonoidHom.mem_ker.2 hq⟩ x.pt) e = θ.act (e * q) x := by
        rw [hF q hq, ← Category.comp_id (θ.loop _ _ _), ← smash_mul]
        exact (θ.act_eq _ _).symm
      refine ⟨e * q, h1.symm, fun e' he' => ?_⟩
      obtain ⟨q', hq', h2, h3⟩ := (smash_eq_iff θ _ _ _ _).1
        ((θ.act_eq (e * q) x.pt).symm.trans (he'.trans h1).symm |>.trans (θ.act_eq e' x.pt))
      have h4 : F.act ⟨q', MonoidHom.mem_ker.2 hq'⟩ x.pt = F.act 1 x.pt := by
        rw [hF q' hq', F.act_one, ← Category.comp_id (θ.loop _ _ _)]
        exact h3.symm
      have h5 : q' = 1 := congrArg Subtype.val (F.act_injective _ h4)
      rw [h2, h5, mul_one]

variable (T) in
/-- P. 97: the groupoid `C₀` on the quotient set of the objects of `C'` by `μ`. We choose an object
in each class; the page takes the quotient by `μ`, which operates freely on the objects. -/
@[montpellier "146, 97"]
abbrev QuotientGroupoid : Type _ :=
  InducedCategory (OrbitGroupoid T) fun ξ : MulAction.orbitRel.Quotient μ C' => ⟨ξ.out⟩

omit [Groupoid.{v'} C'] in
theorem mk_out (x : C') : ∃ α : μ,
    α • (Quotient.mk'' x : MulAction.orbitRel.Quotient μ C').out = x :=
  MulAction.orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' _).symm)

/-- P. 97: the groupoid on the quotient set is equivalent to the groupoid on the objects of `C'`. -/
@[montpellier "146, 97"]
instance isEquivalence_quotient : (inducedFunctor
    fun ξ : MulAction.orbitRel.Quotient μ C' => (⟨ξ.out⟩ : OrbitGroupoid T)).IsEquivalence where
  essSurj := ⟨fun x => by
    obtain ⟨α, hα⟩ := mk_out (μ := μ) x.pt
    exact ⟨Quotient.mk'' x.pt, ⟨isoSmul α _ ≪≫ eqToIso (congrArg OrbitGroupoid.mk hα)⟩⟩⟩

/-- P. 97: with the hypotheses of `orbitFibration`, the groupoid on the quotient set is an
`𝓔`-fibration over `C`. -/
@[montpellier "146, 97"]
def quotientFibration (hf : IsInvariant T f) (F : PiFibration (orbitFunctor hf) 𝓔) :
    PiFibration (inducedFunctor (fun ξ : MulAction.orbitRel.Quotient μ C' =>
      (⟨ξ.out⟩ : OrbitGroupoid T)) ⋙ orbitFunctor hf) 𝓔 :=
  .ofExact (fun t => by
      obtain ⟨x, hx⟩ := F.surj_obj t
      obtain ⟨α, hα⟩ := mk_out (μ := μ) x.pt
      refine ⟨Quotient.mk'' x.pt, Eq.trans ?_ hx⟩
      exact (hf.obj α _).symm.trans (congrArg f.obj hα))
    (fun e x => InducedCategory.homMk (F.act e _))
    (fun x => InducedCategory.hom_ext (F.act_one _))
    (fun e e' x => InducedCategory.hom_ext (F.act_mul e e' _))
    (fun e {_ _} g => InducedCategory.hom_ext (F.act_comm e g.hom))
    (fun x _ _ h => F.act_injective _ (congrArg InducedCategory.Hom.hom h))
    (fun g => ((F.exact _).2.1 g.hom).trans ⟨fun ⟨e, he⟩ => ⟨e, InducedCategory.hom_ext he⟩,
      fun ⟨e, he⟩ => ⟨e, congrArg InducedCategory.Hom.hom he⟩⟩)
    (fun x u => by
      obtain ⟨g, hg⟩ := F.map_surjective u
      exact ⟨InducedCategory.homMk g, hg⟩)
    fun x y ⟨u⟩ => by
      obtain ⟨g, -⟩ := F.map_surjective u
      exact ⟨InducedCategory.homMk g⟩

/-- If `f : C' → C` is full and surjective on the objects, with an operation of `μ` on `C'` above
`C` and arrows `θ(e, x)` above the identities of `C`, and if the kernel of `𝓔 → μ` is at each `x`
the group of the loops above the identity, then `f` is a `π`-fibration, `π` this kernel. -/
def kerFibration [f.Full] (hs : Function.Surjective f.obj) (hf : IsInvariant T f)
    (hθ : ∀ e x, f.map (θ.hom e x) = eqToHom (hf.obj _ _))
    (inj : ∀ q (hq : p q = 1) x, θ.loop q hq x = 𝟙 x → q = 1)
    (exact : ∀ {x : C'} (g : x ⟶ x), f.map g = 𝟙 _ → ∃ q, ∃ hq : p q = 1, θ.loop q hq x = g) :
    PiFibration f p.ker :=
  have mul q (hq : p q = 1) q' (hq' : p q' = 1) (h : p (q * q') = 1) x :
      θ.loop (q * q') h x = θ.loop q' hq' x ≫ θ.loop q hq x := by
    refine smash_injective θ (e := 1) ?_
    have h1 := smash_mul θ (𝟙 x) 1 (q * q') h
    rw [← mul_assoc, smash_mul θ _ _ _ hq', smash_mul θ _ _ _ hq, Category.comp_id,
      Category.comp_id] at h1
    rw [← h1, θ.loop_natural]
  .ofFull hs (fun q x => θ.loop q.val (MonoidHom.mem_ker.1 q.property) x)
    (fun x => by
      change θ.loop 1 _ x = _
      rw [ExtStructure.loop, θ.hom_one, eqToHom_trans, eqToHom_refl])
    (fun q q' x => mul _ _ _ _ _ x)
    (fun q {_ _} g => θ.loop_natural _ _ g)
    (fun q x => by
      rw [ExtStructure.loop, f.map_comp, hθ, eqToHom_map, eqToHom_trans, eqToHom_refl])
    fun {x} g hg => by
      obtain ⟨q, hq, rfl⟩ := exact g hg
      refine ⟨⟨q, MonoidHom.mem_ker.2 hq⟩, rfl, fun ⟨q', hq'⟩ h => Subtype.ext ?_⟩
      have hq' := MonoidHom.mem_ker.1 hq'
      have h : θ.loop q' hq' x = θ.loop q hq x := h
      have hi : p q⁻¹ = 1 := by rw [map_inv, hq, inv_one]
      have hm : p (q⁻¹ * q') = 1 := by rw [map_mul, hi, hq', one_mul]
      have h2 := inj _ hm x (by
        rw [mul _ hi _ hq' hm, h, ← mul _ hi _ hq (by rw [inv_mul_cancel, map_one]),
          θ.loop_congr (inv_mul_cancel q) _ (map_one p), ExtStructure.loop, θ.hom_one,
          eqToHom_trans, eqToHom_refl])
      exact (inv_mul_eq_one.1 h2).symm

end Quotient

/-! ### Pages 95 and 96: the case of a torsor -/

section Torsor

variable {U : Type u} [Group U] [TopologicalSpace U] {P : Type u'} [TopologicalSpace P]
  [MulAction U P] [ContinuousSMul U P] [MulAction μ U] [ContinuousConstSMul μ U] [MulAction μ P]
  [ContinuousConstSMul μ P] [IsScalarTower μ U P]

/-- The kernel of (13) operates as `π₁(U, 1)`. -/
theorem loop_loop (q : FundamentalGroup U 1) (x : FundamentalGroupoid P) :
    (pathStructure μ U P).loop (MixedGroup.loop _ _ q) rfl x = act q x := by
  have h : eqToHom (one_smul μ x).symm ≫ eqToHom (smul_one_as U 1 x).symm ≫
      prodHom (eqToHom (one_smul μ (FundamentalGroupoid.mk (1 : U))) ≫ q.asHom) (𝟙 x) ≫
        eqToHom (one_smul U x) = eqToHom (one_smul U x).symm ≫ prodHom q.asHom (𝟙 x) ≫
          eqToHom (one_smul U x) := by
    rw [← Category.comp_id (𝟙 x), prodHom_comp, prodHom_eqToHom]
    simp
  exact h.trans (Category.assoc _ _ _).symm

variable {T : Type v} [TopologicalSpace T] {p : C(P, T)}

omit [ContinuousSMul U P] [ContinuousConstSMul μ U] in
/-- P. 90: `μ` operates on `Π₁(P)` above `Π₁(T)`. -/
@[montpellier "146, 90"]
theorem isInvariant (hP : IsTorsor U p) :
    IsInvariant (pathAction μ P) (FundamentalGroupoid.map p) :=
  have h (α : μ) (x : P) : p (α • x) = p x := by rw [← smul_one_smul U α x, hP.smul]
  ⟨fun α x => congrArg FundamentalGroupoid.mk (h α x.as), fun α {_ _} g => map_pathAction p h α g⟩

omit [MulAction μ U] [ContinuousConstSMul μ U] [MulAction μ P] [ContinuousConstSMul μ P]
  [IsScalarTower μ U P] [Group μ] in
theorem map_prodHom (hP : IsTorsor U p) {a b : FundamentalGroupoid U} (e : a ⟶ b)
    (x : FundamentalGroupoid P) : (FundamentalGroupoid.map p).map (prodHom e (𝟙 x)) =
      eqToHom (congrArg FundamentalGroupoid.mk
        ((hP.smul a.as x.as).trans (hP.smul b.as x.as).symm)) := by
  obtain ⟨e⟩ := e
  rw [FundamentalGroupoid.eqToHom_eq ((hP.smul a.as x.as).trans (hP.smul b.as x.as).symm)]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  exact (hP.smul (e t) x.as).trans (hP.smul b.as x.as).symm

/-- **P. 95 and 96.** Let `P` be a `U`-torsor over `T`, `U` a path connected topological group such
that the homomorphisms `π₁(U, 1) → π₁(P, x)` are injective, and `μ` a commutative group that
operates on `U` and on `P` by a homomorphism to the centre of `U`. The groupoid `C₀` of `Π₁(P)` and
`μ` is an `𝓔`-fibration over `Π₁(T)`, with `𝓔` the extension (13). On the page `C₀` is `Π₁(P/μ)`. -/
@[montpellier "146, 95-96"]
def torsorFibration [IsTopologicalGroup U] [PathConnectedSpace U] [IsScalarTower μ U U]
    (hU : ∀ (α : μ) (u : U), u * α • (1 : U) = α • u) (hμ : ∀ α β : μ, α * β = β * α)
    (hP : IsTorsor U p) (inj : ∀ x : FundamentalGroupoid P,
      Function.Injective fun q : FundamentalGroup U 1 => act q x) :
    PiFibration (orbitFunctor (isInvariant (μ := μ) (U := U) hP)) (PathExtension μ U) :=
  have := hP.full
  have h1 (e : PathExtension μ U) (x : FundamentalGroupoid P) : (FundamentalGroupoid.map p).map
      (pathHom e x) = eqToHom ((isInvariant hP).obj e.op x) := by
    rw [pathHom, Functor.map_comp, Functor.map_comp, map_prodHom hP, eqToHom_map, eqToHom_map]
    exact (congrArg _ (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have h2 (q : PathExtension μ U) (hq : pathProj μ U q = 1) :
      ∃ q' : FundamentalGroup U 1,
        q = MixedGroup.loop (pathAction μ U) (FundamentalGroupoid.mk (1 : U)) q' := by
    have h : q ∈ (MixedGroup.loop (pathAction μ U) (FundamentalGroupoid.mk (1 : U))).range := by
      rw [MixedGroup.range_loop]
      exact MonoidHom.mem_ker.2 hq
    exact h.imp fun _ h => h.symm
  orbitFibration (pathStructure μ U P) (pathExtension_commute hU hμ) pathProj_surjective
    (kerFibration (pathStructure μ U P) (fun t => by
        obtain ⟨x, hx⟩ := hP.surjective t.as
        exact ⟨⟨x⟩, congrArg FundamentalGroupoid.mk hx⟩) (isInvariant hP) h1
      (fun q hq x h => by
        obtain ⟨q, rfl⟩ := h2 q hq
        rw [inj x (((loop_loop q x).symm.trans h).trans (act_one x).symm), map_one])
      (fun {x} g hg => by
        obtain ⟨q, rfl⟩ := (hP.exact x g).1 hg
        exact ⟨_, rfl, loop_loop q x⟩))
    (isInvariant hP) h1 fun _ _ _ => rfl

end Torsor

/-! ### Page 98 -/

/-- **P. 98.** Let `1 → 𝓔 → G₀ → G → 1` be an extension, and `φ : G₀ → μ` a homomorphism that
prolongs a surjective homomorphism `p : 𝓔 → μ`. With `π = Ker p`, the sequence
`1 → π → Ker φ → G → 1` is exact. -/
@[montpellier "146, 98"]
theorem exact_ker {G₀ G : Type*} [Group G₀] [Group G] (ι : 𝓔 →* G₀) (r : G₀ →* G)
    (hι : Function.Injective ι) (hr : Function.Surjective r) (hιr : ι.range = r.ker) (φ : G₀ →* μ)
    (p : 𝓔 →* μ) (hp : Function.Surjective p) (hφ : φ.comp ι = p) :
    (∀ q : p.ker, ι q.val ∈ φ.ker) ∧ Function.Injective (fun q : p.ker => ι q.val) ∧
      (∀ g : φ.ker, r g.val = 1 ↔ ∃ q : p.ker, ι q.val = g.val) ∧
      Function.Surjective fun g : φ.ker => r g.val := by
  subst hφ
  refine ⟨fun q => q.property, fun q q' h => Subtype.ext (hι h), fun g => ⟨fun h => ?_, ?_⟩,
    fun x => ?_⟩
  · obtain ⟨q, hq⟩ : g.val ∈ ι.range := hιr ▸ h
    exact ⟨⟨q, by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hq]; exact g.property⟩, hq⟩
  · rintro ⟨q, hq⟩
    rw [← hq]
    exact (hιr ▸ (⟨q.val, rfl⟩ : ι q.val ∈ ι.range) : ι q.val ∈ r.ker)
  · obtain ⟨g, rfl⟩ := hr x
    obtain ⟨e, he⟩ := hp (φ g)
    have h1 : r (ι e) = 1 := (hιr ▸ (⟨e, rfl⟩ : ι e ∈ ι.range) : ι e ∈ r.ker)
    refine ⟨⟨g * (ι e)⁻¹, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, ← he]
      exact mul_inv_cancel _
    · change r (g * (ι e)⁻¹) = r g
      rw [map_mul, map_inv, h1, inv_one, mul_one]

end Grothendieck.Folder146
