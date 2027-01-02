/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.RepresentationTheory.Folder10Koszul
public import Grothendieck.RepresentationTheory.Folder10Points
import Grothendieck.Attr

/-!
# Folder 10, page 125: the symmetry data of a tensor law

Page 125 (n° 12): `𝒞` has an exact faithful `k`-linear functor `F` to `Modf(k)`, so it is the
category of finite comodules over a coalgebra `A` (`U = A*`), and a `⊗` compatible with `F`, a
multiplication `m : A ⊗ A → A` (`Folder10TensorLaws`). « On se propose de déterminer toutes les
données de symétrie ψ pour ⊗ (pas seulement celles compatibles avec le foncteur F …) » : they
correspond to the elements `σ ∈ (U ⊗̂ U)* = (A ⊗ A)*` satisfying (1), with `F(ψ) = τ ∘ σ`
(`Koszul.twist`). Here `U ⊗̂ U = (A ⊗ A)*` with its convolution product, which is the composition
of operators on the `F(X) ⊗ F(Y)` (`act_rid_act`), and `x ↦ x'` is `σ ↦ σ ∘ τ` (`flip`).

* `natFlipEquiv`: the natural families `ψ_{X,Y} : F(X) ⊗ F(Y) → F(Y) ⊗ F(X)` are the
  `σ ∈ (A ⊗ A)*`, by `ψ = τ ∘ σ` (the reconstruction lemma `natMap₂Equiv` with `R = k`).
* `twist_invol_iff` (condition (1), first half): `ψ_{Y,X} ψ_{X,Y} = id` iff `σ'σ = 1`;
  `mul_flip_eq_one`: then `σσ' = 1` (« on aura aussi σσ' = 1 »), because `x ↦ x'` is a ring
  automorphism of `(A ⊗ A)*`; so `σ` is invertible with inverse `σ'` (`isUnit_of_flip_mul`).
  The second half of (1), `σ Δ(u) σ⁻¹ = Δ(u)'`, is `Koszul.twist_hom_iff`.
* `symmetryEquiv`: the commutativity constraints of the tensor law (natural isomorphisms
  `ψ_{X,Y} : X ⊗ Y → Y ⊗ X` of `𝒞` with `ψ_{Y,X} ψ_{X,Y} = id`) are the `σ` satisfying (1).
* `twist_unit_iff` (condition (2)): `ψ` is compatible with a unit object `k e` (`e` group-like,
  `Points.unitObj`) iff `(id ⊗ ε)(σ) = (ε ⊗ id)(σ) = 1`, i.e. `σ(a ⊗ e) = σ(e ⊗ a) = ε(a)`.
  The page then writes « i.e. ε ∈ 1 + U⁺ ⊗̂ U⁺ », a slip for `σ` (errata); that reformulation is not
  formalised.
* `hexagon_iff` (condition (3)): `ψ` satisfies the hexagon
  `ψ_{X, Y ⊗ Z} = (id_Y ⊗ ψ_{X,Z}) ∘ (ψ_{X,Y} ⊗ id_Z)` (associativity constraints those of the
  vector spaces, `A` associative) iff `(id ⊗ Δ)(σ) = σ¹³σ¹²` in `(A ⊗ A ⊗ A)*`. The page writes
  `σ¹²σ¹³` and warns « je n'ai pas écrit le calcul et ne garantis pas la forme exacte de la
  relation de l'hexagone ». With `F(ψ) = τ ∘ σ` and the product of `U` the composition of
  operators, `ψ_{X,Y} ⊗ id` acts first, by `σ¹²`, so the product is `σ¹³σ¹²`, as issue #353
  and the modernised reading write. The page's order is the same relation in the opposite ring
  `U^op` (operators composed from left to right, `U` acting on the right, as on p. 126 « module à
  droite sur U »): `hexagon_iff_op`.

## Not formalised

The other hexagon `(Δ ⊗ id)(σ) = σ¹³σ²³` (the page has struck it), which follows from the first
and `σ'σ = 1`; the topological algebra `U ⊗̂ U` itself (we work on `(A ⊗ A)*`).

## References

* A. Grothendieck, cote 10, pp. 125–126; modernised reading `transcripts/10/10.modern.tex`
* V. G. Drinfeld, *Quantum groups*, ICM 1986 (triangular structures)
-/

@[expose] public section

namespace Grothendieck.Folder10.Symmetries

open TensorProduct Coalgebra WithConv Grothendieck.Folder10.Reconstruction
open Grothendieck.Folder10.Reconstruction.FinComod Grothendieck.Folder10.TensorLaws
open Grothendieck.Folder10.Functors Grothendieck.Folder10.Koszul Grothendieck.Folder10.Points

universe u v

variable {k : Type v} [Field k] {A : Type u} [AddCommGroup A] [Module k A] [Coalgebra k A]

/-! ### The symmetry `x ↦ x'` of `(A ⊗ A)*` -/

/-- The flip `τ : A ⊗ A → A ⊗ A` as a map of coalgebras. -/
noncomputable def flipC : A ⊗[k] A →ₗc[k] A ⊗[k] A where
  toLinearMap := (TensorProduct.comm k A A).toLinearMap
  counit_comp := TensorProduct.ext' fun a b => by simp [mul_comm]
  map_comp_comul := TensorProduct.ext' fun a b => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
      TensorProduct.comul_tmul]
    generalize comul (R := k) a = p
    generalize comul (R := k) b = q
    induction p using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction q using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp
      | add s t hs ht =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hs, ht]
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hs, ht]

/-- `σ' = σ ∘ τ`, the image of `σ` by the symmetry `x ↦ x'` of `U ⊗̂ U`. -/
def flip (σ : A ⊗[k] A →ₗ[k] k) : A ⊗[k] A →ₗ[k] k :=
  σ ∘ₗ (TensorProduct.comm k A A).toLinearMap

omit [Coalgebra k A] in
@[simp]
lemma flip_tmul (σ : A ⊗[k] A →ₗ[k] k) (a b : A) : flip σ (a ⊗ₜ b) = σ (b ⊗ₜ a) := rfl

omit [Coalgebra k A] in
lemma flip_flip (σ : A ⊗[k] A →ₗ[k] k) : flip (flip σ) = σ :=
  TensorProduct.ext' fun _ _ => rfl

/-- `x ↦ x'` is a ring automorphism of `(A ⊗ A)*`: it is the precomposition by the coalgebra map
`τ`. -/
lemma convPrecomp_flipC (σ : A ⊗[k] A →ₗ[k] k) :
    (flipC (k := k) (A := A)).convPrecomp (A := k) (toConv σ) = toConv (flip σ) := rfl

/-- Page 125: if `σ'σ = 1` then also `σσ' = 1` (« on aura aussi σσ' = 1 »): apply the ring
automorphism `x ↦ x'`. -/
@[montpellier "10, 125"]
theorem mul_flip_eq_one {σ : A ⊗[k] A →ₗ[k] k} (h : toConv (flip σ) * toConv σ = 1) :
    toConv σ * toConv (flip σ) = 1 := by
  have := congrArg ((flipC (k := k) (A := A)).convPrecomp (A := k)) h
  rwa [map_mul, map_one, convPrecomp_flipC, convPrecomp_flipC, flip_flip] at this

/-- `σ` is invertible, with inverse `σ'`, as soon as `σ'σ = 1`. -/
lemma isUnit_of_flip_mul {σ : A ⊗[k] A →ₗ[k] k} (h : toConv (flip σ) * toConv σ = 1) :
    IsUnit (toConv σ) :=
  ⟨⟨toConv σ, toConv (flip σ), mul_flip_eq_one h, h⟩, rfl⟩

/-! ### Actions on `F(X) ⊗ F(Y)`, typed on `F(X) ⊗ F(Y)` -/

lemma rid_k_eq : (TensorProduct.rid k k).toLinearMap = LinearMap.mul' k k :=
  TensorProduct.ext' fun a b => by simp [mul_comm]

/-- The action of `s : A ⊗ A → R` on `F(X) ⊗ F(Y)`. -/
noncomputable def actB {R : Type*} [AddCommGroup R] [Module k R] (s : A ⊗[k] A →ₗ[k] R)
    (X Y : FinComod k A) : X.V ⊗[k] Y.V →ₗ[k] (X.V ⊗[k] Y.V) ⊗[k] R :=
  s.lTensor (X.V ⊗[k] Y.V) ∘ₗ rhoXY X Y

lemma rhoXY_tmul (X Y : FinComod k A) (x : X.V) (y : Y.V) :
    rhoXY X Y (x ⊗ₜ y) = TensorProduct.tensorTensorTensorComm k X.V A Y.V A (X.ρ x ⊗ₜ Y.ρ y) :=
  rfl

lemma twist_eq (σ : A ⊗[k] A →ₗ[k] k) (X Y : FinComod k A) (t : X.V ⊗[k] Y.V) :
    twist σ X Y t =
      TensorProduct.comm k X.V Y.V (TensorProduct.rid k (X.V ⊗[k] Y.V) (actB σ X Y t)) :=
  rfl

lemma twistAct_eq (σ : A ⊗[k] A →ₗ[k] k) (X Y : FinComod k A) (t : X.V ⊗[k] Y.V) :
    twistAct σ X Y t = TensorProduct.rid k (X.V ⊗[k] Y.V) (actB σ X Y t) :=
  rfl

lemma rid_rTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (t : V ⊗[k] k) :
    TensorProduct.rid k W (f.rTensor k t) = f (TensorProduct.rid k V t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v c => simp
  | add s t hs ht => simp only [map_add, hs, ht]

lemma comm_map {V W V' W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W'] (f : V →ₗ[k] V')
    (g : W →ₗ[k] W') (t : V ⊗[k] W) :
    TensorProduct.comm k V' W' (TensorProduct.map f g t) =
      TensorProduct.map g f (TensorProduct.comm k V W t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp
  | add s t hs ht => simp only [map_add, hs, ht]

lemma actB_natural {R : Type*} [AddCommGroup R] [Module k R] (s : A ⊗[k] A →ₗ[k] R)
    {X X' Y Y' : FinComod k A} (f : X ⟶ X') (g : Y ⟶ Y') (t : X.V ⊗[k] Y.V) :
    actB s X' Y' (TensorProduct.map f.f g.f t) =
      (TensorProduct.map f.f g.f).rTensor R (actB s X Y t) :=
  act_natural s (boxMap f g) t

lemma actB_actB (f g : A ⊗[k] A →ₗ[k] k) (X Y : FinComod k A) (t : X.V ⊗[k] Y.V) :
    TensorProduct.rid k (X.V ⊗[k] Y.V)
        (actB g X Y (TensorProduct.rid k (X.V ⊗[k] Y.V) (actB f X Y t))) =
      TensorProduct.rid k (X.V ⊗[k] Y.V) (actB (toConv g * toConv f).ofConv X Y t) := by
  have h := act_rid_act (box X Y) f g t
  rw [rid_k_eq] at h
  exact congrArg (TensorProduct.rid k (X.V ⊗[k] Y.V)) h

lemma actB_counit (X Y : FinComod k A) (t : X.V ⊗[k] Y.V) :
    TensorProduct.rid k (X.V ⊗[k] Y.V) (actB Coalgebra.counit X Y t) = t := by
  have h : actB Coalgebra.counit X Y t = t ⊗ₜ[k] (1 : k) := (box X Y).counit t
  rw [h, TensorProduct.rid_tmul, one_smul]

lemma twist_natural (σ : A ⊗[k] A →ₗ[k] k) {X X' Y Y' : FinComod k A} (f : X ⟶ X') (g : Y ⟶ Y')
    (t : X.V ⊗[k] Y.V) :
    twist σ X' Y' (TensorProduct.map f.f g.f t) = TensorProduct.map g.f f.f (twist σ X Y t) := by
  rw [twist_eq, twist_eq, actB_natural, rid_rTensor, comm_map]

/-! ### Natural families of flips -/

variable (k A) in
/-- A family of linear maps `ψ_{X,Y} : F(X) ⊗ F(Y) → F(Y) ⊗ F(X)`, natural in `X` and `Y`. -/
@[ext]
structure NatFlip where
  /-- The component at `(X, Y)`. -/
  ψ : ∀ X Y : FinComod k A, X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V
  natural : ∀ {X X' Y Y' : FinComod k A} (f : X ⟶ X') (g : Y ⟶ Y') (t : X.V ⊗[k] Y.V),
    ψ X' Y' (TensorProduct.map f.f g.f t) = TensorProduct.map g.f f.f (ψ X Y t)

namespace NatFlip

/-- `τ ∘ ψ` as a natural map `F(X) ⊗ F(Y) → F(X) ⊗ F(Y) ⊗ k`. -/
noncomputable def toNatMap₂ (Ψ : NatFlip k A) : NatMap₂ k A k where
  η X Y := (TensorProduct.rid k (X.V ⊗[k] Y.V)).symm.toLinearMap ∘ₗ
    (TensorProduct.comm k Y.V X.V).toLinearMap ∘ₗ Ψ.ψ X Y
  natural f g t := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Ψ.natural, comm_map,
      TensorProduct.rid_symm_apply, LinearMap.rTensor_tmul]

/-- The element `σ ∈ (A ⊗ A)*` of a natural family of flips. -/
noncomputable def sigma (Ψ : NatFlip k A) : A ⊗[k] A →ₗ[k] k := Ψ.toNatMap₂.toLin

/-- The natural family `τ ∘ σ`. -/
noncomputable def ofLin (σ : A ⊗[k] A →ₗ[k] k) : NatFlip k A where
  ψ := twist σ
  natural f g t := twist_natural σ f g t

lemma ψ_eq (Ψ : NatFlip k A) (X Y : FinComod k A) : Ψ.ψ X Y = twist Ψ.sigma X Y := by
  refine LinearMap.ext fun t => ?_
  have ht : (TensorProduct.rid k (X.V ⊗[k] Y.V)).symm (TensorProduct.comm k Y.V X.V
      (Ψ.ψ X Y t)) = actB Ψ.sigma X Y t :=
    LinearMap.congr_fun (congrArg (fun η : NatMap₂ k A k => η.η X Y) Ψ.toNatMap₂.eq_ofLin) t
  rw [twist_eq, ← ht, LinearEquiv.apply_symm_apply, TensorProduct.comm_comm]

lemma sigma_ofLin (σ : A ⊗[k] A →ₗ[k] k) : (ofLin σ).sigma = σ := by
  have h : (ofLin σ).toNatMap₂ = NatMap₂.ofLin σ := by
    refine NatMap₂.ext (funext fun X => funext fun Y => LinearMap.ext fun t => ?_)
    change (TensorProduct.rid k (X.V ⊗[k] Y.V)).symm (TensorProduct.comm k Y.V X.V
      (twist σ X Y t)) = actB σ X Y t
    rw [twist_eq, TensorProduct.comm_comm, LinearEquiv.symm_apply_apply]
  rw [sigma, h, NatMap₂.toLin_ofLin]

end NatFlip

/-- Page 125, (0): the natural families of maps `ψ_{X,Y} : F(X) ⊗ F(Y) → F(Y) ⊗ F(X)` — « toutes
les données de symétrie ψ », not only those compatible with the symmetry of `Modf(k)` — are the
elements `σ ∈ (U ⊗̂ U)* = (A ⊗ A)*`, by `ψ = τ ∘ σ`. -/
@[montpellier "10, 125"]
noncomputable def natFlipEquiv : NatFlip k A ≃ (A ⊗[k] A →ₗ[k] k) where
  toFun Ψ := Ψ.sigma
  invFun := NatFlip.ofLin
  left_inv Ψ := NatFlip.ext (funext fun X => funext fun Y => (Ψ.ψ_eq X Y).symm)
  right_inv := NatFlip.sigma_ofLin

/-! ### Involutivity -/

lemma act_eq_act_iff₁ {R : Type*} [AddCommGroup R] [Module k R] (f g : A →ₗ[k] R) :
    (∀ X : FinComod k A, X.act f = X.act g) ↔ f = g := by
  refine ⟨fun h => ?_, fun h _ => h ▸ rfl⟩
  rw [← NatMap.toLin_ofLin f, ← NatMap.toLin_ofLin g]
  exact congrArg NatMap.toLin (NatMap.ext (funext fun X => h X))

lemma act_counit (X : FinComod k A) (x : X.V) :
    TensorProduct.rid k X.V (X.act (Coalgebra.counit (R := k)) x) = x := by
  change TensorProduct.rid k X.V (counit.lTensor X.V (X.ρ x)) = x
  rw [X.counit, TensorProduct.rid_tmul, one_smul]

/-- `rid ∘ act s = id` on every comodule iff `s` is the counit (the unit `1` of `U`). -/
lemma act_eq_id_iff (s : A →ₗ[k] k) :
    (∀ X : FinComod k A, ∀ x, TensorProduct.rid k X.V (X.act s x) = x) ↔
      s = Coalgebra.counit := by
  rw [← act_eq_act_iff₁]
  refine forall_congr' fun X => ⟨fun h => LinearMap.ext fun x => ?_, fun h x => ?_⟩
  · apply (TensorProduct.rid k X.V).injective
    rw [h, act_counit]
  · rw [h, act_counit]

/-- The same for `s ∈ (A ⊗ A)*` acting on the `F(X) ⊗ F(Y)`. -/
lemma actB_eq_id_iff (s : A ⊗[k] A →ₗ[k] k) :
    (∀ X Y : FinComod k A, ∀ t, TensorProduct.rid k (X.V ⊗[k] Y.V) (actB s X Y t) = t) ↔
      s = Coalgebra.counit := by
  rw [← FunctorOver.act_eq_act_iff]
  refine forall_congr' fun X => forall_congr' fun Y =>
    ⟨fun h => LinearMap.ext fun t => ?_, fun h t => ?_⟩
  · exact (TensorProduct.rid k (X.V ⊗[k] Y.V)).injective
      ((h t).trans (actB_counit X Y t).symm)
  · have h' : actB s X Y t = actB Coalgebra.counit X Y t :=
      LinearMap.congr_fun h t
    rw [h', actB_counit]

lemma conv_eq_one_iff {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (x : WithConv (C →ₗ[k] k)) : x = 1 ↔ x.ofConv = Coalgebra.counit := by
  have hone : (1 : WithConv (C →ₗ[k] k)).ofConv = Coalgebra.counit :=
    LinearMap.ext fun c => by simp
  exact ⟨fun h => by rw [h, hone], fun h => WithConv.ext (h.trans hone.symm)⟩

lemma twistAct_comm (σ : A ⊗[k] A →ₗ[k] k) (X Y : FinComod k A) (w : X.V ⊗[k] Y.V) :
    twistAct σ Y X (TensorProduct.comm k X.V Y.V w) =
      TensorProduct.comm k X.V Y.V (twistAct (flip σ) X Y w) := by
  have h : rhoXY Y X (TensorProduct.comm k X.V Y.V w) =
      TensorProduct.map (TensorProduct.comm k X.V Y.V).toLinearMap
        (TensorProduct.comm k A A).toLinearMap (rhoXY X Y w) := box_ρ_comm X Y w
  rw [twistAct_eq, twistAct_eq, actB, actB, LinearMap.comp_apply, LinearMap.comp_apply, h,
    lTensor_map_comm, rid_rTensor]
  rfl

/-- Page 125, the first condition of (1): `ψ_{Y,X} ψ_{X,Y} = id` for all `X`, `Y` iff
`σ'σ = 1` in `(U ⊗̂ U)*`. -/
@[montpellier "10, 125"]
theorem twist_invol_iff (σ : A ⊗[k] A →ₗ[k] k) :
    (∀ X Y : FinComod k A, ∀ t, twist σ Y X (twist σ X Y t) = t) ↔
      toConv (flip σ) * toConv σ = 1 := by
  have key : ∀ X Y : FinComod k A, ∀ t, twist σ Y X (twist σ X Y t) =
      TensorProduct.rid k (X.V ⊗[k] Y.V) (actB (toConv (flip σ) * toConv σ).ofConv X Y t) := by
    intro X Y t
    rw [twist, LinearMap.comp_apply, twist, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, twistAct_comm, TensorProduct.comm_comm, twistAct_eq, twistAct_eq,
      actB_actB]
  rw [conv_eq_one_iff, ← actB_eq_id_iff]
  exact forall_congr' fun X => forall_congr' fun Y => forall_congr' fun t => by rw [key]

/-! ### Commutativity constraints -/

variable (L : TensorLaw k A)

/-- A commutativity constraint for the tensor law `L` (« donnée de symétrie ψ pour ⊗ »): natural
morphisms `ψ_{X,Y} : X ⊗ Y → Y ⊗ X` of `𝒞` with `ψ_{Y,X} ψ_{X,Y} = id`, not required to be the
flip of `F(X) ⊗ F(Y)`. -/
@[ext]
structure Symmetry extends NatFlip k A where
  /-- Each `ψ_{X,Y}` is a morphism `X ⊗ Y → Y ⊗ X` of `𝒞`. -/
  hom : ∀ X Y t, (L.obj Y X).ρ (ψ X Y t) = (ψ X Y).rTensor A ((L.obj X Y).ρ t)
  /-- `ψ_{Y,X} ψ_{X,Y} = id`. -/
  invol : ∀ X Y t, ψ Y X (ψ X Y t) = t

/-- The elements `σ ∈ (U ⊗̂ U)*` satisfying the conditions (1) of p. 125: `σ'σ = 1` and
`σ Δ(u) = Δ(u)' σ` for all `u ∈ U`. -/
@[ext]
structure SymData where
  /-- The element `σ ∈ (A ⊗ A)*`. -/
  σ : A ⊗[k] A →ₗ[k] k
  /-- `σ'σ = 1`. -/
  flip_mul : toConv (flip σ) * toConv σ = 1
  /-- `σ Δ(u) = Δ(u)' σ`. -/
  conj : ∀ u : A →ₗ[k] k, toConv σ * diag L u = diag' L u * toConv σ

/-- Page 125, (1) as written: `σ Δ(u) σ⁻¹ = Δ(u)'`, with `σ⁻¹ = σ'`. -/
@[montpellier "10, 125"]
theorem SymData.conj_inv {L : TensorLaw k A} (D : SymData L) (u : A →ₗ[k] k) :
    toConv D.σ * diag L u * toConv (flip D.σ) = diag' L u := by
  rw [D.conj, mul_assoc, mul_flip_eq_one D.flip_mul, mul_one]

/-- Page 125: the commutativity constraints of a tensor law compatible with `F` are the
`σ ∈ (U ⊗̂ U)*` with `σ'σ = 1` and `σ Δ(u) σ⁻¹ = Δ(u)'`, by `F(ψ) = τ ∘ σ`. -/
@[montpellier "10, 125"]
noncomputable def symmetryEquiv : Symmetry L ≃ SymData L where
  toFun S := ⟨S.sigma,
    (twist_invol_iff S.sigma).mp fun X Y t => by
      rw [← S.ψ_eq, ← S.ψ_eq]
      exact S.invol X Y t,
    (twist_hom_iff L S.sigma).mp fun X Y t => by
      rw [← S.ψ_eq]
      exact S.hom X Y t⟩
  invFun D := ⟨NatFlip.ofLin D.σ, (twist_hom_iff L D.σ).mpr D.conj,
    (twist_invol_iff D.σ).mpr D.flip_mul⟩
  left_inv S := Symmetry.ext (funext fun X => funext fun Y => (S.ψ_eq X Y).symm)
  right_inv D := SymData.ext (NatFlip.sigma_ofLin D.σ)

/-! ### The unit -/

section Unit

variable {e : A} (he : comul (R := k) e = e ⊗ₜ e)

/-- The vector `e` of the unit object `k e`. -/
def unitVec : (unitObj e he).V := ⟨e, Submodule.mem_span_singleton_self e⟩

/-- The counit on the unit object. -/
def unitCounit : (unitObj e he).V →ₗ[k] k := εW (k ∙ e)

variable {he} in
lemma unitCounit_unitVec (he' : counit (R := k) e = 1) : unitCounit he (unitVec he) = 1 := he'

/-- `(id ⊗ ε_U)(σ) ∈ U`: `a ↦ σ(a ⊗ e)`. -/
def sigmaR (σ : A ⊗[k] A →ₗ[k] k) (e : A) : A →ₗ[k] k := σ ∘ₗ (TensorProduct.mk k A A).flip e

/-- `(ε_U ⊗ id)(σ) ∈ U`: `a ↦ σ(e ⊗ a)`. -/
def sigmaL (σ : A ⊗[k] A →ₗ[k] k) (e : A) : A →ₗ[k] k := σ ∘ₗ TensorProduct.mk k A A e

lemma twistAct_unit_right (σ : A ⊗[k] A →ₗ[k] k) (X : FinComod k A) (x : X.V) :
    twistAct σ X (unitObj e he) (x ⊗ₜ unitVec he) =
      TensorProduct.rid k X.V (X.act (sigmaR σ e) x) ⊗ₜ unitVec he := by
  have hu : (unitObj e he).ρ (unitVec he) = unitVec he ⊗ₜ e := unitObj_ρ he _
  rw [twistAct_eq, actB, LinearMap.comp_apply, rhoXY_tmul, hu, act, LinearMap.comp_apply]
  generalize X.ρ x = p
  induction p using TensorProduct.inductionOn with
  | tmul v a => simp [sigmaR, TensorProduct.smul_tmul']
  | add s t hs ht =>
    simp only [map_add, TensorProduct.add_tmul] at hs ht ⊢
    rw [hs, ht]

lemma twistAct_unit_left (σ : A ⊗[k] A →ₗ[k] k) (X : FinComod k A) (x : X.V) :
    twistAct σ (unitObj e he) X (unitVec he ⊗ₜ x) =
      unitVec he ⊗ₜ TensorProduct.rid k X.V (X.act (sigmaL σ e) x) := by
  have hu : (unitObj e he).ρ (unitVec he) = unitVec he ⊗ₜ e := unitObj_ρ he _
  rw [twistAct_eq, actB, LinearMap.comp_apply, rhoXY_tmul, hu, act, LinearMap.comp_apply]
  generalize X.ρ x = p
  induction p using TensorProduct.inductionOn with
  | tmul v a => simp [sigmaL, TensorProduct.smul_tmul']
  | add s t hs ht =>
    simp only [map_add, TensorProduct.tmul_add] at hs ht ⊢
    rw [hs, ht]

variable {he} in
lemma unitVec_tmul_injective (he' : counit (R := k) e = 1) {V : Type*} [AddCommGroup V]
    [Module k V] : Function.Injective (fun y : V => unitVec he ⊗ₜ[k] y) := by
  intro y y' h
  have h2 := congrArg (fun t => TensorProduct.lid k V ((unitCounit he).rTensor V t)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, unitCounit_unitVec he',
    one_smul] at h2
  exact h2

variable {he} in
lemma tmul_unitVec_injective (he' : counit (R := k) e = 1) {V : Type*} [AddCommGroup V]
    [Module k V] : Function.Injective (fun y : V => y ⊗ₜ[k] unitVec he) := by
  intro y y' h
  refine unitVec_tmul_injective (he := he) he' ?_
  have := congrArg (TensorProduct.comm k V (unitObj e he).V) h
  simpa using this

/-- Page 125, (2): the symmetry `τ ∘ σ` is compatible with the unit object `k e` (`e` the unit of
`A`, group-like), `ψ_{X,1}(x ⊗ e) = e ⊗ x` and `ψ_{1,X}(e ⊗ x) = x ⊗ e`, iff
`(id ⊗ ε)(σ) = (ε ⊗ id)(σ) = 1`, i.e. `σ(a ⊗ e) = σ(e ⊗ a) = ε(a)`. -/
@[montpellier "10, 125"]
theorem twist_unit_iff (he' : counit (R := k) e = 1) (σ : A ⊗[k] A →ₗ[k] k) :
    ((∀ X : FinComod k A, ∀ x : X.V,
        twist σ X (unitObj e he) (x ⊗ₜ unitVec he) = unitVec he ⊗ₜ x) ∧
      (∀ X : FinComod k A, ∀ x : X.V,
        twist σ (unitObj e he) X (unitVec he ⊗ₜ x) = x ⊗ₜ unitVec he)) ↔
      (∀ a, σ (a ⊗ₜ e) = Coalgebra.counit (R := k) a) ∧
        (∀ a, σ (e ⊗ₜ a) = Coalgebra.counit (R := k) a) := by
  have hR : (∀ X : FinComod k A, ∀ x : X.V,
      twist σ X (unitObj e he) (x ⊗ₜ unitVec he) = unitVec he ⊗ₜ x) ↔
      ∀ a, σ (a ⊗ₜ e) = Coalgebra.counit (R := k) a := by
    have : (∀ a, σ (a ⊗ₜ e) = Coalgebra.counit (R := k) a) ↔
        sigmaR σ e = Coalgebra.counit :=
      ⟨fun h => LinearMap.ext h, fun h a => LinearMap.congr_fun h a⟩
    rw [this, ← act_eq_id_iff]
    refine forall_congr' fun X => forall_congr' fun x => ?_
    rw [twist, LinearMap.comp_apply, twistAct_unit_right, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul]
    exact (unitVec_tmul_injective he').eq_iff
  have hL : (∀ X : FinComod k A, ∀ x : X.V,
      twist σ (unitObj e he) X (unitVec he ⊗ₜ x) = x ⊗ₜ unitVec he) ↔
      ∀ a, σ (e ⊗ₜ a) = Coalgebra.counit (R := k) a := by
    have : (∀ a, σ (e ⊗ₜ a) = Coalgebra.counit (R := k) a) ↔
        sigmaL σ e = Coalgebra.counit :=
      ⟨fun h => LinearMap.ext h, fun h a => LinearMap.congr_fun h a⟩
    rw [this, ← act_eq_id_iff]
    refine forall_congr' fun X => forall_congr' fun x => ?_
    rw [twist, LinearMap.comp_apply, twistAct_unit_left, LinearEquiv.coe_toLinearMap,
      TensorProduct.comm_tmul]
    exact (tmul_unitVec_injective he').eq_iff
  rw [hR, hL]

end Unit

/-! ### The hexagon -/

section Hexagon

/-- `σ¹²`: `a ⊗ b ⊗ c ↦ σ(a ⊗ b) ε(c)`, the image of `σ` by `x ⊗ y ↦ x ⊗ y ⊗ 1`. -/
noncomputable def sigma12 (σ : A ⊗[k] A →ₗ[k] k) : A ⊗[k] (A ⊗[k] A) →ₗ[k] k :=
  σ ∘ₗ TensorProduct.map LinearMap.id
    ((TensorProduct.rid k A).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).lTensor A)

/-- `σ¹³`: `a ⊗ b ⊗ c ↦ ε(b) σ(a ⊗ c)`, the image of `σ` by `x ⊗ y ↦ x ⊗ 1 ⊗ y`. -/
noncomputable def sigma13 (σ : A ⊗[k] A →ₗ[k] k) : A ⊗[k] (A ⊗[k] A) →ₗ[k] k :=
  σ ∘ₗ TensorProduct.map LinearMap.id
    ((TensorProduct.lid k A).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := A)).rTensor A)

/-- `(id ⊗ Δ)(σ)`: `a ⊗ b ⊗ c ↦ σ(a ⊗ m(b ⊗ c))`. -/
def idDelta (m : A ⊗[k] A →ₗ[k] A) (σ : A ⊗[k] A →ₗ[k] k) : A ⊗[k] (A ⊗[k] A) →ₗ[k] k :=
  σ ∘ₗ TensorProduct.map LinearMap.id m

omit [Coalgebra k A] in
@[simp]
lemma idDelta_tmul (m : A ⊗[k] A →ₗ[k] A) (σ : A ⊗[k] A →ₗ[k] k) (a b c : A) :
    idDelta m σ (a ⊗ₜ (b ⊗ₜ c)) = σ (a ⊗ₜ m (b ⊗ₜ c)) := rfl

@[simp]
lemma sigma12_tmul (σ : A ⊗[k] A →ₗ[k] k) (a b c : A) :
    sigma12 σ (a ⊗ₜ (b ⊗ₜ c)) = σ (a ⊗ₜ b) * Coalgebra.counit (R := k) c := by
  simp [sigma12, mul_comm]

@[simp]
lemma sigma13_tmul (σ : A ⊗[k] A →ₗ[k] k) (a b c : A) :
    sigma13 σ (a ⊗ₜ (b ⊗ₜ c)) = Coalgebra.counit (R := k) b * σ (a ⊗ₜ c) := by
  simp [sigma13]

/-- The coaction of `X ⊗ Y ⊗ Z` over `A ⊗ A ⊗ A`, typed on `F(X) ⊗ F(Y) ⊗ F(Z)`. -/
noncomputable def rho3 (X Y Z : FinComod k A) :
    X.V ⊗[k] (Y.V ⊗[k] Z.V) →ₗ[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V)) ⊗[k] (A ⊗[k] (A ⊗[k] A)) :=
  (box X (box Y Z)).ρ

lemma rho3_tmul (X Y Z : FinComod k A) (x : X.V) (y : Y.V) (z : Z.V) :
    rho3 X Y Z (x ⊗ₜ (y ⊗ₜ z)) =
      TensorProduct.tensorTensorTensorComm k X.V A (Y.V ⊗[k] Z.V) (A ⊗[k] A)
        (X.ρ x ⊗ₜ TensorProduct.tensorTensorTensorComm k Y.V A Z.V A (Y.ρ y ⊗ₜ Z.ρ z)) :=
  rfl

/-- The action of `T ∈ (A ⊗ A ⊗ A)*` on `F(X) ⊗ F(Y) ⊗ F(Z)`. -/
noncomputable def act3 (T : A ⊗[k] (A ⊗[k] A) →ₗ[k] k) (X Y Z : FinComod k A) :
    X.V ⊗[k] (Y.V ⊗[k] Z.V) →ₗ[k] X.V ⊗[k] (Y.V ⊗[k] Z.V) :=
  (TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))).toLinearMap ∘ₗ
    T.lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V)) ∘ₗ rho3 X Y Z

lemma act3_apply (T : A ⊗[k] (A ⊗[k] A) →ₗ[k] k) (X Y Z : FinComod k A)
    (w : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    act3 T X Y Z w = TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))
      (T.lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V)) (rho3 X Y Z w)) := rfl

lemma act3_act3 (S T : A ⊗[k] (A ⊗[k] A) →ₗ[k] k) (X Y Z : FinComod k A)
    (w : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    act3 T X Y Z (act3 S X Y Z w) = act3 (toConv T * toConv S).ofConv X Y Z w := by
  have h := act_rid_act (box X (box Y Z)) S T w
  rw [rid_k_eq] at h
  exact congrArg (TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))) h

lemma act_eq_act_iff₃ (f g : A ⊗[k] (A ⊗[k] A) →ₗ[k] k) :
    (∀ X Y Z : FinComod k A, act3 f X Y Z = act3 g X Y Z) ↔ f = g := by
  refine ⟨fun h => ?_, fun h _ _ _ => h ▸ rfl⟩
  have hact : ∀ (X Y Z : FinComod k A) (w : (box X (box Y Z)).V),
      (box X (box Y Z)).act f w = (box X (box Y Z)).act g w := fun X Y Z w => by
    have h1 : TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))
        (f.lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V)) (rho3 X Y Z w)) =
        TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))
          (g.lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V)) (rho3 X Y Z w)) :=
      LinearMap.congr_fun (h X Y Z) w
    exact (TensorProduct.rid k _).injective h1
  refine TensorProduct.ext_threefold' fun a b c => ?_
  obtain ⟨X, φ, x, rfl⟩ := exists_coef_eq (k := k) a
  obtain ⟨Y, ψ, y, rfl⟩ := exists_coef_eq (k := k) b
  obtain ⟨Z, χ, z, rfl⟩ := exists_coef_eq (k := k) c
  rw [← coef_box Y Z ψ χ y z, ← coef_box X (box Y Z) φ (pair ψ χ) x (y ⊗ₜ z)]
  have ef := eval_act (box X (box Y Z)) f (pair φ (pair ψ χ)) (x ⊗ₜ (y ⊗ₜ z))
  have eg := eval_act (box X (box Y Z)) g (pair φ (pair ψ χ)) (x ⊗ₜ (y ⊗ₜ z))
  exact ef.symm.trans ((congrArg (fun w => TensorProduct.lid k k ((pair φ (pair ψ χ)).rTensor k w))
    (hact X Y Z (x ⊗ₜ (y ⊗ₜ z)))).trans eg)

/-- `ψ_{X, Y ⊗ Z}` acts on `F(X) ⊗ F(Y) ⊗ F(Z)` by `(id ⊗ Δ)(σ)` (before the flip). -/
lemma twistAct_obj (σ : A ⊗[k] A →ₗ[k] k) (X Y Z : FinComod k A)
    (s : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    twistAct σ X (L.obj Y Z) s = act3 (idDelta L.toNatMap₂.toLin σ) X Y Z s := by
  let F : X.V ⊗[k] (Y.V ⊗[k] Z.V) →ₗ[k] X.V ⊗[k] (Y.V ⊗[k] Z.V) := twistAct σ X (L.obj Y Z)
  have hF : F = act3 (idDelta L.toNatMap₂.toLin σ) X Y Z := TensorProduct.ext' fun x w => by
    have hL : L.ρ Y Z w = L.toNatMap₂.toLin.lTensor (Y.V ⊗[k] Z.V) (rhoXY Y Z w) :=
      LinearMap.congr_fun (L.ρ_eq Y Z) w
    change TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V)) (σ.lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V))
      (TensorProduct.tensorTensorTensorComm k X.V A (Y.V ⊗[k] Z.V) A (X.ρ x ⊗ₜ L.ρ Y Z w))) =
      TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))
        ((idDelta L.toNatMap₂.toLin σ).lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V))
          (TensorProduct.tensorTensorTensorComm k X.V A (Y.V ⊗[k] Z.V) (A ⊗[k] A)
            (X.ρ x ⊗ₜ rhoXY Y Z w)))
    rw [hL]
    generalize X.ρ x = p
    generalize rhoXY Y Z w = q
    induction p using TensorProduct.inductionOn with
    | tmul v a =>
      induction q using TensorProduct.inductionOn with
      | tmul w' b => simp [idDelta]
      | add s t hs ht =>
        simp only [map_add, TensorProduct.tmul_add] at hs ht ⊢
        rw [hs, ht]
    | add s t hs ht =>
      simp only [map_add, TensorProduct.add_tmul] at hs ht ⊢
      rw [hs, ht]
  exact LinearMap.congr_fun hF s

/-- `ψ_{X,Y} ⊗ id_Z` acts on `F(X) ⊗ F(Y) ⊗ F(Z)` by `σ¹²` (before the flip). -/
lemma assoc_rTensor_twistAct (σ : A ⊗[k] A →ₗ[k] k) (X Y Z : FinComod k A)
    (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    TensorProduct.assoc k X.V Y.V Z.V ((twistAct σ X Y).rTensor Z.V t) =
      act3 (sigma12 σ) X Y Z (TensorProduct.assoc k X.V Y.V Z.V t) := by
  have key : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] A) (r : Z.V ⊗[k] A),
      TensorProduct.assoc k X.V Y.V Z.V (TensorProduct.rid k (X.V ⊗[k] Y.V)
        (σ.lTensor (X.V ⊗[k] Y.V)
          (TensorProduct.tensorTensorTensorComm k X.V A Y.V A (p ⊗ₜ q))) ⊗ₜ
          TensorProduct.rid k Z.V (Coalgebra.counit.lTensor Z.V r)) =
      TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))
        ((sigma12 σ).lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V))
          (TensorProduct.tensorTensorTensorComm k X.V A (Y.V ⊗[k] Z.V) (A ⊗[k] A)
            (p ⊗ₜ TensorProduct.tensorTensorTensorComm k Y.V A Z.V A (q ⊗ₜ r)))) := by
    intro p q r
    induction p using TensorProduct.inductionOn with
    | tmul x a =>
      induction q using TensorProduct.inductionOn with
      | tmul y b =>
        induction r using TensorProduct.inductionOn with
        | tmul z c => simp [TensorProduct.smul_tmul', smul_smul, mul_comm]
        | add s t hs ht =>
          simp only [map_add, TensorProduct.tmul_add] at hs ht ⊢
          rw [hs, ht]
      | add s t hs ht =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hs ht ⊢
        rw [hs, ht]
    | add s t hs ht =>
      simp only [map_add, TensorProduct.add_tmul] at hs ht ⊢
      rw [hs, ht]
  have hF : (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap ∘ₗ (twistAct σ X Y).rTensor Z.V =
      act3 (sigma12 σ) X Y Z ∘ₗ (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap :=
    TensorProduct.ext_threefold fun x y z => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
        TensorProduct.assoc_tmul]
      rw [act3_apply, rho3_tmul, twistAct_eq, actB, LinearMap.comp_apply, rhoXY_tmul]
      have hz : z = TensorProduct.rid k Z.V (Coalgebra.counit.lTensor Z.V (Z.ρ z)) := by
        rw [Z.counit, TensorProduct.rid_tmul, one_smul]
      conv_lhs => rw [hz]
      exact key _ _ _
  exact LinearMap.congr_fun hF t

/-- The map `x ⊗ (y ⊗ z) ↦ y ⊗ (x ⊗ z)`. -/
noncomputable def swap12 (X Y Z : FinComod k A) :
    X.V ⊗[k] (Y.V ⊗[k] Z.V) ≃ₗ[k] Y.V ⊗[k] (X.V ⊗[k] Z.V) :=
  ((TensorProduct.assoc k X.V Y.V Z.V).symm.trans
    (LinearEquiv.rTensor Z.V (TensorProduct.comm k X.V Y.V))).trans
      (TensorProduct.assoc k Y.V X.V Z.V)

@[simp]
lemma swap12_tmul (X Y Z : FinComod k A) (x : X.V) (y : Y.V) (z : Z.V) :
    swap12 X Y Z (x ⊗ₜ (y ⊗ₜ z)) = y ⊗ₜ (x ⊗ₜ z) := by
  simp [swap12]

/-- `id_Y ⊗ ψ_{X,Z}` acts by `σ¹³` (before the flip). -/
lemma lTensor_twistAct_swap12 (σ : A ⊗[k] A →ₗ[k] k) (X Y Z : FinComod k A)
    (w : X.V ⊗[k] (Y.V ⊗[k] Z.V)) :
    (twistAct σ X Z).lTensor Y.V (swap12 X Y Z w) =
      swap12 X Y Z (act3 (sigma13 σ) X Y Z w) := by
  have key : ∀ (p : X.V ⊗[k] A) (q : Y.V ⊗[k] A) (r : Z.V ⊗[k] A),
      TensorProduct.rid k Y.V (Coalgebra.counit.lTensor Y.V q) ⊗ₜ
        TensorProduct.rid k (X.V ⊗[k] Z.V) (σ.lTensor (X.V ⊗[k] Z.V)
          (TensorProduct.tensorTensorTensorComm k X.V A Z.V A (p ⊗ₜ r))) =
      swap12 X Y Z (TensorProduct.rid k (X.V ⊗[k] (Y.V ⊗[k] Z.V))
        ((sigma13 σ).lTensor (X.V ⊗[k] (Y.V ⊗[k] Z.V))
          (TensorProduct.tensorTensorTensorComm k X.V A (Y.V ⊗[k] Z.V) (A ⊗[k] A)
            (p ⊗ₜ TensorProduct.tensorTensorTensorComm k Y.V A Z.V A (q ⊗ₜ r))))) := by
    intro p q r
    induction p using TensorProduct.inductionOn with
    | tmul x a =>
      induction q using TensorProduct.inductionOn with
      | tmul y b =>
        induction r using TensorProduct.inductionOn with
        | tmul z c =>
          simp [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
        | add s t hs ht =>
          simp only [map_add, TensorProduct.tmul_add] at hs ht ⊢
          rw [hs, ht]
      | add s t hs ht =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hs ht ⊢
        rw [hs, ht]
    | add s t hs ht =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at hs ht ⊢
      rw [hs, ht]
  have hF : (twistAct σ X Z).lTensor Y.V ∘ₗ (swap12 X Y Z).toLinearMap =
      (swap12 X Y Z).toLinearMap ∘ₗ act3 (sigma13 σ) X Y Z :=
    TensorProduct.ext_threefold' fun x y z => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, swap12_tmul,
        LinearMap.lTensor_tmul]
      rw [act3_apply, rho3_tmul, twistAct_eq, actB, LinearMap.comp_apply, rhoXY_tmul]
      have hy : y = TensorProduct.rid k Y.V (Coalgebra.counit.lTensor Y.V (Y.ρ y)) := by
        rw [Y.counit, TensorProduct.rid_tmul, one_smul]
      conv_lhs => rw [hy]
      exact key _ _ _
  exact LinearMap.congr_fun hF w

/-- The hexagon for `ψ = τ ∘ σ`, with the associativity constraints those of the vector spaces:
`ψ_{X, Y ⊗ Z} = (id_Y ⊗ ψ_{X,Z}) ∘ (ψ_{X,Y} ⊗ id_Z)`. -/
def Hexagon (σ : A ⊗[k] A →ₗ[k] k) : Prop :=
  ∀ (X Y Z : FinComod k A) (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V),
    TensorProduct.assoc k Y.V Z.V X.V
        (twist σ X (L.obj Y Z) (TensorProduct.assoc k X.V Y.V Z.V t)) =
      (twist σ X Z).lTensor Y.V
        (TensorProduct.assoc k Y.V X.V Z.V ((twist σ X Y).rTensor Z.V t))

/-- Page 125, (3): `ψ = τ ∘ σ` satisfies the hexagon iff `(id ⊗ Δ)(σ) = σ¹³σ¹²` in
`(U ⊗̂ U ⊗̂ U)* = (A ⊗ A ⊗ A)*`, the product being the composition of operators on
`F(X) ⊗ F(Y) ⊗ F(Z)`: `ψ_{X,Y} ⊗ id` acts first, by `σ¹²`. The page writes `σ¹²σ¹³` (« je ne
garantis pas la forme exacte de la relation de l'hexagone »); that is the same relation in the
opposite ring, `hexagon_iff_op`. -/
@[montpellier "10, 125"]
theorem hexagon_iff (σ : A ⊗[k] A →ₗ[k] k) :
    Hexagon L σ ↔
      toConv (idDelta L.toCoalgHom.toLinearMap σ) = toConv (sigma13 σ) * toConv (sigma12 σ) := by
  set e₁ := idDelta L.toNatMap₂.toLin σ
  set e₂ := (toConv (sigma13 σ) * toConv (sigma12 σ)).ofConv
  have key : ∀ (X Y Z : FinComod k A) (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V),
      (TensorProduct.assoc k Y.V Z.V X.V
        (twist σ X (L.obj Y Z) (TensorProduct.assoc k X.V Y.V Z.V t)) =
      (twist σ X Z).lTensor Y.V
        (TensorProduct.assoc k Y.V X.V Z.V ((twist σ X Y).rTensor Z.V t))) ↔
      act3 e₁ X Y Z (TensorProduct.assoc k X.V Y.V Z.V t) =
        act3 e₂ X Y Z (TensorProduct.assoc k X.V Y.V Z.V t) := by
    intro X Y Z t
    set s := TensorProduct.assoc k X.V Y.V Z.V t with hs
    have hl : TensorProduct.assoc k Y.V Z.V X.V (twist σ X (L.obj Y Z) s) =
        (TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V
          (swap12 X Y Z (act3 e₁ X Y Z s)) := by
      have h1 : twist σ X (L.obj Y Z) s =
          TensorProduct.comm k X.V (Y.V ⊗[k] Z.V) (twistAct σ X (L.obj Y Z) s) := rfl
      rw [h1, twistAct_obj]
      generalize act3 e₁ X Y Z s = w
      induction w using TensorProduct.inductionOn with
      | tmul x v =>
        induction v using TensorProduct.inductionOn with
        | tmul y z => simp
        | add a b ha hb =>
          simp only [map_add, TensorProduct.tmul_add] at ha hb ⊢
          rw [ha, hb]
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        rw [ha, hb]
    have hr : (twist σ X Z).lTensor Y.V
        (TensorProduct.assoc k Y.V X.V Z.V ((twist σ X Y).rTensor Z.V t)) =
        (TensorProduct.comm k X.V Z.V).toLinearMap.lTensor Y.V
          (swap12 X Y Z (act3 e₂ X Y Z s)) := by
      have e1 : (twistAct σ X Y).rTensor Z.V t =
          (TensorProduct.assoc k X.V Y.V Z.V).symm (act3 (sigma12 σ) X Y Z s) := by
        rw [hs, ← assoc_rTensor_twistAct, LinearEquiv.symm_apply_apply]
      have e2 : (twist σ X Y).rTensor Z.V t = (TensorProduct.comm k X.V Y.V).toLinearMap.rTensor
          Z.V ((twistAct σ X Y).rTensor Z.V t) := by
        rw [← LinearMap.rTensor_comp_apply]
        rfl
      have e3 : TensorProduct.assoc k Y.V X.V Z.V
          ((TensorProduct.comm k X.V Y.V).toLinearMap.rTensor Z.V
            ((TensorProduct.assoc k X.V Y.V Z.V).symm (act3 (sigma12 σ) X Y Z s))) =
          swap12 X Y Z (act3 (sigma12 σ) X Y Z s) := rfl
      have e4 : twist σ X Z = (TensorProduct.comm k X.V Z.V).toLinearMap ∘ₗ twistAct σ X Z := rfl
      rw [e2, e1, e3, e4, LinearMap.lTensor_comp_apply, lTensor_twistAct_swap12, act3_act3]
    rw [hl, hr]
    exact ((LinearEquiv.lTensor Y.V (TensorProduct.comm k X.V Z.V)).injective.eq_iff.trans
      (swap12 X Y Z).injective.eq_iff)
  have h2 : Hexagon L σ ↔ ∀ X Y Z : FinComod k A, act3 e₁ X Y Z = act3 e₂ X Y Z := by
    refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun Z => ?_
    refine (forall_congr' (key X Y Z)).trans ⟨fun h => LinearMap.ext fun s => ?_,
      fun h t => LinearMap.congr_fun h _⟩
    have := h ((TensorProduct.assoc k X.V Y.V Z.V).symm s)
    rwa [LinearEquiv.apply_symm_apply] at this
  rw [h2, act_eq_act_iff₃]
  exact ⟨fun h => congrArg toConv h, fun h => congrArg WithConv.ofConv h⟩

/-- Page 125, (3) in the page's order: `(id ⊗ Δ)(σ) = σ¹²σ¹³` in the opposite ring `U^op`
(operators composed from left to right, as for `U` acting on the right). -/
@[montpellier "10, 125"]
theorem hexagon_iff_op (σ : A ⊗[k] A →ₗ[k] k) :
    Hexagon L σ ↔ MulOpposite.op (toConv (idDelta L.toCoalgHom.toLinearMap σ)) =
      MulOpposite.op (toConv (sigma12 σ)) * MulOpposite.op (toConv (sigma13 σ)) := by
  rw [hexagon_iff, ← MulOpposite.op_mul, MulOpposite.op_inj]

end Hexagon


end Grothendieck.Folder10.Symmetries
