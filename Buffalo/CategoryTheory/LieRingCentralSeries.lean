/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.GroupTheory.Nilpotent
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the Lie ring of the lower central series

Let `G` be a group and `γ₀ = G`, `γₙ₊₁ = [γₙ, G]` its lower central series. The commutator induces
on the direct sum of the abelian groups `γₙ/γₙ₊₁` a structure of Lie ring (`LieGr`), the element
`[x, y]` being of degree `i + j + 1` if `x` and `y` are of degrees `i` and `j`. We obtain a functor
from the groups to the Lie rings (`lieOfGroup`); the bracket `x y - y x` gives another one, from the
rings to the Lie rings (`lieOfRing`). The objects of the 2-fibre product of these functors are the
triples formed of a group, a ring and an isomorphism of their Lie rings (`groupRingEquiv`). This is
the description of the models in the category of sets; the models in a topos are not treated.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:19:11
-/

@[expose] public section

universe u

open CategoryTheory Limits DirectSum Subgroup
open scoped commutatorElement

namespace Buffalo.Topos.LieSeries

variable (G : Type u) [Group G]

/-- The lower central series: `γ 0 = G` and `γ (n + 1) = [γ n, G]`. -/
abbrev γ (n : ℕ) : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries n

variable {G}

lemma γ_comm_le (i j : ℕ) : ⁅γ G i, γ G j⁆ ≤ γ G (i + j + 1) := by
  induction j generalizing i with
  | zero => exact le_rfl
  | succ j ih =>
    let N : Subgroup G := γ G (i + (j + 1) + 1)
    let π := QuotientGroup.mk' N
    have h0 : ∀ H : Subgroup G, H ≤ N ↔ H.map π = ⊥ := fun H => by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have e1 : ⁅⁅γ G i, γ G j⁆, (⊤ : Subgroup G)⁆ ≤ N :=
      Subgroup.commutator_mono (ih i) le_rfl
    have e2 : ⁅⁅(⊤ : Subgroup G), γ G i⁆, γ G j⁆ ≤ N := by
      rw [Subgroup.commutator_comm ⊤]
      refine (ih (i + 1)).trans (le_of_eq ?_)
      change γ G _ = γ G _
      congr 1
      omega
    change ⁅γ G i, ⁅γ G j, ⊤⁆⁆ ≤ N
    rw [Subgroup.commutator_comm, h0, Subgroup.map_commutator, Subgroup.map_commutator]
    refine Subgroup.commutator_commutator_eq_bot_of_rotate ?_ ?_
    · rwa [h0, Subgroup.map_commutator, Subgroup.map_commutator] at e2
    · rwa [h0, Subgroup.map_commutator, Subgroup.map_commutator] at e1

lemma comm_mem {i j k : ℕ} (hk : k ≤ i + j + 1) {x y : G} (hx : x ∈ γ G i) (hy : y ∈ γ G j) :
    ⁅x, y⁆ ∈ γ G k :=
  (⊤ : Subgroup G).lowerCentralSeries_antitone hk
    (γ_comm_le i j (Subgroup.commutator_mem_commutator hx hy))

lemma γ_succ_le {n : ℕ} {x : G} (h : x ∈ γ G (n + 1)) : x ∈ γ G n :=
  (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ n) h

variable (G) in
/-- The quotient `γₙ/γₙ₊₁`. -/
abbrev Gr (n : ℕ) : Type u := γ G n ⧸ (γ G (n + 1)).subgroupOf (γ G n)

instance (n : ℕ) : CommGroup (Gr G n) where
  mul_comm a b := by
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem]
    have h1 := comm_mem (k := n + 1) (by omega) a.property b.property
    rw [Subgroup.mem_subgroupOf]
    convert h1 using 1
    simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]

variable (G) in
/-- The direct sum of the quotients `γₙ/γₙ₊₁`. -/
abbrev LieGr : Type u := ⨁ n, Additive (Gr G n)

/-- The class of degree `n` of an element of `γₙ`. -/
def cl (n : ℕ) (x : G) (h : x ∈ γ G n) : LieGr G :=
  DirectSum.of (fun n => Additive (Gr G n)) n (.ofMul (QuotientGroup.mk ⟨x, h⟩))

lemma cl_mul {n : ℕ} {x y : G} (hx : x ∈ γ G n) (hy : y ∈ γ G n) :
    cl n (x * y) (mul_mem hx hy) = cl n x hx + cl n y hy := by
  rw [cl, cl, cl, ← map_add]
  rfl

lemma cl_zero {n : ℕ} {x : G} (hx : x ∈ γ G (n + 1)) : cl n x (γ_succ_le hx) = 0 := by
  have h1 : (QuotientGroup.mk ⟨x, γ_succ_le hx⟩ : Gr G n) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hx
  rw [cl, h1]
  exact map_zero _

lemma cl_congr {n m : ℕ} (e : n = m) {x : G} (hx : x ∈ γ G n) : cl n x hx = cl m x (e ▸ hx) := by
  subst e; rfl

lemma cl_eq {n : ℕ} {x y : G} (hx : x ∈ γ G n) (hy : y ∈ γ G n) (h : x * y⁻¹ ∈ γ G (n + 1)) :
    cl n x hx = cl n y hy := by
  have h1 := cl_mul (γ_succ_le h) hy
  rw [cl_zero h, zero_add] at h1
  rw [← h1]
  congr 1
  group

/-- An additive map out of the direct sum, defined on the classes. -/
lemma exists_hom {B : Type*} [AddCommGroup B] (f : ∀ (n : ℕ) (x : G), x ∈ γ G n → B)
    (h1 : ∀ n x y hx hy, f n (x * y) (mul_mem hx hy) = f n x hx + f n y hy)
    (h2 : ∀ n x (hx : x ∈ γ G (n + 1)), f n x (γ_succ_le hx) = 0) :
    ∃ F : LieGr G →+ B, ∀ n x hx, F (cl n x hx) = f n x hx := by
  let g : ∀ n, Gr G n →* Multiplicative B := fun n => QuotientGroup.lift _
    (MonoidHom.mk' (fun x : γ G n => Multiplicative.ofAdd (f n x.val x.property))
      fun x y => congrArg Multiplicative.ofAdd (h1 n x.val y.val x.property y.property))
    fun x hx => congrArg Multiplicative.ofAdd (h2 n x.val hx)
  refine ⟨DirectSum.toAddMonoid fun n => MonoidHom.toAdditiveLeft (g n), fun n x hx => ?_⟩
  exact DirectSum.toAddMonoid_of _ _ _

lemma cl_induction {p : LieGr G → Prop} (h0 : p 0) (h1 : ∀ n x hx, p (cl n x hx))
    (h2 : ∀ x y, p x → p y → p (x + y)) (x : LieGr G) : p x := by
  induction x using DirectSum.induction_on with
  | zero => exact h0
  | of n a =>
    induction a using QuotientGroup.induction_on with | H a => ?_
    exact h1 n a.val a.property
  | add x y hx hy => exact h2 x y hx hy

lemma hom_ext' {B : Type*} [AddCommGroup B] {F F' : LieGr G →+ B}
    (h : ∀ n x hx, F (cl n x hx) = F' (cl n x hx)) : F = F' :=
  AddMonoidHom.ext (cl_induction (by rw [map_zero, map_zero]) h
    fun x y hx hy => by rw [map_add, map_add, hx, hy])

lemma bracket_right_add {i j : ℕ} {x y z : G} (hx : x ∈ γ G i) (hy : y ∈ γ G j) (hz : z ∈ γ G j) :
    cl (i + j + 1) ⁅x, y * z⁆ (comm_mem le_rfl hx (mul_mem hy hz)) =
      cl (i + j + 1) ⁅x, y⁆ (comm_mem le_rfl hx hy) +
        cl (i + j + 1) ⁅x, z⁆ (comm_mem le_rfl hx hz) := by
  rw [← cl_mul]
  refine cl_eq _ _ ?_
  have h1 : ⁅x, y * z⁆ * (⁅x, y⁆ * ⁅x, z⁆)⁻¹ = ⁅x, y⁆ * ⁅y, ⁅x, z⁆⁆ * ⁅x, y⁆⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  rw [h1]
  have h2 : ⁅y, ⁅x, z⁆⁆ ∈ γ G (i + j + 1 + 1) :=
    comm_mem (by omega) hy (comm_mem (k := i + j + 1) le_rfl hx hz)
  exact (Subgroup.lowerCentralSeries_normal ⊤ (i + j + 1 + 1)).conj_mem _ h2 _

lemma bracket_symm {i j : ℕ} {x y : G} (hx : x ∈ γ G i) (hy : y ∈ γ G j) :
    cl (i + j + 1) ⁅x, y⁆ (comm_mem le_rfl hx hy) +
      cl (j + i + 1) ⁅y, x⁆ (comm_mem le_rfl hy hx) = 0 := by
  rw [cl_congr (show j + i + 1 = i + j + 1 by omega), ← cl_mul]
  have h1 : ⁅x, y⁆ * ⁅y, x⁆ = 1 := by simp [commutatorElement_def, mul_assoc]
  exact (cl_eq _ (one_mem _) (by rw [h1]; simp)).trans (cl_zero (one_mem _))

lemma exists_bracket : ∃ B : LieGr G →+ LieGr G →+ LieGr G, ∀ i x hx j y hy,
    B (cl i x hx) (cl j y hy) = cl (i + j + 1) ⁅x, y⁆ (comm_mem le_rfl hx hy) := by
  have h1 : ∀ i x (hx : x ∈ γ G i), ∃ F : LieGr G →+ LieGr G, ∀ j y hy,
      F (cl j y hy) = cl (i + j + 1) ⁅x, y⁆ (comm_mem le_rfl hx hy) := fun i x hx =>
    exists_hom _ (fun j y z hy hz => bracket_right_add hx hy hz)
      fun j y hy => cl_zero (comm_mem (by omega) hx hy)
  choose F hF using h1
  obtain ⟨B, hB⟩ := exists_hom F
    (fun i x y hx hy => hom_ext' fun j z hz => by
      rw [AddMonoidHom.add_apply, hF, hF, hF]
      have h2 := bracket_right_add hz hx hy
      have h3 := bracket_symm (mul_mem hx hy) hz
      have h4 := bracket_symm hx hz
      have h5 := bracket_symm hy hz
      rw [eq_neg_of_add_eq_zero_left h3, eq_neg_of_add_eq_zero_left h4,
        eq_neg_of_add_eq_zero_left h5, h2, neg_add])
    (fun i x hx => hom_ext' fun j y hy => by
      rw [hF, AddMonoidHom.zero_apply]
      exact cl_zero (comm_mem (by omega) hx hy))
  exact ⟨B, fun i x hx j y hy => by rw [hB, hF]⟩

/-- The bracket induced by the commutators. -/
noncomputable def br : LieGr G →+ LieGr G →+ LieGr G := exists_bracket.choose

lemma br_cl {i j : ℕ} {x y : G} (hx : x ∈ γ G i) (hy : y ∈ γ G j) :
    br (cl i x hx) (cl j y hy) = cl (i + j + 1) ⁅x, y⁆ (comm_mem le_rfl hx hy) :=
  exists_bracket.choose_spec i x hx j y hy

lemma br_symm (x y : LieGr G) : br x y + br y x = 0 := by
  have h1 : br + br.flip = (0 : LieGr G →+ LieGr G →+ LieGr G) := hom_ext' fun i x hx =>
    hom_ext' fun j y hy => by
      change br _ _ + br _ _ = 0
      rw [br_cl hx hy, br_cl hy hx, bracket_symm hx hy]
  exact congrArg (fun F : LieGr G →+ LieGr G →+ LieGr G => F x y) h1

lemma br_self (x : LieGr G) : br x x = 0 := by
  induction x using cl_induction with
  | h0 => rw [map_zero]
  | h1 n x hx =>
    rw [br_cl]
    exact (cl_eq _ (one_mem _) (by simp)).trans (cl_zero (one_mem _))
  | h2 x y hx hy =>
    rw [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hx, hy, zero_add,
      add_zero, br_symm]

/-- The Jacobi identity, on the classes: it follows from the identity of Hall and Witt. -/
lemma jacobi_cl {i j k : ℕ} {a b c : G} (ha : a ∈ γ G i) (hb : b ∈ γ G j) (hc : c ∈ γ G k) :
    br (br (cl i a ha) (cl j b hb)) (cl k c hc) + br (br (cl j b hb) (cl k c hc)) (cl i a ha) +
      br (br (cl k c hc) (cl i a ha)) (cl j b hb) = 0 := by
  have hconj : ∀ {n m : ℕ} {x y : G} (hx : x ∈ γ G n) (_ : y ∈ γ G m),
      ∃ h : y * x * y⁻¹ ∈ γ G n, cl n x hx = cl n (y * x * y⁻¹) h := fun {n m x y} hx hy => by
    refine ⟨(Subgroup.lowerCentralSeries_normal ⊤ n).conj_mem _ hx _, cl_eq _ _ ?_⟩
    have h1 : x * (y * x * y⁻¹)⁻¹ = ⁅x, y⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [h1]
    exact comm_mem (by omega) hx hy
  obtain ⟨ha', ea⟩ := hconj ha hc
  obtain ⟨hb', eb⟩ := hconj hb ha
  obtain ⟨hc', ec⟩ := hconj hc hb
  rw [br_cl ha hb, br_cl hb hc, br_cl hc ha, ea, eb, ec, br_cl, br_cl, br_cl,
    cl_congr (show j + k + 1 + i + 1 = i + j + 1 + k + 1 by omega),
    cl_congr (show k + i + 1 + j + 1 = i + j + 1 + k + 1 by omega), ← cl_mul, ← cl_mul]
  exact (cl_eq _ (one_mem _) (by
    rw [commutatorElement_commutatorElement_conj_mul]; simp)).trans (cl_zero (one_mem _))

lemma jacobi (x y z : LieGr G) : br (br x y) z + br (br y z) x + br (br z x) y = 0 := by
  induction x using cl_induction with
  | h0 => simp
  | h2 x x' hx hx' =>
    simp only [map_add, AddMonoidHom.add_apply]
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hx').trans (add_zero 0))
    abel
  | h1 i a ha =>
    induction y using cl_induction with
    | h0 => simp
    | h2 x x' hx hx' =>
      simp only [map_add, AddMonoidHom.add_apply]
      refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hx').trans (add_zero 0))
      abel
    | h1 j b hb =>
      induction z using cl_induction with
      | h0 => simp
      | h2 x x' hx hx' =>
        simp only [map_add, AddMonoidHom.add_apply]
        refine Eq.trans ?_ ((congrArg₂ (· + ·) hx hx').trans (add_zero 0))
        abel
      | h1 k c hc => exact jacobi_cl ha hb hc

/-- The Lie ring of the lower central series. -/
noncomputable instance : LieRing (LieGr G) where
  bracket x y := br x y
  add_lie x y z := by change br (x + y) z = _; rw [map_add]; rfl
  lie_add x y z := map_add (br x) y z
  lie_self := br_self
  leibniz_lie x y z := by
    change br x (br y z) = br (br x y) z + br y (br x z)
    have h1 := jacobi x y z
    have h2 := eq_neg_of_add_eq_zero_left (br_symm x (br y z))
    have h3 := eq_neg_of_add_eq_zero_left (br_symm y (br x z))
    have h4 : br (br z x) y = - br (br x z) y := by
      rw [eq_neg_of_add_eq_zero_left (br_symm z x), map_neg, AddMonoidHom.neg_apply]
    rw [h4] at h1
    rw [h2, h3]
    rw [add_right_comm] at h1
    exact (eq_neg_of_add_eq_zero_right h1).symm ▸ (by rw [neg_neg])

lemma lie_cl {i j : ℕ} {x y : G} (hx : x ∈ γ G i) (hy : y ∈ γ G j) :
    ⁅cl i x hx, cl j y hy⁆ = cl (i + j + 1) ⁅x, y⁆ (comm_mem le_rfl hx hy) := br_cl hx hy

/-! ## Functoriality -/

section Functor

variable {H : Type u} [Group H]

lemma map_mem_γ (f : G →* H) {n : ℕ} {x : G} (hx : x ∈ γ G n) : f x ∈ γ H n := by
  have h1 : (γ G n).map f = (Subgroup.map f ⊤).lowerCentralSeries n :=
    Subgroup.map_lowerCentralSeries _ f n
  have h2 : f x ∈ (γ G n).map f := ⟨x, hx, rfl⟩
  rw [h1] at h2
  exact Subgroup.lowerCentralSeries_mono n le_top h2

lemma exists_lieMap (f : G →* H) : ∃ F : LieGr G →ₗ⁅ℤ⁆ LieGr H,
    ∀ n x hx, F (cl n x hx) = cl n (f x) (map_mem_γ f hx) := by
  obtain ⟨F, hF⟩ := exists_hom (fun n x hx => cl n (f x) (map_mem_γ f hx))
    (fun n x y hx hy => by
      rw [← cl_mul]
      congr 1
      exact map_mul f x y)
    fun n x hx => cl_zero (map_mem_γ f hx)
  have h1 : ∀ x y, F (br x y) = br (F x) (F y) := fun x y => by
    have h2 : F.compHom.comp br = (br.compl₂ F).comp F := hom_ext' fun i x hx =>
      hom_ext' fun j y hy => by
        change F (br _ _) = br (F _) (F _)
        rw [br_cl hx hy, hF, hF, hF, br_cl (map_mem_γ f hx) (map_mem_γ f hy)]
        congr 1
        exact map_commutatorElement f x y
    exact congrArg (fun K : LieGr G →+ LieGr G →+ LieGr H => K x y) h2
  exact ⟨{ F.toIntLinearMap with map_lie' := fun {x y} => h1 x y }, hF⟩

/-- The morphism of Lie rings attached to a homomorphism of groups. -/
noncomputable def lieMap (f : G →* H) : LieGr G →ₗ⁅ℤ⁆ LieGr H := (exists_lieMap f).choose

lemma lieMap_cl (f : G →* H) {n : ℕ} {x : G} (hx : x ∈ γ G n) :
    lieMap f (cl n x hx) = cl n (f x) (map_mem_γ f hx) := (exists_lieMap f).choose_spec n x hx

lemma lie_hom_ext {L : Type*} [LieRing L] {F F' : LieGr G →ₗ⁅ℤ⁆ L}
    (h : ∀ n x hx, F (cl n x hx) = F' (cl n x hx)) : F = F' :=
  LieHom.ext (cl_induction (by rw [map_zero, map_zero]) h
    fun x y hx hy => by rw [map_add, map_add, hx, hy])

end Functor

/-! ## The category of Lie rings and the 2-fibre product -/

/-- The Lie rings. -/
structure LieRng : Type (u + 1) where
  /-- The underlying set. -/
  carrier : Type u
  /-- The structure. -/
  [str : LieRing carrier]

attribute [instance] LieRng.str

instance : Category.{u} LieRng.{u} where
  Hom L L' := L.carrier →ₗ⁅ℤ⁆ L'.carrier
  id L := LieHom.id
  comp f g := g.comp f

/-- The Lie ring of the lower central series, as a functor. -/
noncomputable def lieOfGroup : GrpCat.{u} ⥤ LieRng.{u} where
  obj G := ⟨LieGr G⟩
  map f := lieMap f.hom
  map_id G := lie_hom_ext fun n x hx => lieMap_cl _ hx
  map_comp f g := lie_hom_ext fun n x hx => by
    refine (lieMap_cl _ hx).trans ?_
    change _ = lieMap g.hom (lieMap f.hom (cl n x hx))
    rw [lieMap_cl, lieMap_cl]
    rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie ring of a ring, for the bracket `x y - y x`, as a functor. -/
def lieOfRing : RingCat.{u} ⥤ LieRng.{u} where
  obj A := ⟨A⟩
  map {A B} f := ({ f.hom.toAddMonoidHom.toIntLinearMap with
    map_lie' := fun {x y} => by
      change f.hom (x * y - y * x) = f.hom x * f.hom y - f.hom y * f.hom x
      rw [map_sub, map_mul, map_mul] } : A →ₗ⁅ℤ⁆ B)

/-- The isomorphisms of the category of Lie rings are the isomorphisms of Lie rings. -/
def lieIsoEquiv (L L' : LieRng.{u}) : (L ≅ L') ≃ (L.carrier ≃ₗ⁅ℤ⁆ L'.carrier) where
  toFun e := { (show L.carrier →ₗ⁅ℤ⁆ L'.carrier from e.hom) with
    invFun := (show L'.carrier →ₗ⁅ℤ⁆ L.carrier from e.inv)
    left_inv := fun x => LieHom.congr_fun e.hom_inv_id x
    right_inv := fun x => LieHom.congr_fun e.inv_hom_id x }
  invFun e := ⟨e.toLieHom, e.symm.toLieHom, LieHom.ext e.symm_apply_apply,
    LieHom.ext e.apply_symm_apply⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- PqCQM3Pcl6Q-33551 (9:19:11) [ex] The objects of the 2-fibre product of the category of groups
and of the category of rings over the category of Lie rings, for the functors « Lie ring of the
lower central series » and « bracket `x y - y x` », are the triples formed of a group, a ring and an
isomorphism between their Lie rings. This is the case of the models in the category of sets. -/
@[buffalo "PqCQM3Pcl6Q-33551"]
noncomputable def groupRingEquiv : CategoricalPullback lieOfGroup.{u} lieOfRing.{u} ≃
    Σ (G : GrpCat.{u}) (A : RingCat.{u}), LieGr G ≃ₗ⁅ℤ⁆ A where
  toFun x := ⟨x.fst, x.snd, lieIsoEquiv _ _ x.iso⟩
  invFun x := ⟨x.1, x.2.1, (lieIsoEquiv (lieOfGroup.obj x.1) (lieOfRing.obj x.2.1)).symm x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The universal property of the 2-fibre product: the functors from a category `X` to the category
of the triples are the pairs of a functor to the groups and of a functor to the rings, with an
isomorphism between the functors to the Lie rings which they define. -/
@[buffalo "PqCQM3Pcl6Q-33551"]
noncomputable def groupRingFunctors (X : Type*) [Category* X] :
    (X ⥤ CategoricalPullback lieOfGroup.{u} lieOfRing.{u}) ≌
      CategoricalPullback.CatCommSqOver lieOfGroup.{u} lieOfRing.{u} X :=
  CategoricalPullback.functorEquiv _ _ X

end Buffalo.Topos.LieSeries
