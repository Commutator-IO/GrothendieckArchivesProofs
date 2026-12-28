/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.TorsorObjects
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.Quotient
import Grothendieck.Attr

/-!
# Buffalo, topos theory: torsors under a constant sheaf of groups and Galois coverings

Let `G` be a discrete group and `G_X = ∐_G 1` the constant sheaf of groups on a space `X`. In the
category of étale spaces over `X`, which is that of the sheaves of sets on `X`
(`Etale.etaleEquivSheaf`), the torsors under `G_X` are the principal coverings of `X` with group
`G`: the maps `p : E → X` where `G` acts on `E`, each point of `E` has a neighbourhood disjoint from
its translates, and `X` is the quotient of `E` by `G`.

## Main results

* `constGroup G X`: the group object `G_X` of the category of étale spaces over `X`.
* `torsor_iff_galois`, `galois_of_torsor`: the `G_X`-torsors are the principal coverings.
* `circle_torsor`, `circle_torsor_not_trivial`: the torsor `ℝ → ℝ/ℤ` under `ℤ` is not trivial.
* `exists_pushforward_not_torsor`: its direct image on the point is not a torsor.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Topology
open Opposite

noncomputable section

universe u

namespace Buffalo.Topos.Torsor

open Buffalo.Topos Buffalo.Topos.Part01 Buffalo.Topos.Part02 Buffalo.Topos.Etale

variable {X : TopCat.{u}}

/-! ### Finite products of étale spaces -/

/-- The final étale space over `X`. -/
def oneEt (X : TopCat.{u}) : Et X := Et.mk (id : X → X) (Homeomorph.refl X).isLocalHomeomorph

/-- The product of two étale spaces over `X`: the fibre product. -/
def prodEt (E E' : Et X) : Et X := compEt E (pull (projTop E) E')

/-- The first projection of the fibre product. -/
def prodFst (E E' : Et X) : prodEt E E' ⟶ E := compProj E (pull (projTop E) E')

/-- The second projection of the fibre product. -/
def prodSnd (E E' : Et X) : prodEt E E' ⟶ E' :=
  Et.homMk (E := prodEt E E') (pullSnd (projTop E) E') (continuous_pullSnd _ _)
    fun q => (pull_condition (projTop E) E' q).symm

/-- The map to the fibre product defined by two maps. -/
def prodLift {T E E' : Et X} (a : T ⟶ E) (b : T ⟶ E') : T ⟶ prodEt E E' :=
  Et.homMk (E' := prodEt E E')
    (fun t => pullMk (projTop E) E' (Et.fn a t) (Et.fn b t)
      ((Et.proj_fn a t).trans (Et.proj_fn b t).symm))
    (continuous_pullMk _ _ (Et.continuous_fn a) (Et.continuous_fn b) _) fun t => Et.proj_fn a t

/-- The map to the final étale space. -/
def toOne (E : Et X) : E ⟶ oneEt X :=
  Et.homMk (E' := oneEt X) E.proj E.continuous_proj fun _ => rfl

/-- The finite products of étale spaces are the fibre products. -/
instance : CartesianMonoidalCategory (Et X) :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone (oneEt X), IsTerminal.ofUniqueHom toOne fun _ m =>
      Et.hom_ext (Et.proj_fn m)⟩
    fun E E' => ⟨BinaryFan.mk (prodFst E E') (prodSnd E E'),
      BinaryFan.isLimitMk (fun s => prodLift s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
        fun s _ h₁ h₂ => Et.hom_ext (E' := prodEt E E') fun t => pull_ext
          (congrArg (fun k : s.pt ⟶ E => Et.fn k t) h₁)
          (congrArg (fun k : s.pt ⟶ E' => Et.fn k t) h₂)⟩

/-- A point of `E ⊗ E'` is determined by its two projections. -/
lemma tensor_ext {E E' : Et X} {z z' : (E ⊗ E' : Et X).Tot}
    (h₁ : Et.fn (fst E E') z = Et.fn (fst E E') z')
    (h₂ : Et.fn (snd E E') z = Et.fn (snd E E') z') : z = z' :=
  pull_ext (f := projTop E) (E := E') h₁ h₂

/-- The point of `E ⊗ E'` defined by two points over the same point of `X`. -/
def pair {E E' : Et X} (e : E.Tot) (e' : E'.Tot) (h : E.proj e = E'.proj e') :
    (E ⊗ E' : Et X).Tot := pullMk (projTop E) E' e e' h

@[simp] lemma fst_pair {E E' : Et X} (e : E.Tot) (e' : E'.Tot) (h : E.proj e = E'.proj e') :
    Et.fn (fst E E') (pair e e' h) = e := rfl

@[simp] lemma snd_pair {E E' : Et X} (e : E.Tot) (e' : E'.Tot) (h : E.proj e = E'.proj e') :
    Et.fn (snd E E') (pair e e' h) = e' := rfl

lemma proj_fst {E E' : Et X} (z : (E ⊗ E' : Et X).Tot) :
    E.proj (Et.fn (fst E E') z) = E'.proj (Et.fn (snd E E') z) :=
  pull_condition (projTop E) E' z

/-! ### The constant group -/

variable (G : Type u)

/-- The total space `∐_G X` of the constant sheaf `G_X`. -/
abbrev ConstTot (_G : Type u) (X : TopCat.{u}) : Type u := Σ _ : _G, X

/-- The constant sheaf `G_X = ∐_G 1`, as an étale space over `X`. -/
def constEt (X : TopCat.{u}) : Et X := sigmaEt fun _ : G => oneEt X

/-- The element of `G` attached to a point of `G_X`. -/
def label (z : (constEt G X).Tot) : G := Sigma.fst (β := fun _ : G => (oneEt X).Tot) z

/-- The point `(g, x)` of `G_X`. -/
def constMk (g : G) (x : X) : (constEt G X).Tot :=
  Sigma.mk (β := fun _ : G => (oneEt X).Tot) g x

variable {G}

@[simp] lemma label_constMk (g : G) (x : X) : label G (constMk G g x) = g := rfl

lemma const_ext {z z' : (constEt G X).Tot} (h₁ : label G z = label G z')
    (h₂ : (constEt G X).proj z = (constEt G X).proj z') : z = z' := by
  obtain ⟨g, x⟩ := z
  obtain ⟨g', x'⟩ := z'
  obtain rfl : g = g' := h₁
  obtain rfl : x = x' := h₂
  rfl

/-- A map to `G_X` whose label is locally constant is continuous. -/
lemma continuous_constMk {T : Type u} [TopologicalSpace T] {g : T → G} {x : T → X}
    (hg : IsLocallyConstant g) (hx : Continuous x) :
    Continuous fun t => constMk G (g t) (x t) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : (fun s => constMk G (g s) (x s)) =ᶠ[𝓝 t] fun s => constMk G (g t) (x s) := by
    filter_upwards [(hg.eventually_eq t)] with s hs
    rw [hs]
  refine ContinuousAt.congr_of_eventuallyEq ?_ h1
  exact ((continuous_sigmaMk (σ := fun _ : G => (oneEt X).Tot)).comp hx).continuousAt

lemma isLocallyConstant_label : IsLocallyConstant (label G (X := X)) :=
  fun s => isOpen_sigma_iff.2 fun g => by
    change IsOpen {_x : X | g ∈ s}
    exact isOpen_const

variable [Group G]

/-- The unit of `G_X`. -/
def constOne : 𝟙_ (Et X) ⟶ constEt G X :=
  Et.homMk (E := oneEt X) (fun x => constMk G 1 x)
    (continuous_constMk (.const 1) continuous_id) fun _ => rfl

/-- The multiplication of `G_X`. -/
def constMul : constEt G X ⊗ constEt G X ⟶ constEt G X :=
  Et.homMk (fun z => constMk G (label G (Et.fn (fst _ _) z) * label G (Et.fn (snd _ _) z))
      ((constEt G X ⊗ constEt G X : Et X).proj z))
    (continuous_constMk ((isLocallyConstant_label.comp_continuous (Et.continuous_fn _)).mul
      (isLocallyConstant_label.comp_continuous (Et.continuous_fn _))) (Et.continuous_proj _))
    fun _ => rfl

/-- The inverse of `G_X`. -/
def constInv : constEt G X ⟶ constEt G X :=
  Et.homMk (fun z => constMk G (label G z)⁻¹ ((constEt G X).proj z))
    (continuous_constMk isLocallyConstant_label.inv (Et.continuous_proj _)) fun _ => rfl

@[simp] lemma label_one (x : (𝟙_ (Et X) : Et X).Tot) :
    label G (Et.fn (constOne (G := G)) x) = 1 := rfl

@[simp] lemma label_mul (z : (constEt G X ⊗ constEt G X : Et X).Tot) :
    label G (Et.fn constMul z) = label G (Et.fn (fst _ _) z) * label G (Et.fn (snd _ _) z) := rfl

@[simp] lemma label_inv (z : (constEt G X).Tot) :
    label G (Et.fn constInv z) = (label G z)⁻¹ := rfl

omit [Group G] in
/-- Two maps to `G_X` with the same labels are equal. -/
lemma hom_const_ext {E : Et X} {a b : E ⟶ constEt G X}
    (h : ∀ e, label G (Et.fn a e) = label G (Et.fn b e)) : a = b :=
  Et.hom_ext fun e => const_ext (h e) ((Et.proj_fn a e).trans (Et.proj_fn b e).symm)

/-- The value of a composite, in terms of an equality of morphisms. -/
lemma fn_of_eq {A B C : Et X} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : f ≫ g = h) (a : A.Tot) :
    Et.fn g (Et.fn f a) = Et.fn h a := congrArg (fun k : A ⟶ C => Et.fn k a) e

variable (G X) in
/-- The constant sheaf of groups `G_X`, a group object of the category of étale spaces over `X`. -/
instance constGroup : GrpObj (constEt G X) where
  one := constOne
  mul := constMul
  inv := constInv
  one_mul := hom_const_ext fun z => by
    change label G (Et.fn constMul (Et.fn (constOne ▷ constEt G X) z)) = _
    rw [label_mul, fn_of_eq (whiskerRight_fst _ _), fn_of_eq (whiskerRight_snd _ _)]
    exact one_mul _
  mul_one := hom_const_ext fun z => by
    change label G (Et.fn constMul (Et.fn (constEt G X ◁ constOne) z)) = _
    rw [label_mul, fn_of_eq (whiskerLeft_fst _ _), fn_of_eq (whiskerLeft_snd _ _)]
    exact mul_one _
  mul_assoc := hom_const_ext fun z => by
    change label G (Et.fn constMul (Et.fn (constMul ▷ constEt G X) z)) =
      label G (Et.fn constMul (Et.fn (constEt G X ◁ constMul) (Et.fn (α_ _ _ _).hom z)))
    rw [label_mul, label_mul, fn_of_eq (whiskerRight_fst _ _), fn_of_eq (whiskerRight_snd _ _),
      fn_of_eq (whiskerLeft_fst _ _), fn_of_eq (whiskerLeft_snd _ _)]
    exact mul_assoc _ _ _
  left_inv := hom_const_ext fun z => by
    change label G (Et.fn constMul (Et.fn (lift constInv (𝟙 _)) z)) = _
    rw [label_mul, fn_of_eq (lift_fst _ _), fn_of_eq (lift_snd _ _)]
    exact inv_mul_cancel _
  right_inv := hom_const_ext fun z => by
    change label G (Et.fn constMul (Et.fn (lift (𝟙 _) constInv) z)) = _
    rw [label_mul, fn_of_eq (lift_fst _ _), fn_of_eq (lift_snd _ _)]
    exact mul_inv_cancel _

/-! ### Actions of the constant group -/

section Actions

variable {P : Et X}

/-- The action of `G_X` on an étale space `P` defined by a continuous action of `G` on `P` over
`X`. -/
def constAct [MulAction G P.Tot] [ContinuousConstSMul G P.Tot]
    (h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e) : constEt G X ⊗ P ⟶ P :=
  Et.homMk (fun z => label G (Et.fn (fst _ _) z) • Et.fn (snd _ _) z)
    (by
      rw [continuous_iff_continuousAt]
      intro z
      have h1 := (isLocallyConstant_label (G := G) (X := X)).comp_continuous
        (Et.continuous_fn (fst (constEt G X) P))
      have h2 : (fun y => label G (Et.fn (fst _ _) y) • Et.fn (snd (constEt G X) P) y) =ᶠ[𝓝 z]
          fun y => label G (Et.fn (fst _ _) z) • Et.fn (snd (constEt G X) P) y := by
        filter_upwards [h1.eventually_eq z] with y hy
        exact congrArg (· • Et.fn (snd (constEt G X) P) y) hy
      refine ContinuousAt.congr_of_eventuallyEq ?_ h2
      exact ((Et.continuous_fn (snd (constEt G X) P)).const_smul _).continuousAt)
    fun z => (h _ _).trans (proj_fst z).symm

lemma fn_constAct [MulAction G P.Tot] [ContinuousConstSMul G P.Tot]
    (h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e) (z : (constEt G X ⊗ P : Et X).Tot) :
    Et.fn (constAct h) z = label G (Et.fn (fst _ _) z) • Et.fn (snd _ _) z := rfl

lemma constAct_one [MulAction G P.Tot] [ContinuousConstSMul G P.Tot]
    (h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e) :
    (λ_ P).inv ≫ (MonObj.one (X := constEt G X) ▷ P) ≫ constAct h = 𝟙 P :=
  Et.hom_ext fun e => by
    change Et.fn (constAct h) (Et.fn (constOne ▷ P) (Et.fn (λ_ P).inv e)) = e
    rw [fn_constAct, fn_of_eq (whiskerRight_fst _ _), fn_of_eq (whiskerRight_snd _ _),
      fn_of_eq (leftUnitor_inv_snd _)]
    exact one_smul G e

lemma constAct_mul [MulAction G P.Tot] [ContinuousConstSMul G P.Tot]
    (h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e) :
    (MonObj.mul (X := constEt G X) ▷ P) ≫ constAct h =
      (α_ _ _ P).hom ≫ (constEt G X ◁ constAct h) ≫ constAct h :=
  Et.hom_ext fun z => by
    change Et.fn (constAct h) (Et.fn (constMul ▷ P) z) =
      Et.fn (constAct h) (Et.fn (constEt G X ◁ constAct h) (Et.fn (α_ _ _ P).hom z))
    rw [fn_constAct, fn_constAct, fn_of_eq (whiskerRight_fst _ _),
      fn_of_eq (whiskerRight_snd _ _), fn_of_eq (whiskerLeft_fst _ _),
      fn_of_eq (whiskerLeft_snd _ _)]
    exact mul_smul _ _ _

/-- A morphism of étale spaces is an epimorphism if and only if it is surjective. -/
lemma epi_iff_surjective_fn {E E' : Et X} (f : E ⟶ E') :
    Epi f ↔ Function.Surjective (Et.fn f) := by
  refine ⟨fun hf e => ?_, fun hf => ⟨fun a b hab => Et.hom_ext fun e => ?_⟩⟩
  · have h1 : Epi ((Equivariant.fibreEt (E'.proj e)).map f) := inferInstance
    obtain ⟨a, ha⟩ := (epi_iff_surjective _).1 h1 ⟨e, rfl⟩
    exact ⟨a.val, congrArg Subtype.val ha⟩
  · obtain ⟨e, rfl⟩ := hf e
    exact congrArg (fun k => Et.fn k e) hab

/-- URU5jgTvjhU-26975 (7:29:35) [prop] Let `G` act on an étale space `P` over `X`. Then `P` is a
`G_X`-torsor if and only if `P → X` is a principal (Galois) covering with group `G`. -/
@[buffalo "URU5jgTvjhU-26975"]
theorem torsor_iff_galois [MulAction G P.Tot] [ContinuousConstSMul G P.Tot]
    (h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e) :
    IsTorsorObj (constEt G X) P (constAct h) ↔ IsQuotientCoveringMap P.proj G := by
  constructor
  · intro ht
    have h1 := (Et.isIso_iff_bijective _).1 ht.isIso
    have h2 := (epi_iff_surjective_fn _).1 ht.epi
    have hs : Function.Surjective P.proj := h2
    have hfree : ∀ (g : G) (e : P.Tot), g • e = e → g = 1 := fun g e hg => by
      have := h1.1 (a₁ := pair (constMk G g (P.proj e)) e rfl)
        (a₂ := pair (constMk G 1 (P.proj e)) e rfl) (tensor_ext
          (hg.trans (one_smul G e).symm) rfl)
      exact congrArg (fun z => label G (Et.fn (fst _ _) z)) this
    refine { toIsQuotientMap := (IsOpenQuotientMap.mk hs P.continuous_proj
                P.isLocalHomeomorph.isOpenMap).isQuotientMap
             continuous_const_smul := continuous_const_smul
             apply_eq_iff_mem_orbit := fun {e₁ e₂} => ⟨fun he => ?_, ?_⟩
             disjoint := fun e => ?_ }
    · obtain ⟨z, hz⟩ := h1.2 (pair e₁ e₂ he)
      have h3 := (fn_of_eq (lift_fst (constAct h) (snd _ _)) z).symm.trans
        (congrArg (Et.fn (fst P P)) hz)
      have h4 := (fn_of_eq (lift_snd (constAct h) (snd _ _)) z).symm.trans
        (congrArg (Et.fn (snd P P)) hz)
      refine ⟨label G (Et.fn (fst _ _) z), ?_⟩
      refine Eq.trans ?_ h3
      rw [fn_constAct, h4]
      rfl
    · rintro ⟨g, rfl⟩
      exact h g e₂
    · obtain ⟨φ, he, hφ⟩ := P.isLocalHomeomorph e
      refine ⟨φ.source, φ.open_source.mem_nhds he, ?_⟩
      rintro g ⟨_, ⟨a, ha, rfl⟩, hb⟩
      refine hfree g a (φ.injOn hb ha ?_)
      rw [← hφ]
      exact h g a
  · intro hq
    refine ⟨constAct_one h, constAct_mul h, Et.isIso_of_bijective _ ⟨fun z z' hz => ?_,
      fun w => ?_⟩, (epi_iff_surjective_fn _).2 hq.surjective⟩
    · have h3 : Et.fn (constAct h) z = Et.fn (constAct h) z' := congrArg (Et.fn (fst P P)) hz
      have h4 : Et.fn (snd _ P) z = Et.fn (snd _ P) z' := congrArg (Et.fn (snd P P)) hz
      refine tensor_ext (const_ext ?_ ?_) h4
      · rw [fn_constAct, fn_constAct, h4] at h3
        have := hq.isCancelSMul
        exact IsCancelSMul.right_cancel _ _ _ h3
      · rw [proj_fst, proj_fst, h4]
    · have h3 : P.proj (Et.fn (fst P P) w) = P.proj (Et.fn (snd P P) w) := proj_fst w
      obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h3
      exact ⟨pair (constMk G g (P.proj (Et.fn (snd P P) w))) (Et.fn (snd P P) w) rfl,
        tensor_ext hg rfl⟩

/-- The action of `G` on the étale space `P` defined by an action of `G_X`. -/
@[reducible] def actionOf (act : constEt G X ⊗ P ⟶ P)
    (h₁ : (λ_ P).inv ≫ (MonObj.one (X := constEt G X) ▷ P) ≫ act = 𝟙 P)
    (h₂ : (MonObj.mul (X := constEt G X) ▷ P) ≫ act =
      (α_ _ _ P).hom ≫ (constEt G X ◁ act) ≫ act) : MulAction G P.Tot where
  smul g e := Et.fn act (pair (constMk G g (P.proj e)) e rfl)
  one_smul e := by
    refine Eq.trans (congrArg (Et.fn act) ?_) (congrArg (fun k => Et.fn k e) h₁)
    exact tensor_ext (E := constEt G X) (E' := P)
      (z := pair (constMk G 1 (P.proj e)) e rfl)
      (z' := Et.fn (constOne ▷ P) (Et.fn (λ_ P).inv e))
      (by rw [fn_of_eq (whiskerRight_fst _ _)]; rfl)
      (by rw [fn_of_eq (whiskerRight_snd _ _), fn_of_eq (leftUnitor_inv_snd _)]; rfl)
  mul_smul g g' e := by
    let w : ((constEt G X ⊗ constEt G X) ⊗ P : Et X).Tot :=
      pair (pair (constMk G g (P.proj e)) (constMk G g' (P.proj e)) rfl) e rfl
    have h3 : Et.fn act (Et.fn (constMul ▷ P) w) =
      Et.fn act (Et.fn (constEt G X ◁ act) (Et.fn (α_ _ _ P).hom w)) :=
      congrArg (fun k => Et.fn k w) h₂
    refine Eq.trans (congrArg (Et.fn act) ?_) (h3.trans (congrArg (Et.fn act) ?_))
    · refine tensor_ext ?_ ?_
      · rw [fn_of_eq (whiskerRight_fst _ _)]; rfl
      · rw [fn_of_eq (whiskerRight_snd _ _)]; rfl
    · refine tensor_ext ?_ ?_
      · rw [fn_of_eq (whiskerLeft_fst _ _)]
        exact const_ext rfl
          (Et.proj_fn act (pair (constMk G g' (P.proj e)) e rfl)).symm
      · rw [fn_of_eq (whiskerLeft_snd _ _)]
        refine congrArg (Et.fn act) (tensor_ext rfl rfl)

/-- URU5jgTvjhU-26975 (7:29:35) [prop] Every `G_X`-torsor `P` is a principal (Galois) covering of
`X` with group `G`: the action of `G_X` comes from a continuous action of `G` on `P` over `X`, for
which `P → X` is a principal covering. -/
@[buffalo "URU5jgTvjhU-26975"]
theorem galois_of_torsor {act : constEt G X ⊗ P ⟶ P} (ht : IsTorsorObj (constEt G X) P act) :
    ∃ (_ : MulAction G P.Tot) (_ : ContinuousConstSMul G P.Tot)
      (h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e),
      constAct h = act ∧ IsQuotientCoveringMap P.proj G := by
  let _ := actionOf act ht.one_act ht.mul_act
  have hc : ContinuousConstSMul G P.Tot := ⟨fun g => by
    refine (Et.continuous_fn act).comp (continuous_pullMk (projTop (constEt G X)) P
      (a := fun e => constMk G g (P.proj e)) (b := id) ?_ continuous_id fun _ => rfl)
    exact continuous_constMk (.const g) P.continuous_proj⟩
  have h : ∀ (g : G) (e : P.Tot), P.proj (g • e) = P.proj e := fun g e => Et.proj_fn act _
  have hact : constAct h = act := Et.hom_ext fun z => by
    rw [fn_constAct]
    exact congrArg (Et.fn act) (tensor_ext (const_ext rfl (proj_fst z).symm) rfl)
  refine ⟨_, hc, h, hact, (torsor_iff_galois h).1 ?_⟩
  rwa [hact]

end Actions

/-! ### The torsor `ℝ → ℝ/ℤ` -/

section Circle

/-- The circle `ℝ/ℤ`. -/
abbrev circ : TopCat.{0} := TopCat.of (AddCircle (1 : ℝ))

/-- The étale space `ℝ → ℝ/ℤ`. -/
abbrev line : Et circ :=
  Et.mk (X := circ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) (AddCircle.isLocalHomeomorph_coe 1)

/-- The group `ℤ`, seen as the group of integral translations of `ℝ`. -/
abbrev IntTr : Type := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))

instance : MulAction IntTr line.Tot := inferInstanceAs (MulAction IntTr ℝ)

lemma isQuotientCoveringMap_line : IsQuotientCoveringMap line.proj IntTr :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative

instance : ContinuousConstSMul IntTr line.Tot :=
  isQuotientCoveringMap_line.toContinuousConstSMul

/-- `ℝ` with the action of `ℤ` by translations is a torsor over the circle. -/
theorem circle_torsor : IsTorsorObj (constEt IntTr circ) line
    (constAct fun g _ => isQuotientCoveringMap_line.map_smul g) :=
  (torsor_iff_galois _).2 isQuotientCoveringMap_line

/-- The map `ℝ → ℝ/ℤ` has no continuous section. -/
lemma no_section (σ : AddCircle (1 : ℝ) → ℝ) (hσ : Continuous σ)
    (h : ∀ x, (σ x : AddCircle (1 : ℝ)) = x) : False := by
  let k : ℝ → ℝ := fun t => σ t - t
  have hk : Continuous k := (hσ.comp (AddCircle.continuous_mk' 1)).sub continuous_id
  have hint : ∀ t, ∃ n : ℤ, k t = n := fun t => by
    have h1 : ((k t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
    exact ⟨n, by rw [← hn]; simp⟩
  have h01 : k 1 = k 0 - 1 := by
    have : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [AddCircle.coe_period]; rfl
    simp only [k, this, sub_zero]
  obtain ⟨t, ht⟩ : k 0 - 1 / 2 ∈ Set.range k :=
    mem_range_of_exists_le_of_exists_ge hk ⟨1, by rw [h01]; linarith⟩ ⟨0, by linarith⟩
  obtain ⟨n, hn⟩ := hint t
  obtain ⟨m, hm⟩ := hint 0
  rw [hn, hm] at ht
  have h2 : (2 * n : ℤ) = 2 * m - 1 := by
    have : (2 * n : ℝ) = 2 * m - 1 := by linarith
    exact_mod_cast this
  omega

/-- URU5jgTvjhU-9530 (2:38:50) [prop] There are nontrivial torsors: `ℝ → ℝ/ℤ`, under the constant
sheaf of groups `ℤ` on the circle. -/
@[buffalo "URU5jgTvjhU-9530"]
theorem circle_torsor_not_trivial : ¬ IsTrivialTorsor (constEt IntTr circ) line
    (constAct fun g _ => isQuotientCoveringMap_line.map_smul g) := by
  rw [trivial_iff_section circle_torsor]
  rintro ⟨s⟩
  exact no_section (Et.fn s) (Et.continuous_fn s) (Et.proj_fn s)

end Circle

section DirectImage

open scoped Obj

-- On sheaves of sets, only the monoidal structure given by finite products is used.
attribute [-instance] ObjectProperty.fullMonoidalSubcategory

/-- The equivalence between étale spaces and sheaves commutes with finite products. -/
instance secMonoidal (X : TopCat.{u}) : (secFunctor X).Monoidal :=
  have : PreservesFiniteLimits (secFunctor X) :=
    ⟨fun _ _ _ => (etaleEquivSheaf X).symm.toAdjunction.rightAdjoint_preservesLimits
      |>.preservesLimitsOfShape⟩
  Functor.Monoidal.ofChosenFiniteProducts _

/-- The stalks of a torsor are not empty. -/
lemma nonempty_stalk {Y : TopCat.{u}} {G P : TopCat.Sheaf (Type u) Y} [GrpObj G]
    {act : G ⊗ P ⟶ P} (h : IsSheafTorsor G P act) (y : Y) : Nonempty ((stalkAt Y y).obj P) := by
  obtain ⟨z, -⟩ := (epi_iff_surjective _).1 (h.map (stalkAt Y y)).epi PUnit.unit
  exact ⟨z⟩

/-- The map from the circle to the point. -/
abbrev circToPt : circ ⟶ TopCat.of PUnit.{1} := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

lemma isEmpty_stalk_pushforward :
    IsEmpty ((stalkAt (TopCat.of PUnit.{1}) PUnit.unit).obj
      ((TopCat.Sheaf.pushforward (Type 0) circToPt).obj ((secFunctor circ).obj line))) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨U, hU, s, -⟩ := TopCat.Presheaf.exists_germ_eq
    ((TopCat.Sheaf.pushforward (Type 0) circToPt).obj ((secFunctor circ).obj line)).presheaf z
  let s' : Sec line.obj ((Opens.map circToPt).obj U) := s
  have hι : Continuous fun x : circ => (⟨x, hU⟩ : (Opens.map circToPt).obj U) :=
    continuous_induced_rng.2 continuous_id
  exact no_section (fun x => s'.val x hU) (Continuous.comp s'.continuous hι)
    fun x => s'.proj_val x hU

/-- URU5jgTvjhU-21075 (5:51:15) [prop] The direct image of a torsor need not be a torsor, under any
sheaf of groups: the sheaf of sections of `ℝ → ℝ/ℤ` is a torsor under the constant sheaf `ℤ` on the
circle, and its direct image on the point, which is the empty set, is not a torsor. (That `f_*`
commutes with limits, hence sends group objects to group objects, is `Part02.pushforward_grp`.) -/
@[buffalo "URU5jgTvjhU-21075"]
theorem exists_pushforward_not_torsor :
    ∃ (X Y : TopCat.{0}) (f : X ⟶ Y) (G P : TopCat.Sheaf (Type 0) X) (_ : GrpObj G)
      (act : G ⊗ P ⟶ P), IsSheafTorsor G P act ∧
      ∀ (G' : TopCat.Sheaf (Type 0) Y) (_ : GrpObj G')
        (act' : G' ⊗ (TopCat.Sheaf.pushforward (Type 0) f).obj P ⟶
          (TopCat.Sheaf.pushforward (Type 0) f).obj P),
        ¬ IsSheafTorsor G' ((TopCat.Sheaf.pushforward (Type 0) f).obj P) act' := by
  have := secMonoidal circ
  have : (secFunctor circ).PreservesEpimorphisms :=
    have := (etaleEquivSheaf circ).isLeftAdjoint_functor
    Functor.preservesEpimorphisms_of_isLeftAdjoint (etaleEquivSheaf circ).functor
  refine ⟨circ, TopCat.of PUnit, circToPt, _, _, inferInstance, _,
    circle_torsor.map (secFunctor circ), fun G' _ act' h => ?_⟩
  exact not_nonempty_iff.2 isEmpty_stalk_pushforward (nonempty_stalk h PUnit.unit)

end DirectImage

end Buffalo.Topos.Torsor
