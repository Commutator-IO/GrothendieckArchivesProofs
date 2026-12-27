/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Algebra.Category.Grp.Colimits
public import Buffalo.CategoryTheory.GroupGeneration
import Grothendieck.Attr

/-!
# Buffalo, topos theory: `ℤ` does not strictly generate the category of abelian groups

A class of objects of a category is strictly generating, in the sense of 4gynb9uTEE4-386, if every
object is the colimit of a small diagram of objects of the class. We prove that `ℤ` is not strictly
generating in the category of abelian groups: the group of the `3`-adic integers is not the colimit
of any diagram whose values are all isomorphic to `ℤ`. The argument is ours: in such a colimit,
the images of two generators related by a chain of non zero arrows are proportional, and the
additive group `ℤ₃` is indecomposable but not of rank one. This is the last remark of entry
4gynb9uTEE4-13185 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 3:39:45
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-- An additive endomorphism of `ℤ_p` is a multiplication. -/
theorem padicInt_end (p : ℕ) [Fact p.Prime] (e : ℤ_[p] →+ ℤ_[p]) (x : ℤ_[p]) :
    e x = x * e 1 := by
  rw [← sub_eq_zero]
  by_contra h
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.2 h)
  refine hn.not_ge ?_
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
  have hx : x = (x.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * y := by rw [← hy]; ring
  have h₁ : e (x.appr n : ℤ_[p]) = x.appr n * e 1 := by
    rw [← nsmul_one, map_nsmul, nsmul_eq_mul, nsmul_one]
  have h₂ : e ((p : ℤ_[p]) ^ n * y) = (p : ℤ_[p]) ^ n * e y := by
    have := map_nsmul e (p ^ n) y
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at this
    exact this
  refine ⟨e y - y * e 1, ?_⟩
  conv_lhs => rw [hx, map_add, h₁, h₂]
  ring

/-- `-2` is a square in `ℤ₃`. -/
theorem exists_sq_eq_neg_two : ∃ s : ℤ_[3], s ^ 2 = -2 := by
  let F : Polynomial ℤ_[3] := .X ^ 2 + .C 2
  have h₁ : F.aeval (1 : ℤ_[3]) = 3 := by simp [F]; norm_num
  have h₂ : F.derivative.aeval (1 : ℤ_[3]) = 2 := by simp [F]; norm_num
  have h₃ : ‖(3 : ℤ_[3])‖ < 1 := PadicInt.norm_lt_one_iff_dvd _ |>.2 (dvd_of_eq (by norm_num))
  have h₄ : ‖(2 : ℤ_[3])‖ = 1 := by
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := 3) 2).not.2 (by norm_num)
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 (by exact_mod_cast this))
  obtain ⟨s, hs, -⟩ := hensels_lemma (F := F) (a := (1 : ℤ_[3])) (by
    rw [h₁, h₂, h₄, one_pow]
    exact h₃)
  refine ⟨s, ?_⟩
  have : s ^ 2 + 2 = 0 := by simpa [F] using hs
  linear_combination this

/-- The abelian groups isomorphic to `ℤ`. -/
def isIntAb : ObjectProperty AddCommGrpCat.{0} := fun G => Nonempty (ℤ ≃+ G)

/-- The free abelian groups. -/
def isFreeAb : ObjectProperty AddCommGrpCat.{0} := fun G => ∃ X : Type, Nonempty ((X →₀ ℤ) ≃+ G)

section Colimit

variable {J : Type w} [Category.{v} J] {G : AddCommGrpCat.{0}} (p : isIntAb.ColimitOfShape J G)

/-- A generator of the group `p.diag.obj j`, which is isomorphic to `ℤ`. -/
def gen (j : J) : p.diag.obj j := (p.prop_diag_obj j).some 1

theorem exists_eq_zsmul_gen (j : J) (x : p.diag.obj j) : ∃ n : ℤ, x = n • gen p j := by
  refine ⟨(p.prop_diag_obj j).some.symm x, ?_⟩
  rw [gen, ← map_zsmul, smul_eq_mul, mul_one, AddEquiv.apply_symm_apply]

/-- The relation « there is an arrow `i ⟶ j` which is not zero on `p.diag` ». -/
def NonzeroArrow (i j : J) : Prop :=
  ∃ (f : i ⟶ j) (n : ℤ), n ≠ 0 ∧ (p.diag.map f).hom (gen p i) = n • gen p j

/-- The image in the colimit of the generator of index `j`. -/
abbrev genImage (j : J) : G := (p.ι.app j).hom (gen p j)

theorem genImage_eq {i j : J} (f : i ⟶ j) {n : ℤ}
    (h : (p.diag.map f).hom (gen p i) = n • gen p j) : genImage p i = n • genImage p j := by
  have := ConcreteCategory.congr_hom (p.ι.naturality f) (gen p i)
  change (p.ι.app j).hom ((p.diag.map f).hom (gen p i)) = (p.ι.app i).hom (gen p i) at this
  rw [h, map_zsmul] at this
  exact this.symm

/-- Two generators related by a chain of non zero arrows have proportional images. -/
theorem proportional {i j : J} (h : Relation.EqvGen (NonzeroArrow p) i j) :
    ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • genImage p i = b • genImage p j := by
  induction h with
  | rel i j h =>
    obtain ⟨f, n, hn, h⟩ := h
    exact ⟨1, n, one_ne_zero, hn, by rw [one_smul, genImage_eq p f h]⟩
  | refl i => exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  | symm i j _ h =>
    obtain ⟨a, b, ha, hb, h⟩ := h
    exact ⟨b, a, hb, ha, h.symm⟩
  | trans i j k _ _ h h' =>
    obtain ⟨a, b, ha, hb, h⟩ := h
    obtain ⟨a', b', ha', hb', h'⟩ := h'
    refine ⟨a' * a, b * b', mul_ne_zero ha' ha, mul_ne_zero hb hb', ?_⟩
    rw [mul_smul, h, smul_comm, h', mul_smul]

/-- Two homomorphisms which agree on the images of the generators are equal. -/
theorem hom_ext_genImage {H : AddCommGrpCat.{0}} {f g : G ⟶ H}
    (h : ∀ j, f.hom (genImage p j) = g.hom (genImage p j)) : f = g := by
  refine p.isColimit.hom_ext (fun j => ?_)
  ext x
  obtain ⟨n, rfl⟩ := exists_eq_zsmul_gen p j x
  change f.hom ((p.ι.app j).hom _) = g.hom ((p.ι.app j).hom _)
  rw [map_zsmul, map_zsmul, map_zsmul, h]

open Classical in
/-- The projection of the colimit on the subgroup generated by the images of the generators related
to a given one by a chain of non zero arrows. -/
theorem exists_projection (j₀ : J) : ∃ e : G ⟶ G, ∀ j, e.hom (genImage p j) =
    if Relation.EqvGen (NonzeroArrow p) j j₀ then genImage p j else 0 := by
  let c : Cocone p.diag :=
    { pt := G
      ι :=
        { app := fun j => if Relation.EqvGen (NonzeroArrow p) j j₀ then p.ι.app j else 0
          naturality := fun i j f => by
            ext x
            obtain ⟨m, rfl⟩ := exists_eq_zsmul_gen p i x
            obtain ⟨n, hn⟩ := exists_eq_zsmul_gen p j ((p.diag.map f).hom (gen p i))
            change (if _ then p.ι.app j else 0 : p.diag.obj j ⟶ G).hom
              ((p.diag.map f).hom (m • gen p i)) =
                (if _ then p.ι.app i else 0 : p.diag.obj i ⟶ G).hom (m • gen p i)
            have hx := genImage_eq p f hn
            rw [map_zsmul, map_zsmul, map_zsmul, hn, map_zsmul]
            congr 1
            by_cases h0 : n = 0
            · rw [h0, zero_smul] at hx ⊢
              split_ifs
              · exact hx.symm
              · rfl
            · have hij : Relation.EqvGen (NonzeroArrow p) i j := .rel _ _ ⟨f, n, h0, hn⟩
              by_cases h : Relation.EqvGen (NonzeroArrow p) j j₀
              · rw [ite_eq_left h, ite_eq_left (hij.trans _ _ _ h)]
                exact hx.symm
              · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hij.symm _ _).trans _ _ _ h'))]
                exact smul_zero n } }
  refine ⟨p.isColimit.desc c, fun j => ?_⟩
  refine (ConcreteCategory.congr_hom (p.isColimit.fac c j) (gen p j)).trans ?_
  change AddCommGrpCat.Hom.hom (if _ then _ else _) (gen p j) = _
  split_ifs <;> rfl

end Colimit

/-- The group `ℤ₃` is not the colimit of a diagram of groups isomorphic to `ℤ`. -/
theorem not_colimitsOfShape_isIntAb (J : Type w) [Category.{v} J] :
    ¬ isIntAb.colimitsOfShape J (AddCommGrpCat.of ℤ_[3]) := by
  classical
  rintro ⟨p⟩
  -- some generator has a non zero image
  obtain ⟨j₀, h₀⟩ : ∃ j, genImage p j ≠ 0 := by
    by_contra! h
    have : (𝟙 (AddCommGrpCat.of ℤ_[3])) = 0 := hom_ext_genImage p (fun j => by rw [h j]; simp)
    exact one_ne_zero (α := ℤ_[3]) (ConcreteCategory.congr_hom this (1 : ℤ_[3]))
  -- the projection is the identity
  obtain ⟨e, he⟩ := exists_projection p j₀
  have he₁ (x : ℤ_[3]) : e.hom x = x := by
    have h := he j₀
    rw [ite_eq_left (.refl _)] at h
    have h' := padicInt_end 3 e.hom (genImage p j₀)
    have h1 : e.hom (1 : ℤ_[3]) = (1 : ℤ_[3]) := by
      have : (genImage p j₀ : ℤ_[3]) * e.hom (1 : ℤ_[3]) = (genImage p j₀ : ℤ_[3]) * 1 := by
        rw [mul_one]
        exact h'.symm.trans h
      exact mul_left_cancel₀ h₀ this
    exact (padicInt_end 3 e.hom x).trans (by rw [h1, mul_one])
  have hj (j : J) : ∃ a b : ℤ, a ≠ 0 ∧ a • genImage p j = b • genImage p j₀ := by
    by_cases h : Relation.EqvGen (NonzeroArrow p) j j₀
    · obtain ⟨a, b, ha, -, h⟩ := proportional p h
      exact ⟨a, b, ha, h⟩
    · have := he j
      rw [ite_eq_right h, he₁] at this
      exact ⟨1, 0, one_ne_zero, by rw [this, smul_zero, zero_smul]⟩
  -- hence every element is proportional to `genImage p j₀`
  let H : AddSubgroup ℤ_[3] :=
    { carrier := {x | ∃ a b : ℤ, a ≠ 0 ∧ a • x = b • (genImage p j₀ : ℤ_[3])}
      zero_mem' := ⟨1, 0, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a, b, ha, h⟩ ⟨a', b', ha', h'⟩
        refine ⟨a * a', a' * b + a * b', mul_ne_zero ha ha', ?_⟩
        rw [smul_add, mul_smul, smul_comm, h, mul_smul, h', add_smul, mul_smul, mul_smul]
      neg_mem' := by
        rintro x ⟨a, b, ha, h⟩
        exact ⟨a, -b, ha, by rw [smul_neg, h, neg_smul]⟩ }
  have hH (x : ℤ_[3]) : x ∈ H := by
    let q : AddCommGrpCat.of ℤ_[3] ⟶ AddCommGrpCat.of (ℤ_[3] ⧸ H) :=
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
    have hq : q = 0 := hom_ext_genImage p (fun j => (QuotientAddGroup.eq_zero_iff _).2 (hj j))
    exact (QuotientAddGroup.eq_zero_iff _).1 (ConcreteCategory.congr_hom hq x)
  obtain ⟨s, hs⟩ := exists_sq_eq_neg_two
  obtain ⟨a, m, ha, h₁⟩ := hH 1
  obtain ⟨b, n, hb, h₂⟩ := hH s
  generalize (genImage p j₀ : ℤ_[3]) = g at h₁ h₂
  simp only [zsmul_eq_mul, mul_one] at h₁ h₂
  have hm : m ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul] at h₁
    exact ha (by exact_mod_cast h₁)
  have h₃ : ((m * b : ℤ) : ℤ_[3]) * s = ((n * a : ℤ) : ℤ_[3]) := by
    push_cast
    rw [mul_assoc, h₂, h₁]
    ring
  have h₄ : (-2 : ℤ) * (m * b) ^ 2 = (n * a) ^ 2 := by
    have : ((-2 * (m * b) ^ 2 : ℤ) : ℤ_[3]) = ((n * a) ^ 2 : ℤ) := by
      rw [Int.cast_pow (n * a), ← h₃]
      have : (((m * b : ℤ) : ℤ_[3]) * s) ^ 2 = ((m * b : ℤ) : ℤ_[3]) ^ 2 * -2 := by
        rw [mul_pow, hs]
      rw [this]
      push_cast
      ring
    exact_mod_cast this
  have h₅ : 0 < (m * b) ^ 2 := by positivity
  nlinarith [sq_nonneg (n * a)]

/-- The free abelian group on `X` is the coproduct of `X` copies of `ℤ`. -/
theorem isFreeAb_colimit (G : AddCommGrpCat.{0}) (hG : isFreeAb G) :
    ∃ X : Type, isIntAb.colimitsOfShape (Discrete X) G := by
  classical
  obtain ⟨X, ⟨e⟩⟩ := hG
  let c : Cofan (fun _ : X => AddCommGrpCat.of ℤ) :=
    Cofan.mk G (fun x => AddCommGrpCat.ofHom (zmultiplesHom G (e (.single x 1))))
  have hc (x : X) : (c.inj x).hom (1 : ℤ) = e (.single x 1) := one_smul ℤ _
  let d (s : Cofan (fun _ : X => AddCommGrpCat.of ℤ)) : G →+ s.pt :=
    (Finsupp.liftAddHom (fun x => (s.inj x).hom)).comp e.symm.toAddMonoidHom
  have hd (s) (x : X) : d s (e (.single x 1)) = (s.inj x).hom (1 : ℤ) := by
    refine (congrArg (Finsupp.liftAddHom _) (e.symm_apply_apply _)).trans ?_
    exact Finsupp.liftAddHom_apply_single _ _ _
  have hcol : IsColimit c := by
    refine Cofan.IsColimit.mk c (fun s => AddCommGrpCat.ofHom (d s)) (fun s x => ?_)
      (fun s m hm => ?_)
    · refine AddCommGrpCat.hom_ext (AddMonoidHom.ext_int ?_)
      exact (congrArg (d s) (hc x)).trans (hd s x)
    · ext g
      obtain ⟨g, rfl⟩ := e.surjective g
      have : m.hom.comp e.toAddMonoidHom = (d s).comp e.toAddMonoidHom := by
        refine Finsupp.addHom_ext' (fun x => AddMonoidHom.ext_int ?_)
        refine Eq.trans ?_ (hd s x).symm
        rw [← hm x]
        exact congrArg m.hom (hc x).symm
      exact DFunLike.congr_fun this g
  exact ⟨X, ⟨
    { diag := _
      ι := c.ι
      isColimit := hcol
      prop_diag_obj := fun x => ⟨AddEquiv.refl _⟩ }⟩⟩

/-- Every abelian group is the coequalizer of two homomorphisms between free abelian groups. -/
theorem isFreeAb_presentation (G : AddCommGrpCat.{0}) :
    isFreeAb.colimitsOfShape WalkingParallelPair G := by
  classical
  let π : (G →₀ ℤ) →+ G := Finsupp.liftAddHom (fun x => zmultiplesHom G x)
  have hπ (x : G) : π (.single x 1) = x :=
    (Finsupp.liftAddHom_apply_single _ _ _).trans (one_smul ℤ x)
  let f : (π.ker →₀ ℤ) →+ (G →₀ ℤ) := Finsupp.liftAddHom (fun x => zmultiplesHom _ x.val)
  have hf (x : π.ker) : f (.single x 1) = x.val :=
    (Finsupp.liftAddHom_apply_single _ _ _).trans (one_smul ℤ x.val)
  let F : AddCommGrpCat.of (π.ker →₀ ℤ) ⟶ AddCommGrpCat.of (G →₀ ℤ) := AddCommGrpCat.ofHom f
  let P : AddCommGrpCat.of (G →₀ ℤ) ⟶ G := AddCommGrpCat.ofHom π
  have w : F ≫ P = 0 ≫ P := by
    refine AddCommGrpCat.hom_ext (Finsupp.addHom_ext' (fun x => AddMonoidHom.ext_int ?_))
    exact ((congrArg π (hf x)).trans x.property).trans (map_zero π).symm
  have hsurj : Function.Surjective π := fun x => ⟨.single x 1, hπ x⟩
  have hker (s : Cofork F 0) : π.ker ≤ s.π.hom.ker := fun x hx => by
    have h := ConcreteCategory.congr_hom s.condition (Finsupp.single (⟨x, hx⟩ : π.ker) (1 : ℤ))
    exact ((congrArg s.π.hom (hf ⟨x, hx⟩)).symm.trans h).trans (map_zero s.π.hom)
  let d (s : Cofork F 0) : G →+ s.pt := π.liftOfSurjective hsurj ⟨s.π.hom, hker s⟩
  have hd (s) (x) : d s (π x) = s.π.hom x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨s.π.hom, hker s⟩ x
  have hcol : IsColimit (Cofork.ofπ P w) := by
    refine Cofork.IsColimit.mk _ (fun s => AddCommGrpCat.ofHom (d s)) (fun s => ?_)
      (fun s m hm => ?_)
    · ext x
      exact hd s _
    · ext x
      obtain ⟨x, rfl⟩ := hsurj x
      exact (ConcreteCategory.congr_hom hm x).trans (hd s x).symm
  refine ⟨
    { diag := parallelPair F 0
      ι := (Cofork.ofπ P w).ι
      isColimit := hcol
      prop_diag_obj := ?_ }⟩
  rintro (_ | _)
  · exact ⟨_, ⟨AddEquiv.refl _⟩⟩
  · exact ⟨_, ⟨AddEquiv.refl _⟩⟩

/-- 4gynb9uTEE4-13185 (3:39:45) [cex] ... likewise in the category of abelian groups: `ℤ` is
strictly generating (in the sense of 4gynb9uTEE4-386) in the category of free abelian groups, which
are strictly generating in the category of abelian groups, and `ℤ` is not strictly generating
there. -/
@[buffalo "4gynb9uTEE4-13185"]
theorem strictlyGenerating_not_transitive_ab :
    StrictlyGenerating.{0} (isIntAb.inverseImage isFreeAb.ι) ∧ StrictlyGenerating.{0} isFreeAb ∧
      ¬ StrictlyGenerating.{0} isIntAb := by
  refine ⟨fun G => ?_, fun G => ⟨_, _, isFreeAb_presentation G⟩,
    fun h => ?_⟩
  · obtain ⟨X, ⟨p⟩⟩ := isFreeAb_colimit G.obj G.property
    have hZ (x) : isFreeAb (p.diag.obj x) := by
      obtain ⟨e⟩ := p.prop_diag_obj x
      exact ⟨Unit, ⟨(Finsupp.uniqueAddEquiv ()).trans e⟩⟩
    let F : Discrete X ⥤ isFreeAb.FullSubcategory := isFreeAb.lift p.diag hZ
    exact ⟨Discrete X, inferInstance, ⟨{
      diag := F
      ι := { app := fun j => ObjectProperty.homMk (p.ι.app j)
             naturality := fun i j f => ObjectProperty.hom_ext _ (p.ι.naturality f) }
      isColimit := isColimitOfReflects isFreeAb.ι p.isColimit
      prop_diag_obj := p.prop_diag_obj }⟩⟩
  · obtain ⟨J, _, h⟩ := h (AddCommGrpCat.of ℤ_[3])
    exact not_colimitsOfShape_isIntAb J h

end

end Buffalo.Topos.Envelope
