/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4RealCovering
import Grothendieck.Attr

/-!
# Folder 140-4, pages 224 to 226: the group `G~` of the lifts to the coverings of the circles

Page 224 attaches to a surface `X` and a discrete subset `I` the circles `𝕊ᵢ` of the half-lines of
the tangent planes at the points of `I`, their sum `𝕊` and the sum `𝕊~` of their universal
coverings. For a topological group `G` acting on `(X, I)`, page 225 defines the group `G~` of the
pairs `(u, ũ)` of `u ∈ G` and a lift `ũ` to `𝕊~` of its action on `𝕊`.

The surface is used only through the action of `G` on `𝕊`. Here `𝕊 = I × 𝕌` and `𝕊~ = I × ℝ`,
where `I` is a discrete space, and `G` acts on `𝕊` by a homomorphism `ρ` with `(u, x) ↦ ρ(u)x`
continuous. The parametrisation of the circles, that is their orientations and origins, is a choice
which the page does not make; its `T₀`, the module of orientation, becomes `ℤ`.

## Main results

* `Lifts`, `proj`: the group `G~` of (4) and its projection on `G`.
* `kerEquiv`, `proj_surjective`: the exact sequence (6), `1 → T₀^I → G~ → G → 1`; `torsor`: the
  lifts of `u` are a torsor under `T₀^I`.
* `conj_deck`, `exists_degree`: `G` acts on `T₀^I` by its action on `I` and signs, the orientation
  characters (margin of page 225).
* `isTopologicalGroup`, `isQuotientCoveringMap_proj`: `G~` is a topological group, and a covering of
  `G` with group `T₀^I`. The second is for `I` finite, as when `X` is compact.
* `tendsto_nhds_iff`: the topology is that of the convergence of `u` and of the uniform convergence
  of `ũ`, for `I` finite.
* `existsUnique_lift` (page 226, « NB »): a lift is given by the lifts of the images of origins.
* `slrtEquiv`: for `G = SL(2, ℝ)` and one circle, `G~` is the group `SL(2, ℝ)~` of page 228,
  `Folder140_4RealCovering.SLRt`. This is implicit on the page.

Not formalised: that a differentiable action on the surface gives a continuous action on `𝕊`, and
the Proposition of pages 225 and 226, the homomorphism (7) of extensions from `G~` to the special
Teichmüller group.

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 224–226,
  facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Lifts

open Folder140_4Covering Folder140_4RealCovering
open Topology Filter
open scoped MatrixGroups

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]

/-- The covering `𝕊~ = I × ℝ → 𝕊 = I × 𝕌`, by `t ↦ exp 2iπt` on each circle. -/
def covS (x : I × ℝ) : I × Circle := (x.1, cov x.2)

omit [DiscreteTopology I] in
lemma continuous_covS : Continuous (covS (I := I)) :=
  continuous_fst.prodMk (continuous_cov.comp continuous_snd)

lemma cov_surjective : Function.Surjective cov := by
  intro z
  refine ⟨(z : ℂ).arg / (2 * Real.pi), ?_⟩
  rw [cov_eq_exp, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

lemma cov_eq_iff (s t : ℝ) : cov s = cov t ↔ ∃ n : ℤ, s = t + n := by
  rw [← e_eq_iff]
  exact ⟨fun h => congrArg (fun w : Circle => (w : ℂ)) h, fun h => Circle.ext h⟩

lemma cov_add_intCast (t : ℝ) (n : ℤ) : cov (t + n) = cov t := (cov_eq_iff _ _).2 ⟨n, rfl⟩

/-- An automorphism of `𝕊` permutes the circles. -/
lemma fst_const (u : I × Circle ≃ₜ I × Circle) (i : I) (z w : Circle) :
    (u (i, z)).1 = (u (i, w)).1 := by
  have h : ∀ t s : ℝ, (u (i, cov t)).1 = (u (i, cov s)).1 := fun t s =>
    (continuous_fst.comp (u.continuous.comp (continuous_const.prodMk
      continuous_cov))).isConst_of_preconnectedSpace t s
  obtain ⟨t, rfl⟩ := cov_surjective z
  obtain ⟨s, rfl⟩ := cov_surjective w
  exact h t s

/-- The map `f` of `𝕊~` in itself is a lift of `u`. -/
def IsLiftS (u : I × Circle ≃ₜ I × Circle) (f : I × ℝ → I × ℝ) : Prop :=
  ∀ x, covS (f x) = u (covS x)

omit [DiscreteTopology I] in
/-- Two continuous lifts which agree at one point of each line are equal. -/
lemma isLiftS_unique {u : I × Circle ≃ₜ I × Circle} {f g : I × ℝ → I × ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : IsLiftS u f) (h' : IsLiftS u g) (t₀ : I → ℝ)
    (h0 : ∀ i, f (i, t₀ i) = g (i, t₀ i)) : f = g := by
  funext ⟨i, t⟩
  have key : (fun t => (f (i, t)).2) = fun t => (g (i, t)).2 := by
    refine isCoveringMap_cov.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun s => ?_) (t₀ i)
      (congrArg Prod.snd (h0 i))
    exact congrArg Prod.snd ((h (i, s)).trans (h' (i, s)).symm)
  have h1 : (covS (f (i, t))).1 = (covS (g (i, t))).1 := by rw [h, h']
  exact Prod.ext h1 (congrFun key t)

lemma exists_isLiftS (u : I × Circle ≃ₜ I × Circle) (t₀ y : I → ℝ)
    (h : ∀ i, cov (y i) = (u (i, cov (t₀ i))).2) :
    ∃ f : I × ℝ → I × ℝ, Continuous f ∧ IsLiftS u f ∧
      ∀ i, f (i, t₀ i) = ((u (i, 1)).1, y i) := by
  have key : ∀ i, ∃ F : C(ℝ, ℝ), F (t₀ i) = y i ∧ ∀ t, cov (F t) = (u (i, cov t)).2 := by
    intro i
    obtain ⟨F, ⟨h1, h2⟩, -⟩ := isCoveringMap_cov.existsUnique_continuousMap_lifts
      ⟨fun t => (u (i, cov t)).2, continuous_snd.comp (u.continuous.comp
        (continuous_const.prodMk continuous_cov))⟩ (t₀ i) (y i) (h i)
    exact ⟨F, h1, congrFun h2⟩
  choose F h1 h2 using key
  refine ⟨fun x => ((u (x.1, 1)).1, F x.1 x.2), ?_, fun x => ?_, fun i => Prod.ext rfl (h1 i)⟩
  · refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (continuous_const (y := (u (i, 1)).1)).prodMk (F i).continuous
  · exact Prod.ext (fst_const u x.1 _ _) (h2 x.1 x.2)

/-- There is a homeomorphism which lifts `u`, with given values `yᵢ` over the images of the
origins `t₀ᵢ`. -/
lemma exists_homeo_isLiftS (u : I × Circle ≃ₜ I × Circle) (t₀ y : I → ℝ)
    (h : ∀ i, cov (y i) = (u (i, cov (t₀ i))).2) :
    ∃ f : I × ℝ ≃ₜ I × ℝ, IsLiftS u f ∧ ∀ i, f (i, t₀ i) = ((u (i, 1)).1, y i) := by
  let s : I → I := fun j => (u.symm (j, 1)).1
  have hs : ∀ j, (u (s j, 1)).1 = j := by
    intro j
    rw [fst_const u (s j) 1 (u.symm (j, 1)).2]
    exact congrArg Prod.fst (u.apply_symm_apply (j, 1))
  have hs' : ∀ i, s (u (i, 1)).1 = i := by
    intro i
    change (u.symm ((u (i, 1)).1, 1)).1 = i
    rw [fst_const u.symm _ 1 (u (i, 1)).2]
    exact congrArg Prod.fst (u.symm_apply_apply (i, 1))
  have hsy : ∀ j, (j, cov (y (s j))) = u (s j, cov (t₀ (s j))) := fun j =>
    Prod.ext ((hs j).symm.trans (fst_const u _ _ _)) (h (s j))
  obtain ⟨f, hf, hf1, hf2⟩ := exists_isLiftS u t₀ y h
  obtain ⟨g, hg, hg1, hg2⟩ := exists_isLiftS u.symm (fun j => y (s j)) (fun j => t₀ (s j))
    fun j => by rw [hsy, Homeomorph.symm_apply_apply]
  have hid : IsLiftS (Homeomorph.refl (I × Circle)) id := fun _ => rfl
  have h1 : g ∘ f = id := by
    refine isLiftS_unique (u := Homeomorph.refl _) (hg.comp hf) continuous_id (fun x => ?_) hid
      t₀ fun i => ?_
    · change covS (g (f x)) = covS x
      rw [hg1, hf1, Homeomorph.symm_apply_apply]
    · change g (f (i, t₀ i)) = (i, t₀ i)
      have h2 := hg2 (u (i, 1)).1
      rw [hs' i] at h2
      rw [hf2, h2]
      exact Prod.ext (hs' i) rfl
  have h2 : f ∘ g = id := by
    refine isLiftS_unique (u := Homeomorph.refl _) (hf.comp hg) continuous_id (fun x => ?_) hid
      (fun j => y (s j)) fun j => ?_
    · change covS (f (g x)) = covS x
      rw [hf1, hg1, Homeomorph.apply_symm_apply]
    · change f (g (j, y (s j))) = (j, y (s j))
      rw [hg2]
      exact (hf2 (s j)).trans (Prod.ext (hs j) rfl)
  exact ⟨⟨⟨f, g, congrFun h1, congrFun h2⟩, hf, hg⟩, hf1, hf2⟩

/-! ## The group `G~` -/

variable {G : Type*} [Group G] (ρ : G →* (I × Circle ≃ₜ I × Circle))

/-- The group `G~` of (4), page 225: the pairs `(u, ũ)` of an element `u` of `G` and an
automorphism `ũ` of `𝕊~` which lifts the action of `u` on `𝕊`. -/
@[montpellier "140-4, 225"]
def Lifts : Subgroup (G × (I × ℝ ≃ₜ I × ℝ)) where
  carrier := {p | IsLiftS (ρ p.1) p.2}
  one_mem' := fun x => by
    change covS x = ρ 1 (covS x)
    rw [map_one]
    rfl
  mul_mem' {p q} hp hq x := by
    change covS (p.2 (q.2 x)) = ρ (p.1 * q.1) (covS x)
    rw [hp, hq, map_mul]
    rfl
  inv_mem' {p} hp x := by
    change covS (p.2.symm x) = ρ p.1⁻¹ (covS x)
    have h := hp (p.2.symm x)
    rw [Homeomorph.apply_symm_apply] at h
    rw [h, map_inv]
    exact ((ρ p.1).symm_apply_apply _).symm

namespace Lifts

variable {ρ}

/-- The projection `G~ → G`. -/
def proj : Lifts ρ →* G := (MonoidHom.fst _ _).comp (Lifts ρ).subtype

/-- The lift `ũ` of an element of `G~`. -/
def lift (p : Lifts ρ) : I × ℝ ≃ₜ I × ℝ := p.val.2

omit [DiscreteTopology I] in
lemma isLiftS_lift (p : Lifts ρ) : IsLiftS (ρ (proj p)) (lift p) := p.property

omit [DiscreteTopology I] in
@[simp] lemma lift_one (x : I × ℝ) : lift (1 : Lifts ρ) x = x := rfl

omit [DiscreteTopology I] in
@[simp] lemma lift_mul (p q : Lifts ρ) (x : I × ℝ) : lift (p * q) x = lift p (lift q x) := rfl

omit [DiscreteTopology I] in
lemma lift_inv (p : Lifts ρ) (x : I × ℝ) : lift p⁻¹ x = (lift p).symm x := rfl

omit [DiscreteTopology I] in
lemma ext' {p q : Lifts ρ} (h1 : proj p = proj q) (t₀ : I → ℝ)
    (h2 : ∀ i, lift p (i, t₀ i) = lift q (i, t₀ i)) : p = q := by
  refine Subtype.ext (Prod.ext h1 (Homeomorph.ext (congrFun ?_)))
  refine isLiftS_unique (lift p).continuous (lift q).continuous (isLiftS_lift p) ?_ t₀ h2
  rw [h1]
  exact isLiftS_lift q

lemma fst_lift (p : Lifts ρ) (i : I) (t : ℝ) (z : Circle) :
    (lift p (i, t)).1 = (ρ (proj p) (i, z)).1 :=
  (congrArg Prod.fst (isLiftS_lift p (i, t))).trans (fst_const _ _ _ _)

/-- Page 226, « NB »: origins `tᵢ` of the lines being chosen, for `u ∈ G` a lift is given by the
points `yᵢ` over the images by `u` of the origins, which are arbitrary. The page takes the origins
on the circles; one must also choose points over them, here the `tᵢ`. -/
@[montpellier "140-4, 226"]
theorem existsUnique_lift (u : G) (t₀ : I → ℝ) (y : I → I × ℝ)
    (h : ∀ i, covS (y i) = ρ u (i, cov (t₀ i))) :
    ∃! p : Lifts ρ, proj p = u ∧ ∀ i, lift p (i, t₀ i) = y i := by
  obtain ⟨f, hf, hf'⟩ := exists_homeo_isLiftS (ρ u) t₀ (fun i => (y i).2) fun i =>
    congrArg Prod.snd (h i)
  have h2 : ∀ i, f (i, t₀ i) = y i := fun i => (hf' i).trans
    (Prod.ext ((fst_const _ _ _ _).trans (congrArg Prod.fst (h i)).symm) rfl)
  refine ⟨⟨(u, f), hf⟩, ⟨rfl, h2⟩, fun q hq => ext' hq.1 t₀ fun i => ?_⟩
  rw [hq.2]
  exact (h2 i).symm

/-- Every `u ∈ G` has a lift: `G~ → G` is surjective, sequence (6) of page 225. -/
@[montpellier "140-4, 225"]
lemma proj_surjective : Function.Surjective (proj (ρ := ρ)) := by
  intro u
  choose y hy using fun i : I => cov_surjective (ρ u (i, cov 0)).2
  obtain ⟨p, hp, -⟩ := existsUnique_lift u (fun _ => 0) (fun i => ((ρ u (i, cov 0)).1, y i))
    fun i => Prod.ext rfl (hy i)
  exact ⟨p, hp.1⟩

/-! ## The kernel `T₀^I` -/

/-- `n ∈ ℤ^I` acts on `𝕊~` by the translations `t ↦ t + nᵢ`. -/
def deckHomeo (n : I → ℤ) : I × ℝ ≃ₜ I × ℝ where
  toFun x := (x.1, x.2 + n x.1)
  invFun x := (x.1, x.2 - n x.1)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    fun_prop
  continuous_invFun := by
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    fun_prop

/-- The group `T₀^I = ℤ^I` in `G~`. -/
def deck : Multiplicative (I → ℤ) →* Lifts ρ where
  toFun n := ⟨(1, deckHomeo n.toAdd), fun x => by
    change (x.1, cov (x.2 + n.toAdd x.1)) = ρ 1 (covS x)
    rw [map_one]
    exact Prod.ext rfl (cov_add_intCast _ _)⟩
  map_one' := by
    refine ext' rfl (fun _ => 0) fun i => Prod.ext rfl ?_
    change (0 : ℝ) + ((0 : ℤ) : ℝ) = 0
    simp
  map_mul' m n := by
    refine ext' (one_mul (1 : G)).symm (fun _ => 0) fun i => Prod.ext rfl ?_
    change (0 : ℝ) + ((m.toAdd i + n.toAdd i : ℤ) : ℝ) = 0 + n.toAdd i + m.toAdd i
    push_cast
    ring

lemma proj_deck (n : Multiplicative (I → ℤ)) : proj (deck (ρ := ρ) n) = 1 := rfl

lemma lift_deck (n : Multiplicative (I → ℤ)) (x : I × ℝ) :
    lift (deck (ρ := ρ) n) x = (x.1, x.2 + n.toAdd x.1) := rfl

lemma deck_injective : Function.Injective (deck (ρ := ρ)) := by
  intro m n h
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  have := congrArg (fun p => (lift p (i, 0)).2) h
  simp only [lift_deck, zero_add] at this
  exact_mod_cast this

lemma exists_deck {p : Lifts ρ} (hp : proj p = 1) : ∃ n, deck n = p := by
  have h : ∀ i, ∃ n : ℤ, lift p (i, 0) = (i, (0 : ℝ) + n) := by
    intro i
    have h1 := isLiftS_lift p (i, 0)
    rw [hp, map_one] at h1
    obtain ⟨n, hn⟩ := (cov_eq_iff _ _).1 (congrArg Prod.snd h1)
    have h2 : (lift p (i, 0)).1 = i := congrArg Prod.fst h1
    exact ⟨n, Prod.ext h2 hn⟩
  choose n hn using h
  exact ⟨.ofAdd n, ext' hp.symm (fun _ => 0) fun i => (hn i).symm⟩

/-- The kernel of `G~ → G` is `T₀^I`, sequence (6) of page 225. -/
@[montpellier "140-4, 225"]
def kerEquiv : Multiplicative (I → ℤ) ≃* (proj (ρ := ρ)).ker :=
  MulEquiv.ofBijective (deck.codRestrict _ proj_deck)
    ⟨fun _ _ h => deck_injective (congrArg Subtype.val h), fun p => by
      obtain ⟨n, hn⟩ := exists_deck p.property
      exact ⟨n, Subtype.ext hn⟩⟩

/-- The set of the lifts of `u` is a torsor under `T₀^I`, page 225. -/
@[montpellier "140-4, 225"]
theorem torsor (p q : Lifts ρ) (h : proj p = proj q) :
    ∃! n : Multiplicative (I → ℤ), q = deck n * p := by
  obtain ⟨n, hn⟩ := exists_deck (p := q * p⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
  refine ⟨n, (by rw [hn, inv_mul_cancel_right] : q = deck n * p),
    fun m (hm : q = deck m * p) => deck_injective (ρ := ρ) ?_⟩
  rw [hn, hm, mul_inv_cancel_right]

/-! ## The orientation characters -/

/-- For `ũ` a lift, `ũ(i, t + n) = ũ(i, t) + dn` with `d = ±1`; `d = 1` if `ũ` is increasing on the
line `i`, that is if `u` respects the orientations of the circles `i` and `u(i)`. -/
theorem exists_degree (p : Lifts ρ) (i : I) : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
    (∀ (t : ℝ) (n : ℤ), lift p (i, t + n) = ((lift p (i, t)).1, (lift p (i, t)).2 + d * n)) ∧
      (d = 1 ↔ StrictMono fun t => (lift p (i, t)).2) := by
  have key : ∀ (q : Lifts ρ) (i : I), ∃ d : ℤ, ∀ t : ℝ,
      (lift q (i, t + 1)).2 = (lift q (i, t)).2 + d := by
    intro q i
    have h : ∀ t : ℝ, ∃ d : ℤ, (lift q (i, t + 1)).2 = (lift q (i, t)).2 + d := by
      intro t
      rw [← cov_eq_iff]
      have h1 := congrArg Prod.snd (isLiftS_lift q (i, t + 1))
      have h2 := congrArg Prod.snd (isLiftS_lift q (i, t))
      have h3 : covS (i, t + 1) = covS (i, t) :=
        Prod.ext rfl ((congrArg (fun a : ℝ => cov (t + a)) Int.cast_one.symm).trans
          (cov_add_intCast t 1))
      rw [h3, ← h2] at h1
      exact h1
    choose d hd using h
    have hc : Continuous d := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      have : (fun k : ℤ => (k : ℝ)) ∘ d =
          fun t => (lift q (i, t + 1)).2 - (lift q (i, t)).2 := by
        funext t
        rw [hd t]
        simp
      rw [this]
      exact Continuous.sub (by fun_prop) (by fun_prop)
    exact ⟨d 0, fun t => by rw [hd t, hc.isConst_of_preconnectedSpace t 0]⟩
  have key2 : ∀ (q : Lifts ρ) (i : I) (d : ℤ),
      (∀ t : ℝ, (lift q (i, t + 1)).2 = (lift q (i, t)).2 + d) → ∀ (n : ℤ) (t : ℝ),
      (lift q (i, t + n)).2 = (lift q (i, t)).2 + d * n := by
    intro q i d hd n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro t
      push_cast at ih ⊢
      rw [← add_assoc, hd, ih]
      ring
    | pred k ih =>
      intro t
      have h1 := hd (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))
      have h2 := ih t
      push_cast at h1 h2 ⊢
      rw [show t + (-(k : ℝ) - 1) + 1 = t + -k by ring, h2] at h1
      linarith
  obtain ⟨d, hd⟩ := key p i
  have hd' := key2 p i d hd
  obtain ⟨c, hc⟩ := key p⁻¹ (lift p (i, 0)).1
  have hc' := key2 p⁻¹ _ c hc
  have hdc : d * c = 1 := by
    have h1 := hc' d (lift p (i, 0)).2
    have h2 := hd 0
    have h3 : (lift p (i, 0 + 1)) = ((lift p (i, 0)).1, (lift p (i, 0)).2 + d) :=
      Prod.ext ((fst_lift p i _ 1).trans (fst_lift p i _ 1).symm) h2
    rw [← h3, lift_inv, lift_inv, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h1
    have h4 : (0 : ℝ) + 1 = 0 + c * d := h1
    have h5 : (1 : ℝ) = c * d := by linarith
    rw [mul_comm]
    exact_mod_cast h5.symm
  have hd1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one c hdc)
  refine ⟨d, hd1, fun t n => Prod.ext ((fst_lift p i _ 1).trans (fst_lift p i _ 1).symm)
    (hd' n t), ?_⟩
  have hinj : Function.Injective fun t => (lift p (i, t)).2 := by
    intro s t hst
    have h1 : lift p (i, s) = lift p (i, t) :=
      Prod.ext ((fst_lift p i _ 1).trans (fst_lift p i _ 1).symm) hst
    exact congrArg Prod.snd ((lift p).injective h1)
  have h0 := hd 0
  rw [zero_add] at h0
  constructor
  · rintro rfl
    refine (Continuous.strictMono_of_inj (by fun_prop) hinj).resolve_right fun h => ?_
    have h1 : (lift p (i, 1)).2 < (lift p (i, 0)).2 := h zero_lt_one
    rw [h0] at h1
    norm_num at h1
  · intro h
    refine hd1.resolve_right fun hd2 => ?_
    have h1 : (lift p (i, 0)).2 < (lift p (i, 1)).2 := h zero_lt_one
    rw [h0, hd2] at h1
    norm_num at h1

/-- The degree `±1` of `p` on the circle `i`. -/
def degree (p : Lifts ρ) (i : I) : ℤ := (exists_degree p i).choose

lemma degree_eq (p : Lifts ρ) (i : I) : degree p i = 1 ∨ degree p i = -1 :=
  (exists_degree p i).choose_spec.1

lemma lift_add (p : Lifts ρ) (i : I) (t : ℝ) (n : ℤ) :
    lift p (i, t + n) = ((lift p (i, t)).1, (lift p (i, t)).2 + degree p i * n) :=
  (exists_degree p i).choose_spec.2.1 t n

lemma degree_eq_one_iff (p : Lifts ρ) (i : I) :
    degree p i = 1 ↔ StrictMono fun t => (lift p (i, t)).2 :=
  (exists_degree p i).choose_spec.2.2

/-- The degree depends on `u` only. -/
lemma degree_congr {p q : Lifts ρ} (h : proj p = proj q) (i : I) : degree p i = degree q i := by
  obtain ⟨n, hn, -⟩ := torsor p q h
  have h1 := lift_add q i 0 1
  have h2 := lift_add p i 0 1
  rw [hn, lift_mul, lift_mul, lift_deck, lift_deck, h2] at h1
  have h3 := congrArg Prod.snd h1
  simp only [Int.cast_one, mul_one] at h3
  have h4 : (degree p i : ℝ) = degree (deck n * p) i := by linarith
  rw [← hn] at h4
  exact_mod_cast h4

/-- « NB » in the margin of page 225: `G` acts on `T₀^I` by the orientation characters. For `p`
over `u`, `p·n·p⁻¹ = m` where `m` has at `u(i)` the coordinate `±nᵢ`, with the sign `+` if `u`
respects the orientations of the circles `i` and `u(i)` (`degree_eq_one_iff`). -/
@[montpellier "140-4, 225"]
theorem conj_deck (p : Lifts ρ) (m n : I → ℤ)
    (h : ∀ i, m (ρ (proj p) (i, 1)).1 = degree p i * n i) :
    p * deck (.ofAdd n) * p⁻¹ = deck (.ofAdd m) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine ext' (by rw [map_mul, map_mul, proj_deck, proj_deck, one_mul, mul_one]) (fun _ => 0)
    fun i => ?_
  rw [lift_mul, lift_mul, lift_deck, lift_deck]
  change lift p (i, 0 + (n i : ℝ)) = _
  rw [lift_add]
  refine Prod.ext rfl ?_
  change _ = (lift p (i, 0)).2 + (m (lift p (i, 0)).1 : ℝ)
  rw [fst_lift p i 0 1, h]
  push_cast
  rfl

/-! ## The topology -/

variable [TopologicalSpace G]

/-- The coarsest topology for which `u` and the `ũ(i, 0)` are continuous. See `tendsto_nhds_iff`. -/
instance : TopologicalSpace (Lifts ρ) :=
  TopologicalSpace.induced (fun p => (proj p, fun i => lift p (i, 0))) inferInstance

omit [DiscreteTopology I] in
lemma continuous_pair : Continuous fun p : Lifts ρ => (proj p, fun i => lift p (i, 0)) :=
  continuous_induced_dom

omit [DiscreteTopology I] in
lemma continuous_proj : Continuous (proj (ρ := ρ)) :=
  (continuous_fst (X := G) (Y := I → I × ℝ)).comp continuous_pair

omit [DiscreteTopology I] in
lemma continuous_origin (i : I) : Continuous fun p : Lifts ρ => lift p (i, 0) :=
  (continuous_apply i).comp ((continuous_snd (X := G) (Y := I → I × ℝ)).comp continuous_pair)

/-- The action of `G~` on `𝕊~` is continuous, if that of `G` on `𝕊` is. -/
theorem continuous_eval (hρ : Continuous fun q : G × (I × Circle) => ρ q.1 q.2) :
    Continuous fun q : Lifts ρ × (I × ℝ) => lift q.1 q.2 := by
  let γ : unitInterval × (Lifts ρ × (I × ℝ)) → I × ℝ := fun q => (q.2.2.1, q.1 * q.2.2.2)
  have hγ : Continuous γ := by fun_prop
  let f : unitInterval × (Lifts ρ × (I × ℝ)) → Circle := fun q => (ρ (proj q.2.1) (covS (γ q))).2
  have hf : Continuous f :=
    continuous_snd.comp (hρ.comp ((continuous_proj.comp (continuous_fst.comp
      continuous_snd)).prodMk (continuous_covS.comp hγ)))
  have hg : Continuous fun q : unitInterval × (Lifts ρ × (I × ℝ)) => (lift q.2.1 (γ q)).2 := by
    refine isCoveringMap_cov.isLocalHomeomorph.continuous_lift isCoveringMap_cov.isSeparatedMap
      ⟨f, hf⟩ ?_ ?_ ?_
    · funext q
      exact congrArg Prod.snd (isLiftS_lift q.2.1 (γ q))
    · have h : (fun a : Lifts ρ × (I × ℝ) => (lift a.1 (γ (0, a))).2) =
          fun a => (lift a.1 (a.2.1, 0)).2 := by
        funext a
        change (lift a.1 (a.2.1, ((0 : unitInterval) : ℝ) * a.2.2)).2 = _
        rw [Set.Icc.coe_zero, zero_mul]
      rw [h]
      have h1 : Continuous fun a : I × Lifts ρ => (lift a.2 (a.1, 0)).2 :=
        continuous_prod_of_discrete_left.2 fun i => continuous_snd.comp (continuous_origin i)
      exact h1.comp (by fun_prop : Continuous fun a : Lifts ρ × (I × ℝ) => (a.2.1, a.1))
    · exact fun a => continuous_snd.comp ((lift a.1).continuous.comp (by fun_prop))
  suffices h : Continuous (fun q : Lifts ρ × (I × ℝ) => (lift q.1 q.2).1) ∧
      Continuous (fun q : Lifts ρ × (I × ℝ) => (lift q.1 q.2).2) from h.1.prodMk h.2
  constructor
  · have h : (fun q : Lifts ρ × (I × ℝ) => (lift q.1 q.2).1) =
        fun q => (ρ (proj q.1) (covS q.2)).1 :=
      funext fun q => congrArg Prod.fst (isLiftS_lift q.1 q.2)
    rw [h]
    exact continuous_fst.comp (hρ.comp ((continuous_proj.comp continuous_fst).prodMk
      (continuous_covS.comp continuous_snd)))
  · have h : (fun q : Lifts ρ × (I × ℝ) => (lift q.1 q.2).2) =
        fun q => (lift q.1 (γ (1, q))).2 := by
      funext q
      change _ = (lift q.1 (q.2.1, ((1 : unitInterval) : ℝ) * q.2.2)).2
      rw [Set.Icc.coe_one, one_mul]
    rw [h]
    exact hg.comp (by fun_prop : Continuous fun q : Lifts ρ × (I × ℝ) => ((1 : unitInterval), q))

/-- `G~` is a topological group. -/
theorem isTopologicalGroup [IsTopologicalGroup G]
    (hρ : Continuous fun q : G × (I × Circle) => ρ q.1 q.2) : IsTopologicalGroup (Lifts ρ) where
  continuous_mul := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_pi fun i => ?_))
    · change Continuous fun q : Lifts ρ × Lifts ρ => proj (q.1 * q.2)
      simp only [map_mul]
      exact (continuous_proj.comp continuous_fst).mul (continuous_proj.comp continuous_snd)
    · exact (continuous_eval hρ).comp (continuous_fst.prodMk
        ((continuous_origin i).comp continuous_snd))
  continuous_inv := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_pi fun i => ?_))
    · change Continuous fun q : Lifts ρ => proj q⁻¹
      simp only [map_inv]
      exact continuous_proj.inv
    · change Continuous fun q : Lifts ρ => (lift q).symm (i, 0)
      rw [continuous_iff_continuousAt]
      intro q
      obtain ⟨⟨j, y⟩, hx⟩ : ∃ x, (lift q).symm (i, 0) = x := ⟨_, rfl⟩
      have hq : lift q (j, y) = (i, 0) := by rw [← hx, Homeomorph.apply_symm_apply]
      have hev : ∀ t : ℝ, Continuous fun p : Lifts ρ => lift p (j, t) := fun t =>
        (continuous_eval hρ).comp (by fun_prop : Continuous fun p : Lifts ρ => (p, (j, t)))
      have h1 : ∀ᶠ p : Lifts ρ in 𝓝 q, (lift p (j, y)).1 = i :=
        (continuous_fst.comp (hev y)).continuousAt.eventually_mem
          (s := {i}) ((isOpen_discrete _).mem_nhds (congrArg Prod.fst hq))
      have key : ∀ ε > 0, ∀ᶠ p : Lifts ρ in 𝓝 q, ∃ t ∈ Set.Icc (y - ε) (y + ε),
          (lift p).symm (i, 0) = (j, t) := by
        intro ε hε
        have h2 : (lift q (j, y - ε)).2 * (lift q (j, y + ε)).2 < 0 := by
          have h0 : (lift q (j, y)).2 = 0 := congrArg Prod.snd hq
          have hinj : Function.Injective fun t => (lift q (j, t)).2 := by
            intro s t hst
            have h1 : lift q (j, s) = lift q (j, t) :=
              Prod.ext ((fst_lift q j _ 1).trans (fst_lift q j _ 1).symm) hst
            exact congrArg Prod.snd ((lift q).injective h1)
          rcases Continuous.strictMono_of_inj (by fun_prop) hinj with h | h
          · have h3 : (lift q (j, y - ε)).2 < (lift q (j, y)).2 := h (by linarith)
            have h4 : (lift q (j, y)).2 < (lift q (j, y + ε)).2 := h (by linarith)
            rw [h0] at h3 h4
            exact mul_neg_of_neg_of_pos h3 h4
          · have h3 : (lift q (j, y)).2 < (lift q (j, y - ε)).2 := h (by linarith)
            have h4 : (lift q (j, y + ε)).2 < (lift q (j, y)).2 := h (by linarith)
            rw [h0] at h3 h4
            exact mul_neg_of_pos_of_neg h3 h4
        have h3 : ∀ᶠ p : Lifts ρ in 𝓝 q, (lift p (j, y - ε)).2 * (lift p (j, y + ε)).2 < 0 :=
          ((continuous_snd.comp (hev _)).mul (continuous_snd.comp
            (hev _))).continuousAt.eventually_lt_const h2
        filter_upwards [h1, h3] with p hp hp'
        have h4 : (0 : ℝ) ∈ Set.uIcc (lift p (j, y - ε)).2 (lift p (j, y + ε)).2 := by
          rw [Set.mem_uIcc]
          rcases mul_neg_iff.1 hp' with h | h
          · exact Or.inr ⟨h.2.le, h.1.le⟩
          · exact Or.inl ⟨h.1.le, h.2.le⟩
        obtain ⟨t, ht, h5⟩ := intermediate_value_uIcc (f := fun t => (lift p (j, t)).2)
          (by fun_prop) h4
        rw [Set.uIcc_of_le (by linarith)] at ht
        refine ⟨t, ht, (Homeomorph.symm_apply_eq _).2 (Prod.ext ?_ h5.symm)⟩
        exact (hp.symm.trans (fst_lift p j _ 1)).trans (fst_lift p j _ 1).symm
      change Tendsto _ _ (𝓝 ((lift q).symm (i, 0)))
      rw [hx, nhds_prod_eq, tendsto_prod_iff']
      constructor
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [key 1 one_pos] with p ⟨t, _, ht⟩
        rw [ht]
      · refine Metric.tendsto_nhds.2 fun ε hε => ?_
        filter_upwards [key (ε / 2) (by linarith)] with p ⟨t, ht, ht'⟩
        rw [ht', Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]

/-! ## The covering `G~ → G` -/

variable [Finite I]

instance : DiscreteTopology (proj (ρ := ρ)).ker := by
  refine DiscreteTopology.of_continuous_injective (β := I → ℤ)
    (f := fun p => (kerEquiv.symm p).toAdd) (continuous_pi fun i => ?_) fun p q h =>
      kerEquiv.symm.injective (Multiplicative.toAdd.injective h)
  rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
  have h : (fun k : ℤ => (k : ℝ)) ∘ (fun p : (proj (ρ := ρ)).ker => (kerEquiv.symm p).toAdd i) =
      fun p => (lift p.val (i, 0)).2 := by
    funext p
    obtain ⟨n, rfl⟩ := kerEquiv.surjective p
    rw [Function.comp_apply, MulEquiv.symm_apply_apply]
    change _ = (0 : ℝ) + n.toAdd i
    rw [zero_add]
  rw [h]
  exact continuous_snd.comp ((continuous_origin i).comp continuous_subtypeVal)

lemma isOpenMap_proj (hρ : Continuous fun q : G × (I × Circle) => ρ q.1 q.2) :
    IsOpenMap (proj (ρ := ρ)) := by
  rw [isOpenMap_iff_nhds_le]
  intro p
  choose e he he' using fun i => isCoveringMap_cov.isLocalHomeomorph (lift p (i, 0)).2
  let c : I → G → Circle := fun i u => (ρ u (i, cov 0)).2
  have hc : ∀ i, Continuous (c i) := fun i =>
    continuous_snd.comp (hρ.comp (by fun_prop : Continuous fun u : G => (u, (i, cov 0))))
  have hcp : ∀ i, c i (proj p) = e i (lift p (i, 0)).2 := fun i => by
    rw [← he' i]
    exact (congrArg Prod.snd (isLiftS_lift p (i, 0))).symm
  have hct : ∀ i, c i (proj p) ∈ (e i).target := fun i => by
    rw [hcp]
    exact (e i).map_source (he i)
  have hev : ∀ᶠ u in 𝓝 (proj p), ∀ i, c i u ∈ (e i).target :=
    eventually_all.2 fun i => (hc i).continuousAt.eventually_mem
      ((e i).open_target.mem_nhds (hct i))
  have hex : ∀ u, ∃ q : Lifts ρ, (∀ i, c i u ∈ (e i).target) → proj q = u ∧
      ∀ i, lift q (i, 0) = ((ρ u (i, cov 0)).1, (e i).symm (c i u)) := by
    intro u
    by_cases h : ∀ i, c i u ∈ (e i).target
    · obtain ⟨q, hq, -⟩ := existsUnique_lift u (fun _ => 0)
        (fun i => ((ρ u (i, cov 0)).1, (e i).symm (c i u))) fun i => Prod.ext rfl (by
          exact (congrFun (he' i) _).trans ((e i).right_inv (h i)))
      exact ⟨q, fun _ => hq⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose S hS using hex
  have hSp : Tendsto S (𝓝 (proj p)) (𝓝 p) := by
    rw [nhds_induced, tendsto_comap_iff, nhds_prod_eq, tendsto_prod_iff']
    constructor
    · refine tendsto_id.congr' ?_
      filter_upwards [hev] with u hu
      exact (hS u hu).1.symm
    · refine tendsto_pi_nhds.2 fun i => ?_
      have h1 : Tendsto (fun u => ((ρ u (i, cov 0)).1, (e i).symm (c i u))) (𝓝 (proj p))
          (𝓝 (lift p (i, 0))) := by
        rw [nhds_prod_eq, tendsto_prod_iff']
        constructor
        · rw [fst_lift p i 0 (cov 0)]
          exact (continuous_fst.comp (hρ.comp (by fun_prop :
            Continuous fun u : G => (u, (i, cov 0))))).tendsto _
        · have h2 := ((e i).continuousAt_symm (hct i)).tendsto.comp (hc i).continuousAt.tendsto
          rwa [hcp, (e i).left_inv (he i)] at h2
      refine h1.congr' ?_
      filter_upwards [hev] with u hu
      exact ((hS u hu).2 i).symm
  calc 𝓝 (proj p) = map (proj ∘ S) (𝓝 (proj p)) := by
        refine (map_id.symm.trans (Filter.map_congr ?_))
        filter_upwards [hev] with u hu
        exact (hS u hu).1.symm
    _ = map proj (map S (𝓝 (proj p))) := map_map.symm
    _ ≤ map proj (𝓝 p) := map_mono hSp

/-- `G~ → G` is a covering of `G` with group `T₀^I`, page 225. The sentence of the page has
the arrow the other way (`G → G~`, `G` a covering of `G~`), a slip; the sequence (6) which follows
it has the direction proved here. -/
@[montpellier "140-4, 225"]
theorem isQuotientCoveringMap_proj [IsTopologicalGroup G]
    (hρ : Continuous fun q : G × (I × Circle) => ρ q.1 q.2) :
    IsQuotientCoveringMap (proj (ρ := ρ)) (proj (ρ := ρ)).ker :=
  have := isTopologicalGroup hρ
  ((isOpenMap_proj hρ).isQuotientMap continuous_proj
    proj_surjective).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
      (isDiscrete_iff_discreteTopology.2 (inferInstanceAs (DiscreteTopology (proj (ρ := ρ)).ker)))

omit [TopologicalSpace G] [Finite I] in
lemma lift_fract (p : Lifts ρ) (i : I) (t : ℝ) :
    (lift p (i, t)).2 = (lift p (i, Int.fract t)).2 + degree p i * ⌊t⌋ := by
  have h := congrArg Prod.snd (lift_add p i (Int.fract t) ⌊t⌋)
  rwa [Int.fract_add_floor] at h

/-- The topology is the one page 225 describes, the convergence of `u` together with the uniform
convergence of `ũ`. As `𝕊~` is a sum of lines, uniform convergence means here that `ũ(x)` is in the
right line, for all `x` at once, and that its coordinate converges uniformly. -/
@[montpellier "140-4, 225"]
theorem tendsto_nhds_iff (hρ : Continuous fun q : G × (I × Circle) => ρ q.1 q.2) {κ : Type*}
    {l : Filter κ} {p : κ → Lifts ρ} {q : Lifts ρ} :
    Tendsto p l (𝓝 q) ↔ Tendsto (fun k => proj (p k)) l (𝓝 (proj q)) ∧
      (∀ᶠ k in l, ∀ x, (lift (p k) x).1 = (lift q x).1) ∧
        TendstoUniformly (fun k x => (lift (p k) x).2) (fun x => (lift q x).2) l := by
  constructor
  · intro h
    refine ⟨(continuous_proj.tendsto q).comp h, ?_, ?_⟩
    · have h1 : ∀ᶠ k in l, ∀ i, (lift (p k) (i, 0)).1 = (lift q (i, 0)).1 :=
        eventually_all.2 fun i => (((continuous_fst.comp (continuous_origin i)).tendsto q).comp
          h).eventually_mem ((isOpen_discrete {(lift q (i, 0)).1}).mem_nhds rfl)
      filter_upwards [h1] with k hk
      rintro ⟨i, t⟩
      rw [fst_lift (p k) i t 1, ← fst_lift (p k) i 0 1, hk, fst_lift q i 0 1, fst_lift q i t 1]
    · let c : Lifts ρ → C(I × ℝ, ℝ) := fun r =>
        ⟨fun x => (lift r x).2, continuous_snd.comp (lift r).continuous⟩
      have hc : Continuous c := ContinuousMap.continuous_of_continuous_uncurry c
        (continuous_snd.comp (continuous_eval hρ))
      have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
        ((hc.tendsto q).comp h) (Set.univ ×ˢ Set.Icc 0 1) (isCompact_univ.prod isCompact_Icc)
      rw [Metric.tendstoUniformlyOn_iff] at h1
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [h1 (min ε (1 / 2)) (by positivity)] with k hk
      rintro ⟨i, t⟩
      have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          dist (lift q (i, s)).2 (lift (p k) (i, s)).2 < min ε (1 / 2) :=
        fun s hs => hk (i, s) ⟨Set.mem_univ _, hs⟩
      have hd : degree q i = degree (p k) i := by
        have e : ∀ r : Lifts ρ, (degree r i : ℝ) = (lift r (i, 1)).2 - (lift r (i, 0)).2 := by
          intro r
          have h3 := congrArg Prod.snd (lift_add r i 0 1)
          simp only [Int.cast_one, mul_one, zero_add] at h3
          rw [h3]
          ring
        have h3 := (h2 0 (by simp)).trans_le (min_le_right _ _)
        have h4 := (h2 1 (by simp)).trans_le (min_le_right _ _)
        rw [Real.dist_eq, abs_lt] at h3 h4
        have h5 : |((degree q i - degree (p k) i : ℤ) : ℝ)| < 1 := by
          push_cast
          rw [e, e, abs_lt]
          constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
        have h6 : |degree q i - degree (p k) i| < 1 := by exact_mod_cast h5
        exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h6)
      rw [lift_fract q, lift_fract (p k), hd, dist_add_right]
      exact (h2 _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans_le (min_le_left _ _)
  · rintro ⟨h1, h2, h3⟩
    rw [nhds_induced, tendsto_comap_iff, nhds_prod_eq]
    refine h1.prodMk (tendsto_pi_nhds.2 fun i => ?_)
    rw [nhds_prod_eq, tendsto_prod_iff']
    refine ⟨tendsto_const_nhds.congr' ?_, h3.tendsto_at (i, 0)⟩
    filter_upwards [h2] with k hk
    exact (hk (i, 0)).symm

end Lifts

/-! ## The case of `SL(2, ℝ)` and of one circle -/

/-- The action of `A` on the half-lines, that is on the unit circle. -/
def dir (A : SL(2, ℝ)) (z : Circle) : Circle :=
  unitOf (linR A z) (linR_ne_zero (det_ne A) z.coe_ne_zero)

lemma linR_eq_dir (A : SL(2, ℝ)) (z : Circle) : linR A z = (‖linR A z‖ : ℂ) * dir A z := by
  rw [dir, coe_unitOf, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (linR_ne_zero (det_ne A) z.coe_ne_zero))

lemma dir_eq {A : SL(2, ℝ)} {z w : Circle} {c : ℝ} (hc : 0 < c) (h : linR A z = c * w) :
    dir A z = w := by
  obtain ⟨s, rfl⟩ := cov_surjective w
  exact ((cov_eq_unitOf_iff _ s).2 ⟨c, hc, h⟩).symm

lemma dir_one (z : Circle) : dir 1 z = z :=
  dir_eq one_pos (by rw [Matrix.SpecialLinearGroup.coe_one, linR_one, Complex.ofReal_one, one_mul])

lemma dir_mul (A B : SL(2, ℝ)) (z : Circle) : dir (A * B) z = dir A (dir B z) := by
  have h : ∀ (M : SL(2, ℝ)) (w : Circle), 0 < ‖linR M w‖ := fun M w =>
    norm_pos_iff.2 (linR_ne_zero (det_ne M) w.coe_ne_zero)
  refine dir_eq (mul_pos (h B z) (h A (dir B z))) ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, linR_mul]
  conv_lhs => rw [linR_eq_dir B z, linR_smul, linR_eq_dir A (dir B z)]
  push_cast
  ring

lemma continuous_dir : Continuous fun q : SL(2, ℝ) × Circle => dir q.1 q.2 := by
  refine continuous_unitOf ?_ _
  have h1 : ∀ i k, Continuous fun q : SL(2, ℝ) × Circle => q.1 i k := fun i k =>
    (by fun_prop : Continuous fun M : SL(2, ℝ) => M i k).comp continuous_fst
  have h2 : Continuous fun q : SL(2, ℝ) × Circle => (q.2 : ℂ) := by fun_prop
  have h4 := Complex.continuous_re.comp h2
  have h5 := Complex.continuous_im.comp h2
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((((h1 0 0).mul h4).add ((h1 0 1).mul h5)).prodMk (((h1 1 0).mul h4).add ((h1 1 1).mul h5)))

/-- `SL(2, ℝ)` acts on the circle of the half-lines of `ℝ²`, the `𝕊ᵢ` of a fixed point `i`. -/
def dirHom : SL(2, ℝ) →* (Unit × Circle ≃ₜ Unit × Circle) where
  toFun A :=
    { toFun := fun x => (x.1, dir A x.2)
      invFun := fun x => (x.1, dir A⁻¹ x.2)
      left_inv := fun x => Prod.ext rfl ((dir_mul _ _ _).symm.trans
        (by rw [inv_mul_cancel, dir_one]))
      right_inv := fun x => Prod.ext rfl ((dir_mul _ _ _).symm.trans
        (by rw [mul_inv_cancel, dir_one]))
      continuous_toFun := continuous_fst.prodMk
        (continuous_dir.comp (continuous_const.prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_dir.comp (continuous_const.prodMk continuous_snd)) }
  map_one' := Homeomorph.ext fun x => Prod.ext rfl (dir_one x.2)
  map_mul' A B := Homeomorph.ext fun x => Prod.ext rfl (dir_mul A B x.2)

lemma continuous_dirHom : Continuous fun q : SL(2, ℝ) × (Unit × Circle) => dirHom q.1 q.2 :=
  (continuous_fst.comp continuous_snd).prodMk
    (continuous_dir.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The element of `G~` defined by an element of `SL(2, ℝ)~`. -/
def ofSLRt (p : SLRt) : Lifts dirHom :=
  ⟨(projR p, (Homeomorph.refl Unit).prodCongr (Folder140_4RealCovering.lift p)), fun x =>
    Prod.ext rfl ((isLiftR_iff (det_ne _) _).1 (isLiftR_lift p) x.2)⟩

lemma proj_ofSLRt (p : SLRt) : Lifts.proj (ofSLRt p) = projR p := rfl

lemma lift_ofSLRt (p : SLRt) (x : Unit × ℝ) :
    Lifts.lift (ofSLRt p) x = (x.1, Folder140_4RealCovering.lift p x.2) := rfl

lemma ofSLRt_bijective : Function.Bijective ofSLRt := by
  constructor
  · intro p q h
    exact slrt_ext (t₀ := 0) (congrArg Lifts.proj h)
      (congrArg (fun r => (Lifts.lift r ((), 0)).2) h)
  · intro q
    have h := congrArg Prod.snd (Lifts.isLiftS_lift q ((), 0))
    obtain ⟨f, hf0, hf⟩ := exists_homeo_lift (det_ne (Lifts.proj q))
      ((cov_eq_unitOf_iff (linR_ne_zero (det_ne (Lifts.proj q)) (e_ne_zero 0)) _).1 h)
    exact ⟨⟨(Lifts.proj q, f), hf⟩, Lifts.ext' rfl (fun _ => 0) fun _ => Prod.ext rfl hf0⟩

/-- The group `SL(2, ℝ)~` of page 228 is the `G~` of page 225 for `G = SL(2, ℝ)` and one circle,
that of the half-lines of `ℝ²`, as a topological group. -/
def slrtEquiv : SLRt ≃ₜ* Lifts dirHom where
  toMulEquiv := MulEquiv.ofBijective (MonoidHom.mk' ofSLRt fun p q => rfl) ofSLRt_bijective
  continuous_toFun := continuous_induced_rng.2 (continuous_projR.prodMk
    (continuous_pi fun _ => continuous_const.prodMk (continuous_lift_apply 0)))
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    have h : ∀ q : Lifts dirHom, ((projR (Function.surjInv ofSLRt_bijective.2 q),
        Folder140_4RealCovering.lift (Function.surjInv ofSLRt_bijective.2 q) 0) :
          SL(2, ℝ) × ℝ) = (Lifts.proj q, (Lifts.lift q ((), 0)).2) := by
      intro q
      have h1 := Function.surjInv_eq ofSLRt_bijective.2 q
      exact Prod.ext (congrArg Lifts.proj h1) (congrArg (fun r => (Lifts.lift r ((), 0)).2) h1)
    have h2 : Continuous fun q : Lifts dirHom => (Lifts.proj q, (Lifts.lift q ((), 0)).2) :=
      Lifts.continuous_proj.prodMk (continuous_snd.comp (Lifts.continuous_origin ()))
    exact h2.congr fun q => (h q).symm

end Grothendieck.Folder140_4Lifts
