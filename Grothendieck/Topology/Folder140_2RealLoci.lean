/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
import Grothendieck.Attr

/-!
# Preliminaries on the fixed points of an anti-involution (folder 140-2, pages 439–441)

The group `π` of a covering `p : Ũ → U`, the extension `ℰ` of `ℤ/2` by `π` which an involution `σ`
of `U` defines (page 439), and the set `Sc(ℰ, ℤ/2)` of its splittings up to conjugation by `π`
(page 440). The theorem is in `Folder140_2RealLociTheorem`.

The first part, which is ours, is a statement on the line: a nontrivial group which acts on `ℝ`
without fixed points, with orbits that are discrete and closed, is infinite cyclic, and the
quotient is a circle.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 439–441, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2RealLoci

open Set Topology

/-! ### Discontinuous free groups of homeomorphisms of the line -/

/-- A homeomorphism of `ℝ` without fixed point is increasing. -/
theorem strictMono_of_free (g : ℝ ≃ₜ ℝ) (hg : ∀ t, g t ≠ t) : StrictMono g := by
  rcases g.continuous.strictMono_of_inj g.injective with h | h
  · exact h
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t, g t = t := by
      rcases le_total (g 0) 0 with h0 | h0
      · exact mem_range_of_exists_le_of_exists_ge (c := 0) (f := fun t => g t - t)
          (g.continuous.sub continuous_id) ⟨0, by simpa using h0⟩
          ⟨g 0, by simpa using h.antitone h0⟩ |>.imp fun t ht => sub_eq_zero.1 ht
      · exact mem_range_of_exists_le_of_exists_ge (c := 0) (f := fun t => g t - t)
          (g.continuous.sub continuous_id) ⟨g 0, by simpa using h.antitone h0⟩
          ⟨0, by simpa using h0⟩ |>.imp fun t ht => sub_eq_zero.1 ht
    exact hg t ht

/-- The values `gⁿ 0` of a homeomorphism with `t < g t` have no bound. -/
theorem exists_pow_gt (g : ℝ ≃ₜ ℝ) (hg : ∀ t, t < g t) (s t : ℝ) : ∃ n : ℕ, t < (g ^ n) s := by
  by_contra! hb
  have hm : Monotone fun n : ℕ => (g ^ n) s := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', Homeomorph.mul_apply]
    exact (hg _).le
  have h1 := tendsto_atTop_ciSup hm ⟨t, forall_mem_range.2 hb⟩
  have h2 := (g.continuous.tendsto _).comp h1
  have h3 := h1.comp (Filter.tendsto_add_atTop_nat 1)
  refine (hg (⨆ n : ℕ, (g ^ n) s)).ne' (tendsto_nhds_unique h2 (h3.congr fun n => ?_))
  simp [pow_succ']

theorem mono_zpow {g : ℝ ≃ₜ ℝ} (hg : StrictMono g) (n : ℤ) : StrictMono (g ^ n) := by
  have h : ∀ n : ℕ, StrictMono (g ^ n) := fun n => by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => rw [pow_succ]; exact ih.comp hg
  rcases n with n | n
  · simpa using h n
  · intro s t hst
    rw [zpow_negSucc, Homeomorph.inv_apply, Homeomorph.inv_apply]
    refine (h (n + 1)).lt_iff_lt.1 ?_
    rwa [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem strictMono_orbit {g : ℝ ≃ₜ ℝ} (hg : ∀ t, t < g t) (s : ℝ) :
    StrictMono fun n : ℤ => (g ^ n) s := strictMono_int_of_lt_succ fun n => by
  rw [add_comm, zpow_one_add, Homeomorph.mul_apply]
  exact hg _

/-- If `t < g t` for all `t`, the intervals `[gⁿ s, gⁿ⁺¹ s)` cover the line. -/
theorem exists_fract {g : ℝ ≃ₜ ℝ} (hm : StrictMono g) (hg : ∀ t, t < g t) (s t : ℝ) :
    ∃ n : ℤ, (g ^ n) t ∈ Ico s (g s) := by
  obtain ⟨m, hm1⟩ := exists_pow_gt g hg t s
  obtain ⟨k, hk⟩ := exists_pow_gt g hg s t
  have hk' : (g ^ (-(k : ℤ))) t < s := by
    refine (mono_zpow hm k).lt_iff_lt.1 ?_
    rw [← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply,
      zpow_natCast]
    exact hk
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd (P := fun n : ℤ => s ≤ (g ^ n) t)
    ⟨-k, fun z hz => ((strictMono_orbit hg t).lt_iff_lt.1 (hk'.trans_le hz)).le⟩
    ⟨m, by rw [zpow_natCast]; exact hm1.le⟩
  refine ⟨n, hn, ?_⟩
  have h1 : (g ^ (n - 1)) t < s := lt_of_not_ge fun h => by linarith [hmin _ h]
  have h2 := hm h1
  rwa [← Homeomorph.mul_apply, ← zpow_one_add, add_sub_cancel] at h2

/-- A homeomorphism of `ℝ` without fixed point which moves `0` to the right moves every point to
the right. -/
theorem lt_of_free {g : ℝ ≃ₜ ℝ} (hg : ∀ t, g t ≠ t) (h0 : 0 < g 0) (t : ℝ) : t < g t := by
  by_contra! h
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) (f := fun t => g t - t)
    (g.continuous.sub continuous_id) ⟨t, by simpa using h⟩ ⟨0, by simpa using h0.le⟩
  exact hg u (sub_eq_zero.1 hu)

section Line

variable {G : Type*} [Group G] (ρ : G →* (ℝ ≃ₜ ℝ))

/-- A nontrivial group which acts on `ℝ` without fixed point, and such that every point has a
neighbourhood with at most one point of the orbit of `0`, is infinite cyclic, and has a generator
which moves every point to the right. -/
theorem exists_generator (hf : ∀ g t, ρ g t = t → g = 1)
    (hd : ∀ t : ℝ, ∃ V ∈ 𝓝 t, ∀ g h, ρ g 0 ∈ V → ρ h 0 ∈ V → g = h) {g₀ : G} (h₀ : g₀ ≠ 1) :
    ∃ g : G, (∀ t, t < ρ g t) ∧ ∀ h, ∃ n : ℤ, h = g ^ n := by
  have hfree : ∀ g, g ≠ 1 → ∀ t, ρ g t ≠ t := fun g hg t h => hg (hf g t h)
  set A : Set ℝ := {t | 0 < t ∧ ∃ g, ρ g 0 = t} with hA
  have hne : A.Nonempty := by
    rcases lt_or_gt_of_ne (hfree g₀ h₀ 0) with h | h
    · refine ⟨ρ g₀⁻¹ 0, ?_, _, rfl⟩
      refine (strictMono_of_free _ (hfree g₀ h₀)).lt_iff_lt.1 ?_
      rwa [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one, Homeomorph.one_apply]
    · exact ⟨_, h, _, rfl⟩
  have hbd : BddBelow A := ⟨0, fun t ht => ht.1.le⟩
  obtain ⟨V, hV, hV1⟩ := hd (sInf A)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hmem : ∀ t ∈ A, t < sInf A + ε → t ∈ V := fun t ht h => hεV (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [csInf_le hbd ht])
  obtain ⟨a, ha, haε⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf A) hε)
  obtain ⟨h0, g, rfl⟩ := id ha
  have hmin : ∀ h, 0 ≤ ρ h 0 → ρ h 0 < ρ g 0 → h = 1 := fun h h1 h2 => by
    rcases h1.eq_or_lt with h3 | h3
    · exact hf h 0 h3.symm
    · have h4 : ρ h 0 ∈ A := ⟨h3, h, rfl⟩
      rw [hV1 h g (hmem _ h4 (h2.trans haε)) (hmem _ ha haε)] at h2
      exact absurd h2 (lt_irrefl _)
  have hg1 : g ≠ 1 := by
    rintro rfl
    rw [map_one] at h0
    exact lt_irrefl _ h0
  have hlt := lt_of_free (hfree g hg1) h0
  refine ⟨g, hlt, fun h => ?_⟩
  obtain ⟨n, hn⟩ := exists_fract (strictMono_of_free _ (hfree g hg1)) hlt 0 (ρ h 0)
  rw [← map_zpow, ← Homeomorph.mul_apply, ← map_mul] at hn
  refine ⟨-n, ?_⟩
  rw [zpow_neg]
  exact eq_inv_of_mul_eq_one_right (hmin _ hn.1 hn.2)

/-- The quotient of `ℝ` by such an infinite cyclic group is a circle. -/
theorem nonempty_circle {Z : Type*} [TopologicalSpace Z] [T2Space Z] {q : ℝ → Z}
    (hq : Continuous q) (hs : Function.Surjective q)
    (hfib : ∀ s t, q s = q t ↔ ∃ h : G, ρ h s = t) {g : G} (hg : ∀ t, t < ρ g t)
    (hgen : ∀ h, ∃ n : ℤ, h = g ^ n) : Nonempty (Z ≃ₜ Circle) := by
  have hm := strictMono_of_free _ fun t => (hg t).ne'
  have : Fact (0 < ρ g 0) := ⟨hg 0⟩
  let F : AddCircle (ρ g 0) → Z := AddCircle.liftIco (ρ g 0) 0 q
  have hF : Continuous F :=
    AddCircle.liftIco_zero_continuous ((hfib _ _).2 ⟨g, rfl⟩) hq.continuousOn
  have hF1 : ∀ t ∈ Ico 0 (ρ g 0), F (t : AddCircle (ρ g 0)) = q t := fun t ht =>
    AddCircle.liftIco_zero_coe_apply ht
  have hrep : ∀ x : AddCircle (ρ g 0), ∃ t ∈ Ico 0 (ρ g 0), (t : AddCircle (ρ g 0)) = x :=
    fun x => by
      have h := (AddCircle.equivIco (ρ g 0) 0 x).property
      exact ⟨_, ⟨h.1, h.2.trans_eq (zero_add _)⟩, AddCircle.coe_equivIco⟩
  have key : ∀ s ∈ Ico 0 (ρ g 0), ∀ t ∈ Ico 0 (ρ g 0), ∀ n : ℤ, (ρ g ^ n) s = t → n ≤ 0 := by
    intro s hs t ht n hn
    by_contra! h
    have h1 := (strictMono_orbit hg s).monotone (Int.add_one_le_iff.2 h)
    rw [zero_add, zpow_one, hn] at h1
    exact absurd ht.2 (not_lt.2 ((hm.monotone hs.1).trans h1))
  have hinj : Function.Injective F := by
    intro x y hxy
    obtain ⟨s, hs, rfl⟩ := hrep x
    obtain ⟨t, ht, rfl⟩ := hrep y
    rw [hF1 s hs, hF1 t ht, hfib] at hxy
    obtain ⟨h, hh⟩ := hxy
    obtain ⟨n, rfl⟩ := hgen h
    rw [map_zpow] at hh
    have h1 := key s hs t ht n hh
    have h2 := key t ht s hs (-n) (by
      rw [← hh, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply])
    have h3 : n = 0 := by omega
    rw [h3, zpow_zero, Homeomorph.one_apply] at hh
    rw [hh]
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨t, rfl⟩ := hs z
    obtain ⟨n, hn⟩ := exists_fract hm hg 0 t
    exact ⟨_, (hF1 _ hn).trans ((hfib _ _).2 ⟨g ^ (-n), by
      rw [map_zpow, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Homeomorph.one_apply]⟩)⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF).symm.trans
    (AddCircle.homeomorphCircle (hg 0).ne')⟩

end Line

/-! ### The group of the covering and its extension -/

section Covering

variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace U]

/-- The group `π` of the automorphisms of the covering `p : Ũ → U`. -/
def deck (p : E → U) : Subgroup (E ≃ₜ E) where
  carrier := {g | ∀ e, p (g e) = p e}
  one_mem' _ := rfl
  mul_mem' hg hh e := (hg _).trans (hh e)
  inv_mem' {g} hg e := by
    have h := hg (g⁻¹ e)
    rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h
    exact h.symm

omit [TopologicalSpace U] in
theorem mem_deck {p : E → U} {g : E ≃ₜ E} : g ∈ deck p ↔ ∀ e, p (g e) = p e := Iff.rfl

/-- The group `ℰ` of page 439: the automorphisms of `Ũ` which are compatible with `Ũ → U` and
induce `id` or `σ` on `U`. -/
def ext (p : E → U) (σ : U → U) (hσ : ∀ x, σ (σ x) = x) : Subgroup (E ≃ₜ E) where
  carrier := {g | (∀ e, p (g e) = p e) ∨ ∀ e, p (g e) = σ (p e)}
  one_mem' := Or.inl fun _ => rfl
  mul_mem' {g h} hg hh := by
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · exact Or.inl fun e => (hg _).trans (hh e)
    · exact Or.inr fun e => (hg _).trans (hh e)
    · exact Or.inr fun e => (hg _).trans (congrArg σ (hh e))
    · exact Or.inl fun e => (hg _).trans ((congrArg σ (hh e)).trans (hσ _))
  inv_mem' {g} hg := by
    rcases hg with hg | hg
    · refine Or.inl fun e => ?_
      have h := hg (g⁻¹ e)
      rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h
      exact h.symm
    · refine Or.inr fun e => ?_
      have h := hg (g⁻¹ e)
      rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h
      rw [Homeomorph.inv_apply, h, hσ]

/-- The liftings `s` of `σ` to `Ũ` with `s² = 1`; for `σ ≠ 1` they are the elements of order `2`
of `ℰ` outside `π` (`mem_ext_iff`). They give the splittings `ℤ/2 → ℰ` of the extension. -/
abbrev InvLift (p : E → U) (σ : U → U) : Type _ :=
  {s : E ≃ₜ E // (∀ e, p (s e) = σ (p e)) ∧ s * s = 1}

omit [TopologicalSpace U] in
/-- The elements of order `2` of `ℰ` outside `π` are the involutive liftings of `σ`. -/
theorem mem_ext_iff {p : E → U} (hs : Function.Surjective p) {σ : U → U}
    (hσ : ∀ x, σ (σ x) = x) (h1 : ∃ x, σ x ≠ x) (s : E ≃ₜ E) :
    (s ∈ ext p σ hσ ∧ s ∉ deck p ∧ orderOf s = 2) ↔ (∀ e, p (s e) = σ (p e)) ∧ s * s = 1 := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨e, rfl⟩ := hs x
  constructor
  · rintro ⟨h, h2, h3⟩
    exact ⟨h.resolve_left h2, by rw [← sq, ← h3, pow_orderOf_eq_one]⟩
  · rintro ⟨h, h2⟩
    refine ⟨Or.inr h, fun h3 => hx ((h e).symm.trans (h3 e)), ?_⟩
    refine orderOf_eq_prime (by rw [sq, h2]) ?_
    rintro rfl
    exact hx (h e).symm

variable {p : E → U} {σ : U → U}

/-- Conjugation of the involutive liftings by `π`. -/
def conjSetoid (p : E → U) (σ : U → U) : Setoid (InvLift p σ) where
  r s t := ∃ g ∈ deck p, g * s.val = t.val * g
  iseqv :=
    { refl := fun s => ⟨1, one_mem _, by rw [one_mul, mul_one]⟩
      symm := by
        rintro s t ⟨g, hg, h⟩
        exact ⟨g⁻¹, inv_mem hg, by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]⟩
      trans := by
        rintro s t u ⟨g, hg, h⟩ ⟨k, hk, h'⟩
        exact ⟨k * g, mul_mem hk hg, by rw [mul_assoc, h, ← mul_assoc, h', mul_assoc]⟩ }

/-- The set `Sc(ℰ, ℤ/2)` of the classes of splittings of `ℰ`, up to conjugation by `π`. -/
def Sc (p : E → U) (σ : U → U) : Type _ := Quotient (conjSetoid p σ)

/-- The space `U^σ`. -/
abbrev Fixed (σ : U → U) : Type _ := {x // σ x = x}

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [LocallyPathConnectedSpace E] in
/-- Two liftings to `Ũ` which agree at one point are equal. -/
theorem lift_unique (hp : IsCoveringMap p) {f g : E → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ e, p (f e) = p (g e)) {e : E} (he : f e = g e) : f = g :=
  hp.eq_of_comp_eq hf hg (funext h) e he

/-- An involution `σ` of `U` lifts to `Ũ`, with a given value at one point. -/
theorem exists_lift (hp : IsCoveringMap p) (hc : Continuous σ) (hσ : ∀ x, σ (σ x) = x) {e e' : E}
    (h : p e' = σ (p e)) : ∃ s : E ≃ₜ E, (∀ x, p (s x) = σ (p x)) ∧ s e = e' := by
  let f : C(E, U) := ⟨fun x => σ (p x), hc.comp hp.continuous⟩
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hp.existsUnique_continuousMap_lifts f e e' h
  obtain ⟨G, ⟨hG, hG'⟩, -⟩ := hp.existsUnique_continuousMap_lifts f e' e
    (by change p e = σ (p e'); rw [h, hσ])
  have h1 : ∀ x, p (F x) = σ (p x) := congrFun hF'
  have h2 : ∀ x, p (G x) = σ (p x) := congrFun hG'
  have h3 := lift_unique hp (G.continuous.comp F.continuous) continuous_id (e := e)
    (fun x => by change p (G (F x)) = p x; rw [h2, h1, hσ]) (by simp [hF, hG])
  have h4 := lift_unique hp (F.continuous.comp G.continuous) continuous_id (e := e')
    (fun x => by change p (F (G x)) = p x; rw [h1, h2, hσ]) (by simp [hF, hG])
  exact ⟨⟨⟨F, G, congrFun h3, congrFun h4⟩, F.continuous, G.continuous⟩, h1, hF⟩

/-- The group `π` is transitive on the fibres of `Ũ → U`. -/
theorem exists_deck (hp : IsCoveringMap p) {e e' : E} (h : p e' = p e) :
    ∃ g ∈ deck p, g e = e' :=
  exists_lift hp continuous_id (fun _ => rfl) h

/-- A point `e` above a point of `U^σ` is fixed by exactly one lifting of `σ`, and this lifting is
an involution. -/
theorem exists_invLift (hp : IsCoveringMap p) (hc : Continuous σ) (hσ : ∀ x, σ (σ x) = x) {e : E}
    (h : σ (p e) = p e) : ∃ s : InvLift p σ, s.val e = e := by
  obtain ⟨s, hs, hse⟩ := exists_lift hp hc hσ (e := e) h.symm
  refine ⟨⟨s, hs, Homeomorph.ext (congrFun (lift_unique hp (s * s).continuous continuous_id
    (fun x => ?_) (e := e) ?_))⟩, hse⟩
  · change p (s (s x)) = p x
    rw [hs, hs, hσ]
  · change s (s e) = e
    rw [hse, hse]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem invLift_unique [PreconnectedSpace E] (hp : IsCoveringMap p) (s t : InvLift p σ) {e : E}
    (h : s.val e = t.val e) : s = t :=
  Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq s.val.continuous t.val.continuous
    (funext fun x => (s.property.1 x).trans (t.property.1 x).symm) e h)))

end Covering

end Grothendieck.Folder140_2RealLoci
