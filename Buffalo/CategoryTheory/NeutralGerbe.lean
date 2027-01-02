/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.AbelianBandedGerbes
import Grothendieck.Attr

/-!
# The bandings given by torsors

Let `p : S ⥤ C` be a category fibred in groupoids and `G` a presheaf of groups on `C`. We suppose
given for every object `x` of `S` a set `Γ(x)` on which `G(p(x))` acts, functorially, such that the
arrows `y ⟶ x` over a given arrow of `C` correspond to the elements of `Γ(y)` when an
element of `Γ(x)` is chosen. This is the case of the fibred category of the `G`-torsors, where
`Γ(x)` is the set of the sections of the torsor `x`. Every element of `Γ(x)` gives a framing of `x`,
and these framings define a banding by `G`.

## Main definitions

* `Sections`: the data `Γ`;
* `Sections.framing`: the framing attached to an element of `Γ(x)`;
* `Sections.banding`: the banding.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 7:39:09
* J. Giraud, *Cohomologie non abélienne*, IV, 3.1
-/

@[expose] public section

universe w v₁ u₁ v₂ u₂

open CategoryTheory Opposite

namespace Buffalo.Topos.Gerbe

variable {C : Type u₁} [Category.{v₁} C] {S : Type u₂} [Category.{v₂} S]

/-- Sets with an action of `G`, functorial on `S`, which behave as the sections of the torsors. -/
structure Sections (p : S ⥤ C) (G : Cᵒᵖ ⥤ GrpCat.{w}) (J : GrothendieckTopology C) where
  /-- The set of the sections of `x`. -/
  Γ : S → Type w
  /-- The action of `G`. -/
  smul {x : S} : G.obj (op (p.obj x)) → Γ x → Γ x
  mul_smul {x : S} (g h : G.obj (op (p.obj x))) (e : Γ x) : smul (g * h) e = smul g (smul h e)
  /-- The restriction of the sections. -/
  res {x y : S} (φ : y ⟶ x) : Γ x → Γ y
  res_comp {x y z : S} (φ : y ⟶ x) (ψ : z ⟶ y) (e : Γ x) : res (ψ ≫ φ) e = res ψ (res φ e)
  res_smul {x y : S} (φ : y ⟶ x) (g : G.obj (op (p.obj x))) (e : Γ x) :
    res φ (smul g e) = smul (G.map (p.map φ).op g) (res φ e)
  torsor {x : S} (e e' : Γ x) : ∃! g, smul g e = e'
  hom {x y : S} (f : p.obj y ⟶ p.obj x) (e : Γ x) (e' : Γ y) : ∃! φ : y ⟶ x, p.map φ = f ∧
    res φ e = e'
  exists_section (x : S) : ∃ R ∈ J (p.obj x), ∀ (y : S) (φ : y ⟶ x), R (p.map φ) → Nonempty (Γ y)

namespace Sections

variable {p : S ⥤ C} {G : Cᵒᵖ ⥤ GrpCat.{w}} {J : GrothendieckTopology C} (T : Sections p G J)

lemma smul_left_cancel {x : S} {g h : G.obj (op (p.obj x))} {e : T.Γ x}
    (h' : T.smul g e = T.smul h e) : g = h :=
  (T.torsor e (T.smul h e)).unique h' rfl

lemma res_vert {x : S} {a : x ⟶ x} (ha : p.map a = 𝟙 _) (g : G.obj (op (p.obj x))) (e : T.Γ x) :
    T.res a (T.smul g e) = T.smul g (T.res a e) := by
  rw [T.res_smul, ha, op_id, G.map_id]
  rfl

variable (hp : p.IsFiberedInGroupoids)

include hp in
lemma existsUnique_aut {x : S} (e : T.Γ x) (g : G.obj (op (p.obj x))) :
    ∃! a : vertAut p x, T.res (arr a) e = T.smul g e := by
  obtain ⟨φ, ⟨h₁, h₂⟩, h₃⟩ := T.hom (𝟙 _) e (T.smul g e)
  obtain ⟨a, rfl⟩ := exists_vertAut hp φ h₁
  exact ⟨a, h₂, fun b hb => vertAut_ext (h₃ _ ⟨b.property, hb⟩)⟩

/-- The automorphism attached to a section `g` of `G` and an element `e`. -/
noncomputable def aut {x : S} (e : T.Γ x) (g : G.obj (op (p.obj x))) : vertAut p x :=
  (T.existsUnique_aut hp e g).choose

lemma res_aut {x : S} (e : T.Γ x) (g : G.obj (op (p.obj x))) :
    T.res (arr (T.aut hp e g)) e = T.smul g e := (T.existsUnique_aut hp e g).choose_spec.1

lemma aut_unique {x : S} {e : T.Γ x} {g : G.obj (op (p.obj x))} {a : vertAut p x}
    (h : T.res (arr a) e = T.smul g e) : T.aut hp e g = a :=
  (T.existsUnique_aut hp e g).unique (T.res_aut hp e g) h

lemma aut_mul {x : S} (e : T.Γ x) (g h : G.obj (op (p.obj x))) :
    T.aut hp e (g * h) = T.aut hp e g * T.aut hp e h := by
  refine T.aut_unique hp ?_
  change T.res (arr (T.aut hp e h) ≫ arr (T.aut hp e g)) e = _
  rw [T.res_comp, res_aut, T.res_vert (T.aut hp e h).property, res_aut, T.mul_smul]

lemma aut_bijective {x : S} (e : T.Γ x) : Function.Bijective (T.aut hp e) := by
  refine ⟨fun g h hgh => T.smul_left_cancel (e := e) ?_, fun a => ?_⟩
  · rw [← T.res_aut hp, hgh, T.res_aut hp]
  · obtain ⟨g, hg, -⟩ := T.torsor e (T.res (arr a) e)
    exact ⟨g, T.aut_unique hp hg.symm⟩

lemma aut_natural {x y : S} (φ : y ⟶ x) (e : T.Γ x) (g : G.obj (op (p.obj x))) :
    arr (T.aut hp (T.res φ e) (G.map (p.map φ).op g)) ≫ φ = φ ≫ arr (T.aut hp e g) := by
  obtain ⟨b, hb⟩ := exists_restrict hp φ (T.aut hp e g)
  rw [T.aut_unique hp (a := b) ?_, hb]
  rw [← T.res_comp, hb, T.res_comp, res_aut, T.res_smul]

/-- The framing attached to an element of `Γ(x)`. -/
noncomputable def framing {x : S} (e : T.Γ x) : Framing p G x where
  iso _ φ := MulEquiv.ofBijective (MonoidHom.mk' (T.aut hp (T.res φ e)) (T.aut_mul hp _))
    (T.aut_bijective hp _)
  natural ψ φ g := by
    change arr (T.aut hp (T.res (ψ ≫ φ) e) _) ≫ ψ = ψ ≫ arr (T.aut hp (T.res φ e) g)
    rw [T.res_comp]
    exact T.aut_natural hp ψ _ g

lemma framing_restrict {x y : S} (φ : y ⟶ x) (e : T.Γ x) :
    (T.framing hp e).restrict φ = T.framing hp (T.res φ e) := by
  refine Framing.ext (funext fun z => funext fun ψ => MulEquiv.ext fun g => ?_)
  change T.aut hp (T.res (ψ ≫ φ) e) g = T.aut hp (T.res ψ (T.res φ e)) g
  rw [T.res_comp]

lemma framing_smul {x : S} (k : G.obj (op (p.obj x))) (e : T.Γ x) :
    T.framing hp (T.smul k e) = (T.framing hp e).conj k⁻¹ := by
  refine Framing.ext (funext fun y => funext fun φ => MulEquiv.ext fun g => ?_)
  rw [Framing.conj_iso]
  change T.aut hp (T.res φ (T.smul k e)) g = T.aut hp (T.res φ e) _
  refine T.aut_unique hp ?_
  rw [T.res_smul, T.res_vert (T.aut hp _ _).property, res_aut, ← T.mul_smul, ← T.mul_smul, map_inv,
    inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The banding attached to the sections: the framings which come locally from sections. -/
noncomputable def banding : Banding p G J where
  mem x := {i | ∃ R ∈ J (p.obj x), ∀ (y : S) (φ : y ⟶ x), R (p.map φ) →
    ∃ e, i.restrict φ = T.framing hp e}
  restrict_mem {x y} χ i := by
    rintro ⟨R, hR, h⟩
    refine ⟨R.pullback (p.map χ), J.pullback_stable _ hR, fun z φ hφ => ?_⟩
    rw [Framing.restrict_restrict]
    exact h z (φ ≫ χ) (by rw [p.map_comp]; exact hφ)
  exists_mem x := by
    obtain ⟨R, hR, h⟩ := T.exists_section x
    refine ⟨R, hR, fun y φ hφ => ?_⟩
    obtain ⟨e⟩ := h y φ hφ
    exact ⟨T.framing hp e, ⊤, J.top_mem _, fun z ψ _ => ⟨_, T.framing_restrict hp ψ e⟩⟩
  inner {x i j} := by
    rintro ⟨R, hR, h⟩ ⟨R', hR', h'⟩
    refine ⟨R ⊓ R', J.intersection_covering hR hR', fun y φ hφ => ?_⟩
    obtain ⟨e, he⟩ := h y φ hφ.1
    obtain ⟨e', he'⟩ := h' y φ hφ.2
    obtain ⟨g, hg, -⟩ := T.torsor e e'
    exact ⟨g⁻¹, by rw [he, he', ← hg, T.framing_smul hp]⟩
  conj_mem {x i} a := by
    rintro ⟨R, hR, h⟩
    refine ⟨R, hR, fun y φ hφ => ?_⟩
    obtain ⟨e, he⟩ := h y φ hφ
    refine ⟨T.smul (G.map (p.map φ).op a)⁻¹ e, ?_⟩
    rw [T.framing_smul hp, ← he, inv_inv]
    refine Framing.ext (funext fun z => funext fun ψ => MulEquiv.ext fun g => ?_)
    change i.iso z (ψ ≫ φ) (G.map (p.map (ψ ≫ φ)).op a * g * (G.map (p.map (ψ ≫ φ)).op a)⁻¹) =
      i.iso z (ψ ≫ φ) (G.map (p.map ψ).op (G.map (p.map φ).op a) * g *
        (G.map (p.map ψ).op (G.map (p.map φ).op a))⁻¹)
    rw [p.map_comp, op_comp, G.map_comp]
    rfl
  local_mem {x i} R hR h := by
    let Q : Sieve (p.obj x) :=
      { arrows := fun V f => ∀ (y : S) (φ : y ⟶ x) (k : p.obj y ⟶ V), k ≫ f = p.map φ →
          ∃ e, i.restrict φ = T.framing hp e
        downward_closed := fun {V W f} hf l y φ k hk =>
          hf y φ (k ≫ l) (by rw [Category.assoc, hk]) }
    refine ⟨Q, J.transitive hR Q fun V f hf => ?_, fun y φ hφ =>
      hφ y φ (𝟙 _) (Category.id_comp _)⟩
    obtain ⟨y, φ, hφ⟩ := hp.exists_lift f x rfl
    obtain rfl : p.obj y = V := IsHomLift.domain_eq p f φ
    obtain rfl : p.map φ = f := by simpa using IsHomLift.fac' p f φ
    obtain ⟨R', hR', h'⟩ := h y φ hf
    refine J.superset_covering (fun W l hl z χ k hk => ?_) hR'
    obtain ⟨c, ⟨hc, rfl⟩, -⟩ := hp.unique_lift φ χ (k ≫ l) (by rw [Category.assoc, hk])
    obtain ⟨e, he⟩ := h' z c (hc ▸ R'.downward_closed hl k)
    exact ⟨e, by rw [← Framing.restrict_restrict, he]⟩

lemma exists_section' (y : S) {U : C} (hy : p.obj y = U) : ∃ R ∈ J U, ∀ (V : C) (f : V ⟶ U)
    (z : S) (χ : z ⟶ y), R f → p.IsHomLift f χ → Nonempty (T.Γ z) := by
  subst hy
  obtain ⟨R, hR, h⟩ := T.exists_section y
  refine ⟨R, hR, fun V f z χ hf hχ => ?_⟩
  obtain rfl : p.obj z = V := IsHomLift.domain_eq p f χ
  obtain rfl : p.map χ = f := by simpa using IsHomLift.fac' p f χ
  exact h z χ hf

/-- Two objects over the same object which have sections are isomorphic. -/
lemma exists_iso {x y : S} {V : C} (hx : p.obj x = V) (hy : p.obj y = V) (e : T.Γ x) (e' : T.Γ y) :
    ∃ i : x ≅ y, p.IsHomLift (𝟙 V) i.hom := by
  subst hx
  obtain ⟨φ, ⟨h₁, h₂⟩, -⟩ := T.hom (eqToHom hy.symm) e' e
  obtain ⟨ψ, ⟨h₃, h₄⟩, -⟩ := T.hom (eqToHom hy) e e'
  have a : φ ≫ ψ = 𝟙 x := by
    refine (T.hom (𝟙 _) e e).unique ⟨?_, ?_⟩ ⟨p.map_id x, ?_⟩
    · rw [p.map_comp, h₁, h₃, eqToHom_trans, eqToHom_refl]
    · rw [T.res_comp, h₄, h₂]
    · obtain ⟨χ, ⟨h₅, h₆⟩, -⟩ := T.hom (𝟙 _) e e
      rw [← h₆, ← T.res_comp, Category.id_comp]
  have b : ψ ≫ φ = 𝟙 y := by
    refine (T.hom (𝟙 _) e' e').unique ⟨?_, ?_⟩ ⟨p.map_id y, ?_⟩
    · rw [p.map_comp, h₁, h₃, eqToHom_trans, eqToHom_refl]
    · rw [T.res_comp, h₂, h₄]
    · obtain ⟨χ, ⟨h₅, h₆⟩, -⟩ := T.hom (𝟙 _) e' e'
      rw [← h₆, ← T.res_comp, Category.id_comp]
  refine ⟨⟨φ, ψ, a, b⟩, IsHomLift.of_fac p (𝟙 _) φ rfl hy ?_⟩
  simp [h₁]

include T in
/-- A category fibred in groupoids with such sections is locally connected. -/
theorem locallyConnected (hp : p.IsFiberedInGroupoids) : p.LocallyConnected J := by
  intro U x y hx hy
  obtain ⟨R, hR, h⟩ := T.exists_section' x hx
  obtain ⟨R', hR', h'⟩ := T.exists_section' y hy
  refine ⟨R ⊓ R', J.intersection_covering hR hR', fun V f hf => ?_⟩
  obtain ⟨x₁, ξ, hξ⟩ := hp.exists_lift f x hx
  obtain ⟨y₁, υ, hυ⟩ := hp.exists_lift f y hy
  obtain ⟨e⟩ := h V f x₁ ξ hf.1 hξ
  obtain ⟨e'⟩ := h' V f y₁ υ hf.2 hυ
  obtain ⟨i, hi⟩ := T.exists_iso (IsHomLift.domain_eq p f ξ) (IsHomLift.domain_eq p f υ) e e'
  exact ⟨x₁, y₁, ξ, υ, i, hξ, hυ, hi⟩

end Sections

end Buffalo.Topos.Gerbe
