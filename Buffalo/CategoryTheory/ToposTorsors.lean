/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposSubtopoiPoints
public import LeanPool.ToposTheoreticBridges.ClassifyingTopoi.DiaconescuGeneral
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the topos `B_G` classifies the `G`-torsors

Let `G` be a discrete group, viewed as a category with one object. We prove that the inverse images
`B_G ⥤ E` correspond to the torsors of `E` under the constant group `G_E`. The existence of the
inverse image attached to a torsor is deduced from the general form of Diaconescu's theorem of
lean-pool, a torsor being a locally filtering functor.

## Main results

* `locally_of_jointlyEpi`: a section of a sheaf comes locally from a given epimorphic family;
* `contracted_universal`: the extension to `B_G` of an object `X` with an action of `G` is
  `P ↦ P ∧^G X`;
* `isFlat_iff_isConstTorsor`: it is left exact if and only if `X` is a torsor;
* `torsorsClassified`: `B_G` classifies the torsors under the constant group.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 3:12:13–3:33:18, and video
  `URU5jgTvjhU`, 10:21:11
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

/-! ## Epimorphic families of sheaves -/

section Local

variable {D : Type v} [SmallCategory D] {K : GrothendieckTopology D}

/-- A section of a sheaf comes, locally, from a given epimorphic family. -/
theorem locally_of_jointlyEpi {ι : Type v} {Y : ι → Sheaf K (Type v)} {B : Sheaf K (Type v)}
    (g : ∀ i, Y i ⟶ B) (hg : ∀ {T : Sheaf K (Type v)} (u w : B ⟶ T),
      (∀ i, g i ≫ u = g i ≫ w) → u = w) {d : D} (b : B.obj.obj (op d)) :
    ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k → ∃ (i : ι) (y : (Y i).obj.obj (op e)),
      (g i).hom.app (op e) y = B.obj.map k.op b := by
  let R : Subfunctor B.obj :=
    { obj := fun e => {x | ∃ (i : ι) (y : (Y i).obj.obj e), (g i).hom.app e y = x}
      map := by
        rintro e e' k _ ⟨i, y, rfl⟩
        exact ⟨i, (Y i).obj.map k y, NatTrans.naturality_apply (g i).hom k y⟩ }
  have hB : Presieve.IsSheaf K B.obj := (isSheaf_iff_isSheaf_of_type _ _).1 B.property
  let S : Sheaf K (Type v) :=
    ⟨(R.sheafify K).toFunctor, (isSheaf_iff_isSheaf_of_type _ _).2 (R.sheafify_isSheaf hB)⟩
  let m : S ⟶ B := ⟨(R.sheafify K).ι⟩
  have hR := R.le_sheafify K
  have hm : Epi m := ⟨fun u w huw => hg u w fun i => by
    let l : Y i ⟶ S := ⟨{ app := fun e => ↾fun y => ⟨(g i).hom.app e y, hR e ⟨i, y, rfl⟩⟩
                          naturality := fun e e' k => by
                            ext y
                            refine Subtype.ext ?_
                            exact NatTrans.naturality_apply (g i).hom k y }⟩
    have hl : l ≫ m = g i := rfl
    rw [← hl, Category.assoc, Category.assoc, huw]⟩
  have hs := (Sheaf.isLocallySurjective_iff_epi m).2 hm
  have h1 : Presheaf.imageSieve m.hom b ∈ K d := Presheaf.imageSieve_mem K m.hom (U := op d) b
  refine ⟨Sieve.bind (Presheaf.imageSieve m.hom b).arrows
    fun e k _ => R.sieveOfSection (B.obj.map k.op b), K.bind_covering h1 fun e k hk => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hk
    have h2 : m.hom.app (op e) s = B.obj.map k.op b := hs
    rw [← h2]
    exact s.property
  · rintro e _ ⟨e', k, k', hk', ⟨i, y, hy⟩, rfl⟩
    exact ⟨i, y, hy.trans (by rw [op_comp, Functor.map_comp]; rfl)⟩

/-- A generator which is initial is covered by the empty family. -/
theorem bot_mem_of_isInitial {d : D} (h : Nonempty (IsInitial ((genObj K).obj d))) :
    (⊥ : Sieve d) ∈ K d := by
  obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (Y := (PEmpty.elim : PEmpty.{v + 1} → _))
    (fun i => i.elim) (fun u w _ => h.some.hom_ext u w) (genEquiv K d _ (𝟙 _))
  refine K.superset_covering (fun e k hk => ?_) hS
  obtain ⟨i, -⟩ := hS' k hk
  exact i.elim

end Local

/-! ## Objects with an action of a discrete group -/

section Group

variable (G : Type v) [Group G]

/-- The category with one object whose monoid of endomorphisms is `G`, in the universe of `G`. -/
@[nolint unusedArguments]
def OneObj (_ : Type v) : Type v := PUnit

instance : SmallCategory (OneObj G) where
  Hom _ _ := G
  id _ := 1
  comp f g := g * f
  id_comp := mul_one
  comp_id := one_mul
  assoc f g h := (mul_assoc h g f).symm

/-- The object of `OneObj G`. -/
def OneObj.pt : OneObj G := PUnit.unit

/-- `OneObj G` is `SingleObj G`. -/
def OneObj.equiv : OneObj G ≌ SingleObj G where
  functor := { obj := fun _ => SingleObj.star G, map := fun f => f }
  inverse := { obj := fun _ => OneObj.pt G, map := fun f => f }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (one_mul (M := G) f).trans (mul_one (M := G) f).symm
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (one_mul (M := G) f).trans (mul_one (M := G) f).symm

variable {G} {E : Type w} [Category.{v} E]

/-- The object underlying an object with an action of `G`. -/
abbrev carrier (ρ : OneObj G ⥤ E) : E := ρ.obj (OneObj.pt G)

/-- The action of an element of `G`. -/
abbrev act (ρ : OneObj G ⥤ E) (g : G) : carrier ρ ⟶ carrier ρ :=
  ρ.map (X := OneObj.pt G) (Y := OneObj.pt G) g

variable (G E) in
/-- An object `X` with an action of the constant group `G_E = ∐_G e` is a torsor if `X → e` is an
epimorphism and if the morphism `G_E × X = ∐_G X → X × X`, `(g, x) ↦ (g x, x)`, is an
isomorphism. -/
def IsConstTorsor [HasFiniteLimits E] : ObjectProperty (OneObj G ⥤ E) := fun ρ =>
  Epi (terminal.from (carrier ρ)) ∧
    Nonempty (IsColimit (Cofan.mk (carrier ρ ⨯ carrier ρ) fun g => prod.lift (act ρ g) (𝟙 _)))

variable [HasFiniteLimits E]

lemma IsConstTorsor.of_iso {ρ ρ' : OneObj G ⥤ E} (e : ρ ≅ ρ') (h : IsConstTorsor G E ρ) :
    IsConstTorsor G E ρ' := by
  obtain ⟨h1, ⟨h2⟩⟩ := h
  let e₀ : carrier ρ ≅ carrier ρ' := e.app _
  have h3 : ∀ g, act ρ g ≫ e₀.hom = e₀.hom ≫ act ρ' g := fun g => e.hom.naturality _
  refine ⟨⟨fun u w huw => (cancel_epi (terminal.from (carrier ρ))).1 ?_⟩, ⟨?_⟩⟩
  · have h4 : terminal.from (carrier ρ) = e₀.hom ≫ terminal.from (carrier ρ') :=
      Subsingleton.elim _ _
    rw [h4, Category.assoc, Category.assoc, huw]
  · refine Cofan.IsColimit.mk _ (fun s => (prod.mapIso e₀ e₀).inv ≫
      Cofan.IsColimit.desc h2 fun g => e₀.hom ≫ s.inj g) (fun s g => ?_) fun s m hm => ?_
    · have h4 : prod.lift (act ρ' g) (𝟙 _) ≫ (prod.mapIso e₀ e₀).inv =
          e₀.inv ≫ prod.lift (act ρ g) (𝟙 _) := by
        have h5 : act ρ' g ≫ e₀.inv = e₀.inv ≫ act ρ g := by
          rw [Iso.eq_inv_comp, ← Category.assoc, ← h3, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        ext <;> simp [h5]
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h4).trans ?_)
      refine (Category.assoc _ _ _).trans ?_
      rw [Iso.inv_comp_eq]
      exact Cofan.IsColimit.fac h2 _ g
    · rw [Iso.eq_inv_comp]
      refine Cofan.IsColimit.hom_ext h2 _ _ fun g => ?_
      refine Eq.trans ?_ (Cofan.IsColimit.fac h2 _ g).symm
      rw [← hm g, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ m) ?_
      change prod.lift (act ρ g) (𝟙 _) ≫ prod.map e₀.hom e₀.hom = _ ≫ prod.lift _ _
      ext <;> simp [h3]

/-- The image of a torsor by an inverse image is a torsor. -/
lemma IsConstTorsor.comp {E' : Type*} [Category.{v} E'] [HasFiniteLimits E'] {ρ : OneObj G ⥤ E}
    (h : IsConstTorsor G E ρ) (L : E ⥤ E') [PreservesFiniteLimits L] [L.IsLeftAdjoint] :
    IsConstTorsor G E' (ρ ⋙ L) := by
  obtain ⟨h1, ⟨h2⟩⟩ := h
  refine ⟨⟨fun {Z} u w huw => ?_⟩, ⟨?_⟩⟩
  · let i : L.obj (⊤_ E) ≅ ⊤_ E' := PreservesTerminal.iso L
    have h3 : L.map (terminal.from (carrier ρ)) ≫ i.hom = terminal.from _ := Subsingleton.elim _ _
    have h4 : Epi (L.map (terminal.from (carrier ρ))) := inferInstance
    refine (cancel_epi i.hom).1 ((cancel_epi (L.map (terminal.from (carrier ρ)))).1 ?_)
    rw [← Category.assoc, ← Category.assoc, h3]
    exact huw
  · let i : L.obj (carrier ρ ⨯ carrier ρ) ≅ L.obj (carrier ρ) ⨯ L.obj (carrier ρ) :=
      PreservesLimitPair.iso L _ _
    have h3 := isColimitCofanMkObjOfIsColimit L _ _ h2
    refine IsColimit.ofIsoColimit h3 (Cofan.ext i fun g => ?_)
    change L.map (prod.lift (act ρ g) (𝟙 _)) ≫ i.hom = prod.lift (L.map (act ρ g)) (𝟙 _)
    ext
    · simp [i, ← L.map_comp]
    · simp [i, ← L.map_comp]

omit [HasFiniteLimits E] in
lemma prod_presheaf_ext {C : Type v} [SmallCategory C] {F F' : Cᵒᵖ ⥤ Type v} {c : C}
    {z z' : (F ⨯ F').obj (op c)}
    (h₁ : (prod.fst : F ⨯ F' ⟶ F).app _ z = (prod.fst : F ⨯ F' ⟶ F).app _ z')
    (h₂ : (prod.snd : F ⨯ F' ⟶ F').app _ z = (prod.snd : F ⨯ F' ⟶ F').app _ z') : z = z' := by
  obtain ⟨a, rfl⟩ := yonedaEquiv.surjective z
  obtain ⟨a', rfl⟩ := yonedaEquiv.surjective z'
  refine congrArg _ (Limits.prod.hom_ext (yonedaEquiv.injective ?_) (yonedaEquiv.injective ?_))
  · exact (yonedaEquiv_comp _ _).trans (h₁.trans (yonedaEquiv_comp _ _).symm)
  · exact (yonedaEquiv_comp _ _).trans (h₂.trans (yonedaEquiv_comp _ _).symm)

variable (G) in
/-- The regular representation is a torsor. -/
lemma isConstTorsor_yoneda :
    IsConstTorsor G ((OneObj G)ᵒᵖ ⥤ Type v) (yoneda : OneObj G ⥤ _) := by
  let P : (OneObj G)ᵒᵖ ⥤ Type v := yoneda.obj (OneObj.pt G)
  refine ⟨?_, ⟨?_⟩⟩
  · refine ⟨fun u w huw => ?_⟩
    ext c x
    have h1 : x = (terminal.from P).app c (1 : G) :=
      ConcreteCategory.congr_hom ((((terminalIsTerminal (C := (OneObj G)ᵒᵖ ⥤ Type v)).isTerminalObj
        ((evaluation _ _).obj c) _)).hom_ext (↾fun _ : PUnit.{v + 1} => x)
          (↾fun _ => (terminal.from P).app c (1 : G))) PUnit.unit
    rw [h1]
    exact ConcreteCategory.congr_hom (congrArg (fun k => NatTrans.app k c) huw) (1 : G)
  · let p₁ (c : (OneObj G)ᵒᵖ) (z : (P ⨯ P).obj c) : G := (prod.fst : P ⨯ P ⟶ P).app c z
    let p₂ (c : (OneObj G)ᵒᵖ) (z : (P ⨯ P).obj c) : G := (prod.snd : P ⨯ P ⟶ P).app c z
    have h₁ : ∀ {c c'} (k : c ⟶ c') (z : (P ⨯ P).obj c),
        p₁ c' ((P ⨯ P).map k z) = p₁ c z * (k.unop : G) := fun k z =>
      NatTrans.naturality_apply (prod.fst : P ⨯ P ⟶ P) k z
    have h₂ : ∀ {c c'} (k : c ⟶ c') (z : (P ⨯ P).obj c),
        p₂ c' ((P ⨯ P).map k z) = p₂ c z * (k.unop : G) := fun k z =>
      NatTrans.naturality_apply (prod.snd : P ⨯ P ⟶ P) k z
    let i (g : G) : P ⟶ P ⨯ P := prod.lift (act yoneda g) (𝟙 _)
    have hi₁ : ∀ (g : G) c (x : P.obj c), p₁ c ((i g).app c x) = g * (show G from x) := fun g c x =>
      ConcreteCategory.congr_hom (congrArg (fun k => NatTrans.app k c)
        (prod.lift_fst (act yoneda g) (𝟙 P))) x
    have hi₂ : ∀ (g : G) c (x : P.obj c), p₂ c ((i g).app c x) = x := fun g c x =>
      ConcreteCategory.congr_hom (congrArg (fun k => NatTrans.app k c)
        (prod.lift_snd (act yoneda g) (𝟙 P))) x
    have hz : ∀ c (z : (P ⨯ P).obj c), (i (p₁ c z * (p₂ c z)⁻¹)).app c
        ((prod.snd : P ⨯ P ⟶ P).app c z) = z := fun ⟨c⟩ z => by
      refine prod_presheaf_ext ?_ (hi₂ _ _ _)
      refine (hi₁ _ _ _).trans ?_
      exact inv_mul_cancel_right (p₁ (op c) z) (p₂ (op c) z)
    refine Cofan.IsColimit.mk _ (fun s =>
      { app := fun c => ↾fun z => (s.inj (p₁ c z * (p₂ c z)⁻¹)).app c
          ((prod.snd : P ⨯ P ⟶ P).app c z)
        naturality := fun c c' k => ?_ }) (fun s g => ?_) fun s m hm => ?_
    · ext z
      have h3 : p₁ c' ((P ⨯ P).map k z) * (p₂ c' ((P ⨯ P).map k z))⁻¹ = p₁ c z * (p₂ c z)⁻¹ := by
        rw [h₁, h₂, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      refine (congrArg (fun g => (s.inj g).app c' ((prod.snd : P ⨯ P ⟶ P).app c'
        ((P ⨯ P).map k z))) h3).trans ?_
      refine (congrArg ((s.inj (p₁ c z * (p₂ c z)⁻¹)).app c')
        (NatTrans.naturality_apply (prod.snd : P ⨯ P ⟶ P) k z)).trans ?_
      exact NatTrans.naturality_apply (s.inj (p₁ c z * (p₂ c z)⁻¹)) k _
    · ext c x
      change (s.inj (p₁ c ((i g).app c x) * (p₂ c ((i g).app c x))⁻¹)).app c
        (p₂ c ((i g).app c x)) = _
      have h3 := hi₁ g c x
      rw [h3, hi₂]
      have h4 : g * (show G from x) * (show G from x)⁻¹ = g := mul_inv_cancel_right g _
      exact congrArg (fun g => (s.inj g).app c x) h4
    · ext c z
      have h5 := ConcreteCategory.congr_hom (congrArg (fun k => NatTrans.app k c)
        (hm (p₁ c z * (p₂ c z)⁻¹))) ((prod.snd : P ⨯ P ⟶ P).app c z)
      refine Eq.trans ?_ h5
      exact (congrArg (m.app c) (hz c z)).symm

omit [HasFiniteLimits E] in
lemma app_congr {D : Type v} [SmallCategory D] {K : GrothendieckTopology D}
    {A B : Sheaf K (Type v)} {a b : A ⟶ B} (h : a = b) {d : Dᵒᵖ} (x : A.obj.obj d) :
    a.hom.app d x = b.hom.app d x := by rw [h]

/-- A torsor of sheaves is a locally filtering functor. -/
lemma IsConstTorsor.isLocallyFiltering {D : Type v} [SmallCategory D] {K : GrothendieckTopology D}
    {ρ : OneObj G ⥤ Sheaf K (Type v)} (h : IsConstTorsor G _ ρ) :
    LeanPool.ClassifyingTopoi.IsLocallyFiltering K (ρ ⋙ sheafToPresheaf K (Type v)) := by
  obtain ⟨h1, ⟨h2⟩⟩ := h
  let X := carrier ρ
  have hE := isGiraudTopos_iff.1 (sheaf_isGiraudTopos K)
  refine ⟨fun d => ?_, fun d c₁ c₂ x₁ x₂ => ?_, fun d c c' u w x hx => ?_⟩
  · let b : ((⊤_ Sheaf K (Type v)) : Sheaf K (Type v)).obj.obj (op d) :=
      genEquiv K d _ (terminal.from _)
    obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (fun _ : PUnit.{v + 1} => terminal.from X)
      (fun u w huw => (cancel_epi (terminal.from X)).1 (huw PUnit.unit)) b
    exact ⟨S, hS, fun e k hk => let ⟨_, y, _⟩ := hS' k hk; ⟨OneObj.pt G, ⟨y⟩⟩⟩
  · obtain rfl : c₁ = OneObj.pt G := rfl
    obtain rfl : c₂ = OneObj.pt G := rfl
    let g₁ := (genEquiv K d X).symm x₁
    let g₂ := (genEquiv K d X).symm x₂
    let b : (X ⨯ X).obj.obj (op d) := genEquiv K d _ (prod.lift g₁ g₂)
    obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (fun g => prod.lift (act ρ g) (𝟙 X))
      (fun u w huw => Cofan.IsColimit.hom_ext h2 _ _ huw) b
    refine ⟨S, hS, fun e k hk => ?_⟩
    obtain ⟨g, y, hy⟩ := hS' k hk
    have hb₁ : (prod.fst : X ⨯ X ⟶ X).hom.app (op d) b = x₁ := by
      rw [← genEquiv_comp, prod.lift_fst]
      exact (genEquiv K d X).apply_symm_apply x₁
    have hb₂ : (prod.snd : X ⨯ X ⟶ X).hom.app (op d) b = x₂ := by
      rw [← genEquiv_comp, prod.lift_snd]
      exact (genEquiv K d X).apply_symm_apply x₂
    refine ⟨OneObj.pt G, g, (1 : G), y, ?_, ?_⟩
    · have h3 := congrArg ((prod.fst : X ⨯ X ⟶ X).hom.app (op e)) hy
      rw [NatTrans.naturality_apply, hb₁] at h3
      refine Eq.trans ?_ h3
      exact app_congr (prod.lift_fst (act ρ g) (𝟙 X)).symm y
    · have h3 := congrArg ((prod.snd : X ⨯ X ⟶ X).hom.app (op e)) hy
      rw [NatTrans.naturality_apply, hb₂] at h3
      refine Eq.trans ?_ h3
      exact app_congr ((ρ.map_id _).trans (prod.lift_snd (act ρ g) (𝟙 X)).symm) y
  · obtain rfl : c = OneObj.pt G := rfl
    obtain rfl : c' = OneObj.pt G := rfl
    by_cases huw : (show G from u) = w
    · refine ⟨⊤, K.top_mem d, fun e k _ => ⟨OneObj.pt G, (1 : G), X.obj.map k.op x, ?_, ?_⟩⟩
      · rw [show u = w from huw]
      · exact app_congr (ρ.map_id (OneObj.pt G)) (X.obj.map k.op x)
    · let a := (genEquiv K d X).symm x
      have h3 : ∀ g : G, genEquiv K d X (a ≫ act ρ g) = (act ρ g).hom.app (op d) x := fun g => by
        rw [genEquiv_comp, Equiv.apply_symm_apply]
      have h4 : a ≫ act ρ (show G from u) = a ≫ act ρ (show G from w) :=
        (genEquiv K d X).injective ((h3 _).trans (Eq.trans hx (h3 _).symm))
      have h5 : a ≫ prod.lift (act ρ (show G from u)) (𝟙 _) =
          a ≫ prod.lift (act ρ (show G from w)) (𝟙 _) := by
        refine Limits.prod.hom_ext ?_ ?_
        · simpa using h4
        · simp
      have h6 := bot_mem_of_isInitial (hE.disjoint _ h2 _ _ huw a a h5)
      exact ⟨⊥, h6, fun e k hk => hk.elim⟩

/-- ORG14LNb5gE-11667 (3:14:27) [prop] Let `X` be an object of a topos `E` with an action of the
discrete group `G`. The extension of `X` to a functor `B_G ⥤ E` commuting with colimits is left
exact if and only if `X` is a torsor under the constant group `G_E`. (Here `B_G` is the topos of
presheaves on `G`, that is of the right `G`-sets.) -/
@[buffalo "ORG14LNb5gE-11667"]
theorem isFlat_iff_isConstTorsor (hE : IsGiraudTopos E) (ρ : OneObj G ⥤ E) :
    IsFlatFunctor (OneObj G) E ρ ↔ IsConstTorsor G E ρ := by
  constructor
  · rintro ⟨L, hL, ⟨e⟩⟩
    have := hL.1
    have := hL.2
    exact ((isConstTorsor_yoneda G).comp L).of_iso e
  · intro h
    obtain ⟨D, _, K, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hE
    have h1 : IsConstTorsor G _ (ρ ⋙ e.functor) := h.comp e.functor
    obtain ⟨L, hL, hL', ⟨i⟩⟩ := LeanPool.ClassifyingTopoi.exists_leftAdjoint_of_isLocallyFiltering
      (J := (⊥ : GrothendieckTopology (OneObj G))) (ρ ⋙ e.functor) h1.isLocallyFiltering
      fun X S hS Z u w huw => by
        rw [GrothendieckTopology.bot_covering] at hS
        subst hS
        simpa using huw (𝟙 X) trivial
    let a := presheafToSheaf (⊥ : GrothendieckTopology (OneObj G)) (Type v)
    have ha : a.IsLeftAdjoint := (sheafificationAdjunction _ (Type v)).isLeftAdjoint
    refine ⟨a ⋙ L ⋙ e.inverse, ⟨?_, inferInstance⟩, ⟨?_⟩⟩
    · have : PreservesFiniteLimits (L ⋙ e.inverse) := comp_preservesFiniteLimits _ _
      exact comp_preservesFiniteLimits _ _
    · exact (Functor.associator yoneda (a ⋙ L) e.inverse).symm ≪≫
        Functor.isoWhiskerRight i e.inverse ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft ρ e.unitIso.symm ≪≫ Functor.rightUnitor ρ

variable (G) in
/-- ORG14LNb5gE-11667 (3:14:27) [prop] The topos `B_G` classifies the torsors under the constant
group `G`: for every topos `E`, the category of the inverse images `B_G ⥤ E` is equivalent, by the
restriction to the regular representation, to that of the `G_E`-torsors of `E`, with the morphisms
commuting with `G`. This is also the case of the constant group, over the base topos `Set`, of
URU5jgTvjhU-37271 (10:21:11) [thm] and of ORG14LNb5gE-12798 (3:33:18) [prop]; the case of a group
object of an arbitrary base topos is `Buffalo.Topos.Classify.torsorsClassifiedOver`. -/
@[buffalo "ORG14LNb5gE-11667", buffalo "URU5jgTvjhU-37271", buffalo "ORG14LNb5gE-12798"]
noncomputable def torsorsClassified (hE : IsGiraudTopos E) :
    InvIm ((OneObj G)ᵒᵖ ⥤ Type v) E ≌ (IsConstTorsor G E).FullSubcategory :=
  have := hasColimits_of_isGiraudTopos hE
  have := restrictPresheaf_isEquivalence (C := OneObj G) (E := E)
  (restrictPresheaf (OneObj G) E).asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr (funext fun ρ => propext (isFlat_iff_isConstTorsor hE ρ)))

/-- ORG14LNb5gE-11533 (3:12:13) [prop] Let `L : B_G ⥤ E` be a functor commuting with colimits which
extends an object `X` of `E` with an action of `G`. Then `L(P)` is the contracted product
`P ∧^G X`: the morphisms `L(P) → Z` correspond to the families of morphisms `f_p : X → Z`, `p ∈ P`,
such that `f_{p g} = f_p ∘ g`. -/
@[buffalo "ORG14LNb5gE-11533"]
theorem contracted_universal {E : Type w} [Category.{v} E] {ρ : OneObj G ⥤ E}
    (L : ((OneObj G)ᵒᵖ ⥤ Type v) ⥤ E) [L.IsLeftAdjoint] (e : yoneda ⋙ L ≅ ρ)
    (P : (OneObj G)ᵒᵖ ⥤ Type v) {Z : E} (f : P.obj (op (OneObj.pt G)) → (carrier ρ ⟶ Z)) :
    (∃! t : L.obj P ⟶ Z, ∀ p, e.inv.app _ ≫ L.map (yonedaEquiv.symm p) ≫ t = f p) ↔
      ∀ (g : G) p, f (P.map (Quiver.Hom.op (X := OneObj.pt G) (Y := OneObj.pt G) g) p) =
        act ρ g ≫ f p := by
  let adj := Adjunction.ofIsLeftAdjoint L
  have key : ∀ (t : L.obj P ⟶ Z) (p : P.obj (op (OneObj.pt G))),
      (adj.homEquiv _ _ t).app _ p =
        yonedaEquiv (adj.homEquiv _ _ (L.map (yonedaEquiv.symm p) ≫ t)) := by
    intro t p
    rw [adj.homEquiv_naturality_left, yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hmap : ∀ (g : G) (p : P.obj (op (OneObj.pt G))),
      yonedaEquiv.symm (P.map (Quiver.Hom.op (X := OneObj.pt G) (Y := OneObj.pt G) g) p) =
        yoneda.map (X := OneObj.pt G) (Y := OneObj.pt G) g ≫ yonedaEquiv.symm p := fun g p =>
    (yonedaEquiv_symm_map _ _)
  constructor
  · rintro ⟨t, ht, -⟩ g p
    rw [← ht, ← ht, hmap, L.map_comp]
    have h1 := e.inv.naturality (X := OneObj.pt G) (Y := OneObj.pt G) g
    rw [← Category.assoc (act ρ g), h1, Category.assoc, Category.assoc]
    rfl
  · intro h
    let φ (p : P.obj (op (OneObj.pt G))) : (L.rightAdjoint.obj Z).obj (op (OneObj.pt G)) :=
      yonedaEquiv (adj.homEquiv _ _ (e.hom.app (OneObj.pt G) ≫ f p))
    have hφ : ∀ (g : G) p, φ (P.map (Quiver.Hom.op (X := OneObj.pt G) (Y := OneObj.pt G) g) p) =
        (L.rightAdjoint.obj Z).map
          (Quiver.Hom.op (X := OneObj.pt G) (Y := OneObj.pt G) g) (φ p) := by
      intro g p
      have h1 := e.hom.naturality (X := OneObj.pt G) (Y := OneObj.pt G) g
      change yonedaEquiv (adj.homEquiv _ _ (e.hom.app (OneObj.pt G) ≫ f _)) = _
      rw [h, ← reassoc_of% h1]
      exact (congrArg yonedaEquiv (adj.homEquiv_naturality_left _ _)).trans
        (yonedaEquiv_naturality _ _).symm
    let f' : P ⟶ L.rightAdjoint.obj Z :=
      { app := fun _ => ↾φ
        naturality := fun _ _ k => by
          ext p
          exact hφ k.unop p }
    have h2 : ∀ (t : L.obj P ⟶ Z) (p : P.obj (op (OneObj.pt G))),
        e.inv.app _ ≫ L.map (yonedaEquiv.symm p) ≫ t = f p ↔
          (adj.homEquiv _ _ t).app (op (OneObj.pt G)) p = φ p := by
      intro t p
      rw [key]
      refine ((e.app (OneObj.pt G)).inv_comp_eq).trans ?_
      exact ((adj.homEquiv _ _).trans yonedaEquiv).injective.eq_iff.symm
    refine ⟨(adj.homEquiv _ _).symm f', fun p => (h2 _ p).2 ?_, fun t ht => ?_⟩
    · rw [Equiv.apply_symm_apply]
      rfl
    · rw [Equiv.eq_symm_apply]
      refine NatTrans.ext (funext fun _ => ?_)
      ext p
      exact (h2 t p).1 (ht p)

end Group

end Buffalo.Topos.Classify
