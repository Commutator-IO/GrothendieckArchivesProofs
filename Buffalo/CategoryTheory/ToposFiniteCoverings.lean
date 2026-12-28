/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposTorsors
import Grothendieck.Attr

/-!
# Buffalo, topos theory: objects locally isomorphic to a finite set

Let `I` be a finite set and `E` the topos of the sheaves on a small site. The objects of `E` which
are locally isomorphic to the constant object `I`, with their isomorphisms, are equivalent to the
torsors under the symmetric group of `I`, hence to the inverse images from the topos of the
`𝔖_I`-sets to `E`.

## Main results

* `homOfRel`: a morphism of sheaves defined by a relation which is locally a function;
* `isConstTorsor_iff_local`: the torsors under a constant group, on sections;
* `basisTorsor`: the torsor of the isomorphisms of the constant object `I` with an object which is
  locally isomorphic to it;
* `locConstEquivTorsors`, `finiteCoveringsClassified`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

variable {D : Type v} [SmallCategory D] {K : GrothendieckTopology D}

/-! ## Morphisms defined by local relations -/

section Rel

variable {A : Dᵒᵖ ⥤ Type v} {B : Sheaf K (Type v)}
  (R : ∀ d : D, A.obj (op d) → B.obj.obj (op d) → Prop)

/-- A sheaf is separated. -/
lemma sheaf_ext (B : Sheaf K (Type v)) {d : D} {b b' : B.obj.obj (op d)} (S : Sieve d)
    (hS : S ∈ K d) (h : ∀ ⦃e : D⦄ (k : e ⟶ d), S k → B.obj.map k.op b = B.obj.map k.op b') :
    b = b' :=
  (((isSheaf_iff_isSheaf_of_type _ _).1 B.property).isSeparated S hS).ext h

lemma map_comp_op (A : Dᵒᵖ ⥤ Type v) {e d c : D} (k : e ⟶ d) (l : d ⟶ c) (a : A.obj (op c)) :
    A.map (k ≫ l).op a = A.map k.op (A.map l.op a) := by
  rw [op_comp, Functor.map_comp]
  rfl

lemma hom_map {A B : Sheaf K (Type v)} (f : A ⟶ B) {e d : D} (k : e ⟶ d) (a : A.obj.obj (op d)) :
    B.obj.map k.op (f.hom.app (op d) a) = f.hom.app (op e) (A.obj.map k.op a) :=
  (NatTrans.naturality_apply f.hom k.op a).symm

lemma sheafHom_ext {A B : Sheaf K (Type v)} {f g : A ⟶ B}
    (h : ∀ (d : D) (a : A.obj.obj (op d)), f.hom.app (op d) a = g.hom.app (op d) a) : f = g := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨d⟩ => ?_))
  ext a
  exact h d a

/-- Over an object covered by the empty family, a sheaf has one section. -/
lemma sheaf_subsingleton (B : Sheaf K (Type v)) {d : D} (h : (⊥ : Sieve d) ∈ K d)
    (b b' : B.obj.obj (op d)) : b = b' :=
  sheaf_ext B ⊥ h fun _ _ hk => hk.elim

/-- A relation between a presheaf and a sheaf which is stable under restriction, functional, and
defined locally, comes from a unique morphism. -/
theorem homOfRel (h₁ : ∀ ⦃e d : D⦄ (k : e ⟶ d) a b, R d a b → R e (A.map k.op a) (B.obj.map k.op b))
    (h₂ : ∀ d a b b', R d a b → R d a b' → b = b')
    (h₃ : ∀ d a, ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k → ∃ b, R e (A.map k.op a) b) :
    ∃ f : A ⟶ B.obj, ∀ d a b, R d a b → f.app (op d) a = b := by
  have hB : Presieve.IsSheaf K B.obj := (isSheaf_iff_isSheaf_of_type _ _).1 B.property
  have key : ∀ d (a : A.obj (op d)), ∃ b : B.obj.obj (op d), ∀ ⦃e : D⦄ (k : e ⟶ d) b',
      R e (A.map k.op a) b' → B.obj.map k.op b = b' := by
    intro d a
    obtain ⟨S, hS, h⟩ := h₃ d a
    choose t ht using h
    have ht' : Presieve.FamilyOfElements.Compatible (R := S.arrows) t := by
      intro e₁ e₂ e k₁ k₂ f₁ f₂ hf₁ hf₂ w
      refine h₂ e (A.map (k₁ ≫ f₁).op a) _ _ ?_ ?_
      · have := h₁ k₁ _ _ (ht f₁ hf₁)
        rwa [← map_comp_op] at this
      · have := h₁ k₂ _ _ (ht f₂ hf₂)
        rwa [← map_comp_op, ← w] at this
    obtain ⟨b, hb, -⟩ := hB S hS t ht'
    refine ⟨b, fun e k b' hb' => ?_⟩
    refine sheaf_ext B (S.pullback k) (K.pullback_stable k hS) fun e' l hl => ?_
    rw [← map_comp_op, hb (l ≫ k) hl]
    refine h₂ e' (A.map (l ≫ k).op a) _ _ (ht _ hl) ?_
    rw [map_comp_op]
    exact h₁ l _ _ hb'
  choose φ hφ using key
  refine ⟨{ app := fun d => ↾fun a => φ d.unop a, naturality := ?_ }, fun d a b h => ?_⟩
  · rintro ⟨d⟩ ⟨e⟩ ⟨k⟩
    ext a
    change φ e (A.map k.op a) = B.obj.map k.op (φ d a)
    obtain ⟨S, hS, h⟩ := h₃ e (A.map k.op a)
    refine sheaf_ext B S hS fun e' l hl => ?_
    obtain ⟨b, hb⟩ := h l hl
    rw [hφ _ _ l b hb, ← map_comp_op]
    refine (hφ _ _ (l ≫ k) b ?_).symm
    rwa [map_comp_op]
  · have := hφ d a (𝟙 d) b (by simpa using h)
    simpa using this

end Rel

/-! ## Torsors on sections -/

/-- The value of `X ⨯ Y` on `d` is the product of the values. -/
noncomputable def pairEquiv (X Y : Sheaf K (Type v)) (d : D) :
    (X ⨯ Y).obj.obj (op d) ≃ X.obj.obj (op d) × Y.obj.obj (op d) where
  toFun z := ((prod.fst : X ⨯ Y ⟶ X).hom.app _ z, (prod.snd : X ⨯ Y ⟶ Y).hom.app _ z)
  invFun z := genEquiv K d _ (prod.lift ((genEquiv K d X).symm z.1) ((genEquiv K d Y).symm z.2))
  left_inv z := by
    obtain ⟨a, rfl⟩ := (genEquiv K d _).surjective z
    refine congrArg _ ?_
    refine Limits.prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Equiv.symm_apply_eq]
      exact (genEquiv_comp ..).symm
    · rw [prod.lift_snd, Equiv.symm_apply_eq]
      exact (genEquiv_comp ..).symm
  right_inv z := by
    refine Prod.ext ?_ ?_
    · refine (genEquiv_comp ..).symm.trans ?_
      rw [prod.lift_fst, Equiv.apply_symm_apply]
    · refine (genEquiv_comp ..).symm.trans ?_
      rw [prod.lift_snd, Equiv.apply_symm_apply]

lemma pairEquiv_map (X Y : Sheaf K (Type v)) {e d : D} (k : e ⟶ d) (z : (X ⨯ Y).obj.obj (op d)) :
    pairEquiv X Y e ((X ⨯ Y).obj.map k.op z) =
      (X.obj.map k.op (pairEquiv X Y d z).1, Y.obj.map k.op (pairEquiv X Y d z).2) :=
  Prod.ext (hom_map (prod.fst : X ⨯ Y ⟶ X) k z).symm (hom_map (prod.snd : X ⨯ Y ⟶ Y) k z).symm

variable {G : Type v} [Group G]

/-- The action of `g` on a section. -/
abbrev actS (ρ : OneObj G ⥤ Sheaf K (Type v)) (g : G) {d : D} (x : (carrier ρ).obj.obj (op d)) :
    (carrier ρ).obj.obj (op d) := (act ρ g).hom.app (op d) x

lemma actS_map (ρ : OneObj G ⥤ Sheaf K (Type v)) (g : G) {e d : D} (k : e ⟶ d)
    (x : (carrier ρ).obj.obj (op d)) :
    (carrier ρ).obj.map k.op (actS ρ g x) = actS ρ g ((carrier ρ).obj.map k.op x) :=
  hom_map (act ρ g) k x

/-- A sheaf with an action of `G` is a torsor if and only if: it has sections locally; two sections
are locally conjugate; `g x = g' x` with `g ≠ g'` is only possible over an object covered by the
empty family. -/
theorem isConstTorsor_iff_local (ρ : OneObj G ⥤ Sheaf K (Type v)) :
    IsConstTorsor G _ ρ ↔
      (∀ d : D, ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k → Nonempty ((carrier ρ).obj.obj (op e))) ∧
      (∀ (d : D) (x y : (carrier ρ).obj.obj (op d)), ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k →
        ∃ g, (carrier ρ).obj.map k.op x = actS ρ g ((carrier ρ).obj.map k.op y)) ∧
      ∀ (d : D) (g g' : G) (x : (carrier ρ).obj.obj (op d)), g ≠ g' → actS ρ g x = actS ρ g' x →
        (⊥ : Sieve d) ∈ K d := by
  have hE := isGiraudTopos_iff.1 (sheaf_isGiraudTopos K)
  let X := carrier ρ
  have hi : ∀ (g : G) (d : D) (x : X.obj.obj (op d)),
      pairEquiv X X d ((prod.lift (act ρ g) (𝟙 X)).hom.app _ x) = (actS ρ g x, x) := fun g d x =>
    Prod.ext (app_congr (prod.lift_fst (act ρ g) (𝟙 X)) x)
      (app_congr (prod.lift_snd (act ρ g) (𝟙 X)) x)
  constructor
  · rintro ⟨h1, ⟨h2⟩⟩
    refine ⟨fun d => ?_, fun d x y => ?_, fun d g g' x hg hx => ?_⟩
    · let b : ((⊤_ Sheaf K (Type v)) : Sheaf K (Type v)).obj.obj (op d) :=
        genEquiv K d _ (terminal.from _)
      obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (fun _ : PUnit.{v + 1} => terminal.from X)
        (fun u w huw => (cancel_epi (terminal.from X)).1 (huw PUnit.unit)) b
      exact ⟨S, hS, fun e k hk => let ⟨_, y, _⟩ := hS' k hk; ⟨y⟩⟩
    · obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (fun g => prod.lift (act ρ g) (𝟙 X))
        (fun u w huw => Cofan.IsColimit.hom_ext h2 _ _ huw) ((pairEquiv X X d).symm (x, y))
      refine ⟨S, hS, fun e k hk => ?_⟩
      obtain ⟨g, z, hz⟩ := hS' k hk
      have h3 := congrArg (pairEquiv X X e) hz
      rw [hi, pairEquiv_map, Equiv.apply_symm_apply] at h3
      refine ⟨g, (congrArg Prod.fst h3).symm.trans (congrArg (actS ρ g) (congrArg Prod.snd h3))⟩
    · let a := (genEquiv K d X).symm x
      refine bot_mem_of_isInitial (hE.disjoint _ h2 _ _ hg a a ((genEquiv K d _).injective ?_))
      rw [genEquiv_comp, genEquiv_comp, Equiv.apply_symm_apply]
      refine (pairEquiv X X d).injective ?_
      exact (hi g d x).trans ((Prod.ext hx rfl : (actS ρ g x, x) = (actS ρ g' x, x)).trans
        (hi g' d x).symm)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun {Z} u w huw => ?_⟩, ⟨?_⟩⟩
    · refine sheafHom_ext fun d z => ?_
      obtain ⟨S, hS, h⟩ := h1 d
      refine sheaf_ext Z S hS fun e k hk => ?_
      obtain ⟨x⟩ := h k hk
      have hz : (⊤_ Sheaf K (Type v)).obj.map k.op z = (terminal.from X).hom.app _ x :=
        (genEquiv K e _).symm.injective (Subsingleton.elim _ _)
      rw [hom_map, hom_map]
      exact (congrArg _ hz).trans ((app_congr huw x).trans (congrArg _ hz).symm)
    · have key : ∀ s : Cofan fun _ : G => X, ∃ f : X ⨯ X ⟶ s.pt, ∀ g : G,
          prod.lift (act ρ g) (𝟙 X) ≫ f = s.inj g := by
        intro s
        refine Exists.elim (homOfRel (A := (X ⨯ X).obj) (B := s.pt)
          (fun d z t => ∃ g, (pairEquiv X X d z).1 = actS ρ g (pairEquiv X X d z).2 ∧
            (s.inj g).hom.app _ (pairEquiv X X d z).2 = t) ?_ ?_ ?_) ?_
        · rintro e d k z _ ⟨g, hg, rfl⟩
          refine ⟨g, ?_, ?_⟩
          · rw [pairEquiv_map, hg, actS_map]
          · rw [pairEquiv_map]
            exact (hom_map (s.inj g) k _).symm
        · rintro d z _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
          by_cases hgg : g = g'
          · rw [hgg]
          · exact sheaf_subsingleton _ (h3 d g g' _ hgg (hg.symm.trans hg')) _ _
        · intro d z
          obtain ⟨S, hS, h⟩ := h2 d (pairEquiv X X d z).1 (pairEquiv X X d z).2
          refine ⟨S, hS, fun e k hk => ?_⟩
          obtain ⟨g, hg⟩ := h k hk
          exact ⟨_, g, by rw [pairEquiv_map]; exact hg, rfl⟩
        · intro f hf
          refine ⟨⟨f⟩, fun g => sheafHom_ext fun d x => ?_⟩
          refine hf d _ _ ⟨g, ?_, ?_⟩
          · exact (congrArg Prod.fst (hi g d x)).trans
              (congrArg (actS ρ g) (congrArg Prod.snd (hi g d x))).symm
          · exact congrArg _ (congrArg Prod.snd (hi g d x))
      choose f hf using key
      refine Cofan.IsColimit.mk _ f (fun s g => hf s g) fun s m hm => ?_
      refine sheafHom_ext fun d z => ?_
      obtain ⟨S, hS, h⟩ := h2 d (pairEquiv X X d z).1 (pairEquiv X X d z).2
      refine sheaf_ext s.pt S hS fun e k hk => ?_
      obtain ⟨g, hg⟩ := h k hk
      have hz : (X ⨯ X).obj.map k.op z = (prod.lift (act ρ g) (𝟙 X)).hom.app _
          (X.obj.map k.op (pairEquiv X X d z).2) := by
        refine (pairEquiv X X e).injective ?_
        rw [hi, pairEquiv_map]
        exact Prod.ext hg rfl
      rw [hom_map, hom_map]
      refine (congrArg _ hz).trans (Eq.trans ?_ (congrArg _ hz).symm)
      exact app_congr ((hm g).trans (hf s g).symm) (X.obj.map k.op (pairEquiv X X d z).2)

/-- A morphism of sheaves which is injective on the sections and locally surjective is an
isomorphism. -/
theorem isIso_of_local {A B : Sheaf K (Type v)} (f : A ⟶ B)
    (h₁ : ∀ (d : D) (a a' : A.obj.obj (op d)), f.hom.app _ a = f.hom.app _ a' → a = a')
    (h₂ : ∀ (d : D) (b : B.obj.obj (op d)), ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k →
      ∃ a, f.hom.app _ a = B.obj.map k.op b) : IsIso f := by
  obtain ⟨g, hg⟩ := homOfRel (A := B.obj) (B := A) (fun d b a => f.hom.app _ a = b)
    (fun e d k b a h => by rw [← h, hom_map]) (fun d b a a' h h' => h₁ d a a' (h.trans h'.symm)) h₂
  have h1 : f ≫ ⟨g⟩ = 𝟙 A := sheafHom_ext fun d a => hg d _ a rfl
  refine ⟨⟨g⟩, h1, sheafHom_ext fun d b => ?_⟩
  obtain ⟨S, hS, h⟩ := h₂ d b
  refine sheaf_ext B S hS fun e k hk => ?_
  obtain ⟨a, ha⟩ := h k hk
  rw [hom_map]
  refine (congrArg _ ha.symm).trans (Eq.trans ?_ ha)
  change f.hom.app _ (g.app _ (f.hom.app _ a)) = _
  rw [hg _ _ a rfl]

/-- A morphism of torsors is an isomorphism. -/
theorem IsConstTorsor.isIso {ρ ρ' : OneObj G ⥤ Sheaf K (Type v)} (h : IsConstTorsor G _ ρ)
    (h' : IsConstTorsor G _ ρ') (f : ρ ⟶ ρ') : IsIso f := by
  obtain ⟨h1, h2, h3⟩ := (isConstTorsor_iff_local ρ).1 h
  obtain ⟨h1', h2', h3'⟩ := (isConstTorsor_iff_local ρ').1 h'
  let f₀ : carrier ρ ⟶ carrier ρ' := f.app (OneObj.pt G)
  have hf : ∀ (g : G) (d : D) (x : (carrier ρ).obj.obj (op d)),
      f₀.hom.app _ (actS ρ g x) = actS ρ' g (f₀.hom.app _ x) := fun g d x =>
    app_congr (f.naturality (X := OneObj.pt G) (Y := OneObj.pt G) g) x
  have : IsIso f₀ := by
    refine isIso_of_local f₀ (fun d a a' haa => ?_) fun d b => ?_
    · obtain ⟨S, hS, H⟩ := h2 d a a'
      refine sheaf_ext _ S hS fun e k hk => ?_
      obtain ⟨g, hg⟩ := H k hk
      by_cases hg1 : g = 1
      · subst hg1
        rw [hg]
        exact app_congr (ρ.map_id (OneObj.pt G)) _
      · refine sheaf_subsingleton _ (h3' e g 1 (f₀.hom.app _ ((carrier ρ).obj.map k.op a')) hg1 ?_)
          _ _
        rw [← hf, ← hg, ← hom_map, haa, hom_map]
        exact (app_congr (ρ'.map_id (OneObj.pt G)) _).symm
    · obtain ⟨S, hS, H⟩ := h1 d
      refine ⟨Sieve.bind S.arrows fun e k hk =>
        (h2' e (((carrier ρ').obj.map k.op b)) (f₀.hom.app _ (H k hk).some)).choose,
        K.bind_covering hS fun e k hk => (h2' e _ _).choose_spec.1, ?_⟩
      rintro e _ ⟨e', l, k, hk, hl, rfl⟩
      obtain ⟨g, hg⟩ := (h2' e' (((carrier ρ').obj.map k.op b))
        (f₀.hom.app _ (H k hk).some)).choose_spec.2 l hl
      refine ⟨actS ρ g ((carrier ρ).obj.map l.op (H k hk).some), ?_⟩
      rw [hf, ← hom_map, ← hg, map_comp_op]
  have (c : OneObj G) : IsIso (f.app c) := this
  exact NatIso.isIso_of_isIso_app f

/-! ## Bases -/

section Basis

variable {I : Type v}

/-- A family `(x_i)`, `i ∈ I`, of sections of `X` over `d` is a basis if it defines an isomorphism
of the constant object `I` with `X` over `d`: every section of `X` over `e → d` is locally one of
the `x_i`, and `x_i = x_j` over `e`, with `i ≠ j`, only if `e` is covered by the empty family. -/
def IsBasis (X : Sheaf K (Type v)) {d : D} (x : I → X.obj.obj (op d)) : Prop :=
  (∀ ⦃e : D⦄ (k : e ⟶ d) (y : X.obj.obj (op e)), ∃ S ∈ K e, ∀ ⦃e' : D⦄ (l : e' ⟶ e), S l →
    ∃ i, X.obj.map l.op y = X.obj.map (l ≫ k).op (x i)) ∧
  ∀ ⦃e : D⦄ (k : e ⟶ d) i j, i ≠ j → X.obj.map k.op (x i) = X.obj.map k.op (x j) →
    (⊥ : Sieve e) ∈ K e

lemma IsBasis.map {X : Sheaf K (Type v)} {d : D} {x : I → X.obj.obj (op d)} (h : IsBasis X x)
    {e : D} (k : e ⟶ d) : IsBasis X fun i => X.obj.map k.op (x i) := by
  refine ⟨fun e' k' y => ?_, fun e' k' i j hij H => ?_⟩
  · obtain ⟨S, hS, H⟩ := h.1 (k' ≫ k) y
    refine ⟨S, hS, fun e'' l hl => ?_⟩
    obtain ⟨i, hi⟩ := H l hl
    exact ⟨i, by rw [hi, ← map_comp_op, Category.assoc]⟩
  · refine h.2 (k' ≫ k) i j hij ?_
    rwa [map_comp_op, map_comp_op]

lemma IsBasis.of_local {X : Sheaf K (Type v)} {d : D} {x : I → X.obj.obj (op d)} {S : Sieve d}
    (hS : S ∈ K d) (h : ∀ ⦃e : D⦄ (k : e ⟶ d), S k → IsBasis X fun i => X.obj.map k.op (x i)) :
    IsBasis X x := by
  refine ⟨fun e k y => ?_, fun e k i j hij H => ?_⟩
  · have h1 := fun (e' : D) (l : e' ⟶ e) (hl : S.pullback k l) =>
      (h (l ≫ k) hl).1 (𝟙 e') (X.obj.map l.op y)
    choose T hT H using h1
    refine ⟨Sieve.bind (S.pullback k).arrows T, K.bind_covering (K.pullback_stable k hS)
      fun e' l hl => hT e' l hl, ?_⟩
    rintro e' _ ⟨e'', l, k', hk', hl, rfl⟩
    obtain ⟨i, hi⟩ := H e'' k' hk' l hl
    refine ⟨i, ?_⟩
    rw [map_comp_op, hi, ← map_comp_op, Category.comp_id, Category.assoc]
  · refine K.transitive (K.pullback_stable k hS) _ fun e' l hl => ?_
    refine K.superset_covering bot_le ((h (l ≫ k) hl).2 (𝟙 e') i j hij ?_)
    refine congrArg (X.obj.map (𝟙 e').op) ?_
    change X.obj.map (l ≫ k).op (x i) = X.obj.map (l ≫ k).op (x j)
    rw [map_comp_op _ l k, map_comp_op _ l k, H]

lemma IsBasis.hom {X Y : Sheaf K (Type v)} {d : D} {x : I → X.obj.obj (op d)} (h : IsBasis X x)
    (f : X ≅ Y) : IsBasis Y fun i => f.hom.hom.app _ (x i) := by
  have hf : ∀ (e : D) (y : Y.obj.obj (op e)), f.hom.hom.app _ (f.inv.hom.app _ y) = y :=
    fun e y => app_congr f.inv_hom_id y
  have hf' : ∀ (e : D) (y : X.obj.obj (op e)), f.inv.hom.app _ (f.hom.hom.app _ y) = y :=
    fun e y => app_congr f.hom_inv_id y
  refine ⟨fun e k y => ?_, fun e k i j hij H => ?_⟩
  · obtain ⟨S, hS, H⟩ := h.1 k (f.inv.hom.app _ y)
    refine ⟨S, hS, fun e' l hl => ?_⟩
    obtain ⟨i, hi⟩ := H l hl
    refine ⟨i, ?_⟩
    rw [hom_map, ← hi, ← hom_map, hf]
  · refine h.2 k i j hij ?_
    rw [hom_map, hom_map] at H
    rw [← hf' e (X.obj.map k.op (x i)), H, hf']

/-- Let `x_i : U ⟶ X` be morphisms of sheaves. They make `U × X` the sum of copies of `U` indexed by
`I` if and only if, for every section `u` of `U`, the family `(x_i(u))` is a basis. -/
theorem isColimit_iff_isBasis {U X : Sheaf K (Type v)} (x : I → (U ⟶ X)) :
    Nonempty (IsColimit (Cofan.mk (U ⨯ X) fun i => prod.lift (𝟙 U) (x i))) ↔
      ∀ (d : D) (u : U.obj.obj (op d)), IsBasis X fun i => (x i).hom.app _ u := by
  have hE := isGiraudTopos_iff.1 (sheaf_isGiraudTopos K)
  have hi : ∀ (i : I) (d : D) (u : U.obj.obj (op d)),
      pairEquiv U X d ((prod.lift (𝟙 U) (x i)).hom.app _ u) = (u, (x i).hom.app _ u) :=
    fun i d u => Prod.ext (app_congr (prod.lift_fst (𝟙 U) (x i)) u)
      (app_congr (prod.lift_snd (𝟙 U) (x i)) u)
  constructor
  · rintro ⟨h⟩ d u
    refine ⟨fun e k y => ?_, fun e k i j hij H => ?_⟩
    · obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (fun i => prod.lift (𝟙 U) (x i))
        (fun u w huw => Cofan.IsColimit.hom_ext h _ _ huw)
        ((pairEquiv U X e).symm (U.obj.map k.op u, y))
      refine ⟨S, hS, fun e' l hl => ?_⟩
      obtain ⟨i, z, hz⟩ := hS' l hl
      have h3 := congrArg (pairEquiv U X e') hz
      rw [hi, pairEquiv_map, Equiv.apply_symm_apply] at h3
      refine ⟨i, (congrArg Prod.snd h3).symm.trans ?_⟩
      rw [map_comp_op, hom_map, hom_map]
      exact congrArg _ (congrArg Prod.fst h3)
    · rw [hom_map, hom_map] at H
      let u' := U.obj.map k.op u
      let a := (genEquiv K e U).symm u'
      refine bot_mem_of_isInitial (hE.disjoint _ h _ _ hij a a ((genEquiv K e _).injective ?_))
      rw [genEquiv_comp, genEquiv_comp, Equiv.apply_symm_apply]
      refine (pairEquiv U X e).injective ?_
      exact (hi i e u').trans ((Prod.ext rfl H :
        (u', (x i).hom.app _ u') = (u', (x j).hom.app _ u')).trans (hi j e u').symm)
  · intro h
    have h2 : ∀ (d : D) (z : (U ⨯ X).obj.obj (op d)), ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k →
        ∃ i, (U ⨯ X).obj.map k.op z =
          (prod.lift (𝟙 U) (x i)).hom.app _ (U.obj.map k.op (pairEquiv U X d z).1) := by
      intro d z
      obtain ⟨S, hS, H⟩ := (h d (pairEquiv U X d z).1).1 (𝟙 d) (pairEquiv U X d z).2
      refine ⟨S, hS, fun e k hk => ?_⟩
      obtain ⟨i, hi'⟩ := H k hk
      refine ⟨i, (pairEquiv U X e).injective ?_⟩
      rw [hi, pairEquiv_map]
      refine Prod.ext rfl (hi'.trans ?_)
      rw [Category.comp_id, hom_map]
    have key : ∀ s : Cofan fun _ : I => U, ∃ f : U ⨯ X ⟶ s.pt, ∀ i : I,
        prod.lift (𝟙 U) (x i) ≫ f = s.inj i := by
      intro s
      refine Exists.elim (homOfRel (A := (U ⨯ X).obj) (B := s.pt)
        (fun d z t => ∃ i u, z = (prod.lift (𝟙 U) (x i)).hom.app _ u ∧
          (s.inj i).hom.app _ u = t) ?_ ?_ ?_) ?_
      · rintro e d k _ _ ⟨i, u, rfl, rfl⟩
        exact ⟨i, U.obj.map k.op u, hom_map _ k u, (hom_map _ k u).symm⟩
      · rintro d _ _ _ ⟨i, u, rfl, rfl⟩ ⟨j, u', hu, rfl⟩
        have hu' := congrArg (pairEquiv U X d) hu
        rw [hi, hi] at hu'
        obtain rfl : u = u' := congrArg Prod.fst hu'
        by_cases hij : i = j
        · rw [hij]
        · refine sheaf_subsingleton _ ((h d u).2 (𝟙 d) i j hij ?_) _ _
          exact congrArg _ (congrArg Prod.snd hu')
      · intro d z
        obtain ⟨S, hS, H⟩ := h2 d z
        refine ⟨S, hS, fun e k hk => ?_⟩
        obtain ⟨i, hi'⟩ := H k hk
        exact ⟨_, i, _, hi', rfl⟩
      · exact fun f hf => ⟨⟨f⟩, fun i => sheafHom_ext fun d u => hf d _ _ ⟨i, u, rfl, rfl⟩⟩
    choose f hf using key
    refine ⟨Cofan.IsColimit.mk _ f (fun s g => hf s g) fun s m hm => sheafHom_ext fun d z => ?_⟩
    obtain ⟨S, hS, H⟩ := h2 d z
    refine sheaf_ext s.pt S hS fun e k hk => ?_
    obtain ⟨i, hi'⟩ := H k hk
    rw [hom_map, hom_map]
    refine (congrArg _ hi').trans (Eq.trans ?_ (congrArg _ hi').symm)
    exact app_congr ((hm i).trans (hf s i).symm) (U.obj.map k.op (pairEquiv U X d z).1)

/-- A finite intersection of covering sieves is covering. -/
lemma exists_le_of_finite [Finite I] {d : D} (S : I → Sieve d) (h : ∀ i, S i ∈ K d) :
    ∃ T ∈ K d, ∀ i, T ≤ S i := by
  classical
  have key : ∀ s : Finset I, ∃ T ∈ K d, ∀ i ∈ s, T ≤ S i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, K.top_mem d, by simp⟩
    | insert a s _ ih =>
      obtain ⟨T, hT, hT'⟩ := ih
      refine ⟨S a ⊓ T, K.intersection_covering (h a) hT, fun i hi => ?_⟩
      obtain rfl | hi := Finset.mem_insert.1 hi
      · exact inf_le_left
      · exact inf_le_right.trans (hT' i hi)
  have := Fintype.ofFinite I
  obtain ⟨T, hT, h⟩ := key Finset.univ
  exact ⟨T, hT, fun i => h i (Finset.mem_univ i)⟩

/-- Two bases indexed by a finite set are locally deduced from each other by a permutation. -/
theorem IsBasis.exists_perm [Finite I] {X : Sheaf K (Type v)} {d : D}
    {x y : I → X.obj.obj (op d)} (hx : IsBasis X x) (hy : IsBasis X y) :
    ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k →
      ∃ g : Equiv.Perm I, ∀ i, X.obj.map k.op (x i) = X.obj.map k.op (y (g⁻¹ i)) := by
  have h := fun i => hy.1 (𝟙 d) (x i)
  choose S hS H using h
  obtain ⟨T, hT, hT'⟩ := exists_le_of_finite S hS
  refine ⟨T, hT, fun e k hk => ?_⟩
  by_cases he : (⊥ : Sieve e) ∈ K e
  · exact ⟨1, fun i => sheaf_subsingleton X he _ _⟩
  · choose σ hσ using fun i => H i k (hT' i _ hk)
    simp only [Category.comp_id] at hσ
    have hinj : Function.Injective σ := fun i j hij => by
      by_contra hne
      exact he (hx.2 k i j hne (by rw [hσ, hσ, hij]))
    refine ⟨(Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj))⁻¹, fun i => ?_⟩
    rw [inv_inv]
    exact hσ i

variable (I) in
/-- The sheaf of the bases of `X` indexed by `I`, that is of the isomorphisms of the constant object
`I` with `X`. -/
def basisSheaf (X : Sheaf K (Type v)) : Sheaf K (Type v) where
  obj :=
    { obj := fun d => {x : I → X.obj.obj (op d.unop) // IsBasis X x}
      map := fun k => ↾fun x => ⟨fun i => X.obj.map k.unop.op (x.val i), x.property.map k.unop⟩
      map_id := fun d => by
        ext x i
        exact ConcreteCategory.congr_hom (X.obj.map_id d) (x.val i)
      map_comp := fun k l => by
        ext x i
        exact ConcreteCategory.congr_hom (X.obj.map_comp k l) (x.val i) }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro d S hS t ht
    have hX : Presieve.IsSheaf K X.obj := (isSheaf_iff_isSheaf_of_type _ _).1 X.property
    let t' (i : I) : Presieve.FamilyOfElements X.obj S.arrows := fun e k hk => (t k hk).val i
    have ht' (i : I) : (t' i).Compatible := fun e₁ e₂ e k₁ k₂ f₁ f₂ hf₁ hf₂ w =>
      congrFun (congrArg Subtype.val (ht k₁ k₂ hf₁ hf₂ w)) i
    choose x hx _ using fun i => hX S hS (t' i) (ht' i)
    refine ⟨⟨x, IsBasis.of_local hS fun e k hk => ?_⟩, fun e k hk => ?_, fun y hy => ?_⟩
    · have h1 : (fun i => X.obj.map k.op (x i)) = (t k hk).val := funext fun i => hx i k hk
      rw [h1]
      exact (t k hk).property
    · exact Subtype.ext (funext fun i => hx i k hk)
    · refine Subtype.ext (funext fun i => sheaf_ext X S hS fun e k hk => ?_)
      exact (congrFun (congrArg Subtype.val (hy k hk)) i).trans (hx i k hk).symm

variable (I) in
/-- The sheaf of the bases of `X` with the action `(g x)_i = x_{g⁻¹ i}` of the permutations. -/
def basisAct (X : Sheaf K (Type v)) : OneObj (Equiv.Perm I) ⥤ Sheaf K (Type v) where
  obj _ := basisSheaf I X
  map (g : Equiv.Perm I) :=
    ⟨{ app := fun d => ↾fun x => ⟨fun i => x.val (g⁻¹ i), by
          refine ⟨fun e k y => ?_, fun e k i j hij H => ?_⟩
          · obtain ⟨S, hS, H⟩ := x.property.1 k y
            refine ⟨S, hS, fun e' l hl => ?_⟩
            obtain ⟨i, hi⟩ := H l hl
            exact ⟨g i, by simpa using hi⟩
          · exact x.property.2 k _ _ (fun h => hij (g⁻¹.injective h)) H⟩
       naturality := fun _ _ _ => rfl }⟩
  map_id _ := rfl
  map_comp (f g : Equiv.Perm I) := by
    refine sheafHom_ext fun d x => Subtype.ext (funext fun i => ?_)
    change x.val ((g * f)⁻¹ i) = x.val (f⁻¹ (g⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

variable (K I) in
/-- The objects of the topos which are locally isomorphic to the constant object `I`. -/
def IsLocConst : ObjectProperty (Sheaf K (Type v)) := fun X =>
  ∀ d : D, ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k → ∃ x : I → X.obj.obj (op e), IsBasis X x

/-- The bases of an object which is locally isomorphic to the constant object `I` form a torsor
under the permutations of `I`. -/
theorem isConstTorsor_basisAct [Finite I] {X : Sheaf K (Type v)} (hX : IsLocConst K I X) :
    IsConstTorsor (Equiv.Perm I) _ (basisAct I X) := by
  refine (isConstTorsor_iff_local _).2 ⟨fun d => ?_, fun d x y => ?_, fun d g g' x hg H => ?_⟩
  · obtain ⟨S, hS, H⟩ := hX d
    exact ⟨S, hS, fun e k hk => let ⟨x, hx⟩ := H k hk; ⟨⟨x, hx⟩⟩⟩
  · obtain ⟨S, hS, H⟩ := x.property.exists_perm y.property
    refine ⟨S, hS, fun e k hk => ?_⟩
    obtain ⟨g, hg⟩ := H k hk
    exact ⟨g, Subtype.ext (funext hg)⟩
  · have h1 : ∃ i, g⁻¹ i ≠ g'⁻¹ i := by
      by_contra h
      push Not at h
      exact hg (inv_injective (Equiv.ext h))
    obtain ⟨i, hi⟩ := h1
    have h2 := congrFun (congrArg Subtype.val H) i
    exact x.property.2 (𝟙 d) _ _ hi (congrArg (X.obj.map (𝟙 d).op) h2)

/-- The intrinsic form of the definition: `X` is locally isomorphic to the constant object `I` if
and only if there is an object `U` with `U ⟶ ⊤_` epimorphic and an isomorphism over `U` of the sum
of copies of `U` indexed by `I` with `U × X`. -/
theorem isLocConst_iff [Finite I] (X : Sheaf K (Type v)) : IsLocConst K I X ↔
    ∃ (U : Sheaf K (Type v)) (_ : Epi (terminal.from U)) (x : I → (U ⟶ X)),
      Nonempty (IsColimit (Cofan.mk (U ⨯ X) fun i => prod.lift (𝟙 U) (x i))) := by
  constructor
  · intro h
    let x (i : I) : basisSheaf I X ⟶ X :=
      ⟨{ app := fun d => ↾fun b => b.val i, naturality := fun _ _ _ => rfl }⟩
    exact ⟨basisSheaf I X, (isConstTorsor_basisAct h).1, x,
      (isColimit_iff_isBasis x).2 fun d u => u.property⟩
  · rintro ⟨U, hU, x, hx⟩ d
    let b : ((⊤_ Sheaf K (Type v)) : Sheaf K (Type v)).obj.obj (op d) :=
      genEquiv K d _ (terminal.from _)
    obtain ⟨S, hS, hS'⟩ := locally_of_jointlyEpi (fun _ : PUnit.{v + 1} => terminal.from U)
      (fun u w huw => (cancel_epi (terminal.from U)).1 (huw PUnit.unit)) b
    exact ⟨S, hS, fun e k hk => let ⟨_, u, _⟩ := hS' k hk
      ⟨_, (isColimit_iff_isBasis x).1 hx e u⟩⟩

/-! ## The equivalence -/

variable (K I) in
/-- The functor which associates to an object which is locally isomorphic to the constant object
`I` the torsor of its bases, the morphisms being the isomorphisms. -/
def basisTorsor [Finite I] : Core (IsLocConst K I).FullSubcategory ⥤
    (IsConstTorsor (Equiv.Perm I) (Sheaf K (Type v))).FullSubcategory where
  obj X := ⟨basisAct I X.of.obj, isConstTorsor_basisAct X.of.property⟩
  map f := ⟨{ app := fun _ => ⟨{ app := fun d => ↾fun x =>
                  ⟨_, x.property.hom ((ObjectProperty.ι _).mapIso f.iso)⟩
                                 naturality := fun d e k => by
                                  ext x
                                  exact Subtype.ext (funext fun i =>
                                    (hom_map f.iso.hom.hom k.unop (x.val i)).symm) }⟩
              naturality := fun _ _ _ => rfl }⟩
  map_id X := rfl
  map_comp f g := rfl

/-- A morphism of torsors of bases comes from a morphism of objects. -/
theorem exists_hom_of_basis [Finite I] {X Y : Sheaf K (Type v)} (hX : IsLocConst K I X)
    (φ : basisAct I X ⟶ basisAct I Y) : ∃ f : X ⟶ Y, ∀ (d : D)
      (x : (basisSheaf I X).obj.obj (op d)) (i : I),
        f.hom.app _ (x.val i) = ((φ.app (OneObj.pt _)).hom.app _ x).val i := by
  let φ₀ : basisSheaf I X ⟶ basisSheaf I Y := φ.app (OneObj.pt _)
  have hφ : ∀ (g : Equiv.Perm I) (d : D) (x : (basisSheaf I X).obj.obj (op d)),
      φ₀.hom.app _ (actS (basisAct I X) g x) = actS (basisAct I Y) g (φ₀.hom.app _ x) :=
    fun g d x => app_congr (φ.naturality (X := OneObj.pt _) (Y := OneObj.pt _) g) x
  refine Exists.elim (homOfRel (A := X.obj) (B := Y) (fun d a b =>
    ∃ (x : (basisSheaf I X).obj.obj (op d)) (i : I), x.val i = a ∧ (φ₀.hom.app _ x).val i = b)
    ?_ ?_ ?_) fun f hf => ⟨⟨f⟩, fun d x i => hf d _ _ ⟨x, i, rfl, rfl⟩⟩
  · rintro e d k _ _ ⟨x, i, rfl, rfl⟩
    refine ⟨(basisSheaf I X).obj.map k.op x, i, rfl, ?_⟩
    rw [← hom_map]
    rfl
  · rintro d a _ _ ⟨x, i, hi, rfl⟩ ⟨x', i', hi', rfl⟩
    obtain ⟨S, hS, H⟩ := x'.property.exists_perm x.property
    refine sheaf_ext Y S hS fun e k hk => ?_
    obtain ⟨g, hg⟩ := H k hk
    have h1 : (basisSheaf I X).obj.map k.op x' =
        actS (basisAct I X) g ((basisSheaf I X).obj.map k.op x) := Subtype.ext (funext hg)
    have h2 : (basisSheaf I Y).obj.map k.op (φ₀.hom.app _ x') =
        actS (basisAct I Y) g ((basisSheaf I Y).obj.map k.op (φ₀.hom.app _ x)) := by
      rw [hom_map, h1, hφ, hom_map]
    have h3 : Y.obj.map k.op ((φ₀.hom.app _ x').val i') =
        Y.obj.map k.op ((φ₀.hom.app _ x).val (g⁻¹ i')) := congrFun (congrArg Subtype.val h2) i'
    rw [h3]
    by_cases hgi : i = g⁻¹ i'
    · rw [hgi]
    · refine sheaf_subsingleton Y (x.property.2 k _ _ hgi ?_) _ _
      rw [hi, ← hi', hg]
  · intro d a
    obtain ⟨S, hS, H⟩ := hX d
    choose x hx using H
    choose T hT H' using fun (e : D) (k : e ⟶ d) (hk : S k) => (hx k hk).1 (𝟙 e) (X.obj.map k.op a)
    refine ⟨Sieve.bind S.arrows T, K.bind_covering hS fun e k hk => hT e k hk, ?_⟩
    rintro e _ ⟨e', l, k, hk, hl, rfl⟩
    obtain ⟨i, hi⟩ := H' e' k hk l hl
    refine ⟨_, ⟨_, (hx k hk).map l⟩, i, ?_, rfl⟩
    rw [map_comp_op, hi, Category.comp_id]

/-- Every section is locally in a basis. -/
lemma IsLocConst.exists_basis {X : Sheaf K (Type v)} (hX : IsLocConst K I X) {d : D}
    (a : X.obj.obj (op d)) : ∃ S ∈ K d, ∀ ⦃e : D⦄ (k : e ⟶ d), S k →
      ∃ (x : (basisSheaf I X).obj.obj (op e)) (i : I), x.val i = X.obj.map k.op a := by
  obtain ⟨S, hS, H⟩ := hX d
  choose x hx using H
  choose T hT H' using fun (e : D) (k : e ⟶ d) (hk : S k) => (hx k hk).1 (𝟙 e) (X.obj.map k.op a)
  refine ⟨Sieve.bind S.arrows T, K.bind_covering hS fun e k hk => hT e k hk, ?_⟩
  rintro e _ ⟨e', l, k, hk, hl, rfl⟩
  obtain ⟨i, hi⟩ := H' e' k hk l hl
  refine ⟨⟨_, (hx k hk).map l⟩, i, ?_⟩
  rw [map_comp_op, hi, Category.comp_id]

instance [Finite I] : (basisTorsor K I).Faithful where
  map_injective {X Y f g} h := by
    have h1 : f.iso.hom.hom = g.iso.hom.hom := by
      refine sheafHom_ext fun d a => ?_
      obtain ⟨S, hS, H⟩ := X.of.property.exists_basis a
      refine sheaf_ext _ S hS fun e k hk => ?_
      obtain ⟨x, i, hi⟩ := H k hk
      rw [hom_map, hom_map, ← hi]
      have h2 := app_congr (congrArg (fun t => NatTrans.app t.hom (OneObj.pt _)) h) (d := op e) x
      exact congrFun (congrArg Subtype.val h2) i
    exact CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _ h1))

/-- A morphism which sends the bases to bases is an isomorphism. -/
theorem isIso_of_basis {X Y : Sheaf K (Type v)} (hX : IsLocConst K I X) (f : X ⟶ Y)
    (hf : ∀ (d : D) (x : I → X.obj.obj (op d)), IsBasis X x →
      IsBasis Y fun i => f.hom.app _ (x i)) : IsIso f := by
  refine isIso_of_local f (fun d a a' haa => ?_) fun d b => ?_
  · obtain ⟨S, hS, H⟩ := hX.exists_basis a
    choose x i hx using H
    choose T hT H' using fun (e : D) (k : e ⟶ d) (hk : S k) =>
      (x k hk).property.1 (𝟙 e) (X.obj.map k.op a')
    refine sheaf_ext _ (Sieve.bind S.arrows T) (K.bind_covering hS fun e k hk => hT e k hk) ?_
    rintro e _ ⟨e', l, k, hk, hl, rfl⟩
    obtain ⟨j, hj⟩ := H' e' k hk l hl
    rw [Category.comp_id] at hj
    rw [map_comp_op, map_comp_op, hj, ← hx k hk]
    by_cases hij : i k hk = j
    · rw [hij]
    · refine sheaf_subsingleton _ ((hf _ _ (x k hk).property).2 l _ _ hij ?_) _ _
      change Y.obj.map l.op (f.hom.app _ ((x k hk).val (i k hk))) =
        Y.obj.map l.op (f.hom.app _ ((x k hk).val j))
      have h1 : Y.obj.map l.op (f.hom.app _ ((x k hk).val j)) =
          Y.obj.map l.op (Y.obj.map k.op (f.hom.app _ a')) := by
        rw [hom_map, ← hj, ← hom_map, ← hom_map]
      rw [h1, hx k hk, ← hom_map, haa]
  · obtain ⟨S, hS, H⟩ := hX d
    choose x hx using H
    choose T hT H' using fun (e : D) (k : e ⟶ d) (hk : S k) =>
      (hf _ _ (hx k hk)).1 (𝟙 e) (Y.obj.map k.op b)
    refine ⟨Sieve.bind S.arrows T, K.bind_covering hS fun e k hk => hT e k hk, ?_⟩
    rintro e _ ⟨e', l, k, hk, hl, rfl⟩
    obtain ⟨i, hi⟩ := H' e' k hk l hl
    refine ⟨X.obj.map l.op (x k hk i), ?_⟩
    rw [map_comp_op, hi, Category.comp_id, ← hom_map]

instance [Finite I] : (basisTorsor K I).Full where
  map_surjective {X Y} φ := by
    let φ' : basisAct I X.of.obj ⟶ basisAct I Y.of.obj := φ.hom
    obtain ⟨f, hf⟩ := exists_hom_of_basis X.of.property φ'
    have : IsIso f := isIso_of_basis X.of.property f fun d x hx => by
      have h1 : (fun i => f.hom.app _ (x i)) = ((φ'.app (OneObj.pt _)).hom.app (op d)
          (⟨x, hx⟩ : {x : I → X.of.obj.obj.obj (op d) // IsBasis _ x})).val :=
        funext fun i => hf d ⟨x, hx⟩ i
      rw [h1]
      exact ((φ'.app (OneObj.pt _)).hom.app (op d)
          (⟨x, hx⟩ : {x : I → X.of.obj.obj.obj (op d) // IsBasis _ x})).property
    refine ⟨⟨ObjectProperty.isoMk _ (asIso f)⟩, ?_⟩
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c => sheafHom_ext fun d x => ?_))
    exact Subtype.ext (funext fun i => hf d x i)

variable (I) in
/-- The set `I` with the action of its permutations, as a presheaf. -/
def permSet : (OneObj (Equiv.Perm I))ᵒᵖ ⥤ Type v where
  obj _ := I
  map k := ↾fun i => (show Equiv.Perm I from k.unop)⁻¹ i
  map_id _ := rfl
  map_comp k l := by
    ext i
    change ((show Equiv.Perm I from k.unop) * (show Equiv.Perm I from l.unop))⁻¹ i = _
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    rfl

/-- The morphism `h ↦ h⁻¹ i` from the regular representation to `I`. -/
def permEval (i : I) : yoneda.obj (OneObj.pt (Equiv.Perm I)) ⟶ permSet I where
  app _ := ↾fun h => (show Equiv.Perm I from h)⁻¹ i
  naturality c c' k := by
    ext h
    change ((show Equiv.Perm I from h) * (show Equiv.Perm I from k.unop))⁻¹ i = _
    rw [mul_inv_rev, Equiv.Perm.mul_apply]
    rfl

lemma act_permEval (g : Equiv.Perm I) (i : I) :
    yoneda.map (X := OneObj.pt (Equiv.Perm I)) (Y := OneObj.pt (Equiv.Perm I)) g ≫ permEval i =
      permEval (g⁻¹ i) := by
  ext c h
  change (g * (show Equiv.Perm I from h))⁻¹ i = (show Equiv.Perm I from h)⁻¹ (g⁻¹ i)
  rw [mul_inv_rev, Equiv.Perm.mul_apply]

omit [SmallCategory D] in
/-- The image by an inverse image of an isomorphism `∐_I U ≅ U × X`. -/
lemma isColimit_map_prod {E E' : Type*} [Category.{v} E] [Category.{v} E'] [HasFiniteLimits E]
    [HasFiniteLimits E'] {U X : E} (x : I → (U ⟶ X))
    (h : IsColimit (Cofan.mk (U ⨯ X) fun i => prod.lift (𝟙 U) (x i)))
    (L : E ⥤ E') [PreservesFiniteLimits L] [L.IsLeftAdjoint] :
    Nonempty (IsColimit (Cofan.mk (L.obj U ⨯ L.obj X) fun i =>
      prod.lift (𝟙 (L.obj U)) (L.map (x i)))) := by
  let j : L.obj (U ⨯ X) ≅ L.obj U ⨯ L.obj X := PreservesLimitPair.iso L _ _
  have h3 := isColimitCofanMkObjOfIsColimit L _ _ h
  refine ⟨IsColimit.ofIsoColimit h3 (Cofan.ext j fun g => ?_)⟩
  change L.map (prod.lift (𝟙 U) (x g)) ≫ j.hom = _
  ext
  · simp [j, ← L.map_comp]
  · simp [j, ← L.map_comp]

instance [Finite I] : (basisTorsor K I).EssSurj where
  mem_essImage ρ := by
    have hρ := ρ.property
    obtain ⟨L, ⟨hL, hL'⟩, ⟨e⟩⟩ :=
      (isFlat_iff_isConstTorsor (sheaf_isGiraudTopos K) ρ.obj).2 hρ
    let B := sheafBotEquivalence (C := OneObj (Equiv.Perm I)) (Type v)
    let U : Sheaf (⊥ : GrothendieckTopology (OneObj (Equiv.Perm I))) (Type v) :=
      B.inverse.obj (yoneda.obj (OneObj.pt _))
    let P : Sheaf (⊥ : GrothendieckTopology (OneObj (Equiv.Perm I))) (Type v) :=
      B.inverse.obj (permSet I)
    let y (i : I) : U ⟶ P := B.inverse.map (permEval i)
    have hy : Nonempty (IsColimit (Cofan.mk (U ⨯ P) fun i => prod.lift (𝟙 U) (y i))) := by
      have h0 : ∀ (h k l : Equiv.Perm I) (j : I), l⁻¹ j = (k * l)⁻¹ (h⁻¹ (h (k j))) := by simp
      refine (isColimit_iff_isBasis y).2 fun d (h : Equiv.Perm I) => ⟨fun d' k j => ?_, ?_⟩
      · exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun d'' l _ =>
          ⟨h ((show Equiv.Perm I from k) j), h0 h k l j⟩⟩
      · intro d' k i j hij H
        exact (hij (h⁻¹.injective ((show Equiv.Perm I from k)⁻¹.injective H))).elim
    have : PreservesFiniteLimits (B.functor ⋙ L) := comp_preservesFiniteLimits _ _
    obtain ⟨hy'⟩ := hy
    have hx := (isColimit_iff_isBasis _).1 (isColimit_map_prod y hy' (B.functor ⋙ L))
    let X : Sheaf K (Type v) := L.obj (permSet I)
    let x (i : I) : carrier ρ.obj ⟶ X := e.inv.app (OneObj.pt _) ≫ L.map (permEval i)
    have hxb : ∀ (d : D) (p : (carrier ρ.obj).obj.obj (op d)),
        IsBasis X fun i => (x i).hom.app _ p := fun d p =>
      hx d ((e.inv.app (OneObj.pt _)).hom.app _ p)
    have hxg : ∀ (g : Equiv.Perm I) (i : I), act ρ.obj g ≫ x i = x (g⁻¹ i) := by
      intro g i
      have h1 := e.inv.naturality (X := OneObj.pt _) (Y := OneObj.pt _) g
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.map (permEval i)) h1).trans ?_)
      refine (Category.assoc _ _ _).trans (congrArg (e.inv.app (OneObj.pt _) ≫ ·) ?_)
      exact (L.map_comp _ _).symm.trans (congrArg L.map (act_permEval g i))
    have hX : IsLocConst K I X := fun d => by
      obtain ⟨S, hS, H⟩ := ((isConstTorsor_iff_local ρ.obj).1 hρ).1 d
      exact ⟨S, hS, fun e k hk => let ⟨p⟩ := H k hk; ⟨_, hxb e p⟩⟩
    let ψ : ρ.obj ⟶ basisAct I X :=
      { app := fun _ => ⟨{ app := fun d => ↾fun p => ⟨fun i => (x i).hom.app d p, hxb d.unop p⟩
                           naturality := fun d d' k => by
                            ext p
                            exact Subtype.ext (funext fun i => (hom_map (x i) k.unop p).symm) }⟩
        naturality := fun _ _ g => sheafHom_ext fun d p =>
          Subtype.ext (funext fun i => app_congr (hxg g i) p) }
    have : IsIso ψ := hρ.isIso (isConstTorsor_basisAct hX) ψ
    exact ⟨⟨⟨X, hX⟩⟩, ⟨ObjectProperty.isoMk _ (asIso ψ).symm⟩⟩

instance [Finite I] : (basisTorsor K I).IsEquivalence where

variable (K I) in
/-- ORG14LNb5gE-13826 (3:50:26) [prop] With only the isomorphisms as morphisms, the objects of a
topos which are locally isomorphic to the constant object `I`, `I` a finite set, are equivalent to
the torsors under the constant group of the permutations of `I`: to an object corresponds the torsor
of its bases. (The topos is that of the sheaves on a small site.) -/
@[buffalo "ORG14LNb5gE-13826"]
noncomputable def locConstEquivTorsors [Finite I] : Core (IsLocConst K I).FullSubcategory ≌
    (IsConstTorsor (Equiv.Perm I) (Sheaf K (Type v))).FullSubcategory :=
  (basisTorsor K I).asEquivalence

variable (K I) in
/-- ORG14LNb5gE-13891 (3:51:31) [prop] The topos of the sets with an action of the group of the
permutations of a finite set `I` classifies the coverings of the terminal object of type `I`, that
is the objects locally isomorphic to the constant object `I`, with their isomorphisms. (Here the
topos is that of the presheaves on the group, that is of the right actions, and the base is the
topos of the sheaves on a small site.) -/
@[buffalo "ORG14LNb5gE-13891"]
noncomputable def finiteCoveringsClassified [Finite I] :
    InvIm ((OneObj (Equiv.Perm I))ᵒᵖ ⥤ Type v) (Sheaf K (Type v)) ≌
      Core (IsLocConst K I).FullSubcategory :=
  (torsorsClassified (Equiv.Perm I) (sheaf_isGiraudTopos K)).trans (locConstEquivTorsors K I).symm

end Basis

end Buffalo.Topos.Classify
