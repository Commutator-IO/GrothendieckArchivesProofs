/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.CardinalFiltration
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the cardinal filtration of `Ind_π(C)`

If `κ` is sharply smaller than `κ'`, we prove that in a category `E` generated under `κ`-filtered
colimits by a class `P` of `κ`-presentable objects, every `κ'`-presentable object is the colimit of
a system of objects of `P` indexed by a `κ`-directed ordered set of cardinality `< κ'` (and not only
a retract of such a colimit). Hence the subcategories `Ind_{π,π'}(C)` form a cardinal filtration of
`Ind_π(C)`, in the sense of entry 4gynb9uTEE4-18652, if one restricts to cardinals such that
`π'' ^ π' = π''`: entry 4gynb9uTEE4-18847 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 5:10:52 and 5:14:07
* [SGA 4], exposé I, 9
-/

@[expose] public section

universe w v₁ u u₁

open CategoryTheory Limits Opposite Functor Cardinal

namespace Buffalo.Topos.Envelope

noncomputable section

open SharplyLT.IsCardinalFilteredAndHasCardinalLT in
/-- If `κ` is sharply smaller than `κ'`, every `κ'`-presentable object is the colimit of a system of
objects of `P` indexed by a `κ`-directed ordered set of cardinality `< κ'`. -/
theorem filProp_of_isCardinalPresentable {E : Type u₁} [Category.{v₁} E] {P : ObjectProperty E}
    {κ κ' : Cardinal.{w}} [Fact κ.IsRegular] [Fact κ'.IsRegular] [IsCardinalAccessibleCategory E κ]
    (h : SharplyLT κ κ') (hP : P.IsCardinalFilteredGenerator κ) (X : E)
    [IsCardinalPresentable X κ'] : filProp P κ κ' X := by
  obtain ⟨J, _, _, ⟨p₀⟩⟩ := exists_directed_presentation hP X
  let p : (isCardinalPresentable E κ).ColimitOfShape J X :=
    { toColimitPresentation := p₀.toColimitPresentation
      prop_diag_obj := fun j => hP.le_isCardinalPresentable _ (p₀.prop_diag_obj j) }
  let K : Type w := Subtype (SharplyLT.IsCardinalFilteredAndHasCardinalLT κ κ' J)
  have : IsCardinalFiltered K κ' :=
    isCardinalFiltered_subtype (fun A hA => h.exists_isCardinalFiltered_set A hA)
  have : IsFiltered K := isFiltered_of_isCardinalFiltered K κ'
  -- `X` is a retract of the colimit indexed by `A₀`
  obtain ⟨A₀, s, hs⟩ : ∃ (A₀ : K) (s : X ⟶ colimit κ κ' p A₀), s ≫ colimit.π κ κ' p A₀ = 𝟙 X :=
    IsCardinalPresentable.exists_hom_of_isColimit κ' (isColimit κ κ' p) (𝟙 X)
  have hpres (A : K) : IsCardinalPresentable (colimit κ κ' p A) κ' := by
    have := A.property.1
    exact filProp_isCardinalPresentable h.le hP.le_isCardinalPresentable _
      ⟨A.val, inferInstance, A.property.1, A.property.2,
        ⟨{ toColimitPresentation := .colimit ((Set.subtypeVal_monotone A.val).functor ⋙ p.diag)
           prop_diag_obj := fun a => p₀.prop_diag_obj a.val }⟩⟩
  -- the retraction becomes an isomorphism after passing from `A` to `N(A)`
  have hN (A : K) : ∃ (B : K) (h₀ : A₀ ≤ B) (h₁ : A ≤ B),
      colimit.π κ κ' p A ≫ s ≫ colimit.map κ κ' p h₀ = colimit.map κ κ' p h₁ := by
    let B := IsFiltered.max A₀ A
    have a : A₀ ≤ B := leOfHom (IsFiltered.leftToMax _ _)
    have b : A ≤ B := leOfHom (IsFiltered.rightToMax _ _)
    obtain ⟨B', u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ' (isColimit κ κ' p)
      (X := colimit κ κ' p A) (i := B)
      (colimit.π κ κ' p A ≫ s ≫ colimit.map κ κ' p a) (colimit.map κ κ' p b) (by
        change (colimit.π κ κ' p A ≫ s ≫ colimit.map κ κ' p a) ≫ colimit.π κ κ' p B =
          colimit.map κ κ' p b ≫ colimit.π κ κ' p B
        rw [Category.assoc, Category.assoc, colimit.map_π, colimit.map_π, hs, Category.comp_id])
    have hm {A₁ : K} (hA : A₁ ≤ B) : colimit.map κ κ' p hA ≫ colimit.map κ κ' p (leOfHom u) =
        colimit.map κ κ' p (hA.trans (leOfHom u)) :=
      ((SharplyLT.IsCardinalFilteredAndHasCardinalLT.functor κ κ' p).map_comp
        (homOfLE hA) u).symm
    refine ⟨B', a.trans (leOfHom u), b.trans (leOfHom u), ?_⟩
    change (colimit.π κ κ' p A ≫ s ≫ colimit.map κ κ' p a) ≫ colimit.map κ κ' p (leOfHom u) =
      colimit.map κ κ' p b ≫ colimit.map κ κ' p (leOfHom u) at hu
    rw [Category.assoc, Category.assoc, hm, hm] at hu
    exact hu
  choose N hN₀ hN₁ hN₂ using hN
  -- a chain of length `κ`
  let O : Type w := κ.ord.ToType
  have hO : HasCardinalLT O κ' := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, mk_ord_toType]
    exact h.lt
  have hup (α : O) (g : Set.Iio α → K) : ∃ B : K, ∀ β, g β ≤ B := by
    have hα : HasCardinalLT (Set.Iio α) κ' :=
      hO.of_injective Subtype.val Subtype.val_injective
    exact ⟨IsCardinalFiltered.max g hα, fun β => leOfHom (IsCardinalFiltered.toMax g hα β)⟩
  choose up hup using hup
  let G : O → K := WellFounded.fix (wellFounded_lt (α := O)) 
    (fun α G => up α (fun β => N (G β β.property)))
  have hG (β α : O) (hβ : β < α) : N (G β) ≤ G α := by
    have : G α = up α (fun β => N (G β)) := WellFounded.fix_eq _ _ _
    rw [this]
    exact hup α (fun β => N (G β)) ⟨β, hβ⟩
  have hO' : ∀ α : O, ∃ β, α < β := by
    have := noMaxOrder (IsRegular.aleph0_le (Fact.out : κ.IsRegular))
    exact exists_gt
  have hOne : Nonempty O := by
    have := IsCardinalFiltered.nonempty O κ
    exact this
  -- its union
  let A : K := ⟨⋃ α, (G α).val, by
    refine ⟨isCardinalFiltered_preorder _ _ (fun T g hT => ?_),
      hasCardinalLT_iUnion _ hO (fun α => (G α).property.2)⟩
    have hT' : HasCardinalLT T κ := by rwa [hasCardinalLT_iff_cardinal_mk_lt]
    choose α hα using fun t => Set.mem_iUnion.1 (g t).property
    let β := IsCardinalFiltered.max α hT'
    obtain ⟨γ, hγ⟩ := hO' β
    have hmem (t : T) : (g t).val ∈ (G γ).val :=
      hG _ _ ((leOfHom (IsCardinalFiltered.toMax α hT' t)).trans_lt hγ) (hN₁ _ (hα t))
    have := (G γ).property.1
    let g' : T → (G γ).val := fun t => ⟨(g t).val, hmem t⟩
    let m := IsCardinalFiltered.max g' hT'
    exact ⟨⟨m.val, Set.mem_iUnion.2 ⟨γ, m.property⟩⟩,
      fun t => leOfHom (IsCardinalFiltered.toMax g' hT' t)⟩⟩
  have hA (α : O) : G α ≤ A := Set.subset_iUnion (fun α => (G α).val) α
  have hNA (α : O) : N (G α) ≤ A := by
    obtain ⟨β, hβ⟩ := hO' α
    exact (hG _ _ hβ).trans (hA β)
  have hA₀ : A₀ ≤ A := (hN₀ _).trans (hNA hOne.some)
  have hmap {A₁ A₂ A₃ : K} (h₁ : A₁ ≤ A₂) (h₂ : A₂ ≤ A₃) :
      colimit.map κ κ' p h₁ ≫ colimit.map κ κ' p h₂ = colimit.map κ κ' p (h₁.trans h₂) :=
    ((SharplyLT.IsCardinalFilteredAndHasCardinalLT.functor κ κ' p).map_comp
      (homOfLE h₁) (homOfLE h₂)).symm
  let e : colimit κ κ' p A ≅ X :=
    { hom := colimit.π κ κ' p A
      inv := s ≫ colimit.map κ κ' p hA₀
      hom_inv_id := by
        refine colimit.hom_ext κ κ' p (fun j hj => ?_)
        obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hj
        have := congrArg (fun t => colimit.ι κ κ' p (G α) j hα ≫ t ≫ colimit.map κ κ' p (hNA α))
          (hN₂ (G α))
        simp only [Category.assoc] at this
        rw [hmap, hmap, SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι_map,
          colimit.ι_π_assoc] at this
        rw [colimit.ι_π_assoc, Category.comp_id]
        exact this
      inv_hom_id := by rw [Category.assoc, colimit.map_π, hs] }
  have := A.property.1
  have := HasCardinalFilteredColimits.hasColimitsOfShape (C := E) κ A.val
  exact ⟨A.val, inferInstance, A.property.1, A.property.2,
    ⟨{ toColimitPresentation := (ColimitPresentation.colimit
          ((Set.subtypeVal_monotone A.val).functor ⋙ p.diag)).ofIso e
       prop_diag_obj := fun a => p₀.prop_diag_obj a.val }⟩⟩

/-- The objects of `Fil^{π'}` are the `π'`-accessible objects, if `π' ^ π = π'`. -/
theorem indFil_eq (C : Type u) [SmallCategory C] {π π' : Cardinal.{u}} (h₀ : ℵ₀ ≤ π) (h : π ≤ π')
    [Fact (Order.succ π).IsRegular] [Fact (Order.succ π').IsRegular] (h' : π' ^ π = π') :
    indFil C (Order.succ π) (Order.succ π') = isCardinalPresentable _ (Order.succ π') := by
  ext X
  exact ⟨(indFil_presentable C h₀ h).1 X, fun _ => filProp_of_isCardinalPresentable
    (sharplyLT_succ h₀ h h') (indCard_isCardinalFilteredGenerator _ C) X⟩

/-- 4gynb9uTEE4-18847 (5:14:07) [prop] The `Fil^{π'} = Ind_{π,π'}(C)` form a cardinal filtration of
`Ind_π(C)` (in the sense of 4gynb9uTEE4-18652), if one restricts to cardinals such that
`π'' ^ π' = π''`: they are essentially small; for `π' = π` or `π' ^ π = π'`, `Fil^{π'}` is stable
under the colimits indexed by an ordered set `I` dominating `π`, of cardinality at most `π'`; and,
for `π'' ^ π' = π''`, every object of `Fil^{π''}` is the colimit of a system of objects of
`Fil^{π'}` indexed by an ordered set dominating `π'`, of cardinality at most `π''`. -/
@[buffalo "4gynb9uTEE4-18847"]
theorem indFil_isCardinalFiltration (C : Type u) [SmallCategory C] {π : Cardinal.{u}} (h₀ : ℵ₀ ≤ π)
    [Fact (Order.succ π).IsRegular] :
    (∀ (π' : Cardinal.{u}) [Fact (Order.succ π').IsRegular],
      ObjectProperty.EssentiallySmall.{u} (indFil C (Order.succ π) (Order.succ π'))) ∧
    (∀ (π' : Cardinal.{u}) [Fact (Order.succ π').IsRegular], π ≤ π' → (π' = π ∨ π' ^ π = π') →
      filProp (indFil C (Order.succ π) (Order.succ π')) (Order.succ π) (Order.succ π') ≤
        indFil C (Order.succ π) (Order.succ π')) ∧
    (∀ (π' π'' : Cardinal.{u}) [Fact (Order.succ π').IsRegular] [Fact (Order.succ π'').IsRegular],
      π ≤ π' → π' ≤ π'' → (π' = π ∨ π' ^ π = π') → π'' ^ π' = π'' →
      indFil C (Order.succ π) (Order.succ π'') ≤
        filProp (indFil C (Order.succ π) (Order.succ π')) (Order.succ π') (Order.succ π'')) := by
  have hP := indCard_isCardinalFilteredGenerator (Order.succ π) C
  refine ⟨fun π' _ => (indFil_filtration C (Order.succ π)).1 _, fun π' _ h h' => ?_,
    fun π' π'' _ _ h h₁ h' h'' => ?_⟩
  · rcases h' with rfl | h'
    · refine (filProp_self (P := indFil C (Order.succ π') (Order.succ π'))).le.trans ?_
      rintro X ⟨Y, hY, ⟨e⟩⟩
      obtain ⟨Z, hZ, ⟨e'⟩⟩ := filProp_self.le _ hY
      exact filProp_self.ge _ ⟨Z, hZ, ⟨e ≪≫ e'⟩⟩
    · rw [indFil_eq C h₀ h h']
      exact filProp_le_closure.trans (ObjectProperty.colimitsCardinalClosure_le _ _
        (fun _ _ hJ => isClosedUnderColimitsOfShape_isCardinalPresentable _ hJ) le_rfl)
  · have h₂ : π ≤ π'' := h.trans h₁
    have hle : π'' ^ π = π'' := le_antisymm
      ((power_le_power_left (aleph0_pos.trans_le (h₀.trans h₂)).ne' h).trans h''.le)
      (self_le_power _ (Cardinal.one_le_aleph0.trans h₀))
    rcases h' with rfl | h'
    · intro X hX
      have := (indFil_presentable C h₀ h₁).1 X hX
      refine filProp_of_isCardinalPresentable (sharplyLT_succ h₀ h₁ h'') ?_ X
      exact
        { le_isCardinalPresentable := (filProp_isCardinalPresentable le_rfl
            hP.le_isCardinalPresentable)
          exists_colimitsOfShape := fun Y => by
            obtain ⟨J, i₁, i₂, ⟨p⟩⟩ := hP.exists_colimitsOfShape Y
            exact ⟨J, i₁, i₂, ⟨{ toColimitPresentation := p.toColimitPresentation
                                 prop_diag_obj := fun j => filProp_self.ge _
                                  (ObjectProperty.le_isoClosure _ _ (p.prop_diag_obj j)) }⟩⟩ }
    · rw [indFil_eq C h₀ h h', indFil_eq C h₀ h₂ hle]
      intro X hX
      have : IsCardinalPresentable X (Order.succ π'') := hX
      have := (sharplyLT_succ h₀ h h').isCardinalAccessibleCategory (IndCard (Order.succ π) C)
      exact filProp_of_isCardinalPresentable (sharplyLT_succ (h₀.trans h) h₁ h'')
        (isCardinalFilteredGenerator_isCardinalPresentable _ _) X

end

end Buffalo.Topos.Envelope
