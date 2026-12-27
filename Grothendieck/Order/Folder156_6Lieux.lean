/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_6Atelier
public import Grothendieck.Order.Folder156_5
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Grothendieck.Attr

/-!
# Folder 156-6: lieux, gluing, subdivisions, and the set-theoretic ateliers

The modernised reading `transcripts/156-6/156-6.modern.tex` (chapter VI, « Analysis situs
(deuxième mouture) », 18–22 June 1986). This file continues `Folder156_6Atelier.lean` with the
statements of the folder left open there, on the same structure `Atelier` (second mouture only;
nothing here is shared with the third-mouture atelier of `Folder156_7Atelier.lean`). Its first
part works in an abstract atelier with the axioms At 8 to At 13 of `Folder156_6Atelier.lean`,
each theorem assuming only those it uses; its second part (`Ensembliste`) works with the set
figures of chapter V (`Folder156_5.lean`: `Admissible`, `SubFig`, `Mult`, `Compatible`).

## Main results, in page order (inventory numbers of the chapter register)

* 6.4, pp. 32–33, Théorème-Scholie: **refuted as listed on page 33**
  (`Ensembliste.theoremeScholie_false`). The conditions At*1 to At*5 of page 33 are `AtStar1` …
  `AtStar5` (At*3 for any refinement relation of set figures containing the sub-figure
  relation). On two points, the pair `H₀ = {∅, {{0}, {0, 1}}}` satisfies all five, but is the
  pair `{Multomb F}` of no atelier, even after relabelling the points: such a pair always
  satisfies the membership clause « `Φ_A ∈ 𝔉_𝓜` » that the first statement of At*2 (page 31)
  carries and the list of page 33 drops (`atStar2_prinMem_multomb`, `prinMem_relabel`), and
  `H₀` does not (`not_prinMem_H₀`). The page doubts its own list (« J'espère que je n'ai pas
  oublié d'axiome ! »). The witness is the one of Book V, *Tame topology and finite figures*,
  working version of 15 December 2026, chapter `06k_atstar_representation.tex` (AI-produced, no
  human review), which also states the equivalence with the membership clause restored; that
  corrected equivalence is proved in `Folder156_6Scholie.lean`
  (`Ensembliste.theoremeScholie_corrige`).
* 6.8, pp. 57–58, Corollaire du Scholie: `Ensembliste.cor57`. A finitely specious set-theoretic
  atelier of finite type is encoded, as the Scholie of page 54 does, by a part `𝔉` of `Fig(𝓛)`
  (`IsAtensFS`: figures of finite type, Atens*1, Atens*2, stable under the union of two
  compatible figures); a pair `(𝓛, 𝓜)` by `IsAtensPair` (Atens♯1, Atens♯2, elementary figures of
  finite type). `𝔉 ↦ multOf 𝔉` and `𝓜 ↦ figOf 𝓜` (figures of finite type whose multistrates are
  in `𝓜`) are inverse bijections. The axioms At 1 to At 8 of the atelier are not re-derived: the
  encoding is that of the Scholie of pages 54–55.
* (1.58), p. 59: `Atelier.disj_of_ll`. `F ∥ G`, `F' ≪ F`, `G' ≪ G ⇒ F' ∥ G'`, from At 11, by the
  page's own route (page 70, Cor. 3 (i)): the restrictions of `F'` and `G'` to the strates of
  `F ∨ G` glue to a refinement majorising both. Also (1.59), p. 63: `disj_iff_of_isLieu`.
* 6.10, p. 62, Corollaire: `Atelier.cor62`, under At 9 and Atens 2 (`Atelier.Atens2`, two distinct
  lieux are compatible), stated in an abstract atelier: `F ∥ G` iff the lieux of `F` and of `G`
  are pairwise disjoint. The direct sense needs no support argument: a lieu refining two
  disjoint figures is empty (`isBot_of_ll_of_ll`, At 4 and At 5). The second corollary of page
  62, (1.58) « si `𝔉` satisfait At 9 », is proved with Atens 2 added
  (`disj_of_ll_of_atens2`); At 9 alone does not suffice (`Atelier.cor62Second_false`, in
  `Folder156_6Answers.lean`); with At 11 instead of Atens 2, `disj_iff_omb`.
* 6.16, pp. 71–72, Corollaire 4: `Atelier.cor4_72` (At 11). A set `S` of lieux is the set of
  strates of a figure refining `F` iff `S ⊂ omb F` and, for each strate `X` of `F`,
  `S ∩ omb X` is the set of strates of a figure. Stated without proof on the page; the
  sufficiency glues by At 11, the necessity restricts by the Proposition of page 64.
* 6.18, p. 73, Proposition (?): `Atelier.prop73`, both senses; the converse
  (`prop73_of_restr_compat`) under At 12, the axiom the page made of it (pp. 76–77) for
  multistrates. The passage from multistrates to figures is ours (At 3 and the restrictions to
  the strates).
* 6.19, p. 81, Proposition: `Atelier.prop81` (At 9, At 10, At 11, At 13), through
  `exists_lieu_disj`: the figure found is a lieu of `F`, as page 81 says one may take it. The
  page's reduction (pp. 81–82) is followed: At 13 for a strate `X` of `F` and `F'|X`, then the
  Lemme of page 82.
* 6.20, p. 82, Lemme: `Atelier.lemma82` (At 9, At 10, At 11). The page's proof: At 9 reduces to
  lieux; a lieu of `F'` refining `G` refines `F'|G` and the hypothesis applies through (1.58)
  (hence At 11, which the page leaves implicit: « on sait par hyp. »); otherwise At 10.
* 6.21, pp. 83–84, Corollaire: `Atelier.cor83` (At 8 to At 11, At 13), (i) ⟺ (ii) ⟺ (iii). The
  page writes (ii) with `omb(X)`; its proof uses `omb(F)`, as here. (ii) ⇒ (iii) uses
  `cor5_72`, as the reading notes. The struck (iv), « pour tout `F̄'` avec `F' ≪ F̄' ≪ F` on a
  `F' = F̄'` », says `F' = F` (`cor83_iv_iff`, `F̄' = F`); so the page's question « Mais
  impliquent-elles (iv) ? » has the answer no as soon as a subdivision is proper
  (`Ex3.cor83_not_iv`, `Atelier.cor83_iv_not_of_iii`, in `Folder156_6Finish.lean`).

## Not formalised here

Cor. 3 (ii) of page 70 (the bijection `Raff F × Raff G ≅ Raff (F ⊔ G)`);
the unlabelled claim of page 71 that a finite set of pairwise disjoint lieux is a figure. The
corrected Théorème-Scholie and the recovery of At 6 and At 7 from the At* list
are in `Folder156_6Scholie.lean` (`Ensembliste.theoremeScholie_corrige`,
`Ensembliste.ofAtStar_at6`, `Ensembliste.ofAtStar_at7`).

## Where the two transcriptions differ

On the pages used, our transcription and the second one (Book V) agree on every statement
formalised. In particular both read At*2 without membership on page 33 and with it on page 31.
They differ on: p. 33, the margin NB on At*4, « il suffit » (ours) and « il ne suffit pas »
(Book V) that `Φ_A`, `Ψ_B` be compatible as set figures; p. 57, « Atens♯1, ♯2 » (ours) and
« Atens t.f. 1, 2 » (Book V); p. 72, the remark after Cor. 4 ends « équivalente à At 10 »
(ours) and « résulte aussi directement de At 10 » (Book V); p. 73, the struck converse reads
`F'|K` (ours) and `F'|K'` (Book V); p. 82, the Lemme is unlabelled in ours and labelled
« Lemme » in Book V; p. 83, « Corollaire » (ours) and « Corollaire 1 » (Book V), and (ii) with
`omb(X)` (ours) and `domb(X)` (Book V); p. 84, a barred `≤` (ours) and `⪇` (Book V) in
`F' ≠ F̄`. Both write `omb X`, `omb Y` for `omb F`, `omb G` on page 62.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 28–33, 54–63, 67–73, 76–77, 81–84 (reading
  `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] {A : Atelier 𝔉}

section Helpers

theorem compat_comm {F G : 𝔉} : Compat F G ↔ Compat G F := by
  rw [Compat, Compat, Set.pair_comm]

theorem Disj.symm {F G : 𝔉} (h : Disj F G) : Disj G F :=
  ⟨compat_comm.1 h.1, fun H hG hF => h.2 H hF hG⟩

theorem Disj.mono_right {F G G' : 𝔉} (h : Disj F G) (hG : G' ≤ G) : Disj F G' := by
  obtain ⟨H, hFH, hGH⟩ := le_of_compat h.1
  exact ⟨compat_of_le hFH (hG.trans hGH), fun K hKF hKG => h.2 K hKF (hKG.trans hG)⟩

theorem Disj.mono_left {F F' G : 𝔉} (h : Disj F G) (hF : F' ≤ F) : Disj F' G :=
  (h.symm.mono_right hF).symm

/-- A figure refining two disjoint figures is empty (At 4, At 5). -/
theorem isBot_of_ll_of_ll {F G K : 𝔉} (h : Disj F G) (hF : A.ll K F) (hG : A.ll K G) :
    IsBot K := by
  rw [A.isBot_iff_depl_eq_empty, Set.eq_empty_iff_forall_notMem]
  intro Z hZ
  have hZm := (mem_depl.1 hZ).1
  obtain ⟨H, hFH, hGH⟩ := le_of_compat h.1
  obtain ⟨Y, hY, hZY⟩ := (A.at4 F K).1 hF Z hZ
  obtain ⟨Y', hY', hZY'⟩ := (A.at4 G K).1 hG Z hZ
  obtain ⟨V, hV⟩ := A.at5 Z H hZm (A.ll_of_ll_of_le hZY ((mem_depl.1 hY).2.trans hFH))
  have hVY : V ≤ Y := hV.2 ⟨depl_mono hFH hY, hZY⟩
  have hVY' : V ≤ Y' := hV.2 ⟨depl_mono hGH hY', hZY'⟩
  exact not_isMult_of_isBot (h.2 V (hVY.trans (mem_depl.1 hY).2)
    (hVY'.trans (mem_depl.1 hY').2)) (mem_depl.1 hV.1.1).1

/-- Two compatible multistrates (indeed any two figures) have an infimum (At 1). -/
theorem exists_isGLB (A : Atelier 𝔉) (X Y : 𝔉) : ∃ K, IsGLB {X, Y} K := by
  obtain ⟨s, hs⟩ := A.at1.2 (lowerBounds {X, Y}) ⟨X, fun z hz => hz (by simp)⟩
  exact ⟨s, isLUB_lowerBounds.1 hs⟩

/-- A restriction is determined by its two arguments. -/
theorem IsRestr.eq {F' G G₁ G₂ : 𝔉} (h₁ : A.IsRestr F' G G₁) (h₂ : A.IsRestr F' G G₂) :
    G₁ = G₂ :=
  A.eq_of_depl_eq (h₁.2.trans h₂.2.symm)

/-- Restricting twice: `(F'|X)|Y = F'|Y` for `Y ≤ X`. -/
theorem IsRestr.trans {F' X Y R₁ R₂ : 𝔉} (h₁ : A.IsRestr F' X R₁) (h₂ : A.IsRestr F' Y R₂)
    (hYX : Y ≤ X) : A.IsRestr R₁ Y R₂ := by
  refine ⟨A.le_iff_depl_subset.2 fun Z hZ => ?_, ?_⟩
  · rw [h₂.2] at hZ
    rw [h₁.2]
    exact ⟨hZ.1, A.ll_of_ll_of_le hZ.2 hYX⟩
  · rw [h₂.2, h₁.2]
    ext Z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.1, A.ll_of_ll_of_le h.2 hYX⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- The restriction `F'|G` of page 64 exists, as a function of `G`. -/
theorem exists_restr_fun {F F' : 𝔉} (hF' : A.ll F' F) :
    ∃ R : 𝔉 → 𝔉, ∀ G, G ≤ F → A.IsRestr F' G (R G) := by
  have : ∀ G, ∃ G', G ≤ F → A.IsRestr F' G G' := by
    intro G
    by_cases hG : G ≤ F
    · obtain ⟨G', hG', -⟩ := prop64 hF' hG
      exact ⟨G', fun _ => hG'⟩
    · exact ⟨G, fun h => absurd h hG⟩
  choose R hR using this
  exact ⟨R, hR⟩

end Helpers

section Page59

/-- (1.59), page 63: two lieux are disjoint iff they are compatible and distinct. -/
@[montpellier "156-6, 63"]
theorem disj_iff_of_isLieu {x y : 𝔉} (hx : A.IsLieu x) (hy : A.IsLieu y) :
    Disj x y ↔ Compat x y ∧ x ≠ y := by
  constructor
  · rintro h
    refine ⟨h.1, fun e => hx.1 (h.2 x le_rfl (e ▸ le_rfl))⟩
  · rintro ⟨hc, hne⟩
    refine ⟨hc, fun K hKx hKy => ?_⟩
    rcases hx.2 K (A.ll_of_le _ _ hKx) with hb | rfl
    · exact hb
    · exact absurd (A.eq_of_isLieu_of_ll hy hx (A.ll_of_le _ _ hKy)) hne

/-- (1.58), page 59, proved as on page 70 (Cor. 3 (i)) from the gluing axiom At 11: if
`F ∥ G`, `F' ≪ F` and `G' ≪ G`, then `F' ∥ G'`. The refinements `F'|X` (`X` a strate of `F`)
and `G'|Y` (`Y` a strate of `G`) form a compatible system on the strates of `F ∨ G`, since no
strate lies under both; At 11 glues them into `H' ≪ F ∨ G`, which majorises `F'` and `G'`. -/
@[montpellier "156-6, 59, 70"]
theorem disj_of_ll (h11 : A.At11) {F G F' G' : 𝔉} (hFG : Disj F G) (hF' : A.ll F' F)
    (hG' : A.ll G' G) : Disj F' G' := by
  classical
  obtain ⟨H, hH⟩ := A.at1.2 {F, G} hFG.1
  have hFH : F ≤ H := hH.1 (by simp)
  have hGH : G ≤ H := hH.1 (by simp)
  have hnot : ∀ X, IsMult X → X ≤ F → X ≤ G → False := fun X hX h1 h2 =>
    not_isMult_of_isBot (hFG.2 X h1 h2) hX
  obtain ⟨RF, hRF⟩ := exists_restr_fun (A := A) hF'
  obtain ⟨RG, hRG⟩ := exists_restr_fun (A := A) hG'
  set R : 𝔉 → 𝔉 := fun X => if X ≤ F then RF X else RG X with hRdef
  have hsplit : ∀ X ∈ depl H, X ≤ F ∨ X ≤ G := by
    intro X hX
    obtain ⟨Y, hY, hXY⟩ := (mem_depl.1 hX).1 {F, G} H hH (mem_depl.1 hX).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl
    · exact Or.inl hXY
    · exact Or.inr hXY
  have hRX : ∀ X ∈ depl H, A.IsRestr (if X ≤ F then F' else G') X (R X) := by
    intro X hX
    by_cases hXF : X ≤ F
    · simp only [hRdef, ite_eq_left hXF]
      exact hRF X hXF
    · simp only [hRdef, ite_eq_right hXF]
      exact hRG X ((hsplit X hX).resolve_left hXF)
  obtain ⟨H', -, hH'⟩ := h11 H R (fun X hX => (hRX X hX).ll) (by
    intro X hX Y hY hYX
    have h1 := hRX X hX
    have h2 := hRX Y hY
    by_cases hXF : X ≤ F
    · have hYF : Y ≤ F := hYX.le.trans hXF
      rw [ite_eq_left hXF] at h1
      rw [ite_eq_left hYF] at h2
      exact h1.trans h2 hYX.le
    · have hXG := (hsplit X hX).resolve_left hXF
      have hYF : ¬ Y ≤ F := fun hYF => hnot Y (mem_depl.1 hY).1 hYF (hYX.le.trans hXG)
      rw [ite_eq_right hXF] at h1
      rw [ite_eq_right hYF] at h2
      exact h1.trans h2 hYX.le)
  have key : ∀ (P Q : 𝔉), A.ll P Q → Q ≤ H → (∀ X ∈ depl Q, (if X ≤ F then F' else G') = P) →
      P ≤ H' := by
    intro P Q hPQ hQH hsel
    refine (A.at2 P).2 fun Z hZ => ?_
    obtain ⟨X, hX, hZX⟩ := (A.at4 Q P).1 hPQ Z hZ
    have hXH := depl_mono hQH hX
    have hr := hRX X hXH
    rw [hsel X hX] at hr
    have hZR : Z ∈ depl (R X) := by
      rw [hr.2]
      exact ⟨hZ, hZX⟩
    exact (mem_depl.1 hZR).2.trans (hH' X hXH).1
  have hF'H' : F' ≤ H' := key F' F hF' hFH fun X hX => ite_eq_left (mem_depl.1 hX).2
  have hG'H' : G' ≤ H' := key G' G hG' hGH fun X hX =>
    ite_eq_right fun hXF => hnot X (mem_depl.1 hX).1 hXF (mem_depl.1 hX).2
  exact ⟨compat_of_le hF'H' hG'H', fun K hKF' hKG' =>
    isBot_of_ll_of_ll hFG (A.ll_of_le_of_ll hKF' hF') (A.ll_of_le_of_ll hKG' hG')⟩

end Page59

section Page62

/-- Atens 2 (page 61), for the set-theoretic ateliers: two distinct lieux are compatible. Stated
on an abstract atelier; it is the only feature of the set-theoretic case used below. -/
@[montpellier "156-6, 61"]
def Atens2 (A : Atelier 𝔉) : Prop :=
  ∀ x y, A.IsLieu x → A.IsLieu y → x ≠ y → Compat x y

/-- The sufficient half of both corollaries of page 62 (At 9 alone): if the lieux of `F` and of
`G` are pairwise disjoint, then `F ∥ G`. -/
theorem disj_of_omb (h9 : A.At9) {F G : 𝔉}
    (h : ∀ x ∈ A.omb F, ∀ y ∈ A.omb G, Disj x y) : Disj F G := by
  refine A.disj_iff_strates.2 fun X hX Y hY => ?_
  refine h9 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1 fun x hx y hy => ?_
  exact h x ⟨hx.1, A.ll_of_ll_of_le hx.2 (mem_depl.1 hX).2⟩ y
    ⟨hy.1, A.ll_of_ll_of_le hy.2 (mem_depl.1 hY).2⟩

/-- Page 62, first Corollaire: in an atelier satisfying At 9 and Atens 2, `F ∥ G` iff every lieu
of `F` is disjoint from every lieu of `G`. -/
@[montpellier "156-6, 62"]
theorem cor62 (h9 : A.At9) (h2 : A.Atens2) {F G : 𝔉} :
    Disj F G ↔ ∀ x ∈ A.omb F, ∀ y ∈ A.omb G, Disj x y := by
  refine ⟨fun h x hx y hy => ?_, disj_of_omb h9⟩
  refine (disj_iff_of_isLieu hx.1 hy.1).2 ⟨h2 x y hx.1 hy.1 fun e => ?_, fun e => ?_⟩ <;>
  · subst e
    exact hx.1.1 (isBot_of_ll_of_ll h hx.2 hy.2)

/-- Page 62, second Corollaire: (1.58) holds when At 9 holds, here with Atens 2 as in the first
corollary (the page does not show that At 9 alone suffices). -/
theorem disj_of_ll_of_atens2 (h9 : A.At9) (h2 : A.Atens2) {F G F' G' : 𝔉} (hFG : Disj F G)
    (hF' : A.ll F' F) (hG' : A.ll G' G) : Disj F' G' :=
  (cor62 h9 h2).2 fun x hx y hy => (cor62 h9 h2).1 hFG x ⟨hx.1, A.ll_trans _ _ _ hx.2 hF'⟩ y
    ⟨hy.1, A.ll_trans _ _ _ hy.2 hG'⟩

/-- The criterion of page 62 for an arbitrary atelier, with At 11 in place of Atens 2: under
At 9 and At 11, `F ∥ G` iff the lieux of `F` and of `G` are pairwise disjoint. -/
theorem disj_iff_omb (h9 : A.At9) (h11 : A.At11) {F G : 𝔉} :
    Disj F G ↔ ∀ x ∈ A.omb F, ∀ y ∈ A.omb G, Disj x y :=
  ⟨fun h _ hx _ hy => disj_of_ll h11 h hx.2 hy.2, disj_of_omb h9⟩

end Page62

section Page72

/-- Pages 71–72, Corollaire 4 (At 11): for a figure `F` and a set `S` of lieux, there is a
(discrete) figure `𝔛` with strates `S` and `𝔛 ≪ F` iff (i) `S ⊂ omb F` and (ii) for every strate
`X` of `F`, `S ∩ omb X` is the set of strates of a figure. The sufficiency glues the figures of
(ii) by At 11; the page states the corollary without proof. -/
@[montpellier "156-6, 72"]
theorem cor4_72 (h11 : A.At11) {F : 𝔉} {S : Set 𝔉} (hS : ∀ x ∈ S, A.IsLieu x) :
    (∃ 𝔛, depl 𝔛 = S ∧ A.ll 𝔛 F) ↔
      S ⊆ A.omb F ∧ ∀ X ∈ depl F, ∃ 𝔜, depl 𝔜 = S ∩ A.omb X := by
  constructor
  · rintro ⟨𝔛, hd, hll⟩
    refine ⟨fun x hx => ⟨hS x hx, ?_⟩, fun X hX => ?_⟩
    · rw [← hd] at hx
      exact A.ll_of_le_of_ll (mem_depl.1 hx).2 hll
    · obtain ⟨𝔜, h𝔜, -⟩ := prop64 hll (mem_depl.1 hX).2
      refine ⟨𝔜, ?_⟩
      rw [h𝔜.2, hd]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h.1, hS x h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · rintro ⟨hSF, hX⟩
    have hex : ∀ X, ∃ 𝔜, X ∈ depl F → depl 𝔜 = S ∩ A.omb X := by
      intro X
      by_cases h : X ∈ depl F
      · obtain ⟨𝔜, h𝔜⟩ := hX X h
        exact ⟨𝔜, fun _ => h𝔜⟩
      · exact ⟨X, fun h' => absurd h' h⟩
    choose R hR using hex
    have hll : ∀ X ∈ depl F, A.ll (R X) X := by
      intro X hX'
      refine (A.at4 X (R X)).2 fun Z hZ => ?_
      rw [hR X hX'] at hZ
      exact (A.at4 X Z).1 hZ.2.2 Z (mem_depl_self (A.isMult_of_isLieu hZ.2.1))
    obtain ⟨𝔛, h𝔛F, h𝔛⟩ := h11 F R hll (by
      intro X hX' Y hY hYX
      refine ⟨A.le_iff_depl_subset.2 ?_, ?_⟩
      · rw [hR X hX', hR Y hY]
        exact fun Z hZ => ⟨hZ.1, hZ.2.1, A.ll_of_ll_of_le hZ.2.2 hYX.le⟩
      · rw [hR X hX', hR Y hY]
        ext Z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨⟨h.1, h.2.1, A.ll_of_ll_of_le h.2.2 hYX.le⟩, h.2.2⟩,
          fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩)
    refine ⟨𝔛, Set.Subset.antisymm (fun Z hZ => ?_) (fun x hx => ?_), h𝔛F⟩
    · obtain ⟨X, hX', hZX⟩ := (A.at4 F 𝔛).1 h𝔛F Z hZ
      have : Z ∈ depl (R X) := by
        rw [(h𝔛 X hX').2]
        exact ⟨hZ, hZX⟩
      rw [hR X hX'] at this
      exact this.1
    · have hxl := hS x hx
      have hxm := A.isMult_of_isLieu hxl
      obtain ⟨X, hX', hxX⟩ := (A.at4 F x).1 (hSF hx).2 x (mem_depl_self hxm)
      have : x ∈ depl (R X) := by
        rw [hR X hX']
        exact ⟨hx, hxl, hxX⟩
      exact mem_depl.2 ⟨hxm, (mem_depl.1 this).2.trans (h𝔛 X hX').1⟩

end Page72

section Page73

/-- Page 73, Proposition (?), the converse, from the criterion At 12 of pages 76–77: for
`F ≬ G`, `K = F ∧ G`, `F' ≪ F`, `G' ≪ G`, if `F'|K ≬ G'|K` then `F' ≬ G'`. The page strikes its
attempt at this converse and makes it the axiom At 12 for multistrates; the passage to figures
is ours: by At 3 it suffices to treat a strate `X'` of `F'` and a strate `Y'` of `G'`, which lie
in `F'|X` and `G'|Y` for strates `X`, `Y` of `F`, `G`, and At 12 applies to these. -/
theorem prop73_of_restr_compat (h12 : A.At12) {F G F' G' K K₁ K₂ : 𝔉} (hFG : Compat F G)
    (hK : IsGLB {F, G} K) (hF' : A.ll F' F) (hG' : A.ll G' G) (hK₁ : A.IsRestr F' K K₁)
    (hK₂ : A.IsRestr G' K K₂) (h : Compat K₁ K₂) : Compat F' G' := by
  obtain ⟨M, hFM, hGM⟩ := le_of_compat hFG
  obtain ⟨N, hK₁N, hK₂N⟩ := le_of_compat h
  refine A.at3 F' G' fun X' hX' Y' hY' => ?_
  obtain ⟨X, hX, hX'X⟩ := (A.at4 F F').1 hF' X' hX'
  obtain ⟨Y, hY, hY'Y⟩ := (A.at4 G G').1 hG' Y' hY'
  have hXF := (mem_depl.1 hX).2
  have hYG := (mem_depl.1 hY).2
  obtain ⟨R₁, hR₁, -⟩ := prop64 hF' hXF
  obtain ⟨R₂, hR₂, -⟩ := prop64 hG' hYG
  obtain ⟨L, hL⟩ := A.exists_isGLB X Y
  have hLX : L ≤ X := hL.1 (by simp)
  have hLY : L ≤ Y := hL.1 (by simp)
  have hLK : L ≤ K := hK.2 fun Z hZ => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl
    · exact hLX.trans hXF
    · exact hLY.trans hYG
  obtain ⟨S₁, hS₁, -⟩ := prop64 hR₁.ll hLX
  obtain ⟨S₂, hS₂, -⟩ := prop64 hR₂.ll hLY
  have hS₁K : S₁ ≤ K₁ := A.le_iff_depl_subset.2 fun Z hZ => by
    rw [hS₁.2, hR₁.2] at hZ
    rw [hK₁.2]
    exact ⟨hZ.1.1, A.ll_of_ll_of_le hZ.2 hLK⟩
  have hS₂K : S₂ ≤ K₂ := A.le_iff_depl_subset.2 fun Z hZ => by
    rw [hS₂.2, hR₂.2] at hZ
    rw [hK₂.2]
    exact ⟨hZ.1.1, A.ll_of_ll_of_le hZ.2 hLK⟩
  have hc := h12 X Y R₁ R₂ L S₁ S₂ (mem_depl.1 hX).1 (mem_depl.1 hY).1 hR₁.ll hR₂.ll
    (compat_of_le (hXF.trans hFM) (hYG.trans hGM)) hL hS₁ hS₂
    (compat_of_le (hS₁K.trans hK₁N) (hS₂K.trans hK₂N))
  obtain ⟨P, hR₁P, hR₂P⟩ := le_of_compat hc
  have hX'R₁ : X' ∈ depl R₁ := by
    rw [hR₁.2]
    exact ⟨hX', hX'X⟩
  have hY'R₂ : Y' ∈ depl R₂ := by
    rw [hR₂.2]
    exact ⟨hY', hY'Y⟩
  exact compat_of_le ((mem_depl.1 hX'R₁).2.trans hR₁P) ((mem_depl.1 hY'R₂).2.trans hR₂P)

/-- Page 73, Proposition (?), both senses, the converse under At 12: for `F ≬ G`, `K = F ∧ G`,
`F' ≪ F`, `G' ≪ G`, one has `F' ≬ G'` iff `F'|K ≬ G'|K`. -/
@[montpellier "156-6, 73"]
theorem prop73 (h12 : A.At12) {F G F' G' K K₁ K₂ : 𝔉} (hFG : Compat F G)
    (hK : IsGLB {F, G} K) (hF' : A.ll F' F) (hG' : A.ll G' G) (hK₁ : A.IsRestr F' K K₁)
    (hK₂ : A.IsRestr G' K K₂) : Compat F' G' ↔ Compat K₁ K₂ := by
  refine ⟨fun h => ?_, prop73_of_restr_compat h12 hFG hK hF' hG' hK₁ hK₂⟩
  obtain ⟨P, hF'P, hG'P⟩ := le_of_compat h
  exact compat_of_le (hK₁.1.trans hF'P) (hK₂.1.trans hG'P)

end Page73

section Page81

/-- Page 82, Lemme: for `F' ≪ F`, `G ≤ F`, `F'_G = F'|G` and `H ≪ G`, one has `H ∥ F'` iff
`H ∥ F'_G`. The page's proof: by At 9 it suffices to compare a lieu `x` of `H` with a lieu `x'`
of `F'`; if `x' ≪ F'_G` this is the hypothesis (through (1.58), here from At 11), otherwise
`x` and `x'` are interior to two different strates of `F`, and At 10 applies. -/
@[montpellier "156-6, 82"]
theorem lemma82 (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) {F F' G G' H : 𝔉}
    (hF' : A.ll F' F) (hG : G ≤ F) (hG' : A.IsRestr F' G G') (hH : A.ll H G) :
    Disj H F' ↔ Disj H G' := by
  refine ⟨fun h => h.mono_right hG'.1, fun h => ?_⟩
  obtain ⟨G'', hG'', -, -, hinf⟩ := prop64 hF' hG
  have hGG := hG'.eq hG''
  subst hGG
  refine A.disj_iff_strates.2 fun W hW X' hX' => ?_
  refine h9 W X' (mem_depl.1 hW).1 (mem_depl.1 hX').1 fun x hx x' hx' => ?_
  have hxH : A.ll x H := A.ll_of_ll_of_le hx.2 (mem_depl.1 hW).2
  have hxG : A.ll x G := A.ll_trans _ _ _ hxH hH
  have hx'F' : A.ll x' F' := A.ll_of_ll_of_le hx'.2 (mem_depl.1 hX').2
  by_cases hx'G : A.ll x' G
  · exact disj_of_ll h11 h hxH (hinf x' hx'F' hx'G)
  · have hxm := A.isMult_of_isLieu hx.1
    have hx'm := A.isMult_of_isLieu hx'.1
    obtain ⟨X₁, hX₁⟩ := A.at5 x' F hx'm (A.ll_trans _ _ _ hx'F' hF')
    obtain ⟨X₂, hX₂⟩ := A.at5 x F hxm (A.ll_of_ll_of_le hxG hG)
    have hX₂G : X₂ ≤ G := (ll_iff_least_le hxm hX₂ hG).1 hxG
    have hne : X₂ ≠ X₁ := by
      rintro rfl
      exact hx'G ((ll_iff_least_le hx'm hX₁ hG).2 hX₂G)
    exact h10 X₂ X₁ (mem_depl.1 hX₂.1.1).1 (mem_depl.1 hX₁.1.1).1 hne
      (compat_of_le (mem_depl.1 hX₂.1.1).2 (mem_depl.1 hX₁.1.1).2) x
      ⟨hx.1, intLl_of_isLeast hX₂⟩ x' ⟨hx'.1, intLl_of_isLeast hX₁⟩

/-- The heart of the Proposition of page 81 (At 9, At 10, At 11, At 13): if `F' ≪ F` and some
figure is disjoint from `F'` and not from `F`, some lieu `z ≪ F` is disjoint from `F'`. As on
pages 81–82: a strate `Y` of `G` not disjoint from a strate `X` of `F` witnesses At 13 for `X` and
`F'|X`, which gives a lieu `z` of `X` disjoint from `F'|X`, hence from `F'` by the Lemme of
page 82. -/
theorem exists_lieu_disj (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13)
    {F F' G : 𝔉} (hF' : A.ll F' F) (hGF' : Disj G F') (hGF : ¬ Disj G F) :
    ∃ z ∈ A.omb F, Disj z F' := by
  obtain ⟨Y, hY, X, hX, hYX⟩ : ∃ Y ∈ depl G, ∃ X ∈ depl F, ¬ Disj Y X := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hGF (A.disj_iff_strates.2 hc)
  have hXF := (mem_depl.1 hX).2
  obtain ⟨R, hR, -⟩ := prop64 hF' hXF
  obtain ⟨z, hz, hzR⟩ := h13 X R (mem_depl.1 hX).1 hR.ll
    ⟨Y, fun hb => not_isMult_of_isBot hb (mem_depl.1 hY).1,
      (hGF'.mono_left (mem_depl.1 hY).2).mono_right hR.1, hYX⟩
  refine ⟨z, ⟨hz.1, A.ll_of_ll_of_le hz.2 hXF⟩, ?_⟩
  exact (lemma82 h9 h10 h11 hF' hXF hR hz.2).2 hzR

/-- Page 81, Proposition: for `F' ≪ F`, if some non-empty figure `G` is disjoint from `F'` and
not from `F`, there is one with moreover `G ≪ F` (here a lieu of `F`). Non-emptiness of `G`
follows from `G ∦ F`. -/
@[montpellier "156-6, 81"]
theorem prop81 (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13) {F F' G : 𝔉}
    (hF' : A.ll F' F) (hGF' : Disj G F') (hGF : ¬ Disj G F) :
    ∃ G₀, ¬ IsBot G₀ ∧ Disj G₀ F' ∧ ¬ Disj G₀ F ∧ A.ll G₀ F := by
  obtain ⟨z, hz, hzF'⟩ := exists_lieu_disj h9 h10 h11 h13 hF' hGF' hGF
  exact ⟨z, hz.1.1, hzF', fun h => hz.1.1 (isBot_of_ll_of_ll h (A.ll_refl z) hz.2), hz.2⟩

/-- Pages 83–84, Corollaire: for `F' ≪ F`, the conditions (i) every figure disjoint from `F'`
is disjoint from `F`, (ii) no lieu of `F` is disjoint from `F'`, (iii) `F'` is maximal for `≤`
among the refinements of `F`, are equivalent (At 8 to At 11, At 13). The page writes (ii) with
`omb X`; its proof uses `omb F`, as here. -/
@[montpellier "156-6, 83–84"]
theorem cor83 (h8 : A.At8) (h9 : A.At9) (h10 : A.At10) (h11 : A.At11) (h13 : A.At13)
    {F F' : 𝔉} (hF' : A.ll F' F) :
    ((∀ G, Disj G F' → Disj G F) ↔ ∀ x ∈ A.omb F, ¬ Disj x F') ∧
      ((∀ x ∈ A.omb F, ¬ Disj x F') ↔ ∀ F₁, F' ≤ F₁ → A.ll F₁ F → F' = F₁) := by
  refine ⟨⟨fun h x hx hxF' => ?_, fun h G hGF' => ?_⟩,
    ⟨fun h F₁ hle hll => ?_, fun h x hx hxF' => ?_⟩⟩
  · exact hx.1.1 (isBot_of_ll_of_ll (h x hxF') (A.ll_refl x) hx.2)
  · by_contra hGF
    obtain ⟨z, hz, hzF'⟩ := exists_lieu_disj h9 h10 h11 h13 hF' hGF' hGF
    exact h z hz hzF'
  · by_contra hne
    obtain ⟨x, hxl, hxF₁, hxF'⟩ := cor5_72 h8 h9 h10 hle hne
    exact h x ⟨hxl, A.ll_trans _ _ _ hxF₁ hll⟩ hxF'
  · obtain ⟨P, hP⟩ := A.at1.2 {F', x} (compat_comm.1 hxF'.1)
    have hPF : A.ll P F := by
      refine (A.at4 F P).2 fun Z hZ => ?_
      rw [depl_of_isLUB hP, Set.biUnion_insert, Set.biUnion_singleton] at hZ
      rcases hZ with hZ | hZ
      · exact (A.at4 F F').1 hF' Z hZ
      · exact (A.at4 F x).1 hx.2 Z hZ
    have hF'P := h P (hP.1 (by simp)) hPF
    have hxF'le : x ≤ F' := hF'P ▸ hP.1 (by simp)
    exact hx.1.1 (hxF'.2 x le_rfl hxF'le)

/-- Pages 83–84, the struck (iv) of the Corollaire: « pour tout `F̄'` avec `F' ≪ F̄' ≪ F` on a
`F' = F̄'`, i.e. `F'` est maximal parmi les raffinements de `F`, ordonnés par `≪` ». Since `F`
itself is such an `F̄'` and `≪` is an order, (iv) says `F' = F`. -/
theorem cor83_iv_iff {F F' : 𝔉} (hF' : A.ll F' F) :
    (∀ F₁, A.ll F' F₁ → A.ll F₁ F → F' = F₁) ↔ F' = F := by
  refine ⟨fun h => h F hF' (A.ll_refl F), fun h F₁ h₁ h₂ => ?_⟩
  subst h
  exact A.ll_antisymm _ _ h₁ h₂

end Page81

end Atelier

/-! ## Figures ensemblistes: the Théorème-Scholie (pages 28–33) and the Corollaire of page 57 -/

namespace Ensembliste

open Grothendieck.Folder156_5

variable {L : Type*}

/-- `Φ_A` (page 31): the members of `Φ` contained in `A`, the sous-strates of `A` in `Φ`. -/
def prin (Φ : Set (Set L)) (A : Set L) : Set (Set L) := {B | B ∈ Φ ∧ B ⊆ A}

theorem admissible_of_subFig {Φ Ψ : Set (Set L)} (hΦ : Admissible Φ) (h : SubFig Ψ Φ) :
    Admissible Ψ := by
  refine ⟨fun x A hA hxA => ?_, fun A hA => ?_⟩
  · obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := hΦ.1 x A (h.1 hA) hxA
    exact ⟨A₀, h.2 A hA A₀ hA₀ (hmin A (h.1 hA) hxA), hxA₀, fun B hB hxB => hmin B (h.1 hB) hxB⟩
  · obtain ⟨x, hx⟩ := hΦ.2 A (h.1 hA)
    refine ⟨x, hx.1, fun hx' => hx.2 ?_⟩
    obtain ⟨B, ⟨hB, hBA⟩, hxB⟩ := Set.mem_sUnion.1 hx'
    exact Set.mem_sUnion.2 ⟨B, ⟨h.1 hB, hBA⟩, hxB⟩

theorem admissible_empty : Admissible (∅ : Set (Set L)) :=
  ⟨fun _ _ hA => absurd hA id, fun _ hA => absurd hA id⟩

theorem subFig_prin {Φ : Set (Set L)} {A : Set L} : SubFig (prin Φ A) Φ :=
  ⟨fun _ hB => hB.1, fun _ hB _ hC hCB => ⟨hC, hCB.trans hB.2⟩⟩

theorem mem_prin_self {Φ : Set (Set L)} {A : Set L} (hA : A ∈ Φ) : A ∈ prin Φ A :=
  ⟨hA, subset_rfl⟩

/-- `Φ_A` is a multistrate (an elementary figure) of `Φ`. -/
theorem mult_prin {Φ : Set (Set L)} {A : Set L} (hΦ : Admissible Φ) (hA : A ∈ Φ) :
    Mult (prin Φ A) :=
  ⟨admissible_of_subFig hΦ subFig_prin, A, mem_prin_self hA, fun _ hB => hB.2⟩

theorem prin_of_subFig {Φ Ψ : Set (Set L)} {A : Set L} (h : SubFig Ψ Φ) (hA : A ∈ Ψ) :
    prin Ψ A = prin Φ A := by
  ext B
  exact ⟨fun hB => ⟨h.1 hB.1, hB.2⟩, fun hB => ⟨h.2 A hA B hB.1 hB.2, hB.2⟩⟩

theorem prin_subFig_prin {Φ : Set (Set L)} {A B : Set L} (hAB : A ⊆ B) :
    SubFig (prin Φ A) (prin Φ B) :=
  ⟨fun _ hC => ⟨hC.1, hC.2.trans hAB⟩, fun _ hC _ hD hDC => ⟨hD.1, hDC.trans hC.2⟩⟩

theorem prin_eq_self {X : Set (Set L)} {A : Set L} (hg : ∀ B ∈ X, B ⊆ A) : prin X A = X := by
  ext B
  exact ⟨fun hB => hB.1, fun hB => ⟨hB, hg B hB⟩⟩

theorem subFig_union {Φ Ψ H : Set (Set L)} (h₁ : SubFig Φ H) (h₂ : SubFig Ψ H) :
    SubFig (Φ ∪ Ψ) H := by
  refine ⟨Set.union_subset h₁.1 h₂.1, fun A hA B hB hBA => ?_⟩
  rcases hA with hA | hA
  · exact Or.inl (h₁.2 A hA B hB hBA)
  · exact Or.inr (h₂.2 A hA B hB hBA)

theorem subFig_biUnion_prin {Φ : Set (Set L)} (T : Set (Set L)) :
    SubFig (⋃ A ∈ T, prin Φ A) Φ := by
  refine ⟨Set.iUnion₂_subset fun _ _ => subFig_prin.1, fun B hB C hC hCB => ?_⟩
  obtain ⟨A, hA, hBA⟩ := Set.mem_iUnion₂.1 hB
  exact Set.mem_iUnion₂.2 ⟨A, hA, subFig_prin.2 B hBA C hC hCB⟩

theorem biUnion_prin_self {Φ : Set (Set L)} : ⋃ A ∈ Φ, prin Φ A = Φ :=
  Set.Subset.antisymm (subFig_biUnion_prin Φ).1 fun A hA =>
    Set.mem_iUnion₂.2 ⟨A, hA, mem_prin_self hA⟩

section Scholie

/-- At*1 (page 32): `𝔉_𝓜` contains the empty figure and is stable under the unions majorised
in `𝔉_𝓜`. -/
@[montpellier "156-6, 32"]
def AtStar1 (H : Set (Set (Set L))) : Prop :=
  ∅ ∈ H ∧ ∀ S ⊆ H, ∀ Φ ∈ H, (∀ Ψ ∈ S, Ψ ⊆ Φ) → ⋃₀ S ∈ H

/-- At*2 (page 33): a strate `A` common to `Φ, Ψ ∈ 𝔉_𝓜` defines the same multistrate
`Φ_A = Ψ_A` in both. -/
@[montpellier "156-6, 33"]
def AtStar2 (H : Set (Set (Set L))) : Prop :=
  ∀ Φ ∈ H, ∀ Ψ ∈ H, ∀ A ∈ Φ, A ∈ Ψ → prin Φ A = prin Ψ A

/-- The membership clause of the first form of At*2 (page 31), which the list of page 33 drops:
the multistrate `Φ_A` belongs to `𝔉_𝓜`. -/
@[montpellier "156-6, 31"]
def PrinMem (H : Set (Set (Set L))) : Prop := ∀ Φ ∈ H, ∀ A ∈ Φ, prin Φ A ∈ H

/-- At*3 (page 33), for a refinement relation `raff` on set figures: for strates `A ⊂ B`,
`Ã ≪ B̃`. -/
@[montpellier "156-6, 33"]
def AtStar3 (raff : Set (Set L) → Set (Set L) → Prop) (H : Set (Set (Set L))) : Prop :=
  ∀ Φ ∈ H, ∀ Ψ ∈ H, ∀ A ∈ Φ, ∀ B ∈ Ψ, A ⊆ B → raff (prin Φ A) (prin Ψ B)

/-- At*4 (page 33): if `Φ_A ∪ Ψ_B ∈ 𝔉_𝓜` for all strates `A` of `Φ` and `B` of `Ψ`, then
`Φ ∪ Ψ ∈ 𝔉_𝓜`. -/
@[montpellier "156-6, 33"]
def AtStar4 (H : Set (Set (Set L))) : Prop :=
  ∀ Φ ∈ H, ∀ Ψ ∈ H, (∀ A ∈ Φ, ∀ B ∈ Ψ, prin Φ A ∪ prin Ψ B ∈ H) → Φ ∪ Ψ ∈ H

/-- At*5 (page 33): the set `𝓜*` of all strates is a figure of support `𝓜` which separates the
points. -/
@[montpellier "156-6, 33"]
def AtStar5 (H : Set (Set (Set L))) : Prop :=
  Admissible (⋃₀ H) ∧ ⋃₀ (⋃₀ H) = Set.univ ∧
    ∀ x y : L, x ≠ y → ∃ A ∈ ⋃₀ H, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

/-- Relabelling the points of a pair `(𝓜, 𝔉_𝓜)` along a map `f`. -/
def relabel {M : Type*} (f : M → L) (H : Set (Set (Set M))) : Set (Set (Set L)) :=
  (fun Φ => Set.image f '' Φ) '' H

/-- The membership clause is invariant under a relabelling injective on the points used. -/
theorem prinMem_relabel {M : Type*} {f : M → L} {s : Set M} {H : Set (Set (Set M))}
    (hf : Set.InjOn f s) (hs : ∀ Φ ∈ H, ∀ A ∈ Φ, A ⊆ s) (hH : PrinMem H) :
    PrinMem (relabel f H) := by
  rintro _ ⟨Φ, hΦ, rfl⟩ _ ⟨A, hA, rfl⟩
  refine ⟨prin Φ A, hH Φ hΦ A hA, ?_⟩
  ext B'
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact ⟨⟨B, hB.1, rfl⟩, Set.image_mono hB.2⟩
  · rintro ⟨⟨B, hB, rfl⟩, hBA⟩
    exact ⟨B, ⟨hB, (hf.image_subset_image_iff (hs Φ hΦ B hB) (hs Φ hΦ A hA)).1 hBA⟩, rfl⟩

variable {𝔉 : Type*} [PartialOrder 𝔉]

/-- For a strate `X` of `F`, the sous-strates of `Omb X` in `Multomb F` form `Multomb X`
(At 6): the canonical multistrate of the strate `Omb X`. -/
theorem prin_multomb (A : Atelier 𝔉) {F X : 𝔉} (hX : X ∈ Atelier.depl F) :
    prin (A.Multomb F) (A.Omb X) = A.Multomb X := by
  have hXm := (Atelier.mem_depl.1 hX).1
  have hXF := (Atelier.mem_depl.1 hX).2
  ext B
  constructor
  · rintro ⟨⟨Y, hY, rfl⟩, hYX⟩
    have hYm := (Atelier.mem_depl.1 hY).1
    have hle : Y ≤ X := A.at6 Y X hYm hXm
      (Atelier.compat_of_le (Atelier.mem_depl.1 hY).2 hXF) (A.ll_of_Omb_subset hYm hYX)
    exact ⟨Y, Atelier.mem_depl.2 ⟨hYm, hle⟩, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨⟨Y, Atelier.depl_mono hXF hY, rfl⟩, fun Z hZ => ?_⟩
    exact ⟨hZ.1, A.ll_trans _ _ _ hZ.2 (A.ll_of_le _ _ (Atelier.mem_depl.1 hY).2)⟩

/-- The pair `(𝓜, 𝔉_𝓜)` of an atelier (pages 28–30, `𝔉_𝓜 = {Multomb F}`) satisfies At*2 with
the membership clause of page 31. -/
theorem atStar2_prinMem_multomb (A : Atelier 𝔉) :
    AtStar2 (Set.range A.Multomb) ∧ PrinMem (Set.range A.Multomb) := by
  have hinj : ∀ X Y : 𝔉, Atelier.IsMult X → Atelier.IsMult Y → A.Omb X = A.Omb Y → X = Y :=
    fun X Y hX hY h => A.ll_antisymm _ _ (A.ll_of_Omb_subset hX h.le) (A.ll_of_Omb_subset hY h.ge)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _ ⟨X, hX, rfl⟩ ⟨Y, hY, hYX⟩
    have hXY : Y = X := hinj Y X (Atelier.mem_depl.1 hY).1 (Atelier.mem_depl.1 hX).1 hYX
    subst hXY
    rw [prin_multomb A hX, prin_multomb A hY]
  · rintro _ ⟨F, rfl⟩ _ ⟨X, hX, rfl⟩
    exact ⟨X, (prin_multomb A hX).symm⟩

/-- The counterexample: on two points `0, 1`, the members `{0}` and `{0, 1}`. -/
def U₀ : Set (Set (Fin 2)) := {{0}, Set.univ}

/-- The pair `(𝓜, 𝔉_𝓜) = ({0, 1}, {∅, U₀})`. -/
def H₀ : Set (Set (Set (Fin 2))) := {∅, U₀}

theorem admissible_U₀ : Admissible U₀ := by
  refine ⟨fun x A hA hxA => ?_, fun A hA => ?_⟩
  · fin_cases x
    · refine ⟨{0}, by simp [U₀], rfl, fun B hB hxB => ?_⟩
      simpa using hxB
    · refine ⟨Set.univ, by simp [U₀], trivial, fun B hB hxB => ?_⟩
      simp only [U₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl
      · simp at hxB
      · exact subset_rfl
  · simp only [U₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl
    · refine ⟨0, rfl, fun h => ?_⟩
      obtain ⟨B, ⟨hB, hBA⟩, -⟩ := Set.mem_sUnion.1 h
      simp only [U₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl
      · exact hBA.ne rfl
      · exact hBA.not_subset (by simp)
    · refine ⟨1, trivial, fun h => ?_⟩
      obtain ⟨B, ⟨hB, hBA⟩, h1⟩ := Set.mem_sUnion.1 h
      simp only [U₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
      rcases hB with rfl | rfl
      · simp at h1
      · exact hBA.ne rfl

theorem mem_H₀ {Φ : Set (Set (Fin 2))} : Φ ∈ H₀ ↔ Φ = ∅ ∨ Φ = U₀ := by
  simp [H₀]

theorem eq_U₀_of_mem {Φ : Set (Set (Fin 2))} {A : Set (Fin 2)} (hΦ : Φ ∈ H₀) (hA : A ∈ Φ) :
    Φ = U₀ := by
  rcases mem_H₀.1 hΦ with rfl | rfl
  · simp at hA
  · rfl

theorem sUnion_H₀ : ⋃₀ H₀ = U₀ := by
  simp [H₀]

theorem atStar1_H₀ : AtStar1 H₀ := by
  refine ⟨mem_H₀.2 (Or.inl rfl), fun S hS Φ _ _ => ?_⟩
  by_cases hU : U₀ ∈ S
  · refine mem_H₀.2 (Or.inr (Set.Subset.antisymm (Set.sUnion_subset fun Ψ hΨ => ?_)
      (Set.subset_sUnion_of_mem hU)))
    rcases mem_H₀.1 (hS hΨ) with rfl | rfl
    · exact Set.empty_subset _
    · exact subset_rfl
  · refine mem_H₀.2 (Or.inl (Set.sUnion_eq_empty.2 fun Ψ hΨ => ?_))
    rcases mem_H₀.1 (hS hΨ) with rfl | rfl
    · rfl
    · exact absurd hΨ hU

theorem atStar2_H₀ : AtStar2 H₀ := by
  intro Φ hΦ Ψ hΨ A hAΦ hAΨ
  rw [eq_U₀_of_mem hΦ hAΦ, eq_U₀_of_mem hΨ hAΨ]

theorem atStar3_H₀ (raff : Set (Set (Fin 2)) → Set (Set (Fin 2)) → Prop)
    (hraff : ∀ Φ Ψ, SubFig Φ Ψ → raff Φ Ψ) : AtStar3 raff H₀ := by
  intro Φ hΦ Ψ hΨ A hA B hB hAB
  rw [eq_U₀_of_mem hΦ hA, eq_U₀_of_mem hΨ hB]
  exact hraff _ _ (prin_subFig_prin hAB)

theorem atStar4_H₀ : AtStar4 H₀ := by
  intro Φ hΦ Ψ hΨ _
  rcases mem_H₀.1 hΦ with rfl | rfl <;> rcases mem_H₀.1 hΨ with rfl | rfl <;>
    simp [H₀]

theorem atStar5_H₀ : AtStar5 H₀ := by
  rw [AtStar5, sUnion_H₀]
  refine ⟨admissible_U₀, ?_, fun x y hxy => ?_⟩
  · simp [U₀]
  · refine ⟨{0}, by simp [U₀], ?_⟩
    fin_cases x <;> fin_cases y <;> simp_all

/-- The pair `H₀` misses the membership clause of page 31: `(U₀)_{0} = {{0}}` is not in `H₀`. -/
theorem not_prinMem_H₀ : ¬ PrinMem H₀ := by
  intro h
  have h1 := h U₀ (mem_H₀.2 (Or.inr rfl)) {0} (by simp [U₀])
  have hmem : ({0} : Set (Fin 2)) ∈ prin U₀ {0} := mem_prin_self (by simp [U₀])
  have hnot : (Set.univ : Set (Fin 2)) ∉ prin U₀ {0} := fun hu => by
    have := hu.2 (Set.mem_univ (1 : Fin 2))
    simp at this
  rcases mem_H₀.1 h1 with h2 | h2
  · rw [h2] at hmem
    exact hmem
  · rw [h2] at hnot
    exact hnot (by simp [U₀])

/-- Pages 32–33, Théorème-Scholie, as listed on page 33: false. The pair `H₀` on two points
satisfies At*1 to At*5 (At*3 for any refinement of set figures containing the sub-figure
relation), yet it is the pair of no atelier: the pair `{Multomb F}` of an atelier (pages 28–30)
always satisfies the membership clause of page 31 (`atStar2_prinMem_multomb`), and so does any
relabelling of it by a map injective on the multistrates, while `H₀` does not. The list of page
33 therefore misses that clause (« J'espère que je n'ai pas oublié d'axiome ! »). -/
theorem theoremeScholie_false :
    (∀ Φ ∈ H₀, Admissible Φ) ∧ AtStar1 H₀ ∧ AtStar2 H₀ ∧
      (∀ raff : Set (Set (Fin 2)) → Set (Set (Fin 2)) → Prop,
        (∀ Φ Ψ, SubFig Φ Ψ → raff Φ Ψ) → AtStar3 raff H₀) ∧ AtStar4 H₀ ∧ AtStar5 H₀ ∧
      ∀ {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉) (f : 𝔉 → Fin 2),
        Set.InjOn f {X | Atelier.IsMult X} → relabel f (Set.range A.Multomb) ≠ H₀ := by
  refine ⟨fun Φ hΦ => ?_, atStar1_H₀, atStar2_H₀, atStar3_H₀, atStar4_H₀, atStar5_H₀,
    fun A f hf h => not_prinMem_H₀ (h ▸ prinMem_relabel hf ?_ (atStar2_prinMem_multomb A).2)⟩
  · rcases mem_H₀.1 hΦ with rfl | rfl
    · exact admissible_empty
    · exact admissible_U₀
  · rintro _ ⟨F, rfl⟩ _ ⟨X, -, rfl⟩ Y hY
    exact hY.1

end Scholie

section Page57

/-- The pairs `(𝓛, 𝓜)` of the Corollaire of page 57: `𝓜` a set of elementary figures of finite
type in `𝓛`, with Atens♯1 (`{{x}} ∈ 𝓜`) and Atens♯2 (the multistrates of an `X ∈ 𝓜` are in
`𝓜`). -/
structure IsAtensPair (M : Set (Set (Set L))) : Prop where
  /-- Elements of `𝓜` are elementary figures of finite type. -/
  elem : ∀ X ∈ M, Mult X ∧ X.Finite
  /-- Atens♯1. -/
  sharp1 : ∀ x : L, {{x}} ∈ M
  /-- Atens♯2. -/
  sharp2 : ∀ X ∈ M, ∀ A ∈ X, prin X A ∈ M

/-- A finitely specious set-theoretic atelier of finite type (pages 54–57), as a part `𝔉` of
`Fig(𝓛)`: figures of finite type, non-empty, with Atens*1 (`{{x}} ∈ 𝔉`), Atens*2 (closed under
sub-figures), and stable under the union of two compatible figures (finitely specious). -/
structure IsAtensFS (𝔉 : Set (Set (Set L))) : Prop where
  /-- Figures of finite type. -/
  fig : ∀ Φ ∈ 𝔉, Admissible Φ ∧ Φ.Finite
  /-- `𝔉 ≠ ∅`. -/
  nonempty : 𝔉.Nonempty
  /-- Atens*1. -/
  star1 : ∀ x : L, {{x}} ∈ 𝔉
  /-- Atens*2. -/
  star2 : ∀ Φ ∈ 𝔉, ∀ Ψ, SubFig Ψ Φ → Ψ ∈ 𝔉
  /-- Finitely specious. -/
  fspec : ∀ Φ ∈ 𝔉, ∀ Ψ ∈ 𝔉, Compatible Φ Ψ → Φ ∪ Ψ ∈ 𝔉

/-- The multistrates of `𝔉`. -/
def multOf (𝔉 : Set (Set (Set L))) : Set (Set (Set L)) := {X | X ∈ 𝔉 ∧ Mult X}

/-- The figures of finite type whose multistrates are in `𝓜`. -/
def figOf (M : Set (Set (Set L))) : Set (Set (Set L)) :=
  {Φ | Admissible Φ ∧ Φ.Finite ∧ ∀ A ∈ Φ, prin Φ A ∈ M}

theorem admissible_singleton (x : L) : Admissible ({{x}} : Set (Set L)) :=
  (mult_singleton x).1

theorem mem_of_prin_mem {𝔉 : Set (Set (Set L))} (h : IsAtensFS 𝔉) {Φ : Set (Set L)}
    (hΦ : Admissible Φ) (hfin : Φ.Finite) (hp : ∀ A ∈ Φ, prin Φ A ∈ 𝔉) : Φ ∈ 𝔉 := by
  classical
  obtain ⟨Ψ₀, hΨ₀⟩ := h.nonempty
  have h0 : (∅ : Set (Set L)) ∈ 𝔉 := h.star2 Ψ₀ hΨ₀ ∅ ⟨Set.empty_subset _, fun _ h => absurd h id⟩
  have key : ∀ T : Finset (Set L), (↑T : Set (Set L)) ⊆ Φ →
      (⋃ A ∈ (↑T : Set (Set L)), prin Φ A) ∈ 𝔉 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a T _ ih =>
      intro hT
      rw [Finset.coe_insert, Set.biUnion_insert]
      have haΦ : a ∈ Φ := hT (by simp)
      exact h.fspec _ (hp a haΦ) _ (ih fun B hB => hT (by simp [hB]))
        ⟨Φ, hΦ, subFig_prin, subFig_biUnion_prin _⟩
  have := key hfin.toFinset (by simp)
  rwa [Set.Finite.coe_toFinset, biUnion_prin_self] at this

/-- Pages 57–58, Corollaire du Scholie: the finitely specious set-theoretic ateliers of finite
type correspond to the pairs `(𝓛, 𝓜)` with Atens♯1 and Atens♯2, by `𝔉 ↦ 𝓜 = multOf 𝔉` and
`𝓜 ↦ 𝔉 = figOf 𝓜`, the figures of finite type whose multistrates are in `𝓜`. -/
@[montpellier "156-6, 57–58"]
theorem cor57 :
    (∀ M : Set (Set (Set L)), IsAtensPair M → IsAtensFS (figOf M) ∧ multOf (figOf M) = M) ∧
      ∀ 𝔉 : Set (Set (Set L)), IsAtensFS 𝔉 → IsAtensPair (multOf 𝔉) ∧ figOf (multOf 𝔉) = 𝔉 := by
  refine ⟨fun M hM => ⟨⟨fun Φ hΦ => ⟨hΦ.1, hΦ.2.1⟩, ⟨∅, ?_⟩, fun x => ?_, ?_, ?_⟩, ?_⟩,
    fun 𝔉 h𝔉 => ⟨⟨fun X hX => ⟨hX.2, (h𝔉.fig X hX.1).2⟩, fun x => ⟨h𝔉.star1 x, mult_singleton x⟩,
      fun X hX A hA => ⟨h𝔉.star2 X hX.1 _ subFig_prin, mult_prin hX.2.1 hA⟩⟩, ?_⟩⟩
  · exact ⟨admissible_empty, Set.finite_empty, fun _ h => absurd h id⟩
  · refine ⟨admissible_singleton x, Set.finite_singleton _, fun A hA => ?_⟩
    rw [Set.mem_singleton_iff] at hA
    subst hA
    rw [prin_eq_self fun B hB => (Set.mem_singleton_iff.1 hB).le]
    exact hM.sharp1 x
  · intro Φ hΦ Ψ hΨΦ
    refine ⟨admissible_of_subFig hΦ.1 hΨΦ, hΦ.2.1.subset hΨΦ.1, fun A hA => ?_⟩
    rw [prin_of_subFig hΨΦ hA]
    exact hΦ.2.2 A (hΨΦ.1 hA)
  · rintro Φ hΦ Ψ hΨ ⟨H, hH, hΦH, hΨH⟩
    have hU := subFig_union hΦH hΨH
    refine ⟨admissible_of_subFig hH hU, hΦ.2.1.union hΨ.2.1, fun A hA => ?_⟩
    rw [prin_of_subFig hU hA]
    rcases hA with hA | hA
    · rw [← prin_of_subFig hΦH hA]
      exact hΦ.2.2 A hA
    · rw [← prin_of_subFig hΨH hA]
      exact hΨ.2.2 A hA
  · ext X
    refine ⟨fun hX => ?_, fun hX => ?_⟩
    · obtain ⟨A, hA, hg⟩ := hX.2.2
      have := hX.1.2.2 A hA
      rwa [prin_eq_self hg] at this
    · obtain ⟨hmult, hfin⟩ := hM.elem X hX
      exact ⟨⟨hmult.1, hfin, fun A hA => hM.sharp2 X hX A hA⟩, hmult⟩
  · ext Φ
    refine ⟨fun hΦ => mem_of_prin_mem h𝔉 hΦ.1 hΦ.2.1 fun A hA => (hΦ.2.2 A hA).1,
      fun hΦ => ⟨(h𝔉.fig Φ hΦ).1, (h𝔉.fig Φ hΦ).2, fun A hA => ?_⟩⟩
    exact ⟨h𝔉.star2 Φ hΦ _ subFig_prin, mult_prin (h𝔉.fig Φ hΦ).1 hA⟩

end Page57

end Ensembliste

end Grothendieck.Folder156_6
