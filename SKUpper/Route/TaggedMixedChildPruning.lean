module
public import SKUpper.Route.TaggedFourSpin
import all SKUpper.Route.TaggedFourSpin
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import all SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory Filter FourPapersCommon FiniteTerminalGenealogy FiniteObservationPruning QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace SKUpper.Route
open Marked
open private pruneAddresses retainedAddress retainedAddress_injective retainedAddress_level
  retainedAddress_spin rawLaw_pruning from SKUpper.W.K_S_OriginalMarginalStatement_1_cc0c8ed62e5e.Main
open private varianceMap_order responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedDisconnectedV3

theorem taggedSelectedSpinLaw_of_meets {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (J : OriginalTree l) (u : Fin l ↪ Fin k) (hl : 0 < l)
    (hMeet : ∀ i j, pairMeet G (u i,u j) = pairMeet J (i,j)) :
    (rawLaw R G.level G.tree).map (fun z i =>
      spinAt (E := VectorBrownianSample m) (G.labels (u i)) z.2) =
    (rawLaw R J.level J.tree).map (fun z i =>
      spinAt (E := VectorBrownianSample m) (J.labels i) z.2) := by
  let draw : Fin l → SpinAddress G.tree := G.labels ∘ u
  have hInj : Function.Injective draw := G.labels.injective.comp u.injective
  obtain ⟨U, P, hP⟩ := pruneAddresses G.tree (fun a => ∃ i, draw i = a)
    ⟨draw ⟨0,hl⟩, ⟨⟨0,hl⟩,rfl⟩⟩
  have hExist (i : Fin l) : ∃ b, retainedAddress P b = draw i := (hP _).mp ⟨i,rfl⟩
  choose labels hLabels using hExist
  let e : Fin l ≃ SpinAddress U := Equiv.ofBijective labels ⟨by
    intro i j hj
    exact hInj ((hLabels i).symm.trans (hj ▸ hLabels j)), by
    intro b
    obtain ⟨i, hi⟩ := (hP (retainedAddress P b)).mpr ⟨b,rfl⟩
    exact ⟨i, retainedAddress_injective P ((hLabels i).trans hi)⟩⟩
  let H : OriginalTree l := ⟨G.depth, U, G.level, G.schedule, e⟩
  have hRow {d : ℕ} (T : FiniteTerminalGenealogy d) :=
    ((normalizedRowLawsV3.1 m R hR).2.2.2.1 d G.level T)
  have hRaw := rawLaw_pruning R G.level (fun T => (hRow T).1)
    (fun T => (hRow T).2 G.schedule.2.1 G.schedule.1) P
  have hSelected :
      (rawLaw R H.level H.tree).map (fun z i =>
        spinAt (E := VectorBrownianSample m) (H.labels i) z.2) =
      (rawLaw R G.level G.tree).map (fun z i =>
        spinAt (E := VectorBrownianSample m) (draw i) z.2) := by
    change (rawLaw R G.level U).map (fun z i => spinAt (labels i) z.2) = _
    have hSpin : Measurable (fun (z : RawSample m U) i => spinAt (labels i) z.2) :=
      Measurable.of_eval fun i => (measurable_observationLeafSpin U (labels i)).comp measurable_snd
    rw [← hRaw, Measure.map_map hSpin (measurable_id.prodMap (measurable_project P))]
    congr 1
    funext z i
    exact (retainedAddress_spin P (labels i) z.2).trans (by rw [hLabels])
  have hH (i j : Fin l) : pairMeet H (i,j) = pairMeet J (i,j) := by
    rw [← hMeet i j]
    change meetLevel G.level (labels i) (labels j) = meetLevel G.level (draw i) (draw j)
    rw [← hLabels i, ← hLabels j]
    unfold meetLevel
    rw [retainedAddress_level]
  exact hSelected.symm.trans (rawSpinLaw_eq_of_sameMeetsV3 R hR H J hH)

private def scalarClockTree (D : Trial) (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k) :
    OriginalTree k := by
  obtain ⟨hmono,hz,ho⟩ := varianceMap_order D hρ
  exact { G with
    level := varianceMap D ∘ G.level
    schedule := ⟨hmono.monotone.comp_antitone G.schedule.1, by simp [G.schedule.2.1, ho],
      by simp [G.schedule.2.2, hz]⟩ }

theorem taggedScalarSelectedMoment_of_meets (D : Trial) (hρ : 0 < D.ρ) {k l : ℕ}
    (G : OriginalTree k) (J : OriginalTree l) (u : Fin l ↪ Fin k) (hl : 0 < l)
    (hMeet : ∀ i j, pairMeet G (u i,u j) = pairMeet J (i,j))
    (F : (Fin l → Configuration 1) → ℝ) :
    taggedScalarSpinMoment D G (fun σ => F (σ ∘ u)) = taggedScalarSpinMoment D J F := by
  let R := responseScalarRow D
  let G' := scalarClockTree D hρ G
  let J' := scalarClockTree D hρ J
  let f : RawSample 1 G.tree → Fin l → Configuration 1 :=
    fun z i => spinAt (G.labels (u i)) z.2
  let jread : RawSample 1 J.tree → Fin l → Configuration 1 :=
    fun z i => spinAt (J.labels i) z.2
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels (u i))).comp measurable_snd
  have hj : Measurable jread := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin J.tree (J.labels i)).comp measurable_snd
  have hF : Measurable F := measurable_of_finite F
  have h' (i j : Fin l) : pairMeet G' (u i,u j) = pairMeet J' (i,j) :=
    congrArg (varianceMap D) (hMeet i j)
  have hlaw := taggedSelectedSpinLaw_of_meets R (responseScalarRow_admissible D hρ) G' J' u hl h'
  change (rawLaw R (varianceMap D ∘ G.level) G.tree).map f =
    (rawLaw R (varianceMap D ∘ J.level) J.tree).map jread at hlaw
  change (∫ z, F (f z) ∂rawLaw R (varianceMap D ∘ G.level) G.tree) =
    (∫ z, F (jread z) ∂rawLaw R (varianceMap D ∘ J.level) J.tree)
  rw [← integral_map hf.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hj.aemeasurable hF.aestronglyMeasurable, hlaw]

private abbrev crossedLeft : FiniteTerminalGenealogy 3 :=
  .advance (.fork (.advance (.advance .leaf)) (.advance (.advance .leaf)))

private abbrev crossedRight : FiniteTerminalGenealogy 3 :=
  .advance (.advance (.fork (.advance .leaf) (.advance .leaf)))

private def crossedSchedule (s p q : Level) : ℕ → Level
  | 0 => 1
  | 1 => q
  | 2 => p
  | 3 => s
  | _ => 0

private theorem crossedSchedule_antitone {s p q : Level} (hs : s ≤ p) (hp : p ≤ q) :
    Antitone (crossedSchedule s p q) := by
  intro i j hij
  by_cases hSmall : j < 4
  · have hi : i < 4 := hij.trans_lt hSmall
    have hsp := hs.trans hp
    have hq : q ≤ (1 : Level) := q.property.2
    have hpp : p ≤ (1 : Level) := hp.trans hq
    have hss : s ≤ (1 : Level) := hs.trans hpp
    interval_cases i <;> interval_cases j <;> simp_all [crossedSchedule]
  · have hj : j = (j - 4) + 4 := by omega
    have hzero : crossedSchedule s p q j = 0 := by rw [hj]; rfl
    rw [hzero]
    exact (crossedSchedule s p q i).property.1

private abbrev crossedLabels :
    Fin 4 ≃ SpinAddress (.advance (.fork crossedLeft crossedRight)) := protectedLabels

private def crossedFourSpin (σ : Fin 4 → Configuration 1) : ℝ :=
  (Paper.spinSign (σ 0 0) * Paper.spinSign (σ 2 0)) *
    (Paper.spinSign (σ 1 0) * Paper.spinSign (σ 3 0))

theorem taggedCrossedFourSpin_of_meets (D : Trial) (hρ : 0 < D.ρ) {k : ℕ} (G : OriginalTree k)
    (e : Fin 4 ↪ Fin k) {s p q : Level} (hs : s ≤ p) (hp : p ≤ q)
    (hMeet : ∀ i j, pairMeet G (e i,e j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then p else if 2 ≤ i ∧ 2 ≤ j then q else s) :
    taggedScalarSpinMoment D G (fun σ =>
      (Paper.spinSign (σ (e 0) 0) * Paper.spinSign (σ (e 2) 0)) *
      (Paper.spinSign (σ (e 1) 0) * Paper.spinSign (σ (e 3) 0))) =
      let R := responseScalarRow D
      ∫ g, ∫ x, taggedScalarPairFrom R g (varianceMap D s) (varianceMap D p) x *
          taggedScalarPairFrom R g (varianceMap D s) (varianceMap D q) x
        ∂edgeEndpoint R g 0 (varianceMap D s) 0 ∂rowRoot R := by
  let t := crossedSchedule s p q
  let A := taggedForkOriginal t rfl (crossedSchedule_antitone hs hp) rfl
    crossedLeft crossedRight crossedLabels
  have hA (i j : Fin 4) : pairMeet A (i,j) =
      if i = j then 1 else if i < 2 ∧ j < 2 then p else if 2 ≤ i ∧ 2 ≤ j then q else s := by
    fin_cases i <;> fin_cases j <;> rfl
  have h := taggedScalarSelectedMoment_of_meets D hρ G A e (by decide)
    (fun i j => (hMeet i j).trans (hA i j).symm) crossedFourSpin
  change taggedScalarSpinMoment D G (fun σ => crossedFourSpin (σ ∘ e)) = _
  rw [h]
  unfold crossedFourSpin
  have hFork := taggedFourSpin_onForkOriginal D hρ t rfl (crossedSchedule_antitone hs hp) rfl
    crossedLeft crossedRight crossedLabels 0 2 1 3
    (Sum.inl ()) (Sum.inr ()) (Sum.inl ()) (Sum.inr ()) rfl rfl rfl rfl
  have hLeft : (Sum.inl () : SpinAddress crossedLeft) ≠ Sum.inr () := Sum.inl_ne_inr
  have hRight : (Sum.inl () : SpinAddress crossedRight) ≠ Sum.inr () := Sum.inl_ne_inr
  refine hFork.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun g => by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [ite_eq_right hLeft]
      try rw [ite_eq_right hRight]
      rfl

end SKUpper.Route
