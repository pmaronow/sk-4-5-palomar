module
public import SKUpper.Assemblies.III.TaggedEarlierV3
public import SKUpper.Marked.GenealogyRanks
public import QuantitativeFollowup.ParisiFreeQuantile

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativeFollowup
open scoped Classical ENNReal

namespace SKUpper.Route
open TaggedEarlierV3

set_option backward.isDefEq.respectTransparency false

private theorem outgoingCount_eq_one_at_terminal_of_injective {v k : ℕ} (T : MarkedSkeleton v k)
    (hinj : Function.Injective T.terminal) (q : Fin (v+1)) (hq : T.level q = 1) :
    outgoingCount T q = 1 := by
  obtain ⟨i,hi⟩ := T.occupied q hq
  have hChildren :
      (Finset.univ.filter fun j : Fin (v+1) => j ≠ 0 ∧ T.parent j = q) = ∅ := by
    apply Finset.filter_false_of_mem
    intro j _ hj
    have hp := (T.parentEarlier j hj.1).2
    rw [hj.2,hq] at hp
    exact hp.not_ge (T.level j).property.2
  have hLabels : (Finset.univ.filter fun j : Fin k => T.terminal j = q) = {i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => hinj (h.trans hi.symm),fun h => (congrArg T.terminal h).trans hi⟩
  unfold outgoingCount
  rw [hChildren,hLabels]
  rfl

theorem addressRankMeasure_ae_belowTerminal_of_injective {D : Trial} {v k : ℕ}
    (T : MarkedSkeleton v k) (hinj : Function.Injective T.terminal)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level)) :
    ∀ᵐ b ∂addressRankMeasure D T, (choiceAddress D T b).2 < (1 : Level) := by
  let Y := AddressChoice v
  have hBelow : MeasurableSet {b : Y | (choiceAddress D T b).2 < (1 : Level)} :=
    (measurable_choiceAddress D T).snd measurableSet_Iio
  rw [addressRankMeasure,ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · by_cases hi : T.level i = 1
    · rw [outgoingCount_eq_one_at_terminal_of_injective T hinj i hi]
      simp
    · apply Measure.ae_smul_measure
      apply (ae_dirac_iff hBelow).2
      change T.level i < (1 : Level)
      exact lt_of_le_of_ne (T.level i).property.2 hi
  · have hEmbed : Measurable (fun w : ℝ => (Sum.inr (i,w) : Y)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    apply (ae_map_iff hEmbed.aemeasurable hBelow).2
    exact (ae_restrict_of_ae atom).mono fun w hw => by
      change freeQuantile D w < (1 : Level)
      exact lt_of_le_of_ne (freeQuantile D w).property.2 hw

def CurrentRankBelowTerminal {D : Trial} {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ b | .same b => (choiceAddress D H.skeleton b).2 < (1 : Level)
  | .separate b c =>
      (choiceAddress D H.skeleton b).2 < (1 : Level) ∧ (choiceAddress D H.skeleton c).2 < (1 : Level)
  | .branch _ _ => False

theorem oldAndCurrentIntegral_congr_belowTerminal {D : Trial} {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (hinj : Function.Injective H.skeleton.terminal)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ (1 : Level))
    {F G : WithinMove H.vertices k → ℝ}
    (h : ∀ u, currentMoveLegal (D := D) H u → CurrentRankBelowTerminal (D := D) H u → F u = G u) :
    oldAndCurrentIntegral (D := D) H F = oldAndCurrentIntegral (D := D) H G := by
  let T := H.skeleton
  let ν := addressRankMeasure D T
  have legal : ∀ᵐ b ∂ν, legalChoice D T b := (addressRankMeasureLaw D H.vertices k T hk).2.1
  have paid := legal.and (addressRankMeasure_ae_belowTerminal_of_injective T hinj atom)
  have pair :
      (∑ i, ∑ j, if hij : i ≠ j then F (.oldPair i j hij) else 0) =
      ∑ i, ∑ j, if hij : i ≠ j then G (.oldPair i j hij) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i ≠ j
    · simp only [dite_eq_left hij, h (.oldPair i j hij) trivial trivial]
    · simp only [dite_eq_right hij]
  have fresh (i : Fin k) : (∫ b, F (.oldFresh i b) ∂ν) = ∫ b, G (.oldFresh i b) ∂ν :=
    integral_congr_ae (paid.mono fun b hb => h (.oldFresh i b) hb.1 hb.2)
  have separate : (∫ b, ∫ c, F (.separate b c) ∂ν ∂ν) = ∫ b, ∫ c, G (.separate b c) ∂ν ∂ν :=
    integral_congr_ae (paid.mono fun b hb =>
      integral_congr_ae (paid.mono fun c hc => h (.separate b c) ⟨hb.1,hc.1⟩ ⟨hb.2,hc.2⟩))
  have same :
      (∫ b, cdf D (choiceAddress D H.skeleton b).2 * F (.same b) ∂ν) =
      ∫ b, cdf D (choiceAddress D H.skeleton b).2 * G (.same b) ∂ν :=
    integral_congr_ae (paid.mono fun b hb => congrArg (_ * ·) (h (.same b) hb.1 hb.2))
  simp only [oldAndCurrentIntegral,show addressRankMeasure D H.skeleton = ν from rfl,
    pair,fresh,separate,same]

end SKUpper.Route
