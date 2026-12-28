module
public import SKUpper.Marked.GenealogyRanks
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup
open scoped Classical ENNReal
namespace SKUpper.Route

theorem ae_addressCoefficient_ne_zero (D : Trial) {k v : ℕ}
    (T : MarkedSkeleton v k) (hk : 0 < k) :
    ∀ᵐ a ∂addressRankMeasure D T, addressCoefficient D T a ≠ 0 := by
  let g : AddressChoice v → ℝ := Sum.elim
    (fun i => ((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) (fun _ => 1)
  have hmg : Measurable g := (measurable_of_countable _).sumElim measurable_const
  have hs : MeasurableSet {a | g a ≠ 0} := (measurableSet_eq_fun hmg measurable_const).compl
  have hn : ∀ᵐ a ∂addressRankMeasure D T, g a ≠ 0 := by
    unfold addressRankMeasure
    rw [ae_finsetSum_measure_iff]
    intro i _
    rw [ae_add_measure_iff]
    constructor
    · by_cases he : ((outgoingCount T i : ℝ)-1) * cdf D (T.level i) = 0
      · simp [he]
      · apply Measure.ae_smul_measure
        exact (ae_dirac_iff hs).mpr he
    · have hm : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice v)) :=
        measurable_inr.comp (measurable_const.prodMk measurable_id)
      rw [ae_map_iff hm.aemeasurable hs]
      exact Filter.Eventually.of_forall fun _ => one_ne_zero
  filter_upwards [hn, (addressRankMeasureLaw D v k T hk).2.1] with a hg ha
  cases a <;> simpa [addressCoefficient, ha, g] using hg

theorem withinMoveIntegral_congr_nonzero {D : Trial} {k : ℕ} {H : HistoryTree k}
    (hk : 0 < k) (F G : WithinMove H.vertices k → ℝ)
    (h : ∀ u, u.coefficient D H.skeleton ≠ 0 → F u = G u) :
    withinMoveIntegral (D := D) H F = withinMoveIntegral (D := D) H G := by
  classical
  let μ := addressRankMeasure D H.skeleton
  have ha : ∀ᵐ a ∂μ, addressCoefficient D H.skeleton a ≠ 0 :=
    ae_addressCoefficient_ne_zero D H.skeleton hk
  have hOld (i j : Fin k) : (if hne : i ≠ j then F (.oldPair i j hne) else 0) =
      (if hne : i ≠ j then G (.oldPair i j hne) else 0) := by
    by_cases hne : i ≠ j
    · simpa only [dite_eq_left hne] using h (.oldPair i j hne) one_ne_zero
    · simp only [dite_eq_right hne]
  have hFresh (i : Fin k) : (∫ a, F (.oldFresh i a) ∂μ) = ∫ a, G (.oldFresh i a) ∂μ :=
    integral_congr_ae (ha.mono fun a hA => h (.oldFresh i a) (mul_ne_zero (by norm_num) hA))
  have hSep : (∫ a, ∫ b, F (.separate a b) ∂μ ∂μ) = ∫ a, ∫ b, G (.separate a b) ∂μ ∂μ := by
    apply integral_congr_ae
    exact ha.mono fun a hA => integral_congr_ae (ha.mono fun b hB => h (.separate a b) (mul_ne_zero hA hB))
  have hSame : (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂μ) =
      ∫ a, cdf D (choiceAddress D H.skeleton a).2 * G (.same a) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha] with a hA
    by_cases hz : cdf D (choiceAddress D H.skeleton a).2 = 0
    · simp [hz]
    · rw [h (.same a) (mul_ne_zero hz hA)]
  have hBranch : (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂freeRanks D.s) ∂μ) =
      ∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        G (.branch a w) ∂freeRanks D.s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha] with a hA
    let S := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hs : MeasurableSet S :=
      parisiFreeQuantile_measurable D.profile.val D.s (measurableSet_Ioi : MeasurableSet (Ioi _))
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1 - D.s) := ae_restrict_mem measurableSet_Ioo
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := S) hw, ae_restrict_mem (μ := freeRanks D.s) hs] with w hw hW
    exact h (.branch a w) (by simpa only [WithinMove.coefficient, if_pos (And.intro hw hW)] using hA)
  dsimp only [μ] at hFresh hSep hSame hBranch
  unfold withinMoveIntegral rankedSourceEvaluation
  dsimp only
  simp only [hOld, hFresh, hSep, hSame, hBranch]

theorem withinMoveIntegral_zero {D : Trial} {k : ℕ} (H : HistoryTree k) :
    withinMoveIntegral (D := D) H (fun _ => 0) = 0 := by
  simp [withinMoveIntegral, rankedSourceEvaluation]

end SKUpper.Route
