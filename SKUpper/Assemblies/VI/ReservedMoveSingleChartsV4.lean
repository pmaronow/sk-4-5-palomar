module

public import SKUpper.Assemblies.VI.ReservedMoveChartsV4

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical BigOperators
namespace SKUpper

theorem reservedMoveChart_oldPairIntegralV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (i j : Fin k) :
    (∫ w, reservedMoveChartV4 D T F (.oldPair i.val j.val) w
      ∂(Measure.pi fun _ : Fin 0 => freeRanks D.s)) =
    if h : i ≠ j then F (.oldPair i j h) else 0 := by
  exact (integral_congr_ae (.of_forall (reservedMoveChart_oldPairV4 D T F i j))).trans
    (reservedRankIntegral_zeroV4 D _)

theorem reservedMoveChart_oldFreshIntegrableV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (i : Fin k)
    (h : ∀ b : ReservedAddressIndexV4 v,
      Integrable (reservedMoveChartV4 D T F (.oldFresh i.val (reservedAddressShapeV4 b)))
        (Measure.pi fun _ : Fin (reservedAddressShapeV4 b).rankCount => freeRanks D.s)) :
    Integrable (fun a => F (.oldFresh i a)) (addressRankMeasure D T) := by
  apply (integrable_addressRankMeasure_iff_chartsV4 D T _).mpr
  intro b
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (-2 : ℝ) ≠ 0)) _).mp
  exact (h b).congr (.of_forall (reservedMoveChart_oldFreshV4 D T F i b))

theorem reservedMoveChart_oldFreshIntegralV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (i : Fin k)
    (h : Integrable (fun a => F (.oldFresh i a)) (addressRankMeasure D T)) :
    (∑ b : ReservedAddressIndexV4 v,
      ∫ w, reservedMoveChartV4 D T F (.oldFresh i.val (reservedAddressShapeV4 b)) w
        ∂(Measure.pi fun _ : Fin (reservedAddressShapeV4 b).rankCount => freeRanks D.s)) =
    -2 * ∫ a, F (.oldFresh i a) ∂addressRankMeasure D T := by
  rw [integral_addressRankMeasure_eq_chartsV4 D T _ h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [reservedMoveChart_oldFreshV4, integral_const_mul]

theorem reservedMoveChart_sameIntegrableV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ)
    (h : ∀ b : ReservedAddressIndexV4 v,
      Integrable (reservedMoveChartV4 D T F (.same (reservedAddressShapeV4 b)))
        (Measure.pi fun _ : Fin (reservedAddressShapeV4 b).rankCount => freeRanks D.s)) :
    Integrable (fun a => cdf D (choiceAddress D T a).2 * F (.same a)) (addressRankMeasure D T) := by
  apply (integrable_addressRankMeasure_iff_chartsV4 D T _).mpr
  intro b
  exact (h b).congr (.of_forall (reservedMoveChart_sameV4 D T F b))

theorem reservedMoveChart_sameIntegralV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ)
    (h : Integrable (fun a => cdf D (choiceAddress D T a).2 * F (.same a)) (addressRankMeasure D T)) :
    (∑ b : ReservedAddressIndexV4 v,
      ∫ w, reservedMoveChartV4 D T F (.same (reservedAddressShapeV4 b)) w
        ∂(Measure.pi fun _ : Fin (reservedAddressShapeV4 b).rankCount => freeRanks D.s)) =
    ∫ a, cdf D (choiceAddress D T a).2 * F (.same a) ∂addressRankMeasure D T := by
  rw [integral_addressRankMeasure_eq_chartsV4 D T _ h]
  simp_rw [reservedMoveChart_sameV4]

end SKUpper
