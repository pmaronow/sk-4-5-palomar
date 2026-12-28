module
public import EnergySecularDiagonal
public import EnergyThermalNativeRow
public import ShortThermalRetainedUnit
public import EnergyThermalWeightedResidual

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

open Thermal

set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

theorem covarianceForm_sameDirection (D : Trial) (p u : Level) (z : Path.Point D) :
    Path.covarianceForm D u (Path.x D p z) z =
      (1/(D.N:ℝ))^2 * ∑ i, ∑ j,
        meanComponent D p i z*meanComponent D p j z*spinCovariance D u z.1 i j := by
  let n := (D.N:ℝ)
  let x := spinMean D p z.1
  let r := (Real.sqrt n)⁻¹
  have hn : 0 < n := Nat.cast_pos.mpr D.positiveSize
  have hr : r^2 = n⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hn.le]
  have he (i j : Fin D.N) : spinCovariance D u z.1 i j*(r*x i)*(r*x j) =
      r^2*(x i*x j*spinCovariance D u z.1 i j) := by ring
  unfold Path.covarianceForm
  change (∑ i, ∑ j, spinCovariance D u z.1 i j*(r*x i)*(r*x j))/n = _
  simp_rw [he,← Finset.mul_sum,hr]
  change n⁻¹*(∑ i, ∑ j, x i*x j*spinCovariance D u z.1 i j)/n =
    (1/n)^2*(∑ i, ∑ j, x i*x j*spinCovariance D u z.1 i j)
  ring

theorem futureCovariance_weightedFactor (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p u : Level} (hpu : p ≤ u) (i j : Fin D.N)
    {W : Sample D → ℝ} (hW : StronglyMeasurable[brownianPast D p] W)
    (hWp : MemLp W ⊤ (physicalLaw D)) :
    (∫ z, W z*expectedFutureCovariance D p u z i j ∂physicalLaw D) =
      ∫ z, W z*spinCovariance D u z.1 i j ∂physicalLaw D := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let F := fun z : Sample D => spinCovariance D u z.1 i j
  have hF : MemLp F ⊤ P := MemLp.of_bound (spinCovariance_entry_measurable D u i j).aestronglyMeasurable 2
    (spinCovariance_entry_bound_ae D hN ht u i j)
  have hm : brownianPast D p ≤ (inferInstance : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  refine (integral_congr_ae ((futureCovariance_condExp D hN ht hpu i j).mono fun z hz => ?_)).trans
    (integrated_weighted_condExp hm (hF.integrable le_top) hW ((hWp.fun_mul hF).integrable le_top))
  exact congrArg (fun t : ℝ => W z*t) hz.symm

theorem retainedLong_weighted_read (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p : Level)
    (U : Option Level) (hU : ∀ u ∈ U, p ≤ u) {H : Sample D → ℝ}
    (hH : Measurable[brownianPast D p] H) {K : ℝ} (hK : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ K) :
    retainedLong D p H U = diagonalWeighted D p p H -
      match U with
      | none => 0
      | some u => diagonalWeighted D p u H := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let a := (1/(D.N:ℝ))^2
  let W (i j : Fin D.N) := fun z : Sample D => H z*(meanComponent D p i z*meanComponent D p j z)
  let X (u : Level) (i j : Fin D.N) := fun z : Sample D => W i j z*spinCovariance D u z.1 i j
  let Y (u : Level) (i j : Fin D.N) := fun z : Sample D => W i j z*expectedFutureCovariance D p u z i j
  have hPr : brownianPast D p ≤ (inferInstance : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  have hW (i j : Fin D.N) : StronglyMeasurable[brownianPast D p] (W i j) :=
    (hH.mul ((meanComponent_adapted D p i).mul (meanComponent_adapted D p j))).stronglyMeasurable
  have hWB (i j : Fin D.N) : MemLp (W i j) ⊤ P := by
    apply MemLp.of_bound ((hW i j).mono hPr).aestronglyMeasurable K
    filter_upwards [hK] with z hz
    rw [show W i j z = H z*(meanComponent D p i z*meanComponent D p j z) from rfl,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (spinProduct_abs_le_one
      (meanComponent_abs_le D p i) (meanComponent_abs_le D p j) z) |>.trans hz
  have hXi (r : Level) (i j : Fin D.N) : Integrable (X r i j) P := by
    have hF : MemLp (fun z : Sample D => spinCovariance D r z.1 i j) ⊤ P :=
      MemLp.of_bound (spinCovariance_entry_measurable D r i j).aestronglyMeasurable 2
        (spinCovariance_entry_bound_ae D hN ht r i j)
    exact ((hWB i j).fun_mul hF).integrable le_top
  have hYi (u : Level) (hu : p ≤ u) (i j : Fin D.N) : Integrable (Y u i j) P := by
    have hF : MemLp (fun z : Sample D => spinCovariance D u z.1 i j) ⊤ P :=
      MemLp.of_bound (spinCovariance_entry_measurable D u i j).aestronglyMeasurable 2
        (spinCovariance_entry_bound_ae D hN ht u i j)
    have hY := (hF.condExp (m:=brownianPast D p) le_top).ae_eq (futureCovariance_condExp D hN ht hu i j)
    exact ((hWB i j).fun_mul hY).integrable le_top
  have hBridge (u : Level) : (∫ z, a*(∑ i, ∑ j, X u i j z) ∂P) = diagonalWeighted D p u H := by
    have hXMeas (i j : Fin D.N) : Measurable (X u i j) :=
      ((hW i j).mono hPr).measurable.mul (spinCovariance_entry_measurable D u i j)
    have hn : Measurable (fun z : Sample D => a*(∑ i, ∑ j, X u i j z)) :=
      (Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => hXMeas i j))).const_mul a
    unfold diagonalWeighted
    rw [← Thermal.integralCompletion _ hn]
    apply integral_congr_ae
    filter_upwards with z
    rw [covarianceForm_sameDirection D p u z]
    unfold X W a
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  unfold retainedLong
  rw [retainedClip_eq p U hU]
  have hOld (z : Sample D) : H z*armLongitudinalRead D p none z = a*(∑ i, ∑ j, X p i j z) := by
    unfold armLongitudinalRead armCovariance X W
    simp only [sub_zero,mul_assoc,← Finset.mul_sum]
    ring
  cases U with
  | none =>
    simp only [hOld,sub_zero]
    exact hBridge p
  | some u =>
    have hu := hU u rfl
    have hSub (z : Sample D) : H z*armLongitudinalRead D p (some u) z =
        a*(∑ i, ∑ j, X p i j z)-a*(∑ i, ∑ j, Y u i j z) := by
      unfold armLongitudinalRead armCovariance X Y W
      simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
      ring
    have hIX : Integrable (fun z => a*(∑ i, ∑ j, X p i j z)) P :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hXi p i j).const_mul a
    have hIY : Integrable (fun z => a*(∑ i, ∑ j, Y u i j z)) P :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hYi u hu i j).const_mul a
    have hYS : (∫ z, a*(∑ i, ∑ j, Y u i j z) ∂P) = ∫ z, a*(∑ i, ∑ j, X u i j z) ∂P := by
      simp only [integral_const_mul]
      congr 1
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hYi u hu i j),
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hXi u i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hYi u hu i j),integral_finsetSum _ (fun j _ => hXi u i j)]
      exact Finset.sum_congr rfl fun j _ => futureCovariance_weightedFactor D hN ht hu i j (hW i j) (hWB i j)
    simp_rw [hSub]
    exact (integral_sub hIX hIY).trans (by rw [hBridge p,hYS,hBridge u])

end
end SKSharp.Energy
