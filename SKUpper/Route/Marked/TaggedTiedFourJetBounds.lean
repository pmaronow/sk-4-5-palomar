module
public import SKUpper.Route.TaggedTiedFourFirstRankJet
public import SKUpper.Assemblies.III.TaggedLaterV3
import QuantitativeFollowup.ScalarFutureContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route

open TaggedLaterV3

set_option backward.isDefEq.respectTransparency false

private theorem pairJet_deriv_eq (D : Trial) (hd : 0 < scalarSpeed D) (a b : Level) (x : ℝ) :
    deriv (tiedFourPairContinuation D a b) x =
      if a ≤ b then scalarFutureSquareDerivativeExtended (Real.sqrt (scalarSpeed D)) (imageProfile D) a b x
      else 0 := by
  let β := Real.sqrt (scalarSpeed D)
  let P := imageProfile D
  by_cases h : a ≤ b
  · rw [ite_eq_left h,scalarFutureSquareDerivativeExtended_eq β P a b h]
    have eq : tiedFourPairContinuation D a b = scalarFutureSquare β P a b h := by
      funext y
      rw [tiedFourPairContinuation,scalarColumnTransition_eq_pinned D a b h]
      rfl
    rw [eq]
    exact (hasDerivAt_scalarFutureSquare β (Real.sqrt_pos.2 hd).ne' P a b h x).deriv
  · rw [ite_eq_right h]
    have eq : tiedFourPairContinuation D a b = fun _ => 0 := by
      funext y
      unfold tiedFourPairContinuation scalarColumnTransition
      simp only [projIcc_val,dite_eq_right (show ¬ (a : ℝ) ≤ b from h)]
    rw [eq,deriv_const]

theorem tiedFourPairJet_measurable (D : Trial) (hd : 0 < scalarSpeed D) (a : Level) :
    Measurable (fun z : Level × ℝ => childJetAt (tiedFourPairContinuation D a z.1) z.2) := by
  let β := Real.sqrt (scalarSpeed D)
  let P := imageProfile D
  have arg : Continuous (fun z : Level × ℝ => (P,a,z.1,z.2) : _ → ScalarFutureParameters) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have der := ((continuous_scalarFutureSquareDerivativeExtended β (Real.sqrt_pos.2 hd).ne').comp arg).measurable
  have patch : Measurable (fun z : Level × ℝ =>
      if a ≤ z.1 then scalarFutureSquareDerivativeExtended β P a z.1 z.2 else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst) der measurable_const
  simpa only [childJetAt,pairJet_deriv_eq D hd] using
    (tiedFourPairContinuation_joint_measurable D a).prodMk patch

theorem tiedFourPairJet_bound (D : Trial) (hd : 0 < scalarSpeed D) (a b : Level) (x : ℝ) :
    ‖tiedFourPairContinuation D a b x‖ ≤ 1 ∧
    ‖deriv (tiedFourPairContinuation D a b) x‖ ≤ 2 * Real.exp (Real.sqrt (scalarSpeed D) ^ 2) := by
  let β := Real.sqrt (scalarSpeed D)
  let P := imageProfile D
  rw [pairJet_deriv_eq D hd]
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    refine ⟨?_, ?_⟩
    · rw [tiedFourPairContinuation,scalarColumnTransition_eq_pinned D a b h]
      apply norm_scalarTransitionExpectation_le
      intro y
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Paper.norm_parisiGradient_le_one β P _)
    · rw [scalarFutureSquareDerivativeExtended_eq β P a b h]
      exact norm_scalarFutureSquareDerivative_le β P a b h x
  · have eq : tiedFourPairContinuation D a b x = 0 := by
      unfold tiedFourPairContinuation scalarColumnTransition
      simp only [projIcc_val,dite_eq_right (show ¬ (a : ℝ) ≤ b from h)]
    rw [eq,ite_eq_right h,norm_zero]
    exact ⟨zero_le_one,by positivity⟩

theorem tiedFourGradientJet_measurable (D : Trial) (a : Level) :
    Measurable (childJetAt (scalarColumnGradient D a)) := by
  let β := Real.sqrt (scalarSpeed D)
  let P := imageProfile D
  change Measurable (fun x => (scalarColumnGradient D a x, deriv (scalarColumnGradient D a) x))
  simp only [scalarColumnGradient_deriv]
  exact ((Paper.continuous_parisiGradient β P).measurable.comp (measurable_const.prodMk measurable_id)).prodMk
    ((Paper.continuous_parisiHessian_all β P).measurable.comp (measurable_const.prodMk measurable_id))

theorem tiedFourGradientJet_bound (D : Trial) (a : Level) (x : ℝ) :
    ‖scalarColumnGradient D a x‖ ≤ 1 ∧ ‖deriv (scalarColumnGradient D a) x‖ ≤ 1 := by
  rw [scalarColumnGradient_deriv]
  exact ⟨Paper.norm_parisiGradient_le_one _ _ _, Paper.norm_parisiHessian_le_one_all _ _ _⟩

end SKUpper.Route
