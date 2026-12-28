module
public import ShortThermalScalarNative
public import KConditionalTime
public import KKernelPolynomial
public import QuantitativeFollowup.ScalarHessianDynkin

@[expose] public section

open MeasureTheory Set FRSB Paper MvPolynomial QuantitativeFollowup
open SKSharp.Scalar
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

theorem integral_futurePrimitive_swap {ν : Measure Paper.Overlap} [IsFiniteMeasure ν]
    (a : Paper.Overlap) {k : ℝ → ℝ} (hk : Measurable k) {K : ℝ} (hb : ∀ s, ‖k s‖ ≤ K) :
    (∫ u in Ioi a, (∫ s in (a : ℝ)..(u : ℝ), k s) ∂ν) =
      ∫ s in (a : ℝ)..1, k s * ν.real {u : Paper.Overlap | s < (u : ℝ)} := by
  classical
  let J := ν.restrict (Ioi a)
  let V := volume.restrict (Ioo (a : ℝ) 1)
  let Z := {z : Paper.Overlap × ℝ | z.2 < (z.1 : ℝ)}.indicator (fun z => k z.2)
  let : IsFiniteMeasure V := ⟨by simp [V]⟩
  have hZm : Measurable Z := (hk.comp measurable_snd).indicator
    (measurableSet_lt measurable_snd (measurable_subtype_coe.comp measurable_fst))
  have hI : Integrable Z (J.prod V) := Integrable.of_bound hZm.aestronglyMeasurable K
    (.of_forall fun z => by
      by_cases hz : z ∈ {z : Paper.Overlap × ℝ | z.2 < (z.1 : ℝ)}
      · simpa only [Z, indicator_of_mem hz] using hb z.2
      · simp only [Z, indicator_of_notMem hz, norm_zero]
        exact (norm_nonneg (k z.2)).trans (hb z.2))
  have hLeft (u : Paper.Overlap) (hu : u ∈ Ioi a) :
      (∫ s in (a : ℝ)..(u : ℝ), k s) = ∫ s, Z (u,s) ∂V := by
    have hSet : V.restrict (Iio (u : ℝ)) = volume.restrict (Ioo (a : ℝ) (u : ℝ)) := by
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext s
      constructor
      · rintro ⟨hs,ha⟩
        exact ⟨ha.1,hs⟩
      · intro hs
        exact ⟨hs.2,hs.1,hs.2.trans_le u.property.2⟩
    rw [intervalIntegral.integral_of_le (show (a : ℝ) ≤ u from hu.le), integral_Ioc_eq_integral_Ioo]
    have he : (fun s => Z (u,s)) = (Iio (u : ℝ)).indicator k := rfl
    rw [he, integral_indicator measurableSet_Iio, hSet]
  have hRight (s : ℝ) (hs : s ∈ Ioo (a : ℝ) 1) :
      (∫ u, Z (u,s) ∂J) = k s * ν.real {u : Paper.Overlap | s < (u : ℝ)} := by
    let U := {u : Paper.Overlap | s < (u : ℝ)}
    have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_subtype_coe
    have he : (fun u => Z (u,s)) = U.indicator (fun _ => k s) := rfl
    have hSet : U ∩ Ioi a = U := inter_eq_left.mpr (fun _ hu => hs.1.trans hu)
    rw [he, integral_indicator hU, setIntegral_const, smul_eq_mul, measureReal_restrict_apply hU, hSet, mul_comm]
  calc
    _ = ∫ u, ∫ s, Z (u,s) ∂V ∂J := setIntegral_congr_fun measurableSet_Ioi hLeft
    _ = ∫ s, ∫ u, Z (u,s) ∂J ∂V :=
      integral_integral_swap (μ := J) (ν := V) (f := fun u s => Z (u,s)) hI
    _ = ∫ s in Ioo (a : ℝ) 1, k s * ν.real {u : Paper.Overlap | s < (u : ℝ)} :=
      setIntegral_congr_fun measurableSet_Ioo hRight
    _ = _ := by
      rw [intervalIntegral.integral_of_le a.property.2, integral_Ioc_eq_integral_Ioo]

private theorem parisiMeasure_rightMass (μ : Paper.ParisiMeasure) (s : ℝ) :
    (μ : Measure Paper.Overlap).real {u : Paper.Overlap | s < (u : ℝ)} =
      1 - Paper.parisiCDF μ s := by
  have he : {u : Paper.Overlap | s < (u : ℝ)} = {u : Paper.Overlap | (u : ℝ) ≤ s}ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
  rw [he, measureReal_compl (measurableSet_le measurable_subtype_coe measurable_const), probReal_univ]
  rfl

private theorem curvatureDrift0 : momentDrift0 (X 1) = 0 := by
  classical
  simp [momentDrift0]

private theorem curvatureDrift1 : momentDrift1 (X 1) = -(X 1 ^ 2) := by
  classical
  unfold momentDrift1
  simp only [vars_X, Finset.sum_singleton, pderiv_X_self, one_mul, Finset.Icc_self,
    show (1+1).choose 1 = 2 by decide, add_tsub_cancel_right]
  calc
    _ = (MvPolynomial.C (-1/2:ℝ) * MvPolynomial.C (2:ℝ)) * X 1^2 := by
      norm_num
      ring
    _ = _ := by rw [← map_mul]; norm_num

private theorem conditionalMoment_zero (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x : ℝ) :
    conditionalMoment β μ 0 a b x = 0 := by
  simp [conditionalMoment, polynomialJetField]

private theorem conditionalMoment_negative (β : ℝ) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (a b : Paper.Overlap) (x : ℝ) :
    conditionalMoment β μ (-P) a b x = -conditionalMoment β μ P a b x := by
  simp [conditionalMoment, polynomialJetField, integral_neg]

private theorem conditionalMoment_terminal_sum (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (x : ℝ) :
    conditionalMoment β μ (X 0^2) a 1 x + conditionalMoment β μ (X 1) a 1 x = 1 := by
  let S := canonicalParisiRestartState β x μ a a.property.1
  let d := 1-(a : ℝ)
  have hF (P : MomentPolynomial) :
      conditionalMoment β μ P a 1 x =
        ∫ ω, scalarDynkinField S β μ P a d ω ∂canonicalBrownianMeasure := by
    rw [conditionalMoment_eq_canonical β hβ μ _ a 1 a.property.2]
    rfl
  have hInt (P : MomentPolynomial) :
      Integrable (scalarDynkinField S β μ P a d) canonicalBrownianMeasure :=
    integrable_scalarDynkinField (boundedDriftItoCharacteristics_canonicalParisiRestartState
      β x μ a a.property.1) β μ P a d
  rw [hF,hF, ← integral_add (hInt (X 0^2)) (hInt (X 1))]
  have he (ω : Paper.BrownianSample) :
      scalarDynkinField S β μ (X 0^2) a d ω + scalarDynkinField S β μ (X 1) a d ω = 1 := by
    simp only [scalarDynkinField, polynomialJetField, map_pow, eval_X, zero_add,
      parisiSpatialJet_one, Nat.reduceAdd, parisiSpatialJet_two, d, add_sub_cancel]
    rw [Paper.parisiGradient_terminal, parisiHessian_terminal_value]
    exact Paper.tanh_sq_add_sech_sq _
  simp_rw [he]
  simp [integral_const]

def scalarFutureVariance (β : ℝ) (μ : Paper.ParisiMeasure) (a u : Paper.Overlap) (x : ℝ) : ℝ :=
  conditionalMoment β μ (X 0^2) a u x

theorem scalarFutureVariance_eq_transition (β : ℝ) (μ : Paper.ParisiMeasure)
    {a u : Paper.Overlap} (hau : a ≤ u) (x : ℝ) :
    scalarFutureVariance β μ a u x =
      scalarTransitionExpectation β μ a u hau (fun y => (Paper.parisiGradient β μ (u,y))^2) x := by
  rw [scalarFutureVariance, conditionalMoment_eq_transition β μ (X 0^2) a u hau x]
  congr 1
  funext y
  simp only [polynomialJetField, map_pow, eval_X, zero_add, parisiSpatialJet_one]

theorem scalar_hessian_future_identity (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (x : ℝ) :
    Paper.parisiHessian β μ (a,x) = 1 - Paper.parisiCDF μ a *
      (Paper.parisiGradient β μ (a,x))^2 -
      ∫ u in Ioi a, scalarFutureVariance β μ a u x ∂(μ : Measure Paper.Overlap) := by
  let π := projIcc (0 : ℝ) 1 zero_le_one
  let k := fun s : ℝ => β^2*conditionalMoment β μ (X 1^2) a (π s) x
  let g := (Paper.parisiGradient β μ (a,x))^2
  have hK : Measurable k := by
    have harg : Continuous (fun t => (a,π t,x)) := by unfold π; fun_prop
    exact ((continuous_conditionalMoment β μ _).comp harg).measurable.const_mul _
  let K := β^2*uniformPolynomialMomentBound β (X 1^2)
  have hKb (s : ℝ) : ‖k s‖ ≤ K := by
    unfold k K
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg β)]
    exact mul_le_mul_of_nonneg_left (conditionalMoment_bound β μ _ _ _ _) (sq_nonneg _)
  have hM (u : Paper.Overlap) (hau : a ≤ u) :
      scalarFutureVariance β μ a u x = g + ∫ s in (a : ℝ)..u, k s := by
    have hi := conditionalMoment_end_increment β hβ μ (X 0^2) a a u le_rfl hau x
    rw [momentDrift0_M_sq, momentDrift1_M_sq, conditionalMoment_self β hβ μ] at hi
    simp only [conditionalMoment_zero, mul_zero, add_zero, polynomialJetField, map_pow, eval_X,
      zero_add, parisiSpatialJet_one] at hi
    exact sub_eq_iff_eq_add'.mp hi
  have hC :
      conditionalMoment β μ (X 1) a 1 x - Paper.parisiHessian β μ (a,x) =
        ∫ s in (a : ℝ)..1, -(Paper.parisiCDF μ s * k s) := by
    have hi := conditionalMoment_end_increment β hβ μ (X 1) a a 1 le_rfl a.property.2 x
    rw [curvatureDrift0,curvatureDrift1,conditionalMoment_self β hβ μ] at hi
    simp only [conditionalMoment_zero,conditionalMoment_negative, zero_add,
      polynomialJetField, eval_X, Nat.reduceAdd, parisiSpatialJet_two] at hi
    rw [hi]
    apply intervalIntegral.integral_congr
    intro s _
    unfold k
    ring
  have hIntegrated : (∫ u in Ioi a, scalarFutureVariance β μ a u x ∂(μ : Measure Paper.Overlap)) =
      (1-Paper.parisiCDF μ a)*g +
        ∫ s in (a : ℝ)..1, (1-Paper.parisiCDF μ s)*k s := by
    have hb : ∀ u : Paper.Overlap, ‖∫ s in (a : ℝ)..u, k s‖ ≤ K := by
      intro u
      have hLen : |(u : ℝ)-(a : ℝ)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [a.property.2,u.property.1],by linarith [u.property.2,a.property.1]⟩
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hKb s)).trans
        (mul_le_of_le_one_right ((norm_nonneg (k 0)).trans (hKb 0)) hLen)
    have hi : IntegrableOn (fun u : Paper.Overlap => ∫ s in (a : ℝ)..u, k s) (Ioi a)
        (μ : Measure Paper.Overlap) := by
      have hc := intervalIntegral.continuous_primitive (μ := volume)
        (fun r s => intervalIntegrable_const.mono_fun' hK.aestronglyMeasurable
          (Filter.Eventually.of_forall hKb)) (a : ℝ)
      exact Integrable.of_bound (hc.measurable.comp measurable_subtype_coe).aestronglyMeasurable K
        (.of_forall hb)
    have he : (∫ u in Ioi a, scalarFutureVariance β μ a u x ∂(μ : Measure Paper.Overlap)) =
        ∫ u in Ioi a, g + (∫ s in (a : ℝ)..u, k s) ∂(μ : Measure Paper.Overlap) :=
      setIntegral_congr_fun measurableSet_Ioi (fun u hu => hM u hu.le)
    have hmass : (μ : Measure Paper.Overlap).real (Ioi a) = 1-Paper.parisiCDF μ a :=
      parisiMeasure_rightMass μ a
    rw [he, integral_add (integrable_const _) hi, setIntegral_const, smul_eq_mul, hmass,
      integral_futurePrimitive_swap a hK hKb]
    simp_rw [parisiMeasure_rightMass μ, mul_comm (k _)]
  have hKint : IntervalIntegrable k volume (a : ℝ) 1 :=
    intervalIntegrable_const.mono_fun' hK.aestronglyMeasurable (Filter.Eventually.of_forall hKb)
  have hAint : IntervalIntegrable (fun s => -(Paper.parisiCDF μ s*k s)) volume (a : ℝ) 1 := by
    apply (intervalIntegrable_const (c := K)).mono_fun'
      (((Paper.parisiCDF_measurable μ).mul hK).neg.aestronglyMeasurable)
    filter_upwards with s
    change ‖-(Paper.parisiCDF μ s*k s)‖ ≤ K
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg μ s)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Paper.parisiCDF_le_one μ s)).trans (hKb s)
  have hIntEq :
      (∫ s in (a : ℝ)..1, k s) + (∫ s in (a : ℝ)..1, -(Paper.parisiCDF μ s*k s)) =
        ∫ s in (a : ℝ)..1, (1-Paper.parisiCDF μ s)*k s := by
    rw [← intervalIntegral.integral_add hKint hAint]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hT := conditionalMoment_terminal_sum β hβ μ a x
  change scalarFutureVariance β μ a 1 x + conditionalMoment β μ (X 1) a 1 x = 1 at hT
  rw [hM 1 a.property.2] at hT
  change g + (∫ s in (a : ℝ)..1, k s) + conditionalMoment β μ (X 1) a 1 x = 1 at hT
  rw [hIntegrated]
  change _ = 1 - Paper.parisiCDF μ a * g -
    ((1-Paper.parisiCDF μ a)*g + ∫ s in (a : ℝ)..1, (1-Paper.parisiCDF μ s)*k s)
  rw [← hIntEq]
  have hSum : (∫ s in (a : ℝ)..1, k s) + (∫ s in (a : ℝ)..1, -(Paper.parisiCDF μ s*k s)) =
      1-g-Paper.parisiHessian β μ (a,x) := by linarith only [hT,hC]
  rw [hSum]
  ring

theorem scalar_sameLevel_balance (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a : Paper.Overlap) (x : ℝ) :
    let h := Paper.parisiHessian β μ (a,x)
    let m₂ := (Paper.parisiGradient β μ (a,x))^2
    h*(1-2*m₂) - (∫ u in Ioi a, h*(scalarFutureVariance β μ a u x-2*m₂)
      ∂(μ : Measure Paper.Overlap)) = h*(h-Paper.parisiCDF μ a*m₂) := by
  intro h m₂
  let Z := fun u => scalarFutureVariance β μ a u x
  have hi : IntegrableOn Z (Ioi a) (μ : Measure Paper.Overlap) := by
    have harg : Continuous (fun u : Paper.Overlap => (a,u,x)) := by fun_prop
    have hm : Measurable Z := ((continuous_conditionalMoment β μ (X 0^2)).comp harg).measurable
    exact Integrable.of_bound hm.aestronglyMeasurable
      (uniformPolynomialMomentBound β (X 0^2))
      (.of_forall fun u => conditionalMoment_bound β μ (X 0^2) a u x)
  have hC : (∫ u in Ioi a, h*(Z u-2*m₂) ∂(μ : Measure Paper.Overlap)) =
      h*((∫ u in Ioi a, Z u ∂(μ : Measure Paper.Overlap)) -
        (1-Paper.parisiCDF μ a)*(2*m₂)) := by
    have hmass : (μ : Measure Paper.Overlap).real (Ioi a) = 1-Paper.parisiCDF μ a :=
      parisiMeasure_rightMass μ a
    rw [integral_const_mul, integral_sub hi (integrable_const _), setIntegral_const,
      smul_eq_mul, hmass]
  change h*(1-2*m₂) - (∫ u in Ioi a, h*(Z u-2*m₂) ∂(μ : Measure Paper.Overlap)) = _
  rw [hC]
  have hh :
      h = 1-Paper.parisiCDF μ a*m₂ -
        ∫ u in Ioi a, Z u ∂(μ : Measure Paper.Overlap) :=
    scalar_hessian_future_identity β hβ μ a x
  rw [show h-Paper.parisiCDF μ a*m₂ = 1-2*Paper.parisiCDF μ a*m₂ -
        (∫ u in Ioi a, Z u ∂(μ : Measure Paper.Overlap)) by linarith only [hh]]
  ring

end
end SKSharp.Thermal
