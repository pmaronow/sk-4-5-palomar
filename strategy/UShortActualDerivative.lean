module
public import UShortSlopeMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Scalar

set_option maxHeartbeats 1700000 in
theorem trialSlopeDelta_centered_short {T : Type} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) (clock : VarianceClockGeometry D) (k : ℝ)
    (hzero : cdf D 0 = D.s) (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    {F : T → Sample D → ℝ} (hF : Measurable (Function.uncurry F))
    {U : ℝ} (hU : 0 ≤ U) (hF' : ∀ z p, |F z p| ≤ U)
    {w : Level → ℝ} (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ q, |w q| ≤ 1)
    (hWeight : ∀ q, C*w q = trialKernelJumpWeight D k q)
    {r A K : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (j m : ℕ) {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ upperTotalSpan r A j m)
    {B : ℝ} (hB : 0 ≤ B) (hRem : ∀ᵐ z ∂χ, ∀ q, |trialSlopeRemainder D k (t z) (x z) q| ≤ B)
    {c s C₀ D₀ : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (hRow : ∀ᵐ z ∂χ, (∫ ω,(centeredListTest (physicalLaw D) F z ω)^2 ∂physicalLaw D) ≤ C₀^2)
    (hCol : (∫ q,∫ ω,(w q*rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ D₀)
    (hList : ∀ {I : Type} [Fintype I], ∀ ν : I → Measure T,
      (∀ i, IsFiniteMeasure (ν i)) → (∑ i,ν i) ≤ χ →
      ∀ a : I → T → ℝ, (∀ i, Measurable (a i)) → (∀ i z, |a i z| ≤ 1) →
        (∑ i,variance (fun p => ∫ z,a i z*F z p ∂(ν i)) (physicalLaw D)) ≤
          c*s^2/clockMass D.N D.β D.ρ) :
    let P := physicalLaw D
    let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
    (∫ z,|∫ q in Ioi (t z),trialSlopeDelta D k (t z) (x z) q*
      cutCovKernel P (centeredListTest P F) (rawPlanted D) (z,q) ∂η| ∂χ) ≤
      (C₀*Real.sqrt (16/(clockMass D.N D.β D.ρ*v)*(B^2*η.real univ)))*χ.real univ+
      C*(16*(J:ℝ)*Real.sqrt c*s/clockMass D.N D.β D.ρ+
        2*C₀*upperTriangleTerminal r A j m*Real.sqrt (2*K*χ.real univ*D₀)) := by
  intro P J
  let _ : IsProbabilityMeasure P := QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  let F₀ := centeredListTest P F
  let L (q : Level) (p : Sample D) := w q*rawPlanted D q p
  let G := cutCovKernel P F₀ (rawPlanted D)
  let G' := cutCovKernel P F₀ L
  let a (z : T) := (Ioi (t z)).indicator (trialSlopeRemainder D k (t z) (x z))
  let R (z : T) := ∫ q,a z q*G (z,q) ∂η
  let S (z : T) := ∫ q in Ioo (t z) (x z),G' (z,q) ∂η
  have hF₀ : Measurable (Function.uncurry F₀) := centeredListTest_joint P hF
  have hfB (z : T) (p : Sample D) : |F₀ z p| ≤ 2*U := centeredListTest_bound P hF' z p
  have hLm : Measurable (Function.uncurry L) := (hw.comp measurable_fst).mul (rawPlanted_joint D)
  have hLB (q : Level) (p : Sample D) : |L q p| ≤ 4 := by
    change |w q*rawPlanted D q p| ≤ 4
    rw [abs_mul]
    exact (mul_le_mul (hW q) (rawPlanted_bound D _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG := cutCovKernel_measurable P hF₀ (rawPlanted_joint D)
  have hG' := cutCovKernel_measurable P hF₀ hLm
  have ha : Measurable (Function.uncurry a) := trialSlopeRemainder_joint D clock k ht hx
  have haB : ∀ᵐ z ∂χ, ∀ q, |a z q| ≤ B := by
    filter_upwards [hRem] with z hz
    intro q
    by_cases hq : q∈Ioi (t z)
    · simpa only [a,indicator_of_mem hq] using hz q
    · simpa only [a,indicator_of_notMem hq,abs_zero] using hB
  have hRm : Measurable R := (ha.mul hG).stronglyMeasurable.integral_prod_right'.measurable
  have hSm : Measurable S := moving_triangle_integral_measurable η ht hx hG'
  have hUnif : 0 ≤ 2*U := mul_nonneg (by norm_num) hU
  let b := (2*U)*4*P.real univ
  have hRi : Integrable R χ := Integrable.of_bound hRm.aestronglyMeasurable ((B*b)*η.real univ) (by
    filter_upwards [haB] with z hz
    exact norm_integral_le_of_norm_le_const (.of_forall fun q => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hz q) (cutCovKernel_bound P hUnif hfB (rawPlanted_bound D) (z,q))
        (abs_nonneg _) hB))
  have hSB (z : T) : ‖S z‖ ≤ b*(η.restrict (Ioo (t z) (x z))).real univ :=
    norm_integral_le_of_norm_le_const (.of_forall fun q => by
      rw [Real.norm_eq_abs]
      exact cutCovKernel_bound P hUnif hfB hLB (z,q))
  have hSi : Integrable S χ := Integrable.of_bound hSm.aestronglyMeasurable (b*η.real univ)
    (.of_forall fun z => (hSB z).trans (mul_le_mul_of_nonneg_left
      (by rw [measureReal_restrict_apply_univ]; exact measureReal_mono (subset_univ _)) (by unfold b; positivity)))
  have hR := physical_smooth_planted_test D hD χ η hη hv hCar hF hU hF'
    (fun z => slope_remainder_indicator_measurable D clock k (t z) (x z)) hB haB hC₀ hRow
  have hS := physical_triangle_scheduled D hD hzero hcont χ η hη hv hCar hMass hF hU hF'
    hw (by norm_num : (0:ℝ) ≤ 1) hW hr hA hK j m ht hx hχ hSpan hc hs hC₀ hRow hCol hList
  calc
    _ ≤ ∫ z,|R z|+C*|S z| ∂χ := by
      apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hRi.abs.add (hSi.abs.const_mul _))
      filter_upwards [hSpan] with z hz
      change |∫ q in Ioi (t z),trialSlopeDelta D k (t z) (x z) q*G (z,q) ∂η| ≤ |R z|+C*|S z|
      rw [trialSlope_split_centered D clock k η hF hU hF' hWeight z hz.1]
      change |R z-C*S z| ≤ _
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg hC])
    _ = (∫ z,|R z| ∂χ)+C*(∫ z,|S z| ∂χ) := by
      rw [integral_add hRi.abs (hSi.abs.const_mul _),integral_const_mul]
    _ ≤ _ := add_le_add hR (mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hS) hC)

end
end SKSharp.UpperFlank
