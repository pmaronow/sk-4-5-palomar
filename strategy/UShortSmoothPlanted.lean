module
public import UShortTriangleReceiver
public import KTriangleJumpPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1800000 in
theorem physical_smooth_planted_test {T : Type} [MeasurableSpace T] (D : Trial) (hD : MomentTrial D)
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    {F : T → Sample D → ℝ} (hF : Measurable (Function.uncurry F)) {U : ℝ} (hU : 0 ≤ U)
    (hF' : ∀ z p, |F z p| ≤ U)
    {a : T → Level → ℝ} (ha : ∀ z, Measurable (a z)) {B C₀ : ℝ} (hB : 0 ≤ B)
    (hA : ∀ᵐ z ∂χ, ∀ q, |a z q| ≤ B) (hC₀ : 0 ≤ C₀)
    (hRow : ∀ᵐ z ∂χ,
      (∫ ω,(centeredListTest (physicalLaw D) F z ω)^2 ∂physicalLaw D) ≤ C₀^2) :
    (∫ z,|∫ q,a z q*cutCovKernel (physicalLaw D)
      (centeredListTest (physicalLaw D) F) (rawPlanted D) (z,q) ∂η| ∂χ) ≤
      (C₀*Real.sqrt (16/(clockMass D.N D.β D.ρ*v)*(B^2*η.real univ)))*χ.real univ := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  let φ := centeredListTest P F
  have hφ := centeredListTest_joint P hF
  have hφB (z : T) (p : Sample D) : |φ z p| ≤ 2*U := centeredListTest_bound P hF' z p
  have hφs (z : T) : Measurable (φ z) := hφ.comp (measurable_const.prodMk measurable_id)
  let C := C₀*Real.sqrt (16/(clockMass D.N D.β D.ρ*v)*(B^2*η.real univ))
  change _ ≤ C*χ.real univ
  rw [show C*χ.real univ = (∫ _ : T,C ∂χ) by
    simp only [integral_const,smul_eq_mul,mul_comm (χ.real univ) C]]
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_const C)
  filter_upwards [hA,hRow] with z hz hL2
  let E (q : Level) (p : Sample D) := a z q*rawPlanted D q p
  let e (p : Sample D) := ∫ q,E q p ∂η
  have hEm : Measurable (Function.uncurry E) := ((ha z).comp measurable_fst).mul (rawPlanted_joint D)
  have hEb (q : Level) (p : Sample D) : |E q p| ≤ 4*B := by
    change |a z q*rawPlanted D q p| ≤ 4*B
    rw [abs_mul,mul_comm 4 B]
    exact mul_le_mul (hz q) (rawPlanted_bound D q p) (abs_nonneg _) hB
  have heM : Measurable e := hEm.stronglyMeasurable.integral_prod_left'.measurable
  have hφL : MemLp (φ z) 2 P := MemLp.of_bound (hφs z).aestronglyMeasurable _
    (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hφB z p)
  have heL : MemLp e 2 P := MemLp.of_bound heM.aestronglyMeasurable ((4*B)*η.real univ)
    (.of_forall fun p => norm_integral_le_of_norm_le_const (.of_forall fun q => by
      rw [Real.norm_eq_abs]; exact hEb q p))
  let G (q : Level) (p : Sample D) := φ z p*E q p
  have hGm : Measurable (Function.uncurry G) := ((hφs z).comp measurable_snd).mul hEm
  have hGI : Integrable (Function.uncurry G) (η.prod P) :=
    Integrable.of_bound hGm.aestronglyMeasurable ((2*U)*(4*B)) (.of_forall fun p => by
      change ‖φ z p.2*E p.1 p.2‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hφB z p.2) (hEb p.1 p.2) (abs_nonneg _) (mul_nonneg (by norm_num) hU))
  have hRead : (∫ q,a z q*cutCovKernel P φ (rawPlanted D) (z,q) ∂η) = ∫ p,φ z p*e p ∂P := by
    calc
      _ = ∫ q,∫ p,G q p ∂P ∂η := by
        apply integral_congr_ae
        exact .of_forall fun q => by
          change a z q*(∫ p,φ z p*rawPlanted D q p ∂P) = ∫ p,G q p ∂P
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact .of_forall fun p => by unfold G E; ring
      _ = ∫ p,∫ q,G q p ∂η ∂P := integral_integral_swap (f:=G) hGI
      _ = _ := by
        apply integral_congr_ae
        exact .of_forall fun p => by simp only [G,e,integral_const_mul]
  rw [hRead]
  have hPin := planted_submeasure_pin D hD hv hB hη hCar (ha z) hz
  refine (SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.cs_bound P _ _ hφL heL).trans ?_
  exact mul_le_mul ((Real.sqrt_le_sqrt hL2).trans_eq (Real.sqrt_sq hC₀))
    (Real.sqrt_le_sqrt hPin) (Real.sqrt_nonneg _) hC₀

end
end SKSharp.UpperFlank
