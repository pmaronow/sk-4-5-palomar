module
public import UShortProductLipschitz
public import UShortProductEnergyPrice
public import UShortSquarePartition

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped NNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem normalizedProductBudget_sum_le {T I J : Type*} [MeasurableSpace T] [Fintype I] [Fintype J]
    (D : Trial) (χ : Measure T) [IsFiniteMeasure χ]
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i,η i) ≤ χ)
    (q : J → T → Level) (hq : ∀ j, Measurable (q j)) (W : ℝ) :
    (∑ i,normalizedProductBudget D (η i) q W) ≤ normalizedProductBudget D χ q W := by
  unfold normalizedProductBudget
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_add_distrib,Finset.sum_comm (f:=fun i k => weightedMixedMoment D (η i) (q j) (q k) W (2*Fintype.card J))]
  exact add_le_add (weighted_mixed_sum_le_of_dom D χ η hDom (hq j) (hq j) W 0)
    (Finset.sum_le_sum fun k _ => weighted_mixed_sum_le_of_dom D χ η hDom (hq j) (hq k) W (Fintype.card J))

theorem normalizedProductBudget_scale {T J : Type*} [MeasurableSpace T] [Fintype J]
    (D : Trial) (χ : Measure T) (q : J → T → Level) {W A M C₀ C₁ : ℝ}
    (hA : 1 ≤ A) (hM : 0 < M) (hC₀ : 0 ≤ C₀)
    (hZero : ∀ j,weightedMixedMoment D χ (q j) (q j) W 0 ≤ C₀/M)
    (hHigh : ∀ j k,weightedMixedMoment D χ (q j) (q k) W (2*Fintype.card J) ≤ C₁*A^6/M) :
    normalizedProductBudget D χ q W ≤
      (Fintype.card J:ℝ)*(C₀+(Fintype.card J:ℝ)*C₁)*A^6/M := by
  let p := (Fintype.card J:ℝ)
  unfold normalizedProductBudget
  calc
    _ ≤ ∑ j : J, (C₀/M + ∑ _k : J,C₁*A^6/M) :=
      Finset.sum_le_sum fun j _ => add_le_add (hZero j) (Finset.sum_le_sum fun k _ => hHigh j k)
    _ = p*(C₀/M + p*(C₁*A^6/M)) := by
      rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
    _ ≤ p*((C₀*A^6)/M + p*(C₁*A^6/M)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right hC₀ (one_le_pow₀ hA)) hM.le) le_rfl) (by unfold p; positivity)
    _ = _ := by unfold p; ring

set_option maxHeartbeats 1600000 in
theorem normalized_product_partition_variance {T I J : Type*} [MeasurableSpace T]
    [Fintype I] [Fintype J] [DecidableEq J] (D : Trial) (hD : MomentTrial D)
    (χ : Measure T) [IsFiniteMeasure χ] (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)]
    (hDom : (∑ i,η i) ≤ χ) (q : J → T → Level)
    (hq : ∀ j, Measurable (q j)) (hQ : ∀ j, χ.map (q j) ≤ freeMeasure D)
    {φ : J → ℝ → ℝ} {b : J → ℝ≥0} (hφ : ∀ j, LipschitzWith (b j) (φ j))
    {B : J → ℝ} (hB : ∀ j x, |φ j x| ≤ B j)
    {W H : ℝ} (hW : 0 < W)
    (hb : ∀ j, (b j:ℝ) ≤ 1/H) (hφB : ∀ j x, |x| ≤ 4 → |φ j x| ≤ 1+|x/W|)
    {w : I → T → ℝ} (hw : ∀ i, Measurable (w i)) (hWgt : ∀ i z, |w i z| ≤ 1) :
    (∑ i,variance (fun p => ∫ z,markedProductTest D q (w i) φ (rawPlanted D) (z,p) ∂η i)
      (physicalLaw D)) ≤
        ((4*(Fintype.card J:ℝ))*(H⁻¹)^2*(2:ℝ)^(2*Fintype.card J))*
          normalizedProductBudget D χ q W := by
  let p := (Fintype.card J:ℝ)
  let C := (H⁻¹)^2*(2:ℝ)^(2*Fintype.card J)
  have hC : 0 ≤ 4*p*C := by unfold C p; positivity
  have hSmall (i : I) : η i ≤ χ := (Measure.le_sum η i).trans (Measure.sum_fintype η ▸ hDom)
  have hν (i : I) (j : J) : (η i).map (q j) ≤ freeMeasure D :=
    (Measure.map_mono (hSmall i) (hq j)).trans (hQ j)
  have hEach (i : I) :
      variance (fun sample => ∫ z,markedProductTest D q (w i) φ (rawPlanted D) (z,sample) ∂η i)
        (physicalLaw D) ≤ 4*p*C*normalizedProductBudget D (η i) q W := by
    have hV := physical_product_variance_lipschitz D hD.1 hD.2.2.1 (η i) q hq (hν i)
      (hw i) (hWgt i) hφ hB
    rw [integral_const_mul] at hV
    have hBnd := normalized_product_energy_price D (η i) q hq hW (fun j => (hφ j).continuous.measurable)
      hφB (fun j => ⟨NNReal.coe_nonneg _,hb j⟩)
    exact hV.trans ((mul_le_mul_of_nonneg_left hBnd (by positivity : (0:ℝ) ≤ 4*(Fintype.card J:ℝ))).trans_eq (by
      unfold p C
      ring))
  rw [show 4*(Fintype.card J:ℝ)*(H⁻¹)^2*(2:ℝ)^(2*Fintype.card J) = 4*p*C by
    unfold p C
    ring]
  refine (Finset.sum_le_sum (fun i _ => hEach i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (normalizedProductBudget_sum_le D χ η hDom q hq W) hC

end
end SKSharp.UpperFlank
