module
public import UOrderedRectanglePin

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem covariance_square_sum {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} (s : Finset ι) (F G : ι → Ω → ℝ)
    (hF : ∀ i ∈ s, MemLp (F i) 2 P) (hG : ∀ i ∈ s, MemLp (G i) 2 P)
    {R S : ℝ} (hR : (∑ i ∈ s, ∫ z, (F i z)^2 ∂P) ≤ R)
    (hS : (∑ i ∈ s, ∫ z, (G i z)^2 ∂P) ≤ S) :
    (∑ i ∈ s, |∫ z, F i z*G i z ∂P|) ≤ Real.sqrt R*Real.sqrt S := by
  let f (i : ι) := ∫ z,(F i z)^2 ∂P
  let g (i : ι) := ∫ z,(G i z)^2 ∂P
  have hf (i : ι) : 0 ≤ f i := integral_nonneg fun _ => sq_nonneg _
  have hg (i : ι) : 0 ≤ g i := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ ∑ i ∈ s, Real.sqrt (f i)*Real.sqrt (g i) := Finset.sum_le_sum fun i hi =>
      SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.cs_bound P _ _ (hF i hi) (hG i hi)
    _ ≤ Real.sqrt (∑ i ∈ s,f i)*Real.sqrt (∑ i ∈ s,g i) := Real.sum_sqrt_mul_sqrt_le s hf hg
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hR) (Real.sqrt_le_sqrt hS) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem planted_partition_square (D : Trial) (hD : MomentTrial D) {ι : Type*} (s : Finset ι)
    {v W m : ℝ} (hv : 0 < v) (hW : 0 ≤ W) (η : ι → Measure Level)
    (hη : ∀ i ∈ s, η i ≤ freeMeasure D) (hCar : ∀ i ∈ s, ∀ᵐ q ∂η i, q ∈ pinCarrier D v)
    (hMass : (∑ i ∈ s, (η i).real univ) ≤ m)
    (w : ι → Level → ℝ) (hw : ∀ i ∈ s, Measurable (w i)) (hB : ∀ i ∈ s, ∀ q, |w i q| ≤ W) :
    (∑ i ∈ s, ∫ z,(∫ q,w i q*rawPlanted D q z ∂η i)^2 ∂physicalLaw D) ≤
      (16/(clockMass D.N D.β D.ρ*v))*(W^2*m) := by
  let C := 16/(clockMass D.N D.β D.ρ*v)
  have hClock := Energy.clockMass_pos D hD.2.2.1
  have hC : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ i ∈ s,C*(W^2*(η i).real univ) := Finset.sum_le_sum fun i hi =>
      planted_submeasure_pin D hD hv hW (hη i hi) (hCar i hi) (hw i hi) (hB i hi)
    _ = C*(W^2*(∑ i ∈ s,(η i).real univ)) := by rw [Finset.mul_sum]; simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass (sq_nonneg W)) hC

end
end SKSharp.UpperFlank
