module
public import UShortPlantTriangle
public import UShortTriangleScale
public import UShortTrialRank

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem triangle_main_price_eq {M b s c : ℝ}
    (hM : 0 < M) (hb : 0 ≤ b) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    Real.sqrt (c*s^2/M)*Real.sqrt (64*b^2/M) = 8*b*Real.sqrt c*s/M := by
  rw [Real.sqrt_div (mul_nonneg hc (sq_nonneg s)),Real.sqrt_div (by positivity : 0 ≤ 64*b^2),
    Real.sqrt_mul hc,Real.sqrt_mul (by norm_num : 0 ≤ (64:ℝ)),
    Real.sqrt_sq hs,Real.sqrt_sq hb,show Real.sqrt 64 = 8 by rw [← Real.sqrt_sq (by norm_num : 0 ≤ (8:ℝ))]; norm_num,
    div_mul_div_comm]
  rw [Real.mul_self_sqrt hM.le]
  ring

set_option maxHeartbeats 1650000 in
theorem physical_triangle_scheduled {T : Type} [MeasurableSpace T]
    (D : Trial) (hD : MomentTrial D) (hzero : cdf D 0 = D.s)
    (hcont : ContinuousOn (cdf D) (Icc (0:ℝ) 1))
    (χ : Measure T) (η : Measure Level) [IsFiniteMeasure χ] [IsFiniteMeasure η]
    (hη : η ≤ freeMeasure D) {v : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ q ∂η, q ∈ pinCarrier D v) (hMass : η.real univ ≤ 2*v)
    {F : T → Sample D → ℝ} (hF : Measurable (Function.uncurry F))
    {U : ℝ} (hU : 0 ≤ U) (hF' : ∀ z p, |F z p| ≤ U)
    {w : Level → ℝ} (hw : Measurable w) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ q, |w q| ≤ B)
    {r A K : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hK : 0 ≤ K)
    (j m : ℕ) {t x : T → Level} (ht : Measurable t) (hx : Measurable x)
    (hχ : χ.map t ≤ ENNReal.ofReal K • freeMeasure D)
    (hSpan : ∀ᵐ z ∂χ, t z ≤ x z ∧ cdf D (x z)-cdf D (t z) ≤ upperTotalSpan r A j m)
    {c s C₀ D₀ : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hC₀ : 0 ≤ C₀)
    (hRow : ∀ᵐ z ∂χ, (∫ ω,(centeredListTest (physicalLaw D) F z ω)^2 ∂physicalLaw D) ≤ C₀^2)
    (hCol : (∫ q,∫ ω,(w q*rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ D₀)
    (hList : ∀ {I : Type} [Fintype I], ∀ ν : I → Measure T,
      (∀ i, IsFiniteMeasure (ν i)) → (∑ i,ν i) ≤ χ →
      ∀ a : I → T → ℝ, (∀ i, Measurable (a i)) → (∀ i z, |a i z| ≤ 1) →
        (∑ i,variance (fun p => ∫ z,a i z*F z p ∂(ν i)) (physicalLaw D)) ≤
          c*s^2/clockMass D.N D.β D.ρ) :
    let J := cutDepth (upperTotalSpan r A j m) (upperTriangleWidth r A j m)
    (∫ z,|∫ y in Ioo (t z) (x z),cutCovKernel (physicalLaw D)
        (centeredListTest (physicalLaw D) F) (fun q p => w q*rawPlanted D q p) (z,y) ∂η| ∂χ) ≤
      16*(J:ℝ)*B*Real.sqrt c*s/clockMass D.N D.β D.ρ+
        2*C₀*upperTriangleTerminal r A j m*Real.sqrt (2*K*χ.real univ*D₀) := by
  dsimp only
  let R := upperTotalSpan r A j m
  let J := cutDepth R (upperTriangleWidth r A j m)
  let M := clockMass D.N D.β D.ρ
  have hM := Energy.clockMass_pos D hD.2.2.1
  have hR := upperTotalSpan_pos hr (zero_lt_one.trans_le hA) j m
  have h := physical_ae_centered_triangle_price D hD hzero hcont χ η hη hv hCar hMass
    hF hU hF' hw hB hW hR hK ht hx hχ hSpan J hC₀ hRow hCol hList
  refine h.trans ?_
  rw [triangle_main_price_eq hM hB hs hc]
  have hTerm := upper_triangle_mesh_tail (K:=K) (d:=D₀) hr hA
    (show 0 ≤ χ.real univ from measureReal_nonneg) j m
  calc
    _ ≤ 2*((J:ℝ)*(8*B*Real.sqrt c*s/M)+
        C₀*(upperTriangleTerminal r A j m*Real.sqrt (2*K*χ.real univ*D₀))) := by
      rw [mul_assoc C₀]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTerm hC₀)) (by norm_num)
    _ = _ := by unfold M J R; ring

end
end SKSharp.UpperFlank
