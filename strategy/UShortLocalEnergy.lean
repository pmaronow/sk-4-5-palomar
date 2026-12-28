module
public import UWindowEnvelope
public import UWindowInnovation

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section
open SKSharp.Path

def localEnergyCoefficient (Q : ℝ) := Q * Flank.Chain.factor 4 Q * 8^4

set_option maxHeartbeats 1200000 in
theorem ChainCell.local_innovation {D : Trial} {ζ : Measure Level} {a b : Level} {W K F Q : ℝ}
    {d : Flank.Chain D W 4} (g : ChainCell d ζ a b (W/F) K)
    (hK : 1 ≤ K) (hF : 1 ≤ F) (hPrice : d.Prices 0 Q)
    {T : Type*} [MeasurableSpace T] (χ : Measure T) [IsFiniteMeasure χ]
    {t : T → Level} (ht : Measurable t) (hDom : χ.map t ≤ ENNReal.ofReal K • levelLength)
    (hSupp : ∀ᵐ z ∂χ, t z ∈ trimmedCore ζ (W/F)) :
    MomentBound (law D) 2 (collect χ t (innovation D)) (K*localEnergyCoefficient Q*W^4) := by
  have hW := d.active
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hCore : trimmedCore ζ (W/F) = Icc (d.l 0) (d.r 0) := by
    unfold trimmedCore
    rw [g.left,g.right,show trim (W/F) 0=W/F by simp [trim]]
  have hS : ∀ᵐ z ∂χ, t z ∈ Icc (d.l 1) (d.r 1) := by
    rw [hCore] at hSupp
    filter_upwards [hSupp] with z hz
    exact ⟨(g.leftNested 0).trans hz.1,hz.2.trans (g.right_gap (div_pos hW hF₀) hK₀ 0).le⟩
  have hDom' := length_dom_Ioc ht hDom hS
  obtain ⟨B,hB,hCost⟩ := hPrice.pay 0
  have hScaled := mul_le_mul_of_nonneg_left hCost (sq_nonneg W)
  rw [g.densityFree,g.densityLength,show trim (W/F) 0 = W/F by simp [trim]] at hScaled
  have hCost' : 320*K*F^2*B ≤ Q*W^3*d.sizeAt 2 2 := by
    convert hScaled using 1
    all_goals norm_num
    all_goals field_simp
    all_goals ring
  have hBprice : B ≤ Q*W^3*d.sizeAt 2 2 := by
    have hBig : 1 ≤ 320*K*F^2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hK) (one_le_pow₀ hF)
    exact (le_mul_of_one_le_left hB.nonneg hBig).trans hCost'
  have hClose : d.sizeAt 2 2 ≤ Flank.Chain.bound W 4 Q 2 := hPrice.close 2
  have hBfinal : B ≤ localEnergyCoefficient Q*W^4 :=
    hBprice.trans ((mul_le_mul_of_nonneg_left hClose (by positivity [hPrice.nonneg])).trans_eq (by
      unfold localEnergyCoefficient Flank.Chain.bound
      ring))
  have hInt := Energy.collectInnovation_moment D χ t ht _ _ (d.frame 1).ordered hK₀.le hDom' hB
  exact hInt.enlarge ((mul_le_mul_of_nonneg_left hBfinal hK₀.le).trans_eq (by ring))

theorem local_innovation_clock_price {A M W K B C : ℝ} (hM : 0 < M) (hW : 0 ≤ W)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hMW : M*W^3 ≤ B*A^4) :
    K*C*W^4 ≤ K*C*B*A^4*W/M := by
  apply (le_div_iff₀ hM).mpr
  exact (le_of_eq (by ring : K*C*W^4*M=(K*C*W)*(M*W^3))).trans
    ((mul_le_mul_of_nonneg_left hMW (by positivity)).trans_eq (by ring))

end
end SKSharp.UpperFlank
