module
public import EnergyThermalOrderedCommon

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false

def orderedClockEnvelope (D : Trial) (v ε : ℝ) (p q u : Level) : ℝ :=
  weight v p*((u:ℝ)-(p:ℝ)+ε)*|residualCovariance D p q u|

theorem orderedCommon_integrable_le_of_span (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hφ : Monotone (varianceMap D)) {v ε : ℝ} (hβ : thermalBeta D ≠ 0) (hv : 0 < v)
    (hε : 0 ≤ ε) (hSpan : ∀ p u : Level, p ≤ u →
      (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+ε)) :
    let ν := freeMeasure D
    let K := 16*(thermalBeta D)^2
    let C := orderedCommon D (thermalBeta D) v
    (∀ q ∈ cutoffBand v, IntegrableOn (fun p => ∫ u in Ioi q, C p q u ∂ν) (Iio q) ν) ∧
    IntegrableOn (fun q => ∫ p in Iio q, ∫ u in Ioi q, C p q u ∂ν ∂ν) (cutoffBand v) ν ∧
    (∫ q in cutoffBand v, ∫ p in Iio q, ∫ u in Ioi q, C p q u ∂ν ∂ν ∂ν) ≤
      K*(∫ q in cutoffBand v, ∫ u in Ioi q, ∫ p in Iio q, orderedClockEnvelope D v ε p q u ∂ν ∂ν ∂ν) := by
  intro ν K C
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun q p u : Level => C p q u
  let G := fun q p u : Level => K*orderedClockEnvelope D v ε p q u
  let b := K*(((1/v^2)*(1+ε))*4)
  have hK : 0 ≤ K := by unfold K; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hS : Measurable (fun z : (Level × Level) × Level => ((z.1.2,z.1.1),z.2)) :=
    (measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd
  have hW : Measurable (fun z : (Level × Level) × Level => weight v z.1.1) :=
    (thermalWeight_continuous hv).measurable.comp measurable_fst.fst
  have hL := residualCovariance_leftProduct_measurable D hN ht
  have hF : Measurable (fun z : (Level × Level) × Level => F z.1.1 z.1.2 z.2) := by
    have hC := thermalC_measurable D (thermalBeta D) hβ hφ
    have hE := thermalE_measurable D (thermalBeta D) hβ hφ
    have hB : Measurable (fun z : (Level × Level) × Level => -(weight v z.1.1)*
        ((thermalC D (thermalBeta D) z.1.1 z.1.2 z.2+thermalE D (thermalBeta D) z.1.1 z.1.2 z.2)*
          residualCovariance D z.1.1 z.1.2 z.2)) := hW.neg.mul ((hC.add hE).mul hL)
    have hM := hB.comp hS
    unfold F C orderedCommon
    exact hM
  have hG : Measurable (fun z : (Level × Level) × Level => G z.1.1 z.1.2 z.2) := by
    have hτ : Measurable (fun z : (Level × Level) × Level => (z.2:ℝ)-(z.1.1:ℝ)+ε) :=
      ((measurable_subtype_coe.comp measurable_snd).sub (measurable_subtype_coe.comp measurable_fst.fst)).add_const ε
    have hB : Measurable (fun z : (Level × Level) × Level => K*(weight v z.1.1*((z.2:ℝ)-(z.1.1:ℝ)+ε)*
        |residualCovariance D z.1.1 z.1.2 z.2|)) := ((hW.mul hτ).mul hL.abs).const_mul K
    have hM := hB.comp hS
    unfold G orderedClockEnvelope
    exact hM
  have hGF (q p : Level) (hp : p < q) (u : Level) (hu : q < u) : |F q p u| ≤ G q p u := by
    have hC := (cutoff_clock_prices D hφ hβ (K:=4) (ε:=ε) hSpan).2 p q u hp.le hu.le
    have hCC : |thermalC D (thermalBeta D) p q u+thermalE D (thermalBeta D) p q u| ≤ K*((u:ℝ)-(p:ℝ)+ε) :=
      hC.trans_eq (by unfold K; ring)
    change |-(weight v p)*((thermalC D (thermalBeta D) p q u+thermalE D (thermalBeta D) p q u)*
      residualCovariance D p q u)| ≤ _
    rw [abs_mul,abs_neg,abs_of_nonneg (thermalWeight_bound hv p).1,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCC (abs_nonneg _))
      (thermalWeight_bound hv p).1).trans_eq (by unfold G orderedClockEnvelope; ring)
  have hGB (q p : Level) (hp : p < q) (u : Level) (hu : q < u) : |G q p u| ≤ b := by
    have hD : 0 ≤ (u:ℝ)-(p:ℝ)+ε := add_nonneg (sub_nonneg.mpr (hp.trans hu).le) hε
    have hD' : (u:ℝ)-(p:ℝ)+ε ≤ 1+ε := add_le_add ((sub_le_self _ p.property.1).trans u.property.2) le_rfl
    unfold G orderedClockEnvelope
    rw [abs_of_nonneg (mul_nonneg hK (mul_nonneg (mul_nonneg (thermalWeight_bound hv p).1 hD) (abs_nonneg _)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (thermalWeight_bound hv p).2 hD' hD (by positivity)) (residualCovariance_abs_bound D p q u) (abs_nonneg _) (by positivity)) hK
  have hFB (q : Level) (_ : q ∈ cutoffBand v) (p : Level) (hp : p < q) (u : Level) (hu : q < u) : |F q p u| ≤ b :=
    (hGF q p hp u hu).trans ((le_abs_self _).trans (hGB q p hp u hu))
  have hh := ordered_three_integrable (ν:=ν) (f:=F) (cutoffBand_measurable v) hF hb hFB
  refine ⟨hh.1,hh.2,?_⟩
  have he := ordered_three_integral_le (ν:=ν) (f:=F) (g:=G) (cutoffBand_measurable v) hF hG hb hb hFB
    (fun q _ => hGB q) (fun q _ p hp u hu => (le_abs_self _).trans (hGF q p hp u hu))
  unfold G at he
  simpa only [integral_const_mul] using he

end
end SKSharp.Thermal
