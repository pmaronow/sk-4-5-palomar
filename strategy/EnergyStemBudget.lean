module
public import EnergyStemPrice
public import SitesArm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem stemBudget_of_majorant (D : Trial) (p q : Level) (w : ℝ) (j : ℕ) {B : ℝ}
    (h : ∃ C : Level → ℝ, Integrable C (freeMeasure D) ∧ (∀ z, 0 ≤ C z) ∧
      (∀ z < p, ∀ U : Option Level, (∀ u ∈ U, p ≤ u) → |stemMean D z (min p q) q p U w j| ≤ C z) ∧
      (∫ z in Iio p, C z ∂freeMeasure D) ≤ B) : StemBudget D p q w j B := by
  obtain ⟨C,hi,h₀,hC,hB⟩ := h
  refine ⟨C,hi.integrableOn,?_,?_⟩
  · exact (setIntegral_mono_set hi.integrableOn (.of_forall h₀) (.of_forall fun z hz => hz.2)).trans hB
  · intro U hU
    filter_upwards [ae_restrict_mem (μ:=freeMeasure D) (measurableSet_Ioo : MeasurableSet (Ioo 0 p))] with z hz
    exact hC z hz.2 U hU

end
end SKSharp.Energy
