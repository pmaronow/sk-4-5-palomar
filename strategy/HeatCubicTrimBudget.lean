module
public import HeatCubicIntegratedBudget

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree SKSharp.Moving
open SKSharp.Heat.Placement Cavity MarkedNames

variable {O : Type} {k : ℕ} (D : Trial)

set_option maxHeartbeats 1400000 in
theorem panelMovementBudget_rate (V : CompactTree (Name O)) (T : Fin k → CompactTree (Name O))
    (A : Labels) (hA : A.card=3) (σ τ : Times) (hτ : τ 1=1)
    (hAgree : ∀ i∈A,τ (V.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true))=
      σ (V.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)))
    {C b h : ℝ} (hC : 0≤C) (hb : 0≤b) (hh : 0≤h)
    {χ : Measure ℝ} (F : ℝ → ℝ)
    (hF : Majorant χ (fun x => |F x|)
      (panelMovementBudget D (V.retimeClocks τ) (fun j => (T j).retimeClocks σ) A C b h)) :
    (∫ x,|F x| ∂χ) ≤ 16*C*h*(b*frozenReplicaTotal D V A σ 1+
      Real.sqrt (frozenReplicaTotal D V A σ 1)*Real.sqrt (frozenReplicaTotal D V A σ 2)) :=
  (hF.bound (.of_forall fun _ => abs_nonneg _)).trans
    (panelMovementBudget_three D V T A hA σ τ hτ hAgree hC hb hh)

end
end SKSharp.Heat.Sites
