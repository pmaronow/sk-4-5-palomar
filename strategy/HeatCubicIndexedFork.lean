module
public import HeatCubicForkChange
public import ShortThermalNamedStar

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

theorem forest_realize_indexed {k : ℕ} (T : Fin k → CompactShape X) (q : ∀ i,clocks (T i)) :
    realizeForest (indexedForestShape T) (indexedForestClocks T q)=indexedForest (fun i => CompactShape.realize (T i) (q i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [indexedForestShape,indexedForestClocks,realizeForest,indexedForest,ih]

set_option backward.isDefEq.respectTransparency false in

theorem trialIndexedForest_product {k : ℕ} (a : Level) (T : Fin k → CompactShape X)
    (q : ∀ i,clocks (T i)) (F : ∀ i,Outcome (Configuration D.N) (T i) → ℝ) (ω : Sample D) :
    (∫ z,∏ i,readForestIndices T F z i ∂trialPathForest D a (indexedForestShape T) (indexedForestClocks T q) ω) =
      ∏ i,armProjection D a (T i) (q i) (F i) ω := by
  induction k with
  | zero =>
    let _ := trialPathForest_markov D a (indexedForestShape T) (indexedForestClocks T q)
    simp only [Finset.univ_eq_empty,Finset.prod_empty,integral_const,probReal_univ,one_smul]
  | succ k ih =>
    let U := fun i : Fin k => T i.succ
    let V : ∀ i,clocks (U i) := fun i => q i.succ
    let G : ∀ i,Outcome (Configuration D.N) (U i) → ℝ := fun i => F i.succ
    let y := vectorTrialObservation D a ω.1
    let K := trialTreeKernel D a (T 0) (q 0)
    let L := trialForestKernel D a (indexedForestShape U) (indexedForestClocks U V)
    let _ : IsMarkovKernel K := trialTreeKernel_markov D a _ _
    let _ : IsMarkovKernel L := trialForestKernel_markov D a _ _
    rw [Fin.prod_univ_succ]
    have hR (z : ForestOutcome (Configuration D.N) (indexedForestShape T)) :
        (∏ i,readForestIndices T F z i)=F 0 z.1*∏ i,readForestIndices U G z.2 i := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hR]
    change (∫ z,F 0 z.1*∏ i,readForestIndices U G z.2 i ∂(K ×ₖ L) y)=_
    rw [Kernel.prod_apply,integral_prod_mul (μ := K y) (ν := L y) (F 0) (fun z => ∏ i,readForestIndices U G z i)]
    change armProjection D a (T 0) (q 0) (F 0) ω *
      (∫ z,∏ i,readForestIndices U G z i ∂trialPathForest D a (indexedForestShape U) (indexedForestClocks U V) ω)=_
    rw [ih U V G]

end
end SKSharp.Heat.Cubic
