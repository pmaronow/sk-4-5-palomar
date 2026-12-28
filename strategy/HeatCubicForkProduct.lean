module
public import HeatCubicArmNames

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {X : Type} (D : Trial) {k : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem trialForkChildren_product (p : Level) (T : Fin k → CompactTree X)
    (F : ∀ i,ForkChild D (T i) → ℝ) (ω : Sample D) :
    (∫ z,∏ i,F i (forkChildOutcome D T z i) ∂trialPathForest D p (forestShapeOf (indexedForest T)).1
      (forestShapeOf (indexedForest T)).2 ω) =
      ∏ i,compactArm D p (T i) (F i) ω := by
  induction k with
  | zero =>
    let _ := trialPathForest_markov D p (forestShapeOf (indexedForest T)).1 (forestShapeOf (indexedForest T)).2
    simp only [Finset.univ_eq_empty,Finset.prod_empty,integral_const,probReal_univ,one_smul]
  | succ k ih =>
    let U := fun i : Fin k => T i.succ
    let G : ∀ i,ForkChild D (U i) → ℝ := fun i => F i.succ
    let y := vectorTrialObservation D p ω.1
    let K := trialTreeKernel D p (shapeOf (T 0)).1 (shapeOf (T 0)).2
    let L := trialForestKernel D p (forestShapeOf (indexedForest U)).1 (forestShapeOf (indexedForest U)).2
    let _ : IsMarkovKernel K := trialTreeKernel_markov D p _ _
    let _ : IsMarkovKernel L := trialForestKernel_markov D p _ _
    rw [Fin.prod_univ_succ]
    have hF (z : ForkOutcome D.N (indexedForest T)) :
        (∏ i,F i (forkChildOutcome D T z i))=F 0 z.1*∏ i,G i (forkChildOutcome D U z.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hF]
    change (∫ z,F 0 z.1*∏ i,G i (forkChildOutcome D U z.2 i) ∂(K ×ₖ L) y)=_
    rw [Kernel.prod_apply,integral_prod_mul (μ := K y) (ν := L y) (F 0) (fun z => ∏ i,G i (forkChildOutcome D U z i))]
    change compactArm D p (T 0) (F 0) ω*
      (∫ z,∏ i,G i (forkChildOutcome D U z i) ∂trialPathForest D p (forestShapeOf (indexedForest U)).1
        (forestShapeOf (indexedForest U)).2 ω)=_
    rw [ih U G]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem trialFork_indexed_read (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (H : SideOutcome D.N S → ℝ) (F : ∀ i,SideOutcome D.N S → ForkChild D (T i) → ℝ) :
    (∫ z,H z.2.1*(∏ i,F i z.2.1 (forkChildOutcome D T z.2.2 i))
      ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p (indexedForest T))) =
      ∫ ω,∑ ζ,trialSideMass D S ζ ω*(H ζ*∏ i,compactArm D p (T i) (F i ζ) ω) ∂physicalLaw D := by
  let P := indexedForest T
  let κ := S.trialSideKernel D
  let η := trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2
  let K := S.trialForkKernel D p P
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ : IsMarkovKernel K := S.trialForkKernel_markov D p P
  let _ : IsMarkovKernel κ := S.trialSideKernel_markov D
  let _ : IsMarkovKernel η := trialPathForest_markov D p _ _
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let f (z : SideOutcome D.N S × ForkOutcome D.N P) :=
    H z.1*(∏ i,F i z.1 (forkChildOutcome D T z.2 i))
  obtain ⟨B,hB⟩ := (finite_range (fun z => ‖f z‖)).bddAbove
  have hi : Integrable (fun z => f z.2) (physicalLaw D ⊗ₘ K) :=
    Integrable.of_bound ((measurable_of_finite f).comp measurable_snd).aestronglyMeasurable B
      (.of_forall fun z => hB (mem_range_self z.2))
  change (∫ z,f z.2 ∂(physicalLaw D ⊗ₘ K))=_
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ z,f z ∂(κ ×ₖ η) ω)=_
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  have h (ζ : SideOutcome D.N S) : (∫ y,f (ζ,y) ∂η ω)=H ζ*(∏ i,compactArm D p (T i) (F i ζ) ω) := by
    change (∫ y,H ζ*(∏ i,F i ζ (forkChildOutcome D T y i)) ∂η ω)=_
    rw [integral_const_mul]
    exact congrArg (H ζ*·) (trialForkChildren_product D p T (fun i => F i ζ) ω)
  rw [integral_congr_ae (.of_forall h),integral_fintype Integrable.of_finite]
  rfl

end
end SKSharp.Heat.Cubic
