module
public import HeatCubicSide
public import HeatCubicEnergy

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

abbrev ForkChild (T : CompactTree X) := Outcome (Configuration D.N) (shapeOf T).1

abbrev threeBranches (A B C : CompactTree X) (R : CompactForest X) : CompactForest X :=
  .cons A (.cons B (.cons C R))

def forkThreePayoff (S : Spine X) (A B C : CompactTree X) (R : CompactForest X)
    (H : SideOutcome D.N S → ℝ)
    (F : SideOutcome D.N S → ForkChild D A → ℝ)
    (G : SideOutcome D.N S → ForkChild D B → ℝ)
    (K : SideOutcome D.N S → ForkChild D C → ℝ)
    (z : SideOutcome D.N S × ForkOutcome D.N (threeBranches A B C R)) : ℝ :=
  H z.1*(F z.1 z.2.1*(G z.1 z.2.2.1*K z.1 z.2.2.2.1))

abbrev compactArm (p : Level) (T : CompactTree X) (F : ForkChild D T → ℝ) : Sample D → ℝ :=
  armProjection D p (shapeOf T).1 (shapeOf T).2 F

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
theorem trialForest_three_product (p : Level) (A B C : CompactTree X) (R : CompactForest X)
    (F : ForkChild D A → ℝ) (G : ForkChild D B → ℝ) (K : ForkChild D C → ℝ) (ω : Sample D) :
    (∫ v, F v.1*(G v.2.1*K v.2.2.1) ∂trialPathForest D p (forestShapeOf (threeBranches A B C R)).1
      (forestShapeOf (threeBranches A B C R)).2 ω) =
      compactArm D p A F ω*(compactArm D p B G ω*compactArm D p C K ω) := by
  let x := vectorTrialObservation D p ω.1
  let KA := trialTreeKernel D p (shapeOf A).1 (shapeOf A).2
  let KB := trialTreeKernel D p (shapeOf B).1 (shapeOf B).2
  let KC := trialTreeKernel D p (shapeOf C).1 (shapeOf C).2
  let KR := trialForestKernel D p (forestShapeOf R).1 (forestShapeOf R).2
  let _ : IsMarkovKernel KA := trialTreeKernel_markov D p _ _
  let _ : IsMarkovKernel KB := trialTreeKernel_markov D p _ _
  let _ : IsMarkovKernel KC := trialTreeKernel_markov D p _ _
  let _ : IsMarkovKernel KR := trialForestKernel_markov D p _ _
  unfold trialPathForest
  rw [Kernel.comap_apply]
  change (∫ v,F v.1*(G v.2.1*K v.2.2.1) ∂(KA ×ₖ (KB ×ₖ (KC ×ₖ KR))) x)=_
  rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.prod_apply]
  have eA := integral_prod_mul (μ := KA x) (ν := (KB x).prod ((KC x).prod (KR x))) F
    (fun z => G z.1*K z.2.1)
  have eB := integral_prod_mul (μ := KB x) (ν := (KC x).prod (KR x)) G (fun z => K z.1)
  rw [eA,eB]
  rw [show (∫ z,K z.1 ∂(KC x).prod (KR x))=∫ z,K z ∂KC x from by
    simpa only [mul_one,integral_const,probReal_univ,one_smul] using
      integral_prod_mul (μ := KC x) (ν := KR x) K (fun _ => (1:ℝ))]
  rfl

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem trialFork_three_inner (S : Spine X) (p : Level) (A B C : CompactTree X) (R : CompactForest X)
    (H : SideOutcome D.N S → ℝ) (F : SideOutcome D.N S → ForkChild D A → ℝ)
    (G : SideOutcome D.N S → ForkChild D B → ℝ) (K : SideOutcome D.N S → ForkChild D C → ℝ) (ω : Sample D) :
    (∫ y,forkThreePayoff D S A B C R H F G K y ∂S.trialForkKernel D p (threeBranches A B C R) ω) =
      ∑ ζ,trialSideMass D S ζ ω*(H ζ*(compactArm D p A (F ζ) ω*(compactArm D p B (G ζ) ω*compactArm D p C (K ζ) ω))) := by
  let P := threeBranches A B C R
  let κ := S.trialSideKernel D
  let η := trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ : IsMarkovKernel κ := S.trialSideKernel_markov D
  let _ : IsMarkovKernel η := trialPathForest_markov D p _ _
  change (∫ y,forkThreePayoff D S A B C R H F G K y ∂(κ ×ₖ η) ω)=_
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  have hRead (ζ : SideOutcome D.N S) :
      (∫ z,forkThreePayoff D S A B C R H F G K (ζ,z) ∂η ω) =
        H ζ*(compactArm D p A (F ζ) ω*(compactArm D p B (G ζ) ω*compactArm D p C (K ζ) ω)) := by
    change (∫ z,H ζ*(F ζ z.1*(G ζ z.2.1*K ζ z.2.2.1)) ∂η ω)=_
    rw [integral_const_mul]
    exact congrArg (H ζ*·) (trialForest_three_product D p A B C R (F ζ) (G ζ) (K ζ) ω)
  rw [integral_congr_ae (.of_forall hRead),integral_fintype Integrable.of_finite]
  rfl

theorem trialFork_three_read (S : Spine X) (p : Level) (A B C : CompactTree X) (R : CompactForest X)
    (H : SideOutcome D.N S → ℝ) (F : SideOutcome D.N S → ForkChild D A → ℝ)
    (G : SideOutcome D.N S → ForkChild D B → ℝ) (K : SideOutcome D.N S → ForkChild D C → ℝ) :
    (∫ z,forkThreePayoff D S A B C R H F G K z.2
      ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p (threeBranches A B C R))) =
      ∫ ω,∑ ζ,trialSideMass D S ζ ω*(H ζ*(compactArm D p A (F ζ) ω*(compactArm D p B (G ζ) ω*compactArm D p C (K ζ) ω)))
        ∂physicalLaw D := by
  let P := threeBranches A B C R
  let f := forkThreePayoff D S A B C R H F G K
  let κ := S.trialForkKernel D p P
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf P).1
  let _ : IsMarkovKernel κ := S.trialForkKernel_markov D p P
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hf : Measurable f := measurable_of_finite _
  obtain ⟨E,hE⟩ := (finite_range (fun z => ‖f z‖)).bddAbove
  have hi : Integrable (fun z => f z.2) (physicalLaw D ⊗ₘ κ) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable E (.of_forall fun z => hE (mem_range_self z.2))
  change (∫ z,f z.2 ∂(physicalLaw D ⊗ₘ κ))=_
  rw [Measure.integral_compProd hi]
  exact integral_congr_ae (.of_forall (trialFork_three_inner D S p A B C R H F G K))

end
end SKSharp.Heat.Cubic
