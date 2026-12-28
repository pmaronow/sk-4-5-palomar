module
public import EnergySpineTrial

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.CompactShape

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}
variable (D : Trial)

theorem trialFork_factor_integral (S : Spine X) (p : Level) (P : CompactForest X)
    {F : Sample D × SideOutcome D.N S → ℝ} {G : Sample D × ForkOutcome D.N P → ℝ}
    (hF : Measurable F) (hG : Measurable G) {A B : ℝ}
    (hA : ∀ z, ‖F z‖ ≤ A) (hB : ∀ z, ‖G z‖ ≤ B) :
    (∫ y, F (y.1,y.2.1) * G (y.1,y.2.2) ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p P)) =
      ∫ ω, (∫ y, F (ω,y) ∂S.trialSideKernel D ω) *
        (∫ z, G (ω,z) ∂trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2 ω)
          ∂physicalLaw D := by
  let _ := S.trialSideKernel_markov D
  let _ := trialPathForest_markov D p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := S.trialForkKernel_markov D p P
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let K := S.trialForkKernel D p P
  let H := fun y : Sample D × (SideOutcome D.N S × ForkOutcome D.N P) =>
    F (y.1,y.2.1) * G (y.1,y.2.2)
  have hH : Measurable H :=
    (hF.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hG.comp (measurable_fst.prodMk measurable_snd.snd))
  have hi : Integrable H (physicalLaw D ⊗ₘ S.trialForkKernel D p P) := by
    refine Integrable.of_bound hH.aestronglyMeasurable (A*B) (.of_forall fun y => ?_)
    dsimp only [H]
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA (y.1,y.2.1)))
  rw [show (∫ y, H y ∂(physicalLaw D ⊗ₘ K)) =
    ∫ ω, ∫ y, H (ω,y) ∂K ω ∂physicalLaw D from Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ y, F (ω,y.1) * G (ω,y.2) ∂S.trialForkKernel D p P ω) = _
  rw [trialForkKernel, Kernel.prod_apply]
  exact integral_prod_mul (F ∘ Prod.mk ω) (G ∘ Prod.mk ω)

end
end SKSharp.Heat.Spine
