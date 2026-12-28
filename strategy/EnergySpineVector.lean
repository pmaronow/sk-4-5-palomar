module
public import EnergySpineFork
public import ShortThermalVectorFuture

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open SKSharp.Thermal

namespace SKSharp.Heat.CompactShape
noncomputable section

variable {X : Type}
variable (D : Trial)

mutual

  def trialTreeKernel (a : Level) :
      (T : CompactShape X) → clocks T → Kernel (VectorState D.N) (Outcome (Configuration D.N) T)
    | .leaf _, _ => cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) a
    | .fork P, q => trialForestKernel q.1 P q.2 ∘ₖ vectorTrialTransition D a q.1
  def trialForestKernel (a : Level) :
      (P : CompactForestShape X) → forestClocks P → Kernel (VectorState D.N) (ForestOutcome (Configuration D.N) P)
    | .nil, _ => Kernel.const _ (Measure.dirac ())
    | .cons T P, q => trialTreeKernel a T q.1 ×ₖ trialForestKernel a P q.2
end

mutual
  theorem trialTreeKernel_markov (a : Level) (T : CompactShape X) (q : clocks T) :
      IsMarkovKernel (trialTreeKernel D a T q) := by
    cases T with
    | leaf =>
      rw [trialTreeKernel]
      infer_instance
    | fork P =>
      let _ := trialForestKernel_markov q.1 P q.2
      let _ : IsMarkovKernel (vectorTrialTransition D a q.1) :=
        isMarkovKernel_independentNoiseKernel _ _
          (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) a q.1)
      rw [trialTreeKernel]
      infer_instance
  theorem trialForestKernel_markov (a : Level) (P : CompactForestShape X) (q : forestClocks P) :
      IsMarkovKernel (trialForestKernel D a P q) := by
    cases P with
    | nil => rw [trialForestKernel]; infer_instance
    | cons T P =>
      let _ := trialTreeKernel_markov a T q.1
      let _ := trialForestKernel_markov a P q.2
      rw [trialForestKernel]
      infer_instance
end

mutual
  theorem trialTreeKernel_completed (hρ : 0 < D.ρ) (a : Level) (T : CompactShape X) (q : clocks T)
      (h : clockOrdered a T q) :
      kernel (trialCompleted D hρ) D.profile.val a T q = (trialTreeKernel D a T q).comap
        (completedState D.β (oldTime D)) (completedState_measurable D.β (oldTime D)) := by
    have ht : oldTime D < 1 := by unfold oldTime; linarith
    cases T with
    | leaf A =>
      exact completed_endpoint_spin D.profile.val D.β (oldTime D) D.positiveBeta.ne' ht a
    | fork P =>
      change a ≤ q.1 ∧ forestClockOrdered q.1 P q.2 at h
      rw [kernel, trialTreeKernel, trialForestKernel_completed hρ q.1 P q.2 h.2]
      exact comap_comp_from_map _ _ _ _
        (completed_transition_map D.profile.val D.β (oldTime D) D.positiveBeta.ne' ht a q.1 h.1)
  theorem trialForestKernel_completed (hρ : 0 < D.ρ) (a : Level) (P : CompactForestShape X)
      (q : forestClocks P) (h : forestClockOrdered a P q) :
      forestKernel (trialCompleted D hρ) D.profile.val a P q = (trialForestKernel D a P q).comap
        (completedState D.β (oldTime D)) (completedState_measurable D.β (oldTime D)) := by
    cases P with
    | nil => rfl
    | cons T P =>
      change clockOrdered a T q.1 ∧ forestClockOrdered a P q.2 at h
      let _ := trialTreeKernel_markov D a T q.1
      let _ := trialForestKernel_markov D a P q.2
      rw [forestKernel, trialForestKernel, Kernel.comap_prod,
        trialTreeKernel_completed hρ a T q.1 h.1, trialForestKernel_completed hρ a P q.2 h.2]
end

def trialPathForest (a : Level) (P : CompactForestShape X) (q : forestClocks P) :
    Kernel (Sample D) (ForestOutcome (Configuration D.N) P) :=
  (trialForestKernel D a P q).comap (vectorTrialObservation D a ∘ Prod.fst)
    ((vectorTrialObservation_measurable D a).comp measurable_fst)

theorem trialPathForest_markov (a : Level) (P : CompactForestShape X) (q : forestClocks P) :
    IsMarkovKernel (trialPathForest D a P q) := by
  let _ := trialForestKernel_markov D a P q
  unfold trialPathForest
  infer_instance

theorem trialPathForest_completed (hρ : 0 < D.ρ) (a : Level) (P : CompactForestShape X)
    (q : forestClocks P) (h : forestClockOrdered a P q)
    (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
    forestKernel (trialCompleted D hρ) D.profile.val a P q (anisotropicNativeObservation (trialCompleted D hρ) D.profile.val a z.1) =
      trialPathForest D a P q (standardSKMarkedCompression z) := by
  rw [trialForestKernel_completed D hρ a P q h, trialPathForest, Kernel.comap_apply, Kernel.comap_apply]
  rw [trialCompletedState_path D hρ]
  rfl

end
end SKSharp.Heat.CompactShape
