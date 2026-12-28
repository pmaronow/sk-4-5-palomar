module
public import SitesKernels

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

mutual
  def act : (t : CompactShape X) → Outcome (Configuration n) t → Outcome (Configuration n) t
    | .leaf _, σ => siteSpinPermutation π σ
    | .fork ts, z => actForest ts z

  def actForest : (ts : CompactForestShape X) → ForestOutcome (Configuration n) ts →
      ForestOutcome (Configuration n) ts
    | .nil, z => z
    | .cons t ts, z => (act t z.1,actForest ts z.2)
end

lemma act_meas (t : CompactShape X) : Measurable (act π t) := by
  let _ : MeasurableSingletonClass (Outcome (Configuration n) t) := outcomeSingleton t
  exact measurable_of_finite _
lemma actForest_meas (ts : CompactForestShape X) : Measurable (actForest π ts) := by
  let _ : MeasurableSingletonClass (ForestOutcome (Configuration n) ts) := forestOutcomeSingleton ts
  exact measurable_of_finite _

variable (D : Trial)

mutual
  theorem tree_map (π : Equiv.Perm (Fin D.N)) (a : Level) (t : CompactShape X) (q : clocks t)
      (h : clockOrdered a t q) :
      (trialTreeKernel D a t q).map (act π t) =
        (trialTreeKernel D a t q).comap (state π) (state_meas π) := by
    cases t with
    | leaf A => exact terminal_map π D.profile.val D.β (oldTime D) (oldTimeBound D) a
    | fork ts =>
      change a ≤ q.1 ∧ forestClockOrdered q.1 ts q.2 at h
      change ((trialForestKernel D q.1 ts q.2) ∘ₖ vectorTrialTransition D a q.1).map (actForest π ts) =
        ((trialForestKernel D q.1 ts q.2) ∘ₖ vectorTrialTransition D a q.1).comap _ _
      rw [Kernel.map_comp,forest_map π q.1 ts q.2 h.2]
      exact comap_comp_from_map _ _ _ _
        (step_map π D.profile.val D.β (oldTime D) (oldTimeBound D) h.1)

  theorem forest_map (π : Equiv.Perm (Fin D.N)) (a : Level) (ts : CompactForestShape X)
      (q : forestClocks ts) (h : forestClockOrdered a ts q) :
      (trialForestKernel D a ts q).map (actForest π ts) =
        (trialForestKernel D a ts q).comap (state π) (state_meas π) := by
    cases ts with
    | nil =>
      change (Kernel.const (VectorState D.N) (Measure.dirac ())).map id = _
      rw [Kernel.map_id]
      rfl
    | cons t ts =>
      change clockOrdered a t q.1 ∧ forestClockOrdered a ts q.2 at h
      let _ := trialTreeKernel_markov D a t q.1
      let _ := trialForestKernel_markov D a ts q.2
      change ((trialTreeKernel D a t q.1) ×ₖ (trialForestKernel D a ts q.2)).map
          (Prod.map (act π t) (actForest π ts)) = _
      rw [← Kernel.map_prod_map _ _ (act_meas π t) (actForest_meas π ts),
        tree_map π a t q.1 h.1,forest_map π a ts q.2 h.2,trialForestKernel,Kernel.comap_prod]
end

lemma comap_apply {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (K : Kernel B E) {f : A → B} (hf : Measurable f) (μ : Measure A) :
    (K.comap f hf) ∘ₘ μ = K ∘ₘ (μ.map f) := by
  ext s hs
  rw [Measure.bind_apply hs (K.comap f hf).aemeasurable,Measure.bind_apply hs K.aemeasurable,
    lintegral_map (K.measurable_coe hs) hf]
  rfl

end
end SKSharp.Heat.Sites
