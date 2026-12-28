module
public import SKUpper.Route.TaggedSingleChildLikelihood
public import SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildRank

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route

set_option backward.isDefEq.respectTransparency false

private theorem freeMeasure_atomless_of_varianceClock {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) (q : Level) :
    (freeMeasure D) {q} = 0 := by
  have mono := clock.2.2.2.2.1
  have h := mass.2.2.2.2.2.1 (varianceMap D q)
  change ((freeMeasure D).map (varianceMap D)) {varianceMap D q} = 0 at h
  rw [Measure.map_apply mono.monotone.measurable (measurableSet_singleton _)] at h
  have hp : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext r
    simp only [mem_preimage, mem_singleton_iff, mono.injective.eq_iff]
  rwa [hp] at h

theorem hasDerivAt_taggedChildIntegral {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (child : Fin (v+1)) (hc : child ≠ 0) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → Fin (v+1) → VectorBrownianSample 1) (offset : Ω → Fin (v+1) → ℝ)
    (σ : Ω → Fin k → Bool) (payoff : Ω → ℝ) (x C : ℝ) (hC : 0 ≤ C)
    (hoffset : ∀ z i, onAncestry T child i → offset z i = edgeField (responseScalarRow D)
      (varianceMap D (T.level (T.parent i))) (fun _ => offset z (T.parent i))
      (w z i) (varianceMap D (T.level i)) 0)
    (hm : Measurable payoff)
    (hlog : ∀ y, Measurable (fun z => taggedChildLogLikelihood D T child (w z) (offset z) (σ z) y))
    (hs : Measurable (fun z => taggedChildCenteredScore D T child (fun l => Paper.spinSign (σ z l))
      (taggedChildFieldRead D T (w z) (offset z) x)))
    (hb : ∀ y z, ‖taggedChildCenteredScore D T child (fun l => Paper.spinSign (σ z l))
      (taggedChildFieldRead D T (w z) (offset z) y)‖ ≤ C)
    (hi : Integrable (fun z => payoff z * Real.exp (taggedChildLogLikelihood D T child (w z) (offset z) (σ z) x)) μ)
    (ha : ∀ z, Integrable (fun a : TreeAddress v => if onAncestry T child a.1 then
      taggedChildFieldRead D T (w z) (offset z) x a else 0) (addressMeasure D T)) :
    HasDerivAt (fun y => ∫ z, payoff z * Real.exp (taggedChildLogLikelihood D T child (w z) (offset z) (σ z) y) ∂μ)
      (∫ z, payoff z * Real.exp (taggedChildLogLikelihood D T child (w z) (offset z) (σ z) x) *
        (taggedChildEndpointReadout D T child (fun l => Paper.spinSign (σ z l))
          (taggedChildFieldRead D T (w z) (offset z) x) -
          cdf D (T.level (T.parent child)) *
            taggedChildFieldRead D T (w z) (offset z) x (T.parent child,T.level (T.parent child))) ∂μ) x := by
  let L := fun y z => taggedChildLogLikelihood D T child (w z) (offset z) (σ z) y
  let S := fun y z => taggedChildCenteredScore D T child (fun l => Paper.spinSign (σ z l))
    (taggedChildFieldRead D T (w z) (offset z) y)
  have h := hasDerivAt_likelihoodIntegral μ L S payoff x C hC hm hlog hs hi
    (fun y z => taggedChildLogLikelihood_hasDerivAt D T clock mass child hc (w z) (offset z) (σ z) y (hoffset z)) hb
  have he (z : Ω) := (taggedChildEndpointReadout_sub_parent_eq_score D T child (fun l => Paper.spinSign (σ z l))
    (taggedChildFieldRead D T (w z) (offset z) x) (fun i _ => freeMeasure_atomless_of_varianceClock clock mass (T.level i))
    (ha z)).symm
  have e : (∫ z, payoff z * Real.exp (L x z) * S x z ∂μ) = _ :=
    integral_congr_ae (.of_forall fun z => congrArg (fun r => payoff z * Real.exp (L x z) * r) (he z))
  rwa [e] at h

theorem taggedChildPairSum_of_derivatives {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (q : Fin (v+1)) (hq : T.level q < 1) (ha : (freeMeasure D) {T.level q} = 0)
    (m x : ℝ) (e : Fin (v+1) → ℝ → ℝ) (f : Fin (v+1) → ℝ)
    (he : ∀ i ∈ taggedVertexChildren T q,
      HasDerivAt (e i) (f i - cdf D (T.level q) * m * e i x) x) :
    let C := taggedVertexChildren T q
    let c := cdf D (T.level q)
    let charge := vertexCharge D T q
    let e₀ := fun i => e i x
    let d := fun i => deriv (e i) x
    taggedChildPairSum C e₀ f f -
        2 * charge * m * (∑ i ∈ C, f i * ∏ j ∈ C.erase i, e₀ j) +
        (charge ^ 2 + c * charge) * m ^ 2 * (∏ i ∈ C, e₀ i) =
      taggedChildPairSum C e₀ d d := by
  dsimp only
  rw [taggedWeightedVertexCentering D T q hq ha]
  unfold taggedChildPairSum
  dsimp only
  apply Finset.sum_congr rfl
  intro i hi
  rw [(he i hi).deriv]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(he j (Finset.mem_of_mem_erase hj)).deriv]

end SKUpper.Route
