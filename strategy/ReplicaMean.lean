module
public import QuantitativePaper.VectorConditionalReplicaMoments
public import QuantitativeFollowup.VectorMeanOverlap

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup
open scoped BigOperators

namespace SKSharp.TwoCopy
noncomputable section

private abbrev ReplicaSample (n : ℕ) :=
  VectorMarkedSample n × (Configuration n × Configuration n)

private theorem measurable_replicaOverlap (n : ℕ) :
    Measurable (fun z : ReplicaSample n => overlap n z.2.1 z.2.2) :=
  (measurable_of_finite (fun z : Configuration n × Configuration n => overlap n z.1 z.2)).comp
    measurable_snd

private theorem integrable_replicaOverlap {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap) :
    Integrable (fun z : ReplicaSample n => overlap n z.2.1 z.2.2)
      (vectorConditionalReplicaLaw μ β t a ht q) := by
  refine (integrable_const (1:ℝ)).mono' (measurable_replicaOverlap n).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_vectorOverlap_le_one hn z.2.1 z.2.2

theorem integral_replicaOverlap_eq_mean {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap) :
    (∫ z, overlap n z.2.1 z.2.2 ∂vectorConditionalReplicaLaw μ β t a ht.le q) =
      vectorMeanOverlap (n := n) μ β t a ht.le q := by
  let J := vectorMeasureSpinPathLaw (n := n) μ β t a ht.le
  let K := vectorConditionalTerminalSpinKernel (n := n) μ β t a ht.le q
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let f (i : Fin n) (ω : VectorDisorderBrownianSample n) :=
    (vectorMeasureSpinMean μ β t ht.le q ω i)^2
  have hJ : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability μ β t a ht.le
  have hi (i : Fin n) : Integrable (f i) P := by
    simpa only [f,pow_two] using integrable_vectorMeanOverlap_mul μ β t a ht.le q q i
  have hpush := measurePreserving_vectorMeasureSpinPathLaw_fst (n := n) μ β t a ht.le
  have hfi (i : Fin n) : Integrable (fun z : VectorMarkedSample n => f i z.1) J :=
    hpush.integrable_comp_of_integrable (hi i)
  have htrans (i : Fin n) : (∫ z : VectorMarkedSample n, f i z.1 ∂J) = ∫ ω, f i ω ∂P := by
    have hm : AEStronglyMeasurable (f i) (J.map Prod.fst) := by
      rw [show J.map Prod.fst = P from hpush.map_eq]
      exact (hi i).aestronglyMeasurable
    rw [← integral_map measurable_fst.aemeasurable hm, hpush.map_eq]
  have hsum : (∫ z : VectorMarkedSample n, (1/(n:ℝ))*∑ i, f i z.1 ∂J) =
      vectorMeanOverlap (n := n) μ β t a ht.le q := by
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hfi i)]
    simp_rw [htrans]
    unfold vectorMeanOverlap f P
    ring
  change (∫ z, overlap n z.2.1 z.2.2 ∂(J ⊗ₘ (K ×ₖ K))) = _
  rw [Measure.integral_compProd (integrable_replicaOverlap hn μ β t a ht.le q)]
  refine Eq.trans ?_ hsum
  apply integral_congr_ae
  have hfirst : ∀ᵐ z ∂J, ∀ i : Fin n,
      (∫ σ, Paper.spinSign (σ i) ∂K z) = vectorMeasureSpinMean μ β t ht.le q z.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment μ β t a hβ ht q i
  filter_upwards [hfirst] with z hz
  simp only [Kernel.prod_apply, integral_overlap_spin_product]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∫ σ, Paper.spinSign (σ i) ∂K z)^2 = f i z.1
  rw [hz]

theorem mean_le_cutoff_add_tail {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (q : Paper.Overlap) {u : ℝ} (hu : 0 ≤ u) :
    vectorMeanOverlap (n := n) μ β t a ht.le q ≤ u +
      (vectorConditionalReplicaLaw (n := n) μ β t a ht.le q).real
        {z | u ≤ overlap n z.2.1 z.2.2} := by
  let P := vectorConditionalReplicaLaw (n := n) μ β t a ht.le q
  let A := {z : ReplicaSample n | u ≤ overlap n z.2.1 z.2.2}
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_replicaOverlap n)
  have hconst : Integrable (fun _ : ReplicaSample n => u) P := integrable_const _
  have hind : Integrable (A.indicator (fun _ => (1:ℝ))) P := (integrable_const _).indicator hA
  have hR : Integrable (fun z : ReplicaSample n => overlap n z.2.1 z.2.2) P :=
    integrable_replicaOverlap hn μ β t a ht.le q
  rw [← integral_replicaOverlap_eq_mean hn μ β t a hβ ht q]
  change (∫ z, overlap n z.2.1 z.2.2 ∂P) ≤ u + P.real A
  have h := integral_mono hR (hconst.add hind)
    (fun z => show overlap n z.2.1 z.2.2 ≤ u + A.indicator (fun _ => 1) z from by
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]
        exact ((le_abs_self _).trans (abs_vectorOverlap_le_one hn z.2.1 z.2.2)).trans
          (by linarith)
      · rw [indicator_of_notMem hz, add_zero]
        exact (lt_of_not_ge hz).le)
  simp only [Pi.add_apply] at h
  rw [integral_add hconst hind, integral_const, probReal_univ, one_smul,
    integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h

end
end SKSharp.TwoCopy
