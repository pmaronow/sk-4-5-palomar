module
public import SplitTail
public import QuantitativePaper.VectorConditionalReplicaLaw

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper Set
open scoped Classical

namespace SKSharp.TwoCopy
noncomputable section

theorem conditionalKernel_mass {n : ℕ} (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (σ : Configuration n) :
    ∀ᵐ z ∂vectorMeasureSpinPathLaw μ β t a ht,
      (vectorConditionalTerminalSpinKernel μ β t a ht q z).real {σ} =
        posterior μ β t a ht q σ z.1 := by
  let f (ζ : Configuration n) := if ζ = σ then (1:ℝ) else 0
  let K := vectorConditionalTerminalSpinKernel (n := n) μ β t a ht q
  have h := (vectorConditionalTerminalSpinKernel_condExp μ β t a ht q f).symm.trans
    (vectorMeasureSpinPathLaw_terminal_observable_condExp μ β t a ht q f)
  have hE (z : VectorMarkedSample n) : (∫ ζ, f ζ ∂K z) = (K z).real {σ} := by
    simpa only [Set.indicator,Set.mem_singleton_iff,Pi.one_apply,f] using
      (integral_indicator_one (μ := K z) (measurableSet_singleton σ))
  filter_upwards [h] with z hz
  exact (hE z).symm.trans hz

theorem replicaTail_eq (n : ℕ) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (q : Paper.Overlap) (u : ℝ) :
    (vectorConditionalReplicaLaw (n := n) μ β t a ht q).real
      {z | u ≤ QuantitativePaper.overlap n z.2.1 z.2.2} =
      ∫ ω, splitMass μ β t a ht q u ω ∂vectorMeasureDisorderTilt (n := n) μ β t a := by
  let J := vectorMeasureSpinPathLaw (n := n) μ β t a ht
  let K := vectorConditionalTerminalSpinKernel (n := n) μ β t a ht q
  let : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability μ β t a ht
  let P := vectorConditionalReplicaLaw (n := n) μ β t a ht q
  let E : Set (VectorMarkedSample n × (Configuration n × Configuration n)) :=
    {z | u ≤ QuantitativePaper.overlap n z.2.1 z.2.2}
  let F (p : Configuration n × Configuration n) :=
    if u ≤ QuantitativePaper.overlap n p.1 p.2 then (1:ℝ) else 0
  have hE : MeasurableSet E :=
    (Set.toFinite {p : Configuration n × Configuration n |
      u ≤ QuantitativePaper.overlap n p.1 p.2}).measurableSet.preimage measurable_snd
  have hF : Measurable F := measurable_of_finite F
  have hbound (z : VectorMarkedSample n × (Configuration n × Configuration n)) :
      ‖F z.2‖ ≤ 1 := by
    unfold F
    split <;> norm_num
  have hI : Integrable (fun z => F z.2) P :=
    (integrable_const (1:ℝ)).mono' (hF.comp measurable_snd).aestronglyMeasurable (.of_forall hbound)
  have heq : P.real E = ∫ z, F z.2 ∂P := by
    rw [← integral_indicator_one hE]
    apply integral_congr_ae
    exact .of_forall fun z => by simp only [E,F,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply]
  have hprod (z : VectorMarkedSample n) :
      (∫ p, F p ∂(K z).prod (K z)) =
        ∑ σ, ∑ τ, if u ≤ QuantitativePaper.overlap n σ τ then
          (K z).real {σ} * (K z).real {τ} else 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul]
    unfold F
    split <;> simp_all
  have hK := ae_all_iff.mpr (fun σ : Configuration n => conditionalKernel_mass μ β t a ht q σ)
  calc
    _ = ∫ z, F z.2 ∂P := heq
    _ = ∫ z, (∫ p, F p ∂(K z).prod (K z)) ∂J := by
      change (∫ z, F z.2 ∂(J ⊗ₘ (K ×ₖ K))) = _
      rw [Measure.integral_compProd hI]
      simp only [Kernel.prod_apply, K, J]
    _ = ∫ z, splitMass μ β t a ht q u z.1 ∂J := by
      apply integral_congr_ae
      filter_upwards [hK] with z hz
      change ∀ σ, (K z).real {σ} = posterior μ β t a ht q σ z.1 at hz
      rw [hprod]
      simp only [hz,splitMass]
      rfl
    _ = _ := by
      have hm := (measurePreserving_vectorMeasureSpinPathLaw_fst
        (n := n) μ β t a ht).map_eq
      have hf := (splitMass_integrable n μ β t a ht q u).aestronglyMeasurable
      rw [← hm] at hf ⊢
      exact (integral_map measurable_fst.aemeasurable hf).symm

end
end SKSharp.TwoCopy
