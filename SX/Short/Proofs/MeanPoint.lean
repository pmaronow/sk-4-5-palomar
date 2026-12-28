module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open Heat Heat.Sites Heat.Placement Heat.Spine Thermal

private theorem level_mem_Ioo {q : Level} (hq : q ∈ physicalInterior) :
    q ∈ Ioo (0:Level) 1 := by
  obtain ⟨h0, h1⟩ := hq
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

private theorem chart_mem_domain (D : Trial) (rel : Level → Level → Prop) (p : Level)
    (hp : p ∈ physicalInterior ∩ freeSupport D) :
    SKSharp.Mean.chart p ∈ jointDomain D 0 rel := by
  unfold jointDomain
  simp only [Set.mem_ofPred_eq, List.ofFn_zero, List.nil_append]
  refine ⟨List.pairwise_singleton _ _, ?_⟩
  intro q hq
  rw [List.mem_singleton] at hq
  rw [hq]
  exact ⟨level_mem_Ioo hp.1, hp.2⟩

public theorem MeanPoint : SKSharp.Mean.PointStatement := by
  intro hS s n x f p hp
  have hm0 := f.hm
  have hN : 2 ≤ x.D.N := by
    rw [f.size]
    omega
  have hn : 0 < x.D.N := by omega
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hpD : p ∈ physicalInterior ∩ freeSupport x.D := hp
  have hdL : SKSharp.Mean.chart p ∈ jointDomain x.D 0 (· < ·) :=
    chart_mem_domain x.D _ p hpD
  have hdE : SKSharp.Mean.chart p ∈ jointDomain x.D 0 (· ≤ ·) :=
    chart_mem_domain x.D _ p hpD
  obtain ⟨_, hY, hX⟩ := hS x.D f.ht hN f.hc hmass 0 (SKSharp.Mean.chart p) hdE
    (fun _ => 1) (fun _ _ _ => rfl)

  have hOne : ∀ ω, jointSideAverage x.D (SKSharp.Mean.chart p) (fun _ => 1) ω = 1 := by
    intro ω
    have hM := (comb (jointPast (fun _ : Fin 0 => p))).trialSideKernel_markov x.D
    have hP : IsProbabilityMeasure
        ((comb (jointPast (fun _ : Fin 0 => p))).trialSideKernel x.D ω) :=
      hM.isProbabilityMeasure ω
    unfold jointSideAverage
    simp only []
    rw [integral_const, probReal_univ, one_smul]

  have hYone : jointExpect x.D f.ht.1 (jointTree (SKSharp.Mean.chart p)) (fun _ => 1) = 1 := by
    have : IsProbabilityMeasure (physicalLaw x.D) :=
      QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := x.D.N) x.D.profile.val
        x.D.β (oldTime x.D) x.D.s (oldTimeBound x.D)
    rw [hY]
    simp only [hOne, integral_const, probReal_univ, one_smul]

  have hcent : ∫ ω : SKSharp.Path.Point x.D, centeredSelf x.D p ω ∂(SKSharp.Path.law x.D) = 0 := by
    have : IsProbabilityMeasure (physicalLaw x.D) :=
      QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := x.D.N) x.D.profile.val
        x.D.β (oldTime x.D) x.D.s (oldTimeBound x.D)
    have hmeasS : Measurable (fun z => selfOverlap x.D p z) :=
      QuantitativeFollowup.measurable_vectorSelfOverlap (n := x.D.N) x.D.profile.val x.D.β
        (oldTime x.D) (oldTimeBound x.D) p
    have hb : ∀ z, 0 ≤ selfOverlap x.D p z ∧ selfOverlap x.D p z ≤ 1 := fun z =>
      QuantitativeFollowup.vectorSelfOverlap_bounds hn x.D.profile.val x.D.β (oldTime x.D)
        (oldTimeBound x.D) p z
    have hint : Integrable (fun z => selfOverlap x.D p z) (physicalLaw x.D) := by
      refine Integrable.mono' (integrable_const (1:ℝ)) hmeasS.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      show ‖selfOverlap x.D p z‖ ≤ 1
      rw [Real.norm_of_nonneg (hb z).1]
      exact (hb z).2
    have hmean : ∫ z, selfOverlap x.D p z ∂(physicalLaw x.D) = expectedSelfOverlap x.D p :=
      QuantitativeFollowup.integral_vectorSelfOverlap_eq_mean hn x.D.profile.val x.D.β
        (oldTime x.D) x.D.s (oldTimeBound x.D) p
    have hc0 : ∫ z, centeredSelf x.D p z ∂(physicalLaw x.D) = 0 := by
      unfold centeredSelf
      rw [integral_sub hint (integrable_const _), hmean, integral_const, probReal_univ,
        one_smul, sub_self]
    have hmeasC : Measurable (fun z => centeredSelf x.D p z) := hmeasS.sub measurable_const
    exact (SKSharp.Energy.integral_measure_completion (physicalLaw x.D)
      (fun z => centeredSelf x.D p z) hmeasC).trans hc0

  have hXeq : jointExpect x.D f.ht.1 (jointTree (SKSharp.Mean.chart p))
      (timesOverlap (fun _ => 1) (none,false) (none,true)) = expectedSelfOverlap x.D p := by
    have key : jointExpect x.D f.ht.1 (jointTree (SKSharp.Mean.chart p))
        (timesOverlap (fun _ => 1) (none,false) (none,true))
        - expectedSelfOverlap x.D p * jointExpect x.D f.ht.1
          (jointTree (SKSharp.Mean.chart p)) (fun _ => 1)
        = ∫ ω, jointSideAverage x.D (SKSharp.Mean.chart p) (fun _ => 1) ω
            * centeredSelf x.D p ω ∂(SKSharp.Path.law x.D) := hX
    rw [hYone] at key
    simp only [hOne, one_mul] at key
    rw [hcent] at key
    linarith
  unfold SKSharp.Mean.Point
  dsimp only
  exact ⟨hdL, hdE, hYone, hXeq, hOne⟩

end SKSharp.Short.Proofs
