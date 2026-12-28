module
public import UActualOrderedBand

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators ENNReal

namespace SKSharp.UpperFlank
noncomputable section

private theorem finite_of_earlier_marginal {π : Measure (Level × Level)} {η : Measure Level}
    [IsFiniteMeasure η] (h : π.map Prod.snd ≤ η) : IsFiniteMeasure π := by
  have he := (h univ).trans_lt (measure_lt_top _ _)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at he
  exact ⟨he⟩

structure ActualOrderedGeometry (D : Trial) (η : Measure Level) (S : Set Level)
    (H W B : ℝ) (π : Measure (Level × Level)) : Prop where
  earlier : π.map Prod.snd ≤ η
  later : π.map Prod.fst ≤ (2:ℝ≥0∞) • η
  finite : IsFiniteMeasure π
  pair : ∀ᵐ z ∂π, z.2 < z.1 ∧ z.1 ∈ S ∧ z.2 ∈ S ∧
    (z.1:ℝ)-(z.2:ℝ) ≤ H ∧ (z.1:ℝ)-(z.2:ℝ) ≤ W ∧
    |expectedSelfOverlap D z.1-expectedSelfOverlap D z.2| ≤ H ∧
    (varianceMap D z.1:ℝ)-(varianceMap D z.2:ℝ) ≤ H ∧
    cdf D z.1-cdf D z.2 ≤ H ∧ (freeMeasure D).real (Icc z.2 z.1) ≤ H ∧
    |multiplierGap D z.1-multiplierGap D z.2| ≤ 2*B*H
  strip : ∀ x : Level, π.real {z | z.2 ≤ x ∧ x ≤ z.1} ≤ H

theorem actualOrderedBand {D : Trial} (hN : 2 ≤ D.N) (ht : D.ρ ≤ 1/2)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) (i : ℕ)
    {Q far C H W B : ℝ} (hQ : 0 ≤ Q) (hFar : 0 ≤ far) (hC : 0 < C)
    (hH : 0 < H) (hW : 0 < W) (hB : 0 < B) (S : Set Level) (hS : MeasurableSet S)
    (hSub : S ⊆ hardNear D i far ∩ freeSupport D) (hPhys : ∀ q ∈ S, (q:ℝ) ≤ Q*bandValue D.s i)
    (hNear : ScalarNearBandOn D i far C) (hκ : |responseFactor D| ≤ 1)
    (hKeep : ∀ q ∈ S, varianceMap D q ∉ curvatureSelection D (scalarNearBand D i far) B)
    (η : Measure Level) (hη : η ≤ freeMeasure D) (hηS : ∀ᵐ q ∂η, q ∈ S) :
    let v := bandValue D.s i
    let m := actualCurvaturePairCount Q far v C H W B
    let L := actualCurvaturePairCell D i S Q far C H W B
    (m:ℝ) ≤ 1+(Q+4*far+2)*v/H+Q*v/W+4*C*v/B ∧
    (∀ j : ℕ, ActualOrderedGeometry D η S H W B (orderedGeneration η L j)) ∧
    ∀ J : ℕ,
      ActualOrderedGeometry D η S H W B (orderedPairs η L J) ∧
      (orderedPairs η L J).map Prod.snd + orderedRemainder η L J = η ∧
      (orderedRemainder η L J).real univ = η.real univ/(2:ℝ)^J := by
  intro v m L
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hη
  have hAtom := actualFree_atomless clock mass
  have hηAtom (q : Level) : η {q} = 0 := le_antisymm ((hη _).trans_eq (hAtom q)) bot_le
  have hCDF := mass.2.2.2.1
  obtain ⟨hMeas,hDisj,hCover,hCount,hSpan⟩ :=
    actualPairCells_withCurvature hN ht clock i hQ hFar hC hH hW hB S hS hSub hPhys hNear
  have hCover' : ∀ᵐ q ∂η, q ∈ ⋃ a, L a := by rwa [hCover]
  have pairGen (j : ℕ) : ActualOrderedGeometry D η S H W B (orderedGeneration η L j) := by
    obtain ⟨hEarly,hLate⟩ := orderedGeneration_marginals hMeas hDisj hCover' j
    have hPair := orderedGeneration_span hMeas hηAtom j
    refine ⟨hEarly,hLate,finite_of_earlier_marginal hEarly,?_,?_⟩
    · filter_upwards [hPair] with z hz
      obtain ⟨hqp,a,hp,hq⟩ := hz
      obtain ⟨hP,hW',hG,hScalar,hRank,hCells⟩ := hSpan a z.1 z.2 hp hq hqp.le
      have hpS : z.1 ∈ S := hp.1
      have hqS : z.2 ∈ S := hq.1
      have hMove := actualNearWeight_move hC hB hNear hκ hqp.le (hKeep _ hqS) hCells
      exact ⟨hqp,hpS,hqS,(le_abs_self _).trans hP,(le_abs_self _).trans hW',hG,
        (le_abs_self _).trans hScalar,(le_abs_self _).trans hRank,
        (actualFree_interval_price D hAtom hqp.le).trans ((le_abs_self _).trans hRank),
        hMove.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hScalar) (by positivity))⟩
    · intro x
      exact actualStrip_price hCDF hAtom hH.le (hEarly.trans hη) (hPair.mono (fun z hz => by
        obtain ⟨hqp,a,hp,hq⟩ := hz
        exact (le_abs_self _).trans (hSpan a z.1 z.2 hp hq hqp.le).2.2.2.2.1)) x
  refine ⟨hCount,pairGen,?_⟩
  intro J
  obtain ⟨hMarg,hLater⟩ := orderedPairs_marginals hMeas hDisj hCover' J
  have hEarly : (orderedPairs η L J).map Prod.snd ≤ η := (Measure.le_add_right le_rfl).trans_eq hMarg
  refine ⟨⟨hEarly,hLater,finite_of_earlier_marginal hEarly,?_,?_⟩,hMarg,
    orderedRemainder_mass hMeas hDisj hCover' J⟩
  · rw [orderedPairs_eq_sum,← Measure.sum_coe_finset,Measure.ae_sum_iff]
    exact fun j => (pairGen j).pair
  · intro x
    apply actualStrip_price hCDF hAtom hH.le (hEarly.trans hη) _ x
    rw [orderedPairs_eq_sum,← Measure.sum_coe_finset,Measure.ae_sum_iff]
    exact fun j => (pairGen j).pair.mono (fun _ h => h.2.2.2.2.2.2.2.1)

end
end SKSharp.UpperFlank
