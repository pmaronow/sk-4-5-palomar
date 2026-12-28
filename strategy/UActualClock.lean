module
public import LowBands
public import SKUpper.W.K_5_1a_1_39e91b5a080f.Main
public import SKUpper.W.K_5_1a_2_51677e39e0e3.Main

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp
noncomputable section

theorem trialCenterRankSlope (O : Trial) (hρ : hardStart O.N ≤ O.ρ) :
    RankSlope (trialCenter O) (Ici 0) (rampWeight O.N) := by
  obtain ⟨hA,_,he⟩ := centerScales O hρ
  let r := endpointWidth O.N
  let A := O.ρ / hardStart O.N
  have hH : 0 < rankWidth r A := mul_pos (radius_pos O.positiveSize)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _)
  intro x y hx hy hxy
  change rampWeight O.N * (y-x) ≤
    Cap.center (canonicalFreeRank O) _ _ _ _ y - Cap.center (canonicalFreeRank O) _ _ _ _ x
  unfold Cap.center
  have h := mul_le_mul_of_nonneg_left
    (Cap.ordered (u := rankCut A) (leftRankMono O) hH (slopeRange hA r).1 hx hxy.le) (sub_nonneg.mpr he.2)
  linarith only [h]

theorem trialCenterDensity (O D : Trial) (hρ : hardStart O.N ≤ O.ρ)
    (hp : Penalized D (trialCenter O)) :
    freeMeasure D ≤ ENNReal.ofReal (2 / rampWeight O.N) • levelLength := by
  have hs := trialCenterRankSlope O hρ
  have hh := rankSlopeDensity_of_deps
    (rankSlopeDensityAlmostEverywhereRankSlope_of_deps native.contact)
    rankSlopeDensityCanonicalRankDensity_of_deps
  have he : rankImage D (Ici 0) = freeMeasure D := by
    unfold rankImage freeRanks
    rw [Measure.restrict_restrict measurableSet_Ici,
      inter_eq_right.mpr (show Ioo (0:ℝ) (1-D.s) ⊆ Ici 0 from fun _ hx => hx.1.le)]
    exact parisiFreeQuantile_printed_open_map D.profile.val D.s
  have := hh D (trialCenter O) (Ici 0) (rampWeight O.N) hp measurableSet_Ici
    (centerScales O hρ).2.2.1 hs univ MeasurableSet.univ (by simp) (freeMeasure D) he.ge
  simpa only [Measure.restrict_univ] using this

theorem trialCenterAtomless (O D : Trial) (hρ : hardStart O.N ≤ O.ρ)
    (hp : Penalized D (trialCenter O)) (q : Level) : freeMeasure D {q} = 0 := by
  have h := trialCenterDensity O D hρ hp {q}
  have hval : MeasurableEmbedding (fun q : Level => (q:ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hz : levelLength {q} = 0 := by
    rw [levelLength,hval.comap_apply,image_singleton]
    exact measure_singleton _
  rw [Measure.smul_apply,hz,smul_zero] at h
  exact le_antisymm h bot_le

theorem penalizedClockSupport (D : Trial) (C : ℝ → ℝ)
    (hn : 2 ≤ D.N) (hρ : D.ρ ≤ 1/2) (hp : Penalized D C) : VarianceClockSupport D := by
  obtain ⟨hzero, hlip⟩ := native.slope.1 D C hp
  obtain ⟨_, hterminal, _, hnotOne⟩ := native.slope.2.1 D C hp
  have hmono := (spinMomentsBracketsMeanEvolution_of_base D hn hp.1).2.1
  refine ⟨⟨hp.1,hnotOne⟩,hn,hρ,hzero,?_,?_⟩
  · intro q hq
    have h01 := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
    have hq0 := (abs_le.mp (hlip q hq 0)).1
    have hr : |((0 : Level) : ℝ) - (q : ℝ)| = (q : ℝ) := by
      change |0-(q:ℝ)| = _
      rw [zero_sub,abs_neg,abs_of_nonneg q.property.1]
    rw [hzero,hr] at hq0
    exact ⟨h01.1,h01.2,by linarith,by linarith [hterminal q hq,q.property.2]⟩
  · intro p hp q hq hpq
    have hr : (p : ℝ) ≤ (q : ℝ) := hpq
    exact ⟨sub_nonneg.mpr (hmono hpq),
      (abs_le.mp (hlip p hp q)).2.trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hr)])⟩

theorem trialCenterClock (O D : Trial) (hρ : hardStart O.N ≤ O.ρ)
    (hn : 2 ≤ D.N) (ht : D.ρ ≤ 1/2) (hp : Penalized D (trialCenter O)) :
    VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
  have G := varianceMapTransportAnchorExtension_of_deps.1 D
    (penalizedClockSupport D (trialCenter O) hn ht hp)
  exact ⟨G,varianceMapTransportWholeProfileTransport_of_deps D G (trialCenterAtomless O D hρ hp)⟩

theorem trialCenterCost (O : Trial) (μ : Profile O.s) (ho : Ordinary O)
    (hp : Penalized (atProfile O μ) (trialCenter O)) :
    let D := atProfile O μ
    let bSq := rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O)
    trialObjectiveExcess D +
        fieldSpeed D.β D.ρ / 4 *
          (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤
      fieldSpeed D.β D.ρ / 4 * bSq := by
  let D := atProfile O μ
  have h := hp.2.2 O.profile
  change trialValue D + fieldSpeed O.β O.ρ / 4 *
      rankDistanceSq O.s (canonicalFreeRank D) (trialCenter O) ≤
    trialValue O + fieldSpeed O.β O.ρ / 4 *
      rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) at h
  dsimp only
  rw [mismatch D (trialCenter O) hp]
  unfold trialObjectiveExcess
  change trialValue D - fieldMinimum O.N O.β O.ρ O.s + _ ≤ _
  rw [ordinary_fieldMinimum_eq O ho]
  change trialValue D - trialValue O + fieldSpeed O.β O.ρ / 4 *
    rankDistanceSq O.s (canonicalFreeRank D) (trialCenter O) ≤
    fieldSpeed O.β O.ρ / 4 * rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O)
  linarith only [h]

theorem trialCenterMismatch (O : Trial) (μ : Profile O.s) (ho : Ordinary O)
    (hp : Penalized (atProfile O μ) (trialCenter O)) :
    (∫ q : Level, (expectedSelfOverlap (atProfile O μ) q - (q:ℝ))^2
      ∂freeMeasure (atProfile O μ)) ≤ rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) := by
  let D := atProfile O μ
  have h := trialCenterCost O μ ho hp
  have hObj : 0 ≤ trialObjectiveExcess D := sub_nonneg.mpr (fieldMinimum_le_trial D)
  have hc : 0 < fieldSpeed D.β D.ρ / 4 :=
    div_pos (mul_pos (sq_pos_of_pos D.positiveBeta) hp.1) (by norm_num)
  exact le_of_mul_le_mul_left (by linarith only [h,hObj]) hc

end
end SKSharp
