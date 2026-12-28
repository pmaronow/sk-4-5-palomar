module
public import SKUpper.Statements.III.SingleForkPrimitiveV2
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.MarkedAdapters.RowLawsV3
public import SKUpper.Marked.ComparisonJetMass
import all SKUpper.Assemblies.VI.ReservedClassReadoutBoundsV4

public section
noncomputable section
open MeasureTheory Set QuantitativePaper QuantitativeFollowup
namespace SKUpper.Marked

private theorem physicalRawPair_abs_bound (D : Trial) {k : ℕ} (G : OriginalTree k)
    (ab : Fin k × Fin k) (σ : Fin k → Configuration D.N) :
    |physicalRawPair D G ab σ| ≤ 2 := by
  have hm := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) (pairMeet G ab)
  change expectedSelfOverlap D (pairMeet G ab) ∈ Icc (0 : ℝ) 1 at hm
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hm.1]
  linarith [comparison_abs_overlap_le (σ ab.1) (σ ab.2),hm.2]

theorem physicalSourceMoment_one_abs_le_four (D : Trial) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (i j : Fin k) : |physicalSourceMoment D X i j (fun _ => 1)| ≤ 4 := by
  let G := X.history.original
  have hraw := (normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure (physicalSummandLaw D X i j) :=
    observedTreeLaw_probability (physicalRow D) G _ _ hraw
  unfold physicalSourceMoment
  apply SKUpper.realIntegral_abs_le_of_prob
  intro z
  rw [one_mul,abs_mul]
  exact (mul_le_mul (physicalRawPair_abs_bound D G X.first z.2.1)
    (physicalRawPair_abs_bound D G X.second z.2.1) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem singleForkBothFreshPart_abs_le (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hn : tag ≠ .ordinary) (ht : SectionFive D K tag) (A : ConnectedAppends D 2)
    (reuse : Bool) (u : A.FirstChoice) (v : A.SecondChoice u) :
    |singleForkBothFreshPart A reuse u v| ≤ 24 := by
  have clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (hn rfl).elim
    | hard => exact trialVarianceTransportV4 D K .hard ht
    | middle => exact trialVarianceTransportV4 D K .middle ht
  dsimp only [singleForkBothFreshPart]
  split_ifs
  · rw [abs_mul]
    exact (mul_le_mul (SKUpper.scalarCumulant_abs_leV4 D normalizedRowLawsV3.1 clock.1 clock.2
      (A.summand u v) 0 1) (physicalSourceMoment_one_abs_le_four D (A.summand u v) 0 1)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · norm_num

theorem withinMoveIntegral_abs_le {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (F : WithinMove H.vertices k → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ u, |F u| ≤ M) :
    |withinMoveIntegral (D := D) H F| ≤ (4*(k:ℝ)^2+2*(k:ℝ)+1)*M := by
  change |rankedSourceEvaluation D H.skeleton (singleForkWithinTests F)| ≤ _
  apply abs_rankedSourceEvaluation_le D H.skeleton hk _ M hM
  · intro i j
    simp only [singleForkWithinTests]
    split_ifs
    · apply hf
    · simpa only [abs_zero] using hM
  · exact fun i b => hf (.oldFresh i b)
  · exact fun a b => hf (.separate a b)
  · exact fun b => hf (.same b)
  · exact fun b w => hf (.branch b w)
  · exact fun _ => by simpa only [singleForkWithinTests,abs_zero] using hM

theorem singleForkBothFreshInner_abs_le (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hn : tag ≠ .ordinary) (ht : SectionFive D K tag) (A : ConnectedAppends D 2)
    (reuse : Bool) (u : A.FirstChoice) :
    |withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A reuse u)| ≤ 1752 := by
  let B := u.apply A.first
  have hk := addressedAppend_arity_bounds B
  have h := withinMoveIntegral_abs_le (D := D) B.after (by omega) _ 24 (by norm_num)
    (singleForkBothFreshPart_abs_le D K tag hn ht A reuse u)
  apply h.trans
  have h4 : (B.arity : ℝ) ≤ 4 := by exact_mod_cast hk.2
  have hsq : (B.arity : ℝ)^2 ≤ 4^2 := by gcongr
  linarith

end SKUpper.Marked
