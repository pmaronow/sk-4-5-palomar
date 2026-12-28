module
public import SKUpper.Statements.I.ObservedPastIdentification
public import SKUpper.Native.Interpolation
public import SKUpper.Definitions.Response
public import SKUpper.Statements.II.SpinMomentsBrackets

@[expose] public section
noncomputable section

open MeasureTheory Filter ProbabilityTheory QuantitativePaper
open scoped BigOperators

private theorem restartedSpinPrediction_eq_terminalKernel
    (hjoint : SKUpper.JointSpinVersionStatement) (D : SKUpper.Trial)
    (hρ : 0 < D.ρ) (q : SKUpper.Level) (F : Configuration D.N → ℝ) :
    SKUpper.restartedSpinPrediction D F q =ᵐ[SKUpper.physicalLaw D]
      fun z => ∫ σ, F σ ∂SKUpper.terminalKernel D q z := by
  have hw : ∀ᵐ z ∂SKUpper.physicalLaw D, ∀ σ : Configuration D.N,
      SKUpper.jointSpinWeight D q z σ = (SKUpper.terminalKernel D q z).real {σ} :=
    ae_all_iff.mpr ((hjoint D hρ).2 q)
  filter_upwards [hw] with z hz
  have hcav : IsFiniteMeasure
      (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
        (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q
        (z.1.1, SKUpper.canonicalObservedState D q z)) := by infer_instance
  have hterm : IsFiniteMeasure (SKUpper.terminalKernel D q z) := by
    unfold SKUpper.terminalKernel
    infer_instance
  have hleft :
      (∫ σ, F σ ∂QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
        (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q
        (z.1.1, SKUpper.canonicalObservedState D q z)) =
      ∑ σ, F σ * (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
        (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q
        (z.1.1, SKUpper.canonicalObservedState D q z)).real {σ} := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ => by
      simp [smul_eq_mul, mul_comm]
  have hright :
      (∫ σ, F σ ∂SKUpper.terminalKernel D q z) =
      ∑ σ, F σ * (SKUpper.terminalKernel D q z).real {σ} := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun σ _ => by
      simp [smul_eq_mul, mul_comm]
  have hsum :
      ∑ σ, F σ * (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
        (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q
        (z.1.1, SKUpper.canonicalObservedState D q z)).real {σ} =
      ∑ σ, F σ * (SKUpper.terminalKernel D q z).real {σ} := by
    exact Finset.sum_congr rfl fun σ _ => by
      have h := hz σ
      have hh :
          (QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
            (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q
            (z.1.1, SKUpper.canonicalObservedState D q z)).real {σ} =
          (SKUpper.terminalKernel D q z).real {σ} := by
        simpa [SKUpper.jointSpinWeight, SKUpper.restartSpinWeight,
          SKUpper.terminalKernel, SKUpper.canonicalObservedState] using h
      rw [hh]
  change (∫ σ, F σ ∂QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
      (SKUpper.oldTime D) (SKUpper.oldTimeBound D) q
      (z.1.1, SKUpper.canonicalObservedState D q z)) =
    ∫ σ, F σ ∂SKUpper.terminalKernel D q z
  exact hleft.trans (hsum.trans hright.symm)

public theorem SKUpper.W.K_5_2_moments_befc69e85092.main :
    SKUpper.ObservedPastIdentificationStatement →
    SKUpper.VectorKernelNativeStatement →
    SKUpper.JointSpinVersionStatement →
    SKUpper.SpinMomentsBracketsConditionalMomentsStatement := by
  intro hpast hnative hjoint
  rcases hpast with ⟨hinv, _, hconditional⟩
  intro D hN hρ
  have hcv := hconditional hinv D hρ
  refine ⟨?_, ?_⟩
  · intro q
    exact (hinv D hρ q).1
  · intro q i j
    let μ := SKUpper.physicalLaw D
    let f₁ : Configuration D.N → ℝ := fun σ => Paper.spinSign (σ i)
    let f₂ : Configuration D.N → ℝ :=
      fun σ => Paper.spinSign (σ i) * Paper.spinSign (σ j)
    let first : SKUpper.Sample D → ℝ := fun z => f₁ z.2
    let second : SKUpper.Sample D → ℝ := fun z => f₂ z.2
    let covariance : SKUpper.Sample D → ℝ := fun z =>
      SKUpper.spinCovariance D q z.1 i j +
        SKUpper.spinMean D q z.1 i * SKUpper.spinMean D q z.1 j
    have hβ : D.β ≠ 0 := ne_of_gt D.positiveBeta
    have ht : SKUpper.oldTime D < 1 := by
      dsimp [SKUpper.oldTime]
      linarith [hρ]
    have hp1 : SKUpper.restartedSpinPrediction D
        (fun σ => Paper.spinSign (σ i)) q =ᵐ[μ]
        (fun z => SKUpper.spinMean D q z.1 i) := by
      have hkernel := restartedSpinPrediction_eq_terminalKernel hjoint D hρ q
        (fun σ => Paper.spinSign (σ i))
      have hnative' := hnative.2.1 D.profile.val D.β (SKUpper.oldTime D) D.s
        hβ ht q i
      simpa [μ, SKUpper.physicalLaw, SKUpper.terminalKernel, SKUpper.spinMean] using
        hkernel.trans hnative'
    have hp2 : SKUpper.restartedSpinPrediction D
        (fun σ => Paper.spinSign (σ i) * Paper.spinSign (σ j)) q =ᵐ[μ]
        covariance := by
      have hpt (z : SKUpper.Sample D) :
          SKUpper.restartedSpinPrediction D
              (fun σ => Paper.spinSign (σ i) * Paper.spinSign (σ j)) q z =
            covariance z := by
        have hkernel :
            SKUpper.restartedSpinPrediction D
                (fun σ => Paper.spinSign (σ i) * Paper.spinSign (σ j)) q z =
              ∑ σ, (Paper.spinSign (σ i) * Paper.spinSign (σ j)) *
                SKUpper.restartSpinWeight D q z.1 σ := by
          unfold SKUpper.restartedSpinPrediction
          rw [integral_fintype Integrable.of_finite]
          apply Finset.sum_congr rfl
          intro σ _
          simp only [smul_eq_mul, SKUpper.restartSpinWeight,
            SKUpper.canonicalObservedState]
          ring
        rw [hkernel]
        dsimp [covariance, SKUpper.spinCovariance, SKUpper.jointSpinWeight]
        ring
      exact Filter.Eventually.of_forall hpt
    have hfirst := hcv f₁
    rcases hfirst with ⟨_, _, _, hfirst⟩
    rcases hfirst q with ⟨_, ⟨hfirstCond, hfirstProj⟩⟩
    have hsecond := hcv f₂
    rcases hsecond with ⟨_, _, _, hsecond⟩
    rcases hsecond q with ⟨_, ⟨hsecondCond, hsecondProj⟩⟩
    change
      (μ[first | SKUpper.observedPast D q] =ᵐ[μ]
          (fun z => SKUpper.spinMean D q z.1 i)) ∧
        (μ[second | SKUpper.observedPast D q] =ᵐ[μ] covariance) ∧
        (SKUpper.physicalProjection D q first =ᵐ[μ]
          (fun z => SKUpper.spinMean D q z.1 i)) ∧
        (SKUpper.physicalProjection D q second =ᵐ[μ] covariance)
    refine ⟨hfirstCond.symm.trans ?_, ?_⟩
    · simpa [first, f₁, μ] using hp1
    · refine ⟨hsecondCond.symm.trans ?_, ?_⟩
      · simpa [second, f₂, μ, covariance] using hp2
      · refine ⟨hfirstProj.symm.trans ?_, hsecondProj.symm.trans ?_⟩
        · simpa [first, f₁, μ] using hp1
        · simpa [second, f₂, μ, covariance] using hp2

end
