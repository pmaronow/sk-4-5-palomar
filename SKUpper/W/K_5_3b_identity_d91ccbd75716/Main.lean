module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Native.PhysicalDictionary
public import SKUpper.Statements.II.BandThermalTrace

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open scoped BigOperators
namespace SKUpper

private abbrev thermalKernel (D : Trial) (q : Level) : Kernel (Sample D) (Configuration D.N) :=
  QuantitativePaper.vectorConditionalTerminalSpinKernel (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q

private theorem sq_le_four_of_abs_le_two {x : ℝ} (h : |x| ≤ 2) : x ^ 2 ≤ 4 := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  nlinarith [sq_abs x]

private theorem overlap_centered_abs_le (n : ℕ) (hn : 0 < n) (q : Level)
    (σ τ : Configuration n) : |overlap n σ τ - (q : ℝ)| ≤ 2 := by
  have ho := abs_vectorOverlap_le_one hn σ τ
  rw [abs_le] at ho ⊢
  constructor <;> linarith [ho.1, ho.2, q.property.1, q.property.2]

private theorem selfOverlap_centered_abs_le (D : Trial) (hn : 0 < D.N) (q : Level)
    (z : Sample D) : |selfOverlap D q z - (q : ℝ)| ≤ 2 := by
  have hb := vectorSelfOverlap_bounds (n := D.N) hn D.profile.val D.β (oldTime D)
    (oldTimeBound D) q z
  unfold selfOverlap
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2, q.property.1, q.property.2]

private theorem thermal_cross_moment (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    Integrable
      (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
        (selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ)))
      (replicaLaw D q) ∧
    (∫ z : Sample D × (Configuration D.N × Configuration D.N),
        (selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))
        ∂replicaLaw D q) =
      ∫ z : Sample D, (selfOverlap D q z - (q : ℝ)) ^ 2 ∂physicalLaw D := by
  have hn : 0 < D.N := D.positiveSize
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  haveI : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hfirst : ∀ᵐ z ∂physicalLaw D, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂thermalKernel D q z) =
        QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
          (oldTimeBound D) q z.1 i := by
    rw [ae_all_iff]
    intro i
    exact QuantitativePaper.vectorConditionalTerminalSpinKernel_first_moment (n := D.N)
      D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht q i
  have hmeanOverlap : ∀ᵐ z ∂physicalLaw D,
      (∫ y : Configuration D.N × Configuration D.N, overlap D.N y.1 y.2
        ∂(thermalKernel D q ×ₖ thermalKernel D q) z) = selfOverlap D q z := by
    filter_upwards [hfirst] with z hz
    rw [Kernel.prod_apply, QuantitativePaper.integral_overlap_spin_product]
    unfold selfOverlap QuantitativeFollowup.vectorSelfOverlap
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hz]
    ring
  have hGm : Measurable (fun z : Sample D => selfOverlap D q z - (q : ℝ)) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D) q).sub measurable_const
  have hRmeas : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      overlap D.N z.2.1 z.2.2) :=
    (measurable_of_finite (fun y : Configuration D.N × Configuration D.N =>
      overlap D.N y.1 y.2)).comp measurable_snd
  have hcrossMeas : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      (selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))) :=
    (hGm.comp measurable_fst).mul (hRmeas.sub measurable_const)
  have hcrossInt : Integrable
      (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
        (selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ)))
      (physicalLaw D ⊗ₘ (thermalKernel D q ×ₖ thermalKernel D q)) := by
    apply (integrable_const (4 : ℝ)).mono' hcrossMeas.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |selfOverlap D q z.1 - (q : ℝ)| * |overlap D.N z.2.1 z.2.2 - (q : ℝ)|
        ≤ 2 * 2 := mul_le_mul (selfOverlap_centered_abs_le D hn q z.1)
          (overlap_centered_abs_le D.N hn q z.2.1 z.2.2) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hinner : ∀ᵐ z ∂physicalLaw D,
      (∫ y : Configuration D.N × Configuration D.N,
        (selfOverlap D q z - (q : ℝ)) * (overlap D.N y.1 y.2 - (q : ℝ))
          ∂(thermalKernel D q ×ₖ thermalKernel D q) z) = (selfOverlap D q z - (q : ℝ)) ^ 2 := by
    filter_upwards [hmeanOverlap] with z hz
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hz]
    simp [integral_const] <;> ring
  have hcrossEq : ∫ z : Sample D × (Configuration D.N × Configuration D.N),
        (selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))
          ∂(physicalLaw D ⊗ₘ (thermalKernel D q ×ₖ thermalKernel D q)) =
      ∫ z : Sample D, (selfOverlap D q z - (q : ℝ)) ^ 2 ∂physicalLaw D := by
    rw [Measure.integral_compProd hcrossInt]
    exact integral_congr_ae hinner
  exact ⟨hcrossInt, hcrossEq⟩

private theorem thermal_center_marginal (D : Trial) (q : Level) :
    (∫ z : Sample D × (Configuration D.N × Configuration D.N),
        (selfOverlap D q z.1 - (q : ℝ)) ^ 2 ∂replicaLaw D q) =
      ∫ z : Sample D, (selfOverlap D q z - (q : ℝ)) ^ 2 ∂physicalLaw D := by
  have hGm : Measurable (fun z : Sample D => (selfOverlap D q z - (q : ℝ)) ^ 2) :=
    ((QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).sub measurable_const).pow_const 2
  haveI : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  have hmap := integral_map (μ := physicalLaw D ⊗ₘ (thermalKernel D q ×ₖ thermalKernel D q))
    measurable_fst.aemeasurable hGm.aestronglyMeasurable
  calc (∫ z : Sample D × (Configuration D.N × Configuration D.N),
          (selfOverlap D q z.1 - (q : ℝ)) ^ 2 ∂replicaLaw D q)
      = ∫ z : Sample D × (Configuration D.N × Configuration D.N),
          (selfOverlap D q z.1 - (q : ℝ)) ^ 2
            ∂(physicalLaw D ⊗ₘ (thermalKernel D q ×ₖ thermalKernel D q)) := rfl
    _ = ∫ y : Sample D, (selfOverlap D q y - (q : ℝ)) ^ 2
          ∂(physicalLaw D ⊗ₘ (thermalKernel D q ×ₖ thermalKernel D q)).fst := hmap.symm
    _ = ∫ y : Sample D, (selfOverlap D q y - (q : ℝ)) ^ 2 ∂physicalLaw D := by
      rw [Measure.fst_compProd]

private theorem physical_thermal_from_defect (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    physicalThermalSquare D q =
      QuantitativePaper.vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β (oldTime D)
        D.s (oldTimeBound D) q -
        ∫ z : Sample D, (selfOverlap D q z - (q : ℝ)) ^ 2 ∂physicalLaw D := by
  have hn : 0 < D.N := D.positiveSize
  haveI : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)
  haveI : IsProbabilityMeasure (replicaLaw D q) :=
    QuantitativePaper.vectorConditionalReplicaLaw_probability (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q
  have hcross := (thermal_cross_moment D hρ q).1
  have hcrossEq := (thermal_cross_moment D hρ q).2
  have hRmeas : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      overlap D.N z.2.1 z.2.2) :=
    (measurable_of_finite (fun y : Configuration D.N × Configuration D.N =>
      overlap D.N y.1 y.2)).comp measurable_snd
  have hGm : Measurable (fun z : Sample D => selfOverlap D q z - (q : ℝ)) :=
    (QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D) q).sub measurable_const
  have hR2m : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      (overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2) :=
    (hRmeas.sub measurable_const).pow_const 2
  have hG2m : Measurable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      (selfOverlap D q z.1 - (q : ℝ)) ^ 2) :=
    (hGm.comp measurable_fst).pow_const 2
  have hR2 : Integrable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      (overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2) (replicaLaw D q) := by
    apply (integrable_const (4 : ℝ)).mono' hR2m.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_four_of_abs_le_two (overlap_centered_abs_le D.N hn q z.2.1 z.2.2)
  have hG2 : Integrable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      (selfOverlap D q z.1 - (q : ℝ)) ^ 2) (replicaLaw D q) := by
    apply (integrable_const (4 : ℝ)).mono' hG2m.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_four_of_abs_le_two (selfOverlap_centered_abs_le D hn q z.1)
  have hC2 : Integrable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      2 * ((selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))))
      (replicaLaw D q) := hcross.const_mul 2
  have hA : Integrable (fun z : Sample D × (Configuration D.N × Configuration D.N) =>
      (overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2 -
        2 * ((selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))))
      (replicaLaw D q) := hR2.sub hC2
  have hpoint : ∀ z : Sample D × (Configuration D.N × Configuration D.N),
      (overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1) ^ 2 =
        (overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2 -
          2 * ((selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))) +
          (selfOverlap D q z.1 - (q : ℝ)) ^ 2 := fun z => by ring
  have hphys : physicalThermalSquare D q =
      ∫ z : Sample D × (Configuration D.N × Configuration D.N),
        ((overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2 -
          2 * ((selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))) +
          (selfOverlap D q z.1 - (q : ℝ)) ^ 2) ∂replicaLaw D q := by
    unfold physicalThermalSquare
    exact integral_congr_ae (ae_of_all _ hpoint)
  have hsplit : (∫ z : Sample D × (Configuration D.N × Configuration D.N),
        ((overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2 -
          2 * ((selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))) +
          (selfOverlap D q z.1 - (q : ℝ)) ^ 2) ∂replicaLaw D q) =
      (∫ z : Sample D × (Configuration D.N × Configuration D.N),
          (overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2 ∂replicaLaw D q) -
        2 * (∫ z : Sample D × (Configuration D.N × Configuration D.N),
          (selfOverlap D q z.1 - (q : ℝ)) * (overlap D.N z.2.1 z.2.2 - (q : ℝ))
            ∂replicaLaw D q) +
        ∫ z : Sample D × (Configuration D.N × Configuration D.N),
          (selfOverlap D q z.1 - (q : ℝ)) ^ 2 ∂replicaLaw D q := by
    rw [integral_add hA hG2, integral_sub hR2 hC2, integral_const_mul]
  have hdef : QuantitativePaper.vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D) q =
      ∫ z : Sample D × (Configuration D.N × Configuration D.N),
        (overlap D.N z.2.1 z.2.2 - (q : ℝ)) ^ 2 ∂replicaLaw D q := rfl
  rw [hphys, hsplit, hcrossEq, thermal_center_marginal D q, hdef]
  ring

private theorem spinCovariance_ae_native (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level)
    (hCM : SpinMomentsBracketsConditionalMomentsStatement) :
    ∀ᵐ z ∂physicalLaw D, ∀ i j : Fin D.N,
      spinCovariance D q z.1 i j =
        QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β (oldTime D)
          D.s (oldTimeBound D) q z.1 i j := by
  have hobs : observedPast D q = brownianPast D q := (hCM D hN hρ).1 q
  have hpair : ∀ i j : Fin D.N, ∀ᵐ z ∂physicalLaw D,
      spinCovariance D q z.1 i j =
        QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β (oldTime D)
          D.s (oldTimeBound D) q z.1 i j := by
    intro i j
    have e2 : (physicalLaw D)[fun z : Sample D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)
          | observedPast D q]
        =ᵐ[physicalLaw D] fun z => spinCovariance D q z.1 i j +
          spinMean D q z.1 i * spinMean D q z.1 j :=
      ((hCM D hN hρ).2 q i j).2.1
    rw [hobs] at e2
    have e3 : (physicalLaw D)[fun z : Sample D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)
          | brownianPast D q]
        =ᵐ[physicalLaw D] fun z => ∫ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j)
          ∂thermalKernel D q z :=
      QuantitativePaper.vectorConditionalTerminalSpinKernel_condExp (n := D.N) D.profile.val
        D.β (oldTime D) D.s (oldTimeBound D) q
        (fun σ => Paper.spinSign (σ i) * Paper.spinSign (σ j))
    have e4 : (fun z : Sample D => ∫ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j)
          ∂thermalKernel D q z)
        =ᵐ[physicalLaw D] fun z =>
          QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β (oldTime D)
              D.s (oldTimeBound D) q z.1 i j +
            QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
              (oldTimeBound D) q z.1 i *
            QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
              (oldTimeBound D) q z.1 j :=
      QuantitativePaper.vectorConditionalTerminalSpinKernel_second_moment (n := D.N)
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q i j
    filter_upwards [e2, e3, e4] with z h2 h3 h4
    exact add_right_cancel (h2.symm.trans (h3.trans h4))
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  exact hpair i j

public theorem W.K_5_3b_identity_d91ccbd75716.main :
    SpinMomentsBracketsStatement → ScoreUnitsStatement → BandThermalTraceIdentityStatement := by
  intro hBrackets hUnits D hN hρ
  have hMatrix := hBrackets.2.1 D hN hρ
  have hMean0 := hMatrix.2.2.1
  have hNativeMean0 (x : VectorDisorderBrownianSample D.N) :
      QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
        (oldTimeBound D) 0 x = 0 := by
    have h := hMean0 (x, default)
    simpa [spinMean] using h
  have hDirection0 :
      QuantitativeFollowup.vectorMeanDirectionCovariance (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) 0 = 0 := by
    unfold QuantitativeFollowup.vectorMeanDirectionCovariance
      QuantitativePaper.vectorDirectionCovariance
    simp [QuantitativePaper.vectorMeasureCovarianceQuadratic, hNativeMean0]
  refine ⟨?_, ?_⟩
  · rw [(hUnits D hρ 0).2, hDirection0]
  · intro q
    have ht : oldTime D < 1 := by unfold oldTime; linarith
    have htherm := physical_thermal_from_defect D hρ q
    have hdec : QuantitativePaper.vectorConditionalReplicaDefect (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) q =
        (∫ x : VectorDisorderBrownianSample D.N,
            Matrix.trace
              (QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x *
                QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x)
            ∂QuantitativePaper.vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) /
          ((D.N : ℝ) ^ 2) +
        2 * (∫ z : Sample D,
            QuantitativePaper.vectorMeasureCovarianceQuadratic (n := D.N) D.profile.val D.β
                (oldTime D) D.s (oldTimeBound D) q z.1
              (QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
                (oldTimeBound D) q z.1) / ((D.N : ℝ) ^ 2) ∂physicalLaw D) +
        ∫ z : Sample D, (selfOverlap D q z - (q : ℝ)) ^ 2 ∂physicalLaw D :=
      QuantitativePaper.vectorConditionalReplicaDefect_decomposition (n := D.N) D.positiveSize
        D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht q
    have hMatAE : ∀ᵐ z ∂physicalLaw D,
        spinCovariance D q z.1 =
          QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
            (oldTime D) D.s (oldTimeBound D) q z.1 := by
      filter_upwards [spinCovariance_ae_native D hN hρ q hBrackets.1] with z hz
      exact Matrix.ext fun i j => hz i j
    have hTraceMeas : Measurable (fun x : VectorDisorderBrownianSample D.N =>
        Matrix.trace
          (QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
              (oldTime D) D.s (oldTimeBound D) q x *
            QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
              (oldTime D) D.s (oldTimeBound D) q x)) := by
      dsimp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (QuantitativePaper.measurable_vectorMeasureSpinCovariance_entry (n := D.N)
          D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q i j).mul
        (QuantitativePaper.measurable_vectorMeasureSpinCovariance_entry (n := D.N)
          D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q j i)
    have hI : (∫ z : Sample D,
          Matrix.trace (spinCovariance D q z.1 * spinCovariance D q z.1) ∂physicalLaw D) =
        ∫ z : Sample D,
          Matrix.trace
            (QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                (oldTime D) D.s (oldTimeBound D) q z.1 *
              QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                (oldTime D) D.s (oldTimeBound D) q z.1) ∂physicalLaw D := by
      apply integral_congr_ae
      filter_upwards [hMatAE] with z hz
      simp only [hz]
    have hCov : meanCovarianceSquare D q =
        (∫ x : VectorDisorderBrownianSample D.N,
            Matrix.trace
              (QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x *
                QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x)
            ∂QuantitativePaper.vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) /
          ((D.N : ℝ) ^ 2) := by
      unfold meanCovarianceSquare
      rw [hI]
      congr 1
      exact integral_vectorMeasureSpinPathLaw_sample (n := D.N) D.profile.val D.β (oldTime D)
        D.s (oldTimeBound D)
        (fun x : VectorDisorderBrownianSample D.N =>
          Matrix.trace
            (QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                (oldTime D) D.s (oldTimeBound D) q x *
              QuantitativePaper.vectorMeasureSpinCovariance (n := D.N) D.profile.val D.β
                (oldTime D) D.s (oldTimeBound D) q x))
        hTraceMeas
    have hMeanComp : ∀ i : Fin D.N, Measurable (fun x : VectorDisorderBrownianSample D.N =>
        QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
          (oldTimeBound D) q x i) := fun i =>
      (QuantitativePaper.adapted_vectorMeasureSpinMean_component (n := D.N) D.profile.val D.β
        (oldTime D) (oldTimeBound D) q i).mono
        ((QuantitativePaper.vectorBrownianFiltration D.N).le _) le_rfl
    have hFmeas : Measurable (fun x : VectorDisorderBrownianSample D.N =>
        QuantitativePaper.vectorMeasureCovarianceQuadratic (n := D.N) D.profile.val D.β
          (oldTime D) D.s (oldTimeBound D) q x
          (QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
            (oldTimeBound D) q x)) :=
      QuantitativePaper.measurable_vectorMeasureCovarianceQuadratic_random (n := D.N)
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
        (fun x => QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β
          (oldTime D) (oldTimeBound D) q x) hMeanComp
    have hDir : (∫ z : Sample D,
          QuantitativePaper.vectorMeasureCovarianceQuadratic (n := D.N) D.profile.val D.β
              (oldTime D) D.s (oldTimeBound D) q z.1
            (QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β (oldTime D)
              (oldTimeBound D) q z.1) / ((D.N : ℝ) ^ 2) ∂physicalLaw D) =
        QuantitativeFollowup.vectorMeanDirectionCovariance (n := D.N) D.profile.val D.β
          (oldTime D) D.s (oldTimeBound D) q := by
      calc
        _ = ∫ x : VectorDisorderBrownianSample D.N,
              QuantitativePaper.vectorMeasureCovarianceQuadratic (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x
                (QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β
                  (oldTime D) (oldTimeBound D) q x) / ((D.N : ℝ) ^ 2)
              ∂QuantitativePaper.vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s :=
          QuantitativePaper.integral_vectorMeasureSpinPathLaw_sample (n := D.N) D.profile.val
            D.β (oldTime D) D.s (oldTimeBound D)
            (fun x : VectorDisorderBrownianSample D.N =>
              QuantitativePaper.vectorMeasureCovarianceQuadratic (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x
                (QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β
                  (oldTime D) (oldTimeBound D) q x) / ((D.N : ℝ) ^ 2))
            (hFmeas.div_const _)
        _ = (∫ x : VectorDisorderBrownianSample D.N,
              QuantitativePaper.vectorMeasureCovarianceQuadratic (n := D.N) D.profile.val D.β
                  (oldTime D) D.s (oldTimeBound D) q x
                (QuantitativePaper.vectorMeasureSpinMean (n := D.N) D.profile.val D.β
                  (oldTime D) (oldTimeBound D) q x)
              ∂QuantitativePaper.vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) /
            ((D.N : ℝ) ^ 2) := integral_div _ _
        _ = _ := rfl
    have hLong : longitudinal D q =
        QuantitativeFollowup.vectorMeanDirectionCovariance (n := D.N) D.profile.val D.β
          (oldTime D) D.s (oldTimeBound D) q := (hUnits D hρ q).2
    rw [htherm, hdec, hCov, hDir, hLong]
    ring

end SKUpper
