module
public import SX.Long.Statements.TaylorBasic
public import SKUpper.Assemblies.III.TaylorOverlapTransport
public import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main
public import SKUpper.W.K_IV_3_3_5f5b64f6ef10.Main
public import SKUpper.Assemblies.IV.ActualCurvatureNative
public import ImageClock

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup FourPapersCommon
open ProbabilityTheory
open scoped ENNReal

namespace SKSharp.Long.Proofs
noncomputable section

private theorem tr_ht {D : Trial} (hρ : 0 < D.ρ) : oldTime D < 1 := by
  unfold oldTime; linarith

private theorem tr_pair_law (D : Trial) (ht : oldTime D < 1) (q : Level) :
    (replicaLaw D q).map Prod.snd =
      (anisotropicBinarySpinProbability
        (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht)
        D.profile.val D.s q : Measure _) := by
  let S := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let proj := fun z : VectorMarkedSample D.N × CavityThreeTerminalSpins D.N => z.2.1
  have hproj : Measurable proj := measurable_fst.comp measurable_snd
  have h := congrArg (Measure.map proj)
    (standardSKOffDiagonalThreeDescendantLaw (n := D.N) D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' ht q)
  change ((cavityThreeDescendantLaw S D.profile.val D.s q).map cavityThreeEndpointCompression).map proj =
    ((cavityVectorThreeDescendantLaw D.profile.val D.β (oldTime D) D.s ht.le q).map
      cavityVectorThreeRemoveDiagonal).map proj at h
  rw [Measure.map_map hproj measurable_cavityThreeEndpointCompression,
    Measure.map_map hproj measurable_cavityVectorThreeRemoveDiagonal] at h
  unfold replicaLaw
  rw [← cavityVectorThreeDescendantLaw_pair_projection, anisotropicBinarySpinProbability_eq_fresh_pair,
    ← cavityThreeDescendantLaw_pair_projection]
  simpa only [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst),
    Function.comp_def, Prod.map_snd, proj, S, cavityThreeEndpointCompression,
    cavityVectorThreeRemoveDiagonal] using h.symm

private theorem tr_int_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

private theorem tr_replica_family (D : Trial) (ht : oldTime D < 1) (q : Level)
    (g : Configuration D.N × Configuration D.N → ℝ) :
    ∫ ω, g ω.2 ∂replicaLaw D q = ∫ u, g u ∂(anisotropicBinarySpinProbability
      (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht)
      D.profile.val D.s q : Measure _) := by
  rw [← tr_pair_law D ht q]
  exact (integral_map measurable_snd.aemeasurable
    (measurable_of_finite g).aestronglyMeasurable).symm

private theorem tr_replica_int (D : Trial) (q : Level) (g : ForkSample D → ℝ)
    (hg : Integrable g (replicaLaw D q)) :
    ∫ ω, g ω ∂replicaLaw D q =
      ∫ z, ∫ a, g (z, a) ∂((terminalKernel D q ×ₖ terminalKernel D q) z) ∂physicalLaw D := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have : IsMarkovKernel (terminalKernel D q) := by unfold terminalKernel; infer_instance
  exact Measure.integral_compProd (μ := physicalLaw D)
    (κ := terminalKernel D q ×ₖ terminalKernel D q) hg

private theorem tr_pair_eval (D : Trial) (q : Level)
    (F : Sample D → Configuration D.N × Configuration D.N → ℝ) :
    ∀ᵐ z ∂physicalLaw D, ∫ a, F z a ∂((terminalKernel D q ×ₖ terminalKernel D q) z) =
      ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ * F z (σ, τ) := by
  have : IsMarkovKernel (terminalKernel D q) := by unfold terminalKernel; infer_instance
  have he := QuantitativeFollowup.vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  filter_upwards [he] with z hz
  rw [Kernel.prod_apply, integral_fintype (Integrable.of_finite (f := F z)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hw : ∀ σ, jointSpinWeight D q z σ = (terminalKernel D q z).real {σ} :=
    fun σ => (congrArg (fun m : Measure (Configuration D.N) => m.real {σ}) hz).symm
  rw [← singleton_prod_singleton, measureReal_prod_prod, hw σ, hw τ]
  rfl

private theorem tr_weight_one (D : Trial) (q : Level) (z : Sample D) :
    ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ = 1 := by
  have h := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.w_sum D q z
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h, one_mul]

private theorem tr_cross_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (ov : ι → ι → ℝ) (c s : ℝ)
    (hw : ∑ σ, ∑ τ, w σ * w τ = 1) (hs : s = ∑ σ, ∑ τ, w σ * w τ * ov σ τ) :
    ∑ σ, ∑ τ, w σ * w τ * (c * (ov σ τ - s)) = 0 := by
  have e : ∀ σ τ, w σ * w τ * (c * (ov σ τ - s)) =
      c * (w σ * w τ * ov σ τ) - (c * s) * (w σ * w τ) := fun σ τ => by ring
  have A : ∑ σ, ∑ τ, c * (w σ * w τ * ov σ τ) = c * ∑ σ, ∑ τ, w σ * w τ * ov σ τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
  have B : ∑ σ, ∑ τ, (c * s) * (w σ * w τ) = (c * s) * ∑ σ, ∑ τ, w σ * w τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
  simp only [e, Finset.sum_sub_distrib]
  rw [A, B, hw, ← hs]
  ring

private theorem tr_const_sum (D : Trial) (q : Level) (z : Sample D) (c : ℝ) :
    ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ * c = c := by
  simp only [← Finset.sum_mul, tr_weight_one D q z, one_mul]

private theorem tr_self_ae (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    ∀ᵐ z ∂physicalLaw D, selfOverlap D q z =
      ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
        QuantitativePaper.overlap D.N σ τ := by
  filter_upwards [SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.w_mean D hρ q] with z hz
  exact SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.self_eq D q z hz

private theorem tr_mean_eq (D : Trial) (ht : oldTime D < 1) (H : ℝ) (q : Level) :
    SKSharp.UpperFlank.clipMeanAt D H q =
      ∫ u : Configuration D.N × Configuration D.N,
        SKUpper.clip H (QuantitativePaper.overlap D.N u.1 u.2 - expectedSelfOverlap D q)
        ∂(anisotropicBinarySpinProbability
          (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht)
          D.profile.val D.s q : Measure (Configuration D.N × Configuration D.N)) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have : IsProbabilityMeasure (replicaLaw D q) := by unfold replicaLaw; infer_instance
  let U : Configuration D.N × Configuration D.N → ℝ := fun a =>
    SKUpper.clip H (QuantitativePaper.overlap D.N a.1 a.2 - expectedSelfOverlap D q)
  have hi : Integrable (fun ω : ForkSample D => U ω.2) (replicaLaw D q) :=
    (Integrable.of_finite : Integrable U ((replicaLaw D q).map Prod.snd)).comp_measurable
      measurable_snd
  refine (?_ : SKSharp.UpperFlank.clipMeanAt D H q = ∫ ω, U ω.2 ∂replicaLaw D q).trans
    (tr_replica_family D ht q U)
  rw [tr_replica_int D q _ hi]
  unfold SKSharp.UpperFlank.clipMeanAt
  apply integral_congr_ae
  filter_upwards [tr_pair_eval D q (fun _ a => U a)] with z hz
  exact hz.symm

private theorem tr_power_cont (D : Trial) (hρ : 0 < D.ρ) (r : ℕ) :
    Continuous (fun q : Level => momentPower D q MomentTest.overlap r) := by
  have ht := tr_ht hρ
  have hov : Continuous (fun x : Level × (Configuration D.N × Configuration D.N) =>
      QuantitativePaper.overlap D.N x.2.1 x.2.2) :=
    (continuous_of_discreteTopology (f := Function.uncurry (QuantitativePaper.overlap D.N))).comp
      continuous_snd
  have hE : Continuous (fun x : Level × (Configuration D.N × Configuration D.N) =>
      expectedSelfOverlap D x.1) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp
      continuous_fst
  have hf : Continuous (fun x : Level × (Configuration D.N × Configuration D.N) =>
      |QuantitativePaper.overlap D.N x.2.1 x.2.2 - expectedSelfOverlap D x.1| ^ r) :=
    ((hov.sub hE).abs).pow r
  have hcont := continuous_integral_probability_family _ hf
    (fun q => anisotropicBinarySpinProbability
      (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht) D.profile.val D.s q)
    (continuous_anisotropicBinarySpinProbability_split
      (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht) D.profile.val D.s)
  refine hcont.congr fun q => ?_
  exact (tr_replica_family D ht q _).symm

private theorem tr_mean_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) :
    Continuous (fun q : Level => SKSharp.UpperFlank.clipMeanAt D H q) := by
  have ht := tr_ht hρ
  have hov : Continuous (fun x : Level × (Configuration D.N × Configuration D.N) =>
      QuantitativePaper.overlap D.N x.2.1 x.2.2) :=
    (continuous_of_discreteTopology (f := Function.uncurry (QuantitativePaper.overlap D.N))).comp
      continuous_snd
  have hE : Continuous (fun x : Level × (Configuration D.N × Configuration D.N) =>
      expectedSelfOverlap D x.1) :=
    (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).comp
      continuous_fst
  have hf : Continuous (fun x : Level × (Configuration D.N × Configuration D.N) =>
      SKUpper.clip H (QuantitativePaper.overlap D.N x.2.1 x.2.2 - expectedSelfOverlap D x.1)) :=
    (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont H).comp (hov.sub hE)
  have hcont := continuous_integral_probability_family _ hf
    (fun q => anisotropicBinarySpinProbability
      (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht) D.profile.val D.s q)
    (continuous_anisotropicBinarySpinProbability_split
      (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht) D.profile.val D.s)
  refine hcont.congr fun q => ?_
  exact (tr_mean_eq D ht H q).symm

private theorem tr_variance_cont (D : Trial) :
    Continuous (fun q : Level => ∫ w, (centeredSelf D q w)^2 ∂physicalLaw D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  refine continuous_of_dominated (F := fun q w => (centeredSelf D q w)^2)
    (bound := fun _ => (1:ℝ)) (fun q => ?_) (fun q => ae_of_all _ fun z => ?_)
    (integrable_const 1) (ae_of_all _ fun z => ?_)
  · have hs : Measurable (fun z : Sample D => selfOverlap D q z) :=
      measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D)
        (oldTimeBound D) q
    exact (((hs.sub measurable_const).pow_const 2)).aestronglyMeasurable
  · have hb : 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 :=
      vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z
    have he : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
      vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hl : -1 ≤ selfOverlap D q z - expectedSelfOverlap D q := by linarith [hb.1, hb.2, he.1, he.2]
    have hu : selfOverlap D q z - expectedSelfOverlap D q ≤ 1 := by linarith [hb.1, hb.2, he.1, he.2]
    change (selfOverlap D q z - expectedSelfOverlap D q) ^ 2 ≤ 1
    nlinarith [hl, hu]
  · have hS : Continuous (fun q : Level => selfOverlap D q z) :=
      ((continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D) (oldTimeBound D)
        z.1).norm.pow 2).div_const _
    have hE : Continuous (expectedSelfOverlap D) :=
      continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
    exact (hS.sub hE).pow 2

private theorem tr_thermal_eq (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    physicalThermalSquare D q =
      momentPower D q MomentTest.overlap 2 - ∫ w, (centeredSelf D q w)^2 ∂physicalLaw D := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have : IsProbabilityMeasure (replicaLaw D q) := by unfold replicaLaw; infer_instance
  have ht := tr_ht hρ
  have hSb : ∀ z : Sample D, 0 ≤ selfOverlap D q z ∧ selfOverlap D q z ≤ 1 := fun z =>
    vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hEb : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hXb : ∀ u : Configuration D.N × Configuration D.N,
      |QuantitativePaper.overlap D.N u.1 u.2| ≤ 1 := fun u =>
    abs_vectorOverlap_le_one D.positiveSize u.1 u.2

  let X : ForkSample D → ℝ := fun ω => QuantitativePaper.overlap D.N ω.2.1 ω.2.2
  let S : ForkSample D → ℝ := fun ω => selfOverlap D q ω.1
  let E : ℝ := expectedSelfOverlap D q
  have hXm : Measurable X :=
    (measurable_of_finite (fun u : Configuration D.N × Configuration D.N =>
      QuantitativePaper.overlap D.N u.1 u.2)).comp measurable_snd
  have hSm : Measurable S :=
    (measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
      q).comp measurable_fst
  have hSb' : ∀ ω, 0 ≤ S ω ∧ S ω ≤ 1 := fun ω => hSb ω.1
  have hXb' : ∀ ω, |X ω| ≤ 1 := fun ω => hXb ω.2
  have hEb' : 0 ≤ E ∧ E ≤ 1 := hEb

  have hSE : ∀ ω, |S ω - E| ≤ 1 := fun ω => abs_le.mpr
    ⟨by linarith [(hSb' ω).1, (hSb' ω).2, hEb'.1, hEb'.2],
      by linarith [(hSb' ω).1, (hSb' ω).2, hEb'.1, hEb'.2]⟩
  have hXS : ∀ ω, |X ω - S ω| ≤ 2 := fun ω => abs_le.mpr
    ⟨by linarith [abs_le.mp (hXb' ω), (hSb' ω).1, (hSb' ω).2],
      by linarith [abs_le.mp (hXb' ω), (hSb' ω).1, (hSb' ω).2]⟩

  have iA : Integrable (fun ω => (X ω - S ω) ^ 2) (replicaLaw D q) := by
    refine tr_int_bdd ((hXm.sub hSm).pow_const 2) 4 fun ω => ?_
    have h := hXS ω
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_le.mp h]
  have iB : Integrable (fun ω => 2 * (S ω - E) * (X ω - S ω)) (replicaLaw D q) := by
    refine tr_int_bdd (((measurable_const.mul (hSm.sub measurable_const))).mul
      (hXm.sub hSm)) 4 fun ω => ?_
    calc |2 * (S ω - E) * (X ω - S ω)|
        = 2 * |S ω - E| * |X ω - S ω| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * 1 * 2 := by gcongr; exacts [hSE ω, hXS ω]
      _ = 4 := by norm_num
  have iC : Integrable (fun ω => (S ω - E) ^ 2) (replicaLaw D q) := by
    refine tr_int_bdd ((hSm.sub measurable_const).pow_const 2) 1 fun ω => ?_
    have h := hSE ω
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_le.mp h]
  have iAB : Integrable (fun ω => (X ω - S ω) ^ 2 + 2 * (S ω - E) * (X ω - S ω))
      (replicaLaw D q) := iA.add iB

  have hsplit : ∫ ω, (X ω - E) ^ 2 ∂replicaLaw D q =
      (∫ ω, (X ω - S ω) ^ 2 ∂replicaLaw D q) +
        (∫ ω, 2 * (S ω - E) * (X ω - S ω) ∂replicaLaw D q) +
        ∫ ω, (S ω - E) ^ 2 ∂replicaLaw D q := by
    have hpt : (fun ω => (X ω - E) ^ 2) =
        fun ω => ((X ω - S ω) ^ 2 + 2 * (S ω - E) * (X ω - S ω)) + (S ω - E) ^ 2 := by
      funext ω; ring
    rw [hpt, integral_add iAB iC, integral_add iA iB]

  have hB0 : ∫ ω, 2 * (S ω - E) * (X ω - S ω) ∂replicaLaw D q = 0 := by
    rw [tr_replica_int D q _ iB]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [tr_pair_eval D q (fun z a =>
        2 * (selfOverlap D q z - E) * (QuantitativePaper.overlap D.N a.1 a.2 - selfOverlap D q z)),
      tr_self_ae D hρ q] with z h1 h2
    have h1' : ∫ a, 2 * (selfOverlap D q z - E) *
        (QuantitativePaper.overlap D.N a.1 a.2 - selfOverlap D q z)
          ∂((terminalKernel D q ×ₖ terminalKernel D q) z) =
        ∑ σ, ∑ τ, jointSpinWeight D q z σ * jointSpinWeight D q z τ *
          (2 * (selfOverlap D q z - E) *
            (QuantitativePaper.overlap D.N σ τ - selfOverlap D q z)) := h1
    show (∫ a, 2 * (S (z, a) - E) * (X (z, a) - S (z, a))
      ∂((terminalKernel D q ×ₖ terminalKernel D q) z)) = 0
    rw [h1']
    exact tr_cross_sum (jointSpinWeight D q z) (fun σ τ => QuantitativePaper.overlap D.N σ τ)
      (2 * (selfOverlap D q z - E)) (selfOverlap D q z) (tr_weight_one D q z) h2

  have hC : ∫ ω, (S ω - E) ^ 2 ∂replicaLaw D q = ∫ w, (centeredSelf D q w)^2 ∂physicalLaw D := by
    rw [tr_replica_int D q _ iC]
    apply integral_congr_ae
    filter_upwards [tr_pair_eval D q (fun z _ => (selfOverlap D q z - E) ^ 2)] with z h1
    have h1' : ∫ a, (selfOverlap D q z - E) ^ 2
        ∂((terminalKernel D q ×ₖ terminalKernel D q) z) = (selfOverlap D q z - E) ^ 2 := by
      rw [h1]
      exact tr_const_sum D q z _
    exact h1'
  have hm2 : momentPower D q MomentTest.overlap 2 = ∫ ω, (X ω - E) ^ 2 ∂replicaLaw D q := by
    show ∫ z, |QuantitativePaper.overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q| ^ 2
      ∂replicaLaw D q = _
    exact integral_congr_ae (ae_of_all _ fun ω => sq_abs _)
  have hA : (∫ ω, (X ω - S ω) ^ 2 ∂replicaLaw D q) = physicalThermalSquare D q := rfl
  linarith [hsplit, hm2, hA, hB0, hC]

private theorem tr_thermal_cont (D : Trial) (hρ : 0 < D.ρ) :
    Continuous (fun q : Level => physicalThermalSquare D q) :=
  ((tr_power_cont D hρ 2).sub (tr_variance_cont D)).congr fun q => (tr_thermal_eq D hρ q).symm

private theorem tr_curve_cont (d : SKSharp.Long.Row) :
    Continuous (fun p : Level => rightCurvature d.D (varianceMap d.D p)) := by
  have hβ : 1 < d.D.β := by rw [d.hDB]; exact d.hβ
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hCDF : ContinuousOn (Paper.parisiCDF (imageProfile d.D)) (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr d.geo.mass.2.2.2.2.1
  have hK : Continuous (rightCurvature d.D) :=
    ((actualCurvatureRightCurvatureTrace_of_deps actualCurvatureCurvatureInterval d.D.β hβ
      (scalarSpeed d.D) (SKSharp.speedBounds d.D hN) (imageProfile d.D)).2 hCDF).1
  obtain ⟨e, he⟩ := d.geo.clock.2.2.2.1
  have hV : Continuous (varianceMap d.D) := by
    have hfun : varianceMap d.D = fun q => e q := funext fun q => (he q).symm
    rw [hfun]
    exact e.continuous
  exact hK.comp hV

public theorem TaylorRegular : SKSharp.Long.Taylor.RegularStatement := by
  intro _ d _
  have hρ : 0 < d.D.ρ := d.ht.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (tr_mean_cont d.D hρ d.H).continuousOn
  · exact (tr_curve_cont d).continuousOn
  · exact (tr_thermal_cont d.D hρ).continuousOn
  · exact (tr_variance_cont d.D).continuousOn
  · intro k
    exact (tr_power_cont d.D hρ k).continuousOn

end
end SKSharp.Long.Proofs
