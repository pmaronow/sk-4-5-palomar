module
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Statements.II.RestartInnovationFiniteEventV2
public import FourPapersCommon.LocalExponentialScoreIntegral
public import FourPapersCommon.ConditionalPullback
public import QuantitativePaper.VectorCoordinateSmooth
public import QuantitativePaper.VectorTailScoreBounds
public import QuantitativePaper.VectorJointResponseSquareInterval
public import QuantitativeFollowup.AnisotropicRestartLevelContinuity
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass.Targets FourPapersCommon StochasticCalculus
open scoped BigOperators ENNReal NNReal Topology ContDiff

namespace SKUpper.W.K_II_13_1_constantV2_19f1171b5101

theorem covariance_norm_le {Ω V : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P : Measure Ω) [IsFiniteMeasure P] (m : MeasurableSpace Ω)
    {f : Ω → ℝ} {v : Ω → V} (hf : Integrable f P) (hv : Integrable v P)
    (hf0 : ∀ ω₀, 0 ≤ f ω₀) (hf1 : ∀ ω₀, f ω₀ ≤ 1) (hv1 : ∀ ω₀, ‖v ω₀‖ ≤ 1) :
    ∀ᵐ ω₀ ∂P, ‖P[(fun u => f u • v u) | m] ω₀ - P[f | m] ω₀ • P[v | m] ω₀‖
      ≤ 2 * P[f | m] ω₀ := by
  have hfv : Integrable (fun ω₀ => f ω₀ • v ω₀) P :=
    hv.bdd_smul 1 hf.aestronglyMeasurable (.of_forall fun ω₀ => by
      rw [Real.norm_of_nonneg (hf0 ω₀)]
      exact hf1 ω₀)
  have hn : (fun ω₀ => ‖P[(fun u => f u • v u) | m] ω₀‖) ≤ᵐ[P] P[f | m] :=
    (norm_condExp_le (m := m) (μ := P) _).trans (condExp_mono hfv.norm hf (.of_forall fun ω₀ => by
      change ‖f ω₀ • v ω₀‖ ≤ f ω₀
      rw [norm_smul, Real.norm_of_nonneg (hf0 ω₀)]
      exact mul_le_of_le_one_right (hf0 ω₀) (hv1 ω₀)))
  have hb := ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) (μ := P) (.of_forall hv1)
  have hnonneg := condExp_nonneg (m := m) (μ := P) (f := f) (.of_forall hf0)
  filter_upwards [hn, hb, hnonneg] with ω₀ hn hb hnonneg
  calc
    _ ≤ ‖P[(fun u => f u • v u) | m] ω₀‖ + ‖P[f | m] ω₀ • P[v | m] ω₀‖ := norm_sub_le _ _
    _ ≤ P[f | m] ω₀ + P[f | m] ω₀ := by
      rw [norm_smul, Real.norm_of_nonneg hnonneg]
      exact add_le_add hn (mul_le_of_le_one_right hnonneg hb)
    _ = _ := (two_mul _).symm

def normalizedSpin {N : ℕ} (σ : Configuration N) : Field N :=
  WithLp.toLp 2 (fun i => Paper.spinSign (σ i) / Real.sqrt N)

theorem norm_normalizedSpin {N : ℕ} (hN : 0 < N) (σ : Configuration N) :
    ‖normalizedSpin σ‖ = 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : ‖normalizedSpin σ‖ ^ 2 = (1 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin N, (Paper.spinSign (σ i) / Real.sqrt N)^2) = 1
    simp only [div_pow, ← sq_abs (Paper.spinSign (σ _)), Paper.abs_spinSign, one_pow,
      Real.sq_sqrt hn.le, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ 1 (ne_of_gt hn)
  nlinarith [norm_nonneg (normalizedSpin σ)]

theorem indicator_bounds {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (E : Ω → Configuration D.N → Bool) (ω₀ : Ω) :
    0 ≤ X.eventIndicator E ω₀ ∧ X.eventIndicator E ω₀ ≤ 1 := by
  unfold ElapsedExperiment.eventIndicator
  split <;> norm_num

theorem const_event_integrable {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (s : Configuration D.N → Bool) :
    Integrable (X.eventIndicator (fun _ => s)) (X.law : Measure Ω).completion := by
  have hm : Measurable (X.eventIndicator (fun _ => s)) :=
    (measurable_of_finite (fun σ : Configuration D.N => if s σ then (1 : ℝ) else 0)).comp
      (measurable_snd.comp hX.1)
  change Integrable _ ((X.law : Measure Ω).completion)
  have : IsFiniteMeasure (X.law : Measure Ω).completion := ⟨measure_lt_top (X.law : Measure Ω) univ⟩
  exact Integrable.of_bound (hm.nullMeasurable (μ := (X.law : Measure Ω))).measurable'.aestronglyMeasurable 1
    (.of_forall fun ω₀ => by
      rw [Real.norm_of_nonneg (indicator_bounds X _ ω₀).1]
      exact (indicator_bounds X _ ω₀).2)

theorem eventCovariance_version {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level) (hX : X.IsCompatible a)
    (s : Configuration D.N → Bool) (q : Level) :
    ∃ K : Ω → Field D.N, Integrable K (X.law : Measure Ω).completion ∧
      (∀ i, (fun ω₀ => K ω₀ i) =ᵐ[(X.law : Measure Ω)] X.eventCovariance a q (fun _ => s) i) ∧
      ∀ᵐ ω₀ ∂(X.law : Measure Ω), ‖K ω₀‖ ≤
        2 * X.project a q (X.eventIndicator (fun _ => s)) ω₀ := by
  let P := (X.law : Measure Ω)
  let μ : Measure (NullMeasurableSpace Ω P) := P.completion
  have : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  have hf : Integrable (X.eventIndicator (fun _ => s)) μ := const_event_integrable X a hX s
  let v : NullMeasurableSpace Ω P → Field D.N := fun ω₀ => normalizedSpin (X.sample ω₀).2
  let f : NullMeasurableSpace Ω P → ℝ := X.eventIndicator (fun _ => s)
  have hv1 (ω₀ : Ω) : ‖v ω₀‖ ≤ 1 := (norm_normalizedSpin D.positiveSize _).le
  have hv : Integrable v μ := by
    have hm : Measurable (fun ω₀ : Ω => v ω₀) :=
      (measurable_of_finite (@normalizedSpin D.N)).comp (measurable_snd.comp hX.1)
    exact Integrable.of_bound (hm.nullMeasurable (μ := P)).measurable'.aestronglyMeasurable
      1 (.of_forall hv1)
  change Integrable f μ at hf
  have hf0 (ω₀ : Ω) : 0 ≤ f ω₀ := (indicator_bounds X _ ω₀).1
  have hf1 (ω₀ : Ω) : f ω₀ ≤ 1 := (indicator_bounds X _ ω₀).2
  have hfv : Integrable (fun ω₀ => f ω₀ • v ω₀) μ :=
    hv.bdd_smul 1 hf.aestronglyMeasurable (.of_forall fun ω₀ => by
      rw [Real.norm_of_nonneg (hf0 ω₀)]
      exact hf1 ω₀)
  let K : Ω → Field D.N := fun ω₀ =>
    μ[(fun u => f u • v u) | X.past a q] ω₀ -
      μ[f | X.past a q] ω₀ • μ[v | X.past a q] ω₀
  refine ⟨K, ?_, ?_, covariance_norm_le μ (X.past a q) hf hv hf0 hf1 hv1⟩
  · have hf' : Integrable (μ[f | X.past a q]) μ := integrable_condExp
    have hv' : Integrable (μ[v | X.past a q]) μ := integrable_condExp
    have hvb : ∀ᵐ ω₀ ∂μ, ‖μ[v | X.past a q] ω₀‖ ≤ 1 :=
      ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall hv1)
    exact (integrable_condExp (μ := μ) (m := X.past a q) (f := fun ω₀ => f ω₀ • v ω₀)).sub
      (hf'.smul_bdd 1 hv'.aestronglyMeasurable hvb)
  · intro i
    have h1 := (EuclideanSpace.proj i).comp_condExp_comm (m := X.past a q) hfv
    have h2 := (EuclideanSpace.proj i).comp_condExp_comm (m := X.past a q) hv
    change ∀ᵐ ω₀ ∂P.completion, K ω₀ i = X.eventCovariance a q (fun _ => s) i ω₀
    filter_upwards [h1, h2] with ω₀ h1 h2
    change (μ[(fun u => f u • v u) | X.past a q] ω₀) i -
      μ[f | X.past a q] ω₀ * (μ[v | X.past a q] ω₀) i = _
    rw [show (μ[(fun u => f u • v u) | X.past a q] ω₀) i =
      X.project a q (fun u => f u * X.spinCoordinate i u) ω₀ from h1,
      show (μ[v | X.past a q] ω₀) i = X.project a q (X.spinCoordinate i) ω₀ from h2]
    rfl

theorem elapsed_ae_ge (a b : Level) :
    ∀ᵐ z ∂elapsedMeasure a b, a ≤ z := by
  unfold elapsedMeasure
  apply (ae_map_iff continuous_projIcc.measurable.aemeasurable measurableSet_Ici).2
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.1, hr.2.trans b.property.2⟩
  change (a : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ)
  rw [projIcc_of_mem _ h01]
  exact hr.1

theorem future_mass (D : Trial) (z : Level) :
    (freeMeasure D).real (Ioi z) = 1 - cdf D z := by
  have hμ := root_add_parisiFreeMeasure D.profile.val D.s
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ D.profile.property
  have h0 : zeroOverlap ∉ Ioi z := not_lt_of_ge z.property.1
  have he := congrArg (fun ν : Measure Level => ν (Ioi z)) hμ
  rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
    Set.indicator_of_notMem h0, smul_zero, zero_add] at he
  have h := measureReal_add_measureReal_compl (μ := (D.profile.val : Measure Level))
    (s := Iic z) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at h
  change cdf D z + (D.profile.val : Measure Level).real (Ioi z) = 1 at h
  rw [show (freeMeasure D).real (Ioi z) = (D.profile.val : Measure Level).real (Ioi z) from
    congrArg ENNReal.toReal he]
  linarith

theorem norm_weighted_score {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (a b : Level)
    {C : Level × Ω → Field D.N} {J : Level × Level × Ω → Field D.N}
    {B : Level × Ω → ℝ} (hCm : Measurable C) (hJm : Measurable J) (hBm : Measurable B)
    (hC : ∀ z, a ≤ z → ∀ᵐ ω₀ ∂P, ‖C (z, ω₀)‖ ≤ B (z, ω₀))
    (hJ : ∀ z, a ≤ z → ∀ r, z < r → ∀ᵐ ω₀ ∂P, ‖J (z, r, ω₀)‖ ≤ B (z, ω₀)) :
    ∀ᵐ u ∂(elapsedMeasure a b).prod P,
      ‖cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D‖ ≤ B u := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let T (u : Level × Ω) := ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D
  have hT : Measurable T := by
    let G (v : (Level × Ω) × Level) : Field D.N :=
      if v.1.1 < v.2 then J (v.1.1, v.2, v.1.2) else 0
    have hG : Measurable G := Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
      (hJm.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
      measurable_const
    have he (u : Level × Ω) : T u = ∫ r, G (u, r) ∂freeMeasure D := by
      dsimp only [T]
      rw [← integral_indicator measurableSet_Ioi]
      rfl
    rw [show T = (fun u => ∫ r, G (u, r) ∂freeMeasure D) from funext he]
    exact hG.stronglyMeasurable.integral_prod_right'.measurable
  have hCDF : Measurable (fun u : Level × Ω => cdf D u.1) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp
      (measurable_subtype_coe.comp measurable_fst)
  change ∀ᵐ u ∂(elapsedMeasure a b).prod P, ‖cdf D u.1 • C u + T u‖ ≤ B u
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_le ((hCDF.smul hCm).add hT).norm hBm)).2 ?_
  filter_upwards [elapsed_ae_ge a b] with z hz
  have hJb : ∀ᵐ ω₀ ∂P, ∀ᵐ r ∂(freeMeasure D).restrict (Ioi z), ‖J (z, r, ω₀)‖ ≤ B (z, ω₀) := by
    have hl : Measurable (fun u : Level × Ω => ‖J (z, u.1, u.2)‖) :=
      (hJm.comp ((measurable_const (a := z)).prodMk measurable_id)).norm
    have hr : Measurable (fun u : Level × Ω => B (z, u.2)) :=
      hBm.comp ((measurable_const (a := z)).prodMk measurable_snd)
    refine (Measure.ae_ae_comm (μ := (freeMeasure D).restrict (Ioi z)) (ν := P)
      (p := fun r ω₀ => ‖J (z, r, ω₀)‖ ≤ B (z, ω₀)) (measurableSet_le hl hr)).1 ?_
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) (measurableSet_Ioi (a := z))] with r hr
    exact hJ z hz r hr
  filter_upwards [hC z hz, hJb] with ω₀ hCω₀ hJω₀
  have htail := norm_integral_le_of_norm_le_const hJω₀
  rw [measureReal_restrict_apply_univ, future_mass] at htail
  have h0 : 0 ≤ cdf D z := Paper.parisiCDF_nonneg D.profile.val z
  calc
    _ ≤ ‖cdf D z • C (z, ω₀)‖ + ‖T (z, ω₀)‖ := norm_add_le _ _
    _ ≤ cdf D z * B (z, ω₀) + B (z, ω₀) * (1 - cdf D z) := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact add_le_add (mul_le_mul_of_nonneg_left hCω₀ h0) htail
    _ = _ := by ring

theorem strictFutureCoefficientNormBound {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a b : Level) (hX : X.IsCompatible a)
    (s : Configuration D.N → Bool)
    (F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω))))
    (hF : ∀ q, F q = X.past a (max a q))
    (p : Level → Ω → ℝ) (hpm : Measurable (Function.uncurry p))
    (hp : ∀ q, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q (X.eventIndicator (fun _ => s)))
    (C : Level × Ω → Field D.N) (J : Level × Level × Ω → Field D.N)
    (hCm : Measurable C) (hJm : Measurable J)
    (hC : ∀ z, a ≤ z → ∀ i : Fin D.N,
      (fun ω₀ => C (z, ω₀) i) =ᵐ[(X.law : Measure Ω)] X.eventCovariance a z (fun _ => s) i)
    (hJ : ∀ z r, a ≤ z → z < r → ∀ i : Fin D.N,
      (fun ω₀ => J (z, r, ω₀) i) =ᵐ[(X.law : Measure Ω)]
        X.project a z (X.eventCovariance a r (fun _ => s) i)) :
    ∀ᵐ u ∂(elapsedMeasure a b).prod (X.law : Measure Ω),
      ‖Real.sqrt (clockMass D.N D.β D.ρ) •
        (cdf D u.1 • C u + ∫ r in Ioi u.1, J (u.1, r, u.2) ∂freeMeasure D)‖ ≤
        2 * Real.sqrt (clockMass D.N D.β D.ρ) * p u.1 u.2 := by
  let P := (X.law : Measure Ω)
  let μ : Measure (NullMeasurableSpace Ω P) := P.completion
  have : IsFiniteMeasure μ := ⟨measure_lt_top P univ⟩
  let f := X.eventIndicator (fun _ => s)
  have hF' (q : Level) (hq : a ≤ q) : F q = X.past a q := by
    rw [hF, max_eq_right hq]
  have hproject (q : Level) (hq : a ≤ q) (g : Ω → ℝ) :
      X.project a q g = μ[g | F q] := by
    change μ[g | X.past a q] = μ[g | F q]
    exact congrArg (fun G : MeasurableSpace (NullMeasurableSpace Ω P) =>
      μ[g | G]) (hF' q hq).symm
  have hc (z : Level) (hz : a ≤ z) : ∀ᵐ ω₀ ∂P, ‖C (z, ω₀)‖ ≤ 2 * p z ω₀ := by
    obtain ⟨K, _, hK, hKb⟩ := eventCovariance_version X a hX s z
    filter_upwards [ae_all_iff.2 (hC z hz), ae_all_iff.2 hK, hKb, hp z hz] with ω₀ hc hk hb hpω₀
    have he : C (z, ω₀) = K ω₀ := by
      ext i
      exact (hc i).trans (hk i).symm
    simpa only [he, hpω₀] using hb
  have hj (z : Level) (hz : a ≤ z) (r : Level) (hr : z < r) :
      ∀ᵐ ω₀ ∂P, ‖J (z, r, ω₀)‖ ≤ 2 * p z ω₀ := by
    obtain ⟨K, hKi, hK, hKb⟩ := eventCovariance_version X a hX s r
    have hJ' (i : Fin D.N) :
        (fun ω₀ => J (z, r, ω₀) i) =ᵐ[P] fun ω₀ => (μ[K | F z] ω₀) i := by
      let L : Field D.N →L[ℝ] ℝ := EuclideanSpace.proj i
      have hcomp := L.comp_condExp_comm (m := F z) hKi
      refine (hJ z r hz hr i).trans (?_ : _ =ᵐ[P] _)
      rw [hproject z hz]
      exact (condExp_congr_ae (μ := μ) (m := F z) (hK i).symm).trans hcomp.symm
    let H (ω₀ : NullMeasurableSpace Ω P) := μ[f | F r] ω₀
    have hkb : ∀ᵐ ω₀ ∂μ, ‖K ω₀‖ ≤ 2 * H ω₀ := by
      unfold H
      rw [hF' r (hz.trans hr.le)]
      exact hKb
    have hmono := condExp_mono (m := F z) hKi.norm (integrable_condExp.const_mul (2 : ℝ)) hkb
    have hmul := condExp_smul (μ := μ) (2 : ℝ) H (F z)
    have htower := condExp_condExp_of_le (α := NullMeasurableSpace Ω P)
      (μ := μ) (f := fun ω₀ => f ω₀) (F.mono hr.le) (F.le r)
    filter_upwards [ae_all_iff.2 hJ', norm_condExp_le (m := F z) (μ := μ) K,
      hmono, hmul, htower, hp z hz] with ω₀ hj hn hm hs ht hpω₀
    have he : J (z, r, ω₀) = μ[K | F z] ω₀ := by
      ext i
      exact hj i
    rw [he, hpω₀]
    refine hn.trans (hm.trans_eq (hs.trans (congrArg (2 * ·) ?_)))
    rw [hproject z hz]
    exact ht
  filter_upwards [norm_weighted_score P a b hCm hJm (hpm.const_mul 2) hc hj] with u hu
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change _ ≤ 2 * p u.1 u.2 at hu
  exact (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans_eq (by ring)

end SKUpper.W.K_II_13_1_constantV2_19f1171b5101
