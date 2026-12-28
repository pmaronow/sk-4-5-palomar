module
public import SKUpper.Statements.III.SingleForkRankChartsV4
import all SKUpper.Assemblies.III.SingleForkPrimitiveV3
import all SKUpper.Assemblies.III.SingleForkPrimitiveV2
public import SKUpper.Statements.II.ReceivingRuleProjectionParts

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
namespace SKUpper
open QuantitativePaper QuantitativeFollowup

private theorem l2_product_integral_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (g x)^2 ∂μ) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (h2.symm ▸ hf) (h2.symm ▸ hg)
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [abs_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

private theorem freeRanks_mass_le_one (D : Trial) : freeRanks D.s univ ≤ 1 := by
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_le_one.mpr (by linarith [D.floorRange.1])

private theorem rankTuple_marginal_le (D : Trial) {n : ℕ} (S : Set (Fin n → ℝ)) (i : Fin n) :
    ((Measure.pi (fun _ : Fin n => freeRanks D.s)).restrict S).map
      (fun t => freeQuantile D (t i)) ≤ freeMeasure D := by
  let _ : IsFiniteMeasure (freeRanks D.s) :=
    ⟨(freeRanks_mass_le_one D).trans_lt ENNReal.one_lt_top⟩
  let μ := Measure.pi (fun _ : Fin n => freeRanks D.s)
  have heval : Measurable (Function.eval i : (Fin n → ℝ) → ℝ) := measurable_pi_apply i
  have hq : Measurable (freeQuantile D) :=
    parisiFreeQuantile_measurable D.profile.val D.s
  have hproj : μ.map (Function.eval i) ≤ freeRanks D.s := by
    rw [Measure.pi_map_eval]
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      _ ≤ 1 * freeRanks D.s s :=
        mul_le_mul' (Finset.prod_le_one fun j _ => freeRanks_mass_le_one D) le_rfl
      _ = _ := one_mul _
  change ((μ.restrict S).map (freeQuantile D ∘ Function.eval i)) ≤ _
  change _ ≤ parisiFreeMeasure D.profile.val D.s
  rw [← Measure.map_map hq heval, ← parisiFreeQuantile_printed_open_map D.profile.val D.s]
  exact Measure.map_mono ((Measure.map_mono Measure.restrict_le_self heval).trans hproj) hq

def singleForkProjectionOfFixedTerminalsV4 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration Level m)
    {Z W : Ω → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) : SingleForkProjectionTerm where
  Ω := Ω
  measurableSpace := m
  law := P
  finite := inferInstance
  filtration := fun t => F (projIcc 0 1 zero_le_one t)
  monotone := F.mono'.comp (monotone_projIcc zero_le_one)
  subfield := fun t => F.le (projIcc 0 1 zero_le_one t)
  left := hZ.toLp Z
  right := hW.toLp W

theorem singleForkFixedTerminals_projection_valueV4 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration Level m)
    {Z W : Ω → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) (q : Level) :
    (singleForkProjectionOfFixedTerminalsV4 P F hZ hW).value (q : ℝ) = covarianceProductOn P F Z W q := by
  have h (r : Level) :
      inner ℝ (condExpL2 ℝ ℝ (F.le r) (hZ.toLp Z) : Lp ℝ 2 P)
        (condExpL2 ℝ ℝ (F.le r) (hW.toLp W) : Lp ℝ 2 P) =
      covarianceProductOn P F Z W r := by
    rw [MeasureTheory.L2.inner_def]
    unfold covarianceProductOn
    apply integral_congr_ae
    filter_upwards [hZ.condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le r),
      hW.condExpL2_ae_eq_condExp (𝕜 := ℝ) (F.le r)] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]
  let r := projIcc 0 1 zero_le_one (q : ℝ)
  exact (h r).trans (congrArg (covarianceProductOn P F Z W) (projIcc_of_mem _ q.property))

theorem singleForkFixedTerminals_projection_budgetV4 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Filtration Level m)
    {Z W : Ω → ℝ} (hZ : MemLp Z 2 P) (hW : MemLp W 2 P) :
    (singleForkProjectionOfFixedTerminalsV4 P F hZ hW).budget = lpNorm Z 2 P * lpNorm W 2 P := by
  change ‖hZ.toLp Z‖ * ‖hW.toLp W‖ = _
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm]

private theorem rankNorm_integrable {reuse : Bool} (R : SingleForkRankChartV4 reuse)
    (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (R.normPrice D) (R.law D) ∧
      (∫ t, R.normPrice D t ∂(R.law D)) ≤ defect D := by
  have ht : oldTime D < 1 := sub_lt_self _ hρ
  let w := singleForkReplicaDefectV4 D
  have hw : Measurable w := measurable_vectorConditionalReplicaDefect D.positiveSize
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht
  have hi : Integrable w (freeMeasure D) :=
    integrable_vectorInterpolationDefect D.positiveSize D.profile.val D.s D.β _ D.positiveBeta.ne' ht
  have hn (q : Level) : 0 ≤ w q := (vectorConditionalReplicaDefect_bounds D.positiveSize _ _ _ _ _ _).1
  let test (i : Fin R.ranks) (t : Fin R.ranks → ℝ) := Real.sqrt (w (freeQuantile D (t i)))
  have htest (i : Fin R.ranks) :
      MemLp (test i) 2 (R.law D) ∧ (∫ t, (test i t)^2 ∂(R.law D)) ≤ defect D := by
    let eval (t : Fin R.ranks → ℝ) := freeQuantile D (t i)
    have hm : Measurable eval :=
      (parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply i)
    have hmap : (R.law D).map eval ≤ freeMeasure D := rankTuple_marginal_le D R.mask i
    have hsq : (fun t => (test i t)^2) = w ∘ eval :=
      funext fun t => Real.sq_sqrt (hn (eval t))
    refine ⟨(memLp_two_iff_integrable_sq ((hw.comp hm).sqrt.aestronglyMeasurable)).2 ?_, ?_⟩
    · change Integrable (fun t => (test i t)^2) (R.law D)
      rw [hsq]
      exact (hi.mono_measure hmap).comp_measurable hm
    · rw [hsq]
      calc
        _ = ∫ q, w q ∂(R.law D).map eval :=
          (integral_map hm.aemeasurable hw.aestronglyMeasurable).symm
        _ ≤ ∫ q, w q ∂freeMeasure D := integral_mono_measure hmap (.of_forall hn) hi
        _ = defect D := rfl
  obtain ⟨h₁, hI₁⟩ := htest R.first
  obtain ⟨h₂, hI₂⟩ := htest R.second
  have hdef : 0 ≤ defect D :=
    vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  refine ⟨h₁.integrable_mul h₂, ?_⟩
  calc
    _ ≤ |∫ t, test R.first t * test R.second t ∂(R.law D)| := le_abs_self _
    _ ≤ Real.sqrt (∫ t, (test R.first t)^2 ∂(R.law D)) *
        Real.sqrt (∫ t, (test R.second t)^2 ∂(R.law D)) := l2_product_integral_abs_le h₁ h₂
    _ ≤ Real.sqrt (defect D) * Real.sqrt (defect D) :=
      mul_le_mul (Real.sqrt_le_sqrt hI₁) (Real.sqrt_le_sqrt hI₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = defect D := Real.mul_self_sqrt hdef

private def rankProjectionIntegral {reuse : Bool} (R : SingleForkRankChartV4 reuse) (D : Trial) :
    SingleForkTupleProjectionIntegral := by
  let _ : IsFiniteMeasure (freeRanks D.s) :=
    ⟨(freeRanks_mass_le_one D).trans_lt ENNReal.one_lt_top⟩
  exact ⟨Fin R.ranks → ℝ, inferInstance, R.law D,
    (inferInstance : IsFiniteMeasure ((Measure.pi (fun _ : Fin R.ranks => freeRanks D.s)).restrict R.mask)),
    R.pieceCount, R.piece⟩

private theorem rankChart_bound (moving : MovingForkVariationStatement) {reuse : Bool}
    (R : SingleForkRankChartV4 reuse) (D : Trial) (hρ : 0 < D.ρ) (hR : R.control D) :
    let f := fun q => ∫ t, R.value q t ∂(R.law D)
    (∀ q ∈ physicalInterior, |f q| ≤ R.coefficientCap * defect D) ∧
      eVariationOn f physicalInterior ≤ ENNReal.ofReal (R.coefficientCap * defect D) := by
  intro f
  let A := rankProjectionIntegral R D
  obtain ⟨hQ, hprice⟩ := rankNorm_integrable R D hρ
  obtain ⟨hbudget, hvalue, hnorm, hcoef⟩ := hR
  have hBn (t : Fin R.ranks → ℝ) : 0 ≤ R.budget t :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (add_nonneg (R.piece t i).amplitude_nonneg (R.piece t i).variation_nonneg)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hle : ∀ᵐ t ∂(R.law D), R.budget t ≤ R.coefficientCap * R.normPrice D t := by
    filter_upwards [hnorm, hcoef] with t hn hc
    change (∑ i, (R.piece t i).budget) ≤ _
    calc
      _ ≤ ∑ i, ((R.piece t i).scalarAmplitude + (R.piece t i).scalarVariation) * R.normPrice D t :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i)
          (add_nonneg (R.piece t i).amplitude_nonneg (R.piece t i).variation_nonneg)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hBI : Integrable R.budget (R.law D) := by
    apply (hQ.const_mul R.coefficientCap).mono' hbudget
    filter_upwards [hle] with t ht
    rwa [Real.norm_of_nonneg (hBn t)]
  refine tupleProjectionIntegral_le moving A hBI (fun q hq => ⟨?_, rfl⟩) ?_
  · exact hBI.mono' (hvalue q hq) (.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact tupleProjection_abs_le moving A hq t)
  · change (∫ t, R.budget t ∂(R.law D)) ≤ _
    calc
      _ ≤ ∫ t, R.coefficientCap * R.normPrice D t ∂(R.law D) :=
        integral_mono_ae hBI (hQ.const_mul _) hle
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hprice R.coefficientCap_nonneg

private theorem fixedRankCharts_bound (moving : MovingForkVariationStatement) {reuse : Bool}
    {D : Trial} (hρ : 0 < D.ρ) (S : SingleForkRealizedSourceV4 D) {B : ℝ} {n : ℕ}
    (R : Fin n → SingleForkRankChartV4 reuse) (hR : ∀ i, (R i).control D)
    (hC : (∑ i, (R i).coefficientCap) ≤ B)
    (heq : ∀ q ∈ physicalInterior,
      S.freshComponent reuse q = ∑ i, ∫ t, (R i).value q t ∂((R i).law D)) :
    (∀ q ∈ physicalInterior, |S.freshComponent reuse q| ≤ B * defect D) ∧
      eVariationOn (S.freshComponent reuse) physicalInterior ≤ ENNReal.ofReal (B * defect D) := by
  let f (i : Fin n) (q : Level) := ∫ t, (R i).value q t ∂((R i).law D)
  have hn : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _
  have h (i : Fin n) := rankChart_bound moving (R i) D hρ (hR i)
  have htotal : (∑ i, (R i).coefficientCap * defect D) ≤ B * defect D := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hC hn
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [heq q hq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (h i).1 q hq).trans htotal)
  · rw [eVariationOn.congr heq]
    calc
      _ ≤ ∑ i, eVariationOn (f i) physicalInterior := variation_sum_le _ Finset.univ f
      _ ≤ ∑ i, ENNReal.ofReal ((R i).coefficientCap * defect D) :=
        Finset.sum_le_sum fun i _ => (h i).2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (R i).coefficientCap_nonneg hn]
        exact ENNReal.ofReal_le_ofReal htotal

theorem singleForkStationaritySingleSourcePrimitiveV4_of_deps
    (clock : VarianceMapTransportStatement) (moving : MovingForkVariationStatement)
    (inner : Marked.SingleForkMaskedInnerSectionsV4) (outer : Marked.SingleForkMaskedOuterSectionsV4)
    (binding : SingleForkBothFreshAlignmentV4Statement)
    (distinct : SingleForkDistinctFixedRankChartsV4Statement)
    (reused : SingleForkReusedFixedRankChartsV4Statement) :
    SingleForkStationaritySingleSourcePrimitiveStatement := by
  apply singleForkStationaritySingleSourcePrimitive_of_interior_bound clock
  intro β hβ
  obtain ⟨C₀, hC₀, N₀, h₀⟩ := distinct β hβ
  obtain ⟨C₁, hC₁, N₁, h₁⟩ := reused β hβ
  refine ⟨2 * (C₀ + C₁), 0, by positivity, le_rfl, max N₀ N₁, ?_⟩
  intro D K tag hβD hN htag hD
  obtain ⟨S, hBinding⟩ := binding D K tag htag hD
  obtain ⟨n₀, R₀, hR₀, hc₀, he₀⟩ := h₀ D K tag hβD ((le_max_left _ _).trans hN) htag hD S
  obtain ⟨n₁, R₁, hR₁, hc₁, he₁⟩ := h₁ D K tag hβD ((le_max_right _ _).trans hN) htag hD S
  have hgeom : VarianceClockGeometry D := by
    have h := clock D K tag hD
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact h.1
    | middle => exact h.1
  obtain ⟨hp₀, hv₀⟩ := fixedRankCharts_bound moving hgeom.1.1 S R₀ hR₀ hc₀ he₀
  obtain ⟨hp₁, hv₁⟩ := fixedRankCharts_bound moving hgeom.1.1 S R₁ hR₁ hc₁ he₁
  have he (q : Level) (hq : q ∈ physicalInterior) :
      oneOriginalBothFreshQuadratic D q = S.freshComponent false q + S.freshComponent true q :=
    (hBinding hq).trans (Marked.singleForkBothFresh_eq_add_onV4 (S.appends q)
      (Marked.singleForkRealizedSectionsV4 inner outer D K tag htag hD q hq S.choices S.realized false)
      (Marked.singleForkRealizedSectionsV4 inner outer D K tag htag hD q hq S.choices S.realized true))
  have hn : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _
  let B := (C₀ + C₁) * defect D
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv : eVariationOn (fun q => -oneOriginalBothFreshQuadratic D q) physicalInterior ≤ ENNReal.ofReal B := by
    have hneg : eVariationOn (fun q => -oneOriginalBothFreshQuadratic D q) physicalInterior =
        eVariationOn (oneOriginalBothFreshQuadratic D) physicalInterior := by
      simp only [eVariationOn, edist_neg_neg]
    rw [hneg, eVariationOn.congr he]
    refine (variation_add_le (S.freshComponent false) (S.freshComponent true)).trans ?_
    dsimp [B]
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg hC₀.le hn) (mul_nonneg hC₁.le hn)]
    exact add_le_add hv₀ hv₁
  dsimp only
  intro q hq
  have hp : |oneOriginalBothFreshQuadratic D q| ≤ B := by
    rw [he q hq]
    exact (abs_add_le _ _).trans ((add_le_add (hp₀ q hq) (hp₁ q hq)).trans_eq (add_mul _ _ _).symm)
  simp only [abs_neg, Real.rpow_zero, mul_one]
  calc
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add (ENNReal.ofReal_le_ofReal hp) hv
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add hB hB]
      apply ENNReal.ofReal_le_ofReal
      have hpad : defect D ≤ paddedDefect D := le_add_of_nonneg_right (sq_nonneg _)
      dsimp [B]
      nlinarith only [mul_le_mul_of_nonneg_left hpad (show 0 ≤ C₀ + C₁ by positivity)]

end SKUpper
