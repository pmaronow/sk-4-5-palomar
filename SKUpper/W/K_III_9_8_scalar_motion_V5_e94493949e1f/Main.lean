module
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Definitions.Tree
public import SKUpper.Statements.III.PairedFusionWeightV5
import SKUpper.Native.StableRestTailPotential
import SKUpper.Native.RestartLikelihood
import SKUpper.MarkedAdapters.RowLawsV3
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.MarkedAdapters.PhysicalReuseTransportV2
import SKUpper.Marked.SubdivisionObservedRecords
import QuantitativeFollowup.ScalarAmplitudeIdentification
import QuantitativeFollowup.AnisotropicTailTimeResults
import QuantitativeFollowup.ScalarFutureDiagonal

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open SpinGlass.Targets ColeHopfFoundation.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SKUpper

private theorem speed_mem (D : Trial) (hN : 2 ≤ D.N) :
    scalarSpeed D ∈ Icc (D.β ^ 2 / 2) (D.β ^ 2) := by
  have hn : (2 : ℝ) ≤ D.N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < D.N := by linarith
  let a := ((D.N : ℝ) - 1) / D.N
  have hlo : (1 : ℝ) / 2 ≤ a := (le_div_iff₀ hnpos).2 (by linarith)
  have hhi : a ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
  have hρ := D.timeRange
  have h1ρ : 0 ≤ 1 - D.ρ := sub_nonneg.mpr hρ.2
  have hdlo : 1/2 ≤ D.ρ + (1-D.ρ)*a := by
    linarith [mul_le_mul_of_nonneg_left hlo h1ρ, hρ.1]
  have hdhi : D.ρ + (1-D.ρ)*a ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hhi h1ρ]
  have hspeed : scalarSpeed D = D.β^2 * (D.ρ + (1-D.ρ)*a) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime a
    simp only [div_eq_mul_inv]
    ring
  rw [hspeed]
  exact ⟨by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hdlo (sq_nonneg D.β),
    by simpa using mul_le_mul_of_nonneg_left hdhi (sq_nonneg D.β)⟩

private theorem transition_eq (D : Trial) (a b : Level)
    (h : (a : ℝ) ≤ (b : ℝ)) (f : ℝ → ℝ) (x : ℝ) :
    scalarColumnTransition D a b f x =
      QuantitativeFollowup.scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D)
        a b h f x := by
  unfold scalarColumnTransition
  simp only [projIcc_val, dite_eq_left h]

private theorem transition_self (D : Trial) (hn : 2 ≤ D.N) (a : Level)
    (f : ℝ → ℝ) (hf : Measurable f) (x : ℝ) :
    scalarColumnTransition D a a f x = f x := by
  have hβ := D.positiveBeta
  have hd : 0 < scalarSpeed D :=
    lt_of_lt_of_le (by positivity) (speed_mem D hn).1
  rw [transition_eq D a a le_rfl]
  exact QuantitativeFollowup.scalarTransitionExpectation_self _ (Real.sqrt_pos.2 hd).ne' _ a f hf x

private theorem scalarBrownianIntegral (v : ℝ≥0) (x : ℝ)
    (A : ℝ → ℝ) (hA : Measurable A) :
    (∫ w : VectorBrownianSample 1, A (x + Paper.canonicalBrownian v (w 0))
        ∂vectorBrownianMeasure 1) =
      ∫ z, A (x + z) ∂gaussianReal 0 v := by
  let F := fun w : Paper.BrownianSample => A (x + Paper.canonicalBrownian v w)
  have hF : Measurable F :=
    hA.comp (measurable_const_add x |>.comp (Paper.measurable_canonicalBrownian v))
  let ev : VectorBrownianSample 1 → Paper.BrownianSample := fun w => w 0
  have hEv : MeasurePreserving ev (vectorBrownianMeasure 1) Paper.canonicalBrownianMeasure :=
    measurePreserving_eval (fun _ : Fin 1 => Paper.canonicalBrownianMeasure) (0 : Fin 1)
  calc
    _ = ∫ w, F w ∂(vectorBrownianMeasure 1).map ev :=
      (integral_map hEv.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ w, F w ∂Paper.canonicalBrownianMeasure := by rw [hEv.map_eq]
    _ = _ := by
      have hL : HasLaw (Paper.canonicalBrownian v) (gaussianReal 0 v) Paper.canonicalBrownianMeasure := by
        simpa only [one_mul, one_pow, Real.toNNReal_coe] using (FRSB.hasLaw_scaledBrownian 1 v)
      exact hL.integral_comp (hA.comp (measurable_const_add x)).aestronglyMeasurable

private theorem scalarBrownianColeHopf (m : ℝ) (v : ℝ≥0) (x : ℝ)
    (A : ℝ → ℝ) (hA : Measurable A) :
    (if m = 0 then ∫ w : VectorBrownianSample 1, A (x + Paper.canonicalBrownian v (w 0))
        ∂vectorBrownianMeasure 1
      else Real.log (∫ w : VectorBrownianSample 1,
        Real.exp (m * A (x + Paper.canonicalBrownian v (w 0))) ∂vectorBrownianMeasure 1) / m) =
      coleHopf m v A x := by
  by_cases hm : m = 0
  · simp only [hm, ite_true, coleHopf_zero]
    exact scalarBrownianIntegral v x A hA
  · simp only [ite_eq_right hm, coleHopf_of_ne hm, div_eq_mul_inv, one_mul]
    rw [scalarBrownianIntegral v x (fun y => Real.exp (m * A y))
      (Real.measurable_exp.comp (hA.const_mul m)), mul_comm]

private theorem scalarGrid_terminal (D : Trial) (a : Level) (k : ℕ)
    (x : Fin 1 → ℝ) :
    gridPotential (responseScalarRow D) 0 a k 0 x =
      Real.log 2 + Real.log (Real.cosh (x 0)) := by
  have he (σ : Configuration 1) :
      rowEnergy (responseScalarRow D) 0 x σ = x 0 * Paper.spinSign (σ 0) := by
    simp [rowEnergy, responseScalarRow]
  have hsum : (∑ σ : Configuration 1, Real.exp (rowEnergy (responseScalarRow D) 0 x σ)) =
      2 * Real.cosh (x 0) := by
    simp_rw [he]
    let e : Configuration 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hs : (∑ σ : Configuration 1, Real.exp (x 0 * Paper.spinSign (σ 0))) =
        ∑ b : Bool, Real.exp (x 0 * Paper.spinSign b) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hs, Fintype.sum_bool]
    rw [Real.cosh_eq]
    simp only [Paper.spinSign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
    ring
  rw [gridPotential, hsum, Real.log_mul (by norm_num) (Real.cosh_pos _).ne']

private theorem scalarGrid_eq_scheme (D : Trial) (hd : 0 < scalarSpeed D)
    (a : Level) (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) (x : Fin 1 → ℝ) :
    gridPotential (responseScalarRow D) 0 a k j x =
      Real.log 2 + Paper.parisiPotential ((Real.sqrt (scalarSpeed D)))
        (Paper.parisiSchemeMeasure (affineRestartScheme (imageProfile D) a k hk))
        (rowGridLevel a k j, x 0) := by
  let β := (Real.sqrt (scalarSpeed D))
  let s := affineRestartScheme (imageProfile D) a k hk
  let μ := Paper.parisiSchemeMeasure s
  have hβ : β ≠ 0 := Real.sqrt_ne_zero'.mpr hd
  have hspeed : scalarSpeed D = β ^ 2 := (Real.sq_sqrt hd.le).symm
  induction j generalizing x with
  | zero =>
    change gridPotential (responseScalarRow D) 0 a k 0 x =
      Real.log 2 + Paper.parisiPotential β μ (rowGridLevel a k 0, x 0)
    have htop : (rowGridLevel a k 0 : ℝ) = 1 := by simp [rowGridLevel]
    rw [scalarGrid_terminal, htop, Paper.parisiPotential_terminal]
  | succ j ih =>
    let l := rowGridLevel a k (j + 1)
    let r := rowGridLevel a k j
    let m := Paper.parisiCDF (imageProfile D) l
    let v := (β ^ 2 * ((r : ℝ) - (l : ℝ))).toNNReal
    let A := fun y : ℝ => Paper.parisiPotential β μ (r, y)
    let F := fun y : ℝ => A y + Real.log 2
    have hm : Measurable A :=
      ((Paper.continuous_parisiPotential β μ).comp (continuous_const.prodMk continuous_id)).measurable
    have hAg := FRSB.parisiPotential_hasLinearGrowth β μ (r : ℝ) r.property
    have hF : Measurable F := hm.add_const _
    have hn : Paper.parisiPotential β μ (l, x 0) = coleHopf m v A (x 0) := by
      have hs := scalarPotential_scheme_node_step s β hβ (j + 1) (by omega) (x 0)
      have hl : s.q (2 * k + 1 - (j + 1)) = (l : ℝ) :=
        affineRestartScheme_tail_node (imageProfile D) a k hk _ hj
      have hr : s.q (2 * k + 2 - (j + 1)) = (r : ℝ) := by
        rw [show 2 * k + 2 - (j + 1) = 2 * k + 1 - j by omega]
        exact affineRestartScheme_tail_node (imageProfile D) a k hk _ (by omega)
      have hm' : s.m (2 * k + 1 - (j + 1)) = m := by
        rw [show 2 * k + 1 - (j + 1) = 2 * k - j by omega]
        exact affineRestartScheme_tail_mass (imageProfile D) a k hk _ (by omega)
      rw [hl, hr, hm'] at hs
      exact hs
    have hfield (w : VectorBrownianSample 1) :
        edgeField (responseScalarRow D) l x w r 0 =
          x 0 + Paper.canonicalBrownian v (w 0) := by
      change x 0 + Paper.canonicalBrownian
        (scalarSpeed D * (r : ℝ) - scalarSpeed D * (l : ℝ)).toNNReal (w 0) = _
      rw [hspeed, ← mul_sub]
    have he (w : VectorBrownianSample 1) :
        gridPotential (responseScalarRow D) 0 a k j
          (edgeField (responseScalarRow D) l x w r) =
        F (x 0 + Paper.canonicalBrownian v (w 0)) := by
      rw [ih (by omega), hfield]
      exact add_comm _ _
    change (if m = 0 then
      ∫ w, gridPotential (responseScalarRow D) 0 a k j
        (edgeField (responseScalarRow D) l x w r) ∂vectorBrownianMeasure 1
      else Real.log (∫ w, Real.exp (m * gridPotential (responseScalarRow D) 0 a k j
        (edgeField (responseScalarRow D) l x w r)) ∂vectorBrownianMeasure 1) / m) =
      Real.log 2 + Paper.parisiPotential β μ (l, x 0)
    simp_rw [he]
    rw [scalarBrownianColeHopf m v _ F hF, coleHopf_add_const hAg hm, hn]
    exact add_comm _ _

private theorem scalarRowPotential_eq (D : Trial) (hd : 0 < scalarSpeed D)
    (q : Level) (x : Fin 1 → ℝ) :
    rowPotential (responseScalarRow D) 0 q x =
      Real.log 2 + Paper.parisiPotential ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, x 0) := by
  let K (n : ℕ) : ℕ := 2 ^ n
  have hk (n : ℕ) : 0 < K n := by dsimp [K]; positivity
  have hK : Tendsto K atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hμ := tendsto_affineRestartScheme (imageProfile D) q K hK hk
  have hlim := FRSB.tendsto_parisiPotential_of_weak ((Real.sqrt (scalarSpeed D)))
    (imageProfile D) _ hμ (q : ℝ) (x 0) q.property
  have he (n : ℕ) :
      gridPotential (responseScalarRow D) 0 q (K n) (K n) x =
        Real.log 2 + Paper.parisiPotential ((Real.sqrt (scalarSpeed D)))
          (Paper.parisiSchemeMeasure (affineRestartScheme (imageProfile D) q (K n) (hk n)))
          (q, x 0) := by
    have hnode : rowGridLevel q (K n) (K n) = q := by
      have hkn : (K n : ℝ) ≠ 0 := by exact_mod_cast (hk n).ne'
      rw [rowGridLevel, mul_div_cancel_right₀ _ hkn, sub_sub_cancel]
      exact projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) q.property
    rw [scalarGrid_eq_scheme D hd q (K n)
      (hk n) (K n) le_rfl x, hnode]
  have ht : Tendsto (fun n => gridPotential (responseScalarRow D) 0 q (K n) (K n) x)
      atTop (𝓝 (Real.log 2 + Paper.parisiPotential ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, x 0))) := by
    simpa only [he] using tendsto_const_nhds.add hlim
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, ht⟩) ht

private def scalarResponseTrial (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) : Trial where
  N := 2
  β := Real.sqrt (scalarSpeed D)
  ρ := 1
  s := D.s
  positiveSize := by decide
  positiveBeta := Real.sqrt_pos.2 hd
  timeRange := ⟨zero_le_one, le_rfl⟩
  floorRange := D.floorRange
  profile := ⟨imageProfile D, hμ⟩

private def responseScalarAnisotropic (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) : AnisotropicSpinModel 1 :=
  stableRestRow (scalarResponseTrial D hd hμ) ⟨zero_lt_one, le_rfl⟩

private theorem responseScalarAsRestRow (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) :
    stableRestRestartRow (scalarResponseTrial D hd hμ) = responseScalarRow D := by
  simp [stableRestRestartRow, responseScalarRow, scalarResponseTrial, oldTime, fieldSpeed,
    Real.sq_sqrt hd.le]

private theorem responseScalarAnisotropic_variance (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) (i : Fin 1) :
    (responseScalarAnisotropic D hd hμ).variance i = scalarSpeed D := by
  simp [responseScalarAnisotropic, stableRestRow, scalarResponseTrial, followupCavityRestSpinModel,
    followupCavityC, Real.sq_sqrt hd.le]

private theorem responseScalarAnisotropic_noise (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) (y : Field 1) (i : Fin 1) :
    anisotropicNoiseMap (responseScalarAnisotropic D hd hμ) y i = Real.sqrt (scalarSpeed D) * y i := by
  rw [anisotropicNoiseMap_apply, responseScalarAnisotropic_variance]

private theorem responseScalarAnisotropic_tail (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) (q : Level) (y : Fin 1 → ℝ) :
    anisotropicMeasureTailPotential (responseScalarAnisotropic D hd hμ) (imageProfile D) q
      (anisotropicParameterPoint 0 (WithLp.toLp 2 y)) =
    Real.log 2 + Paper.parisiPotential (Real.sqrt (scalarSpeed D)) (imageProfile D) (q, y 0) := by
  have ha := stableRestRowPotential_eq_native (scalarResponseTrial D hd hμ)
    (show Set.Ioc (0 : ℝ) 1 1 from ⟨zero_lt_one, le_rfl⟩) 0 q y
  rw [responseScalarAsRestRow D hd hμ] at ha
  exact ha.symm.trans (scalarRowPotential_eq D hd q y)

private theorem responseScalarAnisotropic_mag (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s)
    (q : Level) (y : Fin 1 → ℝ) :
    anisotropicMeasureTailMagnetization (responseScalarAnisotropic D hd hμ) (imageProfile D) q
      (anisotropicParameterPoint 0 (WithLp.toLp 2 y)) 0 =
    Paper.parisiGradient ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0) := by
  let R := responseScalarAnisotropic D hd hμ
  let P := anisotropicParameterPoint (0 : AnisotropicDisorder 1) (WithLp.toLp 2 y)
  have hL := hasDerivAt_anisotropicMeasureTail_field_coordinate R (imageProfile D) q P 0
  have hR := Paper.hasDerivAt_parisiPotential_spatial ((Real.sqrt (scalarSpeed D)))
    (Real.sqrt_ne_zero'.mpr hd) (imageProfile D) q (y 0) q.property
  have hy : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  have hR₀ : HasDerivAt (fun v : ℝ => Paper.parisiPotential ((Real.sqrt (scalarSpeed D)))
      (imageProfile D) (q, v)) (Paper.parisiGradient ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0))
      (y 0 + (0 : ℝ)) := by simpa only [add_zero] using hR
  have hR' : HasDerivAt (fun t : ℝ => Real.log 2 + Paper.parisiPotential
      ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0 + t))
      (Paper.parisiGradient ((Real.sqrt (scalarSpeed D))) (imageProfile D) (q, y 0)) 0 := by
    simpa only [Function.comp_def, mul_one] using (hR₀.comp 0 hy).const_add (Real.log 2)
  have he (t : ℝ) : P + t • anisotropicCoordinateDirection 1 0 =
      anisotropicParameterPoint 0 (WithLp.toLp 2 (fun i => y i + t)) := by
    ext j
    cases j with
    | inl j => simp [P, anisotropicParameterPoint, anisotropicCoordinateDirection,
        anisotropicFieldInjection]
    | inr j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp [P, anisotropicParameterPoint, anisotropicCoordinateDirection,
        anisotropicFieldInjection]
  have hf : (fun t : ℝ => anisotropicMeasureTailPotential R (imageProfile D) q
      (P + t • anisotropicCoordinateDirection 1 0)) =
      (fun t : ℝ => Real.log 2 + Paper.parisiPotential ((Real.sqrt (scalarSpeed D)))
        (imageProfile D) (q, y 0 + t)) := by
    funext t
    rw [he, responseScalarAnisotropic_tail D hd hμ q]
  rw [hf] at hL
  have hu := hL.unique hR'
  simpa [R, P, anisotropicMeasureTailFieldFirst, anisotropicMeasureTailMagnetization_apply] using hu

set_option maxHeartbeats 650000 in
private theorem responseScalarAnisotropic_restart (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s)
    (r z : Level) (hrz : r ≤ z) (entry : Field 1) (W : VectorWienerPath 1)
    (hW₀ : W 0 0 = 0) :
    let R := responseScalarAnisotropic D hd hμ
    let μ := (imageProfile D)
    anisotropicNoiseMap R (anisotropicRestartNoiseStatePath R μ r ((0, entry), W)
      ((z : ℝ) - (r : ℝ))) 0 =
      parisiPhysicalRestartEndpoint ((Real.sqrt (scalarSpeed D))) μ r z hrz
        (anisotropicNoiseMap R entry 0, W 0) := by
  let R := responseScalarAnisotropic D hd hμ
  let μ := (imageProfile D)
  let β := (Real.sqrt (scalarSpeed D))
  let d := vectorTimeShiftDriftData (anisotropicWhitenedDriftData R μ 0) (r : ℝ).toNNReal
  let data : VectorNoiseInitialData 1 := ((0, entry), W)
  let V := vectorNoiseStatePath d 1 (vectorRestartHorizon r) data
  let X := fun t : ℝ => β * V t 0
  let x := β * entry 0
  let w := Paper.parisiNoiseExtension (zero_le_one : (0 : ℝ) ≤ 1) (W 0)
  let ν := Paper.parisiRestartMeasure μ r r.property.1
  let G := Paper.parisiRestartGradient β μ r
  have hT : (vectorRestartHorizon r : ℝ) = 1 - (r : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr r.property.2)
  have hV : Continuous V := continuous_vectorNoiseStatePath _ _ _ _
  have hX : Continuous X := ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp hV).const_mul β
  have hw : Continuous w := Paper.continuous_parisiNoiseExtension _ _
  let input (s : ℝ) : ℝ≥0 × ((Couplings 1 × ℝ) × Field 1) := (s.toNNReal, (0, V s))
  have hinput : Measurable input :=
    continuous_real_toNNReal.measurable.prodMk
      ((measurable_const : Measurable (fun _ : ℝ => (0 : Couplings 1 × ℝ))).prodMk hV.measurable)
  have hf : Measurable (fun s : ℝ => d.drift s.toNNReal 0 (V s)) := by
    change Measurable ((fun z : ℝ≥0 × ((Couplings 1 × ℝ) × Field 1) =>
      d.drift z.1 z.2.1 z.2.2) ∘ input)
    exact d.measurable.comp hinput
  have hnoise (t : ℝ) : vectorContinuousNoise W t 0 = w t := by
    change W 0 (projIcc 0 1 zero_le_one t) - W 0 0 = _
    rw [hW₀, sub_zero]
    rfl
  have hdrift (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (r : ℝ))) :
      β * d.drift t.toNNReal 0 (V t) 0 = β ^ 2 * Paper.parisiCDF ν t * G t (X t) := by
    have hrt : (r : ℝ) + t ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg r.property.1 ht.1, by linarith [ht.2]⟩
    let q : Level := ⟨(r : ℝ) + t, hrt⟩
    have he : (↑((r : ℝ).toNNReal + t.toNNReal) : ℝ) = (r : ℝ) + t := by
      simp [Real.coe_toNNReal _ r.property.1, Real.coe_toNNReal _ ht.1]
    have hq : projIcc (0 : ℝ) 1 zero_le_one
        (((r : ℝ).toNNReal + t.toNNReal : ℝ≥0) : ℝ) = q := by
      rw [he]
      exact projIcc_of_mem zero_le_one hrt
    change β * (Paper.parisiCDF μ ((r : ℝ).toNNReal + t.toNNReal : ℝ≥0) •
      anisotropicNoiseMap R (anisotropicMeasureTailMagnetization R μ
        (projIcc 0 1 zero_le_one ((r : ℝ).toNNReal + t.toNNReal : ℝ≥0))
        (anisotropicDisorderInjection 1 0 + anisotropicFieldInjection 1
          (anisotropicNoiseMap R (V t))))) 0 = _
    have hpar (Y : Field 1) :
        anisotropicDisorderInjection 1 0 + anisotropicFieldInjection 1 Y =
          anisotropicParameterPoint 0 Y := by
      ext j
      cases j <;> simp [anisotropicParameterPoint, anisotropicFieldInjection]
    rw [hq, he, PiLp.smul_apply, smul_eq_mul, responseScalarAnisotropic_noise D hd hμ, hpar]
    have hm (Y : Field 1) :
        anisotropicMeasureTailMagnetization R μ q (anisotropicParameterPoint 0 Y) 0 =
          Paper.parisiGradient β μ (q, Y 0) :=
      responseScalarAnisotropic_mag D hd hμ q (fun i => Y i)
    rw [hm, responseScalarAnisotropic_noise D hd hμ, Paper.parisiCDF_restart μ r r.property.1 t ht.1]
    change β * (Paper.parisiCDF μ ((r : ℝ) + t) *
      (β * Paper.parisiGradient β μ ((r : ℝ) + t, β * V t 0))) =
      β ^ 2 * Paper.parisiCDF μ ((r : ℝ) + t) *
        Paper.parisiGradient β μ ((r : ℝ) + t, β * V t 0)
    ring
  have hXe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (r : ℝ))) :
      X t = x + β * w t + ∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (X s) := by
    have ht' : t ∈ Icc (0 : ℝ) (vectorRestartHorizon r : ℝ) := hT.symm ▸ ht
    have hInt : IntervalIntegrable (fun s : ℝ => d.drift s.toNNReal 0 (V s)) volume 0 t := by
      apply (intervalIntegrable_const (c := (d.bound : ℝ))).mono_fun' hf.aestronglyMeasurable
      exact .of_forall fun s => d.norm_le s.toNNReal 0 (V s)
    have he := congrArg (EuclideanSpace.proj (0 : Fin 1))
      (vectorNoiseStatePath_equation d 1 (vectorRestartHorizon r) data t ht')
    rw [map_add, map_add, ← (EuclideanSpace.proj (0 : Fin 1)).intervalIntegral_comp_comm hInt] at he
    simp only [one_smul] at he
    change V t 0 = entry 0 + vectorContinuousNoise W t 0 +
        ∫ s in 0..t, d.drift s.toNNReal 0 (V s) 0 at he
    calc
      X t = x + β * w t + ∫ s in 0..t, β * d.drift s.toNNReal 0 (V s) 0 := by
        dsimp only [X, x]
        rw [he, hnoise, intervalIntegral.integral_const_mul]
        ring
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        exact hdrift s ⟨hs.1, hs.2.trans ht.2⟩
  have hc := Paper.continuous_parisiRestartGradient β μ r
  have hb := Paper.norm_parisiRestartGradient_le_one β μ r
  have hL := Paper.lipschitzWith_parisiRestartGradient β μ r
  let Y := Paper.parisiStateReal β x ν G hc hb hL 1 zero_le_one w hw
  have hY : Continuous Y := Paper.continuous_parisiStateReal β x ν G hc hb hL 1 zero_le_one w hw
  have horizon : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.property.2
  have hu := Paper.parisiStateReal_unique β x ν G hc hb hL
    (1 - (r : ℝ)) horizon w hw X hX hXe
  have hv := Paper.parisiStateReal_unique β x ν G hc hb hL
    (1 - (r : ℝ)) horizon w hw Y hY (by
      intro t ht
      exact Paper.parisiStateReal_integral_equation β x ν G hc hb hL 1 zero_le_one w hw
        ⟨ht.1, ht.2.trans (by linarith [r.property.1])⟩)
  have hz : (z : ℝ) - (r : ℝ) ∈ Icc (0 : ℝ) (1 - (r : ℝ)) :=
    ⟨sub_nonneg.mpr hrz, sub_le_sub_right z.property.2 _⟩
  change anisotropicNoiseMap R (V ((z : ℝ) - (r : ℝ))) 0 =
    parisiPhysicalRestartEndpoint β μ r z hrz (anisotropicNoiseMap R entry 0, W 0)
  rw [responseScalarAnisotropic_noise D hd hμ, responseScalarAnisotropic_noise D hd hμ]
  change X ((z : ℝ) - (r : ℝ)) = _
  refine (hu hz).trans ((hv hz).symm.trans ?_)
  unfold parisiPhysicalRestartEndpoint parisiRestartNoiseStatePath
  rw [Paper.parisiStatePath_apply]
  rfl

private theorem scalarRow_admissible (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) : AdmissibleRow (responseScalarRow D) := by
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, hμ,
    fun _ => le_rfl, fun _ => ?_⟩
  have hL : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  refine ⟨by simp [responseScalarRow],
    fun _ _ h => mul_le_mul_of_nonneg_left h hd.le, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hL⟩

private theorem canonicalWiener_ae_zero : ∀ᵐ W ∂Paper.canonicalWienerMeasure, W (0 : Level) = 0 := by
  have hset : MeasurableSet {W : C(Level, ℝ) | W 0 = 0} :=
    measurableSet_eq_fun (continuous_eval_const (0 : Level)).measurable measurable_const
  unfold Paper.canonicalWienerMeasure
  exact (ae_map_iff Paper.measurable_canonicalBrownianPath.aemeasurable hset).2
    (.of_forall fun ω => Paper.canonicalBrownianPath_zero ω)

private theorem couplingsOne_zero (g : Couplings 1) : g = 0 := by
  funext e
  have a : e.val.1 = e.val.2 := Subsingleton.elim _ _
  exact (not_lt_of_ge a.ge e.property).elim

private theorem scalarEndpoint_eq (D : Trial) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : ℝ) :
    (edgeEndpoint (responseScalarRow D) g a b (fun _ => x)).map (fun y => y 0) =
      scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab x := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let endAt := fun W : C(Level, ℝ) => parisiPhysicalRestartEndpoint β μ a b hab (x, W)
  have βne : β ≠ 0 := Real.sqrt_ne_zero'.mpr hd
  have measurableEnd : Measurable endAt :=
    (measurable_parisiPhysicalRestartEndpoint β βne μ a b hab).comp (measurable_const.prodMk measurable_id)
  have hK : scalarTransitionKernel β μ a b hab x = Paper.canonicalWienerMeasure.map endAt :=
    independentNoiseKernel_apply _ _ (measurable_parisiPhysicalRestartEndpoint β βne μ a b hab) x
  rw [hK]
  by_cases eq : a = b
  · subst b
    rw [Marked.edgeEndpoint_self, Measure.map_dirac' (measurable_pi_apply (0 : Fin 1))]
    have h : endAt =ᵐ[Paper.canonicalWienerMeasure] fun _ => x := by
      filter_upwards [canonicalWiener_ae_zero] with W hW
      dsimp only [endAt]
      rw [scalarPhysicalRestartEndpoint_self]
      change x + β * W (0 : Level) = x
      rw [hW, mul_zero, add_zero]
    rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]
  have strict : a < b := lt_of_le_of_ne hab eq
  let R := responseScalarAnisotropic D hd hμ
  let entry := anisotropicInverseNoiseMap R (WithLp.toLp 2 (fun _ => x))
  let source : AnisotropicObservationState 1 := (0, entry)
  let toPhysical := fun z : AnisotropicObservationState 1 => fun i => anisotropicNoiseMap R z.2 i
  let advance := anisotropicObservationNoiseAdvance R μ a b ∘ fun W : VectorWienerPath 1 => (source, W)
  have hclock (i : Fin 1) (q : Level) :
      (responseScalarRow D).clock i q = R.variance i * (q : ℝ) := by
    rw [responseScalarAnisotropic_variance]
    rfl
  have hU (q : Level) (y : Fin 1 → ℝ) :
      rowPotential (responseScalarRow D) 0 q y =
        anisotropicMeasureTailPotential R μ q (anisotropicParameterPoint 0 (WithLp.toLp 2 y)) :=
    (scalarRowPotential_eq D hd q y).trans
      (responseScalarAnisotropic_tail D hd hμ q y).symm
  have hedge := edgeEndpoint_eq_nativeTransition_map (responseScalarRow D)
    (scalarRow_admissible D hd hμ) R hclock 0 0 hU a b strict entry
  have hEntry : (fun i => anisotropicNoiseMap R entry i) = fun _ : Fin 1 => x := by
    dsimp only [entry]
    rw [anisotropicNoiseMap_inverseNoise]
  have hEntry₀ : anisotropicNoiseMap R entry 0 = x := congrFun hEntry 0
  rw [hEntry] at hedge
  rw [couplingsOne_zero g, hedge]
  change ((anisotropicObservationTransition R μ a b source).map toPhysical).map (fun y => y 0) = _
  have hAdv : Measurable advance := (measurable_anisotropicObservationNoiseAdvance R μ a b).comp
    (measurable_const.prodMk measurable_id)
  have hTo : Measurable toPhysical := Measurable.of_eval (fun i =>
    (PiLp.continuous_apply _ _ i).measurable.comp ((anisotropicNoiseMap R).measurable.comp measurable_snd))
  have hEv : MeasurePreserving (fun W : VectorWienerPath 1 => W 0)
      (vectorWienerMeasure 1) Paper.canonicalWienerMeasure :=
    measurePreserving_eval (fun _ : Fin 1 => Paper.canonicalWienerMeasure) (0 : Fin 1)
  have hzV : ∀ᵐ W ∂vectorWienerMeasure 1, W 0 0 = 0 := by
    have hset : MeasurableSet {W : C(Level, ℝ) | W 0 = 0} :=
      measurableSet_eq_fun (continuous_eval_const (0 : Level)).measurable measurable_const
    have h := canonicalWiener_ae_zero
    rw [← hEv.map_eq] at h
    exact (ae_map_iff hEv.measurable.aemeasurable hset).1 h
  rw [anisotropicObservationTransition_apply]
  change (((vectorWienerMeasure 1).map advance).map toPhysical).map (fun y => y 0) = _
  rw [Measure.map_map hTo hAdv, Measure.map_map (measurable_pi_apply (0 : Fin 1)) (hTo.comp hAdv),
    ← hEv.map_eq, Measure.map_map measurableEnd hEv.measurable]
  apply Measure.map_congr
  filter_upwards [hzV] with W hW
  change anisotropicNoiseMap R
    (anisotropicRestartNoiseStatePath R μ a ((0, entry), W) ((b : ℝ) - (a : ℝ))) 0 =
      parisiPhysicalRestartEndpoint β μ a b hab (x, W 0)
  rw [responseScalarAnisotropic_restart D hd hμ a b hab entry W hW, hEntry₀]

private theorem speed_pos (D : Trial) (hn : 2 ≤ D.N) : 0 < scalarSpeed D := by
  have hβ := D.positiveBeta
  exact (by positivity : 0 < D.β ^ 2 / 2).trans_le (speed_mem D hn).1

private theorem prob_integrable {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {F : A → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) : Integrable F P :=
  (integrable_const C).mono' hF.aestronglyMeasurable (.of_forall hC)

private theorem prob_integral_bound {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {F : A → ℝ} {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    ‖∫ z, F z ∂P‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (.of_forall hC)

private theorem transition_integral (D : Trial) (hd : 0 < scalarSpeed D)
    (hR : AdmissibleRow (responseScalarRow D)) (a b : Level) (hab : a ≤ b)
    (F : ℝ → ℝ) (hF : Measurable F) (x : ℝ) :
    scalarColumnTransition D a b F x =
      ∫ y, F (y 0) ∂edgeEndpoint (responseScalarRow D) 0 a b (fun _ => x) := by
  have h := scalarEndpoint_eq D hd hR.2.1 0 a b hab x
  have hm := measurable_parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D))
    (Real.sqrt_ne_zero'.mpr hd) (imageProfile D) a b hab
  rw [scalarTransitionKernel, independentNoiseKernel_apply _ _ hm] at h
  have hEnd : Measurable (fun W : C(Level, ℝ) =>
      parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab (x, W)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  rw [← integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
      hF.aestronglyMeasurable, h,
    integral_map hEnd.aemeasurable hF.aestronglyMeasurable, transition_eq D a b hab]
  rfl

private theorem transition_bound (D : Trial) {a b : Level} (hab : a ≤ b)
    {F : ℝ → ℝ} {C : ℝ} (hF : ∀ y, ‖F y‖ ≤ C) (x : ℝ) :
    ‖scalarColumnTransition D a b F x‖ ≤ C := by
  rw [transition_eq D a b hab]
  exact norm_scalarTransitionExpectation_le _ _ _ _ hab _ C hF x

private theorem transition_contraction (D : Trial) (hd : 0 < scalarSpeed D) {a b : Level}
    (hab : a ≤ b) {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G)
    {C₁ C₂ E : ℝ} (bF : ∀ y, ‖F y‖ ≤ C₁) (bG : ∀ y, ‖G y‖ ≤ C₂)
    (h : ∀ y, ‖F y - G y‖ ≤ E) (x : ℝ) :
    ‖scalarColumnTransition D a b F x - scalarColumnTransition D a b G x‖ ≤ E := by
  let f := fun W : C(Level, ℝ) =>
    parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab (x,W)
  have hf : Measurable f :=
    (measurable_parisiPhysicalRestartEndpoint _ (Real.sqrt_ne_zero'.mpr hd) _ _ _ hab).comp
      (measurable_const.prodMk measurable_id)
  rw [transition_eq D a b hab, transition_eq D a b hab]
  change ‖(∫ W, F (f W) ∂Paper.canonicalWienerMeasure) -
    ∫ W, G (f W) ∂Paper.canonicalWienerMeasure‖ ≤ E
  have iF : Integrable (fun W => F (f W)) Paper.canonicalWienerMeasure :=
    prob_integrable (hF.comp hf) (fun _ => bF _)
  have iG : Integrable (fun W => G (f W)) Paper.canonicalWienerMeasure :=
    prob_integrable (hG.comp hf) (fun _ => bG _)
  rw [← integral_sub iF iG]
  exact prob_integral_bound (fun _ => h _)

private theorem transition_comp (D : Trial) (hd : 0 < scalarSpeed D)
    (hR : AdmissibleRow (responseScalarRow D)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (bF : ∀ x, ‖F x‖ ≤ C) :
    scalarColumnTransition D a b (scalarColumnTransition D b c F) =
      scalarColumnTransition D a c F := by
  let R := responseScalarRow D
  have hE := (Marked.normalizedRowLawsV3.2.2 1 R hR)
  let η : Kernel (Fin 1 → ℝ) (Fin 1 → ℝ) :=
    ⟨edgeEndpoint R 0 b c, hE.1.comp (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))⟩
  let _ : IsMarkovKernel η := ⟨fun y => (hE.2 0 b c y hbc).1⟩
  have hG : Measurable (scalarColumnTransition D b c F) := by
    rw [funext (transition_eq D b c hbc F)]
    exact measurable_scalarTransitionExpectation _ (Real.sqrt_ne_zero'.mpr hd) _ _ _ hbc _ hF
  funext x
  let P := edgeEndpoint R 0 a b (fun _ => x)
  let _ : IsProbabilityMeasure P := (hE.2 0 a b _ hab).1
  let κ := Kernel.const Unit P
  have he : (η ∘ₖ κ) () = edgeEndpoint R 0 a c (fun _ => x) := by
    rw [Kernel.comp_apply]
    exact (Marked.rowSemigroupV3 1 R hR 0 a b c (fun _ => x) hab hbc).2
  have hi := Kernel.integral_comp (η := η) (κ := κ) (a := ())
    (prob_integrable (P := (η ∘ₖ κ) ()) (hF.comp (measurable_pi_apply (0 : Fin 1)))
      (fun y => bF (y 0)))
  rw [he] at hi
  change (∫ y, F (y 0) ∂edgeEndpoint R 0 a c (fun _ => x)) =
    ∫ y, ∫ z, F (z 0) ∂η y ∂κ () at hi
  rw [transition_integral D hd hR a b hab _ hG,
    transition_integral D hd hR a c (hab.trans hbc) _ hF, hi]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  have hy : (fun _ : Fin 1 => y 0) = y :=
    funext fun i => congrArg y (Subsingleton.elim _ _)
  change scalarColumnTransition D b c F (y 0) =
    ∫ z, F (z 0) ∂edgeEndpoint R 0 b c y
  rw [transition_integral D hd hR b c hbc F hF, hy]

private abbrev ScalarRecord {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample 1) (Configuration 1) T

private def spinProduct {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (y : ScalarRecord T) : ℝ :=
  (L.map fun a => Paper.spinSign ((spinAt a y : Configuration 1) 0)).prod

private def treeValue (D : Trial) (Q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (x : ℝ) : ℝ :=
  ∫ y, spinProduct T L y ∂treeContinuation (responseScalarRow D) 0 Q T (fun _ => x)

private def leftLeaves {A B : Type} (L : List (A ⊕ B)) : List A :=
  L.filterMap (fun z => match z with | .inl a => some a | .inr _ => none)

private def rightLeaves {A B : Type} (L : List (A ⊕ B)) : List B :=
  L.filterMap (fun z => match z with | .inl _ => none | .inr b => some b)

private theorem leaves_length {A B : Type} (L : List (A ⊕ B)) :
    (leftLeaves L).length + (rightLeaves L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases a <;> simp [leftLeaves, rightLeaves] at ih ⊢ <;> omega

private theorem spinProduct_fork {d : ℕ} (T U : FiniteTerminalGenealogy d)
    (L : List (SpinAddress (.fork T U))) (y : ScalarRecord (.fork T U)) :
    spinProduct (.fork T U) L y =
      spinProduct T (leftLeaves L) y.1 * spinProduct U (rightLeaves L) y.2 := by
  induction L with
  | nil => simp [spinProduct, leftLeaves, rightLeaves]
  | cons a L ih =>
    cases a with
    | inl a =>
      let c := Paper.spinSign ((spinAt a y.1 : Configuration 1) 0)
      change c * spinProduct (.fork T U) L y =
        (c * spinProduct T (leftLeaves L) y.1) * spinProduct U (rightLeaves L) y.2
      rw [ih, mul_assoc]
    | inr a =>
      let c := Paper.spinSign ((spinAt a y.2 : Configuration 1) 0)
      change c * spinProduct (.fork T U) L y =
        spinProduct T (leftLeaves L) y.1 * (c * spinProduct U (rightLeaves L) y.2)
      rw [ih]
      ring

private theorem spinProduct_measurable {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) : Measurable (spinProduct T L) := by
  induction L with
  | nil => exact measurable_const
  | cons a L ih =>
    exact ((measurable_of_finite (fun σ : Configuration 1 => Paper.spinSign (σ 0))).comp
      (measurable_observationLeafSpin T a)).mul ih

private theorem spinProduct_norm {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (y : ScalarRecord T) : ‖spinProduct T L y‖ = 1 := by
  rw [Real.norm_eq_abs]
  induction L with
  | nil => simp [spinProduct]
  | cons a L ih =>
    change |Paper.spinSign ((spinAt a y : Configuration 1) 0) * spinProduct T L y| = 1
    rw [abs_mul, Paper.abs_spinSign, ih, one_mul]

private theorem treeValue_markov (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (x : ℝ) :
    IsProbabilityMeasure (treeContinuation (responseScalarRow D) 0 Q T (fun _ => x)) := by
  have := Subdivision.rowRecordKernel_markov_admissible (responseScalarRow D) hR Q hQ T
  rw [← Subdivision.rowRecordKernel_apply_admissible (responseScalarRow D) hR Q hQ T
    (0, fun _ => x)]
  infer_instance

private theorem treeValue_bound (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (x : ℝ) :
    ‖treeValue D Q T L x‖ ≤ 1 := by
  let _ := treeValue_markov D hR Q hQ T x
  exact prob_integral_bound (fun y => (spinProduct_norm T L y).le)

private theorem treeValue_nil (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (Q : ℕ → Level) (hQ : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    treeValue D Q T [] = fun _ => 1 := by
  funext x
  let _ := treeValue_markov D hR Q hQ T x
  simp [treeValue, spinProduct]

private theorem treeValue_measurable (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (Q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    Measurable (treeValue D Q T L) := by
  have h := ((Marked.normalizedRowLawsV3.1 1 (responseScalarRow D) hR).2.2.2.1 d Q T).1
  let K : Kernel ℝ (ScalarRecord T) := ⟨fun x => treeContinuation (responseScalarRow D)
    0 Q T (fun _ => x), h.comp (measurable_const.prodMk
      (Measurable.of_eval fun _ => measurable_id))⟩
  exact ((spinProduct_measurable T L).stronglyMeasurable.integral_kernel (κ := K)).measurable

private theorem treeValue_fork (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U))) :
    treeValue D Q (.fork T U) L =
      fun x => treeValue D Q T (leftLeaves L) x * treeValue D Q U (rightLeaves L) x := by
  funext x
  let _ := treeValue_markov D hR Q hQ T x
  let _ := treeValue_markov D hR Q hQ U x
  unfold treeValue
  simp only [treeContinuation, spinProduct_fork]
  exact integral_prod_mul _ _

private theorem treeValue_advance (D : Trial) (hd : 0 < scalarSpeed D)
    (hR : AdmissibleRow (responseScalarRow D)) (Q : ℕ → Level) (hQ : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    treeValue D Q (.advance T) L =
      scalarColumnTransition D (Q (d+1)) (Q d) (treeValue D Q T L) := by
  funext x
  let R := responseScalarRow D
  let a := Q (d+1)
  let b := Q d
  let P := freshEdge R 0 a b (fun _ => x)
  let F := fun w : VectorBrownianSample 1 => edgeField R a (fun _ => x) w b
  have hF : Measurable F :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  let _ : IsProbabilityMeasure P :=
    (Marked.normalizedRowLawsV3.1 1 R hR).2.2.2.2.1 0 a b _ (hQ (Nat.le_succ d))
  let _ := Subdivision.rowRecordKernel_markov_admissible R hR Q hQ T
  have h := Subdivision.treeContinuation_advance_compProd R hR Q hQ T 0
    (fun _ => x) (measurable_const.prodMk hF)
  let _ := treeValue_markov D hR Q hQ (.advance T) x
  have hpay : Integrable (spinProduct (.advance T) L)
      (treeContinuation R 0 Q (.advance T) (fun _ => x)) :=
    prob_integrable (spinProduct_measurable _ _) (fun y => (spinProduct_norm _ _ y).le)
  rw [h] at hpay
  conv_lhs => rw [treeValue, h, Measure.integral_compProd hpay]
  rw [transition_integral D hd hR a b (hQ (Nat.le_succ d)) _
    (treeValue_measurable D hR Q T L), edgeEndpoint]
  have hNext : Measurable (fun y : Fin 1 → ℝ => treeValue D Q T L (y 0)) :=
    (treeValue_measurable D hR Q T L).comp (measurable_pi_apply (0 : Fin 1))
  change _ = ∫ y, treeValue D Q T L (y 0) ∂P.map F
  rw [integral_map hF.aemeasurable hNext.aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  simp only [Kernel.comap_apply, Subdivision.rowRecordKernel_apply_admissible R hR Q hQ]
  have hv : (fun _ : Fin 1 => F w 0) = F w := funext fun i =>
    congrArg (F w) (Subsingleton.elim _ _)
  change (∫ z, spinProduct T L z ∂treeContinuation R 0 Q T (F w)) =
    ∫ z, spinProduct T L z ∂treeContinuation R 0 Q T (fun _ => F w 0)
  rw [hv]

private theorem scalarLeafSign (D : Trial) (g : Couplings 1) (x : ℝ) :
    (∫ σ : Configuration 1, Paper.spinSign (σ 0) ∂rowGibbs (responseScalarRow D) g (fun _ => x)) =
      Real.tanh x := by
  classical
  let s := fun σ : Configuration 1 => Paper.spinSign (σ 0)
  have henergy (σ : Configuration 1) : rowEnergy (responseScalarRow D) g (fun _ => x) σ = x * s σ := by
    simp [rowEnergy, responseScalarRow, s]
  have density (σ : Configuration 1) :
      0 ≤ Real.exp (rowEnergy (responseScalarRow D) g (fun _ => x) σ) /
        ∑ τ : Configuration 1, Real.exp (rowEnergy (responseScalarRow D) g (fun _ => x) τ) :=
    div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  unfold rowGibbs
  rw [integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density _), henergy, smul_eq_mul]
  rw [integral_count]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  let e : Configuration 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have num : (∑ σ : Configuration 1, Real.exp (x * s σ) * s σ) =
      ∑ z : Bool, Real.exp (x * Paper.spinSign z) * Paper.spinSign z :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have den : (∑ σ : Configuration 1, Real.exp (x * s σ)) =
      ∑ z : Bool, Real.exp (x * Paper.spinSign z) :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [num, den, Fintype.sum_bool, Fintype.sum_bool, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  simp only [Paper.spinSign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
  have hp := Real.exp_pos x
  have hn := Real.exp_pos (-x)
  field_simp
  ring

private theorem scalarLeafProduct_pow (L : List (SpinAddress .leaf)) (σ : Configuration 1) :
    spinProduct .leaf L σ = (Paper.spinSign (σ 0)) ^ L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change Paper.spinSign (σ 0) * spinProduct .leaf L σ = _
    rw [ih, List.length_cons, pow_succ']

private theorem scalarSign_rpow (b : Bool) (n : ℕ) :
    Paper.spinSign b ^ n = if n % 2 = 0 then 1 else Paper.spinSign b := by
  have hs : Paper.spinSign b ^ 2 = 1 := by cases b <;> norm_num [Paper.spinSign]
  rw [show n = n % 2 + 2 * (n / 2) from by omega, pow_add, pow_mul, hs, one_pow, mul_one]
  have hn : n % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show n % 2 = 0 ∨ n % 2 = 1 from by omega) with h | h
  · simp [h]
  · simp [h]

private theorem treeValue_leaf (D : Trial)
    (hR : AdmissibleRow (responseScalarRow D)) (Q : ℕ → Level) (L : List (SpinAddress .leaf)) (x : ℝ) :
    treeValue D Q .leaf L x = if L.length % 2 = 0 then 1 else Real.tanh x := by
  let _ : IsProbabilityMeasure (rowGibbs (responseScalarRow D) 0 (fun _ => x)) :=
    (Marked.normalizedRowLawsV3.1 1 (responseScalarRow D) hR).2.2.1 0 _
  unfold treeValue
  simp only [treeContinuation]
  simp_rw [scalarLeafProduct_pow, scalarSign_rpow]
  split_ifs
  · simp
  · exact scalarLeafSign D 0 x

private def BoundedJets (n : ℕ) (B : ℝ) (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ n F ∧ ∀ j ≤ n, ∀ x, ‖iteratedDeriv j F x‖ ≤ B

private theorem BoundedJets.weaken {n : ℕ} {B C : ℝ} {F : ℝ → ℝ}
    (h : BoundedJets n B F) (hBC : B ≤ C) : BoundedJets n C F :=
  ⟨h.1, fun j hj x => (h.2 j hj x).trans hBC⟩

private theorem BoundedJets.one (n : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    BoundedJets n B (fun _ => 1) := by
  refine ⟨contDiff_const, ?_⟩
  intro j _ x
  cases j with
  | zero => simpa using hB
  | succ j => simpa [iteratedDeriv_const] using (zero_le_one.trans hB : 0 ≤ B)

private theorem BoundedJets.product {n : ℕ} {B C : ℝ} {F G : ℝ → ℝ}
    (hF : BoundedJets n B F) (hG : BoundedJets n C G) :
    BoundedJets n ((2 : ℝ)^n * (B*C)) (fun x => F x * G x) := by
  have hB := (norm_nonneg _).trans (hF.2 0 (Nat.zero_le _) 0)
  have hC := (norm_nonneg _).trans (hG.2 0 (Nat.zero_le _) 0)
  refine ⟨hF.1.mul hG.1, ?_⟩
  intro j hj x
  rw [iteratedDeriv_fun_mul ((hF.1.of_le (by exact_mod_cast hj)).contDiffAt)
    ((hG.1.of_le (by exact_mod_cast hj)).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B * C) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ j := by simpa using hi
      rw [mul_assoc, norm_mul, norm_mul, Real.norm_natCast]
      gcongr
      · exact hF.2 i (hi'.trans hj) x
      · exact hG.2 (j-i) ((Nat.sub_le _ _).trans hj) x
    _ = (2 : ℝ)^j * (B*C) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (mul_nonneg hB hC)

private theorem transition_one (D : Trial) {a b : Level} (hab : a ≤ b) :
    scalarColumnTransition D a b (fun _ => 1) = fun _ => 1 := by
  rw [funext (transition_eq D a b hab _)]
  funext x
  simp [scalarTransitionExpectation]

private theorem jet_constants (hflow : PhysicalColumnScalarBackwardJetsStatement)
    (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ (2 : ℝ)^n ≤ A ∧
      ∀ (D : Trial), D.β = β → 2 ≤ D.N →
        BoundedJets n A Real.tanh ∧
        ∀ (a b : Level), a ≤ b → ∀ (F : ℝ → ℝ) (B : ℝ),
          BoundedJets n B F → BoundedJets n (A*B) (scalarColumnTransition D a b F) := by
  choose C hC h using hflow.2 β hβ
  let A : ℝ := 1 + 2^n + ∑ j ∈ Finset.range (n+1), C j
  have hsum : 0 ≤ ∑ j ∈ Finset.range (n+1), C j := Finset.sum_nonneg fun j _ => (hC j).le
  have hA : 1 ≤ A := by dsimp [A]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  have hA₂ : (2 : ℝ)^n ≤ A := by dsimp [A]; linarith
  have hAj (j : ℕ) (hj : j ≤ n) : C j ≤ A := by
    have ht : C j ≤ ∑ i ∈ Finset.range (n+1), C i :=
      Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_range_succ_iff.mpr hj)
    dsimp [A]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
  refine ⟨A, hA, hA₂, ?_⟩
  intro D hD hN
  have hterminal : scalarColumnGradient D 1 = Real.tanh :=
    funext (Paper.parisiGradient_terminal _ _)
  have hGrad j := (h j D hD hN).1 1 (right_mem_Icc.mpr zero_le_one)
  constructor
  · rw [← hterminal]
    exact ⟨(hGrad n).1, fun j hj x => ((hGrad j).2 x).trans (hAj j hj)⟩
  · intro a b hab F B hF
    have hB := (norm_nonneg _).trans (hF.2 0 (Nat.zero_le _) 0)
    have htrans j (hj : j ≤ n) := (h j D hD hN).2 a b B F a.property.1 hab b.property.2
      hB (hF.1.of_le (by exact_mod_cast hj)) (fun r hr x => hF.2 r (hr.trans hj) x)
    exact ⟨(htrans n le_rfl).1, fun j hj x =>
      ((htrans j hj).2 x).trans (mul_le_mul_of_nonneg_right (hAj j hj) hB)⟩

private theorem tree_jets (D : Trial) (hN : 2 ≤ D.N)
    (hR : AdmissibleRow (responseScalarRow D)) (Q : ℕ → Level)
    (hQ : Antitone Q) (n : ℕ) {A : ℝ} (hA : 1 ≤ A)
    (hA₂ : (2 : ℝ)^n ≤ A) (htanh : BoundedJets n A Real.tanh)
    (hJ : ∀ (a b : Level), a ≤ b → ∀ (F : ℝ → ℝ) (B : ℝ),
      BoundedJets n B F → BoundedJets n (A*B) (scalarColumnTransition D a b F))
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T))
    (s : Level) (hs : s ≤ Q d) :
    BoundedJets n (A^(4*L.length-2)) (scalarColumnTransition D s (Q d) (treeValue D Q T L)) := by
  have hd := speed_pos D hN
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  induction T generalizing s with
  | leaf =>
    rw [show treeValue D Q .leaf L = if L.length % 2 = 0 then (fun _ => 1) else Real.tanh by
      funext x
      simpa only [ite_apply] using treeValue_leaf D hR Q L x]
    split_ifs with he
    · rw [transition_one D hs]
      exact BoundedJets.one n (one_le_pow₀ hA)
    · apply (hJ s (Q 0) hs _ A htanh).weaken
      rw [← pow_two]
      have hlen : L.length ≠ 0 := fun h => he (by simp [h])
      exact pow_le_pow_right₀ hA (by omega)
  | @fork d T U ihT ihU =>
    rw [treeValue_fork D hR Q hQ]
    have hlen := leaves_length L
    by_cases hL : leftLeaves L = []
    · simp only [hL, treeValue_nil D hR Q hQ, one_mul]
      simp only [hL, List.length_nil, zero_add] at hlen
      rw [← hlen]
      exact ihU _ s hs
    by_cases hU : rightLeaves L = []
    · simp only [hU, treeValue_nil D hR Q hQ, mul_one]
      simp only [hU, List.length_nil, add_zero] at hlen
      rw [← hlen]
      exact ihT _ s hs
    have h₁ := ihT (leftLeaves L) (Q d) le_rfl
    have h₂ := ihU (rightLeaves L) (Q d) le_rfl
    rw [funext (transition_self D hN _ _ (treeValue_measurable D hR Q T _))] at h₁
    rw [funext (transition_self D hN _ _ (treeValue_measurable D hR Q U _))] at h₂
    apply (hJ s (Q d) hs _ _ (h₁.product h₂)).weaken
    have hp := List.length_pos_of_ne_nil hL
    have hq := List.length_pos_of_ne_nil hU
    calc
      _ ≤ A * (A * (A^(4*(leftLeaves L).length-2) * A^(4*(rightLeaves L).length-2))) := by gcongr
      _ = _ := by
        rw [show 4 * L.length - 2 =
          1 + (1 + ((4*(leftLeaves L).length-2) + (4*(rightLeaves L).length-2))) by omega]
        simp only [pow_add, pow_one]
  | @advance d T ih =>
    rw [treeValue_advance D hd hR Q hQ,
      transition_comp D hd hR hs (hQ (Nat.le_succ d))
        (treeValue_measurable D hR Q T L) (treeValue_bound D hR Q hQ T L)]
    exact ih L s (hs.trans (hQ (Nat.le_succ d)))

private theorem generator_bound (D : Trial) (hN : 2 ≤ D.N)
    {β : ℝ} (hβ : D.β = β) {J : ℝ} {W : ℝ → ℝ} (hW : BoundedJets 2 J W)
    (w x : ℝ) : ‖scalarColumnGenerator D w W x‖ ≤ 2 * β^2 * J := by
  have hd := speed_pos D hN
  have hspeed : scalarSpeed D ≤ β^2 := hβ ▸ (speed_mem D hN).2
  have d₁ : ‖deriv W x‖ ≤ J := by
    simpa only [iteratedDeriv_one] using hW.2 1 (by decide) x
  have d₂ : ‖deriv (deriv W) x‖ ≤ J := by
    simpa only [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      using hW.2 2 le_rfl x
  have hJ : 0 ≤ J := (norm_nonneg _).trans d₁
  have hDrift : ‖scalarColumnDrift D w x‖ ≤ β^2 := by
    have hγ := Paper.norm_parisiGradient_le_one (Real.sqrt (scalarSpeed D)) (imageProfile D) (w,x)
    unfold scalarColumnDrift
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hd.le,
      Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    calc
      _ ≤ scalarSpeed D * 1 * 1 := by
        gcongr
        · exact Paper.parisiCDF_le_one _ _
        · exact hγ
      _ ≤ β^2 := by simpa only [mul_one] using hspeed
  unfold scalarColumnGenerator
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (div_nonneg hd.le (by norm_num))]
  calc
    _ ≤ (β^2 / 2) * J + β^2 * J := by gcongr
    _ ≤ 2 * β^2 * J := by nlinarith only [mul_nonneg (sq_nonneg β) hJ]

private theorem transition_start_motion (flow : PhysicalColumnScalarBackwardJetsStatement)
    (D : Trial) (hN : 2 ≤ D.N) {β : ℝ} (hβ : D.β = β) {J : ℝ}
    {W : ℝ → ℝ} (smooth : ∀ n : ℕ, ContDiff ℝ n W ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖iteratedDeriv n W x‖ ≤ B)
    {b : Level} (jets : ∀ s : Level, s ≤ b →
      BoundedJets 2 J (scalarColumnTransition D s b W))
    {a a' : Level} (haa' : a ≤ a') (ha'b : a' ≤ b) (x : ℝ) :
    ‖scalarColumnTransition D a' b W x - scalarColumnTransition D a b W x‖ ≤
      (2 * β^2 * J) * ((a' : ℝ) - (a : ℝ)) := by
  obtain ⟨_, he⟩ := flow.1 D hN W smooth a a' b x a.property.1 haa' ha'b b.property.2
  rw [he, norm_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (a : ℝ)) (b := (a' : ℝ)) (C := 2 * β^2 * J)
    (f := fun w => scalarColumnGenerator D w (scalarColumnTransition D w b W) x)
    (fun w hw => by
      rw [uIoc_of_le (show (a : ℝ) ≤ (a' : ℝ) from haa')] at hw
      let s : Level := ⟨w, a.property.1.trans hw.1.le, hw.2.trans a'.property.2⟩
      exact generator_bound D hN hβ (jets s (hw.2.trans ha'b)) w x)
  simpa only [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (a' : ℝ) from haa'))] using h

private def clockCost (lo hi r : Level) : ℝ :=
  if r ≤ hi then max ((r : ℝ) - (lo : ℝ)) 0 else 2 * ((hi : ℝ) - (lo : ℝ))

private theorem clockCost_mono {lo hi : Level} (hlh : lo ≤ hi) :
    Monotone (clockCost lo hi) := by
  intro a b hab
  by_cases ha : a ≤ hi
  · by_cases hb : b ≤ hi
    · simp only [clockCost, ite_eq_left ha, ite_eq_left hb]
      exact max_le_max_right _ (sub_le_sub_right (show (a : ℝ) ≤ (b : ℝ) from hab) _)
    · simp only [clockCost, ite_eq_left ha, ite_eq_right hb]
      apply max_le
      · linarith [show (a : ℝ) ≤ hi from ha, show (lo : ℝ) ≤ hi from hlh]
      · linarith [show (lo : ℝ) ≤ hi from hlh]
  · simp only [clockCost, ite_eq_right ha, ite_eq_right (fun hb : b ≤ hi => ha (hab.trans hb)), le_rfl]

private theorem moved_transition (D : Trial) (hN : 2 ≤ D.N)
    (hR : AdmissibleRow (responseScalarRow D)) {lo hi a b : Level}
    (hlh : lo ≤ hi) (hab : a ≤ b) {W : ℝ → ℝ} (hW : Measurable W)
    (bW : ∀ x, ‖W x‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (start : ∀ (s t : Level), s ≤ t → t ≤ b → ∀ x,
      ‖scalarColumnTransition D t b W x - scalarColumnTransition D s b W x‖ ≤
        K * ((t : ℝ) - (s : ℝ))) (x : ℝ) :
    ‖scalarColumnTransition D a b W x -
      scalarColumnTransition D (retimeExterior hi lo a) (retimeExterior hi lo b) W x‖ ≤
      K * (clockCost lo hi b - clockCost lo hi a) := by
  have hd := speed_pos D hN
  by_cases ha : a ∈ Icc lo hi
  · by_cases hb : b ∈ Icc lo hi
    · have he : clockCost lo hi b - clockCost lo hi a = (b : ℝ) - (a : ℝ) := by
        simp only [clockCost, ite_eq_left ha.2, ite_eq_left hb.2,
          max_eq_left (sub_nonneg.mpr (show (lo : ℝ) ≤ (a : ℝ) from ha.1)), max_eq_left (sub_nonneg.mpr (show (lo : ℝ) ≤ (b : ℝ) from hb.1))]
        ring
      rw [he]
      simp only [retimeExterior, ite_eq_left ha, ite_eq_left hb, transition_self D hN lo W hW]
      rw [norm_sub_rev]
      simpa only [transition_self D hN b W hW] using start a b hab le_rfl x
    · have hhb : hi < b := lt_of_not_ge fun h => hb ⟨ha.1.trans hab, h⟩
      simp only [retimeExterior, ite_eq_left ha, ite_eq_right hb]
      refine (start lo a ha.1 hab x).trans (mul_le_mul_of_nonneg_left ?_ hK)
      simp only [clockCost, ite_eq_right hhb.not_ge, ite_eq_left ha.2, max_eq_left (sub_nonneg.mpr (show (lo : ℝ) ≤ (a : ℝ) from ha.1))]
      linarith [show (a : ℝ) ≤ hi from ha.2]
  · by_cases hb : b ∈ Icc lo hi
    · have hal : a < lo := lt_of_not_ge fun h => ha ⟨h, hab.trans hb.2⟩
      have hF : Measurable (scalarColumnTransition D lo b W) := by
        rw [funext (transition_eq D lo b hb.1 W)]
        exact measurable_scalarTransitionExpectation _ (Real.sqrt_ne_zero'.mpr hd) _ _ _ hb.1 _ hW
      simp only [retimeExterior, ite_eq_right ha, ite_eq_left hb]
      rw [← transition_comp D hd hR hal.le hb.1 hW bW]
      have he : clockCost lo hi b - clockCost lo hi a = (b : ℝ) - (lo : ℝ) := by
        simp only [clockCost, ite_eq_left hb.2, ite_eq_left (hal.le.trans hlh),
          max_eq_left (sub_nonneg.mpr (show (lo : ℝ) ≤ (b : ℝ) from hb.1)), max_eq_right (sub_nonpos.mpr (show (a : ℝ) ≤ (lo : ℝ) from hal.le)), sub_zero]
      rw [he]
      refine transition_contraction D hd hal.le hF hW
        (transition_bound D hb.1 bW) bW (fun y => ?_) x
      rw [norm_sub_rev]
      simpa only [transition_self D hN b W hW] using start lo b hb.1 le_rfl y
    · simp only [retimeExterior, ite_eq_right ha, ite_eq_right hb, sub_self, norm_zero]
      exact mul_nonneg hK (sub_nonneg.mpr (clockCost_mono hlh hab))

private theorem product_difference {a b c d r s : ℝ}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hr : ‖a-c‖ ≤ r) (hs : ‖b-d‖ ≤ s) :
    ‖a*b-c*d‖ ≤ r+s := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hr)
    ((mul_le_of_le_one_left (norm_nonneg _) hc).trans hs)

private theorem tree_motion (D : Trial) (hN : 2 ≤ D.N)
    (hR : AdmissibleRow (responseScalarRow D)) (Q : ℕ → Level) (hQ : Antitone Q)
    {lo hi : Level} (hlh : lo ≤ hi) {K : ℝ} (hK : 0 ≤ K)
    (edge : ∀ {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)), L.length ≤ 6 →
      ∀ (a : Level), a ≤ Q d → ∀ x,
      ‖scalarColumnTransition D a (Q d) (treeValue D Q T L) x -
        scalarColumnTransition D (retimeExterior hi lo a) (retimeExterior hi lo (Q d))
          (treeValue D Q T L) x‖ ≤ K * (clockCost lo hi (Q d) - clockCost lo hi a))
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) (hL : L.length ≤ 6)
    (x : ℝ) :
    ‖treeValue D Q T L x - treeValue D (retimeExterior hi lo ∘ Q) T L x‖ ≤
      K * (L.length : ℝ) * (clockCost lo hi 1 - clockCost lo hi (Q d)) := by
  let Q' := retimeExterior hi lo ∘ Q
  have hQ' : Antitone Q' := (Marked.retimeExterior_monotone hi lo).comp_antitone hQ
  change ‖treeValue D Q T L x - treeValue D Q' T L x‖ ≤ _
  have hdiff (a b : Level) (hab : a ≤ b) : 0 ≤ clockCost lo hi b - clockCost lo hi a :=
    sub_nonneg.mpr (clockCost_mono hlh hab)
  have hd := speed_pos D hN
  induction T generalizing x with
  | leaf =>
    rw [treeValue_leaf D hR Q, treeValue_leaf D hR Q', sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (hdiff _ _ (Q 0).property.2)
  | @fork d T U ihT ihU =>
    rw [treeValue_fork D hR Q hQ, treeValue_fork D hR Q' hQ']
    have hlen := leaves_length L
    have hT : (leftLeaves L).length ≤ 6 := by omega
    have hU : (rightLeaves L).length ≤ 6 := by omega
    refine (product_difference (treeValue_bound D hR Q hQ U _ x)
      (treeValue_bound D hR Q' hQ' T _ x) (ihT _ hT x) (ihU _ hU x)).trans ?_
    rw [← hlen, Nat.cast_add]
    ring_nf
    rfl
  | @advance d T ih =>
    by_cases hl : L = []
    · simp only [hl, treeValue_nil D hR Q hQ, treeValue_nil D hR Q' hQ', sub_self, norm_zero,
        List.length_nil, Nat.cast_zero, mul_zero, zero_mul, le_rfl]
    have hlen : (1 : ℝ) ≤ L.length := by exact_mod_cast List.length_pos_of_ne_nil hl
    let a := Q (d+1)
    let b := Q d
    let W := treeValue D Q T L
    let W' := treeValue D Q' T L
    have hab : a ≤ b := hQ (Nat.le_succ d)
    have hab' : Q' (d+1) ≤ Q' d := hQ' (Nat.le_succ d)
    rw [treeValue_advance D hd hR Q hQ, treeValue_advance D hd hR Q' hQ']
    change ‖scalarColumnTransition D a b W x -
      scalarColumnTransition D (Q' (d+1)) (Q' d) W' x‖ ≤ _
    calc
      _ ≤ ‖scalarColumnTransition D a b W x - scalarColumnTransition D (Q' (d+1)) (Q' d) W x‖ +
          ‖scalarColumnTransition D (Q' (d+1)) (Q' d) W x -
            scalarColumnTransition D (Q' (d+1)) (Q' d) W' x‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (scalarColumnTransition D a b W x)
          (scalarColumnTransition D (Q' (d+1)) (Q' d) W x)
          (scalarColumnTransition D (Q' (d+1)) (Q' d) W' x)
      _ ≤ K * (clockCost lo hi b - clockCost lo hi a) +
          K * (L.length : ℝ) * (clockCost lo hi 1 - clockCost lo hi b) :=
        add_le_add (edge T L hL a hab x)
          (transition_contraction D hd hab' (treeValue_measurable D hR Q T L)
            (treeValue_measurable D hR Q' T L) (treeValue_bound D hR Q hQ T L)
            (treeValue_bound D hR Q' hQ' T L) (ih L hL) x)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hlen (mul_nonneg hK (hdiff a b hab))
        dsimp [a, b] at h ⊢
        linarith only [h]

private def spinRead {k : ℕ} (G : OriginalTree k)
    (z : Couplings 1 × ScalarRecord G.tree) (i : Fin k) : Configuration 1 :=
  spinAt (G.labels i) z.2

private theorem spinRead_measurable {k : ℕ} (G : OriginalTree k) :
    Measurable (spinRead G) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd

private def blockTest {k : ℕ} (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3))
    (σ : Fin k → Configuration 1) : ℝ :=
  ∏ i ∈ B, Paper.spinSign (σ (P i).1 0) * Paper.spinSign (σ (P i).2 0)

private def blockMoment (D : Trial) {k : ℕ} (G : OriginalTree k)
    (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) : ℝ :=
  ∫ z, blockTest P B (spinRead G z) ∂rawLaw (responseScalarRow D) G.level G.tree

private def blockLeaves {k : ℕ} (G : OriginalTree k)
    (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) : List (SpinAddress G.tree) :=
  B.toList.flatMap fun i => [G.labels (P i).1, G.labels (P i).2]

private theorem blockLeaves_length {k : ℕ} (G : OriginalTree k)
    (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    (blockLeaves G P B).length ≤ 6 := by
  have h (L : List (Fin 3)) :
      (L.flatMap fun i => [G.labels (P i).1, G.labels (P i).2]).length = 2*L.length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  have hB : B.card ≤ 3 := by simpa using Finset.card_le_univ B
  rw [blockLeaves, h, Finset.length_toList]
  omega

private theorem blockLeaves_spin {k : ℕ} (G : OriginalTree k)
    (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) (y : ScalarRecord G.tree) :
    spinProduct G.tree (blockLeaves G P B) y = blockTest P B (spinRead G (0,y)) := by
  let f := fun i : Fin 3 =>
    Paper.spinSign ((spinAt (G.labels (P i).1) y : Configuration 1) 0) *
      Paper.spinSign ((spinAt (G.labels (P i).2) y : Configuration 1) 0)
  have h (L : List (Fin 3)) :
      spinProduct G.tree (L.flatMap fun i => [G.labels (P i).1, G.labels (P i).2]) y =
        (L.map f).prod := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      change Paper.spinSign ((spinAt (G.labels (P a).1) y : Configuration 1) 0) *
        (Paper.spinSign ((spinAt (G.labels (P a).2) y : Configuration 1) 0) *
          spinProduct G.tree (L.flatMap fun i => [G.labels (P i).1, G.labels (P i).2]) y) =
        f a * (L.map f).prod
      rw [ih, ← mul_assoc]
  change spinProduct G.tree (blockLeaves G P B) y = B.prod f
  rw [blockLeaves, h, ← List.prod_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset]

private theorem blockMoment_treeValue (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    {k : ℕ} (G : OriginalTree k) (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    blockMoment D G P B = treeValue D G.level G.tree (blockLeaves G P B) 0 := by
  let R := responseScalarRow D
  let Q := G.level
  let T := G.tree
  let κ := rowRootRecordKernel R Q (rowScheduleKernel R Q) T
  have rows := Marked.normalizedRowLawsV3.1 1 R hR
  let _ : IsProbabilityMeasure (rowRoot R) := rows.1
  let _ : IsProbabilityMeasure (rawLaw R Q T) :=
    rows.2.2.2.2.2.2.2 G.depth Q T G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ := Subdivision.rowRecordKernel_markov_admissible R hR Q G.schedule.1 T
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  have he : rawLaw R Q T = rowRoot R ⊗ₘ κ :=
    rawLaw_eq_compProd R Q _ (Subdivision.rowScheduleKernel_markov_admissible R hR Q G.schedule.1)
      (Subdivision.rowScheduleKernel_apply_admissible R hR Q) T
  let F := fun z : Couplings 1 × ScalarRecord T => blockTest P B (spinRead G z)
  have hF : Measurable F := (measurable_of_finite (blockTest P B)).comp (spinRead_measurable G)
  have hint : Integrable F (rawLaw R Q T) := prob_integrable hF (C := 1) (fun z => by
    simp only [F, blockTest, Real.norm_eq_abs, Finset.abs_prod, abs_mul, Paper.abs_spinSign,
      one_mul, Finset.prod_const_one, le_rfl])
  rw [he] at hint
  change (∫ z, F z ∂rawLaw R Q T) = _
  rw [he, Measure.integral_compProd hint]
  have hinner (g : Couplings 1) : (∫ y, F (g,y) ∂κ g) =
      treeValue D Q T (blockLeaves G P B) 0 := by
    rw [couplingsOne_zero g]
    have hk : κ 0 = treeContinuation R 0 Q T 0 := by
      unfold κ rowRootRecordKernel
      rw [Kernel.comap_apply, Subdivision.rowRecordKernel_apply_admissible R hR Q G.schedule.1]
    rw [hk, treeValue]
    apply integral_congr_ae
    exact .of_forall fun y => (blockLeaves_spin G P B y).symm
  simp only [hinner, integral_const, probReal_univ, one_smul]
  rfl

private theorem matched_blockMoment (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    {k l : ℕ} (G : OriginalTree k) (H : OriginalTree l) (e : Fin k ≃ Fin l)
    (P : Fin 3 → Fin k × Fin k) (P' : Fin 3 → Fin l × Fin l)
    (hp : ∀ b, (e (P b).1, e (P b).2) = P' b)
    (hm : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel H.level (H.labels (e i)) (H.labels (e j))) (B : Finset (Fin 3)) :
    blockMoment D G P B = blockMoment D H P' B := by
  let R := responseScalarRow D
  let J : OriginalTree k := { H with labels := e.trans H.labels }
  have hLaw : (rawLaw R G.level G.tree).map (spinRead G) =
      (rawLaw R J.level J.tree).map (spinRead J) :=
    Marked.rawSpinLaw_eq_of_sameMeetsV3 R hR G J hm
  have hT : Measurable (blockTest P B) := measurable_of_finite _
  unfold blockMoment
  rw [← integral_map (spinRead_measurable G).aemeasurable hT.aestronglyMeasurable,
    hLaw, integral_map (spinRead_measurable J).aemeasurable hT.aestronglyMeasurable]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  unfold blockTest
  apply Finset.prod_congr rfl
  intro i _
  have h₁ : e (P i).1 = (P' i).1 := congrArg Prod.fst (hp i)
  have h₂ : e (P i).2 = (P' i).2 := congrArg Prod.snd (hp i)
  change Paper.spinSign (spinRead H z (e (P i).1) 0) *
    Paper.spinSign (spinRead H z (e (P i).2) 0) = _
  rw [h₁, h₂]

private theorem clock_properties (transport : VarianceMapTransportStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hD : SectionFive D K tag) :
    StrictMono (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 ∧
    imageProfile D ∈ scalarFloor D.s ∧
    ∀ p q : Level, p < q →
      (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
  have h := transport D K tag hD
  have of_geom (geom : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
      StrictMono (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 ∧
      imageProfile D ∈ scalarFloor D.s ∧
      ∀ p q : Level, p < q →
        (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
    obtain ⟨_, _, _, _, hm, h₀, h₁, hL, _⟩ := geom
    exact ⟨hm, h₀, h₁, mass.2.1, fun p q hpq => (hL p q hpq).2⟩
  cases tag with
  | ordinary =>
    change varianceMap D = id at h
    have hprofile : imageProfile D = D.profile.val := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [imageProfile, h]
    rw [hprofile, h]
    refine ⟨strictMono_id, rfl, rfl, D.profile.property, ?_⟩
    intro p q hpq
    change (q : ℝ) - (p : ℝ) ≤ 4*((q : ℝ) - (p : ℝ))
    linarith [show (p : ℝ) < q from hpq]
  | hard => exact of_geom h.1 h.2
  | middle => exact of_geom h.1 h.2

private def clockedTree (D : Trial) (hm : Monotone (varianceMap D))
    (h₀ : varianceMap D 0 = 0) (h₁ : varianceMap D 1 = 1) {k : ℕ} (G : OriginalTree k) :
    OriginalTree k :=
  { G with
    level := varianceMap D ∘ G.level
    schedule := ⟨hm.comp_antitone G.schedule.1,
      by simp only [Function.comp_apply, G.schedule.2.1, h₁],
      by simp only [Function.comp_apply, G.schedule.2.2, h₀]⟩ }

private theorem retime_clock {f : Level → Level} (hf : StrictMono f) (p q r : Level) :
    f (retimeExterior p q r) = retimeExterior (f p) (f q) (f r) := by
  have h : f r ∈ Icc (f q) (f p) ↔ r ∈ Icc q p := by
    simp only [mem_Icc, hf.le_iff_le]
  by_cases hr : r ∈ Icc q p
  · rw [retimeExterior, retimeExterior, ite_eq_left hr, ite_eq_left (h.mpr hr)]
  · rw [retimeExterior, retimeExterior, ite_eq_right hr, ite_eq_right (fun hh => hr (h.mp hh))]

private theorem blockMoment_relevel (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    {k : ℕ} (O : OriginalTree k) (f : ℕ → Level) (hf : Antitone f ∧ f 0 = 1 ∧ f O.depth = 0)
    (P : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    blockMoment D { O with level := f, schedule := hf } P B =
      treeValue D f O.tree (blockLeaves O P B) 0 := by
  rw [blockMoment_treeValue D hR]
  rfl

end SKUpper

open SKUpper in
public theorem SKUpper.W.K_III_9_8_scalar_motion_V5_e94493949e1f.main :
    SKUpper.PhysicalColumnScalarFlowProductStatement → SKUpper.VarianceMapTransportStatement →
    SKUpper.RawNormalizationStatement → SKUpper.PairedFusionScalarBlockMotionV5Statement := by
  intro flow transport _ β hβ
  choose A hA hA₂ hJets using fun n => jet_constants flow.2.1 β hβ n
  let J : ℝ := (A 2)^22
  let M : ℝ := 2 * β^2 * J
  have hJ : 0 < J := pow_pos (zero_lt_one.trans_le (hA 2)) _
  have hM : 0 < M := by
    have hβ₀ : 0 < β := zero_lt_one.trans hβ
    positivity
  refine ⟨48*M, by positivity, ?_⟩
  intro D K tag hD hSection p q _hq hqp hp hwidth choice u v u' v'
  let X := choice.strict.val.summand u v
  let Y := choice.tied.val.summand u' v'
  change FusionSummandMeetMatchV5 p q X Y → ∀ B : Finset (Fin 3),
    |scalarPairMoment D X 0 1 B| ≤ 1 ∧ |scalarPairMoment D Y 0 1 B| ≤ 1 ∧
    |scalarPairMoment D X 0 1 B - scalarPairMoment D Y 0 1 B| ≤ 48*M*signedMesh D
  intro matched B
  obtain ⟨e, hOld, hFirst, hSecond, hMeet⟩ := matched
  have hN : 2 ≤ D.N := hSection.2.1
  have hd := speed_pos D hN
  obtain ⟨hm, h₀, h₁, hf, hgap⟩ := clock_properties transport D K tag hSection
  let R := responseScalarRow D
  have hR : AdmissibleRow R := scalarRow_admissible D hd hf
  let lo := varianceMap D q
  let hi := varianceMap D p
  have hlh : lo ≤ hi := (hm hqp).le
  have hhi : hi < 1 := by simpa only [h₁] using hm hp
  let G := clockedTree D hm.monotone h₀ h₁ X.history.original
  let H := clockedTree D hm.monotone h₀ h₁ Y.history.original
  let G' := clockedTree D hm.monotone h₀ h₁ (Marked.retimedOriginalV2 p q hp X.history.original)
  let P := X.pair 0 1
  let P' := Y.pair 0 1
  have hX : scalarPairMoment D X 0 1 B = blockMoment D G P B := rfl
  have hY : scalarPairMoment D Y 0 1 B = blockMoment D H P' B := rfl
  have hMatch : blockMoment D G' P B = blockMoment D H P' B := by
    refine matched_blockMoment D hR G' H e P P' ?_ ?_ B
    · intro i
      fin_cases i
      · exact Prod.ext (hOld 0) (hOld 1)
      · exact hFirst
      · exact hSecond
    · intro i j
      exact congrArg (varianceMap D) (hMeet i j)
  have hQ' : G'.level = retimeExterior hi lo ∘ G.level :=
    funext fun n => retime_clock hm p q (X.history.original.level n)
  let L := blockLeaves G P B
  have hL : L.length ≤ 6 := blockLeaves_length G P B
  have hEdge {d : ℕ} (T : FiniteTerminalGenealogy d) (S : List (SpinAddress T))
      (hS : S.length ≤ 6) (a : Level) (ha : a ≤ G.level d) (x : ℝ) :
      ‖scalarColumnTransition D a (G.level d) (treeValue D G.level T S) x -
        scalarColumnTransition D (retimeExterior hi lo a) (retimeExterior hi lo (G.level d))
          (treeValue D G.level T S) x‖ ≤ M * (clockCost lo hi (G.level d) - clockCost lo hi a) := by
    let W := treeValue D G.level T S
    have hW : Measurable W := treeValue_measurable D hR G.level T S
    have jets (n : ℕ) (s : Level) (hs : s ≤ G.level d) :
        BoundedJets n ((A n)^(4*S.length-2)) (scalarColumnTransition D s (G.level d) W) :=
      tree_jets D hN hR G.level G.schedule.1 n (hA n) (hA₂ n)
        (hJets n D hD hN).1 (hJets n D hD hN).2 T S s hs
    have hSmooth (n : ℕ) :
        ContDiff ℝ n W ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖iteratedDeriv n W x‖ ≤ K := by
      have hj := jets n (G.level d) le_rfl
      rw [funext (transition_self D hN _ _ hW)] at hj
      exact ⟨hj.1, _, pow_nonneg (zero_le_one.trans (hA n)) _, hj.2 n le_rfl⟩
    have hJets₂ (s : Level) (hs : s ≤ G.level d) :
        BoundedJets 2 J (scalarColumnTransition D s (G.level d) W) :=
      (jets 2 s hs).weaken (pow_le_pow_right₀ (hA 2) (by omega))
    exact moved_transition D hN hR hlh ha hW (treeValue_bound D hR G.level G.schedule.1 T S)
      hM.le (fun _ _ hst ht y => transition_start_motion flow.2.1 D hN hD hSmooth hJets₂ hst ht y) x
  have hMotion := tree_motion D hN hR G.level G.schedule.1 hlh hM.le hEdge G.tree L hL 0
  have cost₀ : clockCost lo hi (G.level G.depth) = 0 := by
    rw [G.schedule.2.2]
    simp only [clockCost, ite_eq_left (show (0 : Level) ≤ hi from hi.property.1),
      max_eq_right (by simpa using neg_nonpos.mpr lo.property.1 : ((0 : Level) : ℝ) - lo ≤ 0)]
  have cost₁ : clockCost lo hi 1 = 2*((hi : ℝ)-(lo : ℝ)) := ite_eq_right hhi.not_ge
  rw [cost₀, cost₁, sub_zero] at hMotion
  have hmesh : (hi : ℝ) - (lo : ℝ) ≤ 4*signedMesh D :=
    (hgap q p hqp).trans (mul_le_mul_of_nonneg_left hwidth (by norm_num))
  have hConstant : M * (L.length : ℝ) * (2*((hi : ℝ)-(lo : ℝ))) ≤ 48*M*signedMesh D := by
    have hlen : (L.length : ℝ) ≤ 6 := by exact_mod_cast hL
    have htime : 0 ≤ (hi : ℝ) - (lo : ℝ) := sub_nonneg.mpr hlh
    calc
      _ ≤ M*6*(2*((hi : ℝ)-(lo : ℝ))) := by gcongr
      _ ≤ M*6*(2*(4*signedMesh D)) := by gcongr
      _ = _ := by ring
  simp only [hX, hY, ← Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [blockMoment_treeValue D hR]
    exact treeValue_bound D hR G.level G.schedule.1 G.tree L 0
  · rw [blockMoment_treeValue D hR]
    exact treeValue_bound D hR H.level H.schedule.1 H.tree (blockLeaves H P' B) 0
  · have hG' : blockMoment D G' P B = treeValue D G'.level G.tree L 0 :=
      blockMoment_relevel D hR G G'.level G'.schedule P B
    rw [← hMatch, blockMoment_treeValue D hR G, hG', hQ']
    exact hMotion.trans hConstant
