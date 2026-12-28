module
public import QuantitativeFollowup.ScalarFutureDiagonal
public import FRSB.WienerReflection
public import FRSB.ConstantMassParity
public import FRSB.BrownianCrossVariance

@[expose] public section
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter QuantitativeFollowup FourPapersCommon
open scoped NNReal Topology

namespace SKUpper

theorem reservedScalarRestartEndpoint_reflectV5 (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ)
    (W : C(Paper.Overlap, ℝ)) :
    parisiPhysicalRestartEndpoint β μ a b hab (-x, -W) =
      -parisiPhysicalRestartEndpoint β μ a b hab (x, W) := by
  let ν := Paper.parisiRestartMeasure μ a a.property.1
  let G := Paper.parisiRestartGradient β μ a
  let w := Paper.parisiNoiseExtension (zero_le_one : (0 : ℝ) ≤ 1) (-W)
  let Y := scalarRestartFlow β μ a a.property.1 x W
  let V := scalarRestartFlow β μ a a.property.1 (-x) (-W)
  have normWindow : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
  have inUnit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 - (a : ℝ))) : t ∈ Icc (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans (sub_le_self _ a.property.1)⟩
  have eqV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (a : ℝ))) :
      V t = -x + β * w t + ∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (V s) :=
    scalarRestartFlow_equation β μ a a.property.1 (-x) (-W) t (inUnit ht)
  have eqY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 - (a : ℝ))) :
      -Y t = -x + β * w t + ∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (-Y s) := by
    have eq := scalarRestartFlow_equation β μ a a.property.1 x W t (inUnit ht)
    have negNoise : w t = -Paper.parisiNoiseExtension (zero_le_one : (0 : ℝ) ≤ 1) W t := rfl
    have negDrift : (∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (-Y s)) =
        -(∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (Y s)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hx : (a : ℝ) + s ∈ Icc (0 : ℝ) 1 :=
        ⟨add_nonneg a.property.1 hs.1, by linarith [hs.2, ht.2]⟩
      change β ^ 2 * Paper.parisiCDF ν s * Paper.parisiGradient β μ ((a : ℝ)+s, -Y s) = _
      rw [FRSB.parisiGradient_odd β hβ μ _ _ hx, mul_neg]
      rfl
    rw [negNoise, negDrift]
    change Y t = _ at eq
    rw [eq]
    change -(x + β * Paper.parisiNoiseExtension zero_le_one W t +
      (∫ s in 0..t, β ^ 2 * Paper.parisiCDF ν s * G s (Y s))) = _
    ring
  have hc := Paper.continuous_parisiRestartGradient β μ a
  have hb := Paper.norm_parisiRestartGradient_le_one β μ a
  have hL := Paper.lipschitzWith_parisiRestartGradient β μ a
  have hw := Paper.continuous_parisiNoiseExtension (zero_le_one : (0 : ℝ) ≤ 1) (-W)
  have hY := (continuous_scalarRestartFlow β μ a a.property.1 x W).neg
  have hV := continuous_scalarRestartFlow β μ a a.property.1 (-x) (-W)
  have hu := Paper.parisiStateReal_unique β (-x) ν G hc hb hL
    (1 - (a : ℝ)) normWindow w hw V hV eqV
  have hv := Paper.parisiStateReal_unique β (-x) ν G hc hb hL
    (1 - (a : ℝ)) normWindow w hw (fun t => -Y t) hY eqY
  have hq : (b : ℝ) - a ∈ Icc (0 : ℝ) (1 - (a : ℝ)) :=
    ⟨sub_nonneg.mpr hab, sub_le_sub_right b.property.2 _⟩
  rw [scalarPhysicalRestartEndpoint_eq_flow, scalarPhysicalRestartEndpoint_eq_flow]
  exact (hu hq).trans (hv hq).symm

theorem reservedScalarTransition_oddV5 (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    (F : ℝ → ℝ) (hF : Measurable F) (odd : Function.Odd F) :
    Function.Odd (scalarTransitionExpectation β μ a b hab F) := by
  intro x
  let atNeg := fun W : C(Paper.Overlap, ℝ) =>
    F (parisiPhysicalRestartEndpoint β μ a b hab (-x,W))
  have hEnd : Measurable atNeg := hF.comp
    ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
      (measurable_const.prodMk measurable_id))
  have h := integral_map (μ := Paper.canonicalWienerMeasure)
    (continuous_neg.measurable.aemeasurable : AEMeasurable (fun W : C(Paper.Overlap, ℝ) => -W) _)
    hEnd.aestronglyMeasurable
  rw [FRSB.canonicalWienerMeasure_reflection] at h
  change (∫ W, atNeg W ∂Paper.canonicalWienerMeasure) = _
  rw [h]
  unfold scalarTransitionExpectation
  rw [← integral_neg]
  congr 1
  funext W
  change F (parisiPhysicalRestartEndpoint β μ a b hab (-x,-W)) =
    -F (parisiPhysicalRestartEndpoint β μ a b hab (x,W))
  rw [reservedScalarRestartEndpoint_reflectV5 β hβ μ a b hab x W, odd]

def reservedScalarFlowGainV5 (β t : ℝ) : ℝ≥0 := (Real.exp (β ^ 2 * t)).toNNReal

theorem reservedScalarFlowGainV5_coe (β t : ℝ) : (reservedScalarFlowGainV5 β t : ℝ) = Real.exp (β ^ 2 * t) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

theorem reservedScalarRestartEndpoint_lipschitzV5 (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    (W : C(Paper.Overlap, ℝ)) :
    LipschitzWith (reservedScalarFlowGainV5 β ((b : ℝ) - a))
      (fun x => parisiPhysicalRestartEndpoint β μ a b hab (x,W)) := by
  have hd (x : ℝ) := hasDerivAt_scalarPhysicalRestartEndpoint_initial β hβ μ a b hab x W
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
  intro x
  let t : ℝ := (b : ℝ) - a
  have ht : 0 ≤ t := sub_nonneg.mpr hab
  change ‖deriv (fun y => parisiPhysicalRestartEndpoint β μ a b hab (y,W)) x‖ ≤
    (reservedScalarFlowGainV5 β t : ℝ)
  rw [(hd x).deriv, reservedScalarFlowGainV5_coe]
  unfold scalarRestartFlowJacobian
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := t) (C := β ^ 2) (fun s _ => norm_scalarRestartDriftDerivative_le β μ a a.property.1
      s (scalarRestartFlow β μ a a.property.1 x W s))
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using (le_abs_self _).trans h

theorem reservedScalarTransition_lipschitzV5 (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    (F : ℝ → ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) (hF₁ : ∀ y, ‖F y‖ ≤ 1) :
    LipschitzWith (L * reservedScalarFlowGainV5 β ((b : ℝ) - a))
      (scalarTransitionExpectation β μ a b hab F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let payoff := fun x (W : C(Paper.Overlap, ℝ)) =>
    F (parisiPhysicalRestartEndpoint β μ a b hab (x,W))
  have hInt (w : ℝ) : Integrable (payoff w) Paper.canonicalWienerMeasure := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (hF.continuous.measurable.comp
        ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · exact .of_forall fun W => hF₁ _
  rw [dist_eq_norm]
  change ‖(∫ W, payoff x W ∂Paper.canonicalWienerMeasure) -
    ∫ W, payoff y W ∂Paper.canonicalWienerMeasure‖ ≤ _
  rw [← integral_sub (hInt x) (hInt y), NNReal.coe_mul]
  have h := norm_integral_le_of_norm_le_const (μ := Paper.canonicalWienerMeasure)
    (C := (L : ℝ) * (reservedScalarFlowGainV5 β ((b : ℝ) - a) : ℝ) * dist x y)
    (f := fun W => payoff x W - payoff y W) ?_
  · simpa only [probReal_univ, mul_one] using h
  · refine .of_forall fun W => ?_
    have hxy := (hF.comp (reservedScalarRestartEndpoint_lipschitzV5 β hβ μ a b hab W)).dist_le_mul x y
    simpa only [dist_eq_norm, Function.comp_apply, payoff, NNReal.coe_mul] using hxy

theorem reservedScalarTransition_rootSecondMomentV5 (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    Integrable (fun W => (parisiPhysicalRestartEndpoint β μ 0 q q.property.1 (0,W))^2)
      Paper.canonicalWienerMeasure ∧
    scalarTransitionExpectation β μ 0 q q.property.1 (fun y => y^2) 0 ≤
      (2*β^2 + 2*β^4) * (q : ℝ) := by
  let state := fun W : C(Paper.Overlap, ℝ) => parisiPhysicalRestartEndpoint β μ 0 q q.property.1 (0,W)
  let noise := fun W : C(Paper.Overlap, ℝ) => β * W q
  have hs : Measurable state :=
    (measurable_parisiPhysicalRestartEndpoint β hβ μ 0 q q.property.1).comp
      (measurable_const.prodMk measurable_id)
  have hn : Measurable noise := (ContinuousMap.measurable_eval q).const_mul β
  have hbound (W : C(Paper.Overlap, ℝ)) : state W ^ 2 ≤ 2 * (noise W)^2 + 2 * (β^2*(q : ℝ))^2 := by
    let flow := scalarRestartFlow β μ 0 (show (0 : ℝ) ≤ 0 from le_rfl) 0 W
    let drift := fun s => scalarRestartDriftField β μ 0 le_rfl s (flow s)
    have eq : state W = noise W + ∫ s in 0..(q : ℝ), drift s := by
      dsimp only [state]
      rw [scalarPhysicalRestartEndpoint_eq_flow]
      change flow ((q : ℝ) - 0) = _
      rw [sub_zero]
      change scalarRestartFlow β μ 0 le_rfl 0 W q = _
      rw [scalarRestartFlow_equation β μ 0 le_rfl 0 W q q.property, zero_add]
      rw [show Paper.parisiNoiseExtension zero_le_one W q = W q by
        exact congrArg W (projIcc_of_mem zero_le_one q.property)]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := (q : ℝ)) (C := β ^ 2) (f := drift) (fun s _ =>
        (scalarRestartDriftField_data β μ 0 le_rfl).norm_le s (flow s))
    rw [sub_zero, abs_of_nonneg q.property.1, Real.norm_eq_abs] at hi
    have sq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sq_nonneg β) q.property.1)).2 hi
    rw [sq_abs] at sq
    rw [eq]
    nlinarith [sq_nonneg (noise W - ∫ s in 0..(q : ℝ), drift s)]
  have gauss := FRSB.hasLaw_scaledBrownian β (q : ℝ).toNNReal
  have hnoiseInt : Integrable (fun W => (noise W)^2) Paper.canonicalWienerMeasure := by
    unfold Paper.canonicalWienerMeasure
    apply (integrable_map_measure (hn.pow_const 2).aestronglyMeasurable
      Paper.measurable_canonicalBrownianPath.aemeasurable).2
    exact gauss.hasGaussianLaw.memLp_two.integrable_sq
  have hnoiseSq : (∫ W, (noise W)^2 ∂Paper.canonicalWienerMeasure) = β ^ 2 * (q : ℝ) := by
    unfold Paper.canonicalWienerMeasure
    rw [integral_map Paper.measurable_canonicalBrownianPath.aemeasurable (hn.pow_const 2).aestronglyMeasurable]
    change (∫ sample : Paper.BrownianSample, (β * Paper.canonicalBrownian (q : ℝ).toNNReal sample)^2
      ∂Paper.canonicalBrownianMeasure) = _
    simpa only [Paper.canonicalBrownian_zero,
      sub_zero, NNReal.coe_zero, Real.coe_toNNReal _ q.property.1] using
      FRSB.integral_square_scaledBrownian_increment β 0 (q : ℝ).toNNReal (by positivity)
  let majorant := fun W => 2 * (noise W)^2 + 2 * (β^2*(q : ℝ))^2
  have hmajorant : Integrable majorant Paper.canonicalWienerMeasure :=
    (hnoiseInt.const_mul 2).add (integrable_const _)
  have hState : Integrable (fun W => (state W)^2) Paper.canonicalWienerMeasure :=
    hmajorant.mono' (hs.pow_const 2).aestronglyMeasurable (.of_forall fun W => by
      simpa only [norm_pow, Real.norm_eq_abs, sq_abs] using hbound W)
  refine ⟨hState, ?_⟩
  change (∫ W, (state W)^2 ∂Paper.canonicalWienerMeasure) ≤ _
  calc
    _ ≤ ∫ W, majorant W ∂Paper.canonicalWienerMeasure := integral_mono hState hmajorant hbound
    _ = 2 * (β ^ 2 * (q : ℝ)) + 2 * (β^2 * (q : ℝ))^2 := by
      rw [show majorant = fun W => 2 * (noise W)^2 + 2 * (β^2*(q : ℝ))^2 from rfl,
        integral_add (hnoiseInt.const_mul 2) (integrable_const _), integral_const_mul, hnoiseSq]
      simp
    _ ≤ (2*β^2 + 2*β^4) * (q : ℝ) := by
      have hq : (q : ℝ)^2 ≤ (q : ℝ) := by nlinarith [q.property.1, q.property.2]
      nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (β^2))]

end SKUpper
