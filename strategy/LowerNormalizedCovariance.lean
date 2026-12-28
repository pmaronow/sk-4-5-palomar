module
public import LowerConditionalSquare
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

def normalizedCovariance (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) : ℝ :=
  max 0 (min 4 (covarianceForm D q (sweepUnit D v) ω))

theorem normalizedCovariance_bounds (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    normalizedCovariance D q v ω ∈ Icc 0 4 :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem normalizedCovariance_uncurry (D : Trial) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Field D.N × Point D =>
      normalizedCovariance D z.1 z.2.1 z.2.2) := by
  let Ω := Level × Field D.N × Point D
  have hv : Measurable (fun z : Ω => z.2.1) := measurable_fst.comp measurable_snd
  have hu : Measurable (fun z : Ω => sweepUnit D z.2.1) := hv.norm.inv.smul hv
  have h : Measurable (fun z : Ω => covarianceForm D z.1 (sweepUnit D z.2.1) z.2.2) :=
    (covarianceForm_uncurry D hρ).comp
      (measurable_fst.prodMk (hu.prodMk (measurable_snd.comp measurable_snd)))
  exact measurable_const.max (measurable_const.min h)

theorem exit_proj_eq_inner (D : Trial) (v : Field D.N) (u : Field D.N) :
    Exit.proj v u = ⟪sweepUnit D v,u⟫_ℝ^2 := by
  unfold Exit.proj sweepUnit
  rw [real_inner_smul_left,div_eq_inv_mul,mul_pow,mul_pow,sq_abs]

theorem exit_proj_bounds (D : Trial) (q : Level) (v : Field D.N) (ω : Point D) :
    Exit.proj v (residual D q ω) ∈ Icc 0 4 := by
  rw [exit_proj_eq_inner D,← sq_abs]
  have h : |⟪sweepUnit D v,residual D q ω⟫_ℝ| ≤ 2 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (unitNorm D v) (residualNorm D q ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 2))
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)⟩

theorem condExp_exit_proj {D : Trial} {q : Level} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {V : Point D → Field D.N} (hV : Measurable[past D q] V) :
    (law D)[(fun ω => Exit.proj (V ω) (residual D q ω)) | past D q] =ᵐ[law D]
      fun ω => normalizedCovariance D q (V ω) ω := by
  have hN' : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let Z := fun ω => Exit.proj (V ω) (residual D q ω)
  have h := condExp_projected_square hN hρ (unitMeas hV) (fun ω => unitNorm D (V ω))
  simp_rw [← exit_proj_eq_inner D] at h
  have hZ0 : 0 ≤ᵐ[law D] Z := .of_forall fun ω => (exit_proj_bounds D q (V ω) ω).1
  have hZ4 : Z ≤ᵐ[law D] fun _ => (4:ℝ) :=
    .of_forall fun ω => (exit_proj_bounds D q (V ω) ω).2
  have hz := projIntegrable hN hρ hV q 1
  have hiz : Integrable Z (law D) := by simpa only [Z,pow_one] using hz
  have hG4 := condExp_mono (m := past D q) hiz (integrable_const _) hZ4
  rw [condExp_const (pastLe hN hρ q)] at hG4
  filter_upwards [h,condExp_nonneg (m := past D q) hZ0,hG4] with ω hw h0 h4
  change (law D)[Z|past D q] ω = covarianceForm D q (sweepUnit D (V ω)) ω at hw
  change 0 ≤ (law D)[Z|past D q] ω at h0
  change (law D)[Z|past D q] ω ≤ 4 at h4
  rw [normalizedCovariance,← hw,min_eq_right h4,max_eq_right h0]

theorem normalizedCovariance_moment {D : Trial} {a b : Level} (hN : 2 ≤ D.N)
    (hρ : 0 < D.ρ) (hab : a < b) {V : Point D → Field D.N}
    (hV : Measurable[past D a] V) (k : ℕ) (hk : 0 < k) :
    (∫ ω, normalizedCovariance D b (V ω) ω^k ∂law D) ≤
      10*k.factorial*(432/elapsedClock D a b)^k := by
  have hPhys : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let Z := fun ω => Exit.proj (V ω) (residual D b ω)
  let G := fun ω => normalizedCovariance D b (V ω) ω
  have hq := condExp_exit_proj hN hρ (hV.mono (pastMono D hab.le) le_rfl)
  have hZi := projIntegrable hN hρ hV b k
  have hZr : Integrable (fun ω => ‖Z ω‖ ^ (k:ℝ)) (law D) := by
    simp only [Real.rpow_natCast]
    refine hZi.congr (.of_forall fun ω => ?_)
    change Z ω^k = ‖Z ω‖^k
    rw [Real.norm_of_nonneg (exit_proj_bounds D b (V ω) ω).1]
  have hJ := _root_.Integrable.norm_condExp_rpow_le (m := past D b)
    (show (1:ℝ) ≤ k by exact_mod_cast hk) hZr
  simp only [Real.rpow_natCast] at hJ
  have hI : (∫ ω, G ω^k ∂law D) ≤ ∫ ω, Z ω^k ∂law D := by
    rw [← integral_condExp (pastLe hN hρ b) (f := fun ω => Z ω^k)]
    refine integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg
      (normalizedCovariance_bounds D b (V ω) ω).1 _) integrable_condExp ?_
    have hQ : (law D)[(fun ω => ‖Z ω‖^k)|past D b] =ᵐ[law D]
        (law D)[(fun ω => Z ω^k)|past D b] := condExp_congr_ae (.of_forall fun ω =>
      congrArg (fun x : ℝ => x^k) (Real.norm_of_nonneg (exit_proj_bounds D b (V ω) ω).1))
    filter_upwards [hq,hJ,hQ] with ω hω hj hq'
    change (law D)[Z|past D b] ω = G ω at hω
    change G ω^k ≤ (law D)[(fun ω => Z ω^k)|past D b] ω
    rw [hω,Real.norm_of_nonneg (normalizedCovariance_bounds D b (V ω) ω).1] at hj
    exact hj.trans_eq hq'
  refine hI.trans ?_
  simpa only [Z,Measure.restrict_univ,probReal_univ,mul_one] using
    projectedMoment hN hρ hab hV (MeasurableSet.univ (m := past D a)) k

end
end SKSharp.Path
