module
public import EnergyWeightedResidual
public import QuantitativePaper.VectorMeasureHessianProcess
public import QuantitativePaper.VectorMeasureKernelMean
public import ScorePath

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def rawHessian (D : Trial) (q : Level) (ω : Sample D) : Field D.N →L[ℝ] Field D.N :=
  vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1

def normalizedHessian (D : Trial) (q : Level) (ω : Sample D) : Field D.N →L[ℝ] Field D.N :=
  (D.N:ℝ)⁻¹ • rawHessian D q ω

def markedCross (D : Trial) (q u : Level) (ω : Sample D) : ℝ :=
  ⟪Path.residual D q ω, normalizedHessian D q ω (Path.residual D u ω)⟫_ℝ

theorem oldTime_strict (D : Trial) (hρ : 0 < D.ρ) : oldTime D < 1 := by unfold oldTime; linarith

theorem measurable_rawHessian (D : Trial) : Measurable (Function.uncurry (rawHessian D)) := by
  let Ω := Level × Sample D
  let T : Ω → ℝ≥0 × VectorDisorderBrownianSample D.N := fun p => ((p.1:ℝ).toNNReal,p.2.1)
  have hT : Measurable T :=
    (continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)
  let X := fun p : Ω => vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (p.1:ℝ).toNNReal p.2.1
  have hX₀ : Measurable ((Function.uncurry (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D))) ∘ T) :=
    (measurable_uncurry_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)).comp hT
  have hX : Measurable X := by simpa only [Function.comp_def,Function.uncurry,T,X] using hX₀
  let Z : Ω → Level × VectorParameter D.N := fun p => (p.1,(p.2.1.1,X p))
  have hZ : Measurable Z := measurable_fst.prodMk
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk hX)
  let F := fun z : Level × VectorParameter D.N =>
    vectorMeasureHessian D.profile.val D.β (oldTime D) z.1 z.2.1 z.2.2
  have hF : Measurable F := (continuous_vectorMeasureHessian D.profile.val D.β (oldTime D) (oldTimeBound D)).measurable
  have h : Measurable (F ∘ Z) := hF.comp hZ
  change Measurable (fun p : Ω => rawHessian D p.1 p.2)
  exact h

theorem rawHessian_prefix (D : Trial) (q : Level) (σ : Configuration D.N) :
    Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => rawHessian D q (ω,σ)) :=
  adapted_vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q

theorem normalizedHessian_bound (D : Trial) (q : Level) (ω : Sample D) : ‖normalizedHessian D q ω‖ ≤ 1 := by
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have h := norm_vectorMeasureHessianProcess_le D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1
  rw [normalizedHessian,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hN.le)).trans_eq (inv_mul_cancel₀ hN.ne')

theorem residual_raw (D : Trial) (q : Level) (ω : Sample D) :
    Path.residual D q ω = (Real.sqrt (D.N:ℝ))⁻¹ •
      measureRawResidual D.profile.val D.β (oldTime D) (oldTimeBound D) q ω := by
  unfold Path.residual Path.x Path.spin sweepMean sweepSpin measureRawResidual
  rw [smul_sub]
  rfl

theorem measurable_markedResidual (D : Trial) : Measurable (fun p : Level × Sample D => Path.residual D p.1 p.2) := by
  simp_rw [residual_raw]
  have hm : Measurable (fun _ : Level × Sample D => (Real.sqrt (D.N:ℝ))⁻¹) := measurable_const
  exact hm.smul (measurable_uncurry_measureRawResidual D.profile.val D.β (oldTime D) (oldTimeBound D))

theorem measurable_apply_clm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : Ω → Field n →L[ℝ] Field n} {g : Ω → Field n}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun ω => f ω (g ω)) :=
  ((continuous_fst.clm_apply continuous_snd).measurable).comp (hf.prodMk hg)

theorem measurable_normalizedHessian (D : Trial) :
    Measurable (Function.uncurry (normalizedHessian D)) := by
  have hc : Measurable (fun _ : Level × Sample D => (D.N:ℝ)⁻¹) := measurable_const
  exact hc.smul (measurable_rawHessian D)

theorem measurable_markedCross (D : Trial) :
    Measurable (fun p : Level × Level × Sample D => markedCross D p.1 p.2.1 p.2.2) := by
  let Ω := Level × Level × Sample D
  let byQ : Ω → Level × Sample D := fun p => (p.1,p.2.2)
  let byU : Ω → Level × Sample D := fun p => p.2
  have hQ : Measurable byQ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hU : Measurable byU := measurable_snd
  let R := fun p : Level × Sample D => Path.residual D p.1 p.2
  have hRm : Measurable R := measurable_markedResidual D
  have hR : Measurable (R ∘ byQ) := hRm.comp hQ
  have hS : Measurable (R ∘ byU) := hRm.comp hU
  have hK : Measurable ((Function.uncurry (normalizedHessian D)) ∘ byQ) :=
    (measurable_normalizedHessian D).comp hQ
  exact hR.inner (𝕜 := ℝ) (measurable_apply_clm hK hS)

theorem markedCross_bound (D : Trial) (q u : Level) (ω : Sample D) : ‖markedCross D q u ω‖ ≤ 4 := by
  have hR (r : Level) : ‖Path.residual D r ω‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add (Path.spinNorm D ω).le (Path.meanNorm D r ω)).trans_eq (by norm_num))
  let H := normalizedHessian D q ω
  have hH : ‖H (Path.residual D u ω)‖ ≤ 2 := (H.le_opNorm _).trans
    ((mul_le_mul (normalizedHessian_bound D q ω) (hR u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul (hR q) hH (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem markedCross_raw (D : Trial) (q u : Level) (ω : Sample D) :
    markedCross D q u ω =
      ⟪measureRawResidual D.profile.val D.β (oldTime D) (oldTimeBound D) q ω,
        rawHessian D q ω (measureRawResidual D.profile.val D.β (oldTime D) (oldTimeBound D) u ω)⟫_ℝ / (D.N:ℝ)^2 := by
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hS := Real.sq_sqrt hN.le
  let r := Real.sqrt (D.N:ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr hN
  let R := fun q => measureRawResidual D.profile.val D.β (oldTime D) (oldTimeBound D) q ω
  unfold markedCross normalizedHessian
  simp only [residual_raw,smul_apply,map_smul,real_inner_smul_left,real_inner_smul_right]
  change r⁻¹*((D.N:ℝ)⁻¹*(r⁻¹*⟪R q,rawHessian D q ω (R u)⟫_ℝ)) = _
  calc
    _ = (D.N:ℝ)⁻¹*(r⁻¹)^2*⟪R q,rawHessian D q ω (R u)⟫_ℝ := by ring
    _ = _ := by rw [inv_pow,show r^2=(D.N:ℝ) from hS]; ring

theorem markedCross_diag (D : Trial) (q : Level) (ω : Sample D) : markedCross D q q ω = Path.innovation D q ω := by
  rw [markedCross_raw]
  rfl

theorem markedCross_cont (D : Trial) (ω : Sample D) : Continuous (fun q => markedCross D q q ω) := by
  have hH := continuous_vectorMeasureHessianProcess_path D.profile.val D.β (oldTime D) (oldTimeBound D) ω.1
  have hx := continuous_vectorMeasureSpinMean_path D.profile.val D.β (oldTime D) (oldTimeBound D) ω.1
  have hr : Continuous (fun q => Path.residual D q ω) := by
    simp_rw [residual_raw,measureRawResidual]
    have hc : Continuous (fun _ : Level => (Real.sqrt (D.N:ℝ))⁻¹) := continuous_const
    exact hc.smul (continuous_const.sub hx)
  have hc : Continuous (fun _ : Level => (D.N:ℝ)⁻¹) := continuous_const
  exact hr.inner ((hc.smul hH).clm_apply hr)

theorem markedCross_prefix (D : Trial) (q : Level) (σ : Configuration D.N) :
    Measurable[vectorBrownianFiltration D.N (q:ℝ).toNNReal] (fun ω => markedCross D q q (ω,σ)) := by
  let m := vectorBrownianFiltration D.N (q:ℝ).toNNReal
  have hm : Measurable[m] (vectorMeasureSpinMean (n:=D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q) :=
    adapted_vectorMeasureSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hr : Measurable[m] (fun ω => Path.residual D q (ω,σ)) := by
    simp_rw [residual_raw,measureRawResidual]
    have hr₀ : Measurable[m] (fun _ : VectorDisorderBrownianSample D.N => (Real.sqrt (D.N:ℝ))⁻¹) := measurable_const
    exact hr₀.smul (measurable_const.sub hm)
  have hc : Measurable[m] (fun _ : VectorDisorderBrownianSample D.N => (D.N:ℝ)⁻¹) := measurable_const
  have hH : Measurable[m] (fun ω => normalizedHessian D q (ω,σ)) :=
    hc.smul (rawHessian_prefix D q σ)
  exact hr.inner (𝕜 := ℝ) (measurable_apply_clm hH hr)

end
end SKSharp.Energy
