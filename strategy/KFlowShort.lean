module
public import KShortTransition
public import KConditionalSemigroup

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def flowAveragePoint (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x s : ℝ) (W : C(Paper.Overlap,ℝ)) : ℝ :=
  let t := elapsedPoint a b s
  let Y := scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one t) x W
  β^2*parisiCDF μ t*parisiHessian β μ (t,Y)

def flowAverageExponent (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ)) : ℝ :=
  ∫ s in (0:ℝ)..1, flowAveragePoint β μ a b x s W

private theorem flowAveragePoint_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x s : ℝ) (W : C(Paper.Overlap,ℝ)) :
    ‖flowAveragePoint β μ a b x s W‖ ≤ β^2 := by
  unfold flowAveragePoint
  rw [norm_mul,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))]
  exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (parisiCDF_nonneg _ _))
    (norm_parisiHessian_le_one_all β μ _)).trans
    ((mul_le_mul_of_nonneg_left (parisiCDF_le_one μ _) (sq_nonneg _)).trans_eq (mul_one _))

theorem flowAverageExponent_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ)) :
    ‖flowAverageExponent β μ a b x W‖ ≤ β^2 := by
  unfold flowAverageExponent
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (fun s _ => flowAveragePoint_bound β μ a b x s W)).trans_eq (by norm_num)

private theorem flowAveragePoint_measurable (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) :
    Measurable (fun z : (ℝ×C(Paper.Overlap,ℝ))×ℝ => flowAveragePoint β μ a b z.1.1 z.2 z.1.2) := by
  let t (z : (ℝ×C(Paper.Overlap,ℝ))×ℝ) := elapsedPoint a b z.2
  have ht : Continuous t := by unfold t elapsedPoint; fun_prop
  have harg : Continuous (fun z : (ℝ×C(Paper.Overlap,ℝ))×ℝ =>
      ((μ,a,projIcc 0 1 zero_le_one (t z),z.1.1),z.1.2) : _ → ScalarFutureParameters×C(Paper.Overlap,ℝ)) :=
    (continuous_const.prodMk (continuous_const.prodMk
      ((continuous_projIcc.comp ht).prodMk (continuous_fst.comp continuous_fst)))).prodMk
      (continuous_snd.comp continuous_fst)
  have hY := (continuous_scalarFutureEndpointExtended β).comp harg
  exact (measurable_const.mul ((parisiCDF_measurable μ).comp ht.measurable)).mul
    ((continuous_parisiHessian_all β μ).measurable.comp (ht.prodMk hY).measurable)

theorem flowAverageExponent_measurable (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) : Measurable (fun z : ℝ×C(Paper.Overlap,ℝ) =>
      flowAverageExponent β μ a b z.1 z.2) := by
  simp only [flowAverageExponent,intervalIntegral.integral_of_le zero_le_one]
  exact ((flowAveragePoint_measurable β μ a b).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

theorem scalarRestartFlowJacobian_eq_averageExponent (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) (W : C(Paper.Overlap,ℝ)) :
    scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a) =
      Real.exp (((b:ℝ)-a)*flowAverageExponent β μ a b x W) := by
  let δ := (b:ℝ)-a
  let F (r : ℝ) := scalarRestartDriftDerivative β μ a a.property.1 r
    (scalarRestartFlow β μ a a.property.1 x W r)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have h := intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1) F δ
  simp only [zero_mul,one_mul,smul_eq_mul] at h
  unfold scalarRestartFlowJacobian flowAverageExponent
  congr 1
  rw [←h]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hsδ : 0 ≤ s*δ := mul_nonneg hs.1 hδ
  have ht₀ : (a:ℝ) ≤ a+s*δ := le_add_of_nonneg_right hsδ
  have ht₁ : (a:ℝ)+s*δ ≤ b := by
    have hh := mul_le_of_le_one_left hδ hs.2
    unfold δ at hh ⊢
    linarith only [hh]
  let t : Paper.Overlap := ⟨(a:ℝ)+s*δ,⟨a.property.1.trans ht₀,ht₁.trans b.property.2⟩⟩
  have hπ : projIcc 0 1 zero_le_one (elapsedPoint a b s) = t := projIcc_of_mem zero_le_one t.property
  have hat : a ≤ t := ht₀
  have ht : (t:ℝ)-a = s*δ := by simp only [t,add_sub_cancel_left]
  change β^2*parisiCDF (parisiRestartMeasure μ a a.property.1) (s*δ)*
      parisiHessian β μ ((a:ℝ)+s*δ,scalarRestartFlow β μ a a.property.1 x W (s*δ)) =
    β^2*parisiCDF μ (elapsedPoint a b s)*parisiHessian β μ
      (elapsedPoint a b s,scalarFutureEndpointExtended β μ a (projIcc 0 1 zero_le_one (elapsedPoint a b s)) x W)
  rw [hπ,scalarFutureEndpointExtended_eq β μ a t hat,scalarPhysicalRestartEndpoint_eq_flow,ht]
  rw [parisiCDF_restart μ a a.property.1 _ hsδ]
  rfl

def expIncrement (z : ℝ) : ℝ := ∫ t in (0:ℝ)..1, Real.exp (t*z)

theorem continuous_expIncrement : Continuous expIncrement := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hh : ∀ᶠ y in 𝓝 z, y ∈ Ioo (z-1) (z+1) :=
    isOpen_Ioo.mem_nhds ⟨sub_lt_self _ zero_lt_one,lt_add_of_pos_right _ zero_lt_one⟩
  have hN : ∀ᶠ y in 𝓝 z, |y| ≤ |z|+1 := hh.mono fun y hy => by
    rw [mem_Ioo] at hy
    exact abs_le.mpr ⟨by linarith only [hy.1,neg_abs_le z],by linarith only [hy.2,le_abs_self z]⟩
  unfold expIncrement
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => Real.exp (|z|+1))
  · exact .of_forall fun y => (Real.continuous_exp.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · exact hN.mono fun y hy => .of_forall fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul,abs_of_nonneg ht.1.le]; exact
          (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hy))
  · exact intervalIntegrable_const
  · exact .of_forall fun t _ => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt

theorem exp_sub_one_eq_mul_expIncrement (z : ℝ) :
    Real.exp z-1 = z*expIncrement z := by
  have hc : Continuous (fun t : ℝ => Real.exp (t*z)*z) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => Real.exp (t*z))
    (f' := fun t : ℝ => Real.exp (t*z)*z)
    (fun t _ => by simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const z).exp)
    (hc.intervalIntegrable 0 1)
  rw [one_mul,zero_mul,Real.exp_zero] at h
  rw [←h,expIncrement,←intervalIntegral.integral_const_mul]
  congr 1
  funext t
  exact mul_comm _ _

theorem expIncrement_zero : expIncrement 0 = 1 := by
  simp [expIncrement]

theorem norm_expIncrement_le {B z : ℝ} (hB : |z| ≤ B) : ‖expIncrement z‖ ≤ Real.exp B := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp B) ?_).trans_eq
  · simp
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hB

def flowIncrementFactor (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ)) : ℝ :=
  let T := flowAverageExponent β μ a b x W
  T*expIncrement (((b:ℝ)-a)*T)

theorem scalarRestartFlowJacobian_sub_eq_incrementFactor (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) (W : C(Paper.Overlap,ℝ)) :
    scalarRestartFlowJacobian β μ a a.property.1 x W ((b:ℝ)-a)-1 =
      ((b:ℝ)-a)*flowIncrementFactor β μ a b x W := by
  rw [scalarRestartFlowJacobian_eq_averageExponent β μ a b hab,exp_sub_one_eq_mul_expIncrement]
  exact mul_assoc _ _ _

theorem flowIncrementFactor_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (x : ℝ) (W : C(Paper.Overlap,ℝ)) :
    ‖flowIncrementFactor β μ a b x W‖ ≤ β^2*Real.exp (β^2) := by
  have hd : |(b:ℝ)-a| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [a.property.2,b.property.1],by linarith only [a.property.1,b.property.2]⟩
  have hT := flowAverageExponent_bound β μ a b x W
  unfold flowIncrementFactor
  rw [norm_mul]
  refine mul_le_mul hT (norm_expIncrement_le ?_) (norm_nonneg _) (sq_nonneg _)
  rw [abs_mul,←Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans hT

theorem flowIncrementFactor_measurable (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) :
    Measurable (fun z : ℝ×C(Paper.Overlap,ℝ) => flowIncrementFactor β μ a b z.1 z.2) :=
  (flowAverageExponent_measurable β μ a b).mul (continuous_expIncrement.measurable.comp
    ((flowAverageExponent_measurable β μ a b).const_mul _))

private theorem wiener_zero_ae : ∀ᵐ W ∂canonicalWienerMeasure, W 0 = 0 := by
  let S := {W : C(Paper.Overlap,ℝ) | W 0 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (continuous_eval_const (0:Paper.Overlap)).measurable measurable_const
  exact (ae_map_iff measurable_canonicalBrownianPath.aemeasurable hS).2
    (.of_forall fun ω => canonicalBrownianPath_zero ω)

private theorem continuousAt_flowAverageExponent_of_tie {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Z → Paper.Overlap) (x : Z → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) {z : Z}
    (htie : a z = b z) (hCDF : ContinuousAt (parisiCDF μ) (a z:ℝ))
    (W : C(Paper.Overlap,ℝ)) (hW : W 0 = 0) :
    ContinuousAt (fun p => flowAverageExponent β μ (a p) (b p) (x p) W) z ∧
      flowAverageExponent β μ (a z) (b z) (x z) W = β^2*parisiCDF μ (a z)*parisiHessian β μ (a z,x z) := by
  let t (p : Z) (s : ℝ) := elapsedPoint (a p) (b p) s
  let Y (p : Z) (s : ℝ) := scalarFutureEndpointExtended β μ (a p) (projIcc 0 1 zero_le_one (t p s)) (x p) W
  have ht (s : ℝ) : Continuous (fun p => t p s) :=
    (continuous_subtype_val.comp ha).add (continuous_const.mul
      ((continuous_subtype_val.comp hb).sub (continuous_subtype_val.comp ha)))
  have ht₀ (s : ℝ) : t z s = a z := by unfold t; rw [←htie]; simp [elapsedPoint]
  have hY (s : ℝ) : Continuous (fun p => Y p s) := by
    have harg : Continuous (fun p => ((μ,a p,projIcc 0 1 zero_le_one (t p s),x p),W) :
        _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) :=
      (continuous_const.prodMk (ha.prodMk ((continuous_projIcc.comp (ht s)).prodMk hx))).prodMk continuous_const
    convert! (continuous_scalarFutureEndpointExtended β).comp harg using 1
  have hY₀ (s : ℝ) : Y z s = x z := by
    unfold Y
    rw [ht₀,projIcc_of_mem zero_le_one (a z).property,scalarFutureEndpointExtended_eq β μ _ _ le_rfl,
      scalarPhysicalRestartEndpoint_eq_flow,sub_self,
      scalarRestartFlow_equation β μ (a z) (a z).property.1 (x z) W 0 ⟨le_rfl,zero_le_one⟩]
    simp [parisiNoiseExtension,hW]
  have hcont (s : ℝ) : ContinuousAt (fun p => flowAveragePoint β μ (a p) (b p) (x p) s W) z := by
    have hA := hCDF.comp_of_eq (ht s).continuousAt (ht₀ s)
    have hH := (continuous_parisiHessian_all β μ).comp ((ht s).prodMk (hY s))
    exact (hA.const_mul _).mul hH.continuousAt
  constructor
  · unfold flowAverageExponent
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => β^2)
    · refine .of_forall fun p => ?_
      have harg : Measurable (fun s : ℝ => ((x p,W),s)) := measurable_const.prodMk measurable_id
      simpa only [Function.comp_def] using ((flowAveragePoint_measurable β μ (a p) (b p)).comp
        harg).aestronglyMeasurable
    · exact .of_forall fun p => .of_forall fun s _ => flowAveragePoint_bound β μ (a p) (b p) (x p) s W
    · exact (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => β^2) volume 0 1)
    · exact .of_forall fun s _ => hcont s
  · unfold flowAverageExponent
    have he (s : ℝ) : flowAveragePoint β μ (a z) (b z) (x z) s W =
        β^2*parisiCDF μ (a z)*parisiHessian β μ (a z,x z) := by
      change β^2*parisiCDF μ (t z s)*parisiHessian β μ (t z s,Y z s) = _
      rw [ht₀,hY₀]
    simp only [he,intervalIntegral.integral_const,sub_zero,one_smul]

def flowCorrection (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ W, F (scalarFutureEndpointExtended β μ a b x W)*flowIncrementFactor β μ a b x W ∂canonicalWienerMeasure

theorem flowCorrection_bound (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : ℝ → ℝ) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (x : ℝ) :
    ‖flowCorrection β μ a b F x‖ ≤ B*(β^2*Real.exp (β^2)) := by
  unfold flowCorrection
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (.of_forall fun W => by
      rw [norm_mul]
      exact mul_le_mul (hB _) (flowIncrementFactor_bound β μ a b x W)
        (norm_nonneg _) ((norm_nonneg (F 0)).trans (hB 0)))

theorem measurable_flowCorrection (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F : ℝ → ℝ} (hF : Measurable F) : Measurable (flowCorrection β μ a b F) := by
  have harg : Continuous (fun z : ℝ×C(Paper.Overlap,ℝ) => ((μ,a,b,z.1),z.2) :
      _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) := by fun_prop
  have hY := (continuous_scalarFutureEndpointExtended β).comp harg
  exact ((hF.comp hY.measurable).mul (flowIncrementFactor_measurable β μ a b)).stronglyMeasurable.integral_prod_right'.measurable

theorem continuousAt_flowCorrection_of_tie {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Z → Paper.Overlap) (x : Z → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) (F : Z → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) {B : ℝ} (hB : ∀ p y, ‖F p y‖ ≤ B)
    {z : Z} (htie : a z = b z) (hCDF : ContinuousAt (parisiCDF μ) (a z:ℝ)) :
    ContinuousAt (fun p => flowCorrection β μ (a p) (b p) (F p) (x p)) z ∧
      flowCorrection β μ (a z) (b z) (F z) (x z) =
        F z (x z)*(β^2*parisiCDF μ (a z)*parisiHessian β μ (a z,x z)) := by
  let Y (p : Z) (W : C(Paper.Overlap,ℝ)) := scalarFutureEndpointExtended β μ (a p) (b p) (x p) W
  let T (p : Z) (W : C(Paper.Overlap,ℝ)) := flowAverageExponent β μ (a p) (b p) (x p) W
  have hY (W : C(Paper.Overlap,ℝ)) : Continuous (fun p => Y p W) := by
    have harg : Continuous (fun p => ((μ,a p,b p,x p),W) :
        _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) :=
      (continuous_const.prodMk (ha.prodMk (hb.prodMk hx))).prodMk continuous_const
    convert! (continuous_scalarFutureEndpointExtended β).comp harg using 1
  have hi (p : Z) : Measurable (fun W => F p (Y p W)*flowIncrementFactor β μ (a p) (b p) (x p) W) := by
    have harg : Continuous (fun W : C(Paper.Overlap,ℝ) => ((μ,a p,b p,x p),W) :
        _ → ScalarFutureParameters × C(Paper.Overlap,ℝ)) := continuous_const.prodMk continuous_id
    have h : Measurable (fun W : C(Paper.Overlap,ℝ) => (x p,W)) := measurable_const.prodMk measurable_id
    have h₂ := (flowIncrementFactor_measurable β μ (a p) (b p)).comp h
    exact ((hF.comp (continuous_const.prodMk ((continuous_scalarFutureEndpointExtended β).comp harg))).measurable).mul h₂
  constructor
  · unfold flowCorrection
    apply continuousAt_of_dominated (bound := fun _ => B*(β^2*Real.exp (β^2)))
    · exact .of_forall fun p => (hi p).aestronglyMeasurable
    · exact .of_forall fun p => .of_forall fun W => by
        rw [norm_mul]
        exact mul_le_mul (hB p _) (flowIncrementFactor_bound β μ (a p) (b p) (x p) W)
          (norm_nonneg _) ((norm_nonneg (F p 0)).trans (hB p 0))
    · exact integrable_const _
    · filter_upwards [wiener_zero_ae] with W hW
      have hT : ContinuousAt (fun p => T p W) z :=
        (continuousAt_flowAverageExponent_of_tie β μ a b x ha hb hx htie hCDF W hW).1
      have hd : Continuous (fun p => (b p:ℝ)-a p) :=
        (continuous_subtype_val.comp hb).sub (continuous_subtype_val.comp ha)
      exact (hF.comp (continuous_id.prodMk (hY W))).continuousAt.mul
        (hT.mul (continuous_expIncrement.continuousAt.comp (hd.continuousAt.mul hT)))
  · unfold flowCorrection
    have he : (∫ _ : C(Paper.Overlap,ℝ), F z (x z)*(β^2*parisiCDF μ (a z)*parisiHessian β μ (a z,x z))
        ∂canonicalWienerMeasure) = F z (x z)*(β^2*parisiCDF μ (a z)*parisiHessian β μ (a z,x z)) := by
      rw [integral_const,probReal_univ,one_smul]
    rw [←he]
    apply integral_congr_ae
    filter_upwards [wiener_zero_ae] with W hW
    have hT : flowAverageExponent β μ (a z) (a z) (x z) W = β^2*parisiCDF μ (a z)*parisiHessian β μ (a z,x z) := by
      simpa only [←htie] using (continuousAt_flowAverageExponent_of_tie β μ a b x ha hb hx htie hCDF W hW).2
    rw [flowIncrementFactor,←htie,sub_self,zero_mul,expIncrement_zero,mul_one]
    rw [scalarFutureEndpointExtended_eq β μ _ _ le_rfl,scalarPhysicalRestartEndpoint_eq_flow,sub_self,
      scalarRestartFlow_equation β μ (a z) (a z).property.1 (x z) W 0 ⟨le_rfl,zero_le_one⟩,hT]
    simp [parisiNoiseExtension,hW]

end
end SKSharp.Scalar
