module
public import KCommonTwigSlope

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

def commonTwigCorrection (β : ℝ) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap → ℝ) (q : ℝ) : ℝ :=
  ∫ r in Ioc 0 t,∫ z in Ioi t,W z*conditionalSquareCovariance β μ z (kernelLevel q) r ∂ν ∂ν

def commonTwigCorrectionSlope (β : ℝ) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap → ℝ) (q : ℝ) : ℝ :=
  ∫ r in Ioc 0 t,∫ z in Ioi t,W z*commonTwigEndSlope β μ z (kernelLevel q) r ∂ν ∂ν

set_option maxHeartbeats 1300000 in
theorem hasDerivAt_commonTwigCorrection (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) [IsFiniteMeasure ν] (W : Paper.Overlap → ℝ) (hW : Measurable W)
    {M : ℝ} (hM : 0≤M) (hWb : ∀ z,‖W z‖≤M) {q : ℝ} (hq : q∈Ioo (t:ℝ) 1) :
    HasDerivAt (commonTwigCorrection β μ t ν W) (commonTwigCorrectionSlope β μ t ν W q) q := by
  let m := ν.restrict (Ioc 0 t)
  let n := ν.restrict (Ioi t)
  let F (v : ℝ) (p : Paper.Overlap×Paper.Overlap) := W p.2*conditionalSquareCovariance β μ p.2 (kernelLevel v) p.1
  let D (v : ℝ) (p : Paper.Overlap×Paper.Overlap) := W p.2*commonTwigEndSlope β μ p.2 (kernelLevel v) p.1
  have hArg (v : ℝ) : Continuous (fun p : Paper.Overlap×Paper.Overlap => (p.2,kernelLevel v,p.1)) :=
    continuous_snd.prodMk (continuous_const.prodMk continuous_fst)
  have hFm (v : ℝ) : Measurable (F v) :=
    (hW.comp measurable_snd).mul ((continuous_commonTwigCovariance β hβ μ).comp (hArg v)).measurable
  have hDm (v : ℝ) : Measurable (D v) :=
    (hW.comp measurable_snd).mul ((continuous_commonTwigEndSlope β hβ μ).comp (hArg v)).measurable
  have hFi (v : ℝ) : Integrable (F v) (m.prod n) := by
    have hc : Continuous (fun p : Paper.Overlap×Paper.Overlap =>
        ‖conditionalSquareCovariance β μ p.2 (kernelLevel v) p.1‖) :=
      (Continuous.comp (continuous_commonTwigCovariance β hβ μ) (hArg v)).norm
    obtain ⟨A,hA⟩ := (isCompact_range hc).bddAbove
    refine (integrable_const (M*A)).mono' (hFm v).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [show F v p=W p.2*conditionalSquareCovariance β μ p.2 (kernelLevel v) p.1 from rfl,norm_mul]
    exact mul_le_mul (hWb _) (hA ⟨p,rfl⟩) (norm_nonneg _) hM
  let R := uniformSpatialConstant β
  let C := M*(2*jetPrice R gradientSquare*(β^2*jetPrice R hessianSquare))
  have hDb (v : ℝ) (p : Paper.Overlap×Paper.Overlap) : ‖D v p‖≤C := by
    rw [show D v p=W p.2*commonTwigEndSlope β μ p.2 (kernelLevel v) p.1 from rfl,norm_mul]
    exact mul_le_mul (hWb _) (commonTwigEndSlope_uniform_bound hβ le_rfl (singleJetCaps β) μ _ _ _)
      (norm_nonneg _) hM
  have hDiff : ∀ᵐ p ∂m.prod n,∀ v∈Ioo (t:ℝ) 1,HasDerivAt (fun r => F r p) (D v p) v := by
    have hMeas : MeasurableSet {p : Paper.Overlap×Paper.Overlap | p.1≤t} :=
      measurableSet_le measurable_fst measurable_const
    have hm : ∀ᵐ p ∂m.prod n,p.1≤t := by
      have ha : ∀ᵐ p ∂m,p∈Ioc (0:Paper.Overlap) t := ae_restrict_mem measurableSet_Ioc
      exact Measure.ae_prod_iff_ae_ae hMeas |>.2 (ha.mono fun p hp => .of_forall fun _ => hp.2)
    filter_upwards [hm] with p hp
    intro v hv
    have hv' : v∈Ioo (p.1:ℝ) 1 := ⟨(show (p.1:ℝ)≤t from hp).trans_lt hv.1,hv.2⟩
    simpa only [F,D] using (hasDerivAt_commonTwigCovariance β hβ μ p.2 p.1 hv').const_mul (W p.2)
  obtain ⟨hi,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m.prod n)
    (F := F) (F' := D) (bound := fun _ => C) (isOpen_Ioo.mem_nhds hq)
    (.of_forall fun v => (hFm v).aestronglyMeasurable) (hFi q) (hDm q).aestronglyMeasurable
    (.of_forall fun p v _ => hDb v p) (integrable_const _) hDiff
  have he (v : ℝ) : (∫ p,F v p ∂m.prod n)=commonTwigCorrection β μ t ν W v := integral_prod _ (hFi v)
  have hde : (∫ p,D q p ∂m.prod n)=commonTwigCorrectionSlope β μ t ν W q := integral_prod _ hi
  simpa only [he,hde] using hd

set_option maxHeartbeats 1300000 in
theorem commonTwigCorrectionSlope_lip {B β : ℝ} {R : ℕ→ℝ}
    (hβ : β≠0) (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (t q u : Paper.Overlap) (htq : t≤q) (hqu : q≤u)
    (ν : Measure Paper.Overlap) [IsFiniteMeasure ν] (W : Paper.Overlap → ℝ) (hW : Measurable W)
    {M : ℝ} (hM : 0≤M) (hWb : ∀ z,‖W z‖≤M) :
    ‖commonTwigCorrectionSlope β μ t ν W u-commonTwigCorrectionSlope β μ t ν W q‖ ≤
      (ν.real (Ioc 0 t)*ν.real (Ioi t)*M*(2*jetPrice R gradientSquare*(B^2*jetRate B R hessianSquare)))*
        ((u:ℝ)-q) := by
  let m := ν.restrict (Ioc 0 t)
  let n := ν.restrict (Ioi t)
  let F (v : Paper.Overlap) (p : Paper.Overlap×Paper.Overlap) := W p.2*commonTwigEndSlope β μ p.2 v p.1
  let L := 2*jetPrice R gradientSquare*(B^2*jetRate B R hessianSquare)
  have hFi (v : Paper.Overlap) : Integrable (F v) (m.prod n) := by
    have hm : Measurable (F v) := (hW.comp measurable_snd).mul
      ((continuous_commonTwigEndSlope β hβ μ).comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))).measurable
    refine (integrable_const (M*(2*jetPrice R gradientSquare*(B^2*jetPrice R hessianSquare)))).mono'
      hm.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [show F v p=W p.2*commonTwigEndSlope β μ p.2 v p.1 from rfl,norm_mul]
    exact mul_le_mul (hWb _) (commonTwigEndSlope_uniform_bound hβ hB hR μ _ _ _) (norm_nonneg _) hM
  have he (v : Paper.Overlap) : (∫ p,F v p ∂m.prod n)=commonTwigCorrectionSlope β μ t ν W v := by
    unfold commonTwigCorrectionSlope
    rw [kernelLevel_coe]
    exact integral_prod _ (hFi v)
  rw [←he u,←he q,←integral_sub (hFi u) (hFi q)]
  have hMeas : MeasurableSet {p : Paper.Overlap×Paper.Overlap | p.1≤t} :=
    measurableSet_le measurable_fst measurable_const
  have hm : ∀ᵐ p ∂m.prod n,p.1≤t := by
    have ha : ∀ᵐ p ∂m,p∈Ioc (0:Paper.Overlap) t := ae_restrict_mem measurableSet_Ioc
    exact Measure.ae_prod_iff_ae_ae hMeas |>.2 (ha.mono fun p hp => .of_forall fun _ => hp.2)
  refine (norm_integral_le_of_norm_le_const (C := M*(L*((u:ℝ)-q))) (hm.mono fun p hp => ?_)).trans_eq ?_
  · change ‖W p.2*commonTwigEndSlope β μ p.2 u p.1-W p.2*commonTwigEndSlope β μ p.2 q p.1‖≤_
    rw [←mul_sub,norm_mul]
    exact mul_le_mul (hWb _) (commonTwigEndSlope_uniform_lip hβ hB hR μ _ _ _ _ (hp.trans htq) hqu) (norm_nonneg _) hM
  · simp only [measureReal_def,Measure.prod_prod,←univ_prod_univ,ENNReal.toReal_mul,m,n,
      Measure.restrict_apply_univ,L]
    ring

end
end SKSharp.Scalar
