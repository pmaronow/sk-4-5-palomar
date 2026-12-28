module
public import KKernel
public import QuantitativeFollowup.ScalarResponseKernelContinuity
public import FRSB.ParisiMeasureTopology

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon MvPolynomial
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem gradientSquareDerivativeExtended_eq (β : ℝ) (μ : Paper.ParisiMeasure)
    (r q : Paper.Overlap) (x : ℝ) :
    conditionalDerivative β μ gradientSquare r q x = scalarFutureSquareDerivativeExtended β μ r q x := by
  simp only [conditionalDerivative,scalarFutureSquareDerivativeExtended,gradientSquare,
    polynomialSpatialDerivative_square,polynomialJetField,map_mul,map_ofNat,eval_X,zero_add,Nat.reduceAdd,
    parisiSpatialJet_one,parisiSpatialJet_two]

theorem kernelSample_gradientSquare_eq (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (l t : ℝ) (ω : Paper.BrownianSample) :
    kernelSample β μ gradientSquare l t ω = scalarFutureSquareDerivativeExtended β μ
      (kernelLevel l) (max (kernelLevel l) (kernelLevel t))
      (parisiPhysicalSplitState β 0 μ (kernelLevel l) ω) := by
  rw [kernelSample,gradientSquareDerivativeExtended_eq]
  have he : parisiPhysicalSplitState β 0 μ (kernelLevel l) ω = optimalStateReal β μ ω (kernelLevel l) := by
    rw [parisiPhysicalSplitState,parisiNoiseStatePath_canonical β 0 hβ μ ω,
      ←optimalStateReal_eq_selected β hβ μ]
  rw [he]

private theorem continuous_kernelSample_gradientSquare_comp {X : Type*} [TopologicalSpace X]
    (β : ℝ) (hβ : β ≠ 0) (ω : Paper.BrownianSample) (μ : X → Paper.ParisiMeasure) (hμ : Continuous μ)
    (l t : X → ℝ) (hl : Continuous l) (ht : Continuous t) :
    Continuous (fun z => kernelSample β (μ z) gradientSquare (l z) (t z) ω) := by
  simp_rw [kernelSample_gradientSquare_eq β hβ]
  have hc : Continuous kernelLevel := continuous_projIcc
  exact continuous_scalarFutureSquareDerivative_comp β hβ ω μ hμ _ _ (hc.comp hl)
    ((hc.comp hl).max (hc.comp ht))

private theorem continuous_gradient_kernelProduct (β : ℝ) (hβ : β ≠ 0) :
    Continuous (fun z : Paper.ParisiMeasure×ℝ×ℝ×ℝ =>
      kernelSampleProduct β z.1 gradientSquare gradientSquare z.2.1 z.2.2.1 z.2.2.2) := by
  apply continuous_productExpectation (A := kernelBound β gradientSquare)
    (B := kernelBound β gradientSquare) (hA := kernelBound_nonneg β _)
  · exact fun z => measurable_kernelSample β hβ z.1 _ z.2.1 z.2.2.1
  · exact fun z => measurable_kernelSample β hβ z.1 _ z.2.1 z.2.2.2
  · exact fun z => kernelSample_bound β z.1 _ z.2.1 z.2.2.1
  · exact fun z => kernelSample_bound β z.1 _ z.2.1 z.2.2.2
  · intro ω
    apply continuous_kernelSample_gradientSquare_comp β hβ ω _ continuous_fst <;> fun_prop
  · intro ω
    apply continuous_kernelSample_gradientSquare_comp β hβ ω _ continuous_fst <;> fun_prop

private theorem continuous_gradient_kernelMagnetization (β : ℝ) (hβ : β ≠ 0) :
    Continuous (fun z : Paper.ParisiMeasure×ℝ×ℝ => kernelSampleMagnetization β z.1 gradientSquare z.2.1 z.2.2) := by
  apply continuous_productExpectation (A := 1) (B := kernelBound β gradientSquare) (hA := zero_le_one)
  · intro z
    exact measurable_jetProcess_succ β hβ z.1 0 (kernelLevel z.2.1).property
  · exact fun z => measurable_kernelSample β hβ z.1 _ z.2.1 z.2.2
  · intro z ω
    rw [M,jetProcess,parisiSpatialJet_one]
    exact norm_parisiGradient_le_one β z.1 _
  · exact fun z => kernelSample_bound β z.1 _ z.2.1 z.2.2
  · intro ω
    exact continuous_scalarM_comp β hβ ω _ continuous_fst _
      (continuous_projIcc.comp (continuous_fst.comp continuous_snd))
  · intro ω
    apply continuous_kernelSample_gradientSquare_comp β hβ ω _ continuous_fst <;> fun_prop

private theorem continuous_gradient_kernelPrimitive (β : ℝ) (hβ : β ≠ 0) :
    Continuous (fun z : Paper.ParisiMeasure×ℝ×ℝ => ∫ l in (0:ℝ)..(kernelLevel z.2.1:ℝ),
      parisiCDF z.1 l*kernelSampleProduct β z.1 gradientSquare gradientSquare l z.2.1 z.2.2) := by
  let F (z : Paper.ParisiMeasure×ℝ×ℝ) (l : ℝ) :=
    parisiCDF z.1 l*kernelSampleProduct β z.1 gradientSquare gradientSquare l z.2.1 z.2.2
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc := continuous_gradient_kernelProduct β hβ
  have hb : Continuous (fun p : Paper.ParisiMeasure×ℝ×ℝ => (kernelLevel p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp (continuous_fst.comp continuous_snd))
  refine continuousAt_moving_primitive F (C := kernelBound β gradientSquare*kernelBound β gradientSquare)
    ?_ ?_ ?_ hb.continuousAt
  · intro p l
    dsimp only [F]
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg p.1 l)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one p.1 l)).trans
      (kernelSampleProduct_bound β p.1 _ _ _ _ _)
  · intro p
    have h : Continuous (fun l : ℝ => kernelSampleProduct β p.1 gradientSquare gradientSquare l p.2.1 p.2.2) := by
      convert! hc.comp (show Continuous (fun l : ℝ => (p.1,l,p.2.1,p.2.2)) by fun_prop) using 1
    exact (parisiCDF_measurable p.1).mul h.measurable
  · filter_upwards [ae_parisi_level_null z.1] with l hl
    have h : Continuous (fun p : Paper.ParisiMeasure×ℝ×ℝ =>
        kernelSampleProduct β p.1 gradientSquare gradientSquare l p.2.1 p.2.2) := by
      convert! hc.comp (show Continuous (fun p : Paper.ParisiMeasure×ℝ×ℝ => (p.1,l,p.2.1,p.2.2)) by fun_prop) using 1
    have hCDF : ContinuousAt (fun p : Paper.ParisiMeasure×ℝ×ℝ => parisiCDF p.1 l) z :=
      tendsto_parisiCDF_of_level_null continuous_fst.continuousAt hl
    exact hCDF.mul h.continuousAt

theorem continuous_covarianceKernel_joint (β : ℝ) (hβ : β ≠ 0) :
    Continuous (fun z : Paper.ParisiMeasure×ℝ×ℝ => covarianceKernel β z.1 z.2) := by
  have h : Continuous (fun z : Paper.ParisiMeasure×ℝ×ℝ => orderedCovarianceKernel β z.1 z.2.1 z.2.2) :=
    ((continuous_gradient_kernelMagnetization β hβ).const_mul (β^2)).add
      ((continuous_gradient_kernelPrimitive β hβ).const_mul (β^4/2))
  have ha : Continuous (fun z : Paper.ParisiMeasure×ℝ×ℝ => (z.1,min z.2.1 z.2.2,max z.2.1 z.2.2)) := by fun_prop
  unfold covarianceKernel
  convert! h.comp ha using 1

set_option maxHeartbeats 450000 in

theorem tendstoUniformly_covarianceKernel_of_weak {ι : Type*} {L : Filter ι}
    (β : ℝ) (hβ : β ≠ 0) (μs : ι → Paper.ParisiMeasure) (μ : Paper.ParisiMeasure)
    (hweak : Tendsto μs L (𝓝 μ)) :
    TendstoUniformly (fun i (z : Paper.Overlap×Paper.Overlap) => covarianceKernel β (μs i) (z.1,z.2))
      (fun z : Paper.Overlap×Paper.Overlap => covarianceKernel β μ (z.1,z.2)) L := by
  let F (ν : Paper.ParisiMeasure) (z : Paper.Overlap×Paper.Overlap) :=
    covarianceKernel β ν (z.1,z.2)
  have h : Continuous (Function.uncurry F) := by
    have ha : Continuous (fun p : Paper.ParisiMeasure × (Paper.Overlap×Paper.Overlap) =>
        (p.1,(p.2.1:ℝ),(p.2.2:ℝ))) := by fun_prop
    convert! (continuous_covarianceKernel_joint β hβ).comp ha using 1
  have hc (ν : Paper.ParisiMeasure) : Continuous (F ν) := by
    have ha : Continuous (fun p : Paper.Overlap×Paper.Overlap => (ν,p)) := continuous_const.prodMk continuous_id
    convert! h.comp ha using 1
  let T (ν : Paper.ParisiMeasure) : C(Paper.Overlap×Paper.Overlap,ℝ) := ⟨F ν,hc ν⟩
  have ht : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T h
  have hlim : Tendsto (fun i => T (μs i)) L (𝓝 (T μ)) := ht.continuousAt.tendsto.comp hweak
  have hu : TendstoUniformly (fun i => T (μs i)) (T μ) L :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  exact hu

end
end SKSharp.Scalar
