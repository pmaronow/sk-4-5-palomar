module
public import KScalarPairMark
public import KScalarTriangle
public import KTieChoice

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup FourPapersCommon SKSharp.Heat
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarTransition_root_expectation (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) {F : ℝ → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) :
    compactTransition β μ 0 a F 0 = ∫ ω, F (optimalStateReal β μ ω a) ∂canonicalBrownianMeasure := by
  have h := scalarTransition_weighted_expectation β 0 hβ μ 0 a a.property.1 F hF B hB
    (fun _ => 1) measurable_const 1 (by simp)
  have hzero (ω : Paper.BrownianSample) : parisiPhysicalSplitState β 0 μ (0:Paper.Overlap) ω = 0 := by
    rw [←optimalState_eq_physicalSplit β hβ μ]
    exact optimalState_initial β μ ω
  simp only [one_mul,hzero,integral_const,probReal_univ,one_smul,
    ←optimalState_eq_physicalSplit β hβ μ a] at h
  rw [compactTransition_of_le β μ (show (0:Paper.Overlap) ≤ a from a.property.1)]
  exact h.symm

def scalarPairTwoBorn (z q : Paper.Overlap) (o p x y : X) : CompactTree X :=
  fork₃ z (.twig y) (scalarPairTree o p q) (.twig x)

def scalarPairCommonBirth (r z q : Paper.Overlap) (o p x y : X) : CompactTree X :=
  fork₂ r (scalarPairTree o p q) (scalarPairTree x y z)

theorem scalarRootValue_pairTwoBorn (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (z q : Paper.Overlap) (hzq : z ≤ q) (o p x y : X) :
    scalarRootValue β μ (scalarPairTwoBorn z q o p x y) = conditionalSquareProduct β μ z q z := by
  let F (b : ℝ) := scalarForestValue β μ z (.cons (.twig y) (.cons (scalarPairTree o p q) (.cons (.twig x) .nil))) b
  have hF := scalarForestValue_control β μ (.cons (.twig y) (.cons (scalarPairTree o p q) (.cons (.twig x) .nil))) z
  have he : scalarRootValue β μ (scalarPairTwoBorn z q o p x y) = compactTransition β μ 0 z F 0 := by
    simp only [scalarRootValue,scalarPairTwoBorn,fork₃,scalarTreeValue,
      max_eq_right (show (0:Paper.Overlap) ≤ z from z.property.1),F]
  rw [he,scalarTransition_root_expectation β hβ μ z hF.1.measurable hF.2]
  unfold conditionalSquareProduct
  simp only [kernelLevel,projIcc_of_mem zero_le_one z.property,max_self,max_eq_right hzq]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [scalarForestValue,scalarTreeValue_twig,mul_one,scalarTreeValue_pair β μ z q hzq,
    conditionalMoment_gradientSquare_self β hβ μ]
  ring

theorem scalarRootValue_pairCommonBirth (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (r z q : Paper.Overlap) (hrz : r ≤ z) (hrq : r ≤ q) (o p x y : X) :
    scalarRootValue β μ (scalarPairCommonBirth r z q o p x y) = conditionalSquareProduct β μ z q r := by
  let F (b : ℝ) := scalarForestValue β μ r (.cons (scalarPairTree o p q) (.cons (scalarPairTree x y z) .nil)) b
  have hF := scalarForestValue_control β μ (.cons (scalarPairTree o p q) (.cons (scalarPairTree x y z) .nil)) r
  have he : scalarRootValue β μ (scalarPairCommonBirth r z q o p x y) = compactTransition β μ 0 r F 0 := by
    simp only [scalarRootValue,scalarPairCommonBirth,fork₂,scalarTreeValue,
      max_eq_right (show (0:Paper.Overlap) ≤ r from r.property.1),F]
  rw [he,scalarTransition_root_expectation β hβ μ r hF.1.measurable hF.2]
  unfold conditionalSquareProduct
  simp only [kernelLevel,projIcc_of_mem zero_le_one r.property,max_eq_right hrz,max_eq_right hrq]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [scalarForestValue,mul_one,scalarTreeValue_pair β μ r q hrq,scalarTreeValue_pair β μ r z hrz]
  exact mul_comm _ _

def earlierBinaryScalarChoice (β : ℝ) (μ : Paper.ParisiMeasure) (s : ℝ)
    (z q : Paper.Overlap) (o p x y : X) : ℝ :=
  let w := nativeScalarWeights μ s
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω z
  let D (mark : X) := ∫ ω, scalarMagnetization β μ z (V ω)*
    CompactTree.choose w mark z (scalarPairTree o p q) (fun T =>
      scalarTreeValue β μ z T (V ω)) ∂canonicalBrownianMeasure
  (-D x-D y-(w.left z-2*w.right z)*scalarRootValue β μ (scalarPairTwoBorn z q o p x y)+
    ∫ r in Iio z, scalarRootValue β μ (scalarPairCommonBirth r z q o p x y) ∂w.free)

def earlierBinaryChoiceMass (μ : Paper.ParisiMeasure) (s : ℝ) (z : Paper.Overlap) : ℝ :=
  let w := nativeScalarWeights μ s
  (-2*parisiCDF μ z-(w.left z-2*w.right z)+w.free.real (Iio z))

theorem earlierBinaryScalarChoice_covariance (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (z q : Paper.Overlap) (hzq : z < q)
    (hCDF : ∀ t ∈ Ioo (0:ℝ) (q:ℝ), ContinuousAt (parisiCDF μ) t)
    (hza : (μ:Measure Paper.Overlap) {z} = 0) (hqa : (μ:Measure Paper.Overlap) {q} = 0)
    (hz' : parisiFreeMeasure μ s {z} = 0) (o p x y : X) :
    earlierBinaryScalarChoice β μ s z q o p x y-
      Gamma β μ z*Gamma β μ q*earlierBinaryChoiceMass μ s z =
        -(2/β^2)*covarianceKernel β μ (z,q) := by
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω z
  let U (ω : Paper.BrownianSample) := conditionalDerivative β μ gradientSquare z q (V ω)
  let L (ω : Paper.BrownianSample) := conditionalMoment β μ gradientSquare z q (V ω)
  let M₀ (ω : Paper.BrownianSample) := scalarMagnetization β μ z (V ω)
  let A := parisiCDF μ z
  let η := parisiFreeMeasure μ s
  let T := conditionalSquareProduct β μ z q
  let E := kernelSampleMagnetization β μ gradientSquare z q
  have hCDF₁ (t : ℝ) (ht : t ∈ Ioo (z:ℝ) (q:ℝ)) : ContinuousAt (parisiCDF μ) t :=
    hCDF t ⟨z.property.1.trans_lt ht.1,ht.2⟩
  have hCDF₂ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (z:ℝ)) : ContinuousAt (parisiCDF μ) t :=
    hCDF t ⟨ht.1,ht.2.trans hzq⟩
  have hU : Measurable U := by
    have harg : Continuous (fun b : ℝ => (z,q,b)) := by fun_prop
    have hc : Continuous (conditionalDerivative β μ gradientSquare z q) := by
      simpa only [Function.comp_def] using (continuous_conditionalDerivative β hβ μ gradientSquare).comp harg
    exact hc.measurable.comp (measurable_optimalStateReal_time β hβ μ z.property)
  have hL : Measurable L := by
    have harg : Continuous (fun b : ℝ => (z,q,b)) := by fun_prop
    have hc : Continuous (conditionalMoment β μ gradientSquare z q) := by
      simpa only [Function.comp_def] using (continuous_conditionalMoment β μ gradientSquare).comp harg
    exact hc.measurable.comp (measurable_optimalStateReal_time β hβ μ z.property)
  have hM : Measurable M₀ := by
    have harg : Continuous (fun b : ℝ => (z,b)) := by fun_prop
    exact ((continuous_scalarMagnetization β μ).comp harg).measurable.comp
      (measurable_optimalStateReal_time β hβ μ z.property)
  have hM₀ (ω : Paper.BrownianSample) : ‖M₀ ω‖ ≤ 1 := scalarMagnetization_bound β μ z (V ω)
  have hUi : Integrable (fun ω => M₀ ω*U ω) canonicalBrownianMeasure :=
    (integrable_const (kernelBound β gradientSquare)).mono' (hM.mul hU).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hM₀ ω)).trans
          (conditionalDerivative_bound β μ gradientSquare z q (V ω)))
  have hLi : Integrable (fun ω => (M₀ ω)^2*L ω) canonicalBrownianMeasure :=
    (integrable_const (uniformPolynomialMomentBound β gradientSquare)).mono'
      ((hM.pow_const 2).mul hL).aestronglyMeasurable (.of_forall fun ω => by
        rw [norm_mul,norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hM₀ ω))).trans
          (conditionalMoment_bound β μ gradientSquare z q (V ω)))
  have hEU : (∫ ω, M₀ ω*U ω ∂canonicalBrownianMeasure) = E := by
    have hz : kernelLevel (z:ℝ) = z := projIcc_of_mem zero_le_one z.property
    have hq : kernelLevel (q:ℝ) = q := projIcc_of_mem zero_le_one q.property
    unfold E kernelSampleMagnetization productExpectation kernelSample
    simp only [hz,hq,max_eq_right hzq.le,M,jetProcess,parisiSpatialJet_one,M₀,U,V,scalarMagnetization]
  have hEL : (∫ ω, (M₀ ω)^2*L ω ∂canonicalBrownianMeasure) = T z := by
    unfold T conditionalSquareProduct
    simp only [kernelLevel,projIcc_of_mem zero_le_one z.property,max_self,max_eq_right hzq.le,
      conditionalMoment_gradientSquare_self β hβ μ,M₀,L,V]
  have hsingle (mark : X) : (∫ ω, M₀ ω*
      CompactTree.choose (nativeScalarWeights μ s) mark z (scalarPairTree o p q)
        (fun T => scalarTreeValue β μ z T (V ω)) ∂canonicalBrownianMeasure) = E+A*T z := by
    simp_rw [scalarPair_oneMark β hβ μ s hs hμ z q hzq.le hCDF₁ hqa o p mark]
    have he (ω : Paper.BrownianSample) :
        M₀ ω*(conditionalDerivative β μ gradientSquare z q (V ω)+
          parisiCDF μ z*scalarMagnetization β μ z (V ω)*conditionalMoment β μ gradientSquare z q (V ω)) =
          M₀ ω*U ω+A*((M₀ ω)^2*L ω) := by unfold A M₀ U L; ring
    simp_rw [he]
    rw [integral_add hUi (hLi.const_mul _),integral_const_mul,hEU,hEL]
  have hcommon : (∫ r in Iio z, scalarRootValue β μ (scalarPairCommonBirth r z q o p x y) ∂η) =
      ∫ r in Iio z, T r ∂η := setIntegral_congr_fun measurableSet_Iio fun r hr =>
    scalarRootValue_pairCommonBirth β hβ μ r z q hr.le (hr.trans hzq).le o p x y
  have hconst : (∫ r in Iio z, Gamma β μ z*Gamma β μ q ∂η) = η.real (Iio z)*(Gamma β μ z*Gamma β μ q) := by
    rw [setIntegral_const,smul_eq_mul]
  have hT : IntegrableOn (fun r : Paper.Overlap => T r) (Iio z) η := by
    let C := uniformPolynomialMomentBound β gradientSquare
    have hm : Measurable (fun r : Paper.Overlap => T r) := by
      exact ((continuous_conditionalSquareProduct β hβ μ z q).comp continuous_subtype_val).measurable
    refine (integrable_const (C*C)).mono' hm.aestronglyMeasurable (.of_forall fun r => ?_)
    unfold T conditionalSquareProduct
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
      (.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (conditionalMoment_bound β μ gradientSquare _ _ _)
          (conditionalMoment_bound β μ gradientSquare _ _ _) (norm_nonneg _)
          (uniformPolynomialMomentBound_nonneg β gradientSquare))
  have hc : (∫ r in Iio z, conditionalSquareCovariance β μ z q r ∂η) =
      (∫ r in Iio z, T r ∂η)-η.real (Iio z)*(Gamma β μ z*Gamma β μ q) := by
    unfold conditionalSquareCovariance
    rw [integral_sub hT (integrable_const _),hconst]
  have hCollapse := scalarTriangle_covariance_collapse β hβ μ s hs hμ z q hzq.le hCDF₂ hz'
  have hleft : (nativeScalarWeights μ s).left z = A := nativeScalarWeights_left_eq_right μ s z hza
  have hright : (nativeScalarWeights μ s).right z = A := rfl
  simp only [earlierBinaryScalarChoice,earlierBinaryChoiceMass]
  change -(∫ ω, M₀ ω*CompactTree.choose (nativeScalarWeights μ s) x z (scalarPairTree o p q)
      (fun T => scalarTreeValue β μ z T (V ω)) ∂canonicalBrownianMeasure)-
    (∫ ω, M₀ ω*CompactTree.choose (nativeScalarWeights μ s) y z (scalarPairTree o p q)
      (fun T => scalarTreeValue β μ z T (V ω)) ∂canonicalBrownianMeasure)-
    ((nativeScalarWeights μ s).left z-2*(nativeScalarWeights μ s).right z)*
      scalarRootValue β μ (scalarPairTwoBorn z q o p x y)+
    (∫ r in Iio z, scalarRootValue β μ (scalarPairCommonBirth r z q o p x y) ∂η)-
    Gamma β μ z*Gamma β μ q*(-2*A-((nativeScalarWeights μ s).left z-2*(nativeScalarWeights μ s).right z)+
      η.real (Iio z)) = _
  rw [hsingle,hsingle,hleft,hright,scalarRootValue_pairTwoBorn β hβ μ z q hzq.le,hcommon]
  rw [hc,show conditionalSquareCovariance β μ z q z = T z-Gamma β μ z*Gamma β μ q from rfl] at hCollapse
  change -2*E-A*(T z-Gamma β μ z*Gamma β μ q)+
    ((∫ r in Iio z, T r ∂η)-η.real (Iio z)*(Gamma β μ z*Gamma β μ q)) = _ at hCollapse
  linear_combination hCollapse

end
end SKSharp.Scalar
