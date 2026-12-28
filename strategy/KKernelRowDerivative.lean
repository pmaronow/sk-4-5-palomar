module
public import KTriangleJumpPrice
public import ShortMixedScalarAtom

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup
open scoped Topology NNReal

namespace SKSharp.Scalar
noncomputable section

theorem hasDerivAt_covarianceKernel_end (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    {z q : ℝ} (hz : 0≤z) (hq : q∈Ioo z 1) :
    HasDerivAt (fun p => covarianceKernel β μ (z,p)) (covarianceKernelEndSlope β μ (z,q)) q := by
  have h : Continuous (fun p : ℝ => covarianceKernelEndSlope β μ (z,p)) :=
    (continuous_covarianceKernelEndSlope β hβ μ).comp (continuous_const.prodMk continuous_id)
  have hd := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable z q)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add (covarianceKernel β μ (z,z))
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hq] with p hp
  have he := covarianceKernel_end_increment β hβ μ hz le_rfl hp.1.le hp.2.le
  linarith only [he]

theorem hasDerivAt_covarianceKernel_moving (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    {q z : ℝ} (hq : q∈Ioo (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) (hne : q≠z)
    (hCDF : ContinuousAt (parisiCDF μ) q) :
    HasDerivAt (fun p => covarianceKernel β μ (p,z)) (movingKernelSlope β μ q z) q := by
  rcases lt_or_gt_of_ne hne with h|h
  · unfold movingKernelSlope
    rw [ite_eq_left h.le]
    exact covarianceKernel_start_deriv β hβ μ ⟨hq.1,h⟩ hz.2 hCDF
  · unfold movingKernelSlope
    rw [ite_eq_right h.not_ge]
    simpa only [covarianceKernel_symm β μ z] using hasDerivAt_covarianceKernel_end β hβ μ hz.1 ⟨h,hq.2⟩

theorem covarianceKernel_moving_lipschitz (β : ℝ) (hβ : β≠0) :
    ∃ C : ℝ≥0, ∀ (μ : Paper.ParisiMeasure),
      (∀ q∈Ioo (0:ℝ) 1,ContinuousAt (parisiCDF μ) q) →
      ∀ z∈Icc (0:ℝ) 1, LipschitzOnWith C (fun q => covarianceKernel β μ (q,z)) (Icc (0:ℝ) 1) := by
  obtain ⟨C,hC,hb⟩ := movingKernelSlope_bounds β
  refine ⟨⟨C,hC⟩,fun μ hCDF z hz => ?_⟩
  have hStart (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤z) :
      ‖covarianceKernel β μ (y,z)-covarianceKernel β μ (x,z)‖≤C*(y-x) := by
    rw [covarianceKernel_start_increment β hβ μ hx hxy hy hz.2
      (fun p hp => hCDF p ⟨hx.trans_lt hp.1,hp.2.trans_le (hy.trans hz.2)⟩)]
    rw [←abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro p hp
    rw [uIoc_of_le hxy] at hp
    have he := (hb μ p z).1
    rwa [movingKernelSlope,ite_eq_left (hp.2.trans hy)] at he
  have hEnd (x y : ℝ) (hx : z≤x) (hxy : x≤y) (hy : y≤1) :
      ‖covarianceKernel β μ (y,z)-covarianceKernel β μ (x,z)‖≤C*(y-x) := by
    rw [covarianceKernel_symm β μ y z,covarianceKernel_symm β μ x z,
      covarianceKernel_end_increment β hβ μ hz.1 hx hxy hy,←abs_of_nonneg (sub_nonneg.mpr hxy)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro p hp
    rw [uIoc_of_le hxy] at hp
    have he := (hb μ p z).1
    rwa [movingKernelSlope,ite_eq_right (hx.trans_lt hp.1).not_ge] at he
  have hOrdered (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
      ‖covarianceKernel β μ (y,z)-covarianceKernel β μ (x,z)‖≤C*(y-x) := by
    by_cases h₁ : y≤z
    · exact hStart x y hx hxy h₁
    · by_cases h₂ : z≤x
      · exact hEnd x y h₂ hxy hy
      · have hXZ := le_of_lt (lt_of_not_ge h₂)
        have hZY := le_of_lt (lt_of_not_ge h₁)
        have he : covarianceKernel β μ (y,z)-covarianceKernel β μ (x,z) =
            (covarianceKernel β μ (y,z)-covarianceKernel β μ (z,z))+
              (covarianceKernel β μ (z,z)-covarianceKernel β μ (x,z)) := by ring
        rw [he]
        exact ((norm_add_le _ _).trans
          (add_le_add (hEnd z y le_rfl hZY hy) (hStart x z hx hXZ le_rfl))).trans_eq (by ring)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total y x with h|h
  · rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered y x hy.1 h hx.2
  · rw [dist_comm (covarianceKernel β μ (x,z)),dist_comm x y,
      dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered x y hx.1 h hy.2

def movingKernelRow (β : ℝ) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap→ℝ) (q : ℝ) : ℝ :=
  ∫ z in Ioi t,W z*covarianceKernel β μ (q,z) ∂ν

def movingKernelRowSlope (β : ℝ) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap→ℝ) (q : ℝ) : ℝ :=
  ∫ z in Ioi t,W z*movingKernelSlope β μ q z ∂ν

set_option maxHeartbeats 1200000 in
theorem hasDerivAt_movingKernelRow (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (t : Paper.Overlap)
    (ν : Measure Paper.Overlap) (W : Paper.Overlap→ℝ) (hW : Integrable W ν) {q : ℝ} (hq : q∈Ioo (0:ℝ) 1)
    (hCDF : ∀ p∈Ioo (0:ℝ) 1,ContinuousAt (parisiCDF μ) p)
    (hν : ν {kernelLevel q}=0) :
    HasDerivAt (movingKernelRow β μ t ν W) (movingKernelRowSlope β μ t ν W q) q := by
  let η := ν.restrict (Ioi t)
  let F (p : ℝ) (z : Paper.Overlap) := W z*covarianceKernel β μ (p,z)
  let D (z : Paper.Overlap) := W z*movingKernelSlope β μ q z
  obtain ⟨C,hLip⟩ := covarianceKernel_moving_lipschitz β hβ
  have hC : 0≤(C:ℝ) := C.coe_nonneg
  have hK (p : ℝ) : Continuous (fun z : Paper.Overlap => covarianceKernel β μ (p,z)) :=
    (continuous_covarianceKernel β hβ μ).comp (continuous_const.prodMk continuous_subtype_val)
  have hWi : Integrable W η := hW.integrableOn
  have hI : Integrable (F q) η := by
    obtain ⟨M,hM⟩ := (isCompact_range (hK q).norm).bddAbove
    have hi := hWi.bdd_mul (hK q).measurable.aestronglyMeasurable (.of_forall fun z => hM ⟨z,rfl⟩)
    simpa only [F,mul_comm (W _)] using hi
  have hFm (p : ℝ) : AEStronglyMeasurable (F p) η := hWi.aestronglyMeasurable.mul (hK p).measurable.aestronglyMeasurable
  have hDm : AEStronglyMeasurable D η := hWi.aestronglyMeasurable.mul
    (((measurable_movingKernelSlope_old β hβ μ q).comp measurable_subtype_coe).aestronglyMeasurable)
  have hCut : (Icc (0:ℝ) 1)∈𝓝 q := Icc_mem_nhds hq.1 hq.2
  have hDom : Integrable (fun z : Paper.Overlap => ‖W z‖*C) η := hWi.norm.const_mul (C:ℝ) |>.congr
    (.of_forall fun z => mul_comm (C:ℝ) ‖W z‖)
  have hLoc (z : Paper.Overlap) :
      LipschitzOnWith (Real.nnabs (‖W z‖*C)) (F · z) (Icc (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [dist_eq_norm,show F a z-F b z=W z*(covarianceKernel β μ (a,z)-covarianceKernel β μ (b,z)) by unfold F; ring,
      norm_mul,Real.coe_nnabs,abs_of_nonneg (mul_nonneg (norm_nonneg _) hC)]
    have h := (hLip μ hCDF z z.property).dist_le_mul a ha b hb
    rw [dist_eq_norm] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have hN : ∀ᵐ z ∂η,z≠kernelLevel q := by
    have hName : ∀ᵐ z ∂ν,z≠kernelLevel q := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using hν
    exact hName.filter_mono (ae_mono Measure.restrict_le_self)
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := η) (F := F) (F' := D)
    (bound := fun z => ‖W z‖*C) hCut (.of_forall hFm) hI hDm (.of_forall hLoc) hDom ?_).2
  filter_upwards [hN] with z hz
  have hπ : (kernelLevel q:ℝ)=q := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hq.1.le,hq.2.le⟩)
  have hne : q≠(z:ℝ) := fun h => hz (Subtype.ext (hπ.trans h).symm)
  exact (hasDerivAt_covarianceKernel_moving β hβ μ hq z.property hne (hCDF q hq)).const_mul (W z)

end
end SKSharp.Scalar
