module
public import WeakClock
public import KMovingKernelBV
public import HeatTrialExpansion

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

def movingKernelRemainder (β : ℝ) (μ : Paper.ParisiMeasure) (a b z : ℝ) : ℝ :=
  movingKernelSlope β μ b z-movingKernelSlope β μ a z +
    (Ico a b).indicator (movingKernelStep β μ) z

theorem continuous_movingKernelStep (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) :
    Continuous (movingKernelStep β μ) :=
  ((continuous_covarianceKernelStartSlope β hβ μ).comp (continuous_id.prodMk continuous_id)).sub
    ((continuous_covarianceKernelEndSlope β hβ μ).comp (continuous_id.prodMk continuous_id))

theorem measurable_movingKernelSlope_old (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (x : ℝ) :
    Measurable (movingKernelSlope β μ x) := by
  unfold movingKernelSlope
  exact ((continuous_covarianceKernelStartSlope β hβ μ).comp (continuous_const.prodMk continuous_id)).measurable.ite
    measurableSet_Ici ((continuous_covarianceKernelEndSlope β hβ μ).comp (continuous_id.prodMk continuous_const)).measurable

theorem measurable_movingKernelRemainder (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (a b : ℝ) :
    Measurable (movingKernelRemainder β μ a b) :=
  ((measurable_movingKernelSlope_old β hβ μ b).sub (measurable_movingKernelSlope_old β hβ μ a)).add
    ((continuous_movingKernelStep β hβ μ).measurable.indicator measurableSet_Ico)

theorem movingKernelRemainder_bound (β : ℝ) (hβ : β≠0) :
    ∃ C≥0, ∀ (μ : Paper.ParisiMeasure) {a b z : ℝ},
      a∈Icc (0:ℝ) 1 → b∈Icc (0:ℝ) 1 → z∈Icc (0:ℝ) 1 → a≤b →
      ‖movingKernelRemainder β μ a b z‖≤C*(b-a) := by
  obtain ⟨A,hA,hL⟩ := covarianceKernelStartSlope_start_lip β hβ
  obtain ⟨B,hR⟩ := covarianceKernelEndSlope_end_lip β hβ
  let C := max A (B:ℝ)
  refine ⟨C,hA.trans (le_max_left _ _),?_⟩
  intro μ a b z ha hb hz hab
  have hRight (x y : ℝ) (hxy : x≤y) :
      ‖covarianceKernelEndSlope β μ (z,y)-covarianceKernelEndSlope β μ (z,x)‖≤C*(y-x) := by
    have h := (hR μ z).dist_le_mul y x
    rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hxy))
  have hLeft (x y : ℝ) (hx : 0≤x) (hxy : x≤y) (hyz : y≤z) :
      ‖covarianceKernelStartSlope β μ (y,z)-covarianceKernelStartSlope β μ (x,z)‖≤C*(y-x) :=
    (hL μ hx hxy hyz hz.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hxy))
  by_cases h₁ : b≤z
  · rw [movingKernelRemainder,movingKernelSlope,movingKernelSlope,ite_eq_left h₁,ite_eq_left (hab.trans h₁),
      indicator_of_notMem (fun h : z∈Ico a b => h.2.not_ge h₁),add_zero]
    exact hLeft a b ha.1 hab h₁
  · by_cases h₂ : a≤z
    · have hzb := lt_of_not_ge h₁
      rw [movingKernelRemainder,movingKernelSlope,movingKernelSlope,ite_eq_right h₁,ite_eq_left h₂,
        indicator_of_mem (show z∈Ico a b from ⟨h₂,hzb⟩),movingKernelStep]
      rw [show covarianceKernelEndSlope β μ (z,b)-covarianceKernelStartSlope β μ (a,z)+
          (covarianceKernelStartSlope β μ (z,z)-covarianceKernelEndSlope β μ (z,z)) =
        (covarianceKernelEndSlope β μ (z,b)-covarianceKernelEndSlope β μ (z,z))+
        (covarianceKernelStartSlope β μ (z,z)-covarianceKernelStartSlope β μ (a,z)) by ring]
      exact ((norm_add_le _ _).trans (add_le_add (hRight z b hzb.le) (hLeft a z ha.1 h₂ le_rfl))).trans_eq (by ring)
    · rw [movingKernelRemainder,movingKernelSlope,movingKernelSlope,ite_eq_right h₁,ite_eq_right h₂,
        indicator_of_notMem (fun h : z∈Ico a b => h₂ h.1),add_zero]
      exact hRight a b hab

def trialKernelJumpWeight (D : Trial) (k : ℝ) (q : Level) : ℝ :=
  k*movingKernelStep (Real.sqrt (scalarSpeed D)) (imageProfile D) (varianceMap D q)

theorem trialKernelJumpWeight_normalized (D : Trial) (clock : WeakClock D) (k : ℝ) :
    ∃ C>0, ∃ w : Level→ℝ, Measurable w ∧ (∀ q, |w q|≤1) ∧
      ∀ q, C*w q=trialKernelJumpWeight D k q := by
  let β := Real.sqrt (scalarSpeed D)
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  obtain ⟨B,hB,hb⟩ := movingKernelSlope_bounds β
  let C := |k| * (2*B)+1
  have hC : 0<C := by dsimp only [C]; positivity
  let w (q : Level) := trialKernelJumpWeight D k q/C
  have hφ : Continuous (varianceMap D) := (SKSharp.Heat.CompactRow.trialVarianceClock_properties D clock).1
  have hm : Continuous (trialKernelJumpWeight D k) :=
    continuous_const.mul ((continuous_movingKernelStep β hβ (imageProfile D)).comp (continuous_subtype_val.comp hφ))
  refine ⟨C,hC,w,(hm.div_const _).measurable,fun q => ?_,fun q => ?_⟩
  · rw [show w q=trialKernelJumpWeight D k q/C from rfl,abs_div,abs_of_pos hC,div_le_one hC]
    rw [trialKernelJumpWeight,abs_mul,←Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hb (imageProfile D) (varianceMap D q) (varianceMap D q)).2) (abs_nonneg k)).trans
      (le_add_of_nonneg_right zero_le_one)
  · dsimp only [w]
    rw [mul_comm,div_mul_cancel₀ _ hC.ne']

end
end SKSharp.Scalar

namespace SKSharp.Scalar

noncomputable section

set_option maxHeartbeats 1500000 in
theorem trialKernelSlope_triangle_split (D : Trial) (clock : WeakClock D) (k : ℝ)
    (t u : Level) (ht : t≤u) (η : Measure Level) (G : Level→ℝ) (hG : Integrable G η) :
    let β := Real.sqrt (scalarSpeed D)
    let μ := imageProfile D
    let φ := varianceMap D
    (∫ q in Ioi t, k*(movingKernelSlope β μ (φ u) (φ q)-movingKernelSlope β μ (φ t) (φ q))*G q ∂η) =
      (∫ q in Ioi t, k*movingKernelRemainder β μ (φ t) (φ u) (φ q)*G q ∂η) -
      (∫ q in Ioo t u, trialKernelJumpWeight D k q*G q ∂η) := by
  intro β μ φ
  let ηt := η.restrict (Ioi t)
  let F (q : Level) := k*(movingKernelSlope β μ (φ u) (φ q)-movingKernelSlope β μ (φ t) (φ q))*G q
  let E (q : Level) := k*movingKernelRemainder β μ (φ t) (φ u) (φ q)*G q
  let B (q : Level) := trialKernelJumpWeight D k q*G q
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  obtain ⟨hc,hφ,_,_⟩ := SKSharp.Heat.CompactRow.trialVarianceClock_properties D clock
  have hφm : Measurable (fun q : Level => (φ q:ℝ)) := (continuous_subtype_val.comp hc).measurable
  obtain ⟨C,hC,hRem⟩ := movingKernelRemainder_bound β hβ
  obtain ⟨B₀,_,hB₀⟩ := movingKernelSlope_bounds β
  have hEi : Integrable E ηt := by
    apply (hG.integrableOn : Integrable G ηt).bdd_mul
      (((measurable_movingKernelRemainder β hβ μ (φ t) (φ u)).comp hφm).const_mul k).aestronglyMeasurable
      (c := ‖k‖*(C*((φ u:ℝ)-φ t)))
    exact .of_forall (fun q => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hRem μ (φ t).property (φ u).property (φ q).property (hφ.monotone ht)) (norm_nonneg k))
  have hBi : Integrable B ηt := by
    apply (hG.integrableOn : Integrable G ηt).bdd_mul
      (((continuous_movingKernelStep β hβ μ).measurable.comp hφm).const_mul k).aestronglyMeasurable (c := ‖k‖*(2*B₀))
    exact .of_forall (fun q => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB₀ μ (φ q) (φ q)).2 (norm_nonneg k))
  have he : F =ᵐ[ηt] fun q => E q-(Iio u).indicator B q := by
    filter_upwards [ae_restrict_mem (μ := η) (measurableSet_Ioi (a := t))] with q hq
    have hq₀ : (φ t:ℝ)≤φ q := (hφ hq).le
    have he : (φ q:ℝ)∈Ico (φ t:ℝ) (φ u:ℝ) ↔ q∈Iio u :=
      ⟨fun h => hφ.lt_iff_lt.mp h.2,fun h => ⟨hq₀,hφ h⟩⟩
    unfold F E movingKernelRemainder
    by_cases h : q∈Iio u
    · rw [indicator_of_mem h,indicator_of_mem (he.mpr h)]
      unfold B trialKernelJumpWeight
      change _ = _-k*movingKernelStep β μ (φ q)*G q
      ring
    · rw [indicator_of_notMem h,indicator_of_notMem (fun hz => h (he.mp hz)),add_zero,sub_zero]
  have hI : (∫ q in Iio u, B q ∂ηt)=(∫ q in Ioo t u,B q ∂η) := by
    have hs : Iio u ∩ Ioi t=Ioo t u := Set.ext (fun _ => and_comm)
    rw [Measure.restrict_restrict measurableSet_Iio,hs]
  change (∫ q,F q ∂ηt) = (∫ q,E q ∂ηt)-(∫ q in Ioo t u,B q ∂η)
  rw [integral_congr_ae he,integral_sub hEi (hBi.indicator measurableSet_Iio),integral_indicator measurableSet_Iio,hI]

end
end SKSharp.Scalar
