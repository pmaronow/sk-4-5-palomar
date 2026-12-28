module
public import LowerSignedWindow
public import SKUpper.Assemblies.VI.HardPhysicalTraceV3

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

theorem meanMismatch_le_defect (D : Trial) (hρ : 0 < D.ρ) :
    (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) ≤ defect D := by
  have h := physicalTraceDecompositionV3 D hρ
  have hV : 0 ≤ integratedVariance D (freeMeasure D) :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ ∫ q, thermalSquare D q ∂freeMeasure D :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  linarith only [h.defect_eq,hV,hT]

theorem window_expected_mean (D : Trial) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) {a h C : ℝ} (hC : 0 ≤ C)
    (hπ : (π : Measure Level) ≤ ENNReal.ofReal C • freeMeasure D)
    (hs : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc a (a+h)) :
    (∫ q, expectedSelfOverlap D q ∂(π : Measure Level)) ∈
      Icc (a - Real.sqrt (C*defect D)) (a+h+Real.sqrt (C*defect D)) := by
  let Q : Measure Level := π
  let g := expectedSelfOverlap D
  let f := fun q : Level => g q-(q:ℝ)
  have hν : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hg : Continuous g := continuous_vectorMeanOverlap _ _ _ _ _
  have hf : Continuous f := hg.sub continuous_subtype_val
  have hgb (q : Level) : g q ∈ Icc 0 1 := vectorMeanOverlap_nonneg_le_one _ _ _ _ _ q
  have hfb (q : Level) : ‖f q‖ ≤ 1 := by
    unfold f
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [(hgb q).1,(hgb q).2,q.property.1,q.property.2]
  have hgi : Integrable g Q := Integrable.of_bound hg.aestronglyMeasurable 1
    (.of_forall fun q => (Real.norm_of_nonneg (hgb q).1).trans_le (hgb q).2)
  have hqi : Integrable (fun q : Level => (q:ℝ)) Q :=
    Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (.of_forall fun q => (Real.norm_of_nonneg q.property.1).trans_le q.property.2)
  have hfi : Integrable f Q := hgi.sub hqi
  have hF (μ : Measure Level) [IsFiniteMeasure μ] : Integrable (fun q => f q^2) μ :=
    Integrable.of_bound (hf.pow 2).aestronglyMeasurable (1:ℝ) (.of_forall fun q => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hfb q))
  have hM := integral_mono_measure hπ (.of_forall fun q => sq_nonneg (f q))
    ((hF (freeMeasure D)).smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal hC,smul_eq_mul] at hM
  have hM' := hM.trans (mul_le_mul_of_nonneg_left (meanMismatch_le_defect D hρ) hC)
  have hJ : (∫ q, f q ∂Q)^2 ≤ ∫ q, f q^2 ∂Q :=
    (even_two.convexOn_pow : ConvexOn ℝ univ (fun x : ℝ => x^2)).map_integral_le
      (by fun_prop) isClosed_univ (.of_forall fun _ => mem_univ _) hfi (hF Q)
  have hAbs : |∫ q, f q ∂Q| ≤ Real.sqrt (C*defect D) := by
    apply (Real.le_sqrt (abs_nonneg _) (le_trans (sq_nonneg _) (hJ.trans hM'))).mpr
    rw [sq_abs]
    exact hJ.trans hM'
  have hA : a ≤ ∫ q : Level, (q:ℝ) ∂Q := by
    have h := integral_mono_ae (integrable_const (μ:=Q) a) hqi (hs.mono fun _ h => h.1)
    simpa using h
  have hB : (∫ q : Level, (q:ℝ) ∂Q) ≤ a+h := by
    have h := integral_mono_ae hqi (integrable_const (μ:=Q) (a+h)) (hs.mono fun _ h => h.2)
    simpa using h
  have he : (∫ q, f q ∂Q) = (∫ q, g q ∂Q)-(∫ q, (q:ℝ) ∂Q) := integral_sub hgi hqi
  rw [he] at hAbs
  exact ⟨by linarith only [hA,(abs_le.mp hAbs).1],by linarith only [hB,(abs_le.mp hAbs).2]⟩

end
end SKSharp.Path
