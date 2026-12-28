module
public import SKUpper.Route.TaggedMixedChildPrefixLaw
import all SKUpper.Route.TaggedMixedChildPrefixLaw
public import SKUpper.Route.TaggedMixedChildSections
import all SKUpper.Route.TaggedMixedChildSections
import all SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedMixedChildCenterNative
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SKUpper.Route
open private correction_tail_eq from SKUpper.Route.TaggedMixedChildSections

def taggedRetainedCutScore (D : Trial) (s : Level) (z : Couplings 1 × (Fin 1 → ℝ)) : ℝ :=
  1 - ∫ t in Ioi s, taggedMixedChildMeetValue D z.1 s z.2 t ∂freeMeasure D

theorem taggedNativeRetainedChildFactor_eq_cutScore {D : Trial} (hρ : 0 < D.ρ)
    {v k : ℕ} (T : MarkedSkeleton v k) (q c : Fin (v+1))
    (hc : c ∈ taggedVertexChildren T q) (i : Fin k)
    (hi : onAncestry T c (T.terminal i)) (z : Couplings 1 × (Fin 1 → ℝ)) :
    taggedNativeRetainedChildFactor D T c i z.1 z.2 = taggedRetainedCutScore D (T.level q) z := by
  obtain ⟨hc0,hP⟩ : c ≠ 0 ∧ T.parent c = q := by simpa [taggedVertexChildren] using hc
  have h := taggedNativeRetainedChildRank hρ T c hc0 i hi z.1 z.2
  change taggedNativeRetainedChildFactor D T c i z.1 z.2 =
    1 - ∫ t in Ioi (T.level (T.parent c)),
      taggedScalarPairFrom (responseScalarRow D) z.1 (varianceMap D (T.level (T.parent c)))
        (varianceMap D t) z.2 ∂freeMeasure D at h
  rw [h,hP,correction_tail_eq hρ z.1 (T.level q) z.2]
  rfl

theorem taggedRetainedCutScore_measurable {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Measurable (taggedRetainedCutScore D s) := by
  let Z := Couplings 1 × (Fin 1 → ℝ)
  let ν := (freeMeasure D).restrict (Ioi s)
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hf : Measurable (fun p : Z × Level => taggedMixedChildMeetValue D p.1.1 s p.1.2 p.2) :=
    (taggedMixedChildMeetValue_measurable_all hρ s).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hTail : Measurable (fun z : Z => ∫ t, taggedMixedChildMeetValue D z.1 s z.2 t ∂ν) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  change Measurable fun z : Z => 1 - ∫ t, taggedMixedChildMeetValue D z.1 s z.2 t ∂ν
  exact (measurable_const (a := (1 : ℝ))).sub hTail

theorem taggedRetainedCutScore_abs_le {D : Trial} (hρ : 0 < D.ρ) (s : Level)
    (z : Couplings 1 × (Fin 1 → ℝ)) :
    |taggedRetainedCutScore D s z| ≤ 1 + (freeMeasure D).real (Ioi s) := by
  let ν := (freeMeasure D).restrict (Ioi s)
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun t => taggedMixedChildMeetValue D z.1 s z.2 t) (C := 1)
    (.of_forall fun t => by simpa only [Real.norm_eq_abs] using taggedMixedChildMeetValue_abs_le hρ z.1 s z.2 t)
  calc
    _ ≤ |(1 : ℝ)| + |∫ t, taggedMixedChildMeetValue D z.1 s z.2 t ∂ν| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [abs_one]
      have hh : |∫ t, taggedMixedChildMeetValue D z.1 s z.2 t ∂ν| ≤ (freeMeasure D).real (Ioi s) := by
        simpa only [Real.norm_eq_abs,one_mul,ν,Measure.real,
          Measure.restrict_apply_univ] using h
      exact add_le_add le_rfl hh

theorem taggedRetainedCutScore_sq_integrable {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    Integrable (fun z => taggedRetainedCutScore D s z ^ 2) (taggedCutPrefixLaw hρ s) := by
  let B := 1 + (freeMeasure D).real (Ioi s)
  apply (integrable_const (B^2)).mono' ((taggedRetainedCutScore_measurable hρ s).pow_const 2).aestronglyMeasurable
  exact .of_forall fun z => by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (taggedRetainedCutScore_abs_le hρ s z) 2

theorem taggedNativeCorrection_eq_cutScore {D : Trial} (hρ : 0 < D.ρ) (s : Level)
    (z : Couplings 1 × (Fin 1 → ℝ)) :
    taggedNativeRetainedChildCorrection D z.1 s z.2 =
      taggedRetainedCutScore D s z - cdf D s * taggedCutTerminalSquare D s z := by
  unfold taggedNativeRetainedChildCorrection taggedRetainedCutScore taggedCutTerminalSquare
  rw [correction_tail_eq hρ z.1 s z.2]

def taggedMixedCutValue (D : Trial) (s : Level) : ℝ :=
  2 * ∫ g, ∫ x, taggedNativeRetainedChildCorrection D g s x ^ 2
    ∂edgeEndpoint (responseScalarRow D) g 0 (varianceMap D s) 0 ∂rowRoot (responseScalarRow D)

theorem taggedMixedCutValue_eq_center_scores {D : Trial} (hρ : 0 < D.ρ) (s : Level) :
    let μ := taggedCutPrefixLaw hρ s
    let L := taggedRetainedCutScore D s
    let M := taggedCutTerminalSquare D s
    let c := cdf D s
    taggedMixedCutValue D s =
      2 * ((∫ z, L z ^ 2 ∂μ) - c * ((∫ z, L z * M z ∂μ) + ∫ z, L z * M z ∂μ) +
        c^2 * ∫ z, M z ^ 2 ∂μ) := by
  let μ := taggedCutPrefixLaw hρ s
  let L := taggedRetainedCutScore D s
  let M := taggedCutTerminalSquare D s
  let c := cdf D s
  let B := 1 + (freeMeasure D).real (Ioi s)
  have hL := taggedRetainedCutScore_measurable hρ s
  have hM := taggedCutTerminalSquare_measurable hρ s
  have hL' (z) : |L z| ≤ B := taggedRetainedCutScore_abs_le hρ s z
  have hM' (z) : |M z| ≤ 1 := taggedCutTerminalSquare_abs_le hρ s z
  have hLL : Integrable (fun z => L z ^ 2) μ := taggedRetainedCutScore_sq_integrable hρ s
  have hB : 0 ≤ B := add_nonneg zero_le_one measureReal_nonneg
  have hLM : Integrable (fun z => L z * M z) μ :=
    (integrable_const B).mono' (hL.mul hM).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_mul]
        simpa only [mul_one] using mul_le_mul (hL' z) (hM' z) (abs_nonneg _) hB)
  have hMM : Integrable (fun z => M z ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hM.pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hM' z))
  have hEq (z : Couplings 1 × (Fin 1 → ℝ)) :
      (L z - c * M z)^2 = (L z ^ 2 - (2*c) * (L z * M z)) + c^2 * M z ^ 2 := by ring
  have hCorr : Integrable (fun z => (L z - c * M z) ^ 2) μ := by
    have h := (hLL.sub (hLM.const_mul (2*c))).add (hMM.const_mul (c^2))
    exact h.congr (.of_forall fun z => (hEq z).symm)
  change taggedMixedCutValue D s = _
  unfold taggedMixedCutValue
  have hPull := taggedCutPrefixLaw_integral hρ s (fun z => (L z - c * M z)^2) hCorr
  have hPrefix : (∫ g, ∫ x, taggedNativeRetainedChildCorrection D g s x ^ 2
      ∂edgeEndpoint (responseScalarRow D) g 0 (varianceMap D s) 0 ∂rowRoot (responseScalarRow D)) =
        ∫ z, (L z - c * M z)^2 ∂μ := by
    rw [hPull]
    apply integral_congr_ae
    exact .of_forall fun g => integral_congr_ae (.of_forall fun x =>
      congrArg (fun a : ℝ => a^2) (taggedNativeCorrection_eq_cutScore hρ s (g,x)))
  rw [hPrefix]
  simp_rw [hEq]
  have hIntegrals : (∫ z, (L z ^ 2 - (2*c) * (L z * M z)) + c^2 * M z ^ 2 ∂μ) =
      (∫ z, L z ^ 2 ∂μ) - (2*c) * (∫ z, L z * M z ∂μ) + c^2 * (∫ z, M z ^ 2 ∂μ) := by
    have ha := integral_add (hLL.sub (hLM.const_mul (2*c))) (hMM.const_mul (c^2))
    have hs := integral_sub hLL (hLM.const_mul (2*c))
    simp only [Pi.add_apply,Pi.sub_apply] at ha hs
    rw [ha,hs,integral_const_mul,integral_const_mul]
  rw [hIntegrals]
  ring

end SKUpper.Route
