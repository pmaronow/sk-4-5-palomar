module
public import SKUpper.Route.TaggedMixedChildCenterNative
import all SKUpper.Route.TaggedMixedChildNative
import all SKUpper.Route.TaggedMixedChildCenterNative
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import Mathlib.Probability.Kernel.MeasurableIntegral
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace SKUpper.Route
open Marked
open private varianceMap_order responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedDisconnectedV3

theorem taggedMixedChildMeetValue_measurable_joint {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) :
    Measurable (fun z : (Fin 1 → ℝ) × Level => taggedMixedChildMeetValue D g s z.1 z.2) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D hρ
  let a := varianceMap D s
  let t := fun y : Level => max a (varianceMap D y)
  have ht : Measurable t := measurable_const.max ((varianceMap_order D hρ).1.monotone.measurable)
  let Y := (Fin 1 → ℝ) × Level
  let K : Kernel Y (Fin 1 → ℝ) :=
    ⟨fun z => edgeEndpoint R g a (t z.2) z.1,
      (measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
        (measurable_const.prodMk
          (measurable_const.prodMk ((ht.comp measurable_snd).prodMk measurable_fst)))⟩
  let _ : IsMarkovKernel K := ⟨fun z =>
    ((normalizedRowLawsV3.2.2 1 R hR).2 g a (t z.2) z.1 (le_max_left _ _)).1⟩
  have hM : Measurable (Function.uncurry
      (fun (z : Y) y => taggedScalarTerminalMean R g (t z.2) y ^ 2)) :=
    ((scalarTerminalMean_measurable R hR g).comp
      ((ht.comp measurable_fst.snd).prodMk measurable_snd)).pow_const 2
  exact (hM.stronglyMeasurable.integral_kernel_prod_right (κ := K)).measurable

private theorem correction_tail_eq {D : Trial} (hρ : 0 < D.ρ) (g : Couplings 1)
    (s : Level) (x : Fin 1 → ℝ) :
    (∫ t in Ioi s, taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s)
      (varianceMap D t) x ∂freeMeasure D) =
    ∫ t in Ioi s, taggedMixedChildMeetValue D g s x t ∂freeMeasure D := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (taggedMixedChildMeetValue_of_le D hρ g s t ht.le x).symm

private theorem correctionTail_measurable {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) : Measurable (fun x : Fin 1 → ℝ => ∫ t in Ioi s,
      taggedMixedChildMeetValue D g s x t ∂freeMeasure D) := by
  let ν := (freeMeasure D).restrict (Ioi s)
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let K := Kernel.const (Fin 1 → ℝ) ν
  let _ : IsFiniteKernel K := by
    unfold K ν
    infer_instance
  have hS : StronglyMeasurable (Function.uncurry (taggedMixedChildMeetValue D g s)) :=
    (taggedMixedChildMeetValue_measurable_joint hρ g s).stronglyMeasurable
  have hm : Measurable fun x : Fin 1 → ℝ => ∫ t : Level,
      taggedMixedChildMeetValue D g s x t ∂K x :=
    (hS.integral_kernel_prod_right (κ := K)).measurable
  simpa only [K, Kernel.const_apply, ν] using hm

private theorem correctionFormula {D : Trial} (hρ : 0 < D.ρ) (g : Couplings 1) (s : Level) :
    taggedNativeRetainedChildCorrection D g s = fun x =>
      (1 - (∫ t in Ioi s, taggedMixedChildMeetValue D g s x t ∂freeMeasure D)) -
        cdf D s * taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x ^ 2 := by
  funext x
  exact congrArg (fun v : ℝ => 1 - v -
    cdf D s * taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x ^ 2)
    (correction_tail_eq hρ g s x)

private theorem correction_tiedInput_measurable {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) :
    Measurable (fun x : Fin 1 → ℝ => taggedMixedChildMeetValue D g s x s) := by
  have hInput : Measurable (fun x : Fin 1 → ℝ => (x,s)) :=
    measurable_id.prodMk measurable_const
  exact (taggedMixedChildMeetValue_measurable_joint hρ g s).comp hInput

private theorem correction_as_pairFunctions {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) :
    taggedNativeRetainedChildCorrection D g s = (fun x =>
      (1 - ∫ t in Ioi s, taggedMixedChildMeetValue D g s x t ∂freeMeasure D) -
        cdf D s * taggedMixedChildMeetValue D g s x s) := by
  funext x
  have hPoint : taggedMixedChildMeetValue D g s x s =
      taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x ^ 2 :=
    (taggedMixedChildMeetValue_of_le D hρ g s s le_rfl x).trans
      (taggedScalarPairFrom_tied _ _ _ _)
  exact (congrFun (correctionFormula hρ g s) x).trans
    (congrArg (fun v : ℝ =>
      (1 - ∫ t in Ioi s, taggedMixedChildMeetValue D g s x t ∂freeMeasure D) - cdf D s * v)
      hPoint.symm)

theorem taggedNativeRetainedChildCorrection_measurable {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) : Measurable (taggedNativeRetainedChildCorrection D g s) := by
  rw [correction_as_pairFunctions hρ g s]
  let f : (Fin 1 → ℝ) → ℝ := fun x => taggedMixedChildMeetValue D g s x s
  let t : (Fin 1 → ℝ) → ℝ := fun x =>
    ∫ y in Ioi s, taggedMixedChildMeetValue D g s x y ∂freeMeasure D
  have hf : Measurable f := correction_tiedInput_measurable hρ g s
  have ht : Measurable t := correctionTail_measurable hρ g s
  have ho : Measurable (fun _ : Fin 1 → ℝ => (1 : ℝ)) := measurable_const
  have hc : Measurable (fun _ : Fin 1 → ℝ => cdf D s) := measurable_const
  have hL : Measurable (fun x => 1 - t x) := ho.sub ht
  have hR : Measurable (fun x => cdf D s * f x) := hc.mul hf
  exact hL.sub hR

theorem taggedNativeRetainedChildCorrection_sq_integrable {D : Trial} (hρ : 0 < D.ρ)
    (g : Couplings 1) (s : Level) (μ : Measure (Fin 1 → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun x => taggedNativeRetainedChildCorrection D g s x ^ 2) μ := by
  let hR := responseScalarRow_admissible D hρ
  let ν := (freeMeasure D).restrict (Ioi s)
  let _ : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  let B := 1 + ν.real univ + |cdf D s|
  have hBound (x : Fin 1 → ℝ) : |taggedNativeRetainedChildCorrection D g s x| ≤ B := by
    let f := taggedMixedChildMeetValue D g s x
    have hf (t : Level) : |f t| ≤ 1 := taggedMixedChildMeetValue_bound D hρ g s x t
    have hfi : Integrable f ν := by
      apply (integrable_const (1 : ℝ)).mono'
        (taggedMixedChildMeetValue_measurable D hρ g s x).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hf t
    have hTail : |∫ t, f t ∂ν| ≤ ν.real univ := by
      refine abs_integral_le_integral_abs.trans ?_
      simpa only [integral_const, smul_eq_mul, mul_one] using
        integral_mono hfi.abs (integrable_const (1 : ℝ)) hf
    let m := taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s) x
    have hm : |m| ≤ 1 := scalarTerminalMean_bound _ hR g _ _
    have hm2 : |m ^ 2| ≤ 1 := by
      rw [abs_pow, ← one_pow 2]
      exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    have hTerm : |cdf D s * m ^ 2| ≤ |cdf D s| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm2 (abs_nonneg (cdf D s))
    unfold taggedNativeRetainedChildCorrection
    rw [correction_tail_eq hρ]
    change |1 - (∫ t, f t ∂ν) - cdf D s * m ^ 2| ≤ B
    calc
      _ ≤ |1 - (∫ t, f t ∂ν)| + |cdf D s * m ^ 2| := by
        exact abs_sub _ _
      _ ≤ (|1| + |∫ t, f t ∂ν|) + |cdf D s * m ^ 2| := by
        have e : |1 - (∫ t, f t ∂ν)| ≤ |1| + |∫ t, f t ∂ν| := by
          exact abs_sub _ _
        exact add_le_add e le_rfl
      _ ≤ B := by simpa only [B, abs_one] using add_le_add (add_le_add le_rfl hTail) hTerm
  apply (integrable_const (B^2)).mono'
    ((taggedNativeRetainedChildCorrection_measurable hρ g s).pow_const 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBound x) 2

theorem taggedNativeTwoRetainedChildren_integral {D : Trial} (hρ : 0 < D.ρ) {v k : ℕ}
    (T : MarkedSkeleton v k) (q : Fin (v+1)) (hInterior : T.level q < 1)
    (hAtom : (freeMeasure D) {T.level q} = 0)
    (i₀ i₁ : Fin (v+1)) (h₀ : i₀ ∈ taggedVertexChildren T q)
    (h₁ : i₁ ∈ taggedVertexChildren T q) (hDistinct : i₀ ≠ i₁) (j₀ j₁ : Fin k)
    (hJ₀ : onAncestry T i₀ (T.terminal j₀)) (hJ₁ : onAncestry T i₁ (T.terminal j₁))
    (g : Couplings 1) :
    let C := taggedVertexChildren T q
    let s := T.level q
    let m := taggedScalarTerminalMean (responseScalarRow D) g (varianceMap D s)
    let e := fun x i => if i = i₀ ∨ i = i₁ then m x else 1
    let f := fun x i => if i = i₀ then taggedNativeRetainedChildFactor D T i j₀ g x
      else if i = i₁ then taggedNativeRetainedChildFactor D T i j₁ g x
      else taggedNativeEmptyChildFactor D T i g x
    let c := cdf D s
    let charge := vertexCharge D T q
    let F := fun x => taggedChildPairSum C (e x) (f x) (f x) -
      2 * charge * m x * (∑ i ∈ C, f x i * ∏ l ∈ C.erase i, e x l) +
      (charge ^ 2 + c * charge) * m x ^ 2 * (∏ i ∈ C, e x i)
    let μ := edgeEndpoint (responseScalarRow D) g 0 (varianceMap D s) 0
    Integrable F μ ∧
      (∫ x, F x ∂μ) = 2 * ∫ x, taggedNativeRetainedChildCorrection D g s x ^ 2 ∂μ := by
  dsimp only
  let R := responseScalarRow D
  let s := T.level q
  let μ := edgeEndpoint R g 0 (varianceMap D s) 0
  let _ : IsProbabilityMeasure μ :=
    ((normalizedRowLawsV3.2.2 1 R (responseScalarRow_admissible D hρ)).2
      g 0 (varianceMap D s) 0 bot_le).1
  have hEq := funext fun x => taggedNativeTwoRetainedChildren hρ T q hInterior hAtom
    i₀ i₁ h₀ h₁ hDistinct j₀ j₁ hJ₀ hJ₁ g x
  dsimp only at hEq
  rw [hEq]
  exact ⟨(taggedNativeRetainedChildCorrection_sq_integrable hρ g s μ).const_mul 2,
    integral_const_mul _ _⟩

end SKUpper.Route
