module
public import SKUpper.MarkedAdapters.CompensatingClockRetainedScores
public import SKUpper.MarkedAdapters.CompensatingProbeLine
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate
import Mathlib.Probability.Kernel.MeasurableIntegral

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper FourPapersCommon
open scoped Topology

namespace SKUpper.Marked

open SpinGlass.AT
attribute [local irreducible] rowPotential gridPotential

open private admissible_rounded tendsto_edgeField_rounded tendsto_rounded freeMeasure_rounded
  eventually_round_lt_iff from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private terminalMean_eq_differential from SKUpper.MarkedAdapters.IncidentShiftAnalysis

local notation "spinAtSite" i => (fun σ => Paper.spinSign (σ i))

private theorem continuous_terminalProbeMean {m : ℕ} (R : CascadeRow m) (g : Couplings m) (i : Fin m) :
    Continuous (fun x => sourceConditionalMean R g 1 x (spinAtSite i)) := by
  simp only [terminalMean_eq_differential]
  have hc : Continuous (fun x => WithLp.toLp 2 (rowEnergy R g x)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    unfold rowEnergy
    fun_prop
  exact (((contDiff_gtStateLogPartition _).continuous_fderiv (by simp)).clm_apply continuous_const).comp hc

private theorem terminalProbeMean_rounded {m : ℕ} (R : CascadeRow m) {fixed : Set Level} (M : RetainedMesh fixed)
    (g : Couplings m) (i : Fin m) (x : Fin m → ℝ) (j : ℕ) :
    sourceConditionalMean (M.row R j) g 1 x (spinAtSite i) = sourceConditionalMean R g 1 x (spinAtSite i) := by
  simp only [terminalMean_eq_differential]
  rfl

private theorem bounded_terminalProbeMean {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (i : Fin m) (x : Fin m → ℝ) : |sourceConditionalMean R g 1 x (spinAtSite i)| ≤ 1 := by
  have hz : rowFieldPerturbation x i 0 = x := by simp [rowFieldPerturbation]
  rw [← hz, ← probeField_terminal_mean R g x i 0]
  exact (probeField_line_bounds R (fun k => (hr.2.2.2 k).2.1) g 1 x i 0).2.1

set_option maxHeartbeats 650000 in
theorem measurable_nativeProbeMean {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (i : Fin m) :
    Measurable (fun z : Level × (Fin m → ℝ) => sourceConditionalMean R g z.1 z.2 (spinAtSite i)) := by
  let X := Level × (Fin m → ℝ)
  let W := VectorBrownianSample m
  have hc : ∀ i, Measurable (R.clock i) := fun k => (hr.2.2.2 k).2.1.measurable
  let z : X → RowEdgeParameters m := fun p => (g,p.1,1,p.2)
  have hz : Measurable z := measurable_const.prodMk
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let T := (rowStieltjesKernel R).comap z hz
  have hT (p : X) : T p = freshEdge R g p.1 1 p.2 := by
    rw [show T p = rowStieltjesKernel R (z p) from rfl,
      rowStieltjesKernel_apply R hc (Marked.measurable_rowPotential R hc)]
  have hY : Measurable (fun p : X × W => edgeField R p.1.1 p.1.2 p.2 1) :=
    (SKUpper.measurable_edgeField R hc).comp (f := fun p : X × W => (p.1.1,p.1.2,p.2,1))
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_const)))
  have he : (fun z : X => sourceConditionalMean R g z.1 z.2 (spinAtSite i)) =
      fun z : X => ∫ w, sourceConditionalMean R g 1 (edgeField R z.1 z.2 w 1) (spinAtSite i) ∂T z :=
    funext fun p => by
      rw [hT]
      exact IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R
        (fun k => (hr.2.2.2 k).2.1) g p.1 p.2 (spinAtSite i)
  rw [he]
  have hm : StronglyMeasurable (fun p : X × W =>
      sourceConditionalMean R g 1 (edgeField R p.1.1 p.1.2 p.2 1) (spinAtSite i)) :=
    ((continuous_terminalProbeMean R g i).measurable.comp hY).stronglyMeasurable
  exact (hm.integral_kernel_prod_right' (κ := T)).measurable

theorem nativeProbeMean_abs_le_one {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (i : Fin m) (a : Level) (x : Fin m → ℝ) :
    |sourceConditionalMean R g a x (spinAtSite i)| ≤ 1 := by
  have := edgeProb R hr g a 1 x a.property.2
  rw [IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R (fun k => (hr.2.2.2 k).2.1)]
  have h : ∀ᵐ w ∂freshEdge R g a 1 x, ‖sourceConditionalMean R g 1 (edgeField R a x w 1) (spinAtSite i)‖ ≤ 1 :=
    .of_forall fun w => by simpa only [Real.norm_eq_abs] using bounded_terminalProbeMean R hr g i (edgeField R a x w 1)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

theorem tendsto_rounded_probeMean {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) {fixed : Set Level}
    (M : RetainedMesh fixed) (g : Couplings m) (i : Fin m) (a : Level) {x : Fin m → ℝ}
    {xj : ℕ → Fin m → ℝ} (hx : Tendsto xj atTop (𝓝 x)) :
    Tendsto (fun j => sourceConditionalMean (M.row R j) g (M.round j a) (xj j) (spinAtSite i)) atTop
      (𝓝 (sourceConditionalMean R g a x (spinAtSite i))) := by
  let F j w := sourceConditionalMean (M.row R j) g 1
    (edgeField (M.row R j) (M.round j a) (xj j) w 1) (spinAtSite i)
  let G w := sourceConditionalMean R g 1 (edgeField R a x w 1) (spinAtSite i)
  have hc : ∀ k, Monotone (R.clock k) := fun k => (hr.2.2.2 k).2.1
  have hclock k : Continuous (R.clock k) := by
    obtain ⟨_, hK⟩ := (hr.2.2.2 k).2.2
    exact hK.continuous
  have hM j : Measurable (F j) := (continuous_terminalProbeMean (M.row R j) g i).measurable.comp
    ((measurable_edgeField_fixed (M.row R j) (M.round j a) 1).comp (measurable_const.prodMk measurable_id))
  have hF w : Tendsto (fun j => F j w) atTop (𝓝 (G w)) := by
    have ht := ((continuous_terminalProbeMean R g i).tendsto _).comp
      (tendsto_edgeField_rounded R hclock M a 1 w hx)
    simpa only [Function.comp_def, M.one, F, G, terminalProbeMean_rounded] using ht
  have h := tendsto_rounded_edgeIntegral R hr M g (show a ≤ (1 : Level) from a.property.2) hx F G hM
    (fun j w => bounded_terminalProbeMean _ (admissible_rounded R hr M j) g i _) hF
  simp only [M.one] at h
  have e (j) := IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral (M.row R j) hc g
    (M.round j a) (xj j) (spinAtSite i)
  rw [IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R hc g a x (spinAtSite i)]
  simp only [e]
  exact h

theorem tendsto_rounded_probeFutureSquare {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) {fixed : Set Level}
    (M : RetainedMesh fixed) (g : Couplings m) (i : Fin m) {a b : Level} (hab : a ≤ b) (x : Fin m → ℝ) :
    Tendsto (fun j => sourceFutureSquare (M.row R j) g (M.round j a) (M.round j b) x (spinAtSite i)) atTop
      (𝓝 (sourceFutureSquare R g a b x (spinAtSite i))) := by
  let Y j w := edgeField (M.row R j) (M.round j a) x w (M.round j b)
  let F j w := (sourceConditionalMean (M.row R j) g (M.round j b) (Y j w) (spinAtSite i))^2
  let G w := (sourceConditionalMean R g b (edgeField R a x w b) (spinAtSite i))^2
  have hclock k : Continuous (R.clock k) := by
    obtain ⟨_, hK⟩ := (hr.2.2.2 k).2.2
    exact hK.continuous
  have hM j : Measurable (F j) := ((measurable_nativeProbeMean (M.row R j)
    (admissible_rounded R hr M j) g i).comp (measurable_const.prodMk
      ((measurable_edgeField_fixed (M.row R j) (M.round j a) (M.round j b)).comp
        (measurable_const.prodMk measurable_id)))).pow_const 2
  have hF w : Tendsto (fun j => F j w) atTop (𝓝 (G w)) :=
    (tendsto_rounded_probeMean R hr M g i b (tendsto_edgeField_rounded R hclock M a b w tendsto_const_nhds)).pow 2
  exact tendsto_rounded_edgeIntegral R hr M g hab tendsto_const_nhds F G hM (fun j w => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).mpr (nativeProbeMean_abs_le_one (M.row R j)
      (admissible_rounded R hr M j) g i (M.round j b) (Y j w))) hF

set_option maxHeartbeats 650000 in
private theorem measurable_clipped_probeFutureSquare {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (i : Fin m) (a : Level) (x : Fin m → ℝ) :
    Measurable (fun b => sourceFutureSquare R g a (max a b) x (spinAtSite i)) := by
  let W := VectorBrownianSample m
  let b := fun q : Level => max a q
  have hb : Measurable b := measurable_const.max measurable_id
  have hc : ∀ i, Measurable (R.clock i) := fun k => (hr.2.2.2 k).2.1.measurable
  let z : Level → RowEdgeParameters m := fun q => (g,a,b q,x)
  have hz : Measurable z := measurable_const.prodMk (measurable_const.prodMk (hb.prodMk measurable_const))
  let T := (rowStieltjesKernel R).comap z hz
  have hT (q : Level) : T q = freshEdge R g a (b q) x := by
    rw [show T q = rowStieltjesKernel R (z q) from rfl,
      rowStieltjesKernel_apply R hc (Marked.measurable_rowPotential R hc)]
  have hY : Measurable (fun p : Level × W => edgeField R a x p.2 (b p.1)) :=
    (SKUpper.measurable_edgeField R hc).comp (f := fun p : Level × W => (a,x,p.2,b p.1))
      (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.prodMk (hb.comp measurable_fst))))
  have hm : Measurable (fun p : Level × W =>
      (sourceConditionalMean R g (b p.1) (edgeField R a x p.2 (b p.1)) (spinAtSite i))^2) :=
    ((measurable_nativeProbeMean R hr g i).comp ((hb.comp measurable_fst).prodMk hY)).pow_const (2 : ℕ)
  have h := (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := T)).measurable
  simp only [hT] at h
  exact h

private theorem abs_probeFutureSquare_le_one {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (i : Fin m) (a b : Level) (hab : a ≤ b) (x : Fin m → ℝ) :
    |sourceFutureSquare R g a b x (spinAtSite i)| ≤ 1 := by
  have := edgeProb R hr g a b x hab
  have hb : ∀ᵐ w ∂freshEdge R g a b x, ‖(sourceConditionalMean R g b (edgeField R a x w b) (spinAtSite i))^2‖ ≤ 1 :=
    .of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (nativeProbeMean_abs_le_one R hr g i b _)
  simpa only [sourceFutureSquare, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hb

theorem tendsto_rounded_probeFutureScore {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) {fixed : Set Level}
    (M : RetainedMesh fixed) (g : Couplings m) (i : Fin m) (a : Level) (x : Fin m → ℝ)
    (v : Level → ℝ) (hv : Continuous v) (hb : ∀ q, |v q| ≤ 1) :
    let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
    let νj j := QuantitativeFollowup.parisiFreeMeasure (M.row R j).μ (M.row R j).s
    Tendsto (fun j => ∫ r in Ioi (M.round j a), v r *
      sourceFutureSquare (M.row R j) g (M.round j a) r x (spinAtSite i) ∂νj j) atTop
      (𝓝 (∫ r in Ioi a, v r * sourceFutureSquare R g a r x (spinAtSite i) ∂ν)) := by
  intro ν νj
  let a' j := M.round j a
  let A (S : CascadeRow m) (b : Level) := (Ioi b).indicator
    (fun r => v r * sourceFutureSquare S g b r x (spinAtSite i))
  have hM (S) (hs : AdmissibleRow S) (b) : Measurable (A S b) := by
    have he : A S b = (Ioi b).indicator (fun r => v r * sourceFutureSquare S g b (max b r) x (spinAtSite i)) :=
      funext fun r => by
        by_cases h : r ∈ Ioi b
        · have hl : b ≤ r := (show b < r from h).le
          simp only [A, indicator_of_mem h, max_eq_right hl]
        · simp only [A, indicator_of_notMem h]
    rw [he]
    exact (hv.measurable.mul (measurable_clipped_probeFutureSquare S hs g i b x)).indicator measurableSet_Ioi
  have heq j : (∫ r, A (M.row R j) (a' j) r ∂νj j) =
      ∫ r, A (M.row R j) (a' j) (M.round j r) ∂ν := by
    have hs : R.s ∈ Icc (0 : ℝ) 1 := ⟨hr.1.1.le, hr.1.2.le⟩
    have he : νj j = ν.map (M.round j) := freeMeasure_rounded hs hr.2.1 M j
    rw [he, integral_map (M.measurable j).aemeasurable
      (hM _ (admissible_rounded R hr M j) _).aestronglyMeasurable]
  simp_rw [← integral_indicator measurableSet_Ioi]
  change Tendsto (fun j => ∫ r, A (M.row R j) (a' j) r ∂νj j) _ (𝓝 (∫ r, A R a r ∂ν))
  simp_rw [heq]
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure R.μ R.s))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact .of_forall fun j => ((hM _ (admissible_rounded R hr M j) _).comp (M.measurable j)).aestronglyMeasurable
  · refine .of_forall fun j => .of_forall fun r => ?_
    change ‖A (M.row R j) (a' j) (M.round j r)‖ ≤ 1
    by_cases h : M.round j r ∈ Ioi (a' j)
    · rw [show A (M.row R j) (a' j) (M.round j r) = _ from indicator_of_mem h _, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hb _) (abs_probeFutureSquare_le_one _ (admissible_rounded R hr M j) g i
        _ _ h.le x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [show A (M.row R j) (a' j) (M.round j r) = _ from indicator_of_notMem h _, norm_zero]
      exact zero_le_one
  · exact integrable_const _
  · refine .of_forall fun r => ?_
    have hmem := eventually_round_lt_iff M a r
    by_cases h : r ∈ Ioi a
    · rw [show A R a r = _ from indicator_of_mem h _]
      apply (((hv.tendsto r).comp (tendsto_rounded M r)).mul
        (tendsto_rounded_probeFutureSquare R hr M g i h.le x)).congr'
      filter_upwards [hmem] with j hj
      have h' : M.round j r ∈ Ioi (a' j) := hj.mpr h
      simp only [A, indicator_of_mem h', Function.comp_apply]
      rfl
    · rw [show A R a r = (0 : ℝ) from indicator_of_notMem h _]
      apply tendsto_const_nhds.congr'
      filter_upwards [hmem] with j hj
      have h' : M.round j r ∉ Ioi (a' j) := mt hj.mp h
      simp only [A, indicator_of_notMem h']

end SKUpper.Marked
