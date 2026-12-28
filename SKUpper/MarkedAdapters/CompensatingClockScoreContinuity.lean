module
public import SKUpper.MarkedAdapters.CompensatingClockPotentialV4
public import SKUpper.MarkedAdapters.MovingNativeEdgeWeights
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.MarkedAdapters.CompensatingClockPotentialV4
import all SKUpper.MarkedAdapters.CompensatingClockFutureScores
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue

public section
noncomputable section

open Filter MeasureTheory Set QuantitativePaper
open scoped Topology

namespace SKUpper.Marked

open private compensatingClockEntryScore_norm_le compensatingEntryMesh_retain extendedMean_abs_le_one
  extendedMean_continuous_of_incidentVariance from SKUpper.MarkedAdapters.CompensatingClockPotentialV4
open private continuous_terminalProbeMean bounded_terminalProbeMean measurable_clipped_probeFutureSquare
  abs_probeFutureSquare_le_one from SKUpper.MarkedAdapters.CompensatingClockFutureScores
open private terminalMean_eq_differential from SKUpper.MarkedAdapters.IncidentShiftAnalysis
open private admissible_rounded tendsto_rowPotential_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

attribute [local irreducible] rowPotential gridPotential

private theorem clockPotential_axis_abs_sub_le (finite : CompensatingClockFiniteEntryHeatV4)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hd : sourceTestDomain D K tag) (hα : 0 < incidentVariance D)
    (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ)
    (s t : Level) :
    |rowPotential (compensatingOnlyRow D ζ color t) g a x - rowPotential (compensatingOnlyRow D ζ color s) g a x| ≤
      (|-incidentVariance D / 2| * 4) * |(t : ℝ) - s| := by
  let R := compensatingOnlyRow D ζ color
  let M := compensatingEntryMesh a
  let F := fun j u => rowPotential (M.row (R u) j) g a x
  let L := fun j u => compensatingClockEntryScore D (M.row (R u) j) color g a x
  let B := |-incidentVariance D / 2| * 4
  have hr (u) := compensatingOnlyRow_admissible physicalTrialRowsV4 hd ζ color u
  have hF (u : ℝ) : Tendsto (fun j => F j u) atTop (𝓝 (rowPotential (R u) g a x)) := by
    have h := tendsto_rowPotential_rounded (R u) (hr u) M g a (xj := fun _ => x) tendsto_const_nhds
    simpa only [M, compensatingEntryMesh_retain] using h
  have hfinite j := finite D K tag hd ζ color g a x hα j
  have hg j (u v : Level) (huv : u ≤ v) : |F j v - F j u| ≤ B * |(v : ℝ) - u| := by
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    have hb : (u : ℝ) < v := hlt
    have hs : Icc (u : ℝ) (v : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc u.property.1 v.property.2
    have hc : ContinuousOn (F j) (Icc (u : ℝ) (v : ℝ)) := (hfinite j).1.mono hs
    have hj : ∀ z ∈ Ioo (u : ℝ) (v : ℝ), HasDerivAt (F j) (L j z) z :=
      fun z hz => (hfinite j).2 z ⟨u.property.1.trans_lt hz.1, hz.2.trans_le v.property.2⟩
    obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope (F j) (L j) hb hc hj
    have hB := compensatingClockEntryScore_norm_le D (M.row (R y) j)
      (admissible_rounded (R y) (hr y) M j) color g a x
    change ‖L j y‖ ≤ B at hB
    rw [Real.norm_eq_abs, hy, abs_div] at hB
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hb.ne'))).mp hB
  have hG j : |F j t - F j s| ≤ B * |(t : ℝ) - s| := by
    rcases le_total s t with h | h
    · exact hg j s t h
    · rw [abs_sub_comm (F j t), abs_sub_comm (t : ℝ)]
      exact hg j t s h
  exact le_of_tendsto ((hF (t : ℝ)).sub (hF (s : ℝ))).abs (.of_forall hG)

private theorem continuous_clockPotential_axis (finite : CompensatingClockFiniteEntryHeatV4)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hd : sourceTestDomain D K tag) (hα : 0 < incidentVariance D)
    (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N-1)+2)) :
    Continuous (fun z : Level × Level × (Fin ((D.N-1)+2) → ℝ) =>
      rowPotential (compensatingOnlyRow D ζ color z.1) g z.2.1 z.2.2) := by
  rw [continuous_iff_continuousAt]
  let Z := Level × Level × (Fin ((D.N-1)+2) → ℝ)
  let R : Level → CascadeRow ((D.N-1)+2) := fun u => compensatingOnlyRow D ζ color u
  intro z
  let F : Z → ℝ := fun p => rowPotential (R p.1) g p.2.1 p.2.2
  let G : Z → ℝ := fun p => rowPotential (R z.1) g p.2.1 p.2.2
  have hz := compensatingOnlyRow_admissible physicalTrialRowsV4 hd ζ color z.1
  have hg : Tendsto G (𝓝 z) (𝓝 (F z)) :=
    ((rowPotentialJointContinuity _ (R z.1) hz g).comp continuous_snd).continuousAt
  have ht : Tendsto (fun p : Z => |(p.1 : ℝ) - (z.1 : ℝ)|) (𝓝 z) (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, abs_zero] using
      (((continuous_subtype_val.comp continuous_fst).tendsto z).sub
        (tendsto_const_nhds (x := (z.1 : ℝ)))).abs
  have hdiff : Tendsto (fun p => F p - G p) (𝓝 z) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    have h := ht.const_mul (|-incidentVariance D / 2| * 4)
    rw [mul_zero] at h
    exact squeeze_zero (fun _ => abs_nonneg _) (fun p =>
      clockPotential_axis_abs_sub_le finite D K tag hd hα ζ color g p.2.1 p.2.2 z.1 p.1) h
  change Tendsto F (𝓝 z) (𝓝 (F z))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hg

private theorem continuous_compensatingOnlyRowClock (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (hr : AdmissibleRow (twoProbeRow D ζ)) (he : Continuous (extendedMean D)) (i : Fin ((D.N-1)+2)) :
    Continuous (fun p : Level × Level => (compensatingOnlyRow D ζ color p.1).clock i p.2) := by
  let R := twoProbeRow D ζ
  have h (p : Level × Level) : (compensatingOnlyRow D ζ color p.1).clock i p.2 =
      R.clock i p.2 + if i = probeSite D color then
        -((p.1 : ℝ) - (ζ color : ℝ)) * incidentVariance D * extendedMean D p.2 else 0 := by
    have hh := NumeratorCovariance.axis_clock_sub D ζ color p.1.property i p.2
    change (compensatingOnlyRow D ζ color p.1).clock i p.2 - R.clock i p.2 = _ at hh
    linarith only [hh]
  simp_rw [h]
  apply (((hr.2.2.2 i).2.2.choose_spec.continuous).comp continuous_snd).add
  split
  · exact (((continuous_subtype_val.comp continuous_fst).sub continuous_const).neg.mul
      continuous_const).mul (he.comp continuous_snd)
  · exact continuous_const

private theorem tendsto_moving_probeMean {m : ℕ} (R : Level → CascadeRow m) (hr : ∀ t, AdmissibleRow (R t))
    (hc : ∀ i, Continuous (fun p : Level × Level => (R p.1).clock i p.2))
    (g : Couplings m) (hU : Continuous (fun p : Level × Level × (Fin m → ℝ) => rowPotential (R p.1) g p.2.1 p.2.2))
    {t : Level} {ts : ℕ → Level} (ht : Tendsto ts atTop (𝓝 t))
    (hμ : ∀ u, (R u).μ = (R t).μ) (hs : ∀ u, (R u).s = (R t).s)
    (hE : ∀ u y, rowEnergy (R u) g y = rowEnergy (R t) g y)
    (a : Level) {x : Fin m → ℝ} {xs : ℕ → Fin m → ℝ} (hx : Tendsto xs atTop (𝓝 x)) (i : Fin m) :
    Tendsto (fun j => sourceConditionalMean (R (ts j)) g a (xs j) (fun σ => Paper.spinSign (σ i))) atTop
      (𝓝 (sourceConditionalMean (R t) g a x (fun σ => Paper.spinSign (σ i)))) := by
  let f : Configuration m → ℝ := fun σ => Paper.spinSign (σ i)
  let Y := fun j w => edgeField (R (ts j)) a (xs j) w 1
  let F := fun j w => sourceConditionalMean (R (ts j)) g 1 (Y j w) f
  let G := fun w => sourceConditionalMean (R t) g 1 (edgeField (R t) a x w 1) f
  have he u y : sourceConditionalMean (R u) g 1 y f = sourceConditionalMean (R t) g 1 y f := by
    simp only [terminalMean_eq_differential, hE]
  have hM j : Measurable (F j) := ((continuous_terminalProbeMean (R (ts j)) g i).measurable.comp
    ((measurable_edgeField_fixed (R (ts j)) a 1).comp (measurable_const.prodMk measurable_id)))
  have hF w : Tendsto (fun j => F j w) atTop (𝓝 (G w)) := by
    simp only [F, he]
    exact ((continuous_terminalProbeMean (R t) g i).tendsto _).comp
      ((continuous_moving_edgeField R hc a w).tendsto _ |>.comp ((ht.prodMk_nhds hx).prodMk_nhds tendsto_const_nhds))
  have h := tendsto_moving_edgeIntegral R hr hc g hU ht hμ hs (show a ≤ (1 : Level) from a.property.2)
    hx F G hM (fun j w => bounded_terminalProbeMean _ (hr _) g i _) hF
  have e j := IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral (R (ts j))
    (fun k => ((hr (ts j)).2.2.2 k).2.1) g a (xs j) f
  change Tendsto (fun j => sourceConditionalMean (R (ts j)) g a (xs j) f) atTop
    (𝓝 (sourceConditionalMean (R t) g a x f))
  rw [IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral (R t) (fun k => ((hr t).2.2.2 k).2.1) g a x f]
  simp only [e]
  exact h

theorem compensatingClockEntryScoreContinuityV4_of_finite (finite : CompensatingClockFiniteEntryHeatV4) :
    CompensatingClockEntryScoreContinuityV4 := by
  intro D K tag hd ζ color g a x hα
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_seqContinuous.mpr
  intro ts t ht
  let R : Level → CascadeRow ((D.N-1)+2) := fun u => compensatingOnlyRow D ζ color u
  let i := probeSite D color
  let f := sourceProbeFeature D color
  let S := fun u r => sourceFutureSquare (R u) g a r x f
  let ν := freeMeasure D
  let τ := ν.restrict (Ioi a)
  have hr (u : Level) := compensatingOnlyRow_admissible physicalTrialRowsV4 hd ζ color (u : ℝ)
  have he := extendedMean_continuous_of_incidentVariance D
    (trialClockData_of_frozen trialVarianceTransportV4 D K tag hd.2.2) hα
  have hc := continuous_compensatingOnlyRowClock D ζ color ((physicalTrialRowsV4 D K tag hd.2.1 hd.2.2).1 ζ) he
  have hU := continuous_clockPotential_axis finite D K tag hd hα ζ color g
  have hS (b : Level) (hab : a ≤ b) : Tendsto (fun j => S (ts j) b) atTop (𝓝 (S t b)) := by
    let Y := fun j w => edgeField (R (ts j)) a x w b
    let F := fun j w => (sourceConditionalMean (R (ts j)) g b (Y j w) f)^2
    let G := fun w => (sourceConditionalMean (R t) g b (edgeField (R t) a x w b) f)^2
    have hM j : Measurable (F j) := ((measurable_nativeProbeMean (R (ts j)) (hr _) g i).comp
      (measurable_const.prodMk ((measurable_edgeField_fixed (R (ts j)) a b).comp
        (measurable_const.prodMk measurable_id)))).pow_const 2
    have hB j w : |F j w| ≤ 1 := by
      change |(sourceConditionalMean (R (ts j)) g b (Y j w) f)^2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr (nativeProbeMean_abs_le_one (R (ts j)) (hr _) g i b (Y j w))
    have hF w : Tendsto (fun j => F j w) atTop (𝓝 (G w)) := by
      have hY := (continuous_moving_edgeField R hc a w).tendsto ((t,x),b) |>.comp
        ((ht.prodMk_nhds (tendsto_const_nhds (x := x))).prodMk_nhds tendsto_const_nhds)
      exact (tendsto_moving_probeMean R hr hc g hU ht (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => rfl) b hY i).pow 2
    exact tendsto_moving_edgeIntegral R hr hc g hU ht (fun _ => rfl) (fun _ => rfl) hab
      tendsto_const_nhds F G hM hB hF
  have hI (v : Level → ℝ) (hv : Continuous v) (hb : ∀ r, |v r| ≤ 1) :
      Tendsto (fun j => ∫ r, v r * S (ts j) r ∂τ) atTop (𝓝 (∫ r, v r * S t r ∂τ)) := by
    have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · refine .of_forall fun j => ?_
      have hm : Measurable (fun r => v r * S (ts j) (max a r)) :=
        hv.measurable.mul (measurable_clipped_probeFutureSquare (R (ts j)) (hr _) g i a x)
      apply hm.aestronglyMeasurable.congr
      exact (ae_restrict_mem measurableSet_Ioi).mono fun r h => by
        change v r * S (ts j) (max a r) = v r * S (ts j) r
        rw [max_eq_right (show a ≤ r from h.le)]
    · refine .of_forall fun j => (ae_restrict_mem measurableSet_Ioi).mono fun r h => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hS' : |S (ts j) r| ≤ 1 := abs_probeFutureSquare_le_one (R (ts j)) (hr _) g i a r h.le x
      simpa only [mul_one] using mul_le_mul (hb r) hS' (abs_nonneg _) zero_le_one
    · exact integrable_const _
    · exact (ae_restrict_mem measurableSet_Ioi).mono fun r h => (hS r h.le).const_mul _
  have hi := hI (fun _ => 1) continuous_const (by simp)
  simp only [one_mul] at hi
  have hj := hI (extendedMean D) he (extendedMean_abs_le_one D)
  have h₀ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact ((h₀.sub ((h₀.sub hi).const_mul (extendedMean D a))).sub hj).const_mul (-incidentVariance D / 2)

theorem compensatingClockPotentialHeatV4_of_finite (finite : CompensatingClockFiniteEntryHeatV4) :
    CompensatingClockPotentialHeatV3Statement :=
  compensatingClockPotentialHeatV4_of_entry finite (compensatingClockEntryScoreContinuityV4_of_finite finite)

end SKUpper.Marked
