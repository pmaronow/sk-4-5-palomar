module
public import SKUpper.MarkedAdapters.CompensatingClockFutureScores
public import SKUpper.MarkedAdapters.CompensatingProbePotentialV4
public import SKUpper.MarkedAdapters.InteriorSlopeLimit
import SKUpper.Marked.ComparisonJetPair
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.MarkedAdapters.CompensatingClockFutureScores
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open Filter MeasureTheory Set QuantitativePaper
open scoped Topology

namespace SKUpper.Marked

open private admissible_rounded tendsto_rowPotential_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private abs_probeFutureSquare_le_one from SKUpper.MarkedAdapters.CompensatingClockFutureScores

attribute [local irreducible] rowPotential gridPotential

def compensatingClockEntryScore (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (color : Fin 2) (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) : ℝ :=
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let S := fun r => sourceFutureSquare R g a r x (sourceProbeFeature D color)
  let I := ∫ r in Ioi a, S r ∂ν
  let J := ∫ r in Ioi a, extendedMean D r * S r ∂ν
  let α := -incidentVariance D / 2
  α * (1 - extendedMean D a * (1 - I) - J)

def compensatingEntryMesh (a : Level) : RetainedMesh ({a} : Set Level) :=
  upperMesh _ (Set.finite_singleton a)

def CompensatingClockFiniteEntryHeatV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N-1)+2)) (a : Level)
      (x : Fin ((D.N-1)+2) → ℝ), 0 < incidentVariance D →
    ∀ j, let R := fun u => (compensatingEntryMesh a).row (compensatingOnlyRow D ζ color u) j
      let F := fun u => rowPotential (R u) g a x
      ContinuousOn F (Icc 0 1) ∧ ∀ u ∈ Ioo 0 1,
        HasDerivAt F (compensatingClockEntryScore D (R u) color g a x) u

def CompensatingClockEntryScoreContinuityV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N-1)+2)) (a : Level)
      (x : Fin ((D.N-1)+2) → ℝ), 0 < incidentVariance D →
    ContinuousOn (fun u => compensatingClockEntryScore D (compensatingOnlyRow D ζ color u) color g a x) (Icc 0 1)

theorem compensatingOnlyRow_admissible (rows : TrialRowsAdmissibleStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hd : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (u : ℝ) : AdmissibleRow (compensatingOnlyRow D ζ color u) := by
  have h := (rows D K tag hd.2.1 hd.2.2).1
  exact ⟨(h ζ).1, (h ζ).2.1, (h ζ).2.2.1, (h (sourceAxis ζ color u)).2.2.2⟩

private theorem compensatingEntryMesh_retain (a : Level) (j : ℕ) : (compensatingEntryMesh a).round j a = a :=
  (compensatingEntryMesh a).retain j a (Set.mem_singleton a)

private theorem extendedMean_continuous_of_incidentVariance (D : Trial) (hc : ClockData D)
    (ha : 0 < incidentVariance D) : Continuous (extendedMean D) := by
  obtain ⟨L, hL⟩ := hc.2.2.1
  have hv : Continuous (fun r : Level => (varianceMap D r : ℝ)) := continuous_subtype_val.comp hL.continuous
  have he : extendedMean D = fun r =>
      (scalarSpeed D * (varianceMap D r : ℝ) - fieldSpeed D.β D.ρ * (r : ℝ)) / incidentVariance D := by
    funext r
    apply (eq_div_iff ha.ne').mpr
    have h := hc.2.2.2 r
    linarith only [h]
  rw [he]
  exact ((continuous_const.mul hv).sub (continuous_const.mul continuous_subtype_val)).div_const _

private theorem extendedMean_abs_le_one (D : Trial) (q : Level) : |extendedMean D q| ≤ 1 :=
  abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (extendedMean_mem_unit D q).1, (extendedMean_mem_unit D q).2⟩

private theorem weightedProbeFutureIntegral_abs_le_one (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (color : Fin 2) (g : Couplings ((D.N-1)+2)) (a : Level)
    (x : Fin ((D.N-1)+2) → ℝ) (v : Level → ℝ) (hv : ∀ q, |v q| ≤ 1) :
    |∫ r in Ioi a, v r * sourceFutureSquare R g a r x (sourceProbeFeature D color)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s| ≤ 1 := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let f := fun q => v q * sourceFutureSquare R g a q x (sourceProbeFeature D color)
  have hmass : (ν.restrict (Ioi a)).real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    apply (measureReal_mono (subset_univ _)).trans
    rw [Measure.real, show ν univ = ENNReal.ofReal (1 - R.s) from QuantitativeFollowup.parisiFreeMeasure_univ _ _,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr.1.2.le)]
    linarith only [hr.1.1]
  have hb : ∀ᵐ q ∂ν.restrict (Ioi a), ‖f q‖ ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      rw [Real.norm_eq_abs, show f q = _ from rfl, abs_mul]
      have hsq : |sourceFutureSquare R g a q x (sourceProbeFeature D color)| ≤ 1 :=
        abs_probeFutureSquare_le_one R hr g (probeSite D color) a q hq.le x
      simpa only [mul_one] using mul_le_mul (hv q) hsq (abs_nonneg _) zero_le_one
  have hi : |∫ q, f q ∂ν.restrict (Ioi a)| ≤ (ν.restrict (Ioi a)).real univ := by
    simpa only [Real.norm_eq_abs, one_mul] using norm_integral_le_of_norm_le_const hb
  exact hi.trans hmass

private theorem compensatingClockEntryScore_norm_le (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (color : Fin 2) (g : Couplings ((D.N-1)+2)) (a : Level)
    (x : Fin ((D.N-1)+2) → ℝ) :
    ‖compensatingClockEntryScore D R color g a x‖ ≤ |-incidentVariance D / 2| * 4 := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let S := fun r => sourceFutureSquare R g a r x (sourceProbeFeature D color)
  let I := ∫ r in Ioi a, S r ∂ν
  let J := ∫ r in Ioi a, extendedMean D r * S r ∂ν
  let e := extendedMean D a
  change ‖-incidentVariance D / 2 * (1 - e * (1-I) - J)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi : |I| ≤ 1 := by
    simpa only [I, S, ν, one_mul] using weightedProbeFutureIntegral_abs_le_one D R hr color g a x
      (fun _ => 1) (by simp)
  have hj : |J| ≤ 1 := weightedProbeFutureIntegral_abs_le_one D R hr color g a x (extendedMean D)
    (extendedMean_abs_le_one D)
  have he : |e| ≤ 1 := extendedMean_abs_le_one D a
  have h₁ : |1 - I| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [hi])
  have h₂ : |e * (1-I)| ≤ 2 := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul he h₁ (abs_nonneg _) zero_le_one
  have h₃ : |1 - e * (1-I)| ≤ 3 := (abs_sub _ _).trans (by rw [abs_one]; linarith only [h₂])
  exact (abs_sub _ _).trans (by linarith only [h₃, hj])

private theorem tendsto_compensatingClockEntryScore_rounded (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hr : AdmissibleRow R) (he : Continuous (extendedMean D)) (color : Fin 2)
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) :
    Tendsto (fun j => compensatingClockEntryScore D ((compensatingEntryMesh a).row R j) color g a x)
      atTop (𝓝 (compensatingClockEntryScore D R color g a x)) := by
  let M := compensatingEntryMesh a
  let i := probeSite D color
  have hi := tendsto_rounded_probeFutureScore R hr M g i a x (fun _ => 1) continuous_const (by simp)
  have hj := tendsto_rounded_probeFutureScore R hr M g i a x (extendedMean D) he (extendedMean_abs_le_one D)
  simp only [M, compensatingEntryMesh_retain, one_mul] at hi hj
  have h₀ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact ((h₀.sub ((h₀.sub hi).const_mul (extendedMean D a))).sub hj).const_mul (-incidentVariance D / 2)

private theorem compensatingOnlyRow_base (D : Trial) (ζ : SourceParameters) (color : Fin 2) :
    compensatingOnlyRow D ζ color (ζ color : ℝ) = twoProbeRow D ζ := by
  have he : sourceAxis ζ color (ζ color : ℝ) = ζ := by
    unfold sourceAxis sourceParameter
    rw [projIcc_of_mem _ (ζ color).property, Function.update_eq_self]
  unfold compensatingOnlyRow
  rw [he]

private theorem compensatingOnlyRow_zero_incidentVariance (D : Trial) (h : incidentVariance D = 0)
    (ζ : SourceParameters) (color : Fin 2) (u : ℝ) : compensatingOnlyRow D ζ color u = twoProbeRow D ζ := by
  have he : (twoProbeRow D (sourceAxis ζ color u)).clock = (twoProbeRow D ζ).clock := by
    funext j q
    simp [twoProbeRow, h]
  unfold compensatingOnlyRow
  rw [he]

theorem compensatingClockPotentialHeatV4_of_entry (finite : CompensatingClockFiniteEntryHeatV4)
    (cont : CompensatingClockEntryScoreContinuityV4) : CompensatingClockPotentialHeatV3Statement := by
  intro D K tag domain ζ color g a x
  rcases (incidentVariance_nonneg D).eq_or_lt with hα | hα
  · have he : (fun u => rowPotential (compensatingOnlyRow D ζ color u) g a x) =
        fun _ => rowPotential (twoProbeRow D ζ) g a x := by
      funext u
      rw [compensatingOnlyRow_zero_incidentVariance D hα.symm ζ color u]
    dsimp only
    rw [he, ← hα]
    simp only [neg_zero, zero_div, zero_mul]
    exact (hasDerivAt_const _ _).hasDerivWithinAt
  let R := compensatingOnlyRow D ζ color
  let M := compensatingEntryMesh a
  let F := fun u => rowPotential (R u) g a x
  let L := fun u => compensatingClockEntryScore D (R u) color g a x
  let Fj := fun j u => rowPotential (M.row (R u) j) g a x
  let Lj := fun j u => compensatingClockEntryScore D (M.row (R u) j) color g a x
  let B := |-incidentVariance D / 2| * 4
  have hr (u) := compensatingOnlyRow_admissible physicalTrialRowsV4 domain ζ color u
  have he := extendedMean_continuous_of_incidentVariance D
    (trialClockData_of_frozen trialVarianceTransportV4 D K tag domain.2.2) hα
  have hF (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) : Tendsto (fun j => Fj j u) atTop (𝓝 (F u)) := by
    have h := tendsto_rowPotential_rounded (R u) (hr u) M g a (xj := fun _ => x) tendsto_const_nhds
    simpa only [M, compensatingEntryMesh_retain] using h
  have hL (u : ℝ) (_ : u ∈ Ioo (0 : ℝ) 1) : Tendsto (fun j => Lj j u) atTop (𝓝 (L u)) :=
    tendsto_compensatingClockEntryScore_rounded D (R u) (hr u) he color g a x
  have hf j := finite D K tag domain ζ color g a x hα j
  have h := hasDerivWithinAt_of_interior_slope_limits Fj Lj F L B (by positivity)
    (fun j => (hf j).1) (fun j => (hf j).2)
    (fun j u _ => compensatingClockEntryScore_norm_le D (M.row (R u) j)
      (admissible_rounded (R u) (hr u) M j) color g a x)
    hF hL (cont D K tag domain ζ color g a x hα) (ζ color).property
  have hh := (compensatingProbeFeatureHeatV4 D K tag domain ζ color g a x).2.deriv
  apply h.congr_deriv
  dsimp only [L, R, compensatingClockEntryScore]
  rw [compensatingOnlyRow_base D ζ color, hh,
    show QuantitativeFollowup.parisiFreeMeasure (twoProbeRow D ζ).μ (twoProbeRow D ζ).s = freeMeasure D from rfl]
  ring

end SKUpper.Marked
