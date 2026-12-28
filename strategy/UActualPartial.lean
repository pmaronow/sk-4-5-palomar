module
public import UCenterKinematics
public import SKUpper.MarkedAdapters.ClockFiniteSplitNumeratorV5
import all SKUpper.MarkedAdapters.ClockFiniteSplitNumeratorV5
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper SKUpper.Marked SKUpper.Marked.ClockRetained FourPapersCommon
  QuantitativePaper FiniteTerminalGenealogy FiniteCascadeGenealogy
open scoped Classical BigOperators ENNReal

namespace SKSharp
noncomputable section

open private clockRow_clock_sub from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private finiteStateClockRankOne_siteCovariance from SKUpper.MarkedAdapters.CompensatingClockFiniteEntry

theorem actualPartialRows_admissible (c : PartialVarianceDirection) (D : Trial)
    (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :
    AdmissibleRow (c.row D ζ color x) := by
  have hr := (rows_of_clockGeometry D clock).1
  have h := hr ζ
  have hx := hr (sourceAxis ζ color x)
  cases c with
  | incident => exact ⟨h.1,h.2.1,hx.2.2.1,h.2.2.2⟩
  | clock => exact ⟨h.1,h.2.1,h.2.2.1,hx.2.2.2⟩

private theorem actualClockFieldCovariance_affine (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {a b : Level} (hab : a ≤ b) (σ τ : SourceSpin D) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let R := fun x => compensatingOnlyRow D ζ color x
    finiteStateSpectralCovariance (rowGaussianInput (R u) a b) σ τ =
      finiteStateSpectralCovariance (rowGaussianInput (R 1) a b) σ τ +
        (1-u) * (incidentVariance D * (extendedMean D b-extendedMean D a)) *
          sourceProbeFeature D color σ * sourceProbeFeature D color τ := by
  intro R
  classical
  let i := probeSite D color
  have hr (x : ℝ) : AdmissibleRow (R x) :=
    actualPartialRows_admissible .clock D clock ζ color x
  have hOne : (1:ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have h (j : Fin ((D.N-1)+2)) :
      ((R u).clock j b - (R u).clock j a) * Paper.spinSign (σ j) * Paper.spinSign (τ j) =
        ((R 1).clock j b - (R 1).clock j a) * Paper.spinSign (σ j) * Paper.spinSign (τ j) +
        if j = i then (1-u) * (incidentVariance D * (extendedMean D b-extendedMean D a)) *
          Paper.spinSign (σ i) * Paper.spinSign (τ i) else 0 := by
    have hb := clockRow_clock_sub D ζ color hu hOne j b
    have ha := clockRow_clock_sub D ζ color hu hOne j a
    change (R u).clock j b - (R 1).clock j b = _ at hb
    change (R u).clock j a - (R 1).clock j a = _ at ha
    by_cases hj : j = i
    · subst j
      simp only [i,ite_true] at hb ha ⊢
      linear_combination (hb-ha) * (Paper.spinSign (σ i) * Paper.spinSign (τ i))
    · simp only [i,ite_eq_right hj] at hb ha ⊢
      linear_combination (hb-ha) * (Paper.spinSign (σ j) * Paper.spinSign (τ j))
  rw [rowGaussianInput_covariance (R u) (fun j => ((hr u).2.2.2 j).2.1) hab,
    rowGaussianInput_covariance (R 1) (fun j => ((hr 1).2.2.2 j).2.1) hab]
  simp_rw [h,Finset.sum_add_distrib]
  simp [i,sourceProbeFeature]

theorem actualClockTrace_covariance (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {a b : Level} (hab : a ≤ b) (σ τ : SourceSpin D) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    finiteStateSpectralCovariance (rowGaussianInput (compensatingOnlyRow D ζ color x) a b) σ τ =
      finiteStateSpectralCovariance (finiteClockSplitFieldMapV5 D ζ color a b x) σ τ := by
  have hmono := (actualExtendedMean_regular D clock).1
  have hgain : 0 ≤ (1-x)*(incidentVariance D * (extendedMean D b-extendedMean D a)) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg (incidentVariance_nonneg D) (sub_nonneg.mpr (hmono hab)))
  rw [actualClockFieldCovariance_affine D clock ζ color hab σ τ hx]
  dsimp only [finiteClockSplitFieldMapV5]
  rw [finiteStateSpectralCovariance_sumMap,finiteStateClockRankOne_siteCovariance _ _ hgain]
  rfl

theorem actualRoundedClockNumerator_split (D : Trial) (clock : VarianceClockGeometry D) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (G : OriginalTree k)
    (P : SourceTest D k) (support : ∀ i < G.depth, Disjoint (range (M.round j))
      (Ioo (G.level (i+1)) (G.level i))) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let R := M.row (compensatingOnlyRow D ζ color u) j
    let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
    let L := fun i => finiteClockSplitFieldMapV5 D ζ color (G.level (i+1)) (G.level i) u
    rootNormalizer R * rowTestValue D R G P =
      finiteGaussianSpinNumeratorV4 (rowEnergy R 0 0) a L R.s G.tree (rowBondGaussianInput R)
        (finiteProfileLabeledTestV4 D G P) := by
  intro R a L
  have hr := admissible_rounded _ (actualPartialRows_admissible .clock D clock ζ color u) M j
  have hMass (i : ℕ) (hi : i < G.depth) : (R.μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
    roundedProfile_zero_openCellV3 M (compensatingOnlyRow D ζ color u) j _ _ (support i hi)
  rw [rowTestValue_mul_root_eq_finiteGaussianSpinNumeratorV4 D R hr G P hMass]
  apply finiteGaussianSpinNumerator_eq_of_covariance _ _ (fun _ => Paper.parisiCDF_nonneg _ _)
  intro i σ τ
  have hq := G.schedule.1 (Nat.le_succ i)
  have hmono := (actualExtendedMean_regular D clock).1
  have hgain : 0 ≤ (1-u)*(incidentVariance D * (extendedMean D (G.level i)-extendedMean D (G.level (i+1)))) :=
    mul_nonneg (sub_nonneg.mpr hu.2) (mul_nonneg (incidentVariance_nonneg D) (sub_nonneg.mpr (hmono hq)))
  change finiteStateSpectralCovariance
      (rowGaussianInput (compensatingOnlyRow D ζ color u) (G.level (i+1)) (G.level i)) σ τ = _
  rw [actualClockFieldCovariance_affine D clock ζ color hq σ τ hu]
  dsimp only [L,finiteClockSplitFieldMapV5]
  rw [finiteStateSpectralCovariance_sumMap, finiteStateClockRankOne_siteCovariance _ _ hgain]
  all_goals rfl

end
end SKSharp
