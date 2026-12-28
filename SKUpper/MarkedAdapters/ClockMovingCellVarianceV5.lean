module
public import SKUpper.MarkedAdapters.ClockPositiveCellHeatV5
public import SKUpper.MarkedAdapters.ClockFiniteReceivingNumeratorV5
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
public import SKUpper.MarkedAdapters.FiniteClockCutCovarianceV5
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FRSB FourPapersCommon QuantitativePaper FiniteTerminalGenealogy FiniteCascadeGenealogy

namespace SKUpper.Marked.ClockRetained

open private clockRow_clock_derivative clockRow_clock_sub from SKUpper.MarkedAdapters.ClockVarianceCovariance

def clockCellVarianceV5 (D : Trial) (ζ : SourceParameters) (color : Fin 2) (a b : Level) (t : ℝ) : ℝ :=
  (compensatingOnlyRow D ζ color t).clock (probeSite D color) b -
    (compensatingOnlyRow D ζ color t).clock (probeSite D color) a

theorem finiteClockFieldCovariance_affineV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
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
    PartialVarianceDirection.clock.admissible D K tag domain ζ color x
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

theorem clockCellVariance_hasDerivWithinAtV5 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (clockCellVarianceV5 D ζ color a b)
      (-(incidentVariance D) * (extendedMean D b-extendedMean D a)) (Icc 0 1) u := by
  have h := (clockRow_clock_derivative D ζ color (probeSite D color) b hu).sub
    (clockRow_clock_derivative D ζ color (probeSite D color) a hu)
  apply h.congr_deriv
  simp only [ite_true]
  ring

private theorem clockCellVariance_nonnegV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    {a b : Level} (hab : a ≤ b) (t : ℝ) : 0 ≤ clockCellVarianceV5 D ζ color a b t :=
  sub_nonneg.mpr (((PartialVarianceDirection.clock.admissible D K tag domain ζ color t).2.2.2
    (probeSite D color)).2.1 hab)

theorem nativeClockPrefixTilt_onCellV5 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (g : Couplings ((D.N-1)+2))
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin ((D.N-1)+2) → ℝ) (c : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let a := q (d+1)
    let b := q d
    let v := clockCellVarianceV5 D ζ color a b
    let y := fun t => rowFieldPerturbation x (probeSite D color) t
    let W := fun t => Real.exp (c * rowPotential R g b (y t))
    let P := fun t => W t * c * clockPrefixPairChargeV5 D color R g q d c (y t)
    HasDerivWithinAt (fun t => gaussianHeatFlow W (v t) 0)
      (-(incidentVariance D / 2) * (extendedMean D b-extendedMean D a) * gaussianHeatFlow P (v u) 0)
      (Icc 0 1) u := by
  intro a b v y W P
  have hV (t : ℝ) : 0 ≤ v t := clockCellVariance_nonnegV5 D K tag domain ζ color (hq (Nat.le_succ d)) t
  have h := nativeClockPrefixTilt_varianceV5 D color R hr g q h0 hq d hMass x c (v u) (hV u)
  apply (h.comp u (clockCellVariance_hasDerivWithinAtV5 D ζ color a b hu) (fun t _ => hV t)).congr_deriv
  change (1/2:ℝ) * gaussianHeatFlow P (v u) 0 * _ = _
  ring

theorem finiteReceivingClockNumerator_onCellV5 (D : Trial) (K₀ : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K₀ tag) (ζ : SourceParameters) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    {a b : Level} (hab : a ≤ b) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    let v := clockCellVarianceV5 D ζ color a b
    let V := rowEnergy R 0 0
    let K := WithLp.toLp 2 (sourceProbeFeature D color)
    let p := fun j => Paper.parisiCDF R.μ (G.level (j+1))
    let L := fun j => rowGaussianInput R (G.level (j+1)) (G.level j)
    let B := rowBondGaussianInput R
    let F := fun z => finiteProfileLabeledTestV4 D G P (spins G.tree z.2)
    HasDerivWithinAt (fun t => finiteReceivingClockNumeratorV5 D color R G P (v t))
      (-(incidentVariance D / 2) * (extendedMean D b-extendedMean D a) *
        gaussianHeatFlow (finiteCascadeTreeFeatureNumeratorSecond V K p L R.s G.tree B 0 F) (v u) 0)
      (Icc 0 1) u := by
  intro v V K p L B F
  have hV (t : ℝ) : 0 ≤ v t := clockCellVariance_nonnegV5 D K₀ tag domain ζ color hab t
  have h := finiteReceivingClockNumerator_varianceV5 D color R hr G P (v u) (hV u)
  apply (h.comp u (clockCellVariance_hasDerivWithinAtV5 D ζ color a b hu) (fun t _ => hV t)).congr_deriv
  change (1/2:ℝ) * gaussianHeatFlow (finiteCascadeTreeFeatureNumeratorSecond V K p L R.s G.tree B 0 F) (v u) 0 * _ = _
  ring

end SKUpper.Marked.ClockRetained
