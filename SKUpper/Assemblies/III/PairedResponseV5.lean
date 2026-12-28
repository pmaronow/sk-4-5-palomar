module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Statements.III.NonreservedResponseIntegrabilityV3
import all SKUpper.Assemblies.III.NonreservedResponseIntegrabilityV3

@[expose] public section
noncomputable section

open MeasureTheory
open scoped BigOperators Classical

namespace SKUpper

def pairedQuadraticPhaseV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (tied : Bool) (z : Level × Level) : ℝ :=
  protectedReuseOnV2 selection (fun A =>
    protectedQuadraticWith D z.2 (if tied then A.tied.val else A.strict.val)) z.1 z.2

theorem pairedQuadraticDifferenceV2_eq_phases {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (z : Level × Level) :
    pairedQuadraticDifferenceV2 selection z =
      pairedQuadraticPhaseV5 selection true z - pairedQuadraticPhaseV5 selection false z := by
  by_cases hz : 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1
  all_goals simp [pairedQuadraticDifferenceV2, pairedQuadraticPhaseV5, protectedReuseOnV2, hz,
    ProtectedReuseChoiceV2.quadraticDifference]

def pairedSitePhaseV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (tied : Bool) (z : Level × Level) : ℝ :=
  let p := if tied then z.2 else z.1
  multiplierGap D p * clippedCovariance D p z.2 -
    columnResponse D p z.2 - pairedQuadraticPhaseV5 selection tied z - orderedHigher D p z.2

def pairedSiteIntegralV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) (tied : Bool) : ℝ :=
  weightedResponseIntegral D π (pairedSitePhaseV5 selection tied)

def pairedSignedNonreservedSumV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : ℝ :=
  signedColumnDifference D π + (signedHigherIntegral D π true - signedHigherIntegral D π false) +
    (pairedSiteIntegralV5 selection π true - pairedSiteIntegralV5 selection π false) +
    ∑ c ∈ nonreservedClasses, pairedSignedClassIntegralV2 selection c π

def pairedNonreservedCoreAbsoluteSumV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : ℝ :=
  |signedColumnDifference D π| + |signedHigherIntegral D π true| + |signedHigherIntegral D π false| +
    ∑ c ∈ nonreservedClasses, |pairedSignedClassIntegralV2 selection c π|

def pairedNonreservedAbsoluteSumV5 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) : ℝ :=
  pairedNonreservedCoreAbsoluteSumV5 selection π +
    (|pairedSiteIntegralV5 selection π true| + |pairedSiteIntegralV5 selection π false|)

theorem pairedSignedNonreservedSumV5_abs_le {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level)) :
    |pairedSignedNonreservedSumV5 selection π| ≤ pairedNonreservedAbsoluteSumV5 selection π := by
  unfold pairedSignedNonreservedSumV5 pairedNonreservedAbsoluteSumV5 pairedNonreservedCoreAbsoluteSumV5
  have hs := Finset.abs_sum_le_sum_abs (fun c => pairedSignedClassIntegralV2 selection c π)
    nonreservedClasses
  let C := signedColumnDifference D π
  let H₁ := signedHigherIntegral D π true
  let H₀ := signedHigherIntegral D π false
  let S₁ := pairedSiteIntegralV5 selection π true
  let S₀ := pairedSiteIntegralV5 selection π false
  let R := ∑ c ∈ nonreservedClasses, pairedSignedClassIntegralV2 selection c π
  change |C + (H₁-H₀) + (S₁-S₀) + R| ≤ _
  linarith only [hs, abs_add_le (C+(H₁-H₀)+(S₁-S₀)) R, abs_add_le (C+(H₁-H₀)) (S₁-S₀),
    abs_add_le C (H₁-H₀), abs_sub H₁ H₀, abs_sub S₁ S₀]

theorem pairedResponseV5_of_integrable {D : Trial} {X : IndexedTest}
    (selection : ProtectedReuseSelectionV2 D)
    (hrow : ∀ c, Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection c z)
      (orderedTest X))
    (hsite : ∀ b, Integrable (fun z => responseWeight D z * pairedSitePhaseV5 selection b z)
      (orderedTest X))
    (hcolumn : Integrable (fun z => responseWeight D z *
      (columnResponse D z.2 z.2 - columnResponse D z.1 z.2)) (orderedTest X))
    (hhigher : ∀ b, Integrable
      (fun z => responseWeight D z * orderedEvaluation b (orderedHigher D) z) (orderedTest X))
    (hpartition : ∀ᵐ z ∂orderedTest X,
      (∑ c : Fin 13, pairedSignedClassV2 selection c z) = pairedQuadraticDifferenceV2 selection z) :
    recoveryTerm D X = pairedSignedNonreservedSumV5 selection (orderedTest X) +
      pairedSignedClassIntegralV2 selection 3 (orderedTest X) +
      pairedSignedClassIntegralV2 selection 6 (orderedTest X) := by
  let π := orderedTest X
  let w := responseWeight D
  let col := fun z : Level × Level => w z * (columnResponse D z.2 z.2 - columnResponse D z.1 z.2)
  let high := fun b z => w z * orderedEvaluation b (orderedHigher D) z
  let site := fun b z => w z * pairedSitePhaseV5 selection b z
  let row := fun c z => w z * pairedSignedClassV2 selection c z
  have hcol : Integrable col π := hcolumn
  have hhigh : Integrable (fun z => high true z - high false z) π :=
    (hhigher true).sub (hhigher false)
  have hsites : Integrable (fun z => site true z - site false z) π :=
    (hsite true).sub (hsite false)
  have hrows : Integrable (fun z => ∑ c : Fin 13, row c z) π :=
    integrable_finsetSum _ (fun c _ => hrow c)
  calc
    recoveryTerm D X =
        ∫ z, col z + (high true z - high false z) + (site true z - site false z) +
          ∑ c : Fin 13, row c z ∂π := by
      unfold recoveryTerm commonDifference
      apply integral_congr_ae
      filter_upwards [hpartition] with z hz
      simp only [col, high, site, row, orderedEvaluation, Bool.false_eq_true,
        ite_false, ite_true, pairedSitePhaseV5]
      rw [← Finset.mul_sum, hz, pairedQuadraticDifferenceV2_eq_phases]
      change w z * (multiplierGap D z.2 * clippedCovariance D z.2 z.2 -
        multiplierGap D z.1 * clippedCovariance D z.1 z.2) = _
      ring
    _ = pairedSignedNonreservedSumV5 selection π + pairedSignedClassIntegralV2 selection 3 π +
        pairedSignedClassIntegralV2 selection 6 π := by
      have hch : Integrable (fun z => col z + (high true z - high false z)) π := hcol.add hhigh
      have hchs : Integrable (fun z => col z + (high true z - high false z) +
          (site true z - site false z)) π := hch.add hsites
      have hhigh' (b : Bool) : Integrable (high b) π := hhigher b
      have hsite' (b : Bool) : Integrable (site b) π := hsite b
      rw [integral_add hchs hrows, integral_add hch hsites, integral_add hcol hhigh,
        integral_sub (hhigh' true) (hhigh' false), integral_sub (hsite' true) (hsite' false),
        integral_finsetSum _ (f := row) (fun c _ => hrow c)]
      change signedColumnDifference D π + (signedHigherIntegral D π true - signedHigherIntegral D π false) +
        (pairedSiteIntegralV5 selection π true - pairedSiteIntegralV5 selection π false) +
        (∑ c : Fin 13, pairedSignedClassIntegralV2 selection c π) = _
      rw [sum_nonreserved_add_reserved]
      unfold pairedSignedNonreservedSumV5
      ring

theorem pairedClassTwelve_add {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (π : Measure (Level × Level))
    (hcross : ∀ b, Integrable (fun z => responseWeight D z *
      pairedCrossingReuseDifferenceV2 selection z.1 z.2 b) π)
    (hfusion : Integrable (fun z => responseWeight D z *
      pairedFusionReuseDifferenceV2 selection z.1 z.2) π) :
    Integrable (fun z => responseWeight D z * pairedSignedClassV2 selection 11 z) π ∧
      pairedSignedClassIntegralV2 selection 11 π =
        weightedResponseIntegral D π (fun z => pairedCrossingReuseDifferenceV2 selection z.1 z.2 false) +
        weightedResponseIntegral D π (fun z => pairedCrossingReuseDifferenceV2 selection z.1 z.2 true) +
        weightedResponseIntegral D π (fun z => pairedFusionReuseDifferenceV2 selection z.1 z.2) := by
  simp only [pairedSignedClassIntegralV2, weightedResponseIntegral, pairedSignedClassV2_eleven, mul_add]
  exact ⟨((hcross false).add (hcross true)).add hfusion,
    (integral_add ((hcross false).add (hcross true)) hfusion).trans
      (congrArg (fun t => t + ∫ z, responseWeight D z * pairedFusionReuseDifferenceV2 selection z.1 z.2 ∂π)
        (integral_add (hcross false) (hcross true)))⟩

end SKUpper
