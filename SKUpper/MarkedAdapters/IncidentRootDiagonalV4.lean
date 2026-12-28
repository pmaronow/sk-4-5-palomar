module
public import SKUpper.MarkedAdapters.IncidentRootAtomV4
public import SKUpper.MarkedAdapters.IncidentSelectedEdgeSumV4
public import SKUpper.MarkedAdapters.IncidentNativeDirectionalJetsV4
import SKUpper.MarkedAdapters.IncidentRawRecordTransferV4
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import FourPapersCommon.ExponentialDensityHessian
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped ContDiff

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private incident_axis_admissible row_at_entered_parameter from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

theorem norm_incidentFeatureV4 (D : Trial) (color : Fin 2) (i : Fin (D.N-1)) (σ : SourceSpin D) :
    ‖sourceIncidentFeature D color i σ‖ ≤ 1 := by
  have hsign (b : Bool) : ‖Paper.spinSign b‖ = 1 := by cases b <;> norm_num [Paper.spinSign]
  simp only [sourceIncidentFeature,norm_mul,hsign,mul_one,le_rfl]

theorem incidentRootSelected_diagonalV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin (D.N-1)) (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let R := twoProbeRow D ζ
    let S := incidentOnlyRow D ζ color 1
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) (ζ color : ℝ) g
    let b := EuclideanSpace.basisFun _ ℝ e
    let F := sourceIncidentFeature D color i
    fderiv ℝ (fderiv ℝ (rootWeight S)) z b b = rootWeight R g *
      (D.s * (incidentVariance D / (D.N-1 : ℕ)) *
        (1 - ∫ r, sourceFutureSquare R (WithLp.ofLp g) 0 r 0 F ∂freeMeasure D)) := by
  intro R S e z b F
  let U := fun x : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => rowPotential S (WithLp.ofLp x) 0 0
  let V := fun x => D.s * U x
  let c := Real.sqrt (S.bondVar e)
  let m := sourceConditionalMean R (WithLp.ofLp g) 0 0 F
  have rows : ∀ η : SourceParameters, AdmissibleRow (twoProbeRow D η) :=
    (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1
  have hR : AdmissibleRow R := rows ζ
  have hS : AdmissibleRow S := incident_axis_admissible D ζ color rows 1
  obtain ⟨_,_,hU⟩ := rowPotential_disorderJetsV4 S (fun j => (hS.2.2.2 j).2.1)
  have hV : ContDiff ℝ 2 V := contDiff_const.mul (hU 0 0).1
  have hW : rootWeight S = fun x => Real.exp (V x) := rfl
  have dV : fderiv ℝ V = D.s • fderiv ℝ U := fderiv_const_smul_field D.s
  have ddV : fderiv ℝ (fderiv ℝ V) = D.s • fderiv ℝ (fderiv ℝ U) := by
    rw [dV]
    exact fderiv_const_smul_field (f := fderiv ℝ U) D.s
  have hWeight : Real.exp (V z) = rootWeight R g := by
    have h := (incidentSelected_record_and_weight_eqV4 D ζ color (ζ color).property g
      (fun _ => 0) FiniteTerminalGenealogy.leaf 0).1
    rw [row_at_entered_parameter] at h
    exact h
  obtain ⟨hfirst,hsecond⟩ := selectedPotential_basisJetsV4 D K tag domain ζ color i g 0 0
  change fderiv ℝ U z b = c*m at hfirst
  change fderiv ℝ (fderiv ℝ U) z b b = c^2 * (1-cdf D 0*m^2-
    ∫ r in Ioi (0:Level), sourceFutureSquare R (WithLp.ofLp g) 0 r 0 F ∂freeMeasure D) at hsecond
  have hVar : c^2 = incidentVariance D / (D.N-1 : ℕ) := by
    change Real.sqrt (S.bondVar e)^2 = _
    rw [Real.sq_sqrt (hS.2.2.1 e)]
    exact incidentSelected_fullVarianceV4 D ζ color i
  have hCharge := rootCharge_eq_freeSquareV4 D ζ hR (WithLp.ofLp g) F (norm_incidentFeatureV4 D color i)
  change (cdf D 0 - D.s) * m^2 + _ = ∫ r, sourceFutureSquare R (WithLp.ofLp g) 0 r 0 F ∂freeMeasure D at hCharge
  change exponentialDensityHessian (rootWeight S) z b b = _
  rw [hW,exponentialDensityHessian_exp_potential _ hV]
  unfold exponentialDensityHessian
  rw [ddV,dV]
  change Real.exp (V z) * (D.s * fderiv ℝ (fderiv ℝ U) z b b +
    (D.s * fderiv ℝ U z b) * (D.s * fderiv ℝ U z b)) = _
  rw [hWeight,hfirst,hsecond,← hVar,← hCharge]
  ring

end SKUpper.Marked.IncidentSpatial
