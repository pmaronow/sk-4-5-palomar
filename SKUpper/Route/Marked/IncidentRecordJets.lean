module
public import SKUpper.Route.Marked.IncidentAddressJets
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.MarkedAdapters.AddressedRecordBasisJetsV4
public import SKUpper.MarkedAdapters.IncidentWeightedHessianV4
public import SKUpper.MarkedAdapters.IncidentRecordSpatialJetsV4
import all SKUpper.MarkedAdapters.AddressedLikelihoodRowV4
import all SKUpper.MarkedAdapters.IncidentWeightedHessianV4
import all SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Topology BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
namespace SKUpper.Marked.IncidentSpatial
open SKUpper.Marked.FiveScore
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private continuationLogDensity incident_axis_admissible from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private rowEnergy_incident_shift from SKUpper.MarkedAdapters.IncidentShiftAnalysis

open private along_sub_affine from SKUpper.MarkedAdapters.AddressedRecordBasisJetsV4

theorem finiteIncidentRecordJets (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Fin (D.N-1))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    {k : ℕ} (H : HistoryTree k) (y : RowRecords ((D.N-1)+2) H.original.tree)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color v) j
    let G := H.original
    let z := gaussianSelectedScale (incidentMask D color) v g
    let e := sourceEdge D color i
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let ν := addressMeasure (roundedTrialV5 D M j) H.skeleton
    let L := fun u => completeContinuationLogV4 S G.level G.tree 0 u y
    let F := sourceIncidentFeature D color i
    let σ := fun l => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels l) y
    let x := fun a => sourceAddressField R H a (WithLp.ofLp g,y)
    let m := fun a => sourceConditionalMean R (WithLp.ofLp g) a.2 (x a) F
    let J := fun a => 1-cdf (roundedTrialV5 D M j) a.2*(m a)^2-
      ∫ r in Ioi a.2, sourceFutureSquare R (WithLp.ofLp g) a.2 r (x a) F ∂freeMeasure (roundedTrialV5 D M j)
    fderiv ℝ L z b = c*((∑ l, F (σ l)) - ∫ a, m a ∂ν) ∧
      fderiv ℝ (fderiv ℝ L) z b b = -c^2*(∫ a, J a ∂ν) := by
  intro S R G z e b c ν L F σ x m J
  let Q := fun u : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => ∫ a, rowPotential S (WithLp.ofLp u) a.2 (x a) ∂ν
  let field := fun l => fieldAlong S G.level G.tree (G.labels l) 0 y 1
  let E := fun l => rowEnergy R (WithLp.ofLp g) (field l) (σ l)
  have rows := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1
  have adm : AdmissibleRow S := admissible_rounded _ (incident_axis_admissible D ζ color rows 1) M j
  have hc j : Monotone (S.clock j) := (adm.2.2.2 j).2.1
  obtain ⟨C,_,hpot⟩ := rowPotential_disorderJetsV4 S hc
  obtain ⟨_,hcont⟩ := continuationSpatialLogControlV4 _ S adm G.depth G.level G.schedule.1 G.tree
  have hL : ContDiff ℝ 2 L := ((hpot 0 0).1.const_smul S.s).add (hcont 0 y).1
  have hjet := finiteIncidentAddressJets D K tag domain ζ color v hv i M j H y g
  change ContDiff ℝ 2 Q ∧ fderiv ℝ Q z b = c*(∫ a, m a ∂ν) ∧
    fderiv ℝ (fderiv ℝ Q) z b b = c^2*(∫ a, J a ∂ν) at hjet
  have line (t : ℝ) : L (z+t • b) = (∑ l, E l) + t*(c*∑ l, F (σ l)) - Q (z+t • b) := by
    have h := AddressedLikelihood.recursiveLog_eq_addressedV4 (roundedTrialV5 D M j) S hc rfl rfl H (WithLp.ofLp (z+t • b),y)
    change L (z+t • b) = (∑ l, rowEnergy S (WithLp.ofLp (z+t • b)) (field l) (σ l)) -
      ∫ a, rowPotential S (WithLp.ofLp (z+t • b)) a.2
        (sourceAddressField S H a (WithLp.ofLp (z+t • b),y)) ∂ν at h
    rw [h]
    apply congrArg₂ (· - ·)
    · have he (l) : rowEnergy S (WithLp.ofLp (z+t • b)) (field l) (σ l) = E l + (c*t)*F (σ l) := by
        rw [show rowEnergy S (WithLp.ofLp (z+t • b)) =
            rowEnergy (rowBondPerturbation R e (c*t)) (WithLp.ofLp g) from finiteSelectedEnergyLine D ζ color v hv i M j g t]
        exact rowEnergy_incident_shift D color i R _ _ _ _
      simp_rw [he]
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    · apply integral_congr_ae
      exact .of_forall fun a => congrArg (rowPotential S _ a.2)
        (sourceAddressField_of_clock_eqV4 (R := S) (S := R) rfl H a _ _ y)
  obtain ⟨h₁,h₂⟩ := along_sub_affine L Q hL hjet.1 z b _ _ line
  rw [hjet.2.1] at h₁
  rw [hjet.2.2] at h₂
  exact ⟨h₁.trans (by ring),h₂.trans (by ring)⟩

end SKUpper.Marked.IncidentSpatial
