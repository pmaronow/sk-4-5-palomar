module
public import SKUpper.MarkedAdapters.AddressedRecordBasisJetsAtV5
public import SKUpper.Route.Marked.IncidentRecordScore
public import SKUpper.MarkedAdapters.NativeIncidentRankIntegrabilityV5
public import SKUpper.Route.Marked.ConditionalFeatureMaps
public import SKUpper.MarkedAdapters.IncidentSelectedEdgeSumV4
public import SKUpper.MarkedAdapters.RankedRecordScoreV5
public import SKUpper.MarkedAdapters.NativeConditionalFeatureBorelV4
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter QuantitativePaper FourPapersCommon
open scoped BigOperators Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.IncidentSpatial
open SKUpper.Marked.FiveScore
open private measurable_sourceAddressField from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

theorem physicalIncidentRecordScore (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z₀ : RowRecord ((D.N-1)+2) k H) :
    let S := incidentOnlyRow D ζ color 1
    let R := incidentOnlyRow D ζ color t
    let L := completeContinuationLogV4 S H.original.level H.original.tree 0
    let p := incidentMask D color
    let z := gaussianSelectedScale p t (WithLp.toLp 2 z₀.1)
    selectedLogTraceV4 p L z z₀.2 = (incidentVariance D / (D.N-1 : ℕ)) *
      ∑ i : Fin (D.N-1), (D.s + rankedSourceEvaluation D H.skeleton (recordIncidentSlotsV5 D R color i H z₀)) := by
  intro S R L p z
  let g := WithLp.toLp 2 z₀.1
  let ν := addressMeasure D H.skeleton
  let x := fun a => sourceAddressField R H a z₀
  have hR : AdmissibleRow R := PartialVarianceDirection.incident.admissible D K tag domain ζ color t
  have hS : AdmissibleRow S := PartialVarianceDirection.incident.admissible D K tag domain ζ color 1
  have hx : Measurable x := (measurable_sourceAddressField (fun j => (hR.2.2.2 j).2.1.measurable) H).comp
    (measurable_id.prodMk measurable_const)
  let traceE := fun e : Edge ((D.N-1)+2) =>
    let b := EuclideanSpace.basisFun _ ℝ e
    (fderiv ℝ (fun u => L u z₀.2) z b)^2 + fderiv ℝ (fderiv ℝ (fun u => L u z₀.2)) z b b
  change (∑ e, if incidentMask D color e then traceE e else 0) = _
  rw [incidentSelected_sum_eqV4 D color traceE,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let F := sourceIncidentFeature D color i
  let f := fun l => F (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels l) z₀.2)
  let mean := fun a => sourceConditionalMean R z₀.1 a.2 (x a) F
  let J := fun a r => sourceFutureSquare R z₀.1 a.2 r (x a) F
  let e := sourceEdge D color i
  let b := EuclideanSpace.basisFun _ ℝ e
  let c := Real.sqrt (S.bondVar e)
  let Q := fun a => 1-cdf D a.2*(mean a)^2 - ∫ r in Ioi a.2, J a r ∂freeMeasure D
  have hF (σ) : ‖F σ‖ ≤ 1 := by simp [F, sourceIncidentFeature, Real.norm_eq_abs]
  have hf l : (f l)^2 = 1 := by simp [f,F,sourceIncidentFeature,mul_pow]
  have hm : Measurable mean := SKUpper.Route.MarkedHeat.measurable_conditionalMean_at R hR F
    (fun _ => z₀.1) Prod.snd x measurable_const measurable_snd hx
  have hJ : Measurable (Function.uncurry J) := SKUpper.Route.MarkedHeat.measurable_futureSquare_at R hR F
    (fun _ => z₀.1) (fun u : TreeAddress H.vertices × Level => u.1.2) Prod.snd (x ∘ Prod.fst)
    measurable_const measurable_fst.snd measurable_snd (hx.comp measurable_fst)
  have hsplit := rankedRecord_curvatureV5 D H.skeleton hk f hf mean J hm
    (fun a => norm_sourceConditionalMean_le_oneV4 R hR F hF _ _ _) hJ
    (fun a r hr => norm_sourceFutureSquare_le_oneV4 R hR F hF _ hr.le _)
  obtain ⟨h₁,h₂⟩ := completeContinuationLog_basisJetsAtV5 D K tag domain ζ color t ht i H z₀.2 g
  change fderiv ℝ (fun u => L u z₀.2) z b = c*((∑ l, f l)- ∫ a, mean a ∂ν) at h₁
  change fderiv ℝ (fderiv ℝ (fun u => L u z₀.2)) z b b = -c^2*(∫ a, Q a ∂ν) at h₂
  have hvar : c^2 = incidentVariance D / (D.N-1 : ℕ) :=
    (Real.sq_sqrt (hS.2.2.1 e)).trans (incidentSelected_fullVarianceV4 D ζ color i)
  have hp : rankedRecordSlotsV5 D H.skeleton f mean J = recordIncidentSlotsV5 D R color i H z₀ := rfl
  rw [hp] at hsplit
  change (fderiv ℝ (fun u => L u z₀.2) z b)^2 +
    fderiv ℝ (fderiv ℝ (fun u => L u z₀.2)) z b b = _
  rw [h₁,h₂,←hvar,←hsplit]
  ring

end SKUpper.Marked.IncidentSpatial
