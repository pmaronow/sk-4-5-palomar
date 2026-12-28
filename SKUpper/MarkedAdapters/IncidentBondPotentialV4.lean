module
public import SKUpper.MarkedAdapters.IncidentShiftAnalysis
public import SKUpper.MarkedAdapters.NativeEdgeTower
public import SKUpper.MarkedAdapters.IncidentBondHeatV3

public section
noncomputable section
open MeasureTheory Set QuantitativePaper
namespace SKUpper.Marked

theorem incidentShift_mean (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    (g : Couplings ((D.N-1)+2)) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    HasDerivAt (fun t => rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g a x)
      (sourceConditionalMean (rowBondPerturbation R (sourceEdge D color i) u) g a x
        (sourceIncidentFeature D color i)) u := by
  apply IncidentAnalysis.incidentBond_mean_of_prefix D color i R (fun j => (hr.2.2.2 j).2.1) hμ hs
  · exact fun t b h => edgeProb (rowBondPerturbation R _ t) hr g a b x h.le
  · exact fun b q l h => nativeEdge_prefix (rowBondPerturbation R _ u) hr g a q b x l.le h.le

theorem incidentShift_hessian (D : Trial) (color : Fin 2) (i : Fin (D.N-1))
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    (g : Couplings ((D.N-1)+2)) (a : Level) (ha : a < 1) (x : Fin ((D.N-1)+2) → ℝ) (u : ℝ) :
    HasDerivAt (deriv (fun t => rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g a x))
      (1 - cdf D a * (sourceConditionalMean (rowBondPerturbation R (sourceEdge D color i) u) g a x
        (sourceIncidentFeature D color i))^2 - ∫ r in Ioi a,
        sourceFutureSquare (rowBondPerturbation R (sourceEdge D color i) u) g a r x
          (sourceIncidentFeature D color i) ∂freeMeasure D) u := by
  let S := rowBondPerturbation R (sourceEdge D color i) u
  let M := fun r y => sourceConditionalMean S g r y (sourceIncidentFeature D color i)
  let grad := fun (r : Level) (y : Fin ((D.N-1)+2) → ℝ) => deriv
    (fun t => rowPotential (rowBondPerturbation R (sourceEdge D color i) t) g r y) u
  have mono j := (hr.2.2.2 j).2.1
  have hg r y : grad r y = M r y := (incidentShift_mean D color i R hr hμ hs g r y u).deriv
  apply IncidentAnalysis.incidentBond_hessian_of_tower D color i R mono hμ hs g a ha x u
  · exact fun t q y => (incidentShift_mean D color i R hr hμ hs g q y t).deriv
  · exact edgeProb S hr g a 1 x ha.le
  intro q hq φ hφ bound
  have hm : Measurable (M 1) := by
    rw [show M 1 = grad 1 from funext fun y => (hg 1 y).symm]
    exact (IncidentAnalysis.measurable_incidentBond_gradient D color i R mono g u).comp
      (f := fun y => ((1 : Level),y)) (measurable_const.prodMk measurable_id)
  have hb y : |M 1 y| ≤ 1 := by
    rw [← hg]
    exact (IncidentAnalysis.incidentBond_line_bounds D color i R mono g 1 y u).2.1
  have h := nativeEdge_tower S hr g a q 1 x hq.1.le hq.2.le φ (M 1) hφ hm bound hb
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => congrArg (_ * ·) ?_))
  exact (IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral S mono g q
    (edgeField R a x w q) (sourceIncidentFeature D color i)).symm

theorem incidentBondPotentialV4_of_trialRows (rows : TrialRowsAdmissibleStatement) :
    IncidentBondPotentialHeatV3Statement := by
  intro D K tag domain ζ color i g a x
  rcases a.property.2.lt_or_eq with ha | he
  · let R := twoProbeRow D ζ
    have hr := (rows D K tag domain.2.1 domain.2.2).1 ζ
    have heq : rowBondPerturbation R (sourceEdge D color i) 0 = R := by
      simp [rowBondPerturbation]
    have h1 := incidentShift_mean D color i R hr rfl rfl g a x 0
    have h2 := incidentShift_hessian D color i R hr rfl rfl g a ha x 0
    rw [heq] at h1 h2
    exact ⟨h1,h2⟩
  · have eq : a = 1 := Subtype.ext he
    subst a
    exact IncidentAnalysis.incidentBondHeat_terminal D ζ color i g x

end SKUpper.Marked
