module
public import SKUpper.MarkedAdapters.IncidentLogSpatialJetsV4
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory Filter FourPapersCommon QuantitativePaper
open scoped Classical Topology
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.IncidentSpatial
open private rowEnergy_on_bond_line rowPotential_eq_of_terminalEnergy row_at_entered_parameter
  incident_energy_scale from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private rowEnergy_incident_shift from SKUpper.MarkedAdapters.IncidentShiftAnalysis

theorem directionalJets_onLineV4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : E → ℝ) (hU : ContDiff ℝ 2 U) (z v : E) :
    let f := fun t : ℝ => U (z+t • v)
    deriv f 0 = fderiv ℝ U z v ∧
      deriv (deriv f) 0 = fderiv ℝ (fderiv ℝ U) z v v := by
  intro f
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => z+s • v) v t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
  have df : deriv f = fun t => fderiv ℝ U (z+t • v) v := by
    funext t
    exact (((hU.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t (hl t)).deriv
  have hG : Differentiable ℝ (fderiv ℝ U) := (hU.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have h := (((hG _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const 0 v)).deriv
  rw [df]
  simpa using And.intro (rfl : fderiv ℝ U z v = _) h

theorem selectedEnergy_lineV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2) (i : Fin (D.N-1))
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) (t : ℝ) :
    let S := incidentOnlyRow D ζ color 1
    let R := twoProbeRow D ζ
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) (ζ color : ℝ) g
    rowEnergy S (WithLp.ofLp (z+t • EuclideanSpace.basisFun _ ℝ e)) =
      rowEnergy (rowBondPerturbation R e (Real.sqrt (S.bondVar e)*t)) (WithLp.ofLp g) := by
  intro S R e z
  rw [rowEnergy_on_bond_line]
  funext x σ
  simp only [e,rowEnergy_incident_shift]
  have h := incident_energy_scale D ζ color (ζ color).property g x σ
  rw [row_at_entered_parameter] at h
  rw [show rowEnergy S (WithLp.ofLp z) x σ = rowEnergy R (WithLp.ofLp g) x σ from h.symm]

theorem selectedPotential_basisJetsV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (i : Fin (D.N-1))
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) :
    let S := incidentOnlyRow D ζ color 1
    let R := twoProbeRow D ζ
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) (ζ color : ℝ) g
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let U := fun w : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => rowPotential S (WithLp.ofLp w) a x
    let F := sourceIncidentFeature D color i
    let m := sourceConditionalMean R (WithLp.ofLp g) a x F
    fderiv ℝ U z b = c*m ∧
      fderiv ℝ (fderiv ℝ U) z b b = c^2*(1-cdf D a*m^2-
        ∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure D) := by
  intro S R e z b c U F m
  let V := fun u => rowPotential (rowBondPerturbation R e u) (WithLp.ofLp g) a x
  let J := 1-cdf D a*m^2-∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure D
  have hR := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 ζ
  obtain ⟨_,_,hS⟩ := rowPotential_disorderJetsV4 S (fun i => (hR.2.2.2 i).2.1)
  obtain ⟨h₁,h₂⟩ := incidentBondPotentialV4 D K tag domain ζ color i (WithLp.ofLp g) a x
  change HasDerivAt V m 0 at h₁
  change HasDerivAt (deriv V) J 0 at h₂
  have eq : (fun t : ℝ => U (z+t • b)) = fun t => V (c*t) := by
    funext t
    exact congrFun (congrFun (rowPotential_eq_of_terminalEnergy (R := S) (S := rowBondPerturbation R e (c*t)) rfl rfl
      (selectedEnergy_lineV4 D ζ color i g t)) a) x
  have along := directionalJets_onLineV4 U (hS a x).1 z b
  dsimp only at along
  rw [eq] at along
  have eq' : deriv (fun t => V (c*t)) = fun t => c*deriv V (c*t) := funext (deriv_comp_mul_left _ _)
  have hh : HasDerivAt (fun t => deriv V (c*t)) (J*c) 0 := by
    have hh₀ : HasDerivAt (deriv V) J (c*0) := by simpa only [mul_zero] using h₂
    have hlin : HasDerivAt (fun t : ℝ => c*t) c 0 := by simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul c
    exact hh₀.comp 0 hlin
  rw [eq'] at along
  obtain ⟨d₁,d₂⟩ := along
  change c*deriv V (c*0) = _ at d₁
  rw [mul_zero,h₁.deriv] at d₁
  exact ⟨d₁.symm,d₂.symm.trans (((hh.const_mul c).deriv).trans (by change c*(J*c)=c^2*J; ring))⟩

end SKUpper.Marked.IncidentSpatial
