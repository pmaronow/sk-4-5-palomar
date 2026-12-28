module
public import SKUpper.Route.Marked.FiniteContactMeasures
public import SKUpper.MarkedAdapters.FiniteIncidentAtomHeatV5
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
public import SKUpper.MarkedAdapters.IncidentNativeDirectionalJetsV4
public import SKUpper.MarkedAdapters.ColumnBondConditionalJetsV4
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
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
open SKUpper.Marked.FiveScore
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private rowEnergy_on_bond_line rowPotential_eq_of_terminalEnergy row_at_entered_parameter
  incident_energy_scale from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private bondLineSharpV4 rowEnergy_incident_shift from SKUpper.MarkedAdapters.IncidentShiftAnalysis

theorem finiteSelectedEnergyLine (D : Trial) (ζ : SourceParameters) (color : Fin 2) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Fin (D.N-1))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) (t : ℝ) :
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color v) j
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) v g
    rowEnergy S (WithLp.ofLp (z+t • EuclideanSpace.basisFun _ ℝ e)) =
      rowEnergy (rowBondPerturbation R e (Real.sqrt (S.bondVar e)*t)) (WithLp.ofLp g) := by
  intro S R e z
  rw [rowEnergy_on_bond_line]
  funext x σ
  simp only [e,rowEnergy_incident_shift]
  have h := incident_energy_scale D ζ color hv g x σ
  rw [show rowEnergy S (WithLp.ofLp z) x σ = rowEnergy R (WithLp.ofLp g) x σ from h.symm]

theorem finiteSelectedPotentialJets (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (i : Fin (D.N-1))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) (a : Level) (x : Fin ((D.N-1)+2) → ℝ) :
    let S := M.row (incidentOnlyRow D ζ color 1) j
    let R := M.row (incidentOnlyRow D ζ color v) j
    let e := sourceEdge D color i
    let z := gaussianSelectedScale (incidentMask D color) v g
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let U := fun w : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => rowPotential S (WithLp.ofLp w) a x
    let F := sourceIncidentFeature D color i
    let m := sourceConditionalMean R (WithLp.ofLp g) a x F
    fderiv ℝ U z b = c*m ∧
      fderiv ℝ (fderiv ℝ U) z b b = c^2*(1-cdf (roundedTrialV5 D M j) a*m^2-
        ∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure (roundedTrialV5 D M j)) := by
  intro S R e z b c U F m
  let V := fun u => rowPotential (rowBondPerturbation R e u) (WithLp.ofLp g) a x
  let J := 1-cdf (roundedTrialV5 D M j) a*m^2-∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure (roundedTrialV5 D M j)
  have hR : AdmissibleRow R := admissible_rounded _ (PartialVarianceDirection.incident.admissible D K tag domain ζ color v) M j
  obtain ⟨_,_,hS⟩ := rowPotential_disorderJetsV4 S (fun i => (hR.2.2.2 i).2.1)
  have he : rowBondPerturbation R e 0 = R := by simp [rowBondPerturbation]
  have h₁ := bondShift_meanV4 (roundedTrialV5 D M j) e R hR rfl rfl (WithLp.ofLp g) a x 0
  have h₂ : HasDerivAt (deriv V) J 0 := by
    rcases a.property.2.lt_or_eq with ha | ha
    · have hh := bondShift_hessianV4 (roundedTrialV5 D M j) e R hR rfl rfl (WithLp.ofLp g) a ha x 0
      rw [he] at hh
      exact hh
    · have hea : a = 1 := Subtype.ext ha
      have htop : cdf (roundedTrialV5 D M j) a = 1 := Paper.parisiCDF_eq_one_of_one_le _ (by rw [hea]; exact le_rfl)
      have htop' : Paper.parisiCDF R.μ a = 1 := htop
      have hempty : Ioi a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r h => not_lt_of_ge (hea ▸ r.property.2) h
      obtain ⟨hU',_,lo,hi⟩ := bondLineSharpV4 e R (fun j => (hR.2.2.2 j).2.1) (WithLp.ofLp g) a x 0
      rw [htop',one_mul] at lo
      have hh := (hU'.differentiable_deriv_two 0).hasDerivAt
      rw [le_antisymm hi lo,h₁.deriv,he] at hh
      change HasDerivAt (deriv V) (1-m^2) 0 at hh
      change HasDerivAt (deriv V) (1-cdf (roundedTrialV5 D M j) a*m^2- ∫ r in Ioi a, sourceFutureSquare R (WithLp.ofLp g) a r x F ∂freeMeasure (roundedTrialV5 D M j)) 0
      rw [hempty,setIntegral_empty,sub_zero,htop,one_mul]
      exact hh
  rw [he] at h₁
  change HasDerivAt V m 0 at h₁
  change HasDerivAt (deriv V) J 0 at h₂
  have eq : (fun t : ℝ => U (z+t • b)) = fun t => V (c*t) := by
    funext t
    exact congrFun (congrFun (rowPotential_eq_of_terminalEnergy (R := S) (S := rowBondPerturbation R e (c*t)) rfl rfl
      (finiteSelectedEnergyLine D ζ color v hv i M j g t)) a) x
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
