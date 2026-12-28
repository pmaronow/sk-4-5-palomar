module
public import SKUpper.MarkedAdapters.AddressedPotentialBasisJetsV4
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
open private continuationLogDensity incident_axis_admissible from SKUpper.MarkedAdapters.IncidentSpatialHeatV4
open private rowEnergy_incident_shift from SKUpper.MarkedAdapters.IncidentShiftAnalysis

private theorem along_sub_affine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L Q : E → ℝ) (hL : ContDiff ℝ 2 L) (hQ : ContDiff ℝ 2 Q) (z b : E) (v c : ℝ)
    (line : ∀ t : ℝ, L (z+t • b) = v + t*c - Q (z+t • b)) :
    fderiv ℝ L z b = c - fderiv ℝ Q z b ∧
      fderiv ℝ (fderiv ℝ L) z b b = -fderiv ℝ (fderiv ℝ Q) z b b := by
  let q := fun t : ℝ => Q (z+t • b)
  have hq : ContDiff ℝ 2 q := hQ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hL₀ := directionalJets_onLineV4 L hL z b
  have hQ₀ := directionalJets_onLineV4 Q hQ z b
  change deriv q 0 = _ ∧ deriv (deriv q) 0 = _ at hQ₀
  dsimp only at hL₀
  rw [show (fun t : ℝ => L (z+t • b)) = fun t => v+t*c-q t from funext line] at hL₀
  have eq : deriv (fun t : ℝ => v+t*c-q t) = fun t => c-deriv q t := by
    funext t
    have hc : HasDerivAt (fun u : ℝ => v+u*c) c t := by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const c).const_add v
    exact (hc.sub ((hq.differentiable (by norm_num) t).hasDerivAt)).deriv
  rw [eq] at hL₀
  have h₂ := ((hq.differentiable_deriv_two 0).hasDerivAt.const_sub c).deriv
  exact ⟨hL₀.1.symm.trans (congrArg (c-·) hQ₀.1),
    hL₀.2.symm.trans (h₂.trans (congrArg Neg.neg hQ₀.2))⟩

theorem completeContinuationLog_basisJetsV4 (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (ζ : SourceParameters) (color : Fin 2) (i : Fin (D.N-1))
    {k : ℕ} (H : HistoryTree k) (y : RowRecords ((D.N-1)+2) H.original.tree)
    (g : EuclideanSpace ℝ (Edge ((D.N-1)+2))) :
    let S := incidentOnlyRow D ζ color 1
    let R := twoProbeRow D ζ
    let G := H.original
    let z := gaussianSelectedScale (incidentMask D color) (ζ color : ℝ) g
    let e := sourceEdge D color i
    let b := EuclideanSpace.basisFun _ ℝ e
    let c := Real.sqrt (S.bondVar e)
    let ν := addressMeasure D H.skeleton
    let L := fun u => completeContinuationLogV4 S G.level G.tree 0 u y
    let F := sourceIncidentFeature D color i
    let σ := fun l => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels l) y
    let x := fun a => sourceAddressField R H a (WithLp.ofLp g,y)
    let m := fun a => sourceConditionalMean R (WithLp.ofLp g) a.2 (x a) F
    let J := fun a => 1-cdf D a.2*(m a)^2-
      ∫ r in Ioi a.2, sourceFutureSquare R (WithLp.ofLp g) a.2 r (x a) F ∂freeMeasure D
    fderiv ℝ L z b = c*((∑ l, F (σ l)) - ∫ a, m a ∂ν) ∧
      fderiv ℝ (fderiv ℝ L) z b b = -c^2*(∫ a, J a ∂ν) := by
  intro S R G z e b c ν L F σ x m J
  let Q := fun u : EuclideanSpace ℝ (Edge ((D.N-1)+2)) => ∫ a, rowPotential S (WithLp.ofLp u) a.2 (x a) ∂ν
  let v := fun l => fieldAlong S G.level G.tree (G.labels l) 0 y 1
  let E := fun l => rowEnergy R (WithLp.ofLp g) (v l) (σ l)
  have rows := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1
  have adm : AdmissibleRow S := incident_axis_admissible D ζ color rows 1
  have hc j : Monotone (S.clock j) := (adm.2.2.2 j).2.1
  obtain ⟨C,_,hpot⟩ := rowPotential_disorderJetsV4 S hc
  obtain ⟨_,hcont⟩ := continuationSpatialLogControlV4 _ S adm G.depth G.level G.schedule.1 G.tree
  have hL : ContDiff ℝ 2 L := ((hpot 0 0).1.const_smul S.s).add (hcont 0 y).1
  have hjet := addressedPotential_basisJetsV4 D K tag domain ζ color i H y g
  change ContDiff ℝ 2 Q ∧ fderiv ℝ Q z b = c*(∫ a, m a ∂ν) ∧
    fderiv ℝ (fderiv ℝ Q) z b b = c^2*(∫ a, J a ∂ν) at hjet
  have line (t : ℝ) : L (z+t • b) = (∑ l, E l) + t*(c*∑ l, F (σ l)) - Q (z+t • b) := by
    have h := AddressedLikelihood.recursiveLog_eq_addressedV4 D S hc rfl rfl H (WithLp.ofLp (z+t • b),y)
    change L (z+t • b) = (∑ l, rowEnergy S (WithLp.ofLp (z+t • b)) (v l) (σ l)) -
      ∫ a, rowPotential S (WithLp.ofLp (z+t • b)) a.2
        (sourceAddressField S H a (WithLp.ofLp (z+t • b),y)) ∂ν at h
    rw [h]
    apply congrArg₂ (· - ·)
    · have he (l) : rowEnergy S (WithLp.ofLp (z+t • b)) (v l) (σ l) = E l + (c*t)*F (σ l) := by
        rw [show rowEnergy S (WithLp.ofLp (z+t • b)) =
            rowEnergy (rowBondPerturbation R e (c*t)) (WithLp.ofLp g) from selectedEnergy_lineV4 D ζ color i g t]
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
