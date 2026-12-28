module
public import UCapMismatch
public import UCapPower
public import UShortClipRecoverBase
import all UClippedPhysical
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private clippedPhysicalVariance_bounds from UClippedPhysical
open private bandMass from LowBands
open SKSharp.BudgetScale

set_option maxHeartbeats 1500000 in
theorem cappedBand_price (O : Trial) (hρ : hardStart O.N ≤ O.ρ) (i : ℕ)
    (μ : Profile O.s) (ho : Ordinary O)
    (hp : Penalized (atProfile O μ) (trialCenter O))
    (hD : MomentTrial (atProfile O μ)) (hv₁ : bandValue O.s i ≤ 1)
    (hW : capBlockWidth O ≤ bandValue O.s i) :
    let D := atProfile O μ
    let A := O.ρ/hardStart O.N
    let H := capBlockWidth O
    let η := capBandLaw O D i
    let C := 3072*(Real.log (1+D.β^2)+2)+4096+16*8146
    D.ρ*integratedVariance D η ≤
      C*(1+Real.log A)*(pressureBudget D.N*A^(-(1/250:ℝ)))+
        D.ρ*(∫ q, clipTailAt D H q ∂η) := by
  intro D A H η C
  let r := radius O.N
  let δ := H*A^(-(51/100:ℝ))
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let c := 3*v/H
  let I := Fin (capSuffixCount O D i)
  let ν := capSuffixLaw O D i
  let a (j : I) := capAssigned O j.val
  let F := clippedPhysicalVarianceAt D (H^2)
  let m := ∑ j : I, (ν j).real univ
  let R := ∑ j : I, ∫ q, (expectedSelfOverlap D q-a j)^2 ∂ν j
  have hr := radius_pos O.positiveSize
  have hρp := hD.2.2.1
  have hA := (centerScales O hρ).1
  have hAp := zero_lt_one.trans_le hA
  have hH : 0 < H := mul_pos hr (Real.rpow_pos_of_pos hAp _)
  have hδ : 0 < δ := by unfold δ; positivity
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hc : 0 < c := by unfold c; positivity
  have hCount : (capSuffixCount O D i:ℝ) ≤ c := (capSuffixCount_le O D i hH).trans (by
    have h' : 1 ≤ v/H := (one_le_div hH).mpr hW
    unfold c
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [h'])
  have hM : M = D.β^2*A/r^3 := physical_clockMass O.positiveSize rfl
  have hρA : D.ρ = r^2*A := (mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')).symm
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ ((capBandLaw_le_band O D i).trans Measure.restrict_le_self)
  let hFin (j : I) : IsFiniteMeasure (ν j) := isFiniteMeasure_of_le _
    ((capSuffixLaw_le_band O D i j).trans Measure.restrict_le_self)
  have hm : m ≤ 2*v := by
    have he : m = η.real univ := by
      unfold m η capBandLaw
      simp only [measureReal_def,Measure.finsetSum_apply]
      exact (ENNReal.toReal_sum fun j _ => @measure_ne_top _ _ _ (hFin j) _).symm
    rw [he]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (capBandLaw_le_band O D i univ)).trans (bandMass D i)
  have hm₀ : 0 ≤ m := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hR : R ≤ 8146*(r^2*A^(-(253/125:ℝ))) := by
    have h := cap_assigned_discrepancies O hρ i μ ho hp
    have hqr := centerPrice O hρ
    have hn₁ : 1 ≤ (O.N:ℝ) := by exact_mod_cast O.positiveSize
    have hrw := weightPrice hn₁ hA (centerScales O hρ).2.1
    change rampWeight O.N^2 ≤ r^2*A^(-(253/125:ℝ)) at hrw
    change rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) ≤
      1018*(r^2*A^(-(253/125:ℝ))) at hqr
    exact h.trans (by linarith only [hqr,hrw])
  have hClipped := clippedAssignedFamily_price D hD i ν (capSuffixLaw_le_band O D i) a hδ (sq_nonneg H) hc hCount
  have hClipBound : D.ρ*(∑ j : I, ∫ q, F q ∂ν j) ≤ C*(1+Real.log A)*(pressureBudget D.N*A^(-(1/250:ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hClipped hρp.le).trans ?_
    change D.ρ*((1024*c/(M*v))*Real.log (1+m*H^2*(M*v)/(512*c))+
      512*(c*δ/(2*(M*v)))^(2/3:ℝ)*m^(1/3:ℝ)+(16*H^2/δ^2)*R) ≤ _
    rw [hρA,hM]
    exact capped_assigned_scale hr hA hD.2.1.le hv₁ ⟨hm₀,hm⟩ hW hR
  have hF {ζ : Measure Level} [IsFiniteMeasure ζ] : Integrable F ζ := by
    apply Integrable.of_bound (clippedPhysicalVariance_measurable D (H^2)).aestronglyMeasurable (H^2)
    exact .of_forall fun q => by
      rw [Real.norm_of_nonneg (clippedPhysicalVariance_bounds D _ (sq_nonneg H) q).1]
      exact (clippedPhysicalVariance_bounds D _ (sq_nonneg H) q).2.1
  have he : (∫ q, F q ∂η) = ∑ j : I, ∫ q, F q ∂ν j :=
    integral_finsetSum_measure (fun j _ => @hF (ν j) (hFin j))
  have hTail := clipTailAt_integrable D H η
  have hI := (physicalTraceDecompositionV3 D hρp).varianceIntegrable.mono_measure
    ((capBandLaw_le_band O D i).trans Measure.restrict_le_self)
  have hV := integral_mono hI (hF.add hTail) (fun q => (clipped_variance_sandwich D hH.le q).2)
  change integratedVariance D η ≤ ∫ q, F q+clipTailAt D H q ∂η at hV
  have hAdd := integral_add hF hTail
  rw [hAdd,he] at hV
  have hVρ := mul_le_mul_of_nonneg_left hV hρp.le
  rw [mul_add] at hVρ
  exact hVρ.trans (add_le_add hClipBound le_rfl)

end
end SKSharp.UpperFlank
