module
public import UCoarseBand
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Metric SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private bandMass from LowBands

theorem clipped_nonneg_bound (D : Trial) {T : ℝ} (hT : 0 ≤ T) (q : Level) :
    |clippedPhysicalVarianceAt D T q| ≤ T := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold clippedPhysicalVarianceAt
  rw [abs_of_nonneg (integral_nonneg fun _ => le_min (sq_nonneg _) hT)]
  exact (integral_mono_of_nonneg (.of_forall fun _ => le_min (sq_nonneg _) hT)
    (integrable_const T) (.of_forall fun _ => min_le_right ..)).trans_eq (by simp)

set_option maxHeartbeats 1500000 in
theorem coarse_clipped_price (D : Trial) (hTrial : MomentTrial D) (hClock : VarianceClockGeometry D)
    (i : ℕ) (s : Finset (ℝ×ℝ)) (hRadius : ∀ p ∈ s, 0 ≤ p.2)
    {ν : Measure Level} (hν : ν ≤ (freeMeasure D).restrict (cdfBand D i))
    {T count L : ℝ} (hT : 0 ≤ T) (hCount : 0 < count) (hN : (s.card:ℝ) ≤ count)
    (hL : (∑ p ∈ s, 10*p.2) ≤ L) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ * v
    let θ := BandIntervalAxis.coordinate D .scalar
    (∫ q in θ ⁻¹' coarseDiscard s, clippedPhysicalVarianceAt D T q ∂ν) ≤
      1024*count/M*Real.log (1+(2*v)*T*M/(512*count)) +
        (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*L^(2/3:ℝ)*(2*v)^(1/3:ℝ) := by
  classical
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ*v
  let θ := BandIntervalAxis.coordinate D .scalar
  let p : Fin s.card ≃ s := s.equivFin.symm
  let lo (j : Fin s.card) := (p j).val.1-5*(p j).val.2
  let hi (j : Fin s.card) := (p j).val.1+5*(p j).val.2
  let F (j : Fin s.card) := θ ⁻¹' Icc (lo j) (hi j)
  let J := disjointed F
  let η (j : Fin s.card) := ν.restrict (J j)
  have hθ : Measurable θ := (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  have hF (j : Fin s.card) : MeasurableSet (F j) := hθ measurableSet_Icc
  have hJ (j : Fin s.card) : MeasurableSet (J j) := by
    change MeasurableSet (disjointed F j)
    rw [disjointed_apply,Finset.sup_set_eq_biUnion]
    exact (hF j).diff (Finset.measurableSet_biUnion _ (fun a _ => hF a))
  have hU : θ ⁻¹' coarseDiscard s = ⋃ j, J j := by
    change θ ⁻¹' coarseDiscard s = ⋃ j, disjointed F j
    rw [iUnion_disjointed]
    ext q
    simp only [coarseDiscard,mem_preimage,mem_iUnion]
    constructor
    · rintro ⟨a,ha₀,ha⟩
      let b := p.symm ⟨a,ha₀⟩
      refine ⟨b,?_⟩
      change θ q ∈ Icc ((p b).val.1-5*(p b).val.2) ((p b).val.1+5*(p b).val.2)
      rw [show p b = ⟨a,ha₀⟩ from p.apply_symm_apply _]
      rwa [← Real.closedBall_eq_Icc]
    · rintro ⟨j,hj⟩
      refine ⟨(p j).val,(p j).prop,?_⟩
      rwa [Real.closedBall_eq_Icc]
  have hA (j : Fin s.card) : lo j ≤ hi j := by
    dsimp [lo,hi]
    linarith only [hRadius _ (p j).prop]
  have hFam (j : Fin s.card) : lo j ≤ hi j ∧ η j ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (η j).restrict (θ ⁻¹' Icc (lo j) (hi j)) = η j := by
    refine ⟨hA j,Measure.restrict_le_self.trans hν,?_⟩
    unfold η
    rw [Measure.restrict_restrict (hF j),inter_eq_right.mpr (disjointed_subset F j)]
  have hPrice := clippedPhysicalFamily_price D hTrial hClock i .scalar s.card η lo hi hFam hT hCount hN
  have hL' : ∑ j, (hi j-lo j) ≤ L := by
    have h : ∑ j, (hi j-lo j) = ∑ j, (10:ℝ)*(p j).val.2 :=
      Finset.sum_congr rfl fun j _ => by dsimp [hi,lo]; ring
    rw [h,p.sum_comp (fun j => (10:ℝ)*j.val.2)]
    have he := Finset.sum_subtype (p:=fun z => z ∈ s) (F:=inferInstanceAs (Fintype s)) s (fun _ => Iff.rfl)
      (fun z => (10:ℝ)*z.2)
    exact he.symm.le.trans hL
  have hFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D) (hν.trans Measure.restrict_le_self)
  have hNν : ν.real univ ≤ 2*v :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (hν univ)).trans (bandMass D i)
  have hMass : ∑ j, (η j).real univ ≤ 2*v := by
    simp only [η,measureReal_restrict_apply_univ]
    exact (sum_measureReal_le_measureReal_univ (μ:=ν) (fun j _ => hJ j)
      (fun _ _ _ _ hne => disjoint_disjointed F hne)).trans hNν
  have hInt (j : Fin s.card) : Integrable (clippedPhysicalVarianceAt D T) (η j) := by
    have : IsFiniteMeasure (η j) := by unfold η; infer_instance
    refine Integrable.of_bound (clippedPhysicalVariance_measurable D T).aestronglyMeasurable T ?_
    exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using clipped_nonneg_bound D hT q
  have hM : 0 < M := mul_pos (Energy.clockMass_pos D hTrial.2.2.1) (Geometry.bandValue_pos D i)
  have hm : 0 ≤ ∑ j, (η j).real univ := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hlen : 0 ≤ ∑ j, (hi j-lo j) := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hA j)
  change (∫ q in θ ⁻¹' coarseDiscard s, clippedPhysicalVarianceAt D T q ∂ν) ≤ _
  rw [hU,Measure.restrict_iUnion (disjoint_disjointed F) hJ,Measure.sum_fintype,
    integral_finsetSum_measure (fun j _ => hInt j)]
  change (∑ j, ∫ q, clippedPhysicalVarianceAt D T q ∂η j) ≤ _
  refine hPrice.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    apply add_le_add_right _ 1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMass hT) hM.le) (by positivity)
  · change 512*4^(2/3:ℝ)*M^(-(2/3:ℝ))*(∑ j,(hi j-lo j))^(2/3:ℝ)*
        (∑ j,(η j).real univ)^(1/3:ℝ) ≤ 512*4^(2/3:ℝ)*M^(-(2/3:ℝ))*L^(2/3:ℝ)*(2*v)^(1/3:ℝ)
    simp only [mul_assoc (512*4^(2/3:ℝ)*M^(-(2/3:ℝ)))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (Real.rpow_le_rpow hlen hL' (by norm_num))
      (Real.rpow_le_rpow hm hMass (by norm_num)) (Real.rpow_nonneg hm _)
      (Real.rpow_nonneg (hlen.trans hL') _)

end
end SKSharp.UpperFlank
