module
public import UEarlyMeanInput
public import UEarlyRangeVariance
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

set_option maxHeartbeats 2100000 in
theorem clipped_scalar_sublevel_price (D : Trial) (hD : MomentTrial D)
    (clock : VarianceClockGeometry D) (i : ℕ)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    {G L bad : ℝ} (hG : 0 ≤ G) (_hBad : 0 ≤ bad)
    (hAllHull : ∀ᵐ q : Level ∂η, (varianceMap D q:ℝ) ≤ G*bandValue D.s i)
    (S : Set Level) (hS : MeasurableSet S) (hMassBad : (η.restrict Sᶜ).real univ ≤ bad)
    {n : ℕ} (U : Fin n → Set Level) (hU : ∀ j, MeasurableSet (U j)) (hUS : ∀ j, U j ⊆ S)
    (hd : Pairwise (fun j k => Disjoint (U j) (U k)))
    (hCover : ∀ᵐ q ∂η.restrict S, q ∈ ⋃ j, U j)
    (lo hi : Fin n → ℝ) (hle : ∀ j, lo j ≤ hi j)
    (hHull : ∀ j, ∀ᵐ q : Level ∂η.restrict (U j), (varianceMap D q:ℝ) ∈ Icc (lo j) (hi j))
    (hL : (∑ j, (hi j-lo j)) ≤ L)
    {H c : ℝ} (hc : 0 < c) (hCount : (n:ℝ) ≤ c) :
    let v := bandValue D.s i
    let M := clockMass D.N D.β D.ρ*v
    let C := (512:ℝ)*4^(2/3:ℝ)
    (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤
      (1024*c/M)*Real.log (1+(2*v)*H^2*M/(512*c))+
        (1024/M)*Real.log (1+(2*v)*H^2*M/512)+
        C*M^(-(2/3:ℝ))*(L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*bad^(1/3:ℝ)) := by
  intro v M C
  let f := clippedPhysicalVarianceAt D (H^2)
  let ζ := fun j : Fin n => η.restrict (U j)
  let ζb := η.restrict Sᶜ
  let a := BandIntervalAxis.coordinate D .scalar
  let mg := ∑ j, (ζ j).real univ
  let mb := ζb.real univ
  let Lg := ∑ j, (hi j-lo j)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans Measure.restrict_le_self)
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hM : 0 < M := mul_pos
    (mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1)) hv
  have hConst : 0 ≤ C*M^(-(2/3:ℝ)) := by unfold C; positivity
  have hηm : η.real univ ≤ 2*v := (ENNReal.toReal_mono (measure_ne_top _ _) (hη univ)).trans (bandMass D i)
  have hI : Integrable f η := by
    apply Integrable.of_bound (clippedPhysicalVariance_measurable D (H^2)).aestronglyMeasurable (H^2)
    exact .of_forall fun q => by
      rw [Real.norm_of_nonneg (clippedPhysicalVariance_bounds D _ (sq_nonneg H) q).1]
      exact (clippedPhysicalVariance_bounds D _ (sq_nonneg H) q).2.1
  have hEq : η.restrict S = η.restrict (⋃ j, U j) := by
    have he := Measure.restrict_eq_self_of_ae_mem hCover
    rw [Measure.restrict_restrict (MeasurableSet.iUnion hU),
      inter_eq_left.mpr (iUnion_subset hUS)] at he
    exact he.symm
  have hmG : mg ≤ 2*v := by
    have hp : mg = (η.restrict S).real univ := by
      unfold mg ζ
      simp only [measureReal_def,Measure.restrict_apply_univ]
      rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top η (U j)),
        ← measure_biUnion_finset (fun j _ k _ h => hd h) (fun j _ => hU j)]
      have hU' : (⋃ b ∈ (Finset.univ : Finset (Fin n)), U b) = ⋃ b, U b := by simp
      rw [hU',← Measure.restrict_apply_univ,← hEq,Measure.restrict_apply_univ]
    rw [hp]
    exact (ENNReal.toReal_mono (measure_ne_top η _) (Measure.restrict_le_self univ)).trans hηm
  have hmB : mb ≤ 2*v := (ENNReal.toReal_mono (measure_ne_top η _) (Measure.restrict_le_self univ)).trans hηm
  have hmg : 0 ≤ mg := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hmb : 0 ≤ mb := measureReal_nonneg
  have hLg : 0 ≤ Lg := Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hle j)
  have hGcond (j : Fin n) : lo j ≤ hi j ∧ ζ j ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      (ζ j).restrict (a ⁻¹' Icc (lo j) (hi j)) = ζ j :=
    ⟨hle j,Measure.restrict_le_self.trans hη,Measure.restrict_eq_self_of_ae_mem (hHull j)⟩
  have hbCarrier : ∀ᵐ q ∂ζb, q ∈ a ⁻¹' Icc 0 (G*v) :=
    (hAllHull.filter_mono (ae_mono Measure.restrict_le_self)).mono fun q hq => ⟨(varianceMap D q).property.1,hq⟩
  have hbcond (_j : Fin 1) : (0:ℝ) ≤ G*v ∧ ζb ≤ (freeMeasure D).restrict (cdfBand D i) ∧
      ζb.restrict (a ⁻¹' Icc 0 (G*v)) = ζb :=
    ⟨mul_nonneg hG hv.le,Measure.restrict_le_self.trans hη,Measure.restrict_eq_self_of_ae_mem hbCarrier⟩
  have hGood := clippedPhysicalFamily_price D hD clock i .scalar n ζ lo hi hGcond
    (sq_nonneg H) hc hCount
  have hBadPrice := clippedPhysicalFamily_price D hD clock i .scalar 1 (fun _ => ζb) (fun _ => 0)
    (fun _ => G*v) hbcond (sq_nonneg H) (by norm_num : 0 < (1:ℝ)) (by norm_num)
  simp only [Fin.sum_univ_one,sub_zero,mul_one] at hBadPrice
  have hGPrice : (∑ j, ∫ q, f q ∂ζ j) ≤
      (1024*c/M)*Real.log (1+(2*v)*H^2*M/(512*c))+
        C*M^(-(2/3:ℝ))*L^(2/3:ℝ)*(2*v)^(1/3:ℝ) := by
    refine hGood.trans ?_
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.log_le_log (by positivity [hmg]) (by gcongr)
    · apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hConst
        exact Real.rpow_le_rpow hLg hL (by norm_num)
      · exact Real.rpow_le_rpow hmg hmG (by norm_num)
      · exact Real.rpow_nonneg hmg _
      · exact mul_nonneg hConst (Real.rpow_nonneg (hLg.trans hL) _)
  have hBPrice : (∫ q, f q ∂ζb) ≤
      (1024/M)*Real.log (1+(2*v)*H^2*M/512)+C*M^(-(2/3:ℝ))*(G*v)^(2/3:ℝ)*bad^(1/3:ℝ) := by
    refine hBadPrice.trans ?_
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.log_le_log (by positivity [hmb]) (by gcongr)
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmb hMassBad (by norm_num))
        (mul_nonneg hConst (Real.rpow_nonneg (mul_nonneg hG hv.le) _))
  have hSplit : (∫ q, f q ∂η) = (∑ j, ∫ q, f q ∂ζ j)+∫ q, f q ∂ζb := by
    rw [← integral_add_compl hS hI,hEq,integral_iUnion_fintype hU hd (fun _ => hI.integrableOn)]
  rw [hSplit]
  exact (add_le_add hGPrice hBPrice).trans_eq (by ring)

end
end SKSharp.UpperFlank
