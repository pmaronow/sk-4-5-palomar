module
public import HeatRankCutoff
public import UActualMoments
import all SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Path CompactShape Spine QuantitativePaper QuantitativeFollowup

open private cdfBandIndices cdfBand_cover cdfBand_disjoint cdfBand_measurable cdfBand_count mem_cdfBand
  from SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
open private integrable_momentPower from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main

variable (D : Trial)

theorem fourthReplica_eq_momentPower (q : Level) : fourthReplica D q=momentPower D q .overlap 4 := by
  apply integral_congr_ae (.of_forall fun z => ?_)
  change centeredOverlap D q z^4=|centeredOverlap D q z|^4
  rw [←abs_pow,abs_of_nonneg (by positivity)]

theorem replica_fourth_le_cube (q : Level) {τ e : ℝ} (hτ : 0≤τ)
    (hTail : (replicaLaw D q).real {z | τ < |centeredOverlap D q z|}≤e) :
    fourthReplica D q≤τ*momentPower D q .overlap 3+16*e := by
  let ν := replicaLaw D q
  let _ : IsProbabilityMeasure ν := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  let X := centeredOverlap D q
  let S := {z : ForkSample D | τ < |X z|}
  have hX := centeredOverlap_measurable D q
  have hS : MeasurableSet S := measurableSet_lt measurable_const hX.abs
  have hc (j : ℕ) : Integrable (fun z => |X z|^j) ν := by
    refine Integrable.of_bound (hX.abs.pow_const _).aestronglyMeasurable ((2:ℝ)^j) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (centeredOverlap_bound D q z) j
  have hj (z : ForkSample D) : |X z|^4≤τ*|X z|^3+S.indicator (fun _ => (16:ℝ)) z := by
    by_cases hz : z∈S
    · rw [Set.indicator_of_mem hz]
      exact ((pow_le_pow_left₀ (abs_nonneg _) (centeredOverlap_bound D q z) 4).trans_eq (by norm_num)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [Set.indicator_of_notMem hz,add_zero,pow_succ']
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hz) (by positivity)
  rw [fourthReplica_eq_momentPower D q]
  change (∫ z, |X z|^4 ∂ν)≤_
  refine (integral_mono (hc 4) (((hc 3).const_mul τ).add ((integrable_const 16).indicator hS)) hj).trans ?_
  rw [integral_add' ((hc 3).const_mul τ) ((integrable_const 16).indicator hS),integral_const_mul,integral_indicator hS,
    setIntegral_const,smul_eq_mul]
  exact add_le_add_right ((mul_le_mul_of_nonneg_right hTail (by norm_num : (0:ℝ)≤16)).trans_eq (mul_comm _ _)) _

def rankBandIndices (D : Trial) : Finset ℕ := Finset.range (⌊Real.logb 2 D.s⁻¹⌋₊+1)

set_option maxHeartbeats 900000 in
theorem highRank_cube {d Δ P : ℝ} (hd : 0<d) (hΔ : 0≤Δ) (hP : 0≤P)
    (hB : ∀ j : ℕ, (∫ q in cdfBand D j,momentPower D q .overlap 3 ∂freeMeasure D)≤P*(1+Δ/bandValue D.s j)) :
    (∫ q in {q : Level | d<cdf D q},momentPower D q .overlap 3 ∂freeMeasure D)≤
      ((rankBandIndices D).card:ℝ)*P*(1+2*Δ/d) := by
  let I := cdfBandIndices D
  let J := I.filter (fun j => d<2*bandValue D.s j)
  let U := ⋃ j ∈ J, cdfBand D j
  let f q := momentPower D q .overlap 3
  have h₀ : ∀ q,0≤f q := fun _ => integral_nonneg fun _ => by positivity
  have hI : Integrable f (freeMeasure D) := integrable_momentPower D .overlap 3
  have hSub : {q : Level | d<cdf D q}⊆U := by
    intro q hq
    have ht : q∈⋃ j ∈ I,cdfBand D j := by rw [cdfBand_cover D]; trivial
    obtain ⟨j,hj,hBand⟩ := (mem_iUnion.1 ht).imp (fun _ h => mem_iUnion.1 h)
    exact mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨Finset.mem_filter.mpr ⟨hj,hq.trans ((mem_cdfBand.mp hBand).2)⟩,hBand⟩⟩
  have hDis : (↑J : Set ℕ).Pairwise fun i j => Disjoint (cdfBand D i) (cdfBand D j) := by
    intro i _ j _ hij
    exact cdfBand_disjoint D hij
  change (∫ q in {q : Level | d<cdf D q},f q ∂freeMeasure D)≤_
  refine (integral_mono_measure (Measure.restrict_mono hSub le_rfl) (.of_forall h₀) hI.integrableOn).trans ?_
  change (∫ q in U,f q ∂freeMeasure D)≤_
  rw [show (∫ q in U,f q ∂freeMeasure D)=∑ j ∈ J,∫ q in cdfBand D j,f q ∂freeMeasure D from
    integral_biUnion_finset J (fun j _ => cdfBand_measurable D j) hDis (fun _ _ => hI.integrableOn)]
  have hj (j : ℕ) (hj : j∈J) : (∫ q in cdfBand D j,f q ∂freeMeasure D)≤P*(1+2*Δ/d) := by
    have hD : d<2*bandValue D.s j := (Finset.mem_filter.mp hj).2
    have hv : 0<bandValue D.s j := by linarith only [hD,hd]
    refine (hB j).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hP)
    apply (div_le_div_iff₀ hv hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hD.le hΔ]
  refine (Finset.sum_le_sum hj).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : (J.card:ℝ)≤(I.card:ℝ) := by exact_mod_cast Finset.card_filter_le _ _
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hP (by positivity))).trans_eq (by unfold I rankBandIndices cdfBandIndices; ring)

set_option maxHeartbeats 1500000 in
theorem rankFourth_saved {d τ e Δ P₃ P₄ C₀ : ℝ} (hd : 0<d) (hd' : d≤1) (hτ : 0≤τ) (he : 0≤e)
    (hΔ : 0≤Δ) (h₃ : 0≤P₃) (hc₀ : 0<C₀) (hFloor : (D.N:ℝ)^(-C₀)≤D.s)
    (hTail : ∀ q∈freeSupport D,(replicaLaw D q).real {z | τ < |centeredOverlap D q z|}≤e)
    (hCube : ∀ j : ℕ, (∫ q in cdfBand D j,momentPower D q .overlap 3 ∂freeMeasure D)≤P₃*(1+Δ/bandValue D.s j))
    (hFourth : (∫ q,momentPower D q .overlap 4 ∂freeMeasure D)≤P₄)
    (hρ : 0<D.ρ) :
    rankFourthIntegral D (rankCharge D d)≤
      d*P₄+τ*((1+C₀/Real.log 2)*logSize D.N*P₃*(1+2*Δ/d))+16*e := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let Z := {q : Level | d<cdf D q}
  let c := rankCharge D d
  let f := fun q => momentPower D q .overlap 3
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hcM : Measurable c := measurable_const.add
    ((Real.smoothTransition.continuous.measurable.comp ((measurable_const.sub hc).div_const _)).const_mul _)
  have hZ : MeasurableSet Z := measurableSet_lt measurable_const hc
  have hc₁ (q : Level) : 1≤c q := le_add_of_nonneg_right (rankBump_nonneg D hd q)
  have hE : ∀ᵐ q ∂ν, (c q)⁻¹*fourthReplica D q≤d*fourthReplica D q+τ*(Z.indicator f q)+16*e := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
    have h₄ : 0≤fourthReplica D q := integral_nonneg fun _ => by positivity
    by_cases h : q∈Z
    · rw [Set.indicator_of_mem h]
      have hc := inv_le_one_of_one_le₀ (hc₁ q)
      exact (((mul_le_mul_of_nonneg_right hc h₄).trans_eq (one_mul _)).trans
        (replica_fourth_le_cube D q hτ (hTail q hq))).trans (by linarith only [mul_nonneg hd.le h₄])
    · rw [Set.indicator_of_notMem h,mul_zero,add_zero]
      have hSmall := rankCharge_small D hd hd' (le_of_not_gt h)
      have hc := (inv_le_inv₀ (zero_lt_one.trans_le (hc₁ q)) (inv_pos.mpr hd)).mpr hSmall
      rw [inv_inv] at hc
      exact (mul_le_mul_of_nonneg_right hc h₄).trans (le_add_of_nonneg_right (by positivity))
  have hI₄ := centered_replicaMoment_integrable D hρ 4
  have hf : Integrable f ν := integrable_momentPower D .overlap 3
  have hm := integral_mono_ae (rankFourthIntegrable D hρ hcM hc₁)
    (((hI₄.const_mul d).add ((hf.indicator hZ).const_mul τ)).add (integrable_const (16*e))) hE
  change rankFourthIntegral D c≤_
  refine hm.trans ?_
  rw [integral_add' ((hI₄.const_mul d).add ((hf.indicator hZ).const_mul τ)) (integrable_const (16*e)),
    integral_add' (hI₄.const_mul d) ((hf.indicator hZ).const_mul τ),integral_const_mul,integral_const_mul,
    integral_indicator hZ,integral_const,smul_eq_mul]
  have hHigh := highRank_cube D hd hΔ h₃ hCube
  have hCount := mul_le_mul_of_nonneg_right (cdfBand_count D hc₀ hFloor)
    (mul_nonneg h₃ (by positivity : 0≤1+2*Δ/d))
  have hHigh' : (∫ q in Z,f q ∂ν)≤(1+C₀/Real.log 2)*logSize D.N*P₃*(1+2*Δ/d) := by
    refine hHigh.trans ?_
    change ((cdfBandIndices D).card:ℝ)*P₃*(1+2*Δ/d)≤_
    linarith only [hCount]
  have hOne := (mul_le_mul_of_nonneg_right (freeReal_mass D le_rfl) (by positivity : 0≤16*e)).trans_eq (one_mul _)
  have h₄ : (∫ q,fourthReplica D q ∂ν)≤P₄ := by simpa only [fourthReplica_eq_momentPower D] using hFourth
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₄ hd.le) (mul_le_mul_of_nonneg_left hHigh' hτ)) hOne

end
end SKSharp.Heat.Sites
