module
public import WeakClock
public import HeatTrialPairPrices
public import LowerMarkMarginal
public import LowerReplicaJoint

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter SKUpper
open scoped Classical Topology BigOperators ENNReal

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup SKSharp.Path SKSharp.LowerChain

theorem support_of_free_density (D : Trial) {a b c : ℝ} (hc : 0<c)
    (h : ENNReal.ofReal c • volume.restrict (Ioc a b) ≤ (freeMeasure D).map (Subtype.val : Level → ℝ))
    (q : Level) (hq : (q:ℝ) ∈ Ioo a b) : q ∈ freeSupport D := by
  apply (Measure.mem_support_iff_forall q).mpr
  intro U hU
  rw [nhds_subtype_eq_comap] at hU
  obtain ⟨V,hV,hVU⟩ := Filter.mem_comap.mp hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hV
  let d := min (ε/2) (min ((q:ℝ)-a) (b-q))
  have hd : 0<d := lt_min (half_pos hε) (lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2))
  have hdu : d ≤ ε/2 := min_le_left _ _
  have hd₁ : a ≤ (q:ℝ)-d := by
    have := (min_le_right (ε/2) _).trans (min_le_left ((q:ℝ)-a) (b-q))
    linarith only [this]
  have hd₂ : (q:ℝ)+d ≤ b := by
    have := (min_le_right (ε/2) _).trans (min_le_right ((q:ℝ)-a) (b-q))
    linarith only [this]
  let J := Ioc ((q:ℝ)-d) ((q:ℝ)+d)
  have hJ : J ⊆ Ioc a b := Ioc_subset_Ioc hd₁ hd₂
  have hUJ : (Subtype.val : Level → ℝ) ⁻¹' J ⊆ U := by
    intro r hr
    have hrr : (r:ℝ) ∈ Metric.ball (q:ℝ) ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      have hr' : (q:ℝ)-d < (r:ℝ) ∧ (r:ℝ) ≤ (q:ℝ)+d := hr
      constructor <;> linarith only [hr'.1,hr'.2,hdu,hε]
    exact hVU (hball hrr)
  have hPos : 0 < (ENNReal.ofReal c • volume.restrict (Ioc a b)) J := by
    change 0 < ENNReal.ofReal c * (volume.restrict (Ioc a b)) J
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hJ,Real.volume_Ioc]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne'
      (ENNReal.ofReal_pos.mpr (by linarith only [hd])).ne')
  have hDom := h J
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioc] at hDom
  exact (hPos.trans_le hDom).trans_le (measure_mono hUJ)

theorem trial_pairCost_support_le (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (m : ℕ)
    (q : Level) (hq : q∈freeSupport D) :
    (ofTrial D hn hρ clock).pairCost D.profile.val m q ≤ (incidentVariance D)^m *
      ((∫ z, |centeredOverlap D q z|^m ∂replicaLaw D q)+(2/(D.N:ℝ))^m) := by
  have he := (clock.2.2.2.2.2.2.2.2.2.2.1 q hq).1
  have h := trial_pairCost_le D hn hN hρ clock m q
  simpa only [he,sub_self,abs_zero,add_zero] using h

theorem trial_pairCost_local (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (m : ℕ) (q : Level) (hq : q∈freeSupport D)
    {W H : ℝ} (hW : 0<W) (hM : replicaMoment D q W m ≤ H^m) :
    (ofTrial D hn hρ clock).pairCost D.profile.val m q ≤ (incidentVariance D)^m *
      ((W*H)^m+(2/(D.N:ℝ))^m) := by
  have hm : (∫ z, |centeredOverlap D q z|^m ∂replicaLaw D q) =
      W^m*replicaMoment D q W m := by
    unfold replicaMoment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    change |centeredOverlap D q z|^m = W^m*|centeredOverlap D q z/W|^m
    rw [abs_div,abs_of_nonneg hW.le,← mul_pow,mul_div_cancel₀ _ hW.ne']
  refine (trial_pairCost_support_le D hn hN hρ clock m q hq).trans ?_
  rw [hm,mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hM (pow_nonneg hW.le _)) le_rfl)
    (pow_nonneg clock.2.1.le _)

theorem trial_pairCost_integral_le_fourth (D : Trial) {n : ℕ} (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) {m : ℕ} (hm : 4 ≤ m) :
    let Q := ofTrial D hn hρ clock
    (∫ q, Q.pairCost D.profile.val m q ∂freeMeasure D) ≤ (incidentVariance D)^m *
      ((2:ℝ)^(m-4)*(∫ q, ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q ∂freeMeasure D)+(2/(D.N:ℝ))^m) := by
  let Q := ofTrial D hn hρ clock
  let ν := freeMeasure D
  let g (q : Level) := ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q
  let a := (2:ℝ)^(m-4)
  let b := (2/(D.N:ℝ))^m
  let c := (incidentVariance D)^m
  have hν : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  have hi : Integrable g ν := centered_replicaMoment_integrable D hρ.1 4
  have hb : Integrable (fun _ : Level => b) ν := integrable_const _
  have hf : Integrable (Q.pairCost D.profile.val m) ν := Integrable.of_bound
    (Q.pairCost_continuous _ _).measurable.aestronglyMeasurable (Q.scalarRate^m)
    (.of_forall fun q => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Q.pairCost_nonneg _ _ _)]
      exact Q.pairCost_le _ _ _)
  have hSupp : ∀ᵐ q ∂ν, q∈freeSupport D := Measure.support_mem_ae
  have hpoint : ∀ᵐ q ∂ν, Q.pairCost D.profile.val m q ≤ c*(a*g q+b) := by
    filter_upwards [hSupp] with q hq
    refine (trial_pairCost_support_le D hn hN hρ clock m q hq).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg clock.2.1.le _)
    change (∫ z, |centeredOverlap D q z|^m ∂replicaLaw D q)+b ≤ a*g q+b
    refine add_le_add ?_ le_rfl
    unfold g
    rw [← integral_const_mul]
    have hX (p : ℕ) : Integrable (fun z => |centeredOverlap D q z|^p) (replicaLaw D q) :=
      replicaMoment_integrable D q p (fun v => overlap D.N v.1 v.2-expectedSelfOverlap D q)
    have he (z : ForkSample D) : centeredOverlap D q z^4 = |centeredOverlap D q z|^4 := by
      rw [← abs_pow,abs_of_nonneg (by positivity)]
    simp_rw [he]
    apply integral_mono (hX _) ((hX 4).const_mul _)
    intro z
    have hh := pow_le_pow_left₀ (abs_nonneg _) (centeredOverlap_bound D q z) (m-4)
    calc
      _ = |centeredOverlap D q z|^(m-4)*|centeredOverlap D q z|^4 := by rw [← pow_add,Nat.sub_add_cancel hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (pow_nonneg (abs_nonneg _) _)
  have hM : ν.real univ ≤ 1 := by
    unfold ν freeMeasure
    rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have h := integral_mono_ae hf (((hi.const_mul a).add hb).const_mul c) hpoint
  change (∫ q, Q.pairCost D.profile.val m q ∂ν) ≤ c*(a*(∫ q, g q∂ν)+b)
  refine h.trans ?_
  rw [integral_const_mul]
  change c*(∫ q, a*g q+b ∂ν) ≤ _
  rw [integral_add (hi.const_mul a) hb,integral_const_mul,integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hM (by positivity : 0≤b)).trans_eq (one_mul _)))
    (pow_nonneg clock.2.1.le _)

end
end SKSharp.Heat.CompactRow
