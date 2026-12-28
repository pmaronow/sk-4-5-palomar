module
public import UShortPhysicalMixedPrice
public import UShortListUnary

@[expose] public section

open MeasureTheory Set ProbabilityTheory SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Path

theorem sum_restrictions_le_of_disjoint {T I : Type*} [MeasurableSpace T] [Fintype I]
    (χ : Measure T) {S : I → Set T} (hS : ∀ i, MeasurableSet (S i))
    (hDisj : Pairwise fun i j => Disjoint (S i) (S j)) :
    (∑ i, χ.restrict (S i)) ≤ χ := by
  classical
  apply Measure.le_iff.mpr
  intro U hU
  rw [← Measure.sum_fintype,Measure.sum_apply _ hU]
  simp only [Measure.restrict_apply hU]
  have hd : Pairwise fun i j => Disjoint (U∩S i) (U∩S j) :=
    fun _ _ hij => (hDisj hij).mono inter_subset_right inter_subset_right
  rw [← measure_iUnion hd (fun i => hU.inter (hS i))]
  exact measure_mono (iUnion_subset fun _ => inter_subset_left)

theorem weighted_mixed_sum_le_of_dom {T I : Type*} [MeasurableSpace T] [Fintype I]
    (D : Trial) (χ : Measure T) [IsFiniteMeasure χ] (ν : I → Measure T)
    [∀ i, IsFiniteMeasure (ν i)] (hDom : (∑ i, ν i) ≤ χ) {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) (W : ℝ) (J : ℕ) :
    (∑ i, weightedMixedMoment D (ν i) q t W (2*J)) ≤ weightedMixedMoment D χ q t W (2*J) := by
  let P := law D
  let _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  let f (z : T×Point D) := innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^(2*J)
  have hInt (i : I) : Integrable f ((ν i).prod P) := (mixedMoment_integrand D (ν i) hq ht W (2*J)).2.2
  have hBig : Integrable f (χ.prod P) := (mixedMoment_integrand D χ hq ht W (2*J)).2.2
  have he : (∑ i,ν i).prod P = ∑ i,(ν i).prod P := by
    rw [← Measure.sum_fintype,Measure.prod_sum_left,Measure.sum_fintype]
  have hSmall : (∑ i,(ν i).prod P) ≤ χ.prod P := he ▸ Measure.prod_mono hDom le_rfl
  have h := integral_mono_measure hSmall (f:=f) (.of_forall fun z => by
    unfold f
    rw [pow_mul]
    exact mul_nonneg (innovation_nonneg D _ _) (pow_nonneg (sq_nonneg _) _)) hBig
  rw [integral_finsetSum_measure (fun i _ => hInt i)] at h
  exact h

set_option maxHeartbeats 1300000 in
theorem clipped_pair_partition_variance {I : Type*} [Fintype I] (D : Trial) (hD : MomentTrial D)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ] (η : I → Measure (Level×Level))
    [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i,η i) ≤ χ)
    (h₁ : χ.map Prod.fst ≤ freeMeasure D) (h₂ : χ.map Prod.snd ≤ freeMeasure D)
    {W H : ℝ} (hW : 0 < W) (hH : 0 ≤ H)
    (w : I → Level×Level → ℝ) (hw : ∀ i, Measurable (w i)) (hWgt : ∀ i p, |w i p| ≤ 1) :
    (∑ i, variance (fun z => ∫ q,w i q*SKUpper.clip H (rawPlanted D q.1 z)*rawPlanted D q.2 z ∂η i)
      (physicalLaw D)) ≤
      8*(W^2*weightedMixedMoment D χ Prod.fst Prod.snd W 2+
        H^2*weightedMixedMoment D χ Prod.snd Prod.fst W 0) := by
  have hSmall (i : I) : η i ≤ χ := (Measure.le_sum η i).trans (Measure.sum_fintype η ▸ hDom)
  have hEach (i : I) :=
    physical_clipped_pair_variance D hD.1 hD.2.2.1 (η i)
      ((Measure.map_mono (hSmall i) measurable_fst).trans h₁)
      ((Measure.map_mono (hSmall i) measurable_snd).trans h₂) (hw i) (hWgt i) hH
  have hBound (i : I) :
      variance (fun z => ∫ q,w i q*SKUpper.clip H (rawPlanted D q.1 z)*rawPlanted D q.2 z ∂η i) (physicalLaw D) ≤
        8*(W^2*weightedMixedMoment D (η i) Prod.fst Prod.snd W 2+
          H^2*weightedMixedMoment D (η i) Prod.snd Prod.fst W 0) := by
    rw [← mixed_pair_energy_read D (η i) hW]
    exact hEach i
  refine (Finset.sum_le_sum (fun i _ => hBound i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h2 := weighted_mixed_sum_le_of_dom D χ η hDom measurable_fst measurable_snd W 1
  have h0 := weighted_mixed_sum_le_of_dom D χ η hDom measurable_snd measurable_fst W 0
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg W))
    (mul_le_mul_of_nonneg_left h0 (sq_nonneg H))) (by norm_num)

theorem unary_partition_variance {T I : Type*} [Fintype I] [MeasurableSpace T] (D : Trial)
    (hD : MomentTrial D) {v : ℝ} (hv : 0 < v) (χ : Measure T) [IsFiniteMeasure χ]
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i,η i) ≤ χ)
    {q : T → Level} (hq : Measurable q) (hν : χ.map q ≤ freeMeasure D)
    (hCarrier : ∀ᵐ x ∂χ, v ≤ cdf D (q x))
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0)
    {w : I → T → ℝ} (hw : ∀ i, Measurable (w i)) (hW : ∀ i x, |w i x| ≤ 1) :
    (∑ i, variance (fun z => ∫ x,w i x*φ (rawPlanted D (q x) z) ∂η i) (physicalLaw D)) ≤
      32/(clockMass D.N D.β D.ρ*v)*χ.real univ := by
  have hSmall (i : I) : η i ≤ χ := (Measure.le_sum η i).trans (Measure.sum_fintype η ▸ hDom)
  have hM := Energy.clockMass_pos D hD.2.2.1
  have hSumMass : (∑ i,(η i).real univ) ≤ χ.real univ := by
    have h := hDom univ
    rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype] at h
    exact (le_of_eq (by simp only [measureReal_def,ENNReal.toReal_sum (fun i _ => measure_ne_top (η i) univ)] :
      (∑ i,(η i).real univ) = (∑ i,(η i) univ).toReal)).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) h)
  calc
    _ ≤ ∑ i,(32/(clockMass D.N D.β D.ρ*v))*(η i).real univ :=
      Finset.sum_le_sum fun i _ => anchored_planted_list_variance D hD hv (η i) hq
        ((Measure.map_mono (hSmall i) hq).trans hν) (hCarrier.filter_mono (ae_mono (hSmall i)))
        (hw i) (hW i) hφ hφ₀
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hSumMass (by positivity)

end
end SKSharp.UpperFlank
