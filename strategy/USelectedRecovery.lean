module
public import UShortCovarianceTail
public import UPairBaseRank
public import UPairCountScale

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem selectedPairList_ordered_sum (η : Measure Level) (C : ι → Set Level) (J : ℕ)
    (x : Level×Level → ℝ) (ζ : Measure Level) (r A : ℝ) (d i : ℕ)
    (hx : Measurable x) [IsFiniteMeasure ζ] :
    selectedPairList (orderedPairs η C J) x ζ r A d i =
      ∑ j ∈ Finset.range J, selectedPairList (orderedGeneration η C j) x ζ r A d i := by
  let S := x ⁻¹' scheduledRanks ζ r A d i
  have hS : MeasurableSet S := hx (scheduledRanks_measurable r A d i)
  rw [orderedPairs_eq_sum]
  unfold selectedPairList
  change ((2:ℝ≥0∞)⁻¹) • (∑ j ∈ Finset.range J, orderedGeneration η C j).restrict S =
    ∑ j ∈ Finset.range J, ((2:ℝ≥0∞)⁻¹) • (orderedGeneration η C j).restrict S
  ext T hT
  simp only [Measure.smul_apply,Measure.restrict_apply hT,Measure.finsetSum_apply,
    smul_eq_mul,Finset.mul_sum]

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency true in
theorem selectedPairList_difference (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    {η ζ : Measure Level} [IsFiniteMeasure η] [IsFiniteMeasure ζ]
    (π : Measure (Level×Level)) [IsFiniteMeasure π]
    (hEarly : π.map Prod.snd ≤ η) (hLate : π.map Prod.fst ≤ (2:ℝ≥0∞) • η)
    {r A : ℝ} {d i : ℕ} {x : Level×Level → ℝ} (hx : Measurable x)
    (hRank : π.map x ≤ (2:ℝ≥0∞) • volume.restrict (Ioo 0 (ζ.real univ)))
    {w : Level → ℝ} (hw : Measurable w)
    (hW : ∀ᵐ z ∂π, |w z.1| ≤ 2*D.ρ ∧ |w z.2| ≤ 2*D.ρ) :
    let R := scheduledRanks ζ r A d i
    let μ := volume.restrict (Ioo 0 (ζ.real univ))
    (∫ z, shortCovarianceDifference D H w z ∂π) ≤
      2*(∫ z, shortCovarianceDifference D H w z ∂selectedPairList π x ζ r A d i)+
        4*D.ρ*H^2*μ.real Rᶜ+12*D.ρ*(∫ q, clipTailAt D H q ∂η) := by
  let R := scheduledRanks ζ r A d i
  let S := x ⁻¹' R
  let μ := volume.restrict (Ioo 0 (ζ.real univ))
  let f := shortCovarianceDifference D H w
  let t := clipTailAt D H
  have hRm : MeasurableSet R := scheduledRanks_measurable r A d i
  have hSm : MeasurableSet S := hx hRm
  have hf : Integrable f π := shortCovarianceDifference_integrable D hρ hH hw hW
  have ht : Integrable t η := clipTailAt_integrable D H η
  have ht₂ : Integrable t ((2:ℝ≥0∞) • η) := ht.smul_measure (by norm_num)
  have hts : Integrable (fun z : Level×Level => t z.2) π :=
    (ht.mono_measure hEarly).comp_measurable measurable_snd
  have htp : Integrable (fun z : Level×Level => t z.1) π :=
    (ht₂.mono_measure hLate).comp_measurable measurable_fst
  have hPos : ∀ q, 0 ≤ t q := clipTailAt_nonneg D H
  have hp : (∫ z in Sᶜ, t z.1 ∂π) ≤ 2*(∫ q,t q ∂η) := by
    have hP : ∀ᵐ z : Level×Level ∂π, 0 ≤ t z.1 := .of_forall fun z => hPos z.1
    refine (integral_mono_measure (Measure.restrict_le_self : π.restrict Sᶜ ≤ π) hP htp).trans ?_
    rw [← integral_map measurable_fst.aemeasurable (ht₂.mono_measure hLate).aestronglyMeasurable]
    exact (integral_mono_measure hLate (.of_forall hPos) ht₂).trans_eq (by rw [integral_smul_measure]; norm_num)
  have hq : (∫ z in Sᶜ, t z.2 ∂π) ≤ ∫ q,t q ∂η := by
    have hQ : ∀ᵐ z : Level×Level ∂π, 0 ≤ t z.2 := .of_forall fun z => hPos z.2
    refine (integral_mono_measure (Measure.restrict_le_self : π.restrict Sᶜ ≤ π) hQ hts).trans ?_
    rw [← integral_map measurable_snd.aemeasurable (ht.mono_measure hEarly).aestronglyMeasurable]
    exact integral_mono_measure hEarly (.of_forall hPos) ht
  have hMass : π.real Sᶜ ≤ 2*μ.real Rᶜ := by
    have hμ : μ Rᶜ ≠ ⊤ := by
      unfold μ
      rw [Measure.restrict_apply hRm.compl]
      exact ne_of_lt ((measure_mono inter_subset_right).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
    rw [show Sᶜ = x ⁻¹' Rᶜ from rfl,← map_measureReal_apply hx hRm.compl]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hμ) (hRank Rᶜ)).trans_eq ?_
    rw [ENNReal.toReal_mul,← measureReal_def]
    norm_num
  have hfBad : (∫ z in Sᶜ,f z ∂π) ≤ 4*D.ρ*H^2*μ.real Rᶜ+12*D.ρ*(∫ q,t q ∂η) := by
    have hf₀ : (∫ z in Sᶜ,f z ∂π) ≤ ∫ z in Sᶜ, 2*D.ρ*H^2+4*D.ρ*(t z.1+t z.2) ∂π := by
      refine integral_mono_ae hf.restrict ((integrable_const _).add ((htp.add hts).const_mul _)).restrict ?_
      exact (hW.mono fun z hz => (le_abs_self _).trans (shortCovarianceDifference_abs_le D hρ hH z hz)).filter_mono
        (ae_mono Measure.restrict_le_self)
    have hi : Integrable (fun z : Level×Level => 4*D.ρ*(t z.1+t z.2)) (π.restrict Sᶜ) :=
      ((htp.add hts).const_mul _).restrict
    have hSum : (∫ z in Sᶜ, t z.1+t z.2 ∂π) = (∫ z in Sᶜ, t z.1 ∂π)+(∫ z in Sᶜ, t z.2 ∂π) :=
      integral_add htp.restrict hts.restrict
    rw [integral_add (integrable_const _) hi,integral_const,integral_const_mul,hSum,smul_eq_mul,
      measureReal_restrict_apply_univ] at hf₀
    have h₁ := mul_le_mul_of_nonneg_right hMass (by positivity : 0 ≤ 2*D.ρ*H^2)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add hp hq) (by positivity : 0 ≤ 4*D.ρ)
    linarith only [hf₀,h₁,h₂]
  have hGood : 2*(∫ z,f z ∂selectedPairList π x ζ r A d i) = ∫ z in S,f z ∂π := by
    unfold selectedPairList
    rw [integral_smul_measure,ENNReal.toReal_inv,show (2:ℝ≥0∞).toReal=2 by norm_num,smul_eq_mul]
    change 2*(2⁻¹*(∫ z in S,f z ∂π)) = _
    ring
  change (∫ z,f z ∂π) ≤ _
  rw [hGood]
  have hSplit := integral_add_measure (μ:=π.restrict S) (ν:=π.restrict Sᶜ) hf.restrict hf.restrict
  rw [Measure.restrict_add_restrict_compl hSm] at hSplit
  linarith only [hSplit,hfBad]

end
end SKSharp.UpperFlank
