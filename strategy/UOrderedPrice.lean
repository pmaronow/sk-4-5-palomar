module
public import UOrderedRectanglePin

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem finite_pairs_of_marginal {π : Measure (Level×Level)} {η : Measure Level}
    [IsFiniteMeasure η] (h : π.map Prod.snd ≤ η) : IsFiniteMeasure π := by
  have he := (h univ).trans_lt (measure_lt_top _ _)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at he
  exact ⟨he⟩

theorem planted_ordered_price (D : Trial) (hD : MomentTrial D) {v W : ℝ}
    (hv : 0 < v) (hW : 0 ≤ W) {w : Level → ℝ} (hw : Measurable w) (hB : ∀ q, |w q| ≤ W)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hS : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    (C : ι → Set Level) (J : ℕ) :
    |∫ z, plantedOrderedCovariance D w z ∂orderedPairs η C J| ≤
      (J:ℝ)*(Fintype.card ι:ℝ)*(32*W/(clockMass D.N D.β D.ρ*v)) := by
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  let F := plantedOrderedCovariance D w
  let K := 32*W/(clockMass D.N D.β D.ρ*v)
  have hRect (i : ι) (j : ℕ) : Integrable F (SKPortable.rectangleLaw (η.restrict (C i)) (j+1)) := by
    let _ := finite_pairs_of_marginal (rectangleLaw_marginals (η:=η.restrict (C i)) (by omega : 1 ≤ j+1)).1
    exact plantedOrdered_integrable D hw hW hB _
  have hGen (j : ℕ) : Integrable F (orderedGeneration η C j) :=
    integrable_finsetSum_measure.mpr fun i _ => hRect i j
  have hGenPrice (j : ℕ) : |∫ z,F z ∂orderedGeneration η C j| ≤ (Fintype.card ι:ℝ)*K := by
    unfold orderedGeneration
    rw [integral_finsetSum_measure (fun i _ => hRect i j)]
    calc
      _ ≤ ∑ i, |∫ z,F z ∂SKPortable.rectangleLaw (η.restrict (C i)) (j+1)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i : ι, K := Finset.sum_le_sum fun i _ =>
        planted_ordered_rectangle_price D hD hv hW hw hB (η.restrict (C i))
          ((Measure.restrict_le_self : η.restrict (C i) ≤ η).trans hη) (hS.filter_mono (ae_mono Measure.restrict_le_self))
          (by omega : 1 ≤ j+1)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [orderedPairs_eq_sum,integral_finsetSum_measure (fun j _ => hGen j)]
  calc
    _ ≤ ∑ j ∈ Finset.range J, |∫ z,F z ∂orderedGeneration η C j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j ∈ Finset.range J, (Fintype.card ι:ℝ)*K := Finset.sum_le_sum fun j _ => hGenPrice j
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,K,mul_assoc]

theorem offdiagonal_ordered_price (D : Trial) (hD : MomentTrial D) {v H : ℝ}
    (hv : 0 < v) (hH : 0 ≤ H) {w : Level → ℝ} (hw : Measurable w) (hB : ∀ q, |w q| ≤ 2*D.ρ)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hS : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    {C : ι → Set Level} (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) (J : ℕ) :
    |∫ z, shortOrderedCovariance D H w z ∂orderedPairs η C J| ≤
      D.ρ/16*integratedVariance D η + 1800*D.ρ*(∫ q, physicalThermalSquare D q ∂η) +
        900*D.ρ*(∫ q, clipTailAt D H q ∂η) +
        ((J:ℝ)*(Fintype.card ι:ℝ))*(64*D.ρ/(clockMass D.N D.β D.ρ*v)) := by
  let π := orderedPairs η C J
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  have hρ := hD.2.2.1
  obtain ⟨hMarg,hLate⟩ := orderedPairs_marginals hC hd hCover J
  have hEarly : π.map Prod.snd ≤ η := (Measure.le_add_right le_rfl).trans_eq hMarg
  let _ : IsFiniteMeasure π := finite_pairs_of_marginal hEarly
  let f := shortOrderedCovariance D H w
  let g := plantedOrderedCovariance D w
  have hf : Integrable f π := by
    have hMeas : Measurable f := (hw.comp measurable_fst).mul (clippedCovarianceAt_measurable D hρ H)
    refine Integrable.of_bound hMeas.aestronglyMeasurable (2*D.ρ*(2*H)) (.of_forall fun z => ?_)
    change ‖w z.1*clippedCovarianceAt D H z.1 z.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hB z.1) (clippedCovarianceAt_abs_le D hH z.1 z.2) (abs_nonneg _) (by positivity)
  have hg : Integrable g π := plantedOrdered_integrable D hw (by positivity) hB π
  have hRep := ordered_clip_replacement D hD.1 hρ hH hη π hEarly hLate (.of_forall fun z => hB z.1)
  change |∫ z,f z-g z ∂π| ≤ _ at hRep
  rw [integral_sub hf hg] at hRep
  have hPin := planted_ordered_price D hD hv (by positivity : 0 ≤ 2*D.ρ) hw hB hη hS C J
  change |∫ z,f z ∂π| ≤ _
  have hAbs := abs_sub_abs_le_abs_sub (∫ z,f z ∂π) (∫ z,g z ∂π)
  have hPin' : |∫ z,g z ∂π| ≤ (J:ℝ)*(Fintype.card ι:ℝ)*(64*D.ρ/(clockMass D.N D.β D.ρ*v)) := by
    refine hPin.trans_eq ?_
    ring
  linarith only [hRep,hPin',hAbs]

end
end SKSharp.UpperFlank
