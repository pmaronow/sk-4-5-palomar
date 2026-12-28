module
public import USelectedRecovery
public import UOrderedSurvivor

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem ordered_rank_discard_scale {r A v C : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hv₁ : v ≤ 1) (hC : 0 ≤ C) (i : ℕ) :
    4*(r^2*A)*(rankWidth r A)^2*((1+6*C)*(v/upperGrowth A i)) ≤
      (4+24*C)*r^4*A^(-(1/1000:ℝ)) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hG : A^50 ≤ upperGrowth A i := by
    unfold upperGrowth
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) i]))
  have hm : v/upperGrowth A i ≤ 1/A^50 :=
    (div_le_div₀ zero_le_one hv₁ (pow_pos hA₀ _) hG)
  calc
    _ ≤ 4*(r^2*A)*(rankWidth r A)^2*((1+6*C)*(1/A^50)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity)
    _ = (4+24*C)*r^4*A^(-(6124/125:ℝ)) := by
      unfold rankWidth
      have hInv : 1/A^50 = A^(-(50:ℝ)) := by
        rw [one_div,← Real.rpow_natCast A 50,← Real.rpow_neg hA₀.le]
        norm_num
      rw [mul_pow,← Real.rpow_mul_natCast hA₀.le,show (1/250:ℝ)*(2:ℕ)=1/125 by norm_num,hInv]
      have hPow : A^(1/125:ℝ)*A^(-(50:ℝ))*A = A^(-(6124/125:ℝ)) := by
        rw [← Real.rpow_add hA₀,← Real.rpow_add_one hA₀.ne']; norm_num
      rw [← hPow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)

variable {ι : Type*} [Fintype ι]

theorem selected_generation_price {η ζ : Measure Level} [IsFiniteMeasure ζ] (C : ι → Set Level)
    {x : Level×Level → ℝ} (hx : Measurable x) {r A D₀ : ℝ} (hA : 1 ≤ A) (hD₀ : 0 ≤ D₀) (d i : ℕ)
    (f : Level×Level → ℝ)
    (hF : ∀ j < recoveryDepth A, Integrable f (selectedPairList (orderedGeneration η C j) x ζ r A d i) ∧
      (∫ z,f z ∂selectedPairList (orderedGeneration η C j) x ζ r A d i) ≤ D₀) :
    (∫ z,f z ∂selectedPairList (orderedPairs η C (recoveryDepth A)) x ζ r A d i) ≤
      41*(1+Real.log A)*D₀ := by
  rw [selectedPairList_ordered_sum η C _ x ζ r A d i hx,
    integral_finsetSum_measure (fun j hj => (hF j (Finset.mem_range.mp hj)).1)]
  calc
    _ ≤ ∑ _j ∈ Finset.range (recoveryDepth A), D₀ := Finset.sum_le_sum fun j hj => (hF j (Finset.mem_range.mp hj)).2
    _ = (recoveryDepth A:ℝ)*D₀ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (recoveryDepth_count hA) hD₀

theorem selected_short_rows (D : Trial) (hD : MomentTrial D) {r A v top C₀ Δ : ℝ}
    (F : CDFControls D top C₀ Δ) (hr : 0 < r) (hA : 1 ≤ A) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hC₀ : 0 ≤ C₀) (hΔ : Δ ≤ v) (hρ : D.ρ = r^2*A)
    {w : Level → ℝ} (hw : Measurable w)
    {η ζ : Measure Level} [IsFiniteMeasure ζ] (hη : η ≤ freeMeasure D) (hζ : ∀ᵐ q ∂ζ, q ∈ closedBand D top A v)
    {C : ι → Set Level} (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i)
    (hWeight : ∀ᵐ z ∂orderedPairs η C (recoveryDepth A), D.ρ/2 ≤ w z.2 ∧ w z.2 ≤ 2*D.ρ ∧ |w z.1| ≤ 2*D.ρ)
    {x : Level×Level → ℝ} (hx : Measurable x)
    (hRank : (orderedPairs η C (recoveryDepth A)).map x ≤ (2:ℝ≥0∞) • volume.restrict (Ioo 0 (ζ.real univ)))
    (d i p : ℕ) (hEnd : 2*upperRankShift r A d ≤ v/upperGrowth A i)
    {G : ℝ} (hG : 4+24*C₀ ≤ G)
    (hU : (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hRows : let H := rankWidth r A
      let V := integratedVariance D η
      let b := r*A^(49/50:ℝ)
      let M := clockMass D.N D.β D.ρ
      let f := shortCovarianceDifference D H w
      ∀ j < recoveryDepth A,
        (∫ z,f z ∂selectedPairList (orderedGeneration η C j) x ζ r A d i) ≤ G*(1+Real.log A)^p*
          (H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M)) :
    let H := rankWidth r A
    let V := integratedVariance D η
    let b := r*A^(49/50:ℝ)
    let M := clockMass D.N D.β D.ρ
    let f := shortCovarianceDifference D H w
    (∫ z,f z ∂orderedPairs η C (recoveryDepth A)) ≤ 13*G*r^4*A^(-(1/1000:ℝ))+
      82*G*(1+Real.log A)^(p+1)*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M) := by
  let J := recoveryDepth A
  let H := rankWidth r A
  let V := integratedVariance D η
  let b := r*A^(49/50:ℝ)
  let M := clockMass D.N D.β D.ρ
  let f := shortCovarianceDifference D H w
  let π := orderedPairs η C J
  let P := r^4*A^(-(1/1000:ℝ))
  let E := H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M
  let R := scheduledRanks ζ r A d i
  let μ := volume.restrict (Ioo 0 (ζ.real univ))
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  obtain ⟨hMarg,hLate⟩ := orderedPairs_marginals hC hd hCover J
  have hEarly : π.map Prod.snd ≤ η := (Measure.le_add_right le_rfl).trans_eq hMarg
  let _ : IsFiniteMeasure π := by
    have he := (hEarly univ).trans_lt (measure_lt_top _ _)
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at he
    exact ⟨he⟩
  have hH : 0 ≤ H := by unfold H rankWidth; positivity
  have hW : ∀ᵐ z ∂π, |w z.1| ≤ 2*D.ρ ∧ |w z.2| ≤ 2*D.ρ := hWeight.mono fun _ h =>
    ⟨h.2.2,(abs_of_nonneg ((half_pos hD.2.2.1).le.trans h.1)).trans_le h.2.1⟩
  have hf : Integrable f π := shortCovarianceDifference_integrable D hD.2.2.1 hH hw hW
  have hDifference := selectedPairList_difference D hD.2.2.1 hH π hEarly hLate (r:=r) (A:=A) (d:=d) (i:=i) hx hRank hw hW
  have hBad : 4*D.ρ*H^2*μ.real Rᶜ ≤ G*P := by
    have hν := scheduled_rank_discard F hr hA hv hΔ hζ hEnd
    rw [hρ]
    refine (mul_le_mul_of_nonneg_left hν (by positivity : 0 ≤ 4*(r^2*A)*H^2)).trans
      ((ordered_rank_discard_scale hr hA hv₁ hC₀ i).trans ?_)
    simpa only [P,mul_assoc] using mul_le_mul_of_nonneg_right hG (show 0 ≤ P by unfold P; positivity)
  have hTail : D.ρ*(∫ q, clipTailAt D H q ∂η) ≤ G*P := by
    rw [hρ]
    simpa only [P,H,mul_assoc] using ordered_tail_scale hr hA hU
  have hPos : 0 ≤ G*(1+Real.log A)^p*E := by
    have hLog := Real.log_nonneg hA
    have hG₀ : 0 ≤ G := (by positivity : 0 ≤ 4+24*C₀).trans hG
    have hV : 0 ≤ V := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hM : 0 < M := Energy.clockMass_pos D hD.2.2.1
    unfold E b
    positivity
  have hSel : (∫ z,f z ∂selectedPairList π x ζ r A d i) ≤ 41*G*(1+Real.log A)^(p+1)*E := by
    refine (selected_generation_price C hx hA hPos d i f (fun j hj => ⟨?_,hRows j hj⟩)).trans_eq ?_
    · exact hf.mono_measure ((selectedPairList_le _ _ _ _ _ _).trans (by
        change orderedGeneration η C j ≤ orderedPairs η C J
        rw [orderedPairs_eq_sum]
        exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_range.mpr hj)))
    · rw [pow_succ]
      ring
  change (∫ z,f z ∂π) ≤ 13*G*r^4*A^(-(1/1000:ℝ))+82*G*(1+Real.log A)^(p+1)*E
  rw [show 13*G*r^4*A^(-(1/1000:ℝ)) = 13*G*P by unfold P; ring]
  change (∫ z,f z ∂π) ≤ 2*(∫ z,f z ∂selectedPairList π x ζ r A d i)+4*D.ρ*H^2*μ.real Rᶜ+
    12*D.ρ*(∫ q,clipTailAt D H q ∂η) at hDifference
  linarith only [hDifference,hSel,hBad,hTail]

end
end SKSharp.UpperFlank
