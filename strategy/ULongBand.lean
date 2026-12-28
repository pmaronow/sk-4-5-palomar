module
public import ULongLocalPrice
public import UCurvatureBin

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1800000 in
theorem long_band_recovery {β far Q Cv Cr kr : ℝ} (hβ : 1 < β)
    (hFar : 0 ≤ far) (hQ : 0 ≤ Q) (hCv : 0 < Cv) (hCr : 0 ≤ Cr) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ D : Trial, D.N = n → D.β = β → MomentTrial D → hardStart D.N ≤ D.ρ →
      D.ρ ≤ 1/2 → (D.N:ℝ)⁻¹ ≤ D.ρ/4 → |responseFactor D| ≤ 1 →
      D.s = scheduledFloor D.N β →
      let A := D.ρ/hardStart D.N
      let r := radius D.N
      let H := rankWidth r A
      let B := r*A^(49/50:ℝ)
      logSize n^B₀ ≤ A →
      VarianceClockGeometry D → VarianceClockMassTransport D →
      ∀ i : ℕ, bandValue D.s i ≤ 1 → ScalarNearBandOn D i far Cv →
      ∀ S : Set Level, MeasurableSet S → S ⊆ (hardNear D i far ∩ freeSupport D) ∩ physicalInterior →
      (∀ q ∈ S, (q:ℝ) ≤ Q*bandValue D.s i) →
      (∀ q ∈ S, varianceMap D q ∉ curvatureSelection D (scalarNearBand D i far) B) →
      (∀ q ∈ S, |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) →
      ∀ η : Measure Level, η ≤ freeMeasure D → (∀ᵐ q ∂η, q ∈ S) →
      ∀ W : ℝ, H ≤ W →
      let F := actualCurvaturePairCell D i S Q far Cv H W B
      (∀ j < recoveryDepth A, ActualOrderedGeometry D η S H W B (orderedGeneration η F j) →
        LongSignedPrice D η A H B Cr kr (orderedGeneration η F j)) →
      D.ρ*integratedVariance D η ≤ 32*pressureBudget D.N*A^(-(1/500:ℝ)) := by
  let K := 2*Q+4*far+2+4*Cv
  have hK : 0 ≤ K := by unfold K; positivity
  have h3Far : 0 ≤ 3*far := mul_nonneg (by norm_num) hFar
  obtain ⟨Cl,kl,hCl,hkl,localPrice⟩ := long_local_costs hβ hK h3Far
  let C₀ := 41*Cr+Cl
  let k₀ := max (kr+1) kl
  have hk₀ : 0 ≤ k₀ := hkl.trans (le_max_right _ _)
  obtain ⟨B₀,hB₀,hLogs⟩ := long_relativeLogs (C:=C₀) hk₀
  refine ⟨B₀,hB₀,?_⟩
  filter_upwards [hLogs,eventually_ge_atTop 3] with n hLog hn
  intro D hN hDB hMom hρ ht hInv hκ hs A r H B hLarge clock mass i hv₁ hNear S hS hSub hQbound hKeep hSurvive
    η hη hηS W hW F hRows
  subst n
  let v := bandValue D.s i
  let P := pressureBudget D.N
  let L := logSize D.N
  let F₀ := C₀*L^k₀
  have hr := radius_pos D.positiveSize
  have hρ₀ := (sq_pos_of_pos hr).trans_le hρ
  have hA := (centerScales D hρ).1
  have hAn := (centerScales D hρ).2.1
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hB : 0 < B := mul_pos hr (Real.rpow_pos_of_pos hA₀ _)
  have hHB : H ≤ B := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hr.le
  have hW₀ := hH.trans_le hW
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hP : 0 < P := pow_pos hr 4
  have hL : 1 ≤ L := upperLogSize_ge_one D.N
  have hL₀ := zero_le_one.trans hL
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hF₀ : 0 ≤ F₀ := mul_nonneg hC₀ (Real.rpow_nonneg hL₀ _)
  have hCount₀ : 41*(1+Real.log A)*(Cr*L^kr) ≤ F₀ := by
    have hLA : 1+Real.log A ≤ L := add_le_add_right
      (Real.log_le_log hA₀ (hAn.trans (by linarith : (D.N:ℝ) ≤ 2+(D.N:ℝ)))) 1
    have hPow : L*L^kr ≤ L^k₀ := by
      calc
        L*L^kr = L^(kr+1) := by
          conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add (zero_lt_one.trans_le hL),add_comm (1:ℝ)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    calc
      _ ≤ 41*L*(Cr*L^kr) := by gcongr
      _ = (41*Cr)*(L*L^kr) := by ring
      _ ≤ (41*Cr)*L^k₀ := mul_le_mul_of_nonneg_left hPow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCl.le) (Real.rpow_nonneg hL₀ _)
  obtain ⟨_,hGeom,hAll⟩ := actualOrderedBand (by omega : 2 ≤ D.N) ht clock mass i
    hQ hFar hCv hH hW₀ hB S hS (fun q hq => (hSub hq).1) hQbound hNear hκ hKeep η hη hηS
  obtain ⟨hPairs,hOwned,hOmit⟩ := hAll (recoveryDepth A)
  obtain ⟨hMeas,hDisj,hCover,hCount,_⟩ := actualPairCells_withCurvature (by omega : 2 ≤ D.N) ht
    clock i hQ hFar hCv hH hW₀ hB S hS (fun q hq => (hSub hq).1) hQbound hNear
  have hCover' : ∀ᵐ q ∂η, q ∈ ⋃ j, F j := by
    have hCov : (⋃ j, F j) = S := hCover
    rwa [hCov]
  have hCount' : (Fintype.card (Fin (actualCurvaturePairCount Q far v Cv H W B)):ℝ) ≤ 1+K*v/H := by
    rw [Fintype.card_fin]
    refine hCount.trans ?_
    have h₁ := div_le_div_of_nonneg_left (mul_nonneg hQ hv.le) hH hW
    have h₂ := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*Cv*v) hH hHB
    change 1+(Q+4*far+2)*v/H+Q*v/W+4*Cv*v/B ≤ _
    calc
      _ ≤ 1+(Q+4*far+2)*v/H+Q*v/H+4*Cv*v/H := add_le_add (add_le_add_right h₁ _) h₂
      _ = _ := by unfold K; ring
  let π := orderedPairs η F (recoveryDepth A)
  have hWgt : ∀ᵐ z ∂π, |multiplierGap D z.1| ≤ 2*D.ρ := hPairs.pair.mono fun z hz => by
    have hz' := actualNearWeight hn hρ₀ hInv z.1 (hSurvive z.1 hz.2.1)
    exact (abs_of_nonneg ((half_pos hρ₀).le.trans hz'.1)).trans_le hz'.2
  have hDom : η ≤ (freeMeasure D).restrict (cdfBand D i) := by
    have hEq := Measure.restrict_eq_self_of_ae_mem (hηS.mono (fun _ hq => (hSub hq).1.1.1))
    exact hEq ▸ Measure.restrict_mono le_rfl hη
  have hCarr : ∀ᵐ q ∂η, q ∈ pinCarrier D v ∧ expectedSelfOverlap D q ≤ (3*far)*v :=
    hηS.mono fun q hq => by
      obtain ⟨⟨hqN,hqS⟩,hqI⟩ := hSub hq
      refine ⟨⟨hqS,hqI,hqN.1.2.1⟩,?_⟩
      exact (mean_le_three_varianceMap D (by omega) ht hqS).trans
        ((mul_le_mul_of_nonneg_left hqN.2 (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring))
  have hLocal := localPrice D hDB hMom hρ (ht.trans (by norm_num)) hs i hv₁ η hDom hCarr
    F hMeas hDisj hCover' hCount' (multiplierGap D) (longGap_measurable D clock) hWgt
  have hLocal' : Cl*L^kl*(P*A^(-(1/250:ℝ))) ≤ F₀*P*A^(-(3/1000:ℝ)) := by
    have hC : Cl ≤ C₀ := by unfold C₀; linarith only [hCr]
    have hF : Cl*L^kl ≤ F₀ :=
      mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
        (Real.rpow_nonneg hL₀ _) hC₀
    calc
      _ ≤ F₀*(P*A^(-(3/1000:ℝ))) :=
        mul_le_mul hF (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP.le)
          (by positivity) hF₀
      _ = _ := by ring
  obtain ⟨hSize,hGain⟩ := hLog A hLarge
  exact longRecovery_of_generations hn (hDB.symm ▸ hβ) hρ hInv clock hη F hCr hCount₀ hSize hGain hSurvive
    (fun j hj => ⟨hGeom j,hRows j hj (hGeom j)⟩) hPairs hOwned hOmit
    (hLocal.trans (add_le_add_right hLocal' _))

end
end SKSharp.UpperFlank
