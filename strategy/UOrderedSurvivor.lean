module
public import UOrderedPrice
public import UOrderedPayScale

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem ordered_survivor_ledger (D : Trial) (hD : MomentTrial D) {v H : ℝ}
    (hv : 0 < v) (hH : 0 ≤ H) {w : Level → ℝ} (hw : Measurable w)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hS : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    {C : ι → Set Level} (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i) (J : ℕ)
    (hWeight : ∀ᵐ z ∂orderedPairs η C J, D.ρ/2 ≤ w z.2 ∧ w z.2 ≤ 2*D.ρ ∧ |w z.1| ≤ 2*D.ρ) :
    let π := orderedPairs η C J
    D.ρ/2*integratedVariance D η ≤ (8/7:ℝ)*(
      (∫ z, shortCovarianceDifference D H w z ∂π)+
      1804*D.ρ*(∫ q, physicalThermalSquare D q ∂η)+905*D.ρ*(∫ q, clipTailAt D H q ∂η)+
      ((J:ℝ)*(Fintype.card ι:ℝ))*(64*D.ρ/(clockMass D.N D.β D.ρ*v))+
      D.ρ/2*H^2*(η-π.map Prod.snd).real univ) := by
  let π := orderedPairs η C J
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  have hρ := hD.2.2.1
  have hMarg := (orderedPairs_marginals hC hd hCover J).1
  have hEarly : π.map Prod.snd ≤ η := (Measure.le_add_right le_rfl).trans_eq hMarg
  let _ : IsFiniteMeasure π := by
    have he := (hEarly univ).trans_lt (measure_lt_top _ _)
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at he
    exact ⟨he⟩
  let w' := fun q => SKUpper.clip (2*D.ρ) (w q)
  have hw' : Measurable w' := (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont _).measurable.comp hw
  have hB (q : Level) : |w' q| ≤ 2*D.ρ :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_abs _ _ (by positivity)
  have hEq : (∫ z, shortOrderedCovariance D H w z ∂π) =
      ∫ z, shortOrderedCovariance D H w' z ∂π := by
    apply integral_congr_ae
    filter_upwards [hWeight] with z hz
    have h := abs_le.mp hz.2.2
    change w z.1*clippedCovarianceAt D H z.1 z.2 = w' z.1*clippedCovarianceAt D H z.1 z.2
    simp only [w',SKUpper.clip,min_eq_right h.2,max_eq_right h.1]
  have hRecover := survivor_variance_recovery D hρ hH hη π hEarly hw hWeight
  rw [hEq] at hRecover
  have hOff := offdiagonal_ordered_price D hD hv hH hw' hB hη hS hC hd hCover J
  change D.ρ/2*integratedVariance D η ≤ _
  linarith only [hRecover,hOff]

def survivorConstant (G K : ℝ) : ℝ := (8/7:ℝ)*(2722*G+5248*shortLogConstant 1*K+1+82*G)

theorem ordered_short_survivor (D : Trial) (hD : MomentTrial D) {r A v : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ D.β) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hWidth : rankWidth r A ≤ v) (hρ : D.ρ = r^2*A)
    (hM : clockMass D.N D.β D.ρ = D.β^2*A/r^3)
    {w : Level → ℝ} (hw : Measurable w)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hS : ∀ᵐ q ∂η, q ∈ pinCarrier D v)
    {C : ι → Set Level} (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (fun i j => Disjoint (C i) (C j))) (hCover : ∀ᵐ q ∂η, q ∈ ⋃ i, C i)
    (hMass : η.real univ ≤ 2*v)
    (hWeight : ∀ᵐ z ∂orderedPairs η C (recoveryDepth A), D.ρ/2 ≤ w z.2 ∧ w z.2 ≤ 2*D.ρ ∧ |w z.1| ≤ 2*D.ρ)
    {G K : ℝ} (hG : 0 ≤ G) (hK : 0 ≤ K) (hCount : (Fintype.card ι:ℝ) ≤ K*(1+v/rankWidth r A))
    (p : ℕ)
    (hT : (∫ q, physicalThermalSquare D q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hU : (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤ G*r^2*A^(-(1001/1000:ℝ)))
    (hAbs : survivorConstant G K*shortLogConstant (p+1)*A^(-(3/200:ℝ)) ≤ 1/4)
    (hRows : let H := rankWidth r A
      let V := integratedVariance D η
      let b := r*A^(49/50:ℝ)
      let M := clockMass D.N D.β D.ρ
      let f := shortCovarianceDifference D H w
      (∫ z, f z ∂orderedPairs η C (recoveryDepth A)) ≤ 13*G*r^4*A^(-(1/1000:ℝ))+
        82*G*(1+Real.log A)^(p+1)*(H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M)) :
    D.ρ*integratedVariance D η ≤
      4*survivorConstant G K*(1+3*shortLogConstant (p+1))*r^4*A^(-(1/1000:ℝ)) := by
  let J := recoveryDepth A
  let H := rankWidth r A
  let V := integratedVariance D η
  let b := r*A^(49/50:ℝ)
  let M := clockMass D.N D.β D.ρ
  let f := shortCovarianceDifference D H w
  let P := r^4*A^(-(1/1000:ℝ))
  let L := (1+Real.log A)^(p+1)
  let E := H*r^3*A^(-(1/100:ℝ))+r^4*A^(-(3/100:ℝ))+b*H*V+H/M
  let g := survivorConstant G K
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  have hH : 0 ≤ H := by unfold H rankWidth; positivity
  have hV : 0 ≤ V := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ E := by unfold E b; have hM₀ := Energy.clockMass_pos D hD.2.2.1; positivity
  have hL : 0 ≤ L := by unfold L; have hLog := Real.log_nonneg hA; positivity
  have hg : 0 ≤ g := by unfold g survivorConstant shortLogConstant; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hPin : ((J:ℝ)*(Fintype.card ι:ℝ))*(64*D.ρ/(M*v)) ≤ (5248*shortLogConstant 1*K)*P := by
    change _ ≤ (5248*shortLogConstant 1*K)*(r^4*A^(-(1/1000:ℝ)))
    unfold M
    rw [hM,hρ]
    simpa only [J,mul_assoc] using ordered_pin_scale hr hA hβ hK hv hWidth hCount
  have hOmit : D.ρ/2*H^2*(η-(orderedPairs η C J).map Prod.snd).real univ ≤ P := by
    rw [hρ]
    exact ordered_omission_scale hr hA hv₁ ((ordered_remainder_scale hC hd hCover hA).trans
      (mul_le_mul_of_nonneg_right hMass (by positivity)))
  have hTherm : D.ρ*(∫ q, physicalThermalSquare D q ∂η) ≤ G*P := by
    rw [hρ]
    simpa only [P,mul_assoc] using ordered_tail_scale hr hA hT
  have hTail : D.ρ*(∫ q, clipTailAt D H q ∂η) ≤ G*P := by
    rw [hρ]
    simpa only [P,H,mul_assoc] using ordered_tail_scale hr hA hU
  have hRow : (∫ z,f z ∂orderedPairs η C J) ≤ 13*G*P+82*G*L*E := by
    simpa only [J,H,V,b,M,f,P,L,E,mul_assoc] using hRows
  have hRecovery := ordered_survivor_ledger D hD hv hH hw hη hS hC hd hCover J hWeight
  change D.ρ/2*V ≤ (8/7:ℝ)*((∫ z,f z ∂orderedPairs η C J)+
    1804*D.ρ*(∫ q, physicalThermalSquare D q ∂η)+905*D.ρ*(∫ q, clipTailAt D H q ∂η)+
    ((J:ℝ)*(Fintype.card ι:ℝ))*(64*D.ρ/(M*v))+
    D.ρ/2*H^2*(η-(orderedPairs η C J).map Prod.snd).real univ) at hRecovery
  have hA0 : 0 ≤ (8/7:ℝ)*(2722*G+5248*shortLogConstant 1*K+1) := by unfold shortLogConstant; positivity
  have hP' : (8/7:ℝ)*(2722*G+5248*shortLogConstant 1*K+1)*P ≤ g*P := by
    unfold g survivorConstant
    apply mul_le_mul_of_nonneg_right _ hP
    linarith only [hG]
  have hE' : (8/7:ℝ)*82*G*(L*E) ≤ g*(L*E) := by
    unfold g survivorConstant
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hL hE)
    linarith only [hA0]
  have hLedger : D.ρ/2*V ≤ g*P+g*L*E := by
    linarith only [hRecovery,hPin,hOmit,hTherm,hTail,hRow,hP',hE']
  change D.ρ*V ≤ _
  rw [hρ]
  refine short_recovery_scale hr hA hβ hg hV (p+1) hAbs ?_
  rw [hρ] at hLedger
  simpa only [P,L,E,M,H,b,hM,mul_assoc] using hLedger

end
end SKSharp.UpperFlank
