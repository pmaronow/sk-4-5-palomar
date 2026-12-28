module
public import UEarlyCutAssembly
public import UEarlyBasePaid

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 2600000 in
theorem early_actual_near_mask {β C k : ℝ} (hβ : 1 < β) (K : Constants β)
    (hC : 1 ≤ C) (hk : 0 ≤ k) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      A ≤ r^(-(7/20:ℝ)) →
      ∀ i : ℕ, A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
      ∀ (η : Measure Level) (short : Bool) (P : Level → ℝ) (T : ℝ), 0 ≤ T →
      EarlyNearMeanInput D η i K.far short C k P →
      (short = false → logSize D.N^k ≤ A^(1/2000:ℝ)) →
      (∫ q, clipTailAt D H q ∂η) ≤ T*r^2*A^(-(1001/1000:ℝ)) →
      let S := earlyNearKeep D i K.far
      MeasurableSet S ∧
        (∀ q ∈ S, |rightCurvature D (varianceMap D q)| ≤ 2*nativeNearHeight D ∧
          |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) ∧
      D.ρ*integratedVariance D (η.restrict Sᶜ) ≤ (G+6*T)*pressureBudget D.N*A^(-(1/2000:ℝ)) := by
  obtain ⟨Cv,hCv,geom⟩ := actualNearGeometry nativeFarInputs.curvature hβ K
  obtain ⟨G,hG,price⟩ := early_near_mask_assembly hβ.le K.positive.2.2.1.le hCv hC hk
  refine ⟨G,hG,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ),price] with n hn hPrice
  intro ρ hρ hρ₁ O hO ho μ hp D r A H hSpan i hv hv₁ η short P T hT hInput hLong hTail S
  have hN : D.N = n := hO.1
  have hB : D.β = β := hO.2.1
  have hR : D.ρ = ρ := hO.2.2.1
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have hρO : hardStart O.N ≤ O.ρ := by rw [hO.1,hO.2.2.1]; exact hρ
  have hr : 0 < r := radius_pos D.positiveSize
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 (by change hardStart D.N ≤ D.ρ; rw [hN,hR]; exact hρ)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hρA : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  obtain ⟨clock,mass⟩ := trialCenterClock O D hρO hN' (hR.symm ▸ hρ₁) hp
  have hMom : MomentTrial D := ⟨hN',hB.symm ▸ hβ,hp.1,(native.slope.1 D (trialCenter O) hp).2⟩
  obtain ⟨hNear,hHeight⟩ := geom D hB hN' clock mass (actualFree_atomless clock mass) i
  have hClock := fun θ (hθ : θ ≤ freeMeasure D) => early_clockMismatch_price O μ ho hp
    (hO.1.symm ▸ hn) hρO clock hθ
  obtain ⟨hMeas,hPoint,hMask⟩ := hPrice D hN hB hMom clock i hNear hHeight hA hSpan hv hv₁ η short P
    hInput hLong hClock
  refine ⟨hMeas,hPoint,hMask.trans ?_⟩
  have hHT := mul_le_mul_of_nonneg_left hTail hMom.2.2.1.le
  have hT' : D.ρ*(∫ q, clipTailAt D H q ∂η) ≤ T*pressureBudget D.N*A^(-(1/1000:ℝ)) := by
    refine hHT.trans_eq ?_
    rw [hρA]
    have hA' : A*A^(-(1001/1000:ℝ)) = A^(-(1/1000:ℝ)) := by
      conv_lhs => lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hA₀]; norm_num
    change r^2*A*(T*r^2*A^(-(1001/1000:ℝ))) = T*r^4*A^(-(1/1000:ℝ))
    linear_combination T*r^4*hA'
  have hT'' := hT'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : -(1/1000:ℝ)≤ -(1/2000))) (show 0 ≤ T*pressureBudget D.N from mul_nonneg hT (pow_nonneg hr.le 4)))
  linarith only [hT'']

end
end SKSharp.UpperFlank
