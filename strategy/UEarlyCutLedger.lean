module
public import UEarlyCutNoise
public import UEarlyCutError

@[expose] public section

open MeasureTheory SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem earlyCutDecay_nonneg {A Z : ℝ} (hA : 0 ≤ A) (hZ : 0 ≤ Z) :
    0 ≤ earlyCutDecay A Z := by unfold earlyCutDecay; positivity

theorem earlyCutDecay_le_one {A Z : ℝ} (hA : 1 ≤ A) (hZ : 1 ≤ Z) :
    earlyCutDecay A Z ≤ 1 := by
  unfold earlyCutDecay
  calc
    _ ≤ 1*Z^(-(1/9:ℝ)) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hZ (by norm_num)

theorem earlyCutDecay_cube {A Z : ℝ} (hA : 0 ≤ A) (hZ : 0 ≤ Z) :
    (earlyCutDecay A Z)^3 = A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)) := by
  unfold earlyCutDecay
  rw [mul_pow,← Real.rpow_natCast (A^(-(1/750:ℝ))) 3,← Real.rpow_mul hA,
    ← Real.rpow_natCast (Z^(-(1/9:ℝ))) 3,← Real.rpow_mul hZ]
  norm_num

private theorem cubeRoot_nat_pow {x : ℝ} (hx : 0 ≤ x) : (x^3)^(1/3:ℝ) = x := by
  rw [← Real.rpow_natCast x 3,← Real.rpow_mul hx]
  norm_num

def earlyCutNoise (v H M c : ℝ) : ℝ :=
  (1024*c/(M*v))*Real.log (1+2*v*H^2*(M*v)/(512*c))+
    (1024/(M*v))*Real.log (1+2*v*H^2*(M*v)/512)

def earlyCutUniversal : ℝ := (512:ℝ)*4^(2/3:ℝ)

def earlyCutCoefficient (W : ℝ) : ℝ :=
  4*(1+earlyCutUniversal)*W+(4*(1+earlyCutUniversal)*W)^(3/2:ℝ)

set_option maxHeartbeats 2300000 in
theorem early_cut_shell_ledger (D : Trial) (hD : MomentTrial D) {i : ℕ}
    {η : Measure Level} (hη : η ≤ freeMeasure D)
    {Z L G e τ c W : ℝ} (hZ : 1 ≤ Z) (hL : 0 ≤ L)
    (hG : 0 ≤ G) (he : 0 ≤ e) (hτ : 0 < τ) (hW : 0 ≤ W)
    (hA : 1 ≤ D.ρ/hardStart D.N)
    (hClip :
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      (∫ q, clippedPhysicalVarianceAt D (H^2) q ∂η) ≤
        earlyCutNoise v H M c+earlyCutUniversal*(M*v)^(-(2/3:ℝ))*
          (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ)))
    (hNoise :
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let H := rankWidth r A
      let v := bandValue D.s i
      let M := clockMass D.N D.β D.ρ
      D.ρ*earlyCutNoise v H M c ≤ W*pressureBudget D.N*earlyCutDecay A Z)
    (hGood :
      let A := D.ρ/hardStart D.N
      let v := bandValue D.s i
      2*A*L^2/v ≤ W^3*(earlyCutDecay A Z)^3)
    (hBad :
      let A := D.ρ/hardStart D.N
      let X := D.ρ*integratedVariance D η/pressureBudget D.N
      A*G^2*(e/τ) ≤ W^3*(earlyCutDecay A Z)^3*(1+X)) :
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    let H := rankWidth r A
    D.ρ*integratedVariance D η ≤
      2*(D.ρ*(∫ q, clipTailAt D H q ∂η))+
        earlyCutCoefficient W*pressureBudget D.N*earlyCutDecay A Z := by
  intro r A H
  let M := clockMass D.N D.β D.ρ
  let v := bandValue D.s i
  let C := earlyCutUniversal
  let P := pressureBudget D.N
  let S := integratedVariance D η
  let T := D.ρ*(∫ q, clipTailAt D H q ∂η)
  let X := D.ρ*S/P
  let d := earlyCutDecay A Z
  let w := (1+C)*W*d
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hη
  have hr := radius_pos D.positiveSize
  have hρ := hD.2.2.1
  have hAp := zero_lt_one.trans_le hA
  have hv := Geometry.bandValue_pos D i
  have hH : 0 ≤ H := by unfold H rankWidth; positivity
  have hP : 0 < P := pow_pos hr 4
  have hD' : 0 ≤ d := earlyCutDecay_nonneg hAp.le (zero_le_one.trans hZ)
  have hC : 0 ≤ C := by unfold C earlyCutUniversal; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hX : 0 ≤ X := div_nonneg
    (mul_nonneg hρ.le (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)) hP.le
  have hρA : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  have hM' := physical_clockMass (D := D) D.positiveSize rfl
  have hM : r^(-(3:ℝ))*A ≤ M := by
    change r^(-(3:ℝ))*A ≤ clockMass D.N D.β D.ρ
    rw [hM',Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
    change (r^3)⁻¹*A ≤ D.β^2*A/r^3
    have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ (le_of_lt hD.2.1) : 1 ≤ D.β^2) hAp.le
    rw [one_mul] at hB
    exact (show (r^3)⁻¹*A = A/r^3 by ring).le.trans
      (div_le_div_of_nonneg_right hB (by positivity))
  have hShape := cut_sublevel_normalization hr hAp hM hv hL hG (div_nonneg he hτ.le)
  have hGood' : (2*A*L^2/v)^(1/3:ℝ) ≤ W*d := by
    calc
      _ ≤ (W^3*d^3)^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) hGood (by norm_num)
      _ = _ := by rw [← mul_pow,cubeRoot_nat_pow (by positivity)]
  have hBad' : (A*G^2*(e/τ))^(1/3:ℝ) ≤ W*d*(1+X)^(1/3:ℝ) := by
    calc
      _ ≤ (W^3*d^3*(1+X))^(1/3:ℝ) := Real.rpow_le_rpow (by positivity) hBad (by norm_num)
      _ = _ := by rw [← mul_pow,Real.mul_rpow (by positivity) (by positivity),cubeRoot_nat_pow (by positivity)]
  have hInt := ((physicalTraceDecompositionV3 D hρ).varianceIntegrable).mono_measure hη
  have hCl : Integrable (clippedPhysicalVarianceAt D (H^2)) η := by
    apply Integrable.of_bound (clippedPhysicalVariance_measurable D _).aestronglyMeasurable (H^2)
    exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using clipped_nonneg_bound D (sq_nonneg H) q
  have hTail := clipTailAt_integrable D H η
  have hSand := integral_mono hInt (hCl.add hTail) (fun q => (clipped_variance_sandwich D hH q).2)
  change S ≤ ∫ q, clippedPhysicalVarianceAt D (H^2) q+clipTailAt D H q ∂η at hSand
  rw [integral_add hCl hTail] at hSand
  have hMain : D.ρ*S ≤ T+P*(w*(1+(1+X)^(1/3:ℝ))) := by
    have hPay := mul_le_mul_of_nonneg_left (hSand.trans (add_le_add hClip le_rfl)) hρ.le
    have hNorm := add_le_add hNoise (hShape.trans (mul_le_mul_of_nonneg_left
      (add_le_add hGood' hBad') (show 0 ≤ C*r^4 by positivity)))
    rw [← hρA] at hNorm
    change D.ρ*earlyCutNoise v H M c+D.ρ*(C*(M*v)^(-(2/3:ℝ))*
      (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ))) ≤
        W*P*d+C*P*(W*d+W*d*(1+X)^(1/3:ℝ)) at hNorm
    change D.ρ*S ≤ D.ρ*(earlyCutNoise v H M c+C*(M*v)^(-(2/3:ℝ))*
      (L^(2/3:ℝ)*(2*v)^(1/3:ℝ)+(G*v)^(2/3:ℝ)*(e/τ)^(1/3:ℝ))+
      (∫ q, clipTailAt D H q ∂η)) at hPay
    rw [mul_add,mul_add D.ρ] at hPay
    have hPay' := hPay.trans (add_le_add hNorm le_rfl)
    change D.ρ*S ≤ (W*P*d+C*P*(W*d+W*d*(1+X)^(1/3:ℝ)))+T at hPay'
    unfold w
    nlinarith only [hPay',mul_nonneg (mul_nonneg hW hD')
      (mul_nonneg hP.le (Real.rpow_nonneg (show 0 ≤ 1+X by positivity) (1/3:ℝ)))]
  have hXR : X ≤ T/P+w*(1+(1+X)^(1/3:ℝ)) := by
    change (D.ρ*S)/P ≤ _
    rw [div_le_iff₀ hP,add_mul,div_mul_cancel₀ _ hP.ne']
    exact hMain.trans_eq (by ring)
  have hT : 0 ≤ T := mul_nonneg hρ.le (integral_nonneg fun q => by
    unfold clipTailAt
    exact integral_nonneg fun z => by split_ifs <;> positivity)
  have hb := early_cut_cube_absorption hX (div_nonneg hT hP.le) hw hXR
  have hD32 : d^(3/2:ℝ) ≤ d := (Real.rpow_le_rpow_of_exponent_ge' hD'
    (earlyCutDecay_le_one hA hZ) (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
  have hW32 : (4*w)^(3/2:ℝ) ≤ (4*(1+C)*W)^(3/2:ℝ)*d := by
    change (4*((1+C)*W*d))^(3/2:ℝ) ≤ _
    rw [show 4*((1+C)*W*d) = (4*(1+C)*W)*d by ring,Real.mul_rpow (by positivity) hD']
    exact mul_le_mul_of_nonneg_left hD32 (by positivity)
  have hPaid := mul_le_mul_of_nonneg_right (hb.trans (add_le_add (le_refl (2*(T/P)+4*w)) hW32)) hP.le
  have hXP : X*P=D.ρ*S := div_mul_cancel₀ _ hP.ne'
  rw [hXP] at hPaid
  change D.ρ*S ≤ 2*T+earlyCutCoefficient W*P*d
  refine hPaid.trans_eq ?_
  unfold earlyCutCoefficient w
  change (2*(T/P)+4*((1+C)*W*d)+(4*(1+C)*W)^(3/2:ℝ)*d)*P =
    2*T+(4*(1+C)*W+(4*(1+C)*W)^(3/2:ℝ))*P*d
  rw [add_mul,add_mul,mul_assoc (2:ℝ) (T/P),div_mul_cancel₀ _ hP.ne']
  ring

end
end SKSharp.UpperFlank
