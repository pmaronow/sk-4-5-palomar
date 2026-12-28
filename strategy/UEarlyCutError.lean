module
public import UEarlyCutScale
public import UEarlyMeanInput
public import UCapMismatch
public import UHardMismatchPrice

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

private theorem early_cut_error_term {r A Z a z γ : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (ha : 1+a-γ ≤ -(1/250:ℝ)) (hz : z-5/2 ≤ -(1/3:ℝ)) :
    A*(r^3*A^a*Z^z)/(r^3*A^γ*Z^(5/2:ℝ)) ≤ A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)) := by
  have hAp := zero_lt_one.trans_le hA
  have hZp := zero_lt_one.trans_le hZ
  have hEq : A*(r^3*A^a*Z^z)/(r^3*A^γ*Z^(5/2:ℝ)) =
      (A*A^a/A^γ)*(Z^z/Z^(5/2:ℝ)) := by field_simp
  rw [hEq]
  conv_lhs => lhs; lhs; lhs; rw [← Real.rpow_one A]
  rw [← Real.rpow_add hAp,← Real.rpow_sub hAp,← Real.rpow_sub hZp]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hA ha)
    (Real.rpow_le_rpow_of_exponent_le hZ hz) (Real.rpow_nonneg hZp.le _) (Real.rpow_nonneg hAp.le _)

theorem early_cut_bad_cube {r A Z F G X e γ : ℝ}
    (hr : 0 < r) (hA : 1 ≤ A) (hZ : 1 ≤ Z) (hF : 0 ≤ F) (hX : 0 ≤ X)
    (hγ : (499/500:ℝ) ≤ γ)
    (hErr : e ≤ F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2)) :
    let τ := r^3*A^γ*Z^(5/2:ℝ)
    A*G^2*(e/τ) ≤ (2*G^2*F)*(A^(-(1/250:ℝ))*Z^(-(1/3:ℝ)))*(1+X) := by
  intro τ
  have hAp := zero_lt_one.trans_le hA
  have hZp := zero_lt_one.trans_le hZ
  have hτ : 0 < τ := by unfold τ; positivity
  let d := A^(-(1/250:ℝ))*Z^(-(1/3:ℝ))
  have h₁ := early_cut_error_term (γ := γ) (a := -(7/1000:ℝ)) (z := 0) hr hA hZ
    (by linarith only [hγ]) (by norm_num)
  have h₂ := early_cut_error_term (γ := γ) (a := -(1/50:ℝ)) (z := 1) hr hA hZ
    (by linarith only [hγ]) (by norm_num)
  have h₃ := early_cut_error_term (γ := γ) (a := -(10:ℝ)) (z := 2) hr hA hZ
    (by linarith only [hγ]) (by norm_num)
  rw [Real.rpow_zero,mul_one] at h₁
  rw [Real.rpow_one] at h₂
  rw [Real.rpow_two] at h₃
  calc
    _ ≤ A*G^2*((F*r^3*(A^(-(7/1000:ℝ))+A^(-(1/50:ℝ))*Z*X+A^(-(10:ℝ))*Z^2))/τ) := by gcongr
    _ = G^2*F*((A*(r^3*A^(-(7/1000:ℝ)))/τ)+(A*(r^3*A^(-(1/50:ℝ))*Z)/τ)*X+
          (A*(r^3*A^(-(10:ℝ))*Z^2)/τ)) := by ring
    _ ≤ G^2*F*(d+d*X+d) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ hX)) h₃)
        (by positivity)
    _ ≤ _ := by
      change _ ≤ 2*G^2*F*d*(1+X)
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg G) hF)
        (mul_nonneg (show 0 ≤ d by unfold d; positivity) hX)]

set_option maxHeartbeats 3500000 in

theorem early_clockMismatch_price (O : Trial) (μ : Profile O.s)
    (ho : Ordinary O) (hp : Penalized (atProfile O μ) (trialCenter O))
    (hN : 2 ≤ O.N) (hρ : hardStart O.N ≤ O.ρ)
    (clock : VarianceClockGeometry (atProfile O μ))
    {η : Measure Level} (hη : η ≤ freeMeasure (atProfile O μ)) :
    let D := atProfile O μ
    let r := radius D.N
    let A := D.ρ/hardStart D.N
    Integrable (nearClockMismatch D) η ∧
    (∫ q, |nearClockMismatch D q| ∂η) ≤ 64*r^3*A^(-(3/250:ℝ)) := by
  intro D r A
  have hr := radius_pos D.positiveSize
  have hR : 0 < D.ρ := hp.1
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos hr)).2 hρ
  have hAp := zero_lt_one.trans_le hA
  have hRel : D.ρ = r^2*A := by
    change D.ρ = r^2*(D.ρ/r^2)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  let E := nearClockMismatch D
  let qerr := fun q : Level => expectedSelfOverlap D q-(q:ℝ)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ hη
  have hI := (physicalTraceDecompositionV3 D hR).mismatchIntegrable
  have hInt : Integrable (fun q => E q^2) (freeMeasure D) := by
    have h : (fun q => E q^2) = fun q => (fieldSpeed D.β D.ρ/scalarSpeed D)^2*(qerr q)^2 := by
      funext q; exact mul_pow _ _ _
    rw [h]
    exact hI.const_mul _
  have hB := trialCenterMismatch O μ ho hp
  have hC := centerPrice O hρ
  change rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) ≤ 1018*(r^2*A^(-(253/125:ℝ))) at hC
  have h₂ : (∫ q, E q^2 ∂η) ≤ (64*r^3*A^(-(3/250:ℝ)))^2 := by
    calc
      _ ≤ ∫ q, E q^2 ∂freeMeasure D := integral_mono_measure hη (.of_forall fun _ => sq_nonneg _) hInt
      _ ≤ ∫ q, (2*D.ρ)^2*(qerr q)^2 ∂freeMeasure D := by
        apply integral_mono hInt (hI.const_mul _)
        intro q
        have h := pow_le_pow_left₀ (abs_nonneg _) (nearClockMismatch_abs_le (D := D) hN clock q) 2
        simpa only [mul_pow,sq_abs] using h
      _ ≤ (2*D.ρ)^2*(1018*(r^2*A^(-(253/125:ℝ)))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hB.trans hC) (sq_nonneg _)
      _ ≤ _ := by
        rw [hRel,mul_pow,mul_pow,mul_pow (64*r^3) (A^(-(3/250:ℝ))),
          ← Real.rpow_natCast (A^(-(3/250:ℝ))) 2,
          ← Real.rpow_mul hAp.le]
        have hExp : A^2*A^(-(253/125:ℝ)) = A^(-(3/125:ℝ)) := by
          rw [← Real.rpow_natCast A 2,← Real.rpow_add hAp]
          norm_num
        ring_nf
        norm_num only [show -(3/250:ℝ)*2=-(3/125:ℝ) by norm_num]
        have hPos := mul_nonneg (pow_nonneg hr.le 6) (Real.rpow_nonneg hAp.le (-(3/125:ℝ)))
        nlinarith only [congrArg (fun z => r^6*z) hExp,hPos]
  have hTot : freeMeasure D univ ≤ 1 := by
    rw [freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)
  have hMass : η.real univ ≤ 1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((hη univ).trans hTot)
  have hm := (nearClockMismatch_measurable D).abs.aestronglyMeasurable (μ := η)
  have hMem : MemLp (fun q => |E q|) 2 η := (memLp_two_iff_integrable_sq hm).2
    (by simpa only [sq_abs] using hInt.mono_measure hη)
  have hI₁ : Integrable E η := integrable_norm_iff (nearClockMismatch_measurable D).aestronglyMeasurable |>.1
    (by simpa only [Real.norm_eq_abs] using hMem.integrable (by norm_num))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := η) Real.HolderConjugate.two_two
    (f := fun q => |E q|) (g := fun _ => (1:ℝ)) (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ => zero_le_one) (by simpa only [ENNReal.ofReal_ofNat] using hMem) (memLp_const _)
  simp only [mul_one,Real.rpow_two,sq_abs,one_pow,integral_const,smul_eq_mul,← Real.sqrt_eq_rpow] at hH
  have hRoot : Real.sqrt (∫ q, E q^2 ∂η) ≤ 64*r^3*A^(-(3/250:ℝ)) :=
    (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hI₁,hH.trans ((mul_le_mul hRoot ((Real.sqrt_le_sqrt hMass).trans_eq Real.sqrt_one)
    (Real.sqrt_nonneg _) (by positivity)).trans_eq (mul_one _))⟩

end
end SKSharp.UpperFlank
