module
public import UShortClippedPairVariance
public import UShortEnergyAggregate

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper SKUpper

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Path

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem raw_mixed_integrand {T : Type*} [MeasurableSpace T] (D : Trial)
    {q t : T → Level} (hq : Measurable q) (ht : Measurable t) (W : ℝ) (j : ℕ) :
    Measurable (fun z : T×Sample D => rawInnovation D (q z.1) z.2*(rawPlanted D (t z.1) z.2/W)^j) := by
  let Q (z : T×Sample D) : Level×Sample D := (q z.1,z.2)
  let T₀ (z : T×Sample D) : Level×Sample D := (t z.1,z.2)
  have hQ : Measurable Q := (hq.comp measurable_fst).prodMk measurable_snd
  have hT : Measurable T₀ := (ht.comp measurable_fst).prodMk measurable_snd
  exact ((rawInnovation_joint D).comp hQ).mul (((((rawPlanted_joint D).comp hT).div_const W)).pow_const j)

theorem weightedMixedMoment_raw {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) (W : ℝ) (j : ℕ) :
    weightedMixedMoment D χ q t W j =
      ∫ z, ∫ p,rawInnovation D (q p) z*(rawPlanted D (t p) z/W)^j ∂χ ∂physicalLaw D := by
  let F (z : Sample D) := ∫ p,rawInnovation D (q p) z*(rawPlanted D (t p) z/W)^j ∂χ
  have hf : Measurable F := (raw_mixed_integrand D hq ht W j).stronglyMeasurable.integral_prod_left'.measurable
  rw [weightedMixedMoment_iterated D χ hq ht W j]
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (Thermal.integralCompletion (physicalLaw D) hf)
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  let z₀ : Sample D := z
  change innovation D (q p) z*(Y D (t p) z/W)^j =
    rawInnovation D (q p) z₀*(rawPlanted D (t p) z₀/W)^j
  exact congrArg₂ (fun x y : ℝ => x*(y/W)^j) rfl (Path.Y_eq D (t p) z)

theorem mixed_pair_energy_read (D : Trial)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ] {W H : ℝ} (hW : 0 < W) :
    (∫ z,8*(∫ p, (rawPlanted D p.2 z)^2*rawInnovation D p.1 z+
        H^2*rawInnovation D p.2 z ∂χ) ∂physicalLaw D) =
      8*(W^2*weightedMixedMoment D χ Prod.fst Prod.snd W 2+
        H^2*weightedMixedMoment D χ Prod.snd Prod.fst W 0) := by
  let P : Measure (Sample D) := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let F (p : Level×Level) (z : Sample D) := (rawPlanted D p.2 z)^2*rawInnovation D p.1 z
  let G (p : Level×Level) (z : Sample D) := rawInnovation D p.2 z
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun z : (Level×Level)×Sample D => (rawPlanted D z.1.2 z.2)^2*rawInnovation D z.1.1 z.2)
    simpa only [div_one,mul_comm] using
      raw_mixed_integrand D (T:=Level×Level) measurable_fst measurable_snd 1 2
  have hGm : Measurable (Function.uncurry G) := by
    change Measurable (fun z : (Level×Level)×Sample D => rawInnovation D z.1.2 z.2)
    simpa only [pow_zero,mul_one] using
      raw_mixed_integrand D (T:=Level×Level) measurable_snd measurable_fst 1 0
  have hFb p z : ‖F p z‖ ≤ 64 := by
    unfold F
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (rawPlanted_bound D _ _) 2)
      (rawInnovation_bound D _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hGb p z : ‖G p z‖ ≤ 4 := rawInnovation_bound D _ _
  have hFi : Integrable (Function.uncurry F) (χ.prod P) :=
    Integrable.of_bound hFm.aestronglyMeasurable 64 (.of_forall fun z => hFb z.1 z.2)
  have hGi : Integrable (Function.uncurry G) (χ.prod P) :=
    Integrable.of_bound hGm.aestronglyMeasurable 4 (.of_forall fun z => hGb z.1 z.2)
  have hFS (z : Sample D) : Integrable (fun p => F p z) χ :=
    Integrable.of_bound (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      64 (.of_forall fun p => hFb p z)
  have hGS (z : Sample D) : Integrable (fun p => G p z) χ :=
    Integrable.of_bound (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      4 (.of_forall fun p => hGb p z)
  have hFG (z : Sample D) :
      (∫ p,F p z+H^2*G p z ∂χ) = (∫ p,F p z ∂χ)+H^2*(∫ p,G p z ∂χ) := by
    rw [integral_add (hFS z) ((hGS z).const_mul _),integral_const_mul]
  have hFRead :
      (∫ z,∫ p,F p z ∂χ ∂P) = W^2*weightedMixedMoment D χ Prod.fst Prod.snd W 2 := by
    rw [weightedMixedMoment_raw D χ measurable_fst measurable_snd,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    change (∫ p,F p z ∂χ) = W^2*(∫ p,rawInnovation D p.1 z*(rawPlanted D p.2 z/W)^2 ∂χ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by unfold F; field_simp [hW.ne']
  have hGRead :
      (∫ z,∫ p,G p z ∂χ ∂P) = weightedMixedMoment D χ Prod.snd Prod.fst W 0 := by
    rw [weightedMixedMoment_raw D χ measurable_snd measurable_fst]
    simp only [pow_zero,mul_one,G]
    rfl
  change (∫ z,8*(∫ p,F p z+H^2*G p z ∂χ) ∂P) = _
  simp_rw [hFG]
  have hFi' : Integrable (fun z : Sample D => ∫ p,F p z ∂χ) P := hFi.integral_prod_right
  have hGi' : Integrable (fun z : Sample D => ∫ p,G p z ∂χ) P := hGi.integral_prod_right
  rw [integral_const_mul,integral_add hFi' (hGi'.const_mul _),integral_const_mul,hFRead,hGRead]

theorem physical_clipped_pair_price (D : Trial) (hD : MomentTrial D)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ]
    (h₁ : χ.map Prod.fst ≤ freeMeasure D) (h₂ : χ.map Prod.snd ≤ freeMeasure D)
    {v W H A L : ℝ} (hv : 0 < v) (hA : 1 ≤ A) (hW : 0 < W) (hH : 0 ≤ H) (hHW : H ≤ W)
    (hCar : ∀ᵐ p ∂χ, p.2 ∈ pinCarrier D v) (hMass : χ.real univ ≤ 2*v)
    (hMixed : weightedMixedMoment D χ Prod.fst Prod.snd W 2 ≤ L*A^(1/200:ℝ)/(clockMass D.N D.β D.ρ))
    {w : Level×Level → ℝ} (hw : Measurable w) (hWgt : ∀ p, |w p| ≤ 1) :
    variance (fun z => ∫ q,w q*SKUpper.clip H (rawPlanted D q.1 z)*rawPlanted D q.2 z ∂χ) (physicalLaw D) ≤
      (8*(L+8))*W^2*A^(1/200:ℝ)/(clockMass D.N D.β D.ρ) := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := Energy.clockMass_pos D hD.2.2.1
  have hV := physical_clipped_pair_variance D hD.1 hD.2.2.1 χ h₁ h₂ hw hWgt hH
  rw [mixed_pair_energy_read D χ hW] at hV
  have hAt : weightedMixedMoment D χ Prod.snd Prod.fst W 0 ≤ 8/M := by
    refine (pair_innovation_mass D hD χ measurable_snd measurable_fst hv hCar (W:=W)).trans ?_
    change (4/(M*v))*χ.real univ ≤ 8/M
    exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by
      field_simp [hM.ne',hv.ne']
      norm_num)
  have hH' : H^2*(8/M) ≤ W^2*A^(1/200:ℝ)*(8/M) :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hH hHW 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hA (by norm_num)))) (by positivity)
  refine hV.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hMixed (sq_nonneg W)) (mul_le_mul_of_nonneg_left hAt (sq_nonneg H)))
    (by norm_num)).trans ?_)
  change 8*(W^2*(L*A^(1/200:ℝ)/M)+H^2*(8/M)) ≤ _
  change _ ≤ 8*(L+8)*W^2*A^(1/200:ℝ)/M
  calc
    _ ≤ 8*(W^2*(L*A^(1/200:ℝ)/M)+W^2*A^(1/200:ℝ)*(8/M)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hH') (by norm_num)
    _ = _ := by ring

end
end SKSharp.UpperFlank
