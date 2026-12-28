module
public import Upper
public import SKUpper.Assemblies.AllSizes
public import QuantitativePaper.VectorInterpolationDefect
public import ExactOrder
public import Oscillation

@[expose] public section

open SKUpper Filter Set

namespace SKSharp
noncomputable section

private theorem tiltRange {t₀ : ℝ} (h : 0 < t₀) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ scheduledTilt n ∈ Ioc (0:ℝ) t₀ := by
  have ht : Tendsto scheduledTilt atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (4/25:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually_lt_const h] with n hn hnt
  exact ⟨hn, Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n)) _, hnt.le⟩

theorem lower_of_oscillation {β : ℝ} (hβ : 1 < β) (h : LowerOscillation β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * radius n^4 ≤ SKMeanBias.finiteBias n β := by
  obtain ⟨t₀,K,hclip,hboth⟩ := native.tilt β hβ
  obtain ⟨b,hb,h1,hcomp⟩ := lowerEndpoints native.secant native.tangent hβ
    (experiments_of_oscillation hβ h) (β*K)
  have hbpos := zero_lt_one.trans hβ
  have hp := zero_lt_one.trans_le h1
  refine ⟨1/b^6,by positivity,?_⟩
  have hk : β*K ≤ b^4 := hb.trans
    (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 4 by decide))
  filter_upwards [hcomp, tiltRange hclip.2.1] with n hi hn
  by_contra! hsmall
  rw [one_div,inv_mul_eq_div] at hsmall
  have hgap := hsmall.le
  apply hi.not_ge
  have hnn := hn.1
  have hh : scheduledTilt n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hrad : 0 < radius n := radius_pos (by omega)
  have hsmall : radius n ^ 4 / b^10 ∈ Ioc (0:ℝ) t₀ := by
    refine ⟨by positivity, (div_le_self (by positivity) (one_le_pow₀ h1)).trans ?_⟩
    rw [← tilt_five]
    exact (pow_le_of_le_one hn.2.1.le hh (by decide : 5 ≠ 0)).trans hn.2.2
  have hg := (hboth n hn.1 _ hsmall).1.2
  change endpointDifference n β (radius n ^ 4 / b^10) / β ≤
    SKMeanBias.finiteBias n β / β + K * (radius n ^ 4 / b^10)^5 at hg
  have hpow : (radius n ^ 4 / b^10)^5 ≤ radius n ^ 4 / b^10 :=
    pow_le_of_le_one hsmall.1.le ((div_le_self (by positivity)
      (one_le_pow₀ h1)).trans (pow_le_one₀ hrad.le (radius_le (by omega)))) (by decide)
  have hk0 : 0 < K := hclip.1
  have hg := hg.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hk0.le))
  have he := (div_le_iff₀ hbpos).mp hg
  rw [add_mul, div_mul_cancel₀ _ hbpos.ne'] at he
  have hp4 : K * (radius n ^ 4 / b^10) * β ≤ radius n ^ 4 / b^6 := by
    calc
      _ = (β*K) * (radius n ^ 4 / b^10) := by ring
      _ ≤ b^4 * (radius n ^ 4 / b^10) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by field_simp
  exact he.trans ((add_le_add hgap hp4).trans_eq (by ring))

theorem upperSteps_of_trials {β : ℝ} (h : SummableTrials β) :
    UpperSteps (fun n => timeSumMinimum n β) := by
  obtain ⟨ε,C,hε,hC,ht⟩ := h
  refine ⟨ε,C,hε,hC,?_⟩
  filter_upwards [ht, eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro x hx hx'
  obtain ⟨D,⟨hN,hB,hX,hS⟩,hc⟩ := hn x hx hx'
  have hx0 := (sq_pos_of_pos (radius_pos hn')).trans_le hx
  let y := min 1 (2*x)
  have hxy : x ≤ y := le_min hx'.le (by linarith)
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨hx0.le.trans hxy, min_le_left _ _⟩
  have hsec := (native.secant D).2 (hX ▸ hx0) y ⟨hX ▸ hxy, hy.2⟩
  have hmin : fieldMinimum D.N D.β y D.s ≤ fieldFunctional D.N D.β y D.s D.profile.val :=
    fieldMinimum_le_trial {D with ρ := y, timeRange := hy}
  have hgain := (sub_le_sub hmin le_rfl).trans hsec
  rw [hN,hB,hX] at hgain hc
  conv_lhs at hgain => lhs; rw [hS]
  have hD : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hxy' : y-x ≤ x := by unfold y; linarith [min_le_right (1:ℝ) (2*x)]
  have hgain' := hgain.trans
    (mul_le_mul_of_nonneg_right hxy' (by positivity : 0 ≤ β^2 / 4 * defect D))
  change _ - fieldMinimum n β x (scheduledFloor n β) + _ ≤ _ at hc
  change fieldMinimum n β y (scheduledFloor n β) - fieldMinimum n β x (scheduledFloor n β) ≤
    C * pressureBudget n * (x / hardStart n)^(-ε)
  linarith only [hc, hgain']

theorem upper_of_trials {β : ℝ} (hβ : 1 < β) (h : SummableTrials β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, SKMeanBias.finiteBias n β ≤ C * radius n ^ 4 := by
  refine eventualUpper (f := fun n => timeSumMinimum n β) (zero_lt_one.trans hβ)
    ?_ ?_ (upperSteps_of_trials h)
  · obtain ⟨C,_,hC,_,N,hN⟩ := native.initial β hβ
    refine ⟨C^2,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨ha,_,hb,hc⟩ := hN n hn
    change timeSumMinimum n β (hardStart n) - timeSumMinimum n β 0 ≤
      (n:ℝ)⁻¹ + C^2 * pressureBudget n
    linarith only [ha,hb,hc]
  · obtain ⟨t₀,K,hclip,hboth⟩ := native.tilt β hβ
    refine ⟨K,hclip.1,?_⟩
    filter_upwards [tiltRange hclip.2.1] with n hn
    exact (hboth n hn.1 _ hn.2).2.2

theorem exactOrder_of_inputs (β : ℝ) (hβ : 1 < β)
    (localTest : LowerOscillation β) (middle : MiddleVariance β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * (n:ℝ)^(-(4/5:ℝ)) ≤ SKMeanBias.finiteBias n β ∧
      SKMeanBias.finiteBias n β ≤ C * (n:ℝ)^(-(4/5:ℝ)) := by
  refine allSizes (gap := fun n => SKMeanBias.finiteBias n β) ?_
    (lower_of_oscillation hβ localTest)
    (upper_of_trials hβ (trials_of_variance hβ middle))
  intro n hn
  have hpos : 0 < n := by omega
  obtain ⟨_,ha,h⟩ := SKMeanBias.finiteGapFloor_of_native β hβ n hpos
  exact ha.trans_le (h n hpos le_rfl)

end
end SKSharp
