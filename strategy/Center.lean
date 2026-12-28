module
public import Cap
public import SKUpper.Definitions.Local.VI.TimeSum
public import ExactOrder

@[expose] public section

open MeasureTheory Set SKUpper
namespace SKSharp
noncomputable section

variable {A r n x ρ : ℝ}

def rankWidth (r A : ℝ) := r*A^(1/250:ℝ)
def rankCut (A : ℝ) := A^(-(501/500:ℝ))
def rankSlope (r A : ℝ) :=
  if A ≤ r^(-(7/20:ℝ)) then 2*A^(-(51/50:ℝ)) else 0

def trialCenter (O : Trial) : ℝ → ℝ :=
  let r := endpointWidth O.N
  let A := O.ρ / hardStart O.N
  Cap.center (canonicalFreeRank O) (rankWidth r A) (rankCut A) (rankSlope r A)
    (rampWeight O.N)

theorem leftRankMono (O : Trial) : Monotone (canonicalFreeRank O) := by
  intro x y h
  exact QuantitativeFollowup.parisiQuantile_monotone O.profile.val (add_le_add le_rfl h)

theorem slopeRange (hA : 1 ≤ A) (r : ℝ) :
    rankSlope r A ∈ Icc (0:ℝ) (2*A^(-(51/50:ℝ))) := by
  have ha := zero_lt_one.trans_le hA
  unfold rankSlope
  split
  · exact ⟨by positivity,le_rfl⟩
  · exact ⟨le_rfl,by positivity⟩

theorem centerLog (hA : 1 ≤ A) :
    Real.log ((rankCut A+1)/rankCut A) ≤ 127*A^(1/125:ℝ) := by
  have ha := zero_lt_one.trans_le hA
  have hu : 0 < rankCut A := by unfold rankCut; positivity
  have h1 : rankCut A ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
  rw [Real.log_div (by positivity) hu.ne']
  have h := Real.log_le_sub_one_of_pos (show 0 < rankCut A + 1 by positivity)
  have hh : Real.log (rankCut A) = -(501/500:ℝ)*Real.log A := Real.log_rpow ha _
  linarith only [h,h1,hh,Real.log_le_rpow_div ha.le (by norm_num : (0:ℝ)<1/125),
    Real.one_le_rpow hA (by norm_num : (0:ℝ) ≤ 1/125)]

theorem rampPrice (hA : 1 ≤ A) (hr : 0 < r) :
    2*(rankSlope r A * rankWidth r A)^2 * Real.log ((rankCut A+1)/rankCut A) ≤
      1016 * (r^2*A^(-(253/125:ℝ))) := by
  have ha := zero_lt_one.trans_le hA
  have hh : 0 < rankWidth r A := by unfold rankWidth; positivity
  have ht := slopeRange hA r
  refine (mul_le_mul_of_nonneg_left (centerLog hA) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg ht.1 hh.le) (mul_le_mul_of_nonneg_right ht.2 hh.le) 2)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 127*A^(1/125:ℝ))).trans_eq ?_
  have he : (A^(-(51/50:ℝ)))^2 * (A^(1/250:ℝ))^2 * A^(1/125:ℝ) = A^(-(253/125:ℝ)) := by
    rw [← Real.rpow_mul_natCast ha.le,← Real.rpow_mul_natCast ha.le,
      ← Real.rpow_add ha,← Real.rpow_add ha]
    norm_num
  unfold rankWidth
  rw [← he]
  ring

theorem weightPrice (hn : 1 ≤ n) (hA : 1 ≤ A) (han : A ≤ n) :
    (n^(-(3:ℝ)))^2 ≤ (n^(-(1/5:ℝ)))^2 * A^(-(253/125:ℝ)) := by
  have hn' := zero_lt_one.trans_le hn
  rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_mul_natCast hn'.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (zero_lt_one.trans_le hA) han (by norm_num : -(253/125:ℝ) ≤ 0)) (by positivity))
  rw [← Real.rpow_add hn']
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

theorem centerScales (O : Trial) (hρ : hardStart O.N ≤ O.ρ) :
    1 ≤ O.ρ / hardStart O.N ∧ O.ρ / hardStart O.N ≤ O.N ∧
    rampWeight O.N ∈ Ioc (0:ℝ) 1 := by
  have hn : 1 ≤ (O.N:ℝ) := by exact_mod_cast O.positiveSize
  have hn' := zero_lt_one.trans_le hn
  have hr : 0 < hardStart O.N := pow_pos (radius_pos O.positiveSize) _
  refine ⟨(one_le_div hr).mpr hρ,?_,
    by unfold rampWeight; positivity,Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)⟩
  refine (div_le_div_of_nonneg_right O.timeRange.2 hr.le).trans ?_
  unfold hardStart endpointWidth
  rw [one_div,← Real.rpow_mul_natCast hn'.le,← Real.rpow_neg hn'.le]
  exact (Real.rpow_le_rpow_of_exponent_le hn (show -(-(1/5:ℝ)*((2:ℕ):ℝ)) ≤ 1
    by norm_num)).trans_eq (Real.rpow_one _)

theorem centerValid (O : Trial) (hρ : hardStart O.N ≤ O.ρ) :
    IsCenter O.s (trialCenter O) ∧ StrictMonoOn (trialCenter O) (Ioo 0 (1-O.s)) := by
  obtain ⟨hA,_,he⟩ := centerScales O hρ
  have ha := zero_lt_one.trans_le hA
  have hr : 0 < endpointWidth O.N := radius_pos O.positiveSize
  have hw : 0 < rankWidth (endpointWidth O.N) (O.ρ/hardStart O.N) := by
    unfold rankWidth
    positivity
  have ht := (slopeRange hA (endpointWidth O.N)).1
  exact ⟨Cap.admissible (leftRankMono O) (fun x => (freeQuantile O x).property)
    hw ht (Ioc_subset_Icc_self he) O.floorRange.1.le,
    fun _ hx _ _ hxy => Cap.strict (leftRankMono O) hw ht he hx.1.le hxy⟩

theorem centerPrice (O : Trial) (hρ : hardStart O.N ≤ O.ρ) :
    rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) ≤
      1018*(hardStart O.N * (O.ρ/hardStart O.N)^(-(253/125:ℝ))) := by
  obtain ⟨hA,hN,he⟩ := centerScales O hρ
  have hn : 1 ≤ (O.N:ℝ) := by exact_mod_cast O.positiveSize
  have ha := zero_lt_one.trans_le hA
  let A := O.ρ/hardStart O.N
  let r := endpointWidth O.N
  have hr : 0 < r := radius_pos O.positiveSize
  have hw : 0 < rankWidth r A := mul_pos hr (Real.rpow_pos_of_pos ha _)
  have ht := (slopeRange hA r).1
  refine (Cap.cost (leftRankMono O) (fun x => (freeQuantile O x).property)
    hw (show 0 < rankCut A from Real.rpow_pos_of_pos ha _) ht
    (Ioc_subset_Icc_self he) O.floorRange.1.le).trans ?_
  have h₁ := rampPrice hA hr
  have h₂ : rampWeight O.N ^ 2 ≤ r^2*A^(-(253/125:ℝ)) := weightPrice hn hA hN
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    (by change 1016*(r^2*A^(-(253/125:ℝ))) + 2*(r^2*A^(-(253/125:ℝ))) =
          1018*(r^2*A^(-(253/125:ℝ))); ring)

theorem centerPaid (O : Trial) (hρ : hardStart O.N ≤ O.ρ) :
    O.ρ * rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) ≤
      1018 * (pressureBudget O.N * (O.ρ / hardStart O.N)^(-(1/10000:ℝ))) := by
  have hA := (centerScales O hρ).1
  have ha := zero_lt_one.trans_le hA
  let A := O.ρ/hardStart O.N
  have hr := radius_pos O.positiveSize
  have ht : O.ρ = hardStart O.N * A := (mul_div_cancel₀ _ (pow_pos hr 2).ne').symm
  refine (mul_le_mul_of_nonneg_left (centerPrice O hρ) O.timeRange.1).trans ?_
  have he : A * A^(-(253/125:ℝ)) ≤ A^(-(1/10000:ℝ)) := by
    rw [show A * A^(-(253/125:ℝ)) = A^(1:ℝ) * A^(-(253/125:ℝ)) by rw [Real.rpow_one],
      ← Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ pressureBudget O.N by unfold pressureBudget; positivity)) (by norm_num))
  change O.ρ * (1018 * (hardStart O.N * A^(-(253/125:ℝ)))) ≤ _
  rw [ht]
  unfold pressureBudget hardStart
  exact le_of_eq (by ring)

theorem centerLate (O : Trial)
    (hL : (endpointWidth O.N)^(-(7/20:ℝ)) < O.ρ / hardStart O.N) :
    rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) ≤ rampWeight O.N^2 := by
  let A := O.ρ/hardStart O.N
  have hr : 0 < endpointWidth O.N := radius_pos O.positiveSize
  have ha : 0 < A := (Real.rpow_pos_of_pos hr _).trans hL
  have hw : 0 < rankWidth (endpointWidth O.N) A := mul_pos hr (Real.rpow_pos_of_pos ha _)
  have hs := O.floorRange
  have : IsFiniteMeasure (freeRanks O.s) := ⟨by simp [freeRanks,Real.volume_Ioo]⟩
  have hh : ∀ᵐ x ∂freeRanks O.s,
      (canonicalFreeRank O x - trialCenter O x)^2 ≤ rampWeight O.N^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have he : canonicalFreeRank O x ≤ canonicalFreeRank O (Cap.stop (rankWidth (endpointWidth O.N) A) x) :=
      leftRankMono O (Cap.bounds hw hx.1.le).2.le
    have h : canonicalFreeRank O x ∈ Icc (0:ℝ) 1 := (freeQuantile O x).property
    have hx' : |canonicalFreeRank O x-x| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [h.1,hx.2,hs.1],by linarith [h.2,hx.1]⟩
    have heq : canonicalFreeRank O x - trialCenter O x = rampWeight O.N*(canonicalFreeRank O x-x) := by
      have ht : rankSlope (endpointWidth O.N) A = 0 := ite_eq_right hL.not_ge
      change canonicalFreeRank O x - Cap.center (canonicalFreeRank O) _ (rankCut A)
        (rankSlope (endpointWidth O.N) A) _ x = _
      rw [ht,Cap.center,Cap.capped,Cap.line,Cap.rate,zero_div,zero_mul,add_zero,min_eq_left he]
      ring
    rw [heq,mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hx'
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const _) hh).trans ?_
  rw [integral_const,freeRanks,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal (by linarith [hs.2]),smul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [hs.1])

end
end SKSharp
