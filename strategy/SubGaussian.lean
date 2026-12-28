module
public import Predict

@[expose] public section

open MeasureTheory Set
namespace SKSharp.Risk
noncomputable section

variable {Ω ι : Type*} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f X : Ω → ℝ}

theorem layer {Z : Ω → ℝ} (hi : Integrable Z P) (hz : 0 ≤ᵐ[P] Z)
    (h : ∀ t : ℝ, 1 < t → P.real {ω | t < Z ω} ≤ 9*P.real univ * t^(-(2:ℝ))) :
    (∫ ω, Z ω ∂P) ≤ 10 * P.real univ := by
  let A := (Ioc (0:ℝ) 1).indicator fun _ => P.real univ
  let B := (Ioi (1:ℝ)).indicator fun t => 9*P.real univ * t^(-(2:ℝ))
  have ha : Integrable A volume := (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
    measurableSet_Ioc
  have hb : Integrable B volume :=
    IntegrableOn.integrable_indicator ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1)
      zero_lt_one).const_mul _) measurableSet_Ioi
  rw [hi.integral_eq_integral_meas_lt hz]
  refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
    ((ha.add hb).integrableOn (s := Ioi (0:ℝ))) ?_).trans
      ((setIntegral_le_integral (ha.add hb) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Pi.add_apply]
    rcases le_or_gt t 1 with ht' | ht'
    · rw [show B t = 0 from indicator_of_notMem (not_lt.mpr ht') _,
        show A t = P.real univ from indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,ht'⟩) _,add_zero]
      exact measureReal_mono (subset_univ _)
    rw [show A t = 0 from indicator_of_notMem (fun ht₀ => ht'.not_ge ht₀.2) _,
      show B t = 9*P.real univ * t^(-(2:ℝ)) from indicator_of_mem ht' _,zero_add]
    exact h t ht'
  · filter_upwards with t
    rw [Pi.add_apply]
    refine add_nonneg (indicator_nonneg (fun _ _ => measureReal_nonneg) _) ?_
    apply indicator_nonneg
    intro x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    positivity
  simp only [Pi.add_apply]
  rw [integral_add ha hb]
  unfold A B
  rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    setIntegral_const,Real.volume_real_Ioc_of_le zero_le_one,smul_eq_mul,
    integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num
  ring

theorem exponential {T : ℝ} (hT : 0 < T) (hm : Measurable X)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ 2)
    (h : ∀ x : ℝ, 0 < x → P.real {ω | x < |X ω|} ≤
      P.real univ * (9 * Real.exp (-T*x^2/216))) :
    (∫ ω, Real.exp (T*(X ω)^2/432) ∂P) ≤ 10 * P.real univ := by
  have hi : Integrable (fun ω => Real.exp (T*(X ω)^2/432)) P := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (T*2^2/432)) ?_
    filter_upwards [hb] with ω hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,← sq_abs]
    gcongr
  refine layer hi (.of_forall fun _ => (Real.exp_pos _).le) ?_
  intro t ht
  have ht' := zero_lt_one.trans ht
  have hl := Real.log_pos ht
  let x := Real.sqrt (432 * Real.log t / T)
  have hx : 0 < x := by unfold x; positivity
  have he : {ω | t < Real.exp (T*(X ω)^2/432)} ⊆ {ω | x < |X ω|} := by
    intro ω hw
    apply (Real.sqrt_lt (by positivity) (abs_nonneg _)).mpr
    rw [sq_abs,div_lt_iff₀ hT,mul_comm _ T]
    exact (by linarith only [(Real.log_lt_iff_lt_exp ht').mpr hw])
  refine ((measureReal_mono he).trans (h x hx)).trans_eq ?_
  have hu : -T*x^2/216 = Real.log t * -(2:ℝ) := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hu,← Real.rpow_def_of_pos ht']
  ring

variable {F : ι → MeasurableSpace Ω} {T : ι → ℝ}

theorem eventExp (S : Tests P G f F T) (i : ι) (hT : 0 < T i)
    {E : Set Ω} (hE : MeasurableSet[G] E) :
    (∫ ω in E, Real.exp (T i*(f ω - P[f|F i] ω)^2/432) ∂P) ≤ 10 * P.real E := by
  have hG := (S.earlier i).trans (S.ambient i)
  let Z := fun ω => f ω - P[f|F i] ω
  have hm : Measurable Z := S.meas.sub (stronglyMeasurable_condExp.mono (S.ambient i)).measurable
  rw [← measureReal_restrict_apply_univ (μ := P) E]
  refine exponential hT hm ?_ ?_
  · apply ae_restrict_of_ae
    filter_upwards [S.bounded,norm_condExp_le (μ := P) (m := F i) f,
      condExp_le_nonneg_const (m := F i) (f := fun ω => ‖f ω‖) zero_le_one S.bounded]
      with ω hw hr hs
    exact (abs_sub _ _).trans ((add_le_add hw (hr.trans hs)).trans_eq (by norm_num))
  intro x hx
  let A := {ω | x < |Z ω|}
  have ha : MeasurableSet A := measurableSet_lt measurable_const hm.abs
  have hh : Integrable (flag A) P := flagInt ha
  have he : (P.restrict E).real A = ∫ ω in E, flag A ω ∂P := by
    simpa only [flag,indicator,Pi.one_apply] using (integral_indicator_one (μ := P.restrict E) ha).symm
  rw [he,← setIntegral_condExp hG hh hE,measureReal_restrict_apply_univ]
  refine (setIntegral_mono_ae integrable_condExp.integrableOn
    (integrable_const _).integrableOn (prediction S i hx)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

theorem evenMoments (S : Tests P G f F T) (i : ι) (hT : 0 < T i)
    {E : Set Ω} (hE : MeasurableSet[G] E) (k : ℕ) :
    (∫ ω in E, (f ω - P[f|F i] ω)^(2*k) ∂P) ≤
      10 * k.factorial * (432/T i)^k * P.real E := by
  let Z := fun ω => f ω - P[f|F i] ω
  have hm : Measurable Z := S.meas.sub (stronglyMeasurable_condExp.mono (S.ambient i)).measurable
  have hi : Integrable (fun ω => Real.exp (T i*(Z ω)^2/432)) P := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (T i*2^2/432)) ?_
    filter_upwards [S.bounded,norm_condExp_le (μ := P) (m := F i) f,
      condExp_le_nonneg_const (m := F i) (f := fun ω => ‖f ω‖) zero_le_one S.bounded]
      with ω hw hr hs
    have hz : |Z ω| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add hw (hr.trans hs)).trans_eq (by norm_num))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,← sq_abs]
    gcongr
  let C := (k.factorial:ℝ) * (432/T i)^k
  have hc : 0 ≤ C := by unfold C; positivity
  refine (integral_mono_of_nonneg (.of_forall (fun ω => by
      change 0 ≤ Z ω^(2*k)
      rw [pow_mul]
      positivity)) ((hi.restrict (s := E)).const_mul C) ?_).trans ?_
  · filter_upwards with ω
    change Z ω^(2*k) ≤ C * Real.exp (T i*(Z ω)^2/432)
    have hu := Real.pow_div_factorial_le_exp (T i*(Z ω)^2/432) (by positivity) k
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hc)
    apply le_of_eq
    unfold C
    rw [pow_mul,show T i * Z ω^2 /432 = Z ω^2 / (432/T i) by field_simp,div_pow]
    field_simp
    rw [div_pow,mul_pow]
    field_simp
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (eventExp S i hT hE) hc).trans_eq ?_
  unfold C
  ring

end
end SKSharp.Risk
