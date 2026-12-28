module
public import SX.Short.Statements.ShiftPaths
import UQExteriorEnergy
import EnergyThermalRank
import UActualWidth
import LowerBudgetScale

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology InnerProductSpace

private theorem asym_small (γ : ℝ) (hγ : 0 < γ) (B : ℕ) (a : ℝ) (_ha : 0 ≤ a)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      SKSharp.radius n ^ γ * ((SKSharp.BudgetScale.ell n)^B)^a ≤ c := by
  let p : ℝ := (B:ℝ)*a
  let m : ℕ := ⌈p⌉₊
  let C : ℝ := max 1 c⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  have hcinv : c⁻¹ ≤ C := le_max_right _ _
  have hCinv : C⁻¹ ≤ c := by
    apply (inv_le_iff_one_le_mul₀ hCpos).2
    calc
      1 = c*c⁻¹ := by field_simp
      _ ≤ c*C := mul_le_mul_of_nonneg_left hcinv hc.le
  filter_upwards [UpperFlank.polylog_negligible hC hγ m,
    eventually_gt_atTop (0:ℕ)] with n hpoly hn
  have hell1 : 1 ≤ SKSharp.BudgetScale.ell n :=
    SKSharp.BudgetScale.ell_ge_one hn
  have hell0 : 0 ≤ SKSharp.BudgetScale.ell n := by linarith
  have hpow : ((SKSharp.BudgetScale.ell n)^B)^a =
      (SKSharp.BudgetScale.ell n)^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell0]
  have hpceil : p ≤ (m:ℝ) := Nat.le_ceil p
  have hEll : (SKSharp.BudgetScale.ell n)^p ≤
      (SKSharp.BudgetScale.ell n)^m := by
    have h := Real.rpow_le_rpow_of_exponent_le hell1 hpceil
    rw [Real.rpow_natCast] at h
    exact h
  have hr : 0 < SKSharp.radius n := radius_pos hn
  have hprod : C*((SKSharp.radius n)^γ *
      (SKSharp.BudgetScale.ell n)^m) ≤ 1 := by
    calc
      _ = (SKSharp.radius n)^γ * (C*(SKSharp.BudgetScale.ell n)^m) := by ring
      _ ≤ (SKSharp.radius n)^γ * (SKSharp.radius n)^(-γ) :=
        mul_le_mul_of_nonneg_left hpoly (Real.rpow_nonneg hr.le γ)
      _ = 1 := by rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hprod' : C*((SKSharp.radius n)^γ *
      (SKSharp.BudgetScale.ell n)^p) ≤ 1 := by
    calc
      _ ≤ C*((SKSharp.radius n)^γ * (SKSharp.BudgetScale.ell n)^m) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hEll (Real.rpow_nonneg hr.le γ)) hCpos.le
      _ ≤ 1 := hprod
  have hmain : (SKSharp.radius n)^γ *
      (SKSharp.BudgetScale.ell n)^p ≤ C⁻¹ := by
    rw [← one_div, le_div_iff₀ hCpos, mul_comm]
    exact hprod'
  rw [hpow]
  exact hmain.trans hCinv

private theorem levelMidpoint_le (q : Level) : Energy.levelMidpoint q ≤ q := by
  change (q:ℝ)/2 ≤ (q:ℝ)
  linarith [q.property.1]

private theorem levelMidpoint_lt (q : Level) (hq : 0 < (q:ℝ)) :
    Energy.levelMidpoint q < q := by
  change (q:ℝ)/2 < (q:ℝ)
  linarith

private theorem lower_of_asym {A Y r c a : ℝ} (hA : 0 < A) (hAY : A ≤ Y) (hY : 0 < Y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : r*Y^a ≤ c) : r ≤ c*A^(-a) := by
  have hYa : 0 < Y^a := Real.rpow_pos_of_pos hY a
  have h1 : Y^(-a) ≤ A^(-a) := Real.rpow_le_rpow_of_nonpos hA hAY (by linarith)
  rw [Real.rpow_neg hY.le] at h1
  have h2 : r ≤ c*(Y^a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hYa]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hc)

private theorem free_cdf_iic (D : Trial) (p : Level) :
    (freeMeasure D).real (Iic p) = cdf D p-D.s := by
  have hs : D.s ∈ Icc (0:ℝ) 1 :=
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  change (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
    {r : Level | (r:ℝ) ≤ (p:ℝ)}).toReal = _
  rw [QuantitativeFollowup.parisiFreeMeasure_cdf _ _ _ hs D.profile.property p.property]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr
    (QuantitativePaper.scalarFloor_cdf_lower D.profile.property p.property.1))]
  rfl

private theorem anchor_mark (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q y : Level) : Delay.Mark (Path.law D)
      (Path.read D y (fun z => Path.partner D (max q y) z^2)) 16 := by
  let F := fun z : Path.Branch D => (Path.partner D (max q y) z)^2
  have hF : Measurable F :=
    (Energy.partner_measurable D (max q y) hN ht).pow_const 2
  have hRead : Measurable (Path.read D y F) := by
    change Measurable (fun ω : Path.Point D => Path.read D y F ω)
    simp_rw [Path.read_sum]
    exact Finset.measurable_sum _ fun σ _ =>
      ((Path.weight_meas D σ).comp (measurable_const.prodMk measurable_id)).mul
        ((hF.comp (measurable_id.prodMk measurable_const)))
  have hnon : ∀ ω, 0 ≤ Path.read D y F ω := by
    intro ω
    rw [Path.read_sum]
    apply Finset.sum_nonneg
    intro σ _
    exact mul_nonneg (Path.weight_nonneg D y σ ω) (sq_nonneg _)
  have hup : ∀ ω, Path.read D y F ω ≤ 4 := by
    intro ω
    rw [Path.read_sum]
    calc
      (∑ σ, Path.weight D y σ ω*(Path.partner D (max q y) (ω,σ))^2)
          ≤ ∑ σ, Path.weight D y σ ω*4 := by
            apply Finset.sum_le_sum
            intro σ _
            apply mul_le_mul_of_nonneg_left _ (Path.weight_nonneg D y σ ω)
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D (max q y) (ω,σ)) 2).trans_eq
              (by norm_num)
      _ = 4 := by rw [← Finset.sum_mul,Path.weight_sum]; norm_num
  refine ⟨by norm_num, hRead.aestronglyMeasurable, Filter.Eventually.of_forall ?_⟩
  intro ω
  exact ⟨hnon ω,(hup ω).trans (by norm_num)⟩

private theorem anchor_integral_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q y : Level) :
    (∫ ω, Path.read D y (fun z => Path.partner D (max q y) z^2) ω ∂Path.law D) =
      ∫ z, (Path.partner D (max q y) z)^2 ∂Path.branchLaw D y := by
  let F := fun z : Path.Branch D => (Path.partner D (max q y) z)^2
  let _ : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  let _ : IsProbabilityMeasure (Path.branchLaw D y) := by
    unfold Path.branchLaw
    infer_instance
  have hF : Measurable F := (Energy.partner_measurable D (max q y) hN ht).pow_const 2
  have hFb : ∀ z, ‖F z‖ ≤ 4 := by
    intro z
    change ‖(Path.partner D (max q y) z)^2‖ ≤ 4
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D (max q y) z) 2).trans_eq
      (by norm_num)
  have hi : Integrable F (Path.branchLaw D y) :=
    Integrable.of_bound hF.aestronglyMeasurable 4 (.of_forall hFb)
  change _ = ∫ z, F z ∂Path.branchLaw D y
  rw [Path.branchLaw, Measure.integral_compProd hi]
  rfl

private noncomputable def anchorBudget (D : Trial) (q : Level) (E : ℝ) (y : Level) : ℝ :=
  if y ≤ Energy.levelMidpoint q then E else SKUpper.physicalThermalSquare D y

private theorem anchorBudget_low {D : Trial} {q : Level} {E : ℝ} {y : Level}
    (h : y ≤ Energy.levelMidpoint q) : anchorBudget D q E y = E := by
  unfold anchorBudget
  simp [h]

private theorem anchorBudget_high {D : Trial} {q : Level} {E : ℝ} {y : Level}
    (h : ¬ y ≤ Energy.levelMidpoint q) :
    anchorBudget D q E y = SKUpper.physicalThermalSquare D y := by
  unfold anchorBudget
  simp [h]

private theorem anchor_budget_majorizes (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (hqpos : 0 < (q:ℝ)) (E : ℝ) {v₀ : ℝ}
    (hv₀ : 0 < v₀)
    (hEarly : 8640 / (clockMass D.N D.β D.ρ * v₀^2 * ((q:ℝ)-(Energy.levelMidpoint q:ℝ))) ≤ E)
    (hCDF : v₀ ≤ cdf D (Energy.levelMidpoint q)) (y : Level) :
    (∫ ω, Path.read D y (fun z => Path.partner D (max q y) z^2) ω ∂Path.law D) ≤
      anchorBudget D q E y := by
  rw [anchor_integral_eq D hN ht q y]
  by_cases hy : y ≤ Energy.levelMidpoint q
  · rw [anchorBudget_low hy]
    have hq : y ≤ q := hy.trans (levelMidpoint_le q)
    have hMoment := UpperFlank.earlierPartner_sq_le D hN ht hy
      (levelMidpoint_lt q hqpos)
    have hClock := Energy.elapsedClock_lower D ht hv₀.le
      (Energy.levelMidpoint q) q (levelMidpoint_le q) hCDF
    have hDen : 0 < clockMass D.N D.β D.ρ * v₀^2 *
        ((q:ℝ)-(Energy.levelMidpoint q:ℝ)) := by
      have hM := Energy.clockMass_pos D ht
      have hg : (Energy.levelMidpoint q:ℝ) < (q:ℝ) := levelMidpoint_lt q hqpos
      have hg' : 0 < (q:ℝ)-(Energy.levelMidpoint q:ℝ) := by linarith
      positivity
    have hInv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8640) hDen hClock
    have hmax : max q y = q := max_eq_left hq
    rw [hmax]
    exact hMoment.trans (hInv.trans hEarly)
  · rw [anchorBudget_high hy]
    have hq : y ≤ max q y := le_max_right _ _
    exact (Energy.retainedExterior_prediction_sq D hN ht hq)

private theorem anchor_budget_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (E : ℝ) (hE : 0 ≤ E) :
    Integrable (anchorBudget D q E) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    infer_instance
  have hm : Measurable (anchorBudget D q E) := by
    apply Measurable.ite measurableSet_Iic measurable_const
    exact Energy.physicalThermalSquare_measurable D hN ht
  refine Integrable.of_bound hm.aestronglyMeasurable (max E 4) (.of_forall fun y => ?_)
  by_cases hy : y ≤ Energy.levelMidpoint q
  · rw [anchorBudget_low hy,Real.norm_of_nonneg hE]
    exact le_max_left E 4
  · have hT := SKSharp.Energy.physicalThermalSquare_mem D y
    rw [anchorBudget_high hy,Real.norm_of_nonneg hT.1]
    exact hT.2.trans (le_max_right E 4)

private theorem budget_integral_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (E : ℝ) (hE : 0 ≤ E) {m T : ℝ}
    (hmass : (freeMeasure D).real (Iic (Energy.levelMidpoint q)) ≤ m)
    (hT : (∫ p in Thermal.cutoffBand (Energy.levelMidpoint q : ℝ),
      physicalThermalSquare D p ∂freeMeasure D) ≤ T) :
    (∫ y, anchorBudget D q E y ∂freeMeasure D) ≤ E*m + T := by
  let _ : IsFiniteMeasure (freeMeasure D) := by
    unfold freeMeasure
    infer_instance
  have hBint := anchor_budget_integrable D hN ht q E hE
  rw [← integral_add_compl measurableSet_Iic hBint]
  have h1 : (∫ y in Iic (Energy.levelMidpoint q), anchorBudget D q E y ∂freeMeasure D) =
      E*(freeMeasure D).real (Iic (Energy.levelMidpoint q)) := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ => E)]
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
    · intro y hy
      exact anchorBudget_low (Set.mem_Iic.mp hy)
  have h2 : (∫ y in (Iic (Energy.levelMidpoint q))ᶜ, anchorBudget D q E y ∂freeMeasure D) ≤
      ∫ p in Thermal.cutoffBand (Energy.levelMidpoint q : ℝ),
        physicalThermalSquare D p ∂freeMeasure D := by
    rw [setIntegral_congr_fun measurableSet_Iic.compl (g := physicalThermalSquare D)]
    · apply setIntegral_mono_set
        ((Energy.physicalThermalSquare_integrable D hN ht (freeMeasure D)).integrableOn)
        (Filter.Eventually.of_forall fun y => (SKSharp.Energy.physicalThermalSquare_mem D y).1)
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hy' : ¬ y ≤ Energy.levelMidpoint q := hy
      change ((Energy.levelMidpoint q : Level):ℝ) ≤ (y:ℝ)
      exact (lt_of_not_ge hy').le
    · intro y hy
      exact anchorBudget_high (fun h => hy h)
  rw [h1]
  have h3 := mul_le_mul_of_nonneg_left hmass hE
  linarith

public theorem ShortShiftCut : SKSharp.ShortShiftCutStatement := by
  intro s
  obtain ⟨Wth,Kth,hWth,hKth,hTherm⟩ := Thermal.actualUpperThermalTail s.beta
  obtain ⟨Cwidth,Ccdf,hCwidth,hCcdf,hRoot⟩ := SKSharp.trialCenterCDFEnvelope s.beta
  have hCw0 : 0 < Cwidth := by linarith
  have hC0 : 0 < Ccdf := by linarith
  have hQ : 0 < s.Q := by linarith [s.q]
  obtain ⟨alpha, halpha_def⟩ : ∃ alpha : ℝ, alpha = 1/(4*Ccdf) := ⟨_, rfl⟩
  obtain ⟨eta, heta_def⟩ : ∃ eta : ℝ, eta = 1/(16*Ccdf^2) := ⟨_, rfl⟩
  have halpha : 0 < alpha := by rw [halpha_def]; positivity
  have heta : 0 < eta := by rw [heta_def]; positivity
  have halpha4 : alpha ≤ 1/4 := by
    rw [halpha_def, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : ℝ, c₀ = min (eta/Cwidth) (alpha^2/(16*Wth)) := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [hc₀_def]; exact lt_min (by positivity) (by positivity)
  obtain ⟨Ctotal, hCtotal_def⟩ : ∃ Ctotal : ℝ,
      Ctotal = 17280/(eta^2*alpha) + 16*Kth/alpha^2 := ⟨_, rfl⟩
  refine Filter.eventually_atTop.2 ⟨⌈Ctotal⌉₊, fun k hk => ?_⟩
  filter_upwards [hTherm,
    asym_small (1/4000) (by norm_num) s.B (501/500) (by norm_num) (alpha/4) (by positivity),
    asym_small (2/5) (by norm_num) s.B (1002/500) (by norm_num) (c₀/s.Q) (by positivity),
    eventually_ge_atTop (2:ℕ)] with n hThermN hs1 hs2 hn
  intro x _hkx _f
  obtain ⟨hNO,hβO,hρO,-⟩ := x.time
  have hn0 : 0 < n := by omega
  have hDN : x.D.N = n := hNO
  have hN : 2 ≤ x.D.N := by rw [hDN]; exact hn
  have ht : 0 < x.D.ρ := x.penalty.1
  have hM : 0 < x.M := Energy.clockMass_pos x.D ht

  have hA : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hAell : x.A ≤ (SKSharp.BudgetScale.ell n)^s.B := x.poly
  have hY : 0 < (SKSharp.BudgetScale.ell n)^s.B := hA0.trans_le hAell
  have hvlow : x.A^(-(501/500:ℝ)) ≤ x.v := x.high
  have hvpos : 0 < x.v := (Real.rpow_pos_of_pos hA0 _).trans_le hvlow
  have hv1 : x.v ≤ 1 := x.band
  have hr1 : SKSharp.radius n^(1/4000:ℝ) ≤ (alpha/4)*x.A^(-(501/500:ℝ)) :=
    lower_of_asym hA0 hAell hY (by norm_num) (by positivity) hs1
  have hr2 : SKSharp.radius n^(2/5:ℝ) ≤ (c₀/s.Q)*x.A^(-(1002/500:ℝ)) :=
    lower_of_asym hA0 hAell hY (by norm_num) (by positivity) hs2
  have hAv2 : x.A^(-(1002/500:ℝ)) ≤ x.v^2 := by
    have he : x.A^(-(1002/500:ℝ)) = (x.A^(-(501/500:ℝ)))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
    rw [he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hA0.le _) hvlow 2
  have hrv : SKSharp.radius n^(1/4000:ℝ) ≤ alpha/4*x.v :=
    hr1.trans (mul_le_mul_of_nonneg_left hvlow (by positivity))
  have hrv2 : SKSharp.radius n^(2/5:ℝ) ≤ (c₀/s.Q)*x.v^2 :=
    hr2.trans (mul_le_mul_of_nonneg_left hAv2 (by positivity))

  have hEnv := hRoot n hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
  obtain ⟨hnΔ, hcmp, -⟩ := hEnv
  have hpw0 : 0 < pressureWidth x.D := by
    have h1 : 0 < (n:ℝ)⁻¹ := by positivity
    have h2 := h1.trans_le hnΔ
    by_contra hc
    have hc' := not_lt.mp hc
    have : Cwidth*pressureWidth x.D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hCw0.le hc'
    linarith
  have hroot40 : (SKSharp.BudgetScale.root n)^40 = SKSharp.radius n^(2/5:ℝ) := by
    unfold SKSharp.BudgetScale.root
    rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_pos hn0).le]
    norm_num
  have hpw : pressureWidth x.D ≤ s.Q*SKSharp.radius n^(2/5:ℝ) := by
    have hdel : s.Cw*pressureWidth x.D ≤ s.Q*(SKSharp.BudgetScale.root n)^40 := x.delta
    rw [hroot40] at hdel
    exact (le_mul_of_one_le_left hpw0.le s.cw).trans hdel
  have hpwv : pressureWidth x.D ≤ c₀*x.v^2 := by
    calc pressureWidth x.D ≤ s.Q*SKSharp.radius n^(2/5:ℝ) := hpw
      _ ≤ s.Q*((c₀/s.Q)*x.v^2) := mul_le_mul_of_nonneg_left hrv2 hQ.le
      _ = c₀*x.v^2 := by field_simp
  have hv2v : x.v^2 ≤ x.v := by
    calc x.v^2 = x.v*x.v := sq x.v
      _ ≤ x.v*1 := mul_le_mul_of_nonneg_left hv1 hvpos.le
      _ = x.v := mul_one _
  have hav : alpha*x.v ≤ 1/4 := by
    calc alpha*x.v ≤ (1/4)*1 := mul_le_mul halpha4 hv1 hvpos.le (by norm_num)
      _ = 1/4 := by norm_num
  have hΔ : Cwidth*pressureWidth x.D ≤ eta*x.v := by
    have h2 : c₀ ≤ eta/Cwidth := by rw [hc₀_def]; exact min_le_left _ _
    have h3 : pressureWidth x.D ≤ eta/Cwidth*x.v :=
      hpwv.trans ((mul_le_mul_of_nonneg_left hv2v hc₀.le).trans
        (mul_le_mul_of_nonneg_right h2 hvpos.le))
    calc Cwidth*pressureWidth x.D ≤ Cwidth*(eta/Cwidth*x.v) :=
          mul_le_mul_of_nonneg_left h3 hCw0.le
      _ = eta*x.v := by field_simp
  have hW : Wth*pressureWidth x.D ≤ (alpha/4*x.v)^2 := by
    have h2 : c₀ ≤ alpha^2/(16*Wth) := by rw [hc₀_def]; exact min_le_right _ _
    have h3 : pressureWidth x.D ≤ alpha^2/(16*Wth)*x.v^2 :=
      hpwv.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    calc Wth*pressureWidth x.D ≤ Wth*(alpha^2/(16*Wth)*x.v^2) :=
          mul_le_mul_of_nonneg_left h3 hWth.le
      _ = (alpha/4*x.v)^2 := by field_simp; ring

  have hqmem : alpha*x.v ∈ Icc (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  obtain ⟨q, hq⟩ : ∃ q : Level, (q:ℝ) = alpha*x.v := ⟨⟨alpha*x.v, hqmem⟩, rfl⟩
  have hqpos : 0 < (q:ℝ) := by rw [hq]; positivity
  have hmid : ((Energy.levelMidpoint q : Level):ℝ) = alpha*x.v/2 := by
    change (q:ℝ)/2 = _
    rw [hq]
  have hCΔ : Ccdf*(Cwidth*pressureWidth x.D) ≤ Ccdf*(eta*x.v) :=
    mul_le_mul_of_nonneg_left hΔ hC0.le
  have he3 : Ccdf*(eta*x.v) ≤ x.v/16 := by
    have : Ccdf*(eta*x.v) = x.v/(16*Ccdf) := by rw [heta_def]; field_simp
    rw [this]
    exact div_le_div_of_nonneg_left hvpos.le (by norm_num) (by linarith)
  have hcdf_a := hcmp ((Energy.levelMidpoint q : Level):ℝ) (Energy.levelMidpoint q).property
  have hlowA : eta*x.v ≤ cdf x.D (Energy.levelMidpoint q) := by
    have e1 : ((Energy.levelMidpoint q : Level):ℝ) = 2*(Ccdf*(eta*x.v)) := by
      rw [hmid, halpha_def, heta_def]; field_simp; ring
    have key : Ccdf*(eta*x.v) ≤ Ccdf*cdf x.D (Energy.levelMidpoint q) := by
      have h := hcdf_a.2
      rw [mul_add] at h
      linarith
    exact le_of_mul_le_mul_left key hC0
  have hupA : cdf x.D (Energy.levelMidpoint q) ≤ x.v := by
    have e2 : Ccdf*((Energy.levelMidpoint q : Level):ℝ) = x.v/8 := by
      rw [hmid, halpha_def]; field_simp; ring
    have h := hcdf_a.1
    rw [mul_add] at h
    linarith

  have hqη : ∀ᵐ p ∂x.η₀, q ≤ p := by
    obtain ⟨-,-,-,-,-,-,hRet,-⟩ := x.geometry
    filter_upwards [hRet] with p hp
    have hvp : x.v ≤ cdf x.D p := hp.1.1.1
    have hp2 := (hcmp (p:ℝ) p.property).1
    have e4 : Ccdf*(alpha*x.v) = x.v/4 := by rw [halpha_def]; field_simp
    rw [mul_add] at hp2
    have key : Ccdf*(alpha*x.v) ≤ Ccdf*(p:ℝ) := by linarith
    change (q:ℝ) ≤ (p:ℝ)
    rw [hq]
    exact le_of_mul_le_mul_left key hC0

  have hr := radius_pos hn0
  have hrle := radius_le hn0
  have hρcap : x.ρ ≤ LowerTruncation.parameter n ^ 32 := by
    have hcap : x.O.ρ/hardStart x.O.N ≤ SKSharp.radius n^(-(7/20:ℝ)) := x.cap
    rw [hNO, hρO] at hcap
    have hh : hardStart n = SKSharp.radius n ^ (2:ℝ) := by
      rw [Real.rpow_two]
      rfl
    have hpos : 0 < hardStart n := by rw [hh]; positivity
    rw [div_le_iff₀ hpos, hh, ← Real.rpow_add hr,
      show -(7/20:ℝ)+2 = 33/20 by norm_num] at hcap
    rw [LowerTruncation.parameter_sqrt, Real.sqrt_eq_rpow]
    exact hcap.trans (Real.rpow_le_rpow_of_exponent_ge hr hrle (by norm_num))
  have hTail0 := hThermN x.ρ x.hρ hρcap x.O x.time x.ordinary x.μ x.penalty
    (alpha/4*x.v) hrv (by linarith) hW
  have hTail : (∫ p in Thermal.cutoffBand ((Energy.levelMidpoint q : Level):ℝ),
      physicalThermalSquare x.D p ∂freeMeasure x.D) ≤
      Kth*(1+Real.log (1/(alpha/4*x.v)))/(x.M*(alpha/4*x.v)) := by
    rw [hmid, show alpha*x.v/2 = 2*(alpha/4*x.v) by ring]
    exact hTail0
  have hw : 0 < alpha/4*x.v := by positivity
  have hlog : 1+Real.log (1/(alpha/4*x.v)) ≤ 1/(alpha/4*x.v) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1/(alpha/4*x.v))]
  have hTail2 : Kth*(1+Real.log (1/(alpha/4*x.v)))/(x.M*(alpha/4*x.v)) ≤
      (16*Kth/alpha^2)/(x.M*x.v^2) := by
    calc Kth*(1+Real.log (1/(alpha/4*x.v)))/(x.M*(alpha/4*x.v))
        ≤ Kth*(1/(alpha/4*x.v))/(x.M*(alpha/4*x.v)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hKth.le) (by positivity)
      _ = (16*Kth/alpha^2)/(x.M*x.v^2) := by field_simp; ring

  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = 17280/(eta^2*alpha)/(x.M*x.v^3) := ⟨_, rfl⟩
  have hE : 0 ≤ E := by rw [hE_def]; positivity
  have hEarly : 8640/(x.M*(eta*x.v)^2*((q:ℝ)-((Energy.levelMidpoint q : Level):ℝ))) ≤ E := by
    rw [hmid, hq, hE_def]
    apply le_of_eq
    field_simp
    ring
  have hmass : (freeMeasure x.D).real (Iic (Energy.levelMidpoint q)) ≤ x.v := by
    rw [free_cdf_iic]
    linarith [x.D.floorRange.1]
  have hInt := budget_integral_le x.D hN ht q E hE hmass (hTail.trans hTail2)
  have hEv : E*x.v = 17280/(eta^2*alpha)/(x.M*x.v^2) := by
    rw [hE_def]; field_simp
  have hk' : Ctotal ≤ (k:ℝ) := (Nat.le_ceil Ctotal).trans (by exact_mod_cast hk)
  have hA10 : 1 ≤ x.A^10*x.v^2 := by
    have h1 : 1 ≤ x.A^(10:ℕ)*x.A^(-(1002/500:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hA0]
      exact Real.one_le_rpow hA (by norm_num)
    calc (1:ℝ) ≤ x.A^(10:ℕ)*x.A^(-(1002/500:ℝ)) := h1
      _ ≤ x.A^10*x.v^2 := mul_le_mul_of_nonneg_left hAv2 (by positivity)
  have hCt0 : 0 ≤ Ctotal := by rw [hCtotal_def]; positivity
  have hfinal : (∫ y, anchorBudget x.D q E y ∂freeMeasure x.D) ≤ k*x.A^10/x.M := by
    refine hInt.trans ?_
    rw [hEv, ← add_div, div_le_div_iff₀ (by positivity) hM]
    have h1 : 17280/(eta^2*alpha) + 16*Kth/alpha^2 = Ctotal := hCtotal_def.symm
    rw [h1]
    have h2 : Ctotal ≤ k*(x.A^10*x.v^2) := by
      calc Ctotal ≤ k := hk'
        _ = k*1 := (mul_one _).symm
        _ ≤ k*(x.A^10*x.v^2) := mul_le_mul_of_nonneg_left hA10 (by positivity)
    calc Ctotal*x.M ≤ (k*(x.A^10*x.v^2))*x.M := mul_le_mul_of_nonneg_right h2 hM.le
      _ = k*x.A^10*(x.M*x.v^2) := by ring
  refine ⟨q, anchorBudget x.D q E, hqη, anchor_budget_integrable x.D hN ht q E hE, hfinal, ?_⟩
  refine Filter.Eventually.of_forall fun y => ⟨anchor_mark x.D hN ht q y, ?_⟩
  exact anchor_budget_majorizes x.D hN ht q hqpos E (by positivity : 0 < eta*x.v)
    hEarly hlowA y

end SKSharp.Short.Proofs
