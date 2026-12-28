module
public import SX.Short.Statements.OrderedBase
public import EnergyThermalUpperApply
public import EnergyRoughThermal
public import UQGlobalThermal
public import UEarlyTailScale
public import EnergyThermalRank
public import UActualWidth
public import ShortThermalIntegrate

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp.BudgetScale SKSharp.Thermal

private theorem sot_asym_small (γ : ℝ) (hγ : 0 < γ) (B : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, radius n ^ γ * ((ell n) ^ B) ^ a ≤ c := by
  have hp0 : 0 ≤ (B:ℝ) * a := mul_nonneg (Nat.cast_nonneg B) ha
  set p : ℝ := (B:ℝ) * a with hp
  set ε : ℝ := γ / (10 * (p + 1)) with hε
  have hp1 : p + 1 ≠ 0 := by linarith
  have hεpos : 0 < ε := by positivity
  set D0 : ℝ := 1 + 1/(5*ε) with hD0
  have hD0pos : 0 < D0 := by positivity
  have hcD : 0 < c / D0 ^ p := by positivity
  have hdecay : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(γ/10))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0:ℝ) < γ/10)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hdecay.eventually (gt_mem_nhds hcD), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hell : ell n ≤ (1 + 1/(5*ε)) * (n:ℝ)^ε := by
    have hlog : Real.log (n:ℝ) ≤ (n:ℝ)^ε / ε :=
      Real.log_le_rpow_div (by positivity) hεpos
    have h1 : (1:ℝ) ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hn1) hεpos.le
    have h2 : (1/5:ℝ)*Real.log (n:ℝ) ≤ 1/(5*ε)*(n:ℝ)^ε := by
      have h3 := mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 1/5)
      have he : (1/5:ℝ)*((n:ℝ)^ε/ε) = 1/(5*ε)*(n:ℝ)^ε := by field_simp
      linarith
    have hellEq : ell n = 1+(1/5:ℝ)*Real.log (n:ℝ) := by
      unfold ell radius
      rw [Real.log_rpow hn0]
      ring
    rw [hellEq]
    nlinarith
  have hell0 : 0 ≤ ell n := by
    have := BudgetScale.ell_ge_one (show 0<n by exact_mod_cast hn1)
    linarith
  have hrad : radius n ^ γ = (n:ℝ)^(-(γ/5)) := by
    unfold radius
    rw [← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hpow : ((ell n)^B)^a = (ell n)^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell0, hp]
  have hle : (ell n)^p ≤ (D0*(n:ℝ)^ε)^p :=
    Real.rpow_le_rpow hell0 hell hp0
  have hmul : (D0*(n:ℝ)^ε)^p = D0^p*(n:ℝ)^(ε*p) := by
    rw [Real.mul_rpow hD0pos.le (by positivity), ← Real.rpow_mul hn0.le]
  have hεp : ε*p ≤ γ/10 := by
    have h1 : ε*(p+1)=γ/10 := by rw [hε]; field_simp
    have h2 := mul_le_mul_of_nonneg_left (show p ≤ p+1 by linarith) hεpos.le
    linarith
  have hcomb : (n:ℝ)^(-(γ/5))*(n:ℝ)^(ε*p) ≤ (n:ℝ)^(-(γ/10)) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
  rw [hrad, hpow]
  calc
    (n:ℝ)^(-(γ/5))*(ell n)^p ≤ (n:ℝ)^(-(γ/5))*(D0^p*(n:ℝ)^(ε*p)) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = D0^p*((n:ℝ)^(-(γ/5))*(n:ℝ)^(ε*p)) := by ring
    _ ≤ D0^p*(n:ℝ)^(-(γ/10)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ D0^p*(c/D0^p) := mul_le_mul_of_nonneg_left (le_of_lt hn) (by positivity)
    _ = c := by field_simp

private theorem sot_lower_of_asym {A Y r c a : ℝ} (hA : 0 < A) (hAY : A ≤ Y) (hY : 0 < Y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : r*Y^a ≤ c) : r ≤ c*A^(-a) := by
  have hYa : 0 < Y^a := Real.rpow_pos_of_pos hY a
  have h1 : Y^(-a) ≤ A^(-a) := Real.rpow_le_rpow_of_nonpos hA hAY (by linarith)
  rw [Real.rpow_neg hY.le] at h1
  have h2 : r ≤ c*(Y^a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hYa]
    linarith
  calc
    r ≤ c*(Y^a)⁻¹ := h2
    _ = c*(Y^a)⁻¹ := rfl
    _ ≤ c*A^(-a) := mul_le_mul_of_nonneg_left h1 hc

private theorem sot_root40 (n : ℕ) (hn : 0 < n) :
    (BudgetScale.root n)^40 = radius n^(2/5:ℝ) := by
  unfold BudgetScale.root
  rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_pos hn).le]
  norm_num

set_option maxHeartbeats 1000000 in
public theorem ShortOrderedTailThermal : SKSharp.ShortOrderedTailThermalStatement := by
  unfold SKSharp.ShortOrderedTailThermalStatement SKSharp.ShortOrderedAlong
  intro s
  obtain ⟨Wcut, Kcut, hWcut, hKcut, hThermal⟩ :=
    SKSharp.Thermal.actualUpperThermalTail s.beta
  obtain ⟨Btherm, hBtherm, hThermPoint⟩ :=
    native.thermal.2 s.β (zero_lt_one.trans s.beta)
  obtain ⟨Cwidth, Ccdf, hCwidth, hCcdf, hEnvelope⟩ :=
    SKSharp.trialCenterCDFEnvelope s.beta
  have hCcdfPos : 0 < Ccdf := zero_lt_one.trans_le hCcdf
  have hCwidthPos : 0 < Cwidth := zero_lt_one.trans_le hCwidth
  have hCutAlpha : 0 < 1/(4*Ccdf) := by positivity
  let CLog : ℝ := 6 + Real.log (4*Ccdf)
  let CTail : ℝ := 4*Ccdf*Kcut*CLog
  have hLogConst : 0 ≤ Real.log (4*Ccdf) :=
    Real.log_nonneg (by nlinarith [hCcdf])
  have hCLogPos : 0 < CLog := by dsimp [CLog]; linarith
  have hCTailPos : 0 < CTail := by
    dsimp [CTail]
    positivity
  let k₀ : ℕ := max 100000 (⌈CTail⌉₊ + 1)
  have hk₀bound : ∀ k : ℕ, k₀ ≤ k → 100000 ≤ k ∧ CTail ≤ (k:ℝ) := by
    intro k hk
    constructor
    · exact (le_max_left _ _).trans hk
    · have hc : ⌈CTail⌉₊ ≤ k := by
        exact (Nat.le_trans (Nat.le_add_right _ _) (le_max_right _ _)).trans hk
      have hc' : (⌈CTail⌉₊ : ℝ) ≤ (k:ℝ) := by exact_mod_cast hc
      exact le_trans (Nat.le_ceil CTail) hc'
  have hEllCoeff : ∀ᶠ n : ℕ in atTop,
      Btherm * (logSize n)^2 ≤ (ell n)^100 := by
    have hpow : Tendsto (fun n : ℕ => (ell n)^98) atTop atTop := by
      exact (tendsto_pow_atTop (by norm_num : (98:ℕ) ≠ 0)).comp BudgetScale.ell_tendsto
    filter_upwards [hpow.eventually_ge_atTop (36*Btherm), eventually_gt_atTop (0:ℕ)]
      with n hpow hn
    have hn' : 0 < n := hn
    have hlog := SKSharp.UpperFlank.logSize_le_ell hn'
    have hLogNonneg : 0 ≤ logSize n := by
      unfold logSize
      exact add_nonneg zero_le_one (Real.log_nonneg (by
        have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
        linarith))
    have hEllOne : 1 ≤ ell n := BudgetScale.ell_ge_one hn'
    calc
      Btherm*(logSize n)^2 ≤ Btherm*(5*ell n)^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hLogNonneg hlog 2) hBtherm.le
      _ = 25*Btherm*(ell n)^2 := by ring
      _ ≤ 36*Btherm*(ell n)^2 := by nlinarith [sq_nonneg (ell n)]
      _ ≤ (ell n)^98*(ell n)^2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (ell n)^100 := by rw [← pow_add]
  have hkEvent : ∀ᶠ k : ℕ in atTop, k₀ ≤ k := eventually_ge_atTop k₀
  filter_upwards [hkEvent] with k hk₀
  have hkfacts := hk₀bound k hk₀
  have hk100 : 100000 ≤ k := hkfacts.1
  have hkRpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hkCTail : CTail ≤ (k:ℝ) := hkfacts.2
  have hkSq : CTail ≤ (k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
  let α : ℝ := 1/(4*Ccdf)
  have hα : 0 < α := hCutAlpha
  have hαle : α ≤ 1/4 := by
    dsimp [α]
    apply (div_le_div_iff₀ (by positivity : (0:ℝ)<4*Ccdf) (by norm_num : (0:ℝ)<4)).2
    nlinarith [hCcdf]
  have hElo : ∀ᶠ n : ℕ in atTop,
      radius n^(1/4000:ℝ) * ((ell n)^s.B)^(1002/500:ℝ) ≤ α/(k:ℝ)^2 :=
    sot_asym_small (1/4000:ℝ) (by norm_num) s.B (1002/500:ℝ) (by norm_num)
      (α/(k:ℝ)^2) (div_pos hα (pow_pos hkRpos 2))
  have hEwidth : ∀ᶠ n : ℕ in atTop,
      radius n^(2/5:ℝ) * ((ell n)^s.B)^(1002/250:ℝ) ≤
        α^2/(Wcut*s.Q*(k:ℝ)^4) :=
    sot_asym_small (2/5:ℝ) (by norm_num) s.B (1002/250:ℝ) (by norm_num)
      (α^2/(Wcut*s.Q*(k:ℝ)^4))
      (div_pos (sq_pos_of_pos hα) (mul_pos (mul_pos hWcut (by linarith [s.q]))
        (pow_pos hkRpos 4)))
  have hEcdf : ∀ᶠ n : ℕ in atTop,
      radius n^(2/5:ℝ) * ((ell n)^s.B)^(1002/500:ℝ) ≤
        (2*α)/(Cwidth*s.Q*(k:ℝ)^2) :=
    sot_asym_small (2/5:ℝ) (by norm_num) s.B (1002/500:ℝ) (by norm_num)
      ((2*α)/(Cwidth*s.Q*(k:ℝ)^2))
      (div_pos (mul_pos (by norm_num) hα)
        (mul_pos (mul_pos hCwidthPos (by linarith [s.q])) (pow_pos hkRpos 2)))
  have hEllCoeffN := hEllCoeff
  filter_upwards [hThermal, hElo, hEwidth, hEcdf, hEllCoeffN,
    eventually_ge_atTop (2:ℕ)] with n hThermalN hEloN hEwidthN hEcdfN hEllCoeffn hn2
  intro d hkA hgeom
  let D := d.x.D
  let ν := d.ν
  let M := d.x.M
  have hNn : D.N = n := d.x.time.1
  have hβD : D.β = s.β := d.x.time.2.1
  have hDρ : D.ρ = d.x.ρ := d.x.time.2.2.1
  have hTrial : MomentTrial D := hgeom.trial
  have hN : 2 ≤ D.N := hTrial.1
  have hρpos : 0 < D.ρ := hTrial.2.2.1
  have hM : 0 < M := by
    change 0 < clockMass D.N D.β D.ρ
    exact Energy.clockMass_pos D hρpos
  have hMne : M ≠ 0 := hM.ne'
  have hA : (k:ℝ) ≤ d.x.A := hkA
  have hA1 : 1 ≤ d.x.A := by linarith [hk100]
  have hApos : 0 < d.x.A := by linarith
  have hL1 : 1 ≤ d.L := by
    unfold ShortOrderedData.L
    exact le_add_of_nonneg_right (Real.log_nonneg hA1)
  have hL0 : 0 ≤ d.L := by linarith
  have hCTailBudget : CTail*d.L ≤ (k:ℝ)^2*d.L^2 := by
    have hkLeSq : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    have hLLeSq : d.L ≤ d.L^2 := by nlinarith
    calc
      CTail*d.L ≤ (k:ℝ)*d.L := mul_le_mul_of_nonneg_right hkCTail hL0
      _ ≤ (k:ℝ)^2*d.L^2 :=
        mul_le_mul hkLeSq hLLeSq hL0 (sq_nonneg (k:ℝ))
  have hApoly : d.x.A ≤ (ell n)^s.B := d.x.poly
  have hYpos : 0 < (ell n)^s.B := by
    exact pow_pos (by linarith [BudgetScale.ell_ge_one (show 0<n by omega)]) _
  have hYnonneg : 0 ≤ (ell n)^s.B := hYpos.le
  have hpowA : (d.x.A^(-(501/500:ℝ)))^2 = d.x.A^(-(1002/500:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]
    congr 1
    norm_num
  have hpowA2 : (d.x.A^(-(1002/500:ℝ)))^2 = d.x.A^(-(1002/250:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]
    congr 1
    norm_num
  have hvpos : 0 < d.x.v :=
    (Real.rpow_pos_of_pos hApos _).trans_le d.x.high
  have hLowerW (w : ℝ) (hw : w ∈ Icc ((d.u k)^2) 1) :
      d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 ≤ w := by
    have hbase : d.x.A^(-(501/500:ℝ)) ≤ d.x.v := d.x.high
    have hdiv : d.x.A^(-(501/500:ℝ))/(k:ℝ) ≤ d.x.v/(k:ℝ) :=
      div_le_div_of_nonneg_right hbase hkRpos.le
    have hsq : (d.x.A^(-(501/500:ℝ))/(k:ℝ))^2 ≤ (d.x.v/(k:ℝ))^2 :=
      pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hApos.le _) hkRpos.le) hdiv 2
    have heq : (d.x.A^(-(501/500:ℝ))/(k:ℝ))^2 =
        d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 := by rw [div_pow, hpowA]
    calc
      d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 =
          (d.x.A^(-(501/500:ℝ))/(k:ℝ))^2 := heq.symm
      _ ≤ (d.x.v/(k:ℝ))^2 := hsq
      _ = (d.u k)^2 := rfl
      _ ≤ w := hw.1
  have hEnvelopeN := hEnvelope n (by omega) d.x.ρ d.x.hρ d.x.ht
    d.x.O d.x.time d.x.ordinary d.x.μ d.x.penalty
  obtain ⟨hDeltaFloor, hRoot⟩ := hEnvelopeN
  have hDeltaPos : 0 < Cwidth*pressureWidth D := by
    have hncast : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    exact (inv_pos.mpr hncast).trans_le hDeltaFloor
  have hpWidth : 0 < pressureWidth D := by
    by_contra hn
    have hnp : pressureWidth D ≤ 0 := le_of_not_gt hn
    have hmul : Cwidth*pressureWidth D ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hCwidthPos.le hnp
    linarith
  have hPressureLe : pressureWidth D ≤ s.Q*(BudgetScale.root n)^40 := by
    have hle : pressureWidth D ≤ s.Cw*pressureWidth D :=
      le_mul_of_one_le_left hpWidth.le s.cw
    exact hle.trans d.x.delta
  have hnPos : 0 < n := by omega
  have hRoot40 : (BudgetScale.root n)^40 = radius n^(2/5:ℝ) := sot_root40 n hnPos
  have hRootCmpCDF (q : Level) : cdf D q ≤ Ccdf*((q:ℝ)+Cwidth*pressureWidth D) :=
    (hRoot.1 (q:ℝ) q.property).1
  have hρParam : d.x.ρ ≤ SKSharp.LowerTruncation.parameter n ^ 32 := by
    have hStart : hardStart n = radius n^2 := by
      unfold hardStart endpointWidth radius
      rfl
    have hStartPos : 0 < hardStart n := by
      rw [hStart]
      exact pow_pos (radius_pos hnPos) 2
    have hAdef : d.x.A = d.x.ρ/hardStart n := by
      change D.ρ/hardStart D.N = _
      rw [hNn, hDρ]
    have hρA : d.x.A*hardStart n = d.x.ρ := by
      rw [hAdef]
      exact div_mul_cancel₀ _ hStartPos.ne'
    have hcap : d.x.A ≤ radius n^(-(7/20:ℝ)) := d.x.cap
    have hscaleEq : radius n^(-(7/20:ℝ))*hardStart n = radius n^(33/20:ℝ) := by
      rw [hStart, ← Real.rpow_natCast, ← Real.rpow_add (radius_pos (by omega))]
      congr 1
      norm_num
    have hparamEq : SKSharp.LowerTruncation.parameter n^32 = radius n^(1/2:ℝ) := by
      unfold SKSharp.LowerTruncation.parameter
      rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_pos (by omega)).le]
      congr 1
      norm_num
    have hpowle : radius n^(33/20:ℝ) ≤ radius n^(1/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (radius_pos (by omega))
        (radius_le (by omega)) (by norm_num)
    rw [hparamEq]
    calc
      d.x.ρ = d.x.A*hardStart n := hρA.symm
      _ ≤ radius n^(-(7/20:ℝ))*hardStart n :=
        mul_le_mul_of_nonneg_right hcap hStartPos.le
      _ = radius n^(33/20:ℝ) := hscaleEq
      _ ≤ radius n^(1/2:ℝ) := hpowle
  have hFiniteFree : IsFiniteMeasure (freeMeasure D) :=
    parisiFreeMeasure_finite D.profile.val D.s
  have hGlobalIntegrable : Integrable (physicalThermalSquare D) (freeMeasure D) :=
    Energy.physicalThermalSquare_integrable D hN hρpos (freeMeasure D)
  have hPointwise : ∀ q ∈ freeSupport D,
      physicalThermalSquare D q ≤
        Btherm*(logSize D.N)^2/(M*(cdf D q)^2) := by
    intro q hq
    have hp := (hThermPoint D hβD hTrial).1 q hq
    exact (le_add_of_nonneg_left (Thermal.native_longitudinal_nonneg D q)).trans hp
  have hGlobal := SKSharp.UpperFlank.thermalSquare_full_price D hN hρpos
    (mul_nonneg hBtherm.le (sq_nonneg (logSize D.N))) hPointwise
  refine ⟨?_, ?_, ?_⟩
  · change Integrable (physicalThermalSquare D) (freeMeasure D)
    exact hGlobalIntegrable
  · have hden : 0 < M*D.s := mul_pos hM D.floorRange.1
    have hE2 : Btherm*(logSize D.N)^2 ≤ (ell D.N)^100 := by
      have h2 := hEllCoeffn
      rw [← hNn] at h2
      exact h2
    change (∫ z, physicalThermalSquare D z ∂freeMeasure D) ≤
      (ell D.N)^100/(M*D.s)
    exact le_trans (b := Btherm*(logSize D.N)^2/(M*D.s)) hGlobal
      (div_le_div_of_nonneg_right hE2 hden.le)
  · intro w hw
    have hQpos : (0:ℝ) < s.Q := lt_of_lt_of_le one_pos s.q
    let rcut : ℝ := α*w
    have hwpos : 0 < w := (sq_pos_of_pos (div_pos hvpos hkRpos)).trans_le hw.1
    have hrpos : 0 < rcut := mul_pos hα hwpos
    have hLower := hLowerW w hw
    have hlowcut : radius n^(1/4000:ℝ) ≤ rcut := by
      have hlow := sot_lower_of_asym hApos hApoly hYpos (by norm_num) (by positivity) hEloN
      have hlow' : radius n^(1/4000:ℝ) ≤ α*(d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2) := by
        calc
          _ ≤ α/(k:ℝ)^2*d.x.A^(-(1002/500:ℝ)) := hlow
          _ = α*(d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2) := by ring
      exact hlow'.trans (mul_le_mul_of_nonneg_left hLower hα.le)
    have hwidth : Wcut*pressureWidth D ≤ rcut^2 := by
      have hWidthAsym := sot_lower_of_asym hApos hApoly hYpos (by norm_num)
        (div_pos (sq_pos_of_pos hα) (mul_pos (mul_pos hWcut hQpos)
          (pow_pos hkRpos 4))).le hEwidthN
      have hpowSquare : (d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2)^2 =
          d.x.A^(-(1002/250:ℝ))/(k:ℝ)^4 := by
        rw [div_pow, hpowA2]; ring
      have hLowerSq : (d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2)^2 ≤ w^2 :=
        pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hApos.le _) (sq_nonneg (k:ℝ)))
          hLower 2
      have hUpper : Wcut*pressureWidth D ≤
          Wcut*s.Q*radius n^(2/5:ℝ) := by
        calc
          _ ≤ Wcut*(s.Q*(BudgetScale.root n)^40) :=
            mul_le_mul_of_nonneg_left hPressureLe hWcut.le
          _ = Wcut*s.Q*radius n^(2/5:ℝ) := by rw [hRoot40]; ring
      have hAsymMul : Wcut*s.Q*radius n^(2/5:ℝ) ≤
          α^2*d.x.A^(-(1002/250:ℝ))/(k:ℝ)^4 := by
        have h := mul_le_mul_of_nonneg_left hWidthAsym (mul_pos hWcut hQpos).le
        have he : Wcut*s.Q*(α^2/(Wcut*s.Q*(k:ℝ)^4)*d.x.A^(-(1002/250:ℝ))) =
            α^2*d.x.A^(-(1002/250:ℝ))/(k:ℝ)^4 := by
          field_simp
        simpa [he] using h
      calc
        Wcut*pressureWidth D ≤ Wcut*s.Q*radius n^(2/5:ℝ) := hUpper
        _ ≤ α^2*d.x.A^(-(1002/250:ℝ))/(k:ℝ)^4 := hAsymMul
        _ = α^2*(d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2)^2 := by rw [hpowSquare]; ring
        _ ≤ α^2*w^2 := mul_le_mul_of_nonneg_left hLowerSq (sq_nonneg α)
        _ = rcut^2 := by dsimp [rcut]; ring
    have hDeltaSmall : Cwidth*pressureWidth D ≤ 2*α*w := by
      have hCdfAsym := sot_lower_of_asym hApos hApoly hYpos (by norm_num)
        (div_pos (mul_pos two_pos hα) (mul_pos (mul_pos hCwidthPos hQpos)
          (pow_pos hkRpos 2))).le hEcdfN
      have hUpper : Cwidth*pressureWidth D ≤ Cwidth*s.Q*radius n^(2/5:ℝ) := by
        calc
          _ ≤ Cwidth*(s.Q*(BudgetScale.root n)^40) :=
            mul_le_mul_of_nonneg_left hPressureLe hCwidthPos.le
          _ = Cwidth*s.Q*radius n^(2/5:ℝ) := by rw [hRoot40]; ring
      have hAsymMul : Cwidth*s.Q*radius n^(2/5:ℝ) ≤
          2*α*d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 := by
        have h := mul_le_mul_of_nonneg_left hCdfAsym
          (mul_pos hCwidthPos hQpos).le
        have he : Cwidth*s.Q*((2*α)/(Cwidth*s.Q*(k:ℝ)^2)*
            d.x.A^(-(1002/500:ℝ))) =
            2*α*d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 := by field_simp
        simpa [he] using h
      calc
        Cwidth*pressureWidth D ≤ Cwidth*s.Q*radius n^(2/5:ℝ) := hUpper
        _ ≤ 2*α*d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 := hAsymMul
        _ ≤ 2*α*w := by
          have h2 := mul_le_mul_of_nonneg_left hLower (mul_pos two_pos hα).le
          rw [mul_div_assoc]
          exact h2
    have hr : rcut = α*w := rfl
    have hα' : α*Ccdf = 1/4 := by
      show 1/(4*Ccdf)*Ccdf = 1/4
      field_simp
    have hαinv : α⁻¹ = 4*Ccdf := by
      show (1/(4*Ccdf))⁻¹ = 4*Ccdf
      rw [one_div, inv_inv]
    have htwor : 2*rcut ≤ 1 := by
      rw [hr]
      have h1 : α*w ≤ 1/4*1 := mul_le_mul hαle hw.2 hwpos.le (by norm_num)
      linarith
    have hactual := hThermalN d.x.ρ d.x.hρ hρParam d.x.O d.x.time d.x.ordinary
      d.x.μ d.x.penalty rcut hlowcut htwor hwidth
    have hactual' :
        (∫ q in cutoffBand (2*rcut), physicalThermalSquare D q ∂freeMeasure D) ≤
          Kcut*(1+Real.log (1/rcut))/(M*rcut) := hactual
    have hset : {q : Level | w ≤ cdf D q} ⊆ cutoffBand (2*rcut) := by
      intro q hq
      have hq' : w ≤ cdf D q := hq
      change 2*rcut ≤ (q:ℝ)
      have hroot := hRootCmpCDF q
      have h1 : Ccdf*(Cwidth*pressureWidth D) ≤ Ccdf*(2*α*w) :=
        mul_le_mul_of_nonneg_left hDeltaSmall hCcdfPos.le
      have h2 : Ccdf*(2*α*w) = w/2 := by
        rw [show Ccdf*(2*α*w) = 2*(α*Ccdf)*w by ring, hα']; ring
      have h3 : w ≤ Ccdf*(q:ℝ) + Ccdf*(Cwidth*pressureWidth D) := by
        have := hq'.trans hroot
        linarith [mul_add Ccdf (q:ℝ) (Cwidth*pressureWidth D)]
      have h4 : Ccdf*(2*rcut) ≤ Ccdf*(q:ℝ) := by
        rw [hr, show Ccdf*(2*(α*w)) = Ccdf*(2*α*w) by ring]
        linarith
      exact le_of_mul_le_mul_left h4 hCcdfPos
    have hsetMono := setIntegral_mono_set hGlobalIntegrable.integrableOn
      (ae_of_all _ fun q => (Energy.physicalThermalSquare_mem D q).1)
      (ae_of_all _ fun q hq => hset hq)
    have htailActual :
        (∫ q in {q : Level | w ≤ cdf D q}, physicalThermalSquare D q ∂freeMeasure D) ≤
          Kcut*(1+Real.log (1/rcut))/(M*rcut) := hsetMono.trans hactual'
    have hAx : 0 < d.x.A^(1002/500:ℝ) := Real.rpow_pos_of_pos hApos _
    have hk2 : (0:ℝ) < (k:ℝ)^2 := pow_pos hkRpos 2
    have h4C : (0:ℝ) < 4*Ccdf := by linarith
    have hLowerWInv : w⁻¹ ≤ d.x.A^(1002/500:ℝ)*(k:ℝ)^2 := by
      have hpos : 0 < d.x.A^(-(1002/500:ℝ))/(k:ℝ)^2 :=
        div_pos (Real.rpow_pos_of_pos hApos _) hk2
      have h1 := inv_anti₀ hpos hLower
      rw [Real.rpow_neg hApos.le, div_eq_mul_inv, mul_inv, inv_inv, inv_inv] at h1
      exact h1
    have hInvCut : 1/rcut ≤ 4*Ccdf*(d.x.A^(1002/500:ℝ)*(k:ℝ)^2) := by
      rw [hr, one_div, mul_inv, hαinv]
      exact mul_le_mul_of_nonneg_left hLowerWInv h4C.le
    have hLogExpand :
        Real.log (4*Ccdf*(d.x.A^(1002/500:ℝ)*(k:ℝ)^2)) =
          Real.log (4*Ccdf)+((1002/500:ℝ)*Real.log d.x.A+2*Real.log (k:ℝ)) := by
      rw [Real.log_mul h4C.ne' (mul_pos hAx hk2).ne',
        Real.log_mul hAx.ne' hk2.ne', Real.log_rpow hApos, Real.log_pow]
      push_cast
      ring
    have hLogCut : 1+Real.log (1/rcut) ≤ CLog*d.L := by
      have hLogI := Real.log_le_log (one_div_pos.mpr hrpos) hInvCut
      have hLogAK : Real.log (k:ℝ) ≤ Real.log d.x.A :=
        Real.log_le_log hkRpos hA
      have hLogA : 0 ≤ Real.log d.x.A := Real.log_nonneg hA1
      rw [hLogExpand] at hLogI
      show 1+Real.log (1/rcut) ≤ (6 + Real.log (4*Ccdf))*(1+Real.log d.x.A)
      nlinarith [mul_nonneg hLogConst hLogA]
    have hKC : 0 ≤ 4*Ccdf*Kcut := (mul_pos h4C hKcut).le
    have hNumer : 4*Ccdf*Kcut*(1+Real.log (1/rcut)) ≤
        ((k:ℝ)*d.L)^2 := by
      have h1 : 4*Ccdf*Kcut*(1+Real.log (1/rcut)) ≤ 4*Ccdf*Kcut*(CLog*d.L) :=
        mul_le_mul_of_nonneg_left hLogCut hKC
      have h2 : 4*Ccdf*Kcut*(CLog*d.L) = CTail*d.L := by
        show 4*Ccdf*Kcut*(CLog*d.L) = 4*Ccdf*Kcut*CLog*d.L
        ring
      rw [mul_pow]
      linarith
    have hTailCoeff : Kcut*(1+Real.log (1/rcut))/(M*rcut) ≤
        ((k:ℝ)*d.L)^2/(M*w) := by
      have key : Kcut*(1+Real.log (1/rcut)) ≤ ((k:ℝ)*d.L)^2*α := by
        have h1 := mul_le_mul_of_nonneg_right hNumer hα.le
        have e : 4*Ccdf*Kcut*(1+Real.log (1/rcut))*α = Kcut*(1+Real.log (1/rcut)) := by
          rw [show 4*Ccdf*Kcut*(1+Real.log (1/rcut))*α =
            4*(α*Ccdf)*(Kcut*(1+Real.log (1/rcut))) by ring, hα']
          ring
        linarith
      rw [div_le_div_iff₀ (mul_pos hM hrpos) (mul_pos hM hwpos)]
      have hMw : 0 ≤ M*w := (mul_pos hM hwpos).le
      calc Kcut*(1+Real.log (1/rcut))*(M*w) ≤ ((k:ℝ)*d.L)^2*α*(M*w) :=
            mul_le_mul_of_nonneg_right key hMw
        _ = ((k:ℝ)*d.L)^2*(M*rcut) := by rw [hr]; ring
    exact htailActual.trans hTailCoeff

private theorem sot_cdf_inv_sq_tail (D : Trial) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    (∫ q in {q : Level | w ≤ cdf D q}, ((cdf D q)⁻¹)^2 ∂freeMeasure D) ≤ 4 / w := by
  let ν := freeMeasure D
  let f : Level → ℝ := fun q => ((cdf D q)⁻¹)^2
  have hfinite : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hs := D.floorRange.1
  have hs1 : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hpos (q : Level) : 0 < cdf D q :=
    hs.trans_le (parisiCDF_floor_at_overlap _ _ D.profile.property q)
  have hcdf : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hf : Measurable f := by
    dsimp [f]
    exact (hcdf.inv).pow_const 2
  have hi : Integrable f ν := by
    let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
    refine Integrable.of_bound hf.aestronglyMeasurable (D.s⁻¹ ^ 2) (.of_forall fun q => ?_)
    dsimp [f]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos q).le)
      (inv_anti₀ hs (parisiCDF_floor_at_overlap _ _ D.profile.property q)) 2
  have htotal : ν.real univ ≤ 1 := by
    calc
      ν.real univ ≤ ν.real {q : Level | cdf D q ≤ 1} :=
        measureReal_mono (μ := ν) (fun q _ => (Paper.parisiCDF_le_one _ _))
      _ ≤ max 0 (1-D.s) := Energy.freeRank_sublevel_mass D 1
      _ ≤ 1 := max_le (by norm_num) (by linarith only [hs])
  have htail (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
      (∫ q in {q : Level | p ≤ cdf D q}, f q ∂ν) ≤ 4 / p := by
    let S (a : ℝ) : Set Level := {q | a ≤ cdf D q}
    let B (a : ℝ) : Set Level := {q | a ≤ cdf D q ∧ cdf D q < 2*a}
    have hSmeas (a : ℝ) : MeasurableSet (S a) :=
      measurableSet_le measurable_const hcdf
    have hBmeas (a : ℝ) : MeasurableSet (B a) :=
      (measurableSet_le measurable_const hcdf).inter
        (measurableSet_lt hcdf measurable_const)
    have hBand (a : ℝ) (ha : 0 < a) :
        (∫ q in B a, f q ∂ν) ≤ 2 / a := by
      have hMass : ν.real (B a) ≤ 2*a := by
        calc
          _ ≤ ν.real {q : Level | cdf D q ≤ 2*a} :=
            measureReal_mono (μ := ν) (fun q hq => le_of_lt hq.2)
          _ ≤ max 0 (2*a-D.s) := Energy.freeRank_sublevel_mass D (2*a)
          _ ≤ 2*a := max_le (by positivity) (by linarith only [hs.le])
      calc
        _ ≤ ∫ q in B a, (a⁻¹)^2 ∂ν := by
          apply setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
            (hBmeas a)
          intro q hq
          dsimp [f]
          apply pow_le_pow_left₀ (inv_nonneg.mpr (hpos q).le) _ 2
          exact inv_anti₀ ha hq.1
        _ = (a⁻¹)^2 * ν.real (B a) := by
          rw [setIntegral_const, smul_eq_mul]
          ring
        _ ≤ (a⁻¹)^2 * (2*a) :=
          mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
        _ = 2/a := by field_simp [ha.ne']
    have haux : ∀ N : ℕ, ∀ p : ℝ, 0 < p → p ≤ 1 →
        1 ≤ (2:ℝ)^N*p → (∫ q in S p, f q ∂ν) ≤ 4/p := by
      intro N
      induction N with
      | zero =>
          intro p hp hp1 hpow
          have hpEq : p = 1 := by norm_num at hpow; linarith
          subst p
          have hpoint : ∀ q ∈ S 1, f q ≤ 1 := by
            intro q hq
            have heq : cdf D q = 1 := le_antisymm (Paper.parisiCDF_le_one _ _) hq
            dsimp [f]
            rw [heq]
            norm_num
          have hmass : ν.real (S 1) ≤ 1 := by
            exact (measureReal_mono (μ := ν) (fun q _ => trivial)).trans htotal
          calc
            _ ≤ ∫ q in S 1, (1:ℝ) ∂ν := by
              apply setIntegral_mono_on hi.integrableOn (integrable_const 1).integrableOn
                (hSmeas 1)
              exact hpoint
            _ = ν.real (S 1) := by rw [setIntegral_const, smul_eq_mul]; ring
            _ ≤ 1 := hmass
            _ ≤ 4/1 := by norm_num
      | succ N ih =>
          intro p hp hp1 hpow
          by_cases hdouble : 2*p ≤ 1
          · let A := S p
            let Bp := B p
            let Cp := S (2*p)
            have hsplit : A = Bp ∪ Cp := by
              ext q
              dsimp [A, Bp, Cp, S, B]
              constructor
              · intro hq
                by_cases hq2 : cdf D q < 2*p
                · exact Or.inl ⟨hq, hq2⟩
                · exact Or.inr (not_lt.mp hq2)
              · rintro (⟨h1, _⟩ | h2)
                · exact h1
                · change 2*p ≤ cdf D q at h2
                  linarith
            have hdisj : Disjoint Bp Cp := by
              rw [Set.disjoint_left]
              intro q hq1 hq2
              exact (not_lt_of_ge hq2) hq1.2
            have hsucc : 1 ≤ (2:ℝ)^N*(2*p) := by
              have he : (2:ℝ)^(N+1)*p = (2:ℝ)^N*(2*p) := by rw [pow_succ]; ring
              rw [← he]
              exact hpow
            have hCp : (∫ q in Cp, f q ∂ν) ≤ 4/(2*p) :=
              ih (2*p) (by positivity) hdouble hsucc
            have hUnion := setIntegral_union hdisj (hSmeas (2*p)) hi.integrableOn hi.integrableOn
            rw [← hsplit] at hUnion
            calc
              _ = (∫ q in Bp, f q ∂ν) + ∫ q in Cp, f q ∂ν := hUnion
              _ ≤ 2/p + 4/(2*p) := add_le_add (hBand p hp) hCp
              _ = 4/p := by field_simp [hp.ne']; ring
          · have hpHalf : (1/2:ℝ) < p := by linarith
            have hmass : ν.real (S p) ≤ 1 :=
              (measureReal_mono (μ := ν) (fun _ _ => trivial)).trans htotal
            have hpoint : ∀ q ∈ S p, f q ≤ (p⁻¹)^2 := by
              intro q hq
              dsimp [f]
              exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos q).le) (inv_anti₀ hp hq) 2
            calc
              _ ≤ ∫ q in S p, (p⁻¹)^2 ∂ν := by
                apply setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
                  (hSmeas p)
                exact hpoint
              _ = (p⁻¹)^2 * ν.real (S p) := by rw [setIntegral_const, smul_eq_mul]; ring
              _ ≤ (p⁻¹)^2 := by
                calc
                  (p⁻¹)^2 * ν.real (S p) ≤ (p⁻¹)^2 * 1 :=
                    mul_le_mul_of_nonneg_left hmass (sq_nonneg _)
                  _ = (p⁻¹)^2 := by ring
              _ ≤ 4/p := by
                have hp0 : 0 < p := hp
                have hp' : 1/p ≤ 2 := (div_le_iff₀ hp0).2 (by linarith)
                calc
                  (p⁻¹)^2 = (1/p)^2 := by norm_num [one_div]
                  _ ≤ 2/p := by
                    calc
                      (1/p)^2 = (1/p)*(1/p) := by ring
                      _ ≤ 2*(1/p) := mul_le_mul_of_nonneg_right hp' (by positivity)
                      _ = 2/p := by ring
                  _ ≤ 4/p := div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hp.le
    obtain ⟨N, _, hN⟩ := exists_nat_pow_near (one_le_inv_iff₀.mpr ⟨hp, hp1⟩)
      (by norm_num : 1 < (2:ℝ))
    have hN' : 1 ≤ (2:ℝ)^(N+1)*p := by
      have hm := mul_lt_mul_of_pos_right hN hp
      rw [inv_mul_cancel₀ hp.ne'] at hm
      exact hm.le
    simpa only [S] using haux (N+1) p hp hp1 hN'
  exact htail w hw hw1

end SKSharp.Short.Proofs
