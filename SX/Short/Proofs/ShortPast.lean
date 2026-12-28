module
public import SX.Short.Statements.Mixed
public import EnergyThermalUpperApply
public import EnergyThermalRank
public import UQEarlierPrice
public import UQExteriorClock
public import EnergyExteriorPrediction

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology
open SKUpper

private theorem one_le_natCast {n : ℕ} (hn : 1 ≤ n) : (1:ℝ) ≤ (n:ℝ) := by
  exact_mod_cast hn

private theorem radius_eq (n : ℕ) : SKSharp.radius n = (n:ℝ) ^ (-(1/5:ℝ)) := rfl

private theorem radius_pos_nat {n : ℕ} (hn : 1 ≤ n) : 0 < SKSharp.radius n := by
  rw [radius_eq]
  exact Real.rpow_pos_of_pos (by linarith [one_le_natCast hn]) _

private theorem radius_le_one_nat {n : ℕ} (hn : 1 ≤ n) : SKSharp.radius n ≤ 1 := by
  rw [radius_eq]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_natCast hn) (by norm_num)

private theorem log_radius_nat {n : ℕ} (hn : 1 ≤ n) :
    Real.log (SKSharp.radius n) = -(1/5:ℝ) * Real.log n := by
  rw [radius_eq, Real.log_rpow (by linarith [one_le_natCast hn])]

private theorem ell_eq_nat {n : ℕ} (hn : 1 ≤ n) :
    SKSharp.BudgetScale.ell n = 1 + (1/5:ℝ) * Real.log n := by
  unfold SKSharp.BudgetScale.ell
  rw [log_radius_nat hn]
  ring

private theorem one_le_ell {n : ℕ} (hn : 1 ≤ n) : 1 ≤ SKSharp.BudgetScale.ell n := by
  rw [ell_eq_nat hn]
  have := Real.log_nonneg (one_le_natCast hn)
  linarith

private theorem ell_le_rpow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    SKSharp.BudgetScale.ell n ≤ (1 + 1/(5*ε)) * (n:ℝ) ^ ε := by
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hlog : Real.log n ≤ (n:ℝ) ^ ε / ε := Real.log_le_rpow_div hn0 hε
  have h1 : (1:ℝ) ≤ (n:ℝ) ^ ε := Real.one_le_rpow (one_le_natCast hn) hε.le
  have h2 : (1/5:ℝ) * Real.log n ≤ 1/(5*ε) * (n:ℝ) ^ ε := by
    have h3 := mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 1/5)
    have h4 : (1/5:ℝ) * ((n:ℝ) ^ ε / ε) = 1/(5*ε) * (n:ℝ) ^ ε := by
      field_simp
    linarith
  rw [ell_eq_nat hn]
  have h5 : (1 + 1/(5*ε)) * (n:ℝ) ^ ε = (n:ℝ) ^ ε + 1/(5*ε) * (n:ℝ) ^ ε := by ring
  linarith

private theorem asym_small (γ : ℝ) (hγ : 0 < γ) (B : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, SKSharp.radius n ^ γ * ((SKSharp.BudgetScale.ell n) ^ B) ^ a ≤ c := by
  have hp0 : 0 ≤ (B:ℝ) * a := mul_nonneg (Nat.cast_nonneg B) ha
  set p : ℝ := (B:ℝ) * a with hp
  set ε : ℝ := γ / (10 * (p + 1)) with hε
  have hp1 : p + 1 ≠ 0 := by linarith
  have hεpos : 0 < ε := by positivity
  set D0 : ℝ := 1 + 1/(5*ε) with hD0
  have hD0pos : 0 < D0 := by positivity
  have hcD : 0 < c / D0 ^ p := by positivity
  have hdecay : Tendsto (fun n : ℕ => (n:ℝ) ^ (-(γ/10))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0:ℝ) < γ/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hdecay.eventually (gt_mem_nhds hcD), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ) < n := by linarith [one_le_natCast hn1]
  have hell := ell_le_rpow hn1 hεpos
  have hell1 := one_le_ell hn1
  have hell0 : 0 ≤ SKSharp.BudgetScale.ell n := by linarith
  have hrad : SKSharp.radius n ^ γ = (n:ℝ) ^ (-(γ/5)) := by
    rw [radius_eq, ← Real.rpow_mul hn0.le]
    congr 1
    ring
  have hpow : ((SKSharp.BudgetScale.ell n) ^ B) ^ a = (SKSharp.BudgetScale.ell n) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hell0, hp]
  have hle : (SKSharp.BudgetScale.ell n) ^ p ≤ (D0 * (n:ℝ) ^ ε) ^ p :=
    Real.rpow_le_rpow hell0 hell hp0
  have hmul : (D0 * (n:ℝ) ^ ε) ^ p = D0 ^ p * (n:ℝ) ^ (ε * p) := by
    rw [Real.mul_rpow hD0pos.le (by positivity), ← Real.rpow_mul hn0.le]
  have hεp : ε * p ≤ γ/10 := by
    have h1 : ε * (p+1) = γ/10 := by
      rw [hε]
      field_simp
    have h2 := mul_le_mul_of_nonneg_left (show p ≤ p + 1 by linarith) hεpos.le
    linarith
  have hcomb : (n:ℝ) ^ (-(γ/5)) * (n:ℝ) ^ (ε * p) ≤ (n:ℝ) ^ (-(γ/10)) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_natCast hn1) (by linarith)
  rw [hrad, hpow]
  calc (n:ℝ) ^ (-(γ/5)) * (SKSharp.BudgetScale.ell n) ^ p
      ≤ (n:ℝ) ^ (-(γ/5)) * (D0 ^ p * (n:ℝ) ^ (ε * p)) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = D0 ^ p * ((n:ℝ) ^ (-(γ/5)) * (n:ℝ) ^ (ε * p)) := by ring
    _ ≤ D0 ^ p * (n:ℝ) ^ (-(γ/10)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ ≤ D0 ^ p * (c / D0 ^ p) := mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ = c := by field_simp

private theorem lower_of_asym {A Y r c a : ℝ} (hA : 0 < A) (hAY : A ≤ Y) (hY : 0 < Y)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : r * Y ^ a ≤ c) : r ≤ c * A ^ (-a) := by
  have hYa : 0 < Y ^ a := Real.rpow_pos_of_pos hY a
  have h1 : Y ^ (-a) ≤ A ^ (-a) := Real.rpow_le_rpow_of_nonpos hA hAY (by linarith)
  rw [Real.rpow_neg hY.le] at h1
  have h2 : r ≤ c * (Y ^ a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hYa]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1 hc)

private theorem arith_k (K c0 : ℝ) (hK : 0 ≤ K) (hc0 : 0 < c0) (hc0' : c0 ≤ 1/4) :
    ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k → ∀ A : ℝ, 1 ≤ A →
      K * (1 + Real.log (1 / (c0 * A ^ (-(501/500:ℝ))))) / (c0 * A ^ (-(501/500:ℝ)))
        ≤ (k:ℝ) * A ^ (6/5:ℝ) := by
  set L : ℝ := -Real.log c0 with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonpos hc0.le (hc0'.trans (by norm_num))
    linarith
  set Q0 : ℝ := K * (1 + L + 12) / c0 with hQ0
  refine ⟨⌈Q0⌉₊, fun k hk A hA => ?_⟩
  have hA0 : 0 < A := by linarith
  have hkQ : Q0 ≤ (k:ℝ) := (Nat.le_ceil Q0).trans (by exact_mod_cast hk)
  have hkc : K * (1 + L + 12) ≤ (k:ℝ) * c0 := by
    rw [hQ0, div_le_iff₀ hc0] at hkQ
    linarith
  set y : ℝ := A ^ (99/1000:ℝ) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hA (by norm_num)
  have hlogA : Real.log A ≤ 1000/99 * y := by
    have h := Real.log_le_rpow_div hA0.le (by norm_num : (0:ℝ) < 99/1000)
    calc Real.log A ≤ A ^ (99/1000:ℝ) / (99/1000) := h
      _ = 1000/99 * y := by rw [hy]; ring
  have hpow6 : A ^ (6/5:ℝ) = A ^ (501/500:ℝ) * y ^ 2 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le, ← Real.rpow_add hA0]
    congr 1
    norm_num
  have hlog1 : Real.log (1 / (c0 * A ^ (-(501/500:ℝ)))) = L + (501/500) * Real.log A := by
    rw [one_div, Real.log_inv, Real.log_mul hc0.ne' (Real.rpow_pos_of_pos hA0 _).ne',
      Real.log_rpow hA0, hL]
    ring
  have hu : c0 * A ^ (-(501/500:ℝ)) = c0 / A ^ (501/500:ℝ) := by
    rw [Real.rpow_neg hA0.le]
    ring
  have hAa : 0 < A ^ (501/500:ℝ) := Real.rpow_pos_of_pos hA0 _
  rw [hlog1, hu, hpow6]
  rw [div_div_eq_mul_div, div_le_iff₀ hc0]
  have hlogterm : (501/500:ℝ) * Real.log A ≤ 12 * y := by
    have := mul_le_mul_of_nonneg_left hlogA (by norm_num : (0:ℝ) ≤ 501/500)
    nlinarith
  have hkey : K * (1 + (L + (501/500) * Real.log A)) ≤ (k:ℝ) * y ^ 2 * c0 := by
    have hk0 : 0 ≤ (k:ℝ) * c0 := by
      have : (0:ℝ) ≤ k := by positivity
      exact mul_nonneg this hc0.le
    have hK1 : K * (1 + L + 12) * y ≤ (k:ℝ) * c0 * y :=
      mul_le_mul_of_nonneg_right hkc (by linarith)
    have hyy : y ≤ y ^ 2 := by nlinarith
    have hK2 : (k:ℝ) * c0 * y ≤ (k:ℝ) * c0 * y ^ 2 := mul_le_mul_of_nonneg_left hyy hk0
    have hL' : 1 + (L + (501/500) * Real.log A) ≤ (1 + L + 12) * y := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + L) (by linarith : (0:ℝ) ≤ y - 1)]
    have hK3 : K * (1 + (L + (501/500) * Real.log A)) ≤ K * ((1 + L + 12) * y) :=
      mul_le_mul_of_nonneg_left hL' hK
    calc K * (1 + (L + (501/500) * Real.log A)) ≤ K * ((1 + L + 12) * y) := hK3
      _ = K * (1 + L + 12) * y := by ring
      _ ≤ (k:ℝ) * c0 * y := hK1
      _ ≤ (k:ℝ) * c0 * y ^ 2 := hK2
      _ = (k:ℝ) * y ^ 2 * c0 := by ring
  calc K * (1 + (L + (501/500) * Real.log A)) * A ^ (501/500:ℝ)
      ≤ (k:ℝ) * y ^ 2 * c0 * A ^ (501/500:ℝ) :=
        mul_le_mul_of_nonneg_right hkey hAa.le
    _ = (k:ℝ) * (A ^ (501/500:ℝ) * y ^ 2) * c0 := by ring

private theorem cdf_zero_eq (D : SKUpper.Trial)
    (hat : ∀ q : SKUpper.Level, SKUpper.freeMeasure D {q} = 0) :
    SKUpper.cdf D 0 = D.s := by
  have hs : D.s ∈ Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hI : ∀ p : SKUpper.Level, (SKUpper.freeMeasure D).real (Set.Iic p) = SKUpper.cdf D p - D.s := by
    intro p
    change (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
      {r : SKUpper.Level | (r : ℝ) ≤ p}).toReal = _
    rw [QuantitativeFollowup.parisiFreeMeasure_cdf _ _ _ hs D.profile.property p.property,
      ENNReal.toReal_ofReal (sub_nonneg.mpr
        (QuantitativePaper.scalarFloor_cdf_lower D.profile.property p.property.1))]
    rfl
  have h0 : Set.Iic (0 : SKUpper.Level) = {0} := by
    ext x
    exact ⟨fun h => le_antisymm h x.property.1, fun h => h.le⟩
  have hz : (SKUpper.freeMeasure D).real {0} = 0 := by
    simp [Measure.real, hat 0]
  have h := hI 0
  rw [h0, hz] at h
  have h' : SKUpper.cdf D ((0:SKUpper.Level):ℝ) = D.s := by linarith
  simpa using h'

private theorem free_Iic_real (D : SKUpper.Trial) (p : SKUpper.Level) :
    (SKUpper.freeMeasure D).real (Set.Iic p) = SKUpper.cdf D p - D.s := by
  have hs : D.s ∈ Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  change (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s
    {r : SKUpper.Level | (r : ℝ) ≤ p}).toReal = _
  rw [QuantitativeFollowup.parisiFreeMeasure_cdf _ _ _ hs D.profile.property p.property,
    ENNReal.toReal_ofReal (sub_nonneg.mpr
      (QuantitativePaper.scalarFloor_cdf_lower D.profile.property p.property.1))]
  rfl

private theorem exteriorResidualEnergy_measurable_left (D : SKUpper.Trial)
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : SKUpper.Level) :
    Measurable (fun z : SKUpper.Level => SKSharp.UpperFlank.exteriorResidualEnergy D z p) := by
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by
    unfold SKSharp.Path.law
    infer_instance
  have hpartner := SKSharp.Energy.partner_measurable D p hN hρ
  have hread : Measurable (fun z : SKUpper.Level × SKSharp.Path.Point D =>
      SKSharp.Path.read D z.1 (fun b => (SKSharp.Path.partner D p b)^2) z.2) := by
    refine SKSharp.Path.read_joint (D := D) (t := fun z : SKUpper.Level => z) measurable_id
      (F := fun _ b => (SKSharp.Path.partner D p b)^2) ?_
    intro σ
    exact (hpartner.pow_const 2).comp (measurable_snd.prodMk measurable_const)
  have hpartInt (z : SKUpper.Level) :
      Integrable (fun b : SKSharp.Path.Branch D => (SKSharp.Path.partner D p b)^2)
        (SKSharp.Path.branchLaw D z) := by
    refine (integrable_const (4:ℝ)).mono'
      (hpartner.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [] with b
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h := SKSharp.Energy.partner_abs_le D p b
    nlinarith [abs_nonneg (SKSharp.Path.partner D p b)]
  have heq (z : SKUpper.Level) :
      SKSharp.UpperFlank.exteriorResidualEnergy D z p =
        ∫ ω, SKSharp.Path.read D z (fun b => (SKSharp.Path.partner D p b)^2)
          ω ∂SKSharp.Path.law D := by
    unfold SKSharp.UpperFlank.exteriorResidualEnergy
    rw [Measure.integral_compProd (hpartInt z)]
    rfl
  have hint : Measurable (fun z : SKUpper.Level =>
      ∫ ω, SKSharp.Path.read D z (fun b => (SKSharp.Path.partner D p b)^2)
        ω ∂SKSharp.Path.law D) :=
    hread.stronglyMeasurable.integral_prod_right' (ν := SKSharp.Path.law D) |>.measurable
  have hfun : (fun z : SKUpper.Level => SKSharp.UpperFlank.exteriorResidualEnergy D z p) =
      (fun z : SKUpper.Level => ∫ ω, SKSharp.Path.read D z
        (fun b => (SKSharp.Path.partner D p b)^2) ω ∂SKSharp.Path.law D) := funext heq
  rw [hfun]
  exact hint

private theorem energy_le_thermal (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z p : SKUpper.Level} (hz : z ≤ p) :
    SKSharp.UpperFlank.exteriorResidualEnergy D z p ≤ SKUpper.physicalThermalSquare D z := by
  unfold SKSharp.UpperFlank.exteriorResidualEnergy
  exact SKSharp.Energy.retainedExterior_prediction_sq D hN hρ hz

private theorem sqrt_le_two {a : ℝ} (h : a ≤ 4) : Real.sqrt a ≤ 2 := by
  have h2 : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h2]
  exact Real.sqrt_le_sqrt h

private theorem clock_bound (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (w : ℝ) (hw : 0 < w) (p : SKUpper.Level) (hp : 0 < (p:ℝ))
    (hcdf : w ≤ SKUpper.cdf D ((p:ℝ)/2)) (z : SKUpper.Level) (hz : (z:ℝ) ≤ (p:ℝ)/2) :
    SKSharp.UpperFlank.exteriorResidualEnergy D z p ≤
      8640/(SKUpper.clockMass D.N D.β D.ρ * w^2 * ((p:ℝ)/2)) := by
  have hza : z ≤ SKSharp.Energy.levelMidpoint p := hz
  have hab : SKSharp.Energy.levelMidpoint p < p := by
    show (p:ℝ)/2 < p
    linarith
  have h1 := SKSharp.UpperFlank.earlierPartner_sq_le D hN hρ hza hab
  have h2 := SKSharp.Energy.elapsedClock_lower D hρ hw.le (SKSharp.Energy.levelMidpoint p) p
    hab.le hcdf
  have e : ((p:ℝ) - ((SKSharp.Energy.levelMidpoint p : SKUpper.Level):ℝ)) = (p:ℝ)/2 := by
    show (p:ℝ) - (p:ℝ)/2 = _
    ring
  rw [e] at h2
  have hM := SKSharp.Energy.clockMass_pos D hρ
  have hpos : 0 < SKUpper.clockMass D.N D.β D.ρ * w^2 * ((p:ℝ)/2) := by positivity
  unfold SKSharp.UpperFlank.exteriorResidualEnergy
  exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hpos h2)

private theorem past_integral (D : SKUpper.Trial) (hN2 : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (u T0 B m : ℝ) (p : SKUpper.Level) (hp : 2*u ≤ (p:ℝ)/2)
    (hE : ∀ z : SKUpper.Level, (z:ℝ) ≤ (p:ℝ)/2 →
      SKSharp.UpperFlank.exteriorResidualEnergy D z p ≤ B)
    (hm : (SKUpper.freeMeasure D).real {z : SKUpper.Level | (z:ℝ) ≤ (p:ℝ)/2} ≤ m)
    (hT : ∫ z in SKSharp.Thermal.cutoffBand (2*u),
      SKUpper.physicalThermalSquare D z ∂SKUpper.freeMeasure D ≤ T0) :
    IntegrableOn (fun z => Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p))
        (Iio p) (SKUpper.freeMeasure D) ∧
      (∫ z in Iio p, Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p)
        ∂SKUpper.freeMeasure D) ≤ m * Real.sqrt B + Real.sqrt T0 := by
  have hfin : IsFiniteMeasure (SKUpper.freeMeasure D) := by
    unfold SKUpper.freeMeasure
    infer_instance
  have hfm : Measurable (fun z => Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p)) :=
    Real.continuous_sqrt.measurable.comp (exteriorResidualEnergy_measurable_left D hN2 hρ p)
  have hTm := SKSharp.Energy.physicalThermalSquare_measurable D hN2 hρ
  have hmem : ∀ z, 0 ≤ SKUpper.physicalThermalSquare D z ∧
      SKUpper.physicalThermalSquare D z ≤ 4 := fun z => by
    have := SKSharp.Energy.physicalThermalSquare_mem D z
    exact ⟨this.1, this.2⟩
  have hTint : Integrable (SKUpper.physicalThermalSquare D) (SKUpper.freeMeasure D) :=
    (integrable_const (4:ℝ)).mono' hTm.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hmem z).1]
        exact (hmem z).2)
  have hsT : Integrable (fun z => Real.sqrt (SKUpper.physicalThermalSquare D z))
      (SKUpper.freeMeasure D) :=
    (integrable_const (2:ℝ)).mono' (Real.continuous_sqrt.measurable.comp hTm).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact sqrt_le_two (hmem z).2)
  have hbound : ∀ z : SKUpper.Level, z ≤ p →
      Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p) ≤ 2 := fun z hz =>
    sqrt_le_two ((energy_le_thermal D hN2 hρ hz).trans (hmem z).2)
  have hfI : IntegrableOn (fun z => Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p))
      (Iic p) (SKUpper.freeMeasure D) := by
    refine (integrable_const (2:ℝ)).mono' hfm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    refine ae_of_all _ fun z hz => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hbound z hz
  set L : Set SKUpper.Level := {z | (z:ℝ) ≤ (p:ℝ)/2} with hLdef
  set H : Set SKUpper.Level := {z | (p:ℝ)/2 < (z:ℝ) ∧ (z:ℝ) < (p:ℝ)} with hHdef
  have hp0 : (0:ℝ) ≤ (p:ℝ) := p.property.1
  have hLm : MeasurableSet L := measurableSet_le measurable_subtype_coe measurable_const
  have hHm : MeasurableSet H :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hLsub : L ⊆ Iic p := fun z hz => by
    have h : (z:ℝ) ≤ (p:ℝ)/2 := hz
    show (z:ℝ) ≤ p
    linarith
  have hHsub : H ⊆ Iic p := fun z hz => by
    have h : (z:ℝ) < p := hz.2
    show (z:ℝ) ≤ p
    linarith
  have hIsub : Iio p ⊆ Iic p := Iio_subset_Iic_self
  have hIio : Iio p ⊆ L ∪ H := fun z hz => by
    have h : (z:ℝ) < p := hz
    by_cases hc : (z:ℝ) ≤ (p:ℝ)/2
    · exact Or.inl hc
    · exact Or.inr ⟨not_le.mp hc, h⟩
  have hdisj : Disjoint L H := Set.disjoint_left.mpr fun z hz1 hz2 => by
    have h1 : (z:ℝ) ≤ (p:ℝ)/2 := hz1
    have h2 : (p:ℝ)/2 < (z:ℝ) := hz2.1
    linarith
  refine ⟨hfI.mono_set hIsub, ?_⟩
  have hstep1 := setIntegral_mono_set (hfI.mono_set (union_subset hLsub hHsub))
    (ae_of_all _ fun z => Real.sqrt_nonneg _) (ae_of_all _ fun z hz => hIio hz)
  rw [setIntegral_union hdisj hHm (hfI.mono_set hLsub) (hfI.mono_set hHsub)] at hstep1
  have hlow : (∫ z in L, Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p)
      ∂SKUpper.freeMeasure D) ≤ m * Real.sqrt B := by
    have h := setIntegral_mono_on (hfI.mono_set hLsub)
      (integrableOn_const (C := Real.sqrt B)) hLm
      (fun z hz => Real.sqrt_le_sqrt (hE z hz))
    rw [setIntegral_const, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg _))
  have hhigh : (∫ z in H, Real.sqrt (SKSharp.UpperFlank.exteriorResidualEnergy D z p)
      ∂SKUpper.freeMeasure D) ≤ Real.sqrt T0 := by
    have h1 := setIntegral_mono_on (hfI.mono_set hHsub) hsT.integrableOn hHm
      (fun z hz => Real.sqrt_le_sqrt (energy_le_thermal D hN2 hρ (hHsub hz)))
    have hsub : H ⊆ SKSharp.Thermal.cutoffBand (2*u) := fun z hz => by
      have h : (p:ℝ)/2 < (z:ℝ) := hz.1
      show 2*u ≤ (z:ℝ)
      linarith
    have hI_le : (∫ z in H, SKUpper.physicalThermalSquare D z ∂SKUpper.freeMeasure D) ≤ T0 :=
      (setIntegral_mono_set hTint.integrableOn (ae_of_all _ fun z => (hmem z).1)
        (ae_of_all _ fun z hz => hsub hz)).trans hT
    have hcs := SKSharp.UpperFlank.sqrt_thermal_integral
      (hTint.restrict (s := H)) (ae_of_all _ fun z => (hmem z).1)
    have hmass : ((SKUpper.freeMeasure D).restrict H).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      have hu : (SKUpper.freeMeasure D) univ = ENNReal.ofReal (1 - D.s) :=
        QuantitativeFollowup.parisiFreeMeasure_univ D.profile.val D.s
      have hreal : (SKUpper.freeMeasure D).real univ = 1 - D.s := by
        rw [Measure.real, hu, ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
      calc (SKUpper.freeMeasure D).real H ≤ (SKUpper.freeMeasure D).real univ :=
            measureReal_mono (subset_univ _)
        _ = 1 - D.s := hreal
        _ ≤ 1 := by linarith [D.floorRange.1]
    have h2 : Real.sqrt (((SKUpper.freeMeasure D).restrict H).real univ) ≤ 1 := by
      have := Real.sqrt_le_sqrt hmass
      rw [Real.sqrt_one] at this
      exact this
    have h3 : Real.sqrt (∫ z, SKUpper.physicalThermalSquare D z
        ∂((SKUpper.freeMeasure D).restrict H)) ≤ Real.sqrt T0 := Real.sqrt_le_sqrt hI_le
    refine h1.trans (hcs.trans ?_)
    calc _ ≤ Real.sqrt T0 * 1 := mul_le_mul h3 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt T0 := mul_one _
  linarith

private theorem sum_sqrt (m B T0 X : ℝ) (hm : 0 ≤ m)
    (h1 : m^2 * B ≤ X/4) (h2 : T0 ≤ X/4) : m * Real.sqrt B + Real.sqrt T0 ≤ Real.sqrt X := by
  have e1 : m * Real.sqrt B = Real.sqrt (m^2 * B) := by
    rw [Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm]
  have e2 : Real.sqrt (X/4) = Real.sqrt X / 2 := by
    rw [Real.sqrt_div' X (by norm_num : (0:ℝ) ≤ 4),
      show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have a1 := Real.sqrt_le_sqrt h1
  have a2 := Real.sqrt_le_sqrt h2
  rw [e1]
  linarith

private theorem p_lower (D : SKUpper.Trial) (top C Δ v γ p : ℝ)
    (ctrl : SKSharp.UpperFlank.CDFControls D top C Δ) (hC : 1 ≤ C)
    (hat0 : SKUpper.cdf D 0 = D.s) (hp0 : 0 ≤ p) (hpv : v ≤ SKUpper.cdf D p)
    (hv : 0 < v) (hv1 : v ≤ 1) (hDs : D.s + C*Δ ≤ v/4) (hΔtop : Δ ≤ top/8)
    (hγC : γ * (2*C) ≤ 1) (hγtop : γ ≤ top/2) (hγ : 0 < γ) : γ * v ≤ p := by
  by_cases hcase : p + 2*Δ ≤ top
  · have incr := SKSharp.UpperFlank.CDFControls.increment ctrl 0 p le_rfl hp0 hcase
    rw [hat0] at incr
    have h1 : C * (γ * v) ≤ v/2 := by
      have := mul_le_mul_of_nonneg_right hγC hv.le
      nlinarith
    have h2 : 3*v/4 ≤ C * p := by nlinarith
    have hC0 : 0 < C := by linarith
    by_contra hcon
    have hcon' : p < γ * v := not_le.mp hcon
    have := mul_lt_mul_of_pos_left hcon' hC0
    linarith
  · have hcase' : top < p + 2*Δ := not_le.mp hcase
    have : γ * v ≤ γ := mul_le_of_le_one_right hγ.le hv1
    linarith

private theorem mid_cdf (D : SKUpper.Trial) (top C Δ w p : ℝ)
    (ctrl : SKSharp.UpperFlank.CDFControls D top C Δ) (hC : 1 ≤ C)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpw : 4 * C * w ≤ p) (hΔ : Δ ≤ w) :
    w ≤ SKUpper.cdf D (p/2) := by
  have g := ctrl.growth (p/2) ⟨by linarith, by linarith⟩
  have hC0 : 0 < C := by linarith
  by_contra hcon
  have hcon' : SKUpper.cdf D (p/2) < w := not_le.mp hcon
  have h1 : C * (SKUpper.cdf D (p/2) + Δ) < C * (2*w) := by
    apply mul_lt_mul_of_pos_left _ hC0
    linarith
  nlinarith

private theorem low_arith (M v C γ A k : ℝ) (hM : 0 < M) (hv : 0 < v) (hC : 0 < C)
    (hγ : 0 < γ) (hvA : 1 ≤ v * A^(6/5:ℝ)) (hk : 4 * (1105920 * C^2 / γ^3) ≤ k) :
    (2*v)^2 * (8640/(M * (γ*v/(4*C))^2 * (γ*v/2))) ≤ k * A^(6/5:ℝ) / M / 4 := by
  set Y := A^(6/5:ℝ) with hY
  set κ := 1105920 * C^2 / γ^3 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have e : (2*v)^2 * (8640/(M * (γ*v/(4*C))^2 * (γ*v/2))) = κ / v / M := by
    rw [hκ]
    field_simp
    ring
  rw [e]
  have h1 : κ / v ≤ k * Y / 4 := by
    rw [div_le_iff₀ hv]
    nlinarith
  have h2 : k * Y / M / 4 = (k * Y / 4) / M := by ring
  rw [h2]
  exact div_le_div_of_nonneg_right h1 hM.le

private theorem high_arith (K L u M k Y : ℝ) (hM : 0 < M) (hu : 0 < u)
    (h : 4 * K * L / u ≤ k * Y) : K * L / (M * u) ≤ k * Y / M / 4 := by
  have e : K * L / (M * u) = (4 * K * L / u) / M / 4 := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hM.le) (by norm_num)

set_option maxHeartbeats 1000000 in
public theorem ShortPast : SKSharp.ShortPastStatement := by
  unfold SKSharp.ShortPastStatement SKSharp.ShortFrequently
  intro s
  obtain ⟨W, K, hW, hK, hT⟩ := SKSharp.Thermal.actualUpperThermalTail s.beta
  have hC1 : (1:ℝ) ≤ s.C := s.c
  have hC0 : 0 < s.C := by linarith
  have hQ : 0 < s.Q := by linarith [s.q]
  have htop : 0 < s.top := s.interior.1
  set γ : ℝ := min (1/(2*s.C)) (s.top/2) with hγdef
  have hγ : 0 < γ := lt_min (div_pos one_pos (by linarith)) (by linarith)
  have hγC' : γ ≤ 1/(2*s.C) := min_le_left _ _
  have hγC : γ * (2*s.C) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hγC' (by linarith : (0:ℝ) ≤ 2*s.C)
    have e : 1/(2*s.C) * (2*s.C) = 1 := by field_simp
    linarith
  have hγtop : γ ≤ s.top/2 := min_le_right _ _
  set c0 : ℝ := min (γ/4) (1/4) with hc0def
  have hc0 : 0 < c0 := lt_min (by linarith) (by norm_num)
  have hc0q : c0 ≤ 1/4 := min_le_right _ _
  have hc0γ : c0 ≤ γ/4 := min_le_left _ _
  set κ : ℝ := 1105920 * s.C^2 / γ^3 with hκ
  obtain ⟨K1, hK1⟩ := arith_k (4*K) c0 (by linarith) hc0 hc0q
  have e1 := asym_small (1/4000) (by norm_num) s.B (501/500) (by norm_num) c0 hc0
  have e2 := asym_small (2/5) (by norm_num) s.B (1002/500) (by norm_num)
    (c0^2/(W*s.Q)) (div_pos (pow_pos hc0 2) (mul_pos hW hQ))
  have e3 := asym_small (2/5) (by norm_num) s.B (501/500) (by norm_num)
    (1/(4*(1+s.C*s.Q))) (div_pos one_pos (by nlinarith))
  have e4 := asym_small (2/5) (by norm_num) s.B 0 le_rfl (s.top/(8*s.Q))
    (div_pos htop (by linarith))
  simp only [Real.rpow_zero, mul_one] at e4
  have e5 := asym_small (2/5) (by norm_num) s.B (501/500) (by norm_num)
    (γ/(4*s.C*s.Q)) (div_pos hγ (by positivity))
  refine (eventually_ge_atTop (max K1 ⌈4*κ⌉₊)).mono fun k hk => ?_
  have hkK1 : K1 ≤ k := le_of_max_le_left hk
  have hkκ : 4*κ ≤ (k:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hk)
  filter_upwards [hT, e1, e2, e3, e4, e5, eventually_ge_atTop 2] with n hTn h1 h2 h3 h4 h5 hn2
  intro x _ _
  show SKSharp.ShortCase.BeforeEst x k
  have hn1 : 1 ≤ n := by omega
  have hNn : x.D.N = n := x.time.1
  have hβD : x.D.β = s.β := x.time.2.1
  have hD_ρ : x.D.ρ = x.ρ := x.time.2.2.1
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hY1 := one_le_ell hn1
  have hYpos : 0 < (SKSharp.BudgetScale.ell n) ^ s.B := pow_pos (by linarith) _
  have hAY : x.A ≤ (SKSharp.BudgetScale.ell n) ^ s.B := x.poly
  have hXpos : 0 < x.A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA0 _
  have hX1 : x.A ^ (-(501/500:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hA1 (by norm_num)
  have hv_lb : x.A ^ (-(501/500:ℝ)) ≤ x.v := x.high
  have hv : 0 < x.v := lt_of_lt_of_le hXpos hv_lb
  have hv1 : x.v ≤ 1 := x.band
  set u : ℝ := c0 * x.A ^ (-(501/500:ℝ)) with hu_def
  have hu0 : 0 < u := mul_pos hc0 hXpos
  have hu_v : u ≤ γ/4 * x.v := mul_le_mul hc0γ hv_lb hXpos.le (by linarith)
  have hr1 : SKSharp.radius n ^ (1/4000:ℝ) ≤ u :=
    lower_of_asym hA0 hAY hYpos (by norm_num) hc0.le h1
  have hr2 : SKSharp.radius n ^ (2/5:ℝ) ≤ c0^2/(W*s.Q) * x.A ^ (-(1002/500:ℝ)) :=
    lower_of_asym hA0 hAY hYpos (by norm_num) (div_nonneg (sq_nonneg _) (mul_pos hW hQ).le) h2
  have hr3 : SKSharp.radius n ^ (2/5:ℝ) ≤ 1/(4*(1+s.C*s.Q)) * x.A ^ (-(501/500:ℝ)) :=
    lower_of_asym hA0 hAY hYpos (by norm_num)
      (div_nonneg zero_le_one (by nlinarith)) h3
  have hr5 : SKSharp.radius n ^ (2/5:ℝ) ≤ γ/(4*s.C*s.Q) * x.A ^ (-(501/500:ℝ)) :=
    lower_of_asym hA0 hAY hYpos (by norm_num) (div_nonneg hγ.le (by positivity)) h5
  have hsq_u : u^2 = c0^2 * x.A ^ (-(1002/500:ℝ)) := by
    have e : (x.A ^ (-(501/500:ℝ)))^2 = x.A ^ (-(1002/500:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
      norm_num
    rw [hu_def, mul_pow, e]
  have hWQr : W * s.Q * SKSharp.radius n ^ (2/5:ℝ) ≤ u^2 := by
    have h := mul_le_mul_of_nonneg_left hr2 (mul_pos hW hQ).le
    have e : W * s.Q * (c0^2/(W*s.Q) * x.A ^ (-(1002/500:ℝ)))
        = c0^2 * x.A ^ (-(1002/500:ℝ)) := by
      field_simp
    rw [hsq_u]
    linarith
  have hroot : (SKSharp.BudgetScale.root n)^40 = SKSharp.radius n ^ (2/5:ℝ) := by
    unfold SKSharp.BudgetScale.root
    rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_pos_nat hn1).le]
    norm_num
  have hΔQ : s.Cw * SKSharp.pressureWidth x.D ≤ s.Q * SKSharp.radius n ^ (2/5:ℝ) := by
    have := x.delta
    rw [hroot] at this
    exact this
  have hWpw : W * SKSharp.pressureWidth x.D ≤ u^2 := by
    by_cases hpw : SKSharp.pressureWidth x.D ≤ 0
    · have h0 := mul_le_mul_of_nonneg_left hpw hW.le
      linarith [mul_zero W, sq_nonneg u]
    · have hpw' : 0 < SKSharp.pressureWidth x.D := not_le.mp hpw
      have hcw : SKSharp.pressureWidth x.D ≤ s.Cw * SKSharp.pressureWidth x.D :=
        le_mul_of_one_le_left hpw'.le s.cw
      have hmid : W * SKSharp.pressureWidth x.D ≤ W * (s.Q * SKSharp.radius n ^ (2/5:ℝ)) :=
        mul_le_mul_of_nonneg_left (hcw.trans hΔQ) hW.le
      linarith [hWQr]
  have hhs_eq : SKUpper.hardStart n = SKSharp.radius n ^ 2 := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    rfl
  have hhs_pos : 0 < SKUpper.hardStart n := by
    rw [hhs_eq]
    exact pow_pos (radius_pos_nat hn1) 2
  have hA_def : x.A = x.ρ / SKUpper.hardStart n := by
    show x.D.ρ / SKUpper.hardStart x.D.N = _
    rw [hNn, hD_ρ]
  have hρA : x.A * SKUpper.hardStart n = x.ρ := by
    rw [hA_def]
    exact div_mul_cancel₀ _ hhs_pos.ne'
  have hρle : x.ρ ≤ SKSharp.LowerTruncation.parameter n ^ 32 := by
    have hcap : x.A ≤ SKSharp.radius n ^ (-(7/20:ℝ)) := x.cap
    have e1' : SKSharp.radius n ^ (-(7/20:ℝ)) * SKUpper.hardStart n
        = SKSharp.radius n ^ (33/20:ℝ) := by
      rw [hhs_eq, ← Real.rpow_natCast, ← Real.rpow_add (radius_pos_nat hn1)]
      norm_num
    have e2' : SKSharp.LowerTruncation.parameter n ^ 32 = SKSharp.radius n ^ (1/2:ℝ) := by
      unfold SKSharp.LowerTruncation.parameter
      rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_pos_nat hn1).le]
      norm_num
    have e3' : SKSharp.radius n ^ (33/20:ℝ) ≤ SKSharp.radius n ^ (1/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (radius_pos_nat hn1) (radius_le_one_nat hn1) (by norm_num)
    rw [e2']
    calc x.ρ = x.A * SKUpper.hardStart n := hρA.symm
      _ ≤ SKSharp.radius n ^ (-(7/20:ℝ)) * SKUpper.hardStart n :=
          mul_le_mul_of_nonneg_right hcap hhs_pos.le
      _ = SKSharp.radius n ^ (33/20:ℝ) := e1'
      _ ≤ SKSharp.radius n ^ (1/2:ℝ) := e3'
  have hu2 : 2*u ≤ 1 := by
    have : u ≤ 1/4 := (mul_le_of_le_one_right hc0.le hX1).trans hc0q
    linarith
  have hTail := hTn x.ρ x.hρ hρle x.O x.time x.ordinary x.μ x.penalty u hr1 hu2 hWpw
  have hβpos : 0 < x.D.β := by rw [hβD]; linarith [s.beta]
  have hN2 : 2 ≤ x.D.N := by rw [hNn]; exact hn2
  have hρpos : 0 < x.D.ρ := by
    rw [hD_ρ]
    exact lt_of_lt_of_le hhs_pos x.hρ
  have hM : 0 < SKUpper.clockMass x.D.N x.D.β x.D.ρ := SKSharp.Energy.clockMass_pos x.D hρpos

  have hTP : K * (1 + Real.log (1/u)) / (SKUpper.clockMass x.D.N x.D.β x.D.ρ * u)
      ≤ (k:ℝ) * x.A ^ (6/5:ℝ) / SKUpper.clockMass x.D.N x.D.β x.D.ρ / 4 := by
    have hkb := hK1 k hkK1 x.A hA1
    apply high_arith K (1 + Real.log (1/u)) u _ k _ hM hu0
    have e : 4 * K * (1 + Real.log (1/u)) / u =
        4 * K * (1 + Real.log (1 / (c0 * x.A ^ (-(501/500:ℝ))))) /
          (c0 * x.A ^ (-(501/500:ℝ))) := by rw [hu_def]
    rw [e]
    exact hkb

  have hvA : 1 ≤ x.v * x.A ^ (6/5:ℝ) := by
    have e : x.A ^ (-(501/500:ℝ)) * x.A ^ (6/5:ℝ) = x.A ^ (99/500:ℝ) := by
      rw [← Real.rpow_add hA0]
      norm_num
    have h1' : 1 ≤ x.A ^ (99/500:ℝ) := Real.one_le_rpow hA1 (by norm_num)
    have h2' := mul_le_mul_of_nonneg_right hv_lb (Real.rpow_pos_of_pos hA0 (6/5:ℝ)).le
    linarith
  set w : ℝ := γ * x.v / (4 * s.C) with hw_def
  have hw : 0 < w := by positivity
  set B : ℝ := 8640/(SKUpper.clockMass x.D.N x.D.β x.D.ρ * w^2 * (γ * x.v/2)) with hB_def
  have hlowB : (2*x.v)^2 * B ≤
      (k:ℝ) * x.A ^ (6/5:ℝ) / SKUpper.clockMass x.D.N x.D.β x.D.ρ / 4 :=
    low_arith _ x.v s.C γ x.A k hM hv hC0 hγ hvA hkκ

  have hcdfM : Measurable (fun q : SKUpper.Level => SKUpper.cdf x.D (q:ℝ)) :=
    (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe
  have hvarC : Continuous (SKUpper.varianceMap x.D) := x.near.2.2.1
  have hcdfBandM : MeasurableSet (SKUpper.cdfBand x.D x.i) := by
    unfold SKUpper.cdfBand
    exact (MeasurableSet.const _).inter ((measurableSet_le measurable_const hcdfM).inter
      ((measurableSet_lt hcdfM measurable_const).union
        ((MeasurableSet.const _).inter (measurableSet_eq_fun hcdfM measurable_const))))
  have hvarM : Measurable (fun q : SKUpper.Level => ((SKUpper.varianceMap x.D q : SKUpper.Level) : ℝ)) :=
    (continuous_subtype_val.comp hvarC).measurable
  have hmeasHard : MeasurableSet (SKUpper.hardNear x.D x.i s.K.far) :=
    hcdfBandM.inter (measurableSet_le hvarM measurable_const)
  have hat : ∀ q : SKUpper.Level, SKUpper.freeMeasure x.D {q} = 0 := x.near.2.2.2.1
  have hcdf0 : SKUpper.cdf x.D 0 = x.D.s := cdf_zero_eq x.D hat
  have ctrl : SKSharp.UpperFlank.CDFControls x.D s.top s.C (s.Cw * SKSharp.pressureWidth x.D) :=
    x.controls
  have hDs_r2 : x.D.s ≤ SKSharp.radius n ^ (2/5:ℝ) := by
    have hs : x.D.s = SKUpper.scheduledFloor n s.β := x.time.2.2.2
    unfold SKUpper.scheduledFloor SKUpper.scheduledTilt at hs
    have hpow : SKSharp.radius n ^ (2/5:ℝ) = (n:ℝ) ^ (-(2/25:ℝ)) := by
      rw [radius_eq, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hle1 : (n:ℝ) ^ (-(4/25:ℝ)) ≤ (n:ℝ) ^ (-(2/25:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_natCast hn1) (by norm_num)
    have hdiv : (n:ℝ) ^ (-(4/25:ℝ)) / s.β ≤ (n:ℝ) ^ (-(4/25:ℝ)) :=
      div_le_self (Real.rpow_nonneg hn0 _) (by linarith [s.beta])
    rw [hs, hpow]
    linarith
  have hr3' : (1 + s.C * s.Q) * SKSharp.radius n ^ (2/5:ℝ) ≤ x.v/4 := by
    have hpos : (0:ℝ) ≤ 1 + s.C * s.Q := by nlinarith
    have hrr := mul_le_mul_of_nonneg_left hr3 hpos
    have e : (1 + s.C * s.Q) * (1/(4*(1+s.C*s.Q)) * x.A ^ (-(501/500:ℝ)))
        = x.A ^ (-(501/500:ℝ)) / 4 := by
      field_simp
    linarith
  have hDs : x.D.s + s.C * (s.Cw * SKSharp.pressureWidth x.D) ≤ x.v/4 := by
    have h := mul_le_mul_of_nonneg_left hΔQ hC0.le
    have e5' : (1 + s.C * s.Q) * SKSharp.radius n ^ (2/5:ℝ)
        = SKSharp.radius n ^ (2/5:ℝ) + s.C * (s.Q * SKSharp.radius n ^ (2/5:ℝ)) := by ring
    linarith [hDs_r2, hr3', e5', h]
  have hΔtop : s.Cw * SKSharp.pressureWidth x.D ≤ s.top/8 := by
    have h4' : SKSharp.radius n ^ (2/5:ℝ) ≤ s.top/(8*s.Q) := h4
    have h := mul_le_mul_of_nonneg_left h4' hQ.le
    have e : s.Q * (s.top/(8*s.Q)) = s.top/8 := by field_simp
    linarith
  have hΔw : s.Cw * SKSharp.pressureWidth x.D ≤ w := by
    have h := mul_le_mul_of_nonneg_left hr5 hQ.le
    have e : s.Q * (γ/(4*s.C*s.Q) * x.A ^ (-(501/500:ℝ))) =
        γ/(4*s.C) * x.A ^ (-(501/500:ℝ)) := by
      field_simp
    have h' : γ/(4*s.C) * x.A ^ (-(501/500:ℝ)) ≤ γ/(4*s.C) * x.v :=
      mul_le_mul_of_nonneg_left hv_lb (by positivity)
    have e' : γ/(4*s.C) * x.v = w := by rw [hw_def]; ring
    linarith
  show ∀ᵐ p ∂(SKSharp.UpperFlank.earlyLongOriginal x.O x.D s.top x.i s.K.far x.U), _
  unfold SKSharp.UpperFlank.earlyLongOriginal
  rw [ae_restrict_iff' hmeasHard]
  refine ae_of_all _ fun p hp => ?_
  have hp' := hp
  simp only [SKUpper.hardNear, SKUpper.cdfBand, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp'
  have hpv : x.v ≤ SKUpper.cdf x.D p := hp'.1.2.1
  have hp2v : SKUpper.cdf x.D p ≤ 2 * x.v := by
    rcases hp'.1.2.2 with h | h
    · exact h.le
    · linarith [h.1, h.2]
  have hp0 : (0:ℝ) ≤ (p:ℝ) := p.property.1
  have hp1 : (p:ℝ) ≤ 1 := p.property.2
  have hγp : γ * x.v ≤ (p:ℝ) :=
    p_lower x.D s.top s.C _ x.v γ p ctrl hC1 hcdf0 hp0 hpv hv hv1 hDs hΔtop hγC hγtop hγ
  have hppos : 0 < (p:ℝ) := lt_of_lt_of_le (mul_pos hγ hv) hγp
  have hpw : 4 * s.C * w ≤ (p:ℝ) := by
    have e : 4 * s.C * w = γ * x.v := by rw [hw_def]; field_simp
    linarith
  have hmid : w ≤ SKUpper.cdf x.D ((p:ℝ)/2) := mid_cdf x.D s.top s.C _ w p ctrl hC1 hp0 hp1 hpw hΔw
  have hE : ∀ z : SKUpper.Level, (z:ℝ) ≤ (p:ℝ)/2 →
      SKSharp.UpperFlank.exteriorResidualEnergy x.D z p ≤ B := by
    intro z hz
    refine (clock_bound x.D hN2 hρpos w hw p hppos hmid z hz).trans ?_
    have hpos : 0 < SKUpper.clockMass x.D.N x.D.β x.D.ρ * w^2 * (γ * x.v/2) := by positivity
    refine div_le_div_of_nonneg_left (by norm_num) hpos ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hm : (SKUpper.freeMeasure x.D).real {z : SKUpper.Level | (z:ℝ) ≤ (p:ℝ)/2} ≤ 2 * x.v := by
    have hfin : IsFiniteMeasure (SKUpper.freeMeasure x.D) := by
      unfold SKUpper.freeMeasure
      infer_instance
    have hsub : {z : SKUpper.Level | (z:ℝ) ≤ (p:ℝ)/2} ⊆ Set.Iic p := fun z hz => by
      have h : (z:ℝ) ≤ (p:ℝ)/2 := hz
      show (z:ℝ) ≤ p
      linarith
    calc _ ≤ (SKUpper.freeMeasure x.D).real (Set.Iic p) := measureReal_mono hsub
      _ = SKUpper.cdf x.D p - x.D.s := free_Iic_real x.D p
      _ ≤ 2 * x.v := by linarith [x.D.floorRange.1]
  have hp2u : 2*u ≤ (p:ℝ)/2 := by linarith
  obtain ⟨hI, hle⟩ := past_integral x.D hN2 hρpos u _ B (2 * x.v) p hp2u hE hm hTail
  refine ⟨hI, hle.trans ?_⟩
  unfold SKSharp.ShortCase.pathScale
  exact sum_sqrt (2 * x.v) B _ _ (by linarith) hlowB hTP

end SKSharp.Short.Proofs
