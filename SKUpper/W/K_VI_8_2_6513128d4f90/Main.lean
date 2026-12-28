module
public import SKUpper.Statements.VI.TimeSumPowers
public import SKUpper.Definitions.Powers

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace SKUpper

private theorem logFactor_le_power {C ε x : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hx : 1 ≤ x) :
    (1 + Real.log x) ^ C ≤ (1 + (ε / C)⁻¹) ^ C * x ^ ε := by
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hK : 0 ≤ 1 + δ⁻¹ := by positivity
  have hlog₀ : 0 ≤ 1 + Real.log x := by
    linarith [Real.log_nonneg hx]
  calc
    _ ≤ ((1 + δ⁻¹) * x ^ δ) ^ C := by
      apply Real.rpow_le_rpow hlog₀ _ hC.le
      rw [add_mul, one_mul, mul_comm δ⁻¹, ← div_eq_mul_inv]
      exact add_le_add (Real.one_le_rpow hx hδ.le) (Real.log_le_rpow_div hx₀ hδ)
    _ = _ := by
      rw [Real.mul_rpow hK (Real.rpow_nonneg hx₀ δ), ← Real.rpow_mul hx₀]
      rw [show δ * C = ε by exact div_mul_cancel₀ ε hC.ne']

private theorem endpointSq_eq {N : ℕ} (hN : 0 < (N : ℝ)) :
    endpointWidth N ^ 2 = (N : ℝ) ^ (-(2/5 : ℝ)) := by
  unfold endpointWidth
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN)]
  congr 1 <;> norm_num

private theorem pressure_eq {N : ℕ} (hN : 0 < (N : ℝ)) :
    pressureBudget N = (N : ℝ) ^ (-(4/5 : ℝ)) := by
  unfold pressureBudget endpointWidth
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN)]
  congr 1 <;> norm_num

private theorem middle_eq {N : ℕ} :
    middleStart N 1 = (N : ℝ) ^ (-(1/3 : ℝ)) := by
  simp [middleStart]

private theorem stable_eq {N : ℕ} :
    stableStart N = (N : ℝ) ^ (-(1/6 : ℝ)) := by
  rfl

private theorem rampSq_eq {N : ℕ} (hN : 0 < (N : ℝ)) :
    rampWeight N ^ 2 = (N : ℝ) ^ (-6 : ℝ) := by
  unfold rampWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN)]
  congr 1 <;> norm_num

private theorem powN_le {N : ℕ} (hN : 1 ≤ (N : ℝ)) {x y : ℝ}
    (hxy : x ≤ y) : (N : ℝ) ^ x ≤ (N : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le hN hxy

private theorem exactDouble_firstPower_le
    (hD : IndividualAllowanceSumExactDoublingStepsStatement)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ j ∈ doublingNodes a b, (doublingStep a b j).1) ≤ 2 * b := by
  rcases hD a b ha hab with ⟨_, _, _, hp, _⟩
  have h := hp 1 (by norm_num)
  have h' : (∑ j ∈ doublingNodes a b, (doublingStep a b j).1 ^ (1 : ℝ)) ≤
      b ^ (1 : ℝ) / (1 - (2 : ℝ) ^ (-1 : ℝ)) := h
  calc
    (∑ j ∈ doublingNodes a b, (doublingStep a b j).1) =
        ∑ j ∈ doublingNodes a b, (doublingStep a b j).1 ^ (1 : ℝ) := by simp
    _ ≤ b ^ (1 : ℝ) / (1 - (2 : ℝ) ^ (-1 : ℝ)) := h'
    _ = 2 * b := by norm_num [Real.rpow_one]; ring

set_option maxHeartbeats 1000000 in
public theorem individualAllowanceSumFourWindowPowerLedger_of_deps :
    IndividualAllowanceSumExactDoublingStepsStatement → ScaleIdentitiesStatement →
      IndividualAllowanceSumFourWindowPowerLedgerStatement := by
  intro hDouble hScale β hβ c hc
  let q : ℝ := c + 1
  let eps : ℝ := 1 / 50
  let K₀ : ℝ := (1 + (eps / q)⁻¹) ^ q
  let K : ℝ := K₀ * 3 ^ eps
  let C : ℝ := β * K + β + 10
  have hq : 0 < q := by dsimp [q]; linarith
  have heps : 0 < eps := by norm_num [eps]
  have hK₀ : 0 < K₀ := by
    dsimp [K₀]
    positivity
  have hK : 0 < K := by positivity
  have hC : 0 < C := by positivity
  refine ⟨C, hC, 2, ?_⟩
  intro N hN
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hnlt : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog : (logSize N) ^ q ≤ K * (N : ℝ) ^ eps := by
    have hx : 1 ≤ 2 + (N : ℝ) := by linarith
    have hx3 : 2 + (N : ℝ) ≤ 3 * (N : ℝ) := by nlinarith
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 2 + (N : ℝ)) hx3 (le_of_lt heps)
    calc
      (logSize N) ^ q = (1 + Real.log (2 + (N : ℝ))) ^ q := by rfl
      _ ≤ K₀ * (2 + (N : ℝ)) ^ eps := by
        simpa [K₀, eps, q] using logFactor_le_power hq heps hx
      _ ≤ K₀ * (3 * (N : ℝ)) ^ eps := mul_le_mul_of_nonneg_left hpow hK₀.le
      _ = K * (N : ℝ) ^ eps := by
        simp only [K]
        rw [Real.mul_rpow (by norm_num : 0 ≤ (3 : ℝ)) (le_of_lt hn0)]
        ring
  have hAeq : hardStart N = (N : ℝ) ^ (-(2/5 : ℝ)) := by
    unfold hardStart
    rw [endpointSq_eq hn0]
  have hReq : middleStart N 1 = (N : ℝ) ^ (-(1/3 : ℝ)) := middle_eq
  have hFeq : stableStart N = (N : ℝ) ^ (-(1/6 : ℝ)) := stable_eq
  have hTeq : pressureBudget N = (N : ℝ) ^ (-(4/5 : ℝ)) := pressure_eq hn0
  have hRampEq : rampWeight N ^ 2 = (N : ℝ) ^ (-6 : ℝ) := rampSq_eq hn0
  have hApos : 0 < hardStart N := by rw [hAeq]; positivity
  have hRpos : 0 < middleStart N 1 := by rw [hReq]; positivity
  have hFpos : 0 < stableStart N := by rw [hFeq]; positivity
  have hfirstpos : 0 < firstTime N β := by
    unfold firstTime
    positivity
  have hb2 : 1 < β ^ 2 := by nlinarith [sq_nonneg (β - 1)]
  have hden : (N : ℝ) < (N : ℝ) * β ^ 2 := by nlinarith
  have hfirstA : firstTime N β < hardStart N := by
    rw [hAeq]
    unfold firstTime
    calc
      ((N : ℝ) * β ^ 2)⁻¹ < (N : ℝ)⁻¹ := by
        rw [inv_lt_inv₀ (by positivity) (by positivity)]
        exact hden
      _ = (N : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_neg_one]
      _ ≤ (N : ℝ) ^ (-(2/5 : ℝ)) := powN_le hn1 (by norm_num)
  have hAR : hardStart N < middleStart N 1 := by
    rw [hAeq, hReq]
    exact Real.rpow_lt_rpow_of_exponent_lt hnlt (by norm_num)
  have hRF : middleStart N 1 < stableStart N := by
    rw [hReq, hFeq]
    exact Real.rpow_lt_rpow_of_exponent_lt hnlt (by norm_num)
  have hFlt : stableStart N < 1 := by
    rw [hFeq]
    exact Real.rpow_lt_one_of_one_lt_of_neg hnlt (by norm_num)
  have htime : timeSumJoins N β := ⟨hfirstpos, hfirstA, hAR, hRF, hFlt⟩
  have hNinv : (N : ℝ)⁻¹ ≤ pressureBudget N := by
    rw [hTeq]
    calc
      (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_neg_one]
      _ ≤ (N : ℝ) ^ (-(4/5 : ℝ)) := powN_le hn1 (by norm_num)
  have hRramp_eq : middleStart N 1 * rampWeight N ^ 2 =
      (N : ℝ) ^ (-(19/3 : ℝ)) := by
    rw [hReq, hRampEq, ← Real.rpow_add hn0]
    congr 1 <;> norm_num
  have hFramp_eq : stableStart N * rampWeight N ^ 2 =
      (N : ℝ) ^ (-(37/6 : ℝ)) := by
    rw [hFeq, hRampEq, ← Real.rpow_add hn0]
    congr 1 <;> norm_num
  have hRramp : middleStart N 1 * rampWeight N ^ 2 ≤ pressureBudget N := by
    rw [hRramp_eq, hTeq]
    exact powN_le hn1 (by norm_num)
  have hFramp : stableStart N * rampWeight N ^ 2 ≤ pressureBudget N := by
    rw [hFramp_eq, hTeq]
    exact powN_le hn1 (by norm_num)
  have htilt : scheduledTilt N ^ 5 = pressureBudget N := by
    have hSI := hScale N β 1 (by exact_mod_cast (by omega : 0 < N)) hβ one_pos
    rcases hSI with ⟨_, _, _, _, _, _, hlast⟩
    exact hlast
  have hfloor : scheduledFloor N β = (N : ℝ) ^ (-(4/25 : ℝ)) / β := by
    simp [scheduledFloor, scheduledTilt]
  have hNscale : (N : ℝ) * (N : ℝ) ^ (-(4/25 : ℝ)) =
      (N : ℝ) ^ (21/25 : ℝ) := by
    calc
      (N : ℝ) * (N : ℝ) ^ (-(4/25 : ℝ)) =
          (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(4/25 : ℝ)) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + (-(4/25 : ℝ))) := by rw [← Real.rpow_add hn0]
      _ = (N : ℝ) ^ (21/25 : ℝ) := by congr 1 <;> norm_num
  have hrec : 1 / ((N : ℝ) * scheduledFloor N β) =
      β * (N : ℝ) ^ (-(21/25 : ℝ)) := by
    have hdenom : (N : ℝ) * ((N : ℝ) ^ (-(4/25 : ℝ)) / β) =
        (N : ℝ) ^ (21/25 : ℝ) / β := by
      calc
        _ = ((N : ℝ) * (N : ℝ) ^ (-(4/25 : ℝ))) / β := by ring
        _ = _ := by rw [hNscale]
    rw [hfloor, hdenom, Real.rpow_neg (le_of_lt hn0)]
    field_simp [ne_of_gt (show 0 < β by linarith)]
  have hterm1 : (logSize N) ^ q / ((N : ℝ) * scheduledFloor N β) ≤
      β * K * (N : ℝ) ^ (-(4/5 : ℝ)) := by
    rw [div_eq_mul_inv, ← one_div, hrec]
    have hexp : eps + (-(21/25 : ℝ)) = -(41/50 : ℝ) := by norm_num [eps]
    calc
      (logSize N) ^ q * (β * (N : ℝ) ^ (-(21/25 : ℝ))) ≤
          (K * (N : ℝ) ^ eps) * (β * (N : ℝ) ^ (-(21/25 : ℝ))) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = β * K * (N : ℝ) ^ (-(41/50 : ℝ)) := by
        calc
          (K * (N : ℝ) ^ eps) * (β * (N : ℝ) ^ (-(21/25 : ℝ))) =
              β * K * ((N : ℝ) ^ eps * (N : ℝ) ^ (-(21/25 : ℝ))) := by ring
          _ = β * K * (N : ℝ) ^ (-(41/50 : ℝ)) := by
            rw [← hexp, ← Real.rpow_add hn0]
      _ ≤ β * K * (N : ℝ) ^ (-(4/5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (powN_le hn1 (by norm_num)) (by positivity)
  rw [← hTeq] at hterm1
  have hterm2 : (N : ℝ) ^ (-2 : ℝ) * hardStart N ≤ pressureBudget N := by
    rw [hAeq, hTeq, ← Real.rpow_add hn0]
    exact powN_le hn1 (by norm_num)
  have hAthird : hardStart N ^ (1/3 : ℝ) = (N : ℝ) ^ (-(2/15 : ℝ)) := by
    rw [hAeq, ← Real.rpow_mul (le_of_lt hn0)]
    congr 1 <;> norm_num
  have hterm3 : (N : ℝ) ^ (-(2/3 : ℝ)) * hardStart N ^ (1/3 : ℝ) =
      pressureBudget N := by
    rw [hAthird, hTeq, ← Real.rpow_add hn0]
    congr 1 <;> norm_num
  have hterm4exact : (N : ℝ) ^ (-(10/13 : ℝ)) *
      ((N : ℝ) ^ (-(4/25 : ℝ)) / β) ^ (-(5/13 : ℝ)) *
      hardStart N ^ (3/13 : ℝ) =
      β ^ (5/13 : ℝ) * (N : ℝ) ^ (-(4/5 : ℝ)) := by
    rw [hAeq, Real.div_rpow (Real.rpow_nonneg hn0.le _) (le_of_lt (show 0 < β by linarith)),
      ← Real.rpow_mul (le_of_lt hn0), ← Real.rpow_mul (le_of_lt hn0),
      Real.rpow_neg (le_of_lt (show 0 < β by linarith))]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos (show 0 < β by linarith) _)]
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    congr 1 <;> norm_num
  have hbetaPow : β ^ (5/13 : ℝ) ≤ β := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hβ.le (by norm_num : (5/13 : ℝ) ≤ 1))
  have hterm4 : (N : ℝ) ^ (-(10/13 : ℝ)) *
      ((N : ℝ) ^ (-(4/25 : ℝ)) / β) ^ (-(5/13 : ℝ)) *
      hardStart N ^ (3/13 : ℝ) ≤ β * pressureBudget N := by
    rw [hterm4exact, hTeq]
    exact mul_le_mul_of_nonneg_right hbetaPow (Real.rpow_nonneg hn0.le _)
  have hTpos : 0 < pressureBudget N := by rw [hTeq]; positivity
  have hCβK : β * K + β + 2 ≤ C := by
    change β * K + β + 2 ≤ β * K + β + 10
    linarith
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have hbK : 0 ≤ β * K := mul_nonneg (by linarith) hK.le
    linarith
  have hCβ : β ≤ C := by
    dsimp [C]
    have hbK : 0 ≤ β * K := mul_nonneg (by linarith) hK.le
    linarith
  have hterm4shell : (N : ℝ) ^ (-(10/13 : ℝ)) *
      (scheduledFloor N β) ^ (-(5/13 : ℝ)) * hardStart N ^ (3/13 : ℝ) ≤
      β * pressureBudget N := by
    rw [hfloor]
    exact hterm4
  have hshell : timeSumShellPrice N β c ≤ C * pressureBudget N := by
    unfold timeSumShellPrice
    change (logSize N) ^ (c + 1) / ((N : ℝ) * scheduledFloor N β) +
      (N : ℝ) ^ (-2 : ℝ) * hardStart N +
      (N : ℝ) ^ (-(2/3 : ℝ)) * hardStart N ^ (1/3 : ℝ) +
      (N : ℝ) ^ (-(10/13 : ℝ)) * (scheduledFloor N β) ^ (-(5/13 : ℝ)) *
        hardStart N ^ (3/13 : ℝ) ≤ C * pressureBudget N
    calc
      _ ≤ β * K * pressureBudget N + pressureBudget N + pressureBudget N +
          β * pressureBudget N := by
        simpa [q] using add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3.le)
          hterm4shell
      _ = (β * K + β + 2) * pressureBudget N := by ring
      _ ≤ C * pressureBudget N :=
        mul_le_mul_of_nonneg_right hCβK hTpos.le
  have hARdata := hDouble (hardStart N) (middleStart N 1) hApos hAR.le
  rcases hARdata with ⟨hARsteps, _, _, _, hARratio⟩
  have hsumAR :
      (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
        (doublingStep (hardStart N) (middleStart N 1) j).1) ≤ 2 * middleStart N 1 :=
    exactDouble_firstPower_le hDouble hApos hAR.le
  have hRad : ∀ j ∈ doublingNodes (hardStart N) (middleStart N 1),
      hardRadius N (doublingStep (hardStart N) (middleStart N 1) j).1 =
        endpointWidth N * hardStart N /
          (doublingStep (hardStart N) (middleStart N 1) j).1 + rampWeight N := by
    intro j hj
    have hx : 0 < (doublingStep (hardStart N) (middleStart N 1) j).1 :=
      lt_of_lt_of_le hApos (hARsteps j hj).1
    unfold hardRadius bandScale
    field_simp [ne_of_gt hx]
  have hhardPoint : ∀ j ∈ doublingNodes (hardStart N) (middleStart N 1),
      (doublingStep (hardStart N) (middleStart N 1) j).1 *
        hardRadius N (doublingStep (hardStart N) (middleStart N 1) j).1 ^ 2 ≤
      2 * endpointWidth N ^ 2 * hardStart N *
          (hardStart N / (doublingStep (hardStart N) (middleStart N 1) j).1) +
        2 * (doublingStep (hardStart N) (middleStart N 1) j).1 * rampWeight N ^ 2 := by
    intro j hj
    let x := (doublingStep (hardStart N) (middleStart N 1) j).1
    let z := endpointWidth N * hardStart N
    have hx : 0 < x := by dsimp [x]; exact lt_of_lt_of_le hApos (hARsteps j hj).1
    rw [hRad j hj]
    have hquad : x * (z / x + rampWeight N) ^ 2 ≤
        2 * z ^ 2 / x + 2 * x * rampWeight N ^ 2 := by
      have hsquare : (z / x + rampWeight N) ^ 2 ≤
          2 * (z / x) ^ 2 + 2 * rampWeight N ^ 2 := by
        nlinarith only [sq_nonneg (z / x - rampWeight N)]
      calc
        x * (z / x + rampWeight N) ^ 2 ≤
            x * (2 * (z / x) ^ 2 + 2 * rampWeight N ^ 2) :=
          mul_le_mul_of_nonneg_left hsquare hx.le
        _ = 2 * z ^ 2 / x + 2 * x * rampWeight N ^ 2 := by
          field_simp [ne_of_gt hx]
    have hfactor : 2 * z ^ 2 / x =
        2 * endpointWidth N ^ 2 * hardStart N * (hardStart N / x) := by
      dsimp [z]
      field_simp [ne_of_gt hx]
    calc
      x * (z / x + rampWeight N) ^ 2 ≤
          2 * z ^ 2 / x + 2 * x * rampWeight N ^ 2 := hquad
      _ = 2 * endpointWidth N ^ 2 * hardStart N * (hardStart N / x) +
          2 * x * rampWeight N ^ 2 := by rw [hfactor]
  have hhardSum :
      (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
        (doublingStep (hardStart N) (middleStart N 1) j).1 *
          hardRadius N (doublingStep (hardStart N) (middleStart N 1) j).1 ^ 2) ≤
        4 * pressureBudget N + 4 * middleStart N 1 * rampWeight N ^ 2 := by
    have hsumPoint := Finset.sum_le_sum (fun j hj => hhardPoint j hj)
    have hfirst :
        (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
          2 * endpointWidth N ^ 2 * hardStart N *
            (hardStart N / (doublingStep (hardStart N) (middleStart N 1) j).1)) ≤
          4 * endpointWidth N ^ 2 * hardStart N := by
      calc
        _ = (2 * endpointWidth N ^ 2 * hardStart N) *
              (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
                hardStart N / (doublingStep (hardStart N) (middleStart N 1) j).1) := by
          rw [← Finset.mul_sum]
        _ ≤ 4 * endpointWidth N ^ 2 * hardStart N := by
          have hc0 : 0 ≤ 2 * endpointWidth N ^ 2 * hardStart N := by positivity
          calc
            (2 * endpointWidth N ^ 2 * hardStart N) *
                (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
                  hardStart N / (doublingStep (hardStart N) (middleStart N 1) j).1) ≤
                (2 * endpointWidth N ^ 2 * hardStart N) * 2 :=
              mul_le_mul_of_nonneg_left hARratio hc0
            _ = 4 * endpointWidth N ^ 2 * hardStart N := by ring
    have hsecond :
        (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
          2 * (doublingStep (hardStart N) (middleStart N 1) j).1 * rampWeight N ^ 2) ≤
          4 * middleStart N 1 * rampWeight N ^ 2 := by
      calc
        _ = ∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
              (2 * rampWeight N ^ 2) * (doublingStep (hardStart N) (middleStart N 1) j).1 := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (2 * rampWeight N ^ 2) *
              (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
                (doublingStep (hardStart N) (middleStart N 1) j).1) := by
          rw [Finset.mul_sum]
        _ ≤ 4 * middleStart N 1 * rampWeight N ^ 2 := by
          have hc0 : 0 ≤ 2 * rampWeight N ^ 2 := by positivity
          calc
            (2 * rampWeight N ^ 2) *
                (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
                  (doublingStep (hardStart N) (middleStart N 1) j).1) ≤
                (2 * rampWeight N ^ 2) * (2 * middleStart N 1) :=
              mul_le_mul_of_nonneg_left hsumAR hc0
            _ = 4 * middleStart N 1 * rampWeight N ^ 2 := by ring
    have hbase : endpointWidth N ^ 2 * hardStart N = pressureBudget N := by
      unfold hardStart pressureBudget
      ring
    calc
      _ ≤ ∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
            (2 * endpointWidth N ^ 2 * hardStart N *
                (hardStart N / (doublingStep (hardStart N) (middleStart N 1) j).1) +
              2 * (doublingStep (hardStart N) (middleStart N 1) j).1 * rampWeight N ^ 2) := hsumPoint
      _ = (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
              2 * endpointWidth N ^ 2 * hardStart N *
                (hardStart N / (doublingStep (hardStart N) (middleStart N 1) j).1)) +
            (∑ j ∈ doublingNodes (hardStart N) (middleStart N 1),
              2 * (doublingStep (hardStart N) (middleStart N 1) j).1 * rampWeight N ^ 2) := by
          rw [Finset.sum_add_distrib]
      _ ≤ 4 * endpointWidth N ^ 2 * hardStart N +
            4 * middleStart N 1 * rampWeight N ^ 2 := add_le_add hfirst hsecond
      _ = 4 * pressureBudget N + 4 * middleStart N 1 * rampWeight N ^ 2 := by
        calc
          _ = 4 * (endpointWidth N ^ 2 * hardStart N) +
                4 * middleStart N 1 * rampWeight N ^ 2 := by ring
          _ = _ := by rw [hbase]
  have hRFsum :
      (∑ j ∈ doublingNodes (middleStart N 1) (stableStart N),
        (doublingStep (middleStart N 1) (stableStart N) j).1) ≤ 2 * stableStart N :=
    exactDouble_firstPower_le hDouble hRpos hRF.le
  have hmidSum :
      (∑ j ∈ doublingNodes (middleStart N 1) (stableStart N),
        (doublingStep (middleStart N 1) (stableStart N) j).1 * rampWeight N ^ 2) ≤
        2 * stableStart N * rampWeight N ^ 2 := by
    calc
      _ = rampWeight N ^ 2 *
          (∑ j ∈ doublingNodes (middleStart N 1) (stableStart N),
            (doublingStep (middleStart N 1) (stableStart N) j).1) := by
        calc
          _ = ∑ j ∈ doublingNodes (middleStart N 1) (stableStart N),
                rampWeight N ^ 2 * (doublingStep (middleStart N 1) (stableStart N) j).1 := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = _ := by rw [Finset.mul_sum]
      _ ≤ 2 * stableStart N * rampWeight N ^ 2 := by
        have hr0 : 0 ≤ rampWeight N ^ 2 := sq_nonneg _
        calc
          rampWeight N ^ 2 *
              (∑ j ∈ doublingNodes (middleStart N 1) (stableStart N),
                (doublingStep (middleStart N 1) (stableStart N) j).1) ≤
              rampWeight N ^ 2 * (2 * stableStart N) :=
            mul_le_mul_of_nonneg_left hRFsum hr0
          _ = 2 * stableStart N * rampWeight N ^ 2 := by ring
  have hTail0 : 1 / ((N : ℝ) * scheduledFloor N β) ≤ C * pressureBudget N := by
    rw [hrec, hTeq]
    have hp := powN_le hn1 (by norm_num : (-(21/25 : ℝ)) ≤ -(4/5 : ℝ))
    have hβp := mul_le_mul_of_nonneg_left hp (show 0 ≤ β by linarith)
    calc
      β * (N : ℝ) ^ (-(21/25 : ℝ)) ≤ β * (N : ℝ) ^ (-(4/5 : ℝ)) := hβp
      _ ≤ C * (N : ℝ) ^ (-(4/5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCβ (Real.rpow_nonneg hn0.le _)
  have hFrec : 1 / ((N : ℝ) * stableStart N) =
      (N : ℝ) ^ (-(5/6 : ℝ)) := by
    have hmul : (N : ℝ) * stableStart N = (N : ℝ) ^ (5/6 : ℝ) := by
      rw [hFeq]
      calc
        (N : ℝ) * (N : ℝ) ^ (-(1/6 : ℝ)) =
            (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1/6 : ℝ)) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + (-(1/6 : ℝ))) := by rw [← Real.rpow_add hn0]
        _ = (N : ℝ) ^ (5/6 : ℝ) := by congr 1 <;> norm_num
    rw [hmul, Real.rpow_neg (le_of_lt hn0)]
    simp [one_div]
  have hfirstStable : (N : ℝ) ^ (-(5/6 : ℝ)) ≤ pressureBudget N := by
    rw [hTeq]
    exact powN_le hn1 (by norm_num)
  have hFpower : stableStart N ^ (-(6/5 : ℝ)) = (N : ℝ) ^ (1/5 : ℝ) := by
    rw [hFeq, ← Real.rpow_mul hn0.le]
    congr 1 <;> norm_num
  have hFsecond : (N : ℝ)⁻¹ * stableStart N ^ (-(6/5 : ℝ)) =
      pressureBudget N := by
    rw [hFpower, hTeq, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
    congr 1 <;> norm_num
  have hTail : ∀ t ∈ Icc (stableStart N) 1,
      1 / ((N : ℝ) * t) ≤ C * pressureBudget N ∧
      1 / ((N : ℝ) * t ^ (6/5 : ℝ)) ≤ C * pressureBudget N := by
    intro t ht
    have htF : stableStart N ≤ t := ht.1
    have htpos : 0 < t := lt_of_lt_of_le hFpos htF
    have hdenT : (N : ℝ) * stableStart N ≤ (N : ℝ) * t :=
      mul_le_mul_of_nonneg_left htF hn0.le
    have hfirst : 1 / ((N : ℝ) * t) ≤ (N : ℝ) ^ (-(5/6 : ℝ)) := by
      calc
        1 / ((N : ℝ) * t) ≤ 1 / ((N : ℝ) * stableStart N) :=
          one_div_le_one_div_of_le (mul_pos hn0 hFpos) hdenT
        _ = (N : ℝ) ^ (-(5/6 : ℝ)) := hFrec
    have hsecondBase : 1 / ((N : ℝ) * t ^ (6/5 : ℝ)) =
        (N : ℝ)⁻¹ * t ^ (-(6/5 : ℝ)) := by
      calc
        1 / ((N : ℝ) * t ^ (6/5 : ℝ)) = ((N : ℝ) * t ^ (6/5 : ℝ))⁻¹ := by simp [one_div]
        _ = (t ^ (6/5 : ℝ))⁻¹ * (N : ℝ)⁻¹ := by rw [mul_inv_rev]
        _ = t ^ (-(6/5 : ℝ)) * (N : ℝ)⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt htpos)]
        _ = (N : ℝ)⁻¹ * t ^ (-(6/5 : ℝ)) := by ring
    have htPow : t ^ (-(6/5 : ℝ)) ≤ stableStart N ^ (-(6/5 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hFpos htF (by norm_num)
    have hsecond : 1 / ((N : ℝ) * t ^ (6/5 : ℝ)) ≤ pressureBudget N := by
      rw [hsecondBase]
      calc
        (N : ℝ)⁻¹ * t ^ (-(6/5 : ℝ)) ≤
            (N : ℝ)⁻¹ * stableStart N ^ (-(6/5 : ℝ)) :=
          mul_le_mul_of_nonneg_left htPow (inv_nonneg.2 hn0.le)
        _ = pressureBudget N := hFsecond
    have hCT : pressureBudget N ≤ C * pressureBudget N := by
      simpa using mul_le_mul_of_nonneg_right hC1 hTpos.le
    exact ⟨le_trans hfirst (le_trans hfirstStable hCT),
      le_trans hsecond hCT⟩
  refine ⟨htime, hNinv, hshell, hhardSum, ?_, hmidSum, ?_, hTail0, hTail, htilt⟩
  · calc
      middleStart N 1 * rampWeight N ^ 2 ≤ pressureBudget N := hRramp
      _ ≤ C * pressureBudget N := by simpa using mul_le_mul_of_nonneg_right hC1 hTpos.le
  · calc
      stableStart N * rampWeight N ^ 2 ≤ pressureBudget N := hFramp
      _ ≤ C * pressureBudget N := by simpa using mul_le_mul_of_nonneg_right hC1 hTpos.le

end SKUpper
