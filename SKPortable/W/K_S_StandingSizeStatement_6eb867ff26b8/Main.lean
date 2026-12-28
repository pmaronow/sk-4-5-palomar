module
public import SKPortable.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Set
open scoped Topology

private theorem nat_rpow_neg_tendsto_zero (p : ℝ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-p)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop

private theorem eventually_nat_rpow_neg_lt (p c : ℝ) (hp : 0 < p) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-p) < c := by
  exact (nat_rpow_neg_tendsto_zero p hp).eventually (Iio_mem_nhds hc)

private theorem eventually_nat_rpow_gt (p c : ℝ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, c < (n : ℝ) ^ p := by
  have h := (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have he := (tendsto_atTop.1 h) (c + 1)
  filter_upwards [he] with n hn
  have hn' : c + 1 ≤ (n : ℝ) ^ p := by simpa using hn
  exact lt_of_lt_of_le (by linarith) hn'

private theorem rpow_div_eq (x p q : ℝ) (hx : 0 < x) :
    x ^ p / x ^ q = x ^ (p - q) := by
  rw [← Real.rpow_sub hx p q]

private theorem hardStart_eq_rpow (N : ℕ) :
    SKPortable.hardStart N = (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
  unfold SKPortable.hardStart SKPortable.endpointWidth
  convert (Real.rpow_mul (by positivity : 0 ≤ (N : ℝ))
    (-(1 / 5 : ℝ)) (2 : ℝ)).symm using 1 <;> norm_num

public theorem SKPortable.W.K_S_StandingSizeStatement_6eb867ff26b8.main :
    SKPortable.StandingSizeStatement := by
  intro β cutoff tiltLimit hβ hcutoff htiltLimit htiltBound
  have hnat : ∀ᶠ N : ℕ in atTop, 2 ≤ N := by
    exact Filter.eventually_atTop.2 ⟨2, fun _ h => h⟩
  have hjoin1 : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 / 15 : ℝ)) < cutoff :=
    eventually_nat_rpow_neg_lt _ _ (by norm_num) hcutoff
  have hjoin2 : ∀ᶠ N : ℕ in atTop,
      cutoff < (N : ℝ) ^ (1 / 6 : ℝ) :=
    eventually_nat_rpow_gt _ _ (by norm_num)
  have hstable : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(1 / 6 : ℝ)) < 1 / 2 :=
    eventually_nat_rpow_neg_lt _ _ (by norm_num) (by norm_num)
  have htiltSmall : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(4 / 25 : ℝ)) < tiltLimit :=
    eventually_nat_rpow_neg_lt _ _ (by norm_num) htiltLimit
  have hfloorSmall : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(4 / 25 : ℝ)) < β / 4 :=
    eventually_nat_rpow_neg_lt _ _ (by norm_num) (by positivity)
  have hfloorLarge : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-(21 / 25 : ℝ)) < β⁻¹ :=
    eventually_nat_rpow_neg_lt _ _ (by norm_num) (inv_pos.mpr (by linarith))
  have hclock : ∀ᶠ N : ℕ in atTop,
      2 / β ^ 2 < (N : ℝ) ^ (3 / 5 : ℝ) :=
    eventually_nat_rpow_gt _ _ (by norm_num)
  have hgood : ∀ᶠ N : ℕ in atTop, SKPortable.Standing β cutoff tiltLimit N := by
    filter_upwards [hnat, hjoin1, hjoin2, hstable, htiltSmall, hfloorSmall,
      hfloorLarge, hclock] with N hN hjoin1N hjoin2N hstableN htiltSmallN
      hfloorSmallN hfloorLargeN hclockN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hNge : 1 ≤ (N : ℝ) := le_of_lt hNgt
    have hhard : SKPortable.hardStart N = (N : ℝ) ^ (-(2 / 5 : ℝ)) :=
      hardStart_eq_rpow N
    have htime : SKPortable.firstTime N β < SKPortable.hardStart N := by
      have hβsq : 1 < β ^ 2 := by nlinarith [sq_nonneg (β - 1)]
      have hden : (N : ℝ) < (N : ℝ) * β ^ 2 := by nlinarith
      have hinv : ((N : ℝ) * β ^ 2)⁻¹ < (N : ℝ)⁻¹ := by
        simpa only [one_div] using one_div_lt_one_div_of_lt hNpos hden
      have hp : (N : ℝ)⁻¹ < (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
        have h := Real.rpow_lt_rpow_of_exponent_lt hNgt
          (by norm_num : (-(1 : ℝ)) < -(2 / 5 : ℝ))
        simpa [Real.rpow_neg_one] using h
      simpa [SKPortable.firstTime, hhard] using hinv.trans hp
    have hhardMiddle : SKPortable.hardStart N < SKPortable.middleStart N cutoff := by
      have hmidpos : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_pos_of_pos hNpos _
      have hratio : (N : ℝ) ^ (-(2 / 5 : ℝ)) /
          (N : ℝ) ^ (-(1 / 3 : ℝ)) = (N : ℝ) ^ (-(1 / 15 : ℝ)) := by
        calc
          _ = (N : ℝ) ^ ((-(2 / 5 : ℝ)) - (-(1 / 3 : ℝ))) :=
            rpow_div_eq _ _ _ hNpos
          _ = _ := by congr 1; norm_num
      have hquot : (N : ℝ) ^ (-(2 / 5 : ℝ)) /
          (N : ℝ) ^ (-(1 / 3 : ℝ)) < cutoff := by
        rw [hratio]
        exact hjoin1N
      have hp : (N : ℝ) ^ (-(2 / 5 : ℝ)) <
          cutoff * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        (div_lt_iff₀ hmidpos).1 hquot
      simpa [SKPortable.middleStart, hhard] using hp
    have hmiddleStable : SKPortable.middleStart N cutoff < SKPortable.stableStart N := by
      have hmidpos : 0 < (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_pos_of_pos hNpos _
      have hratio : (N : ℝ) ^ (-(1 / 6 : ℝ)) /
          (N : ℝ) ^ (-(1 / 3 : ℝ)) = (N : ℝ) ^ (1 / 6 : ℝ) := by
        calc
          _ = (N : ℝ) ^ ((-(1 / 6 : ℝ)) - (-(1 / 3 : ℝ))) :=
            rpow_div_eq _ _ _ hNpos
          _ = _ := by congr 1; norm_num
      have hquot : cutoff < (N : ℝ) ^ (-(1 / 6 : ℝ)) /
          (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [hratio]
        exact hjoin2N
      have hp : cutoff * (N : ℝ) ^ (-(1 / 3 : ℝ)) <
          (N : ℝ) ^ (-(1 / 6 : ℝ)) :=
        (lt_div_iff₀ hmidpos).1 hquot
      simpa [SKPortable.middleStart, SKPortable.stableStart] using hp
    have hfloorQuart : SKPortable.scheduledFloor N β < 1 / 4 := by
      rw [SKPortable.scheduledFloor, div_lt_iff₀ (by linarith : 0 < β)]
      dsimp [SKPortable.scheduledTilt]
      nlinarith [hfloorSmallN]
    have hfloorPos : 0 < SKPortable.scheduledFloor N β := by
      rw [SKPortable.scheduledFloor, SKPortable.scheduledTilt]
      exact div_pos (Real.rpow_pos_of_pos hNpos _) (by linarith)
    have hlowRatio : (N : ℝ)⁻¹ / (N : ℝ) ^ (-(4 / 25 : ℝ)) < β⁻¹ := by
      have hratio : (N : ℝ)⁻¹ / (N : ℝ) ^ (-(4 / 25 : ℝ)) =
          (N : ℝ) ^ (-(21 / 25 : ℝ)) := by
        calc
          _ = (N : ℝ) ^ ((-(1 : ℝ)) - (-(4 / 25 : ℝ))) := by
            rw [← Real.rpow_neg_one]
            exact rpow_div_eq _ _ _ hNpos
          _ = _ := by congr 1; norm_num
      rw [hratio]
      exact hfloorLargeN
    have hfloorLower : (N : ℝ)⁻¹ ≤ SKPortable.scheduledFloor N β := by
      have hbasepos : 0 < (N : ℝ) ^ (-(4 / 25 : ℝ)) :=
        Real.rpow_pos_of_pos hNpos _
      have hp : (N : ℝ)⁻¹ < β⁻¹ * (N : ℝ) ^ (-(4 / 25 : ℝ)) :=
        (div_lt_iff₀ hbasepos).1 hlowRatio
      simpa [SKPortable.scheduledFloor, SKPortable.scheduledTilt,
        div_eq_mul_inv, mul_comm] using hp.le
    have hclockProd : 2 < β ^ 2 * (N : ℝ) ^ (3 / 5 : ℝ) := by
      simpa only [mul_comm] using
        ((div_lt_iff₀ (by positivity : 0 < β ^ 2)).1 hclockN)
    have hclockFinal : 1 ≤ β ^ 2 * (N : ℝ) ^ (3 / 5 : ℝ) / 2 := by
      nlinarith
    have hpowFinal : (N : ℝ) ^ (-(6 / 5 : ℝ)) ≤ (N : ℝ)⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_le hNge
        (by norm_num : (-(6 / 5 : ℝ)) ≤ -(1 : ℝ))
      simpa [Real.rpow_neg_one] using h
    refine ⟨hN, ?_, htime, hhardMiddle, hmiddleStable, ?_, ?_, hfloorPos,
      ?_, ?_, hclockFinal, hpowFinal, hfloorLower⟩
    · unfold SKPortable.firstTime
      positivity
    · exact le_of_lt hstableN
    · exact le_of_lt htiltSmallN
    · exact le_trans hfloorQuart.le (by norm_num)
    · nlinarith [hfloorQuart]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hgood
  exact ⟨N₀, fun N hN => hN₀ N hN⟩
