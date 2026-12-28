module
public import SKUpper.Assemblies.Public
public import QuantitativePaper.ShortVarianceMeanProposition
public import QuantitativePaper.UniformEnergyVarianceLower

@[expose] public section
open MeasureTheory ProbabilityTheory
namespace SKMeanBias
theorem finiteGapFloor_of_native : FiniteGapFloorStatement := by
  intro β hβ K hK
  have hβp : 0 < β := zero_lt_one.trans hβ
  have hKR : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨cs, hcs, hshort⟩ := QuantitativePaper.short_variance_mean β hβ
  let f : ℝ := (1/2 : ℝ) / (K : ℝ)
  have hf : 0 < f := div_pos (by norm_num) hKR
  let a : ℝ := β * cs * f ^ (5/4 : ℝ)
  refine ⟨a, mul_pos (mul_pos hβp hcs) (Real.rpow_pos_of_pos hf _), ?_⟩
  intro n hn hnK
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnKR : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
  let v : ℝ := variance (QuantitativePaper.energyFreeEnergy n β)
    (QuantitativePaper.couplingLaw n)
  have hv : 0 ≤ v := ProbabilityTheory.variance_nonneg _ _
  have hbase : f ≤ (v + 1/2) / (n : ℝ) := by
    calc
      _ ≤ (1/2 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hnR hnKR
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hnR.le
  have hp := Real.rpow_le_rpow hf.le hbase (show 0 ≤ (5/4 : ℝ) by norm_num)
  have henergy : cs * f ^ (5/4 : ℝ) ≤ QuantitativePaper.energyMeanDeficit n β :=
    (mul_le_mul_of_nonneg_left hp hcs.le).trans (hshort n hn β le_rfl)
  rw [QuantitativePaper.energyMeanDeficit_eq_pressure_gap] at henergy
  have hpressure := (le_div_iff₀ hβp).mp henergy
  rw [finiteBias, parisiLimit_eq_variational β hβp, pressure_eq_original]
  calc
    a = (cs * f ^ (5/4 : ℝ)) * β := by dsimp only [a]; ring
    _ ≤ _ := hpressure

private theorem allSizeLower_at_exponent (floor : FiniteGapFloorStatement)
    (β : ℝ) (hβ : 1 < β) (r : ℝ) (hr : r ≤ 0)
    (hEventually : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ)^r ≤ finiteBias n β) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * (n : ℝ)^r ≤ finiteBias n β := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := hEventually
  let K := max 2 N₀
  have hK : 0 < K := (by decide : 0 < (2 : ℕ)).trans_le (le_max_left 2 N₀)
  obtain ⟨a, ha, haK⟩ := floor β hβ K hK
  refine ⟨min c₀ a, lt_min hc₀ ha, ?_⟩
  intro n hn
  have hpowerNonneg := Real.rpow_nonneg (Nat.cast_nonneg n) r
  by_cases hn₀ : N₀ ≤ n
  · exact (mul_le_mul_of_nonneg_right (min_le_left c₀ a) hpowerNonneg).trans (hN₀ n hn₀)
  · have hnK : n ≤ K := (le_of_lt (lt_of_not_ge hn₀)).trans (le_max_right 2 N₀)
    have hnPos : 0 < n := (by decide : 0 < (2 : ℕ)).trans_le hn
    have hnOne : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from by omega)
    have hpowerLeOne : (n : ℝ)^r ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hnOne hr
    calc
      _ ≤ a * (n : ℝ)^r := mul_le_mul_of_nonneg_right (min_le_right c₀ a) hpowerNonneg
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hpowerLeOne ha.le
      _ = a := mul_one _
      _ ≤ _ := haK n hnPos hnK

theorem allSizeSlackLower_of_deps : FiniteGapFloorStatement →
    SlackLowerStatement → AllSizeSlackLowerStatement := by
  intro floor eventual β hβ ε hε
  exact allSizeLower_at_exponent floor β hβ (-(5/6 : ℝ) - ε)
    (by linarith) (eventual β hβ ε hε)

theorem allSizeTwoSided_of_deps : FourFifthsStatement → AllSizeSlackLowerStatement →
    AllSizeTwoSidedStatement := fun upper lower =>
  ⟨upper, lower, fun β h => thermodynamic_limit β (by linarith)⟩

end SKMeanBias
