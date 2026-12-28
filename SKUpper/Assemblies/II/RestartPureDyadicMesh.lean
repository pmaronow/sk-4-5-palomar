module
public import SKUpper.Statements.II.RestartInnovationParts
public import FourPapersCommon.ParisiNestedGrid
public import QuantitativePaper.VectorFutureMeanSquareLimit
public import QuantitativePaper.VectorDyadicLimit

@[expose] public section
noncomputable section

open MeasureTheory Filter Set QuantitativePaper
open scoped Topology

namespace SKUpper

def restartPureDyadicMesh : RetainedMesh (∅ : Set Level) where
  round n := Paper.parisiGridRound (vectorDyadicIndex n)
  measurable n := Paper.measurable_parisiGridRound _
  monotone n := monotone_vectorProfileRound _
  finite n := Paper.finite_range_parisiGridRound _
  zero n := by
    apply Subtype.ext
    let k := vectorDyadicIndex n
    change (Nat.ceil ((k + 1 : ℕ) * (0 : ℝ)) : ℝ) / ((k + 1 : ℕ) : ℝ) = 0
    simp
  one n := by
    apply Subtype.ext
    let k := vectorDyadicIndex n
    change (Nat.ceil ((k + 1 : ℕ) * (1 : ℝ)) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1
    rw [mul_one, Nat.ceil_natCast]
    exact div_self (by positivity)
  retain n q hq := False.elim hq
  uniform ε hε := by
    have hindex : Tendsto vectorDyadicIndex atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_sub_one_of_lt n.lt_two_pow_self) tendsto_id
    have hlimit : Tendsto (fun n => (1 : ℝ) / ((vectorDyadicIndex n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hindex
    filter_upwards [hlimit.eventually (Iio_mem_nhds hε)] with n hn
    intro q
    have hleb := Paper.le_parisiGridRound (vectorDyadicIndex n) q
    rw [abs_of_nonneg (sub_nonneg.mpr hleb)]
    exact (Paper.parisiGridRound_sub_lt_mesh (vectorDyadicIndex n) q).le.trans
      (by simpa only [Nat.cast_add, Nat.cast_one] using hn.le)

theorem restartPureDyadicMesh_nested : NestedRightRounding restartPureDyadicMesh := by
  refine ⟨fun n q => Paper.le_parisiGridRound _ _, ?_, ?_⟩
  · intro n q
    exact FourPapersCommon.parisiGridRound_refines _ _ 1 (by norm_num) (one_mul _).symm q
  · intro n q
    apply FourPapersCommon.parisiGridRound_refines _ _ 2 (by norm_num)
    simp only [vectorDyadicIndex_add_one, pow_succ, Nat.mul_comm]

theorem pinRoundedTrial_pureDyadic_profile (D : Trial) (n : ℕ) :
    (pinRoundedTrial D restartPureDyadicMesh n).profile.val =
      Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex n) := rfl

theorem pinRoundedTrial_pureDyadic_finite (D : Trial) (n : ℕ) :
    (((pinRoundedTrial D restartPureDyadicMesh n).profile.val : Measure Level).support).Finite := by
  rw [pinRoundedTrial_pureDyadic_profile]
  exact Paper.finite_support_parisiGridMeasure _ _

end SKUpper
