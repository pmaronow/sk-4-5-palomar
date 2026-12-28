module
public import SX.Errors.Statements.Growth

public section

open MeasureTheory Set SKUpper

namespace SKSharp
noncomputable section

open Heat Heat.Sites Sides

theorem errGrowthExpansion_of_parts (hPartition : ErrGrowthPartitionStatement)
    (hRetention : ErrGrowthRetentionStatement) : ErrGrowthExpansionStatement := by
  intro β d hd k j
  have hP : 0 ≤ errGrowthPrefactor k := by unfold errGrowthPrefactor; positivity
  exact ((Small.fixed j hP).mul (hPartition β d hd k j)).mul (hRetention k j)

theorem errGrowthAllowance_of_parts (hMark : ErrGrowthMarkStatement)
    (hRun : ErrGrowthEnvelopeStatement) : ErrGrowthAllowanceStatement := by
  intro m Q ν hν k j i hi E hE
  have hK : 1 + (‖Q.floor‖ + ν.real univ) + ν.real univ ∈ Icc (0 : ℝ) 3 := by
    refine ⟨by positivity, ?_⟩
    rw [Real.norm_of_nonneg Q.floor_range.1.le, hν]
    linarith [Q.floor_range.1]
  have hU : 3*j+3 + 2*(2*i) ≤ errGrowthSizeCap k j := by
    unfold errGrowthSizeCap
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
  unfold errGrowthStep
  rw [mul_assoc]
  exact hRun _ _ _ hK (hMark m Q k i hi E hE) (2*i) (3*j+3) (2*k)
    (errGrowthSizeCap k j) (by omega) (Nat.mul_le_mul_left 2 hi) hU

theorem errGrowthPower : ErrGrowthPowerStatement := by
  intro j a x hx n
  refine ⟨pow_nonneg hx.1 _, (pow_le_pow_left₀ hx.1 hx.2 n).trans_eq ?_⟩
  unfold price
  rw [← pow_mul, Nat.mul_right_comm a ((j+1)^2) n]

theorem errGrowthStep_of_power (hPower : ErrGrowthPowerStatement) : ErrGrowthStepStatement := by
  intro β k j
  have hU : Small j (3+4*k) (errGrowthSizeCap k j : ℝ) :=
    Small.of_nat (show errGrowthSizeCap k j ≤ (3+4*k)*(j+1) from le_rfl)
  have h3 : Small j 3 (3 : ℝ) := by
    have hn : 3 ≤ 3*(j+1) := by omega
    simpa only [Nat.cast_ofNat] using Small.of_nat hn
  have hM : 0 ≤ errGrowthMarks β k := by unfold errGrowthMarks; positivity
  exact (hPower _ _ _ (h3.mul (hPower _ _ _ hU 2)) (2*k)).mul (Small.fixed j hM)

theorem errGrowthSite_of_parts (hAllowance : ErrGrowthAllowanceStatement)
    (hStep : ErrGrowthStepStatement) (hSum : ErrGrowthSumStatement) : ErrGrowthSiteStatement := by
  intro m Q ν hν k j E hE
  have hF := hStep Q.beta k j
  have hS := hSum m Q ν k (3*j+3) _ E hF.1 hE (fun i hi => hAllowance m Q ν hν k j i hi E hE)
  have hk := Small.fixed j (show 0 ≤ (k : ℝ)+1 by positivity)
  exact hS.trans (mul_le_mul_of_nonneg_right ((Small.unit j).add (hk.mul hF)).2 hE)

theorem errGrowthRow_of_parts (hExpansion : ErrGrowthExpansionStatement)
    (hSite : ErrGrowthSiteStatement) : ErrGrowthRowStatement := by
  intro β k
  let C := max (errGrowthExpansionPower β k) (errGrowthSitePower β k)
  refine ⟨C, ?_⟩
  intro m Q ν hβ hν j
  have hMono (a : ℕ) (ha : a ≤ C) : price j a ≤ price j C :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ ha)
  have hd : Q.scalarRate ≤ β^2 := by rw [← hβ]; exact scalarRate_le Q
  refine ⟨(hExpansion β Q.scalarRate hd k j).2.trans (hMono _ (le_max_left _ _)), ?_⟩
  intro E hE
  refine (hSite m Q ν hν k j E hE).trans (mul_le_mul_of_nonneg_right (hMono _ ?_) hE)
  rw [hβ]
  exact le_max_right _ _

theorem errGrowthTest_of_parts (hCount : ErrGrowthCountStatement)
    (hRow : ErrGrowthRowStatement) : ErrGrowthTestStatement := by
  intro β _ k _
  obtain ⟨C, hC⟩ := hRow β k
  refine ⟨C, ?_⟩
  intro D m hm hN hβ ht hc j x
  let Q := CompactRow.ofTrial D hm ht hc
  have h := hC m Q (freeMeasure D) hβ (freeMass D) j
  have hd : Q.scalarRate = scalarSpeed D := CompactRow.ofTrial_scalarRate D hm hN ht hc
  obtain ⟨hleaves, hsize⟩ := hCount j x
  refine ⟨hleaves, hsize, ?_, ?_⟩
  · rw [hleaves, ← hd]
    exact h.1
  · rw [hsize]
    exact h.2

theorem errGrowth_of_parts (hCount : ErrGrowthCountStatement)
    (hPartition : ErrGrowthPartitionStatement) (hRetention : ErrGrowthRetentionStatement)
    (hMark : ErrGrowthMarkStatement) (hRun : ErrGrowthEnvelopeStatement)
    (hSum : ErrGrowthSumStatement) : JointGrowthStatement :=
  errGrowthTest_of_parts hCount
    (errGrowthRow_of_parts (errGrowthExpansion_of_parts hPartition hRetention)
      (errGrowthSite_of_parts (errGrowthAllowance_of_parts hMark hRun)
        (errGrowthStep_of_power errGrowthPower) hSum))

theorem errGrowthOffset : ErrGrowthOffsetStatement := by
  intro C j m hj
  have ht : j+1 ≤ 3*(m+1) := by omega
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ht 2)).trans_eq (by ring)

end
end SKSharp
