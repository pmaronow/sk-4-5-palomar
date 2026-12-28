module
public import EnergyThermalWeightedRankNumbers

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency false

def weightedRankedChargeConstant (P J R B Y Z C : ℝ) : ℝ :=
  20480000*(C*(4*(√P*√J+R)+20*(B*Y+16*Z)))

theorem rankedThermalCharge_rate (D : Trial) (b : Budget) (u P J : ℝ) (c : Level → ℝ)
    {M J₀ R B Y Z C m : ℝ} (hM : 0 < M)
    (_hP : 0 ≤ P) (hm : m ∈ Icc (0:ℝ) 1)
    (hJ₀ : 0 ≤ J₀) (hJ : J ≤ J₀/M^2)
    (hR : weightRestError D b.w (b.j+1) P ≤ R/M)
    (hC : restMultiplier D (b.j+1) ≤ C)
    (hB : primary b u ≤ B) (hB₀ : 0 ≤ B) (hPrimary : 0 ≤ primary b u)
    (hY : rankFourthIntegral D c ≤ Y/M) (hY₀ : 0 ≤ rankFourthIntegral D c)
    (hZ₀ : 0 ≤ secondary b u) (hZ : secondary b u ≤ Z/M)
    (hLoc : 0 ≤ localBirthBudget D b.w (b.j+1) P J) :
    rankedThermalCharge D b u P J c m ≤ weightedRankedChargeConstant P J₀ R B Y Z C/M := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hC' : 0 ≤ C := (by positivity : 0 ≤ restMultiplier D (b.j+1)).trans hC
  have hMass : (1+(freeMeasure D).real univ)^2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (freeReal_mass D le_rfl)) 2).trans_eq (by norm_num)
  have hJ' : √J ≤ √J₀/M := by
    have hh := Real.sqrt_le_sqrt hJ
    rw [Real.sqrt_div hJ₀,Real.sqrt_sq hM.le] at hh
    exact hh
  have hR' : localBirthBudget D b.w (b.j+1) P J ≤ (√P*√J₀+R)/M := by
    unfold localBirthBudget
    exact (add_le_add (mul_le_mul_of_nonneg_left hJ' (Real.sqrt_nonneg _)) hR).trans_eq (by ring)
  have hB' : (1+(freeMeasure D).real univ)^2*localBirthBudget D b.w (b.j+1) P J*m ≤ 4*((√P*√J₀+R)/M) := by
    refine (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hLoc) hm.2).trans ?_
    exact mul_le_mul hMass hR' hLoc (by norm_num)
  have hFar : 20*(primary b u*rankFourthIntegral D c+16*secondary b u) ≤ 20*(B*(Y/M)+16*(Z/M)) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hB hY hY₀ hB₀)
      (mul_le_mul_of_nonneg_left hZ (by norm_num))) (by norm_num)
  unfold rankedThermalCharge weightedRankedChargeConstant
  have hNon : 0 ≤
      (1+(freeMeasure D).real univ)^2*localBirthBudget D b.w (b.j+1) P J*m+
        20*(primary b u*rankFourthIntegral D c+16*secondary b u) := by
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hLoc) hm.1)
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hPrimary hY₀) (mul_nonneg (by norm_num) hZ₀)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hC (add_le_add hB' hFar) hNon hC') (by norm_num)).trans_eq (by ring)

end
end SKSharp.Energy
