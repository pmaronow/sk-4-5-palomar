module
public import EnergyThermalRankNumbers

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Heat SKSharp.Heat.SKRow.Schedule
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def thermalRankGConstant (β₀ : ℝ) : ℝ := 20480000*152*(2*β₀^8)
def thermalRankHeatConstant (β₀ : ℝ) : ℝ :=
  jointRemainderFactor (β₀^2) 1 4*√(rankMassBudget 2)
def thermalRankRestoreConstant (β₀ : ℝ) : ℝ := restorationFactor β₀*(4+2*β₀^2)
def thermalRankEConstant (β₀ A C : ℝ) : ℝ :=
  thermalRankHeatConstant β₀ *√(4*(64*C/A^2+16))*√(thermalRankGConstant β₀)+thermalRankRestoreConstant β₀
def thermalRankLConstant (β₀ : ℝ) : ℝ :=
  thermalRankHeatConstant β₀*√8*√(thermalRankGConstant β₀)

theorem thermalRankResidual_prices (D : Trial) {n : ℕ} (hN : D.N = n+1)
    {v M β₀ A C G : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (hM : 0 < M)
    (hMN : M ≤ (D.N:ℝ)*v) (hA : 0 < A) (hC : 0 ≤ C)
    (hSpeed : scalarSpeed D ≤ β₀^2) (hβ : D.β^2 ≤ β₀^2)
    (hG : G ≤ thermalRankGConstant β₀*(v/M)) :
    let m := (thermalCutoffMeasure D v).real univ
    let T := ((16/M)/A^2*(2*C/v))/v^2
    rankUnitError D n 2 T m G ≤ thermalRankEConstant β₀ A C/(M*v) ∧
      rankUnitSlope D 2 G/v ≤ thermalRankLConstant β₀*√(1/(M*v)) := by
  intro m T
  let N := (D.N:ℝ)
  let K := thermalRankGConstant β₀
  let R := thermalRankHeatConstant β₀
  let S := thermalRankRestoreConstant β₀
  let W := 4*(64*C/A^2+16)
  have hN₀ : 0 < N := Nat.cast_pos.mpr D.positiveSize
  have hN₁ : 1 ≤ N := by
    have h : 1 ≤ D.N := D.positiveSize
    change (1:ℝ) ≤ (D.N:ℝ)
    exact_mod_cast h
  have hNe : (n:ℝ)+1 = N := by unfold N; rw [hN,Nat.cast_add,Nat.cast_one]
  have hm' : m ≤ 1/v^2 := thermalCutoffMeasure_mass_le D hv
  have hm : 0 ≤ m := measureReal_nonneg
  have hK : 0 ≤ K := by unfold K thermalRankGConstant; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hF : jointRemainderFactor (scalarSpeed D) 1 4 ≤ jointRemainderFactor (β₀^2) 1 4 := by
    unfold jointRemainderFactor partitionLoss
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hSpeed (sq_nonneg _))) (by positivity)
  have hRoot (u : ℝ) : rankRoot D 4 2 u G ≤ R*√u*√(K*(v/M)) := by
    unfold rankRoot R thermalRankHeatConstant
    have hmass : 0 ≤ rankMassBudget 2 := by unfold rankMassBudget; positivity
    rw [Real.sqrt_mul hmass]
    have hK' : 0 ≤ jointRemainderFactor (β₀^2) 1 4 := by unfold jointRemainderFactor partitionLoss; positivity
    have hb := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG)
      (show 0 ≤ √(rankMassBudget 2)*√u by positivity)
    have h := mul_le_mul hF hb (show 0 ≤ √(rankMassBudget 2)*√u*√G by positivity) hK'
    exact h.trans_eq (by ring)
  have hR : 0 ≤ R := by unfold R thermalRankHeatConstant jointRemainderFactor partitionLoss; positivity
  have hN2 : 0 < N^2 := sq_pos_of_pos hN₀
  have hMv : 0 < M*v := mul_pos hM hv
  have hv2 : 0 < v^2 := sq_pos_of_pos hv
  have hv3 : 0 < v^3 := pow_pos hv 3
  have hLower : M*v^3 ≤ N^2*v^2 := by
    have h₁ : v^2 ≤ 1 := pow_le_one₀ hv.le hv₁
    have h₂ : M*v ≤ N^2 := calc
      _ ≤ (N*v)*v := mul_le_mul_of_nonneg_right hMN hv.le
      _ = N*v^2 := by ring
      _ ≤ N*N := mul_le_mul_of_nonneg_left (h₁.trans hN₁) hN₀.le
      _ = _ := by ring
    exact (le_of_eq (by ring : M*v^3 = (M*v)*v^2)).trans (mul_le_mul_of_nonneg_right h₂ hv2.le)
  have hf : squareOffset n*m ≤ 16/(M*v^3) := by
    calc
      _ ≤ (4/N)^2*(1/v^2) := by
        unfold squareOffset
        rw [hNe]
        exact mul_le_mul_of_nonneg_left hm' (sq_nonneg _)
      _ = 16/(N^2*v^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos hM hv3) hLower
  have hB₀ : 4*(2*(T+0)+squareOffset n*m) ≤ W/(M*v^3) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf) (by norm_num : 0 ≤ (4:ℝ))).trans_eq ?_
    unfold T W
    field_simp [hM.ne', hv.ne', hA.ne']
    ring
  have hMul :
      √(W/(M*v^3))*√(K*(v/M)) = (√W*√K)/(M*v) := by
    rw [← Real.sqrt_mul (div_nonneg hW (mul_pos hM hv3).le)]
    rw [show W/(M*v^3)*(K*(v/M)) = (W*K)/(M*v)^2 by field_simp [hM.ne',hv.ne']]
    rw [Real.sqrt_div (mul_nonneg hW hK),Real.sqrt_sq hMv.le,Real.sqrt_mul hW]
  have hRoot₀ : rankRoot D 4 2 (4*(2*(T+0)+squareOffset n*m)) G ≤ R*(√W*√K)/(M*v) := by
    refine (hRoot _).trans ?_
    calc
      _ ≤ R*√(W/(M*v^3))*√(K*(v/M)) := by gcongr
      _ = _ := by rw [mul_assoc,hMul]; ring
  have hSp : spinPrice n D.β ≤ (4+2*β₀^2)/N := by
    unfold spinPrice
    rw [hNe]
    exact div_le_div_of_nonneg_right (by linarith only [hβ]) hN₀.le
  have hSr : restorationFactor D.β ≤ restorationFactor β₀ := by unfold restorationFactor; linarith only [hβ]
  have hNon : 0 ≤ spinPrice n D.β := by unfold spinPrice; positivity
  have hSr₀ : 0 ≤ restorationFactor β₀ := by unfold restorationFactor; positivity
  have hRest : restorationFactor D.β*spinPrice n D.β*m ≤ S/(M*v) := by
    calc
      _ ≤ (restorationFactor β₀*((4+2*β₀^2)/N))*(1/v^2) :=
        mul_le_mul (mul_le_mul hSr hSp hNon hSr₀) hm' hm (by positivity)
      _ = S/(N*v^2) := by unfold S thermalRankRestoreConstant; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by unfold S thermalRankRestoreConstant restorationFactor; positivity)
        hMv (by simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hMN hv.le)
  constructor
  · unfold rankUnitError rankFourError thermalRankEConstant
    exact (add_le_add hRoot₀ hRest).trans_eq (by unfold R W K S; ring)
  · unfold rankUnitSlope thermalRankLConstant
    refine (div_le_div_of_nonneg_right (hRoot 8) hv.le).trans_eq ?_
    have hSqrt : √(K*(v/M))/v = √K*√(1/(M*v)) := by
      have he : (v/M)/(v^2) = 1/(M*v) := by field_simp [hM.ne', hv.ne']
      rw [Real.sqrt_mul hK, ← he,Real.sqrt_div (div_nonneg hv.le hM.le),Real.sqrt_sq hv.le]
      ring
    calc
      _ = (R*√8)*(√(K*(v/M))/v) := by ring
      _ = _ := by rw [hSqrt]; unfold K R; ring

end
end SKSharp.Thermal
