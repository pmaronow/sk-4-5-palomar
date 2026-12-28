module
public import SKUpper.Route.Marked.ThirdNativeTerminalEnvelopeIntegral
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative
open private cube_nonneg from SKUpper.Route.Marked.ThirdNativeRankPrice

theorem signedEndpoint_sum {D : Trial} (tag : MarkedTest) (p q : Level) {P Q S : ℝ}
    (hp : |activeSplitCorner D tag p q [0,0,0] 1 true| ≤ P)
    (hm : |activeSplitCorner D tag p q [0,1,1] 1 true| ≤ Q)
    (hs : |quadraticRestorationSlope D tag p q 1 true| ≤ S) :
    |activeCubic D tag p q 1 true| ≤ P / 6 + Q / 2 + S := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hn : (0 : ℝ) < D.N := zero_lt_one.trans_le hN
  have hfactor : |activeRowPrefactor D tag| ≤ 1 := by
    cases tag with
    | oneOriginal => norm_num [activeRowPrefactor]
    | protectedPair =>
      rw [activeRowPrefactor, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN) hn.le), div_le_one₀ hn]
      linarith
  unfold activeCubic
  refine (abs_sub _ _).trans (add_le_add ((abs_mul ..).le.trans ?_) hs)
  refine (mul_le_of_le_one_left (abs_nonneg _) hfactor).trans ((abs_sub _ _).trans ?_)
  rw [abs_div,abs_div]
  rw [abs_of_pos (by norm_num : 0 < (6:ℝ)),abs_of_pos (by norm_num : 0 < (2:ℝ))]
  exact add_le_add (by linarith) (by linarith)

private theorem scale_mono {D : Trial} {v Δ a b : ℝ} (hΔ : 0 ≤ Δ) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    taylorThirdIndependentScaleV2 D Δ v a ≤ taylorThirdIndependentScaleV2 D Δ v b := by
  have L := logSize_ge_one D.N
  have M : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  unfold taylorThirdIndependentScaleV2
  apply div_le_div_of_nonneg_right _ M
  apply mul_le_mul_of_nonneg_right _ (add_nonneg zero_le_one (div_nonneg hΔ hv))
  apply mul_le_mul hab (Real.rpow_le_rpow_of_exponent_le L hab)
    (Real.rpow_nonneg (zero_le_one.trans L) _) (ha.trans hab)

theorem thirdNativeCells_of_integrated_price (root : CommonRootWidthStatement)
    (cubes : IntegratedCubeStatement) (fourths : IntegratedFourthFullStatement)
    (C : ℝ → ℝ) (_hC : ∀ β, 0 ≤ C β)
    (price : ∀ {D : Trial} {K : Constants D.β} {trial : TrialClass}
      (_dom : sourceTestDomain D K trial) {Δ v a : ℝ} (_budget : UniformBudgetOn D Δ v a)
      (_ha : 0 ≤ a) (tag : MarkedTest) (p q : Level) (_orig : activeOriginalDomain D tag p q)
      (_hp : v ≤ cdf D p) (_hq : v ≤ cdf D q),
      |activeCubic D tag p q 1 true| ≤ C D.β * taylorProtectedRate D tag *
        (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a)) :
    TaylorThirdNativeCellsV2Statement := by
  intro β w a hβ hw ha
  obtain ⟨A,hA,get⟩ := uniform_budget root cubes fourths β w a hβ hw ha
  let B := max A (C β)
  have hAB : A ≤ B := le_max_left _ _
  have hCB : C β ≤ B := le_max_right _ _
  refine ⟨B,hA.trans_le hAB,0,?_⟩
  intro D K trial hDb dom criterion tag j p q orig hbandP hbandQ Δ v rate
  have budget : UniformBudgetOn D Δ v A := get D K trial hDb dom criterion j
  have h := price dom budget hA.le tag p q orig hbandP.2.1 hbandQ.2.1
  rw [hDb] at h
  have hr : 0 ≤ rate := by
    cases tag
    · exact zero_le_one
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hΔ := (inv_nonneg.mpr (Nat.cast_nonneg D.N)).trans budget.width_lower
  have hs := scale_mono hΔ budget.band_pos.le hA.le hAB (D := D)
  have hbase : 0 ≤ cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v A :=
    add_nonneg (add_nonneg (cube_nonneg D p) (cube_nonneg D q)) (budget.scale_nonneg hA.le)
  refine ⟨activeCubic D tag p q 1 true,Fin.elim0,by simp,?_,fun i => Fin.elim0 i⟩
  change |activeCubic D tag p q 1 true| ≤ B * rate * (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v B)
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCB hr) (add_le_add le_rfl hs)
    hbase (mul_nonneg (hA.le.trans hAB) hr))

end SKUpper.Route.MarkedHeat.ThirdNative
