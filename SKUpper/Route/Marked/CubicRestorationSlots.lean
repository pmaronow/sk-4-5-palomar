module
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2

@[expose] public section
noncomputable section
open Set
namespace SKUpper.Route.MarkedHeat.CubicRestoration

theorem activeCubic_hasDerivWithinAt_of_slots (D : Trial) (tag : MarkedTest) (p q : Level)
    {t P M Q : ℝ}
    (pure : HasDerivWithinAt (fun x => activeSplitCorner D tag p q [0,0,0] x false) P (Icc 0 1) t)
    (mixed : HasDerivWithinAt (fun x => activeSplitCorner D tag p q [0,1,1] x false) M (Icc 0 1) t)
    (restored : HasDerivWithinAt (fun x => quadraticRestorationSlope D tag p q x false) Q (Icc 0 1) t) :
    HasDerivWithinAt (fun x => activeCubic D tag p q x false)
      (activeRowPrefactor D tag * (P / 6 - M / 2) - Q) (Icc 0 1) t := by
  exact (((pure.div_const 6).sub (mixed.div_const 2)).const_mul (activeRowPrefactor D tag)).sub restored

theorem activeCubic_derivWithin_bound_of_slots (D : Trial) (tag : MarkedTest) (p q : Level)
    {t P M Q B₁ B₂ B₃ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (pure : HasDerivWithinAt (fun x => activeSplitCorner D tag p q [0,0,0] x false) P (Icc 0 1) t)
    (mixed : HasDerivWithinAt (fun x => activeSplitCorner D tag p q [0,1,1] x false) M (Icc 0 1) t)
    (restored : HasDerivWithinAt (fun x => quadraticRestorationSlope D tag p q x false) Q (Icc 0 1) t)
    (hp : |P| ≤ B₁) (hm : |M| ≤ B₂) (hq : |Q| ≤ B₃) :
    |derivWithin (fun x => activeCubic D tag p q x false) (Icc 0 1) t| ≤ B₁ / 6 + B₂ / 2 + B₃ := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hPref : |activeRowPrefactor D tag| ≤ 1 := by
    cases tag with
    | oneOriginal => simp [activeRowPrefactor]
    | protectedPair =>
      have hN₀ : 0 < (D.N : ℝ) := zero_lt_one.trans_le hN
      rw [activeRowPrefactor, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN) hN₀.le), div_le_one₀ hN₀]
      linarith
  rw [(activeCubic_hasDerivWithinAt_of_slots D tag p q pure mixed restored).derivWithin
    (uniqueDiffOn_Icc_zero_one t ht)]
  refine (abs_sub _ _).trans (add_le_add ?_ hq)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hPref).trans ((abs_sub _ _).trans ?_)
  rw [abs_div, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  exact add_le_add (div_le_div_of_nonneg_right hp (by norm_num)) (div_le_div_of_nonneg_right hm (by norm_num))

end SKUpper.Route.MarkedHeat.CubicRestoration
