module
public import KTransition

@[expose] public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace SKSharp.Scalar
noncomputable section

private theorem norm_moving_integral_sub_le (B : ℝ × ℝ → ℝ) (y : ℝ)
    (hB : ContinuousAt B (y,y))
    (hi : ∀ t a b : ℝ, IntervalIntegrable (fun u => B (t,u)) volume a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 y, ∀ a b : ℝ, uIcc a b ⊆ uIcc t y →
      ‖(∫ u in a..b, B (t,u))-(b-a)*B (y,y)‖ ≤ ε*‖b-a‖ := by
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hB ε hε
  filter_upwards [Metric.ball_mem_nhds y hδ] with t ht a b hab
  rw [←smul_eq_mul,←intervalIntegral.integral_const,
    ←intervalIntegral.integral_sub (hi t a b) intervalIntegrable_const]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have huty := hab ⟨hu.1.le,hu.2⟩
  have hdist : dist u y ≤ dist t y := by
    rw [Real.dist_eq,Real.dist_eq]
    rcases le_total t y with hl | hr
    · rw [uIcc_of_le hl] at huty
      rw [abs_of_nonpos (sub_nonpos.mpr huty.2),abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith only [huty.1]
    · rw [uIcc_of_ge hr] at huty
      rw [abs_of_nonneg (sub_nonneg.mpr huty.1),abs_of_nonneg (sub_nonneg.mpr hr)]
      linarith only [huty.2]
  have ht' : dist t y < δ := ht
  have htu : dist (t,u) (y,y) < δ := by
    rw [Prod.dist_eq]
    exact max_lt ht' (hdist.trans_lt ht')
  rw [←dist_eq_norm]
  exact (hnear htu).le

theorem hasDerivAt_moving_integral (B : ℝ × ℝ → ℝ) (y : ℝ)
    (hB : ContinuousAt B (y,y))
    (hi : ∀ t a b : ℝ, IntervalIntegrable (fun u => B (t,u)) volume a b) :
    HasDerivAt (fun t => ∫ u in t..y, B (t,u)) (-B (y,y)) y := by
  apply hasDerivAt_iff_isLittleO.mpr
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [norm_moving_integral_sub_le B y hB hi hε] with t ht
  have h := ht t y (subset_rfl : uIcc t y ⊆ uIcc t y)
  rw [intervalIntegral.integral_same,sub_zero,smul_eq_mul,
    show (t-y)*-B (y,y) = (y-t)*B (y,y) by ring,←norm_neg (t-y),neg_sub]
  exact h

theorem diagonal_one_sided {K B : ℝ × ℝ → ℝ} (hB : Continuous B)
    (hK : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → a ≤ b →
      K (a,b) - K (a,a) = ∫ t in a..b, B (a,t))
    (hsym : ∀ a b : ℝ, K (a,b) = K (b,a)) {y D : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (hD : HasDerivWithinAt (fun z => K (z,z)) D (Icc (0:ℝ) 1) y) :
    HasDerivWithinAt (fun z => K (z,y)) (D-B (y,y)) (Icc 0 y) y ∧
      HasDerivWithinAt (fun z => K (z,y)) (B (y,y)) (Icc y 1) y := by
  constructor
  · have hi (t a b : ℝ) : IntervalIntegrable (fun u => B (t,u)) volume a b :=
      (show Continuous (fun u => B (t,u)) from hB.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
    have hleft := (hD.mono (Icc_subset_Icc le_rfl hy.2)).add
      (hasDerivAt_moving_integral B y hB.continuousAt hi).hasDerivWithinAt
    simp only [←sub_eq_add_neg] at hleft
    refine hleft.congr (fun z hz => ?_) ?_
    · have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans hy.2⟩
      exact sub_eq_iff_eq_add'.mp (hK z y hz' hy hz.2)
    · simp
  · have hc : Continuous (fun t => B (y,t)) := hB.comp (continuous_const.prodMk continuous_id)
    have hright := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable y y)
      hc.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hd := (hright.const_add (K (y,y))).hasDerivWithinAt (s := Icc y 1)
    refine hd.congr (fun z hz => ?_) ?_
    · have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hy.1.trans hz.1,hz.2⟩
      rw [hsym z y,←hK y z hy hz' hz.1]
      ring
    · simp

end
end SKSharp.Scalar
