module
public import UShortClip
public import UShortShellScale
public import UPhysicalTailBins
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open private bandMass from LowBands
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c (intP mcq)

private theorem shell_telescopes (x h : ℝ) (n : ℕ) :
    (if h < |x| then x^2 else 0) =
      (∑ k ∈ Finset.range n, if h*(2:ℝ)^k < |x| ∧ |x| ≤ 2*(h*(2:ℝ)^k) then x^2 else 0) +
      (if h*(2:ℝ)^n < |x| then x^2 else 0) := by
  by_cases hh : 0 ≤ h
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [ih,Finset.sum_range_succ,add_assoc,
        show h*(2:ℝ)^(n+1) = 2*(h*2^n) by rw [pow_succ]; ring]
      have hu : h*(2:ℝ)^n ≤ 2*(h*(2:ℝ)^n) := by linarith only [mul_nonneg hh (by positivity : (0:ℝ) ≤ 2^n)]
      by_cases ha : h*(2:ℝ)^n < |x|
      · by_cases hb : |x| ≤ 2*(h*(2:ℝ)^n)
        · simp [ha,hb,not_lt_of_ge hb]
        · simp [ha,hb,lt_of_not_ge hb]
      · have hb : ¬2*(h*(2:ℝ)^n) < |x| := not_lt_of_ge ((le_of_not_gt ha).trans hu)
        simp [ha,hb]
  · have hneg : h < 0 := lt_of_not_ge hh
    have hL (k : ℕ) : h*(2:ℝ)^k < |x| := (mul_neg_of_neg_of_pos hneg (by positivity)).trans_le (abs_nonneg _)
    have hR (k : ℕ) : ¬|x| ≤ 2*(h*(2:ℝ)^k) := by
      exact not_le_of_gt ((mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hneg (by positivity))).trans_le (abs_nonneg _))
    simp [hneg.trans_le (abs_nonneg x),hL,hR]

private theorem shell_tail_at (D : Trial) {h v : ℝ} (hv : 0 < v) {n : ℕ}
    (hEnd : v ≤ h*(2:ℝ)^n) (q : Level) :
    clipTailAt D (2*h) q ≤ (∑ k ∈ Finset.range n, physicalSquareShellAt D (h*(2:ℝ)^k) q) +
      momentPower D q .self 4/v^2 := by
  let P := physicalLaw D
  let B := centeredSelf D q
  let f (u : ℝ) (z : Sample D) := if u < |B z| then B z^2 else 0
  let g (k : ℕ) (z : Sample D) := if h*(2:ℝ)^k < |B z| ∧ |B z| ≤ 2*(h*(2:ℝ)^k) then B z^2 else 0
  have hm : Measurable B := mcq D q
  have hBound (z : Sample D) : |B z| ≤ 1 := actualCenteredSelf_abs_le D q z
  have hSq (z : Sample D) : |B z^2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hBound z)
  have hF (u : ℝ) : Integrable (f u) P := intP D
    ((hm.pow_const 2).ite (measurableSet_lt measurable_const hm.abs) measurable_const) 1
    (fun z => by unfold f; split_ifs; exacts [hSq z,by norm_num])
  have hG (k : ℕ) : Integrable (g k) P := intP D
    ((hm.pow_const 2).ite ((measurableSet_lt measurable_const hm.abs).inter
      (measurableSet_le hm.abs measurable_const)) measurable_const) 1
    (fun z => by unfold g; split_ifs; exacts [hSq z,by norm_num])
  have hPow : Integrable (fun z => |B z|^4/v^2) P := intP D
    ((hm.abs.pow_const 4).div_const _) (1/v^2) fun z => by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (hBound z)) (sq_nonneg v)
  have hLast : (∫ z, f (h*2^n) z ∂P) ≤ momentPower D q .self 4/v^2 := by
    change _ ≤ (∫ z, |B z|^4 ∂P)/v^2
    rw [← integral_div]
    apply integral_mono (hF _) hPow
    intro z
    unfold f
    split_ifs with hz
    · have hs : v^2 ≤ |B z|^2 := pow_le_pow_left₀ hv.le (hEnd.trans hz.le) 2
      apply (le_div_iff₀ (sq_pos_of_pos hv)).mpr
      rw [← sq_abs (B z)]
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by ring)
    · positivity
  have hEq : clipTailAt D (2*h) q = ∫ z, f h z ∂P := by
    unfold clipTailAt f
    rw [show (2*h)/2=h by ring]
  rw [hEq]
  simp_rw [show ∀ z, f h z = (∑ k ∈ Finset.range n, g k z)+f (h*2^n) z from
    fun z => shell_telescopes (B z) h n]
  rw [integral_add (integrable_finsetSum _ (fun k _ => hG k)) (hF _),integral_finsetSum _ (fun k _ => hG k)]
  exact add_le_add_right hLast _

set_option maxHeartbeats 1700000 in
theorem short_clip_tail_price (D : Trial) (hTrial : MomentTrial D)
    (η : Measure Level) (i : ℕ) (hη : η ≤ (freeMeasure D).restrict (cdfBand D i))
    {r A C F : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (hβ : 1 ≤ D.β) (hC : 1 ≤ C)
    (hMassClock : clockMass D.N D.β D.ρ = D.β^2*A/r^3)
    (hV : bandValue D.s i ≤ 1)
    (hRange : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ C*bandValue D.s i)
    (hFourth : (∫ q, momentPower D q .self 4 ∂η) ≤ F) :
    (∫ q, clipTailAt D (rankWidth r A) q ∂η) ≤
      clippedTailBase D.β C/(1-clippedTailRatio)*r^2*A^(-(1003/1000:ℝ)) + F/(bandValue D.s i)^2 := by
  let v := bandValue D.s i
  let H := rankWidth r A
  let h := H/2
  let n := ⌈Real.logb 2 (v/h)⌉₊
  let b := clippedTailRatio
  have hA₀ := zero_lt_one.trans_le hA
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hh := half_pos hH
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hEnd : v ≤ h*(2:ℝ)^n := by
    apply (div_le_iff₀ hh).mp ?_ |>.trans_eq (mul_comm _ _)
    rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) (div_pos hv hh)]
    exact Nat.le_ceil _
  have hSize (k : ℕ) (hk : k < n) : h*(2:ℝ)^k ≤ v := by
    have h := Nat.lt_ceil.mp hk
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hv hh),Real.rpow_natCast] at h
    exact (mul_comm _ _).le.trans ((lt_div_iff₀ hh).mp h).le
  have hFree : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hFin : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) (hη.trans Measure.restrict_le_self)
  have hηM : η.real univ ≤ 2*v := (ENNReal.toReal_mono (measure_ne_top _ _) (hη univ)).trans (bandMass D i)
  let u (k : ℕ) := h*(2:ℝ)^k
  let f (k : ℕ) := physicalSquareShellAt D (u k)
  have hU (k : ℕ) : 0 < u k := by unfold u; positivity
  have hI (k : ℕ) : Integrable (f k) η := by
    refine Integrable.of_bound (physicalSquareShellAt_measurable D (u k)).aestronglyMeasurable (8*(u k)^2)
      (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (physicalSquareShellAt_bounds D _ (hU k).le q).1]
    exact (physicalSquareShellAt_bounds D _ (hU k).le q).2
  have hFI : Integrable (fun q => momentPower D q .self 4) η := by
    let f₄ (z : Level × Sample D) := |centeredSelf D z.1 z.2|^4
    have hf₄ : Measurable f₄ := (actualCenteredSelf_joint D).abs.pow_const 4
    let _ := SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
    refine Integrable.of_bound (hf₄.stronglyMeasurable.integral_prod_right (ν := physicalLaw D)).aestronglyMeasurable
      1 (.of_forall fun q => ?_)
    change ‖∫ z, |centeredSelf D q z|^4 ∂physicalLaw D‖ ≤ 1
    have hhf := norm_integral_le_of_norm_le_const (μ := physicalLaw D)
      (f:=fun z => |centeredSelf D q z|^4) (C:=1) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |centeredSelf D q z|^4)]
      exact pow_le_one₀ (abs_nonneg _) (actualCenteredSelf_abs_le D q z))
    simpa only [probReal_univ,one_mul] using hhf
  have hAt (q : Level) : clipTailAt D H q ≤ (∑ k ∈ Finset.range n, f k q)+momentPower D q .self 4/v^2 := by
    exact (show H = 2*h by unfold h; ring) ▸ shell_tail_at D hv hEnd q
  have hShellPrice (k : ℕ) (hk : k ∈ Finset.range n) :
      (∫ q, f k q ∂η) ≤ clippedTailBase D.β C*r^2*A^(-(1003/1000:ℝ))*b^k := by
    have hprice := physicalSquareShell_on_range D hTrial i η hη (hU k)
      (show 0 ≤ C*v from mul_nonneg (zero_le_one.trans hC) hv.le) hRange
    dsimp only at hprice
    have hM : clockMass D.N D.β D.ρ * bandValue D.s i = D.β^2*A*v/r^3 := by
      rw [hMassClock,show bandValue D.s i = v from rfl]; ring
    rw [hM] at hprice
    have hS := short_shell_scale hr hA hv hV hβ hC measureReal_nonneg hηM k (hSize k (Finset.mem_range.mp hk))
    exact hprice.trans hS
  have hB := clippedTailRatio_range
  have hGeo : (∑ k ∈ Finset.range n, b^k) ≤ (1-b)⁻¹ := by
    rw [geom_sum_eq hB.2.ne,← one_div]
    have h : b^n ≤ 1 := pow_le_one₀ hB.1 hB.2.le
    have hEq : (b^n-1)/(b-1) = (1-b^n)/(1-b) := by
      rw [show b^n-1 = -(1-b^n) by ring,show b-1 = -(1-b) by ring,neg_div_neg_eq]
    rw [hEq]
    exact div_le_div_of_nonneg_right (by nlinarith only [pow_nonneg hB.1 n]) (sub_nonneg.mpr hB.2.le)
  calc
    _ ≤ ∫ q, (∑ k ∈ Finset.range n, f k q)+momentPower D q .self 4/v^2 ∂η :=
      integral_mono (clipTailAt_integrable D H η) ((integrable_finsetSum _ (fun k _ => hI k)).add (hFI.div_const _)) hAt
    _ = (∑ k ∈ Finset.range n, ∫ q, f k q ∂η)+((∫ q, momentPower D q .self 4 ∂η)/v^2) := by
      rw [integral_add (integrable_finsetSum _ (fun k _ => hI k)) (hFI.div_const _),integral_finsetSum _ (fun k _ => hI k),integral_div]
    _ ≤ (clippedTailBase D.β C*r^2*A^(-(1003/1000:ℝ)))*(1-b)⁻¹ + F/v^2 := by
      refine add_le_add ?_ (div_le_div_of_nonneg_right hFourth (sq_nonneg _))
      refine (Finset.sum_le_sum hShellPrice).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hGeo (by unfold clippedTailBase; positivity [zero_le_one.trans hC])
    _ = _ := by unfold b; ring

end
end SKSharp.UpperFlank
