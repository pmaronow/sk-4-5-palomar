module
public import UpperMeshCDF
public import UpperTailTop

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerTruncation

theorem mesh_clock_mass {n : ℕ} (hn : 0 < n) {D : Trial} (hN : D.N = n) (hβ : 1 < D.β)
    (hρ : hardStart n ≤ D.ρ) (hsmall : 432*parameter n^151 ≤ 1) :
    let t := parameter n
    432/t^14 ≤ clockMass D.N D.β D.ρ * (t^19 * (t^4)^2) := by
  let t := parameter n
  have ht : 0 < t := parameter_pos hn
  have hpow : t^192 = radius n^3 := by
    rw [show (192:ℕ) = 64*3 by norm_num,pow_mul]
    exact congrArg (· ^ 3) (parameter_pow n)
  have hs : (n:ℝ) = (radius n^5)⁻¹ := by rw [radius_five,inv_inv]
  have hM : 1/t^192 ≤ clockMass D.N D.β D.ρ := by
    have hr := radius_pos hn
    have hb : 1 ≤ D.β^2 := one_le_pow₀ hβ.le
    unfold clockMass fieldSpeed
    rw [hN,hpow,hs]
    have he : 1/radius n^3 = (radius n^5)⁻¹*(1*(radius n)^2) := by field_simp
    rw [he]
    have hr' : (radius n)^2 ≤ D.ρ := hρ
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb hr' (by positivity) (sq_nonneg _)) (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ t^19*(t^4)^2))
  calc
    432/t^14 = (432*t^151)*(1/t^192*(t^19*(t^4)^2)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hsmall

theorem mesh_width {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 0 < n)
    (D : Trial) (hN : D.N = n) (hs : D.s = scheduledFloor n β)
    (hρ : 0 < D.ρ) {B : ℝ} (hB : 0 < B) (hW : pressureWidth D^2 / D.s ≤ B)
    (hsmall : B*parameter n^2 ≤ 1) :
    pressureBudget n/D.ρ + defect D ≤ parameter n^115 ∧ defect D ≤ parameter n^8 := by
  let t := parameter n
  have ht : 0 < t := parameter_pos hn
  have ht₁ : t ≤ 1 := parameter_le hn
  have hF : D.s ≤ t^48 := by
    rw [hs]
    exact (div_le_self (show 0 ≤ scheduledTilt n by unfold scheduledTilt; positivity) hβ.le).trans
      (TwoCopy.scheduledTilt_upper hn)
  have hw : pressureWidth D^2 ≤ (t^23)^2 := by
    refine ((div_le_iff₀ D.floorRange.1).mp hW).trans
      ((mul_le_mul_of_nonneg_left hF hB.le).trans ?_)
    rw [show (48:ℕ) = 2+(23*2) by decide,pow_add,← mul_assoc,pow_mul t 23 2]
    exact mul_le_of_le_one_left (by positivity) hsmall
  have hwp : pressureWidth D ≤ t^23 :=
    le_of_sq_le_sq hw (by positivity)
  have hp : 0 ≤ pressureBudget n/D.ρ :=
    div_nonneg (pow_nonneg (radius_pos hn).le _) hρ.le
  have hP : 0 ≤ pressureBudget n/D.ρ + defect D :=
    add_nonneg hp (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _)
  have hw' : pressureWidth D = (pressureBudget n/D.ρ+defect D)^(1/5:ℝ) := by
    unfold pressureWidth
    rw [hN]
  have he : pressureWidth D ^ 5 = pressureBudget n/D.ρ+defect D := by
    rw [hw',show (1/5:ℝ) = ((5:ℕ):ℝ)⁻¹ by norm_num,Real.rpow_inv_natCast_pow hP (by decide : (5:ℕ) ≠ 0)]
  have hf : pressureBudget n/D.ρ+defect D ≤ t^115 := by
    rw [← he,show (115:ℕ) = 23*5 by decide,pow_mul]
    exact pow_le_pow_left₀ (by rw [hw']; positivity) hwp _
  exact ⟨hf, ((le_add_of_nonneg_left hp).trans hf).trans (pow_le_pow_of_le_one ht.le ht₁ (by decide))⟩

end
end SKSharp.Path
