module
public import SKTest

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 475000
set_option backward.isDefEq.respectTransparency false

theorem clockMass_pos (D : Trial) (hρ : 0 < D.ρ) : 0 < clockMass D.N D.β D.ρ :=
  mul_pos (Nat.cast_pos.mpr D.positiveSize) (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)

theorem elapsedClock_lower (D : Trial) (hρ : 0 < D.ρ) {v : ℝ} (hv : 0 ≤ v)
    (q u : Level) (hqu : q ≤ u) (hCDF : v ≤ cdf D q) :
    clockMass D.N D.β D.ρ*v^2*((u:ℝ)-q) ≤ elapsedClock D q u := by
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hl : (∫ _ in (q:ℝ)..(u:ℝ), v^2) ≤ ∫ r in (q:ℝ)..(u:ℝ), cdf D r ^ 2 := by
    apply intervalIntegral.integral_mono_on hqu intervalIntegrable_const hm.intervalIntegrable
    intro x hx
    exact pow_le_pow_left₀ hv (hCDF.trans (Paper.parisiCDF_monotone _ hx.1)) _
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  exact (le_of_eq (by ring : clockMass D.N D.β D.ρ*v^2*((u:ℝ)-q) =
    clockMass D.N D.β D.ρ*(((u:ℝ)-q)*v^2))).trans
    (mul_le_mul_of_nonneg_left hl (clockMass_pos D hρ).le)

theorem continuous_elapsedClock_right (D : Trial) (q : Level) : Continuous (elapsedClock D q) := by
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  exact continuous_const.mul ((intervalIntegral.continuous_primitive (fun _ _ => hm.intervalIntegrable) (q:ℝ)).comp continuous_subtype_val)

def tailClockIntegrand (D : Trial) (η : ℝ) (q u : Level) : ℝ :=
  if (q:ℝ)+η ≤ (u:ℝ) then Real.sqrt (clockMass D.N D.β D.ρ / elapsedClock D q u) else 0

def tailClock (D : Trial) (η : ℝ) (q : Level) : ℝ :=
  ∫ u : Level, tailClockIntegrand D η q u ∂(D.profile.val : Measure Level)

theorem tailClockIntegrand_meas (D : Trial) (η : ℝ) (q : Level) : Measurable (tailClockIntegrand D η q) :=
  Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe)
    ((measurable_const.div (continuous_elapsedClock_right D q).measurable).sqrt) measurable_const

theorem tailClockIntegrand_bounds (D : Trial) (hρ : 0 < D.ρ) {η v : ℝ}
    (hη : 0 < η) (hv : 0 < v) (q u : Level) (hq : v ≤ cdf D q) :
    tailClockIntegrand D η q u ∈ Icc (0:ℝ) (Real.sqrt (1/(v^2*η))) := by
  unfold tailClockIntegrand
  by_cases hut : (q:ℝ)+η ≤ (u:ℝ)
  · simp only [hut,ite_true]
    have hqu : q ≤ u := (le_add_of_nonneg_right hη.le).trans hut
    let M := clockMass D.N D.β D.ρ
    have hM := clockMass_pos D hρ
    have hA : M*v^2*η ≤ elapsedClock D q u :=
      (mul_le_mul_of_nonneg_left (by linarith only [hut]) (by positivity)).trans
        (elapsedClock_lower D hρ hv.le q u hqu hq)
    have hP : 0 < M*v^2*η := by positivity
    refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ?_⟩
    calc
      M/elapsedClock D q u ≤ M/(M*v^2*η) := div_le_div_of_nonneg_left hM.le hP hA
      _ = _ := by field_simp; exact div_self (show M ≠ 0 from hM.ne')
  · simp only [hut,ite_false]
    exact ⟨le_rfl,Real.sqrt_nonneg _⟩

theorem tailClockIntegrand_integrable (D : Trial) (hρ : 0 < D.ρ) {η : ℝ} (hη : 0 < η) (q : Level) :
    Integrable (tailClockIntegrand D η q) (D.profile.val : Measure Level) := by
  have hq : D.s ≤ cdf D q := parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q
  refine Integrable.of_bound (tailClockIntegrand_meas D η q).aestronglyMeasurable
    (Real.sqrt (1/(D.s^2*η))) (.of_forall fun u => ?_)
  have h := tailClockIntegrand_bounds D hρ hη D.floorRange.1 q u hq
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem tailClock_bound (D : Trial) (hρ : 0 < D.ρ) {η v : ℝ} (hη : 0 < η) (hv : 0 < v)
    (q : Level) (hq : v ≤ cdf D q) : tailClock D η q ≤ Real.sqrt (1/(v^2*η)) := by
  have h := integral_mono (tailClockIntegrand_integrable D hρ hη q) (integrable_const (Real.sqrt (1/(v^2*η))))
    (fun u => (tailClockIntegrand_bounds D hρ hη hv q u hq).2)
  simpa [tailClock] using h

end
end SKSharp.Energy
