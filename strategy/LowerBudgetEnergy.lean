module
public import LowerNearCompact
public import LowerBudgetScale
public import EnergyCollect

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper Filter
open scoped ENNReal

namespace SKSharp.BudgetScale
noncomputable section

def compactEnergyCoefficient (v C : ℝ) : ℝ :=
  ((40*C/v+1)/v)*(22+345600*C/v^4)

theorem compactEnergyCoefficient_pos {v C : ℝ} (hv : 0 < v) (hC : 0 < C) :
    0 < compactEnergyCoefficient v C := by
  unfold compactEnergyCoefficient
  positivity

theorem globalEnergy_price {v C : ℝ} (hv : 0 < v) (hC : 0 < C) (n : ℕ) :
    Energy.globalEnergyPrice (v/(40*((n:ℝ)+2)*C)) v n ≤ compactEnergyCoefficient v C*((n:ℝ)+2)^5 := by
  let k := (n:ℝ)+2
  let η := v/(40*k*C)
  have hk : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk₀ := zero_lt_one.trans_le hk
  have hη : 0 < η := by unfold η; positivity
  have hA : 1/η+1 ≤ (40*C/v+1)*k := by
    have h : 1/η = (40*C/v)*k := by unfold η; field_simp
    rw [h,add_mul,one_mul]
    exact add_le_add le_rfl hk
  have hK₃ : k ≤ k^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hk (by decide : (1:ℕ) ≤ 3))
  have hB : 6+16*k+8640*k^2/(v^3*η) ≤ (22+345600*C/v^4)*k^3 := by
    have hr : 8640*k^2/(v^3*η) = (345600*C/v^4)*k^3 := by unfold η; field_simp; ring
    rw [hr]
    have h₁ : 1 ≤ k^3 := one_le_pow₀ hk
    nlinarith only [h₁,hK₃]
  change (1/η+1)*(k/v*(6+16*k+8640*k^2/(v^3*η))) ≤ _
  calc
    _ ≤ ((40*C/v+1)*k)*(k/v*((22+345600*C/v^4)*k^3)) :=
      mul_le_mul hA (mul_le_mul_of_nonneg_left hB (by positivity))
        (by positivity) (by positivity)
    _ = _ := by unfold compactEnergyCoefficient; ring

theorem compactCollect_innovation {T : Type*} [MeasurableSpace T] {D : Trial}
    (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (χ : Measure T) [IsFiniteMeasure χ]
    (t : T → Level) (ht : Measurable t) (a b : Level) (hab : a ≤ b)
    {v C L : ℝ} (hv : 0 < v) (hC : 0 < C) (hL : 0 ≤ L) (hCDF : v ≤ cdf D a)
    (hLength : χ.map (fun z => (t z:ℝ)) ≤ ENNReal.ofReal L • volume.restrict (Ioc (a:ℝ) (b:ℝ)))
    (hDensity : ∀ η : ℝ, 0 < η → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (D.profile.val : Measure Level).real (Energy.nearSupport η x y) ≤ C*((y:ℝ)-x+η))
    (p : ℕ) (hp : 2 ≤ p) :
    MomentBound (Path.law D) p (Path.collect χ t (Path.innovation D))
      ((L*compactEnergyCoefficient v C/clockMass D.N D.β D.ρ)*(p:ℝ)^5) := by
  let k := p-2
  have hk : k+2 = p := by dsimp [k]; omega
  have hc : (k:ℝ)+2 = p := by exact_mod_cast hk
  have hM := Energy.clockMass_pos D hρ
  have h := Energy.globalInnovation_density D hN hρ hv hC a b hab hCDF k hDensity
  have h' := Energy.collectInnovation_moment D χ t ht a b hab hL hLength h
  rw [hk] at h'
  refine h'.enlarge ?_
  have hs := globalEnergy_price hv hC k
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hM.le)) hL
  refine hle.trans_eq ?_
  change L*((clockMass D.N D.β D.ρ)⁻¹*(compactEnergyCoefficient v C*((k:ℝ)+2)^5)) = _
  rw [hc]
  ring

end
end SKSharp.BudgetScale
