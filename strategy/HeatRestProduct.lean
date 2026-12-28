module
public import WeakClock
public import HeatPairTrialMarginal
public import HeatL6FirstPrice

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape MarkedNames Cavity CompactRow

variable (D : Trial) {n : ℕ}

abbrev physicalRest (hN : D.N=n+1) (u : Configuration D.N) : Configuration n :=
  SKRow.restConfiguration (castConfiguration hN u)

def localRestPower (hN : D.N=n+1) (g w : ℝ) (m : ℕ) (σ : PairSpin D) : ℝ :=
  |(overlap n (physicalRest D hN σ.1) (physicalRest D hN σ.2)-g)/w|^m

theorem rest_pair_product_power (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D)
    {t q : Level} (ht : t∈freeSupport D) (hq : q∈freeSupport D) {w : ℝ} (hw : 0<w)
    (m : ℕ) (σ τ : PairSpin D) :
    let Q := ofTrial D hn hρ clock
    localRestPower D hN (Q.center t) w m σ *
      |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4 ≤
    ((2:ℝ)^m * (incidentVariance D)^4) *
      ((localPower D t w m σ+(2/((D.N:ℝ)*w))^m)*(localPower D q 1 4 τ+(2/(D.N:ℝ))^4)) := by
  let Q := ofTrial D hn hρ clock
  change _ * |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4 ≤ _
  have h₁ := trial_rest_weight D hn hN hρ clock t ht hw m σ.1 σ.2
  have h₂ := trial_rest_weight D hn hN hρ clock q hq (show (0:ℝ)<1 from zero_lt_one) 4 τ.1 τ.2
  have h₀ : |Q.pairCharge q (castConfiguration hN τ.1) (castConfiguration hN τ.2)|^4 ≤
      (incidentVariance D)^4*(localPower D q 1 4 τ+(2/(D.N:ℝ))^4) := by
    unfold pairCharge
    have hα : 0 ≤ incidentVariance D/2 := div_nonneg clock.2.1.le (by norm_num)
    rw [ofTrial_alpha D hn hN hρ clock,abs_mul,mul_pow,abs_of_nonneg hα]
    simp only [div_one,mul_one] at h₂
    unfold localPower
    have hle := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hα 4)
    exact hle.trans_eq (by ring)
  have hN₀ : 0≤(2:ℝ)^m*(localPower D t w m σ+(2/((D.N:ℝ)*w))^m) := by unfold localPower; positivity
  have h₃ := mul_le_mul h₁ h₀ (by positivity) hN₀
  exact h₃.trans_eq (by unfold localPower; ring)

end
end SKSharp.Heat.Spine
