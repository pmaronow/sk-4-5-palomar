module
public import HeatChartRemainder
public import EnergyThermalWeight
public import EnergyPhysicalWeak
public import SidesProject

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Energy SKSharp.Moving SKSharp.Sides

variable (D : Trial)

set_option backward.isDefEq.respectTransparency false

theorem armTrace_old_eq (p : Level) (ω : Point D) : armTraceRead D p none none ω = V D p ω := by
  rw [armTraceRead_eq_trace,V_eq]
  unfold armCovariance
  simp only [sub_zero]
  rfl

theorem armLongitudinal_old_eq (p : Level) (ω : Point D) :
    armLongitudinalRead D p none ω = covarianceForm D p (x D p ω) ω := by
  rw [covarianceForm_mean_eq,armLongitudinalRead]
  unfold armCovariance meanComponent
  simp only [sub_zero,one_div]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem chartSquare_path (hN : 2≤D.N) (hρ : 0<D.ρ) (p q : Level) (H : PairSpin D → ℝ) :
    (∫ ω, rawSidePair D p q H ω*(2*(armTraceRead D p none none ω+armLongitudinalRead D p none ω)) ∂physicalLaw D) =
      ∫ ω, projectedSidePair D p q H ω*(2*(V D p ω+covarianceForm D p (x D p ω) ω)) ∂law D := by
  let K := (terminalKernel D p ×ₖ terminalKernel D p) ×ₖ (terminalKernel D p ×ₖ terminalKernel D p)
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let F (ω : Sample D) := rawSidePair D p q H ω*(∫ τ, (fourForkTest D τ)^2∂K ω)
  have hF : Measurable F := (rawSidePair_measurable D p q H).mul
    ((measurable_of_finite (fun τ => (fourForkTest D τ)^2)).stronglyMeasurable.integral_kernel (κ := K)).measurable
  calc
    _ = ∫ ω, F ω ∂physicalLaw D := integral_congr_ae ((fourForkSquare_conditional D hρ p).mono
      fun ω hω => congrArg (rawSidePair D p q H ω * ·) hω.symm)
    _ = ∫ ω, F ω ∂law D := (integral_measure_completion _ _ hF).symm
    _ = _ := by
      apply integral_congr_ae
      show ∀ᵐ ω : Sample D ∂physicalLaw D, _
      filter_upwards [rawSidePair_projected D hN hρ p q H,fourForkSquare_conditional D hρ p] with ω h₁ h₂
      unfold F
      rw [h₁,h₂,armTrace_old_eq,armLongitudinal_old_eq]

def localPower (q : Level) (w : ℝ) (m : ℕ) (τ : PairSpin D) : ℝ :=
  |(overlap D.N τ.1 τ.2-expectedSelfOverlap D q)/w|^m

theorem projectedSidePair_power (p q : Level) (w : ℝ) (m : ℕ) :
    Sides.projected D q w m (projectedSidePair D p q (localPower D q w m)) := by
  unfold projectedSidePair
  have h : pathPairRead D q (localPower D q w m) = sidePair D q w m := funext (pathPairRead_power D q w m)
  rw [h]
  by_cases hpq : p<q
  · simp only [ite_eq_left hpq]
    exact .inr ⟨p,.rfl⟩
  · simp only [ite_eq_right hpq]
    exact .inl .rfl

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y}

theorem chartSquare_majorant (hN : 2≤D.N) (hρ : 0<D.ρ) (p q : Y → Level) (H : Y → PairSpin D → ℝ)
    {A B : ℝ}
    (hW : ∀ᵐ z ∂χ, MemLp (projectedSidePair D (p z) (q z) (H z)) ⊤ (law D))
    (hV : Majorant χ (fun z => ∫ ω, projectedSidePair D (p z) (q z) (H z) ω * V D (p z) ω ∂law D) A)
    (hJ : Majorant χ (fun z => ∫ ω, projectedSidePair D (p z) (q z) (H z) ω *
      covarianceForm D (p z) (x D (p z) ω) ω ∂law D) B) :
    Majorant χ (fun z => ∫ ω, rawSidePair D (p z) (q z) (H z) ω *
      (2*(armTraceRead D (p z) none none ω+armLongitudinalRead D (p z) none ω)) ∂physicalLaw D) (2*(A+B)) := by
  let W (z : Y) := projectedSidePair D (p z) (q z) (H z)
  refine ((hV.add hJ).scale (by norm_num : (0:ℝ)≤2)).mono ?_
  filter_upwards [hW] with z hz
  rw [chartSquare_path D hN hρ]
  have hV' := (hz.fun_mul (V_memLp_top D hN hρ (p z))).integrable le_top
  have hJ' := (hz.fun_mul (covarianceForm_mean_memLp_top D hN hρ (p z))).integrable le_top
  change (∫ ω, W z ω * (2*(V D (p z) ω+covarianceForm D (p z) (x D (p z) ω) ω)) ∂law D) ≤
    2*((∫ ω, W z ω*V D (p z) ω ∂law D)+(∫ ω, W z ω*covarianceForm D (p z) (x D (p z) ω) ω ∂law D))
  simp_rw [show ∀ ω, W z ω * (2*(V D (p z) ω+covarianceForm D (p z) (x D (p z) ω) ω)) =
    2*(W z ω*V D (p z) ω+W z ω*covarianceForm D (p z) (x D (p z) ω) ω) by intro; ring]
  rw [integral_const_mul,integral_add hV' hJ']

end
end SKSharp.Heat.Spine
