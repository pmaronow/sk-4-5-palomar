module
public import HeatCubicEnergy
public import EnergyReplacementPrice

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem weighted_increment_cauchy {W H f g B : Ω → ℝ} (hW : MemLp W ⊤ P) (hW₀ : 0≤ᵐ[P] W)
    (hf : MemLp f ⊤ P) (hg : MemLp g ⊤ P) {A C : ℝ} (hA : 0≤A) (hC : 0≤C)
    (hH : ∀ᵐ ω ∂P, |H ω|≤A) (hB : ∀ᵐ ω ∂P, |B ω|≤C) :
    (∫ ω, |W ω*H ω*(f ω*g ω*B ω)| ∂P) ≤
      (A*C)*(Real.sqrt (∫ ω,W ω*(f ω)^2 ∂P)*Real.sqrt (∫ ω,W ω*(g ω)^2 ∂P)) := by
  let I (ω : Ω) := W ω*(f ω)^2
  let J (ω : Ω) := W ω*(g ω)^2
  let G (ω : Ω) := W ω*f ω*g ω
  have hI : Integrable I P := by
    simpa only [I,pow_two] using (hW.fun_mul (r := ⊤) (hf.fun_mul (r := ⊤) hf)).integrable le_top
  have hJ : Integrable J P := by
    simpa only [J,pow_two] using (hW.fun_mul (r := ⊤) (hg.fun_mul (r := ⊤) hg)).integrable le_top
  have hG : Integrable G P := ((hW.fun_mul (r := ⊤) hf).fun_mul (r := ⊤) hg).integrable le_top
  have hRoot := SKSharp.Energy.integral_abs_le_sqrt_mul (f := G) hI hJ
    (hW₀.mono fun _ h => mul_nonneg h (sq_nonneg _)) (hW₀.mono fun _ h => mul_nonneg h (sq_nonneg _)) ?_
  · refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hG.abs.const_mul (A*C)) ?_).trans ?_
    · filter_upwards [hH,hB] with ω hωH hωB
      rw [abs_mul,abs_mul,abs_mul,abs_mul]
      have h := mul_le_mul hωH hωB (abs_nonneg _) hA
      unfold G
      rw [abs_mul,abs_mul]
      exact (show |W ω| * |H ω| * (|f ω| * |g ω| * |B ω|)=(|H ω| * |B ω|)*(|W ω| * |f ω| * |g ω|) by ring).le.trans
        (mul_le_mul_of_nonneg_right h (by positivity))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hRoot (mul_nonneg hA hC)
  · filter_upwards [hW₀] with ω hω
    unfold G I J
    rw [abs_mul,abs_mul,abs_of_nonneg hω,Real.sqrt_mul hω,Real.sqrt_mul hω,
      Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
    calc
      _ = (Real.sqrt (W ω))^2*(|f ω| * |g ω|) := by rw [Real.sq_sqrt hω]; ring
      _ ≤ _ := by ring_nf; exact le_rfl

end
end SKSharp.Heat.Cubic
