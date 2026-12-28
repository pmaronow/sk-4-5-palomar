module
public import SidesUpper

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

open UpperFlank

lemma upper_factor {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hW : 0 < W) (hW' : W ≤ 1)
    (hA : 1 ≤ A) (hv : A^(-(501/500:ℝ)) ≤ v) (hv' : v ≤ 1) :
    K*(1+v/W) * ((M*v^2)⁻¹ * (fineDensity A v*(B*(8*(C*W))))) ≤
      (64*K*B*C) * A^6 / M := by
  have ha := zero_lt_one.trans_le hA
  have hp := (Real.rpow_pos_of_pos ha _).trans_le hv
  have h₀ : (v^2)⁻¹ ≤ (A^2)^2 := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.rpow_neg ha.le] at hv
    apply (inv_anti₀ (by positivity) hv).trans
    rw [inv_inv, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h₁ : fineDensity A v ≤ 4*A^2 := by
    apply (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr hv')).trans
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h₂ : (1+v/W)*W ≤ 2 := by
    rw [add_mul,div_mul_cancel₀ _ hW.ne',one_mul]
    linarith
  calc
    _ = (8*K*B*C/M) * (((1+v/W)*W)*((v^2)⁻¹*fineDensity A v)) := by
          rw [mul_inv]
          ring
    _ ≤ (8*K*B*C/M) * (2*((A^2)^2*(4*A^2))) := by
          have hh : 0 ≤ fineDensity A v := by unfold fineDensity; positivity
          gcongr
    _ = _ := by ring

end
end SKSharp.Sides
