module
public import HeatShiftArm
public import HeatCubicArmSum

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving SKSharp.Heat.Placement

variable {X Z Y : Type} [Fintype Z] [MeasurableSpace Y] (D : Trial)

theorem armEnergy_shift_sum (T : CompactTree X) (F : Z → ForkChild D T → ℝ)
    {u v : Level} (huv : u≤v) (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2)
    (W : Z → Sample D → ℝ) (hW : ∀ ζ,StronglyMeasurable[brownianPast D u] (W ζ))
    (hWb : ∀ ζ,MemLp (W ζ) ⊤ (physicalLaw D)) (hW₀ : ∀ ζ,0 ≤ᵐ[physicalLaw D] W ζ)
    (χ : Measure Y) [IsFiniteMeasure χ] (lo hi a b : Y→Level) (ha : Measurable a) (hb : Measurable b)
    {e : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (lo z) (hi z)}≤e)
    (hDom : ∀ᵐ z ∂χ,lo z≤a z ∧ a z≤b z ∧ b z≤hi z)
    (hSupport : ∀ᵐ x ∂χ, u≤a x ∧
      clockOrdered (a x) (shapeOf T).1 (shapeOf T).2 ∧ clockOrdered (b x) (shapeOf T).1 (shapeOf T).2) :
    Majorant χ (fun x => ∑ ζ,armEnergy D (W ζ) T (F ζ) (a x) (b x))
      (e*sideArmEnergy D T F W v) := by
  unfold sideArmEnergy
  rw [Finset.mul_sum]
  exact sum_majorant χ _ _ _ (fun ζ _ => armEnergy_shift D T (F ζ) huv hv (W ζ) (hW ζ)
    (hWb ζ) (hW₀ ζ) χ lo hi a b ha hb hOcc hDom hSupport)

set_option maxHeartbeats 1550000 in
theorem armEnergy_shift_pair (T U : CompactTree X) (F : Z → ForkChild D T → ℝ)
    (G : Z → ForkChild D U → ℝ) {u v : Level} (huv : u≤v)
    (hvT : clockOrdered v (shapeOf T).1 (shapeOf T).2) (hvU : clockOrdered v (shapeOf U).1 (shapeOf U).2)
    (W : Z → Sample D → ℝ) (hW : ∀ ζ,StronglyMeasurable[brownianPast D u] (W ζ))
    (hWb : ∀ ζ,MemLp (W ζ) ⊤ (physicalLaw D)) (hW₀ : ∀ ζ,0 ≤ᵐ[physicalLaw D] W ζ)
    (χ : Measure Y) [IsFiniteMeasure χ] (lo hi a b : Y→Level) (ha : Measurable a) (hb : Measurable b)
    {e : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (lo z) (hi z)}≤e)
    (hDom : ∀ᵐ z ∂χ,lo z≤a z ∧ a z≤b z ∧ b z≤hi z)
    (hSupportT : ∀ᵐ x ∂χ, u≤a x ∧
      clockOrdered (a x) (shapeOf T).1 (shapeOf T).2 ∧ clockOrdered (b x) (shapeOf T).1 (shapeOf T).2)
    (hSupportU : ∀ᵐ x ∂χ, u≤a x ∧
      clockOrdered (a x) (shapeOf U).1 (shapeOf U).2 ∧ clockOrdered (b x) (shapeOf U).1 (shapeOf U).2)
    {C A B : ℝ} (hC : 0≤C) (hA : sideArmEnergy D T F W v≤A) (hB : sideArmEnergy D U G W v≤B)
    (R : Y → ℝ)
    (hR : ∀ᵐ x ∂χ, |R x|≤C*∑ ζ,
      Real.sqrt (armEnergy D (W ζ) T (F ζ) (a x) (b x))*
        Real.sqrt (armEnergy D (W ζ) U (G ζ) (a x) (b x))) :
    Majorant χ (fun x => |R x|) (C*e*(Real.sqrt A*Real.sqrt B)) := by
  let ET (x : Y) (ζ : Z) := armEnergy D (W ζ) T (F ζ) (a x) (b x)
  let EU (x : Y) (ζ : Z) := armEnergy D (W ζ) U (G ζ) (a x) (b x)
  have he : 0≤e := measureReal_nonneg.trans (hOcc 0)
  have hT := (armEnergy_shift_sum D T F huv hvT W hW hWb hW₀ χ lo hi a b ha hb hOcc hDom hSupportT).enlarge
    (mul_le_mul_of_nonneg_left hA he)
  have hU := (armEnergy_shift_sum D U G huv hvU W hW hWb hW₀ χ lo hi a b ha hb hOcc hDom hSupportU).enlarge
    (mul_le_mul_of_nonneg_left hB he)
  have hp := (SKSharp.Energy.sqrtProduct_majorant hT hU).scale hC
  have hPrice := hp.mono (show (fun x => |R x|) ≤ᵐ[χ] (fun x => C*(Real.sqrt (∑ ζ,ET x ζ)*Real.sqrt (∑ ζ,EU x ζ))) by
    filter_upwards [hR] with x hx
    have H := Real.sum_sqrt_mul_sqrt_le (f := ET x) (g := EU x) Finset.univ
      (fun ζ => armEnergy_nonneg D (W ζ) (hW₀ ζ) T (F ζ) (a x) (b x))
      (fun ζ => armEnergy_nonneg D (W ζ) (hW₀ ζ) U (G ζ) (a x) (b x))
    exact hx.trans (mul_le_mul_of_nonneg_left H hC))
  refine hPrice.enlarge (le_of_eq ?_)
  rw [Real.sqrt_mul he,Real.sqrt_mul he]
  calc
    _ = C*(Real.sqrt e)^2*(Real.sqrt A*Real.sqrt B) := by ring
    _ = _ := by rw [Real.sq_sqrt he]

end
end SKSharp.Heat.Cubic
