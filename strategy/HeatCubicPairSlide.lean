module
public import HeatCubicArmSquare

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {X Z : Type} [Fintype Z] (D : Trial)

def sideArmEnergy (T : CompactTree X) (F : Z → ForkChild D T → ℝ)
    (W : Z → Sample D → ℝ) (v : Level) : ℝ :=
  ∑ ζ,∫ ω,W ζ ω*compactArm D v T (fun z => (F ζ z)^2) ω ∂physicalLaw D

theorem movingArm_sum_energy (T : CompactTree X) (F : Z → ForkChild D T → ℝ)
    {u v : Level} (huv : u≤v) (hv : clockOrdered v (shapeOf T).1 (shapeOf T).2)
    (W : Z → Sample D → ℝ) (hW : ∀ ζ,StronglyMeasurable[brownianPast D u] (W ζ))
    (hWb : ∀ ζ,MemLp (W ζ) ⊤ (physicalLaw D)) (hW₀ : ∀ ζ,0 ≤ᵐ[physicalLaw D] W ζ)
    {a b s h : ℝ} (hab : a≤b) (hh : 0≤h) {χ : Measure ℝ} [IsFiniteMeasure χ]
    (hχ : χ≤volume.restrict (Ioc a b))
    (hSupport : ∀ᵐ x ∂χ, u≤level (x+s) ∧
      clockOrdered (level (x+s)) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf T).1 (shapeOf T).2) :
    Majorant χ (fun x => ∑ ζ,armEnergy D (W ζ) T (F ζ) (level (x+s)) (level (x+s+h)))
      (h*sideArmEnergy D T F W v) := by
  let E (ζ : Z) (x : ℝ) := armEnergy D (W ζ) T (F ζ) (level (x+s)) (level (x+s+h))
  have hi (ζ : Z) : Integrable (E ζ) χ :=
    movingArm_energy_integrable D T (F ζ) (W ζ) (hW ζ) (hWb ζ) (hW₀ ζ) hh hSupport
  refine ⟨fun x => ∑ ζ,E ζ x,integrable_finsetSum _ (fun ζ _ => hi ζ),?_,?_⟩
  · rw [integral_finsetSum _ (fun ζ _ => hi ζ)]
    unfold sideArmEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ζ _ =>
      movingArm_physical_energy D T (F ζ) huv hv (W ζ) (hW ζ) (hWb ζ) (hW₀ ζ) hab hh hχ hSupport
  · exact .of_forall fun x => ⟨Finset.sum_nonneg fun ζ _ => armEnergy_nonneg D (W ζ) (hW₀ ζ)
      T (F ζ) (level (x+s)) (level (x+s+h)),le_rfl⟩

theorem movingArm_pair_price (T U : CompactTree X) (F : Z → ForkChild D T → ℝ)
    (G : Z → ForkChild D U → ℝ) {u v : Level} (huv : u≤v)
    (hvT : clockOrdered v (shapeOf T).1 (shapeOf T).2) (hvU : clockOrdered v (shapeOf U).1 (shapeOf U).2)
    (W : Z → Sample D → ℝ) (hW : ∀ ζ,StronglyMeasurable[brownianPast D u] (W ζ))
    (hWb : ∀ ζ,MemLp (W ζ) ⊤ (physicalLaw D)) (hW₀ : ∀ ζ,0 ≤ᵐ[physicalLaw D] W ζ)
    {a b s h : ℝ} (hab : a≤b) (hh : 0≤h) {χ : Measure ℝ} [IsFiniteMeasure χ]
    (hχ : χ≤volume.restrict (Ioc a b))
    (hSupportT : ∀ᵐ x ∂χ, u≤level (x+s) ∧
      clockOrdered (level (x+s)) (shapeOf T).1 (shapeOf T).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf T).1 (shapeOf T).2)
    (hSupportU : ∀ᵐ x ∂χ, u≤level (x+s) ∧
      clockOrdered (level (x+s)) (shapeOf U).1 (shapeOf U).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf U).1 (shapeOf U).2)
    {C A B : ℝ} (hC : 0≤C) (hA : sideArmEnergy D T F W v≤A) (hB : sideArmEnergy D U G W v≤B)
    (R : ℝ → ℝ)
    (hR : ∀ᵐ x ∂χ, |R x|≤C*∑ ζ,
      Real.sqrt (armEnergy D (W ζ) T (F ζ) (level (x+s)) (level (x+s+h)))*
        Real.sqrt (armEnergy D (W ζ) U (G ζ) (level (x+s)) (level (x+s+h)))) :
    Majorant χ (fun x => |R x|) (C*h*(Real.sqrt A*Real.sqrt B)) := by
  let ET (x : ℝ) (ζ : Z) := armEnergy D (W ζ) T (F ζ) (level (x+s)) (level (x+s+h))
  let EU (x : ℝ) (ζ : Z) := armEnergy D (W ζ) U (G ζ) (level (x+s)) (level (x+s+h))
  have hT := (movingArm_sum_energy D T F huv hvT W hW hWb hW₀ hab hh hχ hSupportT).enlarge
    (mul_le_mul_of_nonneg_left hA hh)
  have hU := (movingArm_sum_energy D U G huv hvU W hW hWb hW₀ hab hh hχ hSupportU).enlarge
    (mul_le_mul_of_nonneg_left hB hh)
  have hp := (SKSharp.Energy.sqrtProduct_majorant hT hU).scale hC
  have hPrice := hp.mono (show (fun x => |R x|) ≤ᵐ[χ] (fun x => C*(Real.sqrt (∑ ζ,ET x ζ)*Real.sqrt (∑ ζ,EU x ζ))) by
    filter_upwards [hR] with x hx
    have H := Real.sum_sqrt_mul_sqrt_le (f := ET x) (g := EU x) Finset.univ
      (fun ζ => armEnergy_nonneg D (W ζ) (hW₀ ζ) T (F ζ) (level (x+s)) (level (x+s+h)))
      (fun ζ => armEnergy_nonneg D (W ζ) (hW₀ ζ) U (G ζ) (level (x+s)) (level (x+s+h)))
    exact hx.trans (mul_le_mul_of_nonneg_left H hC))
  refine hPrice.enlarge (le_of_eq ?_)
  rw [Real.sqrt_mul hh,Real.sqrt_mul hh]
  calc
    _ = C*(Real.sqrt h)^2*(Real.sqrt A*Real.sqrt B) := by ring
    _ = _ := by rw [Real.sq_sqrt hh]

end
end SKSharp.Heat.Cubic
