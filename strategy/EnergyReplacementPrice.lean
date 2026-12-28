module
public import EnergyArmIntegral
public import MovingNorm

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 640000

theorem sqrtProduct_majorant {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {F G : T → ℝ} {A B : ℝ} (hF : Moving.Majorant χ F A) (hG : Moving.Majorant χ G B) :
    Moving.Majorant χ (fun z => Real.sqrt (F z)*Real.sqrt (G z)) (Real.sqrt A*Real.sqrt B) := by
  obtain ⟨f,hf,ha,hfn⟩ := hF
  obtain ⟨g,hg,hb,hgn⟩ := hG
  have hf₀ : 0 ≤ᵐ[χ] f := hfn.mono fun _ h => h.1
  have hg₀ : 0 ≤ᵐ[χ] g := hgn.mono fun _ h => h.1
  let u := fun z => Real.sqrt (f z)
  let v := fun z => Real.sqrt (g z)
  have hu : MemLp u 2 χ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
      (hf.congr (hf₀.mono fun _ h => (Real.sq_sqrt h).symm))
  have hv : MemLp v 2 χ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
      (hg.congr (hg₀.mono fun _ h => (Real.sq_sqrt h).symm))
  refine ⟨fun z => u z*v z,hu.integrable_mul hv,?_,?_⟩
  · have h := integral_abs_le_sqrt_mul (f:=fun z => u z*v z) hf hg hf₀ hg₀
      (.of_forall fun z => by rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])
    have hI : (∫ z, u z*v z ∂χ) ≤ Real.sqrt (∫ z, f z ∂χ)*Real.sqrt (∫ z, g z ∂χ) := by
      simpa only [u,v,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using h
    exact hI.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · filter_upwards [hfn,hgn] with z hz₁ hz₂
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),mul_le_mul (Real.sqrt_le_sqrt hz₁.2)
      (Real.sqrt_le_sqrt hz₂.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)⟩

theorem rowProduct_majorant {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {χ : Measure T} (P : T → Measure Ω) {F G : T → Ω → ℝ} {A B : ℝ}
    (hFi : ∀ᵐ z ∂χ, Integrable (fun ω => (F z ω)^2) (P z))
    (hGi : ∀ᵐ z ∂χ, Integrable (fun ω => (G z ω)^2) (P z))
    (hF : Moving.Majorant χ (fun z => ∫ ω, (F z ω)^2 ∂P z) A)
    (hG : Moving.Majorant χ (fun z => ∫ ω, (G z ω)^2 ∂P z) B) :
    Moving.Majorant χ (fun z => |∫ ω, F z ω * G z ω ∂P z|) (Real.sqrt A*Real.sqrt B) := by
  refine (sqrtProduct_majorant hF hG).mono ?_
  filter_upwards [hFi,hGi] with z hzF hzG
  refine (abs_integral_le_integral_abs).trans (integral_abs_le_sqrt_mul hzF hzG
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω => ?_))
  rw [abs_mul,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]

theorem weightedRowProduct_majorant {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {χ : Measure T} {P : Measure Ω} [IsProbabilityMeasure P] {H F G : T → Ω → ℝ} {A B : ℝ}
    (hF : Moving.NormCost P χ H F A) (hG : Moving.NormCost P χ H G B) :
    Moving.Majorant χ (fun z => |∫ ω, H z ω * F z ω * G z ω ∂P|) (Real.sqrt A*Real.sqrt B) := by
  refine (sqrtProduct_majorant hF.cost hG.cost).mono ?_
  filter_upwards [hF.bounded,hG.bounded] with z hzF hzG
  have hFi := (hzF.1.fun_mul (Power.boundedPow hzF.2.2 2)).integrable le_top
  have hGi := (hzG.1.fun_mul (Power.boundedPow hzG.2.2 2)).integrable le_top
  have hFn : 0 ≤ᵐ[P] fun ω => H z ω * (F z ω)^2 := hzF.2.1.mono fun _ h => mul_nonneg h (sq_nonneg _)
  have hGn : 0 ≤ᵐ[P] fun ω => H z ω * (G z ω)^2 := hzG.2.1.mono fun _ h => mul_nonneg h (sq_nonneg _)
  refine abs_integral_le_integral_abs.trans (integral_abs_le_sqrt_mul hFi hGi hFn hGn ?_)
  filter_upwards [hzF.2.1] with ω hH
  rw [Real.sqrt_mul hH,Real.sqrt_mul hH,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    abs_mul,abs_mul,abs_of_nonneg hH]
  calc
    _ = (Real.sqrt (H z ω))^2 * |F z ω| * |G z ω| := by rw [Real.sq_sqrt hH]
    _ ≤ _ := le_of_eq (by ring)

end
end SKSharp.Energy
