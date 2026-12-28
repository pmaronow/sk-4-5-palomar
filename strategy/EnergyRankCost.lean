module
public import EnergyArmIntegral
public import EnergyForkClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

theorem integral_sqrt_le_sqrt_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f) :
    (∫ ω, Real.sqrt (f ω) ∂μ) ≤ Real.sqrt (∫ ω, f ω ∂μ)*Real.sqrt (μ.real univ) := by
  have h := integral_abs_le_sqrt_mul (f:=fun ω => Real.sqrt (f ω)) hf (integrable_const (1:ℝ)) h₀
    (.of_forall fun _ => zero_le_one) (.of_forall fun ω => by simp [abs_of_nonneg (Real.sqrt_nonneg (f ω))])
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _),integral_const,smul_eq_mul,mul_one] using h

theorem integrable_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f) :
    Integrable (fun ω => Real.sqrt (f ω)) μ := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
    (hf.congr (h₀.mono fun _ h => (Real.sq_sqrt h).symm)) |>.integrable (by norm_num)

theorem sqrtCost_of_cover {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (h₀ : 0 ≤ᵐ[μ] f)
    (s : Finset ι) (E : ι → Set Ω) (hmeas : ∀ i ∈ s, MeasurableSet (E i))
    (hcover : ∀ᵐ ω ∂μ, ∃ i ∈ s, ω ∈ E i) (a : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i ∈ s, 0 < a i) (hMass : ∀ i ∈ s, μ.real (E i) ≤ a i)
    (hCost : ∀ i ∈ s, (∫ ω in E i, f ω ∂μ) ≤ B/a i) :
    (∫ ω, Real.sqrt (f ω) ∂μ) ≤ (s.card:ℝ)*Real.sqrt B := by
  let g := fun ω => Real.sqrt (f ω)
  let G := fun i => (E i).indicator g
  have hG (i : ι) (hi : i ∈ s) : Integrable (G i) μ := (integrable_sqrt hf h₀).indicator (hmeas i hi)
  have hN (i : ι) (ω : Ω) : 0 ≤ G i ω := indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  have hle : g ≤ᵐ[μ] fun ω => ∑ i ∈ s, G i ω := by
    filter_upwards [hcover] with ω hw
    obtain ⟨i,hi,hEi⟩ := hw
    exact (show g ω = G i ω by simp only [G,indicator_of_mem hEi]).le.trans
      (Finset.single_le_sum (fun j _ => hN j ω) hi)
  calc
    _ ≤ ∫ ω, ∑ i ∈ s, G i ω ∂μ := integral_mono_ae (integrable_sqrt hf h₀) (integrable_finsetSum _ hG) hle
    _ = ∑ i ∈ s, ∫ ω in E i, g ω ∂μ := by
      rw [integral_finsetSum s hG]
      exact Finset.sum_congr rfl fun i hi => integral_indicator (hmeas i hi)
    _ ≤ ∑ _i ∈ s, Real.sqrt B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h0' := ae_restrict_of_ae (s:=E i) h₀
      have h := integral_sqrt_le_sqrt_mass (μ:=μ.restrict (E i)) hf.integrableOn h0'
      simp only [Measure.real,Measure.restrict_apply_univ] at h
      refine h.trans ((mul_le_mul (Real.sqrt_le_sqrt (hCost i hi)) (Real.sqrt_le_sqrt (hMass i hi))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [← Real.sqrt_mul (div_nonneg hB (ha i hi).le),div_mul_cancel₀ _ (ha i hi).ne']
    _ = _ := by simp

theorem integrated_earlyFork_clock_cost {χ : Measure Level} [IsFiniteMeasure χ]
    (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p : Level} (hp : 0 < (p:ℝ))
    {v : ℝ} (hv : 0 < v) (hCDF : v ≤ cdf D ((p:ℝ)/2))
    (hq : ∀ᵐ q : Level ∂χ, (q:ℝ) ≤ (p:ℝ)/2) :
    (∫ q, Real.sqrt (∫ z, (forkPredictionError D p z)^2 ∂momentForkLaw D q p) ∂χ) ≤
      χ.real univ * Real.sqrt (8640/(clockMass D.N D.β D.ρ*v^2*(p:ℝ))) := by
  let C := Real.sqrt (8640/(clockMass D.N D.β D.ρ*v^2*(p:ℝ)))
  calc
    _ ≤ ∫ _ : Level, C ∂χ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => Real.sqrt_nonneg _) (integrable_const _) ?_
      filter_upwards [hq] with q hq'
      exact Real.sqrt_le_sqrt (forkPredictionError_sq_le_midpoint D hN hρ hp hq' hv hCDF)
    _ = _ := by rw [integral_const,smul_eq_mul]

end
end SKSharp.Energy
