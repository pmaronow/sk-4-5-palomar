module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Topology.Instances.Rat

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000

theorem condExp_mul_sq_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (m : MeasurableSpace Ω) :
    ∀ᵐ ω ∂μ, (μ[(fun z => X z*Y z)|m] ω)^2 ≤
      μ[(fun z => (X z)^2)|m] ω * μ[(fun z => (Y z)^2)|m] ω := by
  let _ : MeasurableSpace Ω := m₀
  let A := fun ω => (X ω)^2
  let B := fun ω => X ω*Y ω
  let C := fun ω => (Y ω)^2
  have hA : Integrable A μ := hX.integrable_sq
  have hB : Integrable B μ := hX.integrable_mul hY
  have hC : Integrable C μ := hY.integrable_sq
  have ht (t : ℚ) : ∀ᵐ ω ∂μ,
      μ[A|m] ω*((t:ℝ)*(t:ℝ)) + (2*μ[B|m] ω)*(t:ℝ) + μ[C|m] ω ≥ 0 := by
    let s := (t:ℝ)*(t:ℝ)
    let u := 2*(t:ℝ)
    have hG : 0 ≤ᵐ[μ] (s • A + u • B + C) := .of_forall fun ω => by
      change 0 ≤ s*(X ω)^2 + u*(X ω*Y ω) + (Y ω)^2
      convert sq_nonneg ((t:ℝ)*X ω+Y ω) using 1
      unfold s u
      ring
    have hG₀ := condExp_nonneg (m:=m) hG
    have hG₁ := condExp_add ((hA.smul s).add (hB.smul u)) hC m
    have hG₂ := condExp_add (hA.smul s) (hB.smul u) m
    have hG₃ := condExp_smul (μ:=μ) s A m
    have hG₄ := condExp_smul (μ:=μ) u B m
    filter_upwards [hG₀,hG₁,hG₂,hG₃,hG₄] with ω h₀ h₁ h₂ h₃ h₄
    change 0 ≤ μ[(s • A + u • B) + C|m] ω at h₀
    rw [h₁] at h₀
    change 0 ≤ μ[s • A + u • B|m] ω + μ[C|m] ω at h₀
    rw [h₂] at h₀
    change 0 ≤ μ[s • A|m] ω + μ[u • B|m] ω + μ[C|m] ω at h₀
    rw [h₃,h₄] at h₀
    change 0 ≤ s*μ[A|m] ω + u*μ[B|m] ω + μ[C|m] ω at h₀
    convert h₀ using 1
    unfold s u
    ring
  filter_upwards [ae_all_iff.mpr ht] with ω hw
  have h (t : ℝ) : 0 ≤ μ[A|m] ω*(t*t) + (2*μ[B|m] ω)*t + μ[C|m] ω := by
    refine Rat.denseRange_cast.induction_on t ?_ hw
    apply isClosed_le continuous_const
    fun_prop
  have hd := discrim_le_zero h
  unfold discrim at hd
  change (μ[B|m] ω)^2 ≤ μ[A|m] ω * μ[C|m] ω
  nlinarith only [hd]

end
end SKSharp.Energy
