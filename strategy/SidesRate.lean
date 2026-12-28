module
public import SidesTrace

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

lemma trace_integral (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hlr : l ≤ r)
    (hu : MomentBound (law D) 2 U B) (hd : MomentBound (law D) 2 (disp D l r) C) :
    (∫ x in Ioc (l:ℝ) r, ∫ ω, U ω * traceRate D (level x) ω ∂law D) ≤ B*(8*C) := by
  have h := (joint_rate hN ht (μ := volume.restrict (Ioc (l:ℝ) r)) hu.bounded).integrable le_top
  have hc := hu.mul (p := 1) (bracket_size hN ht hlr hd)
  have h' := hc.bound
  simp only [pow_one] at h'
  rw [integral_integral_swap h]
  simp_rw [integral_const_mul]
  have h₁ : (fun ω => ∫ x in Ioc (l:ℝ) r, traceRate D (level x) ω) = traceIntegral D l r := by
    funext ω
    rw [traceIntegral,intervalIntegral.integral_of_le (show (l:ℝ) ≤ r from hlr)]
    rfl
  rw [← h₁] at h'
  exact (le_abs_self _).trans ((abs_integral_le_integral_abs).trans h')

theorem rate_window (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hlr : l ≤ r)
    (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hp : ∀ᵐ z ∂χ, p z ∈ Icc l r)
    (hu : MomentBound (law D) 2 U B) (hn : 0 ≤ᵐ[law D] U)
    (hd : MomentBound (law D) 2 (disp D l r) C) :
    Majorant χ (fun z => ∫ ω, U ω * traceRate D (p z) ω ∂law D) (L*(B*(8*C))) := by
  let f (x : ℝ) := ∫ ω, U ω * traceRate D (level x) ω ∂law D
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
    ((joint_rate hN ht (μ := μ) hu.bounded).integrable le_top).integral_prod_left
  have hv (x : ℝ) : 0 ≤ f x := integral_nonneg_of_ae
    (hn.mono fun ω hω => mul_nonneg hω (traceRate_bounds D _ _).1)
  refine ⟨fun z => f (p z), (hi _).comp_aemeasurable hm.measurable,?_,?_⟩
  · rw [← integral_map hm.measurable (hi _).aestronglyMeasurable]
    refine (integral_mono_measure (window_density hm hp) (.of_forall hv)
      ((hi _).smul_measure ENNReal.ofReal_ne_top)).trans ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal hm.bound,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (trace_integral hN ht hlr hu hd) hm.bound
  filter_upwards with z
  refine ⟨hv _,?_⟩
  simp only [f,level_self,le_refl]

end
end SKSharp.Sides
