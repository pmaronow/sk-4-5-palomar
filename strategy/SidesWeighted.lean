module
public import SidesRate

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

lemma covariance_trace (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hv : 0 < v)
    (hvq : v ≤ cdf D q) :
    V D q ≤ᵐ[law D] fun ω => (clockMass D.N D.β D.ρ*v^2)⁻¹ * traceRate D q ω := by
  have hM := Energy.clockMass_pos D ht
  filter_upwards [V_mul_cdf_sq_le D hN ht] with ω hω
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  have h := (le_div_iff₀ hM).mp
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hvq 2) (V_nonneg D q ω)).trans (hω q))
  exact (by linarith only [h])

lemma rate_bounded (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    MemLp (traceRate D q) ⊤ (law D) := by
  have hm := (traceRate_past D hN ht q).mono (pastLe hN ht q) le_rfl
  refine MemLp.of_bound hm.aestronglyMeasurable (rateBound D) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (traceRate_bounds D q ω).1]
  exact (traceRate_bounds D q ω).2

theorem weighted_trace (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hlr : l ≤ r)
    (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hp : ∀ᵐ z ∂χ, p z ∈ Icc l r) (hv : 0 < v)
    (hc : ∀ᵐ z ∂χ, v ≤ cdf D (p z))
    (hu : MomentBound (law D) 2 U B) (hn : 0 ≤ᵐ[law D] U)
    (hd : MomentBound (law D) 2 (disp D l r) C)
    (hf : ∀ᵐ z ∂χ, ∀ᵐ ω ∂law D, F z ω ∈ Icc (0:ℝ) (U ω)) :
    Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
      ((clockMass D.N D.β D.ρ*v^2)⁻¹ * (L*(B*(8*C)))) := by
  have hM := Energy.clockMass_pos D ht
  let c := (clockMass D.N D.β D.ρ*v^2)⁻¹
  refine ((rate_window hN ht hlr hm hp hu hn hd).scale
    (show 0 ≤ c by unfold c;positivity)).mono ?_
  filter_upwards [hf,hc] with z hF hcz
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (hF.mono fun ω hω => mul_nonneg hω.1 (V_nonneg D _ _))
    (((Delay.bounded_mul hu.bounded (rate_bounded hN ht (p z))).integrable le_top).const_mul c) ?_
  filter_upwards [hF,covariance_trace hN ht hv hcz] with ω hω hcω
  exact (mul_le_mul hω.2 hcω (V_nonneg D _ _) (hω.1.trans hω.2)).trans_eq (mul_left_comm _ _ _)

end
end SKSharp.Sides
