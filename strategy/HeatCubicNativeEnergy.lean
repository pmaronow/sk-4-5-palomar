module
public import HeatCubicForkChange

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {X : Type} (D : Trial)

theorem armTerminal_sq_le (T : CompactShape X) (q : clocks T)
    (F : Outcome (Configuration D.N) T → ℝ) (ω : VectorMarkedSample D.N) :
    (armTerminal D T q F ω)^2≤armTerminal D T q (fun z => F z^2) ω := by
  cases T with
  | leaf => exact le_rfl
  | fork P =>
    let _ := forestOutcomeSingleton (S := Configuration D.N) P
    let _ := trialForestKernel_markov D q.1 P q.2
    exact (Even.convexOn_pow (𝕜 := ℝ) (show Even (2:ℕ) from ⟨1, rfl⟩)).map_integral_le
      (by fun_prop) isClosed_univ (.of_forall fun _ => Set.mem_univ _)
        Integrable.of_finite Integrable.of_finite

theorem armTerminal_memLp (T : CompactShape X) (q : clocks T)
    (F : Outcome (Configuration D.N) T → ℝ) : MemLp (armTerminal D T q F) ⊤ (physicalLaw D) := by
  obtain ⟨C,hC⟩ := (finite_range (fun z => ‖F z‖)).bddAbove
  exact MemLp.of_bound (armTerminal_measurable D T q F).aestronglyMeasurable C
    (.of_forall (armTerminal_bound D T q F (fun z => hC (mem_range_self z))))

theorem armTerminal_weighted_sq_le (p : Level) (T : CompactShape X) (q : clocks T) (hq : clockOrdered p T q)
    (F : Outcome (Configuration D.N) T → ℝ) {W : Sample D → ℝ} (hW : StronglyMeasurable[brownianPast D p] W)
    (hWb : MemLp W ⊤ (physicalLaw D)) (hW₀ : 0 ≤ᵐ[physicalLaw D] W) :
    (∫ ω,W ω*(armTerminal D T q F ω)^2 ∂physicalLaw D)≤
      ∫ ω,W ω*armProjection D p T q (fun z => F z^2) ω ∂physicalLaw D := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let X := armTerminal D T q F
  let G := armTerminal D T q (fun z => F z^2)
  have hX : MemLp X ⊤ P := armTerminal_memLp D T q F
  have hG : MemLp G ⊤ P := armTerminal_memLp D T q (fun z => F z^2)
  have hX' : Integrable (fun ω => W ω*X ω^2) P := by
    simpa only [pow_two] using (hWb.fun_mul (r := ⊤) (hX.fun_mul (r := ⊤) hX)).integrable le_top
  have hG' : Integrable (fun ω => W ω*G ω) P := (hWb.fun_mul (r := ⊤) hG).integrable le_top
  have hm : brownianPast D p ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
  obtain ⟨C,hC⟩ := (finite_range (fun z : Outcome (Configuration D.N) T => ‖(F z)^2‖)).bddAbove
  have h := armProjection_condExp D p T q hq (fun z => F z^2) (fun z => hC (mem_range_self z))
  calc
    _ ≤ ∫ ω,W ω*G ω ∂P := integral_mono_ae hX' hG'
      (hW₀.mono fun ω hω => mul_le_mul_of_nonneg_left (armTerminal_sq_le D T q F ω) hω)
    _ = ∫ ω,W ω*P[G|brownianPast D p] ω ∂P :=
      (SKSharp.Energy.integrated_weighted_condExp hm (hG.integrable le_top) hW hG').symm
    _ = _ := integral_congr_ae (h.mono fun ω hω => congrArg (W ω*·) hω)

end
end SKSharp.Heat.Cubic
