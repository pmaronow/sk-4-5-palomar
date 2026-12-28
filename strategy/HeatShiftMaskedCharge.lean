module
public import HeatShiftPanelFixed
public import HeatCubicPanelIntegrate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology ENNReal

namespace SKSharp.Heat.Placement
noncomputable section

variable {Z : Type} [MeasurableSpace Z]

omit [MeasurableSpace Z] in
theorem shiftNear_set (L : List ClockLevel) (σ : Times) (lo hi : Z→ClockLevel) :
    {z | shiftNear L σ (lo z) (hi z)}=⋃ q∈L.toFinset,{z | σ q∈Icc (lo z) (hi z)} := by
  ext z
  simp only [shiftNear,mem_ofPred_eq,mem_iUnion,List.mem_toFinset,exists_prop]

theorem shiftNear_mass (χ : Measure Z) [IsFiniteMeasure χ] (L : List ClockLevel) (σ : Times)
    (lo hi : Z→ClockLevel) {e : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (lo z) (hi z)}≤e) :
    χ.real {z | shiftNear L σ (lo z) (hi z)} ≤ e*L.length := by
  rw [shiftNear_set]
  let E (q : ClockLevel) := {z | σ q∈Icc (lo z) (hi z)}
  have he : 0≤e := measureReal_nonneg.trans (hOcc 0)
  have hTop : (∑ q∈L.toFinset,χ (E q))≠∞ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  have h := ENNReal.toReal_mono hTop (measure_biUnion_finset_le L.toFinset E (μ := χ))
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h
  refine h.trans ((Finset.sum_le_sum (g := fun _ => e) (fun q _ => hOcc (σ q))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (List.toFinset_card_le L)) he

end
end SKSharp.Heat.Placement
