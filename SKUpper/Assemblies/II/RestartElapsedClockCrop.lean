module
public import SKUpper.Assemblies.II.RestartNativeClockRectangle

@[expose] public section
noncomputable section

open MeasureTheory Set Filter FourPapersCommon StochasticCalculus
open scoped NNReal ENNReal Topology

namespace SKUpper

theorem elapsedMeasure_restrict_Ioc_of_le {a q b : Level} (haq : a ≤ q) (hqb : q ≤ b) :
    (elapsedMeasure a b).restrict (Ioc q b) = elapsedMeasure q b := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hp : Measurable p := continuous_projIcc.measurable
  have he :
      (p ⁻¹' Ioc q b) ∩ Icc (a : ℝ) (b : ℝ) = Ioc (q : ℝ) (b : ℝ) := by
    ext r
    constructor
    · intro hr
      have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.2.1, hr.2.2.trans b.property.2⟩
      have hmem := hr.1
      change (q : ℝ) < (p r : ℝ) ∧ (p r : ℝ) ≤ (b : ℝ) at hmem
      simpa only [p, projIcc_of_mem _ h01, mem_Ioc] using hmem
    · intro hr
      have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨q.property.1.trans hr.1.le, hr.2.trans b.property.2⟩
      refine ⟨?_, ⟨(show (a : ℝ) ≤ (q : ℝ) from haq).trans hr.1.le, hr.2⟩⟩
      change (q : ℝ) < (p r : ℝ) ∧ (p r : ℝ) ≤ (b : ℝ)
      simpa only [p, projIcc_of_mem _ h01, mem_Ioc] using hr
  unfold elapsedMeasure
  change ((volume.restrict (Icc (a : ℝ) (b : ℝ))).map p).restrict (Ioc q b) = _
  rw [Measure.restrict_map_of_aemeasurable hp.aemeasurable measurableSet_Ioc,
    Measure.restrict_restrict (hp measurableSet_Ioc), he]
  have hres : volume.restrict (Ioc (q : ℝ) (b : ℝ)) =
      volume.restrict (Icc (q : ℝ) (b : ℝ)) := by
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hres]

end SKUpper
