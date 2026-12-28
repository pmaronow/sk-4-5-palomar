module
public import SKUpper.Statements.II.RestartInnovationParts
public import FourPapersCommon.NonnegativeTimeTranslation

@[expose] public section
noncomputable section

open MeasureTheory Set Filter FourPapersCommon StochasticCalculus
open scoped NNReal ENNReal Topology

namespace SKUpper

theorem map_native_clock_crop {a b u r : Level} (hau : a ≤ u) (hur : u ≤ r) (hrb : r ≤ b) :
    (nonnegativeLebesgueMeasure.restrict
      (Ioc ((u : ℝ) - (a : ℝ)).toNNReal ((r : ℝ) - (a : ℝ)).toNNReal)).map
      (fun s : ℝ≥0 => projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (s : ℝ))) =
      (elapsedMeasure a b).restrict (Ioc u r) := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  let f : ℝ → ℝ := fun x => (a : ℝ) + x
  let g : ℝ≥0 → ℝ := ((↑) : ℝ≥0 → ℝ)
  let U := ((u : ℝ) - (a : ℝ)).toNNReal
  let R := ((r : ℝ) - (a : ℝ)).toNNReal
  have hp : Measurable p := continuous_projIcc.measurable
  have hf : Measurable f := measurable_const.add measurable_id
  have hg : Measurable g := NNReal.continuous_coe.measurable
  have hU : (U : ℝ) = (u : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hau)
  have hR : (R : ℝ) = (r : ℝ) - (a : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr (hau.trans hur))
  have hI : f ⁻¹' Ioc (u : ℝ) (r : ℝ) = Ioc (U : ℝ) (R : ℝ) := by
    ext w
    simp only [mem_preimage, mem_Ioc, f, hU, hR]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have htrans :
      ((volume : Measure ℝ).restrict (Ioc (U : ℝ) (R : ℝ))).map f =
        volume.restrict (Ioc (u : ℝ) (r : ℝ)) := by
    rw [← hI]
    exact ((MeasurableEquiv.addLeft (a : ℝ)).measurableEmbedding.restrict_map
      (volume : Measure ℝ) (Ioc (u : ℝ) (r : ℝ))).symm.trans
      (congrArg (fun Q : Measure ℝ => Q.restrict (Ioc (u : ℝ) (r : ℝ)))
        (measurePreserving_add_left (volume : Measure ℝ) (a : ℝ)).map_eq)
  have hcrop :
      (p ⁻¹' Ioc u r) ∩ Icc (a : ℝ) (b : ℝ) = Ioc (u : ℝ) (r : ℝ) := by
    ext w
    constructor
    · intro hw
      have hwb := hw.2
      have h01 : w ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hwb.1, hwb.2.trans b.property.2⟩
      have hmem := hw.1
      change (u : ℝ) < (p w : ℝ) ∧ (p w : ℝ) ≤ (r : ℝ) at hmem
      simpa only [p, projIcc_of_mem _ h01, mem_Ioc] using hmem
    · intro hw
      have hwb : w ∈ Icc (a : ℝ) (b : ℝ) :=
        ⟨(show (a : ℝ) ≤ (u : ℝ) from hau).trans hw.1.le, hw.2.trans hrb⟩
      have h01 : w ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hwb.1, hwb.2.trans b.property.2⟩
      refine ⟨?_, hwb⟩
      change (u : ℝ) < (p w : ℝ) ∧ (p w : ℝ) ≤ (r : ℝ)
      simpa only [p, projIcc_of_mem _ h01, mem_Ioc] using hw
  have hElapsed : (elapsedMeasure a b).restrict (Ioc u r) =
      (volume.restrict (Ioc (u : ℝ) (r : ℝ))).map p := by
    unfold elapsedMeasure
    change ((volume.restrict (Icc (a : ℝ) (b : ℝ))).map p).restrict (Ioc u r) = _
    rw [Measure.restrict_map_of_aemeasurable hp.aemeasurable measurableSet_Ioc,
      Measure.restrict_restrict (hp measurableSet_Ioc), hcrop]
  change ((nonnegativeLebesgueMeasure.restrict (Ioc U R)).map (p ∘ (f ∘ g))) = _
  rw [← Measure.map_map hp (hf.comp hg), ← Measure.map_map hf hg,
    map_nonnegativeLebesgue_restrict_Ioc_coe U R, htrans, hElapsed]

end SKUpper
