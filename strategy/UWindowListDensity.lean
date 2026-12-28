module
public import UWindowPrepared
public import UWindowInnovation

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem fineMeasure_density {β ρ v : ℝ} {n : ℕ} {O D : Trial}
    (hn : 2 ≤ n) (hO : AtTimeSumNode n β ρ O) (hρ : hardStart n ≤ ρ)
    (hEarly : ρ/hardStart n ≤ (radius n)^(-(7/20:ℝ)))
    (hV : rankCut (ρ/hardStart n) ≤ v) (hW : rankWidth (radius n) (ρ/hardStart n) ≤ v)
    (hP : Penalized D (trialCenter O)) :
    fineMeasure O D v ≤ ENNReal.ofReal (fineDensity (ρ/hardStart n) v) • levelLength := by
  have hNO : 2 ≤ O.N := hO.1.symm ▸ hn
  have hρO : hardStart O.N ≤ O.ρ := by simpa only [hO.1,hO.2.2.1] using hρ
  have hEarly' : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)) := by
    simpa only [hO.1,hO.2.2.1] using hEarly
  have hCut : rankCut (O.ρ/hardStart O.N) ≤ v := by
    simpa only [hO.1,hO.2.2.1] using hV
  have hW' : rankWidth (radius O.N) (O.ρ/hardStart O.N) ≤ v := by
    simpa only [hO.1,hO.2.2.1] using hW
  simpa only [fineMeasure,fineDensity,hO.1,hO.2.2.1] using
    fineLineDensity_all O D hNO hρO hEarly' hCut hW' hP

theorem list_marginal {T : Type*} [MeasurableSpace T] {D O : Trial}
    {χ : Measure T} [IsFiniteMeasure χ] {f : T → Level} {a b : Level} {v U K : ℝ}
    (hf : Measurable f) (hχ : χ.real univ ≤ 1) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hD : fineMeasure O D v ≤ ENNReal.ofReal K • levelLength)
    (h : χ.map f ≤ ENNReal.ofReal U • fineMeasure O D v)
    (hs : ∀ᵐ z ∂χ, f z ∈ Icc a b) :
    χ.map f ≤ ENNReal.ofReal U • freeMeasure D ∧
    χ.map (fun z => (f z:ℝ)) ≤
      ENNReal.ofReal (U*K) • volume.restrict (Ioc (a:ℝ) (b:ℝ)) ∧
    Delay.Marginal χ (fun z => (f z:ℝ)) (U*K) := by
  have hFree := h.trans (smul_le_smul_left _ (fineMeasure_free O D v))
  have hNorm := h.trans (smul_le_smul_left _ hD)
  rw [smul_smul,← ENNReal.ofReal_mul hU] at hNorm
  have hL := length_dom_Ioc hf hNorm hs
  have hIoc : Ioc (a:ℝ) (b:ℝ) ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc a.prop.1 b.prop.2
  exact ⟨hFree,hL,⟨(measurable_subtype_coe.comp hf).aemeasurable,hχ,mul_nonneg hU hK,
    hL.trans (smul_le_smul_left _ (Measure.restrict_mono hIoc le_rfl))⟩⟩

end
end SKSharp.UpperFlank
