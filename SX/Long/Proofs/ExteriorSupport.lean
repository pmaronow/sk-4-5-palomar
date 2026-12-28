module
public import SX.Long.Statements.ExteriorData
import all LowBands
import Batteries.Tactic.OpenPrivate

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKUpper
open scoped ENNReal
open private bandMass from LowBands

public theorem ExteriorSupport : SKSharp.Long.Exterior.SupportStatement := by
  intro d
  obtain ⟨S, Qp, W, Cv, j, hSrc, hQp, hHW, hCv, hj, hηS, hSub, hπ, hAOG⟩ := d.geo.generation
  have hρ : 0 < d.D.ρ := d.ht.1
  have hfree : IsFiniteMeasure (freeMeasure d.D) := freeMeasure_finite_reserve d.D
  have hle : d.π.map Prod.snd ≤ freeMeasure d.D :=
    hAOG.earlier.trans (d.geo.band.trans Measure.restrict_le_self)
  have hint : Integrable (replicaVariance d.D) (d.π.map Prod.snd) :=
    (replicaVariance_integrable d.D hρ).mono_measure hle
  have hvar : Integrable (fun z : Level × Level => replicaVariance d.D z.2) d.π := by
    exact (integrable_map_measure hint.aestronglyMeasurable measurable_snd.aemeasurable).1 hint
  have hvarInt : (∫ z, replicaVariance d.D z.2 ∂d.π) ≤ paddedDefect d.D := by
    have e : (∫ z, replicaVariance d.D z.2 ∂d.π)
        = ∫ q, replicaVariance d.D q ∂(d.π.map Prod.snd) :=
      (integral_map measurable_snd.aemeasurable hint.aestronglyMeasurable).symm
    have hm : (∫ q, replicaVariance d.D q ∂(d.π.map Prod.snd))
        ≤ ∫ q, replicaVariance d.D q ∂(freeMeasure d.D) :=
      integral_mono_measure hle (.of_forall (replicaVariance_nonneg d.D))
        (replicaVariance_integrable d.D hρ)
    have hd := replicaVariance_integral_le_defect d.D hρ
    unfold paddedDefect
    rw [e]
    linarith [sq_nonneg ((d.D.N:ℝ)⁻¹)]
  refine ⟨hAOG.finite, ?_, ?_, ?_, hAOG.earlier, ⟨hvar, hvarInt⟩, ?_⟩
  ·
    filter_upwards [hAOG.pair] with z hz
    obtain ⟨hlt, h1, h2, hH1, -, hO, hV, hC, hF, -⟩ := hz
    obtain ⟨⟨⟨hn1, hf1⟩, hp1⟩, -, -⟩ := hSub z.1 h1
    obtain ⟨⟨⟨hn2, hf2⟩, hp2⟩, -, -⟩ := hSub z.2 h2
    obtain ⟨hp1a, hp1b⟩ := hp1
    obtain ⟨hp2a, hp2b⟩ := hp2
    unfold SKSharp.Long.Exterior.Good SKSharp.Long.Exterior.strict
    exact ⟨⟨hp2a, hlt, hp1b⟩, hn1, hn2, hf1, hf2, hO, hV, hC, hF⟩
  ·
    have h1 : d.π univ ≤ d.η univ := by
      have := hAOG.earlier univ
      rwa [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at this
    have h2 : d.η univ ≤ ((freeMeasure d.D).restrict (cdfBand d.D d.i)) univ :=
      d.geo.band univ
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (h1.trans h2)
    exact h3.trans (bandMass d.D d.i)
  ·
    intro y
    exact hAOG.strip y
  ·
    refine ⟨replicaVariance_integrable d.D hρ, ?_⟩
    unfold paddedDefect
    linarith [replicaVariance_integral_le_defect d.D hρ, sq_nonneg ((d.D.N:ℝ)⁻¹)]

end SKSharp.Long.Proofs
