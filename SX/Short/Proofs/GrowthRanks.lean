module
public import SX.Short.Statements.GrowthBase
import all LowBands
import Batteries.Tactic.OpenPrivate

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank
open private bandMass from LowBands

private theorem real_le_of_map_le {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {q : T → Level} {ζ : Measure Level} [IsFiniteMeasure ζ] (hq : Measurable q)
    (h : χ.map q ≤ ζ) : χ.real univ ≤ ζ.real univ := by
  have h1 : χ univ ≤ ζ univ := by
    have h2 := h univ
    rwa [Measure.map_apply hq MeasurableSet.univ, preimage_univ] at h2
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ζ univ) h1

private theorem real_mono_of_le {ζ ν : Measure Level} [IsFiniteMeasure ν] (h : ζ ≤ ν) :
    ζ.real univ ≤ ν.real univ := by
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top ν univ) (h univ)

public theorem GrowthRanks : SKSharp.GrowthRanksStatement := by
  unfold SKSharp.GrowthRanksStatement SKSharp.GrowthNext
  intro p j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun N => fun R hR => ?_
  rcases hR with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcont⟩
  have hCDF : Continuous (fun q : Level => cdf R.D q) :=
    hcont.comp_continuous continuous_subtype_val fun q => q.2
  obtain ⟨-, -, -, hTrim, -, hHard, -, -⟩ := R.geom
  have _hζfin : IsFiniteMeasure R.ζ := R.ζfin
  have _hfree : IsFiniteMeasure (freeMeasure R.D) := freeMeasure_finite_reserve R.D
  have hνfree : R.ν ≤ freeMeasure R.D :=
    (baseBand_le R.O R.D p.top R.A R.i).1.trans (fineMeasure_free _ _ _)
  have hζS : R.ζ ≤ (freeMeasure R.D).restrict (hardNear R.D R.i p.K.far ∩ physicalInterior) :=
    R.sub.trans hHard
  have hζfree : R.ζ ≤ freeMeasure R.D := hζS.trans Measure.restrict_le_self
  have hsub : hardNear R.D R.i p.K.far ∩ physicalInterior ⊆ cdfBand R.D R.i :=
    fun y hy => hy.1.1
  have hζband : R.ζ ≤ (freeMeasure R.D).restrict (cdfBand R.D R.i) :=
    hζS.trans (Measure.restrict_mono hsub le_rfl)

  have hPc : MeasurableSet {y : Level | y ∉ pinCarrier R.D R.v} :=
    (pinCarrier_measurable R.D R.v).compl
  have hnull : freeMeasure R.D
      ((pinCarrier R.D R.v)ᶜ ∩ (hardNear R.D R.i p.K.far ∩ physicalInterior)) = 0 := by
    refine measure_mono_null ?_ (Measure.measure_compl_support (μ := freeMeasure R.D))
    rintro y ⟨hnot, hy1, hy2⟩ hsup
    exact hnot (Set.mem_inter hsup (Set.mem_inter hy2 hy1.1.2.1))
  have hpin : ∀ᵐ y ∂(freeMeasure R.D).restrict (hardNear R.D R.i p.K.far ∩ physicalInterior),
      y ∈ pinCarrier R.D R.v := by
    refine ae_iff.2 ?_
    rw [Measure.restrict_apply hPc]
    exact hnull
  have hζpin : ∀ᵐ y ∂ R.ζ, y ∈ pinCarrier R.D R.v := (ae_mono hζS) hpin
  have hact : ∀ a, R.active a → Measurable (R.mark a) ∧ R.χ.map (R.mark a) ≤ R.ζ :=
    fun a ha =>
      ⟨rankHistoryMark_measurable (ζ := R.ζ) R.list.rankMeas R.list.markMeas a,
        rankHistory_marginal R.list.rankMeas R.list.rankDom R.list.markDom ha⟩
  show IsFiniteMeasure R.ν ∧ R.ν ≤ fineMeasure R.O R.D R.v ∧
    (∀ᵐ y ∂ R.ν, y ∈ closedBand R.D p.top R.A R.v) ∧
    R.ζ ≤ trimmedMeasure R.ν R.W (R.W/flankFactor R.A R.v) ∧
    R.ζ ≤ freeMeasure R.D ∧ (∀ᵐ y ∂ R.ζ, y ∈ pinCarrier R.D R.v) ∧
    R.χ.real univ ≤ 1 ∧ R.χ.real univ ≤ 2*R.v ∧
    ∀ a, R.active a → Measurable (R.mark a) ∧ R.χ.map (R.mark a) ≤ R.ζ
  exact ⟨isFiniteMeasure_of_le (freeMeasure R.D) hνfree,
    (baseBand_le R.O R.D p.top R.A R.i).1,
    baseBand_ae R.O R.D p.top R.A R.i hCDF,
    R.sub.trans hTrim,
    hζfree,
    hζpin,
    (real_le_of_map_le R.list.markMeas R.list.markDom).trans
      (SKSharp.Heat.Spine.freeReal_mass R.D hζfree),
    (real_le_of_map_le R.list.markMeas R.list.markDom).trans
      ((real_mono_of_le hζband).trans (bandMass R.D R.i)),
    hact⟩

end SKSharp.Short.Proofs
