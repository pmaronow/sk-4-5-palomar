module
public import SKUpper.MarkedAdapters.IncidentRootPhysicalPairV4
import SKUpper.MarkedAdapters.FiniteRootRankMassV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativePaper

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

private theorem integrate_rank_pullback {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (q : ℝ → Level) (hq : Measurable q) (F : Level × Ω → ℝ) (hm : Measurable F)
    (hb : ∀ z, ‖F z‖ ≤ 1) (V : Level → ℝ) (hV : ∀ r, (∫ g, F (r,g) ∂μ) = V r) :
    (∫ g, ∫ r, F (r,g) ∂ρ.map q ∂μ) = ∫ w, V (q w) ∂ρ := by
  let J : Ω × ℝ → Level × Ω := fun z => (q z.2,z.1)
  have hmJ : Measurable J := (hq.comp measurable_snd).prodMk measurable_fst
  have hi : Integrable (F ∘ J) (μ.prod ρ) :=
    Integrable.of_bound (hm.comp hmJ).aestronglyMeasurable 1 (.of_forall (fun z => hb (J z)))
  have hmSec (g : Ω) : Measurable (fun r : Level => F (r,g)) :=
    hm.comp (measurable_id.prodMk (measurable_const (a := g)))
  calc
    _ = ∫ g, ∫ w, F (q w,g) ∂ρ ∂μ := by
      apply integral_congr_ae
      exact .of_forall fun g => integral_map hq.aemeasurable (hmSec g).aestronglyMeasurable
    _ = ∫ w, ∫ g, F (q w,g) ∂μ ∂ρ := integral_integral_swap hi
    _ = _ := by simp_rw [hV]

theorem rootFutureSquare_rankIntegralV4 (D : Trial) (ζ : SourceParameters)
    (hR : AdmissibleRow (twoProbeRow D ζ)) (F : SourceSpin D → ℝ) (hF : ∀ σ, ‖F σ‖ ≤ 1) :
    let R := twoProbeRow D ζ
    (∫ g, (∫ r, sourceFutureSquare R g 0 r 0 F ∂freeMeasure D) ∂rowRoot R) =
      ∫ w, rowTestValue D R (independentPairTreeV4 (freeQuantile D w))
        (fun σ => F (σ 0) * F (σ 1)) ∂freeRanks D.s := by
  intro R
  let m := (D.N-1)+2
  let Q : Level × Couplings m → ℝ := fun z => sourceFutureSquare R z.2 0 z.1 0 F
  let V := fun r : Level => rowTestValue D R (independentPairTreeV4 r) (fun σ => F (σ 0) * F (σ 1))
  let : IsProbabilityMeasure (rowRoot R) := rowRoot_probability R (rootTilt m R hR)
  let : IsFiniteMeasure (freeRanks D.s) := freeRanks_finite D
  have hmQ : Measurable Q := measurable_rootFutureSquareV4 (m := m) R hR 0 F
  have hb (z : Level × Couplings m) : ‖Q z‖ ≤ 1 := by
    simpa only [mul_one] using norm_rootFutureSquare_leV4 (m := m) R hR z.2 z.1 0 F 1 zero_le_one hF
  have hV (r : Level) : (∫ g, Q (r,g) ∂rowRoot R) = V r := rootFutureSquare_oldIntegralV4 D R hR r F
  have hquant : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  change (∫ g, ∫ r, Q (r,g) ∂freeMeasure D ∂rowRoot R) = ∫ w, V (freeQuantile D w) ∂freeRanks D.s
  rw [← hMap]
  exact integrate_rank_pullback (Ω := Couplings m) (rowRoot R) (freeRanks D.s) (freeQuantile D) hquant Q hmQ hb V hV

end SKUpper.Marked.IncidentSpatial
