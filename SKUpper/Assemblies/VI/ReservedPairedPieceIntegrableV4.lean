module

public import SKUpper.Assemblies.VI.ReservedPairedSlotBoundsV4
import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
import Mathlib.Probability.Kernel.MeasurableIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace SKUpper

theorem reservedPairedPieceIntegrand_integrableV4 (hrow : RowKernelStatement)
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} (ha : 0 ≤ a)
    {rawError : Bool} {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} (P : ReservedPairedNativeCoverPieceV3 D π a rawError paired) :
    Integrable (reservedPairedPieceIntegrandV3 P)
      (π.prod (Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s))) := by
  let μ := Measure.pi (fun _ : Fin P.key.rankCount => freeRanks D.s)
  let law := P.term.native.paying.law
  let Z : PUnit × ℝ × ℝ → ℝ := fun x => x.2.1 * x.2.2
  let F := fun y => ∫ x, Z x ∂P.term.native.paying.testLaw y
  have hZ : Measurable Z := measurable_snd.fst.mul measurable_snd.snd
  let κ : Kernel P.key.Labels (PUnit × ℝ × ℝ) :=
    ⟨P.term.native.paying.testLaw, P.term.native.measurableLaw⟩
  have hF : Measurable F := (hZ.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hLaw : law = (π.prod μ).restrict P.term.native.occupied := by
    change (P.term.native.base.prod μ).restrict _ = _
    rw [P.term.base_eq]
  have hBound (y : P.key.Labels) (hy : y ∈ P.term.native.occupied) : |F y| ≤ 16 := by
    let native := P.term.native
    let M := native.source y
    let G := M.second.after.original
    let obs := observedTreeLaw (physicalRow D) G (native.draw y ∘ native.path) (native.mark y)
    let read := fun z : ObservedTreeSample D.N M.second.arity 3 =>
      native.test y (z.1, z.2.1 ∘ native.draw y, z.2.2)
    have hread : Measurable read :=
      Marked.measurable_sourceObservationRead native.source native.draw native.test (native.testMeasurable y hy)
    have hraw := (hrow D.N (physicalRow D) (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    have hProb : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
      hraw G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
    let : IsProbabilityMeasure obs := Marked.observedTreeLaw_probability _ G _ _ hProb
    change |∫ x, Z x ∂obs.map read| ≤ 16
    rw [integral_map hread.aemeasurable hZ.aestronglyMeasurable]
    have hnorm : ∀ z, ‖Z (read z)‖ ≤ 16 := by
      intro z
      change |(native.test y (z.1, z.2.1 ∘ native.draw y, z.2.2)).2.1 *
        (native.test y (z.1, z.2.1 ∘ native.draw y, z.2.2)).2.2| ≤ 16
      rw [P.term.tests y hy z]
      exact reservedReplacementPair_product_abs_leV4 hrow y.1.2 a ha M.reservedSummand
        P.key.originalFirst P.key.freshPart rawError z
    have h := norm_integral_le_of_norm_le_const (μ := obs) (f := fun z => Z (read z))
      (C := 16) (ae_of_all obs hnorm)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  unfold reservedPairedPieceIntegrandV3
  apply (integrable_indicator_iff P.term.native.occupiedMeasurable).2
  change Integrable _ ((π.prod μ).restrict P.term.native.occupied)
  rw [← hLaw]
  refine (P.term.integrableCoefficient.norm.mul_const 16).mono'
    ((P.term.measurableCoefficient.mul hF).aestronglyMeasurable) ?_
  have occupied : ∀ᵐ y ∂law, y ∈ P.term.native.occupied := by
    rw [hLaw]
    exact ae_restrict_mem P.term.native.occupiedMeasurable
  filter_upwards [occupied] with y hy
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hBound y hy) (abs_nonneg _)

end SKUpper
