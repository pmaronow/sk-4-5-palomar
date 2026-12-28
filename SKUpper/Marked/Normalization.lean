module
public import SKUpper.Marked.ActualRow
public import SKUpper.Marked.ComparisonRootNormalization

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper

theorem rootTilt : RootTiltStatement := fun _ R hR => (rowRoot_integrable_of_admissible R hR).1.1

theorem rowKernel (hedge : PositiveEdgeStatement) : RowKernelStatement := by
  intro m R hR
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hR.2.2.2 i).2.1.measurable
  have hU := measurable_rowPotential R hc
  have hn := freshEdge_normalization_closed hedge hR
  have hr := rootTilt m R hR
  let hpRoot := rowRoot_probability R hr
  have he (q : ℕ → Level) (j : ℕ) (T : FourPapersCommon.FiniteTerminalGenealogy j)
      (z : RowEntrance m) :
      rowRecordKernel R q (rowScheduleKernel R q) T z = treeContinuation R z.1 q T z.2 :=
    rowRecordKernel_eq_treeContinuation_of_sfinite R q (rowScheduleKernel R q)
      (fun _ => inferInstance) (rowScheduleKernel_apply R q hc hU) T z
  refine ⟨hpRoot, ?_, ?_, ?_, hn, measurable_freshEdge_of_potential R hc hU,
    rootNormalizer_pos R hr, ?_⟩
  · have h : Measurable (fun z : RowEntrance m => rowGibbsKernel R z) :=
      Kernel.measurable (rowGibbsKernel R)
    simpa only [rowGibbsKernel_apply] using h
  · intro g x
    infer_instance
  · intro j q T
    refine ⟨?_, ?_⟩
    · have h : Measurable (fun z : RowEntrance m => rowRecordKernel R q (rowScheduleKernel R q) T z) :=
        Kernel.measurable (rowRecordKernel R q (rowScheduleKernel R q) T)
      simpa only [he q j T] using h
    · intro _ hq g x
      let := rowRecordKernel_markov R q (rowScheduleKernel R q)
        (rowScheduleKernel_markov R q hc hU hn hq) T
      rw [← he q j T (g,x)]
      infer_instance
  · intro j q T _ hq _
    let hmarkov := rowScheduleKernel_markov R q hc hU hn hq
    let := rowRecordKernel_markov R q (rowScheduleKernel R q) hmarkov T
    have : IsMarkovKernel (rowRootRecordKernel R q (rowScheduleKernel R q) T) := by
      unfold rowRootRecordKernel
      infer_instance
    rw [rawLaw_eq_compProd R q (rowScheduleKernel R q) hmarkov
      (rowScheduleKernel_apply R q hc hU)]
    infer_instance

end SKUpper.Marked
