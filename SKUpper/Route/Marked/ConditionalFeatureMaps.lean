module
public import SKUpper.MarkedAdapters.NativeConditionalFeatureBorelV4

noncomputable section
open MeasureTheory QuantitativePaper
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked

public theorem measurable_conditionalMean_at {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) {α : Type} [MeasurableSpace α]
    (g : α → Couplings m) (s : α → Level) (x : α → Fin m → ℝ)
    (hg : Measurable g) (hs : Measurable s) (hx : Measurable x) :
    Measurable (fun a => sourceConditionalMean R (g a) (s a) (x a) F) := by
  let arg : α → Couplings m × Level × (Fin m → ℝ) := fun a => (g a,s a,x a)
  let val : Couplings m × Level × (Fin m → ℝ) → ℝ := fun z => sourceConditionalMean R z.1 z.2.1 z.2.2 F
  have ha : Measurable arg := hg.prodMk (hs.prodMk hx)
  have hv : Measurable val := measurable_sourceConditionalMeanV4 R hR F
  change Measurable (val ∘ arg)
  exact hv.comp ha

public theorem measurable_futureSquare_at {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) {α : Type} [MeasurableSpace α]
    (g : α → Couplings m) (s r : α → Level) (x : α → Fin m → ℝ)
    (hg : Measurable g) (hs : Measurable s) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun a => sourceFutureSquare R (g a) (s a) (r a) (x a) F) := by
  let arg : α → RowEdgeParameters m := fun a => (g a,s a,r a,x a)
  let val : RowEdgeParameters m → ℝ := fun p => sourceFutureSquare R p.1 p.2.1 p.2.2.1 p.2.2.2 F
  have ha : Measurable arg := hg.prodMk (hs.prodMk (hr.prodMk hx))
  have hv : Measurable val := measurable_sourceFutureSquareV4 R hR F
  change Measurable (val ∘ arg)
  exact hv.comp ha

end SKUpper.Route.MarkedHeat
