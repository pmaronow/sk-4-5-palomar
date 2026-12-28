module
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
public import SKUpper.MarkedAdapters.IncidentBondPotentialV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper FourPapersCommon
open scoped Topology Classical
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked
open private terminalConditionalMean from SKUpper.MarkedAdapters.IncidentShiftAnalysis

theorem measurable_sourceConditionalMeanV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) :
    Measurable (fun z : Couplings m × Level × (Fin m → ℝ) => sourceConditionalMean R z.1 z.2.1 z.2.2 F) := by
  let X := Couplings m × Level × (Fin m → ℝ)
  let W := VectorBrownianSample m
  have hc j : Measurable (R.clock j) := (hR.2.2.2 j).2.1.measurable
  let par : X → RowEdgeParameters m := fun z => (z.1,z.2.1,1,z.2.2)
  have hp : Measurable par := measurable_fst.prodMk
    (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  let K := (rowStieltjesKernel R).comap par hp
  have he (z : X) : K z = freshEdge R z.1 z.2.1 1 z.2.2 :=
    rowStieltjesKernel_apply R hc (measurable_rowPotential R hc) (par z)
  have hterminal : Measurable (fun z : RowEntrance m => sourceConditionalMean R z.1 1 z.2 F) := by
    simp_rw [terminalConditionalMean]
    exact (Finset.measurable_sum _ fun σ _ => (measurable_rowEnergy R σ).exp.mul measurable_const).div
      (Finset.measurable_sum _ fun σ _ => (measurable_rowEnergy R σ).exp)
  have hY : Measurable (fun z : X × W => edgeField R z.1.2.1 z.1.2.2 z.2 1) :=
    (SKUpper.measurable_edgeField R hc).comp
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk measurable_const)))
  have h := ((hterminal.comp (measurable_fst.fst.prodMk hY)).stronglyMeasurable.integral_kernel_prod_right'
    (κ := K)).measurable
  convert h using 1
  funext z
  rw [he,IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R (fun j => (hR.2.2.2 j).2.1)]
  rfl

theorem measurable_sourceFutureSquareV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) :
    Measurable (fun z : RowEdgeParameters m => sourceFutureSquare R z.1 z.2.1 z.2.2.1 z.2.2.2 F) := by
  let X := RowEdgeParameters m
  let W := VectorBrownianSample m
  have hc j : Measurable (R.clock j) := (hR.2.2.2 j).2.1.measurable
  let K := rowStieltjesKernel R
  have he (z : X) : K z = freshEdge R z.1 z.2.1 z.2.2.1 z.2.2.2 :=
    rowStieltjesKernel_apply R hc (measurable_rowPotential R hc) z
  have hY : Measurable (fun z : X × W => edgeField R z.1.2.1 z.1.2.2.2 z.2 z.1.2.2.1) :=
    (SKUpper.measurable_edgeField R hc).comp
      (measurable_fst.snd.fst.prodMk
        (measurable_fst.snd.snd.snd.prodMk (measurable_snd.prodMk measurable_fst.snd.snd.fst)))
  have hm := (measurable_sourceConditionalMeanV4 R hR F).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.snd.fst.prodMk hY))
  have h := ((hm.pow_const 2).stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  convert h using 1
  funext z
  change _ = ∫ w, _ ∂K z
  rw [he]
  rfl

theorem norm_sourceConditionalMean_le_oneV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) (hF : ∀ σ, ‖F σ‖ ≤ 1) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    ‖sourceConditionalMean R g a x F‖ ≤ 1 := by
  rw [sourceConditionalMean_eq_terminalV4 R hR]
  let := rowTerminalFromV3_markov R hR a
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := rowTerminalFromV3 R a (g,x)) (Filter.Eventually.of_forall hF)

theorem norm_sourceFutureSquare_le_oneV4 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (F : Configuration m → ℝ) (hF : ∀ σ, ‖F σ‖ ≤ 1) (g : Couplings m) {a r : Level}
    (har : a ≤ r) (x : Fin m → ℝ) : ‖sourceFutureSquare R g a r x F‖ ≤ 1 := by
  let := edgeProb R hR g a r x har
  unfold sourceFutureSquare
  have hb (w : VectorBrownianSample m) :
      ‖(sourceConditionalMean R g r (edgeField R a x w r) F)^2‖ ≤ 1 := by
    rw [norm_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_sourceConditionalMean_le_oneV4 R hR F hF g r (edgeField R a x w r)) 2
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := freshEdge R g a r x) (Filter.Eventually.of_forall hb)

end SKUpper.Marked
