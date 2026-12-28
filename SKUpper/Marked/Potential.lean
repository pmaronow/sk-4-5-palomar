module
public import SKUpper.Marked.ContinuationAnalytic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper

abbrev PotentialInput (m : ℕ) := Couplings m × Level × (Fin m → ℝ)

theorem measurable_gridPotential {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (k j : ℕ) :
    Measurable (fun z : PotentialInput m => gridPotential R z.1 z.2.1 k j z.2.2) := by
  induction j with
  | zero =>
    simp only [gridPotential]
    apply Real.measurable_log.comp
    exact Finset.measurable_sum _ (fun σ _ =>
      Real.measurable_exp.comp ((measurable_rowEnergy R σ).comp (measurable_fst.prodMk measurable_snd.snd)))
  | succ j ih =>
    let grid := fun (t : ℕ) (a : Level) =>
      projIcc (0 : ℝ) 1 (by norm_num) (1-(1-(a:ℝ))*(t:ℝ)/(k:ℝ))
    have hg (t : ℕ) : Measurable (grid t) := by
      apply continuous_projIcc.measurable.comp
      fun_prop
    let mass := fun z : PotentialInput m => Paper.parisiCDF R.μ (grid (j+1) z.2.1)
    have hm : Measurable mass := (Paper.parisiCDF_monotone R.μ).measurable.comp
      (measurable_subtype_coe.comp ((hg _).comp measurable_snd.fst))
    let U := fun z : PotentialInput m × VectorBrownianSample m =>
      gridPotential R z.1.1 z.1.2.1 k j
        (edgeField R (grid (j+1) z.1.2.1) z.1.2.2 z.2 (grid j z.1.2.1))
    have hU : Measurable U :=
      ih.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        ((measurable_edgeField R hc).comp (((hg _).comp measurable_fst.snd.fst).prodMk
          (measurable_fst.snd.snd.prodMk (measurable_snd.prodMk ((hg _).comp measurable_fst.snd.fst)))))))
    change Measurable (fun z => if mass z = 0 then ∫ w, U (z,w) ∂vectorBrownianMeasure m
      else Real.log (∫ w, Real.exp (mass z * U (z,w)) ∂vectorBrownianMeasure m) / mass z)
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      hU.stronglyMeasurable.integral_prod_right'.measurable
      ((Real.measurable_log.comp (Real.measurable_exp.comp
        ((hm.comp measurable_fst).mul hU)).stronglyMeasurable.integral_prod_right'.measurable).div hm)

theorem measurable_rowPotential {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : PotentialInput m => rowPotential R z.1 z.2.1 z.2.2) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun k : ℕ =>
    (measurable_gridPotential R hc (2^k) (2^k)).stronglyMeasurable)).measurable

theorem measurable_freshEdge {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : RowEdgeParameters m => freshEdge R z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  measurable_freshEdge_of_potential R hc (measurable_rowPotential R hc)

end SKUpper.Marked
