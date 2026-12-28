module
public import SKUpper.Route.Marked.ClockChargeEndpointCoherence
public import SKUpper.Marked.ComparisonJetMass
public import FourPapersCommon.FiniteCascadeVertexWeights

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy SKUpper.Marked
open scoped BigOperators Classical ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route.MarkedHeat

def clockOccurrenceMeasure {X : Type} (xs : List (ℝ × X)) : Measure (Fin xs.length) :=
  ∑ i : Fin xs.length, ENNReal.ofReal xs[i.val].1 • Measure.dirac i

instance clockOccurrenceMeasure_finite {X : Type} (xs : List (ℝ × X)) :
    IsFiniteMeasure (clockOccurrenceMeasure xs) := by
  unfold clockOccurrenceMeasure
  let (i : Fin xs.length) : IsFiniteMeasure
      (ENNReal.ofReal xs[i.val].1 • Measure.dirac i) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem integral_clockOccurrenceMeasure {X : Type} (xs : List (ℝ × X))
    (hn : ∀ i : Fin xs.length, 0 ≤ xs[i.val].1) (F : Fin xs.length → ℝ) :
    (∫ i, F i ∂clockOccurrenceMeasure xs) = ∑ i : Fin xs.length, xs[i.val].1 * F i := by
  unfold clockOccurrenceMeasure
  rw [integral_finsetSum_measure (fun i _ =>
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hn i),smul_eq_mul]

theorem clockVertexSum_eq_occurrenceIntegral {X : Type} {α : Type} [MeasurableSpace α]
    (xs : List (ℝ × X)) (hn : ∀ i : Fin xs.length, 0 ≤ xs[i.val].1)
    (A : X → α) (F : α → ℝ) (hF : Measurable F) :
    ((xs.map (fun c => c.1 * F (A c.2))).sum) =
      ∫ a, F a ∂(clockOccurrenceMeasure xs).map (fun i => A xs[i.val].2) := by
  rw [integral_map (measurable_of_finite _).aemeasurable hF.aestronglyMeasurable,
    integral_clockOccurrenceMeasure xs hn,← List.ofFn_getElem_eq_map,List.sum_ofFn]

theorem finiteClockOccurrenceWeights_nonneg {m k : ℕ} (R : CascadeRow m)
    (hr : AdmissibleRow R) (G : OriginalTree k) :
    let a := fun p => Paper.parisiCDF R.μ (G.level (p+1))
    let xs := finiteCascadeVertexCharges a R.s G.tree
    ∀ i : Fin xs.length, 0 ≤ xs[i.val].1 := by
  intro a xs i
  have ha (p : ℕ) : 0 ≤ a p := Paper.parisiCDF_nonneg _ _
  have hanti : Antitone a := fun _ _ h => Paper.parisiCDF_monotone _ (G.schedule.1 (Nat.succ_le_succ h))
  have h₀ : a 0 ≤ 1 := Paper.parisiCDF_le_one _ _
  have hs : R.s ≤ finiteCascadeTreeRootCoefficient a G.tree :=
    (scalarFloor_cdf_lower hr.2.1 (G.level (G.depth+1)).property.1).trans
      (finiteCascadeTreeRootCoefficient_ge a ha hanti h₀ G.tree)
  exact finiteCascadeVertexCharges_nonneg a ha hanti h₀ R.s G.tree hs _ (List.getElem_mem i.isLt)

theorem sourceClockRefinement_occurrenceMeasure_map {m k : ℕ} (D : Trial) (H : HistoryTree k)
    (R : CascadeRow m) (hμ : R.μ = D.profile.val) (hs : R.s = D.s) (j : ℕ)
    (hr : AdmissibleRow ((sourceMesh H.original).row R j)) (z : RowRecord m k H) :
    let M := sourceMesh H.original
    let E := SKUpper.Marked.FiveScore.roundedTrialV5 D M j
    let C := sourceClockRefinement H.original j
    let G := C.refine H.original
    let Rj := M.row R j
    let a := fun p => Paper.parisiCDF Rj.μ (G.level (p+1))
    let xs := finiteCascadeVertexCharges a Rj.s G.tree
    let addr (i : Fin xs.length) :=
      clockAddressNormalize H.skeleton (C.vertexAddress H H.original.tree [] xs[i.val].2)
    (clockOccurrenceMeasure xs).map addr = addressMeasure E H.skeleton := by
  intro M E C G Rj a xs addr
  let μ := (clockOccurrenceMeasure xs).map addr
  let ν := addressMeasure E H.skeleton
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  let : IsFiniteMeasure ν := by
    dsimp only [ν]
    rw [← addressRankMeasure_map E H.skeleton]
    let := finite_addressRankMeasure E H.skeleton
    infer_instance
  change μ = ν
  ext s hS : 1
  let F : TreeAddress H.vertices → ℝ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  have hb (b) : |F b| ≤ 1 := by
    by_cases h : b ∈ s <;> simp [F,h]
  let A := fun w => clockAddressNormalize H.skeleton (C.vertexAddress H H.original.tree [] w)
  have h := sourceClockRefinement_charges_eq_addressIntegral_bounded D H R hμ hs j hr z F hF 1 hb
  change (xs.map (fun c => c.1 * F (A c.2))).sum = ∫ a, F a ∂ν at h
  have hInt := (clockVertexSum_eq_occurrenceIntegral xs (finiteClockOccurrenceWeights_nonneg Rj hr G) A F hF).symm.trans h
  change (∫ a, F a ∂μ) = ∫ a, F a ∂ν at hInt
  change (∫ a, s.indicator (1 : TreeAddress H.vertices → ℝ) a ∂μ) =
    (∫ a, s.indicator (1 : TreeAddress H.vertices → ℝ) a ∂ν) at hInt
  rw [integral_indicator_one hS,integral_indicator_one hS] at hInt
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (measure_ne_top ν s) |>.mp hInt

end SKUpper.Route.MarkedHeat
