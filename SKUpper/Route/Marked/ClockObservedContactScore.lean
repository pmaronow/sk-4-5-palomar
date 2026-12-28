module
public import SKUpper.Route.Marked.ClockCofactorContactRows
public import SKUpper.Route.Marked.ClockRefinementOriginalFields

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open SKUpper.Marked SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped Classical

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

def clockObservedContactScore (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ}
    (G : OriginalTree k) (color : Fin 2) (α : ℝ)
    (z : ObservedTreeSample ((D.N-1)+2) k
      (finiteCascadeVertexCharges (fun p => Paper.parisiCDF R.μ (G.level (p+1))) R.s G.tree).length) : ℝ :=
  let a := fun n => Paper.parisiCDF R.μ (G.level (n+1))
  let Q := fun n => α * extendedMean D (G.level n)
  let F := finiteClockSiteFeature (probeSite D color)
  let leaves := observationLeaves G.tree
  let charges := finiteCascadeVertexCharges a R.s G.tree
  let t (i : Fin leaves.length) := observationLeafVertex G.tree leaves[i.val]
  let f (i : Fin leaves.length) := F (z.2.1 (G.labels.symm leaves[i.val]))
  let c (p : Fin charges.length) := charges[p.val].1
  let v (p : Fin charges.length) := charges[p.val].2
  let mean (p : Fin charges.length) := sourceConditionalMean R z.1 (G.level (v p).depth) (z.2.2 p) F
  let pair (p : Fin charges.length) (r : Level) := sourceFutureSquare R z.1 (G.level (v p).depth) r (z.2.2 p) F
  let weight (w y : FiniteCascadeRecordVertex G.tree) := Q (finiteCascadeCommonPathDepth G.tree w y)
  α*R.s +
    ((∑ i, ∑ l, if i=l then 0 else f i*f l*weight (t i) (t l)) -
      2*(∑ i, ∑ p, f i*(c p*mean p)*weight (t i) (v p)) +
      (∑ p, ∑ r, (c p*mean p)*(c r*mean r)*weight (v p) (v r)) +
      (∑ p, c p*(Paper.parisiCDF R.μ (G.level (v p).depth)*Q (v p).depth*(mean p)^2)) +
      (∑ p, c p*∫ r in Ioi (G.level (v p).depth), pair p r*(α*extendedMean D r) ∂parisiFreeMeasure R.μ R.s))

theorem clockObservedContactScore_eq_native (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (top : G.level 1 = 1)
    (hMass : ∀ p < G.depth, (R.μ : Measure Level) (Ioo (G.level (p+1)) (G.level p)) = 0)
    (color : Fin 2) (α : ℝ) (z : RawSample ((D.N-1)+2) G.tree) :
    let a := fun n => Paper.parisiCDF R.μ (G.level (n+1))
    let charges := finiteCascadeVertexCharges a R.s G.tree
    let v := fun p : Fin charges.length => charges[p.val].2
    clockObservedContactScore D R G color α (z.1,
      (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) z.2),
      (fun p => (nativeGraftEntranceV4 R G.level (v p) z).2)) =
    clockNativeRecordCofactor R G.level G.tree (finiteClockSiteFeature (probeSite D color))
      (fun n => α * extendedMean D (G.level n)) z := by
  intro a charges v
  have h := clockNativeRecordCofactor_eq_contactRows D G.tree R hR G.level G.schedule.1
    G.schedule.2.1 top G.schedule.2.2 hMass color α z
  dsimp only at h
  simpa only [clockObservedContactScore,Equiv.apply_symm_apply] using h.symm

end SKUpper.Route.MarkedHeat
