module
public import SKUpper.Statements.III.SingleForkNearCurvatureV2

public section
noncomputable section
open MeasureTheory QuantitativeFollowup
namespace SKUpper

theorem singleForkPhysicalPrefixProduct_eq_variance_of_map (D : Trial) (q : Level)
    {H : HistoryTree 2} (X : ConnectedSummand H) :
    let r := fun y : ObservedTreeSample D.N X.arity 3 =>
      (physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix,
       physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix)
    let n := fun z : Sample D => (centeredSelf D q z, centeredSelf D q z)
    AEMeasurable r (physicalSummandLaw D X 0 1) →
    (physicalSummandLaw D X 0 1).map r = (physicalLaw D).map n →
    singleForkPhysicalPrefixProduct D X = singleForkPrefixVariance D q := by
  let r := fun y : ObservedTreeSample D.N X.arity 3 =>
    (physicalPairPart D X.history.original X.first y.1 y.2.1 (y.2.2 1) .prefix,
     physicalPairPart D X.history.original X.second y.1 y.2.1 (y.2.2 2) .prefix)
  let n := fun z : Sample D => (centeredSelf D q z, centeredSelf D q z)
  let P := physicalSummandLaw D X 0 1
  change AEMeasurable r P → P.map r = (physicalLaw D).map n → _
  intro hr hlaw
  let F := fun v : ℝ × ℝ => v.1 * v.2
  have hF : Measurable F := measurable_fst.mul measurable_snd
  have hZ : Measurable (centeredSelf D q) :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub measurable_const
  have hn : Measurable n := hZ.prodMk hZ
  calc
    singleForkPhysicalPrefixProduct D X = ∫ y, F (r y) ∂P := rfl
    _ = ∫ v, F v ∂P.map r := (integral_map hr hF.aestronglyMeasurable).symm
    _ = ∫ v, F v ∂(physicalLaw D).map n := by rw [hlaw]
    _ = ∫ z, F (n z) ∂physicalLaw D := integral_map hn.aemeasurable hF.aestronglyMeasurable
    _ = singleForkPrefixVariance D q := by simp only [F, n, singleForkPrefixVariance, pow_two]

end SKUpper
