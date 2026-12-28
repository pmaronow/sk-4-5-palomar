module
public import SKUpper.Route.Marked.SingleSeparateChildList
public import SKUpper.Route.Marked.SingleSeparateChildScores
public import SKUpper.Route.Marked.SingleSeparateCurrentGrouping

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Classical

namespace SKUpper.Route
open TaggedEarlierV3 TaggedLaterV3
set_option backward.isDefEq.respectTransparency false

theorem singleSeparateCurrent_integral_eq_roster {D : Trial} {k : ℕ}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (H : HistoryTree k) (q : Fin (H.vertices+1)) (hq : H.skeleton.level q < 1)
    (atom : ∀ r : Level, (freeMeasure D) {r} = 0)
    (ranks : ∀ r : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ r)
    (C : Fin (H.vertices+1) → SingleSeparateChild k)
    (fit : ∀ i ∈ taggedVertexChildren H.skeleton q, (C i).Fits H.skeleton q i)
    (indices : List (Fin (H.vertices+1))) (uniq : indices.Nodup)
    (inside : ∀ i ∈ indices, i ∈ taggedVertexChildren H.skeleton q)
    (unused : ∀ i ∉ indices, C i = .empty)
    (g : Couplings 1) (x : ℝ) :
    let T := H.skeleton
    let m := scalarColumnGradient D (varianceMap D (T.level q)) x
    oldAndCurrentIntegral (D := D) H (singleSeparateCurrentRead (D := D) H q
      (fun i => (C i).value D T q i x) m (fun i => (C i).old D T q i g x)
      (fun i => (C i).rank D T q i g x)) =
      childPairCoefficient (indices.map fun i => childJetAt ((C i).value D T q i) x) := by
  intro T m
  let E := fun i => (C i).value D T q i
  let O := fun i => (C i).old D T q i g x
  let R := fun i => (C i).rank D T q i g x
  have old : ∀ i ∈ taggedVertexChildren T q, ∀ l,
      ¬onAncestry T i (T.terminal l) → O i l = 0 := by
    intro i hi l no
    exact (C i).old_of_not_on D T q i (fit i hi) g x l no
  have integr : ∀ i, Integrable (R i) (addressRankMeasure D T) := by
    intro i
    by_cases hi : i ∈ taggedVertexChildren T q
    · exact (C i).rank_integrable D T q i clock hρ hi g x
    · have ne : i ∉ indices := fun h => hi (inside i h)
      change Integrable (SingleSeparateChild.rank D T q i g x (C i)) _
      rw [unused i ne]
      let _ := Marked.finite_addressRankMeasure D T
      have hs : MeasurableSet {b : AddressChoice H.vertices | onAncestry T i (choiceAddress D T b).1} :=
        (measurable_choiceAddress D T).fst (Set.to_countable {z | onAncestry T i z}).measurableSet
      exact (integrable_const _).indicator hs
  have diff (i) (hi : i ∈ taggedVertexChildren T q) :
      HasDerivAt (E i) (singleSeparateEndpointScore (D := D) H O R i -
        cdf D (T.level q) * m * E i x) x :=
    (C i).hasDerivAt_centered D T q i clock flow hN hρ hi (fit i hi) (ranks _) g x
  refine (singleSeparateCurrent_eq_childDerivatives H q hq (atom _) m x E O R old integr diff).trans ?_
  apply taggedChildPairSum_eq_roster (taggedVertexChildren T q) indices uniq inside
  intro i _ no
  rw [show E i = fun _ => (1 : ℝ) by unfold E; rw [unused i no]; rfl]
  simp

end SKUpper.Route
