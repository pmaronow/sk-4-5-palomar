module
public import SKUpper.Route.TaggedTiedFourChildNativeScore
public import SKUpper.Route.TaggedSingleChildGradientCorrection
public import SKUpper.Route.TaggedMixedChildCutValue
import all SKUpper.Route.TaggedMixedChildRank
import all SKUpper.Route.TaggedMixedChildCenterNative
import SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.Route.TaggedTiedFourChildNativeScore
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKUpper.Route
open private tiedFourTwoLeafEndpointRead_integrable from SKUpper.Route.TaggedTiedFourChildNativeScore
set_option backward.isDefEq.respectTransparency false

inductive SingleSeparateChild (k : ℕ)
  | empty | one (j : Fin k) | two (l r : Fin k)

namespace SingleSeparateChild
variable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (q i : Fin (v+1))

def Fits : SingleSeparateChild k → Prop
  | .empty => True
  | .one j => onAncestry T i (T.terminal j)
  | .two l r => TiedFourTwoLeafChild T q i l r

def value (C : SingleSeparateChild k) (x : ℝ) : ℝ :=
  let a := varianceMap D (T.level q)
  match C with
  | .empty => 1
  | .one _ => scalarColumnGradient D a x
  | .two _ _ => tiedFourPairContinuation D a (varianceMap D (T.level i)) x

def old (g : Couplings 1) (x : ℝ) (C : SingleSeparateChild k) (l : Fin k) : ℝ :=
  let m := scalarColumnGradient D (varianceMap D (T.level q)) x
  let onChild := onAncestry T i (T.terminal l)
  match C with
  | .empty | .two _ _ => if onChild then m else 0
  | .one j =>
    if l = j then 1 else if onChild then taggedMixedChildMeetValue D g (T.level q)
      (fun _ => x) (addressMeet T (T.terminal l,1) (T.terminal j,1)) else 0

def rank (g : Couplings 1) (x : ℝ) (C : SingleSeparateChild k) (b : AddressChoice v) : ℝ :=
  let t := choiceAddress D T b
  if onAncestry T i t.1 then
    match C with
    | .empty => scalarColumnGradient D (varianceMap D (T.level q)) x
    | .one j => taggedMixedChildMeetValue D g (T.level q) (fun _ => x)
        (addressMeet T t (T.terminal j,1))
    | .two _ _ => tiedFourTwoLeafEndpointRead D T q i x b
  else 0

theorem old_of_not_on (C : SingleSeparateChild k) (fit : C.Fits T q i) (g : Couplings 1)
    (x : ℝ) (l : Fin k) (h : ¬onAncestry T i (T.terminal l)) :
    C.old D T q i g x l = 0 := by
  cases C with
  | empty => simp [old,h]
  | two _ _ => simp [old,h]
  | one j =>
    have ne : l ≠ j := fun e => h (e ▸ fit)
    simp [old,ne,h]

private theorem measurable_cone : MeasurableSet (tiedFourChildRankCone D T i) :=
  (measurable_choiceAddress D T).fst (Set.to_countable {z | onAncestry T i z}).measurableSet

theorem rank_integrable (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (hρ : 0 < D.ρ) (hi : i ∈ taggedVertexChildren T q) (C : SingleSeparateChild k)
    (g : Couplings 1) (x : ℝ) : Integrable (C.rank D T q i g x) (addressRankMeasure D T) := by
  let _ := Marked.finite_addressRankMeasure D T
  have hS := measurable_cone D T i
  cases C with
  | empty => exact (integrable_const _).indicator hS
  | one j =>
    let M (b : AddressChoice v) := addressMeet T (choiceAddress D T b) (T.terminal j,1)
    have hM : Measurable M := (Marked.FiveScore.measurable_addressMeetV4 T).comp
      ((measurable_choiceAddress D T).prodMk measurable_const)
    apply Integrable.indicator _ hS
    refine (integrable_const (1 : ℝ)).mono'
      (((taggedMixedChildMeetValue_measurable D hρ g (T.level q) (fun _ => x)).comp hM).aestronglyMeasurable) ?_
    exact .of_forall fun b => (Real.norm_eq_abs _).trans_le
      (taggedMixedChildMeetValue_abs_le hρ g _ _ (M b))
  | two l r =>
    have H := (Finset.mem_filter.mp hi).2
    have ord := (T.parentEarlier i H.1).2.le
    rw [H.2] at ord
    exact (tiedFourTwoLeafEndpointRead_integrable D clock T q i ord x).indicator hS

theorem hasDerivAt_centered (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hi : i ∈ taggedVertexChildren T q) (C : SingleSeparateChild k) (fit : C.Fits T q i)
    (atom : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ T.level i) (g : Couplings 1) (x : ℝ) :
    HasDerivAt (C.value D T q i)
      ((∑ l, C.old D T q i g x l) - (∫ b, C.rank D T q i g x b ∂addressRankMeasure D T)
        - cdf D (T.level q) * scalarColumnGradient D (varianceMap D (T.level q)) x *
            C.value D T q i x) x := by
  obtain ⟨ni,par⟩ : i ≠ 0 ∧ T.parent i = q := (Finset.mem_filter.mp hi).2
  let s := T.level q
  let a := varianceMap D s
  let m := scalarColumnGradient D a x
  cases C with
  | empty =>
    let f := fun z : TreeAddress v => if onAncestry T i z.1 then (1 : ℝ) else 0
    have weight := taggedChildAddressDifference D T i ni
    change (∑ l, f (T.terminal l,1)) - (∫ b, f (choiceAddress D T b) ∂addressRankMeasure D T) =
      cdf D (T.level (T.parent i)) at weight
    rw [par] at weight
    have move (z : TreeAddress v) : (if onAncestry T i z.1 then m else 0) = m * f z := by
      by_cases h : onAncestry T i z.1 <;> simp [f,h]
    simp only [value,old,rank]
    change HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((∑ l, if onAncestry T i (T.terminal l) then m else 0) -
      (∫ b, if onAncestry T i (choiceAddress D T b).1 then m else 0 ∂addressRankMeasure D T) -
      cdf D (T.level q) * m * 1) x
    simp_rw [fun l : Fin k => move (T.terminal l,1),fun b : AddressChoice v => move (choiceAddress D T b)]
    rw [← Finset.mul_sum,integral_const_mul,← mul_sub,weight]
    convert hasDerivAt_const x (1 : ℝ) using 1 <;> ring
  | one j =>
    have raw := taggedNativeRetainedChildRank hρ T i ni j fit g (fun _ => x)
    dsimp only at raw
    rw [par] at raw
    have grad := taggedNativeRetainedChildCorrection_eq_deriv D clock flow hN g s (fun _ => x)
    unfold taggedNativeRetainedChildCorrection at grad
    rw [taggedScalarTerminalMean_eq_gradient D clock flow hN] at grad
    have dh : DifferentiableAt ℝ (scalarColumnGradient D a) x :=
      (Paper.hasDerivAt_parisiGradient_spatial_all _ _ _ _).differentiableAt
    apply dh.hasDerivAt.congr_deriv
    change deriv (scalarColumnGradient D a) x = _
    simp only [value,old,rank]
    rw [raw,← grad]
    dsimp [s,a]
    ring
  | two l r =>
    have h := tiedFour_twoLeafChild_centeredNativeEndpoint clock flow hN T q i l r fit atom x
    dsimp only at h
    let S := tiedFourChildRankCone D T i
    have restrict :
        (∫ b, rank D T q i g x (.two l r) b ∂addressRankMeasure D T) =
          ∫ b in S, tiedFourTwoLeafEndpointRead D T q i x b ∂addressRankMeasure D T :=
      integral_indicator (measurable_cone D T i)
    have ord := (T.parentEarlier i ni).2.le
    rw [par] at ord
    have d := (hasDerivAt_tiedFourPairContinuation D clock a (varianceMap D (T.level i))
      (clock.1.2.2.2.2.1.monotone ord) x).differentiableAt.hasDerivAt
    rw [restrict]
    exact h.symm ▸ d

end SingleSeparateChild
end SKUpper.Route
