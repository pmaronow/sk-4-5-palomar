module
public import SKUpper.Route.Marked.CubicRestorationAxisBase
import all SKUpper.Route.Marked.CubicRestorationAxisBase
public import SKUpper.Route.Marked.CubicRestorationRankStep
public import SKUpper.Route.Marked.CubicRestorationZeroSections
import all SKUpper.Route.Marked.CubicRestorationAxisState
import all SKUpper.Route.Marked.CubicReachableAxis
import all SKUpper.Assemblies.III.ActiveCoefficientSmoothV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private AxisFactorLists AxisCall SplitAxisBound activeCalls activeCalls_length factorList_length_le
  activeCall_factor_bound updatedFactors updatedFactors_val activeCalls_evaluate
  from SKUpper.Route.Marked.CubicRestorationAxisState
open private boundedAxis_congr_closed axisComponent from SKUpper.Route.Marked.CubicRestorationAxisBase
open private boundedAxis_listSum rankedTests_ext from SKUpper.Route.Marked.CubicReachableAxis
open private ActiveBoundedAxisV3.weight splitSourceJet_nil_boundedAxis RankedSlot RankedSourceTests.read
  from SKUpper.Assemblies.III.ActiveCoefficientSmoothV3

set_option maxHeartbeats 1800000
set_option maxRecDepth 512
set_option backward.isDefEq.respectTransparency false

private theorem nativeRankRows_eq_active {D : Trial} {L : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (A : SourceChoices D) (c : Fin 2) (z : AxisCall D L B) (F : List (SplitRawTreeTest D) → ℝ) :
    restoredRankRows (fun u => F (updatedFactors hB A c z u).val) =
      activeSplitTestsV3 z.val.2.1 (A _ z.val.2.1.history) c false
        (fun ys => F (z.val.1 ++ ys ++ z.val.2.2)) := by
  apply rankedTests_ext
  intro s
  cases s with
  | oldPair i j =>
    by_cases h : i = j <;> simp [RankedSourceTests.read, restoredRankRows, activeSplitTestsV3,
      h, updatedFactors_val, WithinMove.apply]
  | oldFresh | separate | same | branch | independent =>
    simp only [RankedSourceTests.read, restoredRankRows, activeSplitTestsV3, updatedFactors_val, WithinMove.apply]

private theorem splitAxis_cons {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (c : Fin 2) (moves : List (Fin 2)) (L : ℕ) (B : ℝ) (hB : 1 ≤ B)
    (hBefore : ActiveBoundedAxisV3 1 (fun i t (z : AxisFactorLists D (L+2) (2*B)) =>
      axisComponent A moves i t z.val)) :
    ActiveBoundedAxisV3 1 (fun i t (z : AxisFactorLists D L B) => axisComponent A (c :: moves) i t z.val) := by
  let Θ := AxisCall D L B
  let next := updatedFactors (L := L) hB A c
  let f (i : ℕ) (t : ℝ) (z : Θ) (u : WithinMove z.val.2.1.history.vertices z.val.2.1.arity ⊕ ℝ) :=
    axisComponent A moves i t (next z u).val
  let Skel (z : Θ) := z.val.2.1.history.skeleton
  obtain ⟨M,hM,hPay⟩ := hBefore.1 0 (by decide)
  have hF : ActiveBoundedAxisV3 1 (fun i t (w : (z : Θ) ×
      (WithinMove z.val.2.1.history.vertices z.val.2.1.arity ⊕ ℝ)) => f i t w.fst w.snd) :=
    ⟨fun i hi => by
        obtain ⟨C,hC,h⟩ := hBefore.1 i hi
        exact ⟨C,hC,fun t ht w => h t ht (next w.fst w.snd)⟩,
      fun i hi t ht w => hBefore.2.1 i hi t ht (next w.fst w.snd),
      fun w => hBefore.2.2 (next w.fst w.snd)⟩
  have hRows (i : ℕ) (t : ℝ) (z : Θ) : restoredRankRows (f i t z) =
      activeSplitTestsV3 z.val.2.1 (A _ z.val.2.1.history) c false
        (fun ys => axisComponent A moves i t (z.val.1 ++ ys ++ z.val.2.2)) :=
    nativeRankRows_eq_active hB A c z (axisComponent A moves i t)
  have hInt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Θ) :
      RankedSourceIntegrable D (Skel z) (restoredRankRows (f 0 t z)) := by
    let X := z.val.2.1
    let S := A X.arity X.history
    rw [hRows]
    change RankedSourceIntegrable D X.history.skeleton (activeSplitTestsV3 X S c false
      (fun ys => splitSourceJet A t false moves (z.val.1 ++ ys ++ z.val.2.2)))
    apply splitRankIntegrable_of_uniform_bound dom A hA c moves t z.val.1 X z.val.2.2
      (activeCall_factor_bound z).1 hM
    · intro u
      have he := hPay t ht (next z (.inl u))
      change |splitSourceJet A t false moves (updatedFactors hB A c z (.inl u)).val| ≤ M at he
      rw [updatedFactors_val] at he
      exact he
    · intro w
      have he := hPay t ht (next z (.inr w))
      change |splitSourceJet A t false moves (updatedFactors hB A c z (.inr w)).val| ≤ M at he
      rw [updatedFactors_val] at he
      exact he
  have hEval := restoredRankStep_boundedAxis (D := D) (L := L) Skel
    (fun z => (activeCall_factor_bound z).1) (fun z => (activeCall_factor_bound z).2) f hF hInt
  let calls (x : AxisFactorLists D L B) := activeCalls [] x.val (by simpa only [List.nil_append] using x.property)
  have hCap (x : AxisFactorLists D L B) : (calls x).length ≤ L := by
    rw [show (calls x).length = x.val.length from activeCalls_length [] x.val _]
    exact factorList_length_le x
  have hSum := boundedAxis_listSum hEval calls hCap
  have hWeighted := hSum.weight (fun _ => incidentVariance D / 2)
    ⟨|incidentVariance D / 2|, abs_nonneg _, fun _ => le_rfl⟩
  have hOne (i : ℕ) (t : ℝ) (z : Θ) : rankedSourceEvaluation D (Skel z) (restoredRankRows (f i t z)) =
      splitEvaluationFor z.val.2.1 (A _ z.val.2.1.history) c false
        (fun ys => axisComponent A moves i t (z.val.1 ++ ys ++ z.val.2.2)) := by
    rw [hRows]
    rfl
  apply boundedAxis_congr_closed hWeighted
  intro i hi t ht z
  change (incidentVariance D / 2) * ((calls z).map (fun a => rankedSourceEvaluation D
    (Skel a) (restoredRankRows (f i t a)))).sum = axisComponent A (c :: moves) i t z.val
  simp only [hOne]
  have hCalls := activeCalls_evaluate (L := L) (B := B) A c [] z.val
    (by simpa only [List.nil_append] using z.property) (axisComponent A moves i t)
  simp only [List.nil_append] at hCalls
  change (incidentVariance D / 2) * ((activeCalls [] z.val _).map _).sum = _
  rw [hCalls]
  by_cases h : i = 0
  · subst i
    rfl
  · simp only [axisComponent, ite_eq_right h, restoredSplitJet]

end SKUpper.Route.MarkedHeat.CubicRestoration
