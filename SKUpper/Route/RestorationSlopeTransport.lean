module
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
public import SKUpper.Route.SplitIndependentRankKernel
import SKUpper.MarkedAdapters.RankedRecordFubiniV5
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
import SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
namespace SKUpper.Route.RestorationSlope
open Marked.IncidentSpatial (scaleRankedV5 rankedSourceEvaluation_scaleV5)

open private packetTerminalIntegral_relabel from
  SKUpper.W.K_III_2_4_paired_rest_endpoint_V6_4aef076a8571.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem skeleton_meets {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (i j : Fin k) :
    pairMeet H.original (i,j) = pairMeet J.original (R.spin i,R.spin j) := by
  have h := R.addressMeet_eq (H.skeleton.terminal i,1) (H.skeleton.terminal j,1)
  change addressMeet J.skeleton (R.vertex (H.skeleton.terminal i),1)
    (R.vertex (H.skeleton.terminal j),1) = _ at h
  rw [R.terminal,R.terminal] at h
  exact (sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j).trans
    (h.symm.trans (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩
      (R.spin i) (R.spin j)).symm)

theorem insertedValue_eq_of_appendRelabel {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {X Y : SplitRawTreeTest D}
    {R : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton}
    {A : AddressedAppend X.history} {B : AddressedAppend Y.history}
    (M : ReservedAppendRelabelV8 R A B)
    (hs : ∀ σ, X.scalarTest (σ ∘ R.spin) = Y.scalarTest σ)
    (hr : ∀ σ, X.restTest (σ ∘ R.spin) = Y.restTest σ)
    (color : Fin 2) (full : Bool) (t : ℝ) :
    (X.insert A color full).value t = (Y.insert B color full).value t := by
  let e := M.geometry.spin
  have he₁ : e A.first = B.first := M.first
  have he₂ : e A.second = B.second := M.second
  have hMeet : pairMeet A.after.original (A.first,A.second) =
      pairMeet B.after.original (B.first,B.second) := by
    simpa only [e, M.first, M.second] using skeleton_meets M.geometry A.first A.second
  have inserted {P : SourceTest D X.arity} {Q : SourceTest D Y.arity}
      (h : ∀ σ, P (σ ∘ R.spin) = Q σ) (F : Level → SourceSpin D → SourceSpin D → ℝ)
      (ζ : SourceParameters) :
      originalTestValue D ζ A.after.original (insertedTest A P F) =
        originalTestValue D ζ B.after.original (insertedTest B Q F) := by
    let hR := (Marked.physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1 ζ
    apply packetTerminalIntegral_relabel _ hR _ _ e (skeleton_meets M.geometry)
    intro σ
    have hkeep : (σ ∘ e) ∘ A.keep.spin = (σ ∘ B.keep.spin) ∘ R.spin := by
      funext i
      exact congrArg σ (M.keepSpin i)
    change P ((σ ∘ e) ∘ A.keep.spin) * F (pairMeet A.after.original (A.first,A.second))
        (σ (e A.first)) (σ (e A.second)) =
      Q (σ ∘ B.keep.spin) * F (pairMeet B.after.original (B.first,B.second)) (σ B.first) (σ B.second)
    rw [hkeep, h, hMeet, he₁, he₂]
  simp only [SplitRawTreeTest.value, SplitRawTreeTest.insert]
  rw [inserted hs, inserted hr]

private def identityRelabel {k : ℕ} (H : HistoryTree k) :
    ReservedSkeletonRelabelV7 H.skeleton H.skeleton :=
  ⟨Equiv.refl _, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem mapMove_identity {k : ℕ} (H : HistoryTree k) (v : WithinMove H.vertices k) :
    v.mapNamesV6 (identityRelabel H).spin (identityRelabel H).rankEquiv = v := by
  have h (a : AddressChoice H.vertices) : (identityRelabel H).rankEquiv a = a := by
    rcases a with a | ⟨a,w⟩ <;> rfl
  have hs (i : Fin k) : (identityRelabel H).spin i = i := rfl
  cases v <;> simp only [WithinMove.mapNamesV6,h,hs]

theorem withinInsert_eq_of_source {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (X : SplitRawTreeTest D) (positive : 0 < X.arity)
    (A B : AddressedSource D X.history) (hA : CanonicalAppendGeometry A)
    (hB : CanonicalAppendGeometry B) (color : Fin 2) (full : Bool) (t : ℝ) :
    withinMoveIntegral (D := D) X.history (fun v => (X.insert (v.apply A) color full).value t) =
      withinMoveIntegral (D := D) X.history (fun v => (X.insert (v.apply B) color full).value t) := by
  let R := identityRelabel X.history
  apply ReservedWithinMoveAEV6.integral_congr
  apply (reservedWithinMove_ae_legalV9 D X.history positive).mono
  intro v hv
  let M := reservedCanonicalMoveRelabelV9 R A B hA hB v hv
  have he := insertedValue_eq_of_appendRelabel dom M (fun _ => rfl) (fun _ => rfl) color full t
  rw [mapMove_identity X.history v] at he
  exact he

def evaluate {D : Trial} (X : SplitRawTreeTest D) (A : AddressedSource D X.history)
    (color : Fin 2) (full : Bool) (t : ℝ) : ℝ :=
  withinMoveIntegral (D := D) X.history (fun v => (X.insert (v.apply A) color full).value t) +
    D.s * (X.value t * ∫ w, (splitIndependentRawTest D (A.independent w) color full).value t ∂freeRanks D.s)

private def listValue {D : Trial} (t : ℝ) (ys : List (SplitRawTreeTest D)) : ℝ :=
  (ys.map (fun y => y.value t)).prod

private theorem evaluate_eq {D : Trial} (X : SplitRawTreeTest D) (A : AddressedSource D X.history)
    (color : Fin 2) (full : Bool) (t : ℝ) :
    splitEvaluationFor X A color full (listValue t) = evaluate X A color full t := by
  simp only [splitEvaluationFor, listValue, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, evaluate, withinMoveIntegral, rankedSourceEvaluation, WithinMove.apply,
    integral_const_mul, integral_zero, mul_zero, add_zero]

private theorem splitEvaluationFor_const_mul {D : Trial} (X : SplitRawTreeTest D)
    (A : AddressedSource D X.history) (color : Fin 2) (full : Bool) (b : ℝ)
    (receive : List (SplitRawTreeTest D) → ℝ) :
    splitEvaluationFor X A color full (fun ys => b * receive ys) =
      b * splitEvaluationFor X A color full receive := by
  unfold splitEvaluationFor
  rw [← rankedSourceEvaluation_scaleV5]
  have old (i j : Fin X.arity) :
      b * (if h : i ≠ j then receive [X.insert (A.oldPair i j h) color full] else 0) =
        if h : i ≠ j then b * receive [X.insert (A.oldPair i j h) color full] else 0 := by
    by_cases h : i ≠ j <;> simp [h]
  simp only [scaleRankedV5,old]

theorem splitJet_one_eq {D : Trial} (choices : SourceChoices D)
    (X : SplitRawTreeTest D) (color : Fin 2) (full : Bool) (t : ℝ) :
    splitSourceJet choices t full [color] [X] =
      incidentVariance D / 2 * evaluate X (choices X.arity X.history) color full t := by
  change incidentVariance D / 2 *
    (splitEvaluationFor X (choices X.arity X.history) color full
      (fun ys => listValue t (ys ++ [])) + 0) = _
  simp only [List.append_nil,add_zero,evaluate_eq]

theorem splitJet_two_eq {D : Trial} (choices : SourceChoices D)
    (X Y : SplitRawTreeTest D) (color : Fin 2) (full : Bool) (t : ℝ) :
    splitSourceJet choices t full [color] [X,Y] =
      incidentVariance D / 2 *
        (Y.value t * evaluate X (choices X.arity X.history) color full t +
         X.value t * evaluate Y (choices Y.arity Y.history) color full t) := by
  change incidentVariance D / 2 *
    (splitEvaluationFor X (choices X.arity X.history) color full (fun ys => listValue t (ys ++ [Y])) +
      (splitEvaluationFor Y (choices Y.arity Y.history) color full
        (fun ys => listValue t (X :: (ys ++ []))) + 0)) = _
  have hX (ys : List (SplitRawTreeTest D)) : listValue t (ys ++ [Y]) = Y.value t * listValue t ys := by
    simp only [listValue,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    exact mul_comm _ _
  have hY (ys : List (SplitRawTreeTest D)) : listValue t (X :: (ys ++ [])) = X.value t * listValue t ys := by
    simp [listValue]
  simp_rw [hX,hY,splitEvaluationFor_const_mul,evaluate_eq,add_zero]

end SKUpper.Route.RestorationSlope
