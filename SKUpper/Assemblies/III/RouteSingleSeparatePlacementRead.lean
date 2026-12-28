module
public import SKUpper.Assemblies.III.RouteSingleSeparateChildRead
public import SKUpper.Assemblies.III.RouteSingleSeparateEmptyRead
public import SKUpper.Assemblies.III.RouteSingleSeparateKeyFactors
import all SKUpper.Route.TaggedMixedChildPlacement
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route.SingleSeparatePlacement

open private taggedCutPairs_mem taggedCutPartSet_some from SKUpper.Route.TaggedMixedChildPlacement

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def Endpoint.BelowTerminal {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H} :
    Endpoint D H V → Prop
  | .old _ => True
  | .fresh b _ _ _ _ _ => (choiceAddress D H.skeleton b).2 < (1 : Level)

private theorem Endpoint.read_outside {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
    (q : Fin (H.vertices+1)) (R : SingleFirstSeparateChildRoster H.skeleton q)
    (E : Endpoint D H V) (x : ℝ) (s : Option (Fin (H.vertices+1))) (hs : s ∈ taggedCutPartSet H.skeleton q)
    (h : ¬ taggedInCutPart H.skeleton q s E.address) :
    E.read (fun i => (R.C i).old D H.skeleton q i 0 x)
      (fun i => (R.C i).rank D H.skeleton q i 0 x) q s = 0 := by
  cases E with
  | old j =>
    cases s with
    | none => rfl
    | some i =>
      exact SingleSeparateChild.old_of_not_on D H.skeleton q i (R.C i)
        (R.fits i ((taggedCutPartSet_some _ _ _).mp hs)) 0 x j h
  | fresh b legal z located f exit =>
    cases s with
    | none =>
      exact ite_eq_right h
    | some i =>
      change ¬onAncestry H.skeleton i (choiceAddress D H.skeleton b).1 at h
      change (R.C i).rank D H.skeleton q i 0 x b = 0
      simp [SingleSeparateChild.rank,h]

private theorem Endpoint.read_at_birth {D : Trial} {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
    (q : Fin (H.vertices+1)) (R : SingleFirstSeparateChildRoster H.skeleton q)
    (inside : H.skeleton.level q < 1) (E : Endpoint D H V) (x : ℝ)
    (h : taggedInCutPart H.skeleton q none E.address) :
    E.read (fun i => (R.C i).old D H.skeleton q i 0 x)
      (fun i => (R.C i).rank D H.skeleton q i 0 x) q none = 1 := by
  cases E with
  | old j =>
    have impossible : (1 : Level) = H.skeleton.level q := congrArg Prod.snd h
    exact (inside.ne impossible.symm).elim
  | fresh b legal z located f exit => exact ite_eq_left h

section Read

variable {D : Trial} (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
  (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
  {k : ℕ} {H : HistoryTree k} {V : AddressedAppend H}
  (q : Fin (H.vertices+1)) (R : SingleFirstSeparateChildRoster H.skeleton q)

include clock flow hN

private theorem child_value (i : Fin (H.vertices+1)) (hi : i ∈ taggedVertexChildren H.skeleton q) (x : ℝ) :
    evalLabels D V.after.original (H.skeleton.level q) x ((R.C i).labels.map V.keep.spin) =
      (R.C i).value D H.skeleton q i x := by
  let G := V.after.original
  let Q := varianceMap D ∘ G.level
  let a := varianceMap D (H.skeleton.level q)
  have hFit := R.fits i hi
  cases hr : R.C i with
  | empty => exact scalarOccupiedForkTree_empty_eval D clock flow hN Q a x G.tree
  | one j => exact scalarOccupiedForkTree_one_eval D clock flow hN Q G.tree (G.labels (V.keep.spin j)) a x
  | two l r =>
    rw [hr] at hFit
    exact twoChild_value clock flow hN V q i hi l r hFit x

private theorem child_endpoint (i : Fin (H.vertices+1)) (hi : i ∈ taggedVertexChildren H.skeleton q)
    (E : Endpoint D H V) (inside : taggedInCutPart H.skeleton q (some i) E.address)
    (below : E.BelowTerminal) (x : ℝ) :
    evalLabels D V.after.original (H.skeleton.level q) x (((R.C i).labels.map V.keep.spin) ++ [E.label]) =
      E.read (fun i => (R.C i).old D H.skeleton q i 0 x)
        (fun i => (R.C i).rank D H.skeleton q i 0 x) q (some i) := by
  cases E with
  | old j => exact oldChild_read clock flow hN V q i hi R j inside x
  | fresh b legal z located f exit =>
    exact freshChild_read clock flow hN V q i hi (R.C i) (R.fits i hi) b legal below z located f exit inside x

theorem occurrenceProduct_eq_bilinear
    (E : Fin 2 → Endpoint D H V) (s : Fin 2 → Option (Fin (H.vertices+1)))
    (hp : (s 0,s 1) ∈ taggedCutPairs H.skeleton q)
    (atPart : ∀ r, taggedInCutPart H.skeleton q (s r) (E r).address)
    (below : ∀ r, (E r).BelowTerminal)
    (pair : pairMeet V.after.original ((E 0).label,(E 1).label) = H.skeleton.level q)
    (interior : H.skeleton.level q < 1) (x : ℝ) :
    let e := fun i => (R.C i).value D H.skeleton q i x
    let m := scalarColumnGradient D (varianceMap D (H.skeleton.level q)) x
    let old := fun i => (R.C i).old D H.skeleton q i 0 x
    let rank := fun i => (R.C i).rank D H.skeleton q i 0 x
    (∏ h : Fin (H.vertices+1) ⊕ Fin 2, evalLabels D V.after.original (H.skeleton.level q) x
      ((occurrenceLabels E).filter (fun l => decide (occurrenceKey R E s l = h)))) =
      currentChildBilinear H.skeleton q e m ((E 0).read old rank q) ((E 1).read old rank q) := by
  intro e m old rank
  let T := H.skeleton
  let G := V.after.original
  let C := taggedVertexChildren T q
  let B := fun h => evalLabels D G (T.level q) x
    ((occurrenceLabels E).filter (fun l => decide (occurrenceKey R E s l = h)))
  let F := fun r => (E r).read old rank q
  let read := fun i => if s 0 = some i then F 0 (s 0) else if s 1 = some i then F 1 (s 1) else e i
  have contacts := roleKey_eq_iff_strict q R E s hp atPart pair interior
  have hm := (taggedCutPairs_mem T q (s 0,s 1)).mp hp
  have sector (i : Fin (H.vertices+1)) (hi : i ∈ C) : B (.inl i) = read i := by
    have perm := continuingBucket_perm R E s contacts interior i hi
    refine (evalLabels_perm D G (T.level q) x perm).trans ?_
    have h (r : Fin 2) (e : s r = some i) : taggedInCutPart T q (some i) (E r).address := e ▸ atPart r
    by_cases left : s 0 = some i
    · have right : s 1 ≠ some i := fun eq => (hm.2.2.resolve_left (by simp [left])) (left.trans eq.symm)
      simp only [read,ite_eq_left left,ite_eq_right right,List.append_nil]
      have e := child_endpoint clock flow hN q R i hi (E 0) (h 0 left) (below 0) x
      rw [left]
      exact e
    · by_cases right : s 1 = some i
      · simp only [read,ite_eq_right left,ite_eq_left right,List.append_nil]
        have e := child_endpoint clock flow hN q R i hi (E 1) (h 1 right) (below 1) x
        rw [right]
        exact e
      · simpa only [read,ite_eq_right left,ite_eq_right right,List.append_nil] using
          child_value (V := V) clock flow hN q R i hi x
  have off (i : Fin (H.vertices+1)) (hi : i ∉ C) : B (.inl i) = 1 := by
    change evalLabels D G (T.level q) x _ = 1
    rw [offChildrenBucket_nil R E s contacts interior hp i hi]
    exact scalarOccupiedForkTree_empty_eval D clock flow hN (varianceMap D ∘ G.level)
      (varianceMap D (T.level q)) x G.tree
  have childProd : (∏ i : Fin (H.vertices+1), B (.inl i)) = ∏ i ∈ C, read i :=
    (Finset.prod_subset (Finset.subset_univ C) (fun i _ hi => off i hi)).symm.trans
      (Finset.prod_congr rfl sector)
  have birth (r : Fin 2) : B (.inr r) = if s r = none then m else 1 := by
    change evalLabels D G (T.level q) x _ = _
    rw [birthBucket_eq R E s contacts interior r]
    by_cases b : s r = none
    · rw [ite_eq_left b,ite_eq_left b]
      exact scalarOccupiedForkTree_one_eval D clock flow hN _ G.tree (G.labels (E r).label) _ x
    · rw [ite_eq_right b,ite_eq_right b]
      exact scalarOccupiedForkTree_empty_eval D clock flow hN _ _ x G.tree
  have atBirth (r : Fin 2) (h : s r = none) : F r (s r) = 1 := by
    rw [h]
    exact (E r).read_at_birth q R interior x (h ▸ atPart r)
  change (∏ h, B h) = currentChildBilinear T q e m (F 0) (F 1)
  rw [Fintype.prod_sum_type,Fin.prod_univ_two,childProd,birth 0,birth 1,
    currentChildBilinear_at_cut_pair T q e m (F 0) (F 1) (E 0).address (E 1).address (s 0,s 1)
      hp (atPart 0) (atPart 1) (fun i hi h => (E 0).read_outside q R x i hi h)
      (fun i hi h => (E 1).read_outside q R x i hi h)]
  exact currentChildWeight_eq_replacedFactors C e m (F 0 (s 0)) (F 1 (s 1)) (s 0) (s 1)
    (fun i eq => (taggedCutPartSet_some _ _ _).mp (eq ▸ hm.1))
    (fun i eq => (taggedCutPartSet_some _ _ _).mp (eq ▸ hm.2.1))
    hm.2.2 (atBirth 0) (atBirth 1)

end Read

end SKUpper.Route.SingleSeparatePlacement
