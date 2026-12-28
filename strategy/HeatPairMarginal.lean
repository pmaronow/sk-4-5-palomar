module
public import HeatPairCost
public import HeatPairPrune
public import HeatJointRestriction

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape SKSharp.Thermal Signed

theorem prune_idempotent {X : Type} (keep : X → Prop) (h : ℕ) (A : Tree X h) :
    prune keep h (prune keep h A) = prune keep h A := by
  induction h with
  | zero =>
    change ((A.filter keep).filter keep) = A.filter keep
    rw [filter_filter]
    exact filter_congr (fun _ _ => and_self_iff)
  | succ h ih =>
    induction A using Multiset.induction_on with
    | empty => simp [prune,trim]
    | cons B A ihA =>
      rw [show prune keep (h+1) (B ::ₘ A) = graft (prune keep h B) (prune keep (h+1) A) from trim_cons ..]
      unfold graft
      split_ifs with he
      · exact ihA
      · rw [show prune keep (h+1) (prune keep h B ::ₘ prune keep (h+1) A) =
            graft (prune keep h (prune keep h B)) (prune keep (h+1) (prune keep (h+1) A)) from trim_cons ..,
            ih B,ihA,graft,ite_eq_right he]

namespace CompactShape

variable {X S : Type} [Inhabited S]

def namedPairShape (x y : X) : CompactShape X := .fork (.cons (.leaf (x ::ₘ 0)) (.cons (.leaf (y ::ₘ 0)) .nil))

theorem namedPair_read_left {x y : X} (hxy : x≠y) (σ : Outcome S (namedPairShape x y)) :
    readName (namedPairShape x y) σ x = σ.1 := by
  apply readName_of_occurs
  · simp [namedPairShape,shapeLabels,forestShapeLabels,hxy]
  · exact Or.inl ⟨mem_cons_self ..,rfl⟩

theorem namedPair_read_right {x y : X} (hxy : x≠y) (σ : Outcome S (namedPairShape x y)) :
    readName (namedPairShape x y) σ y = σ.2.1 := by
  apply readName_of_occurs
  · simp [namedPairShape,shapeLabels,forestShapeLabels,hxy.symm]
  · exact Or.inr (Or.inl ⟨mem_cons_self ..,rfl⟩)

end CompactShape

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n) (G : GridLaw) {X : Type}

set_option backward.isDefEq.respectTransparency false in

theorem grid_pair_jointValue (hFloor : G.floor=Q.floor) {x y : X} (hxy : x≠y) (A : Tree X (G.steps+2))
    (hx : (labels (G.steps+2) A).count x=1) (hy : (labels (G.steps+2) A).count y=1)
    {j : ℕ} (hj : 0<j) (hp : PairAt x y (G.steps+2) A j) (F : Configuration (n+1) → Configuration (n+1) → ℝ) :
    let M : Finset X := {x,y}
    let P := Q.schedule G
    P.jointValue (fun _ _ => 1) M (fun a => F (readAssignment a x) (readAssignment a y)) 1 A 0 =
      (P.actualCascade (X := X) (fun _ _ => 1) 1).rootNormalizer P.rootIndex *
        ∫ z, F z.1 z.2.1 ∂spinLaw Q.physicalModel G.profile Q.floor pairStarShape (G.clock j,((),((),()))) := by
  let M : Finset X := {x,y}
  let P := Q.schedule G
  let H : Assignment (Configuration (n+1)) M → ℝ := fun a => F (readAssignment a x) (readAssignment a y)
  let keep : X → Prop := fun z => z=x ∨ z=y
  let q := G.clock j
  let Z := (P.actualCascade (X := X) (fun _ _ => 1) 1).rootNormalizer P.rootIndex
  have hn : (fun z : X => z∈M) = keep := funext fun z => propext (by simp [M,keep])
  obtain ⟨t,ht,hT⟩ := hp.prune_pair_grid hxy hj (retained_pair x y hxy _ A hx hy) G.clock
  have he : prune (fun z => z∈M) P.rootIndex A = prune (fun z => z∈M) P.rootIndex t.expand := by
    rw [hn,ht,prune_idempotent]
  have hct (z : X) (hz : z∈M) : (labels P.rootIndex t.expand).count z=1 := by
    rw [ht,labels_prune]
    rcases (show keep z from hn ▸ hz) with rfl|rfl
    · simpa [count_filter] using hx
    · simpa [count_filter] using hy
  let obs : EndpointObservable (n+1) X := fun s _ z => H (readNames M s z)
  have hEndpoint :
      P.jointValue (fun _ _ => 1) M H 1 t.expand 0 =
        Z*endpointValue Q.physicalModel G.profile Q.floor id obs (t.compact G.clock) := by
    rw [P.full_joint_endpoint Q.beta_pos.ne' Q.time_range.2 t M H hct]
    rw [show P.floor = Q.floor from hFloor]
    change Z*(∫ z, H (readNames M (GridTree.shape t) z) ∂spinLaw Q.physicalModel
      (Paper.parisiSchemeMeasure G.scheme) Q.floor (GridTree.shape t) (GridTree.clockTuple (schemeClock G.scheme) t)) = _
    rw [G.scheme_profile, G.schemeClock_eq, ← GridTree.realize_clockTuple (q := G.clock),
      endpointValue_ordered _ _ _ _ _ _ _ (GridTree.ordered_clockTuple G.clock_antitone t 0 (G.clock _).property.1)]
    simp only [mapClocks_id]
    rfl
  have hIntegral : endpointValue Q.physicalModel G.profile Q.floor id obs (t.compact G.clock) =
      ∫ z, F z.1 z.2.1 ∂spinLaw Q.physicalModel G.profile Q.floor pairStarShape (q,((),((),()))) := by
    rw [hT]
    change endpointValue Q.physicalModel G.profile Q.floor id obs
      (realize (namedPairShape x y) (q,((),((),())))) = _
    rw [endpointValue_ordered _ _ _ _ _ _ _ (show clockOrdered 0 (namedPairShape x y) (q,((),((),()))) from
      ⟨q.property.1,trivial,trivial,trivial⟩)]
    change (∫ z, H (readNames M (namedPairShape x y) z) ∂
      spinLaw Q.physicalModel G.profile Q.floor pairStarShape (q,((),((),())))) = _
    apply integral_congr_ae
    filter_upwards [] with z
    unfold H
    rw [read_mem _ (show x∈M by simp [M]),read_mem _ (show y∈M by simp [M])]
    change F (readName (namedPairShape x y) z x) (readName (namedPairShape x y) z y) = _
    rw [namedPair_read_left hxy,namedPair_read_right hxy]
  change P.jointValue (fun _ _ => 1) M H 1 A 0 = _
  rw [P.jointValue_one_prune H 1 he,hEndpoint,hIntegral]

end CompactRow
end
end SKSharp.Heat
