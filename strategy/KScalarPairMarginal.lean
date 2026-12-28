module
public import KScalarRearranged
public import KScalarTrim
public import KScalarTriangle
public import HeatTrimSelected
public import HeatPrunePairMoment

@[expose] public section

open Set MeasureTheory Paper FRSB SKSharp.Heat Multiset
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

theorem CompactTree.trim_pair_geometry (keep : X → Prop)
    (T U : CompactTree X) (ho : T.orderedForks) {x y : X} (hx : keep x) (hy : keep y)
    (hxt : T.labels.count x=1) (hyt : T.labels.count y=1) (hU : T.trimKeep keep = some U) :
    (T.shareLeaf x y ↔ U.shareLeaf x y) ∧ T.sharedLevel x y = U.sharedLevel x y := by
  let G : GridNodes := ⟨insert 0 (insert 1 T.forkNodes),by simp,by simp⟩
  obtain ⟨B,hB⟩ := CompactTree.GridNodes.embed_root G T
    (fun q hq => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)) ho
  have h0 : G.clock 0 = 1 := by
    rw [← G.clock_one]
    unfold GridNodes.clock GridNodes.upward
    simp only [Nat.sub_zero,Nat.add_sub_cancel,min_self,min_eq_right (Nat.sub_le _ _)]
  exact hB ▸ GridTree.trim_pair_geometry G.clock h0 keep B hx hy
    (by rwa [← GridTree.labels_compact G.clock B,hB]) (by rwa [← GridTree.labels_compact G.clock B,hB]) U (by rwa [hB])

end
end SKSharp.Heat

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def keepPair (x y : X) (z : X) : Bool := decide (z ∈ ({x,y} : Finset X))

theorem keepPair_iff (x y z : X) : keepPair x y z = true ↔ z ∈ ({x,y} : Finset X) := by
  rw [keepPair,decide_eq_true_eq]

mutual
  theorem selectTreeMarks_congr (k l : X → Bool) (T : CompactTree X)
      (h : ∀ z ∈ T.labels, k z = l z) : selectTreeMarks k T = selectTreeMarks l T := by
    cases T with
    | leaf A =>
      change CompactTree.leaf (A.filter (fun z => k z = true)) =
        CompactTree.leaf (A.filter (fun z => l z = true))
      congr 1
      exact Multiset.filter_congr fun z hz => by rw [h z hz]
    | fork q cs =>
      change CompactTree.fork q (selectForestMarks k cs) =
        CompactTree.fork q (selectForestMarks l cs)
      rw [selectForestMarks_congr k l cs h]
  termination_by structural T

  theorem selectForestMarks_congr (k l : X → Bool) (cs : CompactForest X)
      (h : ∀ z ∈ CompactTree.forestLabels cs, k z = l z) :
      selectForestMarks k cs = selectForestMarks l cs := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      change CompactForest.cons (selectTreeMarks k T) (selectForestMarks k ts) =
        CompactForest.cons (selectTreeMarks l T) (selectForestMarks l ts)
      rw [selectTreeMarks_congr k l T (fun z hz => h z (mem_add.mpr (Or.inl hz))),
        selectForestMarks_congr k l ts (fun z hz => h z (mem_add.mpr (Or.inr hz)))]
  termination_by structural cs
end

theorem maskedScalarTree_congr_keep (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (k l : X → Bool) (T : CompactTree X) (h : ∀ z ∈ T.labels, k z = l z) (v : ℝ) :
    maskedScalarTree β μ a k T v = maskedScalarTree β μ a l T v := by
  unfold maskedScalarTree
  rw [selectTreeMarks_congr k l T h]

theorem maskedScalarTree_pair_gamma (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (T : CompactTree X) (ho : T.orderedForks) (hd : T.labels.Nodup)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hS : ¬T.shareLeaf x y) :
    maskedScalarTree β μ 0 (keepPair x y) T 0 = Gamma β μ (T.sharedLevel x y) := by
  let M : Finset X := {x,y}
  have hM : M.Nonempty := Finset.insert_nonempty _ _
  have hm (z : X) (hz : z ∈ M) : z ∈ T.labels := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy
  obtain ⟨U,hU,hUl,_,hUr,_⟩ := T.trim_selected ho hd M hM hm
  have hUx : U.labels = x ::ₘ y ::ₘ 0 := by
    simp [hUl,M,hxy]
  have hg := T.trim_pair_geometry (fun z => z ∈ M) U ho (Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (count_eq_one_of_mem hd hx)
    (count_eq_one_of_mem hd hy) hU
  have hS' : ¬U.shareLeaf x y := fun h => hS (hg.1.mpr h)
  have he := U.reduced_binary hUr hxy hUx hS'
  have hm' : (fun z => keepPair x y z = true) = (fun z => z ∈ M) := by
    funext z
    exact propext (keepPair_iff x y z)
  have h := maskedScalarTree_trim_some β hβ μ (keepPair x y) 0 T U (Deletion.from_strict ho)
      (by rw [hm']; exact hU) 0
  have hV := scalarTreeValue_rearranged β hβ μ he 0 0
  have hP : Spine.pairSlot (U.sharedLevel x y) x y = scalarPairTree x y (U.sharedLevel x y) := rfl
  rw [h,hV,hP,scalarTreeValue_pair β μ 0 _ bot_le,scalarRoot_gradientSquare β hβ μ,← hg.2]

end
end SKSharp.Scalar
