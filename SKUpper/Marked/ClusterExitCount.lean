module
public import SKUpper.Marked.Cluster
public import SKUpper.Marked.ClusterExitGeometry
public import SKUpper.Marked.ClusterInternal

@[expose] public section
noncomputable section
open scoped BigOperators Classical

namespace SKUpper.Marked

private def nativeValidSteps {k : ℕ} (G : OriginalTree k) (p : List FieldStep) : List FieldStep :=
  [FieldStep.advance,.left,.right].filter (fun s => (fieldNodeDepth G.tree (p++[s])).isSome)

private def nativeExitSteps {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) : List FieldStep :=
  (nativeValidSteps G p).filter (fun s => !(decide (C.point (p++[s]) = C.point p)))

private theorem nativeExitSteps_mem {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) :
    s ∈ nativeExitSteps C p ↔
      (∃ d, fieldNodeDepth G.tree (p++[s]) = some d) ∧
        C.point (p++[s]) ≠ C.point p := by
  simp only [nativeExitSteps,nativeValidSteps,List.mem_filter,Option.isSome_iff_exists,
    Bool.not_eq_true',decide_eq_false_iff_not]
  have h : s ∈ [FieldStep.advance,.left,.right] := by cases s <;> simp
  simp only [h,true_and]

private theorem mem_clusterPaths_iff {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (paths : List (List FieldStep)) (he : ValidEnumeration G paths)
    (i : Fin (v+1)) (p : List FieldStep) :
    p ∈ clusterPaths C i paths ↔ ∃ d, fieldNodeDepth G.tree p = some d ∧ C.point p = (i,T.level i) := by
  rw [clusterPaths,List.mem_filter,he.2]
  simp only [decide_eq_true_eq,Option.isSome_iff_exists,exists_and_right]

private theorem fieldExit_count {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (paths : List (List FieldStep)) (he : ValidEnumeration G paths)
    (i : Fin (v+1)) :
    ((clusterPaths C i paths).map (fun p => (nativeExitSteps C p).length)).sum =
      (Finset.univ.filter (fun j : Fin (v+1) => j ≠ 0 ∧ T.parent j = i)).card := by
  let ps := clusterPaths C i paths
  let E := ps.flatMap (fun p => (nativeExitSteps C p).map (Prod.mk p))
  let js := Finset.univ.filter (fun j : Fin (v+1) => j ≠ 0 ∧ T.parent j = i)
  have hps : ps.Nodup := he.1.filter _
  have hE (e : List FieldStep × FieldStep) : e ∈ E ↔ NativeFieldExit C i e := by
    rcases e with ⟨p,s⟩
    unfold E
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨q,hq,hmem⟩
      obtain ⟨s',hs,heq⟩ := List.mem_map.mp hmem
      cases heq
      obtain ⟨_,_,hqC⟩ := (mem_clusterPaths_iff C paths he i p).mp hq
      obtain ⟨hsD,hsC⟩ := (nativeExitSteps_mem C p s).mp hs
      exact ⟨hsD,hqC,hsC⟩
    · rintro ⟨⟨d,hd⟩,hpC,hsC⟩
      obtain ⟨j,hj,_⟩ := fieldNodeDepth_prefix G.tree p [s] hd
      exact ⟨p,(mem_clusterPaths_iff C paths he i p).mpr ⟨j,hj,hpC⟩,
        List.mem_map.mpr ⟨s,(nativeExitSteps_mem C p s).mpr ⟨⟨d,hd⟩,hsC⟩,rfl⟩⟩
  have hEn : E.Nodup := by
    unfold E
    apply List.nodup_flatMap.mpr
    refine ⟨?_,hps.imp ?_⟩
    · intro p _
      apply List.Nodup.map (fun x y h => congrArg Prod.snd h)
      exact ((show List.Nodup [FieldStep.advance,.left,.right] by decide).filter _).filter _
    · intro p q hne e hep heq
      obtain ⟨s,_,h1⟩ := List.mem_map.mp hep
      obtain ⟨s',_,h2⟩ := List.mem_map.mp heq
      exact hne (congrArg Prod.fst (h1.trans h2.symm))
  have hinj : (E.map (nativeFieldExitTarget C)).Nodup := by
    apply List.Nodup.map_on _ hEn
    intro e he' f hf' h
    exact nativeFieldExit_target_injective C ((hE e).mp he') ((hE f).mp hf') h
  have hperm : List.Perm (E.map (nativeFieldExitTarget C)) js.toList := by
    apply (List.perm_ext_iff_of_nodup hinj (Finset.nodup_toList js)).mpr
    intro j
    rw [List.mem_map,Finset.mem_toList]
    simp only [js,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨e,he',rfl⟩
      exact nativeFieldExit_reducedChild C ((hE e).mp he')
    · rintro ⟨hj,hpar⟩
      obtain ⟨e,he',hej⟩ := reducedChild_has_nativeFieldExit C hj hpar
      exact ⟨e,(hE e).mpr he',hej⟩
  have hlen : E.length = (ps.map (fun p => (nativeExitSteps C p).length)).sum := by
    change (ps.flatMap _).length = _
    simp only [List.length_flatMap,List.length_map]
  simpa only [List.length_map,Finset.length_toList,hlen] using hperm.length_eq

private theorem labelPartition_count {α β : Type} [Fintype α] [DecidableEq β]
    (loc : α → β) (ps : List β) (hn : ps.Nodup) :
    (ps.map (fun p => (Finset.univ.filter (fun a => loc a = p)).card)).sum =
      (Finset.univ.filter (fun a => loc a ∈ ps)).card := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h := List.nodup_cons.mp hn
    let S := Finset.univ.filter (fun a => loc a = p)
    let U := Finset.univ.filter (fun a => loc a ∈ ps)
    have hdis : Disjoint S U := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      exact h.1 (h1 ▸ h2)
    have heq : (Finset.univ.filter (fun a => loc a ∈ p::ps)) = S ∪ U := by
      ext a
      simp [S,U,List.mem_cons]
    rw [heq,Finset.card_union_of_disjoint hdis]
    simp only [List.map_cons,List.sum_cons,S,U,ih h.2]

private def GibbsCount {k : ℕ} (G : OriginalTree k) (p : List FieldStep) : ℕ :=
  (Finset.univ.filter (fun a : Fin k => terminalNode G.tree (G.labels a) = p)).card

private theorem gibbsExit_count {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (paths : List (List FieldStep)) (he : ValidEnumeration G paths)
    (i : Fin (v+1)) :
    ((clusterPaths C i paths).map (GibbsCount G)).sum =
      (Finset.univ.filter (fun a : Fin k => T.terminal a = i)).card := by
  unfold GibbsCount
  have hn : (clusterPaths C i paths).Nodup := he.1.filter _
  rw [labelPartition_count (fun a : Fin k => terminalNode G.tree (G.labels a)) _ hn]
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_clusterPaths_iff C paths he i]
  constructor
  · rintro ⟨_,_,h⟩
    exact congrArg Prod.fst ((C.terminals a).symm.trans h)
  · intro ha
    refine ⟨0,fieldNodeDepth_terminalNode _ _,?_⟩
    rw [C.terminals,← ha,T.ends]

private theorem nativeExit_degree_split {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) :
    nativeChildren G p = internalChildren C p + (nativeExitSteps C p).length + GibbsCount G p := by
  have hpart := List.length_eq_length_filter_add (l := nativeValidSteps G p)
    (fun s => decide (C.point (p++[s]) = C.point p))
  have hl : ((nativeValidSteps G p).filter (fun s => decide (C.point (p++[s]) = C.point p))).length =
      internalChildren C p := by
    simp only [nativeValidSteps,List.filter_filter,internalChildren,Bool.and_comm]
  rw [hl] at hpart
  exact congrArg (fun n => n + GibbsCount G p) hpart

theorem clusterExitCount : ClusterExitCountStatement := by
  intro k v G T C paths he i
  let ps := clusterPaths C i paths
  have hfield := fieldExit_count C paths he i
  have hgibbs := gibbsExit_count C paths he i
  have hsum (xs : List (List FieldStep)) :
      (xs.map (fun p => (nativeChildren G p : ℤ) - (internalChildren C p : ℤ))).sum =
        ((xs.map (fun p => (nativeExitSteps C p).length)).sum : ℤ) +
          ((xs.map (GibbsCount G)).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add]
      have h := nativeExit_degree_split C p
      omega
  change (outgoingCount T i : ℤ) =
    (ps.map (fun p => (nativeChildren G p : ℤ) - (internalChildren C p : ℤ))).sum
  rw [hsum ps,hfield,hgibbs]
  simp only [outgoingCount,Nat.cast_add]

theorem fieldClusterDegree_closed : FieldClusterDegreeStatement :=
  fieldClusterDegree clusterInternalCount clusterExitCount

end SKUpper.Marked
