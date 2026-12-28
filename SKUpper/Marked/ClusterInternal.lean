module
public import SKUpper.Marked.Cluster
public import SKUpper.Marked.ClusterInternalPaths

@[expose] public section
noncomputable section
open scoped Classical

namespace SKUpper.Marked

private def clusterChildren {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) : List (List FieldStep) :=
  (([FieldStep.advance,.left,.right].filter (fun s =>
    (fieldNodeDepth G.tree (p ++ [s])).isSome && decide (C.point (p ++ [s]) = C.point p)))).map
    (fun s => p ++ [s])

private theorem clusterChildren_nodup {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) : (clusterChildren C p).Nodup := by
  unfold clusterChildren
  apply List.Nodup.map
  · intro a b h
    simpa using List.append_inj_right' h (by simp)
  · exact (show List.Nodup [FieldStep.advance,.left,.right] by decide).filter _

private theorem clusterChildren_mem {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p z : List FieldStep) :
    z ∈ clusterChildren C p ↔ ∃ s d, p ++ [s] = z ∧
      fieldNodeDepth G.tree z = some d ∧ C.point z = C.point p := by
  unfold clusterChildren
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    have hs' := (List.mem_filter.mp hs).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp hs'.1
    exact ⟨s,d,rfl,hd,hs'.2⟩
  · rintro ⟨s,d,rfl,hd,hc⟩
    apply List.mem_map.mpr
    refine ⟨s,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · cases s <;> simp
    · simp [hd,hc]

private theorem clusterPaths_mem {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (paths : List (List FieldStep)) (he : ValidEnumeration G paths)
    (i : Fin (v+1)) (p : List FieldStep) :
    p ∈ clusterPaths C i paths ↔ ∃ d, fieldNodeDepth G.tree p = some d ∧ C.point p = (i,T.level i) := by
  rw [clusterPaths,List.mem_filter,he.2]
  simp only [decide_eq_true_eq, Option.isSome_iff_exists, exists_and_right]

theorem cluster_has_entrance {k v : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (paths : List (List FieldStep)) (he : ValidEnumeration G paths)
    (i : Fin (v+1)) :
    ∃ root ∈ clusterPaths C i paths,
      (∀ p ∈ clusterPaths C i paths, root.length ≤ p.length) ∧
      ∀ p ∈ clusterPaths C i paths, ∃ b, p = root ++ b := by
  let ps := clusterPaths C i paths
  have hm (p : List FieldStep) := clusterPaths_mem C paths he i p
  obtain ⟨q,d,hq,hqC⟩ := C.onto i
  have hn : ps.toFinset.Nonempty := ⟨q,List.mem_toFinset.mpr ((hm q).mpr ⟨d,hq,hqC⟩)⟩
  obtain ⟨root,hr,hrmin⟩ := ps.toFinset.exists_min_image List.length hn
  have hr' : root ∈ ps := List.mem_toFinset.mp hr
  have hmin : ∀ p ∈ ps, root.length ≤ p.length :=
    fun p hp => hrmin p (List.mem_toFinset.mpr hp)
  refine ⟨root,hr',hmin,?_⟩
  obtain ⟨j,hroot,hrootC⟩ := (hm root).mp hr'
  intro p hp
  obtain ⟨e,hp',hpC⟩ := (hm p).mp hp
  obtain ⟨c,a,b,l,hra,hpb,hc,hclj,_⟩ := C.zeroOnly root p j e hroot hp' (hrootC.trans hpC.symm)
  have hca : C.point (c++a) = C.point c :=
    prefix_sameLevel_samePoint C c a hc (hra ▸ hroot) hclj
  have hcC : C.point c = (i,T.level i) := hca.symm.trans (hra ▸ hrootC)
  have hcMem := (hm c).mpr ⟨l,hc,hcC⟩
  have hLen : root.length = c.length + a.length := by rw [hra,List.length_append]
  have hAnc : a.length = 0 := by
    have := hmin c hcMem
    omega
  have ha : a = [] := List.length_eq_zero_iff.mp hAnc
  have hrC : root = c := by simpa only [ha,List.append_nil] using hra
  exact ⟨b, hpb.trans (congrArg (fun p' => p' ++ b) hrC.symm)⟩

theorem clusterInternalCount : ClusterInternalCountStatement := by
  intro k v G T C paths he i
  let ps := clusterPaths C i paths
  let cs := ps.flatMap (clusterChildren C)
  have hm (p : List FieldStep) := clusterPaths_mem C paths he i p
  have hn : ps.Nodup := he.1.filter _
  obtain ⟨root,hroot,hmin,hprefix⟩ := cluster_has_entrance C paths he i
  have hchildren (z : List FieldStep) : z ∈ cs ↔ z ∈ ps ∧ z ≠ root := by
    unfold cs
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,hchild⟩
      obtain ⟨s,d,hs,hd,hc⟩ := (clusterChildren_mem C p z).mp hchild
      obtain ⟨_,_,hpC⟩ := (hm p).mp hp
      refine ⟨(hm z).mpr ⟨d,hd,hc.trans hpC⟩,?_⟩
      intro hzr
      have hlen := congrArg List.length (hs.trans hzr)
      simp only [List.length_append,List.length_singleton] at hlen
      have := hmin p hp
      omega
    · rintro ⟨hz,hzr⟩
      obtain ⟨b,hb⟩ := hprefix z hz
      have hb0 : b ≠ [] := by
        intro hnil
        exact hzr (by simpa only [hnil,List.append_nil] using hb)
      let p := root ++ b.dropLast
      let s := b.getLast hb0
      have heq : p ++ [s] = z := by
        change (root ++ b.dropLast) ++ [b.getLast hb0] = z
        rw [List.append_assoc,List.dropLast_append_getLast hb0,hb]
      obtain ⟨d,hd,hzC⟩ := (hm z).mp hz
      obtain ⟨j,hj,hrC⟩ := (hm root).mp hroot
      obtain ⟨e,he,hpC⟩ := between_samePoint C root b.dropLast [s] hj (heq.symm ▸ hd)
        ((heq.symm ▸ hzC).trans hrC.symm)
      exact ⟨p,(hm p).mpr ⟨e,he,hpC.trans hrC⟩,
        (clusterChildren_mem C p z).mpr ⟨s,d,heq,hd,hzC.trans (hpC.trans hrC).symm⟩⟩
  have hcs : cs.Nodup := by
    unfold cs
    apply List.nodup_flatMap.mpr
    refine ⟨(fun p _ => clusterChildren_nodup C p), hn.imp ?_⟩
    intro p q hne z hz hz'
    obtain ⟨s,d,hps,_,_⟩ := (clusterChildren_mem C p z).mp hz
    obtain ⟨t,e,hqt,_,_⟩ := (clusterChildren_mem C q z).mp hz'
    exact hne (List.append_inj_left' (hps.trans hqt.symm) (by simp))
  have hrootNot : root ∉ cs := fun h => ((hchildren root).mp h).2 rfl
  have hperm : List.Perm (root::cs) ps := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hrootNot,hcs⟩) hn).mpr
    intro z
    simp only [List.mem_cons,hchildren z]
    exact ⟨fun h => h.elim (fun hz => hz ▸ hroot) And.left,
      fun h => if heq : z = root then Or.inl heq else Or.inr ⟨h,heq⟩⟩
  have hlen : cs.length = (ps.map (internalChildren C)).sum := by
    change (ps.flatMap (clusterChildren C)).length = _
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [clusterChildren,List.length_map,internalChildren]
  change (ps.map (internalChildren C)).sum + 1 = ps.length
  rw [← hlen]
  exact hperm.length_eq

end SKUpper.Marked
