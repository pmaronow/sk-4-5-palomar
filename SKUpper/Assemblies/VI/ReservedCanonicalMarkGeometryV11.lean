module
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
import all SKUpper.Assemblies.VI.ReservedNativePromotionMarksV7
import all SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
namespace SKUpper

theorem reservedSameAncestorLevelV11 {v k : ℕ} {T : MarkedSkeleton v k}
    {x y t : Fin (v+1)} (hx : onAncestry T x t) (hy : onAncestry T y t)
    (e : T.level x = T.level y) : x = y := by
  by_contra h
  rcases ancestry_comparable hx hy with hxy | hyx
  · exact (ancestry_level_lt hxy h).ne e
  · exact (ancestry_level_lt hyx (fun e => h e.symm)).ne e.symm

namespace ReservedAppendRelabelV8

variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton} {A : AddressedAppend H} {B : AddressedAppend J}
    (S : ReservedAppendRelabelV8 R A B)

theorem located_eq {a : TreeAddress H.vertices} {x : Fin (A.after.vertices+1)}
    {y : Fin (B.after.vertices+1)} (ha : legalAddress H.skeleton a)
    (hx : Located A a x) (hy : Located B (R.address a) y) :
    S.geometry.vertex x = y := by
  have hR := (R.legal_address_iff a).2 ha
  have anx : onAncestry A.after.skeleton x (A.keep.vertex a.1) := by
    apply (located_ancestry ha (Or.inl rfl) hx (A.keep.keep_vertex a.1)).2
    exact ⟨ancestry_refl _ _,legal_le_level ha⟩
  have any : onAncestry B.after.skeleton y (B.keep.vertex (R.vertex a.1)) := by
    apply (located_ancestry hR (Or.inl rfl) hy (B.keep.keep_vertex (R.vertex a.1))).2
    exact ⟨ancestry_refl _ _,legal_le_level hR⟩
  have an := (S.geometry.ancestry_iff x (A.keep.vertex a.1)).2 anx
  rw [S.keepVertex] at an
  refine reservedSameAncestorLevelV11 an any ?_
  exact (S.geometry.level x).symm.trans ((located_time ha hx).trans (located_time hR hy).symm)

theorem future_eq {x : Fin (A.after.vertices+1)} {y : Fin (B.after.vertices+1)}
    (hx : FreshExit A x A.first) (hy : FreshExit B y B.first)
    (time : A.after.skeleton.level x = B.after.skeleton.level y) :
    S.geometry.vertex x = y := by
  have ancient {k : ℕ} {H : HistoryTree k} {W : AddressedAppend H}
      {p : Fin (W.after.vertices+1)} (hf : FreshExit W p W.first) :
      onAncestry W.after.skeleton p (W.after.skeleton.terminal W.first) := by
    have h := hf.2
    by_cases atOne : W.after.skeleton.level p = 1
    · rw [ite_eq_left atOne] at h
      rw [h]
      exact ancestry_refl _ _
    · rw [ite_eq_right atOne] at h
      rw [← h.2.1]
      exact ancestry_parent _ _
  have anc := (S.geometry.ancestry_iff x (A.after.skeleton.terminal A.first)).2 (ancient hx)
  rw [S.geometry.terminal,S.first] at anc
  exact reservedSameAncestorLevelV11 anc (ancient hy) ((S.geometry.level x).symm.trans time)

end ReservedAppendRelabelV8

private theorem testedVertex_hasLevelV11 {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    H.skeleton.level (H.testedVertex (i,j)) = pairMeet H.original (i,j) := by
  let c := commonFieldPath H.original.tree (H.original.labels i) (H.original.labels j)
  have gd := (Subdivision.commonFieldPath_geometryV7 H.original.tree (H.original.labels i)
    (H.original.labels j)).1
  exact (Subdivision.commonFieldPath_atVertexV7 H i j).symm.trans (H.contraction.location c _ gd).2

private theorem testedVertex_ancestryV11 {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal i) := by
  obtain ⟨s,hs⟩ := (Subdivision.commonFieldPath_geometryV7 H.original.tree (H.original.labels i)
    (H.original.labels j)).2.1
  have h := contractionAncestry H.contraction _ s
    (hs.symm ▸ Marked.fieldNodeDepth_terminalNode H.original.tree (H.original.labels i))
  rwa [hs,H.contraction.terminals] at h

theorem ReservedSkeletonRelabelV7.testedVertex_eq {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (i j : Fin k) :
    R.vertex (H.testedVertex (i,j)) = J.testedVertex (R.spin i,R.spin j) := by
  have h := (R.ancestry_iff (H.testedVertex (i,j)) (H.skeleton.terminal i)).2
    (testedVertex_ancestryV11 H i j)
  rw [R.terminal] at h
  refine reservedSameAncestorLevelV11 h (testedVertex_ancestryV11 J (R.spin i) (R.spin j)) ?_
  rw [← R.level,testedVertex_hasLevelV11,testedVertex_hasLevelV11]
  have same := R.addressMeet_eq (H.skeleton.terminal i,1) (H.skeleton.terminal j,1)
  change addressMeet J.skeleton (R.vertex (H.skeleton.terminal i),1) (R.vertex (H.skeleton.terminal j),1) = _ at same
  rw [R.terminal,R.terminal] at same
  exact (sameOriginalTerminal_of_contraction H.vertices k H.skeleton H.original ⟨H.contraction⟩ i j).trans
    (same.symm.trans (sameOriginalTerminal_of_contraction J.vertices l J.skeleton J.original
      ⟨J.contraction⟩ (R.spin i) (R.spin j)).symm)

end SKUpper
