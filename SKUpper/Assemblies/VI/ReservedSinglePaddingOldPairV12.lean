module
public import SKUpper.Assemblies.VI.ReservedSubdivisionRelabelV12
public import SKUpper.Assemblies.VI.ReservedSinglePaddingAppendNextV12
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem reservedOldPair_keepRelabelV12 {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) {i j : Fin k}
    (first : A.first = A.keep.spin i) (second : A.second = A.keep.spin j)
    (cover : OnlyAppendVertices A [] []) :
    ∃ R : ReservedSkeletonRelabelV7 H.skeleton A.after.skeleton,
      (∀ x, R.vertex x = A.keep.vertex x) ∧ (∀ x, R.spin x = A.keep.spin x) := by
  have onto : Function.Surjective A.keep.vertex := by
    intro x
    rcases cover x with h | ⟨y,hy,_⟩ | h
    · exact h
    · exact (List.not_mem_nil hy).elim
    · exact (List.not_mem_nil h).elim
  let e := Equiv.ofBijective A.keep.vertex ⟨SourceConstruction.keep_vertex_injective A.keep,onto⟩
  let s := Equiv.ofBijective A.keep.spin ⟨A.keep.spin_injective,oldPair_keepSpin_surjectiveV8 A first second⟩
  have parent (x : Fin (H.vertices+1)) : A.keep.vertex (H.skeleton.parent x) =
      A.after.skeleton.parent (A.keep.vertex x) := by
    by_cases h : x = 0
    · rw [h,H.skeleton.rootParent,keep_root,A.after.skeleton.rootParent]
    · obtain ⟨y,hy⟩ := onto (A.after.skeleton.parent (A.keep.vertex x))
      have nz : A.keep.vertex x ≠ 0 := fun e =>
        h (SourceConstruction.keep_vertex_injective A.keep (e.trans (keep_root A.keep).symm))
      have edge := old_edge_of_child (vertexAddress_legal H.skeleton x) (A.keep.keep_vertex x) nz hy.symm
      exact (congrArg A.keep.vertex edge.2).trans hy
  exact ⟨⟨e,s,keep_root A.keep,parent,fun x => (keep_level A.keep x).symm,A.keep.terminals⟩,
    fun _ => rfl,fun _ => rfl⟩

private theorem reservedOldPair_interiorOwnerV12 {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (R : ReservedSkeletonRelabelV7 H.skeleton A.after.skeleton)
    (verts : ∀ x, R.vertex x = A.keep.vertex x)
    (a : TreeAddress H.vertices) (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2)
    (hi : a.2 < H.skeleton.level a.1) : A.keep.point a = R.address a := by
  have legal : legalAddress H.skeleton a := Or.inr ⟨lo,hi⟩
  let b := A.keep.point a
  have hb : legalAddress A.after.skeleton b := A.keep.legality _ legal
  have bt : b.2 = a.2 := A.keep.same_time _ legal
  have an : onAncestry A.after.skeleton b.1 (A.keep.vertex a.1) := by
    have h := A.keep.ancestry a (vertexAddress H.skeleton a.1) legal (vertexAddress_legal _ _)
    rw [show A.keep.point (vertexAddress H.skeleton a.1) =
      vertexAddress A.after.skeleton (A.keep.vertex a.1) from A.keep.keep_vertex _] at h
    apply ((meet_eq_left hb (vertexAddress_legal _ _)).1 ?_).1
    rw [h,bt]
    exact (meet_eq_left legal (vertexAddress_legal _ _)).2 ⟨ancestry_refl _ _,hi.le⟩
  have eq : b.1 = A.keep.vertex a.1 := by
    by_contra different
    have lt := (legal_le_level hb).trans (ancestry_level_le (ancestry_to_parent an different))
    rw [bt,← verts,← R.parent,← R.level] at lt
    exact lo.not_ge lt
  exact Prod.ext (eq.trans (verts a.1).symm) bt

theorem reservedSinglePaddingOldPairRelabelV12 {D : Trial} {k l : ℕ}
    (H : HistoryTree k) (J : HistoryTree l) (a : TreeAddress J.vertices)
    (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2) (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (i j : Fin k) (ne : i ≠ j) :
    let u := WithinMove.oldPair (v := J.vertices) (pre.spin i) (pre.spin j)
      (fun e => ne (pre.spin.injective e))
    Nonempty (ReservedPaddingAppendNamesV12 pre.spin (F.oldPair i j ne) (u.apply G)
      (reservedCanonicalUnusedSite_promotionV12 G hG u True.intro a lo hi (by
        simp [u,WithinMove.oldSitesV12])).after) := by
  intro u
  let A := F.oldPair i j ne
  let B := u.apply G
  obtain ⟨aFirst,aSecond,coverA,_⟩ := hF.1 i j ne
  obtain ⟨bFirst,bSecond,coverB,_⟩ :=
    hG.1 (pre.spin i) (pre.spin j) (fun e => ne (pre.spin.injective e))
  have ba : B.first = B.keep.spin (pre.spin i) := bFirst
  have bb : B.second = B.keep.spin (pre.spin j) := bSecond
  obtain ⟨RA,_,oldA⟩ := reservedOldPair_keepRelabelV12 A aFirst aSecond coverA
  obtain ⟨RB,verts,oldB⟩ := reservedOldPair_keepRelabelV12 B ba bb coverB
  have pos := reservedOldPair_interiorOwnerV12 B RB verts a lo hi
  have noSite : a ∉ u.oldSitesV12 (D := D) (H := J) := by simp [u,WithinMove.oldSitesV12]
  have proper := reservedCanonicalUnusedSite_interiorV12 G hG u True.intro a lo hi noSite
  obtain ⟨Rpad,rspin⟩ := Subdivision.relabel_atAddressV12 RB a.1 a.2 lo hi (B.keep.point a) pos
    proper.1 proper.2
  let R := RA.symmV12.transV12 (pre.transV12 Rpad)
  have old (x : Fin k) : R.spin (A.keep.spin x) = B.keep.spin (pre.spin x) := by
    change Rpad.spin (pre.spin (RA.spin.symm (A.keep.spin x))) = _
    rw [← oldA,Equiv.symm_apply_apply,rspin,oldB]
  exact ⟨⟨R,old,(congrArg R.spin aFirst).trans ((old i).trans ba.symm),
    (congrArg R.spin aSecond).trans ((old j).trans bb.symm)⟩⟩

theorem reservedSinglePaddingAppendRelabel_of_freshV12
    (fresh : ReservedSinglePaddingFreshAppendRelabelV12Statement) :
    ReservedSinglePaddingAppendRelabelV12Statement := by
  intro D k l H J a lo hi pre F G hF hG omitPad base u _ hu addr u' paid
  cases u with
  | oldPair i j ne =>
    have unused : a ∉ u'.oldSitesV12 (D := D) (H := J) := by
      change a ∉ []
      exact List.not_mem_nil
    rw [dite_eq_right unused]
    exact reservedSinglePaddingOldPairRelabelV12 H J a lo hi pre F G hF hG i j ne
  | oldFresh i b => exact fresh D k l H J a lo hi pre F G hF hG (.oldFresh i b) True.intro hu addr paid
  | separate b c => exact fresh D k l H J a lo hi pre F G hF hG (.separate b c) True.intro hu addr paid
  | same b => exact fresh D k l H J a lo hi pre F G hF hG (.same b) True.intro hu addr paid
  | branch b w => exact fresh D k l H J a lo hi pre F G hF hG (.branch b w) True.intro hu addr paid

end SKUpper
