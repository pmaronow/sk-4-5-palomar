module
public import SKUpper.Assemblies.VI.ReservedPaddingAppendMarksV15
public import SKUpper.Assemblies.VI.ReservedNativePromotionMarksV7

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

def ReservedPaddingAppendMatchV14.MarkedV15 {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} {names : Fin k ≃ Fin l}
    {X : AddressedAppend H} {Y : AddressedAppend J} (strict : Bool) :
    ReservedPaddingAppendMatchV14 names X Y → Prop
  | .matched E => ReservedMatchedMarksV11 strict E.graph ∧ X.after.nextMark = Y.after.nextMark
  | .retained _ _ _ E => ReservedMatchedMarksV11 strict E.graph ∧ X.after.nextMark = Y.after.nextMark

theorem reservedSinglePaddingAppendMarkedV15 (D : Trial) {k l : ℕ}
    (H : HistoryTree k) (J : HistoryTree l) (hk : 0 < k) (hl : 0 < l)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (strict : Bool) (prior : ReservedMatchedMarksV11 strict pre) (next : H.nextMark = J.nextMark) :
    let omitPad := Subdivision.nativePromotion_moveTransportV6 D J a lo hi
    let base := pre.moveTransport.transV10 omitPad
    ReservedWithinMoveAEV6 D H (fun u =>
      ∃ M : ReservedPaddingAppendMatchV14 base.name (u.apply F) ((base.move u).apply G),
        M.MarkedV15 strict) := by
  intro omitPad base
  have addr := pre.moveTransport.ae_pull (Subdivision.nativePromotion_moveAddressesV12 D J hl a lo hi)
  apply ReservedWithinMoveAEV6.of_and (reservedWithinMove_ae_legalV9 D H hk) addr
  intro u hu points
  let u' := base.move u
  have paid : ReservedMoveLegalV4 D J u' := by
    change ReservedMoveLegalV4 D J ((pre.moveTransport.transV10 omitPad).move u)
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact Subdivision.paddingMoveAddresses_legalV12 D J a lo hi _ points
  have each := reservedSinglePaddingAppendRelabelV13 D k l H J a lo hi pre F G hF hG u True.intro hu points paid
  change (if site : a ∈ u'.oldSitesV12 (D := D) (H := J) then
    Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) ((u').apply G) ((u').apply G).after)
    else Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) ((u').apply G)
      (reservedCanonicalUnusedSite_promotionV12 G hG u' paid a lo hi site).after)) at each
  by_cases used : a ∈ u'.oldSitesV12 (D := D) (H := J)
  · rw [dite_eq_left used] at each
    obtain ⟨M⟩ := each
    obtain ⟨j,hj⟩ := (reservedCanonicalInterior_vertex_iff_usedV12 G hG u' paid a lo hi).2 used
    exact ⟨.matched M, reservedPaddingAppendMarksAtReceiverV15 a lo hi pre F G hF hG strict prior
      next u hu points paid (.usedV13 j hj) (ReservedUnaryAppendReceiverV13.used_marksV15 j hj) M⟩
  · rw [dite_eq_right used] at each
    obtain ⟨M⟩ := each
    let Y := u'.apply G
    have interior := reservedCanonicalUnusedSite_interiorV12 G hG u' paid a lo hi used
    let ha : legalAddress J.skeleton a := Or.inr ⟨lo,hi⟩
    exact ⟨.retained (Y.keep.point a) interior.1 interior.2 M,
      reservedPaddingAppendMarksAtReceiverV15 a lo hi pre F G hF hG strict prior
        next u hu points paid (.unusedV13 ha interior.1 interior.2)
        (ReservedUnaryAppendReceiverV13.unused_marksV15 ha interior.1 interior.2) M⟩

theorem ReservedPaddingAppendMatchV14.ae_nextMarkedV15 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} {names : Fin k ≃ Fin l}
    {X : AddressedAppend H} {Y : AddressedAppend J} (M : ReservedPaddingAppendMatchV14 names X Y)
    (F : AddressedSource D X.after) (G : AddressedSource D Y.after)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (hk : 0 < X.arity) (hl : 0 < Y.arity) (strict : Bool) (marked : M.MarkedV15 strict) :
    let T := (M.nextV14 D).moves
    ReservedWithinMoveAEV6 D X.after (fun v =>
      ∃ N : ReservedPaddingAppendMatchV14 T.name (v.apply F) ((T.move v).apply G),
        N.MarkedV15 strict) := by
  cases M with
  | matched E =>
    apply (reservedWithinMove_ae_legalV9 D X.after hk).mono
    intro v hv
    let W := reservedCanonicalMoveRelabelV9 E.graph F G hF hG v hv
    exact ⟨.matched ⟨W.geometry,W.keepSpin,W.first,W.second⟩,
      reservedCanonicalAppendMarksV11 E.graph F G hF hG strict marked.1 marked.2 v hv W⟩
  | retained cut lo hi E =>
    exact reservedSinglePaddingAppendMarkedV15 D X.after Y.after hk hl cut lo hi E.graph
      F G hF hG strict marked.1 marked.2

theorem reservedMatchedMarks_originCodeV15 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (S : ReservedSkeletonRelabelV7 H.skeleton J.skeleton) (strict : Bool)
    (marks : ReservedMatchedMarksV11 strict S) (i j : Fin k) :
    reservedOriginCodeV11 strict (H.testedOrigin (i,j)) =
      reservedOriginCodeV11 strict (J.testedOrigin (S.spin i,S.spin j)) := by
  rw [reservedTestedOrigin_codeV11,reservedTestedOrigin_codeV11,← S.testedVertex_eq i j]
  exact congrArg (fun o => o.getD .unmarked) (marks (H.testedVertex (i,j)))

theorem ReservedPaddingAppendMatchV14.originCodeV15 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} {names : Fin k ≃ Fin l}
    {X : AddressedAppend H} {Y : AddressedAppend J} (M : ReservedPaddingAppendMatchV14 names X Y)
    (strict : Bool) (marked : M.MarkedV15 strict) (i j : Fin X.arity) :
    reservedOriginCodeV11 strict (X.after.testedOrigin (i,j)) =
      reservedOriginCodeV11 strict (Y.after.testedOrigin ((M.nextV14 D).moves.name i,(M.nextV14 D).moves.name j)) := by
  cases M with
  | matched E => exact reservedMatchedMarks_originCodeV15 E.graph strict marked.1 i j
  | retained cut lo hi E =>
    exact (reservedMatchedMarks_originCodeV15 E.graph strict marked.1 i j).trans
      (congrArg (reservedOriginCodeV11 strict)
        (Subdivision.nativePromotion_testedOriginV7 Y.after cut lo hi (E.graph.spin i,E.graph.spin j)))

end SKUpper
