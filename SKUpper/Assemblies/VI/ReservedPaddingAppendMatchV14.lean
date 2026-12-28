module
public import SKUpper.Assemblies.VI.ReservedSinglePaddingFreshRelabelV13

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

inductive ReservedPaddingAppendMatchV14 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (names : Fin k ≃ Fin l) (X : AddressedAppend H) (Y : AddressedAppend J) where
  | matched (rel : ReservedPaddingAppendNamesV12 names X Y Y.after)
  | retained (cut : TreeAddress Y.after.vertices)
      (lo : Y.after.skeleton.level (Y.after.skeleton.parent cut.1) < cut.2)
      (hi : cut.2 < Y.after.skeleton.level cut.1)
      (rel : ReservedPaddingAppendNamesV12 names X Y (Subdivision.nativePromotion Y.after cut lo hi).after)

namespace ReservedPaddingAppendMatchV14

variable {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
  {names : Fin k ≃ Fin l} {X : AddressedAppend H} {Y : AddressedAppend J}

def nextV14 (D : Trial) :
    ReservedPaddingAppendMatchV14 names X Y → ReservedPaddingNextRankV12 (D := D) names X Y
  | .matched E => ⟨E.graph.moveTransport,E.old,E.first,E.second,E.meetsV12⟩
  | .retained cut lo hi E =>
    let omitPad := Subdivision.nativePromotion_moveTransportV6 D Y.after cut lo hi
    ⟨E.graph.moveTransport.transV10 omitPad,E.old,E.first,E.second,
      fun i j => (E.meetsV12 i j).trans
        (Subdivision.nativePromotion_pairMeetV6 Y.after cut lo hi (E.graph.spin i) (E.graph.spin j)).symm⟩

end ReservedPaddingAppendMatchV14

theorem reservedSinglePaddingAppendMatchV14 (D : Trial) {k l : ℕ}
    (H : HistoryTree k) (J : HistoryTree l) (hk : 0 < k) (hl : 0 < l)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G) :
    let omitPad := Subdivision.nativePromotion_moveTransportV6 D J a lo hi
    let base := pre.moveTransport.transV10 omitPad
    ReservedWithinMoveAEV6 D H (fun u => Nonempty
      (ReservedPaddingAppendMatchV14 base.name (u.apply F) ((base.move u).apply G))) := by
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
    Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) (u'.apply G) (u'.apply G).after)
    else Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) (u'.apply G)
      (reservedCanonicalUnusedSite_promotionV12 G hG u' paid a lo hi site).after)) at each
  by_cases used : a ∈ u'.oldSitesV12 (D := D) (H := J)
  · rw [dite_eq_left used] at each
    exact each.map (fun E => .matched E)
  · rw [dite_eq_right used] at each
    let Y := u'.apply G
    have interior := reservedCanonicalUnusedSite_interiorV12 G hG u' paid a lo hi used
    exact each.map (fun E => .retained (Y.keep.point a) interior.1 interior.2 E)

theorem ReservedPaddingAppendMatchV14.ae_nextV14 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} {names : Fin k ≃ Fin l}
    {X : AddressedAppend H} {Y : AddressedAppend J} (M : ReservedPaddingAppendMatchV14 names X Y)
    (F : AddressedSource D X.after) (G : AddressedSource D Y.after)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (hk : 0 < X.arity) (hl : 0 < Y.arity) :
    let T := (M.nextV14 D).moves
    ReservedWithinMoveAEV6 D X.after (fun v => Nonempty
      (ReservedPaddingAppendMatchV14 T.name (v.apply F) ((T.move v).apply G))) := by
  cases M with
  | matched E =>
    apply (reservedWithinMove_ae_legalV9 D X.after hk).mono
    intro v hv
    let W := reservedCanonicalMoveRelabelV9 E.graph F G hF hG v hv
    exact ⟨.matched ⟨W.geometry,W.keepSpin,W.first,W.second⟩⟩
  | retained cut lo hi E =>
    exact reservedSinglePaddingAppendMatchV14 D X.after Y.after hk hl cut lo hi E.graph F G hF hG

end SKUpper
