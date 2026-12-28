module
public import SKUpper.Statements.VI.ReservedSinglePaddingAppendRelabelV12
public import SKUpper.Assemblies.VI.ReservedConnectedTransportCompositionV12
public import SKUpper.Joint.ContractedMeets

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem Subdivision.paddingMoveAddresses_legalV12 (D : Trial) {l : ℕ} (J : HistoryTree l)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1) (u : WithinMove (J.vertices+1) l)
    (addr : PaddingMoveAddressesV12 D J.skeleton a.1 a.2 lo hi u) :
    ReservedMoveLegalV4 D J ((nativePromotion_moveTransportV6 D J a lo hi).move u) := by
  cases u with
  | oldPair => exact True.intro
  | oldFresh => exact addr.1
  | separate => exact ⟨addr.1.1,addr.2.1⟩
  | same => exact addr.1
  | branch => exact ⟨addr.1.1,addr.2.1,addr.2.2⟩

theorem ReservedPaddingAppendNamesV12.meetsV12 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    {names : Fin k ≃ Fin l} {X : AddressedAppend H} {Y : AddressedAppend J} {V : HistoryTree Y.arity}
    (E : ReservedPaddingAppendNamesV12 names X Y V) (i j : Fin X.arity) :
    pairMeet X.after.original (i,j) = pairMeet V.original (E.graph.spin i,E.graph.spin j) := by
  have same := E.graph.addressMeet_eq (X.after.skeleton.terminal i,1) (X.after.skeleton.terminal j,1)
  change addressMeet V.skeleton (E.graph.vertex (X.after.skeleton.terminal i),1)
    (E.graph.vertex (X.after.skeleton.terminal j),1) = _ at same
  rw [E.graph.terminal,E.graph.terminal] at same
  exact (sameOriginalTerminal_of_contraction X.after.vertices X.arity X.after.skeleton X.after.original
    ⟨X.after.contraction⟩ i j).trans (same.symm.trans
      (sameOriginalTerminal_of_contraction V.vertices Y.arity V.skeleton V.original
        ⟨V.contraction⟩ (E.graph.spin i) (E.graph.spin j)).symm)

structure ReservedPaddingNextRankV12 {D : Trial} {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (names : Fin k ≃ Fin l) (X : AddressedAppend H) (Y : AddressedAppend J) where
  moves : ReservedMoveTransportV6 D X.after Y.after
  old : ∀ i, moves.name (X.keep.spin i) = Y.keep.spin (names i)
  first : moves.name X.first = Y.first
  second : moves.name X.second = Y.second
  meets : ∀ i j, pairMeet X.after.original (i,j) = pairMeet Y.after.original (moves.name i,moves.name j)

theorem reservedSinglePaddingAppendNext_of_relabelV12
    (relabeled : ReservedSinglePaddingAppendRelabelV12Statement)
    (D : Trial) {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l) (hk : 0 < k) (hl : 0 < l)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G) :
    let omitPad := Subdivision.nativePromotion_moveTransportV6 D J a lo hi
    let base := pre.moveTransport.transV10 omitPad
    ReservedWithinMoveAEV6 D H (fun u => Nonempty
      (ReservedPaddingNextRankV12 (D := D) base.name (u.apply F) ((base.move u).apply G))) := by
  intro omitPad base
  have addr := pre.moveTransport.ae_pull (Subdivision.nativePromotion_moveAddressesV12 D J hl a lo hi)
  apply ReservedWithinMoveAEV6.of_and (reservedWithinMove_ae_legalV9 D H hk) addr
  intro u hu addresses
  have paid : ReservedMoveLegalV4 D J (base.move u) := by
    change ReservedMoveLegalV4 D J ((pre.moveTransport.transV10 omitPad).move u)
    rw [ReservedMoveTransportV6.trans_moveV12]
    exact Subdivision.paddingMoveAddresses_legalV12 D J a lo hi _ addresses
  have each := relabeled D k l H J a lo hi pre F G hF hG u True.intro hu addresses paid
  change (if site : a ∈ (base.move u).oldSitesV12 (D := D) (H := J) then
    Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) ((base.move u).apply G) ((base.move u).apply G).after)
    else Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) ((base.move u).apply G)
      (reservedCanonicalUnusedSite_promotionV12 G hG (base.move u) paid a lo hi site).after)) at each
  by_cases used : a ∈ (base.move u).oldSitesV12 (D := D) (H := J)
  · rw [dite_eq_left used] at each
    obtain ⟨E⟩ := each
    exact ⟨⟨E.graph.moveTransport,E.old,E.first,E.second,E.meetsV12⟩⟩
  · rw [dite_eq_right used] at each
    obtain ⟨E⟩ := each
    let M := reservedCanonicalUnusedSite_rankTransportV12 G hG (base.move u) paid a lo hi used
    refine ⟨⟨E.graph.moveTransport.transV10 M,E.old,E.first,E.second,?_⟩⟩
    intro i j
    let Y := (base.move u).apply G
    let cut := Y.keep.point a
    have interior := reservedCanonicalUnusedSite_interiorV12 G hG (base.move u) paid a lo hi used
    exact (E.meetsV12 i j).trans
      (Subdivision.nativePromotion_pairMeetV6 Y.after cut interior.1 interior.2 (E.graph.spin i) (E.graph.spin j)).symm

end SKUpper
