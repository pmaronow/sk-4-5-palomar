module
public import SKUpper.Assemblies.VI.ReservedCanonicalPaddingReceiverV12
public import SKUpper.Assemblies.VI.ReservedProtectedStrictReferenceV10

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

structure ReservedPaddingAppendNamesV12 {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l}
    (names : Fin k ≃ Fin l) (X : AddressedAppend H) (Y : AddressedAppend J) (V : HistoryTree Y.arity) where
  graph : ReservedSkeletonRelabelV7 X.after.skeleton V.skeleton
  old : ∀ i, graph.spin (X.keep.spin i) = Y.keep.spin (names i)
  first : graph.spin X.first = Y.first
  second : graph.spin X.second = Y.second

def ReservedSinglePaddingAppendRelabelOnV12 (row : ∀ v k : ℕ, WithinMove v k → Prop) : Prop :=
  ∀ (D : Trial) (k l : ℕ) (H : HistoryTree k) (J : HistoryTree l)
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J),
    CanonicalAppendGeometry F → ∀ H₂ : CanonicalAppendGeometry G,
    let omitPad := Subdivision.nativePromotion_moveTransportV6 D J a lo hi
    let base := pre.moveTransport.transV10 omitPad
    ∀ (u : WithinMove H.vertices k), row H.vertices k u → ReservedMoveLegalV4 D H u →
      Subdivision.PaddingMoveAddressesV12 D J.skeleton a.1 a.2 lo hi ((pre.moveTransport (D := D)).move u) →
      let u' := base.move u
      ∀ paid : ReservedMoveLegalV4 D J u',
        let X := u.apply F
        let Y := u'.apply G
        if site : a ∈ u'.oldSitesV12 (D := D) (H := J) then
          Nonempty (ReservedPaddingAppendNamesV12 base.name X Y Y.after)
        else Nonempty (ReservedPaddingAppendNamesV12 base.name X Y
          (reservedCanonicalUnusedSite_promotionV12 G H₂ u' paid a lo hi site).after)

def ReservedSinglePaddingAppendRelabelV12Statement : Prop :=
  ReservedSinglePaddingAppendRelabelOnV12 (fun _ _ _ => True)

def WithinMove.hasFreshV12 {v k : ℕ} : WithinMove v k → Prop
  | .oldPair .. => False
  | _ => True

def ReservedSinglePaddingFreshAppendRelabelV12Statement : Prop :=
  ReservedSinglePaddingAppendRelabelOnV12 (fun _ _ u => u.hasFreshV12)

end SKUpper
