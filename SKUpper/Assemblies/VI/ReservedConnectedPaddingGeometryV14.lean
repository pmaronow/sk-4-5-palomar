module
public import SKUpper.Assemblies.VI.ReservedPaddingAppendMatchV14
public import SKUpper.Assemblies.VI.ReservedCanonicalPhysicalObservationV10

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

structure ReservedConnectedPaddingGeometryV14 {D : Trial} (A B : ConnectedAppends D 4) where
  first : ReservedMoveTransportV6 D A.base B.base
  oldNames : ∀ i, first.name i = i
  second : ReservedWithinMoveAEV6 D A.base (fun u =>
    ∃ M : ReservedPaddingAppendMatchV14 first.name (u.apply A.first) ((first.move u).apply B.first),
      let T := (M.nextV14 D).moves
      ReservedWithinMoveAEV6 D (u.apply A.first).after (fun v =>
        Nonempty (ReservedPaddingAppendMatchV14 T.name
          (v.apply (A.second u)) ((T.move v).apply (B.second (first.move u))))))

def reservedConnectedPaddingGeometryV14 {D : Trial} (A B : ConnectedAppends D 4)
    (a : TreeAddress B.base.vertices)
    (lo : B.base.skeleton.level (B.base.skeleton.parent a.1) < a.2)
    (hi : a.2 < B.base.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 A.base.skeleton (Subdivision.nativePromotion B.base a lo hi).after.skeleton)
    (names : ∀ i, pre.spin i = i) : ReservedConnectedPaddingGeometryV14 A B where
  first := pre.moveTransport.transV10 (Subdivision.nativePromotion_moveTransportV6 D B.base a lo hi)
  oldNames := names
  second := by
    have first := reservedSinglePaddingAppendMatchV14 D A.base B.base (by decide) (by decide) a lo hi
      pre A.first B.first A.firstGeometry B.firstGeometry
    apply first.mono
    intro u ⟨M⟩
    refine ⟨M,M.ae_nextV14 (A.second u) (B.second _) (A.secondGeometry u) (B.secondGeometry _) ?_ ?_⟩
    · exact Nat.zero_lt_of_lt ((u.apply A.first).keep.spin 0).isLt
    · exact Nat.zero_lt_of_lt (((pre.moveTransport.transV10
        (Subdivision.nativePromotion_moveTransportV6 D B.base a lo hi)).move u).apply B.first
          |>.keep.spin 0).isLt

structure ReservedConnectedSummandGeometryV14 {H J : HistoryTree 4}
    (X : ConnectedSummand H) (Y : ConnectedSummand J) where
  spin : Fin X.arity ≃ Fin Y.arity
  original : ∀ i, spin (X.original i) = Y.original i
  first : (spin X.first.1,spin X.first.2) = Y.first
  second : (spin X.second.1,spin X.second.2) = Y.second
  meets : ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (spin i,spin j)

def ReservedConnectedPaddingGeometryV14.summandV14 {D : Trial} {A B : ConnectedAppends D 4}
    (R : ReservedConnectedPaddingGeometryV14 A B) (u : A.FirstChoice)
    (M : ReservedPaddingAppendMatchV14 R.first.name (u.apply A.first) ((R.first.move u).apply B.first))
    (v : A.SecondChoice u)
    (N : ReservedPaddingAppendMatchV14 (M.nextV14 D).moves.name
      (v.apply (A.second u)) (((M.nextV14 D).moves.move v).apply (B.second (R.first.move u)))) :
    ReservedConnectedSummandGeometryV14 (A.summand u v) (B.summand (R.first.move u) ((M.nextV14 D).moves.move v)) where
  spin := (N.nextV14 D).moves.name
  original := fun i => ((N.nextV14 D).old ((u.apply A.first).keep.spin i)).trans
    (congrArg _ (((M.nextV14 D).old i).trans (congrArg _ (R.oldNames i))))
  first := Prod.ext (((N.nextV14 D).old (u.apply A.first).first).trans (congrArg _ (M.nextV14 D).first))
    (((N.nextV14 D).old (u.apply A.first).second).trans (congrArg _ (M.nextV14 D).second))
  second := Prod.ext (N.nextV14 D).first (N.nextV14 D).second
  meets := (N.nextV14 D).meets

def ReservedConnectedSummandGeometryV14.termRelabelV14 {D : Trial} {strict : Bool} {c : Fin 13}
    {H J : HistoryTree 4} {X : ConnectedSummand H} {Y : ConnectedSummand J}
    (R : ReservedConnectedSummandGeometryV14 X Y)
    (selected : ∀ a b p,
      (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b p = some c) ↔
      (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b p = some c)) :
    ReservedClassTermRelabelV6 D strict c X Y :=
  ⟨R.spin,R.original,R.first,R.second,R.meets,selected,
    reservedPhysicalSummandLaw_of_namesAndMeetsV10 D X Y R.spin R.original R.first R.second R.meets⟩

end SKUpper
