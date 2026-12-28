module
public import SKUpper.Assemblies.VI.ReservedMarkedPaddingMatchV15
public import SKUpper.Assemblies.VI.ReservedConnectedPaddingGeometryV14
public import SKUpper.Assemblies.VI.ReservedInvertibleClassTransportV14

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

theorem ReservedPaddingAppendMatchV14.hasRankInverseV15 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l} {names : Fin k ≃ Fin l}
    {X : AddressedAppend H} {Y : AddressedAppend J} (M : ReservedPaddingAppendMatchV14 names X Y) :
    (M.nextV14 D).moves.HasRankInverseV13 := by
  cases M with
  | matched E => exact E.graph.hasRankInverseV13
  | retained cut lo hi E =>
    exact E.graph.moveTransport.hasRankInverse_transV13
      (Subdivision.nativePromotion_moveTransportV6 D Y.after cut lo hi)
      E.graph.hasRankInverseV13 (Subdivision.nativePromotion_hasRankInverseV13 D Y.after
        (Nat.zero_lt_of_lt Y.first.isLt) cut lo hi)

def reservedInvertibleConnectedSinglePaddingV15 {D : Trial} (A B : ConnectedAppends D 4)
    (a : TreeAddress B.base.vertices)
    (lo : B.base.skeleton.level (B.base.skeleton.parent a.1) < a.2)
    (hi : a.2 < B.base.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 A.base.skeleton (Subdivision.nativePromotion B.base a lo hi).after.skeleton)
    (names : ∀ i, pre.spin i = i) (strict : Bool) (c : Fin 13)
    (prior : ReservedMatchedMarksV11 strict pre) (next : A.base.nextMark = B.base.nextMark) :
    ReservedInvertibleClassTransportV14 D strict c A B := by
  let G := reservedConnectedPaddingGeometryV14 A B a lo hi pre names
  let dropPad := Subdivision.nativePromotion_moveTransportV6 D B.base a lo hi
  refine ⟨G.first,?_,?_⟩
  · exact pre.moveTransport.hasRankInverse_transV13 dropPad pre.hasRankInverseV13
      (Subdivision.nativePromotion_hasRankInverseV13 D B.base (by decide) a lo hi)
  · have hd := reservedSinglePaddingAppendMarkedV15 D A.base B.base (by decide) (by decide)
      a lo hi pre A.first B.first A.firstGeometry B.firstGeometry strict prior next
    apply hd.mono
    intro u ⟨M,marked⟩
    let u' := G.first.move u
    let T := (M.nextV14 D).moves
    refine ⟨T,M.hasRankInverseV15,?_⟩
    have hw := M.ae_nextMarkedV15 (A.second u) (B.second u') (A.secondGeometry u) (B.secondGeometry u')
      (Nat.zero_lt_of_lt ((u.apply A.first).first).isLt)
      (Nat.zero_lt_of_lt ((u'.apply B.first).first).isLt) strict marked
    apply hw.mono
    intro v ⟨N,final⟩
    let v' := T.move v
    let X := A.summand u v
    let Y := B.summand u' v'
    let E := G.summandV14 u M v N
    have code (i : Fin X.arity × Fin X.arity) (j : Fin Y.arity × Fin Y.arity)
        (names : (E.spin i.1,E.spin i.2) = j) :
        reservedOriginCodeV11 strict (X.history.testedOrigin i) =
          reservedOriginCodeV11 strict (Y.history.testedOrigin j) :=
      (N.originCodeV15 (D := D) strict final i.1 i.2).trans
        (congrArg (fun p => reservedOriginCodeV11 strict (Y.history.testedOrigin p)) names)
    have f := code X.first Y.first E.first
    have s := code X.second Y.second E.second
    refine ⟨E.termRelabelV14 (D := D) (c := c) ?_⟩
    intro a b p
    have eq :
        componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b p =
          componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b p := by
      rw [← reservedComponentClass_originCodeV11 strict (X.history.testedOrigin X.first)
        (X.history.testedOrigin X.second) a b p,f,s,reservedComponentClass_originCodeV11]
    exact iff_of_eq (congrArg (· = some c) eq)

end SKUpper
