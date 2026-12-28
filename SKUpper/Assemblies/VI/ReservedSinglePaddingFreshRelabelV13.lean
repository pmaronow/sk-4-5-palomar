module
public import SKUpper.Assemblies.VI.ReservedUnaryAppendReceiverV13
public import SKUpper.Assemblies.VI.ReservedSinglePaddingOldPairV12
public import SKUpper.Assemblies.VI.ReservedOldFreshSiteRelabelV13
public import SKUpper.Assemblies.VI.ReservedFutureSiteRelabelV13

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

set_option maxHeartbeats 2000000 in

theorem reservedSinglePaddingFreshRelabelV13 :
    ReservedSinglePaddingFreshAppendRelabelV12Statement := by
  intro D k l H J a lo hi pre F G hF hG omitPad base u fresh legal paidSites u' paid
  have build (E : ReservedUnaryAppendReceiverV13 (u'.apply G) a) :
      Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) (u'.apply G) E.after) := by
    let R : ReservedSkeletonRelabelV7 H.skeleton (E.baseV13 lo hi).skeleton := pre
    let A := u.apply F
    let B := E.appendV13 lo hi
    have finish (S : ReservedAppendRelabelV8 R A B) :
        Nonempty (ReservedPaddingAppendNamesV12 base.name (u.apply F) (u'.apply G) E.after) := by
      refine ⟨⟨S.geometry,?_ ,S.first,S.second⟩⟩
      exact fun i => (S.keepSpin i).trans (E.spinV13 lo hi (pre.spin i))
    let drop (b : AddressChoice H.vertices) := omitPad.rank (pre.rankEquiv b)
    let addr (b : AddressChoice H.vertices) := choiceAddress D H.skeleton b
    have haddr {b : AddressChoice H.vertices}
        (h : Subdivision.point a.1 a.2 (choiceAddress D J.skeleton (drop b)) =
          choiceAddress D (Subdivision.nativePromotion J a lo hi).after.skeleton (pre.rankEquiv b)) :
        Subdivision.point a.1 a.2 (choiceAddress D J.skeleton (drop b)) = R.address (addr b) :=
      h.trans (pre.address_choice D b).symm
    cases u with
    | oldPair i j ne =>
      exact False.elim fresh
    | oldFresh i b =>
      obtain ⟨v,hv,oldA,exitA,coverA,_⟩ := hF.2.1 i b legal
      obtain ⟨z,hz,oldY,exitY,coverY,_⟩ := hG.2.1 (pre.spin i) (drop b) paid
      have loc := E.locatedV13 lo hi hz
      have cut := haddr paidSites.2
      rw [cut] at loc
      have coverB : OnlyAppendVertices B [R.address (addr b)] [B.after.skeleton.terminal B.second] := by
        exact E.coverNamedV13 lo hi _ _ coverY _ _
          (congrArg (fun t => [t]) cut.symm)
          (congrArg (fun t => [t]) (E.terminalV13 (G.oldFresh (pre.spin i) (drop b)).second))
      exact finish (reservedOldFreshSiteRelabelV13 R A B i (addr b)
        (reservedLegalChoice_addressV9 D H.skeleton b legal) v (E.keep.vertex z) hv loc oldA
        (oldY.trans (E.spinV13 lo hi (pre.spin i)).symm) exitA (E.freshExitV13 lo hi exitY)
        coverA coverB)
    | separate b c =>
      obtain ⟨v,v',hv,hv',eA,eA',dA,coverA,_⟩ := hF.2.2.1 b c legal.1 legal.2
      obtain ⟨z,z',hz,hz',eY,eY',dY,coverY,_⟩ := hG.2.2.1 (drop b) (drop c) paid.1 paid.2
      have lb := E.locatedV13 lo hi hz
      have lc := E.locatedV13 lo hi hz'
      have cb := haddr paidSites.1.2
      have cc := haddr paidSites.2.2
      rw [cb] at lb
      rw [cc] at lc
      have coverB : OnlyAppendVertices B [R.address (addr b),R.address (addr c)]
          [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] := by
        let Y := G.separate (drop b) (drop c)
        exact E.coverNamedV13 lo hi _ _ coverY _ _
          (congrArg₂ (fun s t => [s,t]) cb.symm cc.symm)
          (congrArg₂ (fun s t => [s,t]) (E.terminalV13 Y.first) (E.terminalV13 Y.second))
      exact finish (reservedTwoOldSiteRelabelV9 R A B (addr b) (addr c)
        (reservedLegalChoice_addressV9 D H.skeleton b legal.1)
        (reservedLegalChoice_addressV9 D H.skeleton c legal.2) v v' (E.keep.vertex z) (E.keep.vertex z')
        hv hv' lb lc eA eA' (E.freshExitV13 lo hi eY) (E.freshExitV13 lo hi eY')
        dA (E.distinctV13 lo hi dY) coverA coverB)
    | same b =>
      obtain ⟨v,hv,eA,eA',dA,coverA,_⟩ := hF.2.2.2.1 b legal
      obtain ⟨z,hz,eY,eY',dY,coverY,_⟩ := hG.2.2.2.1 (drop b) paid
      have lb := E.locatedV13 lo hi hz
      have cb := haddr paidSites.2
      rw [cb] at lb
      have coverB : OnlyAppendVertices B [R.address (addr b)]
          [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] := by
        let Y := G.same (drop b)
        exact E.coverNamedV13 lo hi _ _ coverY _ _
          (congrArg (fun t => [t]) cb.symm)
          (congrArg₂ (fun s t => [s,t]) (E.terminalV13 Y.first) (E.terminalV13 Y.second))
      have h := reservedLegalChoice_addressV9 D H.skeleton b legal
      exact finish (reservedTwoOldSiteRelabelV9 R A B (addr b) (addr b) h h
        v v (E.keep.vertex z) (E.keep.vertex z) hv hv lb lb
        eA eA' (E.freshExitV13 lo hi eY) (E.freshExitV13 lo hi eY') dA (E.distinctV13 lo hi dY)
        (onlyAppendVertices_repeatSiteV9 coverA) (onlyAppendVertices_repeatSiteV9 coverB))
    | branch b w =>
      obtain ⟨v,z,hv,offA,timeA,_,parA,eA,eA',dA,coverA,_⟩ :=
        hF.2.2.2.2.1 b w legal.1 legal.2.1 legal.2.2
      obtain ⟨v',z',hv',offY,timeY,_,parY,eY,eY',dY,coverY,_⟩ :=
        hG.2.2.2.2.1 (drop b) w paid.1 paid.2.1 paid.2.2
      have lb := E.locatedV13 lo hi hv'
      have cb := haddr paidSites.1.2
      rw [cb] at lb
      have coverB : OnlyAppendVertices B [R.address (addr b)]
          [E.keep.vertex z',B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second] := by
        let Y := G.branch (drop b) w
        exact E.coverNamedV13 lo hi _ _ coverY _ _
          (congrArg (fun t => [t]) cb.symm)
          (congrArg₂ (fun s t => [E.keep.vertex z',s,t]) (E.terminalV13 Y.first) (E.terminalV13 Y.second))
      have timeB : B.after.skeleton.level (E.keep.vertex z') = freeQuantile D w :=
        ((E.keep.same_time _ (Or.inl rfl)).symm.trans
          (congrArg Prod.snd (E.keep.keep_vertex z'))).symm.trans timeY
      have parB := (E.outsideParent z' offY).trans (congrArg E.keep.vertex parY)
      exact finish (reservedFutureSiteRelabelV13 R A B (addr b)
        (reservedLegalChoice_addressV9 D H.skeleton b legal.1)
        v z (E.keep.vertex v') (E.keep.vertex z') hv lb offA (E.outsideV13 lo hi offY)
        (freeQuantile D w) timeA timeB parA parB
        eA eA' (E.freshExitV13 lo hi eY) (E.freshExitV13 lo hi eY')
        dA (E.distinctV13 lo hi dY) coverA coverB)
  intro X Y
  split
  · rename_i used
    obtain ⟨j,hj⟩ := (reservedCanonicalInterior_vertex_iff_usedV12 G hG u' paid a lo hi).2 used
    exact build (.usedV13 j hj)
  · rename_i unused
    have interior := reservedCanonicalUnusedSite_interiorV12 G hG u' paid a lo hi unused
    exact build (.unusedV13 (Or.inr ⟨lo,hi⟩) interior.1 interior.2)

theorem reservedSinglePaddingAppendRelabelV13 : ReservedSinglePaddingAppendRelabelV12Statement :=
  reservedSinglePaddingAppendRelabel_of_freshV12 reservedSinglePaddingFreshRelabelV13

end SKUpper
