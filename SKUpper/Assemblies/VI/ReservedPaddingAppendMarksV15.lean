module
public import SKUpper.Assemblies.VI.ReservedPaddingAppendMatchV14
public import SKUpper.Assemblies.VI.ReservedNamedKeepVerticesV15
public import SKUpper.Assemblies.VI.ReservedUnaryReceiverMarksV15

@[expose] public section
noncomputable section
open scoped Classical
namespace SKUpper

set_option maxHeartbeats 2000000 in

theorem reservedPaddingAppendMarksAtReceiverV15 {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l}
    (a : TreeAddress J.vertices) (lo : J.skeleton.level (J.skeleton.parent a.1) < a.2)
    (hi : a.2 < J.skeleton.level a.1)
    (pre : ReservedSkeletonRelabelV7 H.skeleton (Subdivision.nativePromotion J a lo hi).after.skeleton)
    (F : AddressedSource D H) (G : AddressedSource D J)
    (hF : CanonicalAppendGeometry F) (hG : CanonicalAppendGeometry G)
    (strict : Bool) (prior : ReservedMatchedMarksV11 strict pre) (next : H.nextMark = J.nextMark)
    (u : WithinMove H.vertices k) (legal : ReservedMoveLegalV4 D H u)
    (paidSites : Subdivision.PaddingMoveAddressesV12 D J.skeleton a.1 a.2 lo hi ((pre.moveTransport (D := D)).move u)) :
    let dropPad := Subdivision.nativePromotion_moveTransportV6 D J a lo hi
    let source := pre.moveTransport.transV10 dropPad
    let u' := source.move u
    ∀ (_paid : ReservedMoveLegalV4 D J u')
      (E : ReservedUnaryAppendReceiverV13 (u'.apply G) a) (_carry : E.CarriesMarksV15)
      (M : ReservedPaddingAppendNamesV12 source.name (u.apply F) (u'.apply G) E.after),
      ReservedMatchedMarksV11 strict M.graph ∧ (u.apply F).after.nextMark = (u'.apply G).after.nextMark := by
  intro dropPad source u' paid E carry M
  let R : ReservedSkeletonRelabelV7 H.skeleton (E.baseV13 lo hi).skeleton := pre
  let A := u.apply F
  let B := E.appendV13 lo hi
  have names (i : Fin k) : M.graph.spin (A.keep.spin i) = B.keep.spin (R.spin i) :=
    (M.old i).trans (E.spinV13 lo hi (pre.spin i)).symm
  let S : ReservedAppendRelabelV8 R A B :=
    ⟨M.graph,reservedNamedKeepVertexV15 R M.graph A.keep B.keep names,names,M.first,M.second⟩
  have finish {x : List (HistoryMark A.after.vertices)} {y : List (HistoryMark ((u'.apply G).after.vertices))}
      (markA : AppendMarks A x) (markY : AppendMarks (u'.apply G) y)
      (eq : x.map (reservedCarryMarkV11 M.graph.vertex) = y.map (reservedCarryMarkV11 E.keep.vertex)) :
      ReservedMatchedMarksV11 strict M.graph ∧ A.after.nextMark = (u'.apply G).after.nextMark := by
    have markB := E.appendMarksV15 carry lo hi markY
    exact ⟨S.matchedMarks_appendV11 strict prior markA markB eq, by rw [markA.1,markY.1,next]⟩
  let drop (b : AddressChoice H.vertices) := dropPad.rank (pre.rankEquiv b)
  have newMark (b : AddressChoice H.vertices) (hb : legalChoice D H.skeleton b)
      (point : Subdivision.point a.1 a.2 (choiceAddress D J.skeleton (drop b)) =
        choiceAddress D (Subdivision.nativePromotion J a lo hi).after.skeleton (pre.rankEquiv b))
      {x : Fin (A.after.vertices+1)} {y : Fin ((u'.apply G).after.vertices+1)}
      (hx : Located A (choiceAddress D H.skeleton b) x)
      (hy : Located (u'.apply G) (choiceAddress D J.skeleton (drop b)) y)
      {n m : ℕ} (nm : n = m) :
      (newChoiceMark n x b).map (reservedCarryMarkV11 M.graph.vertex) =
        (newChoiceMark m y (drop b)).map (reservedCarryMarkV11 E.keep.vertex) := by
    have loc : Located B (R.address (choiceAddress D H.skeleton b)) (E.keep.vertex y) :=
      (point.trans (pre.address_choice D b).symm) ▸ (E.locatedV13 lo hi hy)
    exact reservedPaddedChoiceMarkV15 (D := D) a lo hi pre M.graph.vertex E.keep.vertex
      (S.located_eq (reservedLegalChoice_addressV9 D H.skeleton b hb) hx loc) nm b
  cases u with
  | oldPair i j ne =>
    exact finish (hF.1 i j ne).2.2.2
      (hG.1 (pre.spin i) (pre.spin j) (fun e => ne (pre.spin.injective e))).2.2.2 rfl
  | oldFresh i b =>
    obtain ⟨x,hx,_,_,_,markA⟩ := hF.2.1 i b legal
    obtain ⟨y,hy,_,_,_,markY⟩ := hG.2.1 (pre.spin i) (drop b) paid
    exact finish markA markY (newMark b legal paidSites.2 hx hy next)
  | separate b c =>
    obtain ⟨x,x',hx,hx',_,_,_,_,markA⟩ := hF.2.2.1 b c legal.1 legal.2
    obtain ⟨y,y',hy,hy',_,_,_,_,markY⟩ := hG.2.2.1 (drop b) (drop c) paid.1 paid.2
    refine finish markA markY ((List.map_append ..).trans ((congrArg₂ List.append ?_ ?_).trans
      (List.map_append ..).symm))
    · exact newMark b legal.1 paidSites.1.2 hx hy next
    · exact newMark c legal.2 paidSites.2.2 hx' hy' (congrArg (·+1) next)
  | same b =>
    obtain ⟨x,hx,_,_,_,_,markA⟩ := hF.2.2.2.1 b legal
    obtain ⟨y,hy,_,_,_,_,markY⟩ := hG.2.2.2.1 (drop b) paid
    exact finish markA markY (newMark b legal paidSites.2 hx hy next)
  | branch b w =>
    obtain ⟨x,z,hx,_,timeA,_,_,firstA,_,_,_,markA⟩ :=
      hF.2.2.2.2.1 b w legal.1 legal.2.1 legal.2.2
    obtain ⟨y,z',hy,_,timeY,_,_,firstY,_,_,_,markY⟩ :=
      hG.2.2.2.2.1 (drop b) w paid.1 paid.2.1 paid.2.2
    have timeB : B.after.skeleton.level (E.keep.vertex z') = freeQuantile D w :=
      ((E.keep.same_time _ (Or.inl rfl)).symm.trans
        (congrArg Prod.snd (E.keep.keep_vertex z'))).symm.trans timeY
    have eq := S.future_eq firstA (E.freshExitV13 lo hi firstY) (timeA.trans timeB.symm)
    refine finish markA markY ((List.map_append ..).trans ((congrArg₂ List.append ?_ ?_).trans
      (List.map_append ..).symm))
    · exact newMark b legal.1 paidSites.1.2 hx hy next
    · change ([⟨H.nextMark+1,some w,M.graph.vertex z⟩] : List (HistoryMark E.after.vertices)) =
        [⟨J.nextMark+1,some w,E.keep.vertex z'⟩]
      exact congrArg₂ (fun (n : ℕ) (i : Fin (E.after.vertices+1)) =>
        ([⟨n+1,some w,i⟩] : List (HistoryMark E.after.vertices))) next eq

end SKUpper
