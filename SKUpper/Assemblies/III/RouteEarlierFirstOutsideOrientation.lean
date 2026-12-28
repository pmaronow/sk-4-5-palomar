module
public import SKUpper.Assemblies.III.RouteEarlierFirstOutsideSwap
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import SKUpper.Marked.GenealogyShared
import all SKUpper.Assemblies.III.RouteEarlierFirstOutsideSwap
import all SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Marked.GenealogyProtected

public section
noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper SKUpper.Marked
open scoped Classical

namespace SKUpper.Route.EarlierFirstOutsideOrientation

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem commonPath_symm {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : commonFieldPath T a b = commonFieldPath T b a := by
  induction T with
  | leaf => rfl
  | advance T ih => simp only [commonFieldPath, ih]
  | fork T U ihT ihU => cases a <;> cases b <;> simp only [commonFieldPath, ihT, ihU]

private def reverseFirst {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) : ConnectedSummand H :=
  {X with first := X.first.swap}

private theorem orderedFirstLaw_eq {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H) :
    physicalSummandLaw D (reverseFirst X) 2 3 = physicalSummandLaw D X 2 3 := by
  unfold physicalSummandLaw observedTreeLaw
  apply congrArg (fun read => (rawLaw (physicalRow D) X.history.original.level X.history.original.tree).map read)
  funext z
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  fin_cases i
  · rfl
  · let G := X.history.original
    let a := X.first.1
    let b := X.first.2
    change fieldAlong (physicalRow D) G.level G.tree (G.labels b) 0 z.2 (pairMeet G (b,a)) =
      fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 z.2 (pairMeet G (a,b))
    rw [show pairMeet G (a,b) = pairMeet G (b,a) from Marked.meetLevel_commV3 _ _ _ _]
    exact fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree (G.labels b)
      (G.labels a) 0 z.2 _ le_rfl
  · rfl

private theorem orderedFirstScalar_eq {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H) :
    scalarSourceCumulant D (reverseFirst X) 0 1 = scalarSourceCumulant D X 0 1 := by
  have hm (B : Finset (Fin 3)) : scalarPairMoment D (reverseFirst X) 0 1 B = scalarPairMoment D X 0 1 B := by
    unfold scalarPairMoment
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => Finset.prod_congr rfl fun j _ => ?_
    fin_cases j
    · rfl
    · exact mul_comm _ _
    · rfl
  simp only [scalarSourceCumulant, hm]

private theorem orderedFirstOrigin_eq {H : HistoryTree 4} (X : ConnectedSummand H) :
    X.history.testedOrigin (reverseFirst X).first = X.history.testedOrigin X.first := by
  have h : X.history.testedVertex (reverseFirst X).first = X.history.testedVertex X.first := by
    unfold HistoryTree.testedVertex
    rw [show commonFieldPath X.history.original.tree
      (X.history.original.labels (reverseFirst X).first.1)
      (X.history.original.labels (reverseFirst X).first.2) =
      commonFieldPath X.history.original.tree (X.history.original.labels X.first.1)
        (X.history.original.labels X.first.2) from commonPath_symm _ _ _]
  simp only [HistoryTree.testedOrigin, h]

private theorem orderedFirstProjected_eq {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (a b : OverlapPart) :
    physicalComponentMoment (D := D) q (reverseFirst X) a b .projected =
      physicalComponentMoment (D := D) q X a b .projected := by
  have hMeet : pairMeet X.history.original (X.first.2,X.first.1) = pairMeet X.history.original X.first :=
    Marked.meetLevel_commV3 _ _ _ _
  have hOverlap (s t : Configuration D.N) : overlap D.N t s = overlap D.N s t := by
    simp only [overlap, mul_comm]
  unfold physicalComponentMoment
  rw [orderedFirstLaw_eq]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change _ * physicalPairPart D X.history.original (reverseFirst X).first y.1 y.2.1 (y.2.2 1) a * _ = _
  cases a <;> simp only [physicalPairPart, physicalProtectedPart, reverseFirst, Prod.swap, hMeet, hOverlap]

private theorem orderedFirstPayoff_eq {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) :
    strictOriginalThermalPayoffV6 D q 2 (reverseFirst X) = strictOriginalThermalPayoffV6 D q 2 X := by
  have hFirst : (reverseFirst X).history.testedOrigin (reverseFirst X).first =
      X.history.testedOrigin X.first := orderedFirstOrigin_eq X
  have hSecond : (reverseFirst X).history.testedOrigin (reverseFirst X).second =
      X.history.testedOrigin X.second := rfl
  unfold strictOriginalThermalPayoffV6
  simp only [hFirst, hSecond, orderedFirstScalar_eq, EarlierFirstOutsideSwap.classTwoParts,
    orderedFirstProjected_eq]

private def reverseAppend {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H) : AddressedAppend H :=
  { U with
    first := U.second
    second := U.first
    distinct := U.distinct.symm
    exhaustive := fun i => by
      rcases U.exhaustive i with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h) }

private def reverseOldSource {D : Trial} {k : ℕ} {H : HistoryTree k}
    (S : AddressedSource D H) : AddressedSource D H :=
  {S with oldPair := fun i j h => reverseAppend (S.oldPair j i h.symm)}

private theorem reverseOldGeometry {D : Trial} {k : ℕ} {H : HistoryTree k}
    (S : AddressedSource D H) (hS : CanonicalAppendGeometry S) :
    CanonicalAppendGeometry (reverseOldSource S) := by
  refine ⟨?_,hS.2⟩
  intro i j h
  obtain ⟨h₁,h₂,hV,hM⟩ := hS.1 j i h.symm
  exact ⟨h₂,h₁,hV,hM⟩

private def reverseOldRows {D : Trial} (A : ConnectedAppends D 4) : ConnectedAppends D 4 where
  base := A.base
  first := reverseOldSource A.first
  firstGeometry := reverseOldGeometry A.first A.firstGeometry
  second := fun u => by
    cases u with
    | oldPair i j h => exact A.second (.oldPair j i h.symm)
    | oldFresh i b => exact A.second (.oldFresh i b)
    | separate b c => exact A.second (.separate b c)
    | same b => exact A.second (.same b)
    | branch b w => exact A.second (.branch b w)
  secondGeometry := fun u => by
    cases u with
    | oldPair i j h => exact A.secondGeometry (.oldPair j i h.symm)
    | oldFresh i b => exact A.secondGeometry (.oldFresh i b)
    | separate b c => exact A.secondGeometry (.separate b c)
    | same b => exact A.secondGeometry (.same b)
    | branch b w => exact A.secondGeometry (.branch b w)

theorem oldPair_order_eq {D : Trial} (A : ConnectedAppends D 4) (q : Level)
    (clock : VarianceClockGeometry D) (scalar : AdmissibleRow (responseScalarRow D))
    (i j : Fin 4) (hne : i ≠ j) :
    withinMoveIntegral (D := D) ((WithinMove.oldPair i j hne).apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand (.oldPair i j hne) v)) =
    withinMoveIntegral (D := D) ((WithinMove.oldPair j i hne.symm).apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand (.oldPair j i hne.symm) v)) := by
  let B := reverseOldRows A
  let u : A.FirstChoice := .oldPair i j hne
  let w : A.FirstChoice := .oldPair j i hne.symm
  let R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton :=
    ⟨Equiv.refl _,Equiv.refl _,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have hu : ReservedMoveLegalV4 D A.base u := trivial
  let first := reservedCanonicalFirstRelabelV9 A B R u hu
  let V := first.geometry.moveTransport (D := D)
  have hNames : ∀ l : Fin 4, R.spin l = l := fun _ => rfl
  have hMarks : ReservedMatchedMarksV11 true R := fun _ => rfl
  have laws := reservedCanonicalConnectedTestLaws_of_marksV11 A B R hNames true 2 hMarks rfl
  have hk : 0 < (u.apply A.first).arity := Nat.zero_lt_of_lt (u.apply A.first).first.isLt
  change withinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand u v)) =
    withinMoveIntegral (D := D) (w.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand w v))
  apply V.within_eq_of_inverse_congrV13 first.geometry.hasRankInverseV13
  apply (reservedWithinMove_ae_legalV9 D (u.apply A.first).after hk).mono
  intro v hv
  let X := A.summand u v
  let Y := B.summand ((R.moveTransport (D := D)).move u) (V.move v)
  let Z := A.summand w (V.move v)
  have hYZ : Y = reverseFirst Z := rfl
  let last := reservedCanonicalSecondRelabelV9 A B R u hu v hv
  have names := reservedCanonicalSummand_namesAndMeetsV9 A B R hNames u hu v hv
  have tests := laws u hu v hv
  let term : ReservedClassTermRelabelV6 D true 2 X Y :=
    ⟨last.geometry.spin,names.1,names.2.1,names.2.2.1,names.2.2.2,tests.1,tests.2⟩
  have h := term.value_eq clock scalar Marked.matchLabelledAncestorLevelsV3 q
  change strictOriginalThermalPayoffV6 D q 2 X = strictOriginalThermalPayoffV6 D q 2 Y at h
  rw [hYZ, orderedFirstPayoff_eq] at h
  exact h

theorem reverseOldPair_mixedPartner {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) (clock : VarianceClockGeometry D)
    (scalar : AdmissibleRow (responseScalarRow D)) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i j : Fin 4) (inside : i.val < 2) (outside : j = 2 ∨ j = 3) (hne : i ≠ j) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let H := A.base
    let F := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand u v))
    let I₀ := fun i : Fin 4 => if hi : i ≠ 2 then F (.oldPair i 2 hi) else 0
    let U₀ := fun b : AddressChoice H.vertices => F (.oldFresh 2 b)
    F (.oldPair j i hne.symm) =
      originalMixedPartnerV6 I₀ (outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late)
        U₀ (outsideRankWeightV6 D H.skeleton C.collapse.early C.collapse.late) (.oldPair j i hne.symm) := by
  intro C A H F I₀ U₀
  have h := oldPair_order_eq A q clock scalar i j hne
  change F (.oldPair i j hne) = F (.oldPair j i hne.symm) at h
  rw [← h]
  have hw := EarlierFirstOutsideSwap.oldPair_mixedPartner realized clock scalar hq hqp hp i j inside outside hne
  change F (.oldPair i j hne) =
      originalMixedPartnerV6 I₀ (outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late)
        U₀ (outsideRankWeightV6 D H.skeleton C.collapse.early C.collapse.late) (.oldPair i j hne) at hw
  rw [hw]
  simp only [originalMixedPartnerV6]
  ring

private theorem rankWeight_zero_on_later_child {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let T := C.strict.val.base.skeleton
    ∀ b : AddressChoice C.strict.val.base.vertices,
      2 ≤ (choiceAddress D T b).1.val → (choiceAddress D T b).1.val < 5 →
        outsideRankWeightV6 D T C.collapse.early C.collapse.late b = 0 := by
  intro C T b hLo hHi
  let S : MarkedSkeleton 6 4 := T
  let a := choiceAddress D S b
  change outsideRankWeightV6 D S 1 2 b = 0
  have hChildren : outsideChildrenV6 S 1 2 = {5,6} := by
    have hP : S.parent = (![0,0,1,2,2,1,1] : Fin 7 → Fin 7) := rfl
    rw [outsideChildrenV6, hP]
    decide
  have ha (j : Fin 7) (hj : S.level j = 1) (hn : j.val ≥ 5) : ¬ onAncestry S j a.1 := by
    intro haveAnc
    have hne : j ≠ a.1 := fun e => not_lt_of_ge (e ▸ hn) hHi
    have hlt := anc_lt S haveAnc hne
    rw [hj] at hlt
    exact (not_lt_of_ge (S.level a.1).property.2) hlt
  have hfive := ha 5 rfl (by decide)
  have hsix := ha 6 rfl (by decide)
  have hq' : a ≠ (1,S.level 1) := by
    intro he
    have h := congrArg (fun x : TreeAddress 6 => x.1.val) he
    change a.1.val = 1 at h
    change 2 ≤ a.1.val at hLo
    omega
  unfold outsideRankWeightV6
  rw [hChildren,Finset.sum_pair (by decide : (5 : Fin 7) ≠ 6)]
  simp [a, hfive, hsix, hq']

theorem oldFresh_mixedPartner {D : Trial} {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    (clock : VarianceClockGeometry D) (scalar : AdmissibleRow (responseScalarRow D))
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (j : Fin 4) (outside : j = 2 ∨ j = 3) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let H := A.base
    let F := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand u v))
    let I₀ := fun i : Fin 4 => if hi : i ≠ 2 then F (.oldPair i 2 hi) else 0
    let U₀ := fun b : AddressChoice H.vertices => F (.oldFresh 2 b)
    ∀ a : AddressChoice H.vertices, legalChoice D H.skeleton a →
      2 ≤ (choiceAddress D H.skeleton a).1.val → (choiceAddress D H.skeleton a).1.val < 5 →
      F (.oldFresh j a) =
        originalMixedPartnerV6 I₀ (outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late)
          U₀ (outsideRankWeightV6 D H.skeleton C.collapse.early C.collapse.late) (.oldFresh j a) := by
  intro C A H F I₀ U₀ a ha hLo hHi
  have hV : outsideRankWeightV6 D H.skeleton C.collapse.early C.collapse.late a = 0 :=
    rankWeight_zero_on_later_child realized hq hqp hp a hLo hHi
  have hO : outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late j = 1 := by
    rw [EarlierFirstOutsideSwap.outsideSpinWeight_explicit realized hq hqp hp]
    rcases outside with rfl | rfl <;> norm_num
  have hEq : F (.oldFresh j a) = U₀ a := by
    rcases outside with rfl | rfl
    · rfl
    · exact EarlierFirstOutsideSwap.oldFresh_eq_reference realized clock scalar hq hqp hp a ha hHi
  rw [hEq]
  simp [originalMixedPartnerV6, hV, hO]

end SKUpper.Route.EarlierFirstOutsideOrientation
