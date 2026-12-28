module
public import SKUpper.Assemblies.III.PairedOriginalCancellationV6
public import SKUpper.Assemblies.III.PairedProtectedSelectionV6
public import SKUpper.Assemblies.VI.ReservedInvertibleRankTransportV13
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedMasksV11
import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import SKUpper.Marked.GenealogyShared
import all SKUpper.Assemblies.III.PairedProtectedSelectionV6
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.PairedReservedFreshV6

public section
noncomputable section

open MeasureTheory Set SKUpper.Marked
open scoped Classical

namespace SKUpper.Route.EarlierFirstOutsideSwap

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

def sideSwap {D : Trial} {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let A := (protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp).strict.val
    ReservedSkeletonRelabelV7 A.base.skeleton A.base.skeleton := by
  intro A
  let T : MarkedSkeleton 6 4 := A.base.skeleton
  change ReservedSkeletonRelabelV7 T T
  have hPar : T.parent = (![0,0,1,2,2,1,1] : Fin 7 → Fin 7) := rfl
  have hLev : T.level = (![0,q,p,1,1,1,1] : Fin 7 → Level) := by
    funext i
    fin_cases i <;> rfl
  have hTerm : T.terminal = (![3,4,5,6] : Fin 4 → Fin 7) := by
    funext i
    change ProtectedGenealogy.strictPlan.terminal
      (ProtectedGenealogy.spinLabels.symm (protectedLabels i)) =
      (![3,4,5,6] : Fin 4 → Fin 7) i
    fin_cases i <;> rfl
  refine ⟨Equiv.swap 5 6,Equiv.swap 2 3,by decide,?_,?_,?_⟩
  · intro i
    rw [hPar]
    fin_cases i <;> decide
  · intro i
    rw [hLev]
    fin_cases i <;> rfl
  · intro i
    rw [hTerm]
    fin_cases i <;> decide

private theorem sideSwap_marks {D : Trial} {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    ReservedMatchedMarksV11 true (sideSwap realized hq hqp hp) := by
  change ∀ i : Fin 7, reservedMarkFindV11 true ([⟨0,none,1⟩,⟨1,none,2⟩] : List (HistoryMark 6)) i =
    reservedMarkFindV11 true ([⟨0,none,1⟩,⟨1,none,2⟩] : List (HistoryMark 6)) (Equiv.swap 5 6 i)
  decide

private def swapOld {H : HistoryTree 4} (X : ConnectedSummand H) : ConnectedSummand H :=
  {X with original := X.original ∘ Equiv.swap 2 3}

private theorem swapOld_physicalLaw {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H) :
    physicalSummandLaw D (swapOld X) 2 3 = physicalSummandLaw D X 2 3 := by
  unfold physicalSummandLaw observedTreeLaw
  apply congrArg (fun read => (rawLaw (physicalRow D) X.history.original.level X.history.original.tree).map read)
  funext z
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  fin_cases i
  · let G := X.history.original
    let a := X.original 2
    let b := X.original 3
    change fieldAlong (physicalRow D) G.level G.tree (G.labels b) 0 z.2 (pairMeet G (b,a)) =
      fieldAlong (physicalRow D) G.level G.tree (G.labels a) 0 z.2 (pairMeet G (a,b))
    rw [show pairMeet G (a,b) = pairMeet G (b,a) from Marked.meetLevel_commV3 _ _ _ _]
    exact fieldAlong_agree_before_meet (physicalRow D) G.level G.schedule.1 G.tree (G.labels b)
      (G.labels a) 0 z.2 _ le_rfl
  · rfl
  · rfl

private theorem swapOld_projectedMoment {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (a b : OverlapPart) :
    physicalComponentMoment (D := D) q (swapOld X) a b .projected =
      physicalComponentMoment (D := D) q X a b .projected := by
  unfold physicalComponentMoment
  rw [swapOld_physicalLaw]
  rfl

private theorem classTwoParts (O Q : TestedOrigin)
    (f : OverlapPart → OverlapPart → ProtectedPart → ℝ) :
    ProtectedReuseChoiceV2.classifiedParts true O Q f 2 =
      (if O = .earlier ∧ Q = .later then f .thermal .prefix .projected else
        if O = .later ∧ Q = .earlier then f .prefix .thermal .projected else 0) := by
  cases O <;> cases Q <;> simp [ProtectedReuseChoiceV2.classifiedParts, componentClass]

private theorem swapOld_classTwoPayoff {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) :
    strictOriginalThermalPayoffV6 D q 2 (swapOld X) = strictOriginalThermalPayoffV6 D q 2 X := by
  unfold strictOriginalThermalPayoffV6
  rw [classTwoParts, classTwoParts, swapOld_projectedMoment, swapOld_projectedMoment]
  rfl

private theorem twoAppend_payoff_eq {D : Trial} (A : ConnectedAppends D 4) (q : Level)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton A.base.skeleton)
    (hSpin : R.spin = Equiv.swap 2 3) (hMarks : ReservedMatchedMarksV11 true R)
    (clock : VarianceClockGeometry D) (scalar : AdmissibleRow (responseScalarRow D))
    (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
    (v : A.SecondChoice u) (hv : ReservedMoveLegalV4 D (u.apply A.first).after v) :
    let first := reservedCanonicalFirstRelabelV9 A A R u hu
    let u' := (R.moveTransport (D := D)).move u
    let v' := (first.geometry.moveTransport (D := D)).move v
    strictOriginalThermalPayoffV6 D q 2 (A.summand u v) =
      strictOriginalThermalPayoffV6 D q 2 (A.summand u' v') := by
  intro first u' v'
  let last := reservedCanonicalSecondRelabelV9 A A R u hu v hv
  let X := A.summand u v
  let Y := A.summand u' v'
  let Y' := swapOld Y
  let E : ReservedSkeletonRelabelV7 X.history.skeleton Y.history.skeleton := last.geometry
  let e := E.spin
  have hold (i : Fin 4) : e (X.original i) = Y'.original i := by
    change last.geometry.spin ((v.apply (A.second u)).keep.spin ((u.apply A.first).keep.spin i)) =
      (v'.apply (A.second u')).keep.spin ((u'.apply A.first).keep.spin ((Equiv.swap 2 3) i))
    rw [last.keepSpin, first.keepSpin, hSpin]
    rfl
  have hfirst : (e X.first.1,e X.first.2) = Y'.first :=
    Prod.ext ((last.keepSpin (u.apply A.first).first).trans
      (congrArg (v'.apply (A.second u')).keep.spin first.first))
      ((last.keepSpin (u.apply A.first).second).trans
        (congrArg (v'.apply (A.second u')).keep.spin first.second))
  have hsecond : (e X.second.1,e X.second.2) = Y'.second := Prod.ext last.first last.second
  have hMeet (i j : Fin X.arity) :
      pairMeet X.history.original (i,j) = pairMeet Y'.history.original (e i,e j) := by
    have old := sameOriginalTerminal_of_contraction X.history.vertices X.arity X.history.skeleton
      X.history.original ⟨X.history.contraction⟩ i j
    have new := sameOriginalTerminal_of_contraction Y.history.vertices Y.arity Y.history.skeleton
      Y.history.original ⟨Y.history.contraction⟩ (e i) (e j)
    have h := E.addressMeet_eq (X.history.skeleton.terminal i,1) (X.history.skeleton.terminal j,1)
    change addressMeet Y.history.skeleton (E.vertex (X.history.skeleton.terminal i),1)
      (E.vertex (X.history.skeleton.terminal j),1) =
        addressMeet X.history.skeleton (X.history.skeleton.terminal i,1)
          (X.history.skeleton.terminal j,1) at h
    rw [E.terminal, E.terminal] at h
    exact old.trans (h.symm.trans new.symm)
  have hInitial := reservedCanonicalAppendMarksV11 R A.first A.first A.firstGeometry A.firstGeometry
    true hMarks rfl u hu first
  have hFinal := reservedCanonicalAppendMarksV11 first.geometry (A.second u) (A.second u')
    (A.secondGeometry u) (A.secondGeometry u') true hInitial.1 hInitial.2 v hv last
  have code_eq {a : Fin X.arity × Fin X.arity} {b : Fin Y.arity × Fin Y.arity}
      (same : (e a.1,e a.2) = b) :
      reservedOriginCodeV11 true (X.history.testedOrigin a) =
      reservedOriginCodeV11 true (Y.history.testedOrigin b) := by
    rw [reservedTestedOrigin_codeV11,reservedTestedOrigin_codeV11]
    have marks : ReservedMatchedMarksV11 true E := hFinal.1
    have hVertex : E.vertex (X.history.testedVertex a) = Y.history.testedVertex b := by
      rw [← same]
      exact E.testedVertex_eq a.1 a.2
    exact congrArg (fun o => o.getD .unmarked)
      ((marks (X.history.testedVertex a)).trans
        (congrArg (reservedMarkFindV11 true Y.history.marks) hVertex))
  have masks (a b : OverlapPart) (P : ProtectedPart) :
      componentClass true (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b P =
      componentClass true (Y'.history.testedOrigin Y'.first) (Y'.history.testedOrigin Y'.second) a b P := by
    change _ = componentClass true (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b P
    rw [← reservedComponentClass_originCodeV11 true (X.history.testedOrigin X.first)
      (X.history.testedOrigin X.second) a b P, code_eq hfirst, code_eq hsecond,
      reservedComponentClass_originCodeV11]
    rfl
  let M : ReservedClassTermRelabelV6 D true 2 X Y' :=
    ⟨e,hold,hfirst,hsecond,hMeet,fun a b P => by rw [masks a b P],
      reservedPhysicalSummandLaw_of_namesAndMeetsV10 D X Y' e hold hfirst hsecond hMeet⟩
  have transport : strictOriginalThermalPayoffV6 D q 2 X = strictOriginalThermalPayoffV6 D q 2 Y' :=
    M.value_eq clock scalar Marked.matchLabelledAncestorLevelsV3 q
  exact transport.trans (swapOld_classTwoPayoff Y q)

theorem inner_eq_sideSwap {D : Trial} {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    (clock : VarianceClockGeometry D) (scalar : AdmissibleRow (responseScalarRow D))
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let A := (protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp).strict.val
    let R := sideSwap realized hq hqp hp
    let inner := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand u v))
    ∀ u : A.FirstChoice, ReservedMoveLegalV4 D A.base u →
      inner u = inner ((R.moveTransport (D := D)).move u) := by
  intro A R inner u hu
  let first := reservedCanonicalFirstRelabelV9 A A R u hu
  let u' := (R.moveTransport (D := D)).move u
  let old := (u.apply A.first).after
  have hk : 0 < (u.apply A.first).arity := Nat.zero_lt_of_lt (u.apply A.first).first.isLt
  change withinMoveIntegral (D := D) old _ = withinMoveIntegral (D := D) (u'.apply A.first).after _
  apply (first.geometry.moveTransport (D := D)).within_eq_of_inverse_congrV13
    (first.geometry.hasRankInverseV13)
  apply (reservedWithinMove_ae_legalV9 D old hk).mono
  intro v hv
  exact twoAppend_payoff_eq A q R rfl (sideSwap_marks realized hq hqp hp) clock scalar u hu v hv

private theorem outsideSpinWeight_explicit {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (i : Fin 4) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    outsideSpinWeightV6 C.strict.val.base.skeleton C.collapse.early C.collapse.late i =
      if i.val < 2 then 0 else 1 := by
  intro C
  let T : MarkedSkeleton 6 4 := C.strict.val.base.skeleton
  change outsideSpinWeightV6 T 1 2 i = _
  have hChildren : outsideChildrenV6 T 1 2 = {5, 6} := by
    have hP : T.parent = (![0, 0, 1, 2, 2, 1, 1] : Fin 7 → Fin 7) := rfl
    rw [outsideChildrenV6, hP]
    exact (by decide : (Finset.univ.filter (fun i : Fin 7 =>
      i ≠ 0 ∧ (![0, 0, 1, 2, 2, 1, 1] : Fin 7 → Fin 7) i = 1 ∧ i ≠ 2)) = {5, 6})
  have hTerm : ∀ i : Fin 4, T.terminal i = (![3, 4, 5, 6] : Fin 4 → Fin 7) i := by
    change ∀ i : Fin 4, ProtectedGenealogy.strictPlan.terminal
      (ProtectedGenealogy.spinLabels.symm (protectedLabels i)) = (![3, 4, 5, 6] : Fin 4 → Fin 7) i
    decide
  have hAnc (j : Fin 7) (hj : T.level j = 1) :
      onAncestry T j (T.terminal i) ↔ j = T.terminal i := by
    constructor
    · intro h
      by_contra hne
      have hlt := anc_lt T h hne
      exact (lt_irrefl _ (hj ▸ (T.ends i ▸ hlt)))
    · rintro rfl
      exact anc_refl T _
  rw [outsideSpinWeightV6, hChildren, Finset.sum_pair (by decide : (5 : Fin 7) ≠ 6),
    hAnc 5 rfl, hAnc 6 rfl, hTerm]
  fin_cases i <;> norm_num

theorem oldPair_mixedPartner {D : Trial} {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    (clock : VarianceClockGeometry D) (scalar : AdmissibleRow (responseScalarRow D))
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1)
    (i j : Fin 4) (inside : i.val < 2) (outside : j = 2 ∨ j = 3) (hne : i ≠ j) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let H := A.base
    let F := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand u v))
    let I₀ := fun i : Fin 4 => if hi : i ≠ 2 then F (.oldPair i 2 hi) else 0
    let U₀ := fun b : AddressChoice H.vertices => F (.oldFresh 2 b)
    F (.oldPair i j hne) =
      originalMixedPartnerV6 I₀ (outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late)
        U₀ (outsideRankWeightV6 D H.skeleton C.collapse.early C.collapse.late) (.oldPair i j hne) := by
  intro C A H F I₀ U₀
  have hi : i ≠ 2 := fun h => by rw [h] at inside; exact (by decide : ¬ (2 : ℕ) < 2) inside
  have hi₃ : i ≠ 3 := fun h => by rw [h] at inside; exact (by decide : ¬ (3 : ℕ) < 2) inside
  have hiSwap : (Equiv.swap (2 : Fin 4) 3) i = i := Equiv.swap_apply_of_ne_of_ne hi hi₃
  have hiO : outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late i = 0 := by
    rw [outsideSpinWeight_explicit realized hq hqp hp, ite_eq_left inside]
  have hjO : outsideSpinWeightV6 H.skeleton C.collapse.early C.collapse.late j = 1 := by
    rw [outsideSpinWeight_explicit realized hq hqp hp]
    rcases outside with rfl | rfl <;> norm_num
  have hPay : F (.oldPair i j hne) = F (.oldPair i 2 hi) := by
    rcases outside with rfl | rfl
    · rfl
    · have h := inner_eq_sideSwap realized clock scalar hq hqp hp (.oldPair i 3 hne) trivial
      change F (.oldPair i 3 hne) = F (.oldPair ((Equiv.swap (2 : Fin 4) 3) i) 2 _) at h
      simpa only [hiSwap] using h
  rw [hPay]
  simp only [originalMixedPartnerV6, hiO, hjO, mul_one, zero_mul, add_zero, I₀, dite_eq_left hi]

theorem oldFresh_eq_reference {D : Trial} {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    (clock : VarianceClockGeometry D) (scalar : AdmissibleRow (responseScalarRow D))
    {p q : Level} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let C := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    let A := C.strict.val
    let H := A.base
    let F := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after
      (fun v => strictOriginalThermalPayoffV6 D q 2 (A.summand u v))
    let U₀ := fun b : AddressChoice H.vertices => F (.oldFresh 2 b)
    ∀ a : AddressChoice H.vertices, legalChoice D H.skeleton a →
      (choiceAddress D H.skeleton a).1.val < 5 →
        F (.oldFresh 3 a) = U₀ a := by
  intro C A H F U₀ a ha inside
  let R := sideSwap realized hq hqp hp
  have fixv (v : Fin 7) (hv : v.val < 5) : R.vertex v = v := by
    change (Equiv.swap (5 : Fin 7) 6) v = v
    apply Equiv.swap_apply_of_ne_of_ne
    · intro he; rw [he] at hv; exact (by decide : ¬ (5 : ℕ) < 5) hv
    · intro he; rw [he] at hv; exact (by decide : ¬ (6 : ℕ) < 5) hv
  have hr : R.rankEquiv a = a := by
    cases a with
    | inl v => exact congrArg Sum.inl (fixv v inside)
    | inr w => exact congrArg Sum.inr (Prod.ext (fixv w.1 inside) rfl)
  have he := inner_eq_sideSwap realized clock scalar hq hqp hp (.oldFresh 3 a) ha
  change F (.oldFresh 3 a) = F (.oldFresh 2 (R.rankEquiv a)) at he
  rw [hr] at he
  exact he

end SKUpper.Route.EarlierFirstOutsideSwap
