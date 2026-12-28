module

public import SKUpper.Assemblies.VI.ReservedPairedRankPayoffV4
public import SKUpper.Assemblies.VI.ReservedClassTermTransportV6
public import SKUpper.Statements.VI.ReservedClassScheduleChartsV6

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SKUpper

def reservedOverlapPartsV6 : Finset OverlapPart := {.prefix, .thermal}

def reservedProtectedPartsV6 : Finset ProtectedPart := {.whole, .projected, .privateResidual}

abbrev ReservedClassComponentV6 := OverlapPart × (OverlapPart × ProtectedPart)

def reservedClassComponentsV6 : Finset ReservedClassComponentV6 :=
  reservedOverlapPartsV6 ×ˢ (reservedOverlapPartsV6 ×ˢ reservedProtectedPartsV6)

abbrev reservedClassShapeKeyV6 (first second : ReservedMoveShape)
    (part : ReservedClassComponentV6) : ReservedClassRankKeyV5 :=
  ⟨first, second, part.1, part.2.1, part.2.2⟩

def reservedScheduleClassSourcePayoffV6 {D : Trial} (r : ReservedClassReadoutV5)
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) (key : ReservedClassRankKeyV5) (y : key.Labels r) : ℝ :=
  if y ∈ key.occupied P r then
    match P.moves (key.sourceKey r) y with
    | none => 0
    | some M => sourcePrefactor D true * M.coefficient * scalarSourceCumulant D M.reservedSummand 0 1 *
        physicalComponentMoment (D := D) y.1.2 M.reservedSummand key.leftPart key.rightPart key.protectedPart
  else 0

private theorem overlap_map_sumV6 (f : OverlapPart → ℝ) :
    ([OverlapPart.prefix, .thermal].map f).sum = ∑ p ∈ reservedOverlapPartsV6, f p := by
  simp [reservedOverlapPartsV6]

private theorem protected_map_sumV6 (f : ProtectedPart → ℝ) :
    ([ProtectedPart.whole, .projected, .privateResidual].map f).sum = ∑ p ∈ reservedProtectedPartsV6, f p := by
  simp [reservedProtectedPartsV6, add_assoc]

private theorem reservedClassTerm_eq_componentsV6 (D : Trial) (q : Level) (r : ReservedClassReadoutV5)
    {H : HistoryTree 4} (X : ConnectedSummand H) :
    reservedClassTermValueV6 D q (!r.tied) r.classNumber X = scalarSourceCumulant D X 0 1 *
      ∑ part ∈ reservedClassComponentsV6,
        if componentClass (!r.tied) (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
            part.1 part.2.1 part.2.2 = some r.classNumber then
          physicalComponentMoment (D := D) q X part.1 part.2.1 part.2.2 else 0 := by
  simp only [reservedClassTermValueV6, overlap_map_sumV6, protected_map_sumV6, reservedClassComponentsV6,
    Finset.sum_product]

def reservedScheduleConnectedPayoffV6 {D : Trial} (A : ConnectedAppends D 4) (q : Level)
    (r : ReservedClassReadoutV5) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  sourcePrefactor D true * reservedClassTermValueV6 D q (!r.tied) r.classNumber (A.summand u v)

theorem reservedPairedClassReadout_eq_rankV6 {D : Trial}
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) (r : ReservedClassReadoutV5)
    (z : Level × Level) (hz : z ∈ reservedClassExteriorV5) :
    reservedPairedClassReadoutV5 P r z =
      (P.appends r.tied ⟨z,hz⟩).integral (reservedScheduleConnectedPayoffV6 (P.appends r.tied ⟨z,hz⟩) z.2 r) := by
  let A := P.appends r.tied ⟨z,hz⟩
  unfold reservedPairedClassReadoutV5
  rw [dite_eq_left hz, componentClassValueWith_eq_classTermsV6]
  change _ = A.integral (fun u v => sourcePrefactor D true * reservedClassTermValueV6 D z.2 (!r.tied)
    r.classNumber (A.summand u v))
  rw [connectedAppendsIntegral_const_mulV4]

private theorem reserveClassSourcePayoff_eq_zero_of_no_moveV6 {D : Trial}
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) (r : ReservedClassReadoutV5)
    (key : ReservedClassRankKeyV5) (y : key.Labels r) (h : P.moves (key.sourceKey r) y = none) :
    reservedScheduleClassSourcePayoffV6 r P key y = 0 := by
  simp [reservedScheduleClassSourcePayoffV6, h]

set_option backward.isDefEq.respectTransparency false in
private theorem reserveClassSourcePayoff_of_moveV6 {D : Trial}
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) (r : ReservedClassReadoutV5)
    (key : ReservedClassRankKeyV5) (y : key.Labels r) (M : Marked.SourceMoves D 4)
    (h : P.moves (key.sourceKey r) y = some M) :
    let X := M.reservedSummand
    reservedScheduleClassSourcePayoffV6 r P key y =
      if componentClass (!r.tied) (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
          key.leftPart key.rightPart key.protectedPart = some r.classNumber then
        sourcePrefactor D true * M.coefficient * scalarSourceCumulant D X 0 1 *
          physicalComponentMoment (D := D) y.1.2 X key.leftPart key.rightPart key.protectedPart else 0 := by
  have ho : y ∈ key.occupied P r ↔ M.coefficient ≠ 0 ∧
      componentClass (!r.tied) (M.reservedSummand.history.testedOrigin M.reservedSummand.first)
        (M.reservedSummand.history.testedOrigin M.reservedSummand.second)
        key.leftPart key.rightPart key.protectedPart = some r.classNumber := by
    constructor
    · intro hy
      obtain ⟨N, hN, hcoef, hclass⟩ := hy
      have hNM : N = M := Option.some.inj (hN.symm.trans h)
      subst N
      exact ⟨hcoef, hclass⟩
    · rintro ⟨hcoef, hclass⟩
      exact ⟨M, h, hcoef, hclass⟩
  dsimp only
  unfold reservedScheduleClassSourcePayoffV6
  simp only [ho, h]
  by_cases zero : M.coefficient = 0 <;> simp [zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in

theorem reservedScheduleConnectedChart_eq_componentsV6 {D : Trial}
    (P : ReservedPairedAppendsV3 D reservedClassExteriorV5) (r : ReservedClassReadoutV5)
    (z : Level × Level) (hz : z ∈ reservedClassExteriorV5) (first second : ReservedMoveShape)
    (w : Fin (first.rankCount + second.rankCount) → ℝ) :
    reservedConnectedRankChartV4 (P.appends r.tied ⟨z,hz⟩)
      (reservedScheduleConnectedPayoffV6 (P.appends r.tied ⟨z,hz⟩) z.2 r) first second w =
      ∑ part ∈ reservedClassComponentsV6, reservedScheduleClassSourcePayoffV6 r P
        (reservedClassShapeKeyV6 first second part) (z,w) := by
  let A := P.appends r.tied ⟨z,hz⟩
  let rs := List.ofFn w
  have hm (part : ReservedClassComponentV6) :
      P.moves ((reservedClassShapeKeyV6 first second part).sourceKey r) (z,w) =
        (do
          let u ← first.read (v := A.base.vertices) (k := 4) rs
          let v ← second.read (v := (u.apply A.first).after.vertices)
            (k := (u.apply A.first).arity) (rs.drop first.rankCount)
          return ⟨A.base, A.first, u, A.second u, v⟩) := by
    simp only [ReservedPairedAppendsV3.moves, hz, dite_true]
    rfl
  change reservedConnectedRankChartV4 A (reservedScheduleConnectedPayoffV6 A z.2 r) first second w = _
  unfold reservedConnectedRankChartV4
  dsimp only
  cases hu : first.read (v := A.base.vertices) (k := 4) rs with
  | none =>
      have hn (part : ReservedClassComponentV6) := reserveClassSourcePayoff_eq_zero_of_no_moveV6 P r
        (reservedClassShapeKeyV6 first second part) (z,w) (by simp [hm, hu])
      simp only [hn, Finset.sum_const_zero]
  | some u =>
      cases hv : second.read (v := (u.apply A.first).after.vertices) (k := (u.apply A.first).arity)
          ((List.ofFn w).drop first.rankCount) with
      | none =>
          have hn (part : ReservedClassComponentV6) := reserveClassSourcePayoff_eq_zero_of_no_moveV6 P r
            (reservedClassShapeKeyV6 first second part) (z,w) (by simp [hm, hu, rs, hv])
          simp only [hv, hn, Finset.sum_const_zero]
      | some v =>
          let M : Marked.SourceMoves D 4 := ⟨A.base, A.first, u, A.second u, v⟩
          let X := A.summand u v
          have hM (part : ReservedClassComponentV6) :
              P.moves ((reservedClassShapeKeyV6 first second part).sourceKey r) (z,w) = some M := by
            simp [hm, hu, rs, hv, M]
          have pay (part : ReservedClassComponentV6) :=
            reserveClassSourcePayoff_of_moveV6 P r (reservedClassShapeKeyV6 first second part) (z,w) M (hM part)
          have hX : M.reservedSummand = X := rfl
          have hO : M.reservedSummand.history.testedOrigin M.reservedSummand.first =
              X.history.testedOrigin X.first := rfl
          have hQ : M.reservedSummand.history.testedOrigin M.reservedSummand.second =
              X.history.testedOrigin X.second := rfl
          have hC : M.coefficient = u.coefficient D A.base.skeleton *
              v.coefficient D (u.apply A.first).after.skeleton := rfl
          simp only [hv, pay, hO, hQ, hC, hX, reservedScheduleConnectedPayoffV6,
            reservedClassTerm_eq_componentsV6]
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro part _
          split <;> simp [X] <;> ring

end SKUpper
