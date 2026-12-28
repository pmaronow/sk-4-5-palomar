module

public import SKUpper.Assemblies.VI.ReservedConnectedRankSumV4
public import SKUpper.Assemblies.VI.ReservedClassSevenOccupiedPayoffV3

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SKUpper

theorem withinMoveIntegral_const_mulV4 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) (c : ℝ) :
    withinMoveIntegral (D := D) H (fun u => c * F u) = c * withinMoveIntegral (D := D) H F := by
  unfold withinMoveIntegral rankedSourceEvaluation
  simp only [integral_zero, mul_zero, add_zero]
  have old (i j : Fin k) : (if i = j then 0 else if h : i ≠ j then c * F (.oldPair i j h) else 0) =
      c * (if i = j then 0 else if h : i ≠ j then F (.oldPair i j h) else 0) := by
    by_cases h : i = j <;> simp [h]
  simp_rw [old, integral_const_mul, ← Finset.mul_sum]
  have same (x : AddressChoice H.vertices) :
      cdf D (choiceAddress D H.skeleton x).2 * (c * F (.same x)) =
        c * (cdf D (choiceAddress D H.skeleton x).2 * F (.same x)) := by ring
  simp_rw [same, integral_const_mul]
  ring

theorem connectedAppendsIntegral_const_mulV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (c : ℝ) :
    A.integral (fun u v => c * F u v) = c * A.integral F := by
  unfold ConnectedAppends.integral
  simp_rw [withinMoveIntegral_const_mulV4]

def reservedPhasePayoffV4 {D : Trial} (A : ConnectedAppends D 4) (z : Level × Level)
    (a : ℝ) (rawError tied : Bool) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  ((if tied then 1 else -1) * responseWeight D z * sourcePrefactor D true) *
    reservedClassSevenRankPayoffV2 z.2 a A rawError u v

theorem reservedPairedReplacementPhase_eq_rankV4 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (a : ℝ) (rawError tied : Bool)
    (z : Level × Level) (hz : z ∈ exterior) :
    reservedPairedReplacementPhaseV3 paired a rawError tied z =
      (paired.appends tied ⟨z,hz⟩).integral (reservedPhasePayoffV4 (paired.appends tied ⟨z,hz⟩) z a rawError tied) := by
  let A := paired.appends tied ⟨z,hz⟩
  have h : reservedReplacementWith D z.2 a A rawError =
      sourcePrefactor D true * A.integral (reservedClassSevenRankPayoffV2 z.2 a A rawError) := rfl
  unfold reservedPairedReplacementPhaseV3
  rw [dite_eq_left hz]
  change _ * reservedReplacementWith D z.2 a A rawError = A.integral _
  rw [h]
  change _ = A.integral (fun u v => ((if tied then 1 else -1) * responseWeight D z * sourcePrefactor D true) *
    reservedClassSevenRankPayoffV2 z.2 a A rawError u v)
  rw [connectedAppendsIntegral_const_mulV4]
  ring

abbrev reservedPhaseShapeKeyV4 (tied : Bool) (first second : ReservedMoveShape)
    (originalFirst : Bool) (part : OverlapPart) : ReservedSourceKeyV2 :=
  ⟨tied, first, second, originalFirst, part⟩

set_option backward.isDefEq.respectTransparency false in
private theorem occupiedPayoff_of_movesV4 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (a : ℝ) (rawError tied : Bool) (z : Level × Level)
    (hz : z ∈ exterior) (first second : ReservedMoveShape)
    (w : Fin (first.rankCount + second.rankCount) → ℝ)
    (M : Marked.SourceMoves D 4)
    (hM : ∀ o p, paired.moves (reservedPhaseShapeKeyV4 tied first second o p) (z,w) = some M) :
    let X := M.reservedSummand
    let O := X.history.testedOrigin X.first
    let Q := X.history.testedOrigin X.second
    let coeff := (reservedPhaseShapeKeyV4 tied first second true .prefix).outside D z M * M.coefficient
    ∀ o p, reservedClassSevenOccupiedPayoffV3 paired a rawError (reservedPhaseShapeKeyV4 tied first second o p)
      (z,w) = if componentClass true O Q .prefix .prefix .whole = some 6 ∧
        (if o then !isDrawn O else isDrawn O && !isDrawn Q) then
        coeff * reservedReplacementMoment (D := D) z.2 a X o p rawError else 0 := by
  dsimp only
  intro o p
  have occ : (z,w) ∈ paired.occupied (reservedPhaseShapeKeyV4 tied first second o p) ↔
      (reservedPhaseShapeKeyV4 tied first second true .prefix).outside D z M * M.coefficient ≠ 0 ∧
        componentClass true (M.reservedSummand.history.testedOrigin M.reservedSummand.first)
          (M.reservedSummand.history.testedOrigin M.reservedSummand.second) .prefix .prefix .whole = some 6 ∧
        (if o then !isDrawn (M.reservedSummand.history.testedOrigin M.reservedSummand.first)
          else isDrawn (M.reservedSummand.history.testedOrigin M.reservedSummand.first) &&
            !isDrawn (M.reservedSummand.history.testedOrigin M.reservedSummand.second)) := by
    constructor
    · intro hy
      obtain ⟨_, N, hN, hcoef, hclass, horigin⟩ := hy
      have heq : N = M := Option.some.inj (hN.symm.trans (hM o p))
      subst N
      exact ⟨hcoef, hclass, horigin⟩
    · rintro ⟨hcoef, hclass, horigin⟩
      exact ⟨hz, M, hM o p, hcoef, hclass, horigin⟩
  have hSame : (reservedPhaseShapeKeyV4 tied first second o p).outside D z M =
      (reservedPhaseShapeKeyV4 tied first second true .prefix).outside D z M := rfl
  unfold reservedClassSevenOccupiedPayoffV3
  simp only [occ, hM, hSame]
  by_cases hZero : (reservedPhaseShapeKeyV4 tied first second true .prefix).outside D z M * M.coefficient = 0 <;>
    simp [hZero]

private theorem occupiedPayoff_eq_zero_of_no_moveV4 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (a : ℝ) (rawError : Bool)
    (key : ReservedSourceKeyV2) (y : key.Labels) (h : paired.moves key y = none) :
    reservedClassSevenOccupiedPayoffV3 paired a rawError key y = 0 := by
  have hn : y ∉ paired.occupied key := by
    rintro ⟨_, M, hM, _⟩
    rw [h] at hM
    contradiction
  simp [reservedClassSevenOccupiedPayoffV3, hn]

set_option backward.isDefEq.respectTransparency false in

theorem reservedPairedPhaseChart_eq_payoffsV4 {D : Trial} {exterior : Set (Level × Level)}
    (paired : ReservedPairedAppendsV3 D exterior) (a : ℝ) (rawError tied : Bool) (z : Level × Level)
    (hz : z ∈ exterior) (first second : ReservedMoveShape)
    (w : Fin (first.rankCount + second.rankCount) → ℝ) :
    reservedConnectedRankChartV4 (paired.appends tied ⟨z,hz⟩)
      (reservedPhasePayoffV4 (paired.appends tied ⟨z,hz⟩) z a rawError tied) first second w =
      ∑ o : Bool, ∑ p ∈ ({.prefix, .thermal} : Finset OverlapPart),
        reservedClassSevenOccupiedPayoffV3 paired a rawError (reservedPhaseShapeKeyV4 tied first second o p) (z,w) := by
  let A := paired.appends tied ⟨z,hz⟩
  let rs := List.ofFn w
  have hMoves (o p) : paired.moves (reservedPhaseShapeKeyV4 tied first second o p) (z,w) =
      (do
        let u ← first.read (v := A.base.vertices) (k := 4) rs
        let v ← second.read (v := (u.apply A.first).after.vertices)
          (k := (u.apply A.first).arity) (rs.drop first.rankCount)
        return ⟨A.base, A.first, u, A.second u, v⟩) := by
    simp only [ReservedPairedAppendsV3.moves, hz, dite_true]
    rfl
  change reservedConnectedRankChartV4 A (reservedPhasePayoffV4 A z a rawError tied) first second w = _
  unfold reservedConnectedRankChartV4
  dsimp only
  cases hFirst : first.read (v := A.base.vertices) (k := 4) rs with
  | none =>
      have hNone (o p) : paired.moves (reservedPhaseShapeKeyV4 tied first second o p) (z,w) = none := by
        simp [hMoves, hFirst]
      simp only [occupiedPayoff_eq_zero_of_no_moveV4 _ _ _ _ _ (hNone _ _), Finset.sum_const_zero]
  | some u =>
      cases hSecond : second.read (v := (u.apply A.first).after.vertices)
          (k := (u.apply A.first).arity) ((List.ofFn w).drop first.rankCount) with
      | none =>
          have hNone (o p) : paired.moves (reservedPhaseShapeKeyV4 tied first second o p) (z,w) = none := by
            simp [hMoves, hFirst, rs, hSecond]
          simp only [hSecond, occupiedPayoff_eq_zero_of_no_moveV4 _ _ _ _ _ (hNone _ _), Finset.sum_const_zero]
      | some v =>
          let M : Marked.SourceMoves D 4 := ⟨A.base, A.first, u, A.second u, v⟩
          have hM (o p) : paired.moves (reservedPhaseShapeKeyV4 tied first second o p) (z,w) = some M := by
            simp [hMoves, hFirst, rs, hSecond, M]
          have pay := occupiedPayoff_of_movesV4 paired a rawError tied z hz first second w M hM
          simp only [hSecond, Fintype.sum_bool, Finset.sum_insert (by decide : OverlapPart.prefix ∉ ({.thermal} : Finset OverlapPart)),
            Finset.sum_singleton]
          simp_rw [pay]
          let X := A.summand u v
          have hX : M.reservedSummand = X := rfl
          have hFirstOrigin : M.reservedSummand.history.testedOrigin M.reservedSummand.first =
              X.history.testedOrigin X.first := rfl
          have hSecondOrigin : M.reservedSummand.history.testedOrigin M.reservedSummand.second =
              X.history.testedOrigin X.second := rfl
          have hCoef : M.coefficient = u.coefficient D A.base.skeleton *
              v.coefficient D (u.apply A.first).after.skeleton := rfl
          simp only [hFirstOrigin, hSecondOrigin, reservedPhasePayoffV4, reservedClassSevenRankPayoffV2,
            ReservedSourceKeyV2.outside, hCoef, hX]
          by_cases hc : componentClass true (X.history.testedOrigin X.first)
              (X.history.testedOrigin X.second) .prefix .prefix .whole = some 6 <;>
            cases ho : isDrawn (X.history.testedOrigin X.first) <;>
            cases hf : isDrawn (X.history.testedOrigin X.second) <;>
            cases tied <;> simp [hc, ho, hf, X] <;> ring

end SKUpper
