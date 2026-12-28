module

public import SKUpper.Assemblies.VI.ReservedConnectedRankChartsV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace SKUpper

theorem reservedConnectedRankSection_sumV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (S : Finset ReservedMoveShape)
    (first : ReservedMoveShape)
    (hS : ∀ s ∉ S, reservedConnectedRankChartV4 A F first s = 0)
    (hF : ∀ s ∈ S, Integrable (reservedConnectedRankChartV4 A F first s)
      (reservedRankLawV4 D (first.rankCount + s.rankCount))) :
    let outer := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after (F u)
    reservedMoveChartV4 D A.base.skeleton outer first =ᵐ[reservedRankLawV4 D first.rankCount]
      fun w => ∑ s ∈ S, reservedConnectedRankSectionV4 A F first s w := by
  have inner : ∀ᵐ w ∂reservedRankLawV4 D first.rankCount,
      ∀ s ∈ S, Integrable (fun r => reservedConnectedRankChartV4 A F first s (Fin.append w r))
        (reservedRankLawV4 D s.rankCount) := by
    have h := ae_all_iff.mpr fun s : ↥S =>
      (reservedConnectedRankSection_integrableV4 A F first s.val (hF s.val s.property)).1
    exact h.mono fun _ hw s hs => hw ⟨s,hs⟩
  filter_upwards [inner] with w hw
  cases hRead : first.read (v := A.base.vertices) (k := k) (List.ofFn w) with
  | none =>
      simp [reservedMoveChartV4, hRead, reservedConnectedRankSectionV4, reservedConnectedRankChart_appendV4]
  | some u =>
      let δ := u.coefficient D A.base.skeleton
      let H := (u.apply A.first).after
      let R := fun s => reservedMoveChartV4 D H.skeleton (F u) s
      have chart (s : ReservedMoveShape) (r : Fin s.rankCount → ℝ) :
          reservedConnectedRankChartV4 A F first s (Fin.append w r) = δ * R s r := by
        rw [reservedConnectedRankChart_appendV4, hRead]
      have hSectionEq (s : ReservedMoveShape) :
          reservedConnectedRankSectionV4 A F first s w =
            δ * (∫ r, R s r ∂reservedRankLawV4 D s.rankCount) := by
        unfold reservedConnectedRankSectionV4
        simp_rw [chart, integral_const_mul]
      have read : reservedMoveChartV4 D A.base.skeleton
          (fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after (F u)) first w =
            δ * withinMoveIntegral (D := D) H (F u) := by
        unfold reservedMoveChartV4
        rw [hRead]
      rw [read]
      by_cases zero : δ = 0
      · simp [hSectionEq, zero]
      have hOutside (s : ReservedMoveShape) (hs : s ∉ S) : R s = 0 := by
        funext r
        have hz := congrFun (hS s hs) (Fin.append w r)
        rw [chart] at hz
        exact (mul_eq_zero.mp hz).resolve_left zero
      have hInt (s : ReservedMoveShape) : Integrable (R s) (reservedRankLawV4 D s.rankCount) := by
        by_cases hs : s ∈ S
        · apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr zero) _).mp
          exact (hw s hs).congr (.of_forall (chart s))
        · rw [hOutside s hs]
          exact integrable_zero _ _ _
      let f (s : ReservedMoveShape) := ∫ r, R s r ∂reservedRankLawV4 D s.rankCount
      have hRange (s : ReservedMoveShape) (hs : s ∉ Set.range
          (@reservedMoveShapeV4 H.vertices (u.apply A.first).arity)) : f s = 0 := by
        unfold f R
        rw [reservedMoveChartV4_eq_zero_of_not_in_range _ _ _ _ hs]
        simp
      have hSupp (s : ReservedMoveShape) (hs : s ∉ S) : f s = 0 := by
        unfold f
        rw [hOutside s hs]
        simp
      have hMove := (reservedWithinMoveIntegral_eq_chartsV4 H (F u)
        (fun b => hInt (reservedMoveShapeV4 b))).2
      have hSum := sum_reservedMoveShapeV4_eq_finiteSupported S f hSupp hRange
      calc
        _ = δ * ∑ b : ReservedMoveIndexV4 H.vertices (u.apply A.first).arity, f (reservedMoveShapeV4 b) :=
          congrArg (δ * ·) hMove
        _ = δ * ∑ s ∈ S, f s := congrArg (δ * ·) hSum
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => (hSectionEq s).symm

theorem reservedConnectedAppendsIntegral_eq_chartsV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (S : Finset ReservedMoveShape)
    (hS : ∀ b : ReservedMoveIndexV4 A.base.vertices k,
      ∀ s ∉ S, reservedConnectedRankChartV4 A F (reservedMoveShapeV4 b) s = 0)
    (hF : ∀ b : ReservedMoveIndexV4 A.base.vertices k,
      ∀ s ∈ S, Integrable (reservedConnectedRankChartV4 A F (reservedMoveShapeV4 b) s)
        (reservedRankLawV4 D ((reservedMoveShapeV4 b).rankCount + s.rankCount))) :
    A.integral F = ∑ b : ReservedMoveIndexV4 A.base.vertices k, ∑ s ∈ S,
      ∫ w, reservedConnectedRankChartV4 A F (reservedMoveShapeV4 b) s w
        ∂reservedRankLawV4 D ((reservedMoveShapeV4 b).rankCount + s.rankCount) := by
  let outer := fun u : A.FirstChoice => withinMoveIntegral (D := D) (u.apply A.first).after (F u)
  have hSection b s (hs : s ∈ S) :=
    (reservedConnectedRankSection_integrableV4 A F (reservedMoveShapeV4 b) s (hF b s hs)).2
  have hAeq b := reservedConnectedRankSection_sumV4 A F S (reservedMoveShapeV4 b) (hS b) (hF b)
  have hOuter (b : ReservedMoveIndexV4 A.base.vertices k) :
      Integrable (reservedMoveChartV4 D A.base.skeleton outer (reservedMoveShapeV4 b))
        (reservedRankLawV4 D (reservedMoveShapeV4 b).rankCount) := by
    apply (integrable_finsetSum _ (hSection b)).congr
    exact (hAeq b).symm
  calc
    _ = _ := (reservedWithinMoveIntegral_eq_chartsV4 A.base outer hOuter).2
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [integral_congr_ae (hAeq b), integral_finsetSum _ (hSection b)]
      apply Finset.sum_congr rfl
      intro s hs
      exact (reservedRankIntegral_appendV4 D _ (hF b s hs)).symm

end SKUpper
