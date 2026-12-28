module

public import SKUpper.Assemblies.VI.ReservedMoveSingleChartsV4
public import SKUpper.Assemblies.VI.ReservedAddressProductChartsV4
public import SKUpper.Statements.VI.ReservedClassSevenRankIntegrabilityV2

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical BigOperators
namespace SKUpper

private theorem reservedMoveChart_separate_eqV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (b c : ReservedAddressIndexV4 v) :
    reservedMoveChartV4 D T F (.separate (reservedAddressShapeV4 b) (reservedAddressShapeV4 c)) =
      reservedAddressPairChartV4 D T b c (fun x y => F (.separate x y)) := by
  funext w
  obtain ⟨⟨u,r⟩, rfl⟩ := (reservedRankAppendV4 _ _).surjective w
  rw [reservedRankAppendV4_apply, reservedMoveChart_separateV4, reservedAddressPairChartV4_append]

private theorem reservedMoveChart_branch_eqV4 {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : WithinMove v k → ℝ) (b : ReservedAddressIndexV4 v) :
    reservedMoveChartV4 D T F (.branch (reservedAddressShapeV4 b)) =
      reservedAddressBranchChartV4 D T b (fun x w => F (.branch x w)) := by
  funext w
  obtain ⟨⟨u,r⟩, rfl⟩ := (reservedRankAppendV4 _ _).surjective w
  rw [reservedRankAppendV4_apply, reservedMoveChart_branchV4, reservedAddressBranchChartV4_append]

theorem reservedWithinMoveIntegral_eq_chartsV4 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ)
    (hF : ∀ b : ReservedMoveIndexV4 H.vertices k, Integrable
      (reservedMoveChartV4 D H.skeleton F (reservedMoveShapeV4 b))
      (reservedRankLawV4 D (reservedMoveShapeV4 b).rankCount)) :
    ReservedWithinMoveIntegrableV2 (D := D) H F ∧
      withinMoveIntegral (D := D) H F = ∑ b : ReservedMoveIndexV4 H.vertices k,
        ∫ w, reservedMoveChartV4 D H.skeleton F (reservedMoveShapeV4 b) w
          ∂reservedRankLawV4 D (reservedMoveShapeV4 b).rankCount := by
  classical
  let T := H.skeleton
  have hOld i := reservedMoveChart_oldFreshIntegrableV4 D T F i (fun b => hF (.inr (.inl (i,b))))
  have hSame := reservedMoveChart_sameIntegrableV4 D T F (fun b => hF (.inr (.inr (.inr (.inl b)))))
  have hPair := reservedAddressPairIntegral_eq_chartsV4 D T (fun x y => F (.separate x y)) (fun b c => by
    rw [← reservedMoveChart_separate_eqV4 D T F b c]
    exact hF (.inr (.inr (.inl (b,c)))))
  have hBranch := reservedAddressBranchIntegral_eq_chartsV4 D T (fun x y => F (.branch x y)) (fun b => by
    rw [← reservedMoveChart_branch_eqV4 D T F b]
    exact hF (.inr (.inr (.inr (.inr b)))))
  refine ⟨⟨hOld, ⟨hPair.1, hPair.2.1⟩, hSame, ⟨hBranch.1, hBranch.2.1⟩⟩, ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  change _ = (∑ i : Fin k, ∑ j : Fin k, ∫ w,
      reservedMoveChartV4 D T F (.oldPair i.val j.val) w ∂reservedRankLawV4 D 0) +
    ((∑ i : Fin k, ∑ b : ReservedAddressIndexV4 H.vertices, ∫ w,
      reservedMoveChartV4 D T F (.oldFresh i.val (reservedAddressShapeV4 b)) w
        ∂reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount) +
    ((∑ b : ReservedAddressIndexV4 H.vertices, ∑ c : ReservedAddressIndexV4 H.vertices, ∫ w,
      reservedMoveChartV4 D T F (.separate (reservedAddressShapeV4 b) (reservedAddressShapeV4 c)) w
        ∂reservedRankLawV4 D ((reservedAddressShapeV4 b).rankCount + (reservedAddressShapeV4 c).rankCount)) +
    ((∑ b : ReservedAddressIndexV4 H.vertices, ∫ w,
      reservedMoveChartV4 D T F (.same (reservedAddressShapeV4 b)) w
        ∂reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount) +
    (∑ b : ReservedAddressIndexV4 H.vertices, ∫ w,
      reservedMoveChartV4 D T F (.branch (reservedAddressShapeV4 b)) w
        ∂reservedRankLawV4 D ((reservedAddressShapeV4 b).rankCount + 1)))))
  have oldFresh (i : Fin k) := reservedMoveChart_oldFreshIntegralV4 D T F i (hOld i)
  simp_rw [reservedMoveChart_oldPairIntegralV4, oldFresh,
    reservedMoveChart_separate_eqV4, reservedMoveChart_sameIntegralV4 D T F hSame,
    reservedMoveChart_branch_eqV4, ← hPair.2.2, ← hBranch.2.2, ← Finset.mul_sum]
  unfold withinMoveIntegral rankedSourceEvaluation
  simp only [integral_zero, mul_zero, add_zero]
  have hCounting : (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else
      if h : i ≠ j then F (.oldPair i j h) else 0) =
        ∑ i : Fin k, ∑ j : Fin k, if h : i ≠ j then F (.oldPair i j h) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h]
  rw [hCounting]
  ring

end SKUpper
