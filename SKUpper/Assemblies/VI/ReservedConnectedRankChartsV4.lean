module

public import SKUpper.Assemblies.VI.ReservedWithinMoveChartsV4
public import SKUpper.Assemblies.VI.ReservedMoveIndexEquivalenceV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators
namespace SKUpper

def reservedConnectedRankChartV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (first second : ReservedMoveShape)
    (w : Fin (first.rankCount + second.rankCount) → ℝ) : ℝ :=
  let rs := List.ofFn w
  match first.read rs with
  | none => 0
  | some u =>
    match second.read (rs.drop first.rankCount) with
    | none => 0
    | some v => u.coefficient D A.base.skeleton *
        (v.coefficient D (u.apply A.first).after.skeleton * F u v)

theorem reservedConnectedRankChart_appendV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (first second : ReservedMoveShape)
    (w : Fin first.rankCount → ℝ) (r : Fin second.rankCount → ℝ) :
    reservedConnectedRankChartV4 A F first second (Fin.append w r) =
      match first.read (List.ofFn w) with
      | none => 0
      | some u => u.coefficient D A.base.skeleton *
          reservedMoveChartV4 D (u.apply A.first).after.skeleton (F u) second r := by
  have hLen : (List.ofFn w).length = first.rankCount := List.length_ofFn
  have hDrop : (List.ofFn w ++ List.ofFn r).drop first.rankCount = List.ofFn r := by
    simpa only [List.length_ofFn] using
      (show (List.ofFn w ++ List.ofFn r).drop (List.ofFn w).length = List.ofFn r from List.drop_left)
  unfold reservedConnectedRankChartV4
  rw [List.ofFn_fin_append]
  dsimp only
  rw [first.read_append_of_rankCount_le (v := A.base.vertices) (k := k) _ _ hLen.ge]
  cases h : first.read (v := A.base.vertices) (k := k) (List.ofFn w) with
  | none => rfl
  | some u =>
      rw [hDrop]
      unfold reservedMoveChartV4
      cases hSecond : second.read (v := (u.apply A.first).after.vertices)
          (k := (u.apply A.first).arity) (List.ofFn r) <;> simp [hSecond]

def reservedConnectedRankSectionV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (first second : ReservedMoveShape)
    (w : Fin first.rankCount → ℝ) : ℝ :=
  ∫ r, reservedConnectedRankChartV4 A F first second (Fin.append w r)
    ∂reservedRankLawV4 D second.rankCount

theorem reservedConnectedRankSection_integrableV4 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ) (first second : ReservedMoveShape)
    (h : Integrable (reservedConnectedRankChartV4 A F first second)
      (reservedRankLawV4 D (first.rankCount + second.rankCount))) :
    (∀ᵐ w ∂reservedRankLawV4 D first.rankCount,
      Integrable (fun r => reservedConnectedRankChartV4 A F first second (Fin.append w r))
        (reservedRankLawV4 D second.rankCount)) ∧
    Integrable (reservedConnectedRankSectionV4 A F first second)
      (reservedRankLawV4 D first.rankCount) := by
  let _ := Marked.freeRanks_finite D
  have hm := reservedRankAppendV4_preserving D first.rankCount second.rankCount
  have hprod := (hm.integrable_comp h.aestronglyMeasurable).mpr h
  have hprod' : Integrable (fun wr => reservedConnectedRankChartV4 A F first second (Fin.append wr.1 wr.2))
      ((reservedRankLawV4 D first.rankCount).prod (reservedRankLawV4 D second.rankCount)) := by
    convert hprod using 1
    funext wr
    exact congrArg (reservedConnectedRankChartV4 A F first second)
      (reservedRankAppendV4_apply wr.1 wr.2).symm
  exact ⟨hprod'.prod_right_ae, hprod'.integral_prod_left⟩

end SKUpper
