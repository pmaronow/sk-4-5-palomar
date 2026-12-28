module
public import UActualJet
public import USourceRealization
public import SKUpper.Assemblies.III.PositiveTreeComparisonV2
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.PositiveTreeComparisonV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper FourPapersCommon
open scoped Classical ENNReal BigOperators

namespace SKSharp
noncomputable section

open private addressRankMeasure_mass graftValue_abs_le integral_addressedGraft_original
  rankedSourceEvaluation_abs_le incidentVariance_bounds exp_comparison_closed
  sourceAxis_self sourceAxis_update from SKUpper.Assemblies.III.PositiveTreeComparisonV2

private theorem actualRankedSourceEvaluation_abs_le {k : ℕ} (D : Trial) (clock : VarianceClockGeometry D) (hk : 0 < k) (H : HistoryTree k)
    (P : SourceTest D k) (hP : ∀ σ, 0 ≤ P σ) (A : AddressedSource D H)
    (ζ : SourceParameters) (color : Fin 2)
     :
    |rankedSourceEvaluation D H.skeleton (rankedSourceTests D A ζ color P)| ≤
      (4 * (k : ℝ)^2 + 2 * k + 1) * (2 * originalTestValue D ζ H.original P) := by
  let V := originalTestValue D ζ H.original P
  have hV : 0 ≤ V := integral_nonneg (fun y => hP _)
  let F := rankedSourceTests D A ζ color P
  have hrow := (rows_of_clockGeometry D clock).1 ζ
  have hprob := (Marked.normalizedRowLawsV3.1 _ _ hrow).2.2.2.2.2.2.2
  have hω : (addressRankMeasure D H.skeleton).real univ ≤ (k : ℝ) := by
    rw [addressRankMeasure_mass]
    exact sub_le_self _ D.floorRange.1.le
  have happ (B : AddressedAppend H) : |graftValue D ζ color (addressedGraft B) P| ≤ 2 * V := by
    have hA := B.after.original.schedule
    have h := graftValue_abs_le D clock.1.1 ζ color (addressedGraft B) P hP
      (hprob B.after.original.depth _ _ hA.2.1 hA.1 hA.2.2)
    rw [integral_addressedGraft_original D ζ P B hk hrow sameOriginalTerminal_of_contraction Marked.originalMarginalV4] at h
    exact h
  have hind (w : ℝ) : |F.independent w| ≤ 2 * V := by
    let G := (A.independent w).original
    have hp : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) (pairGraft G).level (pairGraft G).tree) :=
      hprob G.depth _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    have hb := graftValue_abs_le D clock.1.1 ζ color (pairGraft G)
      (fun _ => 1) (fun _ => zero_le_one) hp
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, hp.measure_univ, ENNReal.toReal_one] at hb
    change |V * graftValue D ζ color (pairGraft G) (fun _ => 1)| ≤ 2 * V
    rw [abs_mul, abs_of_nonneg hV, mul_comm 2 V]
    exact mul_le_mul_of_nonneg_left hb hV
  apply rankedSourceEvaluation_abs_le D H.skeleton F (mul_nonneg (by norm_num) hV) hω
    ?_ (fun i a => happ (A.oldFresh i a)) (fun a b => happ (A.separate a b))
    (fun a => happ (A.same a)) (fun a w => happ (A.branch a w)) hind
  intro i j
  by_cases hij : i ≠ j
  · simpa only [F, rankedSourceTests, dite_eq_left hij] using happ (A.oldPair i j hij)
  · simpa only [F, rankedSourceTests, dite_eq_right hij, abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV

theorem actualSourceDerivative_abs_le (D : Trial) (clock : VarianceClockGeometry D)
    (raw : ActualSourceAxisDerivativeOn D) {k : ℕ} (hk : 0 < k) (H : HistoryTree k)
    (P : SourceTest D k) (hP : ∀ σ, 0 ≤ P σ) (ζ : SourceParameters) (color : Fin 2) :
    ∃ d : ℝ,
      HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P) d
        (Icc 0 1) (ζ color : ℝ) ∧
      |d| ≤ (D.β^2 * (4*(k:ℝ)^2 + 2*k + 1)) * originalTestValue D ζ H.original P := by
  let L : ℝ := 4*(k:ℝ)^2 + 2*k + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  let V := originalTestValue D ζ H.original P
  have hV : 0 ≤ V := integral_nonneg fun _ => hP _
  obtain ⟨A,hA⟩ := sourceRealization_at_time D clock.1.1
  let E := rankedSourceEvaluation D H.skeleton (rankedSourceTests D (A k H) ζ color P)
  refine ⟨incidentVariance D / 2 * E,raw A hA k H hk ζ color P,?_⟩
  have hb : |E| ≤ L * (2*V) := actualRankedSourceEvaluation_abs_le D clock hk H P hP (A k H) ζ color
  obtain ⟨hα₀,hα₁⟩ := incidentVariance_bounds D
  have hα : 0 ≤ incidentVariance D / 2 := div_nonneg hα₀ (by norm_num)
  rw [abs_mul,abs_of_nonneg hα]
  calc
    _ ≤ incidentVariance D / 2 * (L*(2*V)) := mul_le_mul_of_nonneg_left hb hα
    _ = incidentVariance D * (L*V) := by ring
    _ ≤ D.β^2 * (L*V) := mul_le_mul_of_nonneg_right hα₁ (mul_nonneg hL.le hV)
    _ = _ := by ring

theorem actualSourcePositiveComparison (D : Trial) (clock : VarianceClockGeometry D)
    (raw : ActualSourceAxisDerivativeOn D) {k : ℕ} (hk : 0 < k) (H : HistoryTree k)
    (P : SourceTest D k) (hP : ∀ σ, 0 ≤ P σ) :
    let C := D.β^2 * (4*(k:ℝ)^2 + 2*k + 1)
    (∀ (ζ : SourceParameters) (color : Fin 2) (x y : Level), originalTestValue D (sourceAxis ζ color x) H.original P ≤
      Real.exp C * originalTestValue D (sourceAxis ζ color y) H.original P) ∧
    (∀ ζ η, originalTestValue D ζ H.original P ≤
      Real.exp (2*C) * originalTestValue D η H.original P) := by
  intro C
  let F := fun ζ => originalTestValue D ζ H.original P
  have hn (ζ : SourceParameters) : 0 ≤ F ζ := integral_nonneg (fun _ => hP _)
  have hC : 0 < D.β^2 * (4 * (k : ℝ)^2 + 2*k + 1) := by
    have hβ := D.positiveBeta
    positivity
  have hd := actualSourceDerivative_abs_le D clock raw hk H P hP
  have hc (ζ : SourceParameters) (color : Fin 2) (x y : Level) :
      F (sourceAxis ζ color x) ≤ Real.exp C * F (sourceAxis ζ color y) := by
    apply exp_comparison_closed (f := fun t => F (sourceAxis ζ color t)) hC.le
      (fun t _ => hn _) _ x.property y.property
    intro t ht
    let z := sourceAxis ζ color t
    have hzt : z color = (⟨t, ht⟩ : Level) := by
      simpa only [z, sourceAxis_update ζ color (⟨t, ht⟩ : Level)] using
        Function.update_self color (⟨t, ht⟩ : Level) ζ
    have hz (u : ℝ) : sourceAxis z color u = sourceAxis ζ color u := by
      simp [z, sourceAxis, Function.update_idem]
    obtain ⟨d, hd', hb⟩ := hd z color
    refine ⟨d, ?_, hb⟩
    simpa only [hz, hzt] using hd'
  refine ⟨hc, ?_⟩
  intro ζ η
  let z := sourceAxis ζ 0 (η 0 : ℝ)
  have he : sourceAxis z 1 (η 1 : ℝ) = η := by
    rw [sourceAxis_update, show z = Function.update ζ 0 (η 0) from sourceAxis_update ..]
    funext color
    fin_cases color <;> simp [Function.update]
  change F ζ ≤ Real.exp (2 * C) * F η
  have h0 : F ζ ≤ Real.exp C * F z := by
    simpa only [sourceAxis_self] using hc ζ 0 (ζ 0) (η 0)
  have h1 : F z ≤ Real.exp C * F η := by
    simpa only [sourceAxis_self, he] using hc z 1 (z 1) (η 1)
  calc
    F ζ ≤ Real.exp C * F z := h0
    _ ≤ Real.exp C * (Real.exp C * F η) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (2 * C) * F η := by rw [← mul_assoc, ← Real.exp_add, two_mul]

end
end SKSharp
