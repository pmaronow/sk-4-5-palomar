module
public import SKUpper.Route.Marked.CubicRestorationMomentAdapter
public import SKUpper.Route.Marked.CubicRestorationProductBudget
public import SKUpper.Route.Marked.CubicReachableAxis
import all SKUpper.Route.Marked.CubicRestorationDecorated
import all SKUpper.Route.Marked.CubicRestorationProductBudget
import all SKUpper.Route.Marked.CubicRestorationUniformBudget
import all SKUpper.Route.Marked.CubicRestorationMomentAdapter
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import SKUpper.Assemblies.III.TaylorOverlapTransport
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private DecoratedSplitTest DecoratedSplitTest.split baseSplitDecorated baseSplitDecorated_split
  from SKUpper.Route.Marked.CubicRestorationDecorated
open private splitPairs splitCoefficient from SKUpper.Route.Marked.CubicRestorationProductBudget
open private restoredSplitJet_fourth_bound from SKUpper.Route.Marked.CubicRestorationUniformBudget
open private fourthRestMoment_decorated from SKUpper.Route.Marked.CubicRestorationMomentAdapter
open private ChargedHistory rankCharge integrated_rankCharge jetConstant abs_sourceProbeFeature
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

private theorem originalSplitLists_paid
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {C W : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hMoment : FourthRestMomentBound D t C)
    (moves : List (Fin 2)) (hmoves : moves.length = 3)
    (xs : List (DecoratedSplitTest D)) (hsize : ∀ X ∈ xs, X.rest.raw.arity ≤ 8)
    (hlen : xs.length ≤ 12) (hzero : splitPairs xs = 0)
    (hCharged : ∀ X ∈ xs, ChargedHistory D W X.rest.raw.history) :
    |restoredSplitJet A t moves (xs.map DecoratedSplitTest.split)| ≤
      jetConstant β ^ 4 * C * splitCoefficient xs * (W + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  have h := restoredSplitJet_fourth_bound jets normal dom A hA β hβ ht hC
    (fourthRestMoment_decorated hMoment) moves xs W hW hCharged
    (fun X hx => by rw [hmoves]; have := hsize X hx; omega)
    (by rw [hmoves]; omega) (by rw [hzero,hmoves])
  rw [hmoves, integrated_rankCharge D (sourceTestDomain_time_pos dom)] at h
  exact h

private theorem oneOriginalSplit_paid
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {C W : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hMoment : FourthRestMomentBound D t C)
    (moves : List (Fin 2)) (hmoves : moves.length = 3)
    (H : HistoryTree 2) (hH : ChargedHistory D W H) :
    |restoredSplitJet A t moves (mixedCubicOneOriginalFactors D H)| ≤
      jetConstant β ^ 4 * C * (W + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  let X : SplitRawTreeTest D := ⟨2,H,
    fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1),fun _ => 1⟩
  have hs (σ) : |X.scalarTest σ| ≤ 1 := by
    simp [X,abs_mul,abs_sourceProbeFeature]
  let Z := baseSplitDecorated X (by change 0 < 2; decide) 1 zero_le_one (by simp [X]) hs
  have h := originalSplitLists_paid jets normal dom A hA β hβ ht hC hW hMoment moves hmoves [Z]
    (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change 2 ≤ 8; decide)
    (by change 1 ≤ 12; decide) rfl
    (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; exact hH)
  have hZ : Z.split = X := baseSplitDecorated_split _ _ _ _ _ _
  simpa only [List.map_cons,List.map_nil,hZ,show [X] = mixedCubicOneOriginalFactors D H from rfl,
    show splitCoefficient [Z] = 1 by change 1 * 1 = (1:ℝ); norm_num,mul_one] using h

private theorem protectedSplit_paid
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {C W : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hMoment : FourthRestMomentBound D t C)
    (moves : List (Fin 2)) (hmoves : moves.length = 3)
    (H : HistoryTree 4) (hH : ChargedHistory D W H) (q : Level) :
    |restoredSplitJet A t moves (mixedCubicProtectedFactors D q H false) -
      restoredSplitJet A t moves (mixedCubicProtectedFactors D q H true)| ≤
      (4 * (jetConstant β ^ 4 * C)) * endpointWidth D.N *
        (W + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  let P (σ : Fin 4 → SourceSpin D) := sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let Q (σ : Fin 4 → SourceSpin D) := rawProtectedTest D q false (σ 2) (σ 3)
  let R := 2 * endpointWidth D.N
  have hR : 0 ≤ R := by dsimp [R,endpointWidth]; positivity
  let X : SplitRawTreeTest D := ⟨4,H,P,Q⟩
  let U : SplitRawTreeTest D := ⟨4,H,P,fun _ => 1⟩
  let V : SplitRawTreeTest D := ⟨4,H,fun _ => 1,Q⟩
  have hp (σ) : |P σ| ≤ 1 := by simp [P,abs_mul,abs_sourceProbeFeature]
  have hq (σ) : |Q σ| ≤ R := rawProtectedTest_abs_le D q false _ _
  let X' := baseSplitDecorated X (by change 0 < 4; decide) R hR hq hp
  let U' := baseSplitDecorated U (by change 0 < 4; decide) 1 zero_le_one (by simp [U]) hp
  let V' := baseSplitDecorated V (by change 0 < 4; decide) R hR hq (by simp [V])
  have hX : X'.split = X := baseSplitDecorated_split _ _ _ _ _ _
  have hU : U'.split = U := baseSplitDecorated_split _ _ _ _ _ _
  have hV : V'.split = V := baseSplitDecorated_split _ _ _ _ _ _
  have h₁ := originalSplitLists_paid jets normal dom A hA β hβ ht hC hW hMoment moves hmoves [X']
    (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change 4 ≤ 8; decide)
    (by change 1 ≤ 12; decide) rfl
    (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; exact hH)
  have h₂ := originalSplitLists_paid jets normal dom A hA β hβ ht hC hW hMoment moves hmoves [U',V']
    (by intro Y hy; simp only [List.mem_cons,List.not_mem_nil,or_false] at hy;
        rcases hy with rfl | rfl <;> (change 4 ≤ 8; decide)) (by change 2 ≤ 12; decide) rfl
    (by intro Y hy; simp only [List.mem_cons,List.not_mem_nil,or_false] at hy;
        rcases hy with rfl | rfl <;> exact hH)
  have hCX : splitCoefficient [X'] = R := by change R * 1 = R; rw [mul_one]
  have hCUV : splitCoefficient [U', V'] = R := by change 1 * (R * 1) = R; simp
  simp only [List.map_cons,List.map_nil,hX,hU,hV,hCX,hCUV] at h₁ h₂
  change |restoredSplitJet A t moves [X] - restoredSplitJet A t moves [U,V]| ≤ _
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [R]; ring))

end SKUpper.Route.MarkedHeat.CubicRestoration
