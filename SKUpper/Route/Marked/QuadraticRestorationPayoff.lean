module
public import SKUpper.Route.Marked.QuadraticRestorationNativeDerivative
public import SKUpper.Assemblies.III.TaylorOverlapTransport
import all SKUpper.Route.Marked.QuadraticRestorationJetBudget
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.QuadraticRestoration

open private DecoratedTest baseDecorated totalCoefficient totalPairs ChargedHistory AllowedLevel
  pairDefect fourthCharge rankCharge rankCharge_nonneg jetConstant jetConstant_pos
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceJet_fourth_bound_factorwise from SKUpper.Route.Marked.QuadraticRestorationJetBudget

private def pairedRestFactor {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (hFirst : X.first.1 ≠ X.first.2)
    (hSecond : X.second.1 ≠ X.second.2) (F : SourceTest D X.arity) (B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ σ, |F σ| ≤ B) : DecoratedTest D where
  raw := ⟨X.arity, X.history, fun σ => F σ * appendRestMoment X false σ⟩
  arity_pos := Nat.zero_lt_of_lt X.first.1.isLt
  coefficient := B
  coefficient_nonneg := hB
  pairs := [X.first, X.second]
  distinct := by
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl
    · exact hFirst
    · exact hSecond
  bound := by
    intro σ
    simp only [abs_mul, appendRestMoment, restoredDefect, Bool.false_eq_true, ite_false,
      pairDefect, pairMeet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_le_mul_of_nonneg_right (hF σ) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

set_option maxHeartbeats 750000 in

private theorem quadraticRestJet_charged {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    (t : ℝ) {C W R : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hMoment : ∀ (k : ℕ), 0 < k → k ≤ 16 → ∀ (H : HistoryTree k) (a b : Fin k),
      a ≠ b → pairMeet H.original (a,b) ∈ freeSupport D → pairMeet H.original (a,b) ≠ 1 →
      originalTestValue D (sourceFace 0 t) H.original
        (fun σ => |sourceDefect D (pairMeet H.original (a,b)) (σ a) (σ b)| ^ 4) ≤
      C * fourthCharge D (pairMeet H.original (a,b)))
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (hSize : X.arity ≤ 8)
    (hFirst : X.first.1 ≠ X.first.2) (hSecond : X.second.1 ≠ X.second.2)
    (hCharged : ChargedHistory D W X.history)
    (test : Option (SourceTest D X.arity))
    (hTest : match test with | none => 1 ≤ R | some F => ∀ σ, |F σ| ≤ 2 * R) :
    |quadraticRestJet A X test [1,1] t| ≤
      4 * (jetConstant β ^ 2 * C) * R * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  let E := jetConstant β ^ 2 * C
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hd (xs : List (DecoratedTest D))
      (hI : ∀ Y ∈ xs, ChargedHistory D W Y.raw.history)
      (hS : ∀ Y ∈ xs, Y.raw.arity + 4 ≤ 16) (hL : xs.length ≤ 14)
      (hp : totalPairs xs = 2) :
      |sourceJet A (sourceFace 0 t) [1,1] (xs.map DecoratedTest.raw)| ≤
        E * totalCoefficient xs * (W + U) :=
    sourceJet_fourth_bound_factorwise normal dom A hA β hβ (sourceFace 0 t) hC
      (by
        intro Y hy ab hab ha
        exact hMoment Y.raw.arity Y.arity_pos hy Y.raw.history ab.1 ab.2
          (Y.distinct ab hab) ha.1 ha.2.1)
      [1,1] xs W hW hI hS (by change xs.length + 2 ≤ 16; omega)
      (by change totalPairs xs + 2 = 4; omega)
  let P := pairedRestFactor (D := D) X hFirst hSecond (fun _ => 1) 1 zero_le_one (by simp)
  have hp : |sourceJet A (sourceFace 0 t) [1,1] [P.raw]| ≤ E * (W + U) := by
    have h := hd [P] (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; exact hCharged)
      (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change X.arity + 4 ≤ 16; omega)
      (by change 1 ≤ 14; decide) rfl
    simpa only [totalCoefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      show P.coefficient = 1 from rfl, mul_one] using h
  cases test with
  | none =>
    have he : P.raw = ⟨X.arity, X.history, appendRestMoment (D := D) X false⟩ := by
      dsimp [P, pairedRestFactor]
      simp only [one_mul]
    rw [quadraticRestJet, ← he]
    have hr : 1 ≤ R := hTest
    exact hp.trans (mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg hW hU))
  | some F =>
    let B := 2 * R
    have hB : 0 ≤ B := by dsimp [B]; positivity
    let FP := pairedRestFactor (D := D) X hFirst hSecond F B hB hTest
    let F₀ := baseDecorated ⟨X.arity, X.history, F⟩ (Nat.zero_lt_of_lt X.first.1.isLt) B hB hTest
    have h₁ : |sourceJet A (sourceFace 0 t) [1,1] [FP.raw]| ≤ E * B * (W + U) := by
      have h := hd [FP] (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; exact hCharged)
        (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change X.arity + 4 ≤ 16; omega)
        (by change 1 ≤ 14; decide) rfl
      simpa only [totalCoefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        show FP.coefficient = B from rfl, mul_one] using h
    have h₂ : |sourceJet A (sourceFace 0 t) [1,1] [F₀.raw,P.raw]| ≤ E * B * (W + U) := by
      have h := hd [F₀,P]
        (by
          intro Y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> exact hCharged)
        (by
          intro Y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl <;> (change X.arity + 4 ≤ 16; omega))
        (by change 2 ≤ 14; decide) rfl
      simpa only [totalCoefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        show F₀.coefficient = B from rfl, show P.coefficient = 1 from rfl, mul_one] using h
    have he : P.raw = ⟨X.arity, X.history, appendRestMoment (D := D) X false⟩ := by
      dsimp [P, pairedRestFactor]
      simp only [one_mul]
    rw [quadraticRestJet, activeRowRawJet, ← he]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [B, E]; ring))

end SKUpper.Route.MarkedHeat.QuadraticRestoration
