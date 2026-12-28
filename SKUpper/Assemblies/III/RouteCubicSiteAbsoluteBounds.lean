module
public import SKUpper.Assemblies.III.RouteCubicSiteSlope
public import SKUpper.Route.Marked.CubicRankVariation
public import SKUpper.Route.RestorationSlopeAxis
import all SKUpper.Route.RestorationSlopeAxis
import all SKUpper.Assemblies.III.RouteCubicSiteJet
import all SKUpper.Route.SplitIndependentRankKernel
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace SKUpper.Route.CubicSite

open Marked.NativeSchedule (history_arity_pos)
open MarkedHeat (abs_splitSourceProduct_of_occurrences abs_split_terminal_product)
open RestorationSlope (BoundedFactor)
open RestorationNative (Protection)
open private RestorationSlope.insert_bounded RestorationSlope.independent_bounded
  from SKUpper.Route.RestorationSlopeAxis
open private jetBudget_nonneg from SKUpper.Assemblies.III.RouteCubicSiteJet
open private restoredDefect_abs_le from SKUpper.Route.SplitIndependentRankKernel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem weakenFactor {D : Trial} {X : SplitRawTreeTest D} {a b : ℝ}
    (hX : BoundedFactor a X) (hab : a ≤ b) : BoundedFactor b X :=
  ⟨hX.1, fun σ => (hX.2.1 σ).trans hab, fun σ => (hX.2.2 σ).trans hab⟩

private theorem arity_of_mem {D : Trial} {X : SplitRawTreeTest D} {xs : List (SplitRawTreeTest D)}
    (hX : X ∈ xs) : X.arity ≤ (xs.map SplitRawTreeTest.arity).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨X,hX,rfl⟩)

private theorem length_le_arity {D : Trial} (xs : List (SplitRawTreeTest D)) :
    xs.length ≤ (xs.map SplitRawTreeTest.arity).sum := by
  induction xs with
  | nil => simp
  | cons X xs ih =>
    have hp := history_arity_pos X.history
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem abs_splitSourceJet_le_of_factors {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (t : ℝ) (full : Bool)
    (moves : List (Fin 2)) (xs : List (SplitRawTreeTest D)) (L : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (tests : ∀ X ∈ xs, BoundedFactor B X)
    (size : (xs.map SplitRawTreeTest.arity).sum + 2*moves.length ≤ L) :
    |splitSourceJet A t full moves xs| ≤ jetBudget D.β L moves.length B := by
  induction moves generalizing xs B with
  | nil =>
    have hlen := (length_le_arity xs).trans (by simpa using size)
    simp only [List.length_nil,jetBudget]
    refine (abs_split_terminal_product dom A t full xs hB (fun X hX => (tests X hX).2)).trans ?_
    exact (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg B]) _).trans
      (pow_le_pow_right₀ (by nlinarith) hlen)
  | cons c moves ih =>
    let M := jetBudget D.β L moves.length (4*B)
    have hM : 0 ≤ M := jetBudget_nonneg _ _ _ (by positivity)
    have hs : (xs.map SplitRawTreeTest.arity).sum ≤ L := by omega
    have hlen := (length_le_arity xs).trans hs
    have weaken : B ≤ 4 * B := by linarith
    have hBound := abs_splitSourceProduct_of_occurrences A c full xs (splitSourceJet A t full moves)
      L hM (fun X hX => ⟨(tests X hX).1,(arity_of_mem hX).trans hs⟩) ?_ ?_
    · rw [splitSourceJet,abs_mul,abs_of_nonneg (div_nonneg (Marked.incidentVariance_nonneg D) (by norm_num))]
      calc
        _ ≤ incidentVariance D / 2 * ((xs.length : ℝ) * ((4 * (L : ℝ)^2 + 2 * L + 1) * M)) :=
          mul_le_mul_of_nonneg_left hBound (div_nonneg (Marked.incidentVariance_nonneg D) (by norm_num))
        _ ≤ D.β^2 / 2 * (L * ((4 * (L : ℝ)^2 + 2 * L + 2) * M)) := by
          apply mul_le_mul (by linarith only [incidentVariance_le_beta_sq D]) _
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hM)) (by positivity)
          exact mul_le_mul (by exact_mod_cast hlen) (mul_le_mul_of_nonneg_right (by linarith) hM)
            (mul_nonneg (by positivity) hM) (Nat.cast_nonneg _)
        _ = _ := by simp only [List.length_cons,jetBudget,M]
    · intro pre X post eq u
      have hX := tests X (eq ▸ (by simp : X ∈ pre ++ X :: post))
      let U := u.apply (A X.arity X.history)
      have hU := RestorationSlope.insert_bounded dom.2.1 hB hX U c full
      apply ih _ (by linarith) _ _
      · intro Y hY
        simp only [List.mem_append,List.mem_cons] at hY
        rcases hY with hY | rfl | hY
        · exact weakenFactor ((tests Y (eq ▸ List.mem_append_left _ hY))) weaken
        · exact weakenFactor (hU) (by linarith)
        · exact weakenFactor ((tests Y (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hY)))) weaken
      · have hUsize := (Marked.addressedAppend_arity_bounds U).2
        rw [eq] at size
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_cons] at size ⊢
        change _ + (U.arity + _) + _ ≤ _
        omega
    · intro pre X post eq w
      have hX := tests X (eq ▸ (by simp : X ∈ pre ++ X :: post))
      let H := (A X.arity X.history).independent w
      have hI := RestorationSlope.independent_bounded dom.2.1 H c full
      apply ih _ (by linarith) _ _
      · intro Y hY
        simp only [List.mem_append,List.mem_cons] at hY
        rcases hY with hY | rfl | rfl | hY
        · exact weakenFactor ((tests Y (eq ▸ List.mem_append_left _ hY))) weaken
        · exact weakenFactor (hX) weaken
        · exact weakenFactor (hI) (by linarith)
        · exact weakenFactor ((tests Y (eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hY)))) weaken
      · rw [eq] at size
        simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_cons] at size ⊢
        change _ + (X.arity + (2 + _)) + _ ≤ _
        omega

theorem finite_factor_bounds {D : Trial} (xs : List (SplitRawTreeTest D)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ X ∈ xs, BoundedFactor B X := by
  induction xs with
  | nil => exact ⟨1,le_rfl,by simp⟩
  | cons X xs ih =>
    obtain ⟨B,hB,ht⟩ := ih
    let C : ℝ := B + (∑ σ, |X.scalarTest σ|) + ∑ σ, |X.restTest σ|
    have hS : 0 ≤ ∑ σ, |X.scalarTest σ| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hR : 0 ≤ ∑ σ, |X.restTest σ| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hBC : B ≤ C := by dsimp [C]; linarith
    refine ⟨C,hB.trans hBC,fun Y hY => ?_⟩
    rcases List.mem_cons.1 hY with rfl | hY
    · refine ⟨history_arity_pos Y.history, ?_, ?_⟩
      · intro σ
        have h := Finset.single_le_sum
          (f := fun τ => |Y.scalarTest τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
        exact h.trans (by dsimp [C]; linarith)
      · intro σ
        have h := Finset.single_le_sum
          (f := fun τ => |Y.restTest τ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
        exact h.trans (by dsimp [C]; linarith)
    · exact weakenFactor ((ht Y hY)) hBC

theorem continuation_uniform {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (A : SourceChoices D) (full : Bool) (t : ℝ)
    (moves : List (Fin 2)) (before : List (SplitRawTreeTest D)) (X : SplitRawTreeTest D)
    (after : List (SplitRawTreeTest D)) (c : Fin 2) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ u : WithinMove X.history.vertices X.arity,
        |splitSourceJet A t full moves
          (before ++ X.insert (u.apply (A X.arity X.history)) c full :: after)| ≤ M) ∧
      (∀ w, |splitSourceJet A t full moves
        (before ++ X :: splitIndependentRawTest D ((A X.arity X.history).independent w) c full :: after)| ≤ M) := by
  obtain ⟨B,hB,tests⟩ := finite_factor_bounds (before ++ X :: after)
  let L := ((before ++ X :: after).map SplitRawTreeTest.arity).sum + 2*(c :: moves).length
  let M := jetBudget D.β L moves.length (4*B)
  have hM : 0 ≤ M := jetBudget_nonneg _ _ _ (by positivity)
  have weaken : B ≤ 4 * B := by linarith
  refine ⟨M,hM, ?_, ?_⟩
  · intro u
    let U := u.apply (A X.arity X.history)
    have hU := RestorationSlope.insert_bounded dom.2.1 hB (tests X (by simp)) U c full
    apply abs_splitSourceJet_le_of_factors dom A t full moves _ L (by linarith) _ _
    · intro Y hY
      simp only [List.mem_append,List.mem_cons] at hY
      rcases hY with hY | rfl | hY
      · exact weakenFactor ((tests Y (List.mem_append_left _ hY))) weaken
      · exact weakenFactor (hU) (by linarith)
      · exact weakenFactor ((tests Y (List.mem_append_right _ (List.mem_cons_of_mem _ hY)))) weaken
    · have hUsize := (Marked.addressedAppend_arity_bounds U).2
      simp only [L,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_cons]
      change _ + (U.arity + _) + _ ≤ _
      omega
  · intro w
    let H := (A X.arity X.history).independent w
    have hI := RestorationSlope.independent_bounded dom.2.1 H c full
    apply abs_splitSourceJet_le_of_factors dom A t full moves _ L (by linarith) _ _
    · intro Y hY
      simp only [List.mem_append,List.mem_cons] at hY
      rcases hY with hY | rfl | rfl | hY
      · exact weakenFactor ((tests Y (List.mem_append_left _ hY))) weaken
      · exact weakenFactor ((tests _ (by simp))) weaken
      · exact weakenFactor (hI) (by linarith)
      · exact weakenFactor ((tests Y (List.mem_append_right _ (List.mem_cons_of_mem _ hY)))) weaken
    · simp only [L,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_cons]
      change _ + (X.arity + (2 + _)) + _ ≤ _
      omega

end SKUpper.Route.CubicSite
