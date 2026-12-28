module
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.QuadraticRestoration

open private DecoratedTest DecoratedTest.insert independentDecorated totalPairs totalCoefficient
  totalCoefficient_nonneg ChargedHistory ChargedHistory.mono ChargedHistory.pair AllowedLevel pairDefect
  fourthCharge rankCharge rankCharge_nonneg abs_sourceEvaluation_budget terminalJet_bound
  no_terminal_atom incidentHalf_bound jetConstant jetConstant_pos
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates

private theorem abs_differentiate_factorwise {D : Trial} (A : SourceChoices D)
    (hA : RealizedSourceChoices D A) (hρ : 0 < D.ρ) (htop : freeMeasure D {1} = 0)
    (color : Fin 2) (xs : List (DecoratedTest D)) (L : ℕ) (hL : L ≤ 16)
    (hsize : ∀ X ∈ xs, X.raw.arity ≤ L)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hcharged : ∀ X ∈ xs, ChargedHistory D W X.raw.history)
    (receive : List (RawTreeTest D) → ℝ)
    (hrec : ∀ (ys : List (DecoratedTest D)) (V : ℝ), W ≤ V →
      (∀ Y ∈ ys, ChargedHistory D V Y.raw.history) →
      (∀ Y ∈ ys, Y.raw.arity ≤ L + 2) → ys.length ≤ xs.length + 1 →
      totalPairs ys = totalPairs xs + 1 → totalCoefficient ys = totalCoefficient xs →
      |receive (ys.map DecoratedTest.raw)| ≤ C * (V + ∫ w, rankCharge D w ∂freeRanks D.s)) :
    |differentiateSourceProduct A color receive (xs.map DecoratedTest.raw)| ≤
      (xs.length : ℝ) * (10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s)) := by
  induction xs generalizing receive with
  | nil => simp [differentiateSourceProduct]
  | cons X xs ih =>
    have htail : ∀ Y ∈ xs, ChargedHistory D W Y.raw.history :=
      fun Y hy => hcharged Y (by simp [hy])
    have hsizeTail : ∀ Y ∈ xs, Y.raw.arity ≤ L := fun Y hy => hsize Y (by simp [hy])
    have hx := hcharged X (by simp)
    have hxSize : X.raw.arity ≤ L := hsize X (by simp)
    have hh : |sourceEvaluationFor X.raw (A _ X.raw.history)
        (sourcePairTest D color (sourceDefect D))
        (fun ys => receive (ys ++ xs.map DecoratedTest.raw))| ≤
        10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
      apply abs_sourceEvaluation_budget X (hA _ _ X.arity_pos).1 hρ htop hW hC hx
        (hxSize.trans hL) color
      · intro B V hV hb
        have ha := (Marked.addressedAppend_arity_bounds B).2
        exact hrec (X.insert B color :: xs) V hV
          (by
            intro Z hZ
            rcases List.mem_cons.mp hZ with rfl | hZ
            · exact hb
            · exact (htail Z hZ).mono hV)
          (by
            intro Z hZ
            rcases List.mem_cons.mp hZ with rfl | hZ
            · change B.arity ≤ L + 2
              omega
            · exact (hsizeTail Z hZ).trans (by omega))
          (by simp)
          (by simp [totalPairs, DecoratedTest.insert]; omega)
          rfl
      · intro J V hV hj
        exact hrec (X :: independentDecorated J color :: xs) V hV
          (by
            intro Z hZ
            simp only [List.mem_cons] at hZ
            rcases hZ with rfl | rfl | hZ
            · exact hx.mono hV
            · exact hj
            · exact (htail Z hZ).mono hV)
          (by
            intro Z hZ
            simp only [List.mem_cons] at hZ
            rcases hZ with rfl | rfl | hZ
            · omega
            · change 2 ≤ L + 2
              omega
            · exact (hsizeTail Z hZ).trans (by omega))
          (by simp)
          (by change X.pairs.length + (1 + totalPairs xs) = X.pairs.length + totalPairs xs + 1; omega)
          (by change X.coefficient * (1 * totalCoefficient xs) =
            X.coefficient * totalCoefficient xs; rw [one_mul])
    have ht := ih hsizeTail htail (fun ys => receive (X.raw :: ys)) (by
      intro ys V hV hc hsz hlen hp ha
      exact hrec (X :: ys) V hV
        (by
          intro Z hZ
          rcases List.mem_cons.mp hZ with rfl | hZ
          · exact hx.mono hV
          · exact hc Z hZ)
        (by
          intro Z hZ
          rcases List.mem_cons.mp hZ with rfl | hZ
          · omega
          · exact hsz Z hZ)
        (by simpa using Nat.succ_le_succ hlen)
        (by change X.pairs.length + totalPairs ys = X.pairs.length + totalPairs xs + 1; omega)
        (by change X.coefficient * totalCoefficient ys = X.coefficient * totalCoefficient xs; rw [ha]))
    simp only [List.map_cons, differentiateSourceProduct]
    refine (abs_add_le _ _).trans ((add_le_add hh ht).trans_eq ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

set_option maxHeartbeats 800000 in

private theorem sourceJet_fourth_bound_factorwise {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (β : ℝ) (hβ : D.β = β) (ζ : SourceParameters) {C : ℝ} (hC : 0 ≤ C)
    (hMoment : ∀ (X : DecoratedTest D), X.raw.arity ≤ 16 → ∀ ab ∈ X.pairs,
      AllowedLevel D (fourthCharge D (pairMeet X.raw.history.original ab))
        (pairMeet X.raw.history.original ab) →
      originalTestValue D ζ X.raw.history.original (fun σ => |pairDefect X.raw ab σ| ^ 4) ≤
        C * fourthCharge D (pairMeet X.raw.history.original ab))
    (moves : List (Fin 2)) (xs : List (DecoratedTest D)) (W : ℝ) (hW : 0 ≤ W)
    (hI : ∀ X ∈ xs, ChargedHistory D W X.raw.history)
    (hsize : ∀ X ∈ xs, X.raw.arity + 2 * moves.length ≤ 16)
    (hlen : xs.length + moves.length ≤ 16)
    (hcount : totalPairs xs + moves.length = 4) :
    |sourceJet A ζ moves (xs.map DecoratedTest.raw)| ≤
      jetConstant β ^ moves.length * C * totalCoefficient xs *
        (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  have hρ := sourceTestDomain_time_pos dom
  have hTop := no_terminal_atom dom
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hG := (jetConstant_pos β).le
  induction moves generalizing W xs with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, add_zero] at hsize hcount
    have h := terminalJet_bound normal dom A ζ xs hC hcount hI (by
      intro X hx ab hab
      have hp := (hI X hx).pair (X.distinct ab hab)
      exact hMoment X (hsize X hx) ab hab ⟨hp.1,hp.2.1,le_rfl⟩)
    simp only [List.length_nil, pow_zero, one_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU)
      (mul_nonneg hC (totalCoefficient_nonneg _)))
  | cons color tail ih =>
    let L := 16 - 2 * (color :: tail).length
    have hL : L ≤ 16 := Nat.sub_le ..
    have hsize' : ∀ X ∈ xs, X.raw.arity ≤ L := by
      intro X hX
      have h := hsize X hX
      dsimp [L] at *
      omega
    let c := jetConstant β ^ tail.length * C * totalCoefficient xs
    have hc : 0 ≤ c := by dsimp [c]; positivity [totalCoefficient_nonneg xs]
    have hstep := abs_differentiate_factorwise A hA hρ hTop color xs L hL hsize' hW hc hI
      (sourceJet A ζ tail) (by
        intro ys V hV hY hLabels hLength hPairs hCof
        have hs (X : DecoratedTest D) (hX : X ∈ ys) : X.raw.arity + 2 * tail.length ≤ 16 := by
          have h := hLabels X hX
          dsimp only [L, List.length_cons] at h
          simp only [List.length_cons] at hcount
          omega
        have hl : ys.length + tail.length ≤ 16 := by
          simp only [List.length_cons] at hlen
          omega
        have hp : totalPairs ys + tail.length = 4 := by
          simp only [List.length_cons] at hcount
          omega
        simpa only [c, hCof] using ih ys V (hW.trans hV) hY hs hl hp)
    have hx : (xs.length : ℝ) ≤ 16 := by exact_mod_cast (show xs.length ≤ 16 by omega)
    simp only [sourceJet, abs_mul, List.length_cons, pow_succ']
    calc
      _ ≤ (β^2+1) * ((xs.length : ℝ) * (10000 * c * (W + U))) :=
        mul_le_mul (incidentHalf_bound D β hβ) hstep (abs_nonneg _) (by positivity)
      _ ≤ (β^2+1) * (16 * (10000 * c * (W + U))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
      _ = _ := by dsimp [jetConstant, c, U]; ring

end SKUpper.Route.MarkedHeat.QuadraticRestoration
