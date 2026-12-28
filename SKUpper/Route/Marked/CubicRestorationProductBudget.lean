module
public import SKUpper.Route.Marked.CubicRestorationDecorated
import all SKUpper.Route.Marked.CubicRestorationDecorated
import all SKUpper.Route.Marked.CubicRestorationChargeOne
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private ChargedHistory ChargedHistory.mono rankCharge totalPairs totalCoefficient
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private abs_splitEvaluation_budget from SKUpper.Route.Marked.CubicRestorationChargeOne
open private DecoratedSplitTest DecoratedSplitTest.split DecoratedSplitTest.insert
  insertRestDefect independentSplitDefect from SKUpper.Route.Marked.CubicRestorationDecorated

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private def splitPairs {D : Trial} (xs : List (DecoratedSplitTest D)) : ℕ :=
  totalPairs (xs.map DecoratedSplitTest.rest)

private def splitCoefficient {D : Trial} (xs : List (DecoratedSplitTest D)) : ℝ :=
  totalCoefficient (xs.map DecoratedSplitTest.rest)

def restoredSplitJet {D : Trial} (A : SourceChoices D) (t : ℝ) :
    List (Fin 2) → List (SplitRawTreeTest D) → ℝ
  | [], xs => restoredProductSlope A t xs
  | c :: cs, xs => incidentVariance D / 2 * splitSourceProduct A c false (restoredSplitJet A t cs) xs

private theorem abs_splitProduct_factorwise {D : Trial} (A : SourceChoices D)
    (hA : RealizedSourceChoices D A) (hρ : 0 < D.ρ) (htop : freeMeasure D {1} = 0)
    (color : Fin 2) (xs : List (DecoratedSplitTest D)) (L : ℕ) (hL : L ≤ 16)
    (hsize : ∀ X ∈ xs, X.rest.raw.arity ≤ L)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hcharged : ∀ X ∈ xs, ChargedHistory D W X.rest.raw.history)
    (receive : List (SplitRawTreeTest D) → ℝ)
    (hrec : ∀ (ys : List (DecoratedSplitTest D)) (V : ℝ), W ≤ V →
      (∀ Y ∈ ys, ChargedHistory D V Y.rest.raw.history) →
      (∀ Y ∈ ys, Y.rest.raw.arity ≤ L + 2) → ys.length ≤ xs.length + 1 →
      splitPairs ys = splitPairs xs + 1 → splitCoefficient ys = splitCoefficient xs →
      |receive (ys.map DecoratedSplitTest.split)| ≤ C * (V + ∫ w, rankCharge D w ∂freeRanks D.s)) :
    |splitSourceProduct A color false receive (xs.map DecoratedSplitTest.split)| ≤
      (xs.length : ℝ) * (10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s)) := by
  induction xs generalizing receive with
  | nil => simp [splitSourceProduct]
  | cons X xs ih =>
    have htail : ∀ Y ∈ xs, ChargedHistory D W Y.rest.raw.history :=
      fun Y hy => hcharged Y (by simp [hy])
    have hsizeTail : ∀ Y ∈ xs, Y.rest.raw.arity ≤ L := fun Y hy => hsize Y (by simp [hy])
    have hx := hcharged X (by simp)
    have hxSize : X.rest.raw.arity ≤ L := hsize X (by simp)
    have hh : |splitEvaluationFor X.split (A _ X.rest.raw.history) color false
        (fun ys => receive (ys ++ xs.map DecoratedSplitTest.split))| ≤
        10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
      apply abs_splitEvaluation_budget X.split (hA _ _ X.rest.arity_pos).1 hρ htop hW hC hx
        X.rest.arity_pos (hxSize.trans hL) color
      · intro B V hV hb
        have ha := (Marked.addressedAppend_arity_bounds B).2
        change B.arity ≤ X.rest.raw.arity + 2 at ha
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
          (by simp [splitPairs, totalPairs, DecoratedSplitTest.insert, insertRestDefect] <;> omega)
          rfl
      · intro J V hV hj
        exact hrec (X :: independentSplitDefect J color :: xs) V hV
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
          (by change X.rest.pairs.length + (1 + splitPairs xs) = X.rest.pairs.length + splitPairs xs + 1; omega)
          (by change X.rest.coefficient * (1 * splitCoefficient xs) =
            X.rest.coefficient * splitCoefficient xs; rw [one_mul])
    have ht := ih hsizeTail htail (fun ys => receive (X.split :: ys)) (by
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
        (by change X.rest.pairs.length + splitPairs ys = X.rest.pairs.length + splitPairs xs + 1; omega)
        (by change X.rest.coefficient * splitCoefficient ys = X.rest.coefficient * splitCoefficient xs; rw [ha]))
    simp only [List.map_cons, splitSourceProduct]
    refine (abs_add_le _ _).trans ((add_le_add hh ht).trans_eq ?_)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

end SKUpper.Route.MarkedHeat.CubicRestoration
