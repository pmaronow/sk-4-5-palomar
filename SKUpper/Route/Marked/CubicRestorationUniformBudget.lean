module
public import SKUpper.Route.Marked.CubicRestorationProductBudget
public import SKUpper.Route.Marked.CubicRestorationLeafFactor
import all SKUpper.Route.Marked.CubicRestorationProductBudget
import all SKUpper.Route.Marked.CubicRestorationDecorated
import all SKUpper.Route.Marked.QuadraticRestorationJetBudget
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private DecoratedTest totalPairs totalCoefficient totalCoefficient_nonneg ChargedHistory
  AllowedLevel pairDefect fourthCharge rankCharge rankCharge_nonneg no_terminal_atom incidentHalf_bound jetConstant jetConstant_pos
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates
open private QuadraticRestoration.sourceJet_fourth_bound_factorwise
  from SKUpper.Route.Marked.QuadraticRestorationJetBudget
open private DecoratedSplitTest DecoratedSplitTest.split from SKUpper.Route.Marked.CubicRestorationDecorated
open private splitPairs splitCoefficient abs_splitProduct_factorwise from SKUpper.Route.Marked.CubicRestorationProductBudget

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private theorem splitCoefficient_nonneg {D : Trial} (xs : List (DecoratedSplitTest D)) :
    0 ≤ splitCoefficient xs := totalCoefficient_nonneg _

private theorem restoredSplitJet_fourth_bound {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (dom : sourceTestDomain D K trial) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (β : ℝ) (hβ : D.β = β) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hMoment : ∀ (X : DecoratedTest D), X.raw.arity ≤ 16 → ∀ ab ∈ X.pairs,
      AllowedLevel D (fourthCharge D (pairMeet X.raw.history.original ab))
        (pairMeet X.raw.history.original ab) →
      originalTestValue D (sourceFace 0 t) X.raw.history.original (fun σ => |pairDefect X.raw ab σ| ^ 4) ≤
        C * fourthCharge D (pairMeet X.raw.history.original ab))
    (moves : List (Fin 2)) (xs : List (DecoratedSplitTest D)) (W : ℝ) (hW : 0 ≤ W)
    (hI : ∀ X ∈ xs, ChargedHistory D W X.rest.raw.history)
    (hsize : ∀ X ∈ xs, X.rest.raw.arity + 2 * (moves.length + 1) ≤ 16)
    (hlen : xs.length + (moves.length + 1) ≤ 16)
    (hcount : splitPairs xs + (moves.length + 1) = 4) :
    |restoredSplitJet A t moves (xs.map DecoratedSplitTest.split)| ≤
      jetConstant β ^ (moves.length + 1) * C * splitCoefficient xs *
        (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  have hρ := sourceTestDomain_time_pos dom
  have hTop := no_terminal_atom dom
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hG := (jetConstant_pos β).le
  induction moves generalizing W xs with
  | nil =>
    let rs := xs.map DecoratedSplitTest.rest
    let es := xs.map DecoratedSplitTest.split
    have hpos : ∀ X ∈ es, 0 < X.arity := by
      intro X hx
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hx
      exact Y.rest.arity_pos
    have hscalar : ∀ X ∈ es, ∀ σ, |X.scalarTest σ| ≤ 1 := by
      intro X hx
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hx
      exact Y.scalar_bound
    have he : es.map restRawFactor = rs.map DecoratedTest.raw := by
      simp only [List.map_map, es, rs]
      rfl
    have hH : ∀ R ∈ rs, ChargedHistory D W R.raw.history := by
      intro R hR
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hR
      exact hI Y hY
    have hS : ∀ R ∈ rs, R.raw.arity + 2 * ([1] : List (Fin 2)).length ≤ 16 := by
      intro R hR
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hR
      exact hsize Y hY
    have hL : rs.length + ([1] : List (Fin 2)).length ≤ 16 := by
      simp only [rs, List.length_map, List.length_cons, List.length_nil, zero_add] at *
      exact hlen
    have hP : totalPairs rs + ([1] : List (Fin 2)).length = 4 := hcount
    have hJ := QuadraticRestoration.sourceJet_fourth_bound_factorwise normal dom A hA β hβ
      (sourceFace 0 t) hC hMoment [1] rs W hW hH hS hL hP
    change |restoredProductSlope A t es| ≤ _
    rw [restoredProductSlope_eq_frozenScalar_mul_restJet jets dom hA es hpos ht, he, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_frozenScalarProduct_le_one normal dom es hscalar)).trans hJ
  | cons color tail ih =>
    let L := 16 - 2 * ((color :: tail).length + 1)
    have hL : L ≤ 16 := Nat.sub_le ..
    have hsize' : ∀ X ∈ xs, X.rest.raw.arity ≤ L := by
      intro X hX
      have h := hsize X hX
      dsimp [L] at *
      omega
    let c := jetConstant β ^ (tail.length + 1) * C * splitCoefficient xs
    have hc : 0 ≤ c := by dsimp [c]; positivity [splitCoefficient_nonneg xs]
    have hstep := abs_splitProduct_factorwise A hA hρ hTop color xs L hL hsize' hW hc hI
      (restoredSplitJet A t tail) (by
        intro ys V hV hY hLabels hLength hPairs hCof
        have hs (X : DecoratedSplitTest D) (hX : X ∈ ys) : X.rest.raw.arity + 2 * (tail.length + 1) ≤ 16 := by
          have h := hLabels X hX
          dsimp only [L, List.length_cons] at h
          simp only [List.length_cons] at hcount
          omega
        have hl : ys.length + (tail.length + 1) ≤ 16 := by
          simp only [List.length_cons] at hlen
          omega
        have hp : splitPairs ys + (tail.length + 1) = 4 := by
          simp only [List.length_cons] at hcount
          omega
        simpa only [c, hCof] using ih ys V (hW.trans hV) hY hs hl hp)
    have hx : (xs.length : ℝ) ≤ 16 := by exact_mod_cast (show xs.length ≤ 16 by omega)
    simp only [restoredSplitJet, abs_mul, List.length_cons, pow_succ']
    calc
      _ ≤ (β^2+1) * ((xs.length : ℝ) * (10000 * c * (W + U))) :=
        mul_le_mul (incidentHalf_bound D β hβ) hstep (abs_nonneg _) (by positivity)
      _ ≤ (β^2+1) * (16 * (10000 * c * (W + U))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
      _ = _ := by dsimp [jetConstant, c, U]; ring

end SKUpper.Route.MarkedHeat.CubicRestoration
