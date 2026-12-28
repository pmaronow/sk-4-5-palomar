module
public import SKUpper.Route.Marked.CubicRestorationChargeOne
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private DecoratedTest pairDefect pairMeet_keep abs_sourceProbeFeature baseDecorated
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

private def insertRestDefect {D : Trial} (X : DecoratedTest D)
    (B : AddressedAppend X.raw.history) : DecoratedTest D where
  raw := X.raw.insert B (sourceDefect D)
  arity_pos := Nat.zero_lt_of_lt B.first.isLt
  coefficient := X.coefficient
  coefficient_nonneg := X.coefficient_nonneg
  pairs := (B.first,B.second) :: X.pairs.map fun ab => (B.keep.spin ab.1, B.keep.spin ab.2)
  distinct := by
    intro ab h
    rcases List.mem_cons.mp h with rfl | h
    · exact B.distinct
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact fun he => X.distinct a ha (B.keep.spin_injective he)
  bound := by
    intro σ
    change (Fin B.arity → SourceSpin D) at σ
    let P (ab : Fin B.arity × Fin B.arity) :=
      |sourceDefect D (pairMeet B.after.original ab) (σ ab.1) (σ ab.2)|
    let z := pairMeet B.after.original (B.first,B.second)
    have he (ab : Fin X.raw.arity × Fin X.raw.arity) :
        P (B.keep.spin ab.1, B.keep.spin ab.2) =
          |pairDefect X.raw ab (σ ∘ B.keep.spin)| := by
      rcases ab with ⟨i,j⟩
      dsimp only [P]
      rw [pairMeet_keep B i j]
      rfl
    change |X.raw.test (σ ∘ B.keep.spin) *
        sourceDefect D z (σ B.first) (σ B.second)| ≤
      X.coefficient * (((B.first,B.second) :: X.pairs.map (fun ab =>
        (B.keep.spin ab.1, B.keep.spin ab.2))).map P).prod
    simp only [abs_mul, List.map_cons, List.prod_cons, List.map_map,
      Function.comp_def, he]
    let r := |sourceDefect D z (σ B.first) (σ B.second)|
    change |X.raw.test (σ ∘ B.keep.spin)| * r ≤ X.coefficient *
      (r * (X.pairs.map fun ab => |pairDefect X.raw ab (σ ∘ B.keep.spin)|).prod)
    exact (mul_le_mul_of_nonneg_right (X.bound _) (abs_nonneg _)).trans_eq (by ring)

private def independentRestDefect {D : Trial} (H : HistoryTree 2) : DecoratedTest D where
  raw := rawIndependentTest D H (sourceDefect D)
  arity_pos := by change 0 < 2; decide
  coefficient := 1
  coefficient_nonneg := zero_le_one
  pairs := [((0 : Fin 2), (1 : Fin 2))]
  distinct := by
    simp only [List.mem_singleton]
    rintro _ rfl
    change (0 : Fin 2) ≠ 1
    decide
  bound := by
    intro σ
    simp only [rawIndependentTest, pairDefect, pairMeet, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    exact le_rfl

private structure DecoratedSplitTest (D : Trial) where
  rest : DecoratedTest D
  scalar : SourceTest D rest.raw.arity
  scalar_bound : ∀ σ, |scalar σ| ≤ 1

private def DecoratedSplitTest.split {D : Trial} (X : DecoratedSplitTest D) : SplitRawTreeTest D :=
  ⟨X.rest.raw.arity, X.rest.raw.history, X.scalar, X.rest.raw.test⟩

private def DecoratedSplitTest.insert {D : Trial} (X : DecoratedSplitTest D)
    (B : AddressedAppend X.rest.raw.history) (c : Fin 2) : DecoratedSplitTest D where
  rest := insertRestDefect X.rest B
  scalar := insertedTest B X.scalar (sourcePairTest D c (fun _ _ _ => 1))
  scalar_bound := by
    intro σ
    simpa only [insertedTest, sourcePairTest, abs_mul, abs_sourceProbeFeature, one_mul, mul_one] using
      X.scalar_bound (σ ∘ B.keep.spin)

private theorem DecoratedSplitTest.split_insert {D : Trial} (X : DecoratedSplitTest D)
    (B : AddressedAppend X.rest.raw.history) (c : Fin 2) :
    (X.insert B c).split = X.split.insert B c false := rfl

private def independentSplitDefect {D : Trial} (H : HistoryTree 2) (c : Fin 2) : DecoratedSplitTest D where
  rest := independentRestDefect H
  scalar := (rawIndependentTest D H (sourcePairTest D c (fun _ _ _ => 1))).test
  scalar_bound := by
    intro σ
    simp [rawIndependentTest, sourcePairTest, abs_mul, abs_sourceProbeFeature]

private theorem independentSplitDefect_split {D : Trial} (H : HistoryTree 2) (c : Fin 2) :
    (independentSplitDefect H c).split = splitIndependentRawTest D H c false := rfl

private def baseSplitDecorated {D : Trial} (X : SplitRawTreeTest D) (hx : 0 < X.arity)
    (B : ℝ) (hB : 0 ≤ B) (hrest : ∀ σ, |X.restTest σ| ≤ B) (hscalar : ∀ σ, |X.scalarTest σ| ≤ 1) : DecoratedSplitTest D :=
  ⟨baseDecorated ⟨X.arity, X.history, X.restTest⟩ hx B hB hrest, X.scalarTest, hscalar⟩

private theorem baseSplitDecorated_split {D : Trial} (X : SplitRawTreeTest D) (hx : 0 < X.arity)
    (B : ℝ) (hB : 0 ≤ B) (hrest : ∀ σ, |X.restTest σ| ≤ B) (hscalar : ∀ σ, |X.scalarTest σ| ≤ 1) :
    (baseSplitDecorated X hx B hB hrest hscalar).split = X := by cases X; rfl

end SKUpper.Route.MarkedHeat.CubicRestoration
