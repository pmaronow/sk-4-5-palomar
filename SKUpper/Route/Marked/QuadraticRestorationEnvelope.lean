module
public import SKUpper.Route.Marked.QuadraticRestorationNativeDerivative
public import SKUpper.Marked.ComparisonJetBound
import all SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.QuadraticRestoration

open private raw_probability appendRestMoment_bound from SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3

set_option maxHeartbeats 500000 in

theorem quadraticRestJet_envelope {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (hSize : X.arity ≤ 8) (test : Option (SourceTest D X.arity)) {M : ℝ} (hM : 1 ≤ M)
    (hTest : ∀ F, test = some F → ∀ σ, |F σ| ≤ M) (moves : List (Fin 2)) (t : ℝ) :
    |quadraticRestJet A X test moves t| ≤ 2 * Marked.sourceJetEnvelope D moves.length 16 (4 * M) := by
  let P := appendRestMoment (D := D) X false
  let E := Marked.sourceJetEnvelope D moves.length 16 (4 * M)
  have hE : 0 ≤ E := Marked.sourceJetEnvelope_nonneg _ _ _ (by linarith)
  have hX : 0 < X.arity := Nat.zero_lt_of_lt X.first.1.isLt
  have hP (σ : Fin X.arity → SourceSpin D) : |P σ| ≤ 4 := appendRestMoment_bound X σ
  have hP' (σ : Fin X.arity → SourceSpin D) : |P σ| ≤ 4 * M := (hP σ).trans (by linarith)
  have raw (xs : List (RawTreeTest D)) (hs : Marked.rawTestArity xs ≤ 16)
      (hb : Marked.rawTestsBounded (4 * M) xs) : |sourceJet A (sourceFace 0 t) moves xs| ≤ E :=
    Marked.abs_sourceJet_le A (sourceFace 0 t) moves xs 16 _
      (by linarith) hs hb (fun _ H => raw_probability normal dom _ H.original)
  have one (F : SourceTest D X.arity) (hF : ∀ σ, |F σ| ≤ 4 * M) :
      |sourceJet A (sourceFace 0 t) moves [⟨X.arity,X.history,F⟩]| ≤ E :=
    raw _ (by simpa [Marked.rawTestArity] using hSize.trans (by decide : 8 ≤ 16))
      (by intro Y hY; rcases List.mem_singleton.mp hY with rfl; exact ⟨hX,hF⟩)
  cases test with
  | none => exact (one P hP').trans (by linarith)
  | some F =>
    have hf := hTest F rfl
    have hPF σ : |F σ * P σ| ≤ 4 * M := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hP σ) (hf σ) (abs_nonneg _) (by norm_num)
    have hPair := raw [⟨X.arity,X.history,F⟩,⟨X.arity,X.history,P⟩]
      (by simp [Marked.rawTestArity]; omega)
      (by
        intro Y hY
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hY
        rcases hY with rfl | rfl
        · exact ⟨hX, fun σ => (hf σ).trans (by linarith)⟩
        · exact ⟨hX,hP'⟩)
    exact (abs_sub _ _).trans ((add_le_add (one _ hPF) hPair).trans_eq (by ring))

end SKUpper.Route.MarkedHeat.QuadraticRestoration
