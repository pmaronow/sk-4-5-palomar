module
public import SKUpper.Marked.ProtectedHeat

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked

theorem protectedMixedDerivative {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (norm : RawNormalizationStatement) (slopes : SourceSlopesStatement) (third : SourceThirdSlopesStatement)
    (π : Measure ProtectedIndex) (Z : SourceTest D 4) (w : ProtectedIndex → ℝ) (hw : Integrable w π)
    (hm : ∀ ζ moves, moves.length ≤ 1 → AEStronglyMeasurable (protectedJet A Z w ζ moves) π) :
    let I := Icc (0:ℝ) 1
    let value := fun x y => ∫ z, protectedJet A Z w (squareParameters x y) [] z ∂π
    let J := fun moves => ∫ z, protectedJet A Z w (squareParameters 0 0) moves z ∂π
    derivWithin (fun y => derivWithin (fun x => value x y) I 0) I 0 = J [0,1] ∧
    derivWithin (fun x => derivWithin (value x) I 0) I 0 = J [1,0] ∧ J [0,1] = J [1,0] := by
  intro I value J
  let V := fun moves x y => ∫ z, protectedJet A Z w (squareParameters x y) moves z ∂π
  have h := protectedIntegralSlope K tag hD A hA norm slopes π Z w hw hm
  have axis₀ (x y r : ℝ) : sourceAxis (squareParameters x y) 0 r = squareParameters r y := by
    funext i
    fin_cases i <;> simp [sourceAxis,squareParameters,Function.update]
  have axis₁ (x y r : ℝ) : sourceAxis (squareParameters x y) 1 r = squareParameters x r := by
    funext i
    fin_cases i <;> simp [sourceAxis,squareParameters,Function.update]
  have h₀ (moves : List (Fin 2)) (length : moves.length ≤ 1) (y : ℝ) :
      HasDerivWithinAt (fun x => V moves x y) (V (moves++[0]) 0 y) I 0 := by
    have coord : ((squareParameters 0 y 0 : Level) : ℝ) = 0 := by simp [squareParameters,sourceParameter]
    simpa only [V,I,axis₀,coord] using h (squareParameters 0 y) 0 moves length
  have h₁ (moves : List (Fin 2)) (length : moves.length ≤ 1) (x : ℝ) :
      HasDerivWithinAt (V moves x) (V (moves++[1]) x 0) I 0 := by
    have coord : ((squareParameters x 0 1 : Level) : ℝ) = 0 := by simp [squareParameters,sourceParameter]
    simpa only [V,I,axis₁,coord] using h (squareParameters x 0) 1 moves length
  have unique : UniqueDiffWithinAt ℝ I 0 := uniqueDiffOn_Icc_zero_one 0 (by simp)
  have first (y : ℝ) : derivWithin (fun x => value x y) I 0 = V [0] 0 y :=
    (h₀ [] (by decide) y).derivWithin unique
  have second (x : ℝ) : derivWithin (value x) I 0 = V [1] x 0 :=
    (h₁ [] (by decide) x).derivWithin unique
  refine ⟨?_, ?_, protectedIntegralMixed K tag hD A hA norm slopes third π Z w⟩
  · simp_rw [first]
    exact (h₁ [0] (by decide) 0).derivWithin unique
  · simp_rw [second]
    exact (h₀ [1] (by decide) 0).derivWithin unique

end SKUpper.Marked
