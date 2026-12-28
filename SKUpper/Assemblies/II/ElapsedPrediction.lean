module
public import SKUpper.Statements.II.ElapsedPrediction
public import SKUpper.Statements.II.ElapsedPredictionParts

public section
open MeasureTheory
namespace SKUpper

theorem elapsedPrediction_of_deps :
    ElapsedPredictionConditionalHellingerStatement →
    ElapsedPredictionRawProjectedSquaresStatement →
    ElapsedPredictionStatement := by
  intro hellinger squares D hN ht Ω _ X a b hab hX V hV lo hi hlo
  by_cases hs : elapsedClock D a b = 0
  · exact (squares D hN ht Ω X a b hab hX V hV (Or.inl hs)).1 lo hi hlo
  by_cases hz : V =ᵐ[(X.law : Measure Ω)] 0
  · exact (squares D hN ht Ω X a b hab hX V hV (Or.inr hz)).1 lo hi hlo
  exact hellinger D hN ht Ω X a b hab hX V hV hs hz lo hi hlo

end SKUpper
