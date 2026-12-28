module
public import UOrderedBandReceipt
public import UShortRecover

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

structure LongSignedPrices (D : Trial) (η : Measure Level) (A H B C k : ℝ)
    (π : Measure (Level × Level)) (linear quadratic remaining : Level × Level → ℝ) : Prop where
  readout : (∫ z, shortCovarianceDifference D H (multiplierGap D) z ∂π) ≤
    (∫ z, linear z ∂π) + (∫ z, quadratic z ∂π) + (∫ z, remaining z ∂π)
  linear_price : (∫ z, linear z ∂π) ≤ C*logSize D.N^k*(H/clockMass D.N D.β D.ρ)
  quadratic_price : (∫ z, quadratic z ∂π) ≤ C*logSize D.N^k*
    (pressureBudget D.N*A^(-(3/100:ℝ)))
  remaining_price : (∫ z, remaining z ∂π) ≤ C*logSize D.N^k*
    (pressureBudget D.N*A^(-(1/100:ℝ))+B*H*integratedVariance D η+
      H/clockMass D.N D.β D.ρ)

def LongSignedPrice (D : Trial) (η : Measure Level) (A H B C k : ℝ)
    (π : Measure (Level × Level)) : Prop :=
  (∫ z, shortCovarianceDifference D H (multiplierGap D) z ∂π) ≤ C*logSize D.N^k*
    (2*H/clockMass D.N D.β D.ρ+pressureBudget D.N*A^(-(3/100:ℝ))+
      pressureBudget D.N*A^(-(1/100:ℝ))+B*H*integratedVariance D η)

theorem LongSignedPrices.price {D : Trial} {η : Measure Level} {A H B C k : ℝ}
    {π : Measure (Level × Level)} {linear quadratic remaining : Level × Level → ℝ}
    (h : LongSignedPrices D η A H B C k π linear quadratic remaining) :
    LongSignedPrice D η A H B C k π := by
  unfold LongSignedPrice
  exact (h.readout.trans (add_le_add (add_le_add h.linear_price h.quadratic_price) h.remaining_price)).trans_eq
    (by ring)

end
end SKSharp.UpperFlank
