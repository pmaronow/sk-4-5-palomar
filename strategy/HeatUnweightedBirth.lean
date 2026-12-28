module
public import HeatBirthIntegrated

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart

variable (D : Trial)

theorem oneLeaf_zero (t : Level) (w : ℝ) : oneLeaf D t w 0=fun _ => 1 := by
  funext z
  unfold oneLeaf Path.read
  simp only [pow_zero,integral_const,probReal_univ,one_smul]

theorem optionalMoment_zero (hD : 2≤D.N) (hρ : 0<D.ρ) (t q : Level) (w : ℝ) (u : Option Level) :
    optionalMoment D hρ w 0 4 t q u=fourthReplica D q := by
  rw [optionalMoment_integral D hD hρ]
  have h : projectedLocal D t w 0 u =ᵐ[law D] fun _ => 1 := by
    cases u with
    | none => exact (oneLeaf_zero D t w).eventuallyEq
    | some u =>
      change (law D)[oneLeaf D t w 0|past D u] =ᵐ[law D] fun _ => (1:ℝ)
      rw [oneLeaf_zero D t w]
      exact (condExp_const (pastLe hD hρ u) (1:ℝ)).eventuallyEq
  rw [integral_congr_ae (h.mono fun z hz => congrArg (·*fixedPairPower D q 4 z) hz)]
  simp only [one_mul]
  rw [fixedPairPower_integral D hD hρ q 4]
  refine integral_congr_ae (.of_forall fun z => ?_)
  change |centeredOverlap D q z|^4=centeredOverlap D q z^4
  rw [←abs_pow,abs_of_nonneg (by positivity)]

theorem farEnvelope_zero (hD : 2≤D.N) (hρ : 0<D.ρ) (t p q s : Level) (w : ℝ) :
    farEnvelope D hρ w 0 4 t p q s=5*fourthReplica D q := by
  have h (u : Option Level) := optionalMoment_zero D hD hρ t q w u
  have h₀ := h none
  have h₁ (r : Level) := h (some r)
  simp only [optionalMoment,Option.elim] at h₀ h₁
  unfold farEnvelope
  rw [h₀,h₁,h₁,h₁,h₁]
  ring

def unweightedPaid (J : ℝ) : ℝ :=
  let ν := freeMeasure D
  restMultiplier D 0*((1+ν.real univ)^2*localBirthBudget D 1 0 1 J+
    10*(1+ν.real univ)*(∫ q,fourthReplica D q ∂ν))

theorem singletonPaid_zero (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (J : ℝ) :
    singletonPaid D hρ t p 1 0 1 J=unweightedPaid D J := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  unfold singletonPaid unweightedPaid
  dsimp only
  simp_rw [farEnvelope_zero D hD hρ t p _ _ 1]
  rw [show (∫ q,∫ _s : Level, 5*fourthReplica D q ∂ν ∂ν)
      =ν.real univ*5*(∫ q,fourthReplica D q ∂ν) from by
        simp_rw [integral_const,smul_eq_mul,←mul_assoc]
        exact integral_const_mul _ _]
  rw [integral_const_mul]
  unfold ν
  ring

end
end SKSharp.Heat.Spine
