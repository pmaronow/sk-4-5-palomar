module
public import SX.Short.Statements.GrowthBase

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp.Short.Proofs
noncomputable section

open SKSharp UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

public theorem GrowthMoments : SKSharp.GrowthMomentsStatement := by
  unfold SKSharp.GrowthMomentsStatement SKSharp.GrowthNext
  intro p j
  have hraw := SKSharp.UpperFlank.trial_trimmed_raw_moments p.hβ p.hC p.hQ p.htop
  have hrep := SKSharp.UpperFlank.trial_trimmed_replica_moments p.hβ p.hC p.hQ p.htop
  have hboth := hraw.and hrep
  refine Filter.Eventually.of_forall fun k => ?_
  filter_upwards [hboth] with N hN
  intro R hF
  obtain ⟨hS, hF2⟩ := hF
  obtain ⟨-, hDN, -, hDρ, -⟩ := hS
  obtain ⟨hνfin, hνle, hνband, hζle, -, -, -, -, hmark⟩ := hF2
  have e1 : (atProfile R.O R.μ).ρ = R.ρ := hDρ
  have e2 : (atProfile R.O R.μ).N = N := hDN
  have hA : R.A = R.ρ / hardStart N := by
    show R.D.ρ / hardStart R.D.N = R.ρ / hardStart N
    rw [hDρ, hDN]
  have hW : R.W = UpperFlank.width (radius N) (R.ρ / hardStart N) := by
    simp only [GrowthRow.W, GrowthRow.r, GrowthRow.A, GrowthRow.D]
    rw [e1, e2]
  have hEarly := R.early
  rw [e1, e2] at hEarly
  have hHigh := R.high
  rw [e1, e2] at hHigh
  have hBand : ∀ᵐ y ∂ R.ν, y ∈ closedBand R.D p.top (R.ρ / hardStart N) R.v := by
    rw [← hA]
    exact hνband
  have hζ' : R.ζ ≤ trimmedMeasure R.ν (UpperFlank.width (radius N) (R.ρ / hardStart N))
      (UpperFlank.width (radius N) (R.ρ / hardStart N) / flankFactor (R.ρ / hardStart N) R.v) := by
    rw [← hW, ← hA]
    exact hζle
  have hνI : IsFiniteMeasure R.ν := hνfin
  have hζI : IsFiniteMeasure R.ζ := R.ζfin
  have key := hN.1 R.ρ R.hρ R.half R.O R.node R.ordinary R.μ R.pen _ R.cdf R.small hEarly R.v
    hHigh R.low (ν := R.ν) (ζ := R.ζ) hνle hBand hζ'
  have key2 := hN.2 R.ρ R.hρ R.half R.O R.node R.ordinary R.μ R.pen _ R.cdf R.small hEarly R.v
    hHigh R.low (ν := R.ν) (ζ := R.ζ) hνle hBand hζ'
  rw [← hW] at key key2
  have hboth' := key.and key2
  intro a ha
  obtain ⟨hm, hle⟩ := hmark a ha
  have hz := ae_of_ae_map hm.aemeasurable (ae_mono hle hboth')
  filter_upwards [hz] with z hz'
  intro l hl hl0
  dsimp only
  exact ⟨hz'.2 l hl hl0, (hz'.1 l hl hl0).bound⟩

end
end SKSharp.Short.Proofs
