module
public import WeakClock
public import EnergyThermalWeightedY
public import EnergyThermalMajorantAbsorb
public import EnergyPairProjection
public import EnergyThermalGeometry
public import ShortThermalActualScalar

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Thermal
open scoped NNReal ENNReal Topology InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 830000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

theorem weighted_thermal_absorption (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (clock : WeakClock D)
    (p q : X → Level) (w : ℝ) (j : ℕ) (Q : X → ℝ) {v d C E E₁ L₁ E₂ L₂ ε s : ℝ}
    (hv : 0 < v) (hd : 0 < d) (hs : 0 < s) (hχ : χ.real univ ≤ 1) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hClockGap : ∀ᵐ z ∂χ, v ≤ (p z:ℝ) ∧ d*(p z:ℝ)^2 ≤
      1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (p z)) (cdf D (p z)))
    (hε : incidentVariance D*ε ≤ (d*v^2)/4)
    (hW : Moving.Weight (Path.law D) χ
      (fun z => (Path.law D)[Path.sidePair D (q z) w j|Path.past D (min (p z) (q z))]) C E)
    (hEq : ∀ᵐ z ∂χ, prefixRun D clock hρ (p z) (q z) w j / 2 =
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (p z)) (cdf D (p z))*
        weightedJ D (p z) (q z) w j+Q z)
    (hCompare : ∀ I : ℝ, 0 ≤ I → Moving.Majorant χ (fun z => weightedJ D (p z) (q z) w j) I →
      Moving.Majorant χ (fun z => |weightedJ D (p z) (q z) w j -
        incidentVariance D/2*prefixRun D clock hρ (p z) (q z) w j|) (E₁+L₁*Real.sqrt I))
    (hOther : ∀ I : ℝ, 0 ≤ I → Moving.Majorant χ (fun z => weightedJ D (p z) (q z) w j) I →
      Moving.Majorant χ Q (E₂+L₂*Real.sqrt I+ε*I)) :
    Moving.Majorant χ (fun z => weightedJ D (p z) (q z) w j)
      (2*((E₁+incidentVariance D*E₂)/(d*v^2)+((L₁+incidentVariance D*L₂)/(d*v^2))^2)+s) := by
  let α := incidentVariance D
  let H := fun z => (Path.law D)[Path.sidePair D (q z) w j|Path.past D (min (p z) (q z))]
  let J := fun z => weightedJ D (p z) (q z) w j
  let R := fun z => prefixRun D clock hρ (p z) (q z) w j / 2
  let A := fun z => scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (p z)) (cdf D (p z))
  have hα : 0 ≤ α := clock.2.1.le
  have hJ (z : X) : J z = weightedLongitudinal D (p z) (H z) := weightedJ_eq_cut D hN hρ _ _ w j
  have hI : Moving.Majorant χ J (4*(C+1+E)) :=
    (weightedLongitudinal_coarse D hN hρ p hW hχ).mono (.of_forall fun z => le_of_eq (hJ z))
  have hI₀ : 0 ≤ 4*(C+1+E) := mul_nonneg (by norm_num) (add_nonneg (add_nonneg hW.main zero_le_one) hW.error)
  have hJN : 0 ≤ᵐ[χ] J := by
    filter_upwards [hW.bounded] with z hz
    rw [hJ z]
    exact integral_nonneg_of_ae (hz.2.mono fun ω hω => mul_nonneg hω (sq_nonneg _))
  have hGap : ∀ᵐ z ∂χ, d*v^2 ≤ 1-α*A z := by
    filter_upwards [hClockGap] with z hz
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hz.1 2) hd.le).trans hz.2
  refine thermalMajorant_absorb hI₀ (add_nonneg hE₁ (mul_nonneg hα hE₂)) (mul_pos hd (sq_pos_of_pos hv))
    hε hs hI ?_
  intro I hI₀ hI
  have hR : Moving.Majorant χ (fun z => |J z-α*R z|) (E₁+L₁*Real.sqrt I) := by
    convert hCompare I hI₀ hI using 1
    funext z
    unfold J R α
    congr 1
    ring
  have h := thermalMajorant_of_signedRow hα hJN hGap hEq hR (hOther I hI₀ hI)
  exact h.enlarge (le_of_eq (by ring))

end
end SKSharp.Energy
