module
public import SX.Lower.Statements.Start
import Curvature
import ExactOrder
import LowerMarkList
import EnergyThermalSignedUnary
import EnergyThermalSignedWeighted
import EnergyThermalProduct
import EnergyThermalWordPrice

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set

public theorem PairThermal : SKSharp.Low.PairThermalStatement := by
  unfold SKSharp.Low.PairThermalStatement
  intro hG
  unfold SKSharp.Low.Uniform
  intro P
  obtain ⟨G, hGeo⟩ := hG P
  have hJ : 0 < P.J.c - P.J.a := sub_pos.mpr P.J.width
  have hη : 0 < P.η := by
    unfold SKSharp.Low.Parameters.η
    exact div_pos hJ (by norm_num)
  have hbuf : 2 * P.η ≤ P.J.c - P.J.a := by
    unfold SKSharp.Low.Parameters.η
    linarith
  obtain ⟨M, hM⟩ := SKSharp.shapeBound
  obtain ⟨Cu, hCu, hU⟩ := SKSharp.Energy.signedStageUnaryThermal P.hβ P.J hη hM P.hA
  obtain ⟨I, hW⟩ := SKSharp.Energy.signedStageWeightedCosts P.hβ P.J hη hbuf hM P.hA 8
  have hCuP : ∀ j : ℕ, Cu ≤ SKSharp.Sides.price j (max I ⌈Cu⌉₊) := fun j =>
    (SKSharp.Sides.Small.fixed j hCu.le).2.trans
      (SKSharp.Energy.price_mono_depth j (le_max_right _ _))
  have hIP : ∀ j : ℕ, SKSharp.Sides.price j I ≤ SKSharp.Sides.price j (max I ⌈Cu⌉₊) :=
    fun j => SKSharp.Energy.price_mono_depth j (le_max_left _ _)
  refine ⟨max I ⌈Cu⌉₊, ?_⟩
  unfold SKSharp.Low.Along at hGeo ⊢
  filter_upwards [hGeo, hU, hW] with b hGb hUb hWb
  filter_upwards [hGb, hUb, hWb] with n hGn hUn hWn
  dsimp only at hUn hWn
  intro X hXb hXn
  have hGX := hGn X hXb hXn
  have : IsFiniteMeasure X.χ := hGX.finite
  have hχle : X.χ ≤ volume := Measure.restrict_le_self
  have hae : ∀ᵐ x ∂X.χ, x ∈ SKSharp.LowerFork.retainedRegion X.D P.J X.t X.L X.r P.η := by
    unfold SKSharp.Low.Sample.χ
    exact ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  subst hXb hXn
  have hr0 : (0:ℝ) ≤ X.r := (SKSharp.radius_pos (by have := X.hn; omega)).le
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ0 : 0 < X.D.ρ := X.ht.1
  intro j hj u w hst a
  have hdep : ∀ i < j, SKSharp.radius X.n ^ 10 < 1/(2:ℝ)^(i^3) :=
    fun i hi => X.least i (hi.trans_le hj)
  obtain ⟨h1, h2⟩ := hUn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small j hdep
    (χ := X.χ) hχle hae hst
  have hBj : SKSharp.Sides.price j I * X.r^3 ≤ SKSharp.Sides.price j (max I ⌈Cu⌉₊) * X.r^3 :=
    mul_le_mul_of_nonneg_right (hIP j) (pow_nonneg hr0 3)
  have hUj : Cu * X.r^3 ≤ SKSharp.Sides.price j (max I ⌈Cu⌉₊) * X.r^3 :=
    mul_le_mul_of_nonneg_right (hCuP j) (pow_nonneg hr0 3)
  cases a
  · refine ⟨h2.enlarge hUj, ?_⟩
    intro v W hvW
    obtain ⟨g1, g2⟩ := hWn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small j (4*(j+1))
      (by omega) ⟨2*(j+1), by ring⟩ (by omega) hdep
      (χ := X.χ) hχle hae hst hvW
    exact g2.enlarge hBj
  · refine ⟨?_, ?_⟩
    · have hc := (SKSharp.Energy.covariance_pay_one X.D hN2 hρ0 _ h1).cost
      simp only [one_mul] at hc
      exact hc.enlarge hUj
    · intro v W hvW
      obtain ⟨g1, _⟩ := hWn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small j (4*(j+1))
        (by omega) ⟨2*(j+1), by ring⟩ (by omega) hdep
        (χ := X.χ) hχle hae hst hvW
      have hp := SKSharp.Energy.pairCovariance_pay X.D hN2 hρ0 _ _ W (4*(j+1)) g1
      exact hp.cost.enlarge hBj

end SKSharp.Lower.Proofs
