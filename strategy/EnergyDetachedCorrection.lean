module
public import EnergyDetachedNamed
public import EnergyDetachedReceipts

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.CompactShape
open scoped Classical InnerProductSpace MatrixOrder

namespace SKSharp.Energy
noncomputable section

variable {X : Type} {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]

theorem detachedNamedCorrection_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (t p : Level)
    (U : Option Level) (hU : ∀ u ∈ U, p ≤ u)
    (K : Kernel (Sample D) Λ) [IsMarkovKernel K] (e : Λ → Configuration D.N) (H : Λ → ℝ)
    (hK : ∀ᵐ ω ∂Path.law D, (K ω).map e = Path.draw D t ω) (g : ℝ) :
    detachedNamedCorrection D p U K e H g =ᵐ[Path.law D] fun ω =>
      (∫ v, H v ∂K ω) * ⟪Path.x D p ω,matrixOp (rawArmMatrix D p U ω) (Path.x D t ω)⟫_ℝ := by
  let _ := rawActiveArm_markov D p U
  filter_upwards [hK, drawUnitSpin_eq_x D hρ t, drawUnitSpin_eq_x D hρ p,
    rawActiveArm_old_unitMean D hρ p U hU, rawActiveArm_covariance D hN hρ p U hU]
    with ω hk ht hp hQ hM
  let _ : IsProbabilityMeasure (K (show Sample D from ω)) :=
    IsMarkovKernel.isProbabilityMeasure _
  let _ : IsProbabilityMeasure (rawActiveArm D p U (show Sample D from ω)) :=
    IsMarkovKernel.isProbabilityMeasure _
  have hMean : (∫ v, Path.unitSpin D (e v) ∂K ω) = Path.x D t ω := by
    rw [← integral_map (measurable_of_finite e).aemeasurable
      (measurable_of_finite (Path.unitSpin D)).aestronglyMeasurable, hk]
    exact ht
  let A := rawArmMatrix D p U ω
  let x := Path.x D p ω
  have hK (v : Λ) :
      (∫ z, selectedExteriorOverlap D (e v) g z
        ∂(rawActiveArm D p U ω).prod ((Path.draw D p ω).prod (Path.draw D p ω))) =
        ⟪x,matrixOp A (Path.unitSpin D (e v))⟫_ℝ := by
    have h := activeExterior_response D (rawActiveArm D p U ω) (Path.draw D p ω)
      x (Path.unitSpin D (e v)) g hQ hp
    change activeCovariance D (rawActiveArm D p U ω) x = A at hM
    rw [hM] at h
    simpa only [selectedExteriorOverlap, Path.spin_overlap D] using h
  let L := (innerSL ℝ x).comp (matrixOp A)
  have hL := L.integral_comp_comm (μ := K ω) (φ := fun v => Path.unitSpin D (e v)) Integrable.of_finite
  unfold detachedNamedCorrection
  simp_rw [hK]
  change (∫ v, H v ∂K ω)*(∫ v, L (Path.unitSpin D (e v)) ∂K ω) = _
  rw [hL,hMean]
  rfl

end
end SKSharp.Energy
