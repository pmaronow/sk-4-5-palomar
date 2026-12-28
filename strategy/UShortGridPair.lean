module
public import UShortPinTransport
public import UShortPairProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper SKUpper
open scoped ContDiff

namespace SKSharp.UpperFlank
noncomputable section

def roundedPlanted (D : Trial) (j : ℕ) (q : Level) (z : Sample D) : ℝ :=
  2*spinScore (pinRoundedTrial D shortDyadicMesh j) (shortDyadicMesh.round j q) z -
    expectedSelfOverlap D (shortDyadicMesh.round j q)

def roundedInnovation (D : Trial) (j : ℕ) (q : Level) (z : Sample D) : ℝ :=
  rawInnovation (pinRoundedTrial D shortDyadicMesh j) (shortDyadicMesh.round j q) z

set_option maxHeartbeats 1600000 in
theorem physical_dyadic_pair_variance
    (hFin : FinitePinnedPosteriorStatement) (hMark : MarkedLimitStatement)
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (j : ℕ)
    (χ : Measure (Level×Level)) [IsFiniteMeasure χ]
    (h₁ : χ.map Prod.fst ≤ freeMeasure D) (h₂ : χ.map Prod.snd ≤ freeMeasure D)
    {w : Level×Level → ℝ} (hw : Measurable w) (hW : ∀ p, |w p| ≤ 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ x, |deriv φ x| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (hB : ∀ x, |φ x| ≤ H) :
    let P := physicalLaw (pinRoundedTrial D shortDyadicMesh j)
    variance (fun z => ∫ q, w q*φ (roundedPlanted D j q.1 z)*roundedPlanted D j q.2 z ∂χ) P ≤
      ∫ z, 8*(∫ q, (roundedPlanted D j q.2 z)^2*roundedInnovation D j q.1 z+
        H^2*roundedInnovation D j q.2 z ∂χ) ∂P := by
  classical
  let R := pinRoundedTrial D shortDyadicMesh j
  let P := physicalLaw R
  let G := shortDyadicGrid D ht j
  let I := Fin (vectorDyadicIndex j+3)
  let _ : MeasurableSpace I := ⊤
  let _ : MeasurableSingletonClass I := ⟨by simp⟩
  let κ := shortDyadicIndex j
  have hκ : Measurable κ := shortDyadicIndex_measurable j
  let κ₁ (q : Level×Level) := κ q.1
  let κ₂ (q : Level×Level) := κ q.2
  have hκ₁ : Measurable κ₁ := hκ.comp measurable_fst
  have hκ₂ : Measurable κ₂ := hκ.comp measurable_snd
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve D
  let m (i k : I) := χ.real (pinPairCell κ₁ κ₂ i k)
  let c (i : I) := expectedSelfOverlap D (G.level i)
  let wGrid (i k : I) := ∫ q in pinPairCell κ₁ κ₂ i k, w q ∂χ
  have hWGrid i k : |wGrid i k| ≤ m i k := pinPairCell_signed_coeff χ κ₁ κ₂ hw hW i k
  have hMass (i : I) : G.freeMass i = ν.real {q | κ q = i} :=
    shortDyadicGrid_mass hMark hN ht j i
  have hRow (i : I) : ∑ k, m i k ≤ G.freeMass i := by
    rw [hMass]
    unfold m
    rw [pinPairCell_row χ hκ₁ hκ₂ i]
    let S := κ ⁻¹' {i}
    have hS : MeasurableSet S := hκ (measurableSet_singleton i)
    change χ.real (Prod.fst ⁻¹' S) ≤ ν.real S
    rw [← map_measureReal_apply measurable_fst hS]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h₁ S)
  have hCol (i : I) : ∑ k, m k i ≤ G.freeMass i := by
    rw [hMass]
    unfold m
    rw [pinPairCell_col χ hκ₁ hκ₂ i]
    let S := κ ⁻¹' {i}
    have hS : MeasurableSet S := hκ (measurableSet_singleton i)
    change χ.real (Prod.snd ⁻¹' S) ≤ ν.real S
    rw [← map_measureReal_apply measurable_snd hS]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (h₂ S)
  let x (z : Sample R) (i : I) := 2*spinScore R (G.level i) z-c i
  let e (z : Sample R) (i : I) := rawInnovation R (G.level i) z
  have hx q z : x z (κ q) = roundedPlanted D j q z := by
    unfold x c roundedPlanted
    rw [shortDyadicGrid_round ht j q]
  have he q z : e z (κ q) = roundedInnovation D j q z := by
    unfold e roundedInnovation
    rw [shortDyadicGrid_round ht j q]
  have hwI : Integrable w χ := Integrable.of_bound hw.aestronglyMeasurable 1
    (.of_forall fun p => hW p)
  have hF (z : Sample R) : pinMatrixTest wGrid φ (x z) =
      ∫ q,w q*φ (roundedPlanted D j q.1 z)*roundedPlanted D j q.2 z ∂χ := by
    have h := pinPairCell_integral χ hκ₁ hκ₂ hwI (fun i k => φ (x z i)*x z k)
    change (∫ q,w q*(φ (x z (κ q.1))*x z (κ q.2)) ∂χ) = _ at h
    simp only [hx,← mul_assoc] at h
    exact h.symm
  have hE (z : Sample R) : (∑ i,pinMatrixEnergy m H (x z) i*e z i) =
      ∫ q,(roundedPlanted D j q.2 z)^2*roundedInnovation D j q.1 z+
        H^2*roundedInnovation D j q.2 z ∂χ := by
    have h := pinPairCell_integral χ hκ₁ hκ₂ (integrable_const (1:ℝ))
      (fun i k => (x z k)^2*e z i+H^2*e z k)
    change (∫ q,1*((x z (κ q.2))^2*e z (κ q.1)+H^2*e z (κ q.2)) ∂χ) = _ at h
    simp only [one_mul,hx,he,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
    exact (pinPairCell_energy_sum m H (x z) (e z)).trans h.symm
  have h := physical_dyadic_matrix_variance hFin hMark D hN ht j c hWGrid hRow hCol hφ hφ' hH hB
  change variance (fun z => pinMatrixTest wGrid φ (x z)) P ≤
    ∫ z,8*(∑ i,pinMatrixEnergy m H (x z) i*e z i) ∂P at h
  simp_rw [hF,hE] at h
  exact h

end
end SKSharp.UpperFlank
