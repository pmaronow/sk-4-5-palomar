module
public import UFarActual
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section

open private bandMass from LowBands

abbrev replicaVariance (D : Trial) (q : Level) :=
  varianceIntegrand D q + physicalThermalSquare D q

theorem replicaVariance_nonneg (D : Trial) (q : Level) : 0 ≤ replicaVariance D q :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem replicaVariance_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (replicaVariance D) (freeMeasure D) := by
  have h := physicalTraceDecompositionV3 D hρ
  exact h.varianceIntegrable.add h.thermalIntegrable

theorem replicaVariance_integral_le_defect (D : Trial) (hρ : 0 < D.ρ) :
    (∫ q, replicaVariance D q ∂freeMeasure D) ≤ defect D := by
  have h := physicalTraceDecompositionV3 D hρ
  have hNon : 0 ≤
      (∫ q : Level, (expectedSelfOverlap D q - (q:ℝ))^2 ∂freeMeasure D) :=
    integral_nonneg fun _ => sq_nonneg _
  have hh := h.defect_eq
  unfold integratedVariance at hh
  change defect D = (∫ q, varianceIntegrand D q ∂freeMeasure D) + _ + _ at hh
  unfold replicaVariance
  change (∫ q, varianceIntegrand D q + thermalSquare D q ∂freeMeasure D) ≤ _
  rw [integral_add h.varianceIntegrable h.thermalIntegrable]
  linarith only [hh,hNon]

theorem physicalVarianceRoot_integral (D : Trial) (hρ : 0 < D.ρ) {η : Measure Level}
    (hη : η ≤ freeMeasure D) :
    Integrable (fun q => Real.sqrt (replicaVariance D q)) η ∧
      (∫ q, Real.sqrt (replicaVariance D q) ∂η) ≤
        Real.sqrt (defect D) * Real.sqrt (η.real univ) := by
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let : IsFiniteMeasure η := isFiniteMeasure_of_le (freeMeasure D) hη
  let f (q : Level) := Real.sqrt (replicaVariance D q)
  have hN (q : Level) : 0 ≤ f q := Real.sqrt_nonneg _
  have hSq (q : Level) : f q ^ 2 = replicaVariance D q :=
    Real.sq_sqrt (replicaVariance_nonneg D q)
  have ht := (replicaVariance_integrable D hρ).mono_measure hη
  have hf : AEStronglyMeasurable f η := ht.aemeasurable.sqrt.aestronglyMeasurable
  have hLp : MemLp f 2 η :=
    (memLp_two_iff_integrable_sq hf).2 ((funext hSq).symm ▸ ht)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := η) Real.HolderConjugate.two_two
    (f := f) (g := fun _ => (1:ℝ)) (.of_forall hN) (.of_forall fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hLp) (memLp_const _)
  simp only [mul_one,Real.rpow_two,hSq,one_pow,integral_const,smul_eq_mul,← Real.sqrt_eq_rpow] at hh
  refine ⟨hLp.integrable (by norm_num), hh.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))⟩
  exact (integral_mono_measure hη (.of_forall (replicaVariance_nonneg D))
    (replicaVariance_integrable D hρ)).trans (replicaVariance_integral_le_defect D hρ)

theorem mixedShell_from_pointwise (D : Trial) (k : ℝ) (i m : ℕ) (hρ : 0 < D.ρ)
    {C : ℝ} (hC : 0 ≤ C) (F : Level → ℝ)
    (hMeas : AEStronglyMeasurable F ((freeMeasure D).restrict (farShell D i m k)))
    (hF : ∀ᵐ q ∂(freeMeasure D).restrict (farShell D i m k),
      |F q| ≤ C * Real.sqrt (defect D) * Real.sqrt (replicaVariance D q)) :
    Integrable F ((freeMeasure D).restrict (farShell D i m k)) ∧
      (∫ q in farShell D i m k, |F q| ∂freeMeasure D) ≤
        (2*C) * (Real.sqrt (bandValue D.s i) * paddedDefect D) := by
  let η := (freeMeasure D).restrict (farShell D i m k)
  let : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let : IsFiniteMeasure η := by unfold η; infer_instance
  have hD : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hV : 0 ≤ bandValue D.s i := mul_nonneg (by positivity) D.floorRange.1.le
  have hb : η.real univ ≤ 2*bandValue D.s i := by
    refine le_trans ?_ (bandMass D i)
    exact ENNReal.toReal_mono (measure_ne_top _ _) <|
      (Measure.restrict_mono (show farShell D i m k ⊆ cdfBand D i from inter_subset_left) le_rfl) univ
  obtain ⟨hInt,hRoot⟩ := physicalVarianceRoot_integral D hρ (show η ≤ freeMeasure D from Measure.restrict_le_self)
  have hMajor := hInt.const_mul (C*Real.sqrt (defect D))
  have hFI : Integrable F η :=
    hMajor.mono' hMeas (hF.mono fun q h => by simpa only [Real.norm_eq_abs] using h)
  refine ⟨hFI,?_⟩
  have hPaid : Real.sqrt (η.real univ) ≤ 2 * Real.sqrt (bandValue D.s i) := by
    refine (Real.sqrt_le_sqrt hb).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hs : Real.sqrt (2:ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫ q, (C * Real.sqrt (defect D)) * Real.sqrt (replicaVariance D q) ∂η :=
      integral_mono_ae hFI.abs hMajor hF
    _ = (C * Real.sqrt (defect D)) * ∫ q, Real.sqrt (replicaVariance D q) ∂η := integral_const_mul ..
    _ ≤ (C * Real.sqrt (defect D)) * (Real.sqrt (defect D) * (2 * Real.sqrt (bandValue D.s i))) :=
      mul_le_mul_of_nonneg_left (hRoot.trans (mul_le_mul_of_nonneg_left hPaid (Real.sqrt_nonneg _)))
        (mul_nonneg hC (Real.sqrt_nonneg _))
    _ = (2*C) * (Real.sqrt (bandValue D.s i) * (Real.sqrt (defect D) * Real.sqrt (defect D))) := by ring
    _ = (2*C) * (Real.sqrt (bandValue D.s i) * defect D) := by rw [Real.mul_self_sqrt hD]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) hC)

end
end SKSharp
