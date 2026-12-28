module
public import UCapPrice
public import UReferenceControls
import all LowBands
import all SKUpper.W.K_5_4a_dfbadf24f21f.Main
import all SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp.UpperFlank
noncomputable section

open private lowRestrictedVariance from LowBands
open private rvDiam_nonneg from SKUpper.W.K_5_4a_dfbadf24f21f.Main
open private shellIntervalDiameter from SKUpper.Assemblies.IV.FiniteIntervalFamilyPrice

theorem restrictedMeanDiameter_le_one (D : Trial) {η : Measure Level} (hη : η ≠ 0) :
    restrictedMeanDiameter D η ≤ 1 := by
  let _ := ae_neBot.mpr hη
  have hLower : ∀ᵐ q ∂η, 0 ≤ expectedSelfOverlap D q := .of_forall fun q => (mean_bounds D q).1
  have hUpper : ∀ᵐ q ∂η, expectedSelfOverlap D q ≤ 1 := .of_forall fun q => (mean_bounds D q).2
  have hLo := le_essInf_of_ae_le (0:ℝ) hLower
    (isCoboundedUnder_ge_of_le (ae η) fun q : Level => (mean_bounds D q).2)
  have hHi := essSup_le_of_ae_le (1:ℝ) hUpper
    (isCoboundedUnder_le_of_le (ae η) fun q : Level => (mean_bounds D q).1)
  unfold restrictedMeanDiameter
  linarith only [hLo,hHi]

theorem restrictedMeanDiameter_on_level_interval (D : Trial) (hD : MomentTrial D)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hne : η ≠ 0)
    {a b : ℝ} (hCarrier : ∀ᵐ q : Level ∂η, (q:ℝ) ∈ Icc a b) :
    restrictedMeanDiameter D η ≤ 4*(b-a) := by
  have hCarrier' : ∀ᵐ q ∂η, q ∈ (Subtype.val : Level → ℝ) ⁻¹' Icc a b := hCarrier
  have hEq := Measure.restrict_eq_self_of_ae_mem hCarrier'
  exact (shellIntervalDiameter D η Subtype.val a b hne hη hEq continuous_subtype_val
    (fun q _ t ht => hD.2.2.2 t ht q)).2

theorem early_restricted_variance_price {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Trial, D.β = β → MomentTrial D → ∀ i : ℕ,
      ∀ η ≤ (freeMeasure D).restrict (cdfBand D i),
      ∀ L : ℝ, 0 ≤ L → (η ≠ 0 → restrictedMeanDiameter D η ≤ L) →
      let M := clockMass D.N D.β D.ρ
      let v := bandValue D.s i
      integratedVariance D η ≤ C*(C*logSize D.N^C/(M*v)+(L/(M*v))^(2/3:ℝ)*(η.real univ)^(1/3:ℝ)) := by
  obtain ⟨C,hC,hP⟩ := lowRestrictedVariance β hβ
  refine ⟨C,hC,?_⟩
  intro D hDB hD i η hη L hL hRange M v
  obtain ⟨hZ,hVar⟩ := hP D hDB hD
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hD.2.2.1)
  have hv : 0 < v := Geometry.bandValue_pos D i
  by_cases hEq : η = 0
  · rw [hEq,hZ]
    positivity [upperLogSize_ge_one D.N,measureReal_nonneg (μ:=(0 : Measure Level)) (s:=univ)]
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η := isFiniteMeasure_of_le _ (hη.trans Measure.restrict_le_self)
  have hpos : 0 < η.real univ := by
    rw [measureReal_def,ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hEq),measure_lt_top _ _⟩
  have hDiam := rvDiam_nonneg D η hpos
  obtain ⟨hNoise,hBound⟩ := hVar i η hη hpos
  refine hBound.trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add hNoise (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg hDiam (mul_pos hM hv).le)
      (div_le_div_of_nonneg_right (hRange hEq) (mul_pos hM hv).le) (by norm_num))
    (Real.rpow_nonneg hpos.le _))) hC.le

end
end SKSharp.UpperFlank
