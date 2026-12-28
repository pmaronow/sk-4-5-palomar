module
public import EnergyThermalWeightedResidual
public import EnergySecularLate

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

private theorem centeredResidual_integral_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀)
    {H X B : Ω → ℝ} (hH : MemLp H ⊤ P) (hHm : StronglyMeasurable[m] H)
    (hX : MemLp X ⊤ P) (hB : MemLp B ⊤ P) (hBpred : P[X|m] =ᵐ[P] B) :
    (∫ z, H z*(X z-B z) ∂P) = 0 := by
  have hXint := hX.integrable le_top
  have hBint := hB.integrable le_top
  rw [show (fun z => H z*(X z-B z)) = fun z => H z*X z-H z*B z from funext fun z => mul_sub ..,
    integral_sub ((hH.fun_mul hX).integrable le_top) ((hH.fun_mul hB).integrable le_top)]
  have he := Energy.integrated_weighted_condExp hm hXint hHm ((hH.fun_mul hX).integrable le_top)
  change (∫ z, H z * P[X|m] z ∂P) = (∫ z, H z*X z ∂P) at he
  rw [← he]
  exact sub_eq_zero.mpr (integral_congr_ae (hBpred.mono fun z hz => congrArg (H z * ·) hz))

theorem samePrefix_product_sub (Ω : Type*) {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsFiniteMeasure P] (hm : m ≤ m₀) {F X Y B C : Ω → ℝ}
    (hF : MemLp F ⊤ P) (hFm : StronglyMeasurable[m] F)
    (hX : MemLp X ⊤ P) (hY : MemLp Y ⊤ P)
    (hB : MemLp B ⊤ P) (hC : MemLp C ⊤ P)
    (hBm : StronglyMeasurable[m] B) (hCm : StronglyMeasurable[m] C)
    (hBpred : P[X|m] =ᵐ[P] B) (hCpred : P[Y|m] =ᵐ[P] C) :
    (∫ z, F z*X z*Y z ∂P)-(∫ z, F z*B z*C z ∂P) =
      ∫ z, F z*(X z-B z)*(Y z-C z) ∂P := by
  have hFX : MemLp (F*X) ⊤ P := hF.fun_mul hX
  have hFB : MemLp (F*B) ⊤ P := hF.fun_mul hB
  have hFC : MemLp (F*C) ⊤ P := hF.fun_mul hC
  have hFZ : MemLp (F*(X-B)) ⊤ P := hF.fun_mul (hX.sub hB)
  have hFXY : Integrable (fun z => F z*X z*Y z) P := (hFX.fun_mul hY).integrable le_top
  have hFBC : Integrable (fun z => F z*B z*C z) P := (hFB.fun_mul hC).integrable le_top
  have hR : Integrable (fun z => F z*(X z-B z)*(Y z-C z)) P := (hFZ.fun_mul (hY.sub hC)).integrable le_top
  have hI : Integrable (fun z => F z*B z*(Y z-C z)) P := (hFB.fun_mul (hY.sub hC)).integrable le_top
  have hJ : Integrable (fun z => F z*C z*(X z-B z)) P := (hFC.fun_mul (hX.sub hB)).integrable le_top
  have hZi : (∫ z, F z*B z*(Y z-C z) ∂P) = 0 :=
    centeredResidual_integral_eq hm (hF.fun_mul hB) (hFm.mul hBm) hY hC hCpred
  have hZj : (∫ z, F z*C z*(X z-B z) ∂P) = 0 :=
    centeredResidual_integral_eq hm (hF.fun_mul hC) (hFm.mul hCm) hX hB hBpred
  rw [← integral_sub hFXY hFBC]
  have he : (fun z => F z*X z*Y z-F z*B z*C z) =
      fun z => F z*(X z-B z)*(Y z-C z)+F z*B z*(Y z-C z)+F z*C z*(X z-B z) := by
    funext z
    ring
  have hSum : (∫ z, F z*(X z-B z)*(Y z-C z)+F z*B z*(Y z-C z)+F z*C z*(X z-B z) ∂P) =
      (∫ z, F z*(X z-B z)*(Y z-C z)+F z*B z*(Y z-C z) ∂P) +
        ∫ z, F z*C z*(X z-B z) ∂P := by
    simpa only [Pi.add_apply] using integral_add (hR.add hI) hJ
  rw [he,hSum,integral_add hR hI,hZi,hZj,add_zero,add_zero]

theorem weightedResidualPair_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F X Y : Ω → ℝ} (hF : MemLp F ⊤ P) (hX : MemLp X ⊤ P) (hY : MemLp Y ⊤ P) :
    |∫ z, F z*X z*Y z ∂P| ≤
      Real.sqrt (∫ z, |F z| * (X z)^2 ∂P)*Real.sqrt (∫ z, |F z| * (Y z)^2 ∂P) := by
  have hA : MemLp (fun z => |F z|) ⊤ P := hF.norm
  have hA₀ : 0 ≤ᵐ[P] (fun z => |F z|) := .of_forall fun _ => abs_nonneg _
  have h := Energy.weighted_real_mul_abs_le hA hA₀ hX.norm hY.norm
  simp only [Real.norm_eq_abs,sq_abs] at h
  refine abs_integral_le_integral_abs.trans ?_
  rw [show (fun z => |F z*X z*Y z|) = fun z => |F z| * |X z| * |Y z| from funext fun _ => by simp only [abs_mul]]
  exact (le_abs_self _).trans h

theorem samePrefix_product_price (Ω : Type*) {m m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] (hm : m ≤ m₀) {F X Y B C : Ω → ℝ}
    (hF : MemLp F ⊤ P) (hFm : StronglyMeasurable[m] F)
    (hX : MemLp X ⊤ P) (hY : MemLp Y ⊤ P) (hB : MemLp B ⊤ P) (hC : MemLp C ⊤ P)
    (hBm : StronglyMeasurable[m] B) (hCm : StronglyMeasurable[m] C)
    (hBpred : P[X|m] =ᵐ[P] B) (hCpred : P[Y|m] =ᵐ[P] C) :
    |(∫ z, F z*X z*Y z ∂P)-(∫ z, F z*B z*C z ∂P)| ≤
      Real.sqrt (∫ z, |F z| * (X z-B z)^2 ∂P)*Real.sqrt (∫ z, |F z| * (Y z-C z)^2 ∂P) := by
  rw [samePrefix_product_sub Ω hm hF hFm hX hY hB hC hBm hCm hBpred hCpred]
  exact weightedResidualPair_abs_le hF (hX.sub hB) (hY.sub hC)

end
end SKSharp.Thermal
