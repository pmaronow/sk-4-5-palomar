module
public import UActualTaggedThermal
public import UActualTaggedPrefix
public import UActualRawExterior
public import UActualMoments
import all SKUpper.Assemblies.III.SingleForkNearThermalV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper
open scoped Classical

namespace SKSharp
noncomputable section

open private traceIntegrand_integrable from SKUpper.Assemblies.III.SingleForkNearThermalV4

theorem actualNearThermal_price {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (B : SingleForkRestoredBindingV4 D)
    (i : ℕ) {J : Set Level} (hJ : MeasurableSet J)
    {R L H : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hBand : J ⊆ cdfBand D i ∩ physicalInterior)
    (hNear : ∀ q ∈ J, (varianceMap D q : ℝ) ≤ R*bandValue D.s i)
    (hOdd : ∀ q : Level, q < 1 → SingleForkOddBlocksOnShellV4 B.source q L)
    (hThermal : let v := bandValue D.s i
      (∫ q in {q : Level | v ≤ cdf D q}, longitudinal D q+physicalThermalSquare D q ∂freeMeasure D) ≤
        H/(clockMass D.N D.β D.ρ*v)) :
    let η := (freeMeasure D).restrict J
    let F := fun q => B.source.bothOriginal q-B.source.taggedPrefix q
    Integrable F η ∧
      (∫ q, |F q| ∂η) ≤ (D.β^4/8)*(9198*L*R+22368)*H/(clockMass D.N D.β D.ρ) := by
  let η := (freeMeasure D).restrict J
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let F := fun q => B.source.bothOriginal q-B.source.taggedPrefix q
  let C := (D.β^4/8)*(9198*L*R+22368)
  let P := fun q => longitudinal D q+physicalThermalSquare D q
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hC : 0 ≤ C := by unfold C; positivity
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) clock.1.1)
  have hη : η ≤ (freeMeasure D).restrict physicalInterior := Measure.restrict_mono
    (fun q hq => (hBand hq).2) le_rfl
  have hF : AEStronglyMeasurable F η := ((actualBothOriginal_measurable D clock mass B.source).sub
    ((actualTaggedPrefix_measurable clock mass).congr B.prefixAgreement.symm)).mono_measure hη
  have hP : Integrable P (freeMeasure D) := traceIntegrand_integrable D clock.1.1
  have hP₀ (q : Level) : 0 ≤ P q :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hPoint : ∀ᵐ q ∂η, |F q| ≤ (C*v)*P q := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ] with q hq
    have hQ := actualTaggedThermal clock mass B.source (hBand hq).2 (hL := hL)
      (hOdd q (hBand hq).2.2)
    have hUpper : cdf D q ≤ 2*v := by
      rcases (hBand hq).1.2.2 with h | ⟨h,hOne⟩
      · exact h.le
      · exact hOne.le.trans h.le
    have hOld : 9198*L*(varianceMap D q:ℝ)+11184*cdf D q ≤ (9198*L*R+22368)*v := by
      have h1 := mul_le_mul_of_nonneg_left (hNear q hq) (show 0 ≤ 9198*L by positivity)
      have h2 := mul_le_mul_of_nonneg_left hUpper (by norm_num : (0:ℝ) ≤ 11184)
      linear_combination h1+h2
    refine hQ.trans ?_
    calc
      _ ≤ (C*v)*physicalThermalSquare D q := by
        have hT : 0 ≤ physicalThermalSquare D q := integral_nonneg fun _ => sq_nonneg _
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hOld (by positivity))
          hT).trans_eq (by unfold C; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
        (mul_nonneg hC hv.le)
  have hG : Integrable (fun q => (C*v)*P q) η := (hP.mono_measure Measure.restrict_le_self).const_mul _
  have hi := hG.mono' hF (hPoint.mono fun q hq => by simpa only [Real.norm_eq_abs] using hq)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ q, (C*v)*P q ∂η := integral_mono_ae hi.abs hG hPoint
    _ = (C*v)*(∫ q, P q ∂η) := integral_const_mul _ _
    _ ≤ (C*v)*(H/(M*v)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hv.le)
      exact (integral_mono_measure (Measure.restrict_mono (fun _ hq => (hBand hq).1.2.1) le_rfl)
        (.of_forall hP₀) hP.restrict).trans hThermal
    _ = _ := by
      change (C*v)*(H/(M*v)) = C*H/M
      field_simp

end
end SKSharp
