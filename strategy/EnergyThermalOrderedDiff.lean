module
public import EnergyThermalOrderedField

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 630000
set_option backward.isDefEq.respectTransparency false

def orderedWeightDiff (D : Trial) (β v : ℝ) (p q : Level) : ℝ :=
  (weight v p-weight v q)*(thermalH D β p q*residualCovariance D p q q+
    ∫ u in Ioi q, thermalE D β p q u*residualCovariance D p q u ∂freeMeasure D)

def orderedDiffEnvelope (D : Trial) (v : ℝ) (p q : Level) : ℝ :=
  |weight v p-weight v q| *max (p:ℝ) v*
    (|residualCovariance D p q q|+∫ u in Ioi q, |residualCovariance D p q u| ∂freeMeasure D)

theorem orderedWeightDiff_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {β v : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (hv : 0 < v) :
    Measurable (Function.uncurry (orderedWeightDiff D β v)) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hW := (thermalWeight_continuous hv).measurable
  have hA : Measurable (fun z : Level × Level => weight v z.1-weight v z.2) :=
    (hW.comp measurable_fst).sub (hW.comp measurable_snd)
  have h₁ := (thermalH_measurable D β hβ hφ).mul (residualCovariance_diagonal_measurable D hN ht)
  have h₂ := (thermalE_measurable D β hβ hφ).mul (residualCovariance_leftProduct_measurable D hN ht)
  exact hA.mul (h₁.add (measure_tail_measurable ν Prod.snd measurable_snd _ h₂))

theorem orderedDiffEnvelope_measurable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {v : ℝ} (hv : 0 < v) :
    Measurable (Function.uncurry (orderedDiffEnvelope D v)) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hW := (thermalWeight_continuous hv).measurable
  have hA : Measurable (fun z : Level × Level => |weight v z.1-weight v z.2|) :=
    ((hW.comp measurable_fst).sub (hW.comp measurable_snd)).abs
  have hM : Measurable (fun z : Level × Level => max (z.1:ℝ) v) :=
    (measurable_subtype_coe.comp measurable_fst).max measurable_const
  have h₁ := (residualCovariance_diagonal_measurable D hN ht).abs
  have h₂ := (residualCovariance_leftProduct_measurable D hN ht).abs
  exact (hA.mul hM).mul (h₁.add (measure_tail_measurable ν Prod.snd measurable_snd _ h₂))

theorem orderedDiffEnvelope_nonneg (D : Trial) {v : ℝ} (hv : 0 < v) (p q : Level) :
    0 ≤ orderedDiffEnvelope D v p q :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (hv.le.trans (le_max_right _ _)))
    (add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))

theorem orderedDiffEnvelope_abs_le (D : Trial) {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) (p q : Level) :
    |orderedDiffEnvelope D v p q| ≤ (2/v^2)*8 := by
  rw [abs_of_nonneg (orderedDiffEnvelope_nonneg D hv p q)]
  unfold orderedDiffEnvelope
  have hW : |weight v p-weight v q| ≤ 2/v^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (thermalWeight_bound hv p).1, abs_of_nonneg (thermalWeight_bound hv q).1]
    exact (add_le_add (thermalWeight_bound hv p).2 (thermalWeight_bound hv q).2).trans_eq (by ring)
  have hM : max (p:ℝ) v ≤ 1 := max_le p.property.2 hv₁
  have hTail := freeTail_abs_le D q (by norm_num : (0:ℝ) ≤ 4) fun u _ => by
    rw [abs_abs]
    exact residualCovariance_abs_bound D p q u
  have hA : |residualCovariance D p q q|+(∫ u in Ioi q, |residualCovariance D p q u| ∂freeMeasure D) ≤ 8 := by
    linarith only [residualCovariance_abs_bound D p q q,(le_abs_self _).trans hTail]
  exact mul_le_mul ((mul_le_mul hW hM (hv.le.trans (le_max_right _ _)) (by positivity)).trans_eq (mul_one _)) hA
    (add_nonneg (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)) (by positivity)

theorem orderedWeightDiff_abs_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) {β v : ℝ} (hβ : β ≠ 0)
    (hφ : Monotone (varianceMap D)) (hv : 0 < v) {p q : Level} (hpq : p ≤ q) :
    |orderedWeightDiff D β v p q| ≤
      (4*(laterScalarConstant β+2*signedTripleConstant β))*orderedDiffEnvelope D v p q := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let L := fun u => residualCovariance D p q u
  let E := thermalE D β p q
  let K := (4*(laterScalarConstant β+2*signedTripleConstant β))
  let m := max (p:ℝ) v
  have hB₀ := laterScalarConstant_nonneg β
  have hB₁ := signedTripleConstant_nonneg β
  have hK : 0 ≤ K := by unfold K; positivity
  have hm : 0 ≤ m := hv.le.trans (le_max_right _ _)
  have hc := SKSharp.Energy.thermalClock_upper D hClock p
  have hH' := thermalH_abs_le D β hβ hφ hpq
  have hE' (u : Level) (hu : u ∈ Ioi q) := thermalE_abs_le D β hβ hφ hpq hu.le
  have hX : |thermalH D β p q| ≤ K*m := hH'.trans (by
    have hP := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (le_max_left (p:ℝ) v)
      (by norm_num))) hB₀
    have hY := mul_le_mul_of_nonneg_right (show 4*laterScalarConstant β ≤ K by unfold K; linarith) hm
    exact (hP.trans_eq (by ring)).trans hY)
  have hY (u : Level) (hu : u ∈ Ioi q) : |E u| ≤ K*m := (hE' u hu).trans (by
    have hP := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (le_max_left (p:ℝ) v)
      (by norm_num))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB₁)
    have hZ := mul_le_mul_of_nonneg_right (show 4*(2*signedTripleConstant β) ≤ K by unfold K; linarith) hm
    exact (hP.trans_eq (by ring)).trans hZ)
  have hi := (thermalE_residual_integrableOn D β hN ht hβ hφ hpq).abs
  have hI : IntegrableOn (fun u => K*m*|L u|) (Ioi q) ν := by
    have hM : Measurable L := measurable_tail_section
      (residualCovariance_leftProduct_measurable D hN ht) (p,q)
    exact (integrableOn_tail_of_bound q (fun u => |L u|) hM.abs 4
      (fun u _ => (abs_abs _).trans_le (residualCovariance_abs_bound D p q u))).const_mul (K*m)
  have hT := abs_integral_le_integral_abs.trans (setIntegral_mono_on hi hI measurableSet_Ioi (fun u hu => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hY u hu) (abs_nonneg _)))
  rw [integral_const_mul] at hT
  unfold orderedWeightDiff orderedDiffEnvelope
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans ?_
  rw [abs_mul]
  have hC := add_le_add (mul_le_mul_of_nonneg_right hX (abs_nonneg (L q))) hT
  exact (mul_le_mul_of_nonneg_left hC (abs_nonneg (weight v p-weight v q))).trans_eq (by unfold L m; ring)

theorem orderedDifference_integrable_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hClock : VarianceClockGeometry D) {β v : ℝ} (hβ : β ≠ 0) (hv : 0 < v) (hv₁ : v ≤ 1) :
    let ν := freeMeasure D
    let K := 4*(laterScalarConstant β+2*signedTripleConstant β)
    (∀ q : Level, IntegrableOn (fun p => orderedWeightDiff D β v p q) (Iio q) ν) ∧
      IntegrableOn (fun q => ∫ p in Iio q, orderedWeightDiff D β v p q ∂ν) (cutoffBand v) ν ∧
      (∫ q in cutoffBand v, ∫ p in Iio q, orderedWeightDiff D β v p q ∂ν ∂ν) ≤
        K*(∫ q in cutoffBand v, ∫ p in Iio q, orderedDiffEnvelope D v p q ∂ν ∂ν) := by
  intro ν K
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun q p : Level => orderedWeightDiff D β v p q
  let G := fun q p : Level => K*orderedDiffEnvelope D v p q
  have hφ := hClock.2.2.2.2.1.monotone
  have hK : 0 ≤ K := by unfold K; positivity [laterScalarConstant_nonneg β,signedTripleConstant_nonneg β]
  let b := K*((2/v^2)*8)
  have hb : 0 ≤ b := by unfold b; positivity
  have hSwap : Measurable (fun z : Level × Level => (z.2,z.1)) := measurable_swap
  have hF : Measurable (fun z : Level × Level => F z.1 z.2) := by
    have hX := (orderedWeightDiff_measurable D hN ht hβ hφ hv).comp hSwap
    exact hX
  have hG : Measurable (fun z : Level × Level => G z.1 z.2) := by
    have hX := (orderedDiffEnvelope_measurable D hN ht hv).comp hSwap
    change Measurable (fun z : Level × Level => K*orderedDiffEnvelope D v z.2 z.1)
    exact hX.const_mul K
  have hGb (q p : Level) : |G q p| ≤ b := by
    unfold G
    rw [abs_mul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (orderedDiffEnvelope_abs_le D hv hv₁ p q) hK
  have hFb (q p : Level) (hp : p < q) : |F q p| ≤ b :=
    (orderedWeightDiff_abs_le D hN ht hClock hβ hφ hv hp.le).trans ((le_abs_self _).trans (hGb q p))
  have hFi (q : Level) : IntegrableOn (F q) (Iio q) ν :=
    integrableOn_of_abs_bound measurableSet_Iio (measurable_tail_section hF q) (hFb q)
  have hGi (q : Level) : IntegrableOn (G q) (Iio q) ν :=
    integrableOn_of_abs_bound measurableSet_Iio (measurable_tail_section hG q) (fun p _ => hGb q p)
  have hIF : IntegrableOn (fun q => ∫ p in Iio q, F q p ∂ν) (cutoffBand v) ν :=
    integrableOn_before_of_abs_bound (f:=F) (cutoffBand_measurable _) hF hb (fun q _ => hFb q)
  have hIG : IntegrableOn (fun q => ∫ p in Iio q, G q p ∂ν) (cutoffBand v) ν :=
    integrableOn_before_of_abs_bound (f:=G) (cutoffBand_measurable _) hG hb (fun q _ p _ => hGb q p)
  refine ⟨hFi,hIF,?_⟩
  have h := ordered_setIntegral_mono (f:=F) (g:=G) (cutoffBand_measurable v) hIF hIG (fun q _ => hFi q)
    (fun q _ => hGi q) (fun q _ p hp => (le_abs_self _).trans
      (orderedWeightDiff_abs_le D hN ht hClock hβ hφ hv hp.le))
  unfold G at h
  simpa only [integral_const_mul] using h

end
end SKSharp.Thermal
