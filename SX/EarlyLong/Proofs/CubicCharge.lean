module
public import SX.EarlyLong.Statements.Cubic
import UNativeLongKeep

open Filter MeasureTheory Set SKUpper

namespace SKSharp.EarlyLong.Proofs

private theorem pointwise_majorant (C E B a b c d : ℝ) (hC : 0 < C) (hE : 0 < E)
    (ha : |a| ≤ C * (B + c)) (hb : |b| ≤ E * (B + d)) :
    |a + b| ≤ C * (B + |c|) + E * (B + |d|) :=
  calc |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ ≤ C * (B + c) + E * (B + d) := add_le_add ha hb
    _ ≤ C * (B + |c|) + E * (B + |d|) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith [le_abs_self c]) hC.le)
          (mul_le_mul_of_nonneg_left (by linarith [le_abs_self d]) hE.le)

private theorem final_bound (m B I1 I2 C E : ℝ) (hm : m ≤ 1) (hB : 0 ≤ B) (hC : 0 < C)
    (hE : 0 < E) (h1 : I1 ≤ B) (h2 : I2 ≤ B) :
    C * (m * B + I1) + E * (m * B + I2) ≤ 2 * (C + E) * B := by
  have hmB : m * B ≤ B := mul_le_of_le_one_left hB hm
  have k1 := mul_le_mul_of_nonneg_left (add_le_add hmB h1) hC.le
  have k2 := mul_le_mul_of_nonneg_left (add_le_add hmB h2) hE.le
  linarith

public theorem CubicCharge : SKSharp.EL.CubicChargeStatement := by
  intro β R far x
  dsimp only
  intro B C E hbud hC hE hm1 hm2 hterm hrest
  have hηle : x.η ≤ freeMeasure x.s.D := x.dom.trans Measure.restrict_le_self
  have hS : MeasurableSet (hardNear x.s.D x.i far ∩ physicalInterior) :=
    (SKSharp.UpperFlank.hardNear_measurable x.s.clock x.i far).inter
      (measurable_subtype_coe measurableSet_Ioo)
  have hηS : ∀ᵐ q ∂x.η, q ∈ hardNear x.s.D x.i far ∩ physicalInterior :=
    ae_mono x.dom (ae_restrict_mem hS)
  have hsupp : ∀ᵐ q ∂x.η, q ∈ freeSupport x.s.D :=
    ae_mono hηle (Measure.support_mem_ae (μ := freeMeasure x.s.D))
  have hB0 : 0 ≤ B := hbud.pos
  have hI3 : Integrable (SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i))
      (freeMeasure x.s.D) := hbud.third.1
  have hB3 : (∫ q, |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|
      ∂freeMeasure x.s.D) ≤ B := hbud.third.2
  have hI4 : Integrable (SKSharp.EL.cubeFourth x.s) (freeMeasure x.s.D) := hbud.fourth.1
  have hB4 : (∫ q, |SKSharp.EL.cubeFourth x.s q| ∂freeMeasure x.s.D) ≤ B := hbud.fourth.2
  have : IsFiniteMeasure (freeMeasure x.s.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite x.s.D.profile.val x.s.D.s
  have : IsFiniteMeasure x.η := ⟨lt_of_le_of_lt (hηle univ) (measure_lt_top _ _)⟩

  have hpt : ∀ᵐ q ∂x.η, |x.s.term 6 q + x.s.rest q| ≤
      C * (B + |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|)
        + E * (B + |SKSharp.EL.cubeFourth x.s q|) := by
    filter_upwards [hηS, hsupp] with q hq hqs
    have hv : bandValue x.s.D.s x.i ≤ cdf x.s.D q := hq.1.1.2.1
    have hc : SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q
        = SKSharp.EL.cubeThird x.s q := by
      unfold SKSharp.EL.cubeSingle
      simp only [hv, ↓reduceIte]
    have hpo : q ∈ physicalInterior ∩ freeSupport x.s.D := Set.mem_inter hq.2 hqs
    rw [hc]
    exact pointwise_majorant C E B _ _ _ _ hC hE (hterm q hpo hv) (hrest q hpo)

  have hA : Integrable (fun q => |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|) x.η :=
    (hI3.mono_measure hηle).abs
  have hD : Integrable (fun q => |SKSharp.EL.cubeFourth x.s q|) x.η :=
    (hI4.mono_measure hηle).abs
  have hBc : Integrable (fun q => B + |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|) x.η :=
    (integrable_const B).add hA
  have hBd : Integrable (fun q => B + |SKSharp.EL.cubeFourth x.s q|) x.η :=
    (integrable_const B).add hD
  have hGC : Integrable (fun q => C * (B + |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|))
      x.η := hBc.const_mul C
  have hGD : Integrable (fun q => E * (B + |SKSharp.EL.cubeFourth x.s q|)) x.η :=
    hBd.const_mul E
  have hG : Integrable (fun q => C * (B + |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|)
      + E * (B + |SKSharp.EL.cubeFourth x.s q|)) x.η := hGC.add hGD

  have hmeas : AEStronglyMeasurable (fun q => x.s.term 6 q + x.s.rest q) x.η :=
    (hm1.mono_measure hηle).add (hm2.mono_measure hηle)
  have hfi : Integrable (fun q => x.s.term 6 q + x.s.rest q) x.η :=
    hG.mono' hmeas (hpt.mono fun q hq => by rw [Real.norm_eq_abs]; exact hq)

  have hs0 : (0:ℝ) < x.s.D.s := x.s.D.floorRange.1
  have hνle : freeMeasure x.s.D univ ≤ 1 := by
    rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hηu : x.η univ ≤ 1 := (hηle univ).trans hνle
  have hmass : x.η.real univ ≤ 1 := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hηu).trans_eq ENNReal.toReal_one

  have hI1 : ∫ q, |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q| ∂x.η ≤ B :=
    (integral_mono_measure hηle (ae_of_all _ fun q => abs_nonneg _) hI3.abs).trans hB3
  have hI2 : ∫ q, |SKSharp.EL.cubeFourth x.s q| ∂x.η ≤ B :=
    (integral_mono_measure hηle (ae_of_all _ fun q => abs_nonneg _) hI4.abs).trans hB4

  have hgl : ∫ q, (C * (B + |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|)
      + E * (B + |SKSharp.EL.cubeFourth x.s q|)) ∂x.η =
      C * (x.η.real univ * B + ∫ q, |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q| ∂x.η)
        + E * (x.η.real univ * B + ∫ q, |SKSharp.EL.cubeFourth x.s q| ∂x.η) := by
    rw [integral_add hGC hGD, integral_const_mul, integral_const_mul,
      integral_add (integrable_const B) hA, integral_add (integrable_const B) hD]
    simp only [integral_const, smul_eq_mul]
  unfold SKSharp.EL.Paid
  refine ⟨hfi, ?_⟩
  calc ∫ q, |x.s.term 6 q + x.s.rest q| ∂x.η
      ≤ ∫ q, (C * (B + |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q|)
          + E * (B + |SKSharp.EL.cubeFourth x.s q|)) ∂x.η :=
        integral_mono_ae hfi.abs hG hpt
    _ = C * (x.η.real univ * B + ∫ q, |SKSharp.EL.cubeSingle x.s (bandValue x.s.D.s x.i) q| ∂x.η)
          + E * (x.η.real univ * B + ∫ q, |SKSharp.EL.cubeFourth x.s q| ∂x.η) := hgl
    _ ≤ 2 * (C + E) * B := final_bound _ B _ _ C E hmass hB0 hC hE hI1 hI2

end SKSharp.EarlyLong.Proofs
