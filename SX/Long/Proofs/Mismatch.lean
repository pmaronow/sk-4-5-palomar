module
public import SX.Long.Statements.Pin

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper

private lemma cs_sub_planted (D : Trial) (q : Level) (ω : SKSharp.Path.Point D) :
    centeredSelf D q ω - SKSharp.Thermal.planted D q ω =
      -(2 * SKSharp.Thermal.longitudinalResidual D q ω) := by
  have h := SKSharp.Thermal.planted_eq_residual D q ω
  linarith

private lemma abs_cs_sub_planted (D : Trial) (q : Level) (ω : SKSharp.Path.Point D) :
    |centeredSelf D q ω - SKSharp.Thermal.planted D q ω| =
      2 * |SKSharp.Thermal.longitudinalResidual D q ω| := by
  rw [cs_sub_planted, abs_neg, abs_mul]
  norm_num

private lemma mis_abs_bound (D : Trial) (L : ℝ) (f : SKSharp.LongTest)
    (hf : SKSharp.Long.Test L f) (z : SKSharp.LongList) (ω : SKSharp.Path.Point D) :
    |SKSharp.Long.mismatch D f z ω| ≤
      L * (2 * |SKSharp.Thermal.longitudinalResidual D z.2 ω| +
        2 * |SKSharp.Thermal.longitudinalResidual D z.1 ω|) := by
  have h := hf.lip z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω)
    (SKSharp.Thermal.planted D z.2 ω) (SKSharp.Thermal.planted D z.1 ω)
  rw [abs_cs_sub_planted, abs_cs_sub_planted] at h
  unfold SKSharp.Long.mismatch
  exact h

private lemma mis_abs_le (D : Trial) (L : ℝ) (f : SKSharp.LongTest)
    (hf : SKSharp.Long.Test L f) (z : SKSharp.LongList) (ω : SKSharp.Path.Point D) :
    |SKSharp.Long.mismatch D f z ω| ≤ 8 * L := by
  have h := mis_abs_bound D L f hf z ω
  have h1 : |SKSharp.Thermal.longitudinalResidual D z.2 ω| ≤ 2 :=
    SKSharp.Thermal.directionBound D z.2 z.2 ω
  have h2 : |SKSharp.Thermal.longitudinalResidual D z.1 ω| ≤ 2 :=
    SKSharp.Thermal.directionBound D z.1 z.1 ω
  have hL : 0 ≤ L := hf.pos
  have hsum : 2 * |SKSharp.Thermal.longitudinalResidual D z.2 ω| +
      2 * |SKSharp.Thermal.longitudinalResidual D z.1 ω| ≤ 8 := by linarith
  have := mul_le_mul_of_nonneg_left hsum hL
  linarith

private lemma mis_sq_le (D : Trial) (L : ℝ) (f : SKSharp.LongTest)
    (hf : SKSharp.Long.Test L f) (z : SKSharp.LongList) (ω : SKSharp.Path.Point D) :
    SKSharp.Long.mismatch D f z ω ^ 2 ≤
      8 * L ^ 2 * (SKSharp.Thermal.longitudinalResidual D z.1 ω ^ 2 +
        SKSharp.Thermal.longitudinalResidual D z.2 ω ^ 2) := by
  have h := mis_abs_bound D L f hf z ω
  have hsq : SKSharp.Long.mismatch D f z ω ^ 2 ≤
      (L * (2 * |SKSharp.Thermal.longitudinalResidual D z.2 ω| +
        2 * |SKSharp.Thermal.longitudinalResidual D z.1 ω|)) ^ 2 := by
    rw [← sq_abs (SKSharp.Long.mismatch D f z ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have key : (L * (2 * |SKSharp.Thermal.longitudinalResidual D z.2 ω| +
        2 * |SKSharp.Thermal.longitudinalResidual D z.1 ω|)) ^ 2 ≤
      8 * L ^ 2 * (|SKSharp.Thermal.longitudinalResidual D z.1 ω| ^ 2 +
        |SKSharp.Thermal.longitudinalResidual D z.2 ω| ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg L)
      (sq_nonneg (|SKSharp.Thermal.longitudinalResidual D z.1 ω| -
        |SKSharp.Thermal.longitudinalResidual D z.2 ω|))]
  have e1 : |SKSharp.Thermal.longitudinalResidual D z.1 ω| ^ 2 =
      SKSharp.Thermal.longitudinalResidual D z.1 ω ^ 2 := sq_abs _
  have e2 : |SKSharp.Thermal.longitudinalResidual D z.2 ω| ^ 2 =
      SKSharp.Thermal.longitudinalResidual D z.2 ω ^ 2 := sq_abs _
  rw [e1, e2] at key
  exact hsq.trans key

private lemma cs_joint (D : Trial) :
    Measurable (fun u : Level × SKSharp.Path.Point D => centeredSelf D u.1 u.2) := by
  have hraw : Measurable (fun z : SKSharp.Path.Point D => (show Sample D from z)) :=
    fun _ hs => hs.nullMeasurableSet
  have hmap : Measurable (fun u : Level × SKSharp.Path.Point D =>
      (u.1, (show Sample D from u.2))) :=
    measurable_fst.prodMk (hraw.comp measurable_snd)
  have hSelf : Measurable (Function.uncurry (selfOverlap D)) :=
    QuantitativeFollowup.measurable_uncurry_vectorSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D)
  have hMean : Measurable (expectedSelfOverlap D) :=
    (QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).measurable
  have hfst : Measurable (fun u : Level × SKSharp.Path.Point D => u.1) := measurable_fst
  have hS := hSelf.comp hmap
  have hM := hMean.comp hfst
  have hD := hS.sub hM
  exact hD

private lemma mismatch_meas (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (L : ℝ)
    (f : SKSharp.LongTest) (hf : SKSharp.Long.Test L f) :
    Measurable (Function.uncurry (SKSharp.Long.mismatch D f)) := by
  have hC := cs_joint D
  have hP : Measurable (fun u : Level × SKSharp.Path.Point D =>
      SKSharp.Thermal.planted D u.1 u.2) :=
    SKSharp.Thermal.planted_joint_measurable D hN ht
  have hA : Measurable (fun u : SKSharp.LongList × SKSharp.Path.Point D => (u.1.2, u.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hB : Measurable (fun u : SKSharp.LongList × SKSharp.Path.Point D => (u.1.1, u.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hc2 := hC.comp hA
  have hc1 := hC.comp hB
  have hp2 := hP.comp hA
  have hp1 := hP.comp hB
  have hF := hf.meas.comp (measurable_fst.prodMk (hc2.prodMk hc1))
  have hG := hf.meas.comp (measurable_fst.prodMk (hp2.prodMk hp1))
  have hD := hF.sub hG
  exact hD

private lemma res_integral (D : Trial) (p : Level) :
    ∫ ω, SKSharp.Thermal.longitudinalResidual D p ω ^ 2 ∂(SKSharp.Path.law D) =
      longitudinal D p :=
  SKSharp.Thermal.longitudinal_eq_native D p

private lemma sq_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    [IsProbabilityMeasure (SKSharp.Path.law D)] (p : Level) :
    Integrable (fun ω => SKSharp.Thermal.longitudinalResidual D p ω ^ 2)
      (SKSharp.Path.law D) := by
  refine Integrable.of_bound
    ((SKSharp.Thermal.directionMeasurable (D := D) hN ht p p).pow_const 2).aestronglyMeasurable
    4 ?_
  filter_upwards with ω
  have h := SKSharp.Thermal.directionBound D p p ω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num)

public theorem Mismatch : SKSharp.Long.MismatchStatement := by
  unfold SKSharp.Long.MismatchStatement SKSharp.Long.Local
  intro D i t hB χ hχ L f hf
  dsimp only
  obtain ⟨hN, -, ht, -⟩ := hB.moment
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by infer_instance
  have : IsFiniteMeasure χ := hχ.finite
  have hGm := mismatch_meas D hN ht L f hf
  refine ⟨hGm, ?_, fun z => ?_⟩
  · refine Integrable.of_bound (hGm.pow_const 2).aestronglyMeasurable (64 * L ^ 2)
      (ae_of_all _ fun u => ?_)
    try dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (mis_abs_le D L f hf u.1 u.2) 2).trans_eq
      (by ring)
  · have hpair : Measurable (fun ω : SKSharp.Path.Point D => (z, ω)) :=
      measurable_const.prodMk measurable_id
    have hm := hGm.comp hpair
    have hI : Integrable (fun ω => 8 * L ^ 2 *
        (SKSharp.Thermal.longitudinalResidual D z.1 ω ^ 2 +
          SKSharp.Thermal.longitudinalResidual D z.2 ω ^ 2)) (SKSharp.Path.law D) :=
      ((sq_integrable D hN ht z.1).add (sq_integrable D hN ht z.2)).const_mul _
    have hsqI : Integrable (fun ω => SKSharp.Long.mismatch D f z ω ^ 2)
        (SKSharp.Path.law D) := by
      refine Integrable.mono' hI (hm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      try dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact mis_sq_le D L f hf z ω
    refine ⟨hsqI, ?_⟩
    have hle := integral_mono hsqI hI (fun ω => mis_sq_le D L f hf z ω)
    rw [integral_const_mul, integral_add (sq_integrable D hN ht z.1)
      (sq_integrable D hN ht z.2), res_integral D z.1, res_integral D z.2] at hle
    exact hle

end SKSharp.Long.Proofs
