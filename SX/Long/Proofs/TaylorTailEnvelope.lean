module
public import SX.Long.Statements.TaylorBasic

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter
open scoped ENNReal

private theorem bdd_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

private theorem mom_abs_le {d : SKSharp.Long.Row} {t : ℝ}
    (hM : SKSharp.Long.Taylor.Moments d t) (k : ℕ) (q : SKUpper.Level) :
    |SKSharp.Long.Taylor.m d k q| ≤ 2 ^ k := by
  obtain ⟨h0, h1⟩ := (hM.bound k).2 q
  rw [abs_of_nonneg h0]
  exact h1

private theorem fst_le {π : Measure (SKUpper.Level × SKUpper.Level)} {η : Measure SKUpper.Level}
    {f : SKUpper.Level → ℝ} (hf : Measurable f) (h0 : ∀ q, 0 ≤ f q)
    (hle : π.map Prod.fst ≤ (2:ℝ≥0∞) • η) (hfi : Integrable f ((2:ℝ≥0∞) • η)) :
    ∫ z, f z.1 ∂π ≤ 2 * ∫ q, f q ∂η := by
  have h1 : ∫ z, f z.1 ∂π = ∫ q, f q ∂(π.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
  have h2 := integral_mono_measure hle (ae_of_all _ h0) hfi
  rw [integral_smul_measure, smul_eq_mul] at h2
  rw [h1]
  norm_num at h2 ⊢
  exact h2

private theorem snd_le {π : Measure (SKUpper.Level × SKUpper.Level)} {η : Measure SKUpper.Level}
    {f : SKUpper.Level → ℝ} (hf : Measurable f) (h0 : ∀ q, 0 ≤ f q)
    (hle : π.map Prod.snd ≤ η) (hfi : Integrable f η) :
    ∫ z, f z.2 ∂π ≤ ∫ q, f q ∂η := by
  have h1 : ∫ z, f z.2 ∂π = ∫ q, f q ∂(π.map Prod.snd) :=
    (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm
  rw [h1]
  exact integral_mono_measure hle (ae_of_all _ h0) hfi

private theorem eta_facts {d : SKSharp.Long.Row} {t : ℝ}
    (hM : SKSharp.Long.Taylor.Moments d t) :
    Integrable (fun q => SKSharp.Long.Taylor.m d 3 q) d.η ∧
    Integrable (fun q => SKSharp.Long.Taylor.m d 4 q) d.η ∧
    (∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η) ≤ t * (1 + d.Δ / d.v) / d.M ∧
    (∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η) ≤ t / d.M := by
  have : IsFiniteMeasure (SKUpper.freeMeasure d.D) :=
    inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure d.D.profile.val d.D.s))
  have hLaw3 : Integrable (fun q => SKSharp.Long.Taylor.m d 3 q) (SKUpper.freeMeasure d.D) :=
    bdd_integrable (hM.bound 3).1 (fun q => mom_abs_le hM 3 q)
  have hη : d.η ≤ SKUpper.freeMeasure d.D := d.geo.band.trans Measure.restrict_le_self
  have hI3 : Integrable (fun q => SKSharp.Long.Taylor.m d 3 q) d.η := hLaw3.mono_measure hη
  have hI4 : Integrable (fun q => SKSharp.Long.Taylor.m d 4 q) d.η :=
    hM.fourth.1.mono_measure hη
  refine ⟨hI3, hI4, ?_, ?_⟩
  · have h1 := integral_mono_measure d.geo.band (ae_of_all _ fun q => ((hM.bound 3).2 q).1)
      (hLaw3.mono_measure Measure.restrict_le_self)
    exact h1.trans (hM.cube d.i)
  · have h1 := integral_mono_measure hη (ae_of_all _ fun q => ((hM.bound 4).2 q).1) hM.fourth.1
    exact h1.trans hM.fourth.2

private theorem arith_tail {t R Y n Pb S : ℝ} (ht : 20 ≤ t) (hYR : R ≤ Y) (hY : 0 ≤ Y)
    (hn : 0 ≤ n) (hPb : 0 ≤ Pb) (hS : Pb ≤ S) (hsc : Y + n ≤ t * Pb) :
    8 * R + 4 * n + 5 * (t * Y) + 5 * (t * R) ≤ t ^ 3 * S := by
  have h1 : 8 * R + 4 * n + 5 * (t * Y) + 5 * (t * R) ≤ 11 * t * (Y + n) := by
    nlinarith [mul_le_mul_of_nonneg_left hYR (by linarith : (0:ℝ) ≤ 5 * t + 8),
      mul_nonneg (by linarith : (0:ℝ) ≤ t - 8) hY,
      mul_nonneg (by linarith : (0:ℝ) ≤ 11 * t - 4) hn]
  have h2 : 11 * t * (Y + n) ≤ 11 * t * (t * Pb) :=
    mul_le_mul_of_nonneg_left hsc (by linarith)
  have h3 : 11 * t * (t * Pb) ≤ t ^ 3 * Pb := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ t - 11)) hPb]
  have h4 : t ^ 3 * Pb ≤ t ^ 3 * S :=
    mul_le_mul_of_nonneg_left hS (pow_nonneg (by linarith) 3)
  linarith

public theorem TaylorTailEnvelope : SKSharp.Long.Taylor.TailEnvelopeStatement := by
  intro d t ht hB hM hscale
  obtain ⟨hM0, hv0, hv1, hH0, hB0, hΔ0⟩ := hB.signs
  have : IsFiniteMeasure d.π := hB.finite

  have tail_eq : ∀ z : SKUpper.Level × SKUpper.Level,
      SKSharp.Long.Taylor.tailCost d z =
        d.H * (2 / d.M + (SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1)
          + (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2))
          + 1 / (d.D.N : ℝ) := by
    intro z
    unfold SKSharp.Long.Taylor.tailCost SKSharp.Long.Taylor.basicMass
    ring
  have diag_eq : ∀ z : SKUpper.Level × SKUpper.Level,
      SKSharp.Long.Taylor.tailCost d (SKSharp.Long.diag z) =
        d.H * (2 / d.M + 2 * (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2))
          + 1 / (d.D.N : ℝ) := by
    intro z
    rw [tail_eq]
    simp only [SKSharp.Long.diag]
    ring
  have sum_eq : ∀ z : SKUpper.Level × SKUpper.Level,
      SKSharp.Long.Taylor.tailCost d (SKSharp.Long.diag z) + SKSharp.Long.Taylor.tailCost d z =
        (d.H * (4 / d.M) + 2 / (d.D.N : ℝ))
          + d.H * (SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1)
          + (3 * d.H) * (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2) := by
    intro z
    rw [diag_eq, tail_eq]
    ring

  have hA1 : Integrable (fun z : SKUpper.Level × SKUpper.Level => SKSharp.Long.Taylor.m d 3 z.1) d.π :=
    bdd_integrable ((hM.bound 3).1.comp measurable_fst) (C := 2 ^ 3)
      (fun z => mom_abs_le hM 3 z.1)
  have hB1 : Integrable (fun z : SKUpper.Level × SKUpper.Level => SKSharp.Long.Taylor.m d 4 z.1) d.π :=
    bdd_integrable ((hM.bound 4).1.comp measurable_fst) (C := 2 ^ 4)
      (fun z => mom_abs_le hM 4 z.1)
  have hA2 : Integrable (fun z : SKUpper.Level × SKUpper.Level => SKSharp.Long.Taylor.m d 3 z.2) d.π :=
    bdd_integrable ((hM.bound 3).1.comp measurable_snd) (C := 2 ^ 3)
      (fun z => mom_abs_le hM 3 z.2)
  have hB2 : Integrable (fun z : SKUpper.Level × SKUpper.Level => SKSharp.Long.Taylor.m d 4 z.2) d.π :=
    bdd_integrable ((hM.bound 4).1.comp measurable_snd) (C := 2 ^ 4)
      (fun z => mom_abs_le hM 4 z.2)

  have hLf : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      d.H * (2 / d.M + 2 * (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2))
        + 1 / (d.D.N : ℝ)) d.π :=
    (((integrable_const (2 / d.M)).add ((hA2.add hB2).const_mul 2)).const_mul d.H).add
      (integrable_const _)
  have hRf : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      d.H * (2 / d.M + (SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1)
        + (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2))
        + 1 / (d.D.N : ℝ)) d.π :=
    ((((integrable_const (2 / d.M)).add (hA1.add hB1)).add (hA2.add hB2)).const_mul d.H).add
      (integrable_const _)
  have hL : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      SKSharp.Long.Taylor.tailCost d (SKSharp.Long.diag z)) d.π :=
    hLf.congr (ae_of_all _ fun z => (diag_eq z).symm)
  have hR : Integrable (SKSharp.Long.Taylor.tailCost d) d.π :=
    hRf.congr (ae_of_all _ fun z => (tail_eq z).symm)
  refine ⟨hL, hR, ?_⟩
  show ∫ z, (SKSharp.Long.Taylor.tailCost d (SKSharp.Long.diag z) +
      SKSharp.Long.Taylor.tailCost d z) ∂d.π ≤ t ^ 3 * d.restScale
  simp only [sum_eq]

  obtain ⟨hI3, hI4, hIa, hIb⟩ := eta_facts hM
  have hI3s : Integrable (fun q => SKSharp.Long.Taylor.m d 3 q) ((2:ℝ≥0∞) • d.η) :=
    hI3.smul_measure (by norm_num)
  have hI4s : Integrable (fun q => SKSharp.Long.Taylor.m d 4 q) ((2:ℝ≥0∞) • d.η) :=
    hI4.smul_measure (by norm_num)
  have h3nn : ∀ q, 0 ≤ SKSharp.Long.Taylor.m d 3 q := fun q => ((hM.bound 3).2 q).1
  have h4nn : ∀ q, 0 ≤ SKSharp.Long.Taylor.m d 4 q := fun q => ((hM.bound 4).2 q).1
  have F3a := fst_le (hM.bound 3).1 h3nn hB.later hI3s
  have F4a := fst_le (hM.bound 4).1 h4nn hB.later hI4s
  have F3b := snd_le (hM.bound 3).1 h3nn hB.earlier hI3
  have F4b := snd_le (hM.bound 4).1 h4nn hB.earlier hI4

  have hP2 : d.π.real univ ≤ 2 := le_trans hB.size (by linarith)
  have hP0 : 0 ≤ d.π.real univ := measureReal_nonneg

  have hc0 : 0 ≤ d.H * (4 / d.M) + 2 / (d.D.N : ℝ) :=
    add_nonneg (mul_nonneg hH0.le (div_nonneg (by norm_num) hM0.le))
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hU : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1) d.π := hA1.add hB1
  have hW : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2) d.π := hA2.add hB2
  have hcst : Integrable (fun _ : SKUpper.Level × SKUpper.Level =>
      d.H * (4 / d.M) + 2 / (d.D.N : ℝ)) d.π := integrable_const _
  have hHu' : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      d.H * (SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1)) d.π := hU.const_mul d.H
  have hW3 : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      (3 * d.H) * (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2)) d.π :=
    hW.const_mul (3 * d.H)
  have hcH : Integrable (fun z : SKUpper.Level × SKUpper.Level =>
      (d.H * (4 / d.M) + 2 / (d.D.N : ℝ))
        + d.H * (SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1)) d.π :=
    hcst.add hHu'
  have hsplit :
      ∫ z, ((d.H * (4 / d.M) + 2 / (d.D.N : ℝ))
          + d.H * (SKSharp.Long.Taylor.m d 3 z.1 + SKSharp.Long.Taylor.m d 4 z.1)
          + (3 * d.H) * (SKSharp.Long.Taylor.m d 3 z.2 + SKSharp.Long.Taylor.m d 4 z.2)) ∂d.π
        = d.π.real univ * (d.H * (4 / d.M) + 2 / (d.D.N : ℝ))
          + d.H * ((∫ z, SKSharp.Long.Taylor.m d 3 z.1 ∂d.π) + ∫ z, SKSharp.Long.Taylor.m d 4 z.1 ∂d.π)
          + (3 * d.H) * ((∫ z, SKSharp.Long.Taylor.m d 3 z.2 ∂d.π) + ∫ z, SKSharp.Long.Taylor.m d 4 z.2 ∂d.π) := by
    rw [integral_add hcH hW3, integral_add hcst hHu', integral_const, integral_const_mul,
      integral_const_mul, integral_add hA1 hB1, integral_add hA2 hB2, smul_eq_mul]
  rw [hsplit]

  have hH := hH0.le
  have hPc : d.π.real univ * (d.H * (4 / d.M) + 2 / (d.D.N : ℝ))
      ≤ 2 * (d.H * (4 / d.M) + 2 / (d.D.N : ℝ)) :=
    mul_le_mul_of_nonneg_right hP2 hc0
  have hHu : d.H * ((∫ z, SKSharp.Long.Taylor.m d 3 z.1 ∂d.π) + ∫ z, SKSharp.Long.Taylor.m d 4 z.1 ∂d.π)
      ≤ d.H * (2 * (∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η) + 2 * (∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η)) :=
    mul_le_mul_of_nonneg_left (by linarith) hH
  have hHw : (3 * d.H) * ((∫ z, SKSharp.Long.Taylor.m d 3 z.2 ∂d.π) + ∫ z, SKSharp.Long.Taylor.m d 4 z.2 ∂d.π)
      ≤ (3 * d.H) * ((∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η) + ∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)

  have hYR : d.H / d.M ≤ d.H * ((1 + d.Δ / d.v) / d.M) := by
    have e : d.H * ((1 + d.Δ / d.v) / d.M) = d.H / d.M + d.H * (d.Δ / d.v / d.M) := by ring
    have : 0 ≤ d.H * (d.Δ / d.v / d.M) :=
      mul_nonneg hH (div_nonneg (div_nonneg hΔ0 hv0.le) hM0.le)
    linarith
  have hY : 0 ≤ d.H * ((1 + d.Δ / d.v) / d.M) :=
    mul_nonneg hH (div_nonneg (by have := div_nonneg hΔ0 hv0.le; linarith) hM0.le)
  have hn : 0 ≤ 1 / (d.D.N : ℝ) := by positivity
  have hA0 : 0 ≤ d.A := div_nonneg d.ht.1.le (sq_nonneg _)
  have hPb : 0 ≤ SKUpper.pressureBudget d.D.N * d.A ^ (-(1/100:ℝ)) :=
    mul_nonneg (by unfold SKUpper.pressureBudget; positivity) (Real.rpow_nonneg hA0 _)
  have hS : SKUpper.pressureBudget d.D.N * d.A ^ (-(1/100:ℝ)) ≤ d.restScale := by
    unfold SKSharp.Long.Row.restScale
    have hV : 0 ≤ SKUpper.integratedVariance d.D d.η := hM.variance
    have h1 : 0 ≤ d.B * d.H * SKUpper.integratedVariance d.D d.η :=
      mul_nonneg (mul_nonneg hB0 hH) hV
    have h2 : 0 ≤ d.H / d.M := div_nonneg hH hM0.le
    linarith
  have key := arith_tail ht hYR hY hn hPb hS hscale
  have eH1 : d.H * ((∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η)) ≤ d.H * (t * (1 + d.Δ / d.v) / d.M) :=
    mul_le_mul_of_nonneg_left hIa hH
  have eH2 : d.H * ((∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η)) ≤ d.H * (t / d.M) :=
    mul_le_mul_of_nonneg_left hIb hH
  have e1 : d.H * ((t * (1 + d.Δ / d.v) / d.M)) = t * (d.H * ((1 + d.Δ / d.v) / d.M)) := by ring
  have e2 : d.H * (t / d.M) = t * (d.H / d.M) := by ring
  have e3 : 2 * (d.H * (4 / d.M) + 2 / (d.D.N : ℝ)) = 8 * (d.H / d.M) + 4 * (1 / (d.D.N : ℝ)) := by
    ring
  have e4 : d.H * (2 * (∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η) + 2 * (∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η))
      + (3 * d.H) * ((∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η) + ∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η)
      = 5 * (d.H * (∫ q, SKSharp.Long.Taylor.m d 3 q ∂d.η))
        + 5 * (d.H * (∫ q, SKSharp.Long.Taylor.m d 4 q ∂d.η)) := by
    ring
  linarith [key, hPc, hHu, hHw, eH1, eH2, e1, e2, e3, e4]

end SKSharp.Long.Proofs
