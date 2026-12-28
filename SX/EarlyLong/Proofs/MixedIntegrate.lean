module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open Filter MeasureTheory SKUpper

public theorem MixedIntegrate : SKSharp.EL.MixedIntegrateStatement := by
  unfold SKSharp.EL.MixedIntegrateStatement
  intro β R far x d c hd hc f g hf hPT hPg hfg
  unfold SKSharp.EL.mixedCost

  have hρ : 0 < x.s.D.ρ := x.s.time.1
  have hM : 0 < x.s.M := by
    show (0:ℝ) < (x.s.D.N : ℝ) * (x.s.D.β ^ 2 * x.s.D.ρ)
    exact mul_pos (Nat.cast_pos.mpr x.s.D.positiveSize)
      (mul_pos (pow_pos x.s.D.positiveBeta 2) hρ)
  set h := d / Real.sqrt x.s.M with hdef
  have hh0 : 0 ≤ h := div_nonneg hd (Real.sqrt_nonneg _)
  have hhh : h * h = d ^ 2 / x.s.M := by
    rw [hdef, div_mul_div_comm, Real.mul_self_sqrt hM.le]
    ring

  have hPT' : Integrable (SKSharp.EL.thermRoot x.s) (freeMeasure x.s.D) ∧
      ∫ q, |SKSharp.EL.thermRoot x.s q| ∂(freeMeasure x.s.D) ≤ h := hPT
  have hPg' : Integrable g x.η ∧ ∫ q, |g q| ∂x.η ≤ 8 * c / x.s.M := hPg
  have hle : x.η ≤ freeMeasure x.s.D := x.dom.trans Measure.restrict_le_self

  have hTη : Integrable (SKSharp.EL.thermRoot x.s) x.η := hPT'.1.mono_measure hle
  have hTint : ∫ q, SKSharp.EL.thermRoot x.s q ∂x.η ≤ h := by
    calc ∫ q, SKSharp.EL.thermRoot x.s q ∂x.η
        = ∫ q, |SKSharp.EL.thermRoot x.s q| ∂x.η :=
          integral_congr_ae (Filter.Eventually.of_forall fun q =>
            (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
      _ ≤ ∫ q, |SKSharp.EL.thermRoot x.s q| ∂(freeMeasure x.s.D) :=
          integral_mono_measure hle (Filter.Eventually.of_forall fun q => abs_nonneg _)
            hPT'.1.abs
      _ ≤ h := hPT'.2

  have hfdiff : Integrable (fun q => f q - g q) x.η := by
    refine Integrable.mono' (hTη.const_mul (2 * h)) (hf.sub hPg'.1.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun q => ?_
    show ‖f q - g q‖ ≤ 2 * h * SKSharp.EL.thermRoot x.s q
    rw [Real.norm_eq_abs]
    exact hfg q
  have hfi : Integrable f x.η := by
    have h2 : Integrable (fun q => (f q - g q) + g q) x.η := hfdiff.add hPg'.1
    have h3 : (fun q => (f q - g q) + g q) = f := funext fun q => sub_add_cancel (f q) (g q)
    rw [h3] at h2
    exact h2

  have hpt : ∀ q, |f q| ≤ |g q| + 2 * h * SKSharp.EL.thermRoot x.s q := by
    intro q
    obtain ⟨h1a, h1b⟩ := abs_le.mp (hfg q)
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (g q)]
    · linarith [le_abs_self (g q)]
  have hgabs : Integrable (fun q => |g q|) x.η := hPg'.1.abs
  have hbound_int : Integrable (fun q => |g q| + 2 * h * SKSharp.EL.thermRoot x.s q) x.η :=
    hgabs.add (hTη.const_mul (2 * h))
  have step1 : ∫ q, |f q| ∂x.η ≤ ∫ q, (|g q| + 2 * h * SKSharp.EL.thermRoot x.s q) ∂x.η :=
    integral_mono hfi.abs hbound_int (fun q => hpt q)
  have step2 : ∫ q, (|g q| + 2 * h * SKSharp.EL.thermRoot x.s q) ∂x.η =
      (∫ q, |g q| ∂x.η) + 2 * h * (∫ q, SKSharp.EL.thermRoot x.s q ∂x.η) := by
    rw [integral_add hgabs (hTη.const_mul (2 * h)), integral_const_mul]
  have hTpart : 2 * h * (∫ q, SKSharp.EL.thermRoot x.s q ∂x.η) ≤ 2 * h * h :=
    mul_le_mul_of_nonneg_left hTint (by linarith)
  have hsplit : (8 * c + 2 * d ^ 2) / x.s.M = 8 * c / x.s.M + 2 * (h * h) := by
    rw [hhh]
    ring
  have hfinal : ∫ q, |f q| ∂x.η ≤ (8 * c + 2 * d ^ 2) / x.s.M := by
    linarith [step1, step2, hTpart, hPg'.2, hsplit]
  show Integrable f x.η ∧ ∫ q, |f q| ∂x.η ≤ (8 * c + 2 * d ^ 2) / x.s.M
  exact ⟨hfi, hfinal⟩

end SKSharp.EarlyLong.Proofs
