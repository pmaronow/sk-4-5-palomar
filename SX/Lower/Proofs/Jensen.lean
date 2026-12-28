module
public import SX.Lower.Statements.Costs

namespace SKSharp.Lower.Proofs

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private theorem finite_Ioc_restrict (t L : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioc t (t + L))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private theorem cell_jensen (f : ℝ → ℝ) (t L : ℝ) (hL : 0 < L)
    (hf : IntegrableOn f (Ioc t (t + L)))
    (hg : Integrable (fun z : ℝ × ℝ => |f z.2 - f z.1|)
      ((volume.restrict (Ioc t (t + L))).prod (volume.restrict (Ioc t (t + L))))) :
    SKSharp.cellAbs t L (fun x => f x - (∫ y in Ioc t (t + L), f y) / L) ≤
      L⁻¹ * ∫ z, |f z.2 - f z.1|
        ∂((volume.restrict (Ioc t (t + L))).prod (volume.restrict (Ioc t (t + L)))) := by
  have := finite_Ioc_restrict t L
  have hLe : t ≤ t + L := by linarith
  have hvol : volume.real (Ioc t (t + L)) = L := by
    rw [Real.volume_real_Ioc_of_le hLe]; ring
  have hid : ∀ x, f x - (∫ y in Ioc t (t + L), f y) / L =
      ∫ y in Ioc t (t + L), L⁻¹ * (f x - f y) := by
    intro x
    rw [integral_const_mul, integral_sub (integrable_const (f x)) hf, setIntegral_const,
      hvol, smul_eq_mul, div_eq_inv_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hL.ne',
      one_mul]
  have hpt : ∀ x, |f x - (∫ y in Ioc t (t + L), f y) / L| ≤
      L⁻¹ * ∫ y in Ioc t (t + L), |f y - f x| := by
    intro x
    rw [hid x, ← integral_const_mul]
    refine le_trans (le_of_eq (Real.norm_eq_abs _).symm) ?_
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hL), abs_sub_comm]
  have hgi : Integrable (fun x => L⁻¹ * ∫ y in Ioc t (t + L), |f y - f x|)
      (volume.restrict (Ioc t (t + L))) :=
    hg.integral_prod_left.const_mul L⁻¹
  rw [SKSharp.cellAbs, intervalIntegral.integral_of_le hLe]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) hgi
    (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  exact (integral_prod _ hg).symm

private theorem cell_mem_region {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    {i : Fin X.m} (h : i ∈ X.S) : X.cell i ⊆ X.region :=
  subset_iUnion_of_subset i (subset_iUnion_of_subset h (Subset.refl _))

public theorem Jensen : SKSharp.Low.JensenStatement := by
  intro P X hT _hSq f K hf hB
  obtain ⟨hBi, hBK⟩ := hB
  have hL : 0 < X.L := hT.length
  have hc0 : ENNReal.ofReal X.L⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hL)).ne'
  have hsq : X.square = ∑ i ∈ X.S,
      ENNReal.ofReal X.L⁻¹ • ((volume.restrict (X.cell i)).prod (volume.restrict (X.cell i))) :=
    rfl
  have hBi2 : Integrable (fun z => |SKSharp.Low.Sample.delta f z|)
      (∑ i ∈ X.S, ENNReal.ofReal X.L⁻¹ •
        ((volume.restrict (X.cell i)).prod (volume.restrict (X.cell i)))) :=
    hBi.abs
  have hfi : ∀ i ∈ X.S, IntegrableOn f (X.cell i) := fun i h =>
    hf.mono_measure (Measure.restrict_mono (cell_mem_region X h) le_rfl)
  have hg : ∀ i ∈ X.S, Integrable (fun z : ℝ × ℝ => |f z.2 - f z.1|)
      ((volume.restrict (X.cell i)).prod (volume.restrict (X.cell i))) := by
    intro i hi
    exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1
      (integrable_finsetSum_measure.1 hBi2 i hi)
  have hIntSum : ∫ z, |SKSharp.Low.Sample.delta f z| ∂X.square =
      ∑ i ∈ X.S, X.L⁻¹ * ∫ z, |SKSharp.Low.Sample.delta f z|
        ∂((volume.restrict (X.cell i)).prod (volume.restrict (X.cell i))) := by
    rw [hsq, integral_finsetSum_measure (fun i hi => integrable_finsetSum_measure.1 hBi2 i hi)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hL.le), smul_eq_mul]
  have hcell : ∀ i ∈ X.S,
      SKSharp.cellAbs (X.t i) X.L (fun x => f x - (∫ y in X.cell i, f y) / X.L) ≤
        X.L⁻¹ * ∫ z, |SKSharp.Low.Sample.delta f z|
          ∂((volume.restrict (X.cell i)).prod (volume.restrict (X.cell i))) := fun i hi =>
    cell_jensen f (X.t i) X.L hL (hfi i hi) (hg i hi)
  let a : Fin X.m → ℝ := fun i =>
    if hi : i ∈ X.S then (∫ x in X.cell i, f x) / X.L else 0
  refine ⟨a, fun i hi => ?_, ?_⟩
  · have : IsFiniteMeasure (volume.restrict (X.cell i)) := finite_Ioc_restrict (X.t i) X.L
    simp [a, hi]
    exact Integrable.sub (hfi i hi) (integrable_const _)
  · calc
      (∑ i ∈ X.S, SKSharp.cellAbs (X.t i) X.L (fun x => f x - a i)) ≤
          ∑ i ∈ X.S, X.L⁻¹ * ∫ z, |SKSharp.Low.Sample.delta f z|
            ∂((volume.restrict (X.cell i)).prod (volume.restrict (X.cell i))) := by
        apply Finset.sum_le_sum
        intro i hi
        simp [a, hi]
        exact hcell i hi
      _ ≤ K := by
        rw [← hIntSum]
        exact hBK

end
end SKSharp.Lower.Proofs
