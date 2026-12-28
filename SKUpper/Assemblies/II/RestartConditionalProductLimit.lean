module
public import SKUpper.Assemblies.II.RestartFixedLawPairingLimits

@[expose] public section
noncomputable section

open MeasureTheory Filter Set FourPapersCommon
open scoped ENNReal Topology

namespace SKUpper

theorem tendsto_setIntegral_mul_of_two_integral_sq_sub_limits
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (p q : Ω → ℝ) (pn qn : ℕ → Ω → ℝ)
    (hp : MemLp p 2 P) (hq : MemLp q 2 P)
    (hpn : ∀ n, MemLp (pn n) 2 P) (hqn : ∀ n, MemLp (qn n) 2 P)
    (hbd : ∀ n, ∀ᵐ x ∂P, ‖pn n x‖ ≤ 1)
    (hlimp : Tendsto (fun n => ∫ x, (pn n x - p x)^2 ∂P) atTop (𝓝 0))
    (hlimq : Tendsto (fun n => ∫ x, (qn n x - q x)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in A, pn n x * qn n x ∂P) atTop
      (𝓝 (∫ x in A, p x * q x ∂P)) := by
  let Q := P.restrict A
  let R (n : ℕ) := ∫ x, (qn n x - q x)^2 ∂P
  let a (n : ℕ) := ∫ x in A, pn n x * (qn n x - q x) ∂P
  have hi (n : ℕ) : MemLp (pn n) 2 Q := (hpn n).mono_measure Measure.restrict_le_self
  have hj (n : ℕ) : MemLp (fun x => qn n x - q x) 2 Q :=
    ((hqn n).sub hq).mono_measure Measure.restrict_le_self
  have ha : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => Real.sqrt (Q.real univ * R n)) ?_ ?_
    · intro n
      have hfirst : (∫ x, (pn n x)^2 ∂Q) ≤ Q.real univ := by
        calc
          _ ≤ ∫ x : Ω, (1 : ℝ) ∂Q := by
            refine integral_mono_ae (hi n).integrable_sq (integrable_const _)
              ((ae_restrict_of_ae (hbd n)).mono fun x hx => ?_)
            exact (sq_le_one_iff_abs_le_one _).2 hx
          _ = _ := by rw [integral_const, smul_eq_mul, mul_one]
      have hsecond : (∫ x, (qn n x - q x)^2 ∂Q) ≤ R n :=
        integral_mono_measure (μ := Q) (ν := P) Measure.restrict_le_self
          (.of_forall fun _ => sq_nonneg _) ((hqn n).sub hq).integrable_sq
      rw [Real.norm_eq_abs]
      exact integral_mul_abs_le_sqrt_moment_bounds _ _ (hi n) (hj n) _ _ hfirst hsecond
    · have h := ((tendsto_const_nhds (x := Q.real univ)).mul hlimq).sqrt
      simpa only [mul_zero, Real.sqrt_zero] using h
  have hb := tendsto_setIntegral_mul_of_integral_sq_sub_tendsto_zero P A q p pn hq hp hpn hlimp
  have hEq (n : ℕ) : a n + (∫ x in A, q x * pn n x ∂P) = ∫ x in A, pn n x * qn n x ∂P := by
    have hix : Integrable (fun x => pn n x * (qn n x - q x)) Q := (hi n).integrable_mul (hj n)
    have hiy : Integrable (fun x => q x * pn n x) Q :=
      (hq.mono_measure (show Q ≤ P from Measure.restrict_le_self)).integrable_mul (hi n)
    change (∫ x, pn n x * (qn n x - q x) ∂Q) + (∫ x, q x * pn n x ∂Q) = _
    rw [← integral_add hix hiy]
    exact integral_congr_ae (.of_forall fun x => by ring)
  convert (ha.add hb).congr hEq using 1
  rw [zero_add]
  congr 1
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

end SKUpper
