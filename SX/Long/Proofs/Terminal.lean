module
public import SX.Long.Statements.Projection
public import SKUpper.W.K_II_11_1_bdf8531ddb41.Main

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper

noncomputable section

private theorem avg_measurable {D : Trial} (χ : Measure SKSharp.LongList) [IsFiniteMeasure χ]
    (P : SKSharp.Long.Field D) (hP : Measurable (Function.uncurry P)) :
    Measurable (SKSharp.Long.average χ P) := by
  have hs : StronglyMeasurable (fun p : SKSharp.LongList × SKSharp.Path.Point D => P p.1 p.2) :=
    hP.stronglyMeasurable
  exact (hs.integral_prod_left' (μ := χ)).measurable

private theorem avg_ae_bound {D : Trial} (χ : Measure SKSharp.LongList) [IsFiniteMeasure χ]
    (P : SKSharp.Long.Field D) (L : ℝ) (hP : Measurable (Function.uncurry P))
    (hae : ∀ᵐ z ∂χ, ∀ᵐ ω ∂SKSharp.Path.law D, |P z ω| ≤ 4 * L) :
    ∀ᵐ ω ∂SKSharp.Path.law D, |SKSharp.Long.average χ P ω| ≤ 4 * L * χ.real univ := by
  have hfa : Measurable (fun p : SKSharp.LongList × SKSharp.Path.Point D => |P p.1 p.2|) :=
    continuous_abs.measurable.comp hP
  have hset : MeasurableSet {x : SKSharp.LongList × SKSharp.Path.Point D | |P x.1 x.2| ≤ 4 * L} :=
    measurableSet_le hfa measurable_const
  have hswap : ∀ᵐ ω ∂SKSharp.Path.law D, ∀ᵐ z ∂χ, |P z ω| ≤ 4 * L :=
    (Measure.ae_ae_comm (p := fun z ω => |P z ω| ≤ 4 * L) hset).1 hae
  filter_upwards [hswap] with ω hω
  have h := norm_integral_le_of_norm_le_const (μ := χ) (f := fun z => P z ω) (C := 4 * L)
    (by
      filter_upwards [hω] with z hz
      simpa [Real.norm_eq_abs] using hz)
  rw [Real.norm_eq_abs] at h
  exact h

private theorem sq_rpow_inv_two {x : ℝ} (hx : 0 ≤ x) : (x ^ (2:ℝ)⁻¹) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem dirac_unit_ae {p : Unit → Prop} (h : ∀ᵐ i ∂(Measure.dirac ()), p i) : p () :=
  (ae_dirac_iff MeasurableSet.of_discrete).1 h

public theorem Terminal : SKSharp.Long.TerminalStatement := by
  intro D hD F hF χ hχ L hL P hP
  obtain ⟨hFU, hFq⟩ := hF
  obtain ⟨hmeas, -, hae⟩ := hP
  have hZm : Measurable (SKSharp.Long.average χ P) := avg_measurable χ P hmeas
  have hχnn : 0 ≤ χ.real univ := measureReal_nonneg
  have hB : 0 ≤ 4 * L * χ.real univ := mul_nonneg (by linarith) hχnn
  have hZb : ∀ᵐ ω ∂SKSharp.Path.law D, |SKSharp.Long.average χ P ω| ≤ 4 * L * χ.real univ :=
    avg_ae_bound χ P L hmeas hae
  have hZ2 : Integrable (fun ω => SKSharp.Long.average χ P ω ^ 2) (SKSharp.Path.law D) := by
    refine Integrable.of_bound (hZm.pow_const 2).aestronglyMeasurable ((4 * L * χ.real univ) ^ 2) ?_
    filter_upwards [hZb] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hint : ∫ ω, ‖SKSharp.Long.average χ P ω‖ ^ (2:ℝ) ∂SKSharp.Path.law D
      = ∫ ω, SKSharp.Long.average χ P ω ^ 2 ∂SKSharp.Path.law D := by
    congr 1
    funext ω
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hnn : 0 ≤ ∫ ω, SKSharp.Long.average χ P ω ^ 2 ∂SKSharp.Path.law D :=
    integral_nonneg fun ω => sq_nonneg _
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hlp : lpNorm (SKSharp.Long.average χ P) 2 (SKSharp.Path.law D) ^ 2
      = ∫ ω, SKSharp.Long.average χ P ω ^ 2 ∂SKSharp.Path.law D := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hZm.aestronglyMeasurable,
      h2, hint]
    exact sq_rpow_inv_two hnn
  have hA : Measurable (Function.uncurry (fun (_ : Unit) => SKSharp.Long.average χ P)) :=
    hZm.comp measurable_snd
  have hAb : ∀ i : Unit, ∀ᵐ x ∂SKSharp.Path.law D,
      |(fun (_ : Unit) => SKSharp.Long.average χ P) i x| ≤ 4 * L * χ.real univ :=
    fun _ => hZb
  obtain ⟨V, hVJ⟩ := departureProjectionJointTerminalVersion_of_deps Unit
    (SKSharp.Path.Point D) (Measure.dirac ()) (SKSharp.Path.law D) F hFU
    (fun (_ : Unit) => SKSharp.Long.average χ P) (4 * L * χ.real univ) hB hA hAb
  unfold JointProjectionVersion at hVJ
  obtain ⟨hVm, hVb, hVae⟩ := hVJ
  have hVi := dirac_unit_ae hVae
  have hg : Measurable (fun p : SKUpper.Level × SKSharp.Path.Point D => ((), p)) :=
    measurable_const.prodMk measurable_id
  refine ⟨fun q ω => V () q ω, ?_⟩
  unfold SKSharp.Long.Terminal
  refine ⟨hZm, hZb, hZ2, hlp, ?_, ?_, ?_⟩
  · exact hVm.comp hg
  · exact fun q ω => hVb () q ω
  · intro q
    have h := hVi.1 q
    rw [hFq q] at h
    exact h

end
end SKSharp.Long.Proofs
