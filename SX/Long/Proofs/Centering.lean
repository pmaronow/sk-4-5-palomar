module
public import SX.Long.Statements.Pin

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper

private lemma centerCS {α : Type*} [MeasurableSpace α] (χ : Measure α) [IsFiniteMeasure χ]
    (h : α → ℝ) (h1 : Integrable h χ) (h2 : Integrable (fun z => h z ^ 2) χ) :
    (∫ z, h z ∂χ) ^ 2 ≤ χ.real univ * ∫ z, h z ^ 2 ∂χ := by
  by_cases hc : χ.real univ = 0
  · have h0 : χ univ = 0 := (measureReal_eq_zero_iff).mp hc
    have h00 : χ = 0 := Measure.measure_univ_eq_zero.mp h0
    subst h00
    simp
  · have hpos : 0 < χ.real univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hc)
    have hexp : ∫ z, (χ.real univ * h z - ∫ w, h w ∂χ) ^ 2 ∂χ
        = χ.real univ ^ 2 * (∫ z, h z ^ 2 ∂χ) - χ.real univ * (∫ w, h w ∂χ) ^ 2 := by
      have e : (fun z => (χ.real univ * h z - ∫ w, h w ∂χ) ^ 2)
          = fun z => (χ.real univ ^ 2 * h z ^ 2 - (2 * χ.real univ * ∫ w, h w ∂χ) * h z)
              + (∫ w, h w ∂χ) ^ 2 := by
        funext z
        ring
      have i1 : Integrable (fun z => χ.real univ ^ 2 * h z ^ 2
          - (2 * χ.real univ * ∫ w, h w ∂χ) * h z) χ :=
        (h2.const_mul (χ.real univ ^ 2)).sub (h1.const_mul (2 * χ.real univ * ∫ w, h w ∂χ))
      rw [e, integral_add i1 (integrable_const _),
        integral_sub (h2.const_mul (χ.real univ ^ 2))
          (h1.const_mul (2 * χ.real univ * ∫ w, h w ∂χ)),
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      ring
    have hnn : 0 ≤ ∫ z, (χ.real univ * h z - ∫ w, h w ∂χ) ^ 2 ∂χ :=
      integral_nonneg fun z => sq_nonneg _
    rw [hexp] at hnn
    by_contra hlt
    have hlt' : χ.real univ * (∫ z, h z ^ 2 ∂χ) < (∫ w, h w ∂χ) ^ 2 := not_le.mp hlt
    have hneg : χ.real univ * (χ.real univ * (∫ z, h z ^ 2 ∂χ) - (∫ w, h w ∂χ) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hpos (by linarith)
    nlinarith [hneg, hnn]

private lemma centerVar {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (P : Ω → ℝ) (M : ℝ) (hP : Integrable P ν) (hP2 : Integrable (fun ω => P ω ^ 2) ν)
    (hM : ∫ ω, P ω ∂ν = M) :
    Integrable (fun ω => (P ω - M) ^ 2) ν ∧ (∫ ω, (P ω - M) ^ 2 ∂ν) ≤ ∫ ω, P ω ^ 2 ∂ν := by
  have e1 : (fun ω => (P ω - M) ^ 2) = fun ω => P ω ^ 2 - 2 * M * P ω + M ^ 2 :=
    funext fun ω => by ring
  have i1 : Integrable (fun ω => P ω ^ 2 - 2 * M * P ω) ν :=
    hP2.sub (hP.const_mul (2 * M))
  have hi : Integrable (fun ω => P ω ^ 2 - 2 * M * P ω + M ^ 2) ν :=
    i1.add (integrable_const _)
  have hu : ν.real univ = 1 := by simp
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact hi
  · rw [e1, integral_add i1 (integrable_const _),
      integral_sub hP2 (hP.const_mul (2 * M)), integral_const_mul, hM, integral_const, hu]
    simp only [smul_eq_mul, one_mul]
    nlinarith [sq_nonneg M]

private lemma centerCore {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (χ : Measure α) [IsFiniteMeasure χ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F g : α → Ω → ℝ)
    (hF : Integrable (fun p : α × Ω => F p.1 p.2 - ∫ u, F p.1 u ∂ν) (χ.prod ν))
    (hg : Integrable (fun p : α × Ω => g p.1 p.2 - ∫ u, g p.1 u ∂ν) (χ.prod ν))
    (hm : Measurable (fun p : α × Ω => F p.1 p.2 - g p.1 p.2))
    (hG2 : Integrable (fun p : α × Ω => (F p.1 p.2 - g p.1 p.2) ^ 2) (χ.prod ν)) :
    Integrable (fun ω => ((∫ z, (F z ω - ∫ u, F z u ∂ν) ∂χ)
        - ∫ z, (g z ω - ∫ u, g z u ∂ν) ∂χ) ^ 2) ν ∧
      (∫ ω, ((∫ z, (F z ω - ∫ u, F z u ∂ν) ∂χ)
        - ∫ z, (g z ω - ∫ u, g z u ∂ν) ∂χ) ^ 2 ∂ν)
        ≤ χ.real univ * ∫ z, (∫ ω, (F z ω - g z ω) ^ 2 ∂ν) ∂χ := by
  have hFz : ∀ᵐ z ∂χ, Integrable (F z) ν := by
    filter_upwards [hF.prod_right_ae] with z hz
    exact (hz.add (integrable_const (∫ u, F z u ∂ν))).congr
      (Filter.Eventually.of_forall fun y => by simp)
  have hgz : ∀ᵐ z ∂χ, Integrable (g z) ν := by
    filter_upwards [hg.prod_right_ae] with z hz
    exact (hz.add (integrable_const (∫ u, g z u ∂ν))).congr
      (Filter.Eventually.of_forall fun y => by simp)
  have hid : ∀ᵐ z ∂χ, ∀ ω, (F z ω - ∫ u, F z u ∂ν) - (g z ω - ∫ u, g z u ∂ν)
      = (F z ω - g z ω) - ∫ ω', (F z ω' - g z ω') ∂ν := by
    filter_upwards [hFz, hgz] with z h1 h2
    intro ω
    rw [integral_sub h1 h2]
    ring
  have hGint : Integrable (fun p : α × Ω => F p.1 p.2 - g p.1 p.2) (χ.prod ν) := by
    refine Integrable.mono' ((integrable_const (1:ℝ)).add hG2) hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    show ‖F p.1 p.2 - g p.1 p.2‖ ≤ 1 + (F p.1 p.2 - g p.1 p.2) ^ 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (F p.1 p.2 - g p.1 p.2), abs_nonneg (F p.1 p.2 - g p.1 p.2),
      sq_nonneg (|F p.1 p.2 - g p.1 p.2| - 1 / 2)]
  have hmInt : Integrable (fun z => ∫ ω, (F z ω - g z ω) ∂ν) χ := hGint.integral_prod_left
  have hPint : Integrable (fun ω => ∫ z, (F z ω - g z ω) ∂χ) ν := hGint.integral_prod_right
  have hQint : Integrable (fun ω => ∫ z, (F z ω - g z ω) ^ 2 ∂χ) ν := hG2.integral_prod_right
  have hM : ∫ ω, (∫ z, (F z ω - g z ω) ∂χ) ∂ν = ∫ z, (∫ ω, (F z ω - g z ω) ∂ν) ∂χ :=
    (integral_integral_swap (f := fun z ω => F z ω - g z ω) hGint).symm
  have hswap : ∫ ω, (∫ z, (F z ω - g z ω) ^ 2 ∂χ) ∂ν
      = ∫ z, (∫ ω, (F z ω - g z ω) ^ 2 ∂ν) ∂χ :=
    (integral_integral_swap (f := fun z ω => (F z ω - g z ω) ^ 2) hG2).symm
  have hCS : ∀ᵐ ω ∂ν, (∫ z, (F z ω - g z ω) ∂χ) ^ 2
      ≤ χ.real univ * ∫ z, (F z ω - g z ω) ^ 2 ∂χ := by
    filter_upwards [hGint.prod_left_ae, hG2.prod_left_ae] with ω h1 h2
    have h1' : Integrable (fun z => F z ω - g z ω) χ := h1
    have h2' : Integrable (fun z => (F z ω - g z ω) ^ 2) χ := h2
    exact centerCS χ (fun z => F z ω - g z ω) h1' h2'
  have hP2 : Integrable (fun ω => (∫ z, (F z ω - g z ω) ∂χ) ^ 2) ν := by
    refine Integrable.mono' (hQint.const_mul (χ.real univ)) ?_ ?_
    · exact (hPint.aestronglyMeasurable.mul hPint.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply, sq])
    · filter_upwards [hCS] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hω
  have hH : ∀ᵐ ω ∂ν, ((∫ z, (F z ω - ∫ u, F z u ∂ν) ∂χ)
      - ∫ z, (g z ω - ∫ u, g z u ∂ν) ∂χ)
      = (∫ z, (F z ω - g z ω) ∂χ) - ∫ z, (∫ ω', (F z ω' - g z ω') ∂ν) ∂χ := by
    filter_upwards [hF.prod_left_ae, hg.prod_left_ae, hGint.prod_left_ae] with ω h1 h2 h3
    have h1' : Integrable (fun z => F z ω - ∫ u, F z u ∂ν) χ := h1
    have h2' : Integrable (fun z => g z ω - ∫ u, g z u ∂ν) χ := h2
    have h3' : Integrable (fun z => F z ω - g z ω) χ := h3
    rw [← integral_sub h1' h2',
      integral_congr_ae (hid.mono fun z hz => hz ω), integral_sub h3' hmInt]
  have hPM := centerVar ν (fun ω => ∫ z, (F z ω - g z ω) ∂χ)
    (∫ z, (∫ ω, (F z ω - g z ω) ∂ν) ∂χ) hPint hP2 hM
  have hae : (fun ω => ((∫ z, (F z ω - g z ω) ∂χ)
        - ∫ z, (∫ ω', (F z ω' - g z ω') ∂ν) ∂χ) ^ 2)
      =ᵐ[ν] (fun ω => ((∫ z, (F z ω - ∫ u, F z u ∂ν) ∂χ)
        - ∫ z, (g z ω - ∫ u, g z u ∂ν) ∂χ) ^ 2) := by
    filter_upwards [hH] with ω hω
    simp only [hω]
  refine ⟨hPM.1.congr hae, ?_⟩
  calc (∫ ω, ((∫ z, (F z ω - ∫ u, F z u ∂ν) ∂χ)
        - ∫ z, (g z ω - ∫ u, g z u ∂ν) ∂χ) ^ 2 ∂ν)
      = ∫ ω, ((∫ z, (F z ω - g z ω) ∂χ)
        - ∫ z, (∫ ω', (F z ω' - g z ω') ∂ν) ∂χ) ^ 2 ∂ν := integral_congr_ae hae.symm
    _ ≤ ∫ ω, (∫ z, (F z ω - g z ω) ∂χ) ^ 2 ∂ν := hPM.2
    _ ≤ ∫ ω, χ.real univ * (∫ z, (F z ω - g z ω) ^ 2 ∂χ) ∂ν :=
        integral_mono_ae hP2 (hQint.const_mul _) hCS
    _ = χ.real univ * ∫ ω, (∫ z, (F z ω - g z ω) ^ 2 ∂χ) ∂ν := integral_const_mul _ _
    _ = χ.real univ * ∫ z, (∫ ω, (F z ω - g z ω) ^ 2 ∂ν) ∂χ := by rw [hswap]

public theorem Centering : SKSharp.Long.CenteringStatement := by
  dsimp only [SKSharp.Long.CenteringStatement, SKSharp.Long.Local]
  intro D i t _ χ hχ L f _ hC hS hGm hG2
  have : IsFiniteMeasure χ := hχ.finite
  obtain ⟨-, hCi, -⟩ := hC
  obtain ⟨-, hSi, -⟩ := hS
  exact centerCore χ (Path.law D)
    (fun z ω => f z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω))
    (fun z ω => f z (Thermal.planted D z.2 ω) (Thermal.planted D z.1 ω))
    hCi hSi hGm hG2

end SKSharp.Long.Proofs
