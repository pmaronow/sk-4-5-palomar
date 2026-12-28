module
public import SKUpper.Statements.Infrastructure.RetimedCylinderDisintegration
public import SKUpper.Statements.Infrastructure.RetainedSegmentConcatenation
public import Mathlib.MeasureTheory.Measure.WithDensity

public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

private theorem map_weighted_path_eq_bind
    {W₁ W₂ A B : Type*} [MeasurableSpace W₁] [MeasurableSpace W₂]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure W₁) (ν : Measure W₂) [SFinite ν]
    (single : W₁ → A) (glued : W₁ × W₂ → A) (observe : A → B)
    (d : A → ℝ≥0∞) (d₁ : W₁ → ℝ≥0∞) (d₂ : W₁ × W₂ → ℝ≥0∞)
    (hsingle : Measurable single) (hglued : Measurable glued) (hobserve : Measurable observe)
    (hd : Measurable d) (hd₁ : Measurable d₁) (hd₂ : Measurable d₂)
    (hlaw : μ.map single = (μ.prod ν).map glued)
    (hweight : ∀ z, d (glued z) = d₁ z.1 * d₂ z) :
    (μ.withDensity (d ∘ single)).map (observe ∘ single) =
      (μ.withDensity d₁).bind (fun u =>
        (ν.withDensity (fun v => d₂ (u, v))).map (fun v => observe (glued (u, v)))) := by
  let K := fun u =>
    (ν.withDensity (fun v => d₂ (u, v))).map (fun v => observe (glued (u, v)))
  have hK_eval (s : Set B) (hs : MeasurableSet s) (u : W₁) :
      K u s = ∫⁻ v, ((observe ∘ glued) ⁻¹' s).indicator d₂ (u, v) ∂ν := by
    have hread : Measurable (fun v => observe (glued (u, v))) :=
      (hobserve.comp hglued).comp (measurable_const.prodMk measurable_id)
    dsimp only [K]
    rw [Measure.map_apply hread hs, withDensity_apply _ (hread hs),
      ← lintegral_indicator (hread hs)]
    rfl
  have hK : Measurable K := Measure.measurable_of_measurable_coe K fun s hs => by
    simp_rw [hK_eval s hs]
    exact (hd₂.indicator ((hobserve.comp hglued) hs)).lintegral_prod_right'
  apply Measure.ext
  intro s hs
  let T := observe ⁻¹' s
  let F := T.indicator d
  let G := (glued ⁻¹' T).indicator d₂
  have hT : MeasurableSet T := hobserve hs
  have hF : Measurable F := hd.indicator hT
  have hG : Measurable G := hd₂.indicator (hglued hT)
  calc
    _ = ∫⁻ u, F (single u) ∂μ := by
      rw [Measure.map_apply (hobserve.comp hsingle) hs,
        withDensity_apply _ ((hobserve.comp hsingle) hs),
        ← lintegral_indicator ((hobserve.comp hsingle) hs)]
      rfl
    _ = ∫⁻ a, F a ∂μ.map single := (lintegral_map hF hsingle).symm
    _ = ∫⁻ z, F (glued z) ∂μ.prod ν := by rw [hlaw, lintegral_map hF hglued]
    _ = ∫⁻ z, d₁ z.1 * G z ∂μ.prod ν := by
      apply lintegral_congr
      intro z
      by_cases hz : glued z ∈ T
      · simp [F, G, hz, hweight]
      · simp [F, G, hz]
    _ = ∫⁻ u, ∫⁻ v, d₁ u * G (u, v) ∂ν ∂μ :=
      lintegral_prod _ ((hd₁.comp measurable_fst).mul hG).aemeasurable
    _ = ∫⁻ u, d₁ u * K u s ∂μ := by
      apply lintegral_congr
      intro u
      have hsection : Measurable (fun v : W₂ => G (u, v)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hsection, hK_eval s hs]
      rfl
    _ = ∫⁻ u, K u s ∂μ.withDensity d₁ :=
      (lintegral_withDensity_eq_lintegral_mul μ hd₁ ((Measure.measurable_coe hs).comp hK)).symm
    _ = _ := (Measure.bind_apply hs hK.aemeasurable).symm

theorem rowPathComposition_of_deps :
    RetimedCylinderDisintegrationStatement →
      RetainedSegmentConcatenationStatement → RowPathCompositionStatement := by
  intro hWiener hStieltjes m R hR g a b c x hab hbc
  refine ⟨continuous_observedSegment R hR a c x, ?_⟩
  intro k mark
  let W := VectorBrownianSample m
  let single := observedRowPath R hR a c x
  let glued := gluedRowPath R hR a b c hab hbc x
  let observe := fun (X : RetainedRowPath m) (i : Fin k) => X (mark i)
  let enter := fun uv : W × W => edgeField R a x uv.1 b
  let d := retainedPathDensity R g a c
  let d₁ := fun u => retainedPathDensity R g a b (observedRowPath R hR a b x u)
  let d₂ := fun (uv : W × W) =>
    retainedPathDensity R g b c (observedRowPath R hR b c (enter uv) uv.2)
  have hobserve : Measurable observe := measurable_retainedRowPathMarks mark
  have hEnter : Measurable enter := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add ((Paper.measurable_canonicalBrownian _).comp
      ((measurable_pi_apply i).comp measurable_fst))
  obtain ⟨hData, hFactor⟩ := hStieltjes m R hR g
  have hd₁ : Measurable d₁ := (hData a b).comp (measurable_observedRowPath R hR a b x)
  have hd₂ : Measurable d₂ := (hData b c).comp
    ((measurable_observedRowPath_param R hR b c).comp (hEnter.prodMk measurable_snd))
  have hExact : ∀ uv, d (glued uv) = d₁ uv.1 * d₂ uv := fun uv =>
    hFactor a b c x hab hbc uv.1 uv.2
  have hTransfer := map_weighted_path_eq_bind (vectorBrownianMeasure m) (vectorBrownianMeasure m)
    single glued observe d d₁ d₂ (measurable_observedRowPath R hR a c x)
    (measurable_gluedRowPath R hR a b c hab hbc x) hobserve (hData a c) hd₁ hd₂
    (hWiener m R hR a b c hab hbc x) hExact
  rw [freshEdge_eq_retainedPathDensity R hR g a c x (hab.trans hbc),
    freshEdge_eq_retainedPathDensity R hR g a b x hab]
  simp_rw [fun y => freshEdge_eq_retainedPathDensity R hR g b c y hbc]
  exact hTransfer

end SKUpper
