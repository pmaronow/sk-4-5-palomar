module
public import SX.Lower.Statements.Mixed
public import EnergyExteriorPrediction

namespace SKSharp.Lower.Proofs

open MeasureTheory

private theorem mixPoint_integrable_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H V : Ω → ℝ} (hH : MemLp H 2 μ) (hV : MemLp V 2 μ) :
    Integrable (fun ω => H ω * V ω) μ := by
  have hg : Integrable (fun ω => H ω ^ 2 + V ω ^ 2) μ :=
    hH.integrable_sq.add hV.integrable_sq
  refine Integrable.mono' hg (hH.aestronglyMeasurable.mul hV.aestronglyMeasurable)
    (ae_of_all μ fun ω => ?_)
  show ‖H ω * V ω‖ ≤ H ω ^ 2 + V ω ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|H ω| - |V ω|), sq_abs (H ω), sq_abs (V ω),
    sq_nonneg (|H ω|), sq_nonneg (|V ω|)]

private theorem mixPoint_abs_integral_prod_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H V : Ω → ℝ} (hH : MemLp H 2 μ) (hV : MemLp V 2 μ) :
    |∫ ω, H ω * V ω ∂μ| ≤ (∫ ω, H ω ^ 2 ∂μ) + ∫ ω, V ω ^ 2 ∂μ := by
  have hint : Integrable (fun ω => H ω * V ω) μ := mixPoint_integrable_prod hH hV
  have hsum : Integrable (fun ω => H ω ^ 2 + V ω ^ 2) μ :=
    hH.integrable_sq.add hV.integrable_sq
  have h1 := norm_integral_le_integral_norm (μ := μ) (fun ω => H ω * V ω)
  have h2 : ∫ ω, ‖H ω * V ω‖ ∂μ ≤ ∫ ω, (H ω ^ 2 + V ω ^ 2) ∂μ := by
    refine integral_mono hint.norm hsum fun ω => ?_
    show ‖H ω * V ω‖ ≤ H ω ^ 2 + V ω ^ 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|H ω| - |V ω|), sq_abs (H ω), sq_abs (V ω),
      sq_nonneg (|H ω|), sq_nonneg (|V ω|)]
  have h3 : ∫ ω, (H ω ^ 2 + V ω ^ 2) ∂μ = (∫ ω, H ω ^ 2 ∂μ) + ∫ ω, V ω ^ 2 ∂μ :=
    integral_add hH.integrable_sq hV.integrable_sq
  rw [Real.norm_eq_abs] at h1
  linarith

private theorem mixPoint_diff_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H W Y : Ω → ℝ} (hH : MemLp H 2 μ) (hW : MemLp W 2 μ) (hY : MemLp Y 2 μ) :
    |(∫ ω, H ω * W ω ∂μ) - ∫ ω, H ω * Y ω ∂μ| ≤
      (∫ ω, H ω ^ 2 ∂μ) + ∫ ω, (W ω - Y ω) ^ 2 ∂μ := by
  have hV : MemLp (fun ω => W ω - Y ω) 2 μ := hW.sub hY
  have hsplit : (fun ω => H ω * (W ω - Y ω)) = fun ω => H ω * W ω - H ω * Y ω := by
    funext ω
    ring
  have e : (∫ ω, H ω * W ω ∂μ) - ∫ ω, H ω * Y ω ∂μ = ∫ ω, H ω * (W ω - Y ω) ∂μ := by
    rw [hsplit, integral_sub (mixPoint_integrable_prod hH hW)
      (mixPoint_integrable_prod hH hY)]
  rw [e]
  exact mixPoint_abs_integral_prod_le hH hV

public theorem MixedPoint : SKSharp.Low.MixedPointStatement := by
  intro P g X hB hR hSq hE hEq hL s B C σ F
  dsimp only
  obtain ⟨hHm, hWm, hch⟩ := (hR s B C σ).2 F
  have hA : (∫ ω, (F.H ω) ^ 2 ∂F.μ) = B.A := hSq s B C σ F
  have hpos : 0 < P.J.a := P.J.start
  have ha : P.J.a ≤ (B.p : ℝ) := (hB.marks s B.hs B.e B.x B.hx).1
  have hN : 2 ≤ X.D.N := by
    rw [X.hN]
    exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  refine ⟨fun hzp => ?_, fun hL' => ?_⟩
  · rw [hch]
    rcases lt_or_eq_of_le hzp with hlt | heq
    · obtain ⟨Y, hYm, hY0, hYK⟩ := hE s B C σ F hlt
      have hd := mixPoint_diff_le hHm hWm hYm
      rw [hY0, sub_zero, hA] at hd
      by_cases hsmall : ((B.z (C.tree σ) : ℝ)) < P.J.a / 2
      · simp only [hsmall, ↓reduceIte]
        have hK := hB.earlier _ _ hsmall ha
        linarith [hYK.trans hK]
      · simp only [hsmall, ↓reduceIte]
        have hK := SKSharp.Energy.retainedExterior_prediction_sq X.D hN hρ hlt.le
        linarith [hYK.trans hK]
    · have hsmall : ¬ ((B.z (C.tree σ) : ℝ) < P.J.a / 2) := by
        rw [heq]
        intro h
        linarith
      obtain ⟨Y, hYm, hY0, hYK⟩ := hEq s B C σ F heq
      have hd := mixPoint_diff_le hHm hWm hYm
      rw [hY0, sub_zero, hA] at hd
      simp only [hsmall, ↓reduceIte]
      rw [heq]
      linarith [hYK]
  · obtain ⟨hCm, hCb⟩ := hL s B C σ F hL'
    have hlt' : (B.p : ℝ) < (B.z (C.tree σ) : ℝ) := by
      exact_mod_cast hL'.1
    have hsmall : ¬ ((B.z (C.tree σ) : ℝ) < P.J.a / 2) := by
      intro h
      linarith
    simp only [hsmall, ↓reduceIte]
    rw [hch]
    unfold SKSharp.Low.MixFocus.bridge
    have hd := mixPoint_diff_le hHm hWm hCm
    rw [hA] at hd
    linarith

end SKSharp.Lower.Proofs
