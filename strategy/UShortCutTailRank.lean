module
public import UShortCutTail
public import UShortCutPartition

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

theorem cut_last_rank_price {T : Type} [MeasurableSpace T] {R B K L : ℝ} (hR : 0 < R)
    (hK : 0 ≤ K) (hL : 0 ≤ L) {t x : T → ℝ} (ht : Measurable t) (hx : Measurable x)
    (J : ℕ) (χ : Measure T) (ν : Measure ℝ) [IsFiniteMeasure χ] [IsFiniteMeasure ν]
    (hχ : χ.map t ≤ ENNReal.ofReal K • volume) (hν : ν ≤ ENNReal.ofReal L • volume)
    (hGood : ∀ᵐ z ∂χ, z ∈ cutScope R B t x)
    {C D₀ V : ℝ} (hC : 0 ≤ C) {f : T×ℝ → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y) (hgB : ∀ y, g y ≤ V)
    (hBg : ∀ z, |f z| ≤ C*g z.2) (hD₀ : (∫ y,g y^2 ∂ν) ≤ D₀) :
    |∫ z in cutLast R t x J, f z ∂χ.prod ν| ≤
      C*Real.sqrt (L*cutMesh (2*R) J*χ.real univ)*Real.sqrt ((2*K*R)*D₀) := by
  let S := cutLast R t x J
  have hS : MeasurableSet S := cutLast_measurable R ht hx J
  have hVert : ∀ᵐ z ∂χ, ν.real ((fun y => (z,y)) ⁻¹' S) ≤ L*cutMesh (2*R) J := by
    filter_upwards [hGood] with z hz
    let a := cutPoint (cutAnchor R (t z)) (2*R) J (x z)
    change ν.real (Ico a (x z)) ≤ _
    have hBound := hν (Ico a (x z))
    rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ico,← ENNReal.ofReal_mul hL] at hBound
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL (cutMesh_pos (show 0 < 2*R by positivity) J).le) ?_
    exact hBound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (cut_last_vertical hR hz.1 hz.2.2 J) hL))
  have hHor (y : ℝ) : χ.real ((fun z => (z,y)) ⁻¹' S) ≤ 2*K*R := by
    let I := Ioc (y-R) (y+R)
    have hInc : ((fun z => (z,y)) ⁻¹' S) ≤ᵐ[χ] t ⁻¹' I := by
      filter_upwards [hGood] with z hz hz'
      exact cut_last_horizontal hR hz.1 hz.2.2 hz'
    have h := (measure_mono_ae hInc).trans ((Measure.map_apply ht measurableSet_Ioc).ge.trans (hχ I))
    rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ioc,← ENNReal.ofReal_mul hK] at h
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans_eq (congrArg ENNReal.ofReal (by ring)))
  refine (cut_tail_square χ ν hS hC hVert (.of_forall hHor) hf hg hg₀ hgB hBg).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD₀ (by positivity))) (by positivity)

end
end SKSharp.UpperFlank
