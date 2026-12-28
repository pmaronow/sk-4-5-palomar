module
public import SKUpper.Statements.II.CommonRootWidth

@[expose] public section
noncomputable section

namespace SKUpper

theorem commonRootWidth_of_deps :
    CommonRootWidthReferenceStatement → CommonRootWidthScalesStatement →
    CommonRootWidthMeanSupportStatement → CommonRootWidthStatement := by
  intro href hscales hmean β hβ
  obtain ⟨Ccmp, hCcmp, hreference⟩ := href β hβ
  obtain ⟨CΔ, Cscale, k, Cbudget, hCΔ, hCscale, hk, hCbudget, N₀, hwidth⟩ := hscales β hβ
  refine ⟨CΔ, Ccmp, Cscale, k, Cbudget, hCΔ, hCcmp, hCscale, hk, hCbudget, N₀, ?_⟩
  intro D K hD tag htag
  obtain ⟨hmin, hphysical, himage, heligible, hmiddle, hfourth⟩ := hwidth D K hD tag htag
  have enlarge {μ : Paper.ParisiMeasure} {Δ : ℝ} (h : rootWidthTerm β μ ≤ Δ) :
      RightCDFComparisonOn (Paper.parisiCDF μ) Δ Ccmp := by
    intro p hp
    obtain ⟨hl, hr⟩ := hreference μ p hp
    exact ⟨hl.trans (mul_le_mul_of_nonneg_left (show p + rootWidthTerm β μ ≤ p + Δ by linarith) (by linarith)),
      hr.trans (mul_le_mul_of_nonneg_left (show Paper.parisiCDF μ p + rootWidthTerm β μ ≤ Paper.parisiCDF μ p + Δ by linarith) (by linarith))⟩
  refine ⟨hmin, ⟨enlarge hphysical, enlarge himage, ?_⟩, heligible, hmiddle, hfourth⟩
  intro q hq
  have hlevel := (enlarge hphysical (q : ℝ) q.property).2
  calc
    expectedSelfOverlap D q ≤ 4 * (q : ℝ) := hmean D K tag htag q hq
    _ ≤ _ := by simpa only [cdf, mul_assoc] using mul_le_mul_of_nonneg_left hlevel (by norm_num : (0 : ℝ) ≤ 4)

end SKUpper
