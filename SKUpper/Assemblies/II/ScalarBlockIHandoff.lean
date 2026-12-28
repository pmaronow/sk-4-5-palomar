module
public import SKUpper.Statements.I.QuantileTangent
public import SKUpper.Statements.I.ScalarReferenceComparison
public import SKUpper.Statements.II.ScalarTransportUpper
public import SKUpper.Statements.II.CommonRootWidthParts

@[expose] public section
namespace SKUpper

theorem scalarTransportUpper_of_deps :
    QuantileTangentStatement → ScalarTransportUpperStatement :=
  fun h => h.2.2.1

theorem commonRootWidthReference_of_deps :
    ScalarReferenceComparisonStatement → CommonRootWidthReferenceStatement := by
  intro h β hβ
  obtain ⟨C, hC, hcomp⟩ := h.2 β hβ
  refine ⟨max 1 C, le_max_left 1 C, ?_⟩
  intro μ p hp
  obtain ⟨hupper, hlower⟩ := (hcomp μ).2.1 p hp
  have hpWidth : 0 ≤ p + rootWidthTerm β μ :=
    nonneg_of_mul_nonneg_right ((Paper.parisiCDF_nonneg μ p).trans hupper) hC
  have hCDFWidth : 0 ≤ Paper.parisiCDF μ p + rootWidthTerm β μ :=
    nonneg_of_mul_nonneg_right (hp.1.trans hlower) hC
  exact ⟨hupper.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hpWidth),
    hlower.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hCDFWidth)⟩

end SKUpper
