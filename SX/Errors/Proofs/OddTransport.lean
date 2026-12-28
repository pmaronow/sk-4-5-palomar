module
public import SX.Errors.Statements.Scalar
public import UQScalarOddBound

namespace SKSharp.Errors.Proofs

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Scalar SKSharp.Thermal CompactShape CompactTree

private theorem abs_transition_le (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    {F H : ℝ → ℝ} (hM : Measurable H) {B : ℝ} (hB : ∀ y, ‖H y‖ ≤ B)
    (hF : ∀ y, |F y| ≤ H y) (x : ℝ) :
    |compactTransition β μ a b F x| ≤ compactTransition β μ a b H x := by
  unfold compactTransition scalarTransitionExpectation
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (compactTransition_integrable β μ a b hM hB x) (.of_forall fun _ => hF _))

private theorem errFieldCap_measurable (β : ℝ) (n : ℕ) : Measurable (errFieldCap β n) := by
  unfold errFieldCap
  fun_prop

private theorem errFieldCap_norm_le (β : ℝ) (n : ℕ) (y : ℝ) : ‖errFieldCap β n y‖ ≤ 1 := by
  unfold errFieldCap
  have h0 : 0 ≤ min 1 ((scalarTreeSlopeCap β n)^2 * y^2) :=
    le_min zero_le_one (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact min_le_left _ _

private theorem abs_mul_le_errFieldCap (β : ℝ) (n : ℕ) (y u v : ℝ)
    (hu : |u| ≤ scalarTreeSlopeCap β n * |y|) (hv : |v| ≤ scalarTreeSlopeCap β n * |y|)
    (hu1 : |u| ≤ 1) (hv1 : |v| ≤ 1) : |u * v| ≤ errFieldCap β n y := by
  have hL := scalarTreeSlopeCap_nonneg β n
  unfold errFieldCap
  rw [abs_mul]
  refine le_min ?_ ?_
  · calc |u| * |v| ≤ 1 * 1 := mul_le_mul hu1 hv1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · calc |u| * |v| ≤ (scalarTreeSlopeCap β n * |y|) * (scalarTreeSlopeCap β n * |y|) :=
          mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
      _ = (scalarTreeSlopeCap β n)^2 * y^2 := by rw [← sq_abs y]; ring

private theorem maskedScalarTree_fork2 (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) {X : Type} (keep : X → Bool) (U V : CompactTree X) (y : ℝ) :
    maskedScalarTree β μ q keep (fork₂ q U V) y =
      maskedScalarTree β μ q keep U y * maskedScalarTree β μ q keep V y := by
  unfold maskedScalarTree fork₂
  simp only [selectTreeMarks, selectForestMarks]
  rw [scalarTreeValue_fork_on_level β hβ μ q]
  simp only [scalarForestValue, mul_one]

public theorem OddTransport : SKSharp.ErrOddTransportStatement := by
  intro β hβ μ X S hS q hCut n U V keep hU hV
  have hG : Measurable (errFieldCap β n) := errFieldCap_measurable β n
  have hB : ∀ y, ‖errFieldCap β n y‖ ≤ 1 := errFieldCap_norm_le β n
  have hF : ∀ y, |maskedScalarTree β μ q keep (fork₂ q U V) y| ≤ errFieldCap β n y := by
    intro y
    rw [maskedScalarTree_fork2 β hβ μ q keep U V y]
    exact abs_mul_le_errFieldCap β n y _ _ (hU y) (hV y)
      ((Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarTree_le_one β μ q keep U y))
      ((Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarTree_le_one β μ q keep V y))
  have hT : ∀ c cs, fork₂ q U V = CompactTree.fork c cs → q ≤ c := by
    intro c cs h
    exact le_of_eq (CompactTree.fork.inj h).1
  have e : maskedScalarTree β μ (S.cut 0) keep (fork₂ q U V) =
      compactTransition β μ (S.cut 0) q (maskedScalarTree β μ q keep (fork₂ q U V)) :=
    (funext (maskedScalarTree_compactTransition β hβ μ (S.cut 0) q hCut keep (fork₂ q U V) hT)).symm
  have hE : ∀ w, |compactTransition β μ (S.cut 0) q (maskedScalarTree β μ q keep (fork₂ q U V)) w|
      ≤ compactTransition β μ (S.cut 0) q (errFieldCap β n) w :=
    fun w => abs_transition_le β μ (S.cut 0) q hG hB hF w
  unfold scalarSelected
  rw [scalarSpineLift_plug β μ keep 0 S hS (fork₂ q U V) 0, e]
  have h := SKSharp.UpperFlank.scalarSpineLift_abs_dom β hβ μ keep 0 S hS
    (measurable_compactTransition β hβ μ (S.cut 0) q hG)
    (compactTransition_bound β μ (S.cut 0) q hB) hE 0
  rw [← compactTransition_semigroup β hβ μ 0 (S.cut 0) q (scalarSpineOrdered_le_cut 0 S hS) hCut
    hG hB] at h
  exact h

end SKSharp.Errors.Proofs
