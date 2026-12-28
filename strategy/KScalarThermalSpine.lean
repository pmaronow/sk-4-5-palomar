module
public import KScalarSelectedTree
public import KScalarEarlierPrice
public import ShortThermalCoefficients

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup
open SKSharp.Thermal

namespace SKSharp.Scalar
noncomputable section

private theorem scalarMagnetizationPower_measurable (β : ℝ) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (k : ℕ) : Measurable (fun x => scalarMagnetization β μ q x^k) :=
  (((continuous_scalarMagnetization β μ).comp (continuous_const.prodMk continuous_id)).pow k).measurable

private theorem scalarMagnetizationPower_bound (β : ℝ) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (k : ℕ) (x : ℝ) : ‖scalarMagnetization β μ q x^k‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (scalarMagnetization_bound β μ q x)

private theorem scalarSpineTransition_measurable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) {F : ℝ → ℝ} (hF : Measurable F) : Measurable (compactTransition β μ a b F) :=
  measurable_scalarTransitionExpectation β hβ μ a (max a b) (le_max_left _ _) F hF

def scalarSpineValue (β : ℝ) (μ : Paper.ParisiMeasure) (p q u : Paper.Overlap)
    (i j k : ℕ) : ℝ :=
  compactTransition β μ 0 p (fun v => scalarMagnetization β μ p v^i *
    compactTransition β μ p q (fun x => scalarMagnetization β μ q x^j *
      compactTransition β μ q u (fun y => scalarMagnetization β μ u y^k) x) v) 0

set_option maxHeartbeats 900000 in

theorem scalarSpineValue_eq_path (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) (i j k : ℕ) :
    scalarSpineValue β μ p q u i j k =
      ∫ ω, (scalarPathMagnetization β μ p ω)^i *
        (scalarPathMagnetization β μ q ω)^j * (scalarPathMagnetization β μ u ω)^k ∂canonicalBrownianMeasure := by
  let F (y : ℝ) := scalarMagnetization β μ u y^k
  let G (x : ℝ) := scalarMagnetization β μ q x^j*compactTransition β μ q u F x
  let H (v : ℝ) := scalarMagnetization β μ p v^i*compactTransition β μ p q G v
  have hF : Measurable F := scalarMagnetizationPower_measurable β μ u k
  have hFb (y : ℝ) : ‖F y‖ ≤ 1 := scalarMagnetizationPower_bound β μ u k y
  have hG : Measurable G := (scalarMagnetizationPower_measurable β μ q j).mul
    (scalarSpineTransition_measurable β hβ μ q u hF)
  have hGb (x : ℝ) : ‖G x‖ ≤ 1 := by
    rw [show G x = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (compactTransition_bound β μ q u hFb x)).trans
      (scalarMagnetizationPower_bound β μ q j x)
  have hH : Measurable H := (scalarMagnetizationPower_measurable β μ p i).mul
    (scalarSpineTransition_measurable β hβ μ p q hG)
  have hHb (v : ℝ) : ‖H v‖ ≤ 1 := by
    rw [show H v = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (compactTransition_bound β μ p q hGb v)).trans
      (scalarMagnetizationPower_bound β μ p i v)
  let A (ω : Paper.BrownianSample) := (scalarPathMagnetization β μ p ω)^i
  let B (ω : Paper.BrownianSample) := (scalarPathMagnetization β μ q ω)^j
  have hA : Measurable[canonicalBrownianFiltration (p:ℝ).toNNReal] A :=
    (scalarPathMagnetization_adapted β hβ μ p).pow_const i
  have hB : Measurable[canonicalBrownianFiltration (q:ℝ).toNNReal] B :=
    (scalarPathMagnetization_adapted β hβ μ q).pow_const j
  have hAb (ω : Paper.BrownianSample) : ‖A ω‖ ≤ 1 := scalarMagnetizationPower_bound β μ p i _
  have hBb (ω : Paper.BrownianSample) : ‖B ω‖ ≤ 1 := scalarMagnetizationPower_bound β μ q j _
  have hAB : Measurable[canonicalBrownianFiltration (q:ℝ).toNNReal] (fun ω => A ω*B ω) :=
    (hA.mono (canonicalBrownianFiltration.mono (Real.toNNReal_mono hpq)) le_rfl).mul hB
  have hABb (ω : Paper.BrownianSample) : ‖A ω*B ω‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hBb ω)).trans (hAb ω)
  change compactTransition β μ 0 p H 0 = _
  rw [scalarTransition_root_expectation β hβ μ p hH hHb]
  simp_rw [←scalarField_eq_optimalStateReal β hβ μ p]
  have h₁ := scalarTransition_weighted_expectation β 0 hβ μ p q hpq G hG 1 hGb A hA 1 hAb
  have h₂ := scalarTransition_weighted_expectation β 0 hβ μ q u hqu F hF 1 hFb (fun ω => A ω*B ω) hAB 1 hABb
  have h₁' : (∫ ω, A ω*G (scalarField β μ q ω) ∂canonicalBrownianMeasure) =
      ∫ ω, H (scalarField β μ p ω) ∂canonicalBrownianMeasure := by
    refine h₁.trans (integral_congr_ae (.of_forall fun ω => ?_))
    change A ω*scalarTransitionExpectation β μ p q hpq G (scalarField β μ p ω) =
      A ω*compactTransition β μ p q G (scalarField β μ p ω)
    exact congrArg (A ω * ·) (compactTransition_of_le β μ hpq G _).symm
  have h₂' : (∫ ω, A ω*B ω*F (scalarField β μ u ω) ∂canonicalBrownianMeasure) =
      ∫ ω, A ω*B ω*compactTransition β μ q u F (scalarField β μ q ω) ∂canonicalBrownianMeasure := by
    refine h₂.trans (integral_congr_ae (.of_forall fun ω => ?_))
    exact congrArg ((A ω*B ω) * ·) (compactTransition_of_le β μ hqu F _).symm
  rw [←h₁']
  have he (ω : Paper.BrownianSample) : A ω*G (scalarField β μ q ω) =
      (A ω*B ω)*compactTransition β μ q u F (scalarField β μ q ω) := by
    unfold G B scalarPathMagnetization scalarMagnetization
    ring
  simp_rw [he]
  exact h₂'.symm

theorem integrable_scalarPathPowers (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p q u : Paper.Overlap) (i j k : ℕ) :
    Integrable (fun ω => (scalarPathMagnetization β μ p ω)^i*
      (scalarPathMagnetization β μ q ω)^j*(scalarPathMagnetization β μ u ω)^k) canonicalBrownianMeasure := by
  have hm (r : Paper.Overlap) : Measurable (scalarPathMagnetization β μ r) :=
    (scalarPathMagnetization_adapted β hβ μ r).mono (canonicalBrownianFiltration.le _) le_rfl
  have hb (r : Paper.Overlap) (k : ℕ) (ω : Paper.BrownianSample) :
      ‖(scalarPathMagnetization β μ r ω)^k‖ ≤ 1 := scalarMagnetizationPower_bound β μ r k _
  refine (integrable_const (1:ℝ)).mono' (((hm p).pow_const i).mul ((hm q).pow_const j) |>.mul
    ((hm u).pow_const k)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [norm_mul,norm_mul]
  exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hb u k ω)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hb q j ω))).trans (hb p i ω)

theorem scalarPathPowers_merge_last_sign (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p q u : Paper.Overlap) (hpq : p ≤ q) (hqu : q ≤ u) (i j : ℕ) :
    (∫ ω, (scalarPathMagnetization β μ p ω)^i * (scalarPathMagnetization β μ q ω)^j *
      scalarPathMagnetization β μ u ω ∂canonicalBrownianMeasure) =
      ∫ ω, (scalarPathMagnetization β μ p ω)^i * (scalarPathMagnetization β μ q ω)^(j+1)
      ∂canonicalBrownianMeasure := by
  have hp := scalarSpineValue_eq_path β hβ μ p q u hpq hqu i j 1
  have hq := scalarSpineValue_eq_path β hβ μ p q q hpq le_rfl i (j+1) 0
  simp only [pow_one] at hp
  simp only [pow_zero,mul_one] at hq
  rw [←hp,←hq]
  unfold scalarSpineValue
  simp only [pow_zero,compactTransition_const,mul_one,pow_succ,one_mul,
    compactTransition_magnetization β hβ μ q u hqu]

end
end SKSharp.Scalar
