module
public import Mathlib
public import FRSB.PolynomialMomentIdentity
public import HexagonPaper.CurrentScalarBasics

@[expose] public section

open MeasureTheory Set FRSB
namespace SKSharp.Scalar
noncomputable section

variable {β d : ℝ}

private theorem fieldBound (hβ : 0 < β) (f : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ t ∈ Icc (0:ℝ) 1, ∀ ω, ‖momentPolynomialValue (Real.sqrt d) μ f t ω‖ ≤ K := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖,norm_nonneg _,?_⟩
    intros
    simp [momentPolynomialValue]
  | add p q hp hq =>
    obtain ⟨A,ha,hp⟩ := hp
    obtain ⟨B,hb,hq⟩ := hq
    refine ⟨A+B,add_nonneg ha hb,fun d hd μ t ht ω => ?_⟩
    unfold momentPolynomialValue
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hp d hd μ t ht ω) (hq d hd μ t ht ω))
  | mul_X p n hp =>
    obtain ⟨A,ha,hp⟩ := hp
    obtain ⟨B,hb,hj⟩ := HexagonPaper.currentScalarPositiveSpatialJetBound β hβ (n+1) (by omega)
    refine ⟨A*B,by positivity,fun d hd μ t ht ω => ?_⟩
    unfold momentPolynomialValue
    rw [map_mul, MvPolynomial.eval_X, norm_mul]
    refine mul_le_mul (hp d hd μ t ht ω) ?_ (norm_nonneg _) ha
    unfold jetProcess
    rw [parisiSpatialJet_eq_iteratedDeriv _ _ _ _ _ ht]
    exact hj d hd μ t _ ht

theorem momentBound (hβ : 0 < β) (f : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ t ∈ Icc (0:ℝ) 1, |moment (Real.sqrt d) μ f t| ≤ K := by
  obtain ⟨K,hk,h⟩ := fieldBound hβ f
  refine ⟨K,hk,fun d hd μ t ht => ?_⟩
  simpa only [moment, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := Paper.canonicalBrownianMeasure)
      (f := momentPolynomialValue (Real.sqrt d) μ f t) (C := K)
      (.of_forall (h d hd μ t ht))

def slope (d : ℝ) (μ : Paper.ParisiMeasure) (f : MomentPolynomial) (t : ℝ) :=
  d * (moment (Real.sqrt d) μ (momentDrift0 f) t +
       Paper.parisiCDF μ t * moment (Real.sqrt d) μ (momentDrift1 f) t)

private theorem source (hd : 0 < d) (μ : Paper.ParisiMeasure) (f : MomentPolynomial)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    polynomialMomentSource (Real.sqrt d) (Real.sqrt_pos.mpr hd).ne' μ μ f t =
      slope d μ f t := by
  rw [polynomialMomentSource_self_physical _ _ _ _ ht, Real.sq_sqrt hd.le]
  rfl

theorem momentLip (hβ : 0 < β) (f : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |moment (Real.sqrt d) μ f t - moment (Real.sqrt d) μ f s| ≤ K * |t-s| := by
  obtain ⟨P,hp,hP⟩ := momentBound hβ (momentDrift0 f)
  obtain ⟨Q,hq,hQ⟩ := momentBound hβ (momentDrift1 f)
  refine ⟨β^2*(P+Q),by positivity,fun d hd μ s hs t ht => ?_⟩
  have hd0 := lt_of_lt_of_le (by positivity : 0 < β^2/2) hd.1
  rw [moment_interval_integral _ (Real.sqrt_pos.mpr hd0).ne' μ f hs ht, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have hu' := uIcc_subset_Icc hs ht ⟨hu.1.le,hu.2⟩
  rw [source hd0 μ f hu',slope,Real.norm_eq_abs,abs_mul,abs_of_pos hd0]
  refine mul_le_mul hd.2 ((abs_add_le _ _).trans (add_le_add (hP d hd μ u hu') ?_))
    (abs_nonneg _) (sq_nonneg _)
  rw [abs_mul,abs_of_nonneg (Paper.parisiCDF_nonneg μ u)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one μ u)).trans (hQ d hd μ u hu')

theorem momentAffine (hβ : 0 < β) (f : MomentPolynomial) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ l L : ℝ, Icc l (l+L) ⊆ Icc (0:ℝ) 1 →
        Paper.parisiCDF μ (l+L) - Paper.parisiCDF μ l ≤ B*L →
        ∀ t ∈ Icc l (l+L), |moment (Real.sqrt d) μ f t - moment (Real.sqrt d) μ f l -
          slope d μ f l * (t-l)| ≤ K * L^2 := by
  obtain ⟨P,hp,hP⟩ := momentLip hβ (momentDrift0 f)
  obtain ⟨Q,hq,hQ⟩ := momentLip hβ (momentDrift1 f)
  obtain ⟨A,ha,hA⟩ := momentBound hβ (momentDrift1 f)
  let K := β^2*(P+Q+B*A)
  refine ⟨K,by unfold K; positivity,fun d hd μ l L hi hc t ht => ?_⟩
  have hl := hi (left_mem_Icc.mpr (ht.1.trans ht.2))
  have hd0 := lt_of_lt_of_le (by positivity : 0 < β^2/2) hd.1
  have hL : 0 ≤ L := by linarith [ht.1,ht.2]
  let θ := Real.sqrt d
  have hθ : θ ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
  rw [moment_interval_integral θ hθ μ f hl (hi ht), mul_comm (slope d μ f l),
    ← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (polynomialMomentSource_intervalIntegrable θ hθ μ μ f l t)
      intervalIntegrable_const, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*L) ?_).trans ?_
  swap
  · rw [sq L,← mul_assoc,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by unfold K; positivity)
  intro x hx
  rw [uIoc_of_le ht.1] at hx
  have hx' := hi ⟨hx.1.le,hx.2.trans ht.2⟩
  have hxL : |x-l| ≤ L := by rw [abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2,ht.2]
  let a := Paper.parisiCDF μ
  let p := moment θ μ (momentDrift0 f)
  let q := moment θ μ (momentDrift1 f)
  have hxA : |a x-a l| ≤ B*L := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Paper.parisiCDF_monotone μ hx.1.le))]
    exact (sub_le_sub (Paper.parisiCDF_monotone μ (hx.2.trans ht.2)) le_rfl).trans hc
  have e1 : |p x - p l| ≤ P * L := (hP d hd μ l hl x hx').trans (mul_le_mul_of_nonneg_left hxL hp)
  have e2 : |a x * (q x - q l)| ≤ Q * L := by
    rw [abs_mul,abs_of_nonneg (Paper.parisiCDF_nonneg μ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one μ x)).trans
      ((hQ d hd μ l hl x hx').trans (mul_le_mul_of_nonneg_left hxL hq))
  have e3 : |(a x-a l)*q l| ≤ B*L*A := by
    rw [abs_mul]
    exact mul_le_mul hxA (hA d hd μ l hl) (abs_nonneg _) (by positivity)
  rw [source hd0 μ f hx',Real.norm_eq_abs]
  change |d * (p x + a x * q x) - d * (p l + a l * q l)| ≤ _
  rw [show d*(p x+a x*q x)-d*(p l+a l*q l) =
      d*(p x-p l+a x*(q x-q l)+(a x-a l)*q l) by ring, abs_mul,abs_of_pos hd0]
  refine (mul_le_mul hd.2 ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)) (abs_nonneg _) (sq_nonneg _)).trans ?_
  unfold K
  exact le_of_eq (by ring)

end
end SKSharp.Scalar
