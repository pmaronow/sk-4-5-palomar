module
public import Moment
public import SKUpper.Assemblies.IV.ActualCurvatureNative
public import SKUpper.W.K_IV_3_3_5f5b64f6ef10.Main

@[expose] public section

open MeasureTheory Set FRSB SKUpper HexagonPaper
namespace SKSharp.Scalar
noncomputable section

variable {β d l L B : ℝ}

def curvature (d : ℝ) (μ : Paper.ParisiMeasure) (t : ℝ) :=
  d^2 * actualScalarCurvatureSource d μ t

private def u : MomentPolynomial := MvPolynomial.X 2 ^ 2
private def v : MomentPolynomial := MvPolynomial.X 1 ^ 3

private lemma U (d : ℝ) (μ : Paper.ParisiMeasure) :
    actualScalarCurvatureA d μ = moment (Real.sqrt d) μ u := by
  funext t
  simp only [actualScalarCurvatureA, moment, u, momentPolynomialValue,
    map_pow, MvPolynomial.eval_X, D]

private lemma V (d : ℝ) (μ : Paper.ParisiMeasure) :
    actualScalarCurvatureB d μ = moment (Real.sqrt d) μ v := by
  funext t
  simp only [actualScalarCurvatureB, moment, v, momentPolynomialValue,
    map_pow, MvPolynomial.eval_X, C]

def weight (d : ℝ) (μ : Paper.ParisiMeasure) (l : ℝ) := 2*d^2 * actualScalarCurvatureB d μ l

theorem weightBound (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ l ∈ Icc (0:ℝ) 1, |weight d μ l| ≤ K := by
  obtain ⟨K,hk,h⟩ := momentBound hβ v
  refine ⟨2*(β^2)^2*K,by positivity,fun d hd μ l hl => ?_⟩
  have hd0 : 0 ≤ d := le_trans (by positivity) hd.1
  rw [weight,V,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*d^2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd.2 2)
    (by norm_num)) (h d hd μ l hl) (abs_nonneg _) (by positivity)

theorem coefficient (hd : 1/2 ≤ d) (μ : Paper.ParisiMeasure) (hl : l ∈ Icc (0:ℝ) 1)
    (hk : 1/2 ≤ scalarVarianceK d μ l) :
    1/4 ≤ weight d μ l := by
  unfold weight
  let θ := Real.sqrt d
  have hd0 : 0 < d := by linarith
  have hθ : θ ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
  let h := C θ μ l
  have h2 := integrable_C_sq θ hθ μ hl
  have h3 : Integrable (fun ω => h ω ^ 3) Paper.canonicalBrownianMeasure :=
    integrable_jetProcess_pow θ hθ μ 1 3 hl
  have he : ∀ ω, d*h ω^2 ≤ 2*d^2*h ω^3 + 1/4 := by
    intro ω
    have hh : 0 < h ω := C_pos θ μ hl ω
    have haux := mul_nonneg (sq_nonneg (d*h ω-1/3)) (show 0 ≤ 2*(d*h ω)+1/3 by positivity)
    apply le_of_mul_le_mul_left _ hd0
    linarith only [haux,hd]
  have ho := integral_mono (h2.const_mul d) ((h3.const_mul (2*d^2)).add (integrable_const (1/4:ℝ))) he
  rw [integral_const_mul,integral_add' (h3.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at ho
  change scalarVarianceK d μ l ≤ 2*d^2 * actualScalarCurvatureB d μ l + 1/4 at ho
  linarith

theorem affine (hβ : 1 < β) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ : Paper.ParisiMeasure,
      ∀ l L : ℝ, 0 < L → Icc l (l+L) ⊆ Icc (0:ℝ) 1 →
        Paper.parisiCDF μ (l+L) - Paper.parisiCDF μ l ≤ B*L →
        ∃ a b : ℝ, ∀ t ∈ Icc l (l+L),
          |curvature d μ t - (a + b*(t-l) - weight d μ l*Paper.parisiCDF μ t)| ≤ K * L^2 := by
  have hb := zero_lt_one.trans hβ
  obtain ⟨P,hp,hP⟩ := momentAffine hb u hB
  obtain ⟨Q,hq,hQ⟩ := momentAffine hb v hB
  obtain ⟨H,hh,hH⟩ := momentLip hb v
  refine ⟨(β^2)^2*(P+2*Q+2*H*B),by positivity,fun d hd μ l L hL hi hc => ?_⟩
  have hl := hi (left_mem_Icc.mpr (by linarith))
  let A := Paper.parisiCDF μ
  let p := moment (Real.sqrt d) μ u
  let q := moment (Real.sqrt d) μ v
  let s := slope d μ u l
  let z := slope d μ v l
  refine ⟨d^2*p l, d^2*(s-2*A l*z), fun t ht => ?_⟩
  have e : |2*A l| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (Paper.parisiCDF_nonneg μ _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by norm_num) (Paper.parisiCDF_le_one μ l)
  have e1 : |p t-p l-s*(t-l)| ≤ P*L^2 := hP d hd μ l L hi hc t ht
  have e2 : |2*A l * (q t-q l-z*(t-l))| ≤ 2*(Q*L^2) := by
    rw [abs_mul]
    exact mul_le_mul e (hQ d hd μ l L hi hc t ht) (abs_nonneg _) (by norm_num)
  have e3 : |2*(q t-q l)*(A t-A l)| ≤ 2*(H*L)*(B*L) := by
    have hs : |t-l| ≤ L := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    have ha : |A t-A l| ≤ B*L := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Paper.parisiCDF_monotone μ ht.1))]
      exact (sub_le_sub (Paper.parisiCDF_monotone μ ht.2) le_rfl).trans hc
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hH d hd μ l hl t (hi ht)).trans
      (mul_le_mul_of_nonneg_left hs hh)) (by norm_num)) ha (abs_nonneg _) (by positivity)
  rw [curvature,actualScalarCurvatureSource,weight,U,V]
  change |d^2*(p t-2*A t*q t)-(d^2*p l+d^2*(s-2*A l*z)*(t-l)-2*d^2*q l*A t)| ≤ _
  rw [show d^2*(p t-2*A t*q t)-(d^2*p l+d^2*(s-2*A l*z)*(t-l)-2*d^2*q l*A t) =
      d^2*((p t-p l-s*(t-l))-2*A l*(q t-q l-z*(t-l))-2*(q t-q l)*(A t-A l)) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg d)]
  refine (mul_le_mul (pow_le_pow_left₀ (le_trans (by positivity) hd.1 : 0 ≤ d) hd.2 2)
    ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add e1 e2)) e3))
    (abs_nonneg _) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end
end SKSharp.Scalar
