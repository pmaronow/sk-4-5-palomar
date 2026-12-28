module
public import TiltTail
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section

open MeasureTheory Set QuantitativePaper
open scoped Classical

namespace SKSharp.TwoCopy
noncomputable section

variable {n : ℕ}

def terminalProb (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (σ : Configuration n) :
    VectorDisorderBrownianSample n → ℝ :=
  vectorMeasureTerminalObservable μ β t ht (fun ζ => if ζ = σ then 1 else 0)

def posterior (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (σ : Configuration n) : VectorDisorderBrownianSample n → ℝ :=
  (vectorMeasureDisorderTilt μ β t a)[terminalProb μ β t ht σ |
    vectorBrownianFiltration n (q:ℝ).toNNReal]

theorem terminalProb_eq (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (σ : Configuration n) (ω : VectorDisorderBrownianSample n) :
    terminalProb μ β t ht σ ω =
      terminalWeight (vectorTerminalExponent n β t ω.1 (vectorMeasureState μ β t ht 1 ω)) σ := by
  simp [terminalProb, vectorMeasureTerminalObservable, terminalMean,
    mul_ite, Finset.sum_ite_eq']

theorem terminalProb_nonneg (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (σ : Configuration n) (ω : VectorDisorderBrownianSample n) :
    0 ≤ terminalProb μ β t ht σ ω := by
  rw [terminalProb_eq]
  exact (terminalWeight_pos _ _).le

theorem terminalProb_sum (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1)
    (ω : VectorDisorderBrownianSample n) :
    (∑ σ, terminalProb μ β t ht σ ω) = 1 := by
  simp only [terminalProb_eq, terminalWeight_sum]

theorem terminalProb_integrable (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (σ : Configuration n) :
    Integrable (terminalProb μ β t ht σ) (vectorMeasureDisorderTilt μ β t a) :=
  integrable_vectorMeasureTerminalObservable μ β t a ht _

theorem posterior_measurable (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (σ : Configuration n) :
    Measurable (posterior μ β t a ht q σ) :=
  (stronglyMeasurable_condExp.mono ((vectorBrownianFiltration n).le _)).measurable

theorem posterior_nonneg (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (σ : Configuration n) :
    ∀ᵐ ω ∂vectorMeasureDisorderTilt μ β t a, 0 ≤ posterior μ β t a ht q σ ω :=
  condExp_nonneg (.of_forall (terminalProb_nonneg μ β t ht σ))

theorem posterior_sum (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) :
    ∀ᵐ ω ∂(vectorMeasureDisorderTilt (n := n) μ β t a),
      (∑ σ, posterior μ β t a ht q σ ω) = 1 := by
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let V := vectorBrownianFiltration n (q:ℝ).toNNReal
  let F := terminalProb (n := n) μ β t ht
  let : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability μ β t a ht
  have hF : (∑ σ, F σ) = fun _ => (1:ℝ) := by
    ext ω
    simp only [Finset.sum_apply, F, terminalProb_sum]
  have h := (condExp_finsetSum (μ := P) (s := Finset.univ)
    (fun σ _ => terminalProb_integrable μ β t a ht σ) V).symm
  have h' : (∑ σ, (P[F σ | V])) =ᵐ[P] (fun _ => (1:ℝ)) := by
    change (∑ σ, (P[F σ | V])) =ᵐ[P] P[∑ σ, F σ | V] at h
    rw [hF, condExp_const ((vectorBrownianFiltration n).le _) 1] at h
    exact h
  filter_upwards [h'] with ω hω
  simpa only [Finset.sum_apply, F, P, V, posterior] using hω

private theorem weighted_conditional_sq {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P : Measure Ω} [IsFiniteMeasure P] {f w : Ω → ℝ}
    (hf : Integrable f P) (hw : Measurable[m] w) (hw₀ : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => f x^2*w x) P) :
    Integrable (fun x => (P[f | m] x)^2*w x) P ∧
      (∫ x, (P[f | m] x)^2*w x ∂P) ≤ ∫ x, f x^2*w x ∂P := by
  let s := fun x => Real.sqrt (w x)
  let g := f*s
  have hs : Measurable[m] s := hw.sqrt
  have heq (x : Ω) : g x^2 = f x^2*w x := by
    change (f x*Real.sqrt (w x))^2 = _
    rw [mul_pow, Real.sq_sqrt (hw₀ x)]
  have hg : Integrable (fun x => g x^2) P := by simpa only [heq] using hi
  have hgLp : MemLp g 2 P :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul
      (hs.mono hm le_rfl).aestronglyMeasurable)).mpr hg
  have hLG := hgLp.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hCE : P[g | m] =ᵐ[P] P[f | m]*s :=
    condExp_mul_of_stronglyMeasurable_right hs.stronglyMeasurable hLG hf
  have h2 : (fun x => (P[g | m] x)^2) =ᵐ[P] (fun x => (P[f | m] x)^2*w x) := by
    filter_upwards [hCE] with x hx
    rw [hx]
    change (P[f | m] x * Real.sqrt (w x))^2 = _
    rw [mul_pow, Real.sq_sqrt (hw₀ x)]
  have hJ := integral_norm_condExp_rpow_le (m := m) (p := 2) (f := g) (by norm_num)
    (by simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hg)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, heq] at hJ
  rw [integral_congr_ae h2] at hJ
  exact ⟨((hgLp.condExp (m := m) (by norm_num)).integrable_sq).congr h2, hJ⟩

theorem posterior_weighted_sq (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (σ : Configuration n) (w : Couplings n → ℝ)
    (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    (hi : Integrable (fun ω => terminalProb μ β t ht σ ω ^ 2 * w ω.1.1)
      (vectorMeasureDisorderTilt μ β t a)) :
    Integrable (fun ω => posterior μ β t a ht q σ ω ^ 2 * w ω.1.1)
      (vectorMeasureDisorderTilt μ β t a) ∧
      (∫ ω, posterior μ β t a ht q σ ω ^ 2 * w ω.1.1 ∂vectorMeasureDisorderTilt μ β t a) ≤
        ∫ ω, terminalProb μ β t ht σ ω ^ 2 * w ω.1.1 ∂vectorMeasureDisorderTilt μ β t a := by
  let : IsProbabilityMeasure (vectorMeasureDisorderTilt (n := n) μ β t a) :=
    vectorMeasureDisorderTilt_probability μ β t a ht
  have hmeas : Measurable[vectorBrownianFiltration n (q:ℝ).toNNReal]
      (fun ω : VectorDisorderBrownianSample n => w ω.1.1) :=
    hw.comp (stronglyMeasurable_initialVectorDisorder n _).measurable.fst
  exact weighted_conditional_sq (P := vectorMeasureDisorderTilt μ β t a)
    (f := terminalProb μ β t ht σ) ((vectorBrownianFiltration n).le _)
    (terminalProb_integrable μ β t a ht σ) hmeas (fun ω => hw₀ ω.1.1) hi

end
end SKSharp.TwoCopy
