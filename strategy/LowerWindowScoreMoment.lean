module
public import LowerWindowProjection
public import LowerTruncateAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 800000

theorem windowXi_square_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (ω : Point D) :
    (∫ q, xi D q ω ∂(π : Measure Level))^2 ≤
      ∫ q, directionalSquare D q (x D q ω) ω ∂(π : Measure Level) := by
  let Q : Measure Level := π
  let f := fun q => xi D q ω
  have hf : Continuous f := xi_cont D hN hρ ω
  have hI : Integrable f Q := Integrable.of_bound hf.aestronglyMeasurable 2
    (.of_forall fun q => xi_bound D q ω)
  have hI' : Integrable (fun q => f q^2) Q := Integrable.of_bound (hf.pow 2).aestronglyMeasurable 4
    (.of_forall fun q => by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (xi_bound D q ω) 2).trans_eq (by norm_num))
  exact (even_two.convexOn_pow : ConvexOn ℝ univ (fun x : ℝ => x^2)).map_integral_le
    (by fun_prop) isClosed_univ (.of_forall fun _ => mem_univ _) hI hI'

theorem windowScore_evenMoment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (π : ProbabilityMeasure Level) (k : ℕ) {A B : ℝ}
    (hA : (∫ ω : Point D, (windowSelf D (π : Measure Level) ω^2)^k ∂law D) ≤ A)
    (hB : (∫ ω : Point D, (∫ q, directionalSquare D q (x D q ω) ω
      ∂(π : Measure Level))^k ∂law D) ≤ B) :
    (∫ ω : Point D, |windowScore D (π : Measure Level) ω|^(2*k) ∂law D) ≤
      2^(2*k)*(A+2^(2*k)*B) := by
  let P := law D
  let Q : Measure Level := π
  let E (ω : Point D) := windowSelf D Q ω
  let F (ω : Point D) := ∫ q, directionalSquare D q (x D q ω) ω ∂Q
  let Y (ω : Point D) := windowScore D Q ω
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hE (ω : Point D) : ‖E ω‖ ≤ 1 := by
    change ‖∫ q, centeredSelf D q ω ∂Q‖ ≤ 1
    refine (norm_integral_le_integral_norm (μ:=Q) (fun q : Level => centeredSelf D q ω)).trans ?_
    have hi : (∫ q : Level, ‖centeredSelf D q ω‖ ∂Q) ≤ ∫ _ : Level, (1:ℝ) ∂Q :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
        (.of_forall fun q => centeredSelf_bound D q ω)
    simpa using hi
  have hEg : Measurable (fun z : Level × Point D => centeredSelf D z.1 z.2) := by
    have ht : Measurable (fun z : Level × Point D => expectedSelfOverlap D z.1) :=
      (QuantitativeFollowup.continuous_vectorMeanOverlap (n:=D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D)).measurable.comp measurable_fst
    have he (z : Level × Point D) :
        centeredSelf D z.1 z.2 = ‖x D z.1 z.2‖^2-expectedSelfOverlap D z.1 := by
      unfold centeredSelf
      rw [selfOverlap_eq_normSq]
    simp_rw [he]
    exact ((x_joint D).norm.pow_const 2).sub ht
  have hEm : Measurable E := hEg.stronglyMeasurable.integral_prod_left'.measurable
  have hXm : Measurable (fun z : Level × Point D => (z.1,(x D z.1 z.2,z.2))) :=
    measurable_fst.prodMk ((x_joint D).prodMk measurable_snd)
  have hFg : Measurable (fun z : Level × Point D =>
      directionalSquare D z.1 (x D z.1 z.2) z.2) := by
    simpa only [Function.comp_def] using (directionalSquare_joint D).comp hXm
  have hFm : Measurable F := hFg.stronglyMeasurable.integral_prod_left'.measurable
  have hF₀ (ω : Point D) : 0 ≤ F ω :=
    integral_nonneg fun q => (directionalSquare_bounds D q _ ω).1
  have hF₁ (ω : Point D) : F ω ≤ 4 := by
    have hf := integral_mono_of_nonneg
      (μ:=Q) (.of_forall fun q : Level => (directionalSquare_bounds D q (x D q ω) ω).1)
      (integrable_const (4:ℝ)) (.of_forall fun q => (directionalSquare_bounds D q (x D q ω) ω).2.trans
        (by linarith only [pow_le_one₀ (norm_nonneg _) (meanNorm D q ω) (n:=2)]))
    simpa using hf
  have hEi : Integrable (fun ω => (E ω^2)^k) P := Integrable.of_bound
    ((hEm.pow_const 2).pow_const k).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [norm_pow,norm_pow]
      exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hE ω)))
  have hFi : Integrable (fun ω => F ω^k) P := Integrable.of_bound
    (hFm.pow_const k).aestronglyMeasurable (4^k) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hF₀ ω) _)]
      exact pow_le_pow_left₀ (hF₀ ω) (hF₁ ω) _)
  have hI : Integrable (fun ω => 2^(2*k)*((E ω^2)^k+2^(2*k)*F ω^k)) P :=
    (hEi.add (hFi.const_mul _)).const_mul _
  have hRow (ω : Point D) : |Y ω|^(2*k) ≤ 2^(2*k)*((E ω^2)^k+2^(2*k)*F ω^k) := by
    let v := ∫ q, xi D q ω ∂Q
    have hY : Y ω = E ω + 2*v := windowScore_eq_components D hN hρ Q ω
    rw [hY]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) (2*k)).trans ?_
    refine (LowerTruncation.add_pow_le (2*k) (abs_nonneg (E ω)) (abs_nonneg (2*v))).trans ?_
    have hv : v^2 ≤ F ω := windowXi_square_le D hN hρ π ω
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),mul_pow,
      show |E ω|^(2*k) = (E ω^2)^k by rw [pow_mul,sq_abs],
      show |v|^(2*k) = (v^2)^k by rw [pow_mul,sq_abs]]
    gcongr
  calc
    _ ≤ ∫ ω, 2^(2*k)*((E ω^2)^k+2^(2*k)*F ω^k) ∂P :=
      integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (abs_nonneg (Y ω)) _) hI (.of_forall hRow)
    _ = 2^(2*k)*((∫ ω, (E ω^2)^k ∂P)+2^(2*k)*(∫ ω, F ω^k ∂P)) := by
      rw [integral_const_mul,integral_add hEi (hFi.const_mul _),integral_const_mul]
    _ ≤ _ := by gcongr

end
end SKSharp.Path
