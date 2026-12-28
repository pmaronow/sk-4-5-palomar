module
public import KJetStability
public import Scalar
public import HexagonPaper.CurrentScalarStability

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB FourPapersCommon QuantitativeFollowup
open SKUpper

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 1200000

theorem jetPower_window_stability (B : ℝ) (hB : 0 < B) (j : ℕ) (hj : j=1 ∨ j=2)
    (p : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ b e : ℝ, 0 < b → 0 < e →
      b^2 ∈ Icc (B^2/2) (B^2) → e^2 ∈ Icc (B^2/2) (B^2) →
      ∀ (μ ν : Paper.ParisiMeasure) (q : ℝ), q ∈ Icc (0:ℝ) 1 →
        |(∫ ω, jetProcess b μ (j+1) q ω^p ∂Paper.canonicalBrownianMeasure) -
          (∫ ω, jetProcess e ν (j+1) q ω^p ∂Paper.canonicalBrownianMeasure)| ≤
          K*(Paper.parisiCDFDistance μ ν+|b^2-e^2|) := by
  obtain ⟨J,hJ,hjet⟩ := jetWindowBound B hB (j+1) (by omega)
  obtain ⟨L,hL,hLip⟩ := jetWindowBound B hB (j+2) (by omega)
  obtain ⟨P,hP,hthird⟩ := thirdJet_window_stability B hB
  let Q := scalarPDEParameterConstant B+P
  let S := scalarStateParameterConstant B
  let N := scalarStateNoiseConstant B
  let A := (p:ℝ)*J^(p-1)
  let M := parisiBrownianPathMoment
  have hQ : 0 ≤ Q := add_nonneg (scalarPDEParameterConstant_nonneg _) hP.le
  have hS : 0 ≤ S := scalarStateParameterConstant_nonneg _
  have hN : 0 ≤ N := by unfold N scalarStateNoiseConstant; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hM : 0 ≤ M := parisiBrownianPathMoment_nonneg
  refine ⟨1+A*(Q+L*S+L*N*M),by positivity,?_⟩
  intro b e hb he hbB heB μ ν q hq
  let Δ := Paper.parisiCDFDistance μ ν+|b^2-e^2|
  let X (ω : Paper.BrownianSample) := optimalStateReal b μ ω q
  let Y (ω : Paper.BrownianSample) := optimalStateReal e ν ω q
  let f (ω : Paper.BrownianSample) := jetProcess b μ (j+1) q ω
  let g (ω : Paper.BrownianSample) := jetProcess e ν (j+1) q ω
  let U (ω : Paper.BrownianSample) := ‖canonicalBrownianPath ω‖
  have hΔ : 0 ≤ Δ := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  have hjetdiff (x : ℝ) :
      ‖parisiSpatialJet b μ (j+1) q x-parisiSpatialJet e ν (j+1) q x‖ ≤ Q*Δ := by
    have hP' : P ≤ Q := le_add_of_nonneg_left (scalarPDEParameterConstant_nonneg _)
    have hH' : scalarPDEParameterConstant B ≤ Q := le_add_of_nonneg_right hP.le
    rcases hj with rfl|rfl
    · simpa only [Nat.reduceAdd,parisiSpatialJet_two] using
        (hessian_window_bound B b e hb.ne' he.ne' hbB.2 heB.2 μ ν q x hq).trans
          (mul_le_mul_of_nonneg_right hH' hΔ)
    · exact (hthird b e hb he hbB heB μ ν q x hq).trans (mul_le_mul_of_nonneg_right hP' hΔ)
  have hspatial (x y : ℝ) :
      ‖parisiSpatialJet e ν (j+1) q x-parisiSpatialJet e ν (j+1) q y‖ ≤ L*‖x-y‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun z _ => (hasDerivAt_parisiSpatialJet_succ e ν j q z).differentiableAt)
      (fun z _ => ?_) convex_univ (mem_univ y) (mem_univ x)
    rw [(hasDerivAt_parisiSpatialJet_succ e ν j q z).deriv]
    exact hLip e he heB ν q z hq
  have hstate (ω : Paper.BrownianSample) : ‖X ω - Y ω‖ ≤ (S+N*U ω)*Δ := by
    have hh := selectedParisiState_parameter_window_bound B b e hB hb he hbB heB μ ν 0 q hq ω
    rw [←optimalStateReal_eq_selected b hb.ne',←optimalStateReal_eq_selected e he.ne'] at hh
    refine hh.trans ?_
    change S*Δ + N*U ω*|b^2-e^2| ≤ (S+N*U ω)*Δ
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Paper.parisiCDFDistance_nonneg _ _))
      (mul_nonneg hN (norm_nonneg (canonicalBrownianPath ω))))
  have hfg (ω : Paper.BrownianSample) :
      ‖f ω-g ω‖ ≤ (Q+L*S+L*N*U ω)*Δ := by
    change ‖parisiSpatialJet b μ (j+1) q (X ω)-parisiSpatialJet e ν (j+1) q (Y ω)‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (parisiSpatialJet e ν (j+1) q (X ω)) _).trans ?_
    exact (add_le_add (hjetdiff (X ω))
      ((hspatial (X ω) (Y ω)).trans (mul_le_mul_of_nonneg_left (hstate ω) hL.le))).trans_eq (by ring)
  have hp (ω : Paper.BrownianSample) :
      ‖f ω ^ p-g ω ^ p‖ ≤ A*(Q+L*S+L*N*U ω)*Δ := by
    have hf : ‖f ω‖ ≤ J := hjet b hb hbB μ q (X ω) hq
    have hg : ‖g ω‖ ≤ J := hjet e he heB ν q (Y ω) hq
    have hmax : max ‖f ω‖ ‖g ω‖ ≤ J := max_le hf hg
    have h := abs_pow_sub_pow_le (a := f ω) (b := g ω) (n := p)
    simp only [← Real.norm_eq_abs] at h
    refine h.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hfg ω) (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _)
      (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
      (mul_nonneg ((norm_nonneg _).trans (hfg ω)) (Nat.cast_nonneg _))).trans_eq ?_
    unfold A
    ring
  have hi : Integrable (fun ω => A*(Q+L*S+L*N*U ω)*Δ) Paper.canonicalBrownianMeasure :=
    (((integrable_const (Q+L*S)).add ((integrable_norm_canonicalBrownianPath).const_mul (L*N))).const_mul A).mul_const Δ
  have hint := norm_integral_le_of_norm_le hi (.of_forall hp)
  have hfi : Integrable (fun ω => f ω ^ p) Paper.canonicalBrownianMeasure :=
    integrable_jetProcess_pow b hb.ne' μ j p hq
  have hgi : Integrable (fun ω => g ω ^ p) Paper.canonicalBrownianMeasure :=
    integrable_jetProcess_pow e he.ne' ν j p hq
  rw [integral_mul_const,integral_const_mul,
    integral_add (integrable_const (Q+L*S)) ((integrable_norm_canonicalBrownianPath).const_mul (L*N)),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hint
  change |(∫ ω,f ω^p ∂Paper.canonicalBrownianMeasure)-
    (∫ ω,g ω^p ∂Paper.canonicalBrownianMeasure)| ≤ (1+A*(Q+L*S+L*N*M))*Δ
  rw [← integral_sub hfi hgi,← Real.norm_eq_abs]
  change ‖∫ ω, f ω ^ p-g ω ^ p ∂Paper.canonicalBrownianMeasure‖ ≤ _
  change ‖∫ ω, f ω ^ p-g ω ^ p ∂Paper.canonicalBrownianMeasure‖ ≤ A*(Q+L*S+L*N*M)*Δ at hint
  linarith only [hint,hΔ]

theorem curvatureMoments_window_stability (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ d ∈ Icc (β^2/2) (β^2), ∀ μ ν : Paper.ParisiMeasure,
      ∀ q ∈ Icc (0:ℝ) 1,
        |actualScalarCurvatureA d μ q - actualScalarCurvatureA (β^2) ν q| ≤
          K*(Paper.parisiCDFDistance μ ν+|d-β^2|) ∧
        |actualScalarCurvatureB d μ q - actualScalarCurvatureB (β^2) ν q| ≤
          K*(Paper.parisiCDFDistance μ ν+|d-β^2|) := by
  obtain ⟨A,hA,ha⟩ := jetPower_window_stability β hβ 2 (Or.inr rfl) 2
  obtain ⟨B,hB,hb⟩ := jetPower_window_stability β hβ 1 (Or.inl rfl) 3
  refine ⟨A+B,by positivity,fun d hd μ ν q hq => ?_⟩
  have hd0 : 0 < d := (by positivity : 0 < β^2/2).trans_le hd.1
  have hθ := Real.sqrt_pos.mpr hd0
  have hθ2 := Real.sq_sqrt hd0.le
  have ht : (Real.sqrt d)^2 ∈ Icc (β^2/2) (β^2) := hθ2.symm ▸ hd
  have href : β^2 ∈ Icc (β^2/2) (β^2) := ⟨by nlinarith [sq_nonneg β],le_rfl⟩
  have hΔ : 0 ≤ Paper.parisiCDFDistance μ ν+|d-β^2| :=
    add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  constructor
  · refine (show |actualScalarCurvatureA d μ q-actualScalarCurvatureA (β^2) ν q| ≤
      A*(Paper.parisiCDFDistance μ ν+|d-β^2|) by
        simpa only [actualScalarCurvatureA,Real.sqrt_sq hβ.le,hθ2,Nat.reduceAdd] using
          ha (Real.sqrt d) β hθ hβ ht href μ ν q hq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hΔ)
  · refine (show |actualScalarCurvatureB d μ q-actualScalarCurvatureB (β^2) ν q| ≤
      B*(Paper.parisiCDFDistance μ ν+|d-β^2|) by
        simpa only [actualScalarCurvatureB,Real.sqrt_sq hβ.le,hθ2,Nat.reduceAdd] using
          hb (Real.sqrt d) β hθ hβ ht href μ ν q hq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hΔ)

end
end SKSharp.Scalar
