module
public import HexagonPaper.CurrentScalarBasics
public import QuantitativeFollowup.ScalarMultiplierContinuity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper FRSB FourPapersCommon QuantitativeFollowup
open scoped NNReal

namespace SKSharp.Scalar
noncomputable section

set_option maxHeartbeats 1600000

theorem jetWindowBound (B : ℝ) (hB : 0 < B) (j : ℕ) (hj : 1 ≤ j) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℝ, 0 < b → b^2 ∈ Icc (B^2/2) (B^2) →
      ∀ (μ : Paper.ParisiMeasure) (q x : ℝ), q ∈ Icc (0:ℝ) 1 →
        ‖parisiSpatialJet b μ j q x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := HexagonPaper.currentScalarPositiveSpatialJetBound B hB j hj
  refine ⟨K,hK,fun b hb hbB μ q x hq => ?_⟩
  simpa only [Real.sqrt_sq hb.le, ← parisiSpatialJet_eq_iteratedDeriv b μ j q x hq] using
    h (b^2) hbB μ q x hq

private theorem norm_mul_sub_mul_bound {x y x' y' A C : ℝ}
    (hx : ‖x‖ ≤ A) (hy : ‖y'‖ ≤ C) :
    ‖x*y-x'*y'‖ ≤ A*‖y-y'‖+C*‖x-x'‖ := by
  rw [show x*y-x'*y' = x*(y-y')+(x-x')*y' by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_comm C]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

private theorem gradient_window_bound (B b e : ℝ)
    (hb : b ≠ 0) (he : e ≠ 0) (hbB : b^2 ≤ B^2)
    (μ ν : Paper.ParisiMeasure) (q x : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ‖parisiGradient b μ (q,x)-parisiGradient e ν (q,x)‖ ≤
      scalarPDEParameterConstant B*(Paper.parisiCDFDistance μ ν+|b^2-e^2|) := by
  let Δ := Paper.parisiCDFDistance μ ν+|b^2-e^2|
  have hδ := Paper.parisiCDFDistance_nonneg μ ν
  have hΔ : 0 ≤ Δ := add_nonneg hδ (abs_nonneg _)
  have hCDF : Paper.parisiCDFDistance μ ν ≤ Δ := le_add_of_nonneg_right (abs_nonneg _)
  have ht : |b^2-e^2| ≤ Δ := le_add_of_nonneg_left hδ
  have hG : 0 ≤ parisiGradientL1Constant B := parisiGradientL1Constant_nonneg _
  have hT : 0 ≤ scalarGradientTemperatureConstant B := by
    unfold scalarGradientTemperatureConstant
    positivity
  have hH : 0 ≤ parisiHessianL1Constant B := by
    unfold parisiHessianL1Constant
    positivity
  have hHT : 0 ≤ scalarHessianTemperatureConstant B B := by
    unfold scalarHessianTemperatureConstant
    exact mul_nonneg (mul_nonneg (by norm_num)
      (scalarHessianTemperatureSourceConstant_pos B B).le) (Real.exp_pos _).le
  have h1 := (parisiGradient_CDF_L1_bound b hb μ ν q hq x).trans
    ((mul_le_mul_of_nonneg_right (parisiGradientL1Constant_le_of_sq_le B b hbB) hδ).trans
      (mul_le_mul_of_nonneg_left hCDF hG))
  have h2 := (parisiGradient_temperature_square_bound b e hb he ν q hq x).trans
    ((mul_le_mul_of_nonneg_right (scalarGradientTemperatureConstant_le_of_sq_le B b hbB)
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left ht hT))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (parisiGradient b ν (q,x)) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  change parisiGradientL1Constant B*Δ+scalarGradientTemperatureConstant B*Δ ≤
    scalarPDEParameterConstant B*Δ
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold scalarPDEParameterConstant; linarith) hΔ

theorem hessian_window_bound (B b e : ℝ)
    (hb : b ≠ 0) (he : e ≠ 0) (hbB : b^2 ≤ B^2) (heB : e^2 ≤ B^2)
    (μ ν : Paper.ParisiMeasure) (q x : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ‖parisiHessian b μ (q,x)-parisiHessian e ν (q,x)‖ ≤
      scalarPDEParameterConstant B*(Paper.parisiCDFDistance μ ν+|b^2-e^2|) := by
  have hG := parisiGradientL1Constant_nonneg B
  have hT : 0 ≤ scalarGradientTemperatureConstant B := by
    unfold scalarGradientTemperatureConstant
    positivity
  exact (parisiHessian_parameter_window_bound B b e hb he hbB heB μ ν q hq x).trans
    (mul_le_mul_of_nonneg_right (by unfold scalarPDEParameterConstant; linarith)
      (add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)))

private theorem nonlinearJetField_two (β : ℝ) (μ : Paper.ParisiMeasure) (q x : ℝ) :
    polynomialJetField β μ (nonlinearJetPolynomial 2) q x =
      6*parisiHessian β μ (q,x)*parisiSpatialJet β μ 3 q x := by
  have hs : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  simp only [nonlinearJetPolynomial,hs,polynomialJetField,map_sum,map_mul,
    MvPolynomial.eval_C,MvPolynomial.eval_X]
  norm_num [show Nat.choose 3 1 = 3 by decide,show Nat.choose 3 2 = 3 by decide,
    parisiSpatialJet_two]
  ring

private theorem scalarDynkinSource_third {Ω : Type*} (X d : ℝ≥0 → Ω → ℝ)
    (b e : ℝ) (μ : Paper.ParisiMeasure) (a r : ℝ) (ω : Ω) :
    let q := a+r
    let y := X r.toNNReal ω
    let m := b^2*parisiCDF μ q
    scalarDynkinSource X d b e μ (MvPolynomial.X 2) a r ω =
      -3*m*parisiHessian b μ (q,y)*parisiSpatialJet b μ 3 q y+
      (d r.toNNReal ω-m*parisiGradient b μ (q,y))*parisiSpatialJet b μ 4 q y+
      ((e^2-b^2)/2)*parisiSpatialJet b μ 5 q y := by
  rw [scalarDynkinSource_spatialJet,nonlinearJetField_two]
  simp only [parisiSpatialJet_one,Nat.reduceAdd]
  ring

private def thirdSourceConstant (B J4 J5 : ℝ) : ℝ :=
  (42+J4)*(B^2*scalarPDEParameterConstant B+B^2+1)+J5/2

private theorem thirdSourceConstant_nonneg (B : ℝ) {J4 J5 : ℝ}
    (h4 : 0 ≤ J4) (h5 : 0 ≤ J5) : 0 ≤ thirdSourceConstant B J4 J5 := by
  unfold thirdSourceConstant
  have := scalarPDEParameterConstant_nonneg B
  positivity

private theorem thirdSource_difference (B b e : ℝ) (hb : b ≠ 0) (he : e ≠ 0)
    (hbB : b^2 ≤ B^2) (heB : e^2 ≤ B^2) (μ ν : Paper.ParisiMeasure)
    (a x r : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) (1-a))
    (ω : Paper.BrownianSample) {J4 J5 : ℝ}
    (hb4 : ∀ q y, q ∈ Icc (0:ℝ) 1 → ‖parisiSpatialJet e ν 4 q y‖ ≤ J4)
    (hb5 : ∀ q y, q ∈ Icc (0:ℝ) 1 → ‖parisiSpatialJet e ν 5 q y‖ ≤ J5) :
    let X := canonicalParisiRestartState b x μ a ha.1
    let d := canonicalParisiRestartDrift b x μ a ha.1
    let q := a+r
    let y := X r.toNNReal ω
    ‖scalarDynkinSource X d e b ν (MvPolynomial.X 2) a r ω -
        scalarDynkinSource X d b b μ (MvPolynomial.X 2) a r ω‖ ≤
      3*B^2*‖parisiSpatialJet b μ 3 q y-parisiSpatialJet e ν 3 q y‖ +
      thirdSourceConstant B J4 J5*(Paper.parisiCDFDistance μ ν+|b^2-e^2|+
        ‖parisiCDF μ q-parisiCDF ν q‖) := by
  dsimp only
  let q := a+r
  let y := canonicalParisiRestartState b x μ a ha.1 r.toNNReal ω
  let m := b^2*parisiCDF μ q
  let n := e^2*parisiCDF ν q
  let U := parisiGradient b μ (q,y)
  let V := parisiGradient e ν (q,y)
  let H := parisiHessian b μ (q,y)
  let K := parisiHessian e ν (q,y)
  let L := parisiSpatialJet b μ 3 q y
  let L' := parisiSpatialJet e ν 3 q y
  let M := parisiSpatialJet e ν 4 q y
  let N := parisiSpatialJet e ν 5 q y
  let Δ := Paper.parisiCDFDistance μ ν+|b^2-e^2|
  let R := Δ+‖parisiCDF μ q-parisiCDF ν q‖
  let C := B^2*scalarPDEParameterConstant B+B^2+1
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨by dsimp [q]; linarith [ha.1,hr.1],
    by dsimp [q]; linarith [hr.2]⟩
  have hdr := canonicalParisiRestartDrift_eq b x μ a ha.1 r.toNNReal
    (by rw [Real.coe_toNNReal _ hr.1]; linarith [ha.1,hr.2]) ω
  rw [Real.coe_toNNReal _ hr.1] at hdr
  rw [scalarDynkinSource_third,scalarDynkinSource_third,hdr]
  change ‖-3*n*K*L'+(m*U-n*V)*M+((b^2-e^2)/2)*N -
      (-3*m*H*L+(m*U-m*U)*parisiSpatialJet b μ 4 q y+
        ((b^2-b^2)/2)*parisiSpatialJet b μ 5 q y)‖ ≤
    3*B^2*‖L-L'‖+thirdSourceConstant B J4 J5*R
  rw [show -3*n*K*L'+(m*U-n*V)*M+((b^2-e^2)/2)*N -
      (-3*m*H*L+(m*U-m*U)*parisiSpatialJet b μ 4 q y+
        ((b^2-b^2)/2)*parisiSpatialJet b μ 5 q y) =
      3*(m*H)*(L-L') + 3*(m*H-n*K)*L' + (m*U-n*V)*M + ((b^2-e^2)/2)*N by ring]
  have hΔ : 0 ≤ Δ := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  have hR : 0 ≤ R := add_nonneg hΔ (norm_nonneg _)
  have hΔR : Δ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hδR : ‖parisiCDF μ q-parisiCDF ν q‖ ≤ R := le_add_of_nonneg_left hΔ
  have hBR : |b^2-e^2| ≤ R :=
    (le_add_of_nonneg_left (Paper.parisiCDFDistance_nonneg _ _)).trans hΔR
  have hC : 0 ≤ C := by
    dsimp only [C]
    have := scalarPDEParameterConstant_nonneg B
    positivity
  have hm : ‖m‖ ≤ B^2 := by
    dsimp only [m]
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg b),
      Real.norm_of_nonneg (parisiCDF_nonneg _ _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (parisiCDF_le_one _ _)).trans hbB
  have hmn : ‖m-n‖ ≤ (B^2+1)*R := by
    have hA : ‖parisiCDF ν q‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (parisiCDF_nonneg _ _)]
      exact parisiCDF_le_one _ _
    have heq : m-n = b^2*(parisiCDF μ q-parisiCDF ν q)+(b^2-e^2)*parisiCDF ν q := by
      dsimp only [m,n]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg b),Real.norm_eq_abs (b^2-e^2)]
    have hleft := mul_le_mul hbB hδR (norm_nonneg _) (sq_nonneg B)
    have hright := mul_le_mul hBR hA (norm_nonneg _) hR
    exact (add_le_add hleft hright).trans_eq (by ring)
  have hH : ‖H‖ ≤ 1 := norm_parisiHessian_le_one_all _ _ _
  have hK : ‖K‖ ≤ 1 := norm_parisiHessian_le_one_all _ _ _
  have hV : ‖V‖ ≤ 1 := norm_parisiGradient_le_one _ _ _
  have hlower (P Q : ℝ) (hQ : ‖Q‖ ≤ 1)
      (hPQ : ‖P-Q‖ ≤ scalarPDEParameterConstant B*Δ) : ‖m*P-n*Q‖ ≤ C*R := by
    refine (norm_mul_sub_mul_bound hm hQ).trans ?_
    have h := hPQ.trans (mul_le_mul_of_nonneg_left hΔR (scalarPDEParameterConstant_nonneg B))
    refine (add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg B))
      (mul_le_mul_of_nonneg_left hmn zero_le_one)).trans_eq ?_
    dsimp only [C]
    ring
  have hHG : ‖m*H-n*K‖ ≤ C*R :=
    hlower H K hK (hessian_window_bound B b e hb he hbB heB μ ν q y hq)
  have hUV : ‖m*U-n*V‖ ≤ C*R :=
    hlower U V hV (gradient_window_bound B b e hb he hbB μ ν q y hq)
  have hL' : ‖L'‖ ≤ 14 := norm_parisiSpatialJet_three_le_fourteen e he ν q y
  have hn1 : ‖3*(m*H)*(L-L')‖ ≤ 3*B^2*‖L-L'‖ := by
    rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul hm hH (norm_nonneg _) (sq_nonneg B)).trans_eq (mul_one _)) (by norm_num)
  have hn2 : ‖3*(m*H-n*K)*L'‖ ≤ 42*(C*R) := by
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hHG (by norm_num)) hL'
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hn3 : ‖(m*U-n*V)*M‖ ≤ (C*R)*J4 := by
    rw [norm_mul]
    exact mul_le_mul hUV (hb4 q y hq) (norm_nonneg _) (mul_nonneg hC hR)
  have hn4 : ‖((b^2-e^2)/2)*N‖ ≤ (R/2)*J5 := by
    rw [norm_mul,norm_div,Real.norm_eq_abs (b^2-e^2),
      Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact mul_le_mul (div_le_div_of_nonneg_right hBR (by norm_num)) (hb5 q y hq)
      (norm_nonneg _) (by positivity)
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hn1 hn2)) hn3))
    hn4)).trans_eq ?_
  dsimp only [thirdSourceConstant,C]
  ring

private def thirdWeightedGap (B b e : ℝ) (μ ν : Paper.ParisiMeasure) : ℝ :=
  sSup (Set.range (fun p : Paper.Overlap × ℝ =>
    Real.exp (-(6*B^2)*(1-(p.1:ℝ))) *
      ‖parisiSpatialJet b μ 3 p.1 p.2-parisiSpatialJet e ν 3 p.1 p.2‖))

private theorem thirdWeightedGap_bdd (B b e : ℝ) (hb : b ≠ 0) (he : e ≠ 0)
    (μ ν : Paper.ParisiMeasure) :
    BddAbove (Set.range (fun p : Paper.Overlap × ℝ =>
      Real.exp (-(6*B^2)*(1-(p.1:ℝ))) *
        ‖parisiSpatialJet b μ 3 p.1 p.2-parisiSpatialJet e ν 3 p.1 p.2‖)) := by
  refine ⟨28,?_⟩
  rintro _ ⟨p,rfl⟩
  have hex : Real.exp (-(6*B^2)*(1-(p.1:ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (sub_nonneg.mpr p.1.property.2))
  have hjet := (norm_sub_le (parisiSpatialJet b μ 3 p.1 p.2)
    (parisiSpatialJet e ν 3 p.1 p.2)).trans
    (add_le_add (norm_parisiSpatialJet_three_le_fourteen b hb μ p.1 p.2)
      (norm_parisiSpatialJet_three_le_fourteen e he ν p.1 p.2))
  exact (mul_le_of_le_one_left (norm_nonneg _) hex).trans (hjet.trans_eq (by norm_num))

private theorem thirdWeightedGap_nonneg (B b e : ℝ) (hb : b ≠ 0) (he : e ≠ 0)
    (μ ν : Paper.ParisiMeasure) : 0 ≤ thirdWeightedGap B b e μ ν := by
  let p : Paper.Overlap × ℝ := (0,0)
  exact (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans
    (le_csSup (thirdWeightedGap_bdd B b e hb he μ ν) (Set.mem_range_self p))

private theorem third_le_gap (B b e : ℝ) (hb : b ≠ 0) (he : e ≠ 0)
    (μ ν : Paper.ParisiMeasure) (q x : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    ‖parisiSpatialJet b μ 3 q x-parisiSpatialJet e ν 3 q x‖ ≤
      thirdWeightedGap B b e μ ν*Real.exp ((6*B^2)*(1-q)) := by
  have h := le_csSup (thirdWeightedGap_bdd B b e hb he μ ν)
    (Set.mem_range_self ((⟨q,hq⟩ : Paper.Overlap),x))
  have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos ((6*B^2)*(1-q))).le
  convert hh using 1
  · rw [mul_right_comm,←Real.exp_add]
    simp
  · rfl

private theorem third_restart_bound (B b e : ℝ) (hB : 0 < B)
    (hb : b ≠ 0) (he : e ≠ 0) (hbB : b^2 ≤ B^2) (heB : e^2 ≤ B^2)
    (μ ν : Paper.ParisiMeasure) (a x : ℝ) (ha : a ∈ Icc (0:ℝ) 1)
    {J4 J5 : ℝ} (h4 : 0 ≤ J4) (h5 : 0 ≤ J5)
    (hb4 : ∀ q y, q ∈ Icc (0:ℝ) 1 → ‖parisiSpatialJet e ν 4 q y‖ ≤ J4)
    (hb5 : ∀ q y, q ∈ Icc (0:ℝ) 1 → ‖parisiSpatialJet e ν 5 q y‖ ≤ J5) :
    ‖parisiSpatialJet b μ 3 a x-parisiSpatialJet e ν 3 a x‖ ≤
      2*thirdSourceConstant B J4 J5*(Paper.parisiCDFDistance μ ν+|b^2-e^2|)+
        (thirdWeightedGap B b e μ ν*Real.exp ((6*B^2)*(1-a)))/2 := by
  let X := canonicalParisiRestartState b x μ a ha.1
  let d := canonicalParisiRestartDrift b x μ a ha.1
  let hc := boundedDriftItoCharacteristics_canonicalParisiRestartState b x μ a ha.1
  let S := thirdWeightedGap B b e μ ν
  let T := 1-a
  let K := 6*B^2
  let C := thirdSourceConstant B J4 J5
  let Δ := Paper.parisiCDFDistance μ ν+|b^2-e^2|
  let F (r : ℝ) := Real.exp (K*(T-r))
  let A (r : ℝ) := ‖parisiCDF μ (a+r)-parisiCDF ν (a+r)‖
  let E (r : ℝ) := (3*B^2*S)*F r+C*Δ+C*A r
  have hC : 0 ≤ C := thirdSourceConstant_nonneg B h4 h5
  have hS : 0 ≤ S := thirdWeightedGap_nonneg B b e hb he μ ν
  have hΔ : 0 ≤ Δ := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  have hT : 0 ≤ T := sub_nonneg.mpr ha.2
  have hT1 : T ≤ 1 := by dsimp [T]; linarith [ha.1]
  have hK : 0 < K := by dsimp [K]; positivity
  have hFi : IntervalIntegrable F volume 0 T := by
    exact (show Continuous F by dsimp [F]; fun_prop).intervalIntegrable _ _
  have hAi : IntervalIntegrable A volume 0 T := by
    have h := (parisiCDF_difference_intervalIntegrable μ ν a 1).comp_add_left a
    simpa only [T,A,sub_self] using h
  have hEi : IntervalIntegrable E volume 0 T :=
    (((hFi.const_mul _).add intervalIntegrable_const).add (hAi.const_mul _))
  have hraw := parisiJet_difference_restart_integral b e hb he μ ν 2 a x ha
  rw [hraw]
  have hs (r : ℝ) (hr : r ∈ Ioc (0:ℝ) T) :
      ‖(∫ ω, scalarDynkinSource X d e b ν (MvPolynomial.X 2) a r ω ∂canonicalBrownianMeasure)-
        (∫ ω, scalarDynkinSource X d b b μ (MvPolynomial.X 2) a r ω ∂canonicalBrownianMeasure)‖ ≤ E r := by
    have hint (β : ℝ) (ζ : Paper.ParisiMeasure) :
        Integrable (scalarDynkinSource X d β b ζ (MvPolynomial.X 2) a r)
          canonicalBrownianMeasure := by
      obtain ⟨D,hD⟩ := hc.bounded_drift
      exact (integrable_const (scalarDynkinSourceBound β b D (MvPolynomial.X 2))).mono'
        ((measurable_scalarDynkinSource hc β ζ (MvPolynomial.X 2) a).comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall (norm_scalarDynkinSource_le X d β b D D.coe_nonneg hD ζ (MvPolynomial.X 2) a r))
    rw [← integral_sub (hint e ν) (hint b μ)]
    have hat : a+r ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [ha.1,hr.1],by dsimp [T] at hr; linarith [hr.2]⟩
    have hpoint (ω : Paper.BrownianSample) :
        ‖scalarDynkinSource X d e b ν (MvPolynomial.X 2) a r ω-
         scalarDynkinSource X d b b μ (MvPolynomial.X 2) a r ω‖ ≤ E r := by
      have hsource := thirdSource_difference B b e hb he hbB heB μ ν a x r ha
        ⟨hr.1.le,hr.2⟩ ω hb4 hb5
      have hweighted := third_le_gap B b e hb he μ ν (a+r) (X r.toNNReal ω) hat
      have hex : 1-(a+r)=T-r := by dsimp [T]; ring
      rw [hex] at hweighted
      change ‖scalarDynkinSource X d e b ν (MvPolynomial.X 2) a r ω-
        scalarDynkinSource X d b b μ (MvPolynomial.X 2) a r ω‖ ≤
        3*B^2*‖parisiSpatialJet b μ 3 (a+r) (X r.toNNReal ω)-
          parisiSpatialJet e ν 3 (a+r) (X r.toNNReal ω)‖+C*(Δ+A r) at hsource
      exact hsource.trans ((add_le_add (mul_le_mul_of_nonneg_left hweighted (by positivity)) le_rfl).trans_eq
        (by dsimp only [E,S,F,K]; ring))
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := canonicalBrownianMeasure) (.of_forall hpoint)
  apply (intervalIntegral.norm_integral_le_of_norm_le hT (.of_forall hs) hEi).trans
  change (∫ r in (0:ℝ)..T, E r) ≤ _
  unfold E
  rw [intervalIntegral.integral_add ((hFi.const_mul _).add intervalIntegrable_const)
    (hAi.const_mul _),
    intervalIntegral.integral_add (hFi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  have hF := mul_le_mul_of_nonneg_left (integral_exp_backward_weight_le K T T hK)
    (show 0 ≤ 3*B^2*S by positivity)
  have ht := mul_le_of_le_one_left (mul_nonneg hC hΔ) hT1
  have hA := mul_le_mul_of_nonneg_left
    (integral_restart_CDF_difference_le μ ν a T ha ⟨hT,le_rfl⟩) hC
  have hAeq : FourPapersCommon.parisiCDFDistance μ ν = Paper.parisiCDFDistance μ ν := by
    simp only [FourPapersCommon.parisiCDFDistance,Paper.parisiCDFDistance,Real.norm_eq_abs]
  rw [hAeq] at hA
  have hδ : Paper.parisiCDFDistance μ ν ≤ Δ := le_add_of_nonneg_right (abs_nonneg _)
  have heq : 3*B^2*S*(Real.exp (K*T)/K) = S*Real.exp (K*T)/2 := by
    have hBn : B ≠ 0 := hB.ne'
    dsimp only [K]
    field_simp
    ring
  change (3*B^2*S)*(∫ r in (0:ℝ)..T, F r)+T*(C*Δ)+C*(∫ r in (0:ℝ)..T, A r) ≤ _
  change (3*B^2*S)*(∫ r in (0:ℝ)..T, F r) ≤ _ at hF
  change (C*(∫ r in (0:ℝ)..T, A r)) ≤ _ at hA
  rw [heq] at hF
  change _ ≤ 2*C*Δ+S*Real.exp (K*T)/2
  linarith only [hF,ht,hA,mul_le_mul_of_nonneg_left hδ hC]

theorem thirdJet_window_stability (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ b e : ℝ, 0 < b → 0 < e →
      b^2 ∈ Icc (B^2/2) (B^2) → e^2 ∈ Icc (B^2/2) (B^2) →
      ∀ (μ ν : Paper.ParisiMeasure) (q x : ℝ), q ∈ Icc (0:ℝ) 1 →
        ‖parisiSpatialJet b μ 3 q x-parisiSpatialJet e ν 3 q x‖ ≤
          C*(Paper.parisiCDFDistance μ ν+|b^2-e^2|) := by
  obtain ⟨J4,h4,hb4⟩ := jetWindowBound B hB 4 (by decide)
  obtain ⟨J5,h5,hb5⟩ := jetWindowBound B hB 5 (by decide)
  let C := thirdSourceConstant B J4 J5
  let K := 6*B^2
  have hC : 0 ≤ C := thirdSourceConstant_nonneg B h4.le h5.le
  refine ⟨(4*C+1)*Real.exp K,by positivity,?_⟩
  intro b e hb he hbB heB μ ν q x hq
  let S := thirdWeightedGap B b e μ ν
  let Δ := Paper.parisiCDFDistance μ ν+|b^2-e^2|
  have hΔ : 0 ≤ Δ := add_nonneg (Paper.parisiCDFDistance_nonneg _ _) (abs_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hsup : S ≤ 2*C*Δ+S/2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    let a : ℝ := p.1
    have ha := p.1.property
    have h := third_restart_bound B b e hB hb.ne' he.ne' hbB.2 heB.2 μ ν a p.2 ha
      h4.le h5.le (hb4 e he heB ν) (hb5 e he heB ν)
    change ‖parisiSpatialJet b μ 3 a p.2-parisiSpatialJet e ν 3 a p.2‖ ≤
      2*C*Δ+S*Real.exp (K*(1-a))/2 at h
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(K*(1-a)))).le
    have hp : Real.exp (-(K*(1-a)))*Real.exp (K*(1-a))=1 := by
      rw [← Real.exp_add]
      simp
    have he1 : Real.exp (-(K*(1-a))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK (sub_nonneg.mpr ha.2)))
    change Real.exp (-K*(1-a))*‖parisiSpatialJet b μ 3 a p.2-
      parisiSpatialJet e ν 3 a p.2‖ ≤ _
    rw [neg_mul]
    refine hh.trans ?_
    rw [show Real.exp (-(K*(1-a)))*(2*C*Δ+S*Real.exp (K*(1-a))/2) =
      2*C*Δ*Real.exp (-(K*(1-a)))+
        S/2*(Real.exp (-(K*(1-a)))*Real.exp (K*(1-a))) by ring,hp,mul_one]
    exact add_le_add (mul_le_of_le_one_right (by positivity) he1) le_rfl
  have hS : S ≤ (4*C+1)*Δ := by
    linarith only [hsup,hΔ]
  have he1 : Real.exp (K*(1-q)) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hK hq.1])
  refine (third_le_gap B b e hb.ne' he.ne' μ ν q x hq).trans ?_
  exact (mul_le_mul hS he1 (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

end
end SKSharp.Scalar
