module
public import KScalarMovementAlgebra
public import ShortThermalSize
public import ShortThermalScalarBracket

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup MvPolynomial
open SKSharp.Thermal
open scoped NNReal

namespace SKSharp.Scalar
noncomputable section

theorem parisiHessian_even_field (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    Function.Even (fun y => parisiHessian β μ (q,y)) := by
  intro y
  let j := magnetizationPayoffJet β μ q
  have he : (fun x => scalarMagnetization β μ q (-x)) = fun x => -scalarMagnetization β μ q x :=
    funext (parisiGradient_odd β hβ μ (q:ℝ) · q.property)
  have hd := (j.hasFirst (-y)).comp y ((hasDerivAt_id y).neg)
  change HasDerivAt (fun x => scalarMagnetization β μ q (-x)) _ _ at hd
  rw [he] at hd
  have h := hd.unique (j.hasFirst y).neg
  change parisiHessian β μ (q,-y) * (-1) = -parisiHessian β μ (q,y) at h
  linarith only [h]

def hessianPayoffJet (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    BoundedPayoffJet (fun y => parisiHessian β μ (q,y)) where
  first := fun y => parisiSpatialJet β μ 3 q y
  second := fun y => parisiSpatialJet β μ 4 q y
  bound := 1
  firstBound := (uniformSpatialConstant β 2).toNNReal
  secondBound := (uniformSpatialConstant β 3).toNNReal
  hasFirst y := by simpa only [Nat.reduceAdd,parisiSpatialJet_two] using hasDerivAt_parisiSpatialJet_succ β μ 1 q y
  hasSecond y := hasDerivAt_parisiSpatialJet_succ β μ 2 q y
  bounded y := norm_parisiHessian_le_one_all β μ _
  firstBounded y := by
    rw [Real.coe_toNNReal _ (uniformSpatialConstant_pos β 2).le]
    exact (norm_parisiSpatialJet_succ_le β μ 2 q y).trans (norm_spatialDerivativeBCF_le_uniform β μ 2)
  secondBounded y := by
    rw [Real.coe_toNNReal _ (uniformSpatialConstant_pos β 3).le]
    exact (norm_parisiSpatialJet_succ_le β μ 3 q y).trans (norm_spatialDerivativeBCF_le_uniform β μ 3)

def hessianSquarePayoffJet (β : ℝ) (μ : Paper.ParisiMeasure) (q : Paper.Overlap) :
    BoundedPayoffJet (fun y => parisiHessian β μ (q,y)^2) :=
  ((hessianPayoffJet β μ q).mul (hessianPayoffJet β μ q)).congr (funext fun y => (sq (parisiHessian β μ (q,y))).symm)

def conditionalSquareEndRate (β : ℝ) (μ : Paper.ParisiMeasure) (q u : Paper.Overlap) : ℝ → ℝ :=
  compactTransition β μ q u (fun y => parisiHessian β μ (u,y)^2)

theorem conditionalSquare_end_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q u v : Paper.Overlap) (hqu : q ≤ u) (huv : u ≤ v) (y : ℝ) :
    conditionalMoment β μ gradientSquare q v y-conditionalMoment β μ gradientSquare q u y =
      ∫ r in (u:ℝ)..(v:ℝ), β^2*conditionalSquareEndRate β μ q (kernelLevel r) y := by
  have h := conditionalMoment_end_increment β hβ μ (X 0^2) q u v hqu huv y
  rw [momentDrift0_M_sq,momentDrift1_M_sq] at h
  refine h.trans ?_
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (u:ℝ) ≤ v from huv)] at hr
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨u.property.1.trans hr.1,hr.2.trans v.property.2⟩
  have hqr : q ≤ kernelLevel r := by
    rw [show kernelLevel r = ⟨r,hr'⟩ from projIcc_of_mem zero_le_one hr']
    exact (show (q:ℝ) ≤ u from hqu).trans hr.1
  have hzero : conditionalMoment β μ 0 q (projIcc 0 1 zero_le_one r) y = 0 := by
    simp [conditionalMoment,polynomialJetField]
  change β^2*(conditionalMoment β μ (X 1^2) q (kernelLevel r) y+
    parisiCDF μ r*conditionalMoment β μ 0 q (kernelLevel r) y) =
    β^2*compactTransition β μ q (kernelLevel r) (fun z => parisiHessian β μ (kernelLevel r,z)^2) y
  have he0 : conditionalMoment β μ 0 q (kernelLevel r) y = 0 := hzero
  rw [he0,mul_zero,add_zero,conditionalMoment_eq_transition β μ (X 1^2) q (kernelLevel r) hqr,
    compactTransition_of_le β μ hqr]
  congr 1
  congr 1
  funext z
  simp only [polynomialJetField,map_pow,eval_X,Nat.reduceAdd,parisiSpatialJet_two]

private theorem BoundedPayoffJet.first_odd_of_even {F : ℝ → ℝ} (j : BoundedPayoffJet F)
    (hF : Function.Even F) : Function.Odd j.first := by
  intro x
  have hd := (j.hasFirst (-x)).comp x ((hasDerivAt_id x).neg)
  change HasDerivAt (fun u => F (-u)) _ _ at hd
  rw [funext hF] at hd
  have h := hd.unique (j.hasFirst x)
  change j.first (-x)*(-1) = j.first x at h
  linarith only [h]

theorem conditionalSquareEndRate_even (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q u : Paper.Overlap)
    (hqu : q ≤ u) : Function.Even (conditionalSquareEndRate β μ q u) := by
  have hH := parisiHessian_even_field β hβ μ u
  have hEq : conditionalSquareEndRate β μ q u = scalarTransitionExpectation β μ q u hqu
      (fun y => parisiHessian β μ (u,y)^2) := funext (compactTransition_of_le β μ hqu _)
  rw [hEq]
  exact scalarTransition_even β hβ μ q u hqu (hessianSquarePayoffJet β μ u).continuous.measurable
    (fun y => congrArg (fun z : ℝ => z^2) (hH y))

def signedSquareEndRate (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q u : Paper.Overlap) (y : ℝ) : ℝ :=
  ((hessianSquarePayoffJet β μ u).continuation β hβ μ q u).first y+
    parisiCDF μ q*scalarMagnetization β μ q y*conditionalSquareEndRate β μ q u y

theorem signedSquareEndRate_odd (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q u : Paper.Overlap)
    (hqu : q ≤ u) : Function.Odd (signedSquareEndRate β hβ μ q u) := by
  let j := (hessianSquarePayoffJet β μ u).continuation β hβ μ q u
  have hJ := j.first_odd_of_even (conditionalSquareEndRate_even β hβ μ q u hqu)
  intro y
  change j.first (-y)+parisiCDF μ q*scalarMagnetization β μ q (-y)*conditionalSquareEndRate β μ q u (-y) =
    -(j.first y+parisiCDF μ q*scalarMagnetization β μ q y*conditionalSquareEndRate β μ q u y)
  rw [hJ,conditionalSquareEndRate_even β hβ μ q u hqu]
  change _ + parisiCDF μ q*parisiGradient β μ (q,-y)*_ = _
  rw [parisiGradient_odd β hβ μ _ _ q.property]
  unfold scalarMagnetization
  ring

set_option maxHeartbeats 500000 in
private theorem signedSquareEndRate_uniform (β : ℝ) (hβ : β ≠ 0) :
    ∃ L : ℝ≥0, ∃ B : ℝ, ∀ (μ : Paper.ParisiMeasure) (q u : Paper.Overlap),
      LipschitzWith L (signedSquareEndRate β hβ μ q u) ∧ ∀ y, ‖signedSquareEndRate β hβ μ q u y‖ ≤ B := by
  let μ₀ : Paper.ParisiMeasure := diracOverlap 0 (by norm_num)
  let j₀ := (hessianSquarePayoffJet β μ₀ (0:Paper.Overlap)).continuation β hβ μ₀ 0 0
  let L := j₀.secondBound+j₀.bound+j₀.firstBound
  let B := (j₀.firstBound:ℝ)+j₀.bound
  refine ⟨L,B,?_⟩
  intro μ q u
  let j := (hessianSquarePayoffJet β μ u).continuation β hβ μ q u
  let m := magnetizationPayoffJet β μ q
  let A := parisiCDF μ q
  let P := conditionalSquareEndRate β μ q u
  have hA (y : ℝ) : ‖A*scalarMagnetization β μ q y‖ ≤ 1 := by
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ q)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ q)).trans (m.bounded y)
  have hH (y : ℝ) : ‖A*m.first y‖ ≤ 1 := by
    rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ q)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ q)).trans (m.firstBounded y)
  let D (y : ℝ) := j.second y+(A*m.first y)*P y+(A*scalarMagnetization β μ q y)*j.first y
  have hD (y : ℝ) : HasDerivAt (signedSquareEndRate β hβ μ q u) (D y) y := by
    have h := (j.hasSecond y).add (((m.hasFirst y).const_mul A).mul (j.hasFirst y))
    have he : D y = j.second y+((A*m.first y)*P y+(A*scalarMagnetization β μ q y)*j.first y) :=
      add_assoc _ _ _
    rw [he]
    exact h
  have hb (y : ℝ) : ‖D y‖ ≤ (L:ℝ) := by
    unfold D L
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul,NNReal.coe_add]
    have hA₀ : ‖A‖ = A := Real.norm_of_nonneg (parisiCDF_nonneg μ q)
    rw [hA₀]
    have h₁ : A*‖m.first y‖*‖P y‖ ≤ j.bound := by
      simpa only [norm_mul,hA₀] using (mul_le_of_le_one_left (norm_nonneg (P y)) (hH y)).trans (j.bounded y)
    have h₂ : A*‖scalarMagnetization β μ q y‖*‖j.first y‖ ≤ j.firstBound := by
      simpa only [norm_mul,hA₀] using (mul_le_of_le_one_left (norm_nonneg (j.first y)) (hA y)).trans (j.firstBounded y)
    exact add_le_add (add_le_add (j.secondBounded y) h₁) h₂
  refine ⟨?_,?_⟩
  · apply lipschitzWith_of_nnnorm_deriv_le (fun y => (hD y).differentiableAt)
    intro z
    change ‖deriv (signedSquareEndRate β hβ μ q u) z‖ ≤ (L:ℝ)
    rw [(hD z).deriv]
    exact hb z
  · intro z
    change ‖j.first z+(A*scalarMagnetization β μ q z)*P z‖ ≤ (j.firstBound:ℝ)+j.bound
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (j.firstBounded z)
      ((mul_le_of_le_one_left (norm_nonneg _) (hA z)).trans (j.bounded z))

theorem scalarEarlier_oneInside_endRate_price (β : ℝ) (hβ : β ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) (q u : Paper.Overlap), q ≤ u →
      |∫ ω, scalarPathMagnetization β μ q ω *
          (β^2*signedSquareEndRate β hβ μ q u (scalarField β μ q ω)) ∂canonicalBrownianMeasure|
        ≤ K*((q:ℝ)+parisiCDF μ q) := by
  obtain ⟨L,B,h⟩ := signedSquareEndRate_uniform β hβ
  let K := β^2*(L:ℝ)*Real.exp (β^2)*scalarFieldSquareConstant β
  have hK : 0 ≤ K := by unfold K scalarFieldSquareConstant; positivity
  refine ⟨K,hK,?_⟩
  intro μ q u hqu
  obtain ⟨hLp,hb⟩ := h μ q u
  have hp := scalarLeadingOdd_price β hβ μ (p := q) (q := q) le_rfl
    (signedSquareEndRate_odd β hβ μ q u hqu) hLp hb
  simp_rw [show ∀ ω : Paper.BrownianSample,
    scalarPathMagnetization β μ q ω * (β^2*signedSquareEndRate β hβ μ q u (scalarField β μ q ω)) =
      β^2*(scalarPathMagnetization β μ q ω * signedSquareEndRate β hβ μ q u (scalarField β μ q ω)) by intro; ring]
  rw [integral_const_mul,abs_mul,abs_of_nonneg (sq_nonneg β)]
  exact ((mul_le_mul_of_nonneg_left hp (sq_nonneg β)).trans_eq (by
    show _ = K*(q:ℝ); unfold K; ring)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (parisiCDF_nonneg μ q)) hK)

theorem scalarEarlier_twoOutside_endRate_price (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q u : Paper.Overlap) :
    |∫ ω, (scalarPathMagnetization β μ q ω)^2 *
        (β^2*conditionalSquareEndRate β μ q u (scalarField β μ q ω)) ∂canonicalBrownianMeasure| ≤
      β^2*scalarFieldSquareConstant β*(q:ℝ) := by
  have hq := scalarField_secondMoment β hβ μ q
  have hbounded (z : ℝ) : |conditionalSquareEndRate β μ q u z| ≤ 1 := by
    rw [←Real.norm_eq_abs,conditionalSquareEndRate]
    apply compactTransition_bound
    intro x
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_parisiHessian_le_one_all β μ _)
  have h (ω : Paper.BrownianSample) :
      |(scalarPathMagnetization β μ q ω)^2 *
        (β^2*conditionalSquareEndRate β μ q u (scalarField β μ q ω))| ≤ β^2*(scalarField β μ q ω)^2 := by
    have hM := magField_le_abs β hβ μ q (scalarField β μ q ω)
    change |parisiGradient β μ (q,scalarField β μ q ω)| ≤ |scalarField β μ q ω| at hM
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg β)]
    have hm := pow_le_pow_left₀ (abs_nonneg _) hM 2
    rw [sq_abs,sq_abs] at hm
    have hh : β^2*|conditionalSquareEndRate β μ q u (scalarField β μ q ω)| ≤ β^2 :=
      (mul_le_mul_of_nonneg_left (hbounded _) (sq_nonneg β)).trans_eq (mul_one _)
    exact (mul_le_mul hm hh (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (sq_nonneg _)).trans_eq (mul_comm _ _)
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hq.1.const_mul (β^2)) (.of_forall h)).trans ?_)
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq.2 (sq_nonneg β)

theorem scalarEarlier_twoOdd_price (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) {F G : ℝ → ℝ} {L M : ℝ≥0}
    (hF₀ : Function.Odd F) (hG₀ : Function.Odd G) (hF : LipschitzWith L F) (hG : LipschitzWith M G) :
    |∫ ω, F (scalarField β μ q ω)*G (scalarField β μ q ω) ∂canonicalBrownianMeasure| ≤
      L*M*scalarFieldSquareConstant β*(q:ℝ) := by
  have hq := scalarField_secondMoment β hβ μ q
  have hF' (x : ℝ) : |F x| ≤ L*|x| := by
    simpa only [Real.dist_eq,hF₀.map_zero,sub_zero] using hF.dist_le_mul x 0
  have hG' (x : ℝ) : |G x| ≤ M*|x| := by
    simpa only [Real.dist_eq,hG₀.map_zero,sub_zero] using hG.dist_le_mul x 0
  have hw (ω : Paper.BrownianSample) :
      |F (scalarField β μ q ω)*G (scalarField β μ q ω)| ≤ (L:ℝ)*M*(scalarField β μ q ω)^2 := by
    rw [abs_mul]
    refine (mul_le_mul (hF' _) (hG' _) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [←sq_abs]
    ring
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hq.1.const_mul ((L:ℝ)*M)) (.of_forall hw)).trans ?_)
  rw [integral_const_mul,mul_assoc ((L:ℝ)*M)]
  exact mul_le_mul_of_nonneg_left hq.2 (by positivity)

end
end SKSharp.Scalar
