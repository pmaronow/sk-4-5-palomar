module
public import ShortThermalActualReassembly

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000

private theorem laterPieces_measurable (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (p : Level) :
    Measurable (laterCovariance D p) ∧ Measurable (fun q => residualCovariance D p q q) := by
  have hJoint : Continuous (fun q : Level => (p,q)) := continuous_const.prodMk continuous_id
  constructor
  · have hY : Continuous (fun z : Level × Level => laterCovariance D z.1 z.2) :=
      laterCovariance_continuous D hN hρ
    have hS := hY.comp hJoint
    exact hS.measurable
  · have hJ := residualCovariance_continuous D hN hρ
    have hT : Continuous (fun q : Level => (p,q,q)) := continuous_const.prodMk (continuous_id.prodMk continuous_id)
    have hS := hJ.comp hT
    exact hS.measurable

set_option backward.isDefEq.respectTransparency false in
theorem laterOldNewTerm_integrableOn (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {β : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (p : Level) :
    IntegrableOn (fun q => thermalA D β p q*laterOldNew D p q) (Ioi p) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let A := thermalA D β p
  let Y := laterCovariance D p
  let J := fun q => residualCovariance D p q q
  obtain ⟨hY,hJ⟩ := laterPieces_measurable D hN hρ p
  have hA : Measurable A := measurable_tail_section (thermalA_measurable D β hβ hφ) p
  have hm : Measurable (fun q => A q*(Y q-J q)) := hA.mul (hY.sub hJ)
  have hi : IntegrableOn (fun q => A q*(Y q-J q)) (Ioi p) ν :=
    integrableOn_tail_of_bound p _ hm 12 (fun q _ => by
      rw [abs_mul]
      exact (mul_le_mul (thermalA_abs_le D β p q)
        ((abs_sub _ _).trans (by
          have hy : |Y q| ≤ 8 := laterCovariance_abs_bound D p q
          have hj : |J q| ≤ 4 := residualCovariance_abs_bound D p q q
          linarith only [hy,hj]))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hEq (q : Level) (hq : q ∈ Ioi p) : A q*(Y q-J q) = A q*laterOldNew D p q :=
    congrArg (fun x : ℝ => A q*x) (laterOldNew_eq D hN hρ hq.le).symm
  exact IntegrableOn.congr_fun hi hEq measurableSet_Ioi

set_option backward.isDefEq.respectTransparency false in
theorem laterTieTerm_integrableOn (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {β : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (p : Level) :
    IntegrableOn (fun q : Level => cdf D q/2*(thermalB D β p q*centeredCovariance D p q)) (Ioi p) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let K := signedTripleConstant β
  let B := thermalB D β p
  let Y := laterCovariance D p
  let J := fun q => residualCovariance D p q q
  have hK := signedTripleConstant_nonneg β
  obtain ⟨hY,hJ⟩ := laterPieces_measurable D hN hρ p
  have hB : Measurable B := measurable_tail_section (thermalB_measurable D β hβ hφ) p
  have hCDF : Measurable (fun q : Level => cdf D q) := (Paper.parisiCDF_measurable _).comp measurable_subtype_coe
  have hm : Measurable (fun q : Level => cdf D q/2*(B q*(Y q-2*J q))) :=
    (hCDF.div_const 2).mul (hB.mul (hY.sub (measurable_const.mul hJ)))
  have hi : IntegrableOn (fun q : Level => cdf D q/2*(B q*(Y q-2*J q))) (Ioi p) ν := by
    apply integrableOn_tail_of_bound p _ hm (8*K)
    intro q hq
    have ha : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
    have hdiv : 0 ≤ cdf D q/2 := div_nonneg ha (by norm_num)
    rw [abs_mul,abs_mul,abs_of_nonneg hdiv]
    have cdf' : cdf D q/2 ≤ (1:ℝ)/2 := div_le_div_of_nonneg_right (Paper.parisiCDF_le_one _ _) (by norm_num)
    have hB' : |B q| ≤ K := (thermalB_abs_le D β hβ hφ hq.le).trans
      (mul_le_of_le_one_right hK (varianceMap D p).property.2)
    have hJ' : |Y q-2*J q| ≤ 16 := (abs_sub _ _).trans (by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      have hy : |Y q| ≤ 8 := laterCovariance_abs_bound D p q
      have hj : |J q| ≤ 4 := residualCovariance_abs_bound D p q q
      linarith only [hy,hj])
    exact (mul_le_mul cdf' (mul_le_mul hB' hJ' (abs_nonneg _) hK) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num)).trans_eq (by ring)
  have hEq (q : Level) (hq : q ∈ Ioi p) :
      cdf D q/2*(B q*(Y q-2*J q)) = cdf D q/2*(B q*centeredCovariance D p q) :=
    congrArg (fun x : ℝ => cdf D q/2*(B q*x)) (centeredCovariance_eq D hN hρ hq.le).symm
  exact IntegrableOn.congr_fun hi hEq measurableSet_Ioi

set_option backward.isDefEq.respectTransparency false in
theorem thermalLaterPair_integrableOn (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {β : ℝ} (hβ : β ≠ 0) (hφ : Monotone (varianceMap D)) (p : Level) :
    IntegrableOn (thermalLaterPair D β p) (Ioi p) (freeMeasure D) := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hCDF : Measurable (fun q : Level => cdf D q) := (Paper.parisiCDF_measurable _).comp measurable_subtype_coe
  have hm := laterResponse_triangle_measurable D hN hρ ν (fun q => cdf D q)
    (thermalA D β) (thermalB D β) (thermalC D β) (fun _ => 1) hCDF
    (thermalA_measurable D β hβ hφ) (thermalB_measurable D β hβ hφ)
    (thermalC_measurable D β hβ hφ) measurable_const
  let F := fun q : Level => responseTriangle.indicator (fun z => (1:ℝ)*thermalLaterPair D β z.1 z.2) (p,q)
  have hM : Measurable F := measurable_tail_section hm p
  have hi : IntegrableOn F (Ioi p) ν := by
    apply integrableOn_tail_of_bound p _ hM (12+32*signedTripleConstant β)
    intro q hq
    unfold F
    rw [indicator_of_mem (show (p,q) ∈ responseTriangle from hq),one_mul]
    exact thermalLaterPair_abs_le D β hN hρ hβ hφ hq.le
  exact hi.congr_fun (fun q hq => by
    unfold F
    rw [indicator_of_mem (show (p,q) ∈ responseTriangle from hq),one_mul]) measurableSet_Ioi

end
end SKSharp.Thermal
