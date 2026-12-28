module
public import WeakClock
public import EnergyThermalWeightedPairMeasurable
public import EnergyThermalOrderedIntegral

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def weightedLaterResidualKernel (D : Trial) (p q : Level) (H : Sample D → ℝ) : ℝ :=
  let β := thermalBeta D
  let X := weightedLaterResidual D p q H
  (thermalA D β p q-cdf D q*thermalB D β p q)*X +
    ∫ u in Ioi q, thermalC D β p q u*(weightedLaterProjected D p q u H-2*X) ∂freeMeasure D

def weightedLaterPlant (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  ∫ q in Ioi p, laterScalarWeight D (thermalBeta D) p q*weightedLaterCov D p q H ∂freeMeasure D

def weightedLaterTwig (D : Trial) (p : Level) (H : Sample D → ℝ) : ℝ :=
  (1/2:ℝ)*(∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D (thermalBeta D) p t q*prefixTwig D p t q H
    ∂freeMeasure D ∂freeMeasure D)

private theorem thermalLater_weighted_algebra (D : Trial) (clock : WeakClock D)
    (p : Level) {q : Level} (hpq : p ≤ q) (H : Sample D → ℝ)
    (hV : Continuous (fun z : Level × Level => weightedLaterProjected D p z.1 z.2 H))
    {N : ℝ} (hVb : ∀ u, |weightedLaterProjected D p q u H| ≤ N) :
    let β := thermalBeta D
    let ν := freeMeasure D
    let Y := weightedLaterCov D p q H
    let X := weightedLaterResidual D p q H
    let V := fun u => weightedLaterProjected D p q u H
    let a := thermalA D β p q
    let b := cdf D q/2*thermalB D β p q
    let c := thermalC D β p q
    (-a*(Y-X)+b*(Y-2*X)+(∫ u in Ioi q, c u*(Y-2*X+V u) ∂ν) =
      laterScalarWeight D β p q*Y + weightedLaterResidualKernel D p q H) := by
  intro β ν Y X V a b c
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hβ := (thermalBeta_pos D clock).ne'
  have hφ := clock.2.2.2.2.1
  have hc := thermalC_integrableOn D β hβ hφ.monotone hpq
  have hCm : Measurable c :=
    measurable_tail_section (thermalC_measurable D β hβ hφ.monotone) (p,q)
  have hJ : Continuous (fun u : Level => (q,u)) := continuous_const.prodMk continuous_id
  have hm : Measurable V := (hV.comp hJ).measurable
  have hB := signedTripleConstant_nonneg β
  have hi : IntegrableOn (fun u => c u*(V u-2*X)) (Ioi q) ν := by
    refine integrableOn_tail_of_bound q _ (hCm.mul (hm.sub_const _))
      (signedTripleConstant β*(N+|2*X|)) fun u hu => ?_
    rw [abs_mul]
    have hC := (thermalC_abs_le D β hβ hφ.monotone hpq hu.le).trans
      (mul_le_of_le_one_right hB (varianceMap D p).property.2)
    exact mul_le_mul hC ((abs_sub _ _).trans (add_le_add (hVb u) le_rfl)) (abs_nonneg _) hB
  have hInt : (∫ u in Ioi q, c u*(Y-2*X+V u) ∂ν) =
      Y*(∫ u in Ioi q, c u ∂ν)+(∫ u in Ioi q, c u*(V u-2*X) ∂ν) := by
    calc
      _ = ∫ u in Ioi q, Y*c u+c u*(V u-2*X) ∂ν :=
        setIntegral_congr_fun measurableSet_Ioi (fun u _ => by ring)
      _ = _ := (integral_add (hc.const_mul Y) hi).trans
        (congrArg (fun z => z+(∫ u in Ioi q, c u*(V u-2*X) ∂ν)) (integral_const_mul _ _))
  have hBal := thermalBalance D β hβ hφ hpq
  rw [hInt]
  unfold weightedLaterResidualKernel laterScalarWeight
  change _ = (-thermalH D β p q-b)*Y +
    ((a-cdf D q*thermalB D β p q)*X+(∫ u in Ioi q, c u*(V u-2*X) ∂ν))
  have hbb : 2*b = cdf D q*thermalB D β p q := by unfold b; ring
  have hb : a-2*b-(∫ u in Ioi q, c u ∂ν) = thermalH D β p q := by
    rw [hbb]
    exact hBal
  rw [← hb,← hbb]
  ring

private theorem weightedLater_third_integrable (D : Trial) (clock : WeakClock D)
    (p : Level) (Y X : Level → ℝ) (V : Level → Level → ℝ)
    (hY : Measurable Y) (hX : Measurable X) (hV : Measurable (Function.uncurry V))
    {KY KX KV : ℝ} (hKY : 0 ≤ KY) (hKX : 0 ≤ KX) (hKV : 0 ≤ KV)
    (hbY : ∀ q, |Y q| ≤ KY) (hbX : ∀ q, |X q| ≤ KX) (hbV : ∀ q u, |V q u| ≤ KV) :
    IntegrableOn (fun q => ∫ u in Ioi q, thermalC D (thermalBeta D) p q u*(Y q-2*X q+V q u) ∂freeMeasure D)
      (Ioi p) (freeMeasure D) := by
  let ν := freeMeasure D
  let β := thermalBeta D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let F := fun z : Level × Level => thermalC D β p z.1 z.2*(Y z.1-2*X z.1+V z.1 z.2)
  let K := signedTripleConstant β
  have hK : 0 ≤ K := signedTripleConstant_nonneg β
  have hβ := (thermalBeta_pos D clock).ne'
  have hφ := clock.2.2.2.2.1.monotone
  have hT : Measurable (fun z : Level × Level => thermalC D β p z.1 z.2) := by
    have hm : Measurable (fun z : Level × Level => ((p,z.1),z.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hp := (thermalC_measurable D β hβ hφ).comp hm
    exact hp
  have hf : Measurable F := hT.mul (((hY.comp measurable_fst).sub ((hX.comp measurable_fst).const_mul 2)).add hV)
  refine integrableOn_after_of_abs_bound (ν:=ν) (f:=fun q u => F (q,u)) measurableSet_Ioi hf
    (show 0 ≤ K*(KY+2*KX+KV) by positivity) fun q hq u hu => ?_
  unfold F
  rw [abs_mul]
  have hC := (thermalC_abs_le D β hβ hφ hq.le hu.le).trans
    (mul_le_of_le_one_right hK (varianceMap D p).property.2)
  have hA : |Y q-2*X q+V q u| ≤ KY+2*KX+KV := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hbY q) ?_)) (hbV q u))
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    exact mul_le_mul_of_nonneg_left (hbX q) (by norm_num)
  exact mul_le_mul hC hA (abs_nonneg _) hK

theorem thermalLaterWeighted_div_two_eq (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) (p : Level) {H : Sample D → ℝ}
    (hH : Measurable[brownianPast D p] H) {K : ℝ} (hK : 0 ≤ K)
    (hHb : ∀ᵐ ω ∂physicalLaw D, ‖H ω‖ ≤ K) :
    thermalLaterWeighted D p H/2 =
      weightedLaterPlant D p H+weightedLaterTwig D p H+
      ∫ q in Ioi p, weightedLaterResidualKernel D p q H ∂freeMeasure D := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let β := thermalBeta D
  let Y := fun q : Level => weightedLaterCov D p q H
  let X := fun q : Level => weightedLaterResidual D p q H
  let V := fun q u : Level => weightedLaterProjected D p q u H
  let a := thermalA D β p
  let b := fun q : Level => cdf D q/2*thermalB D β p q
  let c := thermalC D β p
  let F := fun q => a q*(Y q-X q)
  let G := fun q => b q*(Y q-2*X q)
  let T := fun q => ∫ u in Ioi q, c q u*(Y q-2*X q+V q u) ∂ν
  let P := fun q => laterScalarWeight D β p q*Y q
  have hβ := (thermalBeta_pos D clock).ne'
  have hφ := clock.2.2.2.2.1.monotone
  have hM : Measurable H := hH.mono (vectorSpinPast_le _ _) le_rfl
  have hI := (rawPrefixWeight_memLp D hN ht hH hHb).1
  obtain ⟨hY,hX,hV⟩ := weightedLater_components D hN ht p hK hHb hI
  have hYb (q : Level) : |Y q| ≤ 2*K*4 :=
    weightedPathPair_bound D p hK hHb (planted_abs_le D q)
  have hXb (q : Level) : |X q| ≤ 2*K*2 :=
    weightedPathPair_bound D p hK hHb (directionBound D q q)
  have hVb (q u : Level) : |V q u| ≤ 2*K*4 :=
    weightedPathPair_bound D p hK hHb (fun ω => (abs_sub _ _).trans
      ((add_le_add (directionBound D q q ω) (directionBound D q u ω)).trans_eq (by norm_num)))
  have ha : Measurable a := measurable_tail_section (thermalA_measurable D β hβ hφ) p
  have hB : Measurable (thermalB D β p) := measurable_tail_section (thermalB_measurable D β hβ hφ) p
  have ha' : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hb : Measurable b := (ha'.div_const 2).mul hB
  have hF : IntegrableOn F (Ioi p) ν := by
    refine integrableOn_tail_of_bound p F (ha.mul (hY.measurable.sub hX.measurable)) (12*K) fun q _ => ?_
    have hA : |Y q-X q| ≤ 12*K :=
      (abs_sub _ _).trans ((add_le_add (hYb q) (hXb q)).trans_eq (by ring))
    unfold F
    rw [abs_mul]
    exact (mul_le_mul (thermalA_abs_le D β p q) hA (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hKβ := signedTripleConstant_nonneg β
  have hG : IntegrableOn G (Ioi p) ν := by
    refine integrableOn_tail_of_bound p G (hb.mul (hY.measurable.sub (hX.measurable.const_mul 2)))
      (8*K*signedTripleConstant β) fun q hq => ?_
    have hb₀ : 0 ≤ cdf D q/2 := div_nonneg (Paper.parisiCDF_nonneg _ _) (by norm_num)
    have hb₁ : cdf D q/2 ≤ 1/2 := div_le_div_of_nonneg_right (Paper.parisiCDF_le_one _ _) (by norm_num)
    have hA := (thermalB_abs_le D β hβ hφ hq.le).trans (mul_le_of_le_one_right hKβ (varianceMap D p).property.2)
    have hB : |Y q-2*X q| ≤ 16*K := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      nlinarith only [hYb q,hXb q]
    unfold G b
    rw [abs_mul,abs_mul,abs_of_nonneg hb₀]
    exact (mul_le_mul (mul_le_mul hb₁ hA (abs_nonneg _) (by norm_num)) hB (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hT : IntegrableOn T (Ioi p) ν :=
    weightedLater_third_integrable D clock p Y X V hY.measurable hX.measurable hV.measurable
      (by positivity) (by positivity) (by positivity) hYb hXb hVb
  let S := laterScalarConstant β+signedTripleConstant β/2
  have hS : 0 ≤ S := by unfold S; positivity [laterScalarConstant_nonneg β]
  have hPI : IntegrableOn P (Ioi p) ν := by
    refine integrableOn_tail_of_bound p P ((laterScalarWeight_measurable D β hβ hφ p).mul hY.measurable)
      (S*(2*K*4)) fun q hq => ?_
    unfold P
    rw [abs_mul]
    exact mul_le_mul ((laterScalarWeight_abs_le D β hβ hφ hq.le).trans
      (mul_le_of_le_one_right hS (varianceMap D p).property.2)) (hYb q) (abs_nonneg _) hS
  have hEq (q : Level) (hq : q ∈ Ioi p) :
      -F q+G q+T q = P q+weightedLaterResidualKernel D p q H := by
    have h := thermalLater_weighted_algebra D clock p hq.le H hV (hVb q)
    unfold F
    rw [← neg_mul]
    exact h
  let W := fun q : Level => weightedLaterResidualKernel D p q H
  have hWI : IntegrableOn W (Ioi p) ν := by
    refine (((hF.neg.add hG).add hT).sub hPI).congr_fun ?_ measurableSet_Ioi
    intro q hq
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,hEq q hq,add_sub_cancel_left,W]
  have hi :
      -(∫ q in Ioi p, F q ∂ν)+(∫ q in Ioi p, G q ∂ν)+(∫ q in Ioi p, T q ∂ν) =
        (∫ q in Ioi p, P q ∂ν)+(∫ q in Ioi p, W q ∂ν) := by
    calc
      _ = ∫ q in Ioi p, -F q+G q+T q ∂ν := by
        symm
        calc
          _ = (∫ q in Ioi p, -F q+G q ∂ν)+(∫ q in Ioi p, T q ∂ν) :=
            integral_add (hF.neg.add hG) hT
          _ = ((∫ q in Ioi p, -F q ∂ν)+(∫ q in Ioi p, G q ∂ν))+(∫ q in Ioi p, T q ∂ν) :=
            congrArg (fun a : ℝ => a+(∫ q in Ioi p, T q ∂ν)) (integral_add hF.neg hG)
          _ = _ := by rw [integral_neg]
      _ = ∫ q in Ioi p, P q+W q ∂ν := setIntegral_congr_fun measurableSet_Ioi hEq
      _ = _ := integral_add hPI hWI
  have hOld : (∫ q in Ioi p, thermalA D β p q*prefixOldNew D p q H ∂ν) =
      ∫ q in Ioi p, F q ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q _
    simp only [prefixOldNew_split D hN ht p q hM hI,F,a,Y,X]
  have hTie : (∫ q in Ioi p, cdf D q*(thermalB D β p q*prefixParallel D p q q H) ∂ν) =
      2*(∫ q in Ioi p, G q ∂ν) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q _
    change cdf D q*(thermalB D β p q*prefixParallel D p q q H) = 2*G q
    rw [prefixParallel_split D hN ht p (le_rfl (a:=q)) hM hI]
    have h0 : weightedLaterProjected D p q q H = 0 := by
      unfold weightedLaterProjected weightedPathPair longitudinalResidual
      simp only [sub_self,mul_zero,integral_zero]
    simp only [h0,add_zero,G,b,Y,X]
    ring
  have hPar : (∫ q in Ioi p, ∫ u in Ioi q, thermalC D β p q u*prefixParallel D p q u H ∂ν ∂ν) =
      ∫ q in Ioi p, T q ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q _
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [prefixParallel_split D hN ht p hu.le hM hI,c,Y,X,V]
  change ((-2)*(∫ q in Ioi p, thermalA D β p q*prefixOldNew D p q H ∂ν)+
    2*(∫ q in Ioi p, ∫ u in Ioi q, thermalC D β p q u*prefixParallel D p q u H ∂ν ∂ν)+
    (∫ t in Ioi p, ∫ q in Ioi t, twigScalarWeight D β p t q*prefixTwig D p t q H ∂ν ∂ν)+
    (∫ q in Ioi p, cdf D q*(thermalB D β p q*prefixParallel D p q q H) ∂ν))/2 = _
  rw [hOld,hTie,hPar]
  have hW : (∫ q in Ioi p, W q ∂ν) = ∫ q in Ioi p, weightedLaterResidualKernel D p q H ∂freeMeasure D := rfl
  rw [← hW]
  change _ = (∫ q in Ioi p, P q ∂ν)+weightedLaterTwig D p H+(∫ q in Ioi p, W q ∂ν)
  unfold weightedLaterTwig
  linarith only [hi]

end
end SKSharp.Energy
