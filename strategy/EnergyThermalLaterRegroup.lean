module
public import ShortThermalLaterBlock
public import EnergyThermalTwig
public import EnergyThermalLaterIntegrable

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

theorem thermalLaterRaw_eq_pair_twig (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hφ : Monotone (varianceMap D)) (hβ : thermalBeta D ≠ 0) (p : Level) :
    thermalLaterRaw D p = 2*((∫ q in Ioi p, thermalLaterPair D (thermalBeta D) p q ∂freeMeasure D)+
      thermalTwigField D (thermalBeta D) p) := by
  let β := thermalBeta D
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let A := thermalA D β p
  let B := thermalB D β p
  let C := thermalC D β p
  let first := fun q => A q*laterOldNew D p q
  let tie := fun q : Level => cdf D q / 2 * (B q*centeredCovariance D p q)
  let later := fun q => ∫ u in Ioi q, C q u*laterTwoNew D p q u ∂ν
  have hF₁ : IntegrableOn first (Ioi p) ν := laterOldNewTerm_integrableOn D hN hρ hβ hφ p
  have hF₂ : IntegrableOn tie (Ioi p) ν := laterTieTerm_integrableOn D hN hρ hβ hφ p
  have hF₃ : IntegrableOn (thermalLaterPair D β p) (Ioi p) ν := thermalLaterPair_integrableOn D hN hρ hβ hφ p
  have he (q : Level) : thermalLaterPair D β p q = -first q+tie q+later q := by
    unfold thermalLaterPair laterResponse first tie later
    rw [neg_mul,mul_assoc]
  have hF₄ : IntegrableOn later (Ioi p) ν := IntegrableOn.congr_fun (hF₃.sub (hF₁.neg.add hF₂))
    (fun q _ => by rw [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,he,add_sub_cancel_left]) measurableSet_Ioi
  have hSum : (∫ q in Ioi p, thermalLaterPair D β p q ∂ν) =
      -(∫ q in Ioi p, first q ∂ν)+(∫ q in Ioi p, tie q ∂ν)+(∫ q in Ioi p, later q ∂ν) := by
    calc
      _ = ∫ q in Ioi p, (-first q+tie q)+later q ∂ν :=
        setIntegral_congr_fun measurableSet_Ioi (fun q _ => he q)
      _ = (∫ q in Ioi p, -first q+tie q ∂ν)+(∫ q in Ioi p, later q ∂ν) :=
        integral_add (hF₁.neg.add hF₂) hF₄
      _ = (-∫ q in Ioi p, first q ∂ν)+(∫ q in Ioi p, tie q ∂ν)+(∫ q in Ioi p, later q ∂ν) := by
        congr 1
        calc
          _ = (∫ q in Ioi p, -first q ∂ν)+(∫ q in Ioi p, tie q ∂ν) :=
            integral_add hF₁.neg hF₂
          _ = _ := congrArg (fun x : ℝ => x+(∫ q in Ioi p, tie q ∂ν)) (integral_neg _)
  have hTie : (∫ q in Ioi p, cdf D q*(B q*centeredCovariance D p q) ∂ν) = 2*(∫ q in Ioi p, tie q ∂ν) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun q => by unfold tie; ring)
  change (-2)*(∫ q in Ioi p, first q ∂ν) + 2*(∫ q in Ioi p, later q ∂ν) + _ +
    (∫ q in Ioi p, cdf D q*(B q*centeredCovariance D p q) ∂ν) = _
  rw [hSum,hTie]
  unfold thermalTwigField
  ring

end
end SKSharp.Thermal
