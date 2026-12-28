module
public import WeakClock
public import EnergyThermalWeightedLater
public import EnergyThermalWeightedFieldReadout
public import EnergyThermalCutResidual
public import HeatFarFubini

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def weightedResidualCoeff (D : Trial) : ℝ := 1+4*signedTripleConstant (thermalBeta D)

theorem weightedLaterResidualKernel_abs_le (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (clock : WeakClock D) {p q : Level} (hpq : p ≤ q)
    {H : Sample D → ℝ} (hH : MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D))
    (hHp : StronglyMeasurable[Path.past D p] (fun ω : Path.Point D => H ω))
    (hH₀ : ∀ᵐ ω ∂Path.law D, 0 ≤ H ω) :
    |weightedLaterResidualKernel D p q H| ≤
      weightedResidualCoeff D*√(weightedLongitudinal D p H)*√(weightedLongitudinal D q H) := by
  let β := thermalBeta D
  let K := signedTripleConstant β
  let R := √(weightedLongitudinal D p H)*√(weightedLongitudinal D q H)
  have hK : 0 ≤ K := signedTripleConstant_nonneg β
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hβ := (thermalBeta_pos D clock).ne'
  have hφ := clock.2.2.2.2.1.monotone
  have hA := thermalA_abs_le D β p q
  have hB := (thermalB_abs_le D β hβ hφ hpq).trans (mul_le_of_le_one_right hK (varianceMap D p).property.2)
  have hAb : |thermalA D β p q-cdf D q*thermalB D β p q| ≤ 1+K := by
    refine (abs_sub _ _).trans (add_le_add hA ?_)
    have hn : 0 ≤ cdf D q := Paper.parisiCDF_nonneg _ _
    rw [abs_mul,abs_of_nonneg hn]
    exact (mul_le_mul (Paper.parisiCDF_le_one _ _) hB (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hX : |weightedLaterResidual D p q H| ≤ R := weighted_longitudinal_mul_abs_le D hN ht p q hH hH₀
  have hQ (u : Level) (hu : q ≤ u) : |weightedLaterProjected D p q u H| ≤ R := by
    rw [weightedLaterProjected_eq_condExp D hN ht p hu H]
    exact weighted_longitudinal_projected_mul_abs_le D hN ht p q u hH hH₀
      (hHp.mono (Path.pastMono D (hpq.trans hu)))
  have hT : |∫ u in Ioi q, thermalC D β p q u*
      (weightedLaterProjected D p q u H-2*weightedLaterResidual D p q H) ∂freeMeasure D| ≤ 3*K*R := by
    apply freeTail_abs_le D q (by positivity)
    intro u hu
    rw [abs_mul]
    have hC := (thermalC_abs_le D β hβ hφ hpq hu.le).trans (mul_le_of_le_one_right hK (varianceMap D p).property.2)
    have hB' : |weightedLaterProjected D p q u H-2*weightedLaterResidual D p q H| ≤ 3*R := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact (add_le_add (hQ u hu.le) (mul_le_mul_of_nonneg_left hX (by norm_num))).trans_eq (by ring)
    exact (mul_le_mul hC hB' (abs_nonneg _) hK).trans_eq (by ring)
  unfold weightedLaterResidualKernel
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul hAb hX (abs_nonneg _) (by positivity)) hT).trans_eq (by unfold weightedResidualCoeff R K β; ring)

theorem weightedLaterResidual_majorant {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (clock : WeakClock D)
    (p : X → Level) (H : X → Sample D → ℝ) {v C E J Q : ℝ}
    (hχ : χ.real univ ≤ 1) (hp : ∀ᵐ z ∂χ, p z ∈ cutoffBand v)
    (hH : Moving.Weight (Path.law D) χ (fun z (ω : Path.Point D) => H z ω) C E)
    (hRaw : ∀ᵐ z ∂χ, Measurable[brownianPast D (p z)] (H z))
    (hQ : (∫ q in cutoffBand v, longitudinal D q ∂freeMeasure D) ≤ Q)
    (hJ : Moving.Majorant χ (fun z => weightedLongitudinal D (p z) (H z)) J) :
    Moving.Majorant χ (fun z =>
      |∫ q in Ioi (p z), weightedLaterResidualKernel D (p z) q (H z) ∂freeMeasure D|)
      (weightedResidualCoeff D*(√J*√((C+1)*Q+4*E))) := by
  let ν := (freeMeasure D).restrict (cutoffBand v)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let f := fun z q => ((Ioi (p z)).indicator (fun q => weightedLaterResidualKernel D (p z) q (H z))) q
  have hK : 0 ≤ weightedResidualCoeff D := by unfold weightedResidualCoeff; positivity [signedTripleConstant_nonneg (thermalBeta D)]
  have h := weightedCutResidual_row_majorant D hN ht ν (SKSharp.Heat.Spine.freeReal_mass D Measure.restrict_le_self)
    p (fun z (ω : Path.Point D) => H z ω) hχ hH hK hQ hJ f ?_
  · refine h.mono ?_
    filter_upwards [hp] with z hz
    change |∫ q in Ioi (p z), weightedLaterResidualKernel D (p z) q (H z) ∂freeMeasure D| ≤ |∫ q, f z q ∂ν|
    unfold f
    rw [integral_indicator measurableSet_Ioi]
    have hEq : ν.restrict (Ioi (p z)) = (freeMeasure D).restrict (Ioi (p z)) := by
      have hx : Ioc (p z) (1:Level) = Ioi (p z) := Set.ext fun q => ⟨fun h => h.1,fun h => ⟨h,q.property.2⟩⟩
      rw [← hx]
      exact (freeTail_eq_cutoffTail D hz).trans (congrArg ((freeMeasure D).restrict) hx.symm)
    rw [hEq]
  · filter_upwards [hH.bounded,hRaw] with z hz hm
    refine .of_forall fun q => ?_
    by_cases hq : q ∈ Ioi (p z)
    · unfold f
      rw [indicator_of_mem hq]
      exact weightedLaterResidualKernel_abs_le D hN ht clock hq.le hz.1
        (hm.mono (rawPast_le D hN ht (p z)) le_rfl).stronglyMeasurable hz.2
    · unfold f
      rw [indicator_of_notMem hq,abs_zero]
      positivity

end
end SKSharp.Energy
