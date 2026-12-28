module
public import UQExteriorCovariance
public import MovingVariation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical InnerProductSpace Topology

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

private theorem partner_condExp_zero (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (p : Level) (σ : Configuration D.N) :
    (Path.law D)[(fun ω => Path.partner D p (ω,σ))|Path.past D p] =ᵐ[Path.law D] 0 := by
  let P := Path.law D
  let c := innerSL ℝ (Path.unitSpin D σ)
  let f := c ∘ Path.spin D
  let g := c ∘ Path.x D p
  have hS : Integrable (Path.spin D) P :=
    Integrable.of_bound (Energy.spin_measurable D).aestronglyMeasurable 1
      (.of_forall fun ω => (Path.spinNorm D ω).le)
  have hX : Integrable (Path.x D p) P :=
    Integrable.of_bound (Path.xMeas hN hρ p).aestronglyMeasurable 1
      (.of_forall fun ω => Path.meanNorm D p ω)
  have hF : Integrable f P := c.integrable_comp hS
  have hG : Integrable g P := c.integrable_comp hX
  have he : (fun ω => Path.partner D p (ω,σ)) = f - g := by
    funext ω
    unfold Path.partner Path.residual
    rw [inner_sub_right]
    rfl
  have hP : P[f|Path.past D p] =ᵐ[P] g :=
    (c.comp_condExp_comm (m := Path.past D p) hS).symm.trans
      ((Energy.spin_condExp D hN hρ p).fun_comp c)
  have hKnown : StronglyMeasurable[Path.past D p] g :=
    c.continuous.comp_stronglyMeasurable (Energy.x_past D hN hρ p).stronglyMeasurable
  rw [he]
  filter_upwards [condExp_sub hF hG (Path.past D p),hP] with ω hω hφ
  change P[f-g|Path.past D p] ω = (0:ℝ)
  rw [hω,Pi.sub_apply,hφ,condExp_of_stronglyMeasurable (Path.pastLe hN hρ p) hKnown hG,sub_self]

private theorem partner_memLp (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (z p : Level) : MemLp (Path.partner D p) ⊤ (Path.branchLaw D z) :=
  MemLp.of_bound (Energy.partner_measurable D p hN hρ).aestronglyMeasurable 2
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (Energy.partner_abs_le D p x))

private theorem terminalIncrement_partner_orthogonal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hz : z ≤ p) (hqp : q ≤ p) :
    (∫ x, terminalIncrement D q p x*Path.partner D p x ∂Path.branchLaw D z) = 0 := by
  let P := Path.law D
  let B := Path.branchLaw D z
  let W := terminalIncrement D q p
  let X := Path.partner D p
  have hW : MemLp W ⊤ B :=
    MemLp.of_bound (terminalIncrement_measurable D hN hρ q p).aestronglyMeasurable 2
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (terminalIncrement_abs_le D q p x))
  have hi : Integrable (fun x => W x*X x) B :=
    (Delay.bounded_mul hW (partner_memLp D hN hρ z p)).integrable le_top
  rw [Measure.integral_compProd hi]
  change (∫ ω, Path.read D z (fun x => W x*X x) ω ∂P) = 0
  simp_rw [Path.read_sum,← mul_assoc]
  let A (σ : Configuration D.N) (ω : Path.Point D) := Path.weight D z σ ω * W (ω,σ)
  have hA (σ : Configuration D.N) : StronglyMeasurable[Path.past D p] (A σ) := by
    let _ : MeasurableSpace (Path.Point D) := Path.past D p
    have hx := (Energy.x_past D hN hρ p).sub ((Energy.x_past D hN hρ q).mono (Path.pastMono D hqp) le_rfl)
    have hw : Measurable (fun ω => W (ω,σ)) := hx.inner (measurable_const (a := Path.unitSpin D σ))
    exact ((Path.weight_known hN hρ z σ).mono (Path.pastMono D hz)).mul hw.stronglyMeasurable
  have hAB (σ : Configuration D.N) : MemLp (A σ) ⊤ P := by
    apply Delay.bounded_mul (Path.weight_bound D z σ)
    exact MemLp.of_bound ((terminalIncrement_measurable D hN hρ q p).comp measurable_prodMk_right).aestronglyMeasurable
      2 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (terminalIncrement_abs_le D q p (ω,σ)))
  have hX (σ : Configuration D.N) : MemLp (fun ω => X (ω,σ)) ⊤ P :=
    MemLp.of_bound ((Energy.partner_measurable D p hN hρ).comp measurable_prodMk_right).aestronglyMeasurable
      2 (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (Energy.partner_abs_le D p (ω,σ)))
  change (∫ ω, ∑ σ, A σ ω * X (ω,σ) ∂P) = 0
  rw [integral_finsetSum _ (fun σ _ => (Delay.bounded_mul (hAB σ) (hX σ)).integrable le_top)]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Delay.pull (Path.pastLe hN hρ p) (hA σ) (hAB σ) (hX σ)]
  apply integral_eq_zero_of_ae
  exact (partner_condExp_zero D hN hρ p σ).mono fun ω hw => by
    change A σ ω * P[(fun u => X (u,σ))|Path.past D p] ω = 0
    rw [show P[(fun u => X (u,σ))|Path.past D p] ω = (0:ℝ) from hw,mul_zero]

def exteriorResidualEnergy (D : Trial) (z p : Level) : ℝ :=
  ∫ x, (Path.partner D p x)^2 ∂Path.branchLaw D z

theorem exteriorResidualEnergy_nonneg (D : Trial) (z p : Level) :
    0 ≤ exteriorResidualEnergy D z p :=
  integral_nonneg fun _ => sq_nonneg _

theorem terminalIncrement_energy_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hzq : z ≤ q) (hqp : q ≤ p) :
    (∫ x, (terminalIncrement D q p x)^2 ∂Path.branchLaw D z) =
      exteriorResidualEnergy D z q-exteriorResidualEnergy D z p := by
  let B := Path.branchLaw D z
  let E := terminalIncrement D q p
  let S := Path.partner D p
  let R := Path.partner D q
  have hE : MemLp E ⊤ B :=
    MemLp.of_bound (terminalIncrement_measurable D hN hρ q p).aestronglyMeasurable 2
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (terminalIncrement_abs_le D q p x))
  have hS : MemLp S ⊤ B := partner_memLp D hN hρ z p
  have he : Integrable (fun x => (E x)^2) B := (Power.boundedPow hE 2).integrable le_top
  have hs : Integrable (fun x => (S x)^2) B := (Power.boundedPow hS 2).integrable le_top
  have hCross : Integrable (fun x => E x*S x) B := (Delay.bounded_mul hE hS).integrable le_top
  have hExpand : (∫ x, (R x)^2 ∂B) = ∫ x, (E x)^2+(S x)^2+2*(E x*S x) ∂B := by
    apply integral_congr_ae
    exact .of_forall fun x => by
      change (R x)^2 = (E x)^2+(S x)^2+2*(E x*S x)
      unfold E
      rw [terminalIncrement_eq]
      unfold S R
      ring
  have hAdd := integral_add (he.add hs) (hCross.const_mul 2)
  simp only [Pi.add_apply] at hAdd
  have hZero : (∫ x,E x*S x ∂B) = 0 := terminalIncrement_partner_orthogonal D hN hρ (hzq.trans hqp) hqp
  rw [hAdd,integral_add he hs,integral_const_mul,hZero,mul_zero,add_zero] at hExpand
  change (∫ x,(E x)^2 ∂B) = (∫ x,(R x)^2 ∂B) - ∫ x,(S x)^2 ∂B
  linarith only [hExpand]

theorem exteriorResidualEnergy_continuous (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z : Level) :
    Continuous (exteriorResidualEnergy D z) := by
  unfold exteriorResidualEnergy
  apply continuous_of_dominated (bound := fun _ => (4:ℝ))
  · intro p
    exact ((Energy.partner_measurable D p hN hρ).pow_const 2).aestronglyMeasurable
  · intro p
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D p x) 2).trans_eq (by norm_num)
  · exact integrable_const _
  · exact .of_forall fun x => (continuous_const.inner (continuous_const.sub (Path.xCont hN hρ x.1))).pow 2

def exteriorEnergyClock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z : Level) :
    StieltjesFunction Level where
  toFun p := exteriorResidualEnergy D z z-exteriorResidualEnergy D z (max z p)
  mono' := fun q p hqp => by
    have h := terminalIncrement_energy_eq D hN hρ (le_max_left z q) (max_le_max_left z hqp)
    have hnn : 0 ≤ ∫ x, (terminalIncrement D (max z q) (max z p) x)^2 ∂Path.branchLaw D z :=
      integral_nonneg fun _ => sq_nonneg _
    rw [h] at hnn
    linarith only [hnn]
  right_continuous' := fun _ => (continuous_const.sub
    ((exteriorResidualEnergy_continuous D hN hρ z).comp (continuous_const.max continuous_id))).continuousWithinAt

theorem exteriorEnergyClock_mass (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z : Level) :
    (exteriorEnergyClock D hN hρ z).measure.real univ ≤ physicalThermalSquare D z := by
  rw [Moving.variation_mass]
  change exteriorResidualEnergy D z z-exteriorResidualEnergy D z (max z ⊤) -
    (exteriorResidualEnergy D z z-exteriorResidualEnergy D z (max z ⊥)) ≤ _
  rw [max_eq_right le_top,max_eq_left bot_le,sub_self,sub_zero]
  exact (sub_le_self _ (exteriorResidualEnergy_nonneg D z ⊤)).trans
    (Energy.retainedExterior_prediction_sq D hN hρ (le_rfl (a := z)))

theorem exteriorEnergyClock_Ioc (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hz : z ≤ q) (hqp : q ≤ p) :
    (exteriorEnergyClock D hN hρ z).measure.real (Ioc q p) =
      ∫ x, (terminalIncrement D q p x)^2 ∂Path.branchLaw D z := by
  let E := exteriorEnergyClock D hN hρ z
  rw [show exteriorEnergyClock D hN hρ z = E from rfl,measureReal_def,StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (E.mono hqp)),terminalIncrement_energy_eq D hN hρ hz hqp]
  change (exteriorResidualEnergy D z z-exteriorResidualEnergy D z (max z p)) -
    (exteriorResidualEnergy D z z-exteriorResidualEnergy D z (max z q)) = _
  rw [max_eq_right (hz.trans hqp),max_eq_right hz]
  ring

end
end SKSharp.UpperFlank
