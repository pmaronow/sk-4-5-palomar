module
public import UQThermalPlacement

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

abbrev ExteriorSample (D : Trial) := Sample D × MomentBranch D

abbrev exteriorLaw (D : Trial) (q b : Level) : Measure (ExteriorSample D) :=
  physicalLaw D ⊗ₘ momentBranchKernel D q b

def continuingIncrement (D : Trial) (q p : Level) (ω : Sample D) : Field D.N :=
  Path.x D p ω-Path.x D q ω

def exteriorTerminalIncrement (D : Trial) (q p : Level) (x : ExteriorSample D) : ℝ :=
  ⟪continuingIncrement D q p x.1,Path.branchSpin D x.2⟫_ℝ

def exteriorMeanIncrement (D : Trial) (q p b : Level) (x : ExteriorSample D) : ℝ :=
  ⟪continuingIncrement D q p x.1,Path.branchMean D b x.2⟫_ℝ

def exteriorResidualIncrement (D : Trial) (q p b : Level) (x : ExteriorSample D) : ℝ :=
  ⟪continuingIncrement D q p x.1,Path.branchResidual D b x.2⟫_ℝ

private theorem continuingIncrement_meas (D : Trial) (q p : Level) :
    Measurable (continuingIncrement D q p) :=
  (raw_mean_measurable D p).sub (raw_mean_measurable D q)

private theorem continuingIncrement_bound (D : Trial) (q p : Level) (ω : Sample D) :
    ‖continuingIncrement D q p ω‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p ω) (Path.meanNorm D q ω)).trans_eq (by norm_num))

private theorem square_integrable_of_two_norms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {V W : Ω → E} (hV : Measurable V) (hW : Measurable W) {L B : ℝ}
    (hL : 0 ≤ L) (_hB : 0 ≤ B) (hVb : ∀ ω, ‖V ω‖ ≤ L) (hWb : ∀ ω, ‖W ω‖ ≤ B) :
    Integrable (fun ω => ⟪V ω,W ω⟫_ℝ^2) P := by
  refine Integrable.of_bound ((hV.inner hW).pow_const 2).aestronglyMeasurable (C := (L*B)^2)
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hVb ω) (hWb ω) (norm_nonneg _) hL)) 2

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem exterior_terminal_thermal (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p b : Level} (hqp : q ≤ p) (hqb : q ≤ b) :
    (∫ x, (exteriorTerminalIncrement D q p x)^2 ∂exteriorLaw D q b) ≤ 4*physicalThermalSquare D q := by
  let P := Path.law D
  let K := momentBranchKernel D q b
  let F := fun x : ExteriorSample D => (exteriorTerminalIncrement D q p x)^2
  let U := fun x : Path.Branch D => (terminalIncrement D q p x)^2
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel K := (Path.forkEntrance D hN hρ q b hqb).1
  have hFm : Measurable F := ((continuingIncrement_meas D q p).comp measurable_fst |>.inner
    ((Path.branchSpin_measurable D).comp measurable_snd)).pow_const 2
  have hFi : Integrable F (exteriorLaw D q b) := square_integrable_of_two_norms
    ((continuingIncrement_meas D q p).comp measurable_fst) ((Path.branchSpin_measurable D).comp measurable_snd)
    (by norm_num) zero_le_one (fun z => continuingIncrement_bound D q p z.1)
    (fun z => (Path.branchSpin_norm D z.2).le)
  have hU : Integrable U (Path.branchLaw D q) := by
    refine square_integrable_of_two_norms
      (((continuingIncrement_meas D q p).comp (Path.measurable_sample D)).comp measurable_fst)
      ((measurable_of_finite (Path.unitSpin D)).comp measurable_snd) (by norm_num) zero_le_one
      (fun z => continuingIncrement_bound D q p z.1) (fun z => (Path.unitSpin_norm D z.2).le)
  have hF0 : Measurable (fun ω : Sample D => ∫ z, F (ω,z) ∂K ω) :=
    hFm.stronglyMeasurable.integral_kernel_prod_right'.measurable
  calc
    _ = ∫ ω : Sample D, ∫ z, F (ω,z) ∂K ω ∂physicalLaw D := Measure.integral_compProd hFi
    _ = ∫ ω : Path.Point D, ∫ z, F (ω,z) ∂K ω ∂P := (Thermal.integralCompletion _ hF0).symm
    _ = ∫ ω : Path.Point D, ∫ σ, U (ω,σ) ∂Path.draw D q ω ∂P := by
      apply integral_congr_ae
      have hm : ∀ᵐ ω : Path.Point D ∂P, (K ω).map Prod.snd = Path.draw D q ω :=
        restarted_terminal_marginal D hN hρ hqb
      filter_upwards [hm] with ω hω
      have he : Measurable (fun σ : Configuration D.N => U (ω,σ)) := measurable_of_finite _
      change (∫ z, U (ω,z.2) ∂K ω) = _
      rw [← integral_map measurable_snd.aemeasurable he.aestronglyMeasurable,hω]
    _ = ∫ z, U z ∂Path.branchLaw D q := (Measure.integral_compProd hU).symm
    _ ≤ _ := terminalIncrement_thermal D hN hρ hqp

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
theorem exterior_mean_thermal_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p b : Level} {u v H : ℝ} (hqp : q ≤ p) (hqb : q < b) (hu : 0 < u) (hv : 0 < v)
    (hSince : u ≤ (b:ℝ)-q) (hCDF : v ≤ cdf D q)
    (hWidth : expectedSelfOverlap D p-expectedSelfOverlap D q ≤ H) :
    let M := clockMass D.N D.β D.ρ
    let R := (4320*H)/(M*v^2*u)
    (∫ x, (exteriorResidualIncrement D q p b x)^2 ∂exteriorLaw D q b) ≤ R ∧
      (∫ x, (exteriorMeanIncrement D q p b x)^2 ∂exteriorLaw D q b) ≤ 8*physicalThermalSquare D q+2*R := by
  intro M R
  let P := exteriorLaw D q b
  let W := continuingIncrement D q p
  let T := exteriorTerminalIncrement D q p
  let X := exteriorResidualIncrement D q p b
  let Y := exteriorMeanIncrement D q p b
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel (momentBranchKernel D q b) := (Path.forkEntrance D hN hρ q b hqb.le).1
  let _ : IsProbabilityMeasure P := by unfold P; infer_instance
  have hW := (continuingIncrement_meas D q p).comp (measurable_fst : Measurable (Prod.fst : ExteriorSample D → Sample D))
  have hWb (z : ExteriorSample D) : ‖W z.1‖ ≤ 2 := continuingIncrement_bound D q p z.1
  have hXi : Integrable (fun z => (X z)^2) P := square_integrable_of_two_norms hW
    ((Path.branchResidual_measurable D b).comp measurable_snd)
    (by norm_num) (by norm_num) hWb (fun z => Path.branchResidual_norm D b z.2)
  have hTi : Integrable (fun z => (T z)^2) P := square_integrable_of_two_norms hW
    ((Path.branchSpin_measurable D).comp measurable_snd)
    (by norm_num) zero_le_one hWb (fun z => (Path.branchSpin_norm D z.2).le)
  have hXR : (∫ z, (X z)^2 ∂P) ≤ R := (Measure.integral_compProd hXi).trans_le
    (continuing_arm_exterior_cutoff_price D hN hρ hqp hqb hu hv hSince hCDF hWidth)
  refine ⟨hXR,?_⟩
  have he (z : ExteriorSample D) : Y z = T z-X z := by
    unfold Y T X exteriorMeanIncrement exteriorTerminalIncrement exteriorResidualIncrement Path.branchResidual
    rw [inner_sub_right,sub_sub_cancel]
  change (∫ z, (Y z)^2 ∂P) ≤ _
  simp_rw [he]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hTi.const_mul 2).add (hXi.const_mul 2))) ?_).trans ?_
  · exact .of_forall fun z => by
      change (T z-X z)^2 ≤ 2*(T z)^2+2*(X z)^2
      nlinarith [sq_nonneg (T z+X z)]
  · change (∫ z, 2*(T z)^2+2*(X z)^2 ∂P) ≤ _
    rw [integral_add (hTi.const_mul 2) (hXi.const_mul 2),integral_const_mul,integral_const_mul]
    linarith only [exterior_terminal_thermal D hN hρ hqp hqb.le,hXR]

end
end SKSharp.UpperFlank
