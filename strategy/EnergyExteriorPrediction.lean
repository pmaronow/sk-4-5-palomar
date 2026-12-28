module
public import EnergyDrawThermalLaw
public import EnergyConditionalPrediction

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology MatrixOrder Matrix.Norms.L2Operator
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

theorem centeredLeaf_measurable (D : Trial) (q : Level) : Measurable (centeredLeaf D q) := by
  let F := fun σ : Configuration D.N × Configuration D.N => QuantitativePaper.overlap D.N σ.1 σ.2
  let T := fun z : Path.Branch D => (z.1.2,z.2)
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable T := Path.branch_pair D
  have hm : Measurable (F ∘ T) := hF.comp hT
  have hS : Measurable (fun z : Path.Branch D => selfOverlap D q z.1) :=
    (measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).comp
      ((Path.measurable_sample D).comp measurable_fst)
  exact hm.sub hS

theorem partner_measurable (D : Trial) (p : Level) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    Measurable (Path.partner D p) :=
  ((measurable_of_finite (Path.unitSpin D)).comp measurable_snd).inner
    ((residual_measurable D hN hρ p).comp measurable_fst)

theorem partner_abs_le (D : Trial) (p : Level) (z : Path.Branch D) : |Path.partner D p z| ≤ 2 := by
  unfold Path.partner
  exact (abs_real_inner_le_norm _ _).trans (by rw [Path.unitSpin_norm,one_mul]; exact Path.residualNorm D p z.1)

theorem retainedExterior_prediction_sq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) :
    (∫ z, (Path.partner D p z)^2 ∂Path.branchLaw D q) ≤ physicalThermalSquare D q := by
  let P := Path.law D
  let R := fun z : Path.Branch D => (Path.partner D p z)^2
  let S := fun z : Path.Branch D => (centeredLeaf D q z)^2
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  have : IsProbabilityMeasure (Path.branchLaw D q) := by unfold Path.branchLaw; infer_instance
  have hRm : Measurable R := (partner_measurable D p hN hρ).pow_const 2
  have hSm : Measurable S := (centeredLeaf_measurable D q).pow_const 2
  have hRb (z : Path.Branch D) : ‖R z‖ ≤ 4 := by
    unfold R
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (partner_abs_le D p z) 2).trans_eq (by norm_num)
  have hSb (z : Path.Branch D) : ‖S z‖ ≤ 4 := by
    unfold S centeredLeaf
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (centeredLeaf_bound D q z.1 z.1.2 z.2) 2).trans_eq (by norm_num)
  have hRi : Integrable R (Path.branchLaw D q) := Integrable.of_bound hRm.aestronglyMeasurable 4 (.of_forall hRb)
  have hSi : Integrable S (Path.branchLaw D q) := Integrable.of_bound hSm.aestronglyMeasurable 4 (.of_forall hSb)
  have hRR (σ : Configuration D.N) : MemLp (fun ω => R (ω,σ)) ⊤ P := by
    have hm : Measurable (fun ω => R (ω,σ)) := hRm.comp measurable_prodMk_right
    exact MemLp.of_bound hm.aestronglyMeasurable 4 (.of_forall fun ω => hRb (ω,σ))
  have hSS (σ : Configuration D.N) : MemLp (fun ω => S (ω,σ)) ⊤ P := by
    have hm : Measurable (fun ω => S (ω,σ)) := hSm.comp measurable_prodMk_right
    exact MemLp.of_bound hm.aestronglyMeasurable 4 (.of_forall fun ω => hSb (ω,σ))
  let c := fun ω : Path.Point D => selfOverlap D q ω
  have hc : Measurable[Path.past D p] c := (selfOverlap_past D hN hρ q).mono (Path.pastMono D hqp) le_rfl
  have hc2 : MemLp c 2 P := by
    refine MemLp.of_bound (hc.mono (Path.pastLe hN hρ p) le_rfl).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (selfOverlap_bounds D q ω).1]
    exact (selfOverlap_bounds D q ω).2
  have hOne (σ : Configuration D.N) :
      (∫ ω, Path.weight D q σ ω * R (ω,σ) ∂P) ≤ ∫ ω, Path.weight D q σ ω * S (ω,σ) ∂P := by
    let v := Path.unitSpin D σ
    have h := conditional_prediction_sq_le_known D hN hρ hqp v c hc.stronglyMeasurable hc2
    have hRS : (fun ω : Path.Point D => (⟪v,Path.spin D ω⟫_ℝ-c ω)^2) = fun ω => S (ω,σ) := by
      funext ω
      change (⟪Path.unitSpin D σ,Path.unitSpin D ω.2⟫_ℝ-selfOverlap D q ω)^2 =
        (QuantitativePaper.overlap D.N ω.2 σ-selfOverlap D q ω)^2
      rw [real_inner_comm,Path.spin_overlap]
    rw [hRS] at h
    change P[(fun ω => R (ω,σ))|Path.past D q] ≤ᵐ[P] P[(fun ω => S (ω,σ))|Path.past D q] at h
    rw [Delay.pull (Path.pastLe hN hρ q) (Path.weight_known hN hρ q σ) (Path.weight_bound D q σ) (hRR σ),
      Delay.pull (Path.pastLe hN hρ q) (Path.weight_known hN hρ q σ) (Path.weight_bound D q σ) (hSS σ)]
    refine integral_mono_ae
      ((Delay.bounded_mul (Path.weight_bound D q σ) ((hRR σ).condExp le_top)).integrable le_top)
      ((Delay.bounded_mul (Path.weight_bound D q σ) ((hSS σ).condExp le_top)).integrable le_top) ?_
    exact h.mono fun ω hω => mul_le_mul_of_nonneg_left hω (Path.weight_nonneg D q σ ω)
  have hMain : (∫ z, R z ∂Path.branchLaw D q) ≤ ∫ z, S z ∂Path.branchLaw D q := by
    rw [Measure.integral_compProd hRi,Measure.integral_compProd hSi]
    change (∫ ω, Path.read D q R ω ∂P) ≤ ∫ ω, Path.read D q S ω ∂P
    simp_rw [Path.read_sum]
    rw [integral_finsetSum _ (fun σ _ => (Delay.bounded_mul (Path.weight_bound D q σ) (hRR σ)).integrable le_top),
      integral_finsetSum _ (fun σ _ => (Delay.bounded_mul (Path.weight_bound D q σ) (hSS σ)).integrable le_top)]
    exact Finset.sum_le_sum (fun σ _ => hOne σ)
  refine hMain.trans_eq ?_
  rw [Measure.integral_compProd hSi]
  change (∫ ω, Path.read D q S ω ∂P) = _
  rw [← integral_condExp (Path.pastLe hN hρ q),← integral_congr_ae (drawThermal_redraw D hN hρ q)]
  exact drawThermal_integral_eq D q

end
end SKSharp.Energy
