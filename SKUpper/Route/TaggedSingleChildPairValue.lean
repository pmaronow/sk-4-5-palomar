module
public import SKUpper.Route.TaggedFourSpin
public import SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Route.TaggedFourSpin
import all SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.TaggedLaterV3
import all SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped BigOperators Classical

namespace SKUpper.Route
open Marked
open private rowTailSpins measurable_gibbs_at from SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3
open private rowEndpoint_markov rootEntranceLaw_probability integral_measureComp from SKUpper.Assemblies.III.RouteSingleForkScalarProduct
open private scalarField scalarField_measurable scalarRootField_map scalarTransitionKernel_expectation
  scalarTerminal_sign_eq_gradient from SKUpper.Assemblies.III.RouteTiedTaggedScalarTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem scalarTailLaw_eq {D : Trial} (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a : Level) (z : RowEntrance 1) :
    rowTailSpins (responseScalarRow D) z.1 a z.2 = rowTerminalFromV3 (responseScalarRow D) a z := by
  let R := responseScalarRow D
  have hR := responseScalarRow_admissible D clock
  have _ : IsMarkovKernel (rowFieldEndpointV3 R a 1) := rowEndpoint_markov R hR a.property.2
  ext s hs
  have hg := measurable_gibbs_at normalizedRowLawsV3.1 R hR z.1
  have htag : Measurable (fun y : Fin 1 → ℝ => (z.1,y)) := measurable_const.prodMk measurable_id
  unfold rowTailSpins rowTerminalFromV3
  rw [Measure.bind_apply hs hg.aemeasurable,Kernel.comp_apply' _ _ _ hs,
    rowFieldEndpointV3_apply R hR a 1 a.property.2,
    lintegral_map (Kernel.measurable_coe _ hs) htag]
  simp only [rowGibbsKernel_apply]
  rfl

theorem scalarPair_trueMeet_eq_transition (D : Trial) (hρ : 0 < D.ρ)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {k : ℕ} (G : OriginalTree k) (i j : Fin k) (hij : i ≠ j) (p : Level)
    (hm : pairMeet G (i,j) = p) :
    taggedScalarSpinMoment D G (fun σ => Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) =
      scalarColumnTransition D 0 (varianceMap D p) (fun x => scalarColumnGradient D (varianceMap D p) x ^ 2) 0 := by
  rw [taggedScalarPair_trueMeet D hρ G i j hij,hm]
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let a := varianceMap D p
  let E := rowFieldEndpointV3 R 0 a
  let μ := rootEntranceLaw R
  let F := fun x : ℝ => scalarColumnGradient D a x ^ 2
  have hf : Measurable F :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable.pow_const 2
  have hMF : Measurable (fun x : RowEntrance 1 => F (scalarField x)) := hf.comp scalarField_measurable
  let _ : IsMarkovKernel E := rowEndpoint_markov R hR (show (0 : Level) ≤ a from a.property.1)
  let _ := rootEntranceLaw_probability R hR
  have hi : Integrable (fun x : RowEntrance 1 => F (scalarField x)) (E ∘ₘ μ) := by
    refine (integrable_const (1 : ℝ)).mono' hMF.aestronglyMeasurable (.of_forall fun x => ?_)
    exact (norm_pow_le _ _).trans (by
      have hn : ‖scalarColumnGradient D a (scalarField x)‖ ≤ 1 := Paper.norm_parisiGradient_le_one _ _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (one_pow _))
  have hμ : (∫ x, F (scalarField x) ∂(E ∘ₘ μ)) =
      ∫ g, ∫ x, F (x 0) ∂edgeEndpoint R g 0 a 0 ∂rowRoot R := by
    have hInner : Measurable (fun x : RowEntrance 1 => ∫ y, F (scalarField y) ∂E x) :=
      (hMF.stronglyMeasurable.integral_kernel (κ := E)).measurable
    rw [integral_measureComp μ E hi]
    unfold μ rootEntranceLaw
    have htag : Measurable (fun g : Couplings 1 => (g,(0 : Fin 1 → ℝ))) := measurable_id.prodMk measurable_const
    rw [integral_map htag.aemeasurable hInner.aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun g => by
      dsimp only [E]
      have htag : Measurable (fun y : Fin 1 → ℝ => (g,y)) := measurable_const.prodMk measurable_id
      rw [rowFieldEndpointV3_apply R hR 0 a a.property.1 (g,0),
        integral_map htag.aemeasurable hMF.aestronglyMeasurable]
      rfl
  calc
    _ = ∫ g, ∫ x, F (x 0) ∂edgeEndpoint R g 0 a 0 ∂rowRoot R := by
      apply integral_congr_ae
      refine .of_forall fun g => ?_
      unfold taggedScalarPairFrom
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      have ht : taggedScalarTerminalMean R g a y = scalarColumnGradient D a (y 0) := by
        unfold taggedScalarTerminalMean
        rw [scalarTailLaw_eq (D := D) clock a (g,y)]
        exact scalarTerminal_sign_eq_gradient flow D hN clock a (g,y)
      exact congrArg (fun v : ℝ => v ^ 2) ht
    _ = ∫ x, F (scalarField x) ∂(E ∘ₘ μ) := hμ.symm
    _ = _ := by
      rw [← integral_map scalarField_measurable.aemeasurable hf.aestronglyMeasurable]
      change (∫ y, F y ∂((rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R).map scalarField)) = _
      rw [scalarRootField_map D clock a, scalarTransitionKernel_expectation D clock.1.2.2.1 0 a a.property.1 F hf]
      rfl

end SKUpper.Route
