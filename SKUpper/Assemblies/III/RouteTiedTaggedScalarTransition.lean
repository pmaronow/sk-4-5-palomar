module
public import SKUpper.Assemblies.III.RouteTiedTaggedSixSpins
public import SKUpper.Assemblies.VI.ReservedScalarResponseRestartV5
import all SKUpper.Assemblies.III.RouteSingleForkScalarProduct
import all SKUpper.Assemblies.III.TaggedLaterV3
import QuantitativeFollowup.ScalarFiniteMarkedDensity

public section
noncomputable section

open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal BigOperators

namespace SKUpper.Route
open Marked TaggedLaterV3

private theorem responseGibbs_sign (D : Trial) (g : Couplings 1) (x : Fin 1 → ℝ) :
    (∫ σ, scalarSign σ ∂rowGibbs (responseScalarRow D) g x) = Real.tanh (x 0) := by
  let e : Configuration 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hE (σ : Configuration 1) : rowEnergy (responseScalarRow D) g x σ =
      Paper.spinSign (σ 0) * x 0 := by
    simp [rowEnergy, responseScalarRow, mul_comm]
  have hZ : (∑ σ : Configuration 1, Real.exp (rowEnergy (responseScalarRow D) g x σ)) =
      2 * Real.cosh (x 0) := by
    simp_rw [hE]
    calc
      _ = ∑ b : Bool, Real.exp (Paper.spinSign b * x 0) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_bool, Real.cosh_eq]
        simp only [Paper.spinSign, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul]
        ring
  simp only [rowGibbs, hZ]
  simp only [hE]
  change (∫ σ, Paper.spinSign (σ 0) ∂(Measure.count.withDensity
      fun σ : Configuration 1 => ENNReal.ofReal (scalarSpinWeight (x 0) (σ 0)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_of_finite _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), integral_count, ← integral_scalarSpinLaw_sign,
    integral_scalarSpinLaw]
  simp only [ENNReal.toReal_ofReal (scalarSpinWeight_pos _ _).le, smul_eq_mul]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private def scalarField (x : RowEntrance 1) : ℝ := x.2 0

private theorem scalarField_measurable : Measurable scalarField :=
  (measurable_pi_apply 0).comp measurable_snd

private theorem scalarResponseEndpoint_map (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (a b : Level) (hab : a ≤ b) (x : RowEntrance 1) :
    (rowFieldEndpointV3 (responseScalarRow D) a b x).map scalarField =
      scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab (scalarField x) := by
  have htag : Measurable (fun y : Fin 1 → ℝ => (x.1,y)) := measurable_const.prodMk measurable_id
  rw [rowFieldEndpointV3_apply _ (responseScalarRow_admissible D clock) _ _ hab,
    Measure.map_map scalarField_measurable htag]
  have hx : x.2 = fun _ : Fin 1 => x.2 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  change (edgeEndpoint (responseScalarRow D) x.1 a b x.2).map (fun y => y 0) = _
  rw [hx]
  exact responseScalarEdgeEndpoint_eq_nativeV5 D clock.1 clock.2 x.1 a b hab _

private theorem scalarTransitionKernel_expectation (D : Trial) (hd : 0 < scalarSpeed D)
    (a b : Level) (hab : a ≤ b) (W : ℝ → ℝ) (hW : Measurable W) (x : ℝ) :
    (∫ y, W y ∂scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab x) =
      scalarColumnTransition D a b W x := by
  rw [scalarTransition_at_levels D a b hab]
  unfold scalarTransitionKernel scalarTransitionExpectation
  have he := measurable_parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D))
    (Real.sqrt_pos.2 hd).ne' (imageProfile D) a b hab
  have hEnd : Measurable (fun w => parisiPhysicalRestartEndpoint
      (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab (x,w)) :=
    he.comp (measurable_const.prodMk measurable_id)
  rw [independentNoiseKernel_apply _ _ he, integral_map hEnd.aemeasurable hW.aestronglyMeasurable]

private theorem scalarTerminal_sign_eq_gradient
    (flow : PhysicalColumnScalarFlowProductStatement) (D : Trial) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (a : Level) (x : RowEntrance 1) :
    (∫ s, scalarSign s ∂rowTerminalFromV3 (responseScalarRow D) a x) =
      scalarColumnGradient D a (scalarField x) := by
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let _ : IsMarkovKernel (rowFieldEndpointV3 R a 1) := rowEndpoint_markov R hR a.property.2
  let _ : IsMarkovKernel (rowTerminalFromV3 R a) := rowTerminalFromV3_markov R hR a
  have hi : Integrable scalarSign (rowTerminalFromV3 R a x) := Integrable.of_finite
  unfold rowTerminalFromV3 at hi ⊢
  rw [Kernel.integral_comp hi]
  simp only [rowGibbsKernel_apply]
  let conditional := fun y : RowEntrance 1 => ∫ s, scalarSign s ∂rowGibbs R y.1 y.2
  change (∫ y, conditional y ∂rowFieldEndpointV3 R a 1 x) = _
  have hfun : conditional = fun y => Real.tanh (scalarField y) :=
    funext fun y => responseGibbs_sign D y.1 y.2
  rw [hfun]
  change (∫ y, Real.tanh (scalarField y) ∂rowFieldEndpointV3 R a 1 x) = _
  have htanh : Measurable Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.measurable.div Real.continuous_cosh.measurable
  rw [← integral_map scalarField_measurable.aemeasurable htanh.aestronglyMeasurable,
    scalarResponseEndpoint_map D clock a 1 a.property.2,
    scalarTransitionKernel_expectation D clock.1.2.2.1 _ _ _ _ htanh]
  have terminal : scalarColumnGradient D 1 = Real.tanh :=
    funext (Paper.parisiGradient_terminal _ _)
  rw [← terminal]
  exact ((flow.2.2 D hN).2 a 1 (scalarField x) a.property.1 a.property.2 le_rfl).2.1

private theorem scalarRootField_map (D : Trial)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (a : Level) :
    let R := responseScalarRow D
    ((rowFieldEndpointV3 R 0 a ∘ₘ rootEntranceLaw R).map scalarField) =
      scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) 0 a a.property.1 0 := by
  dsimp only
  let R := responseScalarRow D
  let hR := responseScalarRow_admissible D clock
  let _ := rootEntranceLaw_probability R hR
  let _ := (normalizedRowLawsV3.1 1 R hR).1
  let _ : IsMarkovKernel (rowFieldEndpointV3 R 0 a) :=
    rowEndpoint_markov R hR (show (0 : Level) ≤ a from a.property.1)
  let E := rowFieldEndpointV3 R 0 a
  rw [Measure.map_comp _ _ scalarField_measurable]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  have h (x : RowEntrance 1) : (E.map scalarField) x s =
      (scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) 0 a a.property.1
        (scalarField x)) s := by
    rw [Kernel.map_apply _ scalarField_measurable]
    exact congrArg (fun μ : Measure ℝ => μ s) (scalarResponseEndpoint_map D clock 0 a a.property.1 x)
  change (∫⁻ x, (E.map scalarField) x s ∂rootEntranceLaw R) = _
  simp_rw [h]
  let τ := scalarTransitionKernel (Real.sqrt (scalarSpeed D)) (imageProfile D) 0 a a.property.1
  have hm : Measurable (fun x => (τ (scalarField x)) s) :=
    (Kernel.measurable_coe τ hs).comp scalarField_measurable
  change (∫⁻ x, (τ (scalarField x)) s ∂rootEntranceLaw R) = (τ 0) s
  have hz : Measurable (fun g : Couplings 1 => (g, (0 : Fin 1 → ℝ))) :=
    measurable_id.prodMk measurable_const
  unfold rootEntranceLaw
  rw [lintegral_map hm hz]
  simp [scalarField]

theorem tiedSameSame_scalarMoment_eq_transition {D : Trial} {p : Level}
    (A : protectedAppendsChoice D p p) (hp : p < 1)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    let i := (A.val.base.contraction.point [.advance]).1
    let u : A.val.FirstChoice := .same (.inl i)
    let U := u.apply A.val.first
    let X := A.val.summand u (.same (.inl (U.keep.vertex i)))
    let a := varianceMap D p
    scalarPairMoment D X 0 1 {0,1,2} =
      scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0 := by
  dsimp only
  change scalarPairMoment D (tiedSameSameSummand A) 0 1 {0,1,2} = _
  rw [tiedSameSame_scalarMoment_eq_conditionalSixSigns A hp clock]
  let a := varianceMap D p
  let v (x : ℝ) := scalarColumnGradient D a x ^ 6
  have hv : Measurable v :=
    ((Paper.continuous_parisiGradient _ _).comp (continuous_const.prodMk continuous_id)).measurable.pow_const _
  let law := rowFieldEndpointV3 (responseScalarRow D) 0 a ∘ₘ rootEntranceLaw (responseScalarRow D)
  have read (x : RowEntrance 1) :
      (∫ s, scalarSign s ∂rowTerminalFromV3 (responseScalarRow D) a x)^6 = v (scalarField x) :=
    congrArg (fun y : ℝ => y^6) (scalarTerminal_sign_eq_gradient flow D hN clock a x)
  calc
    _ = ∫ x, v (scalarField x) ∂law := integral_congr_ae (.of_forall read)
    _ = _ := by
      unfold law
      rw [← integral_map scalarField_measurable.aemeasurable hv.aestronglyMeasurable,
        scalarRootField_map D clock a,
        scalarTransitionKernel_expectation D clock.1.2.2.1 0 a a.property.1 v hv]
      rfl

@[expose] def TiedProtectedRemainingRowsStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : protectedAppendsChoice D p p,
        let i := (A.val.base.contraction.point [.advance]).1
        let u : A.val.FirstChoice := .same (.inl i)
        let a := varianceMap D p
        restrictedTiedMomentWithoutFirstSame A 0 1 +
          3 * cdf D p ^ 2 * restrictedSecondMomentWithoutSame A.val 0 1 p u =
          scalarColumnTransition D 0 a (fourChildTrace D p) 0 -
            15 * cdf D p ^ 4 *
              scalarColumnTransition D 0 a (fun x => scalarColumnGradient D a x ^ 6) 0

theorem taggedJointLaterV3_of_remainingRows
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (single : SingleForkGroupingV3Statement) (strict : StrictProtectedGroupingV3Statement)
    (remaining : TiedProtectedRemainingRowsStatement) : TaggedJointLaterMomentV2Statement := by
  apply taggedJointLaterV3_of_remainingAfterSame flow variance source single strict
  intro D K tag htag hD p hp A
  dsimp only
  rw [tiedSameSame_scalarMoment_eq_transition A hp.2.2 flow hD.2.1 (taggedClock variance htag hD)]
  exact remaining D K tag htag hD p hp A

end SKUpper.Route
