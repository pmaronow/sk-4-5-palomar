module
public import SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
public import FourPapersCommon.FiniteCascadeTreeReferenceFlatDensity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteCascadeGenealogy FiniteTerminalGenealogy

def terminalSamplesV4 {S : Type} : {d : ℕ} → (T : FiniteTerminalGenealogy d) →
    TerminalSpins S T → Samples S T.asGenealogy
  | _, .leaf => id
  | _, .advance T => terminalSamplesV4 T
  | _, .fork T U => Prod.map (terminalSamplesV4 T) (terminalSamplesV4 U)

private theorem spins_referenceRecordV4 {S I : Type} [Fintype S] [Fintype I]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (H : FiniteStateField S)
    (z : GaussianCoordinates I T) (σ : TerminalSpins S T) :
    spins T (finiteCascadeTreeReferenceRecord L T H (z,σ)) = terminalSamplesV4 T σ := by
  induction T generalizing H with
  | leaf => rfl
  | advance T ih => exact ih _ z.2 σ
  | fork T U ihT ihU => exact Prod.ext (ihT H z.1 σ.1) (ihU H z.2 σ.2)

theorem finiteGaussianSpinNumeratorV4_eq_flat {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C) :
    finiteGaussianSpinNumeratorV4 V a L s T B P =
      ∫ p, let z := finiteCascadeTreeReferenceRootFlatRecord L T B 0 p
        Real.exp (s * finiteStateGaussianTerminalCascade V a L d z.1 +
          finiteCascadeTreeLogDensity V a L T z.1 z.2) * P (terminalSamplesV4 T p.2)
        ∂finiteCascadeTreeGaussianFlatReferenceMeasure (S:=S) (I:=I) (J:=J) T := by
  let Z := finiteCascadeTreeGaussianNormalizer V a L s d B 0
  let F := fun z : FiniteStateField S × Records (FiniteStateField S) S T => P (spins T z.2)
  have hF : Measurable F := hP.comp ((measurable_spins T).comp measurable_snd)
  have hZ : 0 < Z := finiteCascadeTreeGaussianNormalizer_pos V a ha L s d B 0
  have hJoint := integral_finiteCascadeTreeGaussianJointLaw_spins V a ha L s T B 0 P hP C hC hb
  let κ := finiteCascadeGenealogyKernel V a L T.asGenealogy
  have : IsMarkovKernel κ := isMarkovKernel_finiteCascadeGenealogyKernel V a ha L T.asGenealogy
  have hIntegrand : Measurable (fun Q : FiniteStateField S =>
      Real.exp (s * finiteStateGaussianTerminalCascade V a L d Q) * ∫ σ, P σ ∂κ Q) :=
    (((finiteStateGaussianTerminalCascade_lipschitz V a ha L d).continuous.measurable.const_mul s).exp).mul
      hP.stronglyMeasurable.integral_kernel.measurable
  rw [finiteStateGaussianRawKernel_apply, integral_map
    (show Measurable (fun z : FiniteStateGaussianInput J => 0 + B z) by fun_prop).aemeasurable
    hIntegrand.aestronglyMeasurable] at hJoint
  simp only [zero_add] at hJoint
  change (∫ z, F z ∂finiteCascadeTreeGaussianJointLaw V a L s T B 0) =
    finiteGaussianSpinNumeratorV4 V a L s T B P / Z at hJoint
  rw [integral_finiteCascadeTreeGaussianJointLaw_eq_flat_density V a ha L s T B 0 F hF] at hJoint
  calc
    _ = Z * ∫ p, finiteCascadeTreeGaussianFlatDensity V a L s T B 0 p *
          F (finiteCascadeTreeReferenceRootFlatRecord L T B 0 p)
          ∂finiteCascadeTreeGaussianFlatReferenceMeasure (S:=S) (I:=I) (J:=J) T := by
      rw [hJoint,mul_div_cancel₀ _ hZ.ne']
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun p => ?_
      have hs : spins T (finiteCascadeTreeReferenceRootFlatRecord L T B 0 p).2 =
          terminalSamplesV4 T p.2 := by
        apply spins_referenceRecordV4
      simp only [F, hs,finiteCascadeTreeGaussianFlatDensity, Function.comp_def,
        finiteCascadeTreeGaussianRecordDensity]
      change Z * (_ / Z * _) = _
      rw [← mul_assoc,mul_div_cancel₀ _ hZ.ne']

end SKUpper.Marked
