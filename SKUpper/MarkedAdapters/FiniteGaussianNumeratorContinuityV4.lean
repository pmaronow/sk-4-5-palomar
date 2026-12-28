module
public import SKUpper.MarkedAdapters.FiniteGaussianFlatNumeratorV4
public import SKUpper.MarkedAdapters.NormalizedDensityLimit
public import FourPapersCommon.GenericFiniteStateCascadeEndpointContinuity

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

set_option maxHeartbeats 1950000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteCascadeGenealogy FiniteTerminalGenealogy SpinGlass.AT

section GaussianFamily

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {A : Type} [TopologicalSpace A] [FirstCountableTopology A]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in

theorem continuous_finiteGaussianTerminalFamilyV4 (V : S → ℝ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (L : A → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (hL : ∀ j, Continuous (fun x => L x j)) (d : ℕ) :
    Continuous (fun p : A × FiniteStateField S => finiteStateGaussianTerminalCascade V a (L p.1) d p.2) := by
  induction d with
  | zero => exact (contDiff_gtStateLogPartition V).continuous.comp continuous_snd
  | succ d ih =>
    exact continuous_finiteStateGaussianStep_family (a d)
      (fun (p : A × FiniteStateField S) H => finiteStateGaussianTerminalCascade V a (L p.1) d H)
      (ih.comp (continuous_fst.fst.prodMk continuous_snd)) 1
      (fun p => finiteStateGaussianTerminalCascade_lipschitz V a ha (L p.1) d)
      (fun p => L p.1 d) ((hL d).comp continuous_fst) Prod.snd continuous_snd

private theorem continuous_referenceLogDensityV4 (V : S → ℝ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (L : A → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (hL : ∀ j, Continuous (fun x => L x j)) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (H : A → FiniteStateField S) (hH : Continuous H) (z : GaussianCoordinates I T)
    (σ : TerminalSpins S T) :
    Continuous (fun x => finiteCascadeTreeLogDensity V a (L x) T (H x)
      (finiteCascadeTreeReferenceRecord (L x) T (H x) (z,σ))) := by
  induction T generalizing H with
  | leaf =>
    change Continuous (fun x => H x σ + V σ - gtStateLogPartition V (H x))
    exact (((EuclideanSpace.proj σ).continuous.comp hH).add (continuous_const (y := V σ))).sub
      ((contDiff_gtStateLogPartition V).continuous.comp hH)
  | @advance d T ih =>
    let Y := fun x => H x + L x d z.1
    have hY : Continuous Y := hH.add ((hL d).clm_apply continuous_const)
    have hU (j : ℕ) (X : A → FiniteStateField S) (hX : Continuous X) :
        Continuous (fun x => finiteStateGaussianTerminalCascade V a (L x) j (X x)) :=
      (continuous_finiteGaussianTerminalFamilyV4 V a ha L hL j).comp (continuous_id.prodMk hX)
    exact (((hU d Y hY).sub (hU (d+1) H hH)).const_mul (a d)).add (ih Y hY z.2 σ)
  | fork T U ihT ihU => exact (ihT H hH z.1 σ.1).add (ihU H hH z.2 σ.2)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem continuous_finiteGaussianNormalizerFamilyV4 (V : S → ℝ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (L : A → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (hL : ∀ j, Continuous (fun x => L x j)) (s : ℝ) (d : ℕ)
    (B : A → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : Continuous B) :
    Continuous (fun x => finiteCascadeTreeGaussianNormalizer V a (L x) s d (B x) 0) := by
  have hZ (x : A) : finiteCascadeTreeGaussianNormalizer V a (L x) s d (B x) 0 =
      Real.exp (s * finiteStateGaussianStep s (B x) (finiteStateGaussianTerminalCascade V a (L x) d) 0) := by
    let U := finiteStateGaussianTerminalCascade V a (L x) d
    have hU : Measurable U := (finiteStateGaussianTerminalCascade_lipschitz V a ha (L x) d).continuous.measurable
    rw [finiteCascadeTreeGaussianNormalizer, finiteStateGaussianRawKernel_apply,
      integral_map (by fun_prop) (hU.const_mul s).exp.aestronglyMeasurable]
    by_cases hs : s = 0
    · simp [hs]
    · change (∫ z, Real.exp (s * U (0 + B x z)) ∂stdGaussian (FiniteStateGaussianInput J)) =
        Real.exp (s * (if s = 0 then ∫ z, U (0 + B x z) ∂stdGaussian (FiniteStateGaussianInput J)
          else Real.log (∫ z, Real.exp (s * U (0 + B x z)) ∂stdGaussian (FiniteStateGaussianInput J)) / s))
      rw [ite_eq_right hs, mul_div_cancel₀ _ hs, Real.exp_log]
      exact integral_exp_pos (integrable_exp_finiteStateGaussian_lipschitz U
        (finiteStateGaussianTerminalCascade_lipschitz V a ha (L x) d) (B x) 0 s)
  simp_rw [hZ]
  apply Real.continuous_exp.comp
  exact (continuous_finiteStateGaussianStep_family s
    (fun x => finiteStateGaussianTerminalCascade V a (L x) d)
    (continuous_finiteGaussianTerminalFamilyV4 V a ha L hL d) 1
    (fun x => finiteStateGaussianTerminalCascade_lipschitz V a ha (L x) d)
    B hB (fun _ => 0) continuous_const).const_mul s

omit [Fintype S] [Nonempty S] [MeasurableSingletonClass S] in
private theorem measurable_terminalSamplesV4 {d : ℕ} (T : FiniteTerminalGenealogy d) :
    Measurable (terminalSamplesV4 (S:=S) T) := by
  induction T with
  | leaf => exact measurable_id
  | advance T ih => exact ih
  | fork T U ihT ihU => exact ihT.prodMap ihU

theorem continuous_finiteGaussianSpinNumeratorFamilyV4 (V : S → ℝ) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (L : A → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (hL : ∀ j, Continuous (fun x => L x j)) (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (B : A → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : Continuous B)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C) :
    Continuous (fun x => finiteGaussianSpinNumeratorV4 V a (L x) s T (B x) P) := by
  let Z := fun x => finiteCascadeTreeGaussianNormalizer V a (L x) s d (B x) 0
  have hZ : Continuous Z := continuous_finiteGaussianNormalizerFamilyV4 V a ha L hL s d B hB
  let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=S) (I:=I) (J:=J) T
  let D := fun x => finiteCascadeTreeGaussianFlatDensity V a (L x) s T (B x) 0
  let F := fun p : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T) × TerminalSpins S T =>
    P (terminalSamplesV4 T p.2)
  have hF : Measurable F := hP.comp ((measurable_terminalSamplesV4 T).comp measurable_snd)
  have hcD (p : FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T) × TerminalSpins S T) :
      Continuous (fun x => D x p) := by
    let H := fun x => (0 : FiniteStateField S) + B x (finiteGaussianLeft p.1)
    have hH : Continuous H := continuous_const.add (hB.clm_apply continuous_const)
    have hu := (continuous_finiteGaussianTerminalFamilyV4 V a ha L hL d).comp (continuous_id.prodMk hH)
    have hld := continuous_referenceLogDensityV4 V a ha L hL T H hH
      (gaussianCoordinateUnflatten I T (finiteGaussianRight p.1)) p.2
    exact (Real.continuous_exp.comp ((hu.const_mul s).add hld)).div hZ (fun x =>
      (finiteCascadeTreeGaussianNormalizer_pos V a ha (L x) s d (B x) 0).ne')
  have hQ : Continuous (fun x => ∫ p, D x p * F p ∂μ) := by
    apply continuous_iff_seqContinuous.mpr
    intro xs x hx
    exact integrals_of_moving_probability_densities (fun n => D (xs n)) (D x)
      (fun n => integrable_finiteCascadeTreeGaussianFlatDensity V a ha (L (xs n)) s T (B (xs n)) 0)
      (integrable_finiteCascadeTreeGaussianFlatDensity V a ha (L x) s T (B x) 0)
      (fun n p => (finiteCascadeTreeGaussianFlatDensity_pos V a ha (L (xs n)) s T (B (xs n)) 0 p).le)
      (fun p => (finiteCascadeTreeGaussianFlatDensity_pos V a ha (L x) s T (B x) 0 p).le)
      (fun n => integral_finiteCascadeTreeGaussianFlatDensity_one V a ha (L (xs n)) s T (B (xs n)) 0)
      (integral_finiteCascadeTreeGaussianFlatDensity_one V a ha (L x) s T (B x) 0)
      (.of_forall fun p => ((hcD p).tendsto x).comp hx)
      (fun _ => F) F (fun _ => hF) C (fun _ p => hb (terminalSamplesV4 T p.2))
      (.of_forall fun _ => tendsto_const_nhds)
  apply (hZ.mul hQ).congr
  intro x
  change Z x * (∫ p, D x p * F p ∂μ) = _
  rw [finiteGaussianSpinNumeratorV4_eq_flat V a ha (L x) s T (B x) P hP C hC hb, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun p => ?_
  change Z x * ((_ / Z x) * _) = _
  rw [← mul_assoc, mul_div_cancel₀ _ (finiteCascadeTreeGaussianNormalizer_pos V a ha (L x) s d (B x) 0).ne']

end GaussianFamily

end SKUpper.Marked
