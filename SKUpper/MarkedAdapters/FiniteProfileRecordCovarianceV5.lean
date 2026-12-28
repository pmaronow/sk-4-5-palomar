module
public import SKUpper.MarkedAdapters.FiniteProfileFlatRecordLawV5
public import SKUpper.MarkedAdapters.FiniteProfileConditionalMomentsV5
public import FourPapersCommon.FiniteStateGaussianConvolutionCovariance

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy SpinGlass.AT

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

theorem finiteStateCascade_eq_of_covarianceV5 {S I J : Type}
    [Fintype S] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (hCov : ∀ j σ τ, finiteStateSpectralCovariance (L j) σ τ = finiteStateSpectralCovariance (A j) σ τ) :
    (∀ j, finiteStateGaussianTerminalCascade V a L j = finiteStateGaussianTerminalCascade V a A j) ∧
      ∀ j, finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) j =
        finiteStateGaussianCascadeKernel a A (gtStateLogPartition V) j := by
  have hF (j : ℕ) : finiteStateGaussianTerminalCascade V a L j = finiteStateGaussianTerminalCascade V a A j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext H
      change finiteStateGaussianStep (a j) (L j) (finiteStateGaussianTerminalCascade V a L j) H =
        finiteStateGaussianStep (a j) (A j) (finiteStateGaussianTerminalCascade V a A j) H
      rw [ih]
      exact finiteStateGaussianStep_eq_of_spectral_covariance (L j) (A j) (hCov j) (a j) _
        (finiteStateGaussianTerminalCascade_lipschitz V a ha A j).continuous.measurable H
  refine ⟨hF,fun j => ?_⟩
  ext H E hE
  change finiteStateGaussianStepKernel (a j) (L j) (finiteStateGaussianTerminalCascade V a L j) H E =
    finiteStateGaussianStepKernel (a j) (A j) (finiteStateGaussianTerminalCascade V a A j) H E
  rw [hF]
  have hM := (finiteStateGaussianTerminalCascade_lipschitz V a ha A j).continuous.measurable
  rw [finiteStateGaussianStepKernel_apply _ _ _ hM,finiteStateGaussianStepKernel_apply _ _ _ hM,
    finiteStateGaussianStepLaw_eq_of_spectral_covariance (L j) (A j) (hCov j)]

private theorem finiteCascadeTreeRecord_eq_of_cells {S I J : Type}
    [Fintype S] [Fintype I] [Fintype J] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ)
    (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (A : ℕ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S)
    (hK : ∀ j, finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) j =
      finiteStateGaussianCascadeKernel a A (gtStateLogPartition V) j)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    finiteCascadeTreeRecordKernel V a L T = finiteCascadeTreeRecordKernel V a A T := by
  induction T with
  | leaf => rfl
  | advance T ih => simp only [finiteCascadeTreeRecordKernel,ih,hK]
  | fork T U ihT ihU => simp only [finiteCascadeTreeRecordKernel,ihT,ihU]

theorem finiteProfile_flatRecord_integral_of_covarianceV5 {m d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (hd : q d = 0)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField (Configuration m))
    (hCov : ∀ j σ τ, finiteStateSpectralCovariance (rowGaussianInput R (q (j+1)) (q j)) σ τ =
      finiteStateSpectralCovariance (A j) σ τ)
    (P : FiniteStateField (Configuration m) × Records (FiniteStateField (Configuration m)) (Configuration m) T → ℝ)
    (hP : Measurable P) :
    let V := rowEnergy R 0 0
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    let B := rowBondGaussianInput R
    rootNormalizer R * (∫ z, P (finiteProfileRootRecordV5 R q T z) ∂rawLaw R q T) =
      ∫ z, Real.exp (finiteGaussianFlatLogWeightV4 V a A R.s T B z) *
        P (finiteCascadeTreeReferenceRootFlatRecord A T B 0 z)
        ∂finiteCascadeTreeGaussianFlatReferenceMeasure (S:=Configuration m) (I:=I) (J:=Edge m) T := by
  classical
  intro V a B
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  obtain ⟨hF,hK⟩ := finiteStateCascade_eq_of_covarianceV5 V a ha L A hCov
  have hT := finiteCascadeTreeRecord_eq_of_cells V a L A hK T
  have hLaw : (rawLaw R q T).map (finiteProfileRootRecordV5 R q T) =
      finiteCascadeTreeGaussianJointLaw V a A R.s T B 0 := by
    rw [finiteProfile_jointRecordLawV5 R hR q h0 hq T hd hMass]
    change finiteCascadeTreeGaussianJointLaw V a L R.s T B 0 = _
    unfold finiteCascadeTreeGaussianJointLaw
    rw [hF,hT]
  let Y := finiteCascadeTreeReferenceRootFlatRecord A T B 0
  let Z := finiteCascadeTreeGaussianNormalizer V a A R.s d B 0
  have hZ : rootNormalizer R = Z := by
    rw [finiteProfile_rootNormalizerV5 R hR q h0 hq hd hMass]
    change finiteCascadeTreeGaussianNormalizer V a L R.s d B 0 = _
    unfold Z finiteCascadeTreeGaussianNormalizer
    rw [hF]
  have hZpos : 0 < Z := finiteCascadeTreeGaussianNormalizer_pos V a ha A R.s d B 0
  rw [← integral_map (measurable_finiteProfileRootRecordV5 R q T).aemeasurable hP.aestronglyMeasurable,
    hLaw,integral_finiteCascadeTreeGaussianJointLaw_eq_flat_density V a ha A R.s T B 0 P hP,
    hZ,← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun z => by
    change Z * (Real.exp (finiteGaussianFlatLogWeightV4 V a A R.s T B z) / Z * P (Y z)) = _
    have hCancel (b : ℝ) : Z * (b / Z) = b := by field_simp
    rw [← mul_assoc,hCancel]

theorem finiteProfile_conditionalMean_of_covarianceV5 {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p : ℕ)
    (hMass : ∀ j < p, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField (Configuration m))
    (hCov : ∀ j σ τ, finiteStateSpectralCovariance (rowGaussianInput R (q (j+1)) (q j)) σ τ =
      finiteStateSpectralCovariance (A j) σ τ)
    (g : Couplings m) (x : Fin m → ℝ) (F : FiniteStateField (Configuration m)) :
    let V := rowEnergy R 0 0
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    fderiv ℝ (finiteStateGaussianTerminalCascade V a A p)
      (finiteProfileField x + finiteOldDisorderStateV4 R g) F =
        sourceConditionalMean R g (q p) x (fun σ => F σ) := by
  classical
  intro V a
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  have h := (finiteStateCascade_eq_of_covarianceV5 V a (fun j => Paper.parisiCDF_nonneg _ _) L A hCov).1 p
  rw [← h]
  exact finiteProfile_conditionalMeanV5 R hR q h0 hq p hMass g x F

theorem finiteProfile_conditionalPairMoment_of_covarianceV5 {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (R : CascadeRow m) (hR : AdmissibleRow R) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p k : ℕ)
    (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField (Configuration m))
    (hCov : ∀ j σ τ, finiteStateSpectralCovariance (rowGaussianInput R (q (j+1)) (q j)) σ τ =
      finiteStateSpectralCovariance (A j) σ τ)
    (g : Couplings m) (x : Fin m → ℝ) (F G : FiniteStateField (Configuration m)) :
    let V := rowEnergy R 0 0
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    finiteStateCascadePairMoment V a A p k (finiteProfileField x + finiteOldDisorderStateV4 R g) F G =
      ∫ σ, F σ.1 * G σ.2 ∂(((rowTerminalFromV3 R (q p) ×ₖ rowTerminalFromV3 R (q p)) ∘ₖ
        rowFieldEndpointV3 R (q (p+k)) (q p)) (g,x)) := by
  classical
  intro V a
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  obtain ⟨hU,hK⟩ := finiteStateCascade_eq_of_covarianceV5 V a (fun j => Paper.parisiCDF_nonneg _ _) L A hCov
  let Y := finiteProfileField x + finiteOldDisorderStateV4 R g
  have he : finiteStateCascadePairMoment V a L p k Y F G = finiteStateCascadePairMoment V a A p k Y F G := by
    unfold finiteStateCascadePairMoment
    simp_rw [hU,hK]
  change finiteStateCascadePairMoment V a A p k Y F G = _
  rw [← he]
  exact finiteProfile_conditionalPairMomentV5 R hR q h0 hq p k hMass g x F G

end SKUpper.Marked
