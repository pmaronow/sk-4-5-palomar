module
public import SKUpper.MarkedAdapters.FiniteProfileSplitLawV4
public import SKUpper.MarkedAdapters.FiniteRootOldDisorderLawV4
public import SKUpper.MarkedAdapters.FiniteSplitKernelV4
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
public import FourPapersCommon.FiniteStateCascadeRecurrence

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon FiniteTerminalGenealogy

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

theorem finiteProfile_conditionalMeanV5 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p : ℕ)
    (hMass : ∀ j < p, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (g : Couplings m) (x : Fin m → ℝ) (K : FiniteStateField (Configuration m)) :
    let V := rowEnergy R 0 0
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    let L := fun j => rowGaussianInput R (q (j+1)) (q j)
    fderiv ℝ (finiteStateGaussianTerminalCascade V a L p)
      (finiteProfileField x + finiteOldDisorderStateV4 R g) K =
        sourceConditionalMean R g (q p) x (fun σ => K σ) := by
  intro V a L
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  rw [sourceConditionalMean_eq_terminalV4 R hR,finiteProfile_terminalLawV4 R hR g q h0 hq p hMass x,
    rowEnergy_eq_oldStateV4,finiteStateCascadeGibbsKernel_terminal_add V (finiteOldDisorderStateV4 R g) a ha L p,
    Kernel.comap_apply,fderiv_finiteStateGaussianTerminalCascade_eq_gibbsMean V a ha L p]

theorem finiteProfile_conditionalPairMomentV5 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p k : ℕ)
    (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (g : Couplings m) (x : Fin m → ℝ) (K M : FiniteStateField (Configuration m)) :
    let V := rowEnergy R 0 0
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    let L := fun j => rowGaussianInput R (q (j+1)) (q j)
    finiteStateCascadePairMoment V a L p k (finiteProfileField x + finiteOldDisorderStateV4 R g) K M =
      ∫ σ, K σ.1 * M σ.2 ∂(((rowTerminalFromV3 R (q p) ×ₖ rowTerminalFromV3 R (q p)) ∘ₖ
        rowFieldEndpointV3 R (q (p+k)) (q p)) (g,x)) := by
  intro V a L
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  have hlaw := finiteProfile_splitLawV4 R hR g q h0 hq p k hMass x
  rw [rowEnergy_eq_oldStateV4,← finiteSplitKernelV4_apply,
    finiteSplitKernel_terminal_addV4 V (finiteOldDisorderStateV4 R g) a ha L p k,
    Kernel.comap_apply,finiteSplitKernelV4_apply] at hlaw
  rw [finiteStateCascadePairMoment_eq_splitLaw V a ha L,hlaw]

end SKUpper.Marked
