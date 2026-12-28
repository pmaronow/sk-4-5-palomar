module
public import SKUpper.MarkedAdapters.FiniteGaussianFlatLogBoundsV4
public import SKUpper.MarkedAdapters.FiniteGaussianLogJetIntegralV4
public import FourPapersCommon.FiniteCascadeTreeReferenceSpins
import all SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
import QuantitativePaper.GaussianColeHopfCoordinateJets
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Classical

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy FiniteCascadeGenealogy

open private measurable_terminalSamplesV4 from SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4

private abbrev FlatGaussian (I J : Type) [Fintype I] [Fintype J] {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FiniteStateGaussianInput (J ⊕ GaussianCoordinateIndex I T)

private abbrev FlatSample (S I J : Type) [Fintype I] [Fintype J] {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FlatGaussian I J T × TerminalSpins S T

private theorem measurable_iteratedDeriv_slice {A : Type} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] (f : A × ℝ → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 f (univ ×ˢ U))
    (i : ℕ) (hi : i ≤ 2) (t : ℝ) (ht : t ∈ U) :
    Measurable (fun a : A => iteratedDeriv i (fun x => f (a,x)) t) := by
  have hD := QuantitativePaper.continuousOn_fieldSlice_iteratedFDeriv_on_open
    f (univ ×ˢ U) (isOpen_univ.prod hU) hF hi
  have hLift : ContinuousOn (fun a : A => (a,t)) univ :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hMaps : MapsTo (fun a : A => (a,t)) univ (univ ×ˢ U) :=
    fun _ _ => ⟨mem_univ _,ht⟩
  have hEval : Continuous (fun a : A => iteratedFDeriv ℝ i (fun x => f (a,x)) t) :=
    continuousOn_univ.mp (hD.comp hLift hMaps)
  have hh := hEval.eval_const (fun _ : Fin i => (1 : ℝ))
  simpa only [Function.comp_def,← iteratedDeriv_eq_iteratedFDeriv] using hh.measurable

theorem contDiffOn_finiteGaussianSpinNumeratorV4
    {S I J : Type} [Fintype S] [Fintype I] [Fintype J] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (L : ℝ → ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    {U : Set ℝ} (hU : IsOpen U) (l u : ℝ) (hc : Icc l u ⊆ U)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (hL : ∀ j < d, ContDiffOn ℝ ∞ (fun t => L t j) U)
    (hF : ∀ j ≤ d, ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianTerminalCascade V a (L p.1) j p.2) (U ×ˢ univ))
    (B : ℝ → FiniteStateGaussianInput J →L[ℝ] FiniteStateField S) (hB : ContDiffOn ℝ ∞ B U)
    (P : Samples S T.asGenealogy → ℝ) (hP : Measurable P)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ σ, |P σ| ≤ C) :
    ContDiffOn ℝ 2 (fun t => finiteGaussianSpinNumeratorV4 V a (L t) s T (B t) P) (Ioo l u) := by
  let W := Ioo l u
  let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=S) (I:=I) (J:=J) T
  let F := fun t (p : FlatSample S I J T) => finiteGaussianFlatLogWeightV4 V a (L t) s T (B t) p
  let f : FlatSample S I J T → ℝ := fun p => P (terminalSamplesV4 T p.2)
  have hf : Measurable f := by
    change Measurable (P ∘ terminalSamplesV4 T ∘ Prod.snd)
    exact hP.comp ((measurable_terminalSamplesV4 (S:=S) T).comp measurable_snd)
  have hZ (σ : TerminalSpins S T) :
      ContDiffOn ℝ 2 (fun p : ℝ × FlatGaussian I J T => F p.1 (p.2,σ)) (U ×ˢ univ) :=
    contDiffOn_finiteGaussianFlatLogWeightV4 V a U 2 L s T B
      (fun j hj => (hL j hj).of_le (by simp)) (hB.of_le (by simp))
      (fun j hj p hp => ((hF j hj).smooth p hp).of_le (by simp) |>.contDiffWithinAt) σ
  have hFin (p : FlatSample S I J T) : ContDiffOn ℝ 2 (fun t => F t p) W :=
    (hZ p.2).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ ht => ⟨hc (Ioo_subset_Icc_self ht),mem_univ _⟩)
  have hMeas (i : ℕ) (hi : i ≤ 2) (t : ℝ) (ht : t ∈ W) :
      Measurable (fun p : FlatSample S I J T => iteratedDeriv i (fun x => F x p) t) := by
    apply measurable_from_prod_countable_left
    intro σ
    have hJoint : ContDiffOn ℝ 2 (fun p : FlatGaussian I J T × ℝ => F p.2 (p.1,σ)) (univ ×ˢ U) :=
      (hZ σ).comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hp => ⟨hp.2,mem_univ _⟩)
    exact measurable_iteratedDeriv_slice (fun p : FlatGaussian I J T × ℝ => F p.2 (p.1,σ))
      hU hJoint i hi t (hc (Ioo_subset_Icc_self ht))
  choose K R hK hR hV hD using fun σ : TerminalSpins S T =>
    finiteGaussianFlatLogWeight_boundsV4 V a ha L hU l u hc s T hL hF B hB σ
  let K₀ := ∑ σ, K σ
  let R₀ := ∑ σ, R σ
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg (fun σ _ => hK σ)
  have hR₀ : 0 ≤ R₀ := Finset.sum_nonneg (fun σ _ => hR σ)
  have HK (σ : TerminalSpins S T) : K σ ≤ K₀ :=
    Finset.single_le_sum (fun τ _ => hK τ) (Finset.mem_univ σ)
  have HR (σ : TerminalSpins S T) : R σ ≤ R₀ :=
    Finset.single_le_sum (fun τ _ => hR τ) (Finset.mem_univ σ)
  have : IsFiniteMeasure (terminalSpinCountingLaw S T) := isFiniteMeasure_terminalSpinCountingLaw S T
  have hMom : Integrable (fun p : FlatSample S I J T => Real.exp ((K₀+2*R₀)*‖p.1‖)) μ :=
    (integrable_exp_mul_norm_gaussian (stdGaussian (FlatGaussian I J T)) (K₀+2*R₀)).comp_fst (terminalSpinCountingLaw S T)
  have hI := contDiffOn_expLogJetIntegral_of_expBoundsV4 μ W isOpen_Ioo F f hFin hMeas hf
    C K₀ hC hK₀ (fun p => hb (terminalSamplesV4 T p.2)) (fun p => ‖p.1‖) (fun _ => norm_nonneg _)
    R₀ hR₀ hMom (fun t ht p => (hV p.2 t ht p.1).trans
      (mul_le_mul_of_nonneg_right (HK p.2) (by positivity))) (by
      intro i _ hi t ht p
      rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact (hD p.2 i hi t ht p.1).trans
        (mul_le_mul (HK p.2) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (HR p.2) (norm_nonneg _)))
          (Real.exp_pos _).le hK₀))
  apply hI.congr
  intro t _
  exact finiteGaussianSpinNumeratorV4_eq_flat V a ha (L t) s T (B t) P hP C hC hb

end SKUpper.Marked
