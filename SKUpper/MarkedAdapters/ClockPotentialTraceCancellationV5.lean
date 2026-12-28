module
public import SKUpper.MarkedAdapters.ClockMovingCellVarianceV5
public import SKUpper.MarkedAdapters.FiniteCumulativeClock
public import FourPapersCommon.FiniteCascadeBinaryFeature
import all SKUpper.MarkedAdapters.CompensatingClockFiniteEntry
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open SpinGlass.AT

set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.ClockRetained

open private extendedMean_monotone_here sourceDomain_posTime from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private finiteStateClockRankOne_siteCovariance from SKUpper.MarkedAdapters.CompensatingClockFiniteEntry

theorem finiteClockPotentialTraceCancellationV5 {S I : Type} [Fintype S] [Fintype I] [DecidableEq I]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (hTop : a 0 = 1)
    (A : ℕ → ClockGaussianInput (S := S) (I := I))
    (L : ℝ → ℕ → ClockGaussianInput (S := S) (I := I)) (i : I)
    (H K : FiniteStateField S) (hK : ∀ σ, K σ * K σ = 1)
    (Q : ℕ → ℝ) (hQ : Antitone Q)
    (hCov : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j σ τ, finiteStateSpectralCovariance (L t j) σ τ =
      finiteStateSpectralCovariance (A j) σ τ + t *
        finiteStateSpectralCovariance (finiteStateClockRankOne i K (Q j-Q (j+1))) σ τ)
    (d : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 1) (offset : ℝ) :
    let U := finiteStateGaussianTerminalCascade V a (L t) d
    let P := fun p => finiteStateCascadePairMoment V a (L t) (p+1) (d-(p+1)) H K K
    let J := (fderiv ℝ U H K)^2
    let S := fderiv ℝ (fderiv ℝ U) H K K
    HasDerivAt (fun z => finiteStateGaussianTerminalCascade V a (L z) d H)
      ((Q 0-offset - ∑ p ∈ Finset.range d, (a p-a (p+1))*P p*(Q (p+1)-offset) -
        (Q d-offset)*a d*J - (Q d-offset)*S)/2) t := by
  intro U P J S
  have ht' := (finiteStateCumulativeClock_derivative V a ha hTop A L i H K hK Q hQ hCov d t ht).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  apply ht'.congr_deriv
  have h := finiteStateCascadeBinaryFeature_second V a ha (L t) d H K hK
  simp only [hTop,sub_self,zero_mul,sub_zero] at h
  simp_rw [← finiteStateCascadePairMoment_eq_splitLaw V a ha (L t)] at h
  change S+a d*J = 1-∑ p ∈ Finset.range d, (a p-a (p+1))*P p at h
  have hsum :
      (∑ p ∈ Finset.range d, (a p-a (p+1))*P p*(Q (p+1)-offset)) =
        (∑ p ∈ Finset.range d, (a p-a (p+1))*P p*(Q (p+1)-Q d)) +
          (Q d-offset) * ∑ p ∈ Finset.range d, (a p-a (p+1))*P p := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  change (Q 0-Q d-∑ p ∈ Finset.range d, (a p-a (p+1))*P p*(Q (p+1)-Q d))/2 = _
  rw [hsum]
  linear_combination (Q d-offset)/2*h

theorem roundedClockPotentialTraceCancellationV5 (D : Trial) (K₀ : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K₀ tag) (ζ : SourceParameters) (color : Fin 2)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) {k : ℕ} (G : OriginalTree k)
    (h₁ : G.level 1 = 1) (g : Couplings ((D.N-1)+2))
    (H : FiniteStateField (SourceSpin D)) (d : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let R := fun z => M.row (compensatingOnlyRow D ζ color (1-z)) j
    let a := fun p => Paper.parisiCDF (R 0).μ (G.level (p+1))
    let L := fun z p => rowGaussianInput (R z) (G.level (p+1)) (G.level p)
    let V := rowEnergy (R 0) g 0
    let K := finiteClockSiteFeature (probeSite D color)
    let Q := fun p => incidentVariance D * extendedMean D (G.level p)
    let U := finiteStateGaussianTerminalCascade V a (L t) d
    let P := fun p => finiteStateCascadePairMoment V a (L t) (p+1) (d-(p+1)) H K K
    HasDerivAt (fun z => finiteStateGaussianTerminalCascade V a (L z) d H)
      ((incidentVariance D - ∑ p ∈ Finset.range d, (a p-a (p+1))*P p*Q (p+1) -
        Q d * a d * (fderiv ℝ U H K)^2 - Q d * fderiv ℝ (fderiv ℝ U) H K K)/2) t := by
  intro R a L V K Q U P
  have hTop : a 0 = 1 := by
    dsimp only [a, Nat.zero_add]
    rw [h₁]
    exact Paper.parisiCDF_eq_one_of_one_le _ le_rfl
  have hQ : Antitone Q := fun _ _ h => mul_le_mul_of_nonneg_left
    (extendedMean_monotone_here D (sourceDomain_posTime domain) (G.schedule.1 h)) (incidentVariance_nonneg D)
  have hK (σ : SourceSpin D) : K σ * K σ = 1 := by
    change Paper.spinSign (σ (probeSite D color))*Paper.spinSign (σ (probeSite D color)) = 1
    rw [← pow_two,Paper.spinSign_sq]
  have hCov (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (p : ℕ) (σ τ : SourceSpin D) :
      finiteStateSpectralCovariance (L z p) σ τ = finiteStateSpectralCovariance (L 0 p) σ τ + z *
        finiteStateSpectralCovariance (finiteStateClockRankOne (probeSite D color) K (Q p-Q (p+1))) σ τ := by
    have hz' : 1-z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    have h := finiteClockFieldCovariance_affineV5 D K₀ tag domain ζ color
      (G.schedule.1 (Nat.le_succ p)) σ τ hz'
    change finiteStateSpectralCovariance (L z p) σ τ = _ at h
    rw [finiteStateClockRankOne_siteCovariance _ _ (sub_nonneg.mpr (hQ (Nat.le_succ p)))]
    change _ = _ + z * ((Q p-Q (p+1)) * Paper.spinSign (σ (probeSite D color)) *
      Paper.spinSign (τ (probeSite D color)))
    have hBase : L 0 p = rowGaussianInput (compensatingOnlyRow D ζ color 1)
        (G.level (p+1)) (G.level p) := by
      simp only [L,R,sub_zero]
      rfl
    rw [hBase,h]
    dsimp only [Q]
    simp only [sub_sub_cancel,sourceProbeFeature,Nat.succ_eq_add_one]
    ring
  have h := finiteClockPotentialTraceCancellationV5 V a (fun _ => Paper.parisiCDF_nonneg _ _)
    hTop (L 0) L (probeSite D color) H K hK Q hQ hCov d t ht 0
  simpa only [Q, G.schedule.2.1, extendedMean_one, mul_one, sub_zero] using h

end SKUpper.Marked.ClockRetained
