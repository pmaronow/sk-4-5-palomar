module
public import SKUpper.MarkedAdapters.FiniteRootAffineSchedule
public import SKUpper.MarkedAdapters.AffineGaussianSplitSchedule
import FourPapersCommon.FiniteStateCascadeTraceTelescope
import all SKUpper.MarkedAdapters.NumeratorCovariance
import all SKUpper.MarkedAdapters.AffineGaussianSplitSchedule
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open Filter MeasureTheory Set ProbabilityTheory QuantitativePaper FourPapersCommon SpinGlass.AT
open scoped Topology NNReal ENNReal Classical BigOperators

namespace SKUpper.Marked

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private sub_axis_covariance from SKUpper.MarkedAdapters.NumeratorCovariance
open private pairedInput_even pairedInput_odd pairedIncreasing_even pairedIncreasing_odd from
  SKUpper.MarkedAdapters.AffineGaussianSplitSchedule

section GaussianScores

variable {S I : Type} [Fintype S] [Fintype I] [Nonempty S] [DecidableEq I]
  [MeasurableSpace S] [MeasurableSingletonClass S]

private def covarianceTail (G : ℕ → S → S → ℝ) (n p : ℕ) : S → S → ℝ :=
  ∑ j ∈ Finset.range n, if p ≤ j then G j else 0

private theorem scheduled_score (V : S → ℝ) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    (A : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (up : ℕ → Bool)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (H : FiniteStateField S) :
    let L := fun j => finiteStateScheduleScale (up j) t • A j
    let G := fun j => (if up j then (1 : ℝ) else -1) • finiteStateSpectralCovariance (A j)
    let B := covarianceTail G n
    let D := finiteStateCascadeDiagonalMoment V a L n H
    let P := fun p => finiteStateCascadeCovarianceMoment V a L p (n-p) H
    HasDerivAt (fun u => finiteStateGaussianScheduledTerminalCascade V a A up n u H)
      ((D (B 0) + (a 0 - 1) * P 0 (B 0) +
        ∑ p ∈ Finset.range n, (a (p+1) - a p) * P (p+1) (B (p+1))) / 2) t := by
  dsimp only
  let L := fun j => finiteStateScheduleScale (up j) t • A j
  let G := fun j => (if up j then (1 : ℝ) else -1) • finiteStateSpectralCovariance (A j)
  let D := finiteStateCascadeDiagonalLinear V a ha L n H
  let P := fun p => finiteStateCascadePairLinear V a ha L n p H
  have h := hasDerivAt_finiteStateGaussianScheduledTerminal_time V a ha A up n t ht H
  rw [finiteStateGaussianScheduledTerminal_time_eq_responses V a ha A up n t ht] at h
  have hsum : (∑ j ∈ Finset.range n, (if up j then (1 : ℝ) else -1) *
      finiteStateCascadeCovarianceResponse V a L j (n-j) H (A j)) =
      ∑ j ∈ Finset.range n, cascadeCovarianceResponseLinear D P a j (G j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [finiteStateCascadeCovarianceResponse_eq_linear V a ha L n j (Finset.mem_range.mp hj).le]
    rw [show G j = _ from rfl, map_smul, smul_eq_mul]
  change HasDerivAt _ ((1 / 2 : ℝ) * ∑ j ∈ Finset.range n, (if up j then (1 : ℝ) else -1) *
    finiteStateCascadeCovarianceResponse V a L j (n-j) H (A j)) t at h
  rw [hsum] at h
  have hb (p : ℕ) : cascadeCovarianceGap 0 (fun j => -G j) n p = covarianceTail G n p := by
    unfold covarianceTail cascadeCovarianceGap
    rw [zero_sub, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have he := cascadeCovarianceResponse_telescope D P a n 0 (fun j => -G j)
  simp_rw [hb, map_zero, zero_sub, map_neg, Finset.sum_neg_distrib, neg_neg] at he
  rw [he] at h
  change HasDerivAt _ ((D (covarianceTail G n 0) + (a 0 - 1) * P 0 (covarianceTail G n 0) +
    ∑ p ∈ Finset.range n, (a (p+1) - a p) * P (p+1) (covarianceTail G n (p+1))) / 2) t
  exact h.congr_deriv (by ring)

end GaussianScores

private theorem sum_range_suffix {E : Type*} [AddCommMonoid E] (f : ℕ → E) {n p : ℕ} (hp : p ≤ n) :
    (∑ j ∈ Finset.range n, if p ≤ j then f j else 0) = ∑ k ∈ Finset.range (n-p), f (p+k) := by
  have he : p+(n-p) = n := Nat.add_sub_of_le hp
  calc
    _ = ∑ j ∈ Finset.range (p+(n-p)), if p ≤ j then f j else 0 := by rw [he]
    _ = _ := by
      rw [Finset.sum_range_add]
      have hz : (∑ j ∈ Finset.range p, if p ≤ j then f j else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))
      rw [hz, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      simp

private theorem covarianceTail_at_retainedCut {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (q : ℕ → Level) (hq : Antitone q) (n : ℕ) (hn : q n = 0)
    (p : ℕ) (hp : p ≤ n) :
    let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) l
    let A := pairedInput (finiteRootScheduleInput (R 0) q n) (finiteRootScheduleInput (R 1) q n)
    covarianceTail (fun j => (if pairedIncreasing j then (1 : ℝ) else -1) • finiteStateSpectralCovariance (A j))
      (2*(n+1)) (2*p) = fun σ τ => incidentVariance D * sourcePairTest D color (sourceDefect D) (q p) σ τ := by
  intro R A
  let G₀ := finiteRootScheduleInput (R 0) q n
  let G₁ := finiteRootScheduleInput (R 1) q n
  let G := fun j => (if pairedIncreasing j then (1 : ℝ) else -1) • finiteStateSpectralCovariance (A j)
  change covarianceTail G (2*(n+1)) (2*p) = _
  have he : covarianceTail G (2*(n+1)) (2*p) =
      ∑ j ∈ Finset.range (n+1), if p ≤ j then finiteStateSpectralCovariance (G₁ j) -
        finiteStateSpectralCovariance (G₀ j) else 0 := by
    rw [covarianceTail, sum_pairedRange]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : p ≤ j
    · simp only [hj, show 2*p ≤ 2*j by omega, show 2*p ≤ 2*j+1 by omega, ite_true, G, A,
        pairedInput_even, pairedInput_odd, pairedIncreasing_even, pairedIncreasing_odd,
        Bool.false_eq_true, ite_false, neg_one_smul, one_smul]
      exact neg_add_eq_sub _ _
    · simp [hj, show ¬ 2*p ≤ 2*j by omega, show ¬ 2*p ≤ 2*j+1 by omega]
  rw [he, Finset.sum_range_succ, ite_eq_left hp, sum_range_suffix _ hp]
  funext σ τ
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply]
  have hF (s : ℝ) : (∑ k ∈ Finset.range (n-p),
        finiteStateSpectralCovariance (finiteRootScheduleInput (R s) q n (p+k)) σ τ) =
      ∑ k ∈ Finset.range (n-p), finiteStateSpectralCovariance
        (rowGaussianInput (R s) (q (p+k+1)) (q (p+k))) σ τ := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteRootScheduleInput_covariance,ite_eq_left (by have := Finset.mem_range.mp hk; omega)]
  have hr (u : ℝ) : AdmissibleRow (R u) := admissible_rounded _
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color u)) M l
  have hn' : q (p+(n-p)) = 0 := by simpa only [Nat.add_sub_of_le hp] using hn
  have hOne := finiteGaussianCovarianceAtCut_eqV4 (R 1) (hr 1) q hq p (n-p) hn' σ τ
  have hZero := finiteGaussianCovarianceAtCut_eqV4 (R 0) (hr 0) q hq p (n-p) hn' σ τ
  unfold finiteGaussianCovarianceAtCutV4 at hOne hZero
  have hrhs (u : ℝ) : NumeratorCovariance.rowEnergyCovariance (R u) (q p) σ τ =
      NumeratorCovariance.rowEnergyCovariance (twoProbeRow D (sourceAxis ζ color u)) (q p) σ τ := rfl
  rw [hrhs] at hOne hZero
  rw [Finset.sum_sub_distrib]
  dsimp only [G₀,G₁]
  rw [hF 1,hF 0]
  simp only [finiteRootScheduleInput_covariance,lt_irrefl,ite_false]
  have e1 := sub_axis_covariance D ζ color (q p) σ τ (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  have e0 := sub_axis_covariance D ζ color (q p) σ τ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  linear_combination hOne - hZero + e1 - e0

set_option maxHeartbeats 1600000 in

theorem rounded_root_interior_scoreV4 {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (q : ℕ → Level) (hq : Antitone q) (h0 : q 0 = 1) (n : ℕ) (hn : q n = 0)
    (hMass : ∀ j < n, Disjoint (range (M.round l)) (Ioo (q (j+1)) (q j)))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) l
    let a := finiteRootScheduleMass (R 0) q n
    let L := finiteRootScheduleInput (R x) q n
    let P := fun p => finiteStateCascadeCovarianceMoment (fun (_ : SourceSpin D) => 0) a L p (n+1-p) 0
      (sourcePairTest D color (sourceDefect D) (q p))
    HasDerivAt (fun u => rootNormalizer (R u))
      (-(rootNormalizer (R x)) * (D.s * (incidentVariance D / 2) *
        ((1-a 0) * P 0 + ∑ p ∈ Finset.range n, (a p - a (p+1)) * P (p+1)))) x := by
  intro R a L P
  let A := finiteRootScheduleInput (R 0) q n
  let B := finiteRootScheduleInput (R 1) q n
  let V := fun (_ : SourceSpin D) => (0 : ℝ)
  let F := fun u => finiteStateGaussianScheduledTerminalCascade V (pairedMass a) (pairedInput A B)
    pairedIncreasing (2*(n+1)) u 0
  have hr (u : ℝ) : AdmissibleRow (R u) := admissible_rounded _
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color u)) M l
  have ha (j : ℕ) : 0 ≤ a j := by
    simp only [a,finiteRootScheduleMass]
    split_ifs
    · exact Paper.parisiCDF_nonneg _ _
    · exact D.floorRange.1.le
  have hcov (u : ℝ) (hu : u ∈ Icc 0 1) : ∀ j σ τ,
      finiteStateSpectralCovariance (finiteRootScheduleInput (R u) q n j) σ τ =
        (1-u) * finiteStateSpectralCovariance (A j) σ τ + u * finiteStateSpectralCovariance (B j) σ τ :=
    finiteRootSchedule_covariance_affine M l D K tag domain ζ color q hq n hu
  have he (u : ℝ) (hu : u ∈ Icc 0 1) : rootNormalizer (R u) = Real.exp (D.s * F u) := by
    have hvalue := logRootNormalizer_eq_finiteRootSchedule (R u) (hr u) q h0 hq n hn
      (fun j hj => roundedProfile_zero_openCellV3 M (twoProbeRow D (sourceAxis ζ color u)) l _ _ (hMass j hj))
    have heV : rowEnergy (R u) 0 0 = V := by
      funext σ
      simp [R, RetainedMesh.row, twoProbeRow, rowEnergy, V]
    rw [heV] at hvalue
    have hh := congrFun (affinePairedPotential_eq V a ha A B (finiteRootScheduleInput (R u) q n) hu
      (hcov u hu) (n+1)) 0
    have his : (R u).s = D.s := rfl
    have hmass : finiteRootScheduleMass (R u) q n = a := rfl
    rw [his,hmass,← hh] at hvalue
    have hF : F u = finiteStateGaussianTerminalCascade V (pairedMass a)
        (pairedCurrent A B u) (2*(n+1)) 0 := by
      unfold F
      rw [finiteStateGaussianScheduledTerminalCascade_eq_current]
      rfl
    rw [← hF] at hvalue
    have ht := (div_eq_iff D.floorRange.1.ne').mp hvalue
    rw [mul_comm] at ht
    rw [← ht, Real.exp_log (rootNormalizer_pos (R u) (rootTilt _ _ (hr u)))]
  have hd := scheduled_score V (pairedMass a) (fun p => ha (p/2)) (pairedInput A B) pairedIncreasing
    (2*(n+1)) hx 0
  dsimp only at hd
  let C := covarianceTail (fun p => (if pairedIncreasing p then (1 : ℝ) else -1) •
    finiteStateSpectralCovariance (pairedInput A B p)) (2*(n+1))
  let W := pairedCurrent A B x
  let E := fun p => finiteStateCascadeCovarianceMoment V (pairedMass a) W p (2*(n+1)-p) 0 (C p)
  let E₀ := finiteStateCascadeDiagonalMoment V (pairedMass a) W (2*(n+1)) 0 (C 0)
  change HasDerivAt F ((E₀ + (pairedMass a 0 - 1) * E 0 +
    ∑ p ∈ Finset.range (2*(n+1)), (pairedMass a (p+1) - pairedMass a p) * E (p+1)) / 2) x at hd
  have ht (p : ℕ) (hp : p ≤ n) : C (2*p) =
      fun σ τ => incidentVariance D * sourcePairTest D color (sourceDefect D) (q p) σ τ :=
    covarianceTail_at_retainedCut M l D K tag domain ζ color q hq n hn p hp
  have hdiag : E₀ = 0 := by
    unfold E₀ finiteStateCascadeDiagonalMoment
    rw [show C 0 = _ from ht 0 (Nat.zero_le _), h0]
    simp_rw [NumeratorCovariance.sourcePairTest_diagonal_one D domain.2.1 color, mul_zero]
    exact integral_zero _ _
  have hpair (p : ℕ) (hp : p ≤ n) : E (2*p) = incidentVariance D * P p := by
    unfold E
    rw [ht p hp, finiteStateCascadeCovarianceMoment, integral_const_mul]
    rw [show 2*(n+1)-2*p = 2*(n+1-p) by omega]
    rw [affinePairedSplit_eq V a ha A B L (Ioo_subset_Icc_self hx) (hcov x (Ioo_subset_Icc_self hx)) p (n+1-p) 0]
    rfl
  have hsum : (∑ p ∈ Finset.range (2*(n+1)), (pairedMass a (p+1) - pairedMass a p) * E (p+1)) =
      -(incidentVariance D) * ∑ p ∈ Finset.range n, (a p - a (p+1)) * P (p+1) := by
    rw [sum_pairedRange, Finset.sum_range_succ]
    have hh (p : ℕ) : (pairedMass a (2*p+1) - pairedMass a (2*p)) * E (2*p+1) +
        (pairedMass a (2*p+1+1) - pairedMass a (2*p+1)) * E (2*p+1+1) =
        (a (p+1) - a p) * E (2*(p+1)) := by
      simp only [pairedMass, show (2*p+1)/2 = p by omega, show (2*p)/2 = p by omega,
        show 2*p+1+1 = 2*(p+1) by omega, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        sub_self, zero_mul, zero_add]
    simp_rw [hh]
    simp only [a, finiteRootScheduleMass, show ¬n + 1 < n by omega, lt_irrefl, ite_false, sub_self, zero_mul, add_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hpair (p+1) (Finset.mem_range.mp hp)]
    ring
  rw [hdiag,hsum,show pairedMass a 0 = a 0 from rfl,show E 0 = _ from hpair 0 (Nat.zero_le _)] at hd
  have hd' := (hd.const_mul D.s).exp
  have hlocal : (fun u => rootNormalizer (R u)) =ᶠ[𝓝 x] (fun u => Real.exp (D.s * F u)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact he u (Ioo_subset_Icc_self hu)
  apply (hd'.congr_of_eventuallyEq hlocal).congr_deriv
  rw [← he x (Ioo_subset_Icc_self hx)]
  ring

end SKUpper.Marked
