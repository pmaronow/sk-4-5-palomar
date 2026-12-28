module
public import UCenterKinematics
public import UActualNormalizer
public import SKUpper.MarkedAdapters.FiniteRootPairPassV4
import all SKUpper.MarkedAdapters.FiniteRootPairPassV4
import all SKUpper.MarkedAdapters.FiniteRootInteriorScoreV4
import all SKUpper.MarkedAdapters.FiniteRootAffineSchedule
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.MarkedAdapters.NumeratorCovariance
import all SKUpper.MarkedAdapters.AffineGaussianSplitSchedule
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory QuantitativePaper FourPapersCommon SpinGlass.AT
open SKUpper SKUpper.Marked
open scoped Topology NNReal ENNReal Classical BigOperators

namespace SKSharp
noncomputable section

open private covarianceTail scheduled_score sum_range_suffix from SKUpper.MarkedAdapters.FiniteRootInteriorScoreV4
open private pairedInput_even pairedInput_odd pairedIncreasing_even pairedIncreasing_odd from
  SKUpper.MarkedAdapters.AffineGaussianSplitSchedule
open private sub_axis_covariance from SKUpper.MarkedAdapters.NumeratorCovariance
open private profileRoot_eq_profileMoment finiteRootValue_continuous finiteRootPairSlope_continuous tendsto_retimedPair from
  SKUpper.MarkedAdapters.FiniteRootPairPassV4
open private twoProbeClock_uniformLipschitz continuous_sourceAxis continuous_twoProbeRoot from
  SKUpper.MarkedAdapters.RetainedFiveGaussianV4

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem actualIndependentPair_integrable {D : Trial} (clock : VarianceClockGeometry D)
    {choices : SourceChoices D} (realized : RealizedSourceChoices D choices)
    {k : ℕ} {H : HistoryTree k} (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    Integrable (fun w => graftValue D ζ color
      (pairGraft ((choices k H).independent w).original) (fun _ => 1)) (freeRanks D.s) := by
  have := (normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
    H.original.depth H.original.level H.original.tree H.original.schedule.2.1
    H.original.schedule.1 H.original.schedule.2.2
  have h := ((realized k H hk).2 ζ color (fun _ => 1)).2.2.2.2
  simpa [rankedSourceTests, originalTestValue] using h

private theorem actualIndependentPair_abs_le {D : Trial} (clock : VarianceClockGeometry D)
    (ζ : SourceParameters) (color : Fin 2) (G : OriginalTree 2) :
    |graftValue D ζ color (pairGraft G) (fun _ => 1)| ≤ 2 := by
  have := (normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  rw [RootCovariance.pairGraft_eq_terminalTest]
  unfold originalTestValue
  rw [← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (C := (2 : ℝ))
    (μ := rawLaw (twoProbeRow D ζ) G.level G.tree) (f := fun y =>
      sourcePairTest D color (sourceDefect D) (meetLevel G.level (G.labels 0) (G.labels 1))
        (spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels 0) y.2)
        (spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels 1) y.2))
    (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact Marked.abs_sourcePairTest_le _ _ _ _ _))

private theorem actualRootSchedule_affine {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (clock : VarianceClockGeometry D)
    (ζ : SourceParameters) (color : Fin 2) (q : ℕ → Level) (hq : Antitone q) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (σ τ : SourceSpin D) :
    let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) l
    finiteStateSpectralCovariance (finiteRootScheduleInput (R t) q n j) σ τ =
      (1-t) * finiteStateSpectralCovariance (finiteRootScheduleInput (R 0) q n j) σ τ +
        t * finiteStateSpectralCovariance (finiteRootScheduleInput (R 1) q n j) σ τ := by
  intro R
  have hR (u : ℝ) := (rows_of_clockGeometry D clock).1 (sourceAxis ζ color u)
  simp only [finiteRootScheduleInput_covariance]
  by_cases hj : j < n
  · simp only [ite_eq_left hj]
    have hc (u : ℝ) (i) : Monotone ((R u).clock i) := ((hR u).2.2.2 i).2.1
    have hle := hq (Nat.le_succ j)
    rw [rowGaussianInput_covariance (R t) (hc t) hle, rowGaussianInput_covariance (R 0) (hc 0) hle,
      rowGaussianInput_covariance (R 1) (hc 1) hle]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [R, RetainedMesh.row]
    rw [sourceAxis_clock_affineV3 D ζ color ht i (q j), sourceAxis_clock_affineV3 D ζ color ht i (q (j+1))]
    ring
  · simp only [ite_eq_right hj]
    rw [rowBondGaussianInput_covarianceV4 (R t) (hR t).2.2.1,
      rowBondGaussianInput_covarianceV4 (R 0) (hR 0).2.2.1,
      rowBondGaussianInput_covarianceV4 (R 1) (hR 1).2.2.1]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [R, RetainedMesh.row]
    rw [sourceAxis_bondVar_affineV3 D ζ color ht e]
    ring

private theorem actualRootCovarianceTail {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (clock : VarianceClockGeometry D)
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
    ((rows_of_clockGeometry D clock).1 (sourceAxis ζ color u)) M l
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

private theorem actualFiniteRootInteriorScore {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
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
    ((rows_of_clockGeometry D clock).1 (sourceAxis ζ color u)) M l
  have ha (j : ℕ) : 0 ≤ a j := by
    simp only [a,finiteRootScheduleMass]
    split_ifs
    · exact Paper.parisiCDF_nonneg _ _
    · exact D.floorRange.1.le
  have hcov (u : ℝ) (hu : u ∈ Icc 0 1) : ∀ j σ τ,
      finiteStateSpectralCovariance (finiteRootScheduleInput (R u) q n j) σ τ =
        (1-u) * finiteStateSpectralCovariance (A j) σ τ + u * finiteStateSpectralCovariance (B j) σ τ :=
    actualRootSchedule_affine M l D clock ζ color q hq n hu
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
    actualRootCovarianceTail M l D clock ζ color q hq n hn p hp
  have hdiag : E₀ = 0 := by
    unfold E₀ finiteStateCascadeDiagonalMoment
    rw [show C 0 = _ from ht 0 (Nat.zero_le _), h0]
    simp_rw [NumeratorCovariance.sourcePairTest_diagonal_one D hN color, mul_zero]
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

theorem actualFiniteRootCreationRank {fixed : Set Level} (M : RetainedMesh fixed) (l : ℕ)
    (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (ζ : SourceParameters) (color : Fin 2) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let R := fun u => M.row (twoProbeRow D (sourceAxis ζ color u)) l
    HasDerivAt (fun u => rootNormalizer (R u))
      (-(rootNormalizer (R x)) * (incidentVariance D / 2 *
        (D.s * ∫ w, rowTestValue D (R x) (independentPairTreeV4 (M.round l (freeQuantile D w)))
          (independentPairTestV4 D color (M.round l (freeQuantile D w))) ∂freeRanks D.s))) x := by
  intro R
  obtain ⟨q,n,_,hq,h0,hn,_,_,_,_,hMesh⟩ := retainedProfile_supportingMeshV3 M (independentPairTreeV4 0) l
  let a := finiteRootScheduleMass (R x) q n
  let L := finiteRootScheduleInput (R x) q n
  let F := fun r => rowTestValue D (R x) (independentPairTreeV4 r) (independentPairTestV4 D color r)
  let P := fun p => finiteStateCascadeCovarianceMoment (fun (_ : SourceSpin D) => 0) a L p (n+1-p) 0
    (sourcePairTest D color (sourceDefect D) (q p))
  have hr := admissible_rounded _ ((rows_of_clockGeometry D clock).1 (sourceAxis ζ color x)) M l
  have hMass (j) (hj : j<n) : ((R x).μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0 :=
    roundedProfile_zero_openCellV3 M (twoProbeRow D (sourceAxis ζ color x)) l _ _ (hMesh j hj)
  have hV : rowEnergy (R x) 0 0 = fun (_ : SourceSpin D) => (0 : ℝ) := by
    funext σ
    simp [R,RetainedMesh.row,twoProbeRow,rowEnergy]
  have moment (p) (hp : p ≤ n) : P p = F (q p) := by
    have hsum : p+(n-p)=n := by omega
    have h := independentPair_full_splitLawV4 D (R x) hr q h0 hq p (n-p) (by rw [hsum]; exact hn)
      (by rw [hsum]; exact hMass) (independentPairTestV4 D color (q p))
    rw [hsum,hV] at h
    simp_rw [independentPairLabeledTestV4] at h
    rw [show n-p+1=n+1-p by omega] at h
    exact h.symm
  have hRank : (∫ w, F (M.round l (freeQuantile D w)) ∂freeRanks D.s) =
      (1-a 0)*F (q 0) + ∑ j ∈ Finset.range n, (a j-a (j+1))*F (q (j+1)) := by
    have hF : Measurable F := measurable_independentPairPhysicalCutV4 D (R x) hr color
    have hm : Measurable (M.round l ∘ freeQuantile D) := (M.measurable l).comp
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    calc
      _ = ∫ r, F r ∂(freeRanks D.s).map (M.round l ∘ freeQuantile D) :=
        (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by
        rw [roundedFreeQuantile_mapV4 D (sourceAxis ζ color x) M l]
        exact finiteProfile_freeRankSplitSumV4 (R x) hr q hq h0 n hn hMass F
          (integrable_independentPairPhysicalCutV4 D (R x) hr color)
  have hd := actualFiniteRootInteriorScore M l D hN clock ζ color q hq h0 n hn hMesh hx
  change HasDerivAt (fun u => rootNormalizer (R u))
    (-(rootNormalizer (R x)) * (D.s * (incidentVariance D / 2) *
        ((1-a 0) * P 0 + ∑ j ∈ Finset.range n, (a j - a (j+1)) * P (j+1)))) x at hd
  have sum : (∑ j ∈ Finset.range n, (a j-a (j+1))*P (j+1)) =
      ∑ j ∈ Finset.range n, (a j-a (j+1))*F (q (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [moment (j+1) (Finset.mem_range.mp hj)]
  rw [sum,moment 0 (Nat.zero_le _),← hRank] at hd
  apply hd.congr_deriv
  change -(rootNormalizer (R x)) * (D.s * (incidentVariance D / 2) * _) =
    -(rootNormalizer (R x)) * ((incidentVariance D / 2) * (D.s * ∫ w, F (M.round l (freeQuantile D w)) ∂freeRanks D.s))
  ring

theorem actualFiniteRootPairDerivative
    (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2)
    (j : ℕ) (u : ℝ) (hu : u ∈ Icc 0 1) :
    HasDerivWithinAt (profileMoment D H ζ color (fun _ => 1) j)
      (finiteRootPairSlopeV4 D (sourceMesh H.original) ζ color j u) (Icc 0 1) u := by
  have rows (x : ℝ) : AdmissibleRow (twoProbeRow D (sourceAxis ζ color x)) :=
    (rows_of_clockGeometry D clock).1 (sourceAxis ζ color x)
  rw [profileRoot_eq_profileMoment D H ζ color j rows]
  exact hasDerivWithinAt_Icc_of_continuous_derivative _ _
    (finiteRootValue_continuous D H ζ color j rows).continuousOn
    (finiteRootPairSlope_continuous D H ζ color j rows).continuousOn
    (fun x hx => actualFiniteRootCreationRank (sourceMesh H.original) j D hN clock ζ color hx) u hu

private theorem actualRootSlope_continuous (D : Trial) (clock : VarianceClockGeometry D)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    Continuous (fun x => rootPhysicalSlope D (choices k H) color (sourceAxis ζ color x)) := by
  have hL := (actualExtendedMean_regular D clock).2
  obtain ⟨C,hC⟩ := twoProbeClock_uniformLipschitz D hL
  have rows η := (rows_of_clockGeometry D clock).1 η
  let A := choices k H
  let V := fun x w => graftValue D (sourceAxis ζ color x) color (pairGraft (A.independent w).original) (fun _ => 1)
  have hz : Continuous (fun η => rootNormalizer (twoProbeRow D η)) :=
    continuous_twoProbeRoot D rows C hC H.original
  have hp (η : SourceParameters) : rootNormalizer (twoProbeRow D η) ≠ 0 :=
    (rowRoot_integrable_of_admissible _ (rows η)).1.2.ne'
  have hc (w : ℝ) : Continuous (fun x => V x w) := by
    let G := (A.independent w).original
    have h := ((FiveScore.continuous_twoProbeNumerator D rows C hC G
      (independentPairTestV4 D color (meetLevel G.level (G.labels 0) (G.labels 1)))).div hz hp).congr
      (fun η => mul_div_cancel_left₀ _ (hp η))
    simp only [V,RootCovariance.pairGraft_eq_terminalTest]
    exact h.comp (continuous_sourceAxis ζ color)
  let _ := freeRanks_finite D
  have integ : Continuous (fun x => ∫ w, V x w ∂freeRanks D.s) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
    · exact .of_forall fun t => (actualIndependentPair_integrable clock realized (H := H) hk (sourceAxis ζ color t) color).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact actualIndependentPair_abs_le clock (sourceAxis ζ color t)
          color (A.independent w).original
    · exact integrable_const _
    · exact .of_forall fun w => (hc w).tendsto x
  exact (hz.comp (continuous_sourceAxis ζ color)).neg.mul
    (continuous_const.mul (continuous_const.mul integ))

private theorem actualRootRetainedPairScore (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    profileSlopeLimit (profileMoment D H ζ color (fun _ => 1))
      (fun x => rootPhysicalSlope D (choices k H) color (sourceAxis ζ color x)) := by
  refine ⟨fun x hx => ?_, (actualRootSlope_continuous D clock choices realized H hk ζ color).continuousOn⟩
  have hL := (actualExtendedMean_regular D clock).2
  let ξ := sourceAxis ζ color x
  let R := twoProbeRow D ξ
  let M := sourceMesh H.original
  have hr : AdmissibleRow R := (rows_of_clockGeometry D clock).1 ξ
  have hroot := rounded_root_value R hr M
  have hpair := tendsto_retimedPair D (choices k H) (realized k H hk).1 ξ hr M color hL.continuous
  have hlim := hroot.neg.mul ((tendsto_const_nhds (x := incidentVariance D / 2)).mul
    ((tendsto_const_nhds (x := D.s)).mul hpair))
  apply hlim.congr
  intro j
  change finiteRootPairSlopeV4 D M ζ color j x = _
  exact ((actualFiniteRootPairDerivative D hN clock H ζ color j x hx).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x hx)).symm

theorem actualSourceRootHeat (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) :
    ActualSourceRootHeatOn D := by
  intro choices realized k H hk ζ color
  let R := fun x => twoProbeRow D (sourceAxis ζ color x)
  let M := sourceMesh H.original
  let F := profileMoment D H ζ color (fun _ => 1)
  have rows (x : ℝ) : AdmissibleRow (R x) :=
    (rows_of_clockGeometry D clock).1 (sourceAxis ζ color x)
  obtain ⟨hM,hL⟩ := actualExtendedMean_regular D clock
  obtain ⟨B,hB⟩ := constantProfileScoreBoundV4 D hM hL H ζ color
  have scores := actualRootRetainedPairScore D hN clock choices realized H hk ζ color
  have he (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 1) :
      profileSlope F j x = finiteRootPairSlopeV4 D M ζ color j x :=
    (actualFiniteRootPairDerivative D hN clock H ζ color j x hx).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have h := NumeratorCovariance.hasDerivWithinAt_of_bounded_slope_limits F (profileSlope F)
    (fun x => rootNormalizer (R x)) _ B
    (fun j x hx => by rw [he j x hx]; exact actualFiniteRootPairDerivative D hN clock H ζ color j x hx)
    (fun j => (finiteRootPairSlope_continuous D H ζ color j rows).continuousOn.congr (fun x hx => he j x hx)) hB
    (fun x _ => by simpa only [F,profileRoot_eq_profileMoment D H ζ color _ rows] using rounded_root_value (R x) (rows x) M)
    scores.1 scores.2 (ζ color).property
  have axis_here : sourceAxis ζ color (ζ color : ℝ) = ζ := by
    unfold sourceAxis sourceParameter
    rw [projIcc_of_mem _ (ζ color).property,Function.update_eq_self]
  simpa only [R,rootPhysicalSlope,axis_here] using h

end
end SKSharp
