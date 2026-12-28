module
public import Terminal
public import QuantitativePaper.VectorGridInterpolationDerivative
public import QuantitativePaper.VectorInterpolationDefectGridLimit
public import QuantitativePaper.VectorDyadicTime
public import QuantitativeFollowup.VectorFirstVariation
public import QuantitativeFollowup.ParisiFreeGrid
public import FRSB.ParisiGridTopology

@[expose] public section

open OverlapPaper hiding Configuration
open FourPapersCommon SKUpper MeasureTheory ProbabilityTheory
open QuantitativePaper QuantitativeFollowup Filter Set
open scoped Topology
namespace SKSharp
noncomputable section

namespace Grid
open SpinGlass.AT

variable (O : Trial) (μ : Paper.ParisiMeasure)

def root : ℝ := normalizedCGF (completionLaw O.N)
  (fun x => vectorMeasurePotential μ O.β (oldTime O) x 0) O.s

def mean : Level → ℝ :=
  vectorMeanOverlap (n := O.N) μ O.β (oldTime O) O.s (oldTimeBound O)

def second : Level → ℝ :=
  vectorConditionalReplicaDefect (n := O.N) μ O.β (oldTime O) O.s (oldTimeBound O)

def approx (j : ℕ) := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
def node (j : ℕ) (z : Level) := Paper.parisiGridRound (vectorDyadicIndex j) z
def scheme (j : ℕ) := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
def depth (j : ℕ) := vectorDyadicIndex j + 3
def after (j : ℕ) (z : Level) := depth j - vectorDyadicTimeIndex z j
def mass (j : ℕ) := vectorRootInterpolationMass (scheme μ j) O.s
def directions (j : ℕ) := vectorRootInterpolationScaledDirection (n := O.N)
  (scheme O.profile.val j) O.β (oldTime O)

theorem directions_eq (j : ℕ) :
    directions O j = vectorRootInterpolationScaledDirection (n := O.N)
      (scheme μ j) O.β (oldTime O) := by rfl

theorem order (j : ℕ) (z : Level) : after j z ≤ vectorDyadicIndex j + 2 := by
  unfold after depth vectorDyadicTimeIndex
  omega

theorem index (j : ℕ) (z : Level) : depth j - after j z = vectorDyadicTimeIndex z j :=
  Nat.sub_sub_self ((vectorDyadicTimeIndex_le z j).trans (by unfold depth; omega))

theorem position (j : ℕ) (z : Level) :
    vectorRootInterpolationOverlap (scheme μ j) (after j z) = node j z := by
  apply Subtype.ext
  change (scheme μ j).q (depth j - after j z) = _
  rw [index]
  exact vectorDyadicTimeIndex_node μ z j

def law (j : ℕ) (z : Level) : Measure (SpinPair O.N) :=
  finiteStateCascadeSplitLaw (fun _ : Configuration O.N => 0) (mass O μ j)
    (directions O j) (after j z) (depth j - after j z) 0

theorem prob (j : ℕ) (z : Level) : IsProbabilityMeasure (law O μ j z) :=
  isProbabilityMeasure_finiteStateCascadeSplitLaw _ _
    (vectorRootInterpolationMass_nonneg (scheme μ j) O.s O.floorRange.1.le) _ _ _ _

theorem root_eq (j : ℕ) :
    finiteStateGaussianTerminalCascade (fun _ : Configuration O.N => 0) (mass O μ j)
      (directions O j) (depth j) 0 = root O (approx μ j) := by
  have hq : (scheme μ j).q 1 = 0 := by simp [scheme,Paper.parisiGridRSBScheme]
  have h := vectorRootInterpolationCascade_eq_outer_average (n := O.N) (scheme μ j)
    O.β (oldTime O) O.s (oldTimeBound O) hq
  rw [finiteStateGaussianScheduledTerminalCascade_eq_current] at h
  rw [directions_eq O μ]
  refine h.trans ?_
  rw [root, normalizedCGF_of_ne _ _ O.floorRange.1.ne',sourceLogAverage,ite_eq_right O.floorRange.1.ne']
  simp only [cgf,mgf,approx,vectorMeasurePotential_grid_eq_finite μ j O.β (oldTime O)
    (oldTimeBound O)]
  rfl

theorem second_eq (hρ : 0 < O.ρ) (j : ℕ) (z : Level) :
    (∫ s, (overlap O.N s.1 s.2 - (node j z:ℝ))^2 ∂law O μ j z) =
      second O (approx μ j) (node j z) := by
  have ht : oldTime O < 1 := by unfold oldTime; linarith
  have h := vectorRootCascadeSplitDefect_grid_eq_actual O.positiveSize μ j O.β (oldTime O)
    O.s O.floorRange.1.le O.positiveBeta.ne' ht (after j z) (order j z)
  rw [show vectorRootInterpolationOverlap (Paper.parisiGridRSBScheme μ (vectorDyadicIndex j))
    (after j z) = node j z from position μ j z] at h
  rw [law, directions_eq O μ]
  exact h

set_option maxHeartbeats 1600000 in
theorem mean_eq (hρ : 0 < O.ρ) (j : ℕ) (z : Level) :
    (∫ s, overlap O.N s.1 s.2 ∂law O μ j z) = mean O (approx μ j) (node j z) := by
  have ht : oldTime O < 1 := by unfold oldTime; linarith
  let s := scheme μ j
  let p := after j z
  let i := depth j - p
  let q := node j z
  have hq : (q:ℝ) = s.q i := congrArg Subtype.val (position μ j z).symm
  have h0 : s.q 1 = 0 := by simp [s,scheme,Paper.parisiGridRSBScheme]
  let L := directions O j
  let a := mass O μ j
  have ha : ∀ l, 0 ≤ a l := vectorRootInterpolationMass_nonneg s O.s O.floorRange.1.le
  let K := finiteStateCascadeGibbsKernel (fun _ : Configuration O.N => 0) a L p
  let Q := fun m => finiteStateGaussianCascadeKernel a L
    (gtStateLogPartition (fun _ : Configuration O.N => 0)) (p+m)
  let _ : IsMarkovKernel K := isMarkovKernel_finiteStateCascadeGibbsKernel _ _ ha _ _
  have hQ : ∀ m, IsMarkovKernel (Q m) :=
    fun m => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel _ _ ha _ _
  let _ := isMarkovKernel_sourceKernelLaw _ hQ i
  let R := fun s : SpinPair O.N => overlap O.N s.1 s.2
  let F := fun H => ∫ z, R z ∂(K ×ₖ K) H
  have hF : Measurable F := (measurable_of_finite R).stronglyMeasurable.integral_kernel.measurable
  have hB (y) : |F y| ≤ 1 := by
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono (μ := (K ×ₖ K) y) (f := fun z => |R z|)
      Integrable.of_finite (integrable_const (1:ℝ))
      (fun z => abs_vectorOverlap_le_one O.positiveSize z.1 z.2)
    simpa using h
  have hEq : (∫ z, R z ∂law O μ j z) = sourceKernelExpectation Q i F 0 := by
    rw [sourceKernelExpectation_eq_integral _ hQ F hF 1 hB]
    change (∫ z, R z ∂((K ×ₖ K) ∘ₘ sourceKernelLaw Q i 0)) = _
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp Integrable.of_finite]
    rfl
  refine hEq.trans ?_
  have hp := order j z
  have hX := vectorRootInterpolation_expectation_eq_finite_node s O.β (oldTime O) O.s
    O.floorRange.1.le O.positiveBeta.ne' ht h0 p hp F hF 1 zero_le_one hB
  refine hX.trans ?_
  let ν := approx μ j
  have hI (l : Fin O.N) : Integrable (fun sample =>
      vectorMeasureSpinMean ν O.β (oldTime O) (oldTimeBound O) q sample l ^ 2)
      (vectorMeasureDisorderTilt ν O.β (oldTime O) O.s) := by
    simpa only [pow_two] using integrable_vectorMeanOverlap_mul ν O.β (oldTime O)
      O.s (oldTimeBound O) q q l
  have hM : mean O ν q = ∫ sample, (1/(O.N:ℝ)) * ∑ l : Fin O.N,
      vectorMeasureSpinMean ν O.β (oldTime O) (oldTimeBound O) q sample l ^ 2
        ∂vectorMeasureDisorderTilt ν O.β (oldTime O) O.s := by
    rw [integral_const_mul,integral_finsetSum _ (fun l _ => hI l)]
    unfold mean vectorMeanOverlap
    ring
  unfold ν approx at hM
  rw [vectorMeasureDisorderTilt_grid_eq_finite μ j O.β (oldTime O) O.s (oldTimeBound O)] at hM
  refine Eq.trans ?_ hM.symm
  apply integral_congr_ae
  have hMean := ae_all_iff.mpr fun l : Fin O.N =>
    vectorMeasure_grid_first_moment_eq_backward μ j O.β (oldTime O) O.s O.positiveBeta.ne' ht
      i (Nat.sub_le _ _) q hq l
  filter_upwards [hMean] with x hx
  change F (vectorInterpolationStateMap O.β (oldTime O)
    (vectorFiniteJointState s O.β (oldTime O) ht.le (s.q i).toNNReal x)) = _
  rw [← hq]
  unfold F R
  rw [Kernel.prod_apply,integral_overlap_spin_product]
  apply congrArg ((1/(O.N:ℝ)) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [hx l]
  exact congrArg (fun t : ℝ => t^2) (vectorRootInterpolation_gibbs_mean s O.β (oldTime O)
    O.s O.floorRange.1.le ht.le (fun σ => Paper.spinSign (σ l)) p hp _)

variable {μ} {ν τ : Paper.ParisiMeasure} {d : ℝ}

private theorem mass_eq (μ : Paper.ParisiMeasure) (j i : ℕ)
    (hi : i < vectorDyadicIndex j + 2) :
    mass O μ j i = Paper.parisiCDF μ
      (Paper.parisiGridSchemeOverlap (vectorDyadicIndex j) (vectorDyadicIndex j + 2 - i)) := by
  rw [mass,scheme,vectorRootInterpolationMass,ite_eq_left hi]
  change Paper.parisiGridSchemeMass μ (vectorDyadicIndex j) (vectorDyadicIndex j + 2 - i) = _
  rw [Paper.parisiGridSchemeMass, ite_eq_right (by omega : vectorDyadicIndex j + 2 - i ≠ 0)]
  exact parisiCDF_grid_at_node μ _ _

def Good (d : ℝ) (μ ν τ : Paper.ParisiMeasure) : Prop :=
  ∀ q ∈ Icc (0:ℝ) 1, Reciprocal.Compatible d (Paper.parisiCDF μ q)
    (Paper.parisiCDF ν q) (Paper.parisiCDF τ q)

theorem massCompatible (h : Good d μ ν τ) (j i : ℕ) :
    Reciprocal.Compatible d (mass O μ j i) (mass O ν j i) (mass O τ j i) := by
  by_cases hi : i < vectorDyadicIndex j + 2
  · rw [mass_eq O μ j i hi, mass_eq O ν j i hi, mass_eq O τ j i hi]
    apply h
    exact ⟨(scheme μ j).q_nonneg (by omega), (scheme μ j).q_le_one (by omega)⟩
  · have hd := (h 0 ⟨le_rfl,zero_le_one⟩).pos
    have hs := O.floorRange
    simp only [mass,vectorRootInterpolationMass,scheme,ite_eq_right hi]
    exact ⟨hd,hs.1,hs.1,by linarith [hs.2],hs.1,(add_div _ _ _).symm.le⟩

set_option maxHeartbeats 1000000 in
theorem oriented (hρ : 0 < O.ρ) (h : Good d μ ν τ) (z : Level) (t : ℝ) (j : ℕ) :
    let q := node j z
    let P := approx μ j
    let Q := approx ν j
    t*(mean O P q - mean O Q q) - t^2*(second O P q + second O Q q) ≤
      2 * Reciprocal.gap d (root O P) (root O Q) (root O (approx τ j)) := by
  let X := fun s : SpinPair O.N => overlap O.N s.1 s.2 - (node j z:ℝ)
  have hb (π : Paper.ParisiMeasure) :
      (∫ s, X s ∂law O π j z) = mean O (approx π j) (node j z) - node j z := by
    let := prob O π j z
    unfold X
    rw [integral_sub Integrable.of_finite (integrable_const _),mean_eq O π hρ,
      integral_const,probReal_univ,one_smul]
  have hc : t*((∫ s, X s ∂law O μ j z) - ∫ s, X s ∂law O ν j z) -
      t^2*((∫ s, X s ^ 2 ∂law O μ j z) + ∫ s, X s ^ 2 ∂law O ν j z) ≤
      2 * Reciprocal.cost (fun _ : Configuration O.N => 0) (directions O j) d
        (mass O μ j) (mass O ν j) (mass O τ j) (after j z + (depth j - after j z)) 0 :=
    Entropy.oneSided _ _ (massCompatible O h j) _ _ _ X t
  have ha : after j z ≤ depth j := Nat.sub_le _ _
  rw [hb,hb,sub_sub_sub_cancel_right, Nat.add_sub_of_le ha, Reciprocal.cost,
      root_eq O μ, root_eq O ν, root_eq O τ] at hc
  unfold X at hc
  rw [second_eq O μ hρ,second_eq O ν hρ] at hc
  exact hc

end Grid
end
end SKSharp
