module
public import SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
public import SKUpper.MarkedAdapters.CompensatingClockFutureScores
import all SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import FourPapersCommon.FiniteStateCascadePropagation
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper OverlapPaper SpinGlass.AT

namespace SKUpper.Marked

open private measurable_finiteProfileField from SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
open private terminalConditionalMean from SKUpper.MarkedAdapters.IncidentShiftAnalysis

attribute [local irreducible] rowPotential gridPotential

def finiteClockSiteFeature {m : ℕ} (i : Fin m) : FiniteStateField (QuantitativePaper.Configuration m) :=
  WithLp.toLp 2 (fun σ => Paper.spinSign (σ i))

private theorem finiteProfile_terminal_probeMean {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (i : Fin m) :
    sourceConditionalMean R g 1 x (fun σ => Paper.spinSign (σ i)) =
      fderiv ℝ (gtStateLogPartition (rowEnergy R g 0)) (finiteProfileField x) (finiteClockSiteFeature i) := by
  classical
  have he (σ : QuantitativePaper.Configuration m) : finiteProfileField x σ + rowEnergy R g 0 σ = rowEnergy R g x σ := by
    simp [rowEnergy, finiteProfileField]
  rw [terminalConditionalMean, fderiv_gtStateLogPartition_apply]
  simp only [gtStateGibbs, gtStatePartition, he, finiteClockSiteFeature, WithLp.ofLp_toLp, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro σ _
  ring

private theorem finiteProfile_prefixIntegral {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (p k : ℕ) (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin m → ℝ) (F : FiniteStateField (QuantitativePaper.Configuration m) → ℝ) (hF : Measurable F)
    (hB : ∀ y, |F (finiteProfileField y)| ≤ 1) :
    let Q := finiteStateGaussianCascadeKernel (fun l => Paper.parisiCDF R.μ (q (l+1)))
      (fun l => rowGaussianInput R (q (l+1)) (q l)) (gtStateLogPartition (rowEnergy R g 0))
    (∫ w, F (finiteProfileField (edgeField R (q (p+k)) x w (q p))) ∂freshEdge R g (q (p+k)) (q p) x) =
      sourceKernelExpectation (fun j => Q (p+j)) k F (finiteProfileField x) := by
  intro Q
  induction k generalizing x with
  | zero => simp only [Nat.add_zero, freshEdge_self, edgeField_self, integral_const, probReal_univ,
      one_smul, sourceKernelExpectation]
  | succ k ih =>
    let a := q (p+k+1)
    let b := q (p+k)
    let c := q p
    let Y := fun w => edgeField R a x w b
    let T := fun y => sourceKernelExpectation (fun j => Q (p+j)) k F y
    let ψ := fun y => F (finiteProfileField y)
    have hψ : Measurable ψ := hF.comp (measurable_finiteProfileField m)
    have hY : Measurable Y := (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
    have hT : Measurable T := sourceKernelExpectation_measurable _ _ hF _
    have h := nativeEdge_tower R hr g a b c x (hq (Nat.le_succ _)) (hq (Nat.le_add_right _ _))
      (fun _ => 1) ψ measurable_const hψ (by simp) hB
    simp only [one_mul] at h
    change (∫ w, ψ (edgeField R a x w c) ∂freshEdge R g a c x) =
      ∫ y, T y ∂Q (p+k) (finiteProfileField x)
    rw [h]
    have he (w) : (∫ v, ψ (edgeField R b (Y w) v c) ∂freshEdge R g b c (Y w)) =
        T (finiteProfileField (Y w)) :=
      ih (fun j hj => hMass j (by omega)) (Y w)
    have hInt : (∫ w, ∫ v, ψ (edgeField R b (Y w) v c) ∂freshEdge R g b c (Y w)
        ∂freshEdge R g a b x) = ∫ w, T (finiteProfileField (Y w)) ∂freshEdge R g a b x :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    change (∫ w, ∫ v, ψ (edgeField R b (Y w) v c) ∂freshEdge R g b c (Y w)
        ∂freshEdge R g a b x) = ∫ y, T y ∂Q (p+k) (finiteProfileField x)
    rw [hInt]
    have hK := finiteProfile_stepV3 R hr g q h0 hq (p+k) (fun j hj => hMass j (by omega)) x
    change ((freshEdge R g a b x).map Y).map finiteProfileField = Q (p+k) (finiteProfileField x) at hK
    rw [Measure.map_map (measurable_finiteProfileField m) hY] at hK
    rw [← hK]
    exact (integral_map ((measurable_finiteProfileField m).comp hY).aemeasurable hT.aestronglyMeasurable).symm

private theorem finiteProfile_probeMean_eq_gradient {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (p : ℕ) (hMass : ∀ j < p, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin m → ℝ) (i : Fin m) :
    sourceConditionalMean R g (q p) x (fun σ => Paper.spinSign (σ i)) =
      fderiv ℝ (finiteStateGaussianTerminalCascade (rowEnergy R g 0)
        (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l)) p)
          (finiteProfileField x) (finiteClockSiteFeature i) := by
  let V := rowEnergy R g 0
  let f := fun y => fderiv ℝ (gtStateLogPartition V) y (finiteClockSiteFeature i)
  have hf : Measurable f := (((contDiff_gtStateLogPartition V).continuous_fderiv (by simp)).clm_apply
    continuous_const).measurable
  have hb y : |f (finiteProfileField y)| ≤ 1 := by
    rw [show f (finiteProfileField y) = _ from (finiteProfile_terminal_probeMean R g y i).symm]
    exact nativeProbeMean_abs_le_one R hr g i 1 y
  have h := finiteProfile_prefixIntegral R hr g q h0 hq 0 p (by simpa only [Nat.zero_add] using hMass) x f hf hb
  simp only [Nat.zero_add, h0] at h
  rw [IncidentAnalysis.sourceConditionalMean_eq_endpointIntegral R (fun l => (hr.2.2.2 l).2.1)]
  simp_rw [finiteProfile_terminal_probeMean]
  refine h.trans ?_
  simpa only [Nat.zero_add, f, V, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade] using
    sourceKernelExpectation_cascadeFirst V
    (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun _ => Paper.parisiCDF_nonneg _ _)
    (fun l => rowGaussianInput R (q (l+1)) (q l)) 0 p (finiteProfileField x) (finiteClockSiteFeature i)

theorem finiteProfile_futureSquare_eq_pairMoment {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (n p : ℕ) (hp : p ≤ n) (hMass : ∀ j < n, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin m → ℝ) (i : Fin m) :
    sourceFutureSquare R g (q n) (q p) x (fun σ => Paper.spinSign (σ i)) =
      finiteStateCascadePairMoment (rowEnergy R g 0) (fun l => Paper.parisiCDF R.μ (q (l+1)))
        (fun l => rowGaussianInput R (q (l+1)) (q l)) p (n-p) (finiteProfileField x)
          (finiteClockSiteFeature i) (finiteClockSiteFeature i) := by
  let V := rowEnergy R g 0
  let b := fun l => Paper.parisiCDF R.μ (q (l+1))
  let L := fun l => rowGaussianInput R (q (l+1)) (q l)
  let U := finiteStateGaussianTerminalCascade V b L p
  let J := fun y => fderiv ℝ U y (finiteClockSiteFeature i)
  let F := fun y => (J y)^2
  have hF : Measurable F := (((contDiff_one_finiteStateGaussianTerminalCascade V b
    (fun _ => Paper.parisiCDF_nonneg _ _) L p).continuous_fderiv (by simp)).clm_apply continuous_const).measurable.pow_const 2
  have he (y) : sourceConditionalMean R g (q p) y (fun σ => Paper.spinSign (σ i)) = J (finiteProfileField y) :=
    finiteProfile_probeMean_eq_gradient R hr g q h0 hq p (fun j hj => hMass j (hj.trans_le hp)) y i
  have hb (y) : |F (finiteProfileField y)| ≤ 1 := by
    change |(J (finiteProfileField y))^2| ≤ 1
    rw [← he, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_one_iff_abs_le_one _).mpr (nativeProbeMean_abs_le_one R hr g i (q p) y)
  have hN : p + (n-p) = n := Nat.add_sub_of_le hp
  have h := finiteProfile_prefixIntegral R hr g q h0 hq p (n-p) (by simpa only [hN] using hMass) x F hF hb
  simp only [hN] at h
  unfold sourceFutureSquare finiteStateCascadePairMoment
  simp_rw [he, sq]
  simpa only [F, sq] using h

end SKUpper.Marked
