module
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Definitions.Tree
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Assemblies.III.ActiveRowSiteTransfer
import HexagonPaper.VariableScalarClockPathDensity
import FourPapersCommon.BrownianClockRescaling

import FRSB.CDFMeasureExt
import FRSB.GammaEndpoints
import FRSB.PotentialMeasureContinuity
import FourPapersCommon.CanonicalBrownianFuture
import FourPapersCommon.FiniteStateCascadeZeroInput
import FourPapersCommon.FiniteStateGaussianConvolutionCovariance
import FourPapersCommon.GenericFiniteStateCascadeC1
import HexagonPaper.ScalarChapterSix
import HexagonPaper.ScalarVarianceMartingaleDecay
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Cauchy
import OverlapPaper.ReplicaSourceGroupBaseline
import Paper.ParisiSchemeMeasure
import QuantitativeFollowup.FollowupCavityThreeEndpointIntegral
import QuantitativeFollowup.GaussianShiftFiniteMesh
import QuantitativeFollowup.GaussianShiftMassStability
import QuantitativeFollowup.ScalarAmplitudeIdentification
import QuantitativeFollowup.ScalarMultiplierDomination
import QuantitativePaper.VectorInterpolationNoise
import SKUpper.Definitions.Physical
import SKUpper.Definitions.Profile
import SKUpper.Definitions.Receiving
import SKUpper.Definitions.Restarts
import SKUpper.Marked.ComparisonRootGrid
import SKUpper.Marked.ContinuationDensityEnvelope
import SKUpper.Marked.ContinuationDensityLimit
import SKUpper.Marked.Potential
import SKUpper.Native.Cavity

noncomputable section

section
namespace SKUpper

def ConcreteClockAdmissibilityStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), 2 ≤ D.N → SectionFive D K tag →
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧
    (∀ θ, AdmissibleRow (columnRow D θ))

end SKUpper
end

section
open Set
open scoped NNReal

namespace SKUpper

private theorem field_clock_nonneg (D : Trial) : 0 ≤ fieldSpeed D.β D.ρ :=
  mul_nonneg (sq_nonneg _) D.timeRange.1

private theorem incident_nonneg (D : Trial) : 0 ≤ incidentVariance D := by
  unfold incidentVariance oldTime
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
    (sub_nonneg.mpr hN)) (Nat.cast_nonneg _)

private theorem scalar_nonneg (D : Trial) : 0 ≤ scalarSpeed D :=
  add_nonneg (field_clock_nonneg D) (incident_nonneg D)

private theorem clock_sum (D : Trial) (hρ : 0 < D.ρ) (h : varianceMap D = id)
    (q : Level) :
    scalarSpeed D * (varianceMap D q : ℝ) =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q := by
  have hs : 0 < scalarSpeed D :=
    add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos D.positiveBeta) hρ) (incident_nonneg D)
  rw [h]
  by_cases hq0 : q = 0
  · subst q
    simp [extendedMean, clockAnchors, anchorMean]
  by_cases hq1 : q = 1
  · subst q
    simp [extendedMean, clockAnchors, anchorMean, scalarSpeed]
  have hqlo : 0 < (q : ℝ) := lt_of_le_of_ne q.property.1
    (fun h0 => hq0 (Subtype.ext h0.symm))
  have hqhi : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2
    (fun h1 => hq1 (Subtype.ext h1))
  let a := (fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) / scalarSpeed D
  have ha : max 0 (min 1 a) = (q : ℝ) := by
    have hm := congrArg (fun f : Level → Level => (f q : ℝ)) h
    simpa only [varianceMap, coe_projIcc, id_eq] using hm
  have hmin : min 1 a = (q : ℝ) := by
    have hn : ¬ min 1 a ≤ 0 := by
      intro hle
      rw [max_eq_left hle] at ha
      exact (ne_of_gt hqlo) ha.symm
    rwa [max_eq_right (le_of_lt (lt_of_not_ge hn))] at ha
  have ha' : a = (q : ℝ) := by
    have hn : ¬ 1 ≤ a := by
      intro hle
      rw [min_eq_left hle] at hmin
      exact hqhi.ne hmin.symm
    rwa [min_eq_right (le_of_lt (lt_of_not_ge hn))] at hmin
  exact (mul_comm _ _).trans ((div_eq_iff hs.ne').mp ha').symm

private theorem clock_lipschitz {f g : Level → ℝ} {L M : ℝ≥0} (a b : ℝ)
    (hf : LipschitzWith L f) (hg : LipschitzWith M g) :
    ∃ K : ℝ≥0, LipschitzWith K (fun q => a * f q + b * g q) :=
  ⟨_, ((lipschitzWith_smul (β := ℝ) a).comp hf).add ((lipschitzWith_smul (β := ℝ) b).comp hg)⟩

private theorem rows_of_varianceMap (D : Trial) (h0 : varianceMap D 0 = 0)
    (hmono : Monotone (varianceMap D)) {L : ℝ≥0}
    (hlip : LipschitzWith L (fun q => (varianceMap D q : ℝ)))
    (hsum : ∀ q : Level, scalarSpeed D * (varianceMap D q : ℝ) =
      fieldSpeed D.β D.ρ * (q : ℝ) + incidentVariance D * extendedMean D q) :
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ)) := by
  have hs := field_clock_nonneg D
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have hc (z : Level) :
      let c := fun q : Level => ((z : ℝ) * fieldSpeed D.β D.ρ) * (q : ℝ) +
        ((1 - (z : ℝ)) * scalarSpeed D) * (varianceMap D q : ℝ)
      c 0 = 0 ∧ Monotone c ∧ ∃ C : ℝ≥0, LipschitzWith C c := by
    refine ⟨by simp [h0], ?_, clock_lipschitz _ _ hlin hlip⟩
    intro _ _ hpq
    exact add_le_add (mul_le_mul_of_nonneg_left hpq (mul_nonneg z.2.1 hs))
      (mul_le_mul_of_nonneg_left (hmono hpq)
        (mul_nonneg (sub_nonneg.mpr z.2.2) (scalar_nonneg D)))
  have hclock (z : Level) :
      (fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ) +
        (1 - (z : ℝ)) * incidentVariance D * extendedMean D q) =
      fun q : Level => ((z : ℝ) * fieldSpeed D.β D.ρ) * (q : ℝ) +
        ((1 - (z : ℝ)) * scalarSpeed D) * (varianceMap D q : ℝ) := by
    funext q
    linear_combination -(1 - (z : ℝ)) * (hsum q)
  have hprobe (z : Level) :
      let f := fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ) +
        (1 - (z : ℝ)) * incidentVariance D * extendedMean D q
      f 0 = 0 ∧ Monotone f ∧ ∃ C : ℝ≥0, LipschitzWith C f :=
    (congrArg (fun f : Level → ℝ => f 0 = 0 ∧ Monotone f ∧
      ∃ C : ℝ≥0, LipschitzWith C f) (hclock z)).mpr (hc z)
  have hfield : let f := fun q : Level => fieldSpeed D.β D.ρ * (q : ℝ)
      f 0 = 0 ∧ Monotone f ∧ ∃ C : ℝ≥0, LipschitzWith C f := by
    simpa using hc 1
  have hscalar : let f := fun q : Level => scalarSpeed D * (varianceMap D q : ℝ)
      f 0 = 0 ∧ Monotone f ∧ ∃ C : ℝ≥0, LipschitzWith C f := by
    simpa using hc 0
  have hb : 0 ≤ D.β ^ 2 * oldTime D / (D.N : ℝ) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2)) (Nat.cast_nonneg _)
  have hfloor : D.s ∈ Ioo (0 : ℝ) 1 :=
    ⟨D.floorRange.1, lt_of_le_of_lt D.floorRange.2 (by norm_num)⟩
  constructor
  · intro ζ
    refine ⟨hfloor, D.profile.property, ?_, ?_⟩
    · intro e
      dsimp only [twoProbeRow]
      split_ifs <;> first
      | exact hb
      | exact le_refl (0 : ℝ)
      | exact div_nonneg (mul_nonneg (ζ 0).2.1 (incident_nonneg D)) (Nat.cast_nonneg _)
      | exact div_nonneg (mul_nonneg (ζ 1).2.1 (incident_nonneg D)) (Nat.cast_nonneg _)
    · intro i
      dsimp only [twoProbeRow]
      by_cases hi : (i : ℕ) < D.N - 1
      · simpa only [ite_eq_left hi, zero_mul, add_zero] using hfield
      · by_cases heq : (i : ℕ) = D.N - 1
        · simpa only [ite_eq_right hi, ite_eq_left heq] using hprobe (ζ 0)
        · simpa only [ite_eq_right hi, ite_eq_right heq] using hprobe (ζ 1)
  · intro θ
    refine ⟨hfloor, D.profile.property, ?_, ?_⟩
    · intro e
      dsimp only [columnRow]
      split_ifs
      · exact hb
      · exact le_rfl
    · intro i
      by_cases hi : (i : ℕ) < D.N
      · simpa only [columnRow, ite_eq_left hi] using hfield
      · simpa only [columnRow, ite_eq_right hi] using hscalar

private theorem rows_of_clockGeometry (D : Trial) (h : VarianceClockGeometry D) :
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ)) := by
  obtain ⟨_, _, hpos, _, hmono, h0, _, hsec, hval, _⟩ := h
  have hlip : LipschitzWith 4 (fun q : Level => (varianceMap D q : ℝ)) := by
    have bound {p q : Level} (hpq : p ≤ q) :
        (varianceMap D q : ℝ) - (varianceMap D p : ℝ) ≤ 4 * ((q : ℝ) - (p : ℝ)) := by
      rcases hpq.lt_or_eq with hlt | rfl
      · exact (hsec p q hlt).2
      · simp
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (varianceMap D p : ℝ) (varianceMap D q : ℝ) ≤
      (4 : ℝ) * dist (p : ℝ) (q : ℝ)
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total p q with hpq | hqp
    · have hm : (varianceMap D p : ℝ) ≤ (varianceMap D q : ℝ) := hmono.monotone hpq
      have hv : (p : ℝ) ≤ (q : ℝ) := hpq
      rw [abs_sub_comm ((varianceMap D p : ℝ)), abs_sub_comm (p : ℝ),
        abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hv)]
      exact bound hpq
    · have hm : (varianceMap D q : ℝ) ≤ (varianceMap D p : ℝ) := hmono.monotone hqp
      have hv : (q : ℝ) ≤ (p : ℝ) := hqp
      rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hv)]
      exact bound hqp
  refine rows_of_varianceMap D h0 hmono.monotone hlip (fun q => ?_)
  rw [hval q, mul_div_cancel₀ _ hpos.ne']

theorem concreteClockAdmissibility_of_varianceMapTransport :
    VarianceMapTransportStatement → ConcreteClockAdmissibilityStatement := by
  intro h D K tag _ hD
  cases tag with
  | ordinary =>
    have heq := h D K .ordinary hD
    exact rows_of_varianceMap D (by rw [heq]; rfl) (by rw [heq]; exact monotone_id)
      (by rw [heq]; exact LipschitzWith.subtype_val _) (clock_sum D hD.2.2.2.1 heq)
  | hard => exact rows_of_clockGeometry D (h D K .hard hD).1
  | middle => exact rows_of_clockGeometry D (h D K .middle hD).1

end SKUpper
end

section
open MeasureTheory
namespace SKUpper.Marked

open QuantitativePaper

set_option maxHeartbeats 700000 in

theorem rowRoot_integrable_of_admissible {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    (Integrable (fun g => Real.exp (R.s * rowPotential R g 0 0)) (couplingLaw m) ∧
      0 < rootNormalizer R) ∧
    ∀ j : ℕ,
      let F := fun g => Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0)
      Integrable F (couplingLaw m) ∧ 0 < ∫ g, F g ∂couplingLaw m := by
  have hmono : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  have hmc : ∀ i, Measurable (R.clock i) := fun i => (hmono i).measurable
  have harg : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable (fun g => rowPotential R g 0 0) :=
    (measurable_rowPotential R hmc).comp harg
  have hgrid := gridPotential_root_annealed_bound R hmono
  have hint := rowAnnealed_root_integrable R hmono hR.1.2.le
  refine ⟨rowRoot_integrable_of_grid_envelope R hR.1.1.le hm _ hint hgrid, ?_⟩
  intro j
  let F := fun g => Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0)
  have hF : Measurable F := by
    unfold F
    apply Real.measurable_exp.comp (measurable_const.mul _)
    exact (measurable_gridPotential R hmc _ _).comp harg
  have hi : Integrable F (couplingLaw m) := hint.mono' hF.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun g => by
      rw [show F g = Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0) from rfl,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgrid g j) hR.1.1.le)
  exact ⟨hi, integral_exp_pos hi⟩

end SKUpper.Marked
end

section
open MeasureTheory Filter
open scoped Topology
namespace SKUpper.Marked

open QuantitativePaper

theorem rowRoot_normalized_L1 {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (hconv : ∀ g : Couplings m,
      Tendsto (fun j : ℕ => gridPotential R g 0 (2^j) (2^j) 0)
        atTop (𝓝 (rowPotential R g 0 0))) :
    let P := couplingLaw m
    let Fn := fun (j : ℕ) (g : Couplings m) =>
      Real.exp (R.s * gridPotential R g 0 (2^j) (2^j) 0)
    let F := fun g => Real.exp (R.s * rowPotential R g 0 0)
    Tendsto (fun j => ∫ g, |Fn j g / (∫ x, Fn j x ∂P) - F g / (∫ x, F x ∂P)| ∂P)
      atTop (𝓝 0) := by
  intro P Fn F
  obtain ⟨⟨hF, h0⟩, hFn⟩ := rowRoot_integrable_of_admissible R hR
  let H := fun g => Real.exp (R.s * rowAnnealedTail R g 0 0)
  let Zn := fun j => ∫ g, Fn j g ∂P
  let Z := ∫ g, F g ∂P
  have hZ : 0 < Z := h0
  have hmono : ∀ i, Monotone (R.clock i) := fun i => (hR.2.2.2 i).2.1
  have hH : Integrable H P := rowAnnealed_root_integrable R hmono hR.1.2.le
  have hdom (j : ℕ) (g : Couplings m) : Fn j g ≤ H g :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (gridPotential_root_annealed_bound R hmono g j) hR.1.1.le)
  have hExp (g : Couplings m) : Tendsto (fun j => Fn j g) atTop (𝓝 (F g)) :=
    ((hconv g).const_mul R.s).rexp
  have hDom (g : Couplings m) : F g ≤ H g :=
    le_of_tendsto (hExp g) (Filter.Eventually.of_forall (fun j => hdom j g))
  have hZt : Tendsto Zn atTop (𝓝 Z) := by
    apply tendsto_integral_of_dominated_convergence H
    · exact fun j => (hFn j).1.aestronglyMeasurable
    · exact hH
    · intro j
      exact Filter.Eventually.of_forall fun g => by
        rw [Real.norm_of_nonneg ((Real.exp_pos _).le : 0 ≤ Fn j g)]
        exact hdom j g
    · exact Filter.Eventually.of_forall hExp
  have hZn : ∀ᶠ j in atTop, Z/2 < Zn j :=
    hZt.eventually (lt_mem_nhds (half_lt_self hZ))
  change Tendsto (fun j => ∫ g, |Fn j g / Zn j - F g / Z| ∂P) atTop (𝓝 0)
  have hz : (∫ _ : Couplings m, (0 : ℝ) ∂P) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun g => H g / (Z/2) + H g / Z)
  · exact Filter.Eventually.of_forall fun j => by
      have hi : Integrable (Fn j) P := (hFn j).1
      have hj : Integrable F P := hF
      simpa only [Pi.sub_apply] using ((hi.div_const (Zn j)).sub (hj.div_const Z)).abs.aestronglyMeasurable
  · filter_upwards [hZn] with j hj
    exact Filter.Eventually.of_forall fun g => by
      have hZjn : 0 < Zn j := (half_pos hZ).trans hj
      have hf : 0 ≤ Fn j g / Zn j := div_nonneg (Real.exp_pos _).le hZjn.le
      have hF0 : 0 ≤ F g / Z := div_nonneg (Real.exp_pos _).le hZ.le
      rw [Real.norm_eq_abs, abs_abs]
      calc
        |Fn j g / Zn j - F g / Z| ≤ Fn j g / Zn j + F g / Z := by
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        _ ≤ _ := add_le_add
          ((div_le_div_of_nonneg_right (hdom j g) hZjn.le).trans
            (div_le_div_of_nonneg_left (Real.exp_pos _).le (half_pos hZ) hj.le))
          (div_le_div_of_nonneg_right (hDom g) hZ.le)
  · exact (hH.div_const _).add (hH.div_const _)
  · exact Filter.Eventually.of_forall fun g => by
      have ht := ((hExp g).div hZt hZ.ne').sub (tendsto_const_nhds (x := F g / Z))
      simpa using ht.abs

end SKUpper.Marked
end

section
open MeasureTheory Filter Set
open scoped Topology
namespace SKUpper.Marked
open QuantitativePaper

private theorem retained_one_upper (a : Level) (n j : ℕ) (hj : j ≤ n) :
    retainedEdgeGrid a 1 n j = 1 := by
  simp [retainedEdgeGrid,Nat.sub_eq_zero_of_le hj]

private theorem retained_one_lower (a : Level) (n j : ℕ) (hj : j ≤ n) :
    retainedEdgeGrid a 1 n (n+j) = rowGridLevel a n j := by
  simp [retainedEdgeGrid,rowGridLevel,min_eq_left hj]

private theorem uniform_grid_at_one {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g 1 n j x = gridPotential R g 1 n 0 x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, show ((1 : Level) : ℝ) = 1 by rfl, sub_self,zero_mul,zero_div,sub_zero]
    simp only [projIcc_of_mem _ (show (1:ℝ) ∈ Icc 0 1 by simp), edgeField_self,
      integral_const,probReal_univ,one_smul,Real.log_exp]
    split_ifs with hm
    · exact ih
    · rw [mul_div_cancel_left₀ _ hm]
      exact ih

private theorem retained_padded {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (hj : j ≤ n) (x : Fin m → ℝ) :
    markedGridPotential R g (retainedEdgeGrid a 1 n) (n+j) x = gridPotential R g a n j x := by
  induction j generalizing x with
  | zero =>
    simp only [Nat.add_zero,gridPotential]
    have same (k : ℕ) (hk : k ≤ n) : markedGridPotential R g (retainedEdgeGrid a 1 n) k x =
        Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [markedGridPotential,retained_one_upper _ _ _ hk,retained_one_upper _ _ _ (by omega)]
        simp only [edgeField_self,integral_const,probReal_univ,one_smul,Real.log_exp]
        split_ifs with hm
        · exact ih (by omega)
        · simpa only [mul_div_cancel_left₀ _ hm] using ih (by omega)
    exact same n le_rfl
  | succ j ih =>
    rw [Nat.add_succ, markedGridPotential,gridPotential]
    simp only [show n+j+1 = n+(j+1) by omega,retained_one_lower _ _ _ hj,
      retained_one_lower _ _ _ (show j ≤ n by omega),ih (by omega)]
    rfl

theorem dyadicPotentialLimit (h : RetainedDyadicPotentialLocalUniformStatement)
    {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun l : ℕ => gridPotential R g a (2^l) (2^l) x) atTop (𝓝 (rowPotential R g a x)) := by
  rcases lt_or_eq_of_le a.2.2 with ha | ha
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h m R hr g a 1 ha (‖x‖+1) (by positivity) (ε/2) (half_pos hε)] with l hl
    let n := 2^l
    have e := hl (2*n) le_rfl x (by linarith)
    have hn : 0 < n := Nat.pow_pos (by norm_num)
    rw [retainedEdgeGrid_end a 1 hn,show 2*n = n+n by omega,retained_padded R g a n n le_rfl x] at e
    exact lt_of_le_of_lt e (half_lt_self hε)
  · have e : a = 1 := Subtype.ext ha
    subst a
    have eq (l : ℕ) : gridPotential R g 1 (2^l) (2^l) x = gridPotential R g 1 0 0 x :=
      uniform_grid_at_one R g (2^l) (2^l) x
    unfold rowPotential
    simp_rw [eq]
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun _ => tendsto_const_nhds.limUnder_eq))

def TrialRowsAdmissibleStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), 2 ≤ D.N → SectionFive D K tag →
    (∀ ζ, AdmissibleRow (twoProbeRow D ζ)) ∧ (∀ θ, AdmissibleRow (columnRow D θ))

theorem rowLimit (h : RetainedDyadicPotentialLocalUniformStatement) (rows : TrialRowsAdmissibleStatement) :
    RowLimitStatement := by
  refine ⟨?_,rows⟩
  intro m R hr
  have hc : ∀ i, Measurable (R.clock i) := fun i => (hr.2.2.2 i).2.1.measurable
  have rt := rowRoot_integrable_of_admissible R hr
  exact ⟨dyadicPotentialLimit h R hr,measurable_rowPotential R hc,rt.1.1,rt.1.2,rt.2,
    rowRoot_normalized_L1 R hr (fun g => dyadicPotentialLimit h R hr g 0 0)⟩

end SKUpper.Marked
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper
open QuantitativePaper

abbrev RetainedRowPath (m : ℕ) := C(Level, Fin m → ℝ)

theorem continuous_observedSegment {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Continuous (observedSegment R a b x w) := by
  apply continuous_pi
  intro i
  obtain ⟨L, hClock⟩ := (hR.2.2.2 i).2.2
  have hClamp : Continuous (fun r : Level => max a (min b r)) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp ((hClock.continuous.comp hClamp).sub continuous_const)))

def observedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) : RetainedRowPath m :=
  ⟨observedSegment R a b x w, continuous_observedSegment R hR a b x w⟩

def gluedSegment {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Fin m → ℝ)
    (u v : VectorBrownianSample m) (r : Level) : Fin m → ℝ :=
  if r ≤ b then observedSegment R a b x u r
  else observedSegment R b c (edgeField R a x u b) v r

theorem continuous_gluedSegment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (u v : VectorBrownianSample m) : Continuous (gluedSegment R a b c x u v) := by
  have h₁ := continuous_observedSegment R hR a b x u
  have h₂ := continuous_observedSegment R hR b c (edgeField R a x u b) v
  unfold gluedSegment
  refine h₁.if_le h₂ continuous_id continuous_const ?_
  intro r hr
  have hr' : r = b := hr
  subst r
  simp only [observedSegment, min_self, min_eq_right hbc, max_self, max_eq_right hab]
  funext i
  simp [edgeField]

def gluedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (uv : VectorBrownianSample m × VectorBrownianSample m) : RetainedRowPath m :=
  ⟨gluedSegment R a b c x uv.1 uv.2,
    continuous_gluedSegment R hR a b c hab hbc x uv.1 uv.2⟩

theorem gluedRowPath_eqOn_left {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (uv : VectorBrownianSample m × VectorBrownianSample m) :
    EqOn (gluedRowPath R hR a b c hab hbc x uv) (observedSegment R a b x uv.1) (Icc a b) := by
  intro r hr
  exact ite_eq_left hr.2

theorem gluedRowPath_eqOn_right {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (uv : VectorBrownianSample m × VectorBrownianSample m) :
    EqOn (gluedRowPath R hR a b c hab hbc x uv)
      (observedSegment R b c (edgeField R a x uv.1 b) uv.2) (Icc b c) := by
  intro r hr
  change gluedSegment R a b c x uv.1 uv.2 r = _
  by_cases h : r ≤ b
  · have hEq : r = b := le_antisymm h hr.1
    subst r
    simp only [gluedSegment, ite_eq_left le_rfl, observedSegment, min_self, min_eq_right hbc,
      max_self, max_eq_right hab]
    funext i
    simp [edgeField]
  · exact ite_eq_right h

theorem measurable_retainedRowPathMarks {m k : ℕ} (mark : Fin k → Level) :
    Measurable (fun p : RetainedRowPath m => fun i => p (mark i)) :=
  Measurable.of_eval fun i => (continuous_eval_const (mark i)).measurable

private theorem measurable_edgeAt {m : ℕ} (R : CascadeRow m) (a r : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m => edgeField R a z.1 z.2 r) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((Paper.measurable_canonicalBrownian _).comp ((measurable_pi_apply i).comp measurable_snd))

theorem measurable_observedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) : Measurable (observedRowPath R hR a b x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact (measurable_edgeAt R a (max a (min b r))).comp (measurable_const.prodMk measurable_id)

theorem measurable_observedRowPath_param {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m =>
      observedRowPath R hR a b z.1 z.2) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact measurable_edgeAt R a (max a (min b r))

theorem measurable_gluedRowPath {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ) :
    Measurable (gluedRowPath R hR a b c hab hbc x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  change Measurable (fun uv : VectorBrownianSample m × VectorBrownianSample m =>
    gluedSegment R a b c x uv.1 uv.2 r)
  by_cases hr : r ≤ b
  · simp only [gluedSegment, ite_eq_left hr, observedSegment]
    exact (measurable_edgeAt R a _).comp (measurable_const.prodMk measurable_fst)
  · simp only [gluedSegment, ite_eq_right hr, observedSegment]
    exact (measurable_edgeAt R b _).comp
      (((measurable_edgeAt R a b).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

end SKUpper
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper
open QuantitativePaper

def RetimedCylinderDisintegrationStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m) (hR : AdmissibleRow R) (a b c : Level)
    (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ),
    (vectorBrownianMeasure m).map (observedRowPath R hR a c x) =
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map
      (gluedRowPath R hR a b c hab hbc x)

end SKUpper
end

section
open MeasureTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

def retainedPathLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (X : RetainedRowPath m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (X b) -
    Paper.parisiCDF R.μ a * rowPotential R g a (X a) -
    ∫ r in Ioo a b, rowPotential R g r (X r) ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s

def retainedPathDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (X : RetainedRowPath m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (retainedPathLogDensity R g a b X))

private theorem observedSegment_eq_edgeField_on {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m)
    {r : Level} (hr : r ∈ Icc a b) : observedSegment R a b x w r = edgeField R a x w r := by
  simp only [observedSegment, min_eq_right hr.2, max_eq_right hr.1]

theorem retainedPathDensity_congr {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a b : Level) (X Y : RetainedRowPath m) (hab : a ≤ b)
    (h : EqOn X Y (Icc a b)) : retainedPathDensity R g a b X = retainedPathDensity R g a b Y := by
  have hi : (∫ r in Ioo a b, rowPotential R g r (X r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∫ r in Ioo a b, rowPotential R g r (Y r)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
    setIntegral_congr_fun measurableSet_Ioo (fun r hr => congrArg (rowPotential R g r)
      (h (Ioo_subset_Icc_self hr)))
  simp only [retainedPathDensity, retainedPathLogDensity, h ⟨le_rfl, hab⟩, h ⟨hab, le_rfl⟩, hi]

theorem freshEdge_eq_retainedPathDensity {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (hab : a ≤ b) :
    freshEdge R g a b x = (vectorBrownianMeasure m).withDensity
      (fun w => retainedPathDensity R g a b (observedRowPath R hR a b x w)) := by
  unfold freshEdge
  apply congrArg ((vectorBrownianMeasure m).withDensity)
  funext w
  let X := observedRowPath R hR a b x w
  have hfield (r : Level) (hr : r ∈ Icc a b) : X r = edgeField R a x w r :=
    observedSegment_eq_edgeField_on R a b x w hr
  have hself : edgeField R a x w a = x := by
    ext i
    simp [edgeField]
  have ha : X a = x := (hfield a ⟨le_rfl, hab⟩).trans hself
  have hb : X b = edgeField R a x w b := hfield b ⟨hab, le_rfl⟩
  have hi : (∫ r in Ioo a b, rowPotential R g r (X r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∫ r in Ioo a b, rowPotential R g r (edgeField R a x w r)
        ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s :=
    setIntegral_congr_fun measurableSet_Ioo (fun r hr => congrArg (rowPotential R g r)
      (hfield r (Ioo_subset_Icc_self hr)))
  change _ = retainedPathDensity R g a b X
  simp only [retainedPathDensity, retainedPathLogDensity, ha, hb, hi]

theorem measurable_retainedPathDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (hU : Measurable (fun z : Couplings m × Level × (Fin m → ℝ) => rowPotential R z.1 z.2.1 z.2.2)) :
    Measurable (retainedPathDensity R g a b) := by
  let P := RetainedRowPath m
  have he : Measurable (fun (z : P × Level) => z.1 z.2) := continuous_eval.measurable
  let f := fun (z : P × Level) => rowPotential R g z.2 (z.1 z.2)
  have hf : Measurable f := hU.comp (measurable_const.prodMk (measurable_snd.prodMk he))
  have ha : Measurable (fun X : P => f (X, a)) := hf.comp (measurable_id.prodMk measurable_const)
  have hb : Measurable (fun X : P => f (X, b)) := hf.comp (measurable_id.prodMk measurable_const)
  have hi : Measurable (fun X : P => ∫ r in Ioo a b, f (X, r)
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) :=
    (hf.stronglyMeasurable.integral_prod_right' (ν :=
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b))).measurable
  unfold retainedPathDensity retainedPathLogDensity
  apply Measurable.ennreal_ofReal
  apply Real.measurable_exp.comp
  by_cases hab : a = b
  · simp only [ite_eq_left hab]
    exact measurable_const
  · simp only [ite_eq_right hab]
    exact ((hb.const_mul _).sub (ha.const_mul _)).sub hi

end SKUpper
end

section
open MeasureTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

def RetainedSegmentConcatenationStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m),
    (∀ a b : Level, Measurable (retainedPathDensity R g a b)) ∧
    ∀ (a b c : Level) (x : Fin m → ℝ) (hab : a ≤ b) (hbc : b ≤ c) (u v : VectorBrownianSample m),
      retainedPathDensity R g a c (gluedRowPath R hR a b c hab hbc x (u, v)) =
        retainedPathDensity R g a b (observedRowPath R hR a b x u) *
          retainedPathDensity R g b c (observedRowPath R hR b c (edgeField R a x u b) v)

end SKUpper
end

section
open MeasureTheory ProbabilityTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

private theorem map_weighted_path_eq_bind
    {W₁ W₂ A B : Type*} [MeasurableSpace W₁] [MeasurableSpace W₂]
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure W₁) (ν : Measure W₂) [SFinite ν]
    (single : W₁ → A) (glued : W₁ × W₂ → A) (observe : A → B)
    (d : A → ℝ≥0∞) (d₁ : W₁ → ℝ≥0∞) (d₂ : W₁ × W₂ → ℝ≥0∞)
    (hsingle : Measurable single) (hglued : Measurable glued) (hobserve : Measurable observe)
    (hd : Measurable d) (hd₁ : Measurable d₁) (hd₂ : Measurable d₂)
    (hlaw : μ.map single = (μ.prod ν).map glued)
    (hweight : ∀ z, d (glued z) = d₁ z.1 * d₂ z) :
    (μ.withDensity (d ∘ single)).map (observe ∘ single) =
      (μ.withDensity d₁).bind (fun u =>
        (ν.withDensity (fun v => d₂ (u, v))).map (fun v => observe (glued (u, v)))) := by
  let K := fun u =>
    (ν.withDensity (fun v => d₂ (u, v))).map (fun v => observe (glued (u, v)))
  have hK_eval (s : Set B) (hs : MeasurableSet s) (u : W₁) :
      K u s = ∫⁻ v, ((observe ∘ glued) ⁻¹' s).indicator d₂ (u, v) ∂ν := by
    have hread : Measurable (fun v => observe (glued (u, v))) :=
      (hobserve.comp hglued).comp (measurable_const.prodMk measurable_id)
    dsimp only [K]
    rw [Measure.map_apply hread hs, withDensity_apply _ (hread hs),
      ← lintegral_indicator (hread hs)]
    rfl
  have hK : Measurable K := Measure.measurable_of_measurable_coe K fun s hs => by
    simp_rw [hK_eval s hs]
    exact (hd₂.indicator ((hobserve.comp hglued) hs)).lintegral_prod_right'
  apply Measure.ext
  intro s hs
  let T := observe ⁻¹' s
  let F := T.indicator d
  let G := (glued ⁻¹' T).indicator d₂
  have hT : MeasurableSet T := hobserve hs
  have hF : Measurable F := hd.indicator hT
  have hG : Measurable G := hd₂.indicator (hglued hT)
  calc
    _ = ∫⁻ u, F (single u) ∂μ := by
      rw [Measure.map_apply (hobserve.comp hsingle) hs,
        withDensity_apply _ ((hobserve.comp hsingle) hs),
        ← lintegral_indicator ((hobserve.comp hsingle) hs)]
      rfl
    _ = ∫⁻ a, F a ∂μ.map single := (lintegral_map hF hsingle).symm
    _ = ∫⁻ z, F (glued z) ∂μ.prod ν := by rw [hlaw, lintegral_map hF hglued]
    _ = ∫⁻ z, d₁ z.1 * G z ∂μ.prod ν := by
      apply lintegral_congr
      intro z
      by_cases hz : glued z ∈ T
      · simp [F, G, hz, hweight]
      · simp [F, G, hz]
    _ = ∫⁻ u, ∫⁻ v, d₁ u * G (u, v) ∂ν ∂μ :=
      lintegral_prod _ ((hd₁.comp measurable_fst).mul hG).aemeasurable
    _ = ∫⁻ u, d₁ u * K u s ∂μ := by
      apply lintegral_congr
      intro u
      have hsection : Measurable (fun v : W₂ => G (u, v)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hsection, hK_eval s hs]
      rfl
    _ = ∫⁻ u, K u s ∂μ.withDensity d₁ :=
      (lintegral_withDensity_eq_lintegral_mul μ hd₁ ((Measure.measurable_coe hs).comp hK)).symm
    _ = _ := (Measure.bind_apply hs hK.aemeasurable).symm

theorem rowPathComposition_of_deps :
    RetimedCylinderDisintegrationStatement →
      RetainedSegmentConcatenationStatement → RowPathCompositionStatement := by
  intro hWiener hStieltjes m R hR g a b c x hab hbc
  refine ⟨continuous_observedSegment R hR a c x, ?_⟩
  intro k mark
  let W := VectorBrownianSample m
  let single := observedRowPath R hR a c x
  let glued := gluedRowPath R hR a b c hab hbc x
  let observe := fun (X : RetainedRowPath m) (i : Fin k) => X (mark i)
  let enter := fun uv : W × W => edgeField R a x uv.1 b
  let d := retainedPathDensity R g a c
  let d₁ := fun u => retainedPathDensity R g a b (observedRowPath R hR a b x u)
  let d₂ := fun (uv : W × W) =>
    retainedPathDensity R g b c (observedRowPath R hR b c (enter uv) uv.2)
  have hobserve : Measurable observe := measurable_retainedRowPathMarks mark
  have hEnter : Measurable enter := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add ((Paper.measurable_canonicalBrownian _).comp
      ((measurable_pi_apply i).comp measurable_fst))
  obtain ⟨hData, hFactor⟩ := hStieltjes m R hR g
  have hd₁ : Measurable d₁ := (hData a b).comp (measurable_observedRowPath R hR a b x)
  have hd₂ : Measurable d₂ := (hData b c).comp
    ((measurable_observedRowPath_param R hR b c).comp (hEnter.prodMk measurable_snd))
  have hExact : ∀ uv, d (glued uv) = d₁ uv.1 * d₂ uv := fun uv =>
    hFactor a b c x hab hbc uv.1 uv.2
  have hTransfer := map_weighted_path_eq_bind (vectorBrownianMeasure m) (vectorBrownianMeasure m)
    single glued observe d d₁ d₂ (measurable_observedRowPath R hR a c x)
    (measurable_gluedRowPath R hR a b c hab hbc x) hobserve (hData a c) hd₁ hd₂
    (hWiener m R hR a b c hab hbc x) hExact
  rw [freshEdge_eq_retainedPathDensity R hR g a c x (hab.trans hbc),
    freshEdge_eq_retainedPathDensity R hR g a b x hab]
  simp_rw [fun y => freshEdge_eq_retainedPathDensity R hR g b c y hbc]
  exact hTransfer

end SKUpper
end

section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace SKUpper
open QuantitativePaper

private def wienerPast (d : ℝ≥0) (w : Paper.BrownianSample) : Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian (min t d) w

private def wienerFuture (d : ℝ≥0) (w : Paper.BrownianSample) : Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian (d + t) w - Paper.canonicalBrownian d w

private def wienerPath (w : Paper.BrownianSample) : Paper.BrownianSample :=
  fun t => Paper.canonicalBrownian t w

private theorem measurable_wienerPast (d : ℝ≥0) : Measurable (wienerPast d) :=
  Measurable.of_eval (fun _ => Paper.measurable_canonicalBrownian _)

private theorem measurable_wienerFuture (d : ℝ≥0) : Measurable (wienerFuture d) :=
  Measurable.of_eval (fun _ => (Paper.measurable_canonicalBrownian _).sub
    (Paper.measurable_canonicalBrownian d))

private theorem measurable_wienerPath : Measurable wienerPath :=
  Measurable.of_eval Paper.measurable_canonicalBrownian

private theorem wienerSplit (d : ℝ≥0) :
    Paper.canonicalBrownianMeasure.map (fun w => (wienerPast d w, wienerFuture d w)) =
      (Paper.canonicalBrownianMeasure.map (wienerPast d)).prod (Paper.canonicalBrownianMeasure.map wienerPath) := by
  let stop : (Iic d → ℝ) → Paper.BrownianSample := fun u t => u ⟨min t d, min_le_right _ _⟩
  have hstop : Measurable stop := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hix := (Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.indepFun_shift d).comp
    measurable_id hstop
  have h : IndepFun (wienerPast d) (wienerFuture d) Paper.canonicalBrownianMeasure := hix.symm
  exact (h.map_prod_eq_prod_map_map (measurable_wienerPast d).aemeasurable
    (measurable_wienerFuture d).aemeasurable).trans
      (congrArg _ (FourPapersCommon.canonicalFutureBrownian_fullLaw d))

private theorem vectorWienerSplit {m : ℕ} (d : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map (fun w =>
      ((fun i => wienerPast (d i) (w i)), (fun i => wienerFuture (d i) (w i)))) =
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map (fun uv =>
      ((fun i => wienerPast (d i) (uv.1 i)), (fun i => wienerPath (uv.2 i)))) := by
  let P := Paper.canonicalBrownianMeasure
  let F := fun i w => (wienerPast (d i) w, wienerFuture (d i) w)
  let A := fun u : VectorBrownianSample m => fun i => wienerPast (d i) (u i)
  let B := fun v : VectorBrownianSample m => fun i => wienerPath (v i)
  let swap := MeasurableEquiv.arrowProdEquivProdArrow Paper.BrownianSample Paper.BrownianSample (Fin m)
  have hF : ∀ i, Measurable (F i) := fun i =>
    (measurable_wienerPast (d i)).prodMk (measurable_wienerFuture (d i))
  have hFvec : Measurable (fun w : VectorBrownianSample m => fun i => F i (w i)) :=
    Measurable.of_eval fun i => (hF i).comp (measurable_pi_apply i)
  have hA : Measurable A := Measurable.of_eval fun i =>
    (measurable_wienerPast (d i)).comp (measurable_pi_apply i)
  have hB : Measurable B := Measurable.of_eval fun i =>
    measurable_wienerPath.comp (measurable_pi_apply i)
  change (vectorBrownianMeasure m).map (swap ∘ fun w => fun i => F i (w i)) =
    ((vectorBrownianMeasure m).prod (vectorBrownianMeasure m)).map (Prod.map A B)
  rw [← Measure.map_map swap.measurable hFvec,
    ← Measure.map_prod_map _ _ hA hB]
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable),
    Measure.pi_map_pi (fun i => (measurable_wienerPast (d i)).aemeasurable),
    Measure.pi_map_pi (fun _ => measurable_wienerPath.aemeasurable)]
  change (Measure.pi (fun i => P.map (F i))).map swap =
    (Measure.pi (fun i => P.map (wienerPast (d i)))).prod (Measure.pi (fun _ : Fin m => P.map wienerPath))
  rw [show (fun i => P.map (F i)) = (fun i => (P.map (wienerPast (d i))).prod (P.map wienerPath)) from
    funext (fun i => wienerSplit (d i))]
  exact (measurePreserving_arrowProdEquivProdArrow _ _ _
    (fun i => P.map (wienerPast (d i))) (fun _ => P.map wienerPath)).map_eq

private def clockIncrement {m : ℕ} (R : CascadeRow m) (a r : Level) (i : Fin m) : ℝ≥0 :=
  (R.clock i r - R.clock i a).toNNReal

private def renderSegments {m : ℕ} (R : CascadeRow m) (a b c : Level) (x : Fin m → ℝ)
    (p : VectorBrownianSample m × VectorBrownianSample m) (r : Level) (i : Fin m) : ℝ :=
  if r ≤ b then x i + p.1 i (clockIncrement R a (max a (min b r)) i)
  else x i + p.1 i (clockIncrement R a b i) +
    p.2 i (clockIncrement R b (max b (min c r)) i)

private theorem measurable_renderSegments {m : ℕ} (R : CascadeRow m) (a b c : Level)
    (x : Fin m → ℝ) : Measurable (renderSegments R a b c x) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  change Measurable (fun p => renderSegments R a b c x p r i)
  have h₁ : Measurable (fun p : VectorBrownianSample m × VectorBrownianSample m => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (fun p : VectorBrownianSample m × VectorBrownianSample m => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  by_cases hr : r ≤ b
  · simp only [renderSegments, ite_eq_left hr]
    exact measurable_const.add ((measurable_pi_apply _).comp h₁)
  · simp only [renderSegments, ite_eq_right hr]
    exact (measurable_const.add ((measurable_pi_apply _).comp h₁)).add
      ((measurable_pi_apply _).comp h₂)

private theorem clockIncrement_stop {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b r : Level) (hab : a ≤ b) (i : Fin m) :
    clockIncrement R a (max a (min b r)) i ≤ clockIncrement R a b i := by
  have h : max a (min b r) ≤ b := max_le hab (min_le_left _ _)
  exact Real.toNNReal_mono (sub_le_sub_right ((hR.2.2.2 i).2.1 h) _)

private theorem render_observedSegment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) :
    renderSegments R a b c x
      ((fun i => wienerPast (clockIncrement R a b i) (w i)),
        (fun i => wienerFuture (clockIncrement R a b i) (w i))) =
      observedSegment R a c x w := by
  funext r i
  by_cases hr : r ≤ b
  · have hStop := clockIncrement_stop R hR a b r hab i
    simp only [renderSegments, ite_eq_left hr, wienerPast]
    rw [min_eq_left hStop]
    simp only [observedSegment, min_eq_right hr, min_eq_right (hr.trans hbc), clockIncrement, edgeField]
  · have hrb : b ≤ r := (lt_of_not_ge hr).le
    have ht : b ≤ min c r := le_min hbc hrb
    have hmono := (hR.2.2.2 i).2.1
    have hsum : clockIncrement R a b i + clockIncrement R b (min c r) i =
        clockIncrement R a (min c r) i := by
      unfold clockIncrement
      rw [← Real.toNNReal_add (sub_nonneg.mpr (hmono hab)) (sub_nonneg.mpr (hmono ht))]
      congr 1
      ring
    simp only [renderSegments, ite_eq_right hr, wienerPast, wienerFuture, min_self, max_eq_right ht]
    rw [hsum]
    simp only [observedSegment, max_eq_right (hab.trans ht), edgeField, clockIncrement]
    ring

private theorem render_gluedSegment {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (x : Fin m → ℝ) (u v : VectorBrownianSample m) :
    renderSegments R a b c x
      ((fun i => wienerPast (clockIncrement R a b i) (u i)),
        (fun i => wienerPath (v i))) =
      gluedSegment R a b c x u v := by
  funext r i
  by_cases hr : r ≤ b
  · have hStop := clockIncrement_stop R hR a b r hab i
    simp only [renderSegments, gluedSegment, ite_eq_left hr, wienerPast]
    rw [min_eq_left hStop]
    rfl
  · simp only [renderSegments, gluedSegment, ite_eq_right hr, wienerPast, wienerPath,
      min_self, observedSegment, clockIncrement, edgeField]

private theorem retainedPathMeasure_ext {m : ℕ} (P Q : Measure (RetainedRowPath m))
    (h : P.map (fun p => fun r => p r) = Q.map (fun p => fun r => p r)) : P = Q := by
  have hEval : Measurable (fun p : RetainedRowPath m => fun r => p r) :=
    Measurable.of_eval fun r => (continuous_eval_const r).measurable
  have hm : (inferInstance : MeasurableSpace (RetainedRowPath m)) =
      MeasurableSpace.pi.comap (fun p : RetainedRowPath m => fun r => p r) := by
    rw [ProbabilityTheory.ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  apply Measure.ext
  intro S hS
  change @MeasurableSet (RetainedRowPath m) inferInstance S at hS
  rw [hm] at hS
  rcases hS with ⟨T, hT, rfl⟩
  rw [← Measure.map_apply hEval hT, h, Measure.map_apply hEval hT]

theorem retimedCylinderDisintegration : RetimedCylinderDisintegrationStatement := by
  intro m R hR a b c hab hbc x
  apply retainedPathMeasure_ext
  have hEval : Measurable (fun p : RetainedRowPath m => fun r => p r) :=
    Measurable.of_eval fun r => (continuous_eval_const r).measurable
  rw [Measure.map_map hEval (measurable_observedRowPath R hR a c x),
    Measure.map_map hEval (measurable_gluedRowPath R hR a b c hab hbc x)]
  let d := clockIncrement R a b
  let split := fun w : VectorBrownianSample m =>
    ((fun i => wienerPast (d i) (w i)), (fun i => wienerFuture (d i) (w i)))
  let independent := fun uv : VectorBrownianSample m × VectorBrownianSample m =>
    ((fun i => wienerPast (d i) (uv.1 i)), (fun i => wienerPath (uv.2 i)))
  have hRender := measurable_renderSegments R a b c x
  have hSplit : Measurable split := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurable_wienerPast (d i)).comp (measurable_pi_apply i)
    · exact Measurable.of_eval fun i => (measurable_wienerFuture (d i)).comp (measurable_pi_apply i)
  have hIndependent : Measurable independent := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurable_wienerPast (d i)).comp
        ((measurable_pi_apply i).comp measurable_fst)
    · exact Measurable.of_eval fun i => measurable_wienerPath.comp
        ((measurable_pi_apply i).comp measurable_snd)
  have hLong : (fun p : RetainedRowPath m => fun r => p r) ∘ observedRowPath R hR a c x =
      renderSegments R a b c x ∘ split := by
    funext w
    exact (render_observedSegment R hR a b c hab hbc x w).symm
  have hGlued : (fun p : RetainedRowPath m => fun r => p r) ∘ gluedRowPath R hR a b c hab hbc x =
      renderSegments R a b c x ∘ independent := by
    funext uv
    exact (render_gluedSegment R hR a b c hab x uv.1 uv.2).symm
  rw [hLong, hGlued, ← Measure.map_map hRender hSplit, ← Measure.map_map hRender hIndependent]
  exact congrArg (Measure.map (renderSegments R a b c x)) (vectorWienerSplit d)

end SKUpper
end

section
open MeasureTheory Set Filter QuantitativePaper
open scoped BigOperators Topology

namespace SKUpper

private theorem gridPotential_eq_markedGrid {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (k j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a k j x = markedGridPotential R g (rowGridLevel a k) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
      simp only [gridPotential, markedGridPotential]
      simp_rw [ih]
      rfl

private theorem gridLevel_antitone (a : Level) (k : ℕ) : Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg _)) _

private theorem gridLevel_zero (a : Level) (k : ℕ) : rowGridLevel a k 0 = 1 := by
  unfold rowGridLevel
  simp

private theorem gridLevel_self (a : Level) {k : ℕ} (hk : k ≠ 0) : rowGridLevel a k k = a := by
  unfold rowGridLevel
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_div_cancel_right₀ _ h, sub_sub_cancel]
  exact projIcc_of_mem _ a.property

private theorem rowPotential_bounds_of_rowLimit (hLimit : RowLimitStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ rowPotential R g a x ∧ rowPotential R g a x ≤ rowAnnealedTail R g a x := by
  have hU := (hLimit.1 m R hR).1 g a x
  have hclock (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  refine ⟨ge_of_tendsto hU (.of_forall (fun k => ?_)), le_of_tendsto hU (.of_forall (fun k => ?_))⟩
  · rw [gridPotential_eq_markedGrid]
    exact markedGridPotential_lower R hR g _ (gridLevel_antitone a (2^k))
      (gridLevel_zero a (2^k)) _ x
  · simpa only [gridLevel_self a (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))] using
      gridPotential_le_rowAnnealedTail R hclock g a (2^k) (2^k) x

theorem integrable_retainedPathPotential_of_rowLimit (hLimit : RowLimitStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (X : C(Level, Fin m → ℝ)) :
    Integrable (fun r => rowPotential R g r (X r)) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hclock (i : Fin m) : Continuous (R.clock i) := (hR.2.2.2 i).2.2.choose_spec.continuous
  have henergy (σ : Configuration m) : Continuous (fun r : Level => rowEnergy R g (X r) σ) := by
    unfold rowEnergy
    exact (continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp X.continuous).mul continuous_const)).add continuous_const
  have hpartition : Continuous (fun r : Level => 1 + ∑ σ : Configuration m,
      Real.exp (rowEnergy R g (X r) σ)) :=
    continuous_const.add (continuous_finsetSum _ (fun σ _ => Real.continuous_exp.comp (henergy σ)))
  have hpartition_pos (r : Level) : 0 < 1 + ∑ σ : Configuration m,
      Real.exp (rowEnergy R g (X r) σ) := by positivity
  have hvariance : Continuous (fun r : Level => (∑ i, (R.clock i 1 - R.clock i r))/2) :=
    (continuous_finsetSum _ (fun i _ => continuous_const.sub (hclock i))).div_const 2
  have hB : Continuous (fun r : Level => rowAnnealedTail R g r (X r) + rowBondAbsSum R g) :=
    ((hpartition.log (fun r => (hpartition_pos r).ne')).add hvariance).add continuous_const
  have hU : Measurable (fun r : Level => rowPotential R g r (X r)) :=
    (hLimit.1 m R hR).2.1.comp
      (measurable_const.prodMk (measurable_id.prodMk X.continuous.measurable))
  have hBi : Integrable (fun r : Level => rowAnnealedTail R g r (X r) + rowBondAbsSum R g) ν :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine hBi.mono' hU.aestronglyMeasurable (.of_forall (fun r => ?_))
  have hlo := (rowPotential_bounds_of_rowLimit hLimit R hR g r (X r)).1
  have hhi := (rowPotential_bounds_of_rowLimit hLimit R hR g r (X r)).2
  have hB0 := rowAnnealedTail_nonneg R (fun i => (hR.2.2.2 i).2.1) g r (X r)
  have hS0 : 0 ≤ rowBondAbsSum R g := by unfold rowBondAbsSum; positivity
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SKUpper
end

section
open MeasureTheory Set QuantitativePaper
open scoped ENNReal

namespace SKUpper

private theorem freeAtom_eq_cdf_sub_leftMass {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {b : Level} (hb : 0 < b) :
    (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).real {b} =
      Paper.parisiCDF R.μ b - (R.μ : Measure Level).real (Iio b) := by
  let P : Measure Level := R.μ
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have hroot := QuantitativeFollowup.root_add_parisiFreeMeasure R.μ R.s
    ⟨hR.1.1.le, hR.1.2.le⟩ hR.2.1
  have hzero : (zeroOverlap : Level) ≠ b := ne_of_lt hb
  have hfree : P {b} = ν {b} := by
    change (R.μ : Measure Level) {b} = ν {b}
    rw [← hroot, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton b)]
    simp [hzero, ν]
  have hdisj : Disjoint (Iio b) ({b} : Set Level) := disjoint_singleton_right.mpr (by simp)
  change ν.real {b} = P.real (Iic b) - P.real (Iio b)
  rw [← Iio_union_right, measureReal_union hdisj (measurableSet_singleton b)]
  simp only [Measure.real, hfree, add_sub_cancel_left]

private theorem retainedPathLogDensity_add {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b c : Level) (X : C(Level, Fin m → ℝ))
    (hab : a ≤ b) (hbc : b ≤ c)
    (hX : IntegrableOn (fun r => rowPotential R g r (X r)) (Ioo a c)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    retainedPathLogDensity R g a c X =
      retainedPathLogDensity R g a b X + retainedPathLogDensity R g b c X := by
  by_cases h₁ : a = b
  · subst b
    simp [retainedPathLogDensity]
  by_cases h₂ : b = c
  · subst c
    simp [retainedPathLogDensity]
  have hab' : a < b := lt_of_le_of_ne hab h₁
  have hbc' : b < c := lt_of_le_of_ne hbc h₂
  have hb : (0 : Level) < b := (show (0 : Level) ≤ a from a.property.1).trans_lt hab'
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let f := fun r => rowPotential R g r (X r)
  have hl : IntegrableOn f (Ioo a b) ν := hX.mono_set (Ioo_subset_Ioo_right hbc)
  have hm : IntegrableOn f {b} ν := hX.mono_set (singleton_subset_iff.mpr ⟨hab', hbc'⟩)
  have hr : IntegrableOn f (Ioo b c) ν := hX.mono_set (Ioo_subset_Ioo_left hab)
  have hlm : IntegrableOn f (Ioc a b) ν := hX.mono_set (fun _ h => ⟨h.1, h.2.trans_lt hbc'⟩)
  have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
    Set.disjoint_left.mpr (fun _ hy hz => (not_lt_of_ge hy.2) hz.1)
  have hdisj' : Disjoint (Ioo a b) ({b} : Set Level) := disjoint_singleton_right.mpr (by simp)
  have hi : (∫ r in Ioo a c, f r ∂ν) =
      (∫ r in Ioo a b, f r ∂ν) + ν.real {b} * f b + ∫ r in Ioo b c, f r ∂ν := by
    rw [← Ioc_union_Ioo_eq_Ioo hab hbc', setIntegral_union hdisj measurableSet_Ioo hlm hr,
      ← Ioo_union_right hab', setIntegral_union hdisj' (measurableSet_singleton b) hl hm,
      integral_singleton, smul_eq_mul]
  have hatom := freeAtom_eq_cdf_sub_leftMass R hR hb
  simp only [retainedPathLogDensity, ite_eq_right h₁, ite_eq_right h₂,
    ite_eq_right (hab'.trans hbc').ne]
  change (R.μ : Measure Level).real (Iio c) * f c - Paper.parisiCDF R.μ a * f a -
    (∫ r in Ioo a c, f r ∂ν) = _
  rw [hi]
  change ν.real {b} = _ at hatom
  rw [hatom]
  ring

theorem retainedPathDensity_mul {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b c : Level) (X : C(Level, Fin m → ℝ))
    (hab : a ≤ b) (hbc : b ≤ c)
    (hX : IntegrableOn (fun r => rowPotential R g r (X r)) (Ioo a c)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    retainedPathDensity R g a c X = retainedPathDensity R g a b X * retainedPathDensity R g b c X := by
  simp only [retainedPathDensity, retainedPathLogDensity_add R hR g a b c X hab hbc hX, Real.exp_add]
  exact ENNReal.ofReal_mul (Real.exp_nonneg _)

theorem retainedSegmentConcatenation_of_deps (hLimit : RowLimitStatement) :
    RetainedSegmentConcatenationStatement := by
  intro m R hR g
  refine ⟨fun a b => measurable_retainedPathDensity R g a b (hLimit.1 m R hR).2.1, ?_⟩
  intro a b c x hab hbc u v
  let y := edgeField R a x u b
  let X := gluedRowPath R hR a b c hab hbc x (u, v)
  have hu : EqOn X (observedRowPath R hR a b x u) (Icc a b) :=
    gluedRowPath_eqOn_left R hR a b c hab hbc x (u, v)
  have hv : EqOn X (observedRowPath R hR b c y v) (Icc b c) :=
    gluedRowPath_eqOn_right R hR a b c hab hbc x (u, v)
  have hi := (integrable_retainedPathPotential_of_rowLimit hLimit R hR g X).integrableOn (s := Ioo a c)
  change retainedPathDensity R g a c X = _
  rw [retainedPathDensity_mul R hR g a b c X hab hbc hi,
    retainedPathDensity_congr R g a b X (observedRowPath R hR a b x u) hab hu,
    retainedPathDensity_congr R g b c X (observedRowPath R hR b c y v) hbc hv]

end SKUpper
end

section
namespace SKUpper

theorem rowPathComposition_of_rowLimit :
    RowLimitStatement → RowPathCompositionStatement :=
  fun h => rowPathComposition_of_deps retimedCylinderDisintegration
    (retainedSegmentConcatenation_of_deps h)

end SKUpper
end

section
namespace SKUpper

theorem rowLimit_of_retainedPotentials_and_varianceMap
    (hpot : RetainedDyadicPotentialLocalUniformStatement)
    (hclock : VarianceMapTransportStatement) : RowLimitStatement :=
  Marked.rowLimit hpot (concreteClockAdmissibility_of_varianceMapTransport hclock)

end SKUpper
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper SpinGlass.AT

def rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) : Field m →L[ℝ] Field m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => Real.sqrt (v i : ℝ) * z i)
      map_add' := by
        intro z w
        ext i
        simp [mul_add]
      map_smul' := by
        intro c z
        ext i
        simp [mul_left_comm] }

@[simp] theorem rowGaussianDiagonal_apply {m : ℕ} (v : Fin m → ℝ≥0)
    (z : Field m) (i : Fin m) :
    rowGaussianDiagonal v z i = Real.sqrt (v i : ℝ) * z i := rfl

def rowGaussianEnergy (m : ℕ) : Field m →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun σ => ∑ i, x i * Paper.spinSign (σ i))
      map_add' := by
        intro x y
        ext σ
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext σ
        simp [Finset.mul_sum, mul_assoc] }

@[simp] theorem rowGaussianEnergy_apply {m : ℕ} (x : Field m) (σ : Configuration m) :
    rowGaussianEnergy m x σ = ∑ i, x i * Paper.spinSign (σ i) := rfl

private theorem map_rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) :
    (stdGaussian (Field m)).map (fun z => WithLp.ofLp (rowGaussianDiagonal v z)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hscale (i : Fin m) :
      (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v i : ℝ) * z) = gaussianReal 0 (v i) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt (v i).coe_nonneg]
  let D : (Fin m → ℝ) → (Fin m → ℝ) := fun z i => Real.sqrt (v i : ℝ) * z i
  have hD : Measurable D := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  change (stdGaussian (Field m)).map (D ∘ WithLp.ofLp) = _
  rw [← Measure.map_map hD (WithLp.measurable_ofLp 2 _), stdGaussian_map_ofLp]
  simpa only [hscale, D] using
    (Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (f := fun i (z : ℝ) => Real.sqrt (v i : ℝ) * z) (fun _ => by fun_prop))

private theorem map_rowWienerIncrement {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map
      (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable)]
  simp_rw [(Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _).map_eq]

theorem rowWienerLogAverage_eq_gaussian {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (mass : ℝ) (F : (Fin m → ℝ) → ℝ) (hF : Measurable F) :
    OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
        (fun w => F (edgeField R a x w b)) =
      OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass
        (fun z => F (x + WithLp.ofLp
          (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal) z))) := by
  let v : Fin m → ℝ≥0 := fun i => (R.clock i b - R.clock i a).toNNReal
  let W : VectorBrownianSample m → (Fin m → ℝ) :=
    fun w i => Paper.canonicalBrownian (v i) (w i)
  let G : Field m → (Fin m → ℝ) := fun z => WithLp.ofLp (rowGaussianDiagonal v z)
  have hW : Measurable W :=
    Measurable.of_eval fun i => (Paper.measurable_canonicalBrownian (v i)).comp
      (measurable_pi_apply i)
  have hG : Measurable G :=
    (WithLp.measurable_ofLp 2 _).comp (rowGaussianDiagonal v).continuous.measurable
  have h : Measurable (fun z : Fin m → ℝ => F (x + z)) :=
    hF.comp (measurable_const.add measurable_id)
  change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass (fun w => F (x + W w)) =
    OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass (fun z => F (x + G z))
  rw [← OverlapPaper.sourceLogAverage_map _ W hW mass _ h, map_rowWienerIncrement,
    ← map_rowGaussianDiagonal, OverlapPaper.sourceLogAverage_map _ G hG mass _ h]

def rowGaussianInput {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Field m →L[ℝ] FiniteStateField (Configuration m) :=
  (rowGaussianEnergy m).comp (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal))

theorem markedGridPotential_eq_finiteStateGaussianTerminalCascade {m : ℕ}
    (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x =
      finiteStateGaussianTerminalCascade (rowEnergy R g 0)
        (fun l => Paper.parisiCDF R.μ (q (l + 1)))
        (fun l => rowGaussianInput R (q (l + 1)) (q l)) j
        (rowGaussianEnergy m (WithLp.toLp 2 x)) := by
  induction j generalizing x with
  | zero =>
    simp [markedGridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
      gtStateLogPartition, gtStatePartition, rowEnergy]
  | succ j ih =>
    let mass := Paper.parisiCDF R.μ (q (j + 1))
    let a := q (j + 1)
    let b := q j
    let F := markedGridPotential R g q j
    change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
      (fun w => F (edgeField R a x w b)) = _
    rw [rowWienerLogAverage_eq_gaussian R a b x mass F (measurable_markedGridPotential R g q j)]
    unfold finiteStateGaussianTerminalCascade
    rw [finiteStateGaussianCascade]
    unfold finiteStateGaussianStep
    congr 1
    funext z
    dsimp only [F, a, b]
    rw [ih]
    congr 1
    rw [rowGaussianInput, ContinuousLinearMap.comp_apply, ← map_add]
    rfl

end SKUpper.Marked
end

section
open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper QuantitativeFollowup

private theorem rowGaussianInput_single {m : ℕ} (R : CascadeRow m) (a b : Level)
    (i : Fin m) (σ : Configuration m) :
    rowGaussianInput R a b (EuclideanSpace.single i 1) σ =
      Real.sqrt ((R.clock i b - R.clock i a).toNNReal : ℝ) * Paper.spinSign (σ i) := by
  rw [rowGaussianInput, ContinuousLinearMap.comp_apply, rowGaussianEnergy_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem rowGaussianInput_covariance {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (rowGaussianInput R a b) σ τ =
      ∑ i, (R.clock i b - R.clock i a) * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  unfold finiteStateSpectralCovariance
  apply Finset.sum_congr rfl
  intro i _
  have hi := sub_nonneg.mpr (hc i hab)
  rw [rowGaussianInput_single, rowGaussianInput_single, Real.coe_toNNReal _ hi]
  calc
    _ = (Real.sqrt (R.clock i b - R.clock i a)) ^ 2 *
          Paper.spinSign (σ i) * Paper.spinSign (τ i) := by ring
    _ = _ := by rw [Real.sq_sqrt hi]

theorem rowGaussianStep_split {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    (mass : ℝ) (F : FiniteStateField (Configuration m) → ℝ) {L : ℝ≥0}
    (hF : LipschitzWith L F) :
    finiteStateGaussianStep mass (rowGaussianInput R a b)
        (finiteStateGaussianStep mass (rowGaussianInput R b c) F) =
      finiteStateGaussianStep mass (rowGaussianInput R a c) F := by
  funext H
  apply finiteStateGaussianStep_convolution_of_covariance _ _ _ _ _ F hF H
  intro σ τ
  rw [rowGaussianInput_covariance R hc (hab.trans hbc),
    rowGaussianInput_covariance R hc hab, rowGaussianInput_covariance R hc hbc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem norm_rowGaussianDiagonal_le {m : ℕ} (v : Fin m → ℝ≥0) :
    ‖rowGaussianDiagonal v‖ ≤ Real.sqrt (∑ i, (v i : ℝ)) := by
  have hsum : 0 ≤ ∑ i, (v i : ℝ) := Finset.sum_nonneg fun i _ => (v i).coe_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [rowGaussianDiagonal_apply, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (v i).coe_nonneg]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z i) 2) (v i).coe_nonneg

theorem rowGaussianInput_norm_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    ‖rowGaussianInput R a b‖ ≤ ‖rowGaussianEnergy m‖ *
      Real.sqrt (∑ i, (R.clock i b - R.clock i a)) := by
  unfold rowGaussianInput
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr (hc _ hab))] using
    (norm_rowGaussianDiagonal_le (fun i => (R.clock i b - R.clock i a).toNNReal))

theorem rowGaussianInput_norm_sq_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    ‖rowGaussianInput R a b‖ ^ 2 ≤ ‖rowGaussianEnergy m‖ ^ 2 *
      (∑ i, (R.clock i b - R.clock i a)) := by
  have hsum : 0 ≤ ∑ i, (R.clock i b - R.clock i a) :=
    Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc i hab)
  calc
    _ ≤ (‖rowGaussianEnergy m‖ * Real.sqrt (∑ i, (R.clock i b - R.clock i a))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (rowGaussianInput_norm_le R hc hab) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hsum]

theorem rowGaussianStep_mass_abs_sub_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) (hF₁ : ContDiff ℝ 1 F)
    (x : FiniteStateField (Configuration m)) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |finiteStateGaussianStep s (rowGaussianInput R a b) F x -
      finiteStateGaussianStep t (rowGaussianInput R a b) F x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * (∑ i, (R.clock i b - R.clock i a)) * |s - t| := by
  have h := gaussianShiftColeHopf_mass_abs_sub_le F 1 hF hF₁ (rowGaussianInput R a b) x s t hs ht
  simp only [gaussianShiftColeHopf_eq_finiteStateGaussianStep, NNReal.coe_one, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (rowGaussianInput_norm_sq_le R hc hab) (abs_nonneg _))

theorem rowGaussianStep_input_abs_sub_le {m : ℕ} (R : CascadeRow m) (a b : Level)
    (F G : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F) (hG : LipschitzWith 1 G)
    (x : FiniteStateField (Configuration m)) (s : ℝ) (hs : 0 ≤ s)
    (C : ℝ) (hC : ∀ y, |F y - G y| ≤ C) :
    |finiteStateGaussianStep s (rowGaussianInput R a b) F x -
      finiteStateGaussianStep s (rowGaussianInput R a b) G x| ≤ C := by
  simpa only [gaussianShiftColeHopf_eq_finiteStateGaussianStep] using
    (gaussianShiftColeHopf_input_abs_sub_le F G 1 hF hG (rowGaussianInput R a b) s hs C hC x)

end SKUpper.Marked
end

section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

def rowClockIncrement {m : ℕ} (R : CascadeRow m) (a b : Level) : ℝ :=
  ∑ i, (R.clock i b - R.clock i a)

theorem rowClockIncrement_nonneg {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) :
    0 ≤ rowClockIncrement R a b :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hc i hab)

theorem rowClockIncrement_add {m : ℕ} (R : CascadeRow m) (a b c : Level) :
    rowClockIncrement R a b + rowClockIncrement R b c = rowClockIncrement R a c := by
  rw [rowClockIncrement, rowClockIncrement, rowClockIncrement, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem rowClockIncrement_self {m : ℕ} (R : CascadeRow m) (a : Level) :
    rowClockIncrement R a a = 0 := by
  simp [rowClockIncrement]

@[simp] theorem rowGaussianInput_self {m : ℕ} (R : CascadeRow m) (a : Level) :
    rowGaussianInput R a a = 0 := by
  have h : rowGaussianDiagonal (fun i => (R.clock i a - R.clock i a).toNNReal) = 0 := by
    ext z i
    simp
  rw [rowGaussianInput, h, ContinuousLinearMap.comp_zero]

theorem rowGaussianBlock_mass_abs_sub_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (V : Configuration m → ℝ)
    (q : ℕ → Level) (hq : Antitone q) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (n j : ℕ) (mass δ : ℝ) (hmass : 0 ≤ mass)
    (hδ : ∀ k < j, |w (n + k) - mass| ≤ δ)
    (x : FiniteStateField (Configuration m)) :
    let U := finiteStateGaussianTerminalCascade V w (fun i => rowGaussianInput R (q (i + 1)) (q i))
    |U (n + j) x - finiteStateGaussianStep mass (rowGaussianInput R (q (n + j)) (q n)) (U n) x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * rowClockIncrement R (q (n + j)) (q n) * δ := by
  let L := fun i => rowGaussianInput R (q (i + 1)) (q i)
  let U := finiteStateGaussianTerminalCascade V w L
  have hlip (k : ℕ) : LipschitzWith 1 (U k) :=
    finiteStateGaussianTerminalCascade_lipschitz V w hw L k
  have hC1 (k : ℕ) : ContDiff ℝ 1 (U k) :=
    contDiff_one_finiteStateGaussianTerminalCascade V w hw L k
  change |U (n + j) x - finiteStateGaussianStep mass (rowGaussianInput R (q (n + j)) (q n)) (U n) x| ≤ _
  induction j generalizing x with
  | zero =>
    simp [finiteStateGaussianStep_zero_input]
  | succ j ih =>
    let a := q (n + j + 1)
    let b := q (n + j)
    let c := q n
    let G := finiteStateGaussianStep mass (rowGaussianInput R b c) (U n)
    let K := ‖rowGaussianEnergy m‖ ^ 2
    have hab : a ≤ b := hq (Nat.le_succ _)
    have hbc : b ≤ c := hq (Nat.le_add_right _ _)
    have hG : LipschitzWith 1 G :=
      finiteStateGaussianStep_lipschitz _ (hlip n) mass hmass _
    have hGC : ContDiff ℝ 1 G :=
      contDiff_one_finiteStateGaussianStep mass _ (U n) (hC1 n) 1
        (fun y => norm_fderiv_le_of_lipschitz ℝ (hlip n) (x₀ := y))
    have hprev : ∀ y, |U (n + j) y - G y| ≤ K * rowClockIncrement R b c * δ :=
      ih (fun k hk => hδ k (hk.trans (Nat.lt_succ_self j)))
    have hfirst := rowGaussianStep_input_abs_sub_le R a b (U (n + j)) G
      (hlip _) hG x (w (n + j)) (hw _) _ hprev
    have hlast := rowGaussianStep_mass_abs_sub_le R hc hab G hG hGC x (w (n + j)) mass (hw _) hmass
    have hlast' : |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) G x -
        finiteStateGaussianStep mass (rowGaussianInput R a b) G x| ≤ K * rowClockIncrement R a b * δ :=
      hlast.trans (mul_le_mul_of_nonneg_left (hδ j (Nat.lt_succ_self j))
        (mul_nonneg (sq_nonneg _) (rowClockIncrement_nonneg R hc hab)))
    have he : finiteStateGaussianStep mass (rowGaussianInput R a b) G =
        finiteStateGaussianStep mass (rowGaussianInput R a c) (U n) :=
      rowGaussianStep_split R hc hab hbc mass _ (hlip n)
    change |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) (U (n + j)) x -
      finiteStateGaussianStep mass (rowGaussianInput R a c) (U n) x| ≤ K * rowClockIncrement R a c * δ
    rw [← he]
    calc
      _ ≤ |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) (U (n + j)) x -
          finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) G x| +
        |finiteStateGaussianStep (w (n + j)) (rowGaussianInput R a b) G x -
          finiteStateGaussianStep mass (rowGaussianInput R a b) G x| := abs_sub_le _ _ _
      _ ≤ K * rowClockIncrement R b c * δ + K * rowClockIncrement R a b * δ := add_le_add hfirst hlast'
      _ = K * (rowClockIncrement R a b + rowClockIncrement R b c) * δ := by ring
      _ = _ := by rw [rowClockIncrement_add]

theorem rowGaussianStep_zero_mass_abs_sub_le {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b)
    (F : FiniteStateField (Configuration m) → ℝ) (hF : LipschitzWith 1 F)
    (x : FiniteStateField (Configuration m)) :
    |finiteStateGaussianStep 0 (rowGaussianInput R a b) F x - F x| ≤
      ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockIncrement R a b) *
        (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m)) := by
  let L := rowGaussianInput R a b
  let P := stdGaussian (Field m)
  let B := ‖rowGaussianEnergy m‖ * Real.sqrt (rowClockIncrement R a b)
  let g := fun z : Field m => F (x + L z)
  have hi : Integrable (fun z : Field m => ‖z‖) P := IsGaussian.integrable_id.norm
  have hbound (z : Field m) : |g z - F x| ≤ B * ‖z‖ := by
    have h := hF.norm_sub_le (x + L z) x
    rw [Real.norm_eq_abs, add_sub_cancel_left, NNReal.coe_one, one_mul] at h
    exact h.trans ((L.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (rowGaussianInput_norm_le R hc hab) (norm_nonneg _)))
  have hm : Measurable g :=
    (hF.continuous.comp (continuous_const.add L.continuous)).measurable
  have hi' : Integrable (fun z => g z - F x) P :=
    (hi.const_mul B).mono' (hm.sub measurable_const).aestronglyMeasurable
      (.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbound z)
  have hig : Integrable g P := by
    convert hi'.add (integrable_const (F x)) using 1
    funext z
    exact (sub_add_cancel (g z) (F x)).symm
  simp only [finiteStateGaussianStep, OverlapPaper.sourceLogAverage, ite_true]
  change |(∫ z, g z ∂P) - F x| ≤ B * ∫ z, ‖z‖ ∂P
  rw [← show (∫ _z : Field m, F x ∂P) = F x by simp [P], ← integral_sub hig (integrable_const _)]
  calc
    _ ≤ ∫ z, |g z - F x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, B * ‖z‖ ∂P := integral_mono hi'.abs (hi.const_mul B) hbound
    _ = _ := integral_const_mul _ _

end SKUpper.Marked
end

section
open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

private theorem finiteStatePotential_refinement_abs_sub_le {m : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) (V : Configuration m → ℝ)
    (q Q : ℕ → Level) (hq : Antitone q) (hQ : Antitone Q)
    (j : ℕ) (e : ℕ → ℕ) (he₀ : e 0 = 0)
    (he : ∀ k < j, e k ≤ e (k + 1)) (heq : ∀ k ≤ j, Q (e k) = q k)
    (B : ℝ) (hB : ∀ k < j, rowClockIncrement R (q (k + 1)) (q k) ≤ B)
    (x : FiniteStateField (Configuration m)) :
    let c := fun a : Level => Paper.parisiCDF R.μ a
    |finiteStateGaussianTerminalCascade V (fun i => c (q (i + 1)))
        (fun i => rowGaussianInput R (q (i + 1)) (q i)) j x -
      finiteStateGaussianTerminalCascade V (fun i => c (Q (i + 1)))
        (fun i => rowGaussianInput R (Q (i + 1)) (Q i)) (e j) x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * B * (c (q 0) - c (q j)) := by
  let c := fun a : Level => Paper.parisiCDF R.μ a
  let w := fun i => c (q (i + 1))
  let W := fun i => c (Q (i + 1))
  let L := fun i => rowGaussianInput R (q (i + 1)) (q i)
  let A := fun i => rowGaussianInput R (Q (i + 1)) (Q i)
  let U := finiteStateGaussianTerminalCascade V w L
  let F := finiteStateGaussianTerminalCascade V W A
  let K := ‖rowGaussianEnergy m‖ ^ 2
  have hm : Monotone c := fun _ _ hab => Paper.parisiCDF_monotone _ hab
  have hw (i : ℕ) : 0 ≤ w i := Paper.parisiCDF_nonneg _ _
  have hW (i : ℕ) : 0 ≤ W i := Paper.parisiCDF_nonneg _ _
  have hUL (k : ℕ) : LipschitzWith 1 (U k) :=
    finiteStateGaussianTerminalCascade_lipschitz V w hw L k
  have hFL (k : ℕ) : LipschitzWith 1 (F k) :=
    finiteStateGaussianTerminalCascade_lipschitz V W hW A k
  change |U j x - F (e j) x| ≤ K * B * (c (q 0) - c (q j))
  induction j generalizing x with
  | zero =>
    simp [he₀, U, F, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade]
  | succ j ih =>
    let a := q (j + 1)
    let b := q j
    let d := e (j + 1) - e j
    let mass := c a
    let δ := c b - c a
    have hd : e j + d = e (j + 1) := by
      have hh := he j (Nat.lt_succ_self j)
      dsimp [d]
      omega
    have ha : Q (e (j + 1)) = a := heq (j + 1) le_rfl
    have hb : Q (e j) = b := heq j (Nat.le_succ j)
    have hδ (k : ℕ) (hk : k < d) : |W (e j + k) - mass| ≤ δ := by
      have hlo : a ≤ Q (e j + k + 1) := by
        rw [← ha]
        apply hQ
        omega
      have hhi : Q (e j + k + 1) ≤ b := by
        rw [← hb]
        exact hQ (by omega)
      change |c (Q (e j + k + 1)) - c a| ≤ c b - c a
      rw [abs_of_nonneg (sub_nonneg.mpr (hm hlo))]
      exact sub_le_sub_right (hm hhi) _
    let G := finiteStateGaussianStep mass (rowGaussianInput R a b) (F (e j))
    have hblock : |F (e (j + 1)) x - G x| ≤ K * rowClockIncrement R a b * δ := by
      have hh := rowGaussianBlock_mass_abs_sub_le R hc V Q hQ W hW (e j) d mass δ (hw j) hδ x
      change |F (e j + d) x -
        finiteStateGaussianStep mass (rowGaussianInput R (Q (e j + d)) (Q (e j))) (F (e j)) x| ≤
        K * rowClockIncrement R (Q (e j + d)) (Q (e j)) * δ at hh
      rw [hd, ha, hb] at hh
      exact hh
    have hd₀ : 0 ≤ δ := sub_nonneg.mpr (hm (hq (Nat.le_succ j)))
    have hlast : |G x - F (e (j + 1)) x| ≤ K * B * δ := by
      rw [abs_sub_comm]
      exact hblock.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB j (Nat.lt_succ_self j)) (sq_nonneg _)) hd₀)
    have hprev (y : FiniteStateField (Configuration m)) :
        |U j y - F (e j) y| ≤ K * B * (c (q 0) - c b) :=
      ih (fun k hk => he k (hk.trans (Nat.lt_succ_self j)))
        (fun k hk => heq k (hk.trans (Nat.le_succ j)))
        (fun k hk => hB k (hk.trans (Nat.lt_succ_self j))) y
    have hstep := rowGaussianStep_input_abs_sub_le R a b (U j) (F (e j)) (hUL j) (hFL _)
      x mass (hw j) _ hprev
    change |finiteStateGaussianStep mass (rowGaussianInput R a b) (U j) x - F (e (j + 1)) x| ≤
      K * B * (c (q 0) - c a)
    calc
      _ ≤ |finiteStateGaussianStep mass (rowGaussianInput R a b) (U j) x - G x| +
        |G x - F (e (j + 1)) x| := abs_sub_le _ _ _
      _ ≤ K * B * (c (q 0) - c b) + K * B * δ := add_le_add hstep hlast
      _ = _ := by dsimp only [δ]; ring

theorem markedGridPotential_refinement_abs_sub_le {m : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m)
    (q Q : ℕ → Level) (hq : Antitone q) (hQ : Antitone Q)
    (j : ℕ) (e : ℕ → ℕ) (he₀ : e 0 = 0)
    (he : ∀ k < j, e k ≤ e (k + 1)) (heq : ∀ k ≤ j, Q (e k) = q k)
    (B : ℝ) (hB : ∀ k < j, rowClockIncrement R (q (k + 1)) (q k) ≤ B)
    (x : Fin m → ℝ) :
    |markedGridPotential R g q j x - markedGridPotential R g Q (e j) x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * B * (Paper.parisiCDF R.μ (q 0) - Paper.parisiCDF R.μ (q j)) := by
  rw [markedGridPotential_eq_finiteStateGaussianTerminalCascade,
    markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  exact finiteStatePotential_refinement_abs_sub_le R hc (rowEnergy R g 0)
    q Q hq hQ j e he₀ he heq B hB (rowGaussianEnergy m (WithLp.toLp 2 x))

end SKUpper.Marked
end

section
namespace SKUpper.Marked

open QuantitativePaper

private def sortedGrid (S : Finset Levelᵒᵈ) (hS : 0 < S.card) (j : ℕ) : Level :=
  OrderDual.ofDual (S.orderEmbOfFin rfl
    ⟨min j (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩)

private theorem sortedGrid_antitone (S : Finset Levelᵒᵈ) (hS : 0 < S.card) :
    Antitone (sortedGrid S hS) := by
  intro i j hij
  change S.orderEmbOfFin rfl ⟨min i (S.card - 1), _⟩ ≤
    S.orderEmbOfFin rfl ⟨min j (S.card - 1), _⟩
  exact (S.orderEmbOfFin rfl).monotone (min_le_min_right _ hij)

private theorem sortedGrid_inj (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    {i j : ℕ} (hi : i ≤ S.card - 1) (hj : j ≤ S.card - 1)
    (h : sortedGrid S hS i = sortedGrid S hS j) :
    i = j := by
  change S.orderEmbOfFin rfl ⟨min i (S.card - 1), _⟩ =
    S.orderEmbOfFin rfl ⟨min j (S.card - 1), _⟩ at h
  have hh := congrArg Fin.val ((S.orderEmbOfFin rfl).injective h)
  simpa only [min_eq_left hi, min_eq_left hj] using hh

private theorem sortedGrid_zero (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    (h₁ : OrderDual.toDual (1 : Level) ∈ S) :
    sortedGrid S hS 0 = 1 := by
  unfold sortedGrid
  simp only [Nat.zero_min]
  rw [Finset.orderEmbOfFin_zero rfl hS]
  exact le_antisymm (OrderDual.ofDual (S.min' (Finset.card_pos.mp hS))).property.2
    (S.min'_le _ h₁)

private theorem sortedGrid_last (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    (u : Level) (hu : OrderDual.toDual u ∈ S)
    (hmin : ∀ v ∈ S, u ≤ OrderDual.ofDual v) :
    sortedGrid S hS (S.card - 1) = u := by
  unfold sortedGrid
  simp only [min_self]
  rw [Finset.orderEmbOfFin_last rfl hS]
  exact le_antisymm (S.le_max' _ hu) (hmin _ (S.max'_mem (Finset.card_pos.mp hS)))

private theorem sortedGrid_reindex (S : Finset Levelᵒᵈ) (hS : 0 < S.card)
    (q : ℕ → Level) (n : ℕ) (hq : Antitone q) (u : Level)
    (hq₀ : q 0 = 1) (hqn : q n = u)
    (hmem : ∀ j ≤ n, OrderDual.toDual (q j) ∈ S) (hmin : ∀ v ∈ S, u ≤ OrderDual.ofDual v) :
    ∃ e : ℕ → ℕ, e 0 = 0 ∧ e n = S.card - 1 ∧
      (∀ j < n, e j ≤ e (j + 1)) ∧ (∀ j ≤ n, sortedGrid S hS (e j) = q j) := by
  let O := S.orderIsoOfFin rfl
  let index (j : ℕ) (hj : j ≤ n) : Fin S.card :=
    O.symm ⟨OrderDual.toDual (q j), hmem j hj⟩
  let e (j : ℕ) : ℕ := if hj : j ≤ n then (index j hj).val else S.card - 1
  have he (j : ℕ) (hj : j ≤ n) : e j = (index j hj).val := dite_eq_left hj
  have hle (j : ℕ) (hj : j ≤ n) : e j ≤ S.card - 1 := by
    rw [he j hj]
    have h := (index j hj).isLt
    omega
  have heq (j : ℕ) (hj : j ≤ n) : sortedGrid S hS (e j) = q j := by
    have hi : (⟨min (e j) (S.card - 1), (min_le_right _ _).trans_lt (by omega)⟩ :
        Fin S.card) = index j hj :=
      Fin.ext ((min_eq_left (hle j hj)).trans (he j hj))
    unfold sortedGrid
    rw [hi]
    change OrderDual.ofDual (O (index j hj)).val = q j
    exact congrArg (fun v : S => OrderDual.ofDual v.val) (O.apply_symm_apply _)
  have h1 : OrderDual.toDual (1 : Level) ∈ S := hq₀ ▸ hmem 0 (Nat.zero_le n)
  have hu : OrderDual.toDual u ∈ S := hqn ▸ hmem n le_rfl
  refine ⟨e, ?_, ?_, ?_, heq⟩
  · apply sortedGrid_inj S hS (hle _ (Nat.zero_le _)) (Nat.zero_le _)
    rw [heq _ (Nat.zero_le _), hq₀, sortedGrid_zero S hS h1]
  · apply sortedGrid_inj S hS (hle _ le_rfl) le_rfl
    rw [heq _ le_rfl, hqn, sortedGrid_last S hS u hu hmin]
  · intro j hj
    rw [he j hj.le, he (j + 1) hj]
    apply O.symm.monotone
    exact hq (Nat.le_succ j)

private theorem exists_markedGrid_common_refinement (p q : ℕ → Level) (n k : ℕ)
    (hp : Antitone p) (hq : Antitone q) (u : Level)
    (hp₀ : p 0 = 1) (hq₀ : q 0 = 1) (hpn : p n = u) (hqk : q k = u) :
    ∃ (Q : ℕ → Level) (N : ℕ) (e f : ℕ → ℕ), Antitone Q ∧
      e 0 = 0 ∧ e n = N ∧ (∀ j < n, e j ≤ e (j + 1)) ∧ (∀ j ≤ n, Q (e j) = p j) ∧
      f 0 = 0 ∧ f k = N ∧ (∀ j < k, f j ≤ f (j + 1)) ∧ (∀ j ≤ k, Q (f j) = q j) := by
  classical
  let P : Finset Levelᵒᵈ := (Finset.range (n + 1)).image (OrderDual.toDual ∘ p)
  let T : Finset Levelᵒᵈ := (Finset.range (k + 1)).image (OrderDual.toDual ∘ q)
  let S := P ∪ T
  have hP (j : ℕ) (hj : j ≤ n) : OrderDual.toDual (p j) ∈ S :=
    Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
  have hT (j : ℕ) (hj : j ≤ k) : OrderDual.toDual (q j) ∈ S :=
    Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩))
  have hS : 0 < S.card := Finset.card_pos.mpr ⟨_, hP 0 (Nat.zero_le _)⟩
  have hmin (v : Levelᵒᵈ) (hv : v ∈ S) : u ≤ OrderDual.ofDual v := by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [← hpn]
      exact hp (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      rw [← hqk]
      exact hq (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨e, he₀, hen, he, hep⟩ := sortedGrid_reindex S hS p n hp u hp₀ hpn hP hmin
  obtain ⟨f, hf₀, hfk, hf, hfq⟩ := sortedGrid_reindex S hS q k hq u hq₀ hqk hT hmin
  exact ⟨sortedGrid S hS, S.card - 1, e, f, sortedGrid_antitone S hS,
    he₀, hen, he, hep, hf₀, hfk, hf, hfq⟩

theorem markedGridPotential_compare_abs_sub_le {m : ℕ}
    (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i)) (g : Couplings m)
    (p q : ℕ → Level) (n k : ℕ) (hp : Antitone p) (hq : Antitone q) (u : Level)
    (hp₀ : p 0 = 1) (hq₀ : q 0 = 1) (hpn : p n = u) (hqk : q k = u)
    (B C : ℝ) (hB₀ : 0 ≤ B) (hC₀ : 0 ≤ C)
    (hB : ∀ j < n, rowClockIncrement R (p (j + 1)) (p j) ≤ B)
    (hC : ∀ j < k, rowClockIncrement R (q (j + 1)) (q j) ≤ C)
    (x : Fin m → ℝ) :
    |markedGridPotential R g p n x - markedGridPotential R g q k x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * (B + C) := by
  obtain ⟨Q, N, e, f, hQ, he₀, hen, he, hep, hf₀, hfk, hf, hfq⟩ :=
    exists_markedGrid_common_refinement p q n k hp hq u hp₀ hq₀ hpn hqk
  have hphase (a b : Level) : Paper.parisiCDF R.μ a - Paper.parisiCDF R.μ b ≤ 1 := by
    linarith [Paper.parisiCDF_nonneg R.μ b, Paper.parisiCDF_le_one R.μ a]
  have h₁ := markedGridPotential_refinement_abs_sub_le R hc g p Q hp hQ n e he₀ he hep B hB x
  have h₂ := markedGridPotential_refinement_abs_sub_le R hc g q Q hq hQ k f hf₀ hf hfq C hC x
  rw [hen] at h₁
  rw [hfk, abs_sub_comm] at h₂
  have h₁' : |markedGridPotential R g p n x - markedGridPotential R g Q N x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * B := by
    apply h₁.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hphase (p 0) (p n)) (mul_nonneg (sq_nonneg _) hB₀)
  have h₂' : |markedGridPotential R g Q N x - markedGridPotential R g q k x| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * C := by
    apply h₂.trans
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hphase (q 0) (q k)) (mul_nonneg (sq_nonneg _) hC₀)
  rw [mul_add]
  exact (abs_sub_le _ (markedGridPotential R g Q N x) _).trans (add_le_add h₁' h₂')

end SKUpper.Marked
end

section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

theorem gridPotential_eq_markedGridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x = markedGridPotential R g (rowGridLevel a n) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, markedGridPotential, rowGridLevel, ih]
    rfl

end SKUpper.Marked
end

section
open Set Filter
open scoped Topology BigOperators NNReal

namespace SKUpper.Marked

open QuantitativePaper

private theorem projIcc_sub_le {l r : ℝ} (hlr : l ≤ r) :
    (projIcc 0 1 zero_le_one r : ℝ) - (projIcc 0 1 zero_le_one l : ℝ) ≤ r - l := by
  have hp : (projIcc 0 1 zero_le_one l : ℝ) ≤ (projIcc 0 1 zero_le_one r : ℝ) :=
    monotone_projIcc zero_le_one hlr
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg (sub_nonneg.mpr hlr)] using
      (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 from zero_le_one)).dist_le_mul r l

private theorem rowGridLevel_antitone' (a : Level) (n : ℕ) : Antitone (rowGridLevel a n) := by
  intro j k hjk
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjk) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem rowGridLevel_zero' (a : Level) (n : ℕ) : rowGridLevel a n 0 = 1 := by
  simp [rowGridLevel]

private theorem rowGridLevel_last (a : Level) {n : ℕ} (hn : 0 < n) : rowGridLevel a n n = a := by
  unfold rowGridLevel
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne'), sub_sub_cancel]
  exact projIcc_val _ a

private theorem rowGridLevel_gap_le (a : Level) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (rowGridLevel a n j : ℝ) - (rowGridLevel a n (j + 1) : ℝ) ≤ 1 / (n : ℝ) := by
  let t (k : ℕ) := 1 - (1 - (a : ℝ)) * (k : ℝ) / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : t j - t (j + 1) = (1 - (a : ℝ)) / (n : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have ht : t (j + 1) ≤ t j := by
    apply sub_nonneg.mp
    rw [hd]
    exact div_nonneg (sub_nonneg.mpr a.property.2) hn'.le
  apply (projIcc_sub_le ht).trans
  rw [hd]
  exact div_le_div_of_nonneg_right (by linarith [a.property.1]) hn'.le

private theorem retainedEdgeGrid_gap_le (a b : Level) (hab : a ≤ b) {n : ℕ}
    (hn : 0 < n) (j : ℕ) :
    (retainedEdgeGrid a b n j : ℝ) - (retainedEdgeGrid a b n (j + 1) : ℝ) ≤
      1 / (n : ℝ) := by
  let p (k : ℕ) : ℝ := ((min k n : ℕ) : ℝ)
  let q (k : ℕ) : ℝ := ((min (k - n) n : ℕ) : ℝ)
  let t (k : ℕ) :=
    (b : ℝ) + (1 - (b : ℝ)) * (1 - p k / (n : ℝ)) -
      ((b : ℝ) - (a : ℝ)) * q k / (n : ℝ)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp₀ : 0 ≤ p (j + 1) - p j := by
    apply sub_nonneg.mpr
    dsimp only [p]
    exact_mod_cast (show min j n ≤ min (j + 1) n by omega)
  have hp₁ : p (j + 1) - p j ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    dsimp only [p]
    exact_mod_cast (show min (j + 1) n ≤ 1 + min j n by omega)
  have hq₀ : 0 ≤ q (j + 1) - q j := by
    apply sub_nonneg.mpr
    dsimp only [q]
    exact_mod_cast (show min (j - n) n ≤ min (j + 1 - n) n by omega)
  have hq₁ : q (j + 1) - q j ≤ 1 := by
    apply sub_le_iff_le_add.mpr
    dsimp only [q]
    exact_mod_cast (show min (j + 1 - n) n ≤ 1 + min (j - n) n by omega)
  have hb : 0 ≤ 1 - (b : ℝ) := sub_nonneg.mpr b.property.2
  have ha : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr hab
  have hd : t j - t (j + 1) =
      (1 - (b : ℝ)) * ((p (j + 1) - p j) / (n : ℝ)) +
        ((b : ℝ) - (a : ℝ)) * ((q (j + 1) - q j) / (n : ℝ)) := by
    dsimp only [t]
    ring
  have ht : t (j + 1) ≤ t j := by
    apply sub_nonneg.mp
    rw [hd]
    exact add_nonneg (mul_nonneg hb (div_nonneg hp₀ hn'.le))
      (mul_nonneg ha (div_nonneg hq₀ hn'.le))
  apply (projIcc_sub_le ht).trans
  calc
    _ = (1 - (b : ℝ)) * ((p (j + 1) - p j) / (n : ℝ)) +
        ((b : ℝ) - (a : ℝ)) * ((q (j + 1) - q j) / (n : ℝ)) := hd
    _ ≤ (1 - (b : ℝ)) * (1 / (n : ℝ)) + ((b : ℝ) - (a : ℝ)) * (1 / (n : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp₁ hn'.le) hb)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq₁ hn'.le) ha)
    _ = (1 - (a : ℝ)) * (1 / (n : ℝ)) := by ring
    _ ≤ _ := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show 1 - (a : ℝ) ≤ 1 by linarith [a.property.1])
          (div_nonneg zero_le_one hn'.le)

private theorem rowClockIncrement_le_of_gap {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (C : Fin m → ℝ≥0)
    (hC : ∀ i, LipschitzWith (C i) (R.clock i)) {a b : Level} (hab : a ≤ b)
    {δ : ℝ} (hδ : (b : ℝ) - (a : ℝ) ≤ δ) :
    rowClockIncrement R a b ≤ (∑ i, (C i : ℝ)) * δ := by
  unfold rowClockIncrement
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : R.clock i b - R.clock i a ≤ (C i : ℝ) * ((b : ℝ) - (a : ℝ)) := by
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    simpa only [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hc i hab)), abs_of_nonneg (sub_nonneg.mpr hab')] using
        (hC i).dist_le_mul b a
  exact hi.trans (mul_le_mul_of_nonneg_left hδ (C i).coe_nonneg)

theorem retainedDyadicPotentialLocalUniform : RetainedDyadicPotentialLocalUniformStatement := by
  intro m R hR g a b hab _ _ ε hε
  have hc (i : Fin m) : Monotone (R.clock i) := (hR.2.2.2 i).2.1
  choose C hC using (fun i => (hR.2.2.2 i).2.2)
  let n (l : ℕ) := (2 : ℕ) ^ l
  let M := ∑ i, (C i : ℝ)
  let B (l : ℕ) := M * (1 / (n l : ℝ))
  let K := ‖rowGaussianEnergy m‖ ^ 2
  let q (u : Level) (l : ℕ) := rowGridLevel u (n l)
  let p (l : ℕ) := retainedEdgeGrid a b (n l)
  have hn (l : ℕ) : 0 < n l := Nat.pow_pos (by norm_num)
  have hB₀ (l : ℕ) : 0 ≤ B l := by
    apply mul_nonneg
    · exact Finset.sum_nonneg fun i _ => (C i).coe_nonneg
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hB : Tendsto B atTop (𝓝 0) := by
    have hp : Tendsto (fun l : ℕ => (2 : ℝ) ^ l) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hp
    simpa only [B, n, Nat.cast_pow, Nat.cast_ofNat, mul_zero] using h.const_mul M
  have hKB : Tendsto (fun l => K * B l) atTop (𝓝 0) := by
    simpa only [mul_zero] using hB.const_mul K
  have hq (u : Level) (l : ℕ) : Antitone (q u l) := rowGridLevel_antitone' u (n l)
  have hq₀ (u : Level) (l : ℕ) : q u l 0 = 1 := rowGridLevel_zero' _ _
  have hqe (u : Level) (l : ℕ) : q u l (n l) = u := rowGridLevel_last u (hn l)
  have hqB (u : Level) (l j : ℕ) : rowClockIncrement R (q u l (j + 1)) (q u l j) ≤ B l :=
    rowClockIncrement_le_of_gap R hc C hC (hq u l (Nat.le_succ j))
      (rowGridLevel_gap_le u (hn l) j)
  have hp (l : ℕ) : Antitone (p l) := retainedEdgeGrid_antitone a b hab.le (n l)
  have hpB (l j : ℕ) : rowClockIncrement R (p l (j + 1)) (p l j) ≤ B l :=
    rowClockIncrement_le_of_gap R hc C hC (hp l (Nat.le_succ j))
      (retainedEdgeGrid_gap_le a b hab.le (hn l) j)
  have hlim (u : Level) (x : Fin m → ℝ) :
      Tendsto (fun l => markedGridPotential R g (q u l) (n l) x) atTop (𝓝 (rowPotential R g u x)) := by
    let f (l : ℕ) := markedGridPotential R g (q u l) (n l) x
    have hCauchy : CauchySeq f := by
      apply Metric.cauchySeq_iff.mpr
      intro η hη
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hKB.eventually (Iio_mem_nhds (half_pos hη)))
      refine ⟨N, fun l hl k hk => ?_⟩
      have cmp := markedGridPotential_compare_abs_sub_le R hc g (q u l) (q u k) (n l) (n k)
        (hq u l) (hq u k) u (hq₀ u l) (hq₀ u k) (hqe u l) (hqe u k)
        (B l) (B k) (hB₀ l) (hB₀ k) (fun j _ => hqB u l j) (fun j _ => hqB u k j) x
      change |f l - f k| ≤ K * (B l + B k) at cmp
      rw [mul_add] at cmp
      have hl' : K * B l < η / 2 := hN l hl
      have hk' : K * B k < η / 2 := hN k hk
      rw [Real.dist_eq]
      linarith
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hy' : Tendsto (fun l : ℕ => gridPotential R g u (2 ^ l) (2 ^ l) x) atTop (𝓝 y) := by
      simpa only [gridPotential_eq_markedGridPotential, f, q, n] using hy
    unfold rowPotential
    rw [hy'.limUnder_eq]
    exact hy
  filter_upwards [hKB.eventually (Iio_mem_nhds hε)] with l hl
  intro j _ x _
  let u := p l j
  have hright : Tendsto (fun k => K * (B l + B k)) atTop (𝓝 (K * B l)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hB).const_mul K
  have h := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hlim u x)).abs) hright
    (Eventually.of_forall fun k =>
      markedGridPotential_compare_abs_sub_le R hc g (p l) (q u k) j (n k)
        (hp l) (hq u k) u (retainedEdgeGrid_zero a b (n l)) (hq₀ u k) rfl (hqe u k)
        (B l) (B k) (hB₀ l) (hB₀ k) (fun i _ => hpB l i) (fun i _ => hqB u k i) x)
  exact h.trans (show K * B l < ε from hl).le

end SKUpper.Marked
end

section
open Set Filter MeasureTheory
open scoped Topology
open SpinGlass.Targets

namespace SKUpper

def affineRestartMeshNode (a : Level) (k p : ℕ) : ℝ :=
  (a : ℝ) * (min (p - 1) k : ℕ) / k +
    (1 - (a : ℝ)) * (min (p - (k + 1)) k : ℕ) / k

theorem affineRestartMeshNode_monotone (a : Level) (k : ℕ) :
    Monotone (affineRestartMeshNode a k) := by
  intro p r hpr
  unfold affineRestartMeshNode
  gcongr
  · exact a.property.1
  · exact sub_nonneg.mpr a.property.2

@[simp] theorem affineRestartMeshNode_zero (a : Level) (k : ℕ) :
    affineRestartMeshNode a k 0 = 0 := by simp [affineRestartMeshNode]

@[simp] theorem affineRestartMeshNode_one (a : Level) (k : ℕ) :
    affineRestartMeshNode a k 1 = 0 := by simp [affineRestartMeshNode]

theorem affineRestartMeshNode_top (a : Level) (k : ℕ) (hk : k ≠ 0)
    (p : ℕ) (hp : 2 * k + 1 ≤ p) : affineRestartMeshNode a k p = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [affineRestartMeshNode, min_eq_right (show k ≤ p - 1 by omega),
    min_eq_right (show k ≤ p - (k + 1) by omega), mul_div_cancel_right₀ _ hk']
  ring

theorem affineRestartMeshNode_step (a : Level) (k : ℕ) (hk : 0 < k) (p : ℕ) :
    affineRestartMeshNode a k (p + 1) - affineRestartMeshNode a k p ≤ 1 / (k : ℝ) := by
  have step (c : ℕ) : ((min (p + 1 - c) k : ℕ) : ℝ) ≤ ((min (p - c) k : ℕ) : ℝ) + 1 := by
    have h : min (p + 1 - c) k ≤ min (p - c) k + 1 := by omega
    exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₀ := mul_le_mul_of_nonneg_left (step 1) a.property.1
  have h₁ := mul_le_mul_of_nonneg_left (step (k + 1)) (sub_nonneg.mpr a.property.2)
  have hsum := add_le_add h₀ h₁
  unfold affineRestartMeshNode
  rw [← add_div, ← add_div, ← sub_div, div_le_div_iff_of_pos_right hk']
  linarith

theorem affineRestartMeshNode_tail (a : Level) (k : ℕ) (hk : 0 < k)
    (j : ℕ) (hj : j ≤ k) :
    affineRestartMeshNode a k (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have h₀ : min (2 * k + 1 - j - 1) k = k := by omega
  have h₁ : min (2 * k + 1 - j - (k + 1)) k = k - j := by omega
  have ha : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
  have hd : 0 ≤ (1 - (a : ℝ)) * (j : ℝ) / k := by positivity
  have hu : (1 - (a : ℝ)) * (j : ℝ) / k ≤ 1 - (a : ℝ) := by
    exact (div_le_iff₀ hk').2 (mul_le_mul_of_nonneg_left hj' (by linarith [a.property.2]))
  have hmem : 1 - (1 - (a : ℝ)) * (j : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [a.property.1], by linarith⟩
  have hproj := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hmem)
  rw [rowGridLevel, hproj, affineRestartMeshNode, h₀, h₁, Nat.cast_sub hj]
  field_simp
  ring

def affineRestartMeshMass (μ : Paper.ParisiMeasure) (a : Level) (k p : ℕ) : ℝ :=
  if p = 0 then 0 else Paper.parisiCDF μ (affineRestartMeshNode a k p)

theorem affineRestartMeshMass_monotone (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) :
    Monotone (affineRestartMeshMass μ a k) := by
  intro p r hpr
  by_cases hp : p = 0
  · by_cases hr : r = 0
    · simp [affineRestartMeshMass, hp, hr]
    · simpa [affineRestartMeshMass, hp, hr] using
        Paper.parisiCDF_nonneg μ (affineRestartMeshNode a k r)
  · have hr : r ≠ 0 := by omega
    simpa [affineRestartMeshMass, hp, hr] using
      Paper.parisiCDF_monotone μ (affineRestartMeshNode_monotone a k hpr)

def affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) (hk : 0 < k) :
    RSBScheme (2 * k) where
  m := affineRestartMeshMass μ a k
  m_zero := by simp [affineRestartMeshMass]
  m_top := by
    simp only [affineRestartMeshMass, show 2 * k + 1 ≠ 0 by omega, ite_false]
    rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl]
    exact Paper.parisiCDF_eq_one_of_one_le μ le_rfl
  m_mono p _ := affineRestartMeshMass_monotone μ a k (Nat.le_succ p)
  q := affineRestartMeshNode a k
  q_zero := affineRestartMeshNode_zero a k
  q_top := affineRestartMeshNode_top a k hk.ne' _ (by omega)
  q_mono p _ := affineRestartMeshNode_monotone a k (Nat.le_succ p)

theorem affineRestartScheme_tail_node (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    (affineRestartScheme μ a k hk).q (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) :=
  affineRestartMeshNode_tail a k hk j hj

theorem affineRestartScheme_tail_mass (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < k) :
    (affineRestartScheme μ a k hk).m (2 * k - j) =
      Paper.parisiCDF μ (rowGridLevel a k (j + 1)) := by
  change affineRestartMeshMass μ a k (2 * k - j) = _
  rw [affineRestartMeshMass, ite_eq_right (by omega),
    show 2 * k - j = 2 * k + 1 - (j + 1) by omega,
    affineRestartMeshNode_tail a k hk _ (by omega)]

private theorem affineRestartIndexExists (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) :
    ∃ p : ℕ, p ≤ 2 * k + 1 ∧ (x : ℝ) ≤ affineRestartMeshNode a k p :=
  ⟨2 * k + 1, le_rfl, by
    rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl]
    exact x.property.2⟩

private def affineRestartIndex (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) : ℕ :=
  Nat.find (affineRestartIndexExists a k hk x)

private theorem affineRestartIndex_spec (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) :
    affineRestartIndex a k hk x ≤ 2 * k + 1 ∧
      (x : ℝ) ≤ affineRestartMeshNode a k (affineRestartIndex a k hk x) :=
  Nat.find_spec (affineRestartIndexExists a k hk x)

private theorem affineRestartIndex_le_iff (a : Level) (k : ℕ) (hk : 0 < k)
    (x : Level) (p : ℕ) :
    affineRestartIndex a k hk x ≤ p ↔ (x : ℝ) ≤ affineRestartMeshNode a k p := by
  refine ⟨fun h => (affineRestartIndex_spec a k hk x).2.trans
    ((affineRestartMeshNode_monotone a k) h), fun h => ?_⟩
  by_cases hp : p ≤ 2 * k + 1
  · exact Nat.find_min' (affineRestartIndexExists a k hk x) ⟨hp, h⟩
  · exact (affineRestartIndex_spec a k hk x).1.trans (by omega)

private def affineRestartRound (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) : Level :=
  let q := affineRestartMeshNode a k
  ⟨q (affineRestartIndex a k hk x), by
    constructor
    · simpa [q] using (affineRestartMeshNode_monotone a k)
        (Nat.zero_le (affineRestartIndex a k hk x))
    · have h := (affineRestartMeshNode_monotone a k) (affineRestartIndex_spec a k hk x).1
      rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl] at h
      exact h⟩

private theorem measurable_affineRestartRound (a : Level) (k : ℕ) (hk : 0 < k) :
    Measurable (affineRestartRound a k hk) := by
  have hidx : Monotone (affineRestartIndex a k hk) := by
    intro x y hxy
    apply (affineRestartIndex_le_iff a k hk x _).2
    exact (show (x : ℝ) ≤ (y : ℝ) from hxy).trans (affineRestartIndex_spec a k hk y).2
  let node := fun j => projIcc 0 1 (by norm_num) (affineRestartMeshNode a k j)
  have he : affineRestartRound a k hk = node ∘ affineRestartIndex a k hk := by
    funext x
    exact (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (affineRestartRound a k hk x).property).symm
  rw [he]
  exact (measurable_of_countable node).comp hidx.measurable

private theorem affineRestartRound_eq_scheme (μ : Paper.ParisiMeasure)
    (a : Level) (k : ℕ) (hk : 0 < k) :
    μ.map (affineRestartRound a k hk) = Paper.parisiSchemeMeasure (affineRestartScheme μ a k hk) := by
  let s := affineRestartScheme μ a k hk
  apply FRSB.eq_of_parisiCDF_ae_eq
  apply Eventually.of_forall
  intro t
  by_cases ht₀ : t < 0
  · rw [FRSB.parisiCDF_eq_zero_of_lt_zero _ ht₀, FRSB.parisiCDF_eq_zero_of_lt_zero _ ht₀]
  by_cases ht₁ : 1 ≤ t
  · rw [Paper.parisiCDF_eq_one_of_one_le _ ht₁, Paper.parisiCDF_eq_one_of_one_le _ ht₁]
  obtain ⟨p, hp, hcell, _⟩ := Paper.exists_parisiFinite_right_cell s
    ⟨le_of_not_gt ht₀, lt_of_not_ge ht₁⟩
  rw [Paper.parisiCDF_scheme_cell s hp hcell]
  have hp₀ : p ≠ 0 := by
    intro he
    subst p
    have hright : t < s.q 1 := hcell.2
    change t < affineRestartMeshNode a k 1 at hright
    rw [affineRestartMeshNode_one] at hright
    exact ht₀ hright
  change Paper.parisiCDF (μ.map (affineRestartRound a k hk)) t =
    affineRestartMeshMass μ a k p
  rw [affineRestartMeshMass, ite_eq_right hp₀]
  unfold Paper.parisiCDF
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_affineRestartRound a k hk)
    (isClosed_le continuous_subtype_val continuous_const).measurableSet]
  congr 2
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  have hiff : (affineRestartRound a k hk x : ℝ) ≤ t ↔ affineRestartIndex a k hk x ≤ p := by
    change affineRestartMeshNode a k (affineRestartIndex a k hk x) ≤ t ↔ _
    refine ⟨fun h => ?_, fun h => ((affineRestartMeshNode_monotone a k) h).trans hcell.1⟩
    by_contra hnp
    have hs : p + 1 ≤ affineRestartIndex a k hk x := by omega
    exact (not_le.mpr hcell.2) (((affineRestartMeshNode_monotone a k) hs).trans h)
  exact hiff.trans (affineRestartIndex_le_iff a k hk x p)

private theorem affineRestartRound_error (a : Level) (k : ℕ) (hk : 0 < k)
    (x : Level) : |(affineRestartRound a k hk x : ℝ) - (x : ℝ)| ≤ 1 / (k : ℝ) := by
  let p := affineRestartIndex a k hk x
  have hlow := (affineRestartIndex_spec a k hk x).2
  change |affineRestartMeshNode a k p - (x : ℝ)| ≤ 1 / (k : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  cases hp : p with
  | zero =>
    rw [show affineRestartIndex a k hk x = 0 from hp, affineRestartMeshNode_zero]
    have hx := x.property.1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    linarith [show 0 ≤ 1 / (k : ℝ) from by positivity]
  | succ n =>
    have hn : ¬ affineRestartIndex a k hk x ≤ n := by
      change ¬ p ≤ n
      omega
    have hprev := lt_of_not_ge (fun hx : (x : ℝ) ≤ affineRestartMeshNode a k n =>
      hn ((affineRestartIndex_le_iff a k hk x n).2 hx))
    rw [show affineRestartIndex a k hk x = n + 1 from hp]
    exact (sub_le_sub_left hprev.le _).trans (affineRestartMeshNode_step a k hk n)

theorem tendsto_affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hk : ∀ n, 0 < K n) :
    Tendsto (fun n => Paper.parisiSchemeMeasure (affineRestartScheme μ a (K n) (hk n)))
      atTop (𝓝 μ) := by
  have hmesh : Tendsto (fun n => 1 / (K n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
  have hround (x : Level) :
      Tendsto (fun n => affineRestartRound a (K n) (hk n) x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have herror : Tendsto
        (fun n => (affineRestartRound a (K n) (hk n) x : ℝ) - (x : ℝ))
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa only [Real.norm_eq_abs] using (affineRestartRound_error a (K n) (hk n) x)) hmesh
    simpa only [sub_add_cancel, zero_add] using herror.add_const (x : ℝ)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (n : ℕ) :
      (∫ x, f x ∂(Paper.parisiSchemeMeasure (affineRestartScheme μ a (K n) (hk n)) :
        Measure Level)) =
      ∫ x, f (affineRestartRound a (K n) (hk n) x) ∂(μ : Measure Level) := by
    rw [← affineRestartRound_eq_scheme μ a (K n) (hk n), ProbabilityMeasure.toMeasure_map]
    exact integral_map_of_stronglyMeasurable (measurable_affineRestartRound a (K n) (hk n))
      f.continuous.measurable.stronglyMeasurable
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact .of_forall fun n => (f.continuous.measurable.comp
      (measurable_affineRestartRound a (K n) (hk n))).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact .of_forall fun x => f.continuous.continuousAt.tendsto.comp (hround x)

end SKUpper
end

section
open Set QuantitativeFollowup
namespace SKUpper
abbrev stableRestSize (D : Trial) := D.N - 1
abbrev stableScalarSpeed (D : Trial) := followupCavityD (stableRestSize D) D.β D.ρ

abbrev stableScalarBeta (D : Trial) := followupCavityScalarBeta (stableRestSize D) D.β D.ρ

theorem stableScalarBeta_ne (D : Trial) (hρ : D.ρ ∈ Ioc (0 : ℝ) 1) :
    stableScalarBeta D ≠ 0 :=
  (followupCavityScalarBeta_pos (stableRestSize D) D.β D.ρ D.positiveBeta hρ).ne'
end SKUpper
end

section
namespace SKUpper
def stableScalarRestartRow (D : Trial) : CascadeRow 1 where
  μ := D.profile.val
  s := D.s
  bondVar := fun _ => 0
  bondShift := fun _ => 0
  clock := fun _ q => stableScalarSpeed D * (q : ℝ)
end SKUpper
end

section
open Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup Set
open SpinGlass.Targets ColeHopfFoundation.ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace SKUpper

private theorem scalarBrownianIntegral (v : ℝ≥0) (x : ℝ)
    (A : ℝ → ℝ) (hA : Measurable A) :
    (∫ w : VectorBrownianSample 1, A (x + Paper.canonicalBrownian v (w 0))
        ∂vectorBrownianMeasure 1) =
      ∫ z, A (x + z) ∂gaussianReal 0 v := by
  let F := fun w : Paper.BrownianSample => A (x + Paper.canonicalBrownian v w)
  have hF : Measurable F :=
    hA.comp (measurable_const_add x |>.comp (Paper.measurable_canonicalBrownian v))
  let ev : VectorBrownianSample 1 → Paper.BrownianSample := fun w => w 0
  have hEv : MeasurePreserving ev (vectorBrownianMeasure 1) Paper.canonicalBrownianMeasure :=
    measurePreserving_eval (fun _ : Fin 1 => Paper.canonicalBrownianMeasure) (0 : Fin 1)
  calc
    _ = ∫ w, F w ∂(vectorBrownianMeasure 1).map ev :=
      (integral_map hEv.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ w, F w ∂Paper.canonicalBrownianMeasure := by rw [hEv.map_eq]
    _ = _ := by
      have hL : HasLaw (Paper.canonicalBrownian v) (gaussianReal 0 v) Paper.canonicalBrownianMeasure := by
        simpa only [one_mul, one_pow, Real.toNNReal_coe] using (FRSB.hasLaw_scaledBrownian 1 v)
      exact hL.integral_comp (hA.comp (measurable_const_add x)).aestronglyMeasurable

private theorem scalarBrownianColeHopf (m : ℝ) (v : ℝ≥0) (x : ℝ)
    (A : ℝ → ℝ) (hA : Measurable A) :
    (if m = 0 then ∫ w : VectorBrownianSample 1, A (x + Paper.canonicalBrownian v (w 0))
        ∂vectorBrownianMeasure 1
      else Real.log (∫ w : VectorBrownianSample 1,
        Real.exp (m * A (x + Paper.canonicalBrownian v (w 0))) ∂vectorBrownianMeasure 1) / m) =
      coleHopf m v A x := by
  by_cases hm : m = 0
  · simp only [hm, ite_true, coleHopf_zero]
    exact scalarBrownianIntegral v x A hA
  · simp only [ite_eq_right hm, coleHopf_of_ne hm, div_eq_mul_inv, one_mul]
    rw [scalarBrownianIntegral v x (fun y => Real.exp (m * A y))
      (Real.measurable_exp.comp (hA.const_mul m)), mul_comm]

private theorem stableScalarGrid_terminal (D : Trial) (a : Level) (k : ℕ)
    (x : Fin 1 → ℝ) :
    gridPotential (stableScalarRestartRow D) 0 a k 0 x =
      Real.log 2 + Real.log (Real.cosh (x 0)) := by
  have he (σ : Configuration 1) :
      rowEnergy (stableScalarRestartRow D) 0 x σ = x 0 * Paper.spinSign (σ 0) := by
    simp [rowEnergy, stableScalarRestartRow]
  have hsum : (∑ σ : Configuration 1, Real.exp (rowEnergy (stableScalarRestartRow D) 0 x σ)) =
      2 * Real.cosh (x 0) := by
    simp_rw [he]
    let e : Configuration 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hs : (∑ σ : Configuration 1, Real.exp (x 0 * Paper.spinSign (σ 0))) =
        ∑ b : Bool, Real.exp (x 0 * Paper.spinSign b) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hs, Fintype.sum_bool]
    rw [Real.cosh_eq]
    simp only [Paper.spinSign, Bool.false_eq_true, ite_false, ite_true, mul_one, mul_neg]
    ring
  rw [gridPotential, hsum, Real.log_mul (by norm_num) (Real.cosh_pos _).ne']

theorem stableScalarGridPotential_eq_scheme (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (a : Level) (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) (x : Fin 1 → ℝ) :
    gridPotential (stableScalarRestartRow D) 0 a k j x =
      Real.log 2 + Paper.parisiPotential (stableScalarBeta D)
        (Paper.parisiSchemeMeasure (affineRestartScheme D.profile.val a k hk))
        (rowGridLevel a k j, x 0) := by
  let β := stableScalarBeta D
  let s := affineRestartScheme D.profile.val a k hk
  let μ := Paper.parisiSchemeMeasure s
  have hβ : β ≠ 0 := stableScalarBeta_ne D ht
  have hspeed : stableScalarSpeed D = β ^ 2 :=
    (Real.sq_sqrt (followupCavityD_pos (stableRestSize D) D.β D.ρ D.positiveBeta ht).le).symm
  induction j generalizing x with
  | zero =>
    change gridPotential (stableScalarRestartRow D) 0 a k 0 x =
      Real.log 2 + Paper.parisiPotential β μ (rowGridLevel a k 0, x 0)
    have htop : (rowGridLevel a k 0 : ℝ) = 1 := by simp [rowGridLevel]
    rw [stableScalarGrid_terminal, htop, Paper.parisiPotential_terminal]
  | succ j ih =>
    let l := rowGridLevel a k (j + 1)
    let r := rowGridLevel a k j
    let m := Paper.parisiCDF D.profile.val l
    let v := (β ^ 2 * ((r : ℝ) - (l : ℝ))).toNNReal
    let A := fun y : ℝ => Paper.parisiPotential β μ (r, y)
    let F := fun y : ℝ => A y + Real.log 2
    have hm : Measurable A :=
      ((Paper.continuous_parisiPotential β μ).comp (continuous_const.prodMk continuous_id)).measurable
    have hAg := FRSB.parisiPotential_hasLinearGrowth β μ (r : ℝ) r.property
    have hF : Measurable F := hm.add_const _
    have hn : Paper.parisiPotential β μ (l, x 0) = coleHopf m v A (x 0) := by
      have hs := scalarPotential_scheme_node_step s β hβ (j + 1) (by omega) (x 0)
      have hl : s.q (2 * k + 1 - (j + 1)) = (l : ℝ) :=
        affineRestartScheme_tail_node D.profile.val a k hk _ hj
      have hr : s.q (2 * k + 2 - (j + 1)) = (r : ℝ) := by
        rw [show 2 * k + 2 - (j + 1) = 2 * k + 1 - j by omega]
        exact affineRestartScheme_tail_node D.profile.val a k hk _ (by omega)
      have hm' : s.m (2 * k + 1 - (j + 1)) = m := by
        rw [show 2 * k + 1 - (j + 1) = 2 * k - j by omega]
        exact affineRestartScheme_tail_mass D.profile.val a k hk _ (by omega)
      rw [hl, hr, hm'] at hs
      exact hs
    have hfield (w : VectorBrownianSample 1) :
        edgeField (stableScalarRestartRow D) l x w r 0 =
          x 0 + Paper.canonicalBrownian v (w 0) := by
      change x 0 + Paper.canonicalBrownian
        (stableScalarSpeed D * (r : ℝ) - stableScalarSpeed D * (l : ℝ)).toNNReal (w 0) = _
      rw [hspeed, ← mul_sub]
    have he (w : VectorBrownianSample 1) :
        gridPotential (stableScalarRestartRow D) 0 a k j
          (edgeField (stableScalarRestartRow D) l x w r) =
        F (x 0 + Paper.canonicalBrownian v (w 0)) := by
      rw [ih (by omega), hfield]
      exact add_comm _ _
    change (if m = 0 then
      ∫ w, gridPotential (stableScalarRestartRow D) 0 a k j
        (edgeField (stableScalarRestartRow D) l x w r) ∂vectorBrownianMeasure 1
      else Real.log (∫ w, Real.exp (m * gridPotential (stableScalarRestartRow D) 0 a k j
        (edgeField (stableScalarRestartRow D) l x w r)) ∂vectorBrownianMeasure 1) / m) =
      Real.log 2 + Paper.parisiPotential β μ (l, x 0)
    simp_rw [he]
    rw [scalarBrownianColeHopf m v _ F hF, coleHopf_add_const hAg hm, hn]
    exact add_comm _ _

end SKUpper
end

open MeasureTheory ProbabilityTheory Set Filter
open QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped BigOperators ENNReal NNReal Topology

namespace SKUpper.W.K_III_2_3_scalar_b8f4401cb671

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private def eraseField {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ := i.insertNth 0 (x ∘ i.succAbove)

private def eraseClock {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1)) :
    CascadeRow (n + 1) := { R with clock := fun j q => eraseField i (fun k => R.clock k q) j }

private def scalarRow {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1)) : CascadeRow 1 :=
  ⟨R.μ, R.s, 0, 0, fun _ => R.clock i⟩

private theorem eraseClock_admissible {n : ℕ} {R : CascadeRow (n + 1)}
    (hR : AdmissibleRow R) (i : Fin (n + 1)) : AdmissibleRow (eraseClock R i) := by
  refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
  intro j
  induction j using Fin.succAboveCases i with
  | x => simpa [eraseClock, eraseField] using
      (show (fun _ : Level => (0 : ℝ)) 0 = 0 ∧ Monotone (fun _ : Level => (0 : ℝ)) ∧
        ∃ C : ℝ≥0, LipschitzWith C (fun _ : Level => (0 : ℝ)) from
        ⟨rfl, monotone_const, 0, LipschitzWith.const' 0⟩)
  | p j => simpa [eraseClock, eraseField] using hR.2.2.2 (i.succAbove j)

private theorem scalarRow_admissible {n : ℕ} {R : CascadeRow (n + 1)}
    (hR : AdmissibleRow R) (i : Fin (n + 1)) : AdmissibleRow (scalarRow R i) :=
  ⟨hR.1, hR.2.1, fun _ => le_rfl, fun _ => hR.2.2.2 i⟩

private theorem erase_edgeField {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (a b : Level) (x : Fin (n + 1) → ℝ) (w : VectorBrownianSample (n + 1)) :
    eraseField i (edgeField R a x w b) =
      edgeField (eraseClock R i) a (eraseField i x) w b := by
  funext j
  induction j using Fin.succAboveCases i with
  | p j => simp [eraseClock, eraseField, edgeField]
  | x => simp [eraseClock, eraseField, edgeField]

private theorem erased_edgeField_insert {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (a b : Level) (x : Fin (n + 1) → ℝ) (v : Paper.BrownianSample)
    (w : VectorBrownianSample n) :
    edgeField (eraseClock R i) a (eraseField i x) (i.insertNth v w) b =
    edgeField (eraseClock R i) a (eraseField i x) (i.insertNth 0 w) b := by
  funext j
  induction j using Fin.succAboveCases i with
  | p j => simp [eraseClock, eraseField, edgeField]
  | x => simp [eraseClock, eraseField, edgeField]

private theorem scalar_edgeField {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (a b : Level) (x : Fin (n + 1) → ℝ) (w : VectorBrownianSample (n + 1)) :
    edgeField (scalarRow R i) a (fun _ => x i) (fun _ => w i) b =
      fun _ => edgeField R a x w b i := rfl

private def partition {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) : ℝ :=
  ∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)

private theorem partition_pos {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    0 < partition R g x := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem splitEnergy {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (x : Fin (n + 1) → ℝ) (b : Bool) (σ : Configuration n) :
    rowEnergy R g x (i.insertNth (α := fun _ => Bool) b σ) =
      x i * Paper.spinSign b + rowEnergy (eraseClock R i) g (eraseField i x) (i.insertNth (α := fun _ => Bool) false σ) := by
  have hb :
      (∑ e : Edge (n + 1), (Real.sqrt (R.bondVar e) * g e + R.bondShift e) *
        Paper.spinSign (i.insertNth (α := fun _ => Bool) b σ e.val.1) * Paper.spinSign (i.insertNth (α := fun _ => Bool) b σ e.val.2)) =
      ∑ e : Edge (n + 1), (Real.sqrt (R.bondVar e) * g e + R.bondShift e) *
        Paper.spinSign (i.insertNth (α := fun _ => Bool) false σ e.val.1) * Paper.spinSign (i.insertNth (α := fun _ => Bool) false σ e.val.2) := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : e.val.1 = i ∨ e.val.2 = i
    · simp [hbond e he]
    · push Not at he
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (y := i) (x := e.val.1) he.1
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq (y := i) (x := e.val.2) he.2
      simp only [← hu, ← hv, Fin.insertNth_apply_succAbove]
  rw [rowEnergy, rowEnergy, i.sum_univ_succAbove, i.sum_univ_succAbove]
  simp only [Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, eraseField, Function.comp_apply, zero_mul, zero_add]
  change x i * Paper.spinSign b + _ + _ =
    x i * Paper.spinSign b + (_ + ∑ e : Edge (n + 1), (Real.sqrt (R.bondVar e) * g e + R.bondShift e) *
        Paper.spinSign (i.insertNth (α := fun _ => Bool) false σ e.val.1) * Paper.spinSign (i.insertNth (α := fun _ => Bool) false σ e.val.2))
  rw [hb, add_assoc]

private theorem scalarEnergy {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (x : ℝ) (σ : Configuration 1) :
    rowEnergy (scalarRow R i) 0 (fun _ => x) σ = x * Paper.spinSign (σ 0) := by
  simp [scalarRow, rowEnergy]

private theorem scalarPartition {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1)) (x : ℝ) :
    partition (scalarRow R i) 0 (fun _ => x) =
      ∑ b : Bool, Real.exp (x * Paper.spinSign b) := by
  unfold partition
  simp_rw [scalarEnergy]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
  intro σ
  rfl

private theorem partition_split {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (x : Fin (n + 1) → ℝ) :
    partition R g x =
      (∑ b : Bool, Real.exp (x i * Paper.spinSign b)) *
        ∑ σ : Configuration n,
          Real.exp (rowEnergy (eraseClock R i) g (eraseField i x) (i.insertNth (α := fun _ => Bool) false σ)) := by
  classical
  unfold partition
  let e := Fin.insertNthEquiv (fun _ => Bool) i
  calc
    _ = ∑ z : Bool × Configuration n, Real.exp (rowEnergy R g x (e z)) :=
      Fintype.sum_equiv e.symm _ _ (fun σ => by simp)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [show ∀ z : Bool × Configuration n, e z = i.insertNth z.1 z.2 from fun _ => rfl,
        splitEnergy R i g hbond, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem terminal_split {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (x : Fin (n + 1) → ℝ) (q : ℕ → Level) :
    markedGridPotential R g q 0 x =
      markedGridPotential (eraseClock R i) g q 0 (eraseField i x) +
        markedGridPotential (scalarRow R i) 0 q 0 (fun _ => x i) - Real.log 2 := by
  have hother (e : Edge (n + 1)) (he : e.val.1 = i ∨ e.val.2 = i) :
      Real.sqrt ((eraseClock R i).bondVar e) * g e + (eraseClock R i).bondShift e = 0 :=
    hbond e he
  have hx : eraseField i (eraseField i x) = eraseField i x := by
    funext j
    induction j using Fin.succAboveCases i <;> simp [eraseField]
  have hclock : eraseClock (eraseClock R i) i = eraseClock R i := by
    have hc : (eraseClock (eraseClock R i) i).clock = (eraseClock R i).clock := by
      funext j r
      induction j using Fin.succAboveCases i <;> simp [eraseClock, eraseField]
    cases R
    simp only [eraseClock] at hc ⊢
    rw [hc]
  let A := ∑ σ : Configuration n,
    Real.exp (rowEnergy (eraseClock R i) g (eraseField i x) (i.insertNth (α := fun _ => Bool) false σ))
  have hA : A ≠ 0 := (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have htwo : (∑ b : Bool, Real.exp (eraseField i x i * Paper.spinSign b)) = 2 := by
    norm_num [eraseField, Fintype.sum_bool]
  change Real.log (partition R g x) = Real.log (partition (eraseClock R i) g (eraseField i x)) +
    Real.log (partition (scalarRow R i) 0 fun _ => x i) - Real.log 2
  rw [partition_split R i g hbond, partition_split (eraseClock R i) i g hother,
    hx, hclock, htwo, scalarPartition]
  rw [Real.log_mul (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)) hA,
    Real.log_mul (by norm_num) hA]
  ring

private theorem scalar_vector_integral (f : Paper.BrownianSample → ℝ) :
    (∫ w, f (w (0 : Fin 1)) ∂vectorBrownianMeasure 1) =
      ∫ w, f w ∂Paper.canonicalBrownianMeasure :=
  (measurePreserving_piUnique (fun _ : Fin 1 => Paper.canonicalBrownianMeasure)).integral_comp'
    f

private theorem integral_wiener_split {n : ℕ} (i : Fin (n + 1))
    (f : Paper.BrownianSample → ℝ) (h : VectorBrownianSample n → ℝ) :
    (∫ w, f (w i) * h (w ∘ i.succAbove) ∂vectorBrownianMeasure (n + 1)) =
      (∫ v, f v ∂Paper.canonicalBrownianMeasure) *
        (∫ w, h w ∂vectorBrownianMeasure n) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Paper.BrownianSample) i
  have he : MeasurePreserving e (vectorBrownianMeasure (n + 1))
      (Paper.canonicalBrownianMeasure.prod (vectorBrownianMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ => Paper.canonicalBrownianMeasure) i
  calc
    _ = ∫ z, f z.1 * h z.2 ∂(Paper.canonicalBrownianMeasure.prod (vectorBrownianMeasure n)) :=
      he.integral_comp' _
    _ = _ := integral_prod_mul f h

private theorem grid_split {n : ℕ} (R : CascadeRow (n + 1)) (hR : AdmissibleRow R)
    (i : Fin (n + 1)) (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (q : ℕ → Level) (hq : Antitone q) (h₀ : q 0 = 1)
    (j : ℕ) (x : Fin (n + 1) → ℝ) :
    markedGridPotential R g q j x =
      markedGridPotential (eraseClock R i) g q j (eraseField i x) +
        markedGridPotential (scalarRow R i) 0 q j (fun _ => x i) - Real.log 2 := by
  induction j generalizing x with
  | zero => exact terminal_split R i g hbond x q
  | succ j ih =>
    let B := eraseClock R i
    let S := scalarRow R i
    let a := q (j + 1)
    let b := q j
    let t := Paper.parisiCDF R.μ a
    have ht : 0 < t := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 a.property.1)
    let f := fun v : Paper.BrownianSample =>
      Real.exp (t * markedGridPotential S 0 q j (edgeField S a (fun _ => x i) (fun _ => v) b))
    let h := fun w : VectorBrownianSample n =>
      Real.exp (t * markedGridPotential B g q j
        (edgeField B a (eraseField i x) (i.insertNth 0 w) b))
    have hB : ∀ w : VectorBrownianSample (n + 1),
        Real.exp (t * markedGridPotential B g q j (edgeField B a (eraseField i x) w b)) =
          h (w ∘ i.succAbove) := by
      intro w
      have hw : i.insertNth (w i) (w ∘ i.succAbove) = w :=
        (Fin.insertNthEquiv (fun _ => Paper.BrownianSample) i).apply_symm_apply w
      conv_lhs => rw [← hw]
      rw [erased_edgeField_insert]
    have hF : ∀ w : VectorBrownianSample (n + 1),
        Real.exp (t * markedGridPotential R g q j (edgeField R a x w b)) =
          Real.exp (-t * Real.log 2) * (f (w i) * h (w ∘ i.succAbove)) := by
      intro w
      rw [ih, erase_edgeField, ← scalar_edgeField]
      rw [show t * (_ + _ - Real.log 2) =
        -t * Real.log 2 + t * markedGridPotential S 0 q j
          (edgeField S a (fun _ => x i) (fun _ => w i) b) +
        t * markedGridPotential B g q j (edgeField B a (eraseField i x) w b) by ring]
      rw [add_assoc, Real.exp_add, Real.exp_add, hB]
    have hI :
        (∫ w, Real.exp (t * markedGridPotential B g q j (edgeField B a (eraseField i x) w b))
            ∂vectorBrownianMeasure (n + 1)) =
          ∫ w, h w ∂vectorBrownianMeasure n := by
      rw [integral_congr_ae (.of_forall hB)]
      calc
        _ = ∫ w, (1 : ℝ) * h (w ∘ i.succAbove) ∂vectorBrownianMeasure (n + 1) := by
          simp only [one_mul]
        _ = _ := by
          rw [integral_wiener_split i (fun _ => 1) h, integral_const, probReal_univ, one_smul, one_mul]
    have hJ :
        (∫ w, Real.exp (t * markedGridPotential S 0 q j (edgeField S a (fun _ => x i) w b))
            ∂vectorBrownianMeasure 1) =
          ∫ v, f v ∂Paper.canonicalBrownianMeasure := by
      rw [← scalar_vector_integral f]
      congr 1
      funext w
      have hw : (fun _ : Fin 1 => w 0) = w := by
        funext k
        rw [Subsingleton.elim k 0]
      simp only [f, hw]
    have hIpos : 0 < ∫ w, h w ∂vectorBrownianMeasure n := by
      rw [← hI]
      exact integral_exp_pos
        (markedGridExponentialIntegrability _ B (eraseClock_admissible hR i) g q hq h₀ j _)
    have hJpos : 0 < ∫ v, f v ∂Paper.canonicalBrownianMeasure := by
      rw [← hJ]
      exact integral_exp_pos
        (markedGridExponentialIntegrability _ S (scalarRow_admissible hR i) 0 q hq h₀ j _)
    have hmassB : Paper.parisiCDF B.μ a = t := rfl
    have hmassS : Paper.parisiCDF S.μ a = t := rfl
    rw [markedGridPotential, markedGridPotential, markedGridPotential]
    dsimp only
    change (if t = 0 then _ else Real.log (∫ w, Real.exp
      (t * markedGridPotential R g q j (edgeField R a x w b)) ∂vectorBrownianMeasure (n+1)) / t) =
      (if t = 0 then _ else Real.log (∫ w, Real.exp
        (t * markedGridPotential B g q j (edgeField B a (eraseField i x) w b))
        ∂vectorBrownianMeasure (n+1)) / t) +
      (if t = 0 then _ else Real.log (∫ w, Real.exp
        (t * markedGridPotential S 0 q j (edgeField S a (fun _ => x i) w b))
        ∂vectorBrownianMeasure 1) / t) - Real.log 2
    simp only [ite_eq_right ht.ne', hF]
    rw [integral_const_mul, integral_wiener_split, hI, hJ,
      Real.log_mul (Real.exp_ne_zero _) (mul_ne_zero hJpos.ne' hIpos.ne'),
      Real.log_exp, Real.log_mul hJpos.ne' hIpos.ne']
    field_simp
    ring

private theorem potential_split {n : ℕ} (R : CascadeRow (n + 1)) (hR : AdmissibleRow R)
    (i : Fin (n + 1)) (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (a : Level) (x : Fin (n + 1) → ℝ) :
    rowPotential R g a x =
      rowPotential (eraseClock R i) g a (eraseField i x) +
        rowPotential (scalarRow R i) 0 a (fun _ => x i) - Real.log 2 := by
  let limit := @Marked.dyadicPotentialLimit Marked.retainedDyadicPotentialLocalUniform
  refine tendsto_nhds_unique (limit R hR g a x) ?_
  have hB := limit _ (eraseClock_admissible hR i) g a (eraseField i x)
  have hS := limit _ (scalarRow_admissible hR i) 0 a (fun _ => x i)
  refine ((hB.add hS).sub_const (Real.log 2)).congr fun l => ?_
  simp only [Marked.gridPotential_eq_markedGridPotential]
  refine (grid_split R hR i g hbond _ ?_ ?_ _ _).symm
  · exact Marked.rowGridLevel_antitone' a _
  · exact Marked.rowGridLevel_zero' a _

private theorem scalar_potential_transport (S : CascadeRow 1) (hS : AdmissibleRow S)
    (hs : S.s ∈ Ioc (0 : ℝ) (1 / 2)) (τ : Level ≃o Level) (β : ℝ) (hβ : 0 < β)
    (hclock : ∀ i r, S.clock i r = β ^ 2 * (τ r : ℝ))
    (a : Level) (x : Fin 1 → ℝ) :
    rowPotential S 0 a x = HexagonPaper.scalarClockPotential τ β S.μ a (x 0) := by
  let μ := HexagonPaper.scalarClockMeasure τ S.μ
  let D : Trial := {
    N := 1, β := β, ρ := 1, s := S.s
    positiveSize := by decide
    positiveBeta := hβ
    timeRange := ⟨zero_le_one, le_rfl⟩
    floorRange := hs
    profile := ⟨μ, HexagonPaper.scalarClockMeasure_floor τ S.μ S.s hS.2.1⟩ }
  let A := stableScalarRestartRow D
  have hd : stableScalarSpeed D = β ^ 2 := by
    simp [D, stableScalarSpeed, followupCavityD, followupCavityC, followupCavityAlpha]
  have hβD : stableScalarBeta D = β := by
    change Real.sqrt (stableScalarSpeed D) = β
    rw [hd, Real.sqrt_sq hβ.le]
  have hA (i : Fin 1) (r : Level) : A.clock i r = β ^ 2 * (r : ℝ) := by
    change stableScalarSpeed D * (r : ℝ) = _
    rw [hd]
  have hμ (r : Level) : Paper.parisiCDF A.μ (τ r) = Paper.parisiCDF S.μ r :=
    HexagonPaper.scalarClockMeasure_cdf τ S.μ r
  have hstep (u v : Level) (y : Fin 1 → ℝ) (w : VectorBrownianSample 1) :
      edgeField A (τ u) y w (τ v) = edgeField S u y w v := by
    funext i
    simp only [edgeField, hA, hclock]
  have hmesh (q : ℕ → Level) (j : ℕ) (y : Fin 1 → ℝ) :
      markedGridPotential S 0 q j y = markedGridPotential A 0 (τ ∘ q) j y := by
    induction j generalizing y with
    | zero =>
      letI : IsEmpty (Edge 1) := ⟨fun e =>
        (lt_irrefl e.val.1) ((Subsingleton.elim e.val.2 e.val.1) ▸ e.property)⟩
      have he (σ : Configuration 1) : rowEnergy S 0 y σ = rowEnergy A 0 y σ := by
        simp [rowEnergy, A, stableScalarRestartRow]
      simp [markedGridPotential, he]
    | succ j ih => simp only [markedGridPotential, Function.comp_apply, hμ, hstep, ← ih]
  let k (l : ℕ) := (2 : ℕ) ^ l
  have hk (l : ℕ) : 0 < k l := pow_pos (by decide) _
  have hkLim : Tendsto k atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  let p (l : ℕ) := rowGridLevel a (k l)
  let q (l : ℕ) := rowGridLevel (τ a) (k l)
  let f (l : ℕ) := markedGridPotential S 0 (p l) (k l) x
  let g (l : ℕ) := markedGridPotential A 0 (q l) (k l) x
  have hf : Tendsto f atTop (𝓝 (rowPotential S 0 a x)) := by
    simpa only [f, p, k, Marked.gridPotential_eq_markedGridPotential] using
      (Marked.dyadicPotentialLimit Marked.retainedDyadicPotentialLocalUniform S hS 0 a x)
  have hn (l : ℕ) :
      g l = Real.log 2 + Paper.parisiPotential β
        (Paper.parisiSchemeMeasure (affineRestartScheme μ (τ a) (k l) (hk l))) (τ a, x 0) := by
    dsimp only [g, q]
    rw [← Marked.gridPotential_eq_markedGridPotential,
      stableScalarGridPotential_eq_scheme D (by simp [D]) _ _ (hk l) _ le_rfl,
      hβD, Marked.rowGridLevel_last _ (hk l)]
  have hg : Tendsto g atTop (𝓝 (HexagonPaper.scalarClockPotential τ β S.μ a (x 0))) := by
    have hw := tendsto_affineRestartScheme μ (τ a) k hkLim hk
    have hv := FRSB.tendsto_parisiPotential_of_weak β μ _ hw (τ a : ℝ) (x 0) (τ a).property
    unfold HexagonPaper.scalarClockPotential scalarPrintedPotential
    exact (tendsto_const_nhds.add hv).congr (fun l => (hn l).symm)
  obtain ⟨L, hL⟩ := (hS.2.2.2 0).2.2
  have hmonoA (i : Fin 1) : Monotone (A.clock i) := by
    intro u v huv
    simpa only [hA] using mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ v from huv) (sq_nonneg β)
  have hcomp (l : ℕ) : |f l - g l| ≤
      ‖Marked.rowGaussianEnergy 1‖ ^ 2 * ((L : ℝ) / k l + β ^ 2 / k l) := by
    dsimp only [f, g]
    rw [hmesh]
    refine Marked.markedGridPotential_compare_abs_sub_le A hmonoA 0 _ _ _ _
      (τ.monotone.comp_antitone (Marked.rowGridLevel_antitone' a _))
      (Marked.rowGridLevel_antitone' _ _) (τ a) ?_ (Marked.rowGridLevel_zero' _ _)
      ?_ (Marked.rowGridLevel_last _ (hk l)) _ _ (by positivity) (by positivity) ?_ ?_ x
    · simp [Marked.rowGridLevel_zero', HexagonPaper.scalarClock_one]
    · simp [Marked.rowGridLevel_last _ (hk l)]
    · intro j _
      have hgap := Marked.rowGridLevel_gap_le a (hk l) j
      have hbound := hL.dist_le_mul (p l j) (p l (j + 1))
      have ho := (hS.2.2.2 0).2.1 (Marked.rowGridLevel_antitone' a (k l) (Nat.le_succ j))
      have hqj : (p l (j + 1) : ℝ) ≤ (p l j : ℝ) :=
        Marked.rowGridLevel_antitone' a (k l) (Nat.le_succ j)
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr ho), abs_of_nonneg (sub_nonneg.mpr hqj)] at hbound
      simp only [Marked.rowClockIncrement, Fin.sum_univ_one, Function.comp_apply, hA]
      rw [← hclock 0 (p l j), ← hclock 0 (p l (j + 1)), div_eq_mul_one_div]
      exact hbound.trans (mul_le_mul_of_nonneg_left hgap L.coe_nonneg)
    · intro j _
      simp only [Marked.rowClockIncrement, Fin.sum_univ_one, hA, ← mul_sub]
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (Marked.rowGridLevel_gap_le (τ a) (hk l) j) (sq_nonneg β)
  have hK : Tendsto (fun l => (k l : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hkLim
  have hB := (tendsto_const_nhds (x := (L : ℝ))).div_atTop hK
  have hC := (tendsto_const_nhds (x := β ^ 2)).div_atTop hK
  have h := le_of_tendsto_of_tendsto (hf.sub hg).abs
    ((hB.add hC).const_mul (‖Marked.rowGaussianEnergy 1‖ ^ 2))
    (.of_forall hcomp)
  have hzero : |rowPotential S 0 a x - HexagonPaper.scalarClockPotential τ β S.μ a (x 0)| = 0 :=
    le_antisymm (by simpa only [add_zero, mul_zero] using h) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

private theorem measurable_edge_density {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (g : Couplings m) (a b : Level) (x : Fin m → ℝ) :
    Measurable (rowEdgeDensity R (g,a,b,x)) := by
  have hc (i : Fin m) := (hR.2.2.2 i).2.1.measurable
  exact (measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp
    (measurable_const.prodMk measurable_id)

private theorem integrable_path_potential (hcont : RowPotentialJointContinuityStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    Integrable (fun r => rowPotential R g r (edgeField R a x w r))
      (parisiFreeMeasure R.μ R.s) := by
  have h := (hcont m R hR g).comp (continuous_id.prodMk
    (continuous_edgeField_level R (fun i => ((hR.2.2.2 i).2.2.choose_spec).continuous) a x w))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem edge_density_split (hcont : RowPotentialJointContinuityStatement)
    {n : ℕ} (R : CascadeRow (n + 1)) (hR : AdmissibleRow R) (i : Fin (n + 1))
    (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (a b : Level) (hab : a ≤ b) (x : Fin (n + 1) → ℝ) (w : VectorBrownianSample (n + 1)) :
    rowEdgeDensity R (g,a,b,x) w =
      rowEdgeDensity (scalarRow R i) (0,a,b,fun _ => x i) (fun _ => w i) *
      rowEdgeDensity (eraseClock R i) (g,a,b,eraseField i x) w := by
  rcases hab.lt_or_eq with hab | rfl
  · let B := eraseClock R i
    let S := scalarRow R i
    let ν := parisiFreeMeasure R.μ R.s
    let u := fun r => rowPotential B g r (edgeField B a (eraseField i x) w r)
    let v := fun r => rowPotential S 0 r (edgeField S a (fun _ => x i) (fun _ => w i) r)
    let l := (R.μ : Measure Level).real (Iio b)
    let c := Paper.parisiCDF R.μ a
    let J := Ioo a b
    have hJ : ν.real J = l - c := by
      have h := rowFreeMeasure_real_Ioc R hR a b hab.le
      rw [← Ioo_union_right hab, measureReal_union
        (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton b)] at h
      have hb := freeAtom_eq_cdf_sub_leftMass R hR ((show (0:Level) ≤ a from a.property.1).trans_lt hab)
      change ν.real J + ν.real {b} = _ at h
      change ν.real {b} = Paper.parisiCDF R.μ b - l at hb
      linarith
    have hsplit (r : Level) : rowPotential R g r (edgeField R a x w r) =
        u r + v r - Real.log 2 := by
      rw [potential_split R hR i g hbond, erase_edgeField, ← scalar_edgeField]
    have ha : rowPotential R g a x = u a + v a - Real.log 2 := by
      simpa only [edgeField_self] using hsplit a
    have hu : IntegrableOn u J ν :=
      (integrable_path_potential hcont B (eraseClock_admissible hR i) g a (eraseField i x) w).integrableOn
    have hv : IntegrableOn v J ν :=
      (integrable_path_potential hcont S (scalarRow_admissible hR i) 0 a (fun _ => x i)
        (fun _ => w i)).integrableOn
    have hconst : IntegrableOn (fun _ : Level => Real.log 2) J ν := (integrable_const _).integrableOn
    have hInt : (∫ r in J, rowPotential R g r (edgeField R a x w r) ∂ν) =
        (∫ r in J, u r ∂ν) + (∫ r in J, v r ∂ν) - (l - c) * Real.log 2 := by
      simp_rw [hsplit]
      rw [integral_sub (f := fun r => u r + v r) (hu.add hv) hconst, integral_add hu hv,
        setIntegral_const, smul_eq_mul, hJ]
    simp only [rowEdgeDensity, ite_eq_right hab.ne]
    change ENNReal.ofReal (Real.exp
      (l * rowPotential R g b (edgeField R a x w b) - c * rowPotential R g a x -
        ∫ r in J, rowPotential R g r (edgeField R a x w r) ∂ν)) =
      ENNReal.ofReal (Real.exp (l * v b - c * rowPotential S 0 a (fun _ => x i) - ∫ r in J, v r ∂ν)) *
      ENNReal.ofReal (Real.exp (l * u b - c * rowPotential B g a (eraseField i x) - ∫ r in J, u r ∂ν))
    have hstartB : u a = rowPotential B g a (eraseField i x) := by simp [u, edgeField_self]
    have hstartS : v a = rowPotential S 0 a (fun _ => x i) := by simp [v, edgeField_self]
    rw [hsplit, ha, hInt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← hstartB, ← hstartS]
    congr 2
    ring
  · simp [rowEdgeDensity]

private theorem freshEdge_scalar_map (hcont : RowPotentialJointContinuityStatement)
    (hk : RowKernelStatement)
    {n : ℕ} (R : CascadeRow (n + 1)) (hR : AdmissibleRow R) (i : Fin (n + 1))
    (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (a b : Level) (hab : a ≤ b) (x : Fin (n + 1) → ℝ) :
    (freshEdge R g a b x).map (fun w _ => w i) =
      freshEdge (scalarRow R i) 0 a b (fun _ => x i) := by
  let B := eraseClock R i
  let S := scalarRow R i
  let P := Paper.canonicalBrownianMeasure
  let Q := vectorBrownianMeasure n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Paper.BrownianSample) i
  let e₁ := MeasurableEquiv.piUnique (fun _ : Fin 1 => Paper.BrownianSample)
  let f : Paper.BrownianSample → ℝ≥0∞ :=
    fun v => rowEdgeDensity S (0,a,b,fun _ => x i) (e₁.symm v)
  let h : VectorBrownianSample n → ℝ≥0∞ :=
    fun w => rowEdgeDensity B (g,a,b,eraseField i x) (e.symm (0,w))
  have he : MeasurePreserving e (vectorBrownianMeasure (n + 1)) (P.prod Q) :=
    measurePreserving_piFinSuccAbove (fun _ => P) i
  have he₁ : MeasurePreserving e₁ (vectorBrownianMeasure 1) P :=
    measurePreserving_piUnique (fun _ => P)
  have hf : Measurable f :=
    (measurable_edge_density S (scalarRow_admissible hR i) 0 a b _).comp e₁.symm.measurable
  have hh : Measurable h :=
    (measurable_edge_density B (eraseClock_admissible hR i) g a b _).comp
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hB (w : VectorBrownianSample (n + 1)) :
      rowEdgeDensity B (g,a,b,eraseField i x) w = h (e w).2 := by
    have heq (r : Level) :
        edgeField B a (eraseField i x) w r = edgeField B a (eraseField i x) (e.symm (0,(e w).2)) r := by
      have hwe : e.symm (e w) = w := e.symm_apply_apply w
      conv_lhs => rw [← hwe]
      exact erased_edgeField_insert R i a r x (e w).1 (e w).2
    simp only [h, rowEdgeDensity, heq]
  have hS (w : VectorBrownianSample (n + 1)) :
      rowEdgeDensity S (0,a,b,fun _ => x i) (fun _ => w i) = f (e w).1 := rfl
  have hRmap : (freshEdge R g a b x).map e = (P.withDensity f).prod (Q.withDensity h) := by
    change ((vectorBrownianMeasure (n + 1)).withDensity
      (rowEdgeDensity R (g,a,b,x))).map e = _
    rw [show rowEdgeDensity R (g,a,b,x) = fun w => f (e w).1 * h (e w).2 from
      funext fun w => (edge_density_split hcont R hR i g hbond a b hab x w).trans
        (congrArg₂ (· * ·) (hS w) (hB w))]
    rw [FRSB.map_withDensity_pullback _ _ e.measurable (fun z => f z.1 * h z.2)
      ((hf.comp measurable_fst).mul (hh.comp measurable_snd)), he.map_eq, prod_withDensity hf hh]
  have hBmap : (freshEdge B g a b (eraseField i x)).map e = P.prod (Q.withDensity h) := by
    change ((vectorBrownianMeasure (n + 1)).withDensity
      (rowEdgeDensity B (g,a,b,eraseField i x))).map e = _
    rw [funext hB]
    rw [FRSB.map_withDensity_pullback _ _ e.measurable (fun z => h z.2) (hh.comp measurable_snd),
      he.map_eq, prod_withDensity_right hh]
  have hprobB := (hk _ B (eraseClock_admissible hR i)).2.2.2.2.1 g a b (eraseField i x) hab
  have hmass : (Q.withDensity h) univ = 1 := by
    have hm := congrArg (fun μ : Measure (Paper.BrownianSample × VectorBrownianSample n) =>
      μ univ) hBmap
    letI := hprobB
    rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ] at hm
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at hm
    exact hm.symm
  haveI : IsProbabilityMeasure (Q.withDensity h) := ⟨hmass⟩
  have hSmap : (P.withDensity f).map e₁.symm = freshEdge S 0 a b (fun _ => x i) := by
    change (P.withDensity (fun v => rowEdgeDensity S (0,a,b,fun _ => x i) (e₁.symm v))).map
      e₁.symm = _
    rw [FRSB.map_withDensity_pullback _ _ e₁.symm.measurable _
      (measurable_edge_density S (scalarRow_admissible hR i) 0 a b _), he₁.symm.map_eq]
    rfl
  have h := congrArg (fun μ : Measure (Paper.BrownianSample × VectorBrownianSample n) =>
    (μ.map Prod.fst).map e₁.symm) hRmap
  rw [Measure.map_map measurable_fst e.measurable,
    Measure.map_map e₁.symm.measurable (measurable_fst.comp e.measurable),
    Measure.map_fst_prod, hmass, one_smul, hSmap] at h
  exact h

private theorem scalar_partition_eq_cosh (x : ℝ) :
    (∑ b : Bool, Real.exp (x * Paper.spinSign b)) = 2 * Real.cosh x := by
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [Paper.spinSign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
  ring

private theorem gibbs_scalar_map {n : ℕ} (R : CascadeRow (n + 1)) (i : Fin (n + 1))
    (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (x : Fin (n + 1) → ℝ) :
    (rowGibbs R g x).map (fun σ => σ i) = scalarSpinLaw (x i) := by
  classical
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b),
    scalarSpinLaw_eq_count_withDensity]
  let T := (fun σ : Configuration (n + 1) => σ i) ⁻¹' {b}
  have hT : MeasurableSet T := measurable_pi_apply i (measurableSet_singleton b)
  let f := fun σ => ENNReal.ofReal (Real.exp (rowEnergy R g x σ) / partition R g x)
  change ((Measure.count : Measure (Configuration (n+1))).withDensity f) T = _
  rw [withDensity_apply _ hT, ← lintegral_indicator hT, lintegral_count, tsum_fintype,
    withDensity_apply _ (measurableSet_singleton b), ← lintegral_indicator (measurableSet_singleton b),
    lintegral_count, tsum_fintype, Finset.sum_eq_single b]
  · rw [Set.indicator_of_mem (Set.mem_singleton b)]
    let e := Fin.insertNthEquiv (fun _ => Bool) i
    have hsum :
        (∑ σ, T.indicator f σ) = ∑ z : Bool × Configuration n, T.indicator f (e z) :=
      Fintype.sum_equiv e.symm _ _ (fun σ => by simp)
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · have hin (σ : Configuration n) : e (b,σ) ∈ T := by simp [e, T]
      simp only [Set.indicator_of_mem (hin _)]
      have hp : ∀ σ : Configuration n, e (b,σ) = i.insertNth b σ := fun _ => rfl
      simp_rw [f, hp, splitEnergy R i g hbond, Real.exp_add]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (by positivity)
        (partition_pos R g x).le : ∀ σ : Configuration n,
        σ ∈ Finset.univ → 0 ≤ Real.exp (x i * Paper.spinSign b) *
          Real.exp (rowEnergy (eraseClock R i) g (eraseField i x) (i.insertNth false σ)) /
          partition R g x), ← Finset.sum_div, ← Finset.mul_sum, partition_split R i g hbond]
      let A := ∑ σ : Configuration n,
        Real.exp (rowEnergy (eraseClock R i) g (eraseField i x) (i.insertNth false σ))
      have hA : A ≠ 0 := (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
      change ENNReal.ofReal ((Real.exp (x i * Paper.spinSign b) * A) /
        ((∑ c : Bool, Real.exp (x i * Paper.spinSign c)) * A)) = _
      rw [mul_div_mul_right _ _ hA, scalar_partition_eq_cosh]
      simp only [scalarSpinWeight, mul_comm (x i)]
    · intro c _ hcb
      apply Finset.sum_eq_zero
      intro σ _
      apply Set.indicator_of_notMem
      simpa [e, T] using hcb
    · simp
  · intro c _ hcb
    exact Set.indicator_of_notMem (by simpa using hcb) _
  · simp

private theorem scalar_gibbs_map (S : CascadeRow 1) (x : Fin 1 → ℝ) :
    (rowGibbs S 0 x).map (fun σ => σ 0) = scalarSpinLaw (x 0) := by
  haveI : IsEmpty (Edge 1) := ⟨fun e =>
    (lt_irrefl e.val.1) ((Subsingleton.elim e.val.2 e.val.1) ▸ e.property)⟩
  exact gibbs_scalar_map S 0 0 (fun e _ => isEmptyElim e) x

private theorem absolute_spin (b : Bool) : ‖Paper.spinSign b‖ = 1 := by
  cases b <;> norm_num [Paper.spinSign, Real.norm_eq_abs]

private theorem integral_compProd_bounded {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) [IsProbabilityMeasure P] (K : Kernel A B) [IsMarkovKernel K]
    (f : A × B → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂(P ⊗ₘ K)) = ∫ x, ∫ y, f (x,y) ∂K x ∂P :=
  Measure.integral_compProd (Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC))

private theorem fork_schedule_antitone (p : Level) : Antitone (singleForkSchedule p) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases j with _ | (_ | j)
  · exact p.property.2
  · exact p.property.1
  · exact le_rfl

private abbrev armTree : FiniteTerminalGenealogy 1 := .advance .leaf

private def armSign {m : ℕ} (i : Fin m) :
    VectorBrownianSample m × Configuration m → ℝ := fun z => Paper.spinSign (z.2 i)

private theorem measurable_armSign {m : ℕ} (i : Fin m) :
    Measurable (armSign i) :=
  (measurable_of_finite Paper.spinSign).comp ((measurable_pi_apply i).comp measurable_snd)

private def armAverage {m : ℕ} (R : CascadeRow m) (i : Fin m) (p : Level) (z : RowEntrance m) : ℝ :=
  ∫ v, armSign i v ∂rowRecordKernel R (singleForkSchedule p)
    (rowScheduleKernel R (singleForkSchedule p)) armTree z

private theorem armAverage_measurable {m : ℕ} (R : CascadeRow m) (i : Fin m) (p : Level) :
    Measurable (armAverage R i p) :=
  (measurable_armSign i).stronglyMeasurable.integral_kernel.measurable

private theorem schedule_markov (hk : RowKernelStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (p : Level) (d : ℕ) :
    IsMarkovKernel (rowScheduleKernel R (singleForkSchedule p) d) :=
  rowScheduleKernel_markov R _ (fun j => (hR.2.2.2 j).2.1.measurable)
    (Marked.measurable_rowPotential R (fun j => (hR.2.2.2 j).2.1.measurable))
    (hk m R hR).2.2.2.2.1 (fork_schedule_antitone p) d

private theorem armAverage_bound (hk : RowKernelStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (i : Fin m) (p : Level) (z : RowEntrance m) :
    ‖armAverage R i p z‖ ≤ 1 := by
  letI := rowRecordKernel_markov R (singleForkSchedule p)
    (rowScheduleKernel R (singleForkSchedule p)) (schedule_markov hk R hR p) armTree
  let P := rowRecordKernel R (singleForkSchedule p) (rowScheduleKernel R (singleForkSchedule p)) armTree z
  have h (v : VectorBrownianSample m × Configuration m) : ‖armSign i v‖ ≤ 1 :=
    (absolute_spin (v.2 i)).le
  change ‖∫ v, armSign i v ∂P‖ ≤ 1
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := P) (.of_forall h))

private theorem armAverage_eq (hk : RowKernelStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (i : Fin m) (p : Level) (g : Couplings m) (x : Fin m → ℝ) :
    armAverage R i p (g,x) =
      ∫ w, (∫ b, Paper.spinSign (b i) ∂rowGibbs R g (edgeField R p x w 1)) ∂freshEdge R g p 1 x := by
  let q := singleForkSchedule p
  let e := rowScheduleKernel R q
  let c := (rowGibbsKernel R).comap (advanceRowEntrance R p 1) (measurable_advanceRowEntrance _ _ _)
  letI := schedule_markov hk R hR p 0
  letI : IsMarkovKernel c := Kernel.IsMarkovKernel.comap _ _
  letI : IsProbabilityMeasure (e 0 (g,x)) := inferInstance
  unfold armAverage armTree
  simp only [rowRecordKernel, show singleForkSchedule p (0+1) = p from rfl,
    show singleForkSchedule p 0 = 1 from rfl]
  change (∫ v, armSign i v ∂((e 0 ⊗ₖ c) (g,x))) = _
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  rw [integral_compProd_bounded _ _ _ (measurable_armSign i) 1
    (fun z => (absolute_spin (z.2 i)).le)]
  simp only [armSign, Kernel.sectR_apply, c, Kernel.comap_apply, rowGibbsKernel_apply,
    advanceRowEntrance]
  rw [rowScheduleKernel_apply R q (fun j => (hR.2.2.2 j).2.1.measurable)
    (Marked.measurable_rowPotential R fun j => (hR.2.2.2 j).2.1.measurable)]
  rfl

private def spinMeanAt (x : ℝ) : ℝ := ∫ b, Paper.spinSign b ∂scalarSpinLaw x

private theorem measurable_spinMeanAt : Measurable spinMeanAt :=
  (measurable_of_finite Paper.spinSign).stronglyMeasurable.integral_kernel
    (κ := scalarSpinMarkKernel id measurable_id) |>.measurable

private theorem armAverage_spinMean (hk : RowKernelStatement)
    {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (i : Fin m) (p : Level) (g : Couplings m)
    (hG : ∀ x, (rowGibbs R g x).map (fun σ => σ i) = scalarSpinLaw (x i))
    (x : Fin m → ℝ) :
    armAverage R i p (g,x) =
       ∫ w, spinMeanAt (edgeField R p x w 1 i) ∂freshEdge R g p 1 x := by
  rw [armAverage_eq hk R hR]
  apply integral_congr_ae
  exact .of_forall fun w => by
    let y := edgeField R p x w 1
    change (∫ σ, Paper.spinSign (σ i) ∂rowGibbs R g y) =
      ∫ b, Paper.spinSign b ∂scalarSpinLaw (y i)
    rw [← hG y]
    exact (integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_finite Paper.spinSign).aestronglyMeasurable).symm

private theorem armAverage_scalar (hcont : RowPotentialJointContinuityStatement)
    (hk : RowKernelStatement) {n : ℕ} (R : CascadeRow (n + 1)) (hR : AdmissibleRow R)
    (i : Fin (n + 1)) (p : Level) (g : Couplings (n + 1))
    (hbond : ∀ e : Edge (n + 1), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0)
    (x : Fin (n + 1) → ℝ) :
    armAverage R i p (g,x) = armAverage (scalarRow R i) 0 p (0,fun _ => x i) := by
  let S := scalarRow R i
  let π : VectorBrownianSample (n+1) → VectorBrownianSample 1 := fun w _ => w i
  have hπ : Measurable π := Measurable.of_eval fun _ => measurable_pi_apply i
  let F := fun w : VectorBrownianSample 1 => spinMeanAt (edgeField S p (fun _ => x i) w 1 0)
  have he : Measurable (fun w : VectorBrownianSample 1 => edgeField S p (fun _ => x i) w 1) :=
    (measurable_edgeField_fixed S p 1).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F := measurable_spinMeanAt.comp ((measurable_pi_apply (0 : Fin 1)).comp he)
  calc
    _ = ∫ w, spinMeanAt (edgeField R p x w 1 i) ∂freshEdge R g p 1 x :=
      armAverage_spinMean hk R hR i p g (gibbs_scalar_map R i g hbond) x
    _ = ∫ w, F w ∂(freshEdge R g p 1 x).map π :=
      (integral_map hπ.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ w, F w ∂freshEdge S 0 p 1 (fun _ => x i) :=
      congrArg (fun μ : Measure (VectorBrownianSample 1) => ∫ w, F w ∂μ)
        (freshEdge_scalar_map hcont hk R hR i g hbond p 1 p.property.2 x)
    _ = _ := (armAverage_spinMean hk S (scalarRow_admissible hR i) 0 p 0 (scalar_gibbs_map S) _).symm

private def forkSigns {m : ℕ} (i : Fin m) :
    Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m)
      singleForkTree → ℝ :=
  fun z => armSign i z.2.2.1 * armSign i z.2.2.2

private theorem raw_fork_average (hk : RowKernelStatement) {m : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (p : Level) (i : Fin m) :
    (∫ y, forkSigns i y ∂rawLaw R (singleForkSchedule p) singleForkTree) =
      ∫ g, ∫ w, armAverage R i p (g,edgeField R 0 0 w p) ^ 2 ∂freshEdge R g 0 p 0
        ∂rowRoot R := by
  let q := singleForkSchedule p
  let e := rowScheduleKernel R q
  have hg := (hk m R hR).1
  letI := hg
  have he := schedule_markov hk R hR p
  let hc := fun j => (hR.2.2.2 j).2.1.measurable
  let hU := Marked.measurable_rowPotential R hc
  let K := rowRootRecordKernel R q e singleForkTree
  letI := rowRecordKernel_markov R q e he singleForkTree
  letI : IsMarkovKernel K := Kernel.IsMarkovKernel.comap _ _
  have hm : Measurable (forkSigns i) :=
    ((measurable_armSign i).comp measurable_snd.snd.fst).mul
      ((measurable_armSign i).comp measurable_snd.snd.snd)
  have hb (z : Couplings m × _) : ‖forkSigns i z‖ ≤ 1 := by
    simpa only [forkSigns, norm_mul, armSign, absolute_spin, one_mul] using (le_rfl : (1 : ℝ) ≤ 1)
  rw [rawLaw_eq_compProd R q e he (rowScheduleKernel_apply R q hc hU)]
  rw [integral_compProd_bounded _ K _ hm 1 hb]
  congr 1
  funext g
  letI := he 1
  letI : IsProbabilityMeasure (e 1 (g,0)) := inferInstance
  let C := (rowRecordKernel R q e (.fork armTree armTree)).comap
        (advanceRowEntrance R 0 p) (measurable_advanceRowEntrance _ _ _)
  letI := rowRecordKernel_markov R q e he (.fork armTree armTree)
  letI : IsMarkovKernel C := Kernel.IsMarkovKernel.comap _ _
  simp only [K, rowRootRecordKernel, Kernel.comap_apply]
  change (∫ z, forkSigns i (g,z) ∂((e 1 ⊗ₖ C) (g,0))) = _
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  let F := fun z : VectorBrownianSample m ×
      ((VectorBrownianSample m × Configuration m) × (VectorBrownianSample m × Configuration m)) =>
    armSign i z.2.1 * armSign i z.2.2
  have hF : Measurable F :=
    ((measurable_armSign i).comp measurable_snd.fst).mul
      ((measurable_armSign i).comp measurable_snd.snd)
  have kF : ∀ z, ‖F z‖ ≤ 1 := fun z => hb (g,z)
  change (∫ z, F z ∂(e 1 (g,0) ⊗ₘ C.sectR (g,0))) = _
  rw [integral_compProd_bounded _ _ F hF 1 kF]
  rw [rowScheduleKernel_apply R q hc hU]
  change (∫ w, _ ∂freshEdge R g 0 p 0) = _
  congr 1
  funext w
  simp only [C, Kernel.sectR_apply, Kernel.comap_apply, advanceRowEntrance, rowRecordKernel,
    Kernel.prod_apply, F]
  change (∫ z, armSign i z.1 * armSign i z.2
    ∂(rowRecordKernel R q e armTree (g,edgeField R 0 0 w p)).prod
      (rowRecordKernel R q e armTree (g,edgeField R 0 0 w p))) = _
  letI := rowRecordKernel_markov R q e he armTree
  rw [integral_prod_mul, pow_two]
  rfl

private theorem raw_fork_scalar (hcont : RowPotentialJointContinuityStatement)
    (hk : RowKernelStatement) {n : ℕ} (R : CascadeRow (n+1)) (hR : AdmissibleRow R)
    (i : Fin (n+1)) (p : Level)
    (hbond : ∀ (g : Couplings (n+1)) (e : Edge (n+1)), e.val.1 = i ∨ e.val.2 = i →
      Real.sqrt (R.bondVar e) * g e + R.bondShift e = 0) :
    (∫ z, forkSigns i z ∂rawLaw R (singleForkSchedule p) singleForkTree) =
      ∫ w, armAverage (scalarRow R i) 0 p (0,edgeField (scalarRow R i) 0 0 w p) ^ 2
        ∂freshEdge (scalarRow R i) 0 0 p 0 := by
  let S := scalarRow R i
  let F := fun w : VectorBrownianSample 1 => armAverage S 0 p (0,edgeField S 0 0 w p) ^ 2
  have hF : Measurable F := ((armAverage_measurable S 0 p).comp
    (measurable_const.prodMk ((measurable_edgeField_fixed S 0 p).comp
      (measurable_const.prodMk measurable_id)))).pow_const _
  let X : ℝ := ∫ w, F w ∂freshEdge S 0 0 p 0
  have h (g : Couplings (n+1)) :
      (∫ w, armAverage R i p (g,edgeField R 0 0 w p) ^ 2 ∂freshEdge R g 0 p 0) = X := by
    rw [show X = ∫ w, F w ∂freshEdge (scalarRow R i) 0 0 p (fun _ => (0 : Fin (n+1) → ℝ) i) from rfl,
      ← freshEdge_scalar_map hcont hk R hR i g (hbond g) 0 p p.property.1 0,
      integral_map (by fun_prop : Measurable (fun w : VectorBrownianSample (n+1) =>
        fun _ : Fin 1 => w i)).aemeasurable hF.aestronglyMeasurable]
    congr 1
    funext w
    rw [armAverage_scalar hcont hk R hR i p g (hbond g)]
    rfl
  letI := (hk _ R hR).1
  change _ = X
  rw [raw_fork_average hk R hR, integral_congr_ae (.of_forall h), integral_const, probReal_univ, one_smul]

private theorem clock_of_geometry (D : Trial) (h : VarianceClockGeometry D) :
    0 < scalarSpeed D ∧ ∃ τ : Level ≃o Level, (∀ r, τ r = varianceMap D r) ∧
      ∀ r : Level, fieldSpeed D.β D.ρ * (r : ℝ) + incidentVariance D * extendedMean D r =
        scalarSpeed D * (τ r : ℝ) := by
  obtain ⟨_, _, hpos, ⟨e,he⟩, hmono, _, _, _, hclock, _⟩ := h
  have hsurj : Function.Surjective (varianceMap D) := by
    intro r
    obtain ⟨q,hq⟩ := e.surjective r
    exact ⟨q, (he q).symm.trans hq⟩
  let τ := hmono.orderIsoOfSurjective _ hsurj
  refine ⟨hpos, τ, fun _ => rfl, fun r => ?_⟩
  change _ = scalarSpeed D * (varianceMap D r : ℝ)
  rw [hclock, mul_div_cancel₀ _ hpos.ne']

private theorem scalar_trial_clock (hvm : VarianceMapTransportStatement) (D : Trial)
    (K : Constants D.β) (tag : TrialClass) (hD : SectionFive D K tag) :
    0 < scalarSpeed D ∧ ∃ τ : Level ≃o Level, (∀ r, τ r = varianceMap D r) ∧
      ∀ r : Level, fieldSpeed D.β D.ρ * (r : ℝ) + incidentVariance D * extendedMean D r =
        scalarSpeed D * (τ r : ℝ) := by
  cases tag with
  | ordinary =>
    have h := hvm D K .ordinary hD
    have ht := hD.2.2.2.1
    have hpos : 0 < scalarSpeed D :=
      add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos D.positiveBeta) ht) (incident_nonneg D)
    refine ⟨hpos, OrderIso.refl _, fun r => ?_, fun r => ?_⟩
    · rw [h]
      rfl
    · have hs := (clock_sum D ht h r).symm
      change _ = scalarSpeed D * (r : ℝ)
      simpa only [h, id_eq] using hs
  | hard => exact clock_of_geometry D (hvm D K .hard hD).1
  | middle => exact clock_of_geometry D (hvm D K .middle hD).1

private def probeIndex (D : Trial) : Fin ((D.N-1)+2) :=
  ⟨D.N-1, by omega⟩

private theorem zero_face (c : Fin 2) : sourceFace 0 0 c = (0 : Level) := by
  have h : sourceParameter 0 = (0 : Level) := by simp [sourceParameter]
  fin_cases c <;> simp [sourceFace, h]

private theorem probe_bond_zero (D : Trial) (g : Couplings ((D.N-1)+2))
    (e : Edge ((D.N-1)+2)) (h : e.val.1 = probeIndex D ∨ e.val.2 = probeIndex D) :
    Real.sqrt ((twoProbeRow D (sourceFace 0 0)).bondVar e) * g e +
      (twoProbeRow D (sourceFace 0 0)).bondShift e = 0 := by
  have h₁ : ¬ e.val.2.val < D.N - 1 := by
    have he := e.property
    rcases h with hl | hr
    · have hl' := congrArg Fin.val hl
      change e.val.1.val = D.N-1 at hl'
      change e.val.1.val < e.val.2.val at he
      omega
    · have hr' := congrArg Fin.val hr
      change e.val.2.val = D.N-1 at hr'
      omega
  simp [twoProbeRow, h₁, zero_face]

private theorem zero_lt_top : (0 : Level) < 1 := by
  change (0 : ℝ) < 1
  norm_num

private def liftScalarPath (X : C(Level, ℝ)) : RetainedRowPath 1 :=
  ⟨fun r _ => X r, continuous_pi (fun _ => X.continuous)⟩

private theorem measurable_liftScalarPath : Measurable liftScalarPath := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact Measurable.of_eval (fun _ => ContinuousMap.measurable_eval r)

private def scalarTrace (S : CascadeRow 1) (hS : AdmissibleRow S)
    (w : VectorBrownianSample 1) : C(Level, ℝ) :=
  ⟨fun r => observedRowPath S hS 0 1 0 w r 0,
    (continuous_apply 0).comp (observedRowPath S hS 0 1 0 w).continuous⟩

private theorem measurable_scalarTrace (S : CascadeRow 1) (hS : AdmissibleRow S) :
    Measurable (scalarTrace S hS) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  exact (measurable_pi_apply (0 : Fin 1)).comp ((ContinuousMap.measurable_eval r).comp
    (measurable_observedRowPath S hS 0 1 0))

private theorem scalarTrace_at (S : CascadeRow 1) (hS : AdmissibleRow S)
    (w : VectorBrownianSample 1) (r : Level) :
    scalarTrace S hS w r = edgeField S 0 0 w r 0 := by
  change observedSegment S 0 1 0 w r 0 = _
  simp only [observedSegment, min_eq_right (show r ≤ (1 : Level) from r.property.2),
    max_eq_right (show (0 : Level) ≤ r from r.property.1)]

private theorem scalarTrace_ref (S : CascadeRow 1) (hS : AdmissibleRow S)
    (τ : Level ≃o Level) (β : ℝ) (hβ : 0 < β)
    (hclock : ∀ i r, S.clock i r = β ^ 2 * (τ r : ℝ)) :
    (vectorBrownianMeasure 1).map (scalarTrace S hS) =
      Paper.canonicalBrownianMeasure.map (HexagonPaper.scalarClockStoppedReferencePath τ β 1) := by
  let A : C(Level, ℝ≥0) :=
    ⟨fun r => (β ^ 2 * (τ r : ℝ)).toNNReal,
      continuous_real_toNNReal.comp (continuous_const.mul (continuous_subtype_val.comp τ.continuous))⟩
  have h (w : VectorBrownianSample 1) : scalarTrace S hS w = clockBrownianPath A (w 0) := by
    ext r
    rw [scalarTrace_at]
    change (0 : Fin 1 → ℝ) 0 + Paper.canonicalBrownian
      (S.clock 0 r - S.clock 0 0).toNNReal (w 0) = Paper.canonicalBrownian (A r) (w 0)
    rw [hclock, (hS.2.2.2 0).1]
    simp [A]
  rw [funext h]
  change (vectorBrownianMeasure 1).map (clockBrownianPath A ∘ fun w => w 0) = _
  have he : (vectorBrownianMeasure 1).map (fun w => w (0 : Fin 1)) =
      Paper.canonicalBrownianMeasure :=
    (measurePreserving_eval (fun _ : Fin 1 => Paper.canonicalBrownianMeasure) (0 : Fin 1)).map_eq
  rw [← Measure.map_map (measurable_clockBrownianPath _) (measurable_pi_apply (0 : Fin 1)),
    he, clockBrownianPath_rescaling_law β hβ.ne' A]
  congr 1
  funext w
  ext r
  rw [HexagonPaper.scalarClockStoppedReferencePath_apply,
    min_eq_left (show r ≤ (1 : Level) from r.property.2)]
  change β * Paper.canonicalBrownian (A r / (β ^ 2).toNNReal) w = _
  have hA : A r / (β ^ 2).toNNReal = (τ r : ℝ).toNNReal := by
    change (β ^ 2 * (τ r : ℝ)).toNNReal / (β ^ 2).toNNReal = _
    rw [Real.toNNReal_mul (sq_nonneg β), mul_comm, mul_div_cancel_right₀ _
      (Real.toNNReal_pos.mpr (sq_pos_of_pos hβ)).ne']
  rw [hA]
  rfl

private theorem scalar_joint_density (S : CascadeRow 1) (hS : AdmissibleRow S)
    (τ : Level ≃o Level) (β : ℝ)
    (hU : ∀ r x, rowPotential S 0 r x = HexagonPaper.scalarClockPotential τ β S.μ r (x 0))
    (X : C(Level, ℝ)) (hX : X 0 = 0) (b : Bool) :
    retainedPathDensity S 0 0 1 (liftScalarPath X) *
      ENNReal.ofReal (scalarSpinWeight (X 1) b) =
        HexagonPaper.scalarClockJointPathDensity τ β S.μ S.s (X,b) := by
  let ν := parisiFreeMeasure S.μ S.s
  let F := fun r : Level => HexagonPaper.scalarClockPotential τ β S.μ r (X r)
  have hF : Continuous F :=
    (HexagonPaper.continuous_scalarClockPotential τ β S.μ).comp (continuous_id.prodMk X.continuous)
  have hi : Integrable F ν := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbot : ν.real {(0 : Level)} = Paper.parisiCDF S.μ 0 - S.s := by
    have he : ({(0 : Level)} : Set Level) = {r : Level | (r : ℝ) ≤ 0} := by
      ext r
      exact ⟨fun h => by simp [Set.mem_singleton_iff.mp h], fun h =>
        Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm h r.property.1))⟩
    change (ν {(0 : Level)}).toReal = _
    rw [he, parisiFreeMeasure_cdf S.μ S.s 0 ⟨hS.1.1.le,hS.1.2.le⟩ hS.2.1
      (by simp), ENNReal.toReal_ofReal (sub_nonneg.mpr (scalarFloor_cdf_lower hS.2.1 le_rfl))]
  have htop := freeAtom_eq_cdf_sub_leftMass S hS zero_lt_top
  rw [Paper.parisiCDF_eq_one_of_one_le _ (by norm_num : (1 : ℝ) ≤ (1 : Level))] at htop
  have hdecomp : Ioc (0 : Level) 1 ∪ {0} = univ := by
    ext r
    have hr := r.property.2
    rcases eq_or_lt_of_le r.property.1 with he | he
    · have h0 : r = 0 := Subtype.ext he.symm
      simp [h0]
    · exact iff_of_true (Or.inl ⟨he, hr⟩) (mem_univ _)
  have hsplit : (∫ r, F r ∂ν) =
      (∫ r in Ioo (0 : Level) 1, F r ∂ν) +
        ν.real {(1 : Level)} * F 1 + ν.real {(0 : Level)} * F 0 := by
    rw [← setIntegral_univ, ← hdecomp,
      setIntegral_union (disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton _) hi.integrableOn hi.integrableOn,
      ← Ioo_union_right zero_lt_top,
      setIntegral_union (disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton _) hi.integrableOn hi.integrableOn, integral_singleton, integral_singleton, smul_eq_mul,
      smul_eq_mul]
  have hterminal : F 1 = Real.log (2 * Real.cosh (X 1)) := by
    unfold F HexagonPaper.scalarClockPotential scalarPrintedPotential
    rw [HexagonPaper.scalarClock_one, show ((1 : Level) : ℝ) = 1 by rfl, Paper.parisiPotential_terminal,
      Real.log_mul (by norm_num) (Real.cosh_pos _).ne']
  simp only [retainedPathDensity, retainedPathLogDensity, ite_eq_right zero_lt_top.ne,
    hU, HexagonPaper.scalarClockJointPathDensity]
  change ENNReal.ofReal (Real.exp ((S.μ : Measure Level).real (Iio (1 : Level)) * F 1 -
      Paper.parisiCDF S.μ 0 * F 0 - ∫ r in Ioo (0 : Level) 1, F r ∂ν)) *
      ENNReal.ofReal (scalarSpinWeight (X 1) b) =
    ENNReal.ofReal (Real.exp (Paper.spinSign b * X 1 -
      S.s * HexagonPaper.scalarClockPotential τ β S.μ 0 0 - ∫ r, F r ∂ν))
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hsplit, hbot]
  change ν.real {(1 : Level)} = _ at htop
  rw [htop, ← show F 0 = HexagonPaper.scalarClockPotential τ β S.μ 0 0 by simp only [F,hX]]
  have hw : scalarSpinWeight (X 1) b = Real.exp (Paper.spinSign b * X 1 - F 1) := by
    rw [scalarSpinWeight, hterminal, Real.exp_sub, Real.exp_log (by positivity)]
  rw [hw, ← Real.exp_add]
  congr 2
  ring

private theorem scalar_full_joint (S : CascadeRow 1) (hS : AdmissibleRow S)
    (τ : Level ≃o Level) (β : ℝ) (hβ : 0 < β)
    (hU : ∀ r x, rowPotential S 0 r x = HexagonPaper.scalarClockPotential τ β S.μ r (x 0))
    (hclock : ∀ i r, S.clock i r = β ^ 2 * (τ r : ℝ)) :
    ((freshEdge S 0 0 1 0).map (scalarTrace S hS)) ⊗ₘ HexagonPaper.scalarFullPathSpinKernel =
    (scalarMarkedSpinLaw β hβ.ne' (HexagonPaper.scalarClockMeasure τ S.μ)).map
      (fun z => (HexagonPaper.scalarClockStoppedStatePath τ β S.μ 1 z.1,z.2)) := by
  let X := scalarTrace S hS
  let P := (vectorBrownianMeasure 1).map X
  let C := (Measure.count : Measure Bool)
  let d := retainedPathDensity S 0 0 1 ∘ liftScalarPath
  have hd : Measurable d := (measurable_retainedPathDensity S 0 0 1
    (Marked.measurable_rowPotential S (fun i => (hS.2.2.2 i).2.1.measurable))).comp measurable_liftScalarPath
  have hLift (w : VectorBrownianSample 1) : liftScalarPath (X w) = observedRowPath S hS 0 1 0 w := by
    ext r i
    rw [Subsingleton.elim i 0]
    rfl
  have hpath : (freshEdge S 0 0 1 0).map X = P.withDensity d := by
    rw [freshEdge_eq_retainedPathDensity S hS 0 0 1 0 zero_lt_top.le]
    simp_rw [← hLift]
    exact FRSB.map_withDensity_pullback _ _ (measurable_scalarTrace S hS) d hd
  have hm : Measurable (fun X : C(Level,ℝ) => X 1) := ContinuousMap.measurable_eval (1 : Level)
  let K := HexagonPaper.scalarFullPathSpinKernel
  have hk : K = (Kernel.const (C(Level, ℝ)) C).withDensity
      (fun X b => ENNReal.ofReal (scalarSpinWeight (X 1) b)) :=
    scalarSpinMarkKernel_eq_withDensity _ _
  haveI : IsSFiniteKernel ((Kernel.const (C(Level, ℝ)) C).withDensity
      (fun X b => ENNReal.ofReal (scalarSpinWeight (X 1) b))) := hk ▸ inferInstanceAs (IsSFiniteKernel K)
  change ((freshEdge S 0 0 1 0).map X) ⊗ₘ K = _
  rw [hpath, hk, Measure.withDensity_compProd_withDensity hd
    (measurable_scalarSpinMarkWeight (fun X : C(Level,ℝ) => X 1) hm), Measure.compProd_const]
  have hzero : ∀ᵐ z ∂(P.prod C), z.1 0 = 0 := by
    rw [show P.prod C = ((vectorBrownianMeasure 1).prod C).map (Prod.map X id) by
      rw [← Measure.map_prod_map _ _ (measurable_scalarTrace S hS) measurable_id, Measure.map_id]]
    have hmX : Measurable (Prod.map X (id : Bool → Bool)) :=
      (measurable_scalarTrace S hS).prodMap measurable_id
    have hmZero : MeasurableSet {z : C(Level,ℝ) × Bool | z.1 0 = 0} :=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst) measurable_const
    apply (ae_map_iff hmX.aemeasurable hmZero).2
    exact .of_forall fun z => by
      change scalarTrace S hS z.1 0 = 0
      rw [scalarTrace_at, edgeField_self]
      rfl
  have hD : (fun z : C(Level,ℝ) × Bool => d z.1 * ENNReal.ofReal (scalarSpinWeight (z.1 1) z.2))
      =ᵐ[P.prod C] HexagonPaper.scalarClockJointPathDensity τ β S.μ S.s :=
    hzero.mono (fun z hz => scalar_joint_density S hS τ β hU z.1 hz z.2)
  rw [withDensity_congr_ae hD]
  rw [HexagonPaper.scalarClockMarkedSpinLaw_likelihood_path τ β hβ.ne' S.μ S.s
    ⟨hS.1.1.le,hS.1.2.le⟩ hS.2.1]
  have hRef := scalarTrace_ref S hS τ β hβ hclock
  change ((P.prod C).withDensity _) = _
  rw [show P = Paper.canonicalBrownianMeasure.map (HexagonPaper.scalarClockStoppedReferencePath τ β 1) from hRef]
  congr 1
  conv_lhs => rhs; rw [← Measure.map_id (μ := C)]
  exact Measure.map_prod_map _ _ (HexagonPaper.measurable_scalarClockStoppedReferencePath τ β 1) measurable_id

private theorem map_compProd_bind {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : Measure A) [SFinite P] (K : Kernel A B) [IsSFiniteKernel K]
    (F : A × B → C) (hF : Measurable F) :
    (P ⊗ₘ K).map F = P.bind (fun a => (K a).map (fun b => F (a,b))) := by
  let L := (Kernel.id ×ₖ K).map F
  have hL (a : A) : L a = (K a).map (fun b => F (a,b)) := by
    ext s hs
    rw [show L = (Kernel.id ×ₖ K).map F from rfl, Kernel.map_apply _ hF,
      Measure.map_apply hF hs, Kernel.id_prod_apply' K a (hF hs)]
    exact (Measure.map_apply (μ := K a)
      (show Measurable (fun b : B => F (a,b)) from hF.comp measurable_prodMk_left) hs).symm
  have hMa : Measurable (fun a => (K a).map (fun b => F (a,b))) := by
    rw [← funext hL]
    exact L.measurable
  ext s hs
  rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.bind_apply hs hMa.aemeasurable]
  refine lintegral_congr fun a => ?_
  exact (Measure.map_apply (μ := K a)
    (show Measurable (fun b : B => F (a,b)) from hF.comp measurable_prodMk_left) hs).symm

private def terminalAverage (B : Bool → ℝ) (x : ℝ) : ℝ :=
  ∫ b, B b ∂scalarSpinLaw x

private theorem measurable_terminalAverage (B : Bool → ℝ) : Measurable (terminalAverage B) :=
  (measurable_of_finite B).stronglyMeasurable.integral_kernel
    (κ := scalarSpinMarkKernel id measurable_id) |>.measurable

private theorem terminalAverage_bound (B : Bool → ℝ) (hB : ∀ b, ‖B b‖ ≤ 1) (x : ℝ) :
    ‖terminalAverage B x‖ ≤ 1 := by
  simpa only [terminalAverage, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := scalarSpinLaw x) (.of_forall hB))

private theorem scalar_state_at (τ : Level ≃o Level) (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) (w : Paper.BrownianSample) (p : Level) :
    HexagonPaper.scalarClockStoppedStatePath τ β μ 1 w p =
      parisiPhysicalSplitState β 0 (HexagonPaper.scalarClockMeasure τ μ) (τ p) w := by
  let ν := HexagonPaper.scalarClockMeasure τ μ
  change FRSB.optimalStateReal β ν w (min (τ p : ℝ) ((τ (1:Level):ℝ).toNNReal : ℝ)) = _
  rw [HexagonPaper.scalarClock_one, show ((1 : Level) : ℝ) = 1 by rfl, Real.toNNReal_one,
    NNReal.coe_one, min_eq_left (τ p).property.2,
    parisiPhysicalSplitState_eq_selected β hβ, ← FRSB.optimalState_eq_selected β hβ]
  have ht : (((τ p : ℝ).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (τ p).property.1]
    exact (τ p).property.2
  rw [FRSB.optimalState_eq_real β ν ht, Real.coe_toNNReal _ (τ p).property.1]

private theorem measurable_scalar_state_trace (τ : Level ≃o Level) (β : ℝ) (hβ : β ≠ 0)
    (μ : Paper.ParisiMeasure) : Measurable (HexagonPaper.scalarClockStoppedStatePath τ β μ 1) := by
  unfold HexagonPaper.scalarClockStoppedStatePath
  rw [HexagonPaper.scalarClock_one, show ((1 : Level) : ℝ) = 1 by rfl, Real.toNNReal_one]
  exact (HexagonPaper.measurable_scalarClockPathReindex τ).comp
    (HexagonPaper.measurable_scalarStoppedStatePath β hβ _ 1 (by norm_num))

private theorem scalar_segment_pairing (hk : RowKernelStatement) (hpath : RowPathCompositionStatement)
    (S : CascadeRow 1) (hS : AdmissibleRow S) (p : Level) (hp : p < 1)
    (H T : ℝ → ℝ) (hH : Measurable H) (hT : Measurable T)
    (kH : ∀ x, ‖H x‖ ≤ 1) (kT : ∀ x, ‖T x‖ ≤ 1) :
    (∫ w, H (edgeField S 0 0 w p 0) *
      (∫ v, T (edgeField S p (edgeField S 0 0 w p) v 1 0)
        ∂freshEdge S 0 p 1 (edgeField S 0 0 w p))
      ∂freshEdge S 0 0 p 0) =
    ∫ w, H (edgeField S 0 0 w p 0) * T (edgeField S 0 0 w 1 0) ∂freshEdge S 0 0 1 0 := by
  let W := VectorBrownianSample 1
  let Y := fun w : W => edgeField S 0 0 w p
  let Z := fun z : W × W => edgeField S p (Y z.1) z.2 1
  let V := fun z : W × W => ![Y z.1,Z z]
  let U := fun w : W => ![Y w,edgeField S 0 0 w 1]
  let F := fun x : Fin 2 → Fin 1 → ℝ => H (x 0 0) * T (x 1 0)
  have hY : Measurable Y := (measurable_edgeField_fixed S 0 p).comp
    (measurable_const.prodMk measurable_id)
  have hZ : Measurable Z := (measurable_edgeField_fixed S p 1).comp
    ((hY.comp measurable_fst).prodMk measurable_snd)
  have hV : Measurable V := by
    apply Measurable.of_eval
    intro j
    fin_cases j
    · exact hY.comp measurable_fst
    · exact hZ
  have hU : Measurable U := by
    apply Measurable.of_eval
    intro j
    fin_cases j
    · exact hY
    · exact (measurable_edgeField_fixed S 0 1).comp (measurable_const.prodMk measurable_id)
  have hF : Measurable F :=
    (hH.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))).mul
      (hT.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 1)))
  have hf (x : Fin 2 → Fin 1 → ℝ) : ‖F x‖ ≤ 1 := by
    simp only [F, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (kH _)).trans (kT _)
  have hst := hpath 1 S hS 0 0 p 1 0 p.property.1 p.property.2
  have hfull (w : W) : (fun j => observedSegment S 0 1 0 w (![p,1] j)) = U w := by
    funext j
    fin_cases j
    · simp [U,Y,observedSegment,min_eq_right hp.le]
    · simp [U,observedSegment]
  have hshort (u v : W) : (fun j => if ![p,(1:Level)] j ≤ p then
      observedSegment S 0 p 0 u (![p,1] j)
        else observedSegment S p 1 (Y u) v (![p,1] j)) = V (u,v) := by
    funext j
    fin_cases j
    · simp [V,Y,observedSegment]
    · simp [V,Z,observedSegment,not_le_of_gt hp,max_eq_right hp.le]
  have hM := hst.2 2 ![p,1]
  rw [show (fun w : W => fun j => observedSegment S 0 1 0 w (![p,1] j)) = U from funext hfull] at hM
  let P := freshEdge S 0 0 p 0
  let K := (rowStieltjesKernel S).comap (fun w : W => (0,p,1,Y w))
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hY)))
  have hK (w : W) : K w = freshEdge S 0 p 1 (Y w) := by
    dsimp only [K]
    rw [Kernel.comap_apply, rowStieltjesKernel_apply S
      (fun i => (hS.2.2.2 i).2.1.measurable)
      (Marked.measurable_rowPotential S (fun i => (hS.2.2.2 i).2.1.measurable))]
  letI : IsProbabilityMeasure P := (hk 1 S hS).2.2.2.2.1 0 0 p 0 p.property.1
  letI : IsMarkovKernel K := ⟨fun w => (hK w).symm ▸ (hk 1 S hS).2.2.2.2.1 0 p 1 (Y w) p.property.2⟩
  have hRight : (P ⊗ₘ K).map V = (freshEdge S 0 0 1 0).map U := by
    rw [map_compProd_bind P K V hV, hM]
    apply congrArg (fun k : W → Measure (Fin 2 → Fin 1 → ℝ) => P.bind k)
    funext u
    rw [hK u]
    congr 1
    funext v
    exact (hshort u v).symm
  have h := congrArg (fun μ : Measure (Fin 2 → Fin 1 → ℝ) => ∫ t, F t ∂μ) hRight
  have hFV : Measurable (fun z : W × W => F (V z)) := hF.comp hV
  rw [integral_map hV.aemeasurable hF.aestronglyMeasurable,
    integral_map hU.aemeasurable hF.aestronglyMeasurable,
    integral_compProd_bounded P K _ hFV 1 (fun z => hf (V z))] at h
  have hinner (w : W) :
      (∫ v, F (V (w,v)) ∂K w) =
        H (Y w 0) * (∫ v, T (Z (w,v) 0) ∂freshEdge S 0 p 1 (Y w)) := by
    rw [hK w, ← integral_const_mul]
    rfl
  rw [show (fun w => ∫ v, F (V (w,v)) ∂K w) = _ from funext hinner] at h
  exact h

private theorem scalar_native_pairing (hk : RowKernelStatement) (hpath : RowPathCompositionStatement)
    (S : CascadeRow 1) (hS : AdmissibleRow S) (τ : Level ≃o Level) (β : ℝ) (hβ : 0 < β)
    (hU : ∀ r x, rowPotential S 0 r x = HexagonPaper.scalarClockPotential τ β S.μ r (x 0))
    (hclock : ∀ i r, S.clock i r = β ^ 2 * (τ r : ℝ))
    (p : Level) (hp : p < 1)
    (H : ℝ → ℝ) (B : Bool → ℝ) (hH : Measurable H) (kH : ∀ x, ‖H x‖ ≤ 1)
    (kB : ∀ b, ‖B b‖ ≤ 1) :
    (∫ w, H (edgeField S 0 0 w p 0) *
      (∫ v, terminalAverage B (edgeField S p (edgeField S 0 0 w p) v 1 0)
        ∂freshEdge S 0 p 1 (edgeField S 0 0 w p)) ∂freshEdge S 0 0 p 0) =
    ∫ z, H (parisiPhysicalSplitState β 0 (HexagonPaper.scalarClockMeasure τ S.μ) (τ p) z.1) * B z.2
      ∂scalarMarkedSpinLaw β hβ.ne' (HexagonPaper.scalarClockMeasure τ S.μ) := by
  let E := freshEdge S 0 0 1 0
  let X := scalarTrace S hS
  let K := HexagonPaper.scalarFullPathSpinKernel
  let F := fun z : C(Level,ℝ) × Bool => H (z.1 p) * B z.2
  have hF : Measurable F := (hH.comp ((ContinuousMap.measurable_eval p).comp measurable_fst)).mul
    ((measurable_of_finite B).comp measurable_snd)
  have kF (z : C(Level,ℝ) × Bool) : ‖F z‖ ≤ 1 := by
    simp only [F,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (kH _)).trans (kB _)
  have hX := measurable_scalarTrace S hS
  letI : IsProbabilityMeasure E := (hk 1 S hS).2.2.2.2.1 0 0 1 0 zero_lt_top.le
  letI : IsProbabilityMeasure (E.map X) := inferInstance
  letI : IsMarkovKernel K := HexagonPaper.scalarFullPathSpinKernel_markov
  have h := congrArg (fun μ : Measure (C(Level,ℝ) × Bool) => ∫ z, F z ∂μ)
    (scalar_full_joint S hS τ β hβ hU hclock)
  have hnative : Measurable (fun z : Paper.BrownianSample × Bool =>
      (HexagonPaper.scalarClockStoppedStatePath τ β S.μ 1 z.1,z.2)) :=
    ((measurable_scalar_state_trace τ β hβ.ne' S.μ).comp measurable_fst).prodMk measurable_snd
  change (∫ z, F z ∂(E.map X ⊗ₘ K)) = _ at h
  rw [integral_compProd_bounded _ K F hF 1 kF, integral_map hnative.aemeasurable hF.aestronglyMeasurable] at h
  have hK (x : C(Level,ℝ)) : K x = scalarSpinLaw (x 1) := rfl
  simp_rw [F, integral_const_mul, hK] at h
  have htest : Measurable (fun x : C(Level,ℝ) => H (x p) * terminalAverage B (x 1)) :=
    (hH.comp (ContinuousMap.measurable_eval p)).mul
      ((measurable_terminalAverage B).comp (ContinuousMap.measurable_eval 1))
  change (∫ x, H (x p) * terminalAverage B (x 1) ∂E.map X) = _ at h
  rw [integral_map hX.aemeasurable htest.aestronglyMeasurable] at h
  simp only [scalarTrace_at, scalar_state_at τ β hβ.ne' S.μ] at h
  exact (scalar_segment_pairing hk hpath S hS p hp H (terminalAverage B) hH
    (measurable_terminalAverage B) kH (terminalAverage_bound B kB)).trans h

private theorem native_spin_pairing (β : ℝ) (hβ : β ≠ 0) (ν : Paper.ParisiMeasure)
    (q : Level) (H : ℝ → ℝ) (hH : Measurable H) (kH : ∀ x, ‖H x‖ ≤ 1) :
    let Q := scalarMarkedSpinLaw β hβ ν
    let X := fun z : Paper.BrownianSample × Bool => parisiPhysicalSplitState β 0 ν q z.1
    (∫ z, H (X z) * Paper.spinSign z.2 ∂Q) =
      ∫ z, H (X z) * Paper.parisiGradient β ν (q,X z) ∂Q := by
  intro Q X
  let F := fun z : Paper.BrownianSample × Bool => H (X z)
  let G := fun z : Paper.BrownianSample × Bool => Paper.spinSign z.2
  let M := fun z : Paper.BrownianSample × Bool => Paper.parisiGradient β ν (q,X z)
  have hle := scalarObservedPast_le β hβ ν q
  have hX : Measurable[scalarObservedPast β ν q] X := measurable_scalarObservedState β ν q
  have hF : StronglyMeasurable[scalarObservedPast β ν q] F := (hH.comp hX).stronglyMeasurable
  have hG : Measurable G := (measurable_of_finite Paper.spinSign).comp measurable_snd
  have hi : Integrable G Q :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (.of_forall fun z => (absolute_spin z.2).le)
  have hc : Q[G | scalarObservedPast β ν q] =ᵐ[Q] M :=
    (scalarMarkedSpinLaw_sign_condExp_observed β hβ ν q).trans
      (.of_forall fun z => (scalarGradient_physicalSplitState β hβ ν q z.1).symm)
  have hpull : Q[F * G | scalarObservedPast β ν q] =ᵐ[Q] F * Q[G | scalarObservedPast β ν q] :=
    condExp_stronglyMeasurable_mul_of_bound hle hF hi 1 (.of_forall fun z => kH (X z))
  change (∫ z, (F * G) z ∂Q) = ∫ z, (F * M) z ∂Q
  calc
    _ = ∫ z, Q[F * G | scalarObservedPast β ν q] z ∂Q := (integral_condExp hle).symm
    _ = _ := integral_congr_ae (hpull.trans (hc.mono fun z hz => congrArg (F z * ·) hz))

private theorem native_gradient_square (β : ℝ) (hβ : β ≠ 0) (ν : Paper.ParisiMeasure)
    (q : Level) :
    (∫ z, Paper.parisiGradient β ν (q,parisiPhysicalSplitState β 0 ν q z.1) ^ 2
      ∂scalarMarkedSpinLaw β hβ ν) = FRSB.Gamma β ν q := by
  simp_rw [scalarGradient_physicalSplitState β hβ ν q]
  exact integral_scalarMarkedSpinLaw_sample β hβ ν (fun w => FRSB.M β ν q w ^ 2)
    ((FRSB.measurable_M β ν q q.property).pow_const 2)

private theorem scalar_fork_Gamma (hk : RowKernelStatement) (hpath : RowPathCompositionStatement)
    (S : CascadeRow 1) (hS : AdmissibleRow S) (τ : Level ≃o Level) (β : ℝ) (hβ : 0 < β)
    (hU : ∀ r x, rowPotential S 0 r x = HexagonPaper.scalarClockPotential τ β S.μ r (x 0))
    (hclock : ∀ i r, S.clock i r = β ^ 2 * (τ r : ℝ)) (p : Level) (hp : p < 1) :
    (∫ w, armAverage S 0 p (0,edgeField S 0 0 w p) ^ 2 ∂freshEdge S 0 0 p 0) =
      FRSB.Gamma β (HexagonPaper.scalarClockMeasure τ S.μ) (τ p) := by
  let ν := HexagonPaper.scalarClockMeasure τ S.μ
  let Q := scalarMarkedSpinLaw β hβ.ne' ν
  let q := τ p
  let X := fun z : Paper.BrownianSample × Bool => parisiPhysicalSplitState β 0 ν q z.1
  let Y := fun w : VectorBrownianSample 1 => edgeField S 0 0 w p 0
  let P := freshEdge S 0 0 p 0
  let A := fun x : ℝ => armAverage S 0 p (0,fun _ => x)
  let M := fun x : ℝ => Paper.parisiGradient β ν (q,x)
  have hA : Measurable A := (armAverage_measurable S 0 p).comp
    (measurable_const.prodMk (Measurable.of_eval fun _ => measurable_id))
  have kA (x : ℝ) : ‖A x‖ ≤ 1 := armAverage_bound hk S hS 0 p (0,fun _ => x)
  have hM : Measurable M := (Paper.continuous_parisiGradient β ν).measurable.comp
    (measurable_const.prodMk measurable_id)
  have kM (x : ℝ) : ‖M x‖ ≤ 1 := Paper.norm_parisiGradient_le_one β ν (q,x)
  have hAvg (x : Fin 1 → ℝ) : armAverage S 0 p (0,x) = A (x 0) := by
    have he : (fun _ : Fin 1 => x 0) = x := by
      funext i
      rw [Subsingleton.elim i 0]
    simp only [A, he]
  have hTerm (x : Fin 1 → ℝ) : ∫ v, terminalAverage Paper.spinSign (edgeField S p x v 1 0)
        ∂freshEdge S 0 p 1 x = A (x 0) := by
    rw [← hAvg x, armAverage_eq hk S hS]
    congr 1
    funext v
    rw [terminalAverage, ← scalar_gibbs_map,
      integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
        (measurable_of_finite Paper.spinSign).aestronglyMeasurable]
  have h1 (H : ℝ → ℝ) (hH : Measurable H) (kH : ∀ x, ‖H x‖ ≤ 1) :
      (∫ w, H (Y w) ∂P) = ∫ z, H (X z) ∂Q := by
    have h := scalar_native_pairing hk hpath S hS τ β hβ hU hclock p hp H (fun _ => 1)
      hH kH (fun _ => by norm_num)
    have hterm (w : VectorBrownianSample 1) :
        (∫ v, terminalAverage (fun _ => 1) (edgeField S p (edgeField S 0 0 w p) v 1 0)
            ∂freshEdge S 0 p 1 (edgeField S 0 0 w p)) = 1 := by
      letI := (hk 1 S hS).2.2.2.2.1 0 p 1 (edgeField S 0 0 w p) p.property.2
      simp only [terminalAverage, integral_const, probReal_univ, one_smul]
    simpa only [hterm, mul_one] using h
  have hSpin (H : ℝ → ℝ) (hH : Measurable H) (kH : ∀ x, ‖H x‖ ≤ 1) :
      (∫ w, H (Y w) * A (Y w) ∂P) = ∫ z, H (X z) * Paper.spinSign z.2 ∂Q := by
    simpa only [hTerm] using scalar_native_pairing hk hpath S hS τ β hβ hU hclock p hp H
      Paper.spinSign hH kH (fun b => (absolute_spin b).le)
  have hpair (H : ℝ → ℝ) (hH : Measurable H) (kH : ∀ x, ‖H x‖ ≤ 1) :
      (∫ w, H (Y w) * A (Y w) ∂P) = ∫ w, H (Y w) * M (Y w) ∂P := by
    calc
      _ = ∫ z, H (X z) * Paper.spinSign z.2 ∂Q := hSpin H hH kH
      _ = ∫ z, H (X z) * M (X z) ∂Q := native_spin_pairing β hβ.ne' ν q H hH kH
      _ = _ := (h1 (fun x => H x * M x) (hH.mul hM)
        (fun x => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (kH x)).trans (kM x))).symm
  simp_rw [hAvg]
  calc
    (∫ w, A (Y w) ^ 2 ∂P) = ∫ w, A (Y w) * M (Y w) ∂P := by
      simpa only [pow_two] using hpair A hA kA
    _ = ∫ w, M (Y w) ^ 2 ∂P := by
      simpa only [mul_comm, pow_two] using hpair M hM kM
    _ = ∫ z, M (X z) ^ 2 ∂Q :=
      h1 (fun x => M x ^ 2) (hM.pow_const 2)
        (fun x => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (kM x))
    _ = _ := native_gradient_square β hβ.ne' ν q

public theorem main : VarianceMapTransportStatement → RawNormalizationStatement →
    RowPotentialJointContinuityStatement → ActiveSingleScalarEndpointStatement := by
  intro hvm _hnorm hcont D K tag hdom p hp
  let R := twoProbeRow D (sourceFace 0 0)
  let i := probeIndex D
  have hR : AdmissibleRow R :=
    (concreteClockAdmissibility_of_varianceMapTransport hvm D K tag hdom.2.1 hdom.2.2).1 _
  obtain ⟨hd, τ, hτ, hclock⟩ := scalar_trial_clock hvm D K tag hdom.2.2
  let β := Real.sqrt (scalarSpeed D)
  have hβ : 0 < β := Real.sqrt_pos.mpr hd
  let S := scalarRow R i
  have hS : AdmissibleRow S := scalarRow_admissible hR i
  have hS_clock (j : Fin 1) (r : Level) : S.clock j r = β ^ 2 * (τ r : ℝ) := by
    change R.clock i r = _
    rw [show β ^ 2 = scalarSpeed D from Real.sq_sqrt hd.le, ← hclock]
    simp [R,i,probeIndex,twoProbeRow,zero_face]
  have hS_U := fun r x => scalar_potential_transport S hS D.floorRange τ β hβ hS_clock r x
  have hlim := rowLimit_of_retainedPotentials_and_varianceMap
    Marked.retainedDyadicPotentialLocalUniform hvm
  have hedge := freshEdgeNormalization_of_retainedPotentials Marked.retainedDyadicPotentialLocalUniform hcont
  have hk := rowKernel_of_rowLimit_and_edgeNormalization hlim hedge
  have hpath := rowPathComposition_of_rowLimit hlim
  have hmark : p < 1 := hp.1.2
  have hQ : (fun r => τ r) = varianceMap D := funext hτ
  change (∫ z, forkSigns i z ∂rawLaw R (singleForkSchedule p) singleForkTree) =
    imageGamma D (varianceMap D p)
  rw [raw_fork_scalar hcont hk R hR i p (probe_bond_zero D),
    scalar_fork_Gamma hk hpath S hS τ β hβ hS_U hS_clock p hmark]
  change FRSB.Gamma β (D.profile.val.map (fun r => τ r)) (τ p) =
    FRSB.Gamma β (D.profile.val.map (varianceMap D)) (varianceMap D p)
  rw [hQ, hτ]

end SKUpper.W.K_III_2_3_scalar_b8f4401cb671
