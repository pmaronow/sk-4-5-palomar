module
public import SKUpper.MarkedAdapters.CompensatingClockScoreContinuity
public import SKUpper.MarkedAdapters.FiniteCumulativeClock
public import SKUpper.MarkedAdapters.FiniteClockEntryMesh
public import SKUpper.MarkedAdapters.FiniteClockEntryScores
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import SKUpper.Marked.ComparisonJetPair
import all SKUpper.MarkedAdapters.CompensatingClockPotentialV4
import all SKUpper.MarkedAdapters.CompensatingClockFutureScores
import all SKUpper.MarkedAdapters.FiniteCumulativeClock
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import all SKUpper.Assemblies.III.PositiveTreeComparisonV2
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open MeasureTheory Set QuantitativePaper FourPapersCommon
open scoped BigOperators Classical Topology

namespace SKUpper.Marked

open private covariance_smul from SKUpper.MarkedAdapters.FiniteCumulativeClock
open private abs_probeFutureSquare_le_one measurable_clipped_probeFutureSquare from
  SKUpper.MarkedAdapters.CompensatingClockFutureScores
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private sourceTestDomain_positiveTime extendedMean_monotone from SKUpper.Assemblies.III.PositiveTreeComparisonV2

attribute [local irreducible] rowPotential gridPotential

private theorem finiteStateClockRankOne_siteCovariance {m : ℕ} (i : Fin m) (v : ℝ) (hv : 0 ≤ v)
    (σ τ : Configuration m) :
    finiteStateSpectralCovariance (finiteStateClockRankOne i (finiteClockSiteFeature i) v) σ τ =
      v * Paper.spinSign (σ i) * Paper.spinSign (τ i) := by
  rw [finiteStateClockRankOne, covariance_smul, Real.sq_sqrt hv]
  unfold finiteStateSpectralCovariance
  rw [Finset.sum_eq_single i]
  · simp [ContinuousLinearMap.smulRight_apply, finiteClockSiteFeature, mul_assoc]
  · intro j _ hj
    simp [ContinuousLinearMap.smulRight_apply, Ne.symm hj]
  · simp

private theorem integrableOn_weighted_probeFutureSquare {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) (i : Fin m) (v : Level → ℝ) (hv : Measurable v)
    (B : ℝ) (hB : ∀ r, |v r| ≤ B) :
    IntegrableOn (fun r => v r * sourceFutureSquare R g a r x (fun σ => Paper.spinSign (σ i)))
      (Ioi a) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioi a)
  let S := fun r => sourceFutureSquare R g a r x (fun σ => Paper.spinSign (σ i))
  have hm : Measurable (fun r => v r * S (max a r)) :=
    hv.mul (measurable_clipped_probeFutureSquare R hr g i a x)
  apply Integrable.of_bound (μ := ν) ?_ B ?_
  · apply hm.aestronglyMeasurable.congr
    exact (ae_restrict_mem measurableSet_Ioi).mono fun r h => by
      change v r * S (max a r) = v r * S r
      rw [max_eq_right (show a ≤ r from h.le)]
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun r h => by
      change ‖v r * S r‖ ≤ B
      rw [Real.norm_eq_abs, abs_mul]
      simpa only [mul_one] using mul_le_mul (hB r) (abs_probeFutureSquare_le_one R hr g i a r h.le x)
        (abs_nonneg _) ((abs_nonneg (v r)).trans (hB r))

set_option maxHeartbeats 1400000 in

theorem compensatingClockFiniteEntryHeatV4 : CompensatingClockFiniteEntryHeatV4 := by
  intro D C tag hd ζ color g a x hα j
  let M := compensatingEntryMesh a
  let R := fun u => M.row (compensatingOnlyRow D ζ color u) j
  let S := fun t => R (1-t)
  let α := incidentVariance D
  let E := extendedMean D
  let i := probeSite D color
  let K := finiteClockSiteFeature i
  let H := finiteProfileField x
  let V := rowEnergy (S 0) g 0
  obtain ⟨q,n,hq,hq₀,hq₁,hqn,hqnext,hDis⟩ := retainedProfile_entryMesh M j a (Set.mem_singleton a)
  let b := fun k => Paper.parisiCDF (S 0).μ (q (k+1))
  let A := fun k => rowGaussianInput (S 0) (q (k+1)) (q k)
  let L := fun t k => rowGaussianInput (S t) (q (k+1)) (q k)
  let v := fun k => α * E (q k)
  let B := fun k => finiteStateClockRankOne i K (v k - v (k+1))
  let U := fun t => finiteStateGaussianTerminalCascade V b (L t) n H
  let F := fun u => rowPotential (R u) g a x
  have hr u : AdmissibleRow (R u) := admissible_rounded _
    (compensatingOnlyRow_admissible physicalTrialRowsV4 hd ζ color u) M j
  have hs t : AdmissibleRow (S t) := hr (1-t)
  have hb k : 0 ≤ b k := Paper.parisiCDF_nonneg _ _
  have hb0 : b 0 = 1 := by
    change Paper.parisiCDF (S 0).μ (q 1 : ℝ) = 1
    rw [hq₁]
    exact Paper.parisiCDF_eq_one_of_one_le _ le_rfl
  have hMass u k (hk : k ≤ n) : ((R u).μ : Measure Level) (Ioo (q (k+1)) (q k)) = 0 :=
    roundedProfile_zero_openCellV3 M (compensatingOnlyRow D ζ color u) j _ _ (hDis k hk)
  have hE : Monotone E := extendedMean_monotone D (sourceTestDomain_positiveTime hd)
  have hv : Antitone v := fun _ _ hh => mul_le_mul_of_nonneg_left (hE (hq hh)) hα.le
  have hK (σ : Configuration ((D.N-1)+2)) : K σ * K σ = 1 := by
    change Paper.spinSign (σ i) * Paper.spinSign (σ i) = 1
    rw [← pow_two, Paper.spinSign_sq]
  have hc (t : ℝ) (ht : t ∈ Icc 0 1) (k) (r : Level) :
      (S t).clock k r = (S 0).clock k r + if k = i then t * (α * E r) else 0 := by
    have htu : 1-t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have h := NumeratorCovariance.axis_clock_sub D ζ color htu k r
    have h1 := NumeratorCovariance.axis_clock_sub D ζ color
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) k r
    change (S t).clock k r - (twoProbeRow D ζ).clock k r = _ at h
    change (R 1).clock k r - (twoProbeRow D ζ).clock k r = _ at h1
    have h0 : S 0 = R 1 := by simp only [S, sub_zero]
    rw [h0]
    by_cases hk : k = i
    · simp only [i, α, E] at hk ⊢
      simp only [hk, ite_true] at h h1 ⊢
      linear_combination h - h1
    · have hk' : k ≠ probeSite D color := hk
      simp only [ite_eq_right hk'] at h h1
      simp only [ite_eq_right hk,add_zero]
      linarith only [h,h1]
  have hL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k σ τ,
      finiteStateSpectralCovariance (L t k) σ τ =
        finiteStateSpectralCovariance (A k) σ τ + t * finiteStateSpectralCovariance (B k) σ τ := by
    intro t ht k σ τ
    have hq' : q (k+1) ≤ q k := hq (Nat.le_succ _)
    rw [show L t k = _ from rfl, show A k = _ from rfl, show B k = _ from rfl,
      rowGaussianInput_covariance _ (fun k => ((hs t).2.2.2 k).2.1) hq',
      rowGaussianInput_covariance _ (fun k => ((hs 0).2.2.2 k).2.1) hq',
      finiteStateClockRankOne_siteCovariance _ _ (sub_nonneg.mpr (hv (Nat.le_succ k)))]
    have hterm (l : Fin ((D.N-1)+2)) :
        ((S t).clock l (q k) - (S t).clock l (q (k+1))) * Paper.spinSign (σ l) * Paper.spinSign (τ l) =
        ((S 0).clock l (q k) - (S 0).clock l (q (k+1))) * Paper.spinSign (σ l) * Paper.spinSign (τ l) +
          if l = i then t * ((v k - v (k+1)) * Paper.spinSign (σ i) * Paper.spinSign (τ i)) else 0 := by
      rw [hc t ht l (q k), hc t ht l (q (k+1))]
      by_cases he : l = i
      · subst l; simp only [ite_true, v]; ring
      · simp [he]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hValue (t : ℝ) : F (1-t) = U t := by
    have h := rowPotential_finiteGaussian_of_openMassZeroV3 (S t) (hs t) g q hq₀ hq n
      (fun k hk => hMass _ k hk.le) x
    rw [hqn] at h
    exact h
  have hreflect (u : ℝ) : F u = U (1-u) := by
    have hh : 1 - (1-u) = u := by ring
    exact (congrArg F hh).symm.trans (hValue (1-u))
  change ContinuousOn F (Icc 0 1) ∧ ∀ u ∈ Ioo 0 1,
    HasDerivAt F (compensatingClockEntryScore D (R u) color g a x) u
  constructor
  · have h := finiteStateCumulativeClock_continuousOn V b hb A B L hL n H
    have hm : MapsTo (fun u : ℝ => 1-u) (Icc 0 1) (Icc 0 1) := fun u hu =>
      ⟨by linarith [hu.2],by linarith [hu.1]⟩
    exact (h.comp ((continuous_const.sub continuous_id).continuousOn) hm).congr
      (fun u _ => hreflect u)
  intro u hu
  let t := 1-u
  have ht : t ∈ Ioo 0 1 := ⟨by dsimp [t]; linarith [hu.2],by dsimp [t]; linarith [hu.1]⟩
  let P := fun p => finiteStateCascadePairMoment V b (L t) (p+1) (n-(p+1)) H K K
  let T := ∑ p ∈ Finset.range n, (b p-b (p+1)) * P p * (v (p+1)-v n)
  have hSlope : HasDerivAt U ((v 0 - v n - T)/2) t :=
    (finiteStateCumulativeClock_derivative V b hb hb0 A L i H K hK v hv hL n t ht).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hrev : HasDerivAt (fun y : ℝ => 1-y) (-1) u := by
    simpa only [id_eq] using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hD := hSlope.comp u hrev
  have hF : HasDerivAt F (((v 0-v n-T)/2) * (-1)) u :=
    hD.congr_of_eventuallyEq (Filter.Eventually.of_forall hreflect)
  apply hF.congr_deriv
  have hs_eq : S t = R u := by
    change R (1-(1-u)) = R u
    congr 1
    ring
  let G := fun r => sourceFutureSquare (R u) g a r x (fun σ => Paper.spinSign (σ i))
  let ν := QuantitativeFollowup.parisiFreeMeasure (R u).μ (R u).s
  have hμ : (R u).μ = (S 0).μ := rfl
  have hpair (p : ℕ) (hp : p < n) : P p = G (q (p+1)) := by
    have h := finiteProfile_futureSquare_eq_pairMoment (R u) (hr u) g q hq₀ hq n (p+1)
      (Nat.succ_le_of_lt hp) (fun k hk => hMass _ k hk.le) x i
    rw [hqn] at h
    have he : L t = fun l => rowGaussianInput (R u) (q (l+1)) (q l) := by simp only [L, hs_eq]
    simp only [P, he]
    exact h.symm
  have hi : (∫ r in Ioi a, G r ∂ν) = ∑ p ∈ Finset.range n, (b p-b (p+1)) * G (q (p+1)) := by
    have hInt := integrableOn_weighted_probeFutureSquare (R u) (hr u) g a x i
      (fun _ => 1) measurable_const 1 (by simp)
    simpa only [hqnext, one_mul, b, ν, hμ, Nat.add_assoc, Nat.reduceAdd] using finiteProfile_strictFutureIntegral (R u) (hr u) q hq n hq₁
      (fun k hk => hMass _ (k+1) (Nat.succ_le_of_lt hk)) (fun r => 1 * G r) (by simpa only [hqnext, G] using hInt)
  have hj : (∫ r in Ioi a, E r * G r ∂ν) = ∑ p ∈ Finset.range n, (b p-b (p+1)) * (E (q (p+1)) * G (q (p+1))) :=
    by
      have he : Measurable E := hE.measurable
      have hInt := integrableOn_weighted_probeFutureSquare (R u) (hr u) g a x i E he 1
        (fun r => abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ((extendedMean_mem_unit D r).1),
          (extendedMean_mem_unit D r).2⟩)
      simpa only [hqnext, b, ν, hμ, Nat.add_assoc, Nat.reduceAdd] using finiteProfile_strictFutureIntegral (R u) (hr u) q hq n hq₁
        (fun k hk => hMass _ (k+1) (Nat.succ_le_of_lt hk)) (fun r => E r * G r) (by simpa only [hqnext, G] using hInt)
  have hT : T = α * ((∫ r in Ioi a, E r * G r ∂ν) - E a * (∫ r in Ioi a, G r ∂ν)) := by
    rw [hi,hj, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hpair p (Finset.mem_range.mp hp)]
    simp only [v,hqn]
    ring
  rw [hT]
  change (v 0 - v n - _) / 2 * (-1) =
    -α/2 * (1-E a*(1-∫ r in Ioi a, G r ∂ν) - ∫ r in Ioi a, E r * G r ∂ν)
  simp only [v,hq₀,hqn,show E 1 = 1 from extendedMean_one D]
  ring

theorem compensatingClockPotentialHeatV4 : CompensatingClockPotentialHeatV3Statement :=
  compensatingClockPotentialHeatV4_of_finite compensatingClockFiniteEntryHeatV4

end SKUpper.Marked
