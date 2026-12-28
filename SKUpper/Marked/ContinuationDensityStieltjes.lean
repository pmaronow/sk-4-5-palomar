module
public import SKUpper.Marked.ContinuationDensityRetained
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Topology ENNReal

namespace SKUpper

open QuantitativePaper

theorem rowFreeMeasure_real_Ioc {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) :
    (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).real (Ioc a b) =
      Paper.parisiCDF R.μ b - Paper.parisiCDF R.μ a := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  have h (z : Level) : ν.real (Iic z) = Paper.parisiCDF R.μ z-R.s := by
    change (ν {r : Level | (r : ℝ) ≤ (z : ℝ)}).toReal = _
    rw [QuantitativeFollowup.parisiFreeMeasure_cdf R.μ R.s z
      ⟨hR.1.1.le,hR.1.2.le⟩ hR.2.1 z.property,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (scalarFloor_cdf_lower hR.2.1 z.property.1))]
  have hset : Iic b \ Iic a = Ioc a b := by
    ext r
    simp only [Set.mem_sdiff, mem_Iic, mem_Ioc, not_le, and_comm]
  change ν.real (Ioc a b) = _
  rw [← hset, measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic, h, h]
  ring

def stieltjesInteriorStep (z : ℕ → Level) (V : ℕ → ℝ) (k : ℕ) (r : Level) : ℝ :=
  ∑ j ∈ Finset.range k, (Ioc (z j) (z (j+1))).indicator (fun _ => V (j+1)) r

theorem stieltjesInteriorStep_eq_of_mem {z : ℕ → Level} (hz : Monotone z)
    (V : ℕ → ℝ) (k j : ℕ) (hj : j < k) (r : Level) (hr : r ∈ Ioc (z j) (z (j+1))) :
    stieltjesInteriorStep z V k r = V (j+1) := by
  unfold stieltjesInteriorStep
  rw [Finset.sum_eq_single j, Set.indicator_of_mem hr]
  · intro i _ hi
    apply Set.indicator_of_notMem
    intro h
    rcases lt_or_gt_of_ne hi with hi | hi
    · exact (not_lt_of_ge (h.2.trans (hz (Nat.succ_le_of_lt hi)))) hr.1
    · exact (not_lt_of_ge (hr.2.trans (hz (Nat.succ_le_of_lt hi)))) h.1
  · simp [hj]

private theorem exists_stieltjesInteriorCell {z : ℕ → Level}
    (k : ℕ) {r : Level} (h₀ : z 0 < r) (h₁ : r ≤ z k) :
    ∃ j < k, r ∈ Ioc (z j) (z (j+1)) := by
  have hEx : ∃ j, r ≤ z j := ⟨k,h₁⟩
  let j := Nat.find hEx
  have hj : j ≤ k := Nat.find_min' hEx h₁
  have hj' : r ≤ z j := Nat.find_spec hEx
  have hp : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    exact (not_le_of_gt h₀) (he ▸ hj')
  have hpred : j-1 < j := by omega
  have hlower : z (j-1) < r := lt_of_not_ge (Nat.find_min hEx hpred)
  have he : j-1+1 = j := by omega
  exact ⟨j-1,by omega,hlower,he ▸ hj'⟩

theorem integral_stieltjesInteriorStep {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (z : ℕ → Level) (hz : Monotone z) (k : ℕ)
    (h₀ : z 0 = a) (hk : z k < b) (V : ℕ → ℝ) :
    (∫ r in Ioo a b, stieltjesInteriorStep z V k r
      ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s) =
      ∑ j ∈ Finset.range k, (Paper.parisiCDF R.μ (z (j+1)) -
        Paper.parisiCDF R.μ (z j)) * V (j+1) := by
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  unfold stieltjesInteriorStep
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hsub : Ioc (z j) (z (j+1)) ⊆ Ioo a b := by
      intro r hr
      exact ⟨h₀ ▸ (hz (Nat.zero_le j)).trans_lt hr.1,
        (hr.2.trans (hz (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))).trans_lt hk⟩
    have hrestrict : (ν.restrict (Ioo a b)).real (Ioc (z j) (z (j+1))) =
        ν.real (Ioc (z j) (z (j+1))) := by
      simp only [Measure.real, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub]
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, hrestrict, smul_eq_mul,
      rowFreeMeasure_real_Ioc R hR _ _ (hz (Nat.le_succ j))]
  · intro j _
    exact (integrable_const _).indicator measurableSet_Ioc

theorem tendsto_measureReal_Iic_of_tendsto_left (μ : Measure Level) [IsFiniteMeasure μ]
    {b : Level} {z : ℕ → Level} (hz : ∀ l, z l < b) (hzb : Tendsto z atTop (𝓝 b)) :
    Tendsto (fun l => μ.real (Iic (z l))) atTop (𝓝 (μ.real (Iio b))) := by
  let F := fun l => (Iic (z l)).indicator (fun _ : Level => (1:ℝ))
  let f := (Iio b).indicator (fun _ : Level => (1:ℝ))
  have hf (r : Level) : Tendsto (fun l => F l r) atTop (𝓝 (f r)) := by
    by_cases hr : r < b
    · have hr' : ∀ᶠ l in atTop, r < z l := hzb.eventually (Ioi_mem_nhds hr)
      have he : (fun l => F l r) =ᶠ[atTop] fun _ => (1:ℝ) := hr'.mono fun l hl =>
        Set.indicator_of_mem (show r ∈ Iic (z l) from hl.le) _
      rw [show f r = 1 from Set.indicator_of_mem (show r ∈ Iio b from hr) _]
      exact tendsto_const_nhds.congr' he.symm
    · have h (l : ℕ) : r ∉ Iic (z l) := by
        exact not_le_of_gt ((hz l).trans_le (le_of_not_gt hr))
      have he : (fun l => F l r) = fun _ => (0:ℝ) := funext fun l => Set.indicator_of_notMem (h l) _
      rw [he, show f r = 0 from Set.indicator_of_notMem (show r ∉ Iio b from hr) _]
      exact tendsto_const_nhds
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := f) (fun _ => (1:ℝ))
    (fun l => ((measurable_const : Measurable (fun _ : Level => (1:ℝ))).indicator
      measurableSet_Iic).aestronglyMeasurable)
    (integrable_const _) (fun l => Filter.Eventually.of_forall fun r => by
      by_cases h : r ∈ Iic (z l) <;> simp [F, h]) (Filter.Eventually.of_forall hf)
  simp_rw [F, f, integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iio,
    setIntegral_const, smul_eq_mul, mul_one] at hInt
  exact hInt

set_option maxHeartbeats 1200000 in

theorem tendsto_integral_stieltjesInteriorStep {a b : Level} (ν : Measure Level)
    [IsFiniteMeasure ν] (z : ℕ → ℕ → Level) (k : ℕ → ℕ) (δ : ℕ → ℝ)
    (hz : ∀ l, Monotone (z l)) (hstart : ∀ l, z l 0 = a)
    (hend : Tendsto (fun l => z l (k l)) atTop (𝓝 b))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hdiam : ∀ l j, j < k l → dist (z l (j+1)) (z l j) ≤ δ l)
    (V : ℕ → ℕ → ℝ) (f : Level → ℝ) (hf : Continuous f)
    (hV : ∀ ε > 0, ∀ᶠ l in atTop, ∀ j ≤ k l, |V l j-f (z l j)| ≤ ε) :
    Tendsto (fun l => ∫ r in Ioo a b, stieltjesInteriorStep (z l) (V l) (k l) r ∂ν)
      atTop (𝓝 (∫ r in Ioo a b, f r ∂ν)) := by
  let μ := ν.restrict (Ioo a b)
  let G := fun l => stieltjesInteriorStep (z l) (V l) (k l)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hbound : ∀ᶠ l in atTop, ∀ᵐ r ∂μ, ‖G l r‖ ≤ |C|+1 := by
    filter_upwards [hV 1 zero_lt_one] with l hl
    apply Filter.Eventually.of_forall
    intro r
    by_cases hr : ∃ j < k l, r ∈ Ioc (z l j) (z l (j+1))
    · obtain ⟨j,hj,hr⟩ := hr
      rw [show G l r = V l (j+1) from stieltjesInteriorStep_eq_of_mem (hz l) _ _ _ hj _ hr,
        Real.norm_eq_abs]
      have h₁ := hl (j+1) (Nat.succ_le_of_lt hj)
      have h₂ := hC (z l (j+1)) (mem_univ _)
      rw [Real.norm_eq_abs] at h₂
      calc
        _ = |(V l (j+1)-f (z l (j+1)))+f (z l (j+1))| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith [le_abs_self C])
    · have hzero : G l r = 0 := by
        unfold G stieltjesInteriorStep
        apply Finset.sum_eq_zero
        intro j hj
        exact Set.indicator_of_notMem (fun h => hr ⟨j,Finset.mem_range.mp hj,h⟩) _
      rw [hzero, norm_zero]
      positivity
  have hLim : ∀ᵐ r ∂μ, Tendsto (fun l => G l r) atTop (𝓝 (f r)) := by
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with r hr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := r)) (ε/3) (by positivity)
    have he : ∀ᶠ l in atTop, r < z l (k l) := hend.eventually (Ioi_mem_nhds hr.2)
    have hdLim : ∀ᶠ l in atTop, δ l < d := hδ.eventually (Iio_mem_nhds hd)
    filter_upwards [he,hdLim,hV (ε/3) (by positivity)] with l hl hdL hVL
    obtain ⟨j,hj,hmem⟩ := exists_stieltjesInteriorCell (z := z l) (k l)
      (by rw [hstart]; exact hr.1) hl.le
    rw [show G l r = V l (j+1) from stieltjesInteriorStep_eq_of_mem (hz l) _ _ _ hj _ hmem]
    have hdq : dist (z l (j+1)) r < d := by
      have hdist : dist (z l (j+1)) r ≤ dist (z l (j+1)) (z l j) := by
        change |((z l (j+1) : Level) : ℝ) - (r : ℝ)| ≤
          |((z l (j+1) : Level) : ℝ) - (z l j : ℝ)|
        rw [abs_of_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ (z l (j+1) : ℝ) from hmem.2)),
          abs_of_nonneg (sub_nonneg.mpr (show (z l j : ℝ) ≤ (z l (j+1) : ℝ) from hz l (Nat.le_succ j)))]
        exact sub_le_sub_left (show (z l j : ℝ) ≤ (r : ℝ) from hmem.1.le) _
      exact (hdist.trans (hdiam l j hj)).trans_lt hdL
    have h₁ := hVL (j+1) (Nat.succ_le_of_lt hj)
    have h₂ := hd' hdq
    rw [Real.dist_eq] at h₂ ⊢
    calc
      _ = |(V l (j+1)-f (z l (j+1)))+(f (z l (j+1))-f r)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ < _ := by linarith
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => |C|+1) _ hbound
    (integrable_const _) hLim
  exact Filter.Eventually.of_forall fun l =>
    (Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable

end SKUpper
