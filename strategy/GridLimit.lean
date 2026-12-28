module
public import SKGrid

@[expose] public section

open SKUpper MeasureTheory QuantitativeFollowup QuantitativePaper FourPapersCommon Filter Set
open scoped Topology
namespace SKSharp
noncomputable section

def halfScale (O : Trial) : ℝ := O.N * O.β^2 * O.ρ / 2

namespace Grid

variable (O : Trial) (μ : Paper.ParisiMeasure)

theorem rootLimit : Tendsto (fun j => root O (approx μ j)) atTop (𝓝 (root O μ)) := by
  have ht := oldTimeBound O
  have he := (Paper.tendsto_parisiCDFDistance_grid μ).comp tendsto_vectorDyadicIndex
  have h0 := he.const_mul ((O.N:ℝ) * ((1-oldTime O)*O.β^2))
  rw [mul_zero] at h0
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) h0
  rw [Real.dist_eq,abs_sub_comm]
  exact normalizedCGF_sup_distance_bound (completionLaw O.N) _ _ _
    (fun m => integrable_exp_vectorMeasurePotential μ O.β (oldTime O) ht m 0)
    (fun m => integrable_exp_vectorMeasurePotential (approx μ j) O.β (oldTime O) ht m 0)
    (fun x => vectorMeasurePotential_CDFDistance_abs_sub_le μ (approx μ j) O.β
      (oldTime O) ht x 0) O.s

theorem meanLimit (hρ : 0 < O.ρ) (z : Level) :
    Tendsto (fun j => mean O (approx μ j) (node j z)) atTop (𝓝 (mean O μ z)) := by
  have ht : oldTime O < 1 := by unfold oldTime; linarith
  unfold mean vectorMeanOverlap
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  simp only [pow_two]
  exact tendsto_integral_vectorBaseMeanProduct_of_weak_and_time O.β (oldTime O) O.s ht
    ((FRSB.tendsto_parisiGridMeasure μ).comp tendsto_vectorDyadicIndex)
    ((Paper.tendsto_parisiGridRound z).comp tendsto_vectorDyadicIndex) i i

theorem secondLimit (hρ : 0 < O.ρ) (z : Level) :
    Tendsto (fun j => second O (approx μ j) (node j z)) atTop (𝓝 (second O μ z)) := by
  have ht : oldTime O < 1 := by unfold oldTime; linarith
  exact tendsto_vectorConditionalReplicaDefect_of_weak_and_time O.positiveSize O.β (oldTime O)
    O.s O.positiveBeta.ne' ht ((FRSB.tendsto_parisiGridMeasure μ).comp tendsto_vectorDyadicIndex)
    ((Paper.tendsto_parisiGridRound z).comp tendsto_vectorDyadicIndex)

theorem continuum {ν τ : Paper.ParisiMeasure} {d : ℝ} (hρ : 0 < O.ρ)
    (h : Good d μ ν τ) (z : Level) (t : ℝ) :
    t*(mean O μ z - mean O ν z) - t^2*(second O μ z + second O ν z) ≤
      2 * Reciprocal.gap d (root O μ) (root O ν) (root O τ) := by
  exact le_of_tendsto_of_tendsto
    ((((meanLimit O μ hρ z).sub (meanLimit O ν hρ z)).const_mul t).sub
      (((secondLimit O μ hρ z).add (secondLimit O ν hρ z)).const_mul (t^2)))
    ((((rootLimit O ν).sub (rootLimit O μ)).add
      (((rootLimit O τ).sub (rootLimit O μ)).const_mul d)).const_mul 2)
    (.of_forall (oriented O hρ h z t))

def variation (τ : Paper.ParisiMeasure) :=
  halfScale O * ∫ x in (0:ℝ)..1, (Paper.parisiCDF τ x - Paper.parisiCDF μ x) *
    vectorMeanOverlapReal (n := O.N) μ O.β (oldTime O) O.s (oldTimeBound O) x

theorem rightSlope (hρ : 0 < O.ρ) (τ : Paper.ParisiMeasure) :
    Tendsto (fun θ => (1/θ)*(root O (Paper.parisiMix μ τ θ) - root O μ))
      (𝓝[>] (0:ℝ)) (𝓝 (variation O μ τ)) := by
  have ht : oldTime O < 1 := by unfold oldTime; linarith
  have hd := hasDerivWithinAt_normalizedCGF_vectorMeasurePotential_mix_control
    (n := O.N) μ τ O.β (oldTime O) ht.le O.s
  rw [vectorMeasureFractionalControlDerivative_eq_moment μ τ O.β (oldTime O) O.s
    O.positiveBeta.ne' ht] at hd
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hw : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1 \ {0}] (0:ℝ) := by
    apply nhdsWithin_le_of_mem
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    exact ⟨⟨hx.1.le,hx.2⟩,hx.1.ne'⟩
  have he : (1-oldTime O)*O.β^2*(O.N:ℝ)/2 = halfScale O := by
    unfold halfScale oldTime
    ring
  rw [he] at hs
  refine (hs.mono_left hw).congr' (.of_forall fun θ => ?_)
  rw [slope_def_field,sub_zero,Paper.parisiMix_zero]
  unfold root
  ring

end Grid

variable (O : Trial) (p m : Profile O.s)
variable {K : ℝ}

structure Extrapolate {s : ℝ} (p m : Profile s) (K : ℝ) : Prop where
  near : ∀ z ∈ Icc (0:ℝ) 1, Paper.parisiCDF p.val z ≠ Paper.parisiCDF m.val z →
    2 ≤ K * Paper.parisiCDF m.val z ∧ K * (Paper.parisiCDF p.val z - Paper.parisiCDF m.val z) ≤ 1
  trial : ∃ τ : Paper.ParisiMeasure, ∀ z ∈ Icc (0:ℝ) 1,
    Paper.parisiCDF τ z = 2*Paper.parisiCDF p.val z - Paper.parisiCDF m.val z +
      K*(Paper.parisiCDF p.val z - Paper.parisiCDF m.val z)^2

def realMean (z : ℝ) : ℝ :=
  expectedSelfOverlap (atProfile O p) (projIcc (0:ℝ) 1 zero_le_one z)

def increment (K : ℝ) (z : ℝ) :=
  let d := Paper.parisiCDF p.val z - Paper.parisiCDF m.val z
  (d + K*d^2) * realMean O p z

theorem incrementInt (K : ℝ) : IntervalIntegrable (increment O p m K) volume 0 1 := by
  have hm : Continuous (realMean O p) :=
    continuous_vectorMeanOverlapReal p.val O.β (oldTime O) O.s (oldTimeBound O)
  have ha := Paper.parisiCDF_intervalIntegrable p.val 0 1
  have hb := Paper.parisiCDF_intervalIntegrable m.val 0 1
  have hd := ha.sub hb
  have hq : IntervalIntegrable (fun z => (Paper.parisiCDF p.val z - Paper.parisiCDF m.val z)^2)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const (1:ℝ)).mono' (((Paper.parisiCDF_measurable p.val).sub
      (Paper.parisiCDF_measurable m.val)).pow_const (2:ℕ)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [Paper.parisiCDF_le_one p.val z,Paper.parisiCDF_le_one m.val z,
      Paper.parisiCDF_nonneg p.val z,Paper.parisiCDF_nonneg m.val z]
  exact (hd.add (hq.const_mul K)).mul_continuousOn hm.continuousOn

theorem shifted (hρ : 0 < O.ρ) (h : Extrapolate p m K) (z : Level) (t : ℝ) :
    t*(expectedSelfOverlap (atProfile O p) z - expectedSelfOverlap (atProfile O m) z) -
      t^2*(localMoment (atProfile O p) z + localMoment (atProfile O m) z) ≤
      2 * (Grid.root O m.val - Grid.root O p.val +
        halfScale O * ∫ x in (0:ℝ)..1, increment O p m K x) := by
  obtain ⟨τ,hτ⟩ := h.trial
  have he : Grid.variation O p.val τ =
      halfScale O * ∫ x in (0:ℝ)..1, increment O p m K x := by
    unfold Grid.variation
    apply congrArg (halfScale O * ·)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    change (Paper.parisiCDF τ x - Paper.parisiCDF p.val x) * realMean O p x = _
    rw [hτ x hx]
    unfold increment
    ring
  rw [← he]
  apply ge_of_tendsto ((((Grid.rightSlope O p.val hρ τ).const_add
    (Grid.root O m.val - Grid.root O p.val)).const_mul 2))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1/4 from by norm_num)] with θ ht
  apply Grid.continuum O p.val hρ _ z t
  intro x hx
  have ha := O.floorRange.1.trans_le (scalarFloor_cdf_lower p.property hx.1)
  have hb := O.floorRange.1.trans_le (scalarFloor_cdf_lower m.property hx.1)
  have ht1 : θ < 1 := by linarith [ht.2]
  have hi := Paper.parisiCDF_mix p.val τ θ x ⟨ht.1.le,ht1.le⟩
  have hc : 0 < Paper.parisiCDF (Paper.parisiMix p.val τ θ) x := by
    rw [hi]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) ha)
      (mul_nonneg ht.1.le (Paper.parisiCDF_nonneg τ x))
  exact Reciprocal.of_square ha hb (Paper.parisiCDF_le_one m.val x) hc ht.1 ht.2
    (hτ x hx) hi (h.near x hx)

def pairEnergy (K : ℝ) : ℝ :=
  halfScale O * ∫ x in Ioc (0:ℝ) 1, increment O p m K x + increment O m p K x

theorem pairBound (hρ : 0 < O.ρ) (hp : Extrapolate p m K) (hm : Extrapolate m p K) (z : Level) :
    (expectedSelfOverlap (atProfile O p) z - expectedSelfOverlap (atProfile O m) z)^2 ≤
      4 * (localMoment (atProfile O p) z + localMoment (atProfile O m) z) * pairEnergy O p m K := by
  have hn : 0 ≤ localMoment (atProfile O p) z + localMoment (atProfile O m) z :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  apply Entropy.optimize hn
  intro t
  unfold pairEnergy
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (incrementInt O p m K) (incrementInt O m p K)]
  linarith only [shifted O p m hρ hp z t, shifted O m p hρ hm z (-t)]

theorem meanBounds (z : ℝ) : 0 ≤ realMean O p z ∧ realMean O p z ≤ 1 :=
  vectorMeanOverlapReal_nonneg_le_one p.val O.β (oldTime O) O.s (oldTimeBound O) z

theorem changeBound (hρ : 0 < O.ρ) (μ : Measure Level) [IsFiniteMeasure μ]
    (hm : μ.real univ ≤ 4) (H : ℝ) (hp : Extrapolate p m K) (hq : Extrapolate m p K)
    (he : 4 * pairEnergy O p m K ≤ H) :
    clockChange O p m μ ^ 2 ≤
      4 * (∫ z, localMoment (atProfile O p) z + localMoment (atProfile O m) z ∂μ) * H := by
  have hi := (localMoment_integrable (atProfile O p) hρ μ).add
    (localMoment_integrable (atProfile O m) hρ μ)
  refine integratedBound hm
    (fun z => expectedSelfOverlap (atProfile O p) z - expectedSelfOverlap (atProfile O m) z)
    hi H ?_
  intro z
  have hn : 0 ≤ localMoment (atProfile O p) z + localMoment (atProfile O m) z :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  refine (pairBound O p m hρ hp hq z).trans ?_
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left he hn

end
end SKSharp
