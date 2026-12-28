module
public import EnergyWeakCoordinate
public import QuantitativePaper.VectorMeasureHessianProcess

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def measureScoreDrift (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (z : MarkedSample n) : ℝ := (∑ l : Fin n, measureScoreSourceComponent μ β t ht l q z) / (n:ℝ)

theorem measureScoreDrift_formula (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (z : MarkedSample n) :
    let D := vectorMeasureHessianProcess μ β t ht q z.1
    let R := measureRawResidual μ β t ht q z
    let S := measureWeightedResidual μ β t ht q z
    measureScoreDrift μ β t ht q z = ((1-t)*β^2)/(n:ℝ)*(2*⟪R,D S⟫_ℝ-vectorHessianHilbertSquare D) := by
  let D := vectorMeasureHessianProcess μ β t ht q z.1
  let R := measureRawResidual μ β t ht q z
  let S := measureWeightedResidual μ β t ht q z
  change (∑ l : Fin n,scoreSourceComponent β t l D R S)/(n:ℝ) = _
  simp only [scoreSourceComponent,mul_assoc,← Finset.mul_sum,Finset.sum_sub_distrib]
  have eR : (∑ l : Fin n, R l*(D S) l) = ⟪R,D S⟫_ℝ := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  have eD : (∑ l : Fin n,∑ j : Fin n,(D (EuclideanSpace.single j 1) l)^2) = vectorHessianHilbertSquare D := by
    rw [Finset.sum_comm]
    simp only [vectorHessianHilbertSquare,EuclideanSpace.real_norm_sq_eq]
  rw [eR,eD]
  ring

theorem measureScore_coordinates (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (z : MarkedSample n) : (∑ l : Fin n, measureScoreComponent μ β t ht l q z)/(n:ℝ) =
      2*vectorMeasureOverlapScore μ β t ht q z := by
  let m := vectorMeasureSpinMean μ β t ht q z.1
  change (∑ l : Fin n, (2*m l*spinVector z.2 l-(m l)^2))/(n:ℝ) =
    2*((fieldDot m z.2-‖m‖^2/2)/(n:ℝ))
  simp only [mul_assoc,← Finset.mul_sum,Finset.sum_sub_distrib,EuclideanSpace.real_norm_sq_eq,
    fieldDot,spinVector,WithLp.ofLp_toLp]
  ring

theorem measurable_uncurry_measureScoreDrift (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (Function.uncurry (measureScoreDrift (n:=n) μ β t ht)) :=
  (Finset.measurable_sum _ (fun l _ => measurable_uncurry_measureScoreSourceComponent μ β t ht l)).div_const _

theorem measureScoreDrift_bound (μ : Paper.ParisiMeasure) (β t : ℝ) (ht : t ≤ 1) (q : Paper.Overlap)
    (z : MarkedSample n) : ‖measureScoreDrift μ β t ht q z‖ ≤ scoreSourceComponentBound n β t := by
  by_cases h : n=0
  · subst n
    simp [measureScoreDrift,scoreSourceComponentBound]
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  rw [measureScoreDrift,norm_div,Real.norm_of_nonneg hN.le,div_le_iff₀ hN]
  calc
    _ ≤ ∑ l : Fin n, ‖measureScoreSourceComponent μ β t ht l q z‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, scoreSourceComponentBound n β t :=
      Finset.sum_le_sum fun l _ => measureScoreSourceComponent_bound μ β t ht l q z
    _ = _ := by simp [mul_comm]

theorem measure_weakScore (μ : Paper.ParisiMeasure) (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (p q : Paper.Overlap) (hpq : p ≤ q) (H : MarkedSample n → ℝ) (hHb : ∀ z, ‖H z‖ ≤ 1)
    (hH : ∀ σ : Configuration n, Measurable[vectorBrownianFiltration n (p:ℝ).toNNReal] (fun ω => H (ω,σ))) :
    let Q := vectorMeasureSpinPathLaw μ β t a ht.le
    (∫ z, H z*(2*vectorMeasureOverlapScore μ β t ht.le q z-2*vectorMeasureOverlapScore μ β t ht.le p z) ∂Q) =
      ∫ z,H z*(∫ x in (p:ℝ)..(q:ℝ), measureScoreDrift μ β t ht.le (projIcc 0 1 zero_le_one x) z) ∂Q := by
  let Q := vectorMeasureSpinPathLaw (n:=n) μ β t a ht.le
  let : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability μ β t a ht.le
  let ν := volume.restrict (Ioc (p:ℝ) (q:ℝ))
  let e := projIcc (0:ℝ) 1 zero_le_one
  have he : Measurable e := continuous_projIcc.measurable
  let F := fun (l : Fin n) (z : MarkedSample n) => H z*
    (measureScoreComponent μ β t ht.le l q z-measureScoreComponent μ β t ht.le l p z)
  let V := fun (l : Fin n) (x : ℝ) => measureTestedSource μ β t a ht.le H l (e x)
  have hHm : Measurable H := measurable_from_prod_countable_left fun σ =>
    (hH σ).mono ((vectorBrownianFiltration n).le _) le_rfl
  have hF (l : Fin n) : Integrable (F l) Q := by
    refine Integrable.of_bound (hHm.mul ((measurable_measureScoreComponent μ β t ht.le l q).sub
      (measurable_measureScoreComponent μ β t ht.le l p))).aestronglyMeasurable 6 (.of_forall fun z => ?_)
    change ‖H z*(measureScoreComponent μ β t ht.le l q z-measureScoreComponent μ β t ht.le l p z)‖ ≤ _
    rw [norm_mul]
    have hb := (norm_sub_le _ _).trans (add_le_add (measureScoreComponent_bound μ β t ht.le l q z)
      (measureScoreComponent_bound μ β t ht.le l p z))
    exact (mul_le_mul (hHb z) hb (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  have hV (l : Fin n) : IntervalIntegrable (V l) volume (p:ℝ) (q:ℝ) := by
    have hm : Measurable (V l) := (measurable_measureTestedSource μ β t a ht.le H hHm l).comp he
    apply intervalIntegrable_of_global_bound hm
    intro x
    exact le_of_tendsto (tendsto_gridTestedSource μ β t a ht.le H hHm hHb l (e x)).norm
      (.of_forall fun j => gridTestedSource_bound μ β t a ht.le H hHb l j (e x))
  have eL (z : MarkedSample n) : H z*(2*vectorMeasureOverlapScore μ β t ht.le q z-
      2*vectorMeasureOverlapScore μ β t ht.le p z) = (∑ l : Fin n,F l z)/(n:ℝ) := by
    rw [← measureScore_coordinates,← measureScore_coordinates]
    simp only [F,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  let G := fun (x : ℝ) (z : MarkedSample n) => H z*measureScoreDrift μ β t ht.le (e x) z
  let T : ℝ × MarkedSample n → Paper.Overlap × MarkedSample n := Prod.map e id
  have hT : Measurable T := he.prodMap measurable_id
  have hD : Measurable ((Function.uncurry (measureScoreDrift μ β t ht.le)) ∘ T) :=
    (measurable_uncurry_measureScoreDrift μ β t ht.le).comp hT
  have hGM : Measurable (Function.uncurry G) := (hHm.comp measurable_snd).mul hD
  have hG : Integrable (Function.uncurry G) (ν.prod Q) := by
    refine Integrable.of_bound hGM.aestronglyMeasurable (scoreSourceComponentBound n β t) (.of_forall fun z => ?_)
    change ‖H z.2*measureScoreDrift μ β t ht.le (e z.1) z.2‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hHb z.2) (measureScoreDrift_bound μ β t ht.le (e z.1) z.2)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hS (l : Fin n) (r : Paper.Overlap) :
      Integrable (fun z => H z*measureScoreSourceComponent μ β t ht.le l r z) Q := by
    let S : MarkedSample n → Paper.Overlap × MarkedSample n := fun z => (r,z)
    have hS : Measurable S := measurable_const.prodMk measurable_id
    have hm : Measurable ((Function.uncurry (measureScoreSourceComponent μ β t ht.le l)) ∘ S) :=
      (measurable_uncurry_measureScoreSourceComponent μ β t ht.le l).comp hS
    refine Integrable.of_bound (hHm.mul hm).aestronglyMeasurable (scoreSourceComponentBound n β t) (.of_forall fun z => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hHb z) (measureScoreSourceComponent_bound μ β t ht.le l r z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have eR (x : ℝ) : (∑ l : Fin n,V l x)/(n:ℝ) = ∫ z,G x z ∂Q := by
    unfold V measureTestedSource
    rw [← integral_finsetSum _ (fun l _ => hS l (e x)),← integral_div]
    apply integral_congr_ae
    exact .of_forall fun z => by
      unfold G measureScoreDrift
      change (∑ l : Fin n, H z*measureScoreSourceComponent μ β t ht.le l (e x) z)/(n:ℝ) =
        H z*((∑ l : Fin n, measureScoreSourceComponent μ β t ht.le l (e x) z)/(n:ℝ))
      rw [← Finset.mul_sum]
      ring
  change (∫ z, H z*(2*vectorMeasureOverlapScore μ β t ht.le q z-
      2*vectorMeasureOverlapScore μ β t ht.le p z) ∂Q) = _
  simp_rw [eL,integral_div,integral_finsetSum _ (fun l _ => hF l)]
  have hW (l : Fin n) : (∫ z,F l z ∂Q) = ∫ x in (p:ℝ)..(q:ℝ),V l x :=
    measure_weakScoreCoordinate μ β t a hβ ht p q hpq H hHb hH l
  simp_rw [hW]
  rw [← intervalIntegral.integral_finsetSum (fun l _ => hV l),← intervalIntegral.integral_div]
  simp_rw [eR,intervalIntegral.integral_of_le hpq]
  rw [integral_integral_swap hG]
  simp only [G,integral_const_mul]
  rfl

end
end SKSharp.Energy
