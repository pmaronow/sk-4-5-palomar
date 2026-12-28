module
public import EnergyCoordinateSteps
public import EnergyTimeLimit

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

theorem tendsto_gridTestedScore (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (H : MarkedSample n → ℝ) (hH : Measurable H) (hHb : ∀ z, ‖H z‖ ≤ 1) (l : Fin n)
    (q : Paper.Overlap) : Tendsto (fun j => gridTestedScore μ β t a ht H l j q) atTop
      (𝓝 (∫ z, H z*measureScoreComponent μ β t ht l q z ∂vectorMeasureSpinPathLaw μ β t a ht)) := by
  apply tendsto_integral_vectorDyadicSpinPathLaw_bounded μ β t a ht _ _ 3 (by norm_num)
    (fun j => hH.mul (measurable_dyadicScoreComponent μ β t ht l q j))
    (hH.mul (measurable_measureScoreComponent μ β t ht l q))
  · intro j z
    change ‖H z*dyadicScoreComponent μ β t ht l q j z‖ ≤ 3
    rw [norm_mul]
    exact (mul_le_mul (hHb z) (dyadicScoreComponent_bound μ β t ht l q j z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro z
    change ‖H z*measureScoreComponent μ β t ht l q z‖ ≤ 3
    rw [norm_mul]
    exact (mul_le_mul (hHb z) (measureScoreComponent_bound μ β t ht l q z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact fun ω σ => (tendsto_dyadicScoreComponent μ β t ht l q (ω,σ)).const_mul (H (ω,σ))

theorem tendsto_gridTestedSource (μ : Paper.ParisiMeasure) (β t a : ℝ) (ht : t ≤ 1)
    (H : MarkedSample n → ℝ) (hH : Measurable H) (hHb : ∀ z, ‖H z‖ ≤ 1) (l : Fin n)
    (q : Paper.Overlap) : Tendsto (fun j => gridTestedSource μ β t a ht H l j q) atTop
      (𝓝 (measureTestedSource μ β t a ht H l q)) := by
  let C := scoreSourceComponentBound n β t
  let T : MarkedSample n → Paper.Overlap × MarkedSample n := fun z => (q,z)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hC : 0 ≤ C := by unfold C scoreSourceComponentBound; positivity
  apply tendsto_integral_vectorDyadicSpinPathLaw_bounded μ β t a ht
    (fun j z => H z*dyadicScoreSourceComponent μ β t ht l q j z)
    (fun z => H z*measureScoreSourceComponent μ β t ht l q z) C hC
  · intro j
    let F := fun z : Paper.Overlap × MarkedSample n => dyadicScoreSourceComponent μ β t ht l z.1 j z.2
    have hF : Measurable F := measurable_uncurry_dyadicScoreSourceComponent μ β t ht l j
    have hM : Measurable (F ∘ T) := hF.comp hT
    exact hH.mul hM
  · have hM : Measurable ((Function.uncurry (measureScoreSourceComponent μ β t ht l)) ∘ T) :=
      (measurable_uncurry_measureScoreSourceComponent μ β t ht l).comp hT
    exact hH.mul hM
  · intro j z
    rw [norm_mul]
    exact (mul_le_mul (hHb z) (dyadicScoreSourceComponent_bound μ β t ht l q j z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro z
    rw [norm_mul]
    exact (mul_le_mul (hHb z) (measureScoreSourceComponent_bound μ β t ht l q z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact fun ω σ => (tendsto_dyadicScoreSourceComponent μ β t ht l q (ω,σ)).const_mul (H (ω,σ))

theorem measure_weakScoreCoordinate (μ : Paper.ParisiMeasure) (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (p q : Paper.Overlap) (hpq : p ≤ q) (H : MarkedSample n → ℝ) (hHb : ∀ z, ‖H z‖ ≤ 1)
    (hH : ∀ σ : Configuration n, Measurable[vectorBrownianFiltration n (p:ℝ).toNNReal] (fun ω => H (ω,σ)))
    (l : Fin n) :
    (∫ z, H z*(measureScoreComponent μ β t ht.le l q z-measureScoreComponent μ β t ht.le l p z)
      ∂vectorMeasureSpinPathLaw μ β t a ht.le) =
    ∫ x in (p:ℝ)..(q:ℝ), measureTestedSource μ β t a ht.le H l (projIcc 0 1 zero_le_one x) := by
  let Q := vectorMeasureSpinPathLaw (n:=n) μ β t a ht.le
  let : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability μ β t a ht.le
  let L := fun j => gridIndex j p
  let U := fun j => gridIndex j q
  let A := fun j => gridReal j (L j)
  let B := fun j => gridReal j (U j)
  let F := gridTestedScore μ β t a ht.le H l
  let S := gridTestedSource μ β t a ht.le H l
  let C := gridScoreError n β t
  let e := projIcc (0:ℝ) 1 zero_le_one
  let V := measureTestedSource μ β t a ht.le H l
  have hHm : Measurable H := measurable_from_prod_countable_left fun σ =>
    (hH σ).mono ((vectorBrownianFiltration n).le _) le_rfl
  have hStep (j : ℕ) :
      |(F j q-F j p)-(∫ x in A j..B j, S j (e x))| ≤ (B j-A j)*C*Real.sqrt (gridWidth j) := by
    let F' := fun i => F j (gridLevel j i)
    let S' := fun i => S j (gridLevel j i)
    have hBounds : L j ≤ U j := gridIndex_mono j hpq
    have hRight : U j ≤ vectorDyadicIndex j+1 := gridIndex_le j q
    have hG (i : ℕ) (hi : i ∈ Finset.Ico (L j) (U j)) :
        |(F' (i+1)-F' i)-gridWidth j*S' (i+1)| ≤ C*gridWidth j*Real.sqrt (gridWidth j) := by
      have hge : (p:ℝ) ≤ gridReal j i := by
        have h₀ := Paper.le_parisiGridRound (vectorDyadicIndex j) p
        change (p:ℝ) ≤ (roundLevel j p:ℝ) at h₀
        rw [← gridLevel_gridIndex,gridLevel_coe j _ (gridIndex_le j p)] at h₀
        exact h₀.trans (gridReal_monotone j (Finset.mem_Ico.mp hi).1)
      exact gridTestedScore_step μ β t a hβ ht H hHb l j i ((Finset.mem_Ico.mp hi).2.trans_le hRight)
        (fun σ => (hH σ).mono ((vectorBrownianFiltration n).mono (Real.toNNReal_mono hge)) le_rfl)
    have hs := grid_telescope F' S' j (L j) (U j) hBounds C hG
    have hI := integral_gridRight j (L j) (U j) hBounds hRight (S j)
      (measurable_gridTestedSource μ β t a ht.le H hHm l j)
      (gridTestedSource_bound μ β t a ht.le H hHb l j)
    have hSr (r : Paper.Overlap) : S j (roundLevel j r) = S j r :=
      gridTestedSource_round μ β t a ht.le H l j r
    simp_rw [hSr] at hI
    have hF (r : Paper.Overlap) : F j (roundLevel j r) = F j r := by
      have hi : vectorDyadicTimeIndex (roundLevel j r) j = vectorDyadicTimeIndex r j := by
        change gridIndex j (roundLevel j r)+1 = gridIndex j r+1
        rw [← gridLevel_gridIndex,gridIndex_gridLevel j _ (gridIndex_le j r)]
      simp only [F,gridTestedScore,dyadicScoreComponent_eq_node,hi]
    change |F' (U j)-F' (L j)-∑ i ∈ Finset.Ico (L j) (U j),gridWidth j*S' (i+1)| ≤ _ at hs
    simp only [F',U,L,gridLevel_gridIndex,hF,S'] at hs
    exact hI.symm ▸ hs
  have hI : Tendsto (fun j => ∫ x in A j..B j,S j (e x)) atTop (𝓝 (∫ x in (p:ℝ)..(q:ℝ),V (e x))) :=
    tendsto_intervalIntegral_moving_bounded _ _ _ _ hpq A B (tendsto_gridReal_index p) (tendsto_gridReal_index q)
      (scoreSourceComponentBound n β t)
      (fun j => (measurable_gridTestedSource μ β t a ht.le H hHm l j).comp continuous_projIcc.measurable)
      (fun j x => gridTestedSource_bound μ β t a ht.le H hHb l j (e x))
      (fun x => tendsto_gridTestedSource μ β t a ht.le H hHm hHb l (e x))
  have hD : Tendsto (fun j => (F j q-F j p)-(∫ x in A j..B j, S j (e x))) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq,sub_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) hStep ?_
    have hB := tendsto_gridReal_index q
    have hA := tendsto_gridReal_index p
    simpa only [Real.sqrt_zero,mul_zero] using ((hB.sub hA).mul_const C).mul (tendsto_gridWidth.sqrt)
  have hL : Tendsto (fun j => F j q-F j p) atTop
      (𝓝 ((∫ z,H z*measureScoreComponent μ β t ht.le l q z ∂Q)-
        (∫ z,H z*measureScoreComponent μ β t ht.le l p z ∂Q))) :=
    (tendsto_gridTestedScore μ β t a ht.le H hHm hHb l q).sub
      (tendsto_gridTestedScore μ β t a ht.le H hHm hHb l p)
  have hR : Tendsto (fun j => F j q-F j p) atTop (𝓝 (∫ x in (p:ℝ)..(q:ℝ),V (e x))) := by
    simpa only [sub_add_cancel,zero_add] using hD.add hI
  have hInt (r : Paper.Overlap) : Integrable (fun z => H z*measureScoreComponent μ β t ht.le l r z) Q := by
    refine Integrable.of_bound (hHm.mul (measurable_measureScoreComponent μ β t ht.le l r)).aestronglyMeasurable 3
      (.of_forall fun z => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hHb z) (measureScoreComponent_bound μ β t ht.le l r z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  change (∫ z, H z*(measureScoreComponent μ β t ht.le l q z-measureScoreComponent μ β t ht.le l p z) ∂Q) = _
  simp_rw [mul_sub]
  rw [integral_sub (hInt q) (hInt p)]
  exact tendsto_nhds_unique hL hR

end
end SKSharp.Energy
